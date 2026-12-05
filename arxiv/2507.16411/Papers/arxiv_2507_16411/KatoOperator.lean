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

public import Papers.arxiv_2507_16411.KatoParameters
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weighted Kato Duhamel Operator and Contraction Estimates

Formalizes the weighted Kato Duhamel self-map $\Phi$ (`\eqref{estiH}`) and its strict
contraction on $\Xi(\delta, \eta)$ and $\Xi_T(\delta)$ (`\eqref{estiF}`–`\eqref{estiAAA}`) in
`arXiv:2507.16411` (Zineb Sabbagh, Ahmad Z. Fino, and Mokhtar Kirane) on the balanced line
$p_2 = \tilde{p}_2(\gamma, p_1)$, for general power-Lipschitz nonlinearities $f, g$
(Remark 1.1(c)).

## Main declarations

* `Papers.arxiv_2507_16411.mkKatoDuhamelFiber`,
  `Papers.arxiv_2507_16411.katoDuhamelIntegrandGeneral`,
  `Papers.arxiv_2507_16411.katoDuhamelIntegrand`: compatible $(L^q, L^{q_{\mathrm{sc}}})$
  Duhamel integrand.
* `Papers.arxiv_2507_16411.katoDuhamelGeneral_integrand_and_bounds`,
  `Papers.arxiv_2507_16411.freeHeatKatoFiber_bounds`: Beta-integral weighted $L^q$ and
  $L^{q_{\mathrm{sc}}}$ bounds.
* `Papers.arxiv_2507_16411.katoDuhamelMapGeneral`, `Papers.arxiv_2507_16411.katoDuhamelMap`,
  `Papers.arxiv_2507_16411.contractingWith_katoDuhamelMapGeneral`,
  `Papers.arxiv_2507_16411.mapsTo_katoDuhamelMapGeneral`,
  `Papers.arxiv_2507_16411.exists_kato_contraction_params_general`: self-mapping and strict
  contraction of the Kato Duhamel operator.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 3 (`\label{sec3}`, lines 455–515) & Remark 1.1(c) (line 228).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

section KatoDuhamel

variable {n : ℕ}

/-- Assemble a compatible $(L^q, L^{q_{\mathrm{sc}}})$ heat-semigroup Duhamel fiber from
nonlocal and local source terms. -/
noncomputable def mkKatoDuhamelFiber (hn : 1 ≤ n) {γ p₁ : ℝ} (kp : KatoParams n γ p₁)
    (t s : ℝ)
    (nl : Lp ℝ (ENNReal.ofReal (kp.q / p₁)) (volume : Measure (HeisenbergGroupN n)))
    (loc : Lp ℝ (ENNReal.ofReal (kp.q / p2Tilde γ p₁)) (volume : Measure (HeisenbergGroupN n))) :
    KatoFiber n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) :=
  KatoFiber.mk
    (heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s) nl +
      heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s) loc)
    (heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hqsc₁ (t - s) nl +
      heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hqsc₂ (t - s) loc) <| by
    by_cases hst : s < t
    · have hts : 0 < t - s := sub_pos.mpr hst
      filter_upwards [Lp.coeFn_add (heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s) nl)
          (heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s) loc),
        Lp.coeFn_add (heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hqsc₁ (t - s) nl)
          (heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hqsc₂ (t - s) loc),
        coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₁_div kp.hq₁ hts nl,
        coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₁_div kp.hqsc₁ hts nl,
        coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₂_div kp.hq₂ hts loc,
        coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₂_div kp.hqsc₂ hts loc] with
        η h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, h5, h6]
    · have hle : t - s ≤ 0 := sub_nonpos.mpr (not_lt.mp hst)
      rw [heisenbergHeatSemigroupToLp_of_nonpos hn kp.hq₁_div kp.hq₁ hle,
        heisenbergHeatSemigroupToLp_of_nonpos hn kp.hq₂_div kp.hq₂ hle,
        heisenbergHeatSemigroupToLp_of_nonpos hn kp.hq₁_div kp.hqsc₁ hle,
        heisenbergHeatSemigroupToLp_of_nonpos hn kp.hq₂_div kp.hqsc₂ hle, add_zero, add_zero]
      exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm

/-- Integrand $s \mapsto S_{\mathbf{H}}(t - s)(I_{0|s}^{1-\gamma} f(u) + g(u))$ valued in
`KatoFiber`. -/
noncomputable def katoDuhamelIntegrandGeneral (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (kp : KatoParams n γ p₁)
    (uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n)))
    (t s : ℝ) : KatoFiber n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) :=
  mkKatoDuhamelFiber hn kp t s
    (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s)
    (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s))

@[simp, grind =] theorem katoDuhamelIntegrandGeneral_toLpQ (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (kp : KatoParams n γ p₁)
    (uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n))) (t s : ℝ) :
    (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s).toLpQ =
      heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
        (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s) +
      heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
        (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)) := by
  rw [katoDuhamelIntegrandGeneral, mkKatoDuhamelFiber, KatoFiber.toLpQ_mk]

@[simp, grind =] theorem katoDuhamelIntegrandGeneral_toLpQsc (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (kp : KatoParams n γ p₁)
    (uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n))) (t s : ℝ) :
    (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s).toLpQsc =
      heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hqsc₁ (t - s)
        (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s) +
      heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hqsc₂ (t - s)
        (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)) := by
  rw [katoDuhamelIntegrandGeneral, mkKatoDuhamelFiber, KatoFiber.toLpQsc_mk]

/-- Pure-power Kato Duhamel integrand. -/
noncomputable abbrev katoDuhamelIntegrand (hn : 1 ≤ n) {γ p₁ : ℝ} (kp : KatoParams n γ p₁)
    (uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n)))
    (t s : ℝ) : KatoFiber n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) :=
  katoDuhamelIntegrandGeneral hn (isPowerLipschitz_signedPower kp.hp₁_one) (signedPower_zero p₁)
    (isPowerLipschitz_signedPower kp.hp₂_one) (signedPower_zero (p2Tilde γ p₁)) kp uQ t s

/-- Combined Beta-integral contraction constant for `katoDuhamelMapGeneral`. -/
noncomputable def katoOpConstGeneral (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} (kp : KatoParams n γ p₁) : ℝ :=
  let Q : ℝ := homDimNat n; let p₂ := p2Tilde γ p₁
  let bq₁ := (Q / 2) * (1 / (kp.q / p₁) - 1 / kp.q)
  let bq₂ := (Q / 2) * (1 / (kp.q / p₂) - 1 / kp.q)
  let C_nl := 2 * c₁ * ProbabilityTheory.beta (1 - γ) (1 - kp.β * p₁)
  let D := katoDispConst n hn
  D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) +
    D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) +
    D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) +
    D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) + 1

theorem katoOpConstGeneral_pos (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁) :
    0 < katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp := by
  have hpos1 : 0 < 2 - γ - kp.β * p₁ := by linarith [kp.hbal_a₁, kp.ha₁_pos]
  have hpos2 : 0 < 1 - kp.β * p2Tilde γ p₁ := by linarith [kp.hbal_a₂, kp.ha₂_pos]
  have hD := katoDispConst_pos n hn
  have hb0 : 0 < ProbabilityTheory.beta (1 - γ) (1 - kp.β * p₁) :=
    ProbabilityTheory.beta_pos (by linarith : 0 < 1 - γ)
      (by rw [mul_comm]; linarith [kp.hp₁β] : 0 < 1 - kp.β * p₁)
  have hb1 : 0 < ProbabilityTheory.beta
      (1 - ↑(homDimNat n) / 2 * (1 / (kp.q / p₁) - 1 / kp.q)) (2 - γ - kp.β * p₁) :=
    ProbabilityTheory.beta_pos (by linarith [kp.hbq₁_lt]) hpos1
  have hb2 : 0 < ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) :=
    ProbabilityTheory.beta_pos (by linarith [kp.ha₁_lt]) hpos1
  have hb3 : 0 < ProbabilityTheory.beta
      (1 - ↑(homDimNat n) / 2 * (1 / (kp.q / p2Tilde γ p₁) - 1 / kp.q))
        (1 - kp.β * p2Tilde γ p₁) :=
    ProbabilityTheory.beta_pos (by linarith [kp.hbq₂_lt]) hpos2
  have hb4 : 0 < ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p2Tilde γ p₁) :=
    ProbabilityTheory.beta_pos (by linarith [kp.ha₂_lt]) hpos2
  have h1 : 0 ≤ katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp - 1 := by
    dsimp only [katoOpConstGeneral]
    have hnon :
        0 ≤ katoDispConst n hn * (2 * c₁ * ProbabilityTheory.beta (1 - γ) (1 - kp.β * p₁)) *
          ProbabilityTheory.beta (1 - ↑(homDimNat n) / 2 * (1 / (kp.q / p₁) - 1 / kp.q))
            (2 - γ - kp.β * p₁) +
        katoDispConst n hn * (2 * c₁ * ProbabilityTheory.beta (1 - γ) (1 - kp.β * p₁)) *
          ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) +
        katoDispConst n hn * (2 * c₂) *
          ProbabilityTheory.beta (1 - ↑(homDimNat n) / 2 * (1 / (kp.q / p2Tilde γ p₁) - 1 / kp.q))
            (1 - kp.β * p2Tilde γ p₁) +
        katoDispConst n hn * (2 * c₂) *
          ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p2Tilde γ p₁) := by
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · exact mul_nonneg (mul_nonneg hD.le (mul_nonneg (mul_nonneg (by norm_num) hc₁) hb0.le))
          hb1.le
      · exact mul_nonneg (mul_nonneg hD.le (mul_nonneg (mul_nonneg (by norm_num) hc₁) hb0.le))
          hb2.le
      · exact mul_nonneg (mul_nonneg hD.le (by positivity)) hb3.le
      · exact mul_nonneg (mul_nonneg hD.le (by positivity)) hb4.le
    linarith
  linarith

private lemma heisenbergHeatSemigroup_congr_ae_of_pos {t : ℝ} (ht : 0 < t)
    {f g : HeisenbergGroupN n → ℝ} (hfg : f =ᵐ[volume] g) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t f η = heisenbergHeatSemigroup n t g η := by
  rw [heisenbergHeatSemigroup_of_pos ht f η, heisenbergHeatSemigroup_of_pos ht g η]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with ξ hξ
  rw [hξ]

theorem heisenbergHeatSemigroupToLp_zero (hn : 1 ≤ n) {p r : ℝ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (t : ℝ) :
    heisenbergHeatSemigroupToLp hn hp hpr t (0 : Lp ℝ (ENNReal.ofReal p) volume) = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact heisenbergHeatSemigroupToLp_of_nonpos hn hp hpr ht 0
  · apply Lp.ext
    filter_upwards [coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr ht 0,
      ae_of_all _ (fun η ↦ heisenbergHeatSemigroup_of_pos ht
        (0 : Lp ℝ (ENNReal.ofReal p) volume) η),
      Lp.coeFn_zero ℝ (ENNReal.ofReal r) volume] with η h1 h2 h3
    rw [h1, h2, h3]
    calc ∫ ζ : HeisenbergGroupN n, (0 : Lp ℝ (ENNReal.ofReal p) volume) ζ *
          heisenbergHeatKernel n t (ζ⁻¹ * η)
        = ∫ _ : HeisenbergGroupN n, (0 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal p) volume] with ζ hζ
          rw [hζ, Pi.zero_apply, zero_mul]
      _ = 0 := by simp
      _ = _ := rfl

theorem katoDuhamelIntegrandGeneral_zero (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (kp : KatoParams n γ p₁) (t s : ℝ) :
    katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp 0 t s = 0 := by
  apply KatoFiber.ext
  · simp only [katoDuhamelIntegrandGeneral, mkKatoDuhamelFiber, Pi.zero_apply,
      katoNonlocalSrcGeneral_zero, nemytskiiLpGeneral_zero, heisenbergHeatSemigroupToLp_zero,
      add_zero, KatoFiber.toLpQ_mk]
    rfl
  · simp only [katoDuhamelIntegrandGeneral, mkKatoDuhamelFiber, Pi.zero_apply,
      katoNonlocalSrcGeneral_zero, nemytskiiLpGeneral_zero, heisenbergHeatSemigroupToLp_zero,
      add_zero, KatoFiber.toLpQsc_mk]
    rfl

theorem katoDuhamelGeneral_integrand_and_bounds (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    {δ R t : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (ht : 0 < t)
    {uQ vQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n))}
    (hu_m : AEStronglyMeasurable uQ (volume.restrict (Ioo 0 t)))
    (hv_m : AEStronglyMeasurable vQ (volume.restrict (Ioo 0 t)))
    (hu_b : ∀ s ∈ Ioo 0 t, s ^ kp.β * ‖uQ s‖ ≤ δ) (hv_b : ∀ s ∈ Ioo 0 t, s ^ kp.β * ‖vQ s‖ ≤ δ)
    (huv_b : ∀ s ∈ Ioo 0 t, s ^ kp.β * ‖uQ s - vQ s‖ ≤ R) :
    let p₂ := p2Tilde γ p₁
    IntegrableOn (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t) (Ioo 0 t) ∧
    IntegrableOn (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t) (Ioo 0 t) ∧
    t ^ kp.β * ‖((∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s) -
      (∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s)).toLpQ‖ ≤
      katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (δ ^ (p₁ - 1) + δ ^ (p₂ - 1)) * R ∧
    ‖((∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s) -
      (∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s)).toLpQsc‖ ≤
      katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (δ ^ (p₁ - 1) + δ ^ (p₂ - 1)) * R := by
  intro p₂; let qsc := qScaled n γ p₁ p₂
  have hq_pos : 0 < kp.q := (zero_lt_one.trans kp.hqsc_one).trans kp.hqsc_lt_q
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₁)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₁_div⟩
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₂_div⟩
  let Q : ℝ := homDimNat n
  let bq₁ : ℝ := (Q / 2) * (1 / (kp.q / p₁) - 1 / kp.q)
  let bq₂ : ℝ := (Q / 2) * (1 / (kp.q / p₂) - 1 / kp.q)
  have hγβp₁_lt : γ + kp.β * p₁ < 2 := by have h1 := kp.hbal_a₁; linarith [kp.ha₁_pos]
  let C_nl : ℝ := 2 * c₁ * ProbabilityTheory.beta (1 - γ) (1 - kp.β * p₁)
  have hCnl : 0 ≤ C_nl := by
    have := ProbabilityTheory.beta_pos (by linarith : 0 < 1 - γ)
      (by rw [mul_comm]; linarith [kp.hp₁β] : 0 < 1 - kp.β * p₁)
    have := hf.1; dsimp [C_nl]; positivity
  let D := katoDispConst n hn; have hD : 0 < D := katoDispConst_pos n hn
  have hmeas_w : ∀ w : ℝ → Lp ℝ (ENNReal.ofReal kp.q) volume,
      AEStronglyMeasurable w (volume.restrict (Ioo 0 t)) →
      AEStronglyMeasurable (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp w t)
        (volume.restrict (Ioo 0 t)) := fun w hw ↦ by
    have hnl_m := aestronglyMeasurable_katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ
      Ioo_subset_Ioi_self (fun _ hs ↦ Ioo_subset_Ioo_right hs.2.le) measurableSet_Ioo hw
    have hloc_m :=
      (continuous_nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀).comp_aestronglyMeasurable
        hw
    refine (Topology.IsEmbedding.subtypeVal
      (p := fun x ↦ x ∈ katoFiberSubmodule n kp.q qsc)).aestronglyMeasurable_comp_iff.mp ?_
    exact
      ((aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp hn kp.hq₁_div kp.hq₁
          Subset.rfl hnl_m).add
        (aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp hn kp.hq₂_div kp.hq₂
          Subset.rfl hloc_m)).prodMk
      ((aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp hn kp.hq₁_div kp.hqsc₁
          Subset.rfl hnl_m).add
        (aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp hn kp.hq₂_div kp.hqsc₂
          Subset.rfl hloc_m))
  have hpt_comp : ∀ (w₁ w₂ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) volume) {R' : ℝ}, 0 ≤ R' →
      AEStronglyMeasurable w₁ (volume.restrict (Ioo 0 t)) →
      AEStronglyMeasurable w₂ (volume.restrict (Ioo 0 t)) →
      (∀ s ∈ Ioo 0 t, s ^ kp.β * ‖w₁ s‖ ≤ δ) → (∀ s ∈ Ioo 0 t, s ^ kp.β * ‖w₂ s‖ ≤ δ) →
      (∀ s ∈ Ioo 0 t, s ^ kp.β * ‖w₁ s - w₂ s‖ ≤ R') →
      ∀ (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hqr₁ : kp.q / p₁ ≤ r) (hqr₂ : kp.q / p₂ ≤ r)
      (a₁' a₂' : ℝ), a₁' = (Q / 2) * (1 / (kp.q / p₁) - 1 / r) →
      a₂' = (Q / 2) * (1 / (kp.q / p₂) - 1 / r) → ∀ s ∈ Ioo 0 t,
        ‖heisenbergHeatSemigroupToLp hn kp.hq₁_div hqr₁ (t - s)
            (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ w₁ s) +
          heisenbergHeatSemigroupToLp hn kp.hq₂_div hqr₂ (t - s)
            (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w₁ s)) -
          (heisenbergHeatSemigroupToLp hn kp.hq₁_div hqr₁ (t - s)
            (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ w₂ s) +
          heisenbergHeatSemigroupToLp hn kp.hq₂_div hqr₂ (t - s)
            (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w₂ s)))‖ ≤
        (D * C_nl * δ ^ (p₁ - 1) * R') * ((t - s) ^ (-a₁') * s ^ (1 - γ - kp.β * p₁)) +
        (D * (2 * c₂) * δ ^ (p₂ - 1) * R') * ((t - s) ^ (-a₂') * s ^ (-(kp.β * p₂))) := by
    intro w₁ w₂ R' hR' hw₁m hw₂m hw₁b hw₂b hw₁₂b r _ hqr₁ hqr₂ a₁' a₂' ha₁' ha₂' s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsub_s : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
    have hnl := (katoNonlocalSrcGeneral_integrable_and_diff_bounds hf kp.hp₁_one kp.hp₁_le_q hf₀
      hγ₁ kp.hp₁β hδ hR' hs.1
      (hw₁m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
      (hw₂m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
      (fun τ hτ ↦ hw₁b τ (hsub_s hτ)) (fun τ hτ ↦ hw₂b τ (hsub_s hτ))
      (fun τ hτ ↦ hw₁₂b τ (hsub_s hτ))).2.2
    have hc₂' := hg.1
    have hloc : ‖nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w₁ s) -
        nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w₂ s)‖ ≤
        2 * c₂ * δ ^ (p₂ - 1) * R' * s ^ (-(kp.β * p₂)) := by
      have hp₂_1 : 0 ≤ p₂ - 1 := sub_nonneg.mpr kp.hp₂_one.le
      have h12 : ‖w₁ s - w₂ s‖ ≤ R' * s ^ (-kp.β) := by
        simpa using weighted_rpow_le hR' zero_le_one hs.1 (hw₁₂b s hs)
      have hpu := weighted_rpow_le hδ hp₂_1 hs.1 (hw₁b s hs)
      have hpv := weighted_rpow_le hδ hp₂_1 hs.1 (hw₂b s hs)
      calc ‖nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w₁ s) -
              nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w₂ s)‖
          ≤ c₂ * ‖w₁ s - w₂ s‖ * (‖w₁ s‖ ^ (p₂ - 1) + ‖w₂ s‖ ^ (p₂ - 1)) :=
            norm_nemytskiiLpGeneral_sub_le hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ _ _
        _ ≤ c₂ * (R' * s ^ (-kp.β)) * (2 * (δ ^ (p₂ - 1) * s ^ (-(kp.β * (p₂ - 1))))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h12 hc₂') (by linarith)
              (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                (Real.rpow_nonneg (norm_nonneg _) _))
              (mul_nonneg hc₂' (mul_nonneg hR' (Real.rpow_nonneg hs.1.le _)))
        _ = 2 * c₂ * δ ^ (p₂ - 1) * R' * s ^ (-(kp.β * p₂)) := by
            rw [show -(kp.β * p₂) = -kp.β + -(kp.β * (p₂ - 1)) by ring, Real.rpow_add hs.1]; ring
    rw [add_sub_add_comm, heisenbergHeatSemigroupToLp_sub hn kp.hq₁_div hqr₁ hts,
      heisenbergHeatSemigroupToLp_sub hn kp.hq₂_div hqr₂ hts]
    have h1 := (norm_heisenbergHeatSemigroupToLp_le hn kp.hq₁_div hqr₁ hts _).trans
      (mul_le_mul_of_nonneg_left hnl (mul_nonneg hD.le (Real.rpow_nonneg hts.le _)))
    have h2 := (norm_heisenbergHeatSemigroupToLp_le hn kp.hq₂_div hqr₂ hts _).trans
      (mul_le_mul_of_nonneg_left hloc (mul_nonneg hD.le (Real.rpow_nonneg hts.le _)))
    refine (norm_add_le _ _).trans ?_; rw [ha₁', ha₂']; rw [neg_mul] at h1 h2
    dsimp [D, C_nl, Q] at h1 h2 ⊢; linarith
  have ha₁_alt : kp.a₁ = (Q / 2) * (1 / (kp.q / p₁) - 1 / qsc) := by
    rw [kp.ha₁_eq]; dsimp [Q, p₂, qsc]
    field_simp [hq_pos.ne', kp.hqsc_one.ne', (zero_lt_one.trans kp.hp₁_one).ne']
  have ha₂_alt : kp.a₂ = (Q / 2) * (1 / (kp.q / p₂) - 1 / qsc) := by
    rw [kp.ha₂_eq]; dsimp [Q, p₂, qsc]
    field_simp [hq_pos.ne', kp.hqsc_one.ne', (zero_lt_one.trans kp.hp₂_one).ne']
  have hint_dom_pair : ∀ (R' a₁' a₂' : ℝ), a₁' < 1 → a₂' < 1 →
      IntegrableOn (fun s ↦ (D * C_nl * δ ^ (p₁ - 1) * R') *
          ((t - s) ^ (-a₁') * s ^ (1 - γ - kp.β * p₁)) +
        (D * (2 * c₂) * δ ^ (p₂ - 1) * R') * ((t - s) ^ (-a₂') * s ^ (-(kp.β * p₂)))) (Ioo 0 t) :=
    fun R' a₁' a₂' ha₁' ha₂' ↦
      (IntegrableOn.congr_fun
        ((integrableOn_Ioo_sub_rpow_mul_rpow ha₁'
          (by linarith : γ + kp.β * p₁ - 1 < 1) ht).const_mul (D * C_nl * δ ^ (p₁ - 1) * R'))
        (fun _ _ ↦ by rw [show -(γ + kp.β * p₁ - 1) = 1 - γ - kp.β * p₁ by ring])
        measurableSet_Ioo).add
        ((integrableOn_Ioo_sub_rpow_mul_rpow ha₂'
          (by rw [mul_comm]; linarith [kp.hp₂β] : kp.β * p₂ < 1) ht).const_mul _)
  have hint_fn : ∀ w : ℝ → Lp ℝ (ENNReal.ofReal kp.q) volume,
      AEStronglyMeasurable w (volume.restrict (Ioo 0 t)) →
      (∀ s ∈ Ioo 0 t, s ^ kp.β * ‖w s‖ ≤ δ) →
      IntegrableOn (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp w t) (Ioo 0 t) :=
    fun w hw hwb ↦ by
    refine ((hint_dom_pair δ bq₁ bq₂ kp.hbq₁_lt kp.hbq₂_lt).add
      (hint_dom_pair δ kp.a₁ kp.a₂ kp.ha₁_lt kp.ha₂_lt)).mono' (hmeas_w w hw)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hq_b := hpt_comp w 0 hδ hw aestronglyMeasurable_const hwb (fun _ _ ↦ by simp [hδ])
      (fun _ _ ↦ by simpa using hwb _ ‹_›) kp.q kp.hq₁ kp.hq₂ bq₁ bq₂ rfl rfl s hs
    have hqsc_b := hpt_comp w 0 hδ hw aestronglyMeasurable_const hwb (fun _ _ ↦ by simp [hδ])
      (fun _ _ ↦ by simpa using hwb _ ‹_›) qsc kp.hqsc₁ kp.hqsc₂ kp.a₁ kp.a₂ ha₁_alt ha₂_alt s hs
    have hc₂' := hg.1
    have hnn_pair : ∀ a₁' a₂' : ℝ,
        0 ≤ (D * C_nl * δ ^ (p₁ - 1) * δ) * ((t - s) ^ (-a₁') * s ^ (1 - γ - kp.β * p₁)) +
          (D * (2 * c₂) * δ ^ (p₂ - 1) * δ) * ((t - s) ^ (-a₂') * s ^ (-(kp.β * p₂))) :=
      fun a₁' a₂' ↦ add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD.le hCnl) (Real.rpow_nonneg hδ _)) hδ)
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _)))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD.le (mul_nonneg (by norm_num) hc₂'))
            (Real.rpow_nonneg hδ _)) hδ)
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _)))
    have h_fst : (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp w t s).toLpQ =
        heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ w s) +
        heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w s)) := by
      dsimp only [katoDuhamelIntegrandGeneral, mkKatoDuhamelFiber]
      exact KatoFiber.toLpQ_mk _ _ _
    have h_snd : (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp w t s).toLpQsc =
        heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hqsc₁ (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ w s) +
        heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hqsc₂ (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (w s)) := by
      dsimp only [katoDuhamelIntegrandGeneral, mkKatoDuhamelFiber]
      exact KatoFiber.toLpQsc_mk _ _ _
    rw [← Submodule.norm_coe, Prod.norm_def, max_le_iff]
    change ‖(katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp w t s).toLpQ‖ ≤ _ ∧
      ‖(katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp w t s).toLpQsc‖ ≤ _
    rw [h_fst, h_snd]
    exact ⟨by simpa [nemytskiiLpGeneral_zero, katoNonlocalSrcGeneral_zero,
          heisenbergHeatSemigroupToLp_zero] using
        hq_b.trans (le_add_of_nonneg_right (hnn_pair kp.a₁ kp.a₂)),
      by simpa [nemytskiiLpGeneral_zero, katoNonlocalSrcGeneral_zero,
          heisenbergHeatSemigroupToLp_zero] using
        hqsc_b.trans (le_add_of_nonneg_left (hnn_pair bq₁ bq₂))⟩
  have hiu := hint_fn uQ hu_m hu_b; have hiv := hint_fn vQ hv_m hv_b
  have hbeta_int : ∀ (a₁' a₂' wexp : ℝ), a₁' < 1 → a₂' < 1 →
      wexp + (1 - a₁' - (γ + kp.β * p₁ - 1)) = 0 → wexp + (1 - a₂' - kp.β * p₂) = 0 →
      t ^ wexp * ∫ s in Ioo 0 t, ((D * C_nl * δ ^ (p₁ - 1) * R) *
          ((t - s) ^ (-a₁') * s ^ (1 - γ - kp.β * p₁)) +
        (D * (2 * c₂) * δ ^ (p₂ - 1) * R) * ((t - s) ^ (-a₂') * s ^ (-(kp.β * p₂)))) =
      (D * C_nl * ProbabilityTheory.beta (1 - a₁') (2 - γ - kp.β * p₁) * δ ^ (p₁ - 1) +
        D * (2 * c₂) * ProbabilityTheory.beta (1 - a₂') (1 - kp.β * p₂) * δ ^ (p₂ - 1)) * R := by
    intro a₁' a₂' wexp ha₁' ha₂' he1 he2
    rw [integral_add (IntegrableOn.congr_fun
        ((integrableOn_Ioo_sub_rpow_mul_rpow ha₁'
          (by linarith : γ + kp.β * p₁ - 1 < 1) ht).const_mul (D * C_nl * δ ^ (p₁ - 1) * R))
        (fun _ _ ↦ by rw [show -(γ + kp.β * p₁ - 1) = 1 - γ - kp.β * p₁ by ring])
        measurableSet_Ioo)
      ((integrableOn_Ioo_sub_rpow_mul_rpow ha₂'
        (by rw [mul_comm]; linarith [kp.hp₂β] : kp.β * p₂ < 1) ht).const_mul _),
      integral_const_mul, integral_const_mul]
    have hi_a : ∫ s in Ioo 0 t, (t - s) ^ (-a₁') * s ^ (1 - γ - kp.β * p₁) =
        ProbabilityTheory.beta (1 - a₁') (2 - γ - kp.β * p₁) *
          t ^ (1 - a₁' - (γ + kp.β * p₁ - 1)) := by
      convert integral_Ioo_sub_rpow_mul_rpow ha₁' (by linarith : γ + kp.β * p₁ - 1 < 1) ht using 2
      · rw [show -(γ + kp.β * p₁ - 1) = 1 - γ - kp.β * p₁ by ring]
      · rw [show 2 - γ - kp.β * p₁ = 1 - (γ + kp.β * p₁ - 1) by ring]
    rw [hi_a, integral_Ioo_sub_rpow_mul_rpow ha₂'
      (by rw [mul_comm]; linarith [kp.hp₂β] : kp.β * p₂ < 1) ht, mul_add]
    have ht1 : t ^ wexp * t ^ (1 - a₁' - (γ + kp.β * p₁ - 1)) = 1 := by
      rw [← Real.rpow_add ht, he1, Real.rpow_zero]
    have ht2 : t ^ wexp * t ^ (1 - a₂' - kp.β * p₂) = 1 := by
      rw [← Real.rpow_add ht, he2, Real.rpow_zero]
    calc t ^ wexp * (D * C_nl * δ ^ (p₁ - 1) * R * (ProbabilityTheory.beta (1 - a₁') _ * _)) +
          t ^ wexp * (D * (2 * c₂) * δ ^ (p₂ - 1) * R * (ProbabilityTheory.beta (1 - a₂') _ * _))
        = D * C_nl * ProbabilityTheory.beta (1 - a₁') (2 - γ - kp.β * p₁) * δ ^ (p₁ - 1) * R *
            (t ^ wexp * t ^ (1 - a₁' - (γ + kp.β * p₁ - 1))) +
          D * (2 * c₂) * ProbabilityTheory.beta (1 - a₂') (1 - kp.β * p₂) * δ ^ (p₂ - 1) * R *
            (t ^ wexp * t ^ (1 - a₂' - kp.β * p₂)) := by ring
      _ = _ := by rw [ht1, ht2]; ring
  have hA1_nn : 0 ≤ D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) :=
    mul_nonneg (mul_nonneg hD.le hCnl) (ProbabilityTheory.beta_pos
      (by dsimp [bq₁]; linarith [kp.hbq₁_lt]) (by linarith : 0 < 2 - γ - kp.β * p₁)).le
  have hA2_nn : 0 ≤ D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) :=
    mul_nonneg (mul_nonneg hD.le hCnl) (ProbabilityTheory.beta_pos (by linarith [kp.ha₁_lt])
      (by linarith : 0 < 2 - γ - kp.β * p₁)).le
  have hB1_nn : 0 ≤ D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) :=
    have := hg.1
    mul_nonneg (mul_nonneg hD.le (by positivity)) (ProbabilityTheory.beta_pos
      (by dsimp [bq₂]; linarith [kp.hbq₂_lt]) (by rw [mul_comm]; linarith [kp.hp₂β])).le
  have hB2_nn : 0 ≤ D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) :=
    have := hg.1
    mul_nonneg (mul_nonneg hD.le (by positivity)) (ProbabilityTheory.beta_pos
      (by linarith [kp.ha₂_lt]) (by rw [mul_comm]; linarith [kp.hp₂β])).le
  have hCop_eq : katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp =
      D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) +
      D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) +
      D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) +
      D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) + 1 := rfl
  refine ⟨hiu, hiv, ?_, ?_⟩
  · have hproj_q :
        ((∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s) -
          (∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s)).toLpQ =
        ∫ s in Ioo 0 t,
          (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s -
            katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s).toLpQ := by
      rw [← integral_sub hiu hiv]
      exact ((KatoFiber.projQ n kp.q qsc).integral_comp_comm (hiu.sub hiv)).symm
    rw [hproj_q]
    calc t ^ kp.β * ‖∫ s in Ioo 0 t,
          (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s -
            katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s).toLpQ‖
        ≤ t ^ kp.β * ∫ s in Ioo 0 t, _ := mul_le_mul_of_nonneg_left
            (norm_integral_le_of_norm_le (hint_dom_pair R bq₁ bq₂ kp.hbq₁_lt kp.hbq₂_lt)
              (ae_restrict_of_forall_mem measurableSet_Ioo
                (hpt_comp uQ vQ hR hu_m hv_m hu_b hv_b huv_b kp.q kp.hq₁ kp.hq₂ bq₁ bq₂ rfl rfl)))
            (Real.rpow_nonneg ht.le kp.β)
      _ = _ := hbeta_int bq₁ bq₂ kp.β kp.hbq₁_lt kp.hbq₂_lt
          (by
            have h1 := kp.hbal₁; dsimp [bq₁, Q] at h1 ⊢
            have hbq1_eq : (↑(homDimNat n) / 2) * (1 / (kp.q / p₁) - 1 / kp.q) =
                ↑(homDimNat n) * (p₁ - 1) / (2 * kp.q) := by
              field_simp [hq_pos.ne', (zero_lt_one.trans kp.hp₁_one).ne']
            linarith)
          (by
            have h2 := kp.hbal₂; dsimp [bq₂, Q] at h2 ⊢
            have hbq2_eq : (↑(homDimNat n) / 2) * (1 / (kp.q / p₂) - 1 / kp.q) =
                ↑(homDimNat n) * (p₂ - 1) / (2 * kp.q) := by
              field_simp [hq_pos.ne', (zero_lt_one.trans kp.hp₂_one).ne']
            linarith)
      _ ≤ katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (δ ^ (p₁ - 1) + δ ^ (p₂ - 1)) * R := by
          rw [hCop_eq]
          refine mul_le_mul_of_nonneg_right ?_ hR
          have hδ1 : 0 ≤ δ ^ (p₁ - 1) := Real.rpow_nonneg hδ _
          have hδ2 : 0 ≤ δ ^ (p₂ - 1) := Real.rpow_nonneg hδ _
          calc D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) * δ ^ (p₁ - 1) +
                D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) * δ ^ (p₂ - 1)
              ≤ (D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) +
                    D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) + 1) *
                  δ ^ (p₁ - 1) +
                (D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) +
                    D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) + 1) *
                  δ ^ (p₂ - 1) :=
                add_le_add (mul_le_mul_of_nonneg_right (by linarith) hδ1)
                  (mul_le_mul_of_nonneg_right (by linarith) hδ2)
            _ = _ := by ring
  · have hproj_qsc :
        ((∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s) -
          (∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s)).toLpQsc =
        ∫ s in Ioo 0 t,
          (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s -
            katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s).toLpQsc := by
      rw [← integral_sub hiu hiv]
      exact ((KatoFiber.projQsc n kp.q qsc).integral_comp_comm (hiu.sub hiv)).symm
    rw [hproj_qsc]
    calc ‖∫ s in Ioo 0 t,
          (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s -
            katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp vQ t s).toLpQsc‖
        ≤ t ^ (0 : ℝ) * ∫ s in Ioo 0 t, _ := by
          rw [Real.rpow_zero, one_mul]
          exact norm_integral_le_of_norm_le (hint_dom_pair R kp.a₁ kp.a₂ kp.ha₁_lt kp.ha₂_lt)
            (ae_restrict_of_forall_mem measurableSet_Ioo
              (hpt_comp uQ vQ hR hu_m hv_m hu_b hv_b huv_b qsc kp.hqsc₁ kp.hqsc₂
                kp.a₁ kp.a₂ ha₁_alt ha₂_alt))
      _ = _ := hbeta_int kp.a₁ kp.a₂ 0 kp.ha₁_lt kp.ha₂_lt (by linarith [kp.hbal_a₁])
          (by linarith [kp.hbal_a₂])
      _ ≤ katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (δ ^ (p₁ - 1) + δ ^ (p₂ - 1)) * R := by
          rw [hCop_eq]
          refine mul_le_mul_of_nonneg_right ?_ hR
          have hδ1 : 0 ≤ δ ^ (p₁ - 1) := Real.rpow_nonneg hδ _
          have hδ2 : 0 ≤ δ ^ (p₂ - 1) := Real.rpow_nonneg hδ _
          calc D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) * δ ^ (p₁ - 1) +
                D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) * δ ^ (p₂ - 1)
              ≤ (D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) +
                    D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) + 1) *
                  δ ^ (p₁ - 1) +
                (D * C_nl * ProbabilityTheory.beta (1 - bq₁) (2 - γ - kp.β * p₁) +
                    D * C_nl * ProbabilityTheory.beta (1 - kp.a₁) (2 - γ - kp.β * p₁) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - bq₂) (1 - kp.β * p₂) +
                    D * (2 * c₂) * ProbabilityTheory.beta (1 - kp.a₂) (1 - kp.β * p₂) + 1) *
                  δ ^ (p₂ - 1) :=
                add_le_add (mul_le_mul_of_nonneg_right (by linarith) hδ1)
                  (mul_le_mul_of_nonneg_right (by linarith) hδ2)
            _ = _ := by ring

theorem freeHeatKatoFiber_bounds (hn : 1 ≤ n) {γ p₁ : ℝ} (hγ₂ : γ < 2) (kp : KatoParams n γ p₁)
    (u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n))) {t : ℝ} (ht : 0 < t) :
    t ^ kp.β * ‖(freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t).toLpQ‖ ≤
      katoDispConst n hn * ‖u₀‖ ∧
    ‖(freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t).toLpQsc‖ ≤
      katoDispConst n hn * ‖u₀‖ := by
  let qsc := qScaled n γ p₁ (p2Tilde γ p₁)
  refine ⟨?_, by
    rw [freeHeatKatoFiber_toLpQsc]
    simpa using norm_heisenbergHeatSemigroupToLp_le hn kp.hqsc_one.le le_rfl ht u₀⟩
  have hb := norm_heisenbergHeatSemigroupToLp_le hn kp.hqsc_one.le kp.hqsc_lt_q.le ht u₀
  simp only [freeHeatKatoFiber_toLpQ] at hb ⊢
  have hQ : 0 < (homDimNat n : ℝ) := by
    change 0 < ((2 * n + 2 : ℕ) : ℝ); positivity
  have hq_pos : 0 < kp.q := (zero_lt_one.trans kp.hqsc_one).trans kp.hqsc_lt_q
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr kp.hp₁_one
  have h2γ : 0 < 2 - γ := sub_pos.mpr hγ₂
  have hqsc_eq : qsc = (homDimNat n : ℝ) * (p₁ - 1) / (2 * (2 - γ)) := qScaled_of_ge le_rfl
  have hexp : t ^ kp.β * t ^ (-((homDimNat n : ℝ) / 2) * (1 / qsc - 1 / kp.q)) = 1 := by
    rw [← Real.rpow_add ht]
    have hzero : kp.β + -((homDimNat n : ℝ) / 2) * (1 / qsc - 1 / kp.q) = 0 := by
      have hbal := kp.hbal₁
      rw [hqsc_eq]
      field_simp [hQ.ne', hp₁_sub.ne', h2γ.ne', hq_pos.ne'] at hbal ⊢
      linarith
    rw [hzero, Real.rpow_zero]
  calc t ^ kp.β * ‖heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t u₀‖
      ≤ katoDispConst n hn * ‖u₀‖ *
          (t ^ kp.β * t ^ (-((homDimNat n : ℝ) / 2) * (1 / qsc - 1 / kp.q))) := by
        nlinarith [Real.rpow_nonneg ht.le kp.β]
    _ = katoDispConst n hn * ‖u₀‖ := by rw [hexp, mul_one]

theorem stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod (hn : 1 ≤ n)
    {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (hp : 1 ≤ p) (hpr : p ≤ r)
    {M : ℝ → Lp ℝ (ENNReal.ofReal p) volume} (hM : StronglyMeasurable M) :
    StronglyMeasurable
      (fun q : ℝ × ℝ ↦ if q.2 < q.1 then
        heisenbergHeatSemigroupToLp hn hp hpr (q.1 - q.2) (M q.2) else 0) := by
  classical
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let T := heisenbergHeatSemigroupToLp hn hp hpr
  let Sem := heisenbergHeatSemigroupLp n hn (ENNReal.ofReal r)
  have hsemi : ∀ (c : Lp ℝ (ENNReal.ofReal p) volume) {r₀ h₀ : ℝ},
      0 < r₀ → 0 < h₀ → T (r₀ + h₀) c = Sem r₀ (T h₀ c) := by
    intro c r₀ h₀ hr₀ hh₀
    apply Lp.ext
    filter_upwards [coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr (add_pos hr₀ hh₀) c,
      coeFn_heisenbergHeatSemigroupLp hn r₀ (T h₀ c),
      ae_of_all _ (heisenbergHeatSemigroup_congr_ae_of_pos hr₀
        (coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr hh₀ c))] with η h1 h2 h3
    rw [h1, h2, h3, heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp hn hp_enn
      (Lp.memLp c) hr₀.le hh₀.le η]
  have hcont_pos : ∀ (c : Lp ℝ (ENNReal.ofReal p) volume) {ε₀ : ℝ}, 0 < ε₀ →
      Continuous (fun z : ℝ ↦ T (max z ε₀) c) := by
    intro c ε₀ hε₀
    have heq : (fun z : ℝ ↦ T (max z ε₀) c) =
        fun z : ℝ ↦ Sem (max z ε₀ - ε₀ / 2) (T (ε₀ / 2) c) := by
      funext z
      have hpos : 0 < max z ε₀ - ε₀ / 2 := by linarith [le_max_right z ε₀, half_pos hε₀]
      conv_lhs => rw [show max z ε₀ = (max z ε₀ - ε₀ / 2) + ε₀ / 2 by ring]
      exact hsemi c hpos (half_pos hε₀)
    rw [heq]
    exact (continuous_heisenbergHeatSemigroupLp hn ENNReal.ofReal_ne_top (T (ε₀ / 2) c)).comp
      ((continuous_id.max continuous_const).sub continuous_const)
  have hsm_const : ∀ c : Lp ℝ (ENNReal.ofReal p) volume,
      StronglyMeasurable (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) c else 0) := by
    intro c
    let g : ℕ → ℝ × ℝ → Lp ℝ (ENNReal.ofReal r) volume := fun m q ↦
      min (1 : ℝ) (max 0 (((m : ℝ) + 1) * (q.1 - q.2))) •
        T (max (q.1 - q.2) (1 / ((m : ℝ) + 1))) c
    have hg_sm : ∀ m : ℕ, StronglyMeasurable (g m) := fun m ↦
      (((continuous_const.min (continuous_const.max
        (continuous_const.mul (continuous_fst.sub continuous_snd)))).smul
        ((hcont_pos c (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).comp
          (continuous_fst.sub continuous_snd)))).stronglyMeasurable
    refine stronglyMeasurable_of_tendsto atTop hg_sm (tendsto_pi_nhds.mpr fun q ↦ ?_)
    by_cases hq : q.2 < q.1
    · simp only [hq, ↓reduceIte]
      have hts : 0 < q.1 - q.2 := sub_pos.mpr hq
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (q.1 - q.2))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
      have hm1 : (1 : ℝ) < ((m : ℝ) + 1) * (q.1 - q.2) := by
        have hlt : 1 / (q.1 - q.2) < (m : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
        exact (div_lt_iff₀ hts).mp hlt
      have hmin : min (1 : ℝ) (max 0 (((m : ℝ) + 1) * (q.1 - q.2))) = 1 :=
        min_eq_left (le_max_of_le_right hm1.le)
      have hmax : max (q.1 - q.2) (1 / ((m : ℝ) + 1)) = q.1 - q.2 :=
        max_eq_left ((div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
          (by linarith [mul_comm ((m : ℝ) + 1) (q.1 - q.2)]))
      dsimp only [g]
      rw [hmin, hmax, one_smul]
    · simp only [hq, ↓reduceIte]
      have heq0 : ∀ m : ℕ, g m q = 0 := fun m ↦ by
        have hm0 : ((m : ℝ) + 1) * (q.1 - q.2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (not_lt.mp hq))
        simp [g, max_eq_left hm0]
      simp_rw [heq0]; exact tendsto_const_nhds
  have happrox : ∀ k : ℕ,
      StronglyMeasurable
        (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) (hM.approx k q.2) else 0) := by
    intro k; induction hM.approx k using SimpleFunc.induction with
    | @const c s₀ hs₀ =>
      have heq : (fun q : ℝ × ℝ ↦ if q.2 < q.1 then
          T (q.1 - q.2)
            ((SimpleFunc.piecewise s₀ hs₀ (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) q.2)
          else 0) =
          (Prod.snd ⁻¹' s₀).piecewise (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) c else 0)
            (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) 0 else 0) := by
        funext q; by_cases hq : q.2 ∈ s₀ <;> simp [hq]
      rw [heq]; exact (hsm_const c).piecewise (measurable_snd hs₀) (hsm_const 0)
    | @add f₁ f₂ _ ih₁ ih₂ =>
      have heq : (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) ((f₁ + f₂) q.2) else 0) =
          (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) (f₁ q.2) else 0) +
          (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) (f₂ q.2) else 0) := by
        funext q; simp only [add_apply, Pi.add_apply]
        by_cases hq : q.2 < q.1
        · simp only [hq, ↓reduceIte]
          exact heisenbergHeatSemigroupToLp_add hn hp hpr (sub_pos.mpr hq) (f₁ q.2) (f₂ q.2)
        · simp only [hq, ↓reduceIte, add_zero]
      rw [heq]; exact ih₁.add ih₂
  refine stronglyMeasurable_of_tendsto atTop happrox (tendsto_pi_nhds.mpr fun q ↦ ?_)
  by_cases hq : q.2 < q.1
  · simp only [hq, ↓reduceIte]; rw [tendsto_iff_norm_sub_tendsto_zero]
    have hts : 0 < q.1 - q.2 := sub_pos.mpr hq
    have hlim := Tendsto.const_mul
      (katoDispConst n hn * (q.1 - q.2) ^ (-((homDimNat n : ℝ) / 2) * (1 / p - 1 / r)))
      (tendsto_iff_norm_sub_tendsto_zero.mp (hM.tendsto_approx q.2))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [heisenbergHeatSemigroupToLp_sub hn hp hpr hts]
    exact norm_heisenbergHeatSemigroupToLp_le hn hp hpr hts _
  · simp only [hq, ↓reduceIte]; exact tendsto_const_nhds

/-- Zero-extension of the $L^q$-valued component of a Kato-space function outside $S$. -/
noncomputable def katoToQExt {S : Set ℝ} {n : ℕ} {q qsc β : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)]
    (u : KatoSpaceOn S n q qsc β) (s : ℝ) :
    Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)) := by
  classical
  exact if hs : s ∈ S then (u.toFun ⟨s, hs⟩).toLpQ else 0

theorem katoToQExt_of_mem {S : Set ℝ} {n : ℕ} {q qsc β : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)]
    (u : KatoSpaceOn S n q qsc β) {s : ℝ} (hs : s ∈ S) :
    katoToQExt u s = (u.toFun ⟨s, hs⟩).toLpQ := by
  classical
  simp [katoToQExt, hs]

theorem katoToQExt_aestronglyMeasurable {S : Set ℝ} {n : ℕ} {q qsc β : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal qsc)]
    (hS_meas : MeasurableSet S) (u : KatoSpaceOn S n q qsc β) :
    AEStronglyMeasurable (katoToQExt u) (volume.restrict S) := by
  classical
  exact ((KatoFiber.projQ n q qsc).continuous.comp_aestronglyMeasurable
    u.aestronglyMeasurable').congr (ae_restrict_of_forall_mem hS_meas fun s hs ↦ by
      simp [katoToQExt, hs])

/-- Weighted Kato Duhamel self-map $\Phi$ on `KatoSpaceOn S n kp.q qsc kp.β` for general
power-Lipschitz nonlinearities $f, g$ (`FK22072025.tex`, `\eqref{estiH}` and Remark 1.1(c)). -/
noncomputable def katoDuhamelMapGeneral (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    {S : Set ℝ} (hS_sub : S ⊆ Ioi 0) (hS_ioo : ∀ t ∈ S, Ioo 0 t ⊆ S) (hS_meas : MeasurableSet S)
    (u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n)))
    (u : KatoSpaceOn S n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) kp.β) :
    KatoSpaceOn S n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) kp.β where
  toFun := fun t ↦ freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1 +
    ∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp (katoToQExt u) t.1 s
  aestronglyMeasurable' := by
    classical
    let p₂ := p2Tilde γ p₁; let qsc := qScaled n γ p₁ p₂
    have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₁)) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₁_div⟩
    have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₂)) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₂_div⟩
    let uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) volume := katoToQExt u
    have huQ_m : AEStronglyMeasurable uQ (volume.restrict S) :=
      katoToQExt_aestronglyMeasurable hS_meas u
    have hfree_meas :
        AEStronglyMeasurable (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀)
          (volume.restrict S) := by
      have hfst : StronglyMeasurable fun x : ℝ ↦
          if 0 < x then heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le x u₀
          else 0 := by
        have heq : (fun x : ℝ ↦
              if 0 < x then heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le x u₀
              else 0) =
            ((fun q : ℝ × ℝ ↦ if q.2 < q.1 then
              heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le (q.1 - q.2) u₀
              else 0) ∘ fun a : ℝ ↦ (id a, (0 : ℝ))) :=
          funext fun x ↦ by simp [sub_zero]
        rw [heq]
        exact (stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn kp.hqsc_one.le
          kp.hqsc_lt_q.le (stronglyMeasurable_const (b := u₀))).comp_measurable
          (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
      have hsnd : StronglyMeasurable fun x : ℝ ↦
          if 0 < x then heisenbergHeatSemigroupToLp hn kp.hqsc_one.le le_rfl x u₀ else 0 := by
        have heq : (fun x : ℝ ↦
              if 0 < x then heisenbergHeatSemigroupToLp hn kp.hqsc_one.le le_rfl x u₀ else 0) =
            ((fun q : ℝ × ℝ ↦ if q.2 < q.1 then
              heisenbergHeatSemigroupToLp hn kp.hqsc_one.le le_rfl (q.1 - q.2) u₀ else 0) ∘
              fun a : ℝ ↦ (id a, (0 : ℝ))) :=
          funext fun x ↦ by simp [sub_zero]
        rw [heq]
        exact (stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn kp.hqsc_one.le le_rfl
          (stronglyMeasurable_const (b := u₀))).comp_measurable
          (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
      have hpair : StronglyMeasurable (fun x : ℝ ↦ freeHeatKatoFiber hn kp.hqsc_one.le
          kp.hqsc_lt_q.le u₀ (if 0 < x then x else 0)) := by
        have hpair_val : StronglyMeasurable
            (fun x : ℝ ↦ (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le
              u₀ (if 0 < x then x else 0)).1) := by
          have heq : (fun x : ℝ ↦ (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le
              u₀ (if 0 < x then x else 0)).1) =
              fun x : ℝ ↦
                (if 0 < x then heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le x u₀
                  else 0,
                 if 0 < x then heisenbergHeatSemigroupToLp hn kp.hqsc_one.le le_rfl x u₀
                   else 0) := by
            funext x
            apply Prod.ext
            · by_cases hx : 0 < x
              · simp only [hx, ↓reduceIte]
                exact freeHeatKatoFiber_toLpQ hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ x
              · simp only [hx, ↓reduceIte]
                exact (freeHeatKatoFiber_toLpQ hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ 0).trans
                  (heisenbergHeatSemigroupToLp_of_nonpos hn kp.hqsc_one.le kp.hqsc_lt_q.le
                    le_rfl u₀)
            · by_cases hx : 0 < x
              · simp only [hx, ↓reduceIte]
                exact freeHeatKatoFiber_toLpQsc hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ x
              · simp only [hx, ↓reduceIte]
                exact (freeHeatKatoFiber_toLpQsc hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ 0).trans
                  (heisenbergHeatSemigroupToLp_of_nonpos hn kp.hqsc_one.le le_rfl le_rfl u₀)
          rw [heq]
          exact hfst.prodMk hsnd
        exact (Embedding.comp_stronglyMeasurable_iff
          (Topology.IsEmbedding.subtypeVal (p := fun p ↦ p ∈ katoFiberSubmodule n kp.q qsc))).mp
          hpair_val
      exact hpair.aestronglyMeasurable.congr (ae_restrict_of_forall_mem hS_meas fun t ht ↦ by
        dsimp only
        split_ifs with ht0
        · rfl
        · exact (ht0 (hS_sub ht)).elim)
    have hint_meas : AEStronglyMeasurable
        (fun t : ℝ ↦
          if t ∈ S then ∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s
          else 0)
        (volume.restrict S) := by
      have hnl_m := aestronglyMeasurable_katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ
        hS_sub hS_ioo hS_meas huQ_m
      have hloc_m :=
        (continuous_nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le
          hg₀).comp_aestronglyMeasurable huQ_m
      let nl' := hnl_m.mk _; let loc' := hloc_m.mk _
      let G : ℝ × ℝ → KatoFiber n kp.q qsc := fun p ↦
        mkKatoDuhamelFiber hn kp p.1 p.2
          (if p.2 < p.1 then nl' p.2 else 0) (if p.2 < p.1 then loc' p.2 else 0)
      have hG_sm : StronglyMeasurable G := by
        have h1 := stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn kp.hq₁_div kp.hq₁
          hnl_m.stronglyMeasurable_mk
        have h2 := stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn kp.hq₂_div kp.hq₂
          hloc_m.stronglyMeasurable_mk
        have h3 := stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn kp.hq₁_div kp.hqsc₁
          hnl_m.stronglyMeasurable_mk
        have h4 := stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn kp.hq₂_div kp.hqsc₂
          hloc_m.stronglyMeasurable_mk
        have hG_eq : ∀ p : ℝ × ℝ, (G p).1 =
            ((if p.2 < p.1 then
                heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (p.1 - p.2) (nl' p.2) else 0) +
              (if p.2 < p.1 then
                heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (p.1 - p.2) (loc' p.2) else 0),
             (if p.2 < p.1 then
                heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hqsc₁ (p.1 - p.2) (nl' p.2) else 0) +
              (if p.2 < p.1 then
                heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hqsc₂ (p.1 - p.2) (loc' p.2)
                  else 0)) := by
          intro p
          apply Prod.ext
          · change (G p).toLpQ = _
            dsimp only [G, mkKatoDuhamelFiber]
            rw [KatoFiber.toLpQ_mk]
            by_cases h : p.2 < p.1
            · simp only [h, ↓reduceIte]
            · have hle : p.1 - p.2 ≤ 0 := sub_nonpos.mpr (not_lt.mp h)
              simp only [h, ↓reduceIte,
                heisenbergHeatSemigroupToLp_of_nonpos hn _ _ hle, add_zero]
          · change (G p).toLpQsc = _
            dsimp only [G, mkKatoDuhamelFiber]
            rw [KatoFiber.toLpQsc_mk]
            by_cases h : p.2 < p.1
            · simp only [h, ↓reduceIte]
            · have hle : p.1 - p.2 ≤ 0 := sub_nonpos.mpr (not_lt.mp h)
              simp only [h, ↓reduceIte,
                heisenbergHeatSemigroupToLp_of_nonpos hn _ _ hle, add_zero]
        have hG_val : StronglyMeasurable (fun p : ℝ × ℝ ↦ (G p).1) := by
          rw [funext hG_eq]
          exact (h1.add h2).prodMk (h3.add h4)
        exact (Embedding.comp_stronglyMeasurable_iff
          (Topology.IsEmbedding.subtypeVal (p := fun p ↦ p ∈ katoFiberSubmodule n kp.q qsc))).mp
          hG_val
      have hG_ite_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ if p.2 ∈ S then G p else 0) :=
        StronglyMeasurable.ite (measurable_snd hS_meas) hG_sm stronglyMeasurable_const
      refine (hG_ite_sm.integral_prod_right'
        (ν := (volume : Measure ℝ))).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem hS_meas fun t ht ↦ ?_)
      simp only [ht, ↓reduceIte]
      have hset : S ∩ Iio t = Ioo 0 t :=
        Subset.antisymm (fun _ hτ ↦ ⟨hS_sub hτ.1, hτ.2⟩) (fun _ hτ ↦ ⟨hS_ioo t ht hτ, hτ.2⟩)
      have hcongr : ∫ s in Ioo 0 t, G (t, s) =
          ∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s := by
        refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset (hS_ioo t ht) hnl_m.ae_eq_mk,
          ae_restrict_of_ae_restrict_of_subset (hS_ioo t ht) hloc_m.ae_eq_mk] with s hs h1 h2
        dsimp [G, katoDuhamelIntegrandGeneral, nl', loc']; simp [hs.2, h1, h2]
      rw [← hcongr, ← hset, ← integral_indicator (hS_meas.inter measurableSet_Iio)]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ S
      · by_cases hst : s < t
        · have hm : s ∈ S ∩ Iio t := ⟨hs, hst⟩
          simp [hs, hm]
        · have hm : s ∉ S ∩ Iio t := fun h ↦ hst h.2
          rw [Set.indicator_apply]
          simp only [hs, hm, ↓reduceIte]
          have hle : t - s ≤ 0 := sub_nonpos.mpr (not_lt.mp hst)
          apply KatoFiber.ext
          · dsimp only [G, mkKatoDuhamelFiber]
            rw [KatoFiber.toLpQ_mk]
            simp only [hst, ↓reduceIte,
              heisenbergHeatSemigroupToLp_of_nonpos hn _ _ hle, add_zero]
            rfl
          · dsimp only [G, mkKatoDuhamelFiber]
            rw [KatoFiber.toLpQsc_mk]
            simp only [hst, ↓reduceIte,
              heisenbergHeatSemigroupToLp_of_nonpos hn _ _ hle, add_zero]
            rfl
      · have hm : s ∉ S ∩ Iio t := fun h ↦ hs h.1
        simp [hs, hm]
    exact (hfree_meas.add hint_meas).congr
      (ae_restrict_of_forall_mem hS_meas fun t ht ↦ by simp [ht, uQ])
  bdd_q := by
    let p₂ := p2Tilde γ p₁
    have hγ₂ : γ < 2 := by linarith only [hγ₁]
    let Mu₀ : ℝ := Classical.choose u.bdd_q
    have hMu₀ : 0 ≤ Mu₀ := (Classical.choose_spec u.bdd_q).1
    have hbu₀ : ∀ t : S, (t : ℝ) ^ kp.β * ‖(u.toFun t).toLpQ‖ ≤ Mu₀ :=
      (Classical.choose_spec u.bdd_q).2
    let η₀ := katoDispConst n hn * ‖u₀‖
    have hη₀ : 0 ≤ η₀ := by have := katoDispConst_pos n hn; positivity
    let B_int : ℝ :=
      katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (Mu₀ ^ (p₁ - 1) + Mu₀ ^ (p₂ - 1)) * Mu₀
    have hB_int : 0 ≤ B_int := by
      have := katoOpConstGeneral_pos hn hf.1 hg.1 hγ₁ kp; dsimp [B_int]; positivity
    have huQ_m : AEStronglyMeasurable (katoToQExt u) (volume.restrict S) :=
      katoToQExt_aestronglyMeasurable hS_meas u
    refine ⟨η₀ + B_int, add_nonneg hη₀ hB_int, fun t ↦ ?_⟩
    have hsub := hS_ioo t.1 t.2
    obtain ⟨_, -, hq_le, _⟩ := katoDuhamelGeneral_integrand_and_bounds hn hf hf₀ hg hg₀ hγ₁ kp
      hMu₀ hMu₀ (hS_sub t.2)
      (huQ_m.mono_measure (Measure.restrict_mono hsub le_rfl))
      (vQ := (0 : ℝ → Lp ℝ (ENNReal.ofReal kp.q) volume)) aestronglyMeasurable_const
      (fun s hs ↦ by rw [katoToQExt_of_mem u (hsub hs)]; exact hbu₀ ⟨s, hsub hs⟩)
      (fun _ _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, hMu₀])
      (fun s hs ↦ by
        rw [katoToQExt_of_mem u (hsub hs), Pi.zero_apply, sub_zero]
        exact hbu₀ ⟨s, hsub hs⟩)
    rw [setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
        katoDuhamelIntegrandGeneral_zero hn hf hf₀ hg hg₀ kp t.1 s, sub_zero] at hq_le
    have hadd : (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1 +
        ∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
          (katoToQExt u) t.1 s).toLpQ =
        (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1).toLpQ +
        (∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
          (katoToQExt u) t.1 s).toLpQ := rfl
    have hfree := (freeHeatKatoFiber_bounds hn hγ₂ kp u₀ (hS_sub t.2)).1
    calc (t : ℝ) ^ kp.β *
          ‖(freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1 +
              ∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
                (katoToQExt u) t.1 s).toLpQ‖
        = (t : ℝ) ^ kp.β *
          ‖(freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1).toLpQ +
            (∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
              (katoToQExt u) t.1 s).toLpQ‖ := by rw [hadd]
      _ ≤ (t : ℝ) ^ kp.β *
          (‖(freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1).toLpQ‖ +
            ‖(∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
              (katoToQExt u) t.1 s).toLpQ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (hS_sub t.2).le _)
      _ = (t : ℝ) ^ kp.β * ‖(freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1).toLpQ‖ +
          (t : ℝ) ^ kp.β * ‖(∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
            (katoToQExt u) t.1 s).toLpQ‖ := mul_add _ _ _
      _ ≤ η₀ + B_int := add_le_add hfree hq_le
  bdd_qsc := by
    let p₂ := p2Tilde γ p₁
    have hγ₂ : γ < 2 := by linarith only [hγ₁]
    let Mu₀ : ℝ := Classical.choose u.bdd_q
    have hMu₀ : 0 ≤ Mu₀ := (Classical.choose_spec u.bdd_q).1
    have hbu₀ : ∀ t : S, (t : ℝ) ^ kp.β * ‖(u.toFun t).toLpQ‖ ≤ Mu₀ :=
      (Classical.choose_spec u.bdd_q).2
    let η₀ := katoDispConst n hn * ‖u₀‖
    have hη₀ : 0 ≤ η₀ := by have := katoDispConst_pos n hn; positivity
    let B_int : ℝ :=
      katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (Mu₀ ^ (p₁ - 1) + Mu₀ ^ (p₂ - 1)) * Mu₀
    have hB_int : 0 ≤ B_int := by
      have := katoOpConstGeneral_pos hn hf.1 hg.1 hγ₁ kp; dsimp [B_int]; positivity
    have huQ_m : AEStronglyMeasurable (katoToQExt u) (volume.restrict S) :=
      katoToQExt_aestronglyMeasurable hS_meas u
    refine ⟨η₀ + B_int, add_nonneg hη₀ hB_int, fun t ↦ ?_⟩
    have hsub := hS_ioo t.1 t.2
    obtain ⟨_, -, _, hqsc_le⟩ := katoDuhamelGeneral_integrand_and_bounds hn hf hf₀ hg hg₀ hγ₁ kp
      hMu₀ hMu₀ (hS_sub t.2)
      (huQ_m.mono_measure (Measure.restrict_mono hsub le_rfl))
      (vQ := (0 : ℝ → Lp ℝ (ENNReal.ofReal kp.q) volume)) aestronglyMeasurable_const
      (fun s hs ↦ by rw [katoToQExt_of_mem u (hsub hs)]; exact hbu₀ ⟨s, hsub hs⟩)
      (fun _ _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, hMu₀])
      (fun s hs ↦ by
        rw [katoToQExt_of_mem u (hsub hs), Pi.zero_apply, sub_zero]
        exact hbu₀ ⟨s, hsub hs⟩)
    rw [setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
        katoDuhamelIntegrandGeneral_zero hn hf hf₀ hg hg₀ kp t.1 s, sub_zero] at hqsc_le
    have hadd : (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1 +
        ∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
          (katoToQExt u) t.1 s).toLpQsc =
        (freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1).toLpQsc +
        (∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
          (katoToQExt u) t.1 s).toLpQsc := rfl
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add
      (freeHeatKatoFiber_bounds hn hγ₂ kp u₀ (hS_sub t.2)).2 hqsc_le)

@[simp, grind =] theorem katoDuhamelMapGeneral_toFun (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    {S : Set ℝ} (hS_sub : S ⊆ Ioi 0) (hS_ioo : ∀ t ∈ S, Ioo 0 t ⊆ S) (hS_meas : MeasurableSet S)
    (u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n)))
    (u : KatoSpaceOn S n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) kp.β) (t : S) :
    (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t =
      freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1 +
        ∫ s in Ioo 0 t.1, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp
          (katoToQExt u) t.1 s := by
  unfold katoDuhamelMapGeneral; rfl

/-- Pure-power Kato Duhamel self-map. -/
noncomputable abbrev katoDuhamelMap (hn : 1 ≤ n) {γ p₁ : ℝ} (hγ₁ : γ < 1)
    (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    {S : Set ℝ} (hS_sub : S ⊆ Ioi 0) (hS_ioo : ∀ t ∈ S, Ioo 0 t ⊆ S) (hS_meas : MeasurableSet S)
    (u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n)))
    (u : KatoSpaceOn S n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) kp.β) :
    KatoSpaceOn S n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) kp.β :=
  katoDuhamelMapGeneral hn (isPowerLipschitz_signedPower kp.hp₁_one) (signedPower_zero p₁)
    (isPowerLipschitz_signedPower kp.hp₂_one) (signedPower_zero (p2Tilde γ p₁)) hγ₁ kp
    hS_sub hS_ioo hS_meas u₀ u

theorem katoDuhamelMapGeneral_sub_bounds (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    {S : Set ℝ} (hS_sub : S ⊆ Ioi 0) (hS_ioo : ∀ t ∈ S, Ioo 0 t ⊆ S) (hS_meas : MeasurableSet S)
    (u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n)))
    {δ η R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {u v : KatoSpaceOn S n kp.q (qScaled n γ p₁ (p2Tilde γ p₁)) kp.β}
    (hu : u ∈ KatoSpaceOn.katoBallOn (S := S) (n := n) (q := kp.q)
      (qsc := qScaled n γ p₁ (p2Tilde γ p₁)) (β := kp.β) δ η)
    (hv : v ∈ KatoSpaceOn.katoBallOn (S := S) (n := n) (q := kp.q)
      (qsc := qScaled n γ p₁ (p2Tilde γ p₁)) (β := kp.β) δ η)
    (huv : ∀ t : S, (t : ℝ) ^ kp.β * ‖(u.toFun t - v.toFun t).toLpQ‖ ≤ R) (t : S) :
    let p₂ := p2Tilde γ p₁
    (t : ℝ) ^ kp.β *
        ‖((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t -
      (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ v).toFun t).toLpQ‖ ≤
      katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (δ ^ (p₁ - 1) + δ ^ (p₂ - 1)) * R ∧
    ‖((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t -
        (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ v).toFun
          t).toLpQsc‖ ≤
      katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp * (δ ^ (p₁ - 1) + δ ^ (p₂ - 1)) * R := by
  have hsub := hS_ioo t.1 t.2
  rw [katoDuhamelMapGeneral_toFun, katoDuhamelMapGeneral_toFun, add_sub_add_left_eq_sub]
  have huQ_m : AEStronglyMeasurable (katoToQExt u) (volume.restrict (Ioo 0 t.1)) :=
    (katoToQExt_aestronglyMeasurable hS_meas u).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hvQ_m : AEStronglyMeasurable (katoToQExt v) (volume.restrict (Ioo 0 t.1)) :=
    (katoToQExt_aestronglyMeasurable hS_meas v).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact (katoDuhamelGeneral_integrand_and_bounds hn hf hf₀ hg hg₀ hγ₁ kp hδ hR (hS_sub t.2)
    huQ_m hvQ_m
    (fun s hs ↦ by rw [katoToQExt_of_mem u (hsub hs)]; exact hu.1 ⟨s, hsub hs⟩)
    (fun s hs ↦ by rw [katoToQExt_of_mem v (hsub hs)]; exact hv.1 ⟨s, hsub hs⟩)
    (fun s hs ↦ by
      rw [katoToQExt_of_mem u (hsub hs), katoToQExt_of_mem v (hsub hs)]
      exact huv ⟨s, hsub hs⟩)).2.2

theorem mapsTo_katoDuhamelMapGeneral (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    {S : Set ℝ} (hS_sub : S ⊆ Ioi 0) (hS_ioo : ∀ t ∈ S, Ioo 0 t ⊆ S) (hS_meas : MeasurableSet S)
    (u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n)))
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hsmall : katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp *
      (δ ^ (p₁ - 1) + δ ^ (p2Tilde γ p₁ - 1)) ≤ 1 / 4)
    (hη_small : katoDispConst n hn * ‖u₀‖ + (1 / 4) * δ ≤ δ) :
    let qsc := qScaled n γ p₁ (p2Tilde γ p₁)
    MapsTo (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀)
      (KatoSpaceOn.katoBallOn (S := S) (n := n) (q := kp.q) (qsc := qsc) (β := kp.β)
        δ (katoDispConst n hn * ‖u₀‖))
      (KatoSpaceOn.katoBallOn (S := S) (n := n) (q := kp.q) (qsc := qsc) (β := kp.β)
        δ (katoDispConst n hn * ‖u₀‖)) := by
  intro qsc u hu
  have hγ₂ : γ < 2 := by linarith only [hγ₁]
  have hη_nn : 0 ≤ katoDispConst n hn * ‖u₀‖ :=
    mul_nonneg (katoDispConst_pos n hn).le (norm_nonneg _)
  have h0_val : ∀ t : S,
      (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun t =
      freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1 := fun t ↦ by
    rw [katoDuhamelMapGeneral_toFun]
    have hzero : katoToQExt (0 : KatoSpaceOn S n kp.q qsc kp.β) = 0 := funext fun s ↦ by
      classical
      dsimp [katoToQExt]
      split_ifs <;> rfl
    rw [hzero, setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
        katoDuhamelIntegrandGeneral_zero hn hf hf₀ hg hg₀ kp t.1 s, add_zero]
  have hb := fun t : S ↦ katoDuhamelMapGeneral_sub_bounds hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo
    hS_meas u₀ hδ.le hδ.le hu (KatoSpaceOn.zero_mem_katoBallOn hδ.le (by linarith))
    (fun s ↦ by simpa using (KatoSpaceOn.mem_katoBallOn_iff.mp hu).1 s) t
  rw [KatoSpaceOn.mem_katoBallOn_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hsum :
        ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun
          t).toLpQ =
        ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun
          t).toLpQ +
        ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t -
          (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun
            t).toLpQ :=
      congrArg KatoFiber.toLpQ (add_sub_cancel _ _).symm
    have htri := (congrArg norm hsum).le.trans (norm_add_le
      ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun t).toLpQ
      ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t -
        (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun t).toLpQ)
    rw [h0_val t] at htri
    have hmul := mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (hS_sub t.2).le kp.β)
    have hfree := (freeHeatKatoFiber_bounds hn hγ₂ kp u₀ (hS_sub t.2)).1
    have hdiff := (hb t).1.trans (mul_le_mul_of_nonneg_right hsmall hδ.le)
    rw [h0_val t] at hdiff
    linarith [mul_add ((t : ℝ) ^ kp.β)
      ‖(freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1).toLpQ‖
      ‖((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t -
        freeHeatKatoFiber hn kp.hqsc_one.le kp.hqsc_lt_q.le u₀ t.1).toLpQ‖]
  · have hsum :
        ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun
          t).toLpQsc =
        ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun
          t).toLpQsc +
        ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t -
          (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun
            t).toLpQsc :=
      congrArg KatoFiber.toLpQsc (add_sub_cancel _ _).symm
    have htri := (congrArg norm hsum).le.trans (norm_add_le
      ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun t).toLpQsc
      ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun t -
        (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ 0).toFun
          t).toLpQsc)
    rw [h0_val t] at htri
    have hfree := (freeHeatKatoFiber_bounds hn hγ₂ kp u₀ (hS_sub t.2)).2
    have hdiff := (hb t).2.trans (mul_le_mul_of_nonneg_right hsmall hδ.le)
    rw [h0_val t] at hdiff
    have : (1 / 4 : ℝ) * δ ≤ 1 := by linarith [hδ_le]
    linarith

theorem contractingWith_katoDuhamelMapGeneral (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    {S : Set ℝ} (hS_sub : S ⊆ Ioi 0) [Fact (S ⊆ Ioi 0)]
    (hS_ioo : ∀ t ∈ S, Ioo 0 t ⊆ S) (hS_meas : MeasurableSet S)
    (u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
      (volume : Measure (HeisenbergGroupN n)))
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hsmall : katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp *
      (δ ^ (p₁ - 1) + δ ^ (p2Tilde γ p₁ - 1)) ≤ 1 / 4)
    (hη_small : katoDispConst n hn * ‖u₀‖ + (1 / 4) * δ ≤ δ) :
    let qsc := qScaled n γ p₁ (p2Tilde γ p₁)
    let ball := KatoSpaceOn.katoBallOn (S := S) (n := n) (q := kp.q) (qsc := qsc) (β := kp.β)
      δ (katoDispConst n hn * ‖u₀‖)
    ContractingWith (1 / 2 : ℝ≥0)
      ((mapsTo_katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ hδ hδ_le
        hsmall hη_small).restrict
        (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀)
        ball ball) := by
  intro qsc ball
  refine ⟨by norm_num, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  rw [edist_dist, edist_dist, show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := fun t : S ↦ katoDuhamelMapGeneral_sub_bounds hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo
    hS_meas u₀ hδ.le (dist_nonneg (x := u) (y := v)) hu hv
    (fun s ↦ by
      change (s : ℝ) ^ kp.β * ‖(u.toFun s).toLpQ - (v.toFun s).toLpQ‖ ≤ dist u v
      rw [← dist_eq_norm]
      exact u.weighted_q_dist_le v s) t
  change dist (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u)
        (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ v) ≤
      1 / 2 * dist u v
  have h1_b : ∀ t : S,
      (t : ℝ) ^ kp.β *
        dist ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun
            t).toLpQ
          ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ v).toFun
            t).toLpQ ≤
        (1 / 4) * dist u v := by
    intro t
    rw [dist_eq_norm]
    exact (hb t).1.trans (mul_le_mul_of_nonneg_right hsmall dist_nonneg)
  have h2_b : ∀ t : S,
      dist ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u).toFun
          t).toLpQsc
        ((katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ v).toFun
          t).toLpQsc ≤
        (1 / 4) * dist u v := by
    intro t
    rw [dist_eq_norm]
    exact (hb t).2.trans (mul_le_mul_of_nonneg_right hsmall dist_nonneg)
  calc dist (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ u)
        (katoDuhamelMapGeneral hn hf hf₀ hg hg₀ hγ₁ kp hS_sub hS_ioo hS_meas u₀ v)
      ≤ (1 / 4) * dist u v + (1 / 4) * dist u v :=
        KatoSpaceOn.dist_le_of_bounds (by positivity) (by positivity) h1_b h2_b
    _ = 1 / 2 * dist u v := by ring

theorem exists_kato_contraction_params_general (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    {δ_max : ℝ} (hδ_max : 0 < δ_max) :
    ∃ δ > 0, δ ≤ δ_max ∧
      katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp *
        (δ ^ (p₁ - 1) + δ ^ (p2Tilde γ p₁ - 1)) ≤ 1 / 4 ∧
      ∃ ε₀ > 0, ∀ {u₀ : Lp ℝ (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))
        (volume : Measure (HeisenbergGroupN n))},
        ‖u₀‖ ≤ ε₀ → katoDispConst n hn * ‖u₀‖ + (1 / 4) * δ ≤ δ := by
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr kp.hp₁_one
  have hp₂_sub : 0 < p2Tilde γ p₁ - 1 := sub_pos.mpr kp.hp₂_one
  have hCop := katoOpConstGeneral_pos hn hc₁ hc₂ hγ₁ kp
  have hlim1 : Tendsto (fun x : ℝ ↦ x ^ (p₁ - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp₁_sub.ne'] using
      ((Real.continuous_rpow_const hp₁_sub.le).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun x : ℝ ↦ x ^ (p2Tilde γ p₁ - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp₂_sub.ne'] using
      ((Real.continuous_rpow_const hp₂_sub.le).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun x : ℝ ↦ katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp *
        (x ^ (p₁ - 1) + x ^ (p2Tilde γ p₁ - 1)))
      (𝓝[>] 0) (𝓝 0) := by simpa using tendsto_const_nhds.mul (hlim1.add hlim2)
  obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (1 / 4) (by norm_num)
  let δ := min δ_max (r / 2); have hδp : 0 < δ := lt_min hδ_max (half_pos hr)
  have hδ_lt_r : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδp]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  have hδ_le : katoOpConstGeneral hn (c₁ := c₁) (c₂ := c₂) kp *
      (δ ^ (p₁ - 1) + δ ^ (p2Tilde γ p₁ - 1)) ≤ 1 / 4 := by
    have h1 := (hball hδp hδ_lt_r).le
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans h1
  have hD := katoDispConst_pos n hn
  refine ⟨δ, hδp, min_le_left _ _, hδ_le,
    (3 * δ) / (4 * katoDispConst n hn), by positivity, fun {u₀} hu₀ ↦ ?_⟩
  have h1 : katoDispConst n hn * ‖u₀‖ ≤ (3 / 4) * δ :=
    (mul_le_mul_of_nonneg_left hu₀ hD.le).trans_eq (by field_simp [hD.ne'])
  linarith

end KatoDuhamel

end Papers.arxiv_2507_16411
