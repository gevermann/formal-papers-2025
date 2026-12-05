module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.BudgetConstraint
public import Papers.arxiv_2508_02596.ProportionalStrategy

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Finiteness, Non-Triviality, and Homogeneity of the Value Function (`arXiv:2508.02596`, §3.2)

Formalizes Proposition 3.2 (`\label{VfinitaOm}`, `\eqref{equa}`):
1. **Finiteness** (`valueDisutility_lt_top`): under `\eqref{eq:standing}`, the threshold
   $\kappa_0 := \frac{\rho}{\gamma - 1} + r + \frac{\lambda^2}{2\gamma}$ is strictly positive,
   and testing $c_t = \kappa X_t$, $\pi_t = \frac{\lambda}{\sigma\gamma} X_t$ with
   $\kappa \in (0, \kappa_0)$ gives $V(x) > -\infty$.
2. **Non-triviality** (`valueDisutility_pos`): $V(x) \neq 0$ for every $x > 0$, proved by
   contradiction from an approximating sequence $(c^{(n)}, \pi^{(n)}) \in \mathcal{A}(x)$ using
   Lemma 3.1 (`budget_constraint_stoppingTime`) at $\tau \equiv 1$ and Fatou's lemma.
3. **$(1 - \gamma)$-homogeneity** (`valueDisutility_smul`, `valueFunction_eq_power`):
   $V(\alpha x) = \alpha^{1 - \gamma} V(x)$ for $\alpha > 0$, yielding
   $$V(x) = a \frac{x^{1 - \gamma}}{1 - \gamma}$$
   with $a := -(1 - \gamma) V(1) \in (0, \infty)$.

## Main declarations

* `Papers.«arxiv-2508.02596».kappaThreshold`
* `Papers.«arxiv-2508.02596».kappaThreshold_pos`
* `Papers.«arxiv-2508.02596».valueDisutility_lt_top`
* `Papers.«arxiv-2508.02596».valueDisutility_pos`
* `Papers.«arxiv-2508.02596».valueDisutility_smul`
* `Papers.«arxiv-2508.02596».valueConstant`
* `Papers.«arxiv-2508.02596».valueConstant_pos`
* `Papers.«arxiv-2508.02596».valueFunction_eq_power`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.2):
  * Consumption threshold $\kappa_0$: `kappaThreshold`, `kappaThreshold_pos`.
  * Proposition 3.2 (`\label{VfinitaOm}`, `\eqref{equa}`):
    `valueDisutility_lt_top`, `valueDisutility_pos`, `valueDisutility_smul`,
    `valueConstant`, `valueConstant_pos`, `valueFunction_eq_power`.

## Formalization notes

* In `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, line 923), the
  consumption threshold is written with minus signs as
  $\kappa_0 := \frac{\rho}{\gamma - 1} - r - \frac{\lambda^2}{2\gamma}$, which can be negative
  under `\eqref{eq:standing}` (for example when $\rho = 0$ and $r > 0$). The exact threshold
  implied by `\eqref{eq:standing}` is
  $\kappa_0 := \frac{\rho}{\gamma - 1} + r + \frac{\lambda^2}{2\gamma} > 0$, formalized in
  `kappaThreshold`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section PrivateHelpers

private lemma exists_subseq_lintegral_le_half_pow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ≥0∞}
    (hlim : Tendsto (fun n ↦ ∫⁻ q, f n q ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, ∫⁻ q, f (φ k) q ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  have hex (k : ℕ) (M : ℕ) :
      ∃ n > M, ∫⁻ q, f n q ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hev := (hlim.eventually (gt_mem_nhds hpos)).and (eventually_gt_atTop M)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    exact ⟨n, hn2, hn1.le⟩
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0 0))
    (fun k prev ↦ Classical.choose (hex (k + 1) prev))
  have hstep_gt (k : ℕ) : step k < step (k + 1) :=
    (Classical.choose_spec (hex (k + 1) (step k))).1
  have hstep_le (k : ℕ) : ∫⁻ q, f (step k) q ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ k => exact (Classical.choose_spec (hex (k + 1) (step k))).2
  exact ⟨step, strictMono_nat_of_lt_succ hstep_gt, hstep_le⟩

private lemma tendsto_atTop_of_crraNegDisutility_tendsto_zero {γ : ℝ} (hγ : 1 < γ)
    {u : ℕ → ℝ} (hu : Tendsto (fun k ↦ crraNegDisutility γ (u k)) atTop (𝓝 0)) :
    Tendsto u atTop atTop := by
  have hγ1 : 0 < γ - 1 := by linarith
  have h1γ : 1 - γ < 0 := by linarith
  rw [tendsto_atTop]
  intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (B ^ (1 - γ) / (γ - 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with k hk
  have hnotle : ¬ u k ≤ 0 := by
    intro hle
    have htop : crraNegDisutility γ (u k) = ⊤ := ite_eq_left hle
    rw [htop] at hk
    exact not_top_lt hk
  push Not at hnotle
  rw [crraNegDisutility_of_pos hnotle,
    ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.rpow_pos_of_pos hB _) hγ1)] at hk
  have hrpow : (u k) ^ (1 - γ) < B ^ (1 - γ) := (div_lt_div_iff_of_pos_right hγ1).mp hk
  have hltB : B < u k := by
    by_contra hleB
    push Not at hleB
    have hge : B ^ (1 - γ) ≤ (u k) ^ (1 - γ) :=
      Real.rpow_le_rpow_of_nonpos hnotle hleB h1γ.le
    linarith
  exact (le_max_left M 1).trans hltB.le

end PrivateHelpers

/-! ### Threshold and finiteness of the value function -/

section ValueFunctionSection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Consumption threshold
`κ₀ := ρ / (γ - 1) + r + λ^2 / (2 γ) > 0`
derived from the standing finiteness condition `\eqref{eq:standing}` (Subsection 3.2). -/
def kappaThreshold (p : MertonParams) : ℝ :=
  p.ρ / (p.γ - 1) + p.r + p.lam ^ 2 / (2 * p.γ)

/-- Strict positivity `κ₀ > 0` under `MertonParams.hstanding` (Subsection 3.2). -/
theorem kappaThreshold_pos (p : MertonParams) : 0 < kappaThreshold p := by
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have hst : (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ)) < p.ρ := p.hstanding
  have hdiv : -(p.r + p.lam ^ 2 / (2 * p.γ)) < p.ρ / (p.γ - 1) := by
    rw [lt_div_iff₀ hγ1]
    linarith
  dsimp only [kappaThreshold]
  linarith [show -(p.r + p.lam ^ 2 / (2 * p.γ)) = -p.r - p.lam ^ 2 / (2 * p.γ) by ring]

/-- **Counterexample to the sign typo at `2025-07-31_FINAL2.tex:923`**: for the valid parameter
tuple `(r, σ, λ, ρ, γ) = (1, 1, 0, 0, 2)` satisfying `\eqref{eq:standing}`, the printed formula
`ρ / (γ - 1) - r - λ^2 / (2 γ)` equals `-1 < 0`, whereas the sharp threshold `kappaThreshold p`
equals `1 > 0`. -/
theorem kappaThreshold_erratum_counterexample :
    ∃ p : MertonParams,
      p.ρ / (p.γ - 1) - p.r - p.lam ^ 2 / (2 * p.γ) < 0 ∧
      0 < kappaThreshold p := by
  refine ⟨MertonParams.mk 1 1 1 0 2 (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [MertonParams.lam_def, marketRiskPremium_def]
    norm_num
  · dsimp only [kappaThreshold]
    rw [MertonParams.lam_def, marketRiskPremium_def]
    norm_num

/-- **Proposition 3.2, item 1 (Finiteness, `\label{VfinitaOm}`)**: for every `x > 0`,
`V(x) > -∞`, i.e. `valueDisutility < ⊤`. -/
theorem valueDisutility_lt_top {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x < ⊤ := by
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have hκ0 := kappaThreshold_pos p
  let κ : ℝ := kappaThreshold p / 2
  have hκ : 0 < κ := half_pos hκ0
  let π₀ : ℝ := p.lam / (p.σ * p.γ)
  have hadm := proportionalStrategy_isAdmissible hW hcW hWp p.r p.σ p.lam hx.le hκ.le π₀
  have hν : proportionalDecayRate p.r p.σ p.lam p.ρ p.γ κ π₀ < 0 := by
    have hstep1 : proportionalDecayRate p.r p.σ p.lam p.ρ p.γ κ π₀ =
        (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ) - κ) - p.ρ := by
      rw [proportionalDecayRate_def]
      dsimp only [π₀]
      field_simp [p.hσ.ne', hγ0.ne']
      ring
    have hstep2 : (1 - p.γ) * (p.r + p.lam ^ 2 / (2 * p.γ) - κ) - p.ρ =
        (p.γ - 1) * (κ - kappaThreshold p) := by
      dsimp only [kappaThreshold]
      field_simp [hγ1.ne']
      ring
    rw [hstep1, hstep2]
    exact mul_neg_of_pos_of_neg hγ1 (by dsimp only [κ]; linarith)
  have hobj := proportionalStrategy_objectiveDisutility_of_neg
    hW hcW hWp p.r p.σ p.lam p.ρ p.hγ hx hκ π₀ hν
  refine lt_of_le_of_lt ?_ (hobj ▸ ENNReal.ofReal_lt_top)
  rw [valueDisutility_def]
  exact iInf₂_le_of_le _ _ (iInf_le _ hadm)

/-- **Proposition 3.2, item 1 (Non-triviality, `\label{VfinitaOm}`)**: for every `x > 0`,
`V(x) ≠ 0`, i.e. `0 < valueDisutility`. -/
theorem valueDisutility_pos {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    0 < valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [pos_iff_ne_zero]
  intro hzero
  have hex_seq : ∀ n : ℕ, ∃ (c : ℝ≥0 → Ω → ℝ) (π : ℝ≥0 → Ω → ℝ),
      IsAdmissible ℱ W P p.r p.σ p.lam x c π ∧
        objectiveDisutility P p.ρ p.γ c ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x <
        ENNReal.ofReal (1 / (n + 1 : ℝ)) := hzero ▸ hpos
    rw [valueDisutility_def] at hlt
    obtain ⟨c, hc⟩ := iInf_lt_iff.mp hlt
    obtain ⟨π, hπ⟩ := iInf_lt_iff.mp hc
    obtain ⟨hadm, hobj⟩ := iInf_lt_iff.mp hπ
    exact ⟨c, π, hadm, hobj.le⟩
  let c : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ Classical.choose (hex_seq n)
  let π : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (hex_seq n))
  have hadm (n : ℕ) : IsAdmissible ℱ W P p.r p.σ p.lam x (c n) (π n) :=
    (Classical.choose_spec (Classical.choose_spec (hex_seq n))).1
  have hobj_le (n : ℕ) :
      objectiveDisutility P p.ρ p.γ (c n) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
    (Classical.choose_spec (Classical.choose_spec (hex_seq n))).2
  let μ₁ : Measure (ℝ≥0 × Ω) := (nnvolume.restrict (Ioc 0 1)).prod P
  have hμ₁_univ : μ₁ univ = 1 := by
    dsimp only [μ₁]
    rw [Measure.prod_apply MeasurableSet.univ]
    simp [nnvolume_Ioc]
  let g (n : ℕ) (q : ℝ≥0 × Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) * crraNegDisutility p.γ (c n q.1 q.2)
  have hg_meas (n : ℕ) : Measurable (g n) := by
    have hc_meas : Measurable (Function.uncurry (c n)) :=
      ((hadm n).1.1.mono ℱ.predictable_le_prod).measurable
    have hcrra_meas : Measurable (fun q : ℝ≥0 × Ω ↦ crraNegDisutility p.γ (c n q.1 q.2)) := by
      have heq : (fun q : ℝ≥0 × Ω ↦ crraNegDisutility p.γ (c n q.1 q.2)) =
          fun q ↦ if c n q.1 q.2 ≤ 0 then ⊤
            else ENNReal.ofReal ((c n q.1 q.2) ^ (1 - p.γ) / (p.γ - 1)) := rfl
      rw [heq]
      refine Measurable.ite (measurableSet_le hc_meas measurable_const) measurable_const ?_
      exact ((hc_meas.pow_const (1 - p.γ)).div_const (p.γ - 1)).ennreal_ofReal
    exact ((Real.measurable_exp.comp
      (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).ennreal_ofReal).mul
      hcrra_meas
  have hg_int_le (n : ℕ) : ∫⁻ q, g n q ∂μ₁ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    have h1 : (∫⁻ q, g n q ∂μ₁) ≤ objectiveDisutility P p.ρ p.γ (c n) := by
      dsimp only [μ₁]
      rw [lintegral_prod_symm _ (hg_meas n).aemeasurable, objectiveDisutility_def,
        lintegral_prod_symm _ (hg_meas n).aemeasurable]
      refine lintegral_mono fun ω ↦ ?_
      exact setLIntegral_le_lintegral (Ioc 0 1) (fun s ↦ g n (s, ω))
    exact h1.trans (hobj_le n)
  have hg_lim : Tendsto (fun n ↦ ∫⁻ q, g n q ∂μ₁) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) hg_int_le
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0)
    simpa [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  obtain ⟨φ, _, hφ_le⟩ := exists_subseq_lintegral_le_half_pow hg_lim
  have htsum_lt : (∫⁻ q, ∑' k, g (φ k) q ∂μ₁) < ⊤ := by
    rw [lintegral_tsum (fun k ↦ (hg_meas (φ k)).aemeasurable)]
    refine lt_of_le_of_lt (tsum_le_tsum hφ_le) ?_
    have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) =
        ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
    rw [hgeom]
    exact ENNReal.ofReal_lt_top
  have hae_summable : ∀ᵐ q ∂μ₁, (∑' k, g (φ k) q) ≠ ⊤ :=
    (ae_lt_top' (Measurable.tsum fun k ↦ hg_meas (φ k)).aemeasurable htsum_lt.ne).mono
      fun _ h ↦ h.ne
  have hae_c_atTop : ∀ᵐ q ∂μ₁, Tendsto (fun k ↦ c (φ k) q.1 q.2) atTop atTop := by
    filter_upwards [hae_summable] with q hq
    have hg0 : Tendsto (fun k ↦ g (φ k) q) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hq
    have hexp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hexp_top : ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcrra0 : Tendsto (fun k ↦ crraNegDisutility p.γ (c (φ k) q.1 q.2)) atTop (𝓝 0) := by
      have hmul := ENNReal.Tendsto.const_mul hg0
        (a := (ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))))⁻¹)
        (Or.inr (ENNReal.inv_ne_top.mpr hexp_pos.ne'))
      have heq : (fun k ↦ (ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))))⁻¹ * g (φ k) q) =
          fun k ↦ crraNegDisutility p.γ (c (φ k) q.1 q.2) := by
        ext k
        dsimp only [g]
        rw [← mul_assoc, ENNReal.inv_mul_cancel hexp_pos.ne' hexp_top, one_mul]
      rw [heq, mul_zero] at hmul
      exact hmul
    exact tendsto_atTop_of_crraNegDisutility_tendsto_zero p.hγ hcrra0
  let Y := martingaleDeflator p.r p.lam W
  have hY_meas : Measurable (Function.uncurry Y) := by
    have heq : Function.uncurry Y = fun q : ℝ≥0 × Ω ↦
        Real.exp (-p.r * (q.1 : ℝ) - p.lam * W q.1 q.2 - (1 / 2) * p.lam ^ 2 * (q.1 : ℝ)) := by
      ext q; exact martingaleDeflator_eq_exp p.r p.lam W q.1 q.2
    rw [heq]
    have hW_meas : Measurable (Function.uncurry W) :=
      (hWp.mono ℱ.predictable_le_prod).measurable
    exact Real.measurable_exp.comp
      (((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).sub
        (measurable_const.mul hW_meas)).sub
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)))
  let F (k : ℕ) (q : ℝ≥0 × Ω) : ℝ≥0∞ := ENNReal.ofReal (Y q.1 q.2 * c (φ k) q.1 q.2)
  have hF_meas (k : ℕ) : Measurable (F k) :=
    (hY_meas.mul ((hadm (φ k)).1.1.mono ℱ.predictable_le_prod).measurable).ennreal_ofReal
  have hae_liminf : ∀ᵐ q ∂μ₁, liminf (fun k ↦ F k q) atTop = ⊤ := by
    filter_upwards [hae_c_atTop] with q hcq
    have hYpos : 0 < Y q.1 q.2 := martingaleDeflator_pos p.r p.lam W q.1 q.2
    have hprod_top : Tendsto (fun k ↦ Y q.1 q.2 * c (φ k) q.1 q.2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hYpos hcq
    exact (ENNReal.tendsto_ofReal_nhds_top.mpr hprod_top).liminf_eq
  have hstep_le (k : ℕ) : ∫⁻ q, F k q ∂μ₁ ≤ ENNReal.ofReal x := by
    have hprod_symm : (∫⁻ q, F k q ∂μ₁) =
        ∫⁻ ω, ∫⁻ s in Ioc 0 1, ENNReal.ofReal (Y s ω * c (φ k) s ω) ∂nnvolume ∂P := by
      dsimp only [μ₁]
      rw [lintegral_prod_symm _ (hF_meas k).aemeasurable]
    rw [hprod_symm]
    have hbud := budget_constraint_stoppingTime hx.le (hadm (φ k)) (isStoppingTime_const ℱ 1)
    rw [stoppingHorizonSet_coe] at hbud
    exact hbud
  have hfatou : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal x := by
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ : ℝ≥0 × Ω, (⊤ : ℝ≥0∞) ∂μ₁ := by
          rw [lintegral_const, hμ₁_univ, mul_one]
      _ = ∫⁻ q, liminf (fun k ↦ F k q) atTop ∂μ₁ :=
          lintegral_congr_ae (hae_liminf.mono fun _ hq ↦ hq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ q, F k q ∂μ₁) atTop :=
          lintegral_liminf_le' fun k ↦ (hF_meas k).aemeasurable
      _ ≤ ENNReal.ofReal x :=
          Filter.liminf_le_of_frequently_le (Eventually.of_forall hstep_le).frequently
  exact ENNReal.coe_ne_top (top_le_iff.mp hfatou)

/-! ### `(1 - γ)`-homogeneity and power-law value function -/

/-- **Proposition 3.2, item 2 (`(1 - γ)`-homogeneity, `\label{VfinitaOm}`)**:
for every `α > 0`, `valueDisutility (α * x) = α^{1 - γ} * valueDisutility x`. -/
theorem valueDisutility_smul {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : MertonParams) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (α * x) =
      ENNReal.ofReal (α ^ (1 - p.γ)) * valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x := by
  have half_bound {β : ℝ} (hβ : 0 < β) (y : ℝ) :
      valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (β * y) ≤
        ENNReal.ofReal (β ^ (1 - p.γ)) * valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ y := by
    have hβr : 0 < β ^ (1 - p.γ) := Real.rpow_pos_of_pos hβ _
    have hβinvr : 0 < β⁻¹ ^ (1 - p.γ) := Real.rpow_pos_of_pos (inv_pos.mpr hβ) _
    have hmul_inv : ENNReal.ofReal (β⁻¹ ^ (1 - p.γ)) * ENNReal.ofReal (β ^ (1 - p.γ)) = 1 := by
      rw [← ENNReal.ofReal_mul hβinvr.le, ← Real.mul_rpow (inv_nonneg.mpr hβ.le) hβ.le,
        inv_mul_cancel₀ hβ.ne', Real.one_rpow, ENNReal.ofReal_one]
    have hle : ENNReal.ofReal (β⁻¹ ^ (1 - p.γ)) *
        valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (β * y) ≤
        valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ y := by
      rw [valueDisutility_def, valueDisutility_def]
      refine le_iInf fun c ↦ le_iInf fun π ↦ le_iInf fun hadm ↦ ?_
      have hadmβ : IsAdmissible ℱ W P p.r p.σ p.lam (β * y)
          (fun t ω ↦ β * c t ω) (fun t ω ↦ β * π t ω) :=
        (isAdmissible_smul_iff hβ).mpr hadm
      calc ENNReal.ofReal (β⁻¹ ^ (1 - p.γ)) *
              (⨅ (c' : ℝ≥0 → Ω → ℝ) (π' : ℝ≥0 → Ω → ℝ)
                (_ : IsAdmissible ℱ W P p.r p.σ p.lam (β * y) c' π'),
                objectiveDisutility P p.ρ p.γ c')
          ≤ ENNReal.ofReal (β⁻¹ ^ (1 - p.γ)) *
              objectiveDisutility P p.ρ p.γ (fun t ω ↦ β * c t ω) := by
            gcongr
            exact iInf₂_le_of_le _ _ (iInf_le _ hadmβ)
        _ = (ENNReal.ofReal (β⁻¹ ^ (1 - p.γ)) * ENNReal.ofReal (β ^ (1 - p.γ))) *
              objectiveDisutility P p.ρ p.γ c := by
            rw [objectiveDisutility_smul P p.ρ p.hγ hβ c, mul_assoc]
        _ = objectiveDisutility P p.ρ p.γ c := by rw [hmul_inv, one_mul]
    calc valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (β * y)
        = ENNReal.ofReal (β ^ (1 - p.γ)) *
            (ENNReal.ofReal (β⁻¹ ^ (1 - p.γ)) *
              valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (β * y)) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (β ^ (1 - p.γ))), hmul_inv, one_mul]
      _ ≤ ENNReal.ofReal (β ^ (1 - p.γ)) * valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ y := by
          gcongr
  apply le_antisymm (half_bound hα x)
  have h1 := half_bound (inv_pos.mpr hα) (α * x)
  rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h1
  have hαr : 0 < α ^ (1 - p.γ) := Real.rpow_pos_of_pos hα _
  have hαinvr : 0 < α⁻¹ ^ (1 - p.γ) := Real.rpow_pos_of_pos (inv_pos.mpr hα) _
  have hmul_inv : ENNReal.ofReal (α ^ (1 - p.γ)) * ENNReal.ofReal (α⁻¹ ^ (1 - p.γ)) = 1 := by
    rw [← ENNReal.ofReal_mul hαr.le, ← Real.mul_rpow hα.le (inv_nonneg.mpr hα.le),
      mul_inv_cancel₀ hα.ne', Real.one_rpow, ENNReal.ofReal_one]
  calc ENNReal.ofReal (α ^ (1 - p.γ)) * valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x
      ≤ ENNReal.ofReal (α ^ (1 - p.γ)) *
          (ENNReal.ofReal (α⁻¹ ^ (1 - p.γ)) *
            valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (α * x)) := by
        gcongr
    _ = valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (α * x) := by
        rw [← mul_assoc, hmul_inv, one_mul]

/-- Value-function proportionality constant `a := -(1 - γ) V(1) = (γ - 1) valueDisutility(1) > 0`
in Proposition 3.2 (`\eqref{equa}`). -/
def valueConstant (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (p : MertonParams) : ℝ :=
  (p.γ - 1) * (valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ 1).toReal

/-- Strict positivity `a > 0` of the value-function proportionality constant
(`\label{VfinitaOm}`). -/
theorem valueConstant_pos {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) :
    0 < valueConstant ℱ W P p := by
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have hpos := valueDisutility_pos hW hWp p zero_lt_one
  have hlt := valueDisutility_lt_top hW hcW hWp p zero_lt_one
  exact mul_pos hγ1 (ENNReal.toReal_pos hpos.ne' hlt.ne)

/-- **Proposition 3.2 (`\label{VfinitaOm}`, `\eqref{equa}`, extended-real disutility form)**:
for every `x > 0`, `valueDisutility(x) = ENNReal.ofReal (a * x^{1 - γ} / (γ - 1))` with `a > 0`. -/
theorem valueDisutility_eq_ofReal_power {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x =
      ENNReal.ofReal (valueConstant ℱ W P p * x ^ (1 - p.γ) / (p.γ - 1)) := by
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have hlt1 := valueDisutility_lt_top hW hcW hWp p zero_lt_one
  have h1_eq : ENNReal.ofReal (valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ 1).toReal =
      valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ 1 :=
    ENNReal.ofReal_toReal hlt1.ne
  have hsm := valueDisutility_smul (ℱ := ℱ) (W := W) (P := P) p hx 1
  rw [mul_one, ← h1_eq, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hx _).le] at hsm
  rw [hsm]
  congr 1
  dsimp only [valueConstant]
  field_simp [hγ1.ne']

/-- **Proposition 3.2 (`\label{VfinitaOm}`, `\eqref{equa}`)**: there exists `a > 0`
(namely `a = valueConstant ℱ W P p`) such that for every `x > 0`,
`V(x) = a * x^{1 - γ} / (1 - γ)`. -/
theorem valueFunction_eq_power {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    valueFunction ℱ W P p.r p.σ p.lam p.ρ p.γ x =
      ((valueConstant ℱ W P p * x ^ (1 - p.γ) / (1 - p.γ) : ℝ) : EReal) := by
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have ha := valueConstant_pos hW hcW hWp p
  have hnonneg : 0 ≤ valueConstant ℱ W P p * x ^ (1 - p.γ) / (p.γ - 1) := by positivity
  rw [valueFunction_def, valueDisutility_eq_ofReal_power hW hcW hWp p hx,
    EReal.coe_ennreal_ofReal, ← EReal.coe_neg, max_eq_left hnonneg]
  congr 1
  have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
  field_simp [hγ1.ne', h1γ]
  ring

end ValueFunctionSection

end Papers.arxiv_2508_02596
