module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive IPW Unbiasedness and Variance Decomposition

This module proves the foundational martingale properties of sequential adaptive designs on
filtered probability spaces for Section 2 of *Stronger Neyman Regret
Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`arxiv_version.tex`): conditional expectation pullback,
adaptive IPW unbiasedness ($\mathbb{E}[\hat{\tau}_T] = \tau_T$) for any adaptive design with
$p_t \in (0, 1)$, and the martingale-difference variance decomposition under roundwise
$\mathbb{E}[f_t(p_t)] < \infty$.

## Main declarations

- `Papers.arxiv_2502_17427.IsAdaptiveDesign.integral_ite_treatment`: master unconditional
  expectation rule $\mathbb{E}[\mathbf{1}_{Z_t} a + \mathbf{1}_{\neg Z_t} b] =
  \mathbb{E}[p_t a + (1 - p_t) b]$.
- `Papers.arxiv_2502_17427.IsAdaptiveDesign.condExp_ite_treatment`: master conditional
  expectation rule $\mathbb{E}[\mathbf{1}_{Z_t} a + \mathbf{1}_{\neg Z_t} b \mid
  \mathcal{F}_t] = p_t a + (1 - p_t) b$ $P$-a.e.
- `Papers.arxiv_2502_17427.IsAdaptiveDesign.ipw_unbiased`: $\mathbb{E}[\hat{\tau}_T] = \tau_T$
  for any adaptive design.
- `Papers.arxiv_2502_17427.IsAdaptiveDesign.ipw_variance_eq`:
  $\mathrm{Var}[\hat{\tau}_T] = \frac{1}{T^2} \sum_{t=0}^{T-1} \mathbb{E}[f_t(p_t)] -
  k_{\mathrm{ATE}}$ under roundwise integrability of $f_t(p_t)$.

## Source correspondence

Corresponds to `arxiv_version.tex` (`\label{sec:prelims}`, §2).
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section AdaptiveDesigns

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma IsAdaptiveDesign.prob_pos {ℱ : Filtration ℕ m0} {P : Measure Ω} {p : ℕ → Ω → ℝ}
    {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z) (t : ℕ) (ω : Ω) :
    0 < p t ω :=
  (hD.prob_mem_Ioo t ω).1

lemma IsAdaptiveDesign.one_sub_prob_pos {ℱ : Filtration ℕ m0} {P : Measure Ω} {p : ℕ → Ω → ℝ}
    {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z) (t : ℕ) (ω : Ω) :
    0 < 1 - p t ω :=
  sub_pos.mpr (hD.prob_mem_Ioo t ω).2

lemma IsAdaptiveDesign.inv_le_of_clipped {ℱ : Filtration ℕ m0} {P : Measure Ω}
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p) (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (t : ℕ) (ω : Ω) :
    1 / p t ω ≤ h ((t : ℝ) + 1) ∧ 1 / (1 - p t ω) ≤ h ((t : ℝ) + 1) := by
  rw [isClippedDesign_def] at hclip
  exact inv_le_of_clipped_bounds (hD.prob_pos t ω) (hD.one_sub_prob_pos t ω) (hh_pos t)
    (hclip t ω).1 (hclip t ω).2

lemma IsAdaptiveDesign.measurableSet_treatment_true {ℱ : Filtration ℕ m0} {P : Measure Ω}
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z) (t : ℕ) :
    MeasurableSet[m0] {ω | Z t ω = true} :=
  ℱ.le (t + 1) _ (hD.treatment_measurable t (measurableSet_singleton true))

lemma IsAdaptiveDesign.integrable_of_bounded {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (_hD : IsAdaptiveDesign ℱ P p Z) {t : ℕ} {f : Ω → ℝ}
    (hf_meas : StronglyMeasurable[ℱ t] f) {B : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ B) :
    Integrable f P := by
  have hm : AEStronglyMeasurable f P := (hf_meas.mono (ℱ.le t)).aestronglyMeasurable
  exact Integrable.of_bound hm B (Filter.Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hf_bdd ω)

/-- Master conditional-expectation rule $\mathbb{E}[\mathbf{1}_{Z_t} a + \mathbf{1}_{\neg Z_t} b
\mid \mathcal{F}_t] = p_t a + (1 - p_t) b$ $P$-a.e. -/
theorem IsAdaptiveDesign.condExp_ite_treatment {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) {t : ℕ} {a b : Ω → ℝ}
    (ha_meas : StronglyMeasurable[ℱ t] a) (hb_meas : StronglyMeasurable[ℱ t] b)
    {Ba Bb : ℝ} (ha_bdd : ∀ ω, |a ω| ≤ Ba) (hb_bdd : ∀ ω, |b ω| ≤ Bb) :
    P[(fun ω ↦ if Z t ω then a ω else b ω) | ℱ t] =ᵐ[P]
      fun ω ↦ p t ω * a ω + (1 - p t ω) * b ω := by
  set S : Set Ω := {ω | Z t ω = true}
  have hS_meas := hD.measurableSet_treatment_true t
  have h1_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have haS_int : Integrable (a * S.indicator (fun _ ↦ (1 : ℝ))) P := by
    have heq : a * S.indicator (fun _ ↦ (1 : ℝ)) = S.indicator a := by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω]
    rw [heq]; exact (hD.integrable_of_bounded ha_meas ha_bdd).indicator hS_meas
  have hbS_int : Integrable (b * S.indicator (fun _ ↦ (1 : ℝ))) P := by
    have heq : b * S.indicator (fun _ ↦ (1 : ℝ)) = S.indicator b := by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω]
    rw [heq]; exact (hD.integrable_of_bounded hb_meas hb_bdd).indicator hS_meas
  have h_eq : (fun ω ↦ if Z t ω then a ω else b ω) =
      b + (a * S.indicator (fun _ ↦ (1 : ℝ)) - b * S.indicator (fun _ ↦ (1 : ℝ))) := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    by_cases hZ : Z t ω = true <;> simp [S, hZ]
  rw [h_eq]
  have hb_ce := condExp_of_stronglyMeasurable (ℱ.le t) hb_meas
    (hD.integrable_of_bounded hb_meas hb_bdd)
  filter_upwards [condExp_add (hD.integrable_of_bounded hb_meas hb_bdd) (haS_int.sub hbS_int)
      (ℱ t),
    condExp_sub haS_int hbS_int (ℱ t),
    condExp_mul_of_stronglyMeasurable_left ha_meas haS_int h1_int,
    condExp_mul_of_stronglyMeasurable_left hb_meas hbS_int h1_int,
    hD.condExp_treatment t]
    with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, hb_ce, h3, h4, h5]; ring

/-- Master expectation integration rule for a Bernoulli adaptive design: for any
$\mathcal{F}_t$-measurable bounded observables $a, b : \Omega \to \mathbb{R}$,
$$
  \mathbb{E}\bigl[\mathbf{1}_{Z_t} a + \mathbf{1}_{\neg Z_t} b\bigr]
  = \mathbb{E}\bigl[p_t a + (1 - p_t) b\bigr].
$$ -/
theorem IsAdaptiveDesign.integral_ite_treatment {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) {t : ℕ} {a b : Ω → ℝ}
    (ha_meas : StronglyMeasurable[ℱ t] a) (hb_meas : StronglyMeasurable[ℱ t] b)
    {Ba Bb : ℝ} (ha_bdd : ∀ ω, |a ω| ≤ Ba) (hb_bdd : ∀ ω, |b ω| ≤ Bb) :
    ∫ ω, (if Z t ω then a ω else b ω) ∂P =
      ∫ ω, (p t ω * a ω + (1 - p t ω) * b ω) ∂P := by
  rw [← integral_condExp (ℱ.le t)]
  exact integral_congr_ae (hD.condExp_ite_treatment ha_meas hb_meas ha_bdd hb_bdd)

private lemma integrable_finset_sum_fun {P : Measure Ω} (S : Finset ℕ) (f : ℕ → Ω → ℝ)
    (hf : ∀ x ∈ S, Integrable (f x) P) :
    Integrable (fun ω ↦ ∑ x ∈ S, f x ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma integral_finset_sum_fun {P : Measure Ω} (S : Finset ℕ) (f : ℕ → Ω → ℝ)
    (hf : ∀ x ∈ S, Integrable (f x) P) :
    ∫ ω, ∑ x ∈ S, f x ω ∂P = ∑ x ∈ S, ∫ ω, f x ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hsum_int : Integrable (fun ω ↦ ∑ x ∈ u, f x ω) P :=
        integrable_finset_sum_fun u f fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
      rw [integral_add (hf a (Finset.mem_insert_self a u)) hsum_int,
        ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

lemma IsAdaptiveDesign.integrable_ite_treatment {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) {t : ℕ} {a b : Ω → ℝ}
    (ha_meas : StronglyMeasurable[ℱ t] a) (hb_meas : StronglyMeasurable[ℱ t] b)
    {Ba Bb : ℝ} (ha_bdd : ∀ ω, |a ω| ≤ Ba) (hb_bdd : ∀ ω, |b ω| ≤ Bb) :
    Integrable (fun ω ↦ if Z t ω then a ω else b ω) P := by
  set S : Set Ω := {ω | Z t ω = true}
  have hS_meas : MeasurableSet[m0] S := hD.measurableSet_treatment_true t
  have ha_int : Integrable a P := hD.integrable_of_bounded ha_meas ha_bdd
  have hb_int : Integrable b P := hD.integrable_of_bounded hb_meas hb_bdd
  have heq : (fun ω ↦ if Z t ω then a ω else b ω) =
      fun ω ↦ S.indicator a ω + Sᶜ.indicator b ω := by
    ext ω
    by_cases hZ : Z t ω = true <;> simp [S, hZ]
  rw [heq]
  exact (ha_int.indicator hS_meas).add (hb_int.indicator hS_meas.compl)

private lemma integrable_of_monotone_bdd_nonneg {P : Measure Ω}
    {F : Ω → ℝ} (hF_meas : AEStronglyMeasurable F P) (hF_nn : ∀ ω, 0 ≤ F ω)
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ n, AEStronglyMeasurable (g n) P)
    (hg_nn : ∀ n ω, 0 ≤ g n ω) (hg_mono : ∀ ω, Monotone (fun n ↦ g n ω))
    (hg_tendsto : ∀ ω, Filter.Tendsto (fun n ↦ g n ω) Filter.atTop (nhds (F ω)))
    {B : ℝ} (hg_int : ∀ n, Integrable (g n) P)
    (hg_le : ∀ n, ∫ ω, g n ω ∂P ≤ B) :
    Integrable F P := by
  have hl_tendsto : Filter.Tendsto
      (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P) Filter.atTop
      (nhds (∫⁻ ω, ENNReal.ofReal (F ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hg_meas n).aemeasurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun ω _ _ hnm ↦ ENNReal.ofReal_le_ofReal (hg_mono ω hnm))
      (Filter.Eventually.of_forall fun ω ↦
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg_tendsto ω))
  have hl_le : ∀ n, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P ≤ ENNReal.ofReal B := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (Filter.Eventually.of_forall (hg_nn n))]
    exact ENNReal.ofReal_le_ofReal (hg_le n)
  have hF_lint : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal B :=
    le_of_tendsto hl_tendsto (Filter.Eventually.of_forall hl_le)
  refine ⟨hF_meas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm_eq : (fun ω ↦ ENNReal.ofReal ‖F ω‖) = fun ω ↦ ENNReal.ofReal (F ω) := by
    ext ω; rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn ω)]
  rw [hnorm_eq]
  exact lt_of_le_of_lt hF_lint ENNReal.ofReal_lt_top

private lemma inv_true_integrable_and_integral {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (t : ℕ) :
    let F : Ω → ℝ := fun ω ↦ if Z t ω then 1 / p t ω else 0
    Integrable F P ∧ ∫ ω, F ω ∂P = 1 := by
  intro F
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦ by
    dsimp only [F]; split_ifs
    · exact one_div_nonneg.mpr (hD.prob_pos t ω).le
    · exact le_rfl
  have hp_m0 : Measurable (p t) := ((hD.prob_stronglyMeasurable t).mono (ℱ.le t)).measurable
  have hF_meas : AEStronglyMeasurable F P := by
    have heq : F = {ω | Z t ω = true}.indicator (fun ω ↦ 1 / p t ω) := by
      ext ω; by_cases hZ : Z t ω = true <;> simp [F, hZ]
    rw [heq]
    exact ((measurable_const.div hp_m0).stronglyMeasurable.indicator
      (hD.measurableSet_treatment_true t)).aestronglyMeasurable
  let A : ℕ → Set Ω := fun n ↦ {ω | 1 / ((n : ℝ) + 1) ≤ p t ω}
  have hA_meas : ∀ n, MeasurableSet[ℱ t] (A n) := fun n ↦
    measurableSet_le measurable_const (hD.prob_stronglyMeasurable t).measurable
  let a : ℕ → Ω → ℝ := fun n ω ↦ if 1 / ((n : ℝ) + 1) ≤ p t ω then 1 / p t ω else 0
  have ha_meas : ∀ n, StronglyMeasurable[ℱ t] (a n) := fun n ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.ite (hA_meas n)
      (stronglyMeasurable_const.div (hD.prob_stronglyMeasurable t)) stronglyMeasurable_const
  have ha_bdd : ∀ n ω, |a n ω| ≤ (n : ℝ) + 1 := fun n ω ↦ by
    dsimp only [a]; split_ifs with h
    · rw [abs_of_nonneg (one_div_nonneg.mpr (hD.prob_pos t ω).le)]
      exact (one_div_le (by positivity) (hD.prob_pos t ω)).mp h
    · rw [abs_zero]; positivity
  let g : ℕ → Ω → ℝ := fun n ω ↦ if Z t ω then a n ω else 0
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) P := fun n ↦ by
    let _ : MeasurableSpace Ω := m0
    exact (StronglyMeasurable.ite (hD.measurableSet_treatment_true t)
      ((ha_meas n).mono (ℱ.le t)) stronglyMeasurable_const).aestronglyMeasurable
  have hg_int : ∀ n, Integrable (g n) P := fun n ↦
    hD.integrable_ite_treatment (ha_meas n) stronglyMeasurable_const (ha_bdd n) (fun _ ↦ le_rfl)
  have hg_nn : ∀ n ω, 0 ≤ g n ω := fun n ω ↦ by
    dsimp only [g, a]; split_ifs
    · exact one_div_nonneg.mpr (hD.prob_pos t ω).le
    · exact le_rfl
    · exact le_rfl
  have hg_mono : ∀ ω, Monotone (fun n ↦ g n ω) := fun ω n m hnm ↦ by
    have hinv_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp only [g, a]; split_ifs with hZ hn hm hm
    · exact le_rfl
    · exact absurd (hinv_le.trans hn) hm
    · exact one_div_nonneg.mpr (hD.prob_pos t ω).le
    · exact le_rfl
    · exact le_rfl
  have hg_tendsto : ∀ ω, Filter.Tendsto (fun n ↦ g n ω) Filter.atTop (nhds (F ω)) := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hD.prob_pos t ω)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hlt : 1 / ((n : ℝ) + 1) ≤ p t ω := hinv_le.trans hN.le
    have ha_eq : a n ω = 1 / p t ω := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    dsimp only [g, F]; rw [ha_eq]
  have hg_int_eq : ∀ n, ∫ ω, g n ω ∂P =
      ∫ ω, (if 1 / ((n : ℝ) + 1) ≤ p t ω then (1 : ℝ) else 0) ∂P := fun n ↦ by
    rw [hD.integral_ite_treatment (ha_meas n) stronglyMeasurable_const (ha_bdd n) (fun _ ↦ le_rfl)]
    congr 1; ext ω
    dsimp only [a]; split_ifs with h
    · have hp0 := (hD.prob_pos t ω).ne'; field_simp [hp0]; ring
    · ring
  have hg_le : ∀ n, ∫ ω, g n ω ∂P ≤ 1 := fun n ↦ by
    rw [hg_int_eq n]
    let _ : MeasurableSpace Ω := ℱ t
    have h1_int : Integrable (fun ω ↦ if 1 / ((n : ℝ) + 1) ≤ p t ω then (1 : ℝ) else 0) P :=
      hD.integrable_of_bounded
        (StronglyMeasurable.ite (hA_meas n) stronglyMeasurable_const stronglyMeasurable_const)
        (B := 1) fun ω ↦ by split_ifs <;> norm_num
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono h1_int (integrable_const (1 : ℝ)) fun ω ↦ by split_ifs <;> norm_num
  have hF_int : Integrable F P :=
    integrable_of_monotone_bdd_nonneg hF_meas hF_nn hg_meas hg_nn hg_mono hg_tendsto hg_int hg_le
  refine ⟨hF_int, ?_⟩
  have hg_to_F : Filter.Tendsto (fun n ↦ ∫ ω, g n ω ∂P) Filter.atTop (nhds (∫ ω, F ω ∂P)) :=
    tendsto_integral_of_dominated_convergence F hg_meas hF_int
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n ω)]
        dsimp only [g, a, F]; split_ifs
        · exact le_rfl
        · exact one_div_nonneg.mpr (hD.prob_pos t ω).le
        · exact le_rfl)
      (Filter.Eventually.of_forall hg_tendsto)
  have hg_to_one : Filter.Tendsto (fun n ↦ ∫ ω, g n ω ∂P) Filter.atTop (nhds 1) := by
    simp_rw [hg_int_eq]
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω, (if 1 / ((n : ℝ) + 1) ≤ p t ω then (1 : ℝ) else 0) ∂P)
        Filter.atTop (nhds (∫ _ : Ω, (1 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ by
          let _ : MeasurableSpace Ω := ℱ t
          exact (StronglyMeasurable.ite (hA_meas n) stronglyMeasurable_const
            stronglyMeasurable_const).mono (ℱ.le t) |>.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
        (Filter.Eventually.of_forall fun ω ↦ by
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hD.prob_pos t ω)
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
          dsimp only
          exact (ite_eq_left_iff.mpr fun h ↦ absurd (hinv_le.trans hN.le) h).symm)
    simpa only [integral_const, probReal_univ, one_smul] using h1
  exact tendsto_nhds_unique hg_to_F hg_to_one

private lemma inv_false_integrable_and_integral {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (t : ℕ) :
    let F : Ω → ℝ := fun ω ↦ if Z t ω then 0 else 1 / (1 - p t ω)
    Integrable F P ∧ ∫ ω, F ω ∂P = 1 := by
  intro F
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦ by
    dsimp only [F]; split_ifs
    · exact le_rfl
    · exact one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le
  have hp_m0 : Measurable (1 - p t) :=
    (measurable_const.sub ((hD.prob_stronglyMeasurable t).mono (ℱ.le t)).measurable)
  have hF_meas : AEStronglyMeasurable F P := by
    have heq : F = {ω | Z t ω = true}ᶜ.indicator (fun ω ↦ 1 / (1 - p t ω)) := by
      ext ω; by_cases hZ : Z t ω = true <;> simp [F, hZ]
    rw [heq]
    exact ((measurable_const.div hp_m0).stronglyMeasurable.indicator
      (hD.measurableSet_treatment_true t).compl).aestronglyMeasurable
  have hA_meas : ∀ n : ℕ, MeasurableSet[ℱ t] {ω | 1 / ((n : ℝ) + 1) ≤ 1 - p t ω} := fun n ↦
    measurableSet_le measurable_const
      (measurable_const.sub (hD.prob_stronglyMeasurable t).measurable)
  let b : ℕ → Ω → ℝ := fun n ω ↦ if 1 / ((n : ℝ) + 1) ≤ 1 - p t ω then 1 / (1 - p t ω) else 0
  have hb_meas : ∀ n, StronglyMeasurable[ℱ t] (b n) := fun n ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.ite (hA_meas n)
      (stronglyMeasurable_const.div (stronglyMeasurable_const.sub (hD.prob_stronglyMeasurable t)))
      stronglyMeasurable_const
  have hb_bdd : ∀ n ω, |b n ω| ≤ (n : ℝ) + 1 := fun n ω ↦ by
    dsimp only [b]; split_ifs with h
    · rw [abs_of_nonneg (one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le)]
      exact (one_div_le (by positivity) (hD.one_sub_prob_pos t ω)).mp h
    · rw [abs_zero]; positivity
  let g : ℕ → Ω → ℝ := fun n ω ↦ if Z t ω then 0 else b n ω
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) P := fun n ↦ by
    let _ : MeasurableSpace Ω := m0
    exact (StronglyMeasurable.ite (hD.measurableSet_treatment_true t)
      stronglyMeasurable_const ((hb_meas n).mono (ℱ.le t))).aestronglyMeasurable
  have hg_int : ∀ n, Integrable (g n) P := fun n ↦
    hD.integrable_ite_treatment stronglyMeasurable_const (hb_meas n) (fun _ ↦ le_rfl) (hb_bdd n)
  have hg_nn : ∀ n ω, 0 ≤ g n ω := fun n ω ↦ by
    dsimp only [g, b]; split_ifs
    · exact le_rfl
    · exact one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le
    · exact le_rfl
  have hg_mono : ∀ ω, Monotone (fun n ↦ g n ω) := fun ω n m hnm ↦ by
    have hinv_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp only [g, b]; split_ifs with hZ hn hm hm
    · exact le_rfl
    · exact le_rfl
    · exact absurd (hinv_le.trans hn) hm
    · exact one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le
    · exact le_rfl
  have hg_tendsto : ∀ ω, Filter.Tendsto (fun n ↦ g n ω) Filter.atTop (nhds (F ω)) := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hD.one_sub_prob_pos t ω)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hlt : 1 / ((n : ℝ) + 1) ≤ 1 - p t ω := hinv_le.trans hN.le
    have hb_eq : b n ω = 1 / (1 - p t ω) := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    dsimp only [g, F]; rw [hb_eq]
  have hg_int_eq : ∀ n, ∫ ω, g n ω ∂P =
      ∫ ω, (if 1 / ((n : ℝ) + 1) ≤ 1 - p t ω then (1 : ℝ) else 0) ∂P := fun n ↦ by
    rw [hD.integral_ite_treatment stronglyMeasurable_const (hb_meas n) (fun _ ↦ le_rfl) (hb_bdd n)]
    congr 1; ext ω
    dsimp only [b]; split_ifs with h
    · have hp1 := (hD.one_sub_prob_pos t ω).ne'; field_simp [hp1]; ring
    · ring
  have hg_le : ∀ n, ∫ ω, g n ω ∂P ≤ 1 := fun n ↦ by
    rw [hg_int_eq n]
    let _ : MeasurableSpace Ω := ℱ t
    have h1_int : Integrable (fun ω ↦ if 1 / ((n : ℝ) + 1) ≤ 1 - p t ω then (1 : ℝ) else 0) P :=
      hD.integrable_of_bounded
        (StronglyMeasurable.ite (hA_meas n) stronglyMeasurable_const stronglyMeasurable_const)
        (B := 1) fun ω ↦ by split_ifs <;> norm_num
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono h1_int (integrable_const (1 : ℝ)) fun ω ↦ by split_ifs <;> norm_num
  have hF_int : Integrable F P :=
    integrable_of_monotone_bdd_nonneg hF_meas hF_nn hg_meas hg_nn hg_mono hg_tendsto hg_int hg_le
  refine ⟨hF_int, ?_⟩
  have hg_to_F : Filter.Tendsto (fun n ↦ ∫ ω, g n ω ∂P) Filter.atTop (nhds (∫ ω, F ω ∂P)) :=
    tendsto_integral_of_dominated_convergence F hg_meas hF_int
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n ω)]
        dsimp only [g, b, F]; split_ifs
        · exact le_rfl
        · exact le_rfl
        · exact one_div_nonneg.mpr (hD.one_sub_prob_pos t ω).le)
      (Filter.Eventually.of_forall hg_tendsto)
  have hg_to_one : Filter.Tendsto (fun n ↦ ∫ ω, g n ω ∂P) Filter.atTop (nhds 1) := by
    simp_rw [hg_int_eq]
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω, (if 1 / ((n : ℝ) + 1) ≤ 1 - p t ω then (1 : ℝ) else 0) ∂P)
        Filter.atTop (nhds (∫ _ : Ω, (1 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ by
          let _ : MeasurableSpace Ω := ℱ t
          exact (StronglyMeasurable.ite (hA_meas n) stronglyMeasurable_const
            stronglyMeasurable_const).mono (ℱ.le t) |>.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
        (Filter.Eventually.of_forall fun ω ↦ by
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hD.one_sub_prob_pos t ω)
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
          dsimp only
          exact (ite_eq_left_iff.mpr fun h ↦ absurd (hinv_le.trans hN.le) h).symm)
    simpa only [integral_const, probReal_univ, one_smul] using h1
  exact tendsto_nhds_unique hg_to_F hg_to_one

private lemma ipwRoundEstimate_integrable_and_integral {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (y : ℕ → Bool → ℝ) (t : ℕ) :
    Integrable (ipwRoundEstimate y p Z t) P ∧
      ∫ ω, ipwRoundEstimate y p Z t ω ∂P = y t true - y t false := by
  obtain ⟨hFt_int, hFt_eq⟩ := inv_true_integrable_and_integral hD t
  obtain ⟨hFf_int, hFf_eq⟩ := inv_false_integrable_and_integral hD t
  have heq : ipwRoundEstimate y p Z t =
      fun ω ↦ y t true * (if Z t ω then 1 / p t ω else 0) -
        y t false * (if Z t ω then 0 else 1 / (1 - p t ω)) := by
    ext ω; rw [ipwRoundEstimate_def]; split_ifs <;> ring
  rw [heq]
  have h1 : Integrable (fun ω ↦ y t true * (if Z t ω then 1 / p t ω else 0)) P :=
    hFt_int.const_mul (y t true)
  have h0 : Integrable (fun ω ↦ y t false * (if Z t ω then 0 else 1 / (1 - p t ω))) P :=
    hFf_int.const_mul (y t false)
  refine ⟨h1.sub h0, ?_⟩
  rw [integral_sub h1 h0, integral_const_mul, integral_const_mul, hFt_eq, hFf_eq]
  ring

/-- Unbiasedness of the adaptive IPW estimator (`\label{sec:prelims}`, Section 2): for any
adaptive design with $p_t \in (0, 1)$ and any potential outcomes $y$,
$$
  \mathbb{E}[\hat{\tau}_T] = \tau_T.
$$ -/
theorem IsAdaptiveDesign.ipw_unbiased {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (y : ℕ → Bool → ℝ) (T : ℕ) :
    ∫ ω, adaptiveIPW y p Z T ω ∂P = ate y T := by
  simp_rw [adaptiveIPW_def, ate_def]
  rw [integral_const_mul]
  congr 1
  rw [integral_finset_sum_fun (Finset.range T) _
    fun t _ ↦ (ipwRoundEstimate_integrable_and_integral hD y t).1]
  exact Finset.sum_congr rfl fun t _ ↦ (ipwRoundEstimate_integrable_and_integral hD y t).2

/-- Martingale-difference variance decomposition of the adaptive IPW estimator
(`\label{sec:prelims}`, Section 2): for any adaptive design whose roundwise Neyman objectives
$f_t(p_t)$ are integrable for $t < T$,
$$
  \mathrm{Var}[\hat{\tau}_T]
  = \frac{1}{T^2} \sum_{t = 0}^{T - 1} \mathbb{E}[f_t(p_t)] - k_{\mathrm{ATE}}.
$$ -/
theorem IsAdaptiveDesign.ipw_variance_eq {ℱ : Filtration ℕ m0} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (y : ℕ → Bool → ℝ) (T : ℕ)
    (h_int : ∀ t < T, Integrable (fun ω ↦ neymanObjective y t (p t ω)) P) :
    ProbabilityTheory.variance (adaptiveIPW y p Z T) P =
      (1 / (T : ℝ) ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, neymanObjective y t (p t ω) ∂P -
        designIndependentVarianceConst y T := by
  classical
  by_cases hT : T = 0
  · subst hT
    have hzero : adaptiveIPW y p Z 0 = 0 := by ext ω; simp
    rw [hzero, ProbabilityTheory.variance_zero]
    simp [designIndependentVarianceConst_def]
  · have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    set Δ : ℕ → Ω → ℝ := fun t ω ↦ ipwRoundEstimate y p Z t ω - (y t true - y t false)
    have hΔ_meas : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (Δ t) := by
      intro t
      have hp_meas : StronglyMeasurable[ℱ (t + 1)] (p t) :=
        (hD.prob_stronglyMeasurable t).mono (ℱ.mono (Nat.le_succ t))
      have ha_m : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ y t true / p t ω) :=
        stronglyMeasurable_const.div hp_meas
      have hb_m : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ -(y t false / (1 - p t ω))) :=
        (stronglyMeasurable_const.div (stronglyMeasurable_const.sub hp_meas)).neg
      have hite_m : StronglyMeasurable[ℱ (t + 1)] (ipwRoundEstimate y p Z t) := by
        have hfn : ipwRoundEstimate y p Z t =
            fun ω ↦ if Z t ω then y t true / p t ω else -(y t false / (1 - p t ω)) :=
          funext (ipwRoundEstimate_def y p Z t)
        rw [hfn]
        let _ : MeasurableSpace Ω := ℱ (t + 1)
        exact StronglyMeasurable.ite
          (hD.treatment_measurable t (measurableSet_singleton true)) ha_m hb_m
      exact hite_m.sub stronglyMeasurable_const
    have hΔ_int : ∀ t : ℕ, Integrable (Δ t) P := fun t ↦
      (ipwRoundEstimate_integrable_and_integral hD y t).1.sub (integrable_const _)
    have hΔ_mean : ∀ t : ℕ, ∫ ω, Δ t ω ∂P = 0 := fun t ↦ by
      simp only [Δ]
      rw [integral_sub (ipwRoundEstimate_integrable_and_integral hD y t).1 (integrable_const _),
        integral_const, probReal_univ, one_smul,
        (ipwRoundEstimate_integrable_and_integral hD y t).2, sub_self]
    let A : ℕ → ℕ → Set Ω :=
      fun t n ↦ {ω | 1 / ((n : ℝ) + 1) ≤ p t ω ∧ 1 / ((n : ℝ) + 1) ≤ 1 - p t ω}
    have hA_meas : ∀ t n, MeasurableSet[ℱ t] (A t n) := fun t n ↦
      (measurableSet_le measurable_const (hD.prob_stronglyMeasurable t).measurable).inter
        (measurableSet_le measurable_const
          (measurable_const.sub (hD.prob_stronglyMeasurable t).measurable))
    have hA_mono : ∀ t n m, n ≤ m → A t n ⊆ A t m := fun t n m hnm ω hω ↦ by
      have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact ⟨hinv.trans hω.1, hinv.trans hω.2⟩
    have hA_ev : ∀ t ω, ∃ N : ℕ, ∀ n ≥ N, ω ∈ A t n := fun t ω ↦ by
      obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt (hD.prob_pos t ω)
      obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (hD.one_sub_prob_pos t ω)
      refine ⟨max N1 N2, fun n hn ↦ ?_⟩
      exact hA_mono t (max N1 N2) n hn
        ⟨(one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_left N1 N2) 1)).trans hN1.le,
         (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_right N1 N2) 1)).trans hN2.le⟩
    let Δn : ℕ → ℕ → Ω → ℝ := fun t n ω ↦ if ω ∈ A t n then Δ t ω else 0
    have hΔn_ite : ∀ t n ω, Δn t n ω =
        if Z t ω then (if ω ∈ A t n then y t true / p t ω - (y t true - y t false) else 0)
        else (if ω ∈ A t n then -(y t false / (1 - p t ω)) - (y t true - y t false) else 0) :=
      fun t n ω ↦ by dsimp only [Δn, Δ]; rw [ipwRoundEstimate_def]; split_ifs <;> rfl
    have hΔn_branches : ∀ t n,
        let a := fun ω ↦ if ω ∈ A t n then y t true / p t ω - (y t true - y t false) else 0
        let b := fun ω ↦
          if ω ∈ A t n then -(y t false / (1 - p t ω)) - (y t true - y t false) else 0
        StronglyMeasurable[ℱ t] a ∧ StronglyMeasurable[ℱ t] b ∧
        (∀ ω, |a ω| ≤ |y t true| * ((n : ℝ) + 1) + |y t true - y t false|) ∧
        (∀ ω, |b ω| ≤ |y t false| * ((n : ℝ) + 1) + |y t true - y t false|) := fun t n ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩
      · let _ : MeasurableSpace Ω := ℱ t
        exact StronglyMeasurable.ite (hA_meas t n)
          ((stronglyMeasurable_const.div (hD.prob_stronglyMeasurable t)).sub
            stronglyMeasurable_const)
          stronglyMeasurable_const
      · let _ : MeasurableSpace Ω := ℱ t
        exact StronglyMeasurable.ite (hA_meas t n)
          ((stronglyMeasurable_const.div
            (stronglyMeasurable_const.sub (hD.prob_stronglyMeasurable t))).neg.sub
            stronglyMeasurable_const)
          stronglyMeasurable_const
      · intro ω; dsimp only; split_ifs with hω
        · have hinv : 1 / p t ω ≤ (n : ℝ) + 1 :=
            (one_div_le (by positivity) (hD.prob_pos t ω)).mp hω.1
          calc
            |y t true / p t ω - (y t true - y t false)|
              ≤ |y t true / p t ω| + |y t true - y t false| := abs_sub _ _
            _ ≤ |y t true| * ((n : ℝ) + 1) + |y t true - y t false| := by
                rw [abs_div, abs_of_pos (hD.prob_pos t ω), div_eq_mul_inv, ← one_div]
                have := mul_le_mul_of_nonneg_left hinv (abs_nonneg (y t true))
                linarith
        · rw [abs_zero]; positivity
      · intro ω; dsimp only; split_ifs with hω
        · have hinv : 1 / (1 - p t ω) ≤ (n : ℝ) + 1 :=
            (one_div_le (by positivity) (hD.one_sub_prob_pos t ω)).mp hω.2
          calc
            |-(y t false / (1 - p t ω)) - (y t true - y t false)|
              ≤ |-(y t false / (1 - p t ω))| + |y t true - y t false| := abs_sub _ _
            _ ≤ |y t false| * ((n : ℝ) + 1) + |y t true - y t false| := by
                rw [abs_neg, abs_div, abs_of_pos (hD.one_sub_prob_pos t ω), div_eq_mul_inv,
                  ← one_div]
                have := mul_le_mul_of_nonneg_left hinv (abs_nonneg (y t false))
                linarith
        · rw [abs_zero]; positivity
    have hΔn_bdd : ∀ t n, ∀ ω, |Δn t n ω| ≤
        max (|y t true| * ((n : ℝ) + 1) + |y t true - y t false|)
          (|y t false| * ((n : ℝ) + 1) + |y t true - y t false|) := fun t n ω ↦ by
      rw [hΔn_ite t n ω]
      obtain ⟨_, _, ha_b, hb_b⟩ := hΔn_branches t n
      dsimp only at ha_b hb_b
      cases hZ : Z t ω
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hb_b ω).trans (le_max_right _ _)
      · simp only [↓reduceIte]
        exact (ha_b ω).trans (le_max_left _ _)
    have hΔn_ce : ∀ t n, P[Δn t n | ℱ t] =ᵐ[P] 0 := fun t n ↦ by
      obtain ⟨ha_m, hb_m, ha_b, hb_b⟩ := hΔn_branches t n
      have heq : Δn t n = fun ω ↦
          if Z t ω then (if ω ∈ A t n then y t true / p t ω - (y t true - y t false) else 0)
          else (if ω ∈ A t n then -(y t false / (1 - p t ω)) - (y t true - y t false) else 0) :=
        funext (hΔn_ite t n)
      rw [heq]
      refine (hD.condExp_ite_treatment ha_m hb_m ha_b hb_b).trans
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.zero_apply]
      split_ifs
      · have hp0 := (hD.prob_pos t ω).ne'; have hp1 := (hD.one_sub_prob_pos t ω).ne'
        field_simp [hp0, hp1]; ring
      · ring
    have hΔ_sq_eq : ∀ t < T,
        Integrable (fun ω ↦ Δ t ω ^ 2) P ∧
        ∫ ω, Δ t ω ^ 2 ∂P = ∫ ω, neymanObjective y t (p t ω) ∂P - (y t true - y t false) ^ 2 := by
      intro t ht
      have hsq_meas : StronglyMeasurable (fun ω ↦ Δ t ω ^ 2) :=
        ((hΔ_meas t).mono (ℱ.le (t + 1))).pow 2
      have hgn_meas : ∀ n, StronglyMeasurable (fun ω ↦ Δn t n ω ^ 2) := fun n ↦ by
        let _ : MeasurableSpace Ω := m0
        exact ((hΔ_meas t).mono (ℱ.le (t + 1))).ite (ℱ.le t _ (hA_meas t n))
          stronglyMeasurable_const |>.pow 2
      have hgn_int_eq : ∀ n, ∫ ω, Δn t n ω ^ 2 ∂P =
          ∫ ω, (if ω ∈ A t n then neymanObjective y t (p t ω) - (y t true - y t false) ^ 2 else 0)
            ∂P := fun n ↦ by
        obtain ⟨ha_m, hb_m, ha_b, hb_b⟩ := hΔn_branches t n
        have ha2 : StronglyMeasurable[ℱ t]
            (fun ω ↦ (if ω ∈ A t n then y t true / p t ω - (y t true - y t false) else 0) ^ 2) :=
          ha_m.pow 2
        have hb2 : StronglyMeasurable[ℱ t] (fun ω ↦
            (if ω ∈ A t n then -(y t false / (1 - p t ω)) - (y t true - y t false) else 0) ^ 2) :=
          hb_m.pow 2
        have hpow_eq : (fun ω ↦ Δn t n ω ^ 2) = fun ω ↦ if Z t ω then
            (if ω ∈ A t n then y t true / p t ω - (y t true - y t false) else 0) ^ 2
            else (if ω ∈ A t n then
              -(y t false / (1 - p t ω)) - (y t true - y t false) else 0) ^ 2 := by
          ext ω; rw [hΔn_ite t n ω]; split_ifs <;> rfl
        rw [hpow_eq, hD.integral_ite_treatment ha2 hb2
          (Ba := (|y t true| * ((n : ℝ) + 1) + |y t true - y t false|) ^ 2)
          (Bb := (|y t false| * ((n : ℝ) + 1) + |y t true - y t false|) ^ 2)
          (fun ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_b ω) 2)
          (fun ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_b ω) 2)]
        congr 1; ext ω
        split_ifs
        · have hp0 := (hD.prob_pos t ω).ne'; have hp1 := (hD.one_sub_prob_pos t ω).ne'
          simp only [neymanObjective_def]; field_simp [hp0, hp1]; ring
        · ring
      have hgn_le : ∀ n, ∫ ω, Δn t n ω ^ 2 ∂P ≤ ∫ ω, neymanObjective y t (p t ω) ∂P := fun n ↦ by
        rw [hgn_int_eq n]
        have hrhs_int : Integrable
            (fun ω ↦ if ω ∈ A t n then
              neymanObjective y t (p t ω) - (y t true - y t false) ^ 2 else 0) P :=
          (((h_int t ht).sub (integrable_const ((y t true - y t false) ^ 2))).indicator
            (ℱ.le t _ (hA_meas t n))).congr
            (Filter.Eventually.of_forall fun ω ↦ by
              by_cases hω : ω ∈ A t n <;> simp [hω])
        refine integral_mono hrhs_int (h_int t ht) fun ω ↦ ?_
        have hney_nn : 0 ≤ neymanObjective y t (p t ω) := by
          rw [neymanObjective_def]
          exact add_nonneg (div_nonneg (sq_nonneg _) (hD.prob_pos t ω).le)
            (div_nonneg (sq_nonneg _) (hD.one_sub_prob_pos t ω).le)
        split_ifs <;> linarith [sq_nonneg (y t true - y t false)]
      have hΔ_sq_int : Integrable (fun ω ↦ Δ t ω ^ 2) P :=
        integrable_of_monotone_bdd_nonneg hsq_meas.aestronglyMeasurable (fun _ ↦ sq_nonneg _)
          (fun n ↦ (hgn_meas n).aestronglyMeasurable) (fun _ _ ↦ sq_nonneg _)
          (fun ω n m hnm ↦ by
            dsimp only [Δn]; split_ifs with hn hm hm
            · exact le_rfl
            · exact absurd (hA_mono t n m hnm hn) hm
            · norm_num; exact sq_nonneg _
            · exact le_rfl)
          (fun ω ↦ by
            obtain ⟨N, hN⟩ := hA_ev t ω
            exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
              dsimp only [Δn]
              exact (congrArg (· ^ 2) (ite_eq_left_iff.mpr fun h ↦ absurd (hN n hn) h)).symm⟩))
          (fun n ↦ (hgn_meas n).aestronglyMeasurable |> fun hm ↦
            Integrable.of_bound hm
              ((max (|y t true| * ((n : ℝ) + 1) + |y t true - y t false|)
                (|y t false| * ((n : ℝ) + 1) + |y t true - y t false|)) ^ 2)
              (Filter.Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) (hΔn_bdd t n ω) 2))
          hgn_le
      refine ⟨hΔ_sq_int, ?_⟩
      have hlhs_to : Filter.Tendsto (fun n ↦ ∫ ω, Δn t n ω ^ 2 ∂P) Filter.atTop
          (nhds (∫ ω, Δ t ω ^ 2 ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun ω ↦ Δ t ω ^ 2)
          (fun n ↦ (hgn_meas n).aestronglyMeasurable) hΔ_sq_int
          (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [Δn]; split_ifs
            · exact le_rfl
            · norm_num; exact sq_nonneg _)
          (Filter.Eventually.of_forall fun ω ↦ by
            obtain ⟨N, hN⟩ := hA_ev t ω
            exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
              dsimp only [Δn]
              exact (congrArg (· ^ 2) (ite_eq_left_iff.mpr fun h ↦ absurd (hN n hn) h)).symm⟩))
      have hrhs_to : Filter.Tendsto (fun n ↦ ∫ ω, Δn t n ω ^ 2 ∂P) Filter.atTop
          (nhds (∫ ω, neymanObjective y t (p t ω) ∂P - (y t true - y t false) ^ 2)) := by
        simp_rw [hgn_int_eq]
        let F_rhs : ℕ → Ω → ℝ := fun n ω ↦
          if ω ∈ A t n then neymanObjective y t (p t ω) - (y t true - y t false) ^ 2 else 0
        have hdom_int : Integrable
            (fun ω ↦ neymanObjective y t (p t ω) + (y t true - y t false) ^ 2) P :=
          (h_int t ht).add (integrable_const ((y t true - y t false) ^ 2))
        have hconv := tendsto_integral_of_dominated_convergence
          (fun ω ↦ neymanObjective y t (p t ω) + (y t true - y t false) ^ 2)
          (F := F_rhs)
          (f := fun ω ↦ neymanObjective y t (p t ω) - (y t true - y t false) ^ 2)
          (fun n ↦ (((h_int t ht).sub
            (integrable_const ((y t true - y t false) ^ 2))).aestronglyMeasurable.indicator
              (ℱ.le t _ (hA_meas t n))).congr (Filter.Eventually.of_forall fun ω ↦ by
                dsimp only [F_rhs]; by_cases hω : ω ∈ A t n <;> simp [hω]))
          hdom_int
          (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
            have hney_nn : 0 ≤ neymanObjective y t (p t ω) := by
              rw [neymanObjective_def]
              exact add_nonneg (div_nonneg (sq_nonneg _) (hD.prob_pos t ω).le)
                (div_nonneg (sq_nonneg _) (hD.one_sub_prob_pos t ω).le)
            rw [Real.norm_eq_abs]
            dsimp only [F_rhs]; split_ifs
            · exact (abs_sub _ _).trans (by
                rw [abs_of_nonneg hney_nn, abs_of_nonneg (sq_nonneg _)])
            · rw [abs_zero]; positivity)
          (Filter.Eventually.of_forall fun ω ↦ by
            obtain ⟨N, hN⟩ := hA_ev t ω
            exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
              dsimp only [F_rhs]
              exact (ite_eq_left_iff.mpr fun h ↦ absurd (hN n hn) h).symm⟩))
        rwa [integral_sub (h_int t ht) (integrable_const _), integral_const, probReal_univ,
          one_smul] at hconv
      exact tendsto_nhds_unique hlhs_to hrhs_to
    have hΔ_mem2 : ∀ t < T, MemLp (Δ t) 2 P := fun t ht ↦
      (memLp_two_iff_integrable_sq ((hΔ_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable).mpr
        (hΔ_sq_eq t ht).1
    have hint_prod : ∀ s < T, ∀ t < T, Integrable (fun ω ↦ Δ s ω * Δ t ω) P := fun s hs t ht ↦
      (hΔ_mem2 s hs).integrable_mul (hΔ_mem2 t ht)
    have hΔ_orth : ∀ s t : ℕ, s < t → t < T → ∫ ω, Δ s ω * Δ t ω ∂P = 0 := by
      intro s t hst htT
      have hsT : s < T := hst.trans htT
      have hs_meas : StronglyMeasurable[ℱ t] (Δ s) :=
        (hΔ_meas s).mono (ℱ.mono (Nat.succ_le_of_lt hst))
      have hprod_to : Filter.Tendsto (fun n ↦ ∫ ω, Δ s ω * Δn t n ω ∂P) Filter.atTop
          (nhds (∫ ω, Δ s ω * Δ t ω ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun ω ↦ |Δ s ω * Δ t ω|)
          (fun n ↦ by
            let _ : MeasurableSpace Ω := m0
            have hm_dn : AEStronglyMeasurable (Δn t n) P :=
              ((hΔ_meas t).mono (ℱ.le (t + 1))).ite (ℱ.le t _ (hA_meas t n))
                stronglyMeasurable_const |>.aestronglyMeasurable
            exact ((hs_meas.mono (ℱ.le t)).aestronglyMeasurable).mul hm_dn)
          (hint_prod s hsT t htT).abs
          (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            dsimp only [Δn]; split_ifs
            · exact le_rfl
            · rw [abs_zero, mul_zero]; positivity)
          (Filter.Eventually.of_forall fun ω ↦ by
            obtain ⟨N, hN⟩ := hA_ev t ω
            exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
              dsimp only [Δn]
              exact (congrArg (Δ s ω * ·) (ite_eq_left_iff.mpr fun h ↦ absurd (hN n hn) h)).symm⟩))
      have hterm_zero : ∀ n, ∫ ω, Δ s ω * Δn t n ω ∂P = 0 := fun n ↦ by
        let B := max (|y t true| * ((n : ℝ) + 1) + |y t true - y t false|)
          (|y t false| * ((n : ℝ) + 1) + |y t true - y t false|)
        have hdn_meas : AEStronglyMeasurable (Δn t n) P := by
          let _ : MeasurableSpace Ω := m0
          exact (((hΔ_meas t).mono (ℱ.le (t + 1))).ite (ℱ.le t _ (hA_meas t n))
            stronglyMeasurable_const).aestronglyMeasurable
        have hdn_int : Integrable (Δn t n) P :=
          Integrable.of_bound hdn_meas B (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hΔn_bdd t n ω)
        have hsn_int : Integrable (Δ s * Δn t n) P := by
          have hcomm : Δ s * Δn t n = fun ω ↦ Δn t n ω * Δ s ω := by
            ext ω; dsimp only [Pi.mul_apply]; ring
          rw [hcomm]
          exact (hΔ_int s).bdd_mul hdn_meas (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hΔn_bdd t n ω)
        have hce : P[Δ s * Δn t n | ℱ t] =ᵐ[P] 0 := by
          filter_upwards [condExp_mul_of_aestronglyMeasurable_left
              (hs_meas.aestronglyMeasurable) hsn_int hdn_int, hΔn_ce t n] with ω h1 h2
          simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
          rw [h1, h2, mul_zero]
        rw [← integral_condExp (ℱ.le t)]
        exact (integral_congr_ae hce).trans (by simp)
      simp_rw [hterm_zero] at hprod_to
      exact tendsto_nhds_unique hprod_to tendsto_const_nhds
    have hipw_eq : adaptiveIPW y p Z T =
        fun ω ↦ ate y T + (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Δ t ω := by
      ext ω
      simp only [adaptiveIPW_def, ate_def, Δ, Finset.sum_sub_distrib]
      ring
    have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, Δ t ω) P :=
      integrable_finset_sum_fun (Finset.range T) _ fun t _ ↦ hΔ_int t
    have hsum_sq_int : Integrable (fun ω ↦ (∑ t ∈ Finset.range T, Δ t ω) ^ 2) P := by
      have heq : (fun ω ↦ (∑ t ∈ Finset.range T, Δ t ω) ^ 2) =
          fun ω ↦ ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, Δ s ω * Δ t ω := by
        ext ω
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
      rw [heq]
      refine integrable_finset_sum_fun (Finset.range T) _ fun s hs ↦ ?_
      exact integrable_finset_sum_fun (Finset.range T) _ fun t ht ↦
        hint_prod s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht)
    have hmem2 : MemLp (fun ω ↦ ∑ t ∈ Finset.range T, Δ t ω) 2 P :=
      (memLp_two_iff_integrable_sq hsum_int.aestronglyMeasurable).mpr hsum_sq_int
    have hvar_shift : ProbabilityTheory.variance (adaptiveIPW y p Z T) P =
        (1 / (T : ℝ)) ^ 2 * ProbabilityTheory.variance (fun ω ↦ ∑ t ∈ Finset.range T, Δ t ω) P := by
      rw [hipw_eq,
        ProbabilityTheory.variance_const_add
          (hsum_int.aestronglyMeasurable.const_mul (1 / (T : ℝ))),
        ProbabilityTheory.variance_const_mul]
    rw [hvar_shift, ProbabilityTheory.variance_eq_sub hmem2]
    have hsum_mean_zero : P[fun ω ↦ ∑ t ∈ Finset.range T, Δ t ω] = 0 := by
      rw [integral_finset_sum_fun (Finset.range T) _ fun t _ ↦ hΔ_int t]
      simp [hΔ_mean]
    rw [hsum_mean_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    have hsq_expand :
        P[(fun ω ↦ ∑ t ∈ Finset.range T, Δ t ω) ^ 2] =
          ∑ t ∈ Finset.range T, ∫ ω, Δ t ω ^ 2 ∂P := by
      have heq : ((fun ω ↦ ∑ t ∈ Finset.range T, Δ t ω) ^ 2) =
          fun ω ↦ ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, Δ s ω * Δ t ω := by
        ext ω
        dsimp
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
      have hinner_int : ∀ s ∈ Finset.range T,
          Integrable (fun ω ↦ ∑ t ∈ Finset.range T, Δ s ω * Δ t ω) P := fun s hs ↦
        integrable_finset_sum_fun (Finset.range T) _ fun t ht ↦
          hint_prod s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht)
      rw [heq, integral_finset_sum_fun (Finset.range T) _ hinner_int]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsT : s < T := Finset.mem_range.mp hs
      rw [integral_finset_sum_fun (Finset.range T) _ (fun t ht ↦
          hint_prod s hsT t (Finset.mem_range.mp ht)),
        ← Finset.add_sum_erase _ _ hs]
      have hoff : ∑ t ∈ (Finset.range T).erase s, ∫ ω, Δ s ω * Δ t ω ∂P = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have htT : t < T := Finset.mem_range.mp (Finset.mem_of_mem_erase ht)
        have hne : t ≠ s := (Finset.mem_erase.mp ht).1
        rcases lt_or_gt_of_ne hne with hts | hst
        · have hcomm : (fun ω ↦ Δ s ω * Δ t ω) = fun ω ↦ Δ t ω * Δ s ω := by ext ω; ring
          rw [hcomm]
          exact hΔ_orth t s hts hsT
        · exact hΔ_orth s t hst htT
      rw [hoff, add_zero]
      simp [sq]
    rw [hsq_expand]
    have hcongr : ∑ t ∈ Finset.range T, ∫ ω, Δ t ω ^ 2 ∂P =
        ∑ t ∈ Finset.range T,
          (∫ ω, neymanObjective y t (p t ω) ∂P - (y t true - y t false) ^ 2) :=
      Finset.sum_congr rfl fun t ht ↦ (hΔ_sq_eq t (Finset.mem_range.mp ht)).2
    rw [hcongr, Finset.sum_sub_distrib, designIndependentVarianceConst_def]
    ring

end AdaptiveDesigns

end Papers.arxiv_2502_17427
