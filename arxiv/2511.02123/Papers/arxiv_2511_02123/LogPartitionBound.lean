module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2511_02123.Defs
public import Papers.arxiv_2511_02123.LinearBandits

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Log-Partition Potential Bounds for Finite and Infinite Function Classes

Formalization of the finite-class singleton and uniform-prior bounds on the log-partition
potentials $Z_t$ and $Z = 1 \vee \max_{t \in [T]} Z_t$ (Section 6.2, line 467; Appendix B,
line 657) together with the $\ell_\infty$-ball covering bound and linear-bandit parameter-ball
inclusion for general/infinite function classes (Appendix B, Lemma B.3, proved
in Appendix C.2) from Xuheng Li and Quanquan Gu, *Variance-Aware Feel-Good Thompson Sampling for
Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.logPartitionStep_le_neg_log_singleton`,
  `Papers.arxiv_2511_02123.logPartitionStep_le_log_one_div_singleton`,
  `Papers.arxiv_2511_02123.logPartitionMax_le_of_singleton`: general realizable singleton-atom
  bounds $Z_t \le -\log p_0(\{f_*\}) = \log(1 / p_0(\{f_*\}))$ and
  $Z \le \max\{1, -\log p_0(\{f_*\})\}$.
* `Papers.arxiv_2511_02123.isProbabilityMeasure_uniformOfFinset`,
  `Papers.arxiv_2511_02123.logPartitionStep_le_log_card_of_uniformOn`,
  `Papers.arxiv_2511_02123.logPartitionMax_le_of_uniformOn`,
  `Papers.arxiv_2511_02123.logPartitionStep_le_log_card_of_uniformOfFinset`,
  `Papers.arxiv_2511_02123.logPartitionMax_le_of_uniformOfFinset`: finite-class uniform-prior
  specializations $Z_t \le \log |\mathcal{F}|$ and $Z \le \max\{1, \log |\mathcal{F}|\}$ for both
  `ProbabilityTheory.uniformOn` and `MeasureTheory.Measure.uniformOfFinset` (Section 6.2, line 467;
  Appendix B, line 657).
* `Papers.arxiv_2511_02123.supNormBall`, `Papers.arxiv_2511_02123.logPartitionRadius`,
  `Papers.arxiv_2511_02123.neg_fgtsVaCenteredPotential_ge_of_mem_supNormBall`: uniform
  $\delta$-neighborhood $\mathcal{F}_\delta(f_*)$, radius
  $\delta = \frac{\alpha^2}{2T} \min\{1, \sigma^{-1}\}$, and pointwise potential lower bound on
  $\mathcal{F}_\delta(f_*)$ (Appendix C.2, Eq. `(C.5)`).
* `Papers.arxiv_2511_02123.logPartitionStep_le_of_supNormBall`,
  `Papers.arxiv_2511_02123.logPartitionMax_le_of_supNormBall`,
  `Papers.arxiv_2511_02123.logPartitionMax_le_of_supNormBall_lower_bound`,
  `linRewardFn_mem_supNormBall_of_norm_sub_le`: Lemma B.3 for every step potential $Z_t$, its
  $\max\{1, \cdot\}$-repaired envelope
  bound and prior-mass lower-bound corollary for $Z$, and the Euclidean parameter-ball inclusion
  $\{\theta \in \Theta : \|\theta - \theta_*\|_2 \le \delta\} \subseteq \mathcal{F}_\delta(f_*)$
  for linear contextual bandits (Lemma B.3, line 669).
* `Papers.arxiv_2511_02123.exists_counterexample_lemma_Z_lt_one`: non-degenerate contextual
  bandit instance ($|\mathcal{F}| = 2$, uniform prior $p_0$, strictly positive Rademacher noise
  with $\sigma_s = 1 / 2 > 0$, $\mathrm{dc}_{1, \alpha^{-2}, T}(\mathcal{F}) \ge 3 / 8$,
  $\alpha = 1 / \sqrt{T}$, and $c = 2 \sqrt{Z / \mathrm{dc}_{1, \alpha^{-2}, T}(\mathcal{F})}$)
  satisfying all standing hypotheses of Lemma B.3 for which
  $\log(1 / p_0(\mathcal{F}_\delta(f_*))) + \alpha / 2 + c / \sqrt{T} < 1 = Z$.

## Source correspondence

* `camera_ready.tex`:
  * Section 6.2 (lines 465–468) and Appendix B (line 657):
    `logPartitionStep_le_neg_log_singleton`, `logPartitionStep_le_log_card_of_uniformOn`,
    `logPartitionMax_le_of_uniformOn`, `logPartitionStep_le_log_card_of_uniformOfFinset`,
    `logPartitionMax_le_of_uniformOfFinset`.
  * Appendix B, Lemma B.3 (`\label{lemma:Z}`, lines 660–670) and Appendix C.2 (lines 717–738):
    `supNormBall`, `logPartitionRadius`, `neg_fgtsVaCenteredPotential_ge_of_mem_supNormBall`,
    `logPartitionStep_le_of_supNormBall`, `logPartitionMax_le_of_supNormBall`,
    `logPartitionMax_le_of_supNormBall_lower_bound`,
    `linRewardFn_mem_supNormBall_of_norm_sub_le`.

## Formalization Notes

* **Floor $Z \ge 1$ in Lemma B.3 (`\label{lemma:Z}`, `arXiv:2511.02123v1`, Appendix B Eq. (B.2)
  line 610 & Lemma B.3 lines 660–668; Appendix C.2 lines 723–736)**:
  Appendix B, Eq. (B.2) defines $Z = 1 \vee \sup_{\{\bar\sigma_t\}_{t \in [T]}} \max_{t \in [T]}
  Z_t \ge 1$ (using $Z \ge 1$ in the proof of Theorem B.1 at line 654), whereas Lemma B.3 states
  $Z \le \log(1 / p_0(\mathcal{F}_\delta(f_*))) + \alpha / 2 + c / \sqrt{T}$ without taking
  $\max\{1, \cdot\}$ (and similarly line 657 writes $Z \le \log |\mathcal{F}|$ without
  $\max\{1, \cdot\}$ when $|\mathcal{F}| \in \{1, 2\}$). On the non-degenerate two-function class
  $\mathcal{F} = \{0, 1\}$ ($|\mathcal{F}| = 2$) under uniform prior
  $p_0 = \mathrm{Unif}(\mathcal{F})$ with $T = 400$, $\alpha = 1 / \sqrt{T} = 1 / 20$,
  non-constant Rademacher noise $\pm 1 / 4$ ($\sigma_s = 1 / 2 > 0$, $\sigma = 1$),
  $\mathrm{dc}_{1, 400, 400}(\mathcal{F}) \ge 3 / 8$, and exact Theorem B.1 / Theorem 5.4 scale
  $c = 2 \sqrt{Z / \mathrm{dc}_{1, 400, 400}(\mathcal{F})} < 4$, one has
  $\delta = 1 / 320000 < 1$, $\mathcal{F}_\delta(f_*) = \{f_*\}$,
  $p_0(\mathcal{F}_\delta(f_*)) = 1 / 2$, and $\log 2 + 1 / 40 + c / 20 < 37 / 40 < 1 = Z$
  (`exists_counterexample_lemma_Z_lt_one`). The proof in Appendix C.2 establishes the unfloored
  bound for every step potential $Z_t$ (`logPartitionStep_le_of_supNormBall`), which yields the
  repaired bound $Z \le \max\{1, \log(1 / p_0(\mathcal{F}_\delta(f_*))) + \alpha / 2 +
  c / \sqrt{T}\}$ (`logPartitionMax_le_of_supNormBall`). In addition, passing from line 723 to
  Eq. `(C.5)` (line 724) omits the factor of $2$ on $|\epsilon_s|\delta$; restoring
  $2|\epsilon_s|\delta$ in `neg_fgtsVaCenteredPotential_ge_of_mem_supNormBall` preserves the
  stated $\alpha / 2 + c / \sqrt{T}$ bound in Lemma B.3 because the sum over $s < t$ contains at
  most $T - 1$ terms.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Singleton-Atom and Finite Uniform-Prior Log-Partition Bounds -/

section FinitePriorBounds

variable {𝒳 𝒜 Ω : Type*}

/-- Finite-sum integrability and Bochner integral linearity over a `Finset`. -/
private lemma integrable_and_integral_finset_sum {ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hint_a : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨hint_a.add hint_s, (integral_add hint_a hint_s).trans (by rw [heq_s])⟩

/-- Under any probability measure `μ`, `(μ S).toReal ≤ 1`. -/
private lemma measure_toReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Set α) : (μ S).toReal ≤ 1 := by
  have hle : μ S ≤ μ Set.univ := measure_mono (Set.subset_univ S)
  rw [measure_univ] at hle
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Pointwise integrability of `f ↦ exp (-fgtsVaCenteredPotential ... ω f)` under any probability
prior `p₀` for a `[0, 1]`-bounded reward class `ℱ`. -/
private lemma integrable_exp_neg_centeredPotential
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (hact_ne : (actSet t (x t ω)).Nonempty)
    (hmeas_cent : AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    Integrable
      (fun f : ℱ ↦ Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f))
      p₀ := by
  simpa only [neg_one_mul] using InformationTheory.integrable_exp_mul_of_ae_abs_le hmeas_cent
    (ae_of_all p₀ fun f ↦
      abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet x a r t ω hact_ne f)
    (-1)

/-- Under `Ω`-measurability of the inner partition integral and `P`-integrability of observed
rewards `r`, the log-partition integrand in `logPartitionStep` is `P`-integrable. -/
theorem integrable_log_integral_exp_neg_centeredPotential [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ] {P : Measure Ω} [IsProbabilityMeasure P]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀] (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ} (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ) (t : Fin T)
    (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀)
    (hr_int : ∀ s : Fin t.1, Integrable (r ⟨s.1, Nat.lt_trans s.2 t.2⟩) P)
    (hpart_meas : AEStronglyMeasurable (fun ω ↦ ∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) P) :
    Integrable (fun ω ↦ Real.log (∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀)) P := by
  let M : Ω → ℝ := fun ω ↦ (∑ s : Fin t.1, |invVarWeight alpha sigma s.1| *
    (1 + 2 * |r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω|)) + |feelGoodCoeff c alpha sigma t.1|
  have hM_int : Integrable M P := (integrable_and_integral_finset_sum Finset.univ fun s _ ↦
    ((integrable_const 1).add ((hr_int s).norm.const_mul 2)).const_mul _).1.add (integrable_const _)
  refine hM_int.mono'
    (Real.measurable_log.comp_aemeasurable hpart_meas.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  set Zω := ∫ f : ℱ,
    Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀
  have hexp_int := integrable_exp_neg_centeredPotential hℱ f_star alpha c sigma actSet x a r
    t ω (hact_ne ω) (hmeas_cent ω)
  have hlow : Real.exp (-M ω) ≤ Zω := by
    refine (by simp [measureReal_def] : Real.exp (-M ω) = ∫ _ : ℱ, Real.exp (-M ω) ∂p₀).trans_le ?_
    exact integral_mono (integrable_const _) hexp_int fun f ↦ Real.exp_le_exp.mpr <| by
      linarith [(abs_le.mp (abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet
        x a r t ω (hact_ne ω) f)).2]
  have hhigh : Zω ≤ Real.exp (M ω) := by
    refine (integral_mono hexp_int (integrable_const (Real.exp (M ω))) fun f ↦
      Real.exp_le_exp.mpr ?_).trans_eq (by simp [measureReal_def])
    linarith [(abs_le.mp (abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet
      x a r t ω (hact_ne ω) f)).1]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨Real.log_exp (-M ω) ▸ Real.log_le_log (Real.exp_pos _) hlow,
    Real.log_exp (M ω) ▸ Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hhigh⟩

/-- For any probability prior `p₀` assigning positive mass to `{f_star}`, the step-`t`
log-partition potential satisfies $Z_t \le -\log p_0(\{f_*\})$. -/
theorem logPartitionStep_le_neg_log_singleton [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (hsing_meas : MeasurableSet ({f_star} : Set ℱ)) (hsing_pos : 0 < (p₀ {f_star}).toReal)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionStep P p₀ f_star alpha c sigma actSet x a r t ≤
      -Real.log ((p₀ {f_star}).toReal) := by
  rw [logPartitionStep_def, ← integral_neg]
  have hpoint : ∀ ω : Ω, -Real.log (∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) ≤
      -Real.log ((p₀ {f_star}).toReal) := by
    intro ω
    have hexp_int := integrable_exp_neg_centeredPotential hℱ f_star alpha c sigma actSet x a r
      t ω (hact_ne ω) (hmeas_cent ω)
    have hset_le := setIntegral_le_integral (s := ({f_star} : Set ℱ)) hexp_int
      (ae_of_all p₀ fun _ ↦ (Real.exp_pos _).le)
    have hcongr : ∫ f in ({f_star} : Set ℱ),
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀ =
        ∫ _ in ({f_star} : Set ℱ), (1 : ℝ) ∂p₀ :=
      setIntegral_congr_fun hsing_meas fun f hf ↦ by
        rw [Set.mem_singleton_iff.mp hf, fgtsVaCenteredPotential_self, neg_zero, Real.exp_zero]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hset_le
    exact neg_le_neg (Real.log_le_log hsing_pos hset_le)
  by_cases hint : Integrable (fun ω : Ω ↦ -Real.log (∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀)) P
  · exact (integral_mono hint (integrable_const _) hpoint).trans_eq (by simp [measureReal_def])
  · rw [integral_undef hint]
    exact neg_nonneg.mpr (Real.log_nonpos hsing_pos.le (measure_toReal_le_one p₀ {f_star}))

/-- Equivalent `log (1 / p₀ {f_star})` form of `logPartitionStep_le_neg_log_singleton`. -/
theorem logPartitionStep_le_log_one_div_singleton [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (hsing_meas : MeasurableSet ({f_star} : Set ℱ)) (hsing_pos : 0 < (p₀ {f_star}).toReal)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionStep P p₀ f_star alpha c sigma actSet x a r t ≤
      Real.log (1 / (p₀ {f_star}).toReal) := by
  rw [one_div, Real.log_inv]
  exact logPartitionStep_le_neg_log_singleton hℱ f_star hsing_meas hsing_pos alpha c sigma
    actSet x a r t hact_ne hmeas_cent

/-- Horizon log-partition bound $Z \le \max\{1, -\log p_0(\{f_*\})\}$ for any prior `p₀`
assigning positive mass to `{f_star}`. -/
theorem logPartitionMax_le_of_singleton [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (hsing_meas : MeasurableSet ({f_star} : Set ℱ)) (hsing_pos : 0 < (p₀ {f_star}).toReal)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ t ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionMax P p₀ f_star alpha c sigma actSet x a r ≤
      max 1 (-Real.log ((p₀ {f_star}).toReal)) := by
  rw [logPartitionMax_le_iff]
  exact ⟨le_max_left _ _, fun t ↦ (logPartitionStep_le_neg_log_singleton hℱ f_star hsing_meas
    hsing_pos alpha c sigma actSet x a r t (hact_ne t) (hmeas_cent t)).trans (le_max_right _ _)⟩

/-- Every real-valued function on a finite `MeasurableSingletonClass` type is measurable. -/
private lemma aemeasurable_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (g : α → ℝ) (μ : Measure α) : AEMeasurable g μ :=
  (show Measurable g from fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet).aemeasurable

/-- Evaluation of a finite sum of equally weighted Dirac measures on `Set.univ`. -/
private lemma finset_sum_smul_dirac_univ {α : Type*} [MeasurableSpace α] (s : Finset α)
    (w : ℝ≥0∞) : (∑ a ∈ s, w • Measure.dirac a) Set.univ = s.card * w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, add_one_mul, add_comm]

/-- `Measure.uniformOfFinset s` is a probability measure whenever `s` is nonempty. -/
theorem isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α] {s : Finset α}
    (hs : s.Nonempty) : IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset, finset_sum_smul_dirac_univ]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs))
    (ENNReal.natCast_ne_top s.card)

/-- **Finite-Class Uniform-Prior Step Bound (`ProbabilityTheory.uniformOn`)**:
when `ℱ` is finite and `p₀ = uniformOn Set.univ`, $Z_t \le \log |\mathcal{F}|$. -/
theorem logPartitionStep_le_log_card_of_uniformOn [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty) :
    logPartitionStep P (ProbabilityTheory.uniformOn (.univ : Set ℱ))
      f_star alpha c sigma actSet x a r t ≤ Real.log (Fintype.card ℱ) := by
  have : Nonempty ℱ := ⟨f_star⟩
  have hsing : (ProbabilityTheory.uniformOn (.univ : Set ℱ) ({f_star} : Set ℱ)).toReal =
      (Fintype.card ℱ : ℝ)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.div_eq_inv_mul,
      mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsing_pos : 0 < (ProbabilityTheory.uniformOn (.univ : Set ℱ) ({f_star} : Set ℱ)).toReal :=
    hsing ▸ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine (logPartitionStep_le_neg_log_singleton hℱ f_star (measurableSet_singleton f_star)
    hsing_pos alpha c sigma actSet x a r t hact_ne
    (fun _ ↦ aemeasurable_of_finite _ _)).trans_eq ?_
  rw [hsing, Real.log_inv, neg_neg]

/-- **Finite-Class Uniform-Prior Horizon Bound (`ProbabilityTheory.uniformOn`)**:
when `ℱ` is finite and `p₀ = uniformOn Set.univ`,
$Z \le \max\{1, \log |\mathcal{F}|\}$. -/
theorem logPartitionMax_le_of_uniformOn [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty) :
    logPartitionMax P (ProbabilityTheory.uniformOn (.univ : Set ℱ))
      f_star alpha c sigma actSet x a r ≤ max 1 (Real.log (Fintype.card ℱ)) := by
  rw [logPartitionMax_le_iff]
  exact ⟨le_max_left _ _, fun t ↦ (logPartitionStep_le_log_card_of_uniformOn hℱ f_star alpha c
    sigma actSet x a r t (hact_ne t)).trans (le_max_right _ _)⟩

/-- **Finite-Class Uniform-Prior Step Bound (`Measure.uniformOfFinset`)**:
when `ℱ` is finite and `p₀ = Measure.uniformOfFinset Finset.univ`,
$Z_t \le \log |\mathcal{F}|$. -/
theorem logPartitionStep_le_log_card_of_uniformOfFinset [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty) :
    logPartitionStep P (Measure.uniformOfFinset (Finset.univ : Finset ℱ))
      f_star alpha c sigma actSet x a r t ≤ Real.log (Fintype.card ℱ) := by
  have : Nonempty ℱ := ⟨f_star⟩
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset ℱ)) :=
    isProbabilityMeasure_uniformOfFinset Finset.univ_nonempty
  have hsing : (Measure.uniformOfFinset (Finset.univ : Finset ℱ) ({f_star} : Set ℱ)).toReal =
      (Fintype.card ℱ : ℝ)⁻¹ := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ f_star), Finset.card_univ,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsing_pos :
      0 < (Measure.uniformOfFinset (Finset.univ : Finset ℱ) ({f_star} : Set ℱ)).toReal :=
    hsing ▸ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine (logPartitionStep_le_neg_log_singleton hℱ f_star (measurableSet_singleton f_star)
    hsing_pos alpha c sigma actSet x a r t hact_ne
    (fun _ ↦ aemeasurable_of_finite _ _)).trans_eq ?_
  rw [hsing, Real.log_inv, neg_neg]

/-- **Finite-Class Uniform-Prior Horizon Bound (`Measure.uniformOfFinset`)**:
when `ℱ` is finite and `p₀ = Measure.uniformOfFinset Finset.univ`,
$Z \le \max\{1, \log |\mathcal{F}|\}$. -/
theorem logPartitionMax_le_of_uniformOfFinset [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty) :
    logPartitionMax P (Measure.uniformOfFinset (Finset.univ : Finset ℱ))
      f_star alpha c sigma actSet x a r ≤ max 1 (Real.log (Fintype.card ℱ)) := by
  rw [logPartitionMax_le_iff]
  exact ⟨le_max_left _ _, fun t ↦ (logPartitionStep_le_log_card_of_uniformOfFinset hℱ f_star
    alpha c sigma actSet x a r t (hact_ne t)).trans (le_max_right _ _)⟩

end FinitePriorBounds

/-! ### Sup-Norm Neighborhood $\mathcal{F}_\delta(f_*)$ and Lemma B.3 -/

section SupNormBallBounds

variable {𝒳 𝒜 Ω : Type*}

/-- Uniform (`L^∞`) `δ`-neighborhood $\mathcal{F}_\delta(f_*)$ around `f_star : ℱ` in `ℱ`. -/
def supNormBall {ℱ : Set (𝒳 × 𝒜 → ℝ)} (f_star : ℱ) (δ : ℝ) : Set ℱ :=
  {f : ℱ | ∀ z : 𝒳 × 𝒜, |f.1 z - f_star.1 z| ≤ δ}

/-- Unfolding lemma for `supNormBall`. -/
theorem supNormBall_def {ℱ : Set (𝒳 × 𝒜 → ℝ)} (f_star : ℱ) (δ : ℝ) :
    supNormBall f_star δ = {f : ℱ | ∀ z : 𝒳 × 𝒜, |f.1 z - f_star.1 z| ≤ δ} := by
  rfl

/-- Membership characterization for `supNormBall`. -/
@[simp, grind =]
theorem mem_supNormBall_iff {ℱ : Set (𝒳 × 𝒜 → ℝ)} {f_star f : ℱ} {δ : ℝ} :
    f ∈ supNormBall f_star δ ↔ ∀ z : 𝒳 × 𝒜, |f.1 z - f_star.1 z| ≤ δ := by
  rfl

/-- The ground-truth center `f_star` belongs to `supNormBall f_star δ` whenever `0 ≤ δ`. -/
theorem self_mem_supNormBall {ℱ : Set (𝒳 × 𝒜 → ℝ)} (f_star : ℱ) {δ : ℝ}
    (hδ : 0 ≤ δ) : f_star ∈ supNormBall f_star δ := by
  simp [hδ]

/-- Sup-norm neighborhood radius $\delta = \frac{\alpha^2}{2T} \min\{1, \sigma^{-1}\}$. -/
noncomputable def logPartitionRadius (alpha sigmaMax : ℝ) (T : ℕ) : ℝ :=
  alpha ^ 2 / (2 * (T : ℝ)) * min 1 sigmaMax⁻¹

/-- Unfolding lemma for `logPartitionRadius`. -/
theorem logPartitionRadius_def (alpha sigmaMax : ℝ) (T : ℕ) :
    logPartitionRadius alpha sigmaMax T = alpha ^ 2 / (2 * (T : ℝ)) * min 1 sigmaMax⁻¹ := by
  rfl

/-- Strict positivity of `logPartitionRadius` for `1 ≤ T`, `0 < alpha`, and `0 < sigmaMax`. -/
theorem logPartitionRadius_pos {alpha sigmaMax : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha : 0 < alpha) (hsigmaMax : 0 < sigmaMax) :
    0 < logPartitionRadius alpha sigmaMax T := by
  rw [logPartitionRadius_def]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact mul_pos (div_pos (sq_pos_of_pos halpha) (by positivity))
    (lt_min zero_lt_one (inv_pos.mpr hsigmaMax))

/-- **Pointwise Lower Bound on $\mathcal{F}_\delta(f_*)$**:
for any `f ∈ supNormBall f_star δ`, under the additive noise model
`r s ω = f_star (x s ω, a s ω) + eps s ω` and `0 ≤ c`,
`-fgtsVaCenteredPotential ... ω f ≥ -(∑ s < t, η_s (2 |eps_s| δ + δ^2)) - λ_t δ`. -/
theorem neg_fgtsVaCenteredPotential_ge_of_mem_supNormBall
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} (hc : 0 ≤ c) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r eps : Fin T → Ω → ℝ)
    (t : Fin T) (ω : Ω) (hact_ne : (actSet t (x t ω)).Nonempty)
    (hr : ∀ s : Fin T, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    {δ : ℝ} {f : ℱ} (hf : f ∈ supNormBall f_star δ) :
    -(∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| * δ + δ ^ 2)) -
      feelGoodCoeff c alpha sigma t.1 * δ ≤
      -fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f := by
  obtain ⟨a₀, ha₀⟩ := hact_ne
  rw [fgtsVaCenteredPotential_def]
  have hsum : ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
      sqLossDiff f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) ≤
      ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| * δ + δ ^ 2) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
    have hinv_nonneg : 0 ≤ invVarWeight alpha sigma s.1 := by
      change 0 ≤ ((regStd alpha sigma s.1) ^ 2)⁻¹
      positivity
    apply mul_le_mul_of_nonneg_left _ hinv_nonneg
    rw [hr s', sqLossDiff_add_noise, leastSqErr_def]
    have hd : |f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω)| ≤ δ :=
      mem_supNormBall_iff.mp hf (x s' ω, a s' ω)
    have hsq : (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω)) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have habs : |-2 * eps s' ω * (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω))| ≤
        2 * |eps s' ω| * δ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    linarith [le_abs_self (-2 * eps s' ω * (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω)))]
  have hfg : -δ ≤ feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω) :=
    neg_le_feelGoodTerm_of_abs_sub_le ⟨a₀, ha₀⟩ hℱ f.2 f_star.2
      fun act _ ↦ mem_supNormBall_iff.mp hf (x t ω, act)
  have hcoeff_nonneg : 0 ≤ feelGoodCoeff c alpha sigma t.1 := by
    change 0 ≤ c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) / (regStd alpha sigma t.1) ^ 2
    positivity
  linarith [mul_le_mul_of_nonneg_left hfg hcoeff_nonneg]

/-- Integrability of `|eps|` deduced from `IsCondSubgaussianNoise`. -/
private lemma integrable_abs_of_isCondSubgaussianNoise (G : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (hG : G ≤ mΩ) {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {eps : Ω → ℝ} (heps_meas : AEStronglyMeasurable eps P) {sigmaSq : ℝ}
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    Integrable (fun ω ↦ |eps ω|) P := by
  obtain ⟨hint_sq, _⟩ := integral_sq_le_of_isCondSubgaussianNoise G hG heps_meas hsub
  have habs_meas : AEStronglyMeasurable (fun ω ↦ |eps ω|) P := by
    simpa only [Real.norm_eq_abs] using heps_meas.norm
  refine (hint_sq.add (integrable_const 1)).mono' habs_meas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|eps ω| - 1), sq_abs (eps ω)]

/-- Cumulative regularized variance bound $\Lambda_k \le k \cdot \max\{\sigma, 1\}^2$ when
$\sigma_s \le \sigma$ for all $s < k$ and $0 < \alpha \le 1$. -/
private lemma cumRegVar_le_mul_max_sq {alpha sigmaMax : ℝ} (halpha_pos : 0 < alpha)
    (halpha_le : alpha ≤ 1) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax) {k : ℕ} (hk : k ≤ T) :
    cumRegVar alpha sigma k ≤ (k : ℝ) * (max sigmaMax 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [cumRegVar_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
    have hj_lt : j < T := Nat.lt_of_succ_le hk
    have hih := ih hj_lt.le
    have hreg_le : regStd alpha sigma j ≤ max sigmaMax 1 := by
      change max (sigma j) alpha ≤ max sigmaMax 1
      exact max_le ((hsigma_le ⟨j, hj_lt⟩).trans (le_max_left _ _))
        (halpha_le.trans (le_max_right _ _))
    nlinarith [regStd_pos halpha_pos sigma j, lt_of_lt_of_le zero_lt_one (le_max_right sigmaMax 1)]

/-- Core sup-norm neighborhood log-partition bound parameterized by `1 ≤ T` so step and horizon
theorems share one proof. -/
private lemma logPartitionStep_le_of_supNormBall_aux [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hc : 0 ≤ c) (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet (supNormBall f_star (logPartitionRadius alpha sigmaMax T)))
    (hball_pos : 0 < (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionStep P p₀ f_star alpha c sigma actSet x a r t ≤
      Real.log (1 / (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal) +
        alpha / 2 + c / Real.sqrt T := by
  set δ := logPartitionRadius alpha sigmaMax T
  set B := supNormBall f_star δ
  have hT_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hδ_pos : 0 < δ := logPartitionRadius_pos hT halpha_pos hsigmaMax
  have hlog_nonneg : 0 ≤ Real.log (1 / (p₀ B).toReal) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hball_pos.le (measure_toReal_le_one p₀ B))
  rw [logPartitionStep_def, ← integral_neg]
  by_cases hint : Integrable (fun ω : Ω ↦ -Real.log (∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀)) P
  · set C₀ := Real.log (1 / (p₀ B).toReal) + feelGoodCoeff c alpha sigma t.1 * δ
    let g : Fin t.1 → Ω → ℝ := fun s ω ↦ invVarWeight alpha sigma s.1 *
      (2 * |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| * δ + δ ^ 2)
    let R : Ω → ℝ := fun ω ↦ C₀ + ∑ s : Fin t.1, g s ω
    have hpoint : ∀ ω : Ω, -Real.log (∫ f : ℱ,
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) ≤ R ω := by
      intro ω
      set L := -(∑ s : Fin t.1, g s ω) - feelGoodCoeff c alpha sigma t.1 * δ
      have hexp_int := integrable_exp_neg_centeredPotential hℱ f_star alpha c sigma actSet x a r
        t ω (hact_ne ω) (hmeas_cent ω)
      have hconst_le := setIntegral_mono_on (integrable_const (Real.exp L)) hexp_int.integrableOn
        hball_meas fun f hf ↦ Real.exp_le_exp.mpr <|
          neg_fgtsVaCenteredPotential_ge_of_mem_supNormBall hℱ f_star hc sigma actSet x a r eps
            t ω (hact_ne ω) (fun s ↦ hr s ω) hf
      rw [setIntegral_const, smul_eq_mul, measureReal_def] at hconst_le
      have hprod_le := hconst_le.trans
        (setIntegral_le_integral hexp_int (ae_of_all p₀ fun _ ↦ (Real.exp_pos _).le))
      have hlog_le := Real.log_le_log (mul_pos hball_pos (Real.exp_pos L)) hprod_le
      rw [Real.log_mul hball_pos.ne' (Real.exp_pos L).ne', Real.log_exp] at hlog_le
      have hR_eq : R ω = -Real.log ((p₀ B).toReal) - L := by
        dsimp only [R, C₀, L]; rw [one_div, Real.log_inv]; ring
      linarith
    have habs_int : ∀ s : Fin T, Integrable (fun ω ↦ |eps s ω|) P := fun s ↦
      integrable_abs_of_isCondSubgaussianNoise (G s) (hG_le s) (heps_meas s) (hsub s)
    obtain ⟨hsum_int, heq_sum⟩ := integrable_and_integral_finset_sum (P := P) Finset.univ
      (g := g) fun s _ ↦ (((habs_int ⟨s.1, Nat.lt_trans s.2 t.2⟩).const_mul 2).mul_const δ
        |>.add (integrable_const (δ ^ 2))).const_mul _
    have hint_le : ∫ ω, -Real.log (∫ f : ℱ,
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) ∂P ≤
        ∫ ω, R ω ∂P := integral_mono hint ((integrable_const C₀).add hsum_int) hpoint
    have hint_R_eq : ∫ ω, R ω ∂P = C₀ + ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2) := by
      dsimp only [R]
      rw [integral_add (integrable_const C₀) hsum_int, heq_sum]
      simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
      dsimp only [g]
      rw [integral_const_mul, integral_add (((habs_int s').const_mul 2).mul_const δ)
        (integrable_const (δ ^ 2)), integral_mul_const, integral_const_mul]
      simp [measureReal_def]
    have hδ_le1 : δ ≤ alpha ^ 2 / (2 * (T : ℝ)) := by
      dsimp only [δ]; rw [logPartitionRadius_def]
      exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
    have hδ_mul_sigma : sigmaMax * δ ≤ alpha ^ 2 / (2 * (T : ℝ)) := by
      dsimp only [δ]; rw [logPartitionRadius_def]
      have hmin_mul : sigmaMax * min 1 sigmaMax⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hsigmaMax.le).trans_eq
          (mul_inv_cancel₀ hsigmaMax.ne')
      calc sigmaMax * (alpha ^ 2 / (2 * (T : ℝ)) * min 1 sigmaMax⁻¹)
          = (alpha ^ 2 / (2 * (T : ℝ))) * (sigmaMax * min 1 sigmaMax⁻¹) := by ring
        _ ≤ (alpha ^ 2 / (2 * (T : ℝ))) * 1 := mul_le_mul_of_nonneg_left hmin_mul (by positivity)
        _ = alpha ^ 2 / (2 * (T : ℝ)) := mul_one _
    have hsum_bound : ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2) ≤ alpha / 2 := by
      have hterm : ∀ s : Fin t.1, invVarWeight alpha sigma s.1 *
          (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2) ≤
          alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2) := by
        intro s
        set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
        set sb := regStd alpha sigma s.1
        have hsb_ge : alpha ≤ sb := le_regStd alpha sigma s.1
        have hsb_pos : 0 < sb := lt_of_lt_of_le halpha_pos hsb_ge
        have habs_le : ∫ ω, |eps s' ω| ∂P ≤ sb / 2 :=
          (integral_abs_le_of_isCondSubgaussianNoise (G s') (hG_le s') (heps_meas s')
            (hsigma_nonneg s') (hsub s')).trans
            (div_le_div_of_nonneg_right (sigma_le_regStd alpha sigma s.1) (by norm_num))
        change (sb ^ 2)⁻¹ * (2 * (∫ ω, |eps s' ω| ∂P) * δ + δ ^ 2) ≤ _
        have h1 : (sb ^ 2)⁻¹ * (2 * (∫ ω, |eps s' ω| ∂P) * δ + δ ^ 2) ≤
            (sb ^ 2)⁻¹ * (2 * (sb / 2) * δ + δ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hδ_pos.le]) (by positivity)
        have hstep1 : (sb ^ 2)⁻¹ * (2 * (∫ ω, |eps s' ω| ∂P) * δ + δ ^ 2) ≤
            δ / sb + (δ / sb) ^ 2 := h1.trans_eq (by field_simp [hsb_pos.ne'])
        have hratio : δ / sb ≤ alpha / (2 * (T : ℝ)) := by
          refine (div_le_div_of_nonneg_left hδ_pos.le halpha_pos hsb_ge).trans ?_
          rw [div_le_iff₀ halpha_pos]
          exact hδ_le1.trans_eq (by ring)
        have hsq1 : (δ / sb) ^ 2 ≤ alpha ^ 2 / (4 * (T : ℝ) ^ 2) :=
          (pow_le_pow_left₀ (by positivity) hratio 2).trans_eq (by ring)
        have hsq_ratio : (δ / sb) ^ 2 ≤ alpha / (4 * (T : ℝ) ^ 2) :=
          hsq1.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
        linarith
      have ht_le : (t.1 : ℝ) ≤ (T : ℝ) - 1 := by
        have hcast : (t.1 : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast t.2
        linarith
      have hid : ((T : ℝ) - 1) * (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) =
          alpha / 2 - alpha * ((T : ℝ) + 1) / (4 * (T : ℝ) ^ 2) := by
        field_simp [hT_pos.ne']; ring
      have hrem : 0 ≤ alpha * ((T : ℝ) + 1) / (4 * (T : ℝ) ^ 2) := by positivity
      calc ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
              (2 * (∫ ω, |eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω| ∂P) * δ + δ ^ 2)
          ≤ ∑ _s : Fin t.1, (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun s _ ↦ hterm s
        _ = (t.1 : ℝ) * (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) := by simp; ring
        _ ≤ ((T : ℝ) - 1) * (alpha / (2 * (T : ℝ)) + alpha / (4 * (T : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ ≤ alpha / 2 := by linarith
    have hfg_bound : feelGoodCoeff c alpha sigma t.1 * δ ≤ c / Real.sqrt T := by
      have hcum_le : cumRegVar alpha sigma (t.1 + 1) ≤ (T : ℝ) * (max sigmaMax 1) ^ 2 :=
        (cumRegVar_mono alpha sigma (Nat.succ_le_of_lt t.2)).trans
          (cumRegVar_le_mul_max_sq halpha_pos halpha_le hsigma_le le_rfl)
      have hsqrt_le : Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) ≤
          Real.sqrt T * max sigmaMax 1 := by
        refine (Real.sqrt_le_sqrt hcum_le).trans_eq ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq (zero_le_one.trans (le_max_right _ _))]
      have hmax_δ : max sigmaMax 1 * δ ≤ alpha ^ 2 / (2 * (T : ℝ)) := by
        rw [max_mul_of_nonneg _ _ hδ_pos.le]
        exact max_le hδ_mul_sigma (by simpa only [one_mul] using hδ_le1)
      have hsb_sq : alpha ^ 2 ≤ (regStd alpha sigma t.1) ^ 2 :=
        pow_le_pow_left₀ halpha_pos.le (le_regStd alpha sigma t.1) 2
      change (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) / (regStd alpha sigma t.1) ^ 2) *
        δ ≤ c / Real.sqrt T
      calc (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) / (regStd alpha sigma t.1) ^ 2) * δ
          = (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) * δ) /
              (regStd alpha sigma t.1) ^ 2 := by ring
        _ ≤ (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) * δ) / alpha ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos halpha_pos) hsb_sq
        _ ≤ (c * (Real.sqrt T * max sigmaMax 1) * δ) / alpha ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hc) hδ_pos.le)
              (by positivity)
        _ = (c * Real.sqrt T * (max sigmaMax 1 * δ)) / alpha ^ 2 := by ring
        _ ≤ (c * Real.sqrt T * (alpha ^ 2 / (2 * (T : ℝ)))) / alpha ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_δ (by positivity))
              (by positivity)
        _ = c / (2 * Real.sqrt T) := by
            rw [div_eq_div_iff (pow_ne_zero 2 halpha_pos.ne')
              (mul_ne_zero two_ne_zero hsqrtT_pos.ne')]
            have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
            field_simp [hT_pos.ne']; nlinarith
        _ ≤ c / Real.sqrt T := div_le_div_of_nonneg_left hc hsqrtT_pos (by linarith)
    dsimp only [C₀] at hint_R_eq
    linarith
  · rw [integral_undef hint]
    linarith [div_nonneg hc (Real.sqrt_nonneg T)]

/-- **Stepwise Sup-Norm Neighborhood Log-Partition Bound**:
if `0 < alpha ≤ 1`, `0 ≤ c`, `0 < sigmaMax`, `0 ≤ sigma_s ≤ sigmaMax`, and the
`δ = logPartitionRadius alpha sigmaMax T` sup-norm neighborhood around `f_star` has positive prior
mass under `p₀`, then every step-`t` log-partition potential satisfies
$Z_t \le \log \frac{1}{p_0(\mathcal{F}_\delta(f_*))} + \frac{\alpha}{2} + \frac{c}{\sqrt{T}}$. -/
theorem logPartitionStep_le_of_supNormBall [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hc : 0 ≤ c) (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet (supNormBall f_star (logPartitionRadius alpha sigmaMax T)))
    (hball_pos : 0 < (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionStep P p₀ f_star alpha c sigma actSet x a r t ≤
      Real.log (1 / (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal) +
        alpha / 2 + c / Real.sqrt T :=
  logPartitionStep_le_of_supNormBall_aux hℱ f_star halpha_pos halpha_le hc hsigmaMax
    (Nat.one_le_of_lt t.2) hsigma_nonneg hsigma_le hball_meas hball_pos actSet x a r eps hr
    G hG_le heps_meas hsub t hact_ne hmeas_cent

/-- **Repaired Sup-Norm Neighborhood Log-Partition Envelope Bound**
for $Z = 1 \vee \max_{t \in [T]} Z_t$:
under `1 ≤ T` and the hypotheses above,
$Z \le \max\left\{1, \log \frac{1}{p_0(\mathcal{F}_\delta(f_*))} + \frac{\alpha}{2} +
\frac{c}{\sqrt{T}}\right\}$. -/
theorem logPartitionMax_le_of_supNormBall [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hc : 0 ≤ c) (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet (supNormBall f_star (logPartitionRadius alpha sigmaMax T)))
    (hball_pos : 0 < (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ t ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionMax P p₀ f_star alpha c sigma actSet x a r ≤
      max 1
        (Real.log (1 / (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal) +
          alpha / 2 + c / Real.sqrt T) := by
  rw [logPartitionMax_le_iff]
  exact ⟨le_max_left _ _, fun t ↦ (logPartitionStep_le_of_supNormBall_aux hℱ f_star halpha_pos
    halpha_le hc hsigmaMax hT hsigma_nonneg hsigma_le hball_meas hball_pos actSet x a r eps hr
    G hG_le heps_meas hsub t (hact_ne t) (hmeas_cent t)).trans (le_max_right _ _)⟩

/-- Monotone prior-mass corollary for $Z = 1 \vee \max_{t \in [T]} Z_t$: if
`0 < mu_lower ≤ (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal`, then
$Z \le \max\left\{1, \log \frac{1}{\mu_{\mathrm{lower}}} + \frac{\alpha}{2} +
\frac{c}{\sqrt{T}}\right\}$. -/
theorem logPartitionMax_le_of_supNormBall_lower_bound [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hc : 0 ≤ c) (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet (supNormBall f_star (logPartitionRadius alpha sigmaMax T)))
    {mu_lower : ℝ} (hmu_pos : 0 < mu_lower)
    (hmu_le : mu_lower ≤ (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hmeas_cent : ∀ t ω,
      AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) :
    logPartitionMax P p₀ f_star alpha c sigma actSet x a r ≤
      max 1 (Real.log (1 / mu_lower) + alpha / 2 + c / Real.sqrt T) := by
  have hball_pos := lt_of_lt_of_le hmu_pos hmu_le
  refine (logPartitionMax_le_of_supNormBall hℱ f_star halpha_pos halpha_le hc hsigmaMax hT
    hsigma_nonneg hsigma_le hball_meas hball_pos actSet x a r eps hr G hG_le heps_meas hsub
    hact_ne hmeas_cent).trans (max_le_max_left 1 ?_)
  have hlog_le := Real.log_le_log (one_div_pos.mpr hball_pos)
    (one_div_le_one_div_of_le hmu_pos hmu_le)
  linarith

/-- Euclidean parameter-ball inclusion in `supNormBall` for linear contextual bandits with
unit-norm features `∀ z, ‖phi z‖ ≤ 1`: whenever `θ, θ_star ∈ Θ` satisfy `‖θ - θ_star‖ ≤ δ`, the
induced linear reward function `linRewardFn phi θ` belongs to the uniform `δ`-neighborhood
`supNormBall` around `linRewardFn phi θ_star` in `linRewardClass Θ phi`. -/
theorem linRewardFn_mem_supNormBall_of_norm_sub_le {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hphi : ∀ z, ‖phi z‖ ≤ 1) {θ θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Θ) (hθ_star : θ_star ∈ Θ) {δ : ℝ} (hnorm : ‖θ - θ_star‖ ≤ δ) :
    (⟨linRewardFn phi θ, mem_linRewardClass_iff.mpr ⟨θ, hθ, rfl⟩⟩ : linRewardClass Θ phi) ∈
      supNormBall (ℱ := linRewardClass Θ phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩ δ := by
  rw [mem_supNormBall_iff]
  intro z; dsimp only
  rw [linRewardFn_def, linRewardFn_def, ← inner_sub_left, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm (θ - θ_star) (phi z)).trans
    ((mul_le_mul_of_nonneg_left (hphi z) (norm_nonneg _)).trans (by linarith))

/-- Rademacher `±1 / 4` noise on `Bool` is `(1 / 2) ^ 2`-sub-Gaussian given `⊥`. -/
private lemma isCondSubgaussianNoise_bot_rademacherQuarter :
    let P₀ : Measure Bool := ProbabilityTheory.uniformOn (.univ : Set Bool)
    let eps₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else -(1 / 4)
    IsProbabilityMeasure P₀ ∧ AEStronglyMeasurable eps₀ P₀ ∧
      IsCondSubgaussianNoise (⊥ : MeasurableSpace Bool) eps₀ ((1 / 2 : ℝ) ^ 2) P₀ := by
  dsimp only
  set P₀ : Measure Bool := ProbabilityTheory.uniformOn (.univ : Set Bool)
  let eps₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else -(1 / 4)
  have hprob := ProbabilityTheory.isProbabilityMeasure_uniformOn
    (Set.finite_univ : (Set.univ : Set Bool).Finite) Set.univ_nonempty
  have hmeas : AEMeasurable eps₀ P₀ := aemeasurable_of_finite eps₀ P₀
  refine ⟨hprob, hmeas.aestronglyMeasurable, fun lam ↦ ⟨Integrable.of_finite, ?_⟩⟩
  have hP₀_sing : ∀ b : Bool, P₀.real {b} = (2 : ℝ)⁻¹ := fun b ↦ by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      ENNReal.div_eq_inv_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_bool]; norm_num
  have hint0 : ∫ b : Bool, eps₀ b ∂P₀ = 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [hP₀_sing, eps₀]
  have hIcc : ∀ᵐ b ∂P₀, eps₀ b ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
    ae_of_all P₀ fun b ↦ by cases b <;> simp [eps₀]
  have hmgf := InformationTheory.integral_exp_mul_le_of_mem_Icc hmeas hIcc lam
  rw [hint0, mul_zero, zero_add] at hmgf
  exact Filter.Eventually.of_forall fun b ↦ by
    rw [condExp_bot]; exact hmgf.trans_eq (by congr 1; ring)

/-- For `ℱ = {0, 1}`, `genDecouplingCoeff ℱ 1 400 400 ≥ 3 / 8`. -/
private lemma three_eighths_le_genDecouplingCoeff_pair (x₀ : 𝒳) (a₀ : 𝒜) :
    IsUnitIntervalBoundedClass ({fun _ : 𝒳 × 𝒜 ↦ (0 : ℝ), fun _ ↦ 1}) ∧
      3 / 8 ≤ genDecouplingCoeff ({fun _ : 𝒳 × 𝒜 ↦ (0 : ℝ), fun _ ↦ 1}) 1 400 400 := by
  let f₀ : 𝒳 × 𝒜 → ℝ := fun _ ↦ 0; let f₁ : 𝒳 × 𝒜 → ℝ := fun _ ↦ 1
  let ℱ : Set (𝒳 × 𝒜 → ℝ) := {f₀, f₁}
  have hℱ : IsUnitIntervalBoundedClass ℱ := by rintro f (rfl | rfl) z <;> simp [f₀, f₁]
  refine ⟨hℱ, ?_⟩
  let Z : Fin 400 → 𝒳 × 𝒜 := fun _ ↦ (x₀, a₀); let β : Fin 400 → ℝ := fun _ ↦ 400
  let f_seq : Fin 400 → 𝒳 × 𝒜 → ℝ := fun t ↦ if t = 0 then f₁ else f₀
  have hβ_pos : ∀ t : Fin 400, 0 < β t := fun _ ↦ by norm_num [β]
  have hf_seq : ∀ t, f_seq t ∈ ℱ := fun t ↦ by dsimp only [f_seq]; split_ifs <;> simp [ℱ]
  have hD := (isDecouplingBound_genDecouplingCoeffSeq hℱ zero_le_one Z hβ_pos).2
    f₀ (by simp [ℱ]) f_seq hf_seq (1 / 4) (by norm_num)
  have hlhs : ∑ t : Fin 400, (f_seq t (Z t) - f₀ (Z t)) = 1 := by
    have hcongr : ∀ t : Fin 400, f_seq t (Z t) - f₀ (Z t) = if t = 0 then (1 : ℝ) else 0 := by
      intro t; dsimp only [f_seq, f₀, f₁]; split_ifs <;> norm_num
    simp_rw [hcongr]; simp
  have hdbl : ∑ t : Fin 400, ((1 / 4 : ℝ) / β t) *
      ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        (f_seq t (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
          f₀ (Z ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases ht : t = 0; · subst ht; simp
    simp only [f_seq, ht, ite_false, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero]
  have hpen : (1 / 4 : ℝ) * 1 * ∑ t : Fin 400, 1 / β t = 1 / 4 := by
    simp only [β, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hfac : (1 : ℝ) + 1 / (4 * (1 / 4 : ℝ)) = 2 := by norm_num
  rw [hlhs, hdbl, hpen, hfac] at hD
  exact (show 3 / 8 ≤ genDecouplingCoeffSeq ℱ 1 Z β by linarith).trans
    (genDecouplingCoeffSeq_le_genDecouplingCoeff hℱ zero_le_one hβ_pos fun _ ↦ le_rfl)

/-- Non-degenerate contextual bandit counterexample showing that the $\max\{1, \cdot\}$ floor in
`logPartitionMax_le_of_supNormBall` is strictly necessary: on any nonempty context space `𝒳` and
nonempty action space `𝒜`, there exist a probability space `(Ω, mΩ, P)` and a two-function class
`ℱ` (`Fintype.card ℱ = 2`) under uniform prior `p₀ = uniformOn Set.univ` with horizon `T = 400`,
regularization `alpha = 1 / √T`, non-constant conditionally `(1 / 2) ^ 2`-sub-Gaussian noise
(`sigma s = 1 / 2 > 0`, `sigmaMax = 1`), `3 / 8 ≤ genDecouplingCoeff ℱ 1 (alpha ^ 2)⁻¹ T`, and
exploration scale `c = 2 * √(Z / genDecouplingCoeff ℱ 1 (alpha ^ 2)⁻¹ T)` satisfying all
hypotheses of `logPartitionMax_le_of_supNormBall` (and `P`-integrable log-partition integrands)
with $\log \frac{1}{p_0(\mathcal{F}_\delta(f_*))} + \frac{\alpha}{2} + \frac{c}{\sqrt{T}} < 1 = Z$.
-/
theorem exists_counterexample_lemma_Z_lt_one [Nonempty 𝒳] [Nonempty 𝒜] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Set (𝒳 × 𝒜 → ℝ)) (_ : MeasurableSpace ℱ) (_ : Fintype ℱ)
      (p₀ : Measure ℱ) (_ : IsProbabilityMeasure p₀) (f_star : ℱ) (alpha c sigmaMax : ℝ)
      (sigma : ℕ → ℝ) (T : ℕ) (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳)
      (a : Fin T → Ω → 𝒜) (r eps : Fin T → Ω → ℝ) (G : Fin T → MeasurableSpace Ω),
      1 ≤ T ∧ alpha = 1 / Real.sqrt T ∧ 0 < alpha ∧ alpha ≤ 1 ∧
      Fintype.card ℱ = 2 ∧ p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ) ∧
      3 / 8 ≤ genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T ∧
      c = 2 * Real.sqrt (logPartitionMax P p₀ f_star alpha c sigma actSet x a r /
        genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T) ∧
      0 < c ∧ 0 < sigmaMax ∧ IsUnitIntervalBoundedClass ℱ ∧
      (∀ s : Fin T, 0 < sigma s.1 ∧ sigma s.1 ≤ sigmaMax) ∧
      (∀ s : Fin T, ∃ ω₁ ω₂ : Ω, eps s ω₁ ≠ eps s ω₂) ∧
      MeasurableSet (supNormBall f_star (logPartitionRadius alpha sigmaMax T)) ∧
      0 < (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal ∧
      (∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω) ∧
      (∀ s : Fin T, G s ≤ mΩ) ∧ (∀ s : Fin T, AEStronglyMeasurable (eps s) P) ∧
      (∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P) ∧
      (∀ t : Fin T, ∀ ω, (actSet t (x t ω)).Nonempty) ∧
      (∀ t : Fin T, ∀ ω,
        AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀) ∧
      (∀ t : Fin T, Integrable (fun ω ↦ Real.log (∫ f : ℱ,
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀)) P) ∧
      Real.log (1 / (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal) +
        alpha / 2 + c / Real.sqrt T <
        logPartitionMax P p₀ f_star alpha c sigma actSet x a r := by
  classical
  let x₀ : 𝒳 := Classical.arbitrary 𝒳; let a₀ : 𝒜 := Classical.arbitrary 𝒜
  let f₀ : 𝒳 × 𝒜 → ℝ := fun _ ↦ 0; let f₁ : 𝒳 × 𝒜 → ℝ := fun _ ↦ 1
  let ℱ : Set (𝒳 × 𝒜 → ℝ) := {f₀, f₁}; let f_star : ℱ := ⟨f₀, by simp [ℱ]⟩
  let e : Bool ≃ ℱ :=
    { toFun := fun b ↦ if b then ⟨f₁, by simp [ℱ]⟩ else ⟨f₀, by simp [ℱ]⟩
      invFun := fun f ↦ decide (f.1 (x₀, a₀) = 1)
      left_inv := fun b ↦ by cases b <;> simp [f₀, f₁]
      right_inv := fun ⟨f, hf⟩ ↦ by rcases hf with rfl | rfl <;> simp [f₀, f₁] }
  have hcard : Fintype.card ℱ = 2 := (Fintype.card_congr e.symm).trans Fintype.card_bool
  have hsing_ℱ : MeasurableSingletonClass ℱ := ⟨fun ⟨g, hg⟩ ↦ by
    have hpre : ({⟨g, hg⟩} : Set ℱ) = (fun f : ℱ ↦ f.1 (x₀, a₀)) ⁻¹' {g (x₀, a₀)} := by
      ext ⟨f, hf⟩; simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.mk.injEq]
      refine ⟨fun h ↦ h ▸ rfl, fun hev ↦ ?_⟩
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
        first | rfl | (exfalso; norm_num [f₀, f₁] at hev)
    exact hpre ▸ (measurableSet_singleton _).preimage
      ((measurable_pi_apply (x₀, a₀)).comp measurable_subtype_coe)⟩
  let p₀ : Measure ℱ := ProbabilityTheory.uniformOn (.univ : Set ℱ); have : Nonempty ℱ := ⟨f_star⟩
  have hp₀_prob := ProbabilityTheory.isProbabilityMeasure_uniformOn
    (Set.finite_univ : (Set.univ : Set ℱ).Finite) Set.univ_nonempty
  let P₀ : Measure Bool := ProbabilityTheory.uniformOn (.univ : Set Bool)
  let eps₀ : Bool → ℝ := fun b ↦ if b then 1 / 4 else -(1 / 4)
  obtain ⟨hP₀_prob, heps_meas, heps_sub⟩ := isCondSubgaussianNoise_bot_rademacherQuarter
  obtain ⟨hℱ, hdc⟩ := three_eighths_le_genDecouplingCoeff_pair x₀ a₀
  have hsqrt400 : Real.sqrt (400 : ℕ) = 20 := by
    rw [show ((400 : ℕ) : ℝ) = (20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let alpha : ℝ := 1 / Real.sqrt (400 : ℕ)
  have halpha_val : alpha = 1 / 20 := by change 1 / Real.sqrt (400 : ℕ) = 1 / 20; rw [hsqrt400]
  have hinv_alpha_sq : (alpha ^ 2)⁻¹ = 400 := by rw [halpha_val]; norm_num
  let dc : ℝ := genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) 400; let c₀ : ℝ := 2 * Real.sqrt (1 / dc)
  have hdc_ge : 3 / 8 ≤ dc := by simpa only [dc, hinv_alpha_sq] using hdc
  have hc₀_pos : 0 < c₀ := mul_pos two_pos (Real.sqrt_pos.mpr (one_div_pos.mpr (by linarith)))
  have hc₀_lt4 : c₀ < 4 := by
    have hdiv_lt : 1 / dc < (2 : ℝ) ^ 2 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 8) hdc_ge]
    have hsq_lt : Real.sqrt (1 / dc) < 2 :=
      (Real.sqrt_lt_sqrt (by positivity) hdiv_lt).trans_eq (Real.sqrt_sq (by norm_num))
    dsimp only [c₀]; linarith
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hZ_eq_one : logPartitionMax (T := 400) P₀ p₀ f_star alpha c₀ (fun _ ↦ 1 / 2)
      (fun _ _ ↦ Set.univ) (fun _ _ ↦ x₀) (fun _ _ ↦ a₀) (fun _ b ↦ eps₀ b) = 1 := by
    refine le_antisymm ?_ (one_le_logPartitionMax _ _ _ _ _ _ _ _ _ _)
    have hub := logPartitionMax_le_of_uniformOn (T := 400) (P := P₀) hℱ f_star alpha c₀
      (fun _ ↦ 1 / 2) (fun _ _ ↦ Set.univ) (fun _ _ ↦ x₀) (fun _ _ ↦ a₀) (fun _ b ↦ eps₀ b)
      (fun _ _ ↦ ⟨a₀, Set.mem_univ a₀⟩)
    rw [hcard, Nat.cast_ofNat] at hub; exact hub.trans (max_eq_left (by linarith)).le
  have hrad_val : logPartitionRadius alpha 1 400 = 1 / 320000 := by
    rw [logPartitionRadius_def, halpha_val]; norm_num
  have hball_eq : supNormBall f_star (logPartitionRadius alpha 1 400) = {f_star} := by
    ext f; simp only [mem_supNormBall_iff, Set.mem_singleton_iff, hrad_val]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; intro z; norm_num [f₀, f_star]⟩
    rcases f with ⟨f, rfl | rfl⟩; · rfl
    exfalso; have h1 := h (x₀, a₀); norm_num [f₀, f₁, f_star] at h1
  have hp₀_ball : (p₀ (supNormBall f_star (logPartitionRadius alpha 1 400))).toReal = 1 / 2 := by
    rw [hball_eq, ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.div_eq_inv_mul,
      mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]; norm_num
  refine ⟨Bool, inferInstance, P₀, hP₀_prob, ℱ, inferInstance, inferInstance, p₀, hp₀_prob,
    f_star, alpha, c₀, 1, fun _ ↦ 1 / 2, 400, fun _ _ ↦ Set.univ, fun _ _ ↦ x₀, fun _ _ ↦ a₀,
    fun _ b ↦ eps₀ b, fun _ b ↦ eps₀ b, fun _ ↦ ⊥,
    by omega, rfl, by linarith [halpha_val], by linarith [halpha_val], hcard, rfl, hdc_ge,
    by rw [hZ_eq_one], hc₀_pos, zero_lt_one, hℱ, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ ⟨true, false, by norm_num [eps₀]⟩,
    hball_eq ▸ measurableSet_singleton f_star, by rw [hp₀_ball]; norm_num,
    fun _ _ ↦ by simp [f_star, f₀], fun _ ↦ bot_le, fun _ ↦ heps_meas, fun _ ↦ heps_sub,
    fun _ _ ↦ ⟨a₀, Set.mem_univ a₀⟩, fun _ _ ↦ aemeasurable_of_finite _ _,
    fun _ ↦ Integrable.of_finite, ?_⟩
  rw [hZ_eq_one, hp₀_ball, halpha_val, hsqrt400, show (1 : ℝ) / (1 / 2) = 2 by norm_num]; linarith

end SupNormBallBounds

end Papers.arxiv_2511_02123
