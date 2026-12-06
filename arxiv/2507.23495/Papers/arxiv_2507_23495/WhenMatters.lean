module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurits Kaptein, "Incorporating structural
   uncertainty in causal decision making", arXiv:2507.23495 (v1),
   https://arxiv.org/abs/2507.23495v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23495.Framework
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Piecewise

/-!
# When Structural Uncertainty Matters (`arXiv:2507.23495v1`, Section 4 & Sections 6.4–6.5)

Formalizes the analysis of when structural uncertainty affects causal decisions and compares model
averaging (MA) against model selection (MS):

1. **Extreme Certainty Cases**: Convergence of model averaging and model
   selection actions to the unique optimal action under $\mathcal{G}_1$ as
   $P(\mathcal{G}_1 \mid \mathbf{D}) \to 1$ and under $\mathcal{G}_2$ as
   $P(\mathcal{G}_1 \mid \mathbf{D}) \to 0$, together with counterexamples showing that
   uniqueness of the limiting optimal action is essential and that maximum action divergence
   under asymmetric losses need not occur at $p_1 = 1/2$.
2. **Effect Size Differences**: Bounds for convex action averaging, a general
   counterexample showing Proposition 2 can fail for arbitrary multimodal continuous losses, and a
   sharp repair establishing $|a_{MA} - a_{MS}| \le |a^*_1 - a^*_2|$ when $R_1$ and $R_2$ are
   unimodal around $a^*_1$ and $a^*_2$.
3. **Loss Function Sensitivity**: Definition of
   $\kappa$-sensitivity, a linear-loss counterexample refuting the general lower bound in
   Proposition 3 (both for Bayes loss-minimizing MA and convex action averaging), and the
   Bayes-risk dominance inequality $0 \le R_{\mathrm{MA}}(a_{MS}) - R_{\mathrm{MA}}(a_{MA})$.
4. **Canonical Decision Examples (`BivariateCausalDecisions.tex:164-186`, Sections 6.4–6.5)**:
   Binary treatment cost-benefit thresholds, quadratic intervention loss, exact closed-form MA
   and MS actions, the exact expected loss difference identity
   $\Delta L = \frac{1 + 2\lambda}{2} \Delta^2 \min(p_1, 1 - p_1)^2$, and comparative statics in
   posterior certainty, effect magnitude, and intervention cost $\lambda$.

## Source correspondence

- `BivariateCausalDecisions.tex` (`arXiv:2507.23495v1`):
  - Example 1 (`BivariateCausalDecisions.tex:164-171`): `treatmentLoss`,
    `treatmentLoss_one_le_zero_iff`, `isOptimalActionOn_binary_treatment_one`,
    `isOptimalActionOn_binary_treatment_zero`.
  - Example 2 (`BivariateCausalDecisions.tex:173-186`) & Sections 6.4–6.5
    (`BivariateCausalDecisions.tex:480-556`): `continuousInterventionLoss`,
    `quadraticInterventionLoss`, `quadraticInterventionLoss_eq_sq`,
    `quadraticOptimalAction_isMinOn`, `quadraticOptimalAction_unique`,
    `quadraticModelAveraging_eq`, `quadraticModelSelection_eq`,
    `quadratic_expected_loss_diff_exact`, and comparative statics.
  - Proposition 1 (`BivariateCausalDecisions.tex:256-263`): `tendsto_modelAveragingAction_one`,
    `tendsto_dist_modelAveraging_modelSelection_one`, `tendsto_modelAveragingAction_zero`,
    `tendsto_dist_modelAveraging_modelSelection_zero`,
    `convexActionAveraging_dist_ms_le_midpoint`, `counterexample_prop1_nonunique`,
    `counterexample_prop1_midpoint_divergence`.
  - Proposition 2 (`BivariateCausalDecisions.tex:268-270`): `convexActionAveraging_dist_le`,
    `unimodal_modelAveraging_mem_Icc`, `unimodal_modelAveraging_dist_le`,
    `unimodal_modelAveraging_dist_le_eps`, `counterexample_prop2_general_continuous`.
  - Definition 1 (`BivariateCausalDecisions.tex:275-279`) & Proposition 3
    (`BivariateCausalDecisions.tex:292-300`): `IsKappaSensitive`, `isKappaSensitive_iff_abs`,
    `counterexample_prop3`, `counterexample_prop3_unique_and_actionAveraging`,
    `modelAveragedLoss_le_of_isModelAveragingAction`.

## Formalization Notes

See `README.md#formalization-notes` for counterexamples and sharp repairs corresponding to
Propositions 1, 2, and 3.
-/

public section

namespace Papers.arxiv_2507_23495

open Filter MeasureTheory Set Topology

/-! ### Proposition 1: Extreme Certainty Cases -/

section ExtremeCertainty

private theorem seq_tendsto_modelAveragingAction_one {𝒜 : Type*} [MetricSpace 𝒜]
    {A : Set 𝒜} (hA : IsCompact A) {R₁ R₂ : 𝒜 → ℝ}
    (hR₁ : ContinuousOn R₁ A) (hR₂ : ContinuousOn R₂ A)
    {a₁ : 𝒜}
    (huniq₁ : ∀ x ∈ A, IsOptimalActionOn A R₁ x → x = a₁)
    {a_MA : ℝ → 𝒜} (hMA : ∀ p₁ ∈ Icc (0 : ℝ) 1, IsModelAveragingAction A R₁ R₂ p₁ (a_MA p₁))
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[Icc (0 : ℝ) 1] 1)) :
    Tendsto (fun n ↦ a_MA (p n)) atTop (𝓝 a₁) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hp_mem : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1 :=
    (tendsto_nhdsWithin_iff.mp hp).2
  have hp_lim : Tendsto p atTop (𝓝 1) :=
    (tendsto_nhdsWithin_iff.mp hp).1
  rw [eventually_atTop] at hp_mem
  obtain ⟨N₀, hN₀⟩ := hp_mem
  have hex : ∀ k : ℕ, ∃ n ≥ k, p n ∈ Icc (0 : ℝ) 1 ∧ ε ≤ dist (a_MA (p n)) a₁ := by
    intro k
    obtain ⟨n, hn, hdist⟩ := hfreq (max k N₀)
    exact ⟨n, le_trans (le_max_left k N₀) hn,
      hN₀ n (le_trans (le_max_right k N₀) hn), hdist⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_atTop.mpr hex)
  have hmemA : ∀ n, a_MA (p (φ n)) ∈ A := fun n ↦
    (isModelAveragingAction_iff.mp (hMA (p (φ n)) (hφ_prop n).1)).1
  obtain ⟨aInf, haInfA, ψ, hψ_mono, hb_lim⟩ := hA.tendsto_subseq hmemA
  let q : ℕ → ℝ := fun n ↦ p (φ (ψ n))
  let b : ℕ → 𝒜 := fun n ↦ a_MA (q n)
  have hq_mem : ∀ n, q n ∈ Icc (0 : ℝ) 1 := fun n ↦ (hφ_prop (ψ n)).1
  have hq_lim : Tendsto q atTop (𝓝 1) :=
    hp_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hb_mem : ∀ n, b n ∈ A := fun n ↦ hmemA (ψ n)
  have hb_nhdsA : Tendsto b atTop (𝓝[A] aInf) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
      (Eventually.of_forall hb_mem)
  have hR₁_lim : Tendsto (fun n ↦ R₁ (b n)) atTop (𝓝 (R₁ aInf)) :=
    (hR₁ aInf haInfA).tendsto.comp hb_nhdsA
  have hR₂_lim : Tendsto (fun n ↦ R₂ (b n)) atTop (𝓝 (R₂ aInf)) :=
    (hR₂ aInf haInfA).tendsto.comp hb_nhdsA
  have hq_sub_lim : Tendsto (fun n ↦ 1 - q n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim
  have hoptInf : IsOptimalActionOn A R₁ aInf := by
    rw [isOptimalActionOn_iff]
    refine ⟨haInfA, fun x hx ↦ ?_⟩
    have hle : ∀ n, q n * R₁ (b n) + (1 - q n) * R₂ (b n) ≤
        q n * R₁ x + (1 - q n) * R₂ x := fun n ↦
      (isModelAveragingAction_iff.mp (hMA (q n) (hq_mem n))).2 x hx
    have hlhs : Tendsto (fun n ↦ q n * R₁ (b n) + (1 - q n) * R₂ (b n))
        atTop (𝓝 (R₁ aInf)) := by
      simpa using (hq_lim.mul hR₁_lim).add (hq_sub_lim.mul hR₂_lim)
    have hrhs : Tendsto (fun n ↦ q n * R₁ x + (1 - q n) * R₂ x)
        atTop (𝓝 (R₁ x)) := by
      simpa using (hq_lim.mul tendsto_const_nhds).add (hq_sub_lim.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto' hlhs hrhs hle
  have haInf_eq : aInf = a₁ := huniq₁ aInf haInfA hoptInf
  have hdist_lim : Tendsto (fun n ↦ dist (b n) a₁) atTop (𝓝 (dist aInf a₁)) :=
    hb_lim.dist tendsto_const_nhds
  have hdist_ge : ε ≤ dist aInf a₁ :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := ε)) hdist_lim (fun n ↦ (hφ_prop (ψ n)).2)
  rw [haInf_eq, dist_self] at hdist_ge
  linarith

/-- Proposition 1, part 1: As $P(\mathcal{G}_1 \mid \mathbf{D}) \to 1$ in
$[0, 1]$, any model-averaging action $a_{MA}(p_1)$ converges to the unique optimal action $a^*_1$
under $\mathcal{G}_1$. -/
theorem tendsto_modelAveragingAction_one {𝒜 : Type*} [MetricSpace 𝒜]
    {A : Set 𝒜} (hA : IsCompact A) {R₁ R₂ : 𝒜 → ℝ}
    (hR₁ : ContinuousOn R₁ A) (hR₂ : ContinuousOn R₂ A)
    {a₁ : 𝒜} (_ha₁ : IsOptimalActionOn A R₁ a₁)
    (huniq₁ : ∀ x ∈ A, IsOptimalActionOn A R₁ x → x = a₁)
    {a_MA : ℝ → 𝒜} (hMA : ∀ p₁ ∈ Icc (0 : ℝ) 1, IsModelAveragingAction A R₁ R₂ p₁ (a_MA p₁)) :
    Tendsto a_MA (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 a₁) :=
  tendsto_iff_seq_tendsto.mpr fun _ hp ↦
    seq_tendsto_modelAveragingAction_one hA hR₁ hR₂ huniq₁ hMA hp

/-- Proposition 1, part 1 (`BivariateCausalDecisions.tex:256-263`, model selection comparison): As
$P(\mathcal{G}_1 \mid \mathbf{D}) \to 1$ in $[0, 1]$, any model-selection action $a_{MS}(p_1)$
eventually equals $a^*_1$ and $\mathrm{dist}(a_{MA}(p_1), a_{MS}(p_1)) \to 0$. -/
theorem tendsto_dist_modelAveraging_modelSelection_one {𝒜 : Type*} [MetricSpace 𝒜]
    {A : Set 𝒜} (hA : IsCompact A) {R₁ R₂ : 𝒜 → ℝ}
    (hR₁ : ContinuousOn R₁ A) (hR₂ : ContinuousOn R₂ A)
    {a₁ : 𝒜} (ha₁ : IsOptimalActionOn A R₁ a₁)
    (huniq₁ : ∀ x ∈ A, IsOptimalActionOn A R₁ x → x = a₁)
    {a_MA a_MS : ℝ → 𝒜}
    (hMA : ∀ p₁ ∈ Icc (0 : ℝ) 1, IsModelAveragingAction A R₁ R₂ p₁ (a_MA p₁))
    (hMS : ∀ p₁ ∈ Icc (0 : ℝ) 1, IsModelSelectionAction A R₁ R₂ p₁ (a_MS p₁)) :
    Tendsto a_MS (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 a₁) ∧
      Tendsto (fun p₁ ↦ dist (a_MA p₁) (a_MS p₁)) (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 0) := by
  have hMA_lim := tendsto_modelAveragingAction_one hA hR₁ hR₂ ha₁ huniq₁ hMA
  have hMS_ev : a_MS =ᶠ[𝓝[Icc (0 : ℝ) 1] 1] fun _ ↦ a₁ := by
    have hgt : Ioi (2⁻¹ : ℝ) ∈ 𝓝[Icc (0 : ℝ) 1] 1 :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hgt] with p₁ hp₁_icc hp₁_gt
    have hopt := (isModelSelectionAction_of_ge (le_of_lt hp₁_gt)).mp (hMS p₁ hp₁_icc)
    exact huniq₁ (a_MS p₁) (isOptimalActionOn_iff.mp hopt).1 hopt
  have hMS_lim : Tendsto a_MS (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 a₁) :=
    tendsto_const_nhds.congr' hMS_ev.symm
  refine ⟨hMS_lim, ?_⟩
  simpa using hMA_lim.dist hMS_lim

private theorem tendsto_one_sub_nhdsWithin_Icc :
    Tendsto (fun p₁ : ℝ ↦ 1 - p₁) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝[Icc (0 : ℝ) 1] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (continuousWithinAt_id (s := Icc (0 : ℝ) 1) (x := (0 : ℝ))).tendsto
  · filter_upwards [self_mem_nhdsWithin] with p₁ hp₁
    exact ⟨by linarith [hp₁.2], by linarith [hp₁.1]⟩

/-- Proposition 1, part 2: As $P(\mathcal{G}_1 \mid \mathbf{D}) \to 0$ in
$[0, 1]$, any model-averaging action $a_{MA}(p_1)$ converges to the unique optimal action $a^*_2$
under $\mathcal{G}_2$. -/
theorem tendsto_modelAveragingAction_zero {𝒜 : Type*} [MetricSpace 𝒜]
    {A : Set 𝒜} (hA : IsCompact A) {R₁ R₂ : 𝒜 → ℝ}
    (hR₁ : ContinuousOn R₁ A) (hR₂ : ContinuousOn R₂ A)
    {a₂ : 𝒜} (ha₂ : IsOptimalActionOn A R₂ a₂)
    (huniq₂ : ∀ x ∈ A, IsOptimalActionOn A R₂ x → x = a₂)
    {a_MA : ℝ → 𝒜} (hMA : ∀ p₁ ∈ Icc (0 : ℝ) 1, IsModelAveragingAction A R₁ R₂ p₁ (a_MA p₁)) :
    Tendsto a_MA (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 a₂) := by
  let b_MA : ℝ → 𝒜 := fun q ↦ a_MA (1 - q)
  have hbMA : ∀ q ∈ Icc (0 : ℝ) 1, IsModelAveragingAction A R₂ R₁ q (b_MA q) := by
    intro q hq
    have hq' : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have h := hMA (1 - q) hq'
    rw [isModelAveragingAction_iff] at h ⊢
    refine ⟨h.1, fun x hx ↦ ?_⟩
    have hx' := h.2 x hx
    linarith
  have hlim := tendsto_modelAveragingAction_one hA hR₂ hR₁ ha₂ huniq₂ hbMA
  have hcomp : Tendsto (fun p₁ ↦ b_MA (1 - p₁)) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 a₂) :=
    hlim.comp tendsto_one_sub_nhdsWithin_Icc
  simpa [b_MA] using hcomp

/-- Proposition 1, part 2 (`BivariateCausalDecisions.tex:256-263`, model selection comparison): As
$P(\mathcal{G}_1 \mid \mathbf{D}) \to 0$ in $[0, 1]$, any model-selection action $a_{MS}(p_1)$
eventually equals $a^*_2$ and $\mathrm{dist}(a_{MA}(p_1), a_{MS}(p_1)) \to 0$. -/
theorem tendsto_dist_modelAveraging_modelSelection_zero {𝒜 : Type*} [MetricSpace 𝒜]
    {A : Set 𝒜} (hA : IsCompact A) {R₁ R₂ : 𝒜 → ℝ}
    (hR₁ : ContinuousOn R₁ A) (hR₂ : ContinuousOn R₂ A)
    {a₂ : 𝒜} (ha₂ : IsOptimalActionOn A R₂ a₂)
    (huniq₂ : ∀ x ∈ A, IsOptimalActionOn A R₂ x → x = a₂)
    {a_MA a_MS : ℝ → 𝒜}
    (hMA : ∀ p₁ ∈ Icc (0 : ℝ) 1, IsModelAveragingAction A R₁ R₂ p₁ (a_MA p₁))
    (hMS : ∀ p₁ ∈ Icc (0 : ℝ) 1, IsModelSelectionAction A R₁ R₂ p₁ (a_MS p₁)) :
    Tendsto a_MS (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 a₂) ∧
      Tendsto (fun p₁ ↦ dist (a_MA p₁) (a_MS p₁)) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) := by
  have hMA_lim := tendsto_modelAveragingAction_zero hA hR₁ hR₂ ha₂ huniq₂ hMA
  have hMS_ev : a_MS =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] fun _ ↦ a₂ := by
    have hlt : Iio (2⁻¹ : ℝ) ∈ 𝓝[Icc (0 : ℝ) 1] 0 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt] with p₁ hp₁_icc hp₁_lt
    have hopt := (isModelSelectionAction_of_lt hp₁_lt).mp (hMS p₁ hp₁_icc)
    exact huniq₂ (a_MS p₁) (isOptimalActionOn_iff.mp hopt).1 hopt
  have hMS_lim : Tendsto a_MS (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 a₂) :=
    tendsto_const_nhds.congr' hMS_ev.symm
  refine ⟨hMS_lim, ?_⟩
  simpa using hMA_lim.dist hMS_lim

/-- Counterexample showing uniqueness of the optimal action in Proposition 1
is essential: on $A = [0, 1]$ with $R_1(a) = 0$ and $R_2(a) = a$, every $a \in [0, 1]$ is optimal
under $\mathcal{G}_1$, yet for every $p_1 \in [1/2, 1)$, $a_{MA} = 0$ is the unique
model-averaging action while $a_{MS} = 1$ is a valid model-selection action at distance $1$. -/
theorem counterexample_prop1_nonunique :
    let A : Set ℝ := Icc 0 1
    let R₁ : ℝ → ℝ := fun _ ↦ 0
    let R₂ : ℝ → ℝ := fun a ↦ a
    IsOptimalActionOn A R₁ 0 ∧ IsOptimalActionOn A R₁ 1 ∧
      ∀ p₁ ∈ Ico (2⁻¹ : ℝ) 1,
        IsModelAveragingAction A R₁ R₂ p₁ 0 ∧
          (∀ a, IsModelAveragingAction A R₁ R₂ p₁ a → a = 0) ∧
          IsModelSelectionAction A R₁ R₂ p₁ 1 ∧
          |(0 : ℝ) - 1| = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [isOptimalActionOn_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩, fun _ _ ↦ le_rfl⟩
  · rw [isOptimalActionOn_iff]
    exact ⟨⟨zero_le_one, le_rfl⟩, fun _ _ ↦ le_rfl⟩
  · intro p₁ hp₁
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · rw [isModelAveragingAction_iff]
      refine ⟨⟨le_rfl, zero_le_one⟩, fun x hx ↦ ?_⟩
      have hnonneg : 0 ≤ (1 - p₁) * x := mul_nonneg (by linarith [hp₁.2]) hx.1
      linarith
    · intro a ha
      rw [isModelAveragingAction_iff] at ha
      have h0 := ha.2 0 ⟨le_rfl, zero_le_one⟩
      have hpos : 0 < 1 - p₁ := by linarith [hp₁.2]
      nlinarith [ha.1.1]
    · rw [isModelSelectionAction_of_ge hp₁.1, isOptimalActionOn_iff]
      exact ⟨⟨zero_le_one, le_rfl⟩, fun _ _ ↦ le_rfl⟩

private theorem isOptimalActionOn_Icc01_linear_pos (c : ℝ) (hc : 0 < c) {R : ℝ → ℝ}
    (hR : ∀ x y, R x - R y = c * (x - y)) (x : ℝ) :
    IsOptimalActionOn (Icc 0 1) R x ↔ x = 0 := by
  rw [isOptimalActionOn_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    have h0 : c * x ≤ 0 := by linarith [hmin 0 ⟨le_rfl, zero_le_one⟩, hR x 0]
    exact le_antisymm (nonpos_of_mul_nonpos_right h0 hc) hx.1
  · rintro rfl
    refine ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ c * y := mul_nonneg (le_of_lt hc) hy.1
    linarith [hR y 0]

private theorem isOptimalActionOn_Icc01_linear_neg (c : ℝ) (hc : 0 < c) {R : ℝ → ℝ}
    (hR : ∀ x y, R x - R y = c * (y - x)) (x : ℝ) :
    IsOptimalActionOn (Icc 0 1) R x ↔ x = 1 := by
  rw [isOptimalActionOn_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    have h1 : c * (1 - x) ≤ 0 := by linarith [hmin 1 ⟨zero_le_one, le_rfl⟩, hR x 1]
    have h1x : 1 - x ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
    linarith [hx.2]
  · rintro rfl
    refine ⟨⟨zero_le_one, le_rfl⟩, fun y hy ↦ ?_⟩
    have hy1 : 0 ≤ c * (1 - y) := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hy.2)
    linarith [hR y 1]

private theorem isModelAveragingAction_Icc01_linear_pos (c : ℝ) (hc : 0 < c)
    {R₁ R₂ : ℝ → ℝ} {p₁ : ℝ}
    (hR : ∀ x y, modelAveragedLoss R₁ R₂ p₁ x - modelAveragedLoss R₁ R₂ p₁ y = c * (x - y))
    (a : ℝ) :
    IsModelAveragingAction (Icc 0 1) R₁ R₂ p₁ a ↔ a = 0 := by
  have h := isOptimalActionOn_Icc01_linear_pos c hc hR a
  simpa only [isModelAveragingAction_iff, isOptimalActionOn_iff, modelAveragedLoss_apply] using h

/-- Counterexample showing that for Bayes loss-minimizing actions under asymmetric continuous
losses with unique minimizers ($A = [0, 1]$, $R_1(a) = 2a$, $R_2(a) = 1 - a$), the maximum
divergence $|a_{MA} - a_{MS}|$ need not occur at $p_1 = 1/2$: at $p_1 = 1/2$ both strategies
uniquely select $0$ (distance $0$), whereas at $p_1 = 2/5$ we have $a_{MA} = 0$ and $a_{MS} = 1$
(distance $1 > 0$). -/
theorem counterexample_prop1_midpoint_divergence :
    let A : Set ℝ := Icc 0 1
    let R₁ : ℝ → ℝ := fun a ↦ 2 * a
    let R₂ : ℝ → ℝ := fun a ↦ 1 - a
    (∀ x, IsOptimalActionOn A R₁ x ↔ x = 0) ∧
      (∀ x, IsOptimalActionOn A R₂ x ↔ x = 1) ∧
      (∀ a, IsModelAveragingAction A R₁ R₂ 2⁻¹ a ↔ a = 0) ∧
      (∀ a, IsModelSelectionAction A R₁ R₂ 2⁻¹ a ↔ a = 0) ∧
      (∀ a, IsModelAveragingAction A R₁ R₂ (2 / 5) a ↔ a = 0) ∧
      (∀ a, IsModelSelectionAction A R₁ R₂ (2 / 5) a ↔ a = 1) ∧
      |(0 : ℝ) - 0| < |(0 : ℝ) - 1| := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · exact isOptimalActionOn_Icc01_linear_pos 2 (by norm_num) (fun x y ↦ by ring)
  · exact isOptimalActionOn_Icc01_linear_neg 1 (by norm_num) (fun x y ↦ by ring)
  · exact isModelAveragingAction_Icc01_linear_pos (1 / 2) (by norm_num)
      (fun x y ↦ by simp only [modelAveragedLoss_apply]; ring)
  · intro a
    rw [isModelSelectionAction_of_ge le_rfl]
    exact isOptimalActionOn_Icc01_linear_pos 2 (by norm_num) (fun x y ↦ by ring) a
  · exact isModelAveragingAction_Icc01_linear_pos (1 / 5) (by norm_num)
      (fun x y ↦ by simp only [modelAveragedLoss_apply]; ring)
  · intro a
    rw [isModelSelectionAction_of_lt (by norm_num)]
    exact isOptimalActionOn_Icc01_linear_neg 1 (by norm_num) (fun x y ↦ by ring) a

end ExtremeCertainty

/-! ### Proposition 2: Effect Similarity and Decision Convergence -/

section EffectSimilarity

/-- Convex action averaging bound: if $a_{MA} = p_1 a^*_1 + (1 - p_1) a^*_2$
with $p_1 \in [0, 1]$ and $|a^*_1 - a^*_2| \le \varepsilon$, then $a_{MA}$ lies within
$\varepsilon$ of both $a^*_1$ and $a^*_2$. -/
theorem convexActionAveraging_dist_le {a₁ a₂ p₁ ε : ℝ}
    (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) (hε : |a₁ - a₂| ≤ ε) :
    |(p₁ * a₁ + (1 - p₁) * a₂) - a₁| ≤ ε ∧ |(p₁ * a₁ + (1 - p₁) * a₂) - a₂| ≤ ε := by
  have h1 : (p₁ * a₁ + (1 - p₁) * a₂) - a₁ = -(1 - p₁) * (a₁ - a₂) := by ring
  have h2 : (p₁ * a₁ + (1 - p₁) * a₂) - a₂ = p₁ * (a₁ - a₂) := by ring
  have hnonneg : 0 ≤ |a₁ - a₂| := abs_nonneg _
  constructor
  · rw [h1, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    nlinarith
  · rw [h2, abs_mul, abs_of_nonneg hp₀]
    nlinarith

/-- Midpoint divergence bound: For convex action averaging
$a_{MA}(p_1) = p_1 a^*_1 + (1 - p_1) a^*_2$ against model selection
$a_{MS}(p_1) = \text{if } 1/2 \le p_1 \text{ then } a^*_1 \text{ else } a^*_2$, the divergence
$|a_{MA}(p_1) - a_{MS}(p_1)| = \min(p_1, 1 - p_1) |a^*_1 - a^*_2|$ attains its maximum at
$p_1 = 1/2$. -/
theorem convexActionAveraging_dist_ms_le_midpoint {a₁ a₂ p₁ : ℝ}
    (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) :
    let a_MA : ℝ → ℝ := fun p ↦ p * a₁ + (1 - p) * a₂
    let a_MS : ℝ → ℝ := fun p ↦ if 2⁻¹ ≤ p then a₁ else a₂
    |a_MA p₁ - a_MS p₁| = min p₁ (1 - p₁) * |a₁ - a₂| ∧
      |a_MA p₁ - a_MS p₁| ≤ |a_MA 2⁻¹ - a_MS 2⁻¹| := by
  dsimp only
  have hexact : |(p₁ * a₁ + (1 - p₁) * a₂) - (if 2⁻¹ ≤ p₁ then a₁ else a₂)| =
      min p₁ (1 - p₁) * |a₁ - a₂| := by
    by_cases hp : 2⁻¹ ≤ p₁
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hp hnot), min_eq_right (by linarith)]
      have h1 : (p₁ * a₁ + (1 - p₁) * a₂) - a₁ = -(1 - p₁) * (a₁ - a₂) := by ring
      rw [h1, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    · rw [ite_eq_right_iff.mpr (fun hge ↦ absurd hge hp), min_eq_left (by linarith)]
      have h2 : (p₁ * a₁ + (1 - p₁) * a₂) - a₂ = p₁ * (a₁ - a₂) := by ring
      rw [h2, abs_mul, abs_of_nonneg hp₀]
  have hmid : |(2⁻¹ * a₁ + (1 - 2⁻¹) * a₂) - (if (2⁻¹ : ℝ) ≤ 2⁻¹ then a₁ else a₂)| =
      2⁻¹ * |a₁ - a₂| := by
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot)]
    have h1 : (2⁻¹ * a₁ + (1 - 2⁻¹) * a₂) - a₁ = -(2⁻¹ : ℝ) * (a₁ - a₂) := by ring
    rw [h1, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
  refine ⟨hexact, ?_⟩
  rw [hexact, hmid]
  have hmin_le : min p₁ (1 - p₁) ≤ 2⁻¹ := by
    by_cases hp : p₁ ≤ 2⁻¹
    · exact le_trans (min_le_left _ _) hp
    · exact le_trans (min_le_right _ _) (by linarith)
  exact mul_le_mul_of_nonneg_right hmin_le (abs_nonneg _)

/-- Localization of model-averaging actions for unimodal losses: if $R_1$ is unimodal around
$a^*_1 \in A$ and $R_2$ is unimodal around $a^*_2 \in A$, then for every $p_1 \in [0, 1]$, any
model-averaging action $a_{MA}$ lies in $[\min(a^*_1, a^*_2), \max(a^*_1, a^*_2)]$. -/
theorem unimodal_modelAveraging_mem_Icc {A : Set ℝ} {R₁ R₂ : ℝ → ℝ} {a₁ a₂ p₁ a_MA : ℝ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hanti₁ : AntitoneOn R₁ (A ∩ Iic a₁)) (hmono₁ : MonotoneOn R₁ (A ∩ Ici a₁))
    (hstrict₁ : ∀ x ∈ A, x ≠ a₁ → R₁ a₁ < R₁ x)
    (hanti₂ : AntitoneOn R₂ (A ∩ Iic a₂)) (hmono₂ : MonotoneOn R₂ (A ∩ Ici a₂))
    (hstrict₂ : ∀ x ∈ A, x ≠ a₂ → R₂ a₂ < R₂ x)
    (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1)
    (hMA : IsModelAveragingAction A R₁ R₂ p₁ a_MA) :
    min a₁ a₂ ≤ a_MA ∧ a_MA ≤ max a₁ a₂ := by
  rw [isModelAveragingAction_iff] at hMA
  obtain ⟨haMA_mem, haMA_min⟩ := hMA
  by_cases hp_zero : p₁ = 0
  · subst hp_zero
    have hle := haMA_min a₂ ha₂
    simp only [zero_mul, sub_zero, one_mul, zero_add] at hle
    have heq : a_MA = a₂ := by
      by_contra hne
      linarith [hstrict₂ a_MA haMA_mem hne]
    rw [heq]
    exact ⟨min_le_right a₁ a₂, le_max_right a₁ a₂⟩
  · by_cases hp_one : p₁ = 1
    · subst hp_one
      have hle := haMA_min a₁ ha₁
      simp only [one_mul, sub_self, zero_mul, add_zero] at hle
      have heq : a_MA = a₁ := by
        by_contra hne
        linarith [hstrict₁ a_MA haMA_mem hne]
      rw [heq]
      exact ⟨min_le_left a₁ a₂, le_max_left a₁ a₂⟩
    · have hp_pos : 0 < p₁ := lt_of_le_of_ne hp₀ (Ne.symm hp_zero)
      have hq_pos : 0 < 1 - p₁ := sub_pos.mpr (lt_of_le_of_ne hp₁ hp_one)
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        set m := min a₁ a₂
        have hm_mem : m ∈ A := by
          rcases min_cases a₁ a₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [m, hm, ha₁, ha₂]
        have hR₁_le : R₁ m ≤ R₁ a_MA :=
          hanti₁ ⟨haMA_mem, le_of_lt (lt_of_lt_of_le hlt (min_le_left a₁ a₂))⟩
            ⟨hm_mem, min_le_left a₁ a₂⟩ (le_of_lt hlt)
        have hR₂_le : R₂ m ≤ R₂ a_MA :=
          hanti₂ ⟨haMA_mem, le_of_lt (lt_of_lt_of_le hlt (min_le_right a₁ a₂))⟩
            ⟨hm_mem, min_le_right a₁ a₂⟩ (le_of_lt hlt)
        have hstrict_m : R₁ m < R₁ a_MA ∨ R₂ m < R₂ a_MA := by
          rcases min_cases a₁ a₂ with ⟨hm, _⟩ | ⟨hm, _⟩
          · left
            have hne : a_MA ≠ a₁ := ne_of_lt (lt_of_lt_of_le hlt (min_le_left a₁ a₂))
            simpa [m, hm] using hstrict₁ a_MA haMA_mem hne
          · right
            have hne : a_MA ≠ a₂ := ne_of_lt (lt_of_lt_of_le hlt (min_le_right a₁ a₂))
            simpa [m, hm] using hstrict₂ a_MA haMA_mem hne
        have hcomb : p₁ * R₁ m + (1 - p₁) * R₂ m <
            p₁ * R₁ a_MA + (1 - p₁) * R₂ a_MA := by
          rcases hstrict_m with hs₁ | hs₂ <;> nlinarith
        linarith [haMA_min m hm_mem]
      · by_contra hgt
        push Not at hgt
        set M := max a₁ a₂
        have hM_mem : M ∈ A := by
          rcases max_cases a₁ a₂ with ⟨hM, _⟩ | ⟨hM, _⟩ <;> simp [M, hM, ha₁, ha₂]
        have hR₁_le : R₁ M ≤ R₁ a_MA :=
          hmono₁ ⟨hM_mem, le_max_left a₁ a₂⟩
            ⟨haMA_mem, le_of_lt (lt_of_le_of_lt (le_max_left a₁ a₂) hgt)⟩ (le_of_lt hgt)
        have hR₂_le : R₂ M ≤ R₂ a_MA :=
          hmono₂ ⟨hM_mem, le_max_right a₁ a₂⟩
            ⟨haMA_mem, le_of_lt (lt_of_le_of_lt (le_max_right a₁ a₂) hgt)⟩ (le_of_lt hgt)
        have hstrict_M : R₁ M < R₁ a_MA ∨ R₂ M < R₂ a_MA := by
          rcases max_cases a₁ a₂ with ⟨hM, _⟩ | ⟨hM, _⟩
          · left
            have hne : a_MA ≠ a₁ := ne_of_gt (lt_of_le_of_lt (le_max_left a₁ a₂) hgt)
            simpa [M, hM] using hstrict₁ a_MA haMA_mem hne
          · right
            have hne : a_MA ≠ a₂ := ne_of_gt (lt_of_le_of_lt (le_max_right a₁ a₂) hgt)
            simpa [M, hM] using hstrict₂ a_MA haMA_mem hne
        have hcomb : p₁ * R₁ M + (1 - p₁) * R₂ M <
            p₁ * R₁ a_MA + (1 - p₁) * R₂ a_MA := by
          rcases hstrict_M with hs₁ | hs₂ <;> nlinarith
        linarith [haMA_min M hM_mem]

/-- When expected posterior losses $R_1$ and $R_2$ are unimodal around $a^*_1, a^*_2 \in A$,
for every $p_1 \in [0, 1]$, any model-averaging action $a_{MA}$ and model-selection action
$a_{MS}$ satisfy $|a_{MA} - a_{MS}| \le |a^*_1 - a^*_2|$. -/
theorem unimodal_modelAveraging_dist_le {A : Set ℝ} {R₁ R₂ : ℝ → ℝ} {a₁ a₂ p₁ a_MA a_MS : ℝ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hanti₁ : AntitoneOn R₁ (A ∩ Iic a₁)) (hmono₁ : MonotoneOn R₁ (A ∩ Ici a₁))
    (hstrict₁ : ∀ x ∈ A, x ≠ a₁ → R₁ a₁ < R₁ x)
    (hanti₂ : AntitoneOn R₂ (A ∩ Iic a₂)) (hmono₂ : MonotoneOn R₂ (A ∩ Ici a₂))
    (hstrict₂ : ∀ x ∈ A, x ≠ a₂ → R₂ a₂ < R₂ x)
    (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1)
    (hMA : IsModelAveragingAction A R₁ R₂ p₁ a_MA)
    (hMS : IsModelSelectionAction A R₁ R₂ p₁ a_MS) :
    |a_MA - a_MS| ≤ |a₁ - a₂| := by
  obtain ⟨hMA_lo, hMA_hi⟩ := unimodal_modelAveraging_mem_Icc
    ha₁ ha₂ hanti₁ hmono₁ hstrict₁ hanti₂ hmono₂ hstrict₂ hp₀ hp₁ hMA
  have hMS_icc : min a₁ a₂ ≤ a_MS ∧ a_MS ≤ max a₁ a₂ := by
    by_cases hp : 2⁻¹ ≤ p₁
    · have hopt₁ := (isModelSelectionAction_of_ge hp).mp hMS
      rw [isOptimalActionOn_iff] at hopt₁
      have heq : a_MS = a₁ := by
        by_contra hne
        linarith [hstrict₁ a_MS hopt₁.1 hne, hopt₁.2 a₁ ha₁]
      rw [heq]
      exact ⟨min_le_left a₁ a₂, le_max_left a₁ a₂⟩
    · have hopt₂ := (isModelSelectionAction_of_lt (lt_of_not_ge hp)).mp hMS
      rw [isOptimalActionOn_iff] at hopt₂
      have heq : a_MS = a₂ := by
        by_contra hne
        linarith [hstrict₂ a_MS hopt₂.1 hne, hopt₂.2 a₂ ha₂]
      rw [heq]
      exact ⟨min_le_right a₁ a₂, le_max_right a₁ a₂⟩
  rw [abs_le]
  rcases le_total a₁ a₂ with hle | hge
  · rw [min_eq_left hle] at hMA_lo hMS_icc
    rw [max_eq_right hle] at hMA_hi hMS_icc
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    constructor <;> linarith
  · rw [min_eq_right hge] at hMA_lo hMS_icc
    rw [max_eq_left hge] at hMA_hi hMS_icc
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    constructor <;> linarith

/-- Proposition 2 (`BivariateCausalDecisions.tex:268-270`, $\varepsilon$-form) for unimodal
losses: if $|a^*_1 - a^*_2| \le \varepsilon$, then $|a_{MA} - a_{MS}| \le \varepsilon$. -/
theorem unimodal_modelAveraging_dist_le_eps {A : Set ℝ} {R₁ R₂ : ℝ → ℝ}
    {a₁ a₂ p₁ ε a_MA a_MS : ℝ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hanti₁ : AntitoneOn R₁ (A ∩ Iic a₁)) (hmono₁ : MonotoneOn R₁ (A ∩ Ici a₁))
    (hstrict₁ : ∀ x ∈ A, x ≠ a₁ → R₁ a₁ < R₁ x)
    (hanti₂ : AntitoneOn R₂ (A ∩ Iic a₂)) (hmono₂ : MonotoneOn R₂ (A ∩ Ici a₂))
    (hstrict₂ : ∀ x ∈ A, x ≠ a₂ → R₂ a₂ < R₂ x)
    (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1)
    (hMA : IsModelAveragingAction A R₁ R₂ p₁ a_MA)
    (hMS : IsModelSelectionAction A R₁ R₂ p₁ a_MS)
    (hε : |a₁ - a₂| ≤ ε) :
    |a_MA - a_MS| ≤ ε :=
  le_trans
    (unimodal_modelAveraging_dist_le ha₁ ha₂ hanti₁ hmono₁ hstrict₁ hanti₂ hmono₂ hstrict₂
      hp₀ hp₁ hMA hMS)
    hε

private noncomputable def prop2Loss₁ (a : ℝ) : ℝ :=
  if a ≤ -(1 / 20 : ℝ) then -(a + 1 / 20)
  else if a ≤ 1 / 20 then 100 * (a + 1 / 20)
  else 10 - (198 / 19) * (a - 1 / 20)

private noncomputable def prop2Loss₂ (a : ℝ) : ℝ :=
  if a ≤ -(1 / 20 : ℝ) then 10 - 200 * (a + 1 / 20)
  else if a ≤ 1 / 20 then 100 * (1 / 20 - a)
  else if a ≤ 1 / 2 then 20 * (a - 1 / 20)
  else 9 - (89 / 5) * (a - 1 / 2)

private theorem continuous_prop2Loss₁ : Continuous prop2Loss₁ := by
  unfold prop2Loss₁
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const (fun a ha ↦ by rw [ha]; norm_num))
    continuous_id continuous_const (fun a ha ↦ ?_)
  have hle : a ≤ 1 / 20 := by linarith
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot), ha]
  norm_num

private theorem continuous_prop2Loss₂ : Continuous prop2Loss₂ := by
  unfold prop2Loss₂
  have h3 : Continuous (fun a : ℝ ↦
      if a ≤ 1 / 2 then 20 * (a - 1 / 20) else 9 - (89 / 5) * (a - 1 / 2)) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (fun a ha ↦ by rw [ha]; norm_num)
  have h2 : Continuous (fun a : ℝ ↦
      if a ≤ 1 / 20 then 100 * (1 / 20 - a)
      else if a ≤ 1 / 2 then 20 * (a - 1 / 20) else 9 - (89 / 5) * (a - 1 / 2)) :=
    Continuous.if_le (by fun_prop) h3 continuous_id continuous_const (fun a ha ↦ by
      have hle : a ≤ 1 / 2 := by linarith
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot), ha]
      norm_num)
  refine Continuous.if_le (by fun_prop) h2 continuous_id continuous_const (fun a ha ↦ ?_)
  have hle : a ≤ 1 / 20 := by linarith
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot), ha]
  norm_num

/-- Counterexample showing decision convergence fails for general multimodal continuous losses
under compact action spaces: on $A = [-1, 1]$, continuous piecewise-linear
losses $R_1, R_2$ have unique minimizers $a^*_1 = -1/20$ and $a^*_2 = 1/20$ with
$|a^*_1 - a^*_2| = 1/10$, yet at $p_1 = 1/2$ the unique model-averaging action is $a_{MA} = 1$,
giving $|a_{MA} - a_{MS}| = 21/20 > 1/10$. -/
theorem counterexample_prop2_general_continuous :
    ∃ (P : RegularDecisionProblem ℝ) (a₁ a₂ : ℝ),
      P.actions = Icc (-1 : ℝ) 1 ∧
      IsOptimalActionOn P.actions P.expectedLoss₁ a₁ ∧
      (∀ x ∈ P.actions, IsOptimalActionOn P.actions P.expectedLoss₁ x → x = a₁) ∧
      IsOptimalActionOn P.actions P.expectedLoss₂ a₂ ∧
      (∀ x ∈ P.actions, IsOptimalActionOn P.actions P.expectedLoss₂ x → x = a₂) ∧
      |a₁ - a₂| = 1 / 10 ∧
      ∀ a_MA a_MS,
        IsModelAveragingAction P.actions P.expectedLoss₁ P.expectedLoss₂ 2⁻¹ a_MA →
        IsModelSelectionAction P.actions P.expectedLoss₁ P.expectedLoss₂ 2⁻¹ a_MS →
        |a₁ - a₂| < |a_MA - a_MS| := by
  let P : RegularDecisionProblem ℝ :=
    { actions := Icc (-1 : ℝ) 1
      nonempty_actions := ⟨0, by norm_num⟩
      isCompact_actions := isCompact_Icc
      expectedLoss₁ := prop2Loss₁
      expectedLoss₂ := prop2Loss₂
      continuousOn_expectedLoss₁ := continuous_prop2Loss₁.continuousOn
      continuousOn_expectedLoss₂ := continuous_prop2Loss₂.continuousOn }
  refine ⟨P, -(1 / 20 : ℝ), (1 / 20 : ℝ), rfl, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [isOptimalActionOn_iff]
    refine ⟨by dsimp only [P]; norm_num, fun x hx ↦ ?_⟩
    simp only [P, prop2Loss₁]
    split_ifs <;> linarith [hx.1, hx.2]
  · intro x hx hopt
    rw [isOptimalActionOn_iff] at hopt
    have hle := hopt.2 (-(1 / 20 : ℝ)) (by dsimp only [P]; norm_num)
    simp only [P, prop2Loss₁] at hle
    split_ifs at hle <;> linarith [hx.1, hx.2]
  · rw [isOptimalActionOn_iff]
    refine ⟨by dsimp only [P]; norm_num, fun x hx ↦ ?_⟩
    simp only [P, prop2Loss₂]
    split_ifs <;> linarith [hx.1, hx.2]
  · intro x hx hopt
    rw [isOptimalActionOn_iff] at hopt
    have hle := hopt.2 (1 / 20 : ℝ) (by dsimp only [P]; norm_num)
    simp only [P, prop2Loss₂] at hle
    split_ifs at hle <;> linarith [hx.1, hx.2]
  · intro a_MA a_MS hMA hMS
    rw [isModelAveragingAction_iff] at hMA
    have haMA_eq : a_MA = 1 := by
      have hle := hMA.2 1 (by dsimp only [P]; norm_num)
      simp only [P, prop2Loss₁, prop2Loss₂] at hle
      split_ifs at hle <;> linarith [hMA.1.1, hMA.1.2]
    have hopt₁ := (isModelSelectionAction_of_ge (le_rfl : (2⁻¹ : ℝ) ≤ 2⁻¹)).mp hMS
    rw [isOptimalActionOn_iff] at hopt₁
    have haMS_eq : a_MS = -(1 / 20 : ℝ) := by
      have hle := hopt₁.2 (-(1 / 20 : ℝ)) (by dsimp only [P]; norm_num)
      simp only [P, prop2Loss₁] at hle
      split_ifs at hle <;> linarith [hopt₁.1.1, hopt₁.1.2]
    rw [haMA_eq, haMS_eq]
    norm_num

end EffectSimilarity

/-! ### Definition 1 & Proposition 3: Loss Sensitivity -/

section LossSensitivity

/-- A loss function $L : \mathbb{R} \to \mathbb{R}$ is $\kappa$-sensitive on action set
$A \subseteq \mathbb{R}$ if for all $a_1, a_2 \in A$ and $\delta \ge 0$ with
$\delta \le |a_1 - a_2|$, $|L(a_1) - L(a_2)| \ge \kappa \delta$. -/
@[nolint defsWithUnderscore]
def IsKappaSensitive (A : Set ℝ) (L : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ δ ≥ 0, δ ≤ |a₁ - a₂| → κ * δ ≤ |L a₁ - L a₂|

/-- Equivalence between `IsKappaSensitive A L κ` and the direct Lipschitz-type lower bound
$\kappa |a_1 - a_2| \le |L(a_1) - L(a_2)|$ for all $a_1, a_2 \in A$. -/
@[simp]
theorem isKappaSensitive_iff_abs {A : Set ℝ} {L : ℝ → ℝ} {κ : ℝ} :
    IsKappaSensitive A L κ ↔ ∀ a₁ ∈ A, ∀ a₂ ∈ A, κ * |a₁ - a₂| ≤ |L a₁ - L a₂| where
  mp h a₁ ha₁ a₂ ha₂ := h a₁ ha₁ a₂ ha₂ |a₁ - a₂| (abs_nonneg _) le_rfl
  mpr h a₁ ha₁ a₂ ha₂ δ hδ₀ hδ := by
    rcases le_total 0 κ with hκ | hκ
    · exact le_trans (mul_le_mul_of_nonneg_left hδ hκ) (h a₁ ha₁ a₂ ha₂)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hκ hδ₀) (abs_nonneg _)

/-- Counterexample showing $\kappa$-sensitivity does not force a positive loss gap: on $A = [0,
1]$, the linear losses $L_1(a) = a$ and $L_2(a) = 1 - a$ are
$1$-sensitive with optimal actions $a^*_1 = 0$ and $a^*_2 = 1$ ($\Delta = 1$), yet at $p_1 = 3/5$
($p_2 = 2/5$) both model selection and model averaging select $a_{MS} = a_{MA} = 0$, giving $0$
loss reduction against a strictly positive claimed lower bound
$1 \cdot 1 \cdot \min(3/5, 2/5) \cdot (2/5) = 4/25$. -/
theorem counterexample_prop3 :
    let A : Set ℝ := Icc 0 1
    let L₁ : ℝ → ℝ := fun a ↦ a
    let L₂ : ℝ → ℝ := fun a ↦ 1 - a
    let p₁ : ℝ := 3 / 5
    IsKappaSensitive A L₁ 1 ∧
      IsKappaSensitive A L₂ 1 ∧
      IsOptimalActionOn A L₁ 0 ∧
      IsOptimalActionOn A L₂ 1 ∧
      IsModelSelectionAction A L₁ L₂ p₁ 0 ∧
      IsModelAveragingAction A L₁ L₂ p₁ 0 ∧
      modelAveragedLoss L₁ L₂ p₁ 0 - modelAveragedLoss L₁ L₂ p₁ 0 <
        1 * |(0 : ℝ) - 1| * min p₁ (1 - p₁) * (1 - p₁) ∧
      L₂ 0 - L₂ 0 < 1 * |(0 : ℝ) - 1| * min p₁ (1 - p₁) * (1 - p₁) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isKappaSensitive_iff_abs]
    intro a₁ _ a₂ _
    simp
  · rw [isKappaSensitive_iff_abs]
    intro a₁ _ a₂ _
    have heq : (1 - a₁) - (1 - a₂) = -(a₁ - a₂) := by ring
    rw [heq, abs_neg, one_mul]
  · rw [isOptimalActionOn_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩, fun x hx ↦ hx.1⟩
  · rw [isOptimalActionOn_iff]
    exact ⟨⟨zero_le_one, le_rfl⟩, fun x hx ↦ by linarith [hx.2]⟩
  · rw [isModelSelectionAction_of_ge (by norm_num), isOptimalActionOn_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩, fun x hx ↦ hx.1⟩
  · rw [isModelAveragingAction_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun x hx ↦ ?_⟩
    linarith [hx.1]
  · norm_num [modelAveragedLoss_apply]
  · norm_num

/-- Strengthening of `counterexample_prop3`: on $A = [0, 1]$ with $L_1(a) = a$,
$L_2(a) = 1 - a$, and $p_1 = 3/5$, $a_{MS} = 0$ and $a_{MA} = 0$ are the unique model-selection
and Bayes model-averaging actions, and even under convex action averaging
$a'_{MA} = p_1 a^*_1 + (1 - p_1) a^*_2 = 2/5$, the expected loss reduction is strictly negative
($-2/25 < 0 < 4/25$). -/
theorem counterexample_prop3_unique_and_actionAveraging :
    let A : Set ℝ := Icc 0 1
    let L₁ : ℝ → ℝ := fun a ↦ a
    let L₂ : ℝ → ℝ := fun a ↦ 1 - a
    let p₁ : ℝ := 3 / 5
    (∀ a, IsModelSelectionAction A L₁ L₂ p₁ a ↔ a = 0) ∧
      (∀ a, IsModelAveragingAction A L₁ L₂ p₁ a ↔ a = 0) ∧
      modelAveragedLoss L₁ L₂ p₁ 0 -
          modelAveragedLoss L₁ L₂ p₁ (p₁ * 0 + (1 - p₁) * 1) < 0 ∧
      modelAveragedLoss L₁ L₂ p₁ 0 -
          modelAveragedLoss L₁ L₂ p₁ (p₁ * 0 + (1 - p₁) * 1) <
        1 * |(0 : ℝ) - 1| * min p₁ (1 - p₁) * (1 - p₁) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [isModelSelectionAction_of_ge (by norm_num)]
    exact isOptimalActionOn_Icc01_linear_pos 1 one_pos (fun x y ↦ by ring) a
  · exact isModelAveragingAction_Icc01_linear_pos (1 / 5) (by norm_num)
      (fun x y ↦ by simp only [modelAveragedLoss_apply]; ring)
  · norm_num [modelAveragedLoss_apply]
  · norm_num

/-- Under posterior structure distribution $(p_1, 1 - p_1)$, any model-averaging action $a_{MA}$
achieves posterior expected loss no greater than any feasible action $a_{MS} \in A$. -/
theorem modelAveragedLoss_le_of_isModelAveragingAction {𝒜 : Type*} {A : Set 𝒜}
    {R₁ R₂ : 𝒜 → ℝ} {p₁ : ℝ} {a_MA a_MS : 𝒜}
    (hMA : IsModelAveragingAction A R₁ R₂ p₁ a_MA) (haMS : a_MS ∈ A) :
    0 ≤ modelAveragedLoss R₁ R₂ p₁ a_MS - modelAveragedLoss R₁ R₂ p₁ a_MA := by
  rw [isModelAveragingAction_iff] at hMA
  have hle := hMA.2 a_MS haMS
  simp only [modelAveragedLoss_apply]
  linarith

end LossSensitivity

/-! ### Examples 1 & 2 and Quadratic Comparative Statics (`BivariateCausalDecisions.tex:164-186`,
Sections 6.4–6.5) -/

section ExamplesAndQuadratic

/-- Cost-benefit loss function
$L(a, \mathcal{G}_i, \boldsymbol{\theta}_i) = c \cdot a - b \cdot \mathrm{ATE}_i \cdot a +
\eta_i \cdot a$ for binary treatment decision $a \in \{0, 1\}$. -/
@[nolint defsWithUnderscore]
def treatmentLoss (c b ate η a : ℝ) : ℝ :=
  c * a - b * ate * a + η * a

@[simp]
theorem treatmentLoss_apply (c b ate η a : ℝ) :
    treatmentLoss c b ate η a = c * a - b * ate * a + η * a := by
  simp [treatmentLoss]

theorem treatmentLoss_zero (c b ate η : ℝ) :
    treatmentLoss c b ate η 0 = 0 := by
  simp [treatmentLoss]

theorem treatmentLoss_one (c b ate η : ℝ) :
    treatmentLoss c b ate η 1 = c - b * ate + η := by
  simp [treatmentLoss]

/-- Treating ($a = 1$) incurs no higher loss than not treating ($a = 0$) iff the
benefit-weighted ATE $b \cdot \mathrm{ATE}$ covers total cost $c + \eta$. -/
theorem treatmentLoss_one_le_zero_iff (c b ate η : ℝ) :
    treatmentLoss c b ate η 1 ≤ treatmentLoss c b ate η 0 ↔ c + η ≤ b * ate := by
  simp only [treatmentLoss_one, treatmentLoss_zero]
  constructor <;> intro h <;> linarith

/-- Optimality of treating ($a = 1$) over $\{0, 1\}$ under `treatmentLoss`. -/
theorem isOptimalActionOn_binary_treatment_one (c b ate η : ℝ) :
    IsOptimalActionOn ({0, 1} : Set ℝ) (treatmentLoss c b ate η) 1 ↔ c + η ≤ b * ate := by
  rw [isOptimalActionOn_iff]
  simp only [mem_insert_iff, mem_singleton_iff, or_true, true_and,
    forall_eq_or_imp, forall_eq, le_rfl, and_true]
  exact treatmentLoss_one_le_zero_iff c b ate η

/-- Optimality of not treating ($a = 0$) over $\{0, 1\}$ under `treatmentLoss`. -/
theorem isOptimalActionOn_binary_treatment_zero (c b ate η : ℝ) :
    IsOptimalActionOn ({0, 1} : Set ℝ) (treatmentLoss c b ate η) 0 ↔ b * ate ≤ c + η := by
  rw [isOptimalActionOn_iff]
  simp only [mem_insert_iff, mem_singleton_iff, true_or, true_and,
    forall_eq_or_imp, forall_eq, le_rfl]
  simp only [treatmentLoss_zero, treatmentLoss_one]
  constructor <;> intro h <;> linarith

/-- General continuous intervention loss
$L(a, \mathcal{G}_i, \boldsymbol{\theta}_i) = \frac{1}{2}(\tau_i(x + a) - Y^*)^2 + \lambda a^2$
for causal effect function $\tau_i$, baseline $x$, target outcome $Y^*$, and action cost
$\lambda \ge 0$. -/
@[nolint defsWithUnderscore]
noncomputable def continuousInterventionLoss (τ : ℝ → ℝ) (YStar lam x a : ℝ) : ℝ :=
  (1 / 2) * (τ (x + a) - YStar) ^ 2 + lam * a ^ 2

@[simp]
theorem continuousInterventionLoss_apply (τ : ℝ → ℝ) (YStar lam x a : ℝ) :
    continuousInterventionLoss τ YStar lam x a =
      (1 / 2) * (τ (x + a) - YStar) ^ 2 + lam * a ^ 2 := by
  simp [continuousInterventionLoss]

/-- Quadratic marginal-effect intervention loss
$L(a) = \frac{1}{2}(E - a)^2 + \lambda a^2$ aligning action $a \in \mathbb{R}$ with marginal
causal effect $E$ under quadratic action penalty $\lambda \ge 0$. -/
@[nolint defsWithUnderscore]
noncomputable def quadraticInterventionLoss (E lam a : ℝ) : ℝ :=
  (1 / 2) * (E - a) ^ 2 + lam * a ^ 2

@[simp]
theorem quadraticInterventionLoss_apply (E lam a : ℝ) :
    quadraticInterventionLoss E lam a = (1 / 2) * (E - a) ^ 2 + lam * a ^ 2 := by
  simp [quadraticInterventionLoss]

/-- Exact completed-square decomposition of `quadraticInterventionLoss` for $1 + 2\lambda \ne 0$:
$\frac{1}{2}(E - a)^2 + \lambda a^2 =
\frac{1 + 2\lambda}{2}\left(a - \frac{E}{1 + 2\lambda}\right)^2 +
\frac{\lambda E^2}{1 + 2\lambda}$. -/
theorem quadraticInterventionLoss_eq_sq {E lam : ℝ} (hlam : 1 + 2 * lam ≠ 0) (a : ℝ) :
    quadraticInterventionLoss E lam a =
      ((1 + 2 * lam) / 2) * (a - E / (1 + 2 * lam)) ^ 2 + (lam * E ^ 2) / (1 + 2 * lam) := by
  simp only [quadraticInterventionLoss_apply]
  field_simp
  ring

/-- Excess quadratic loss over the optimal action $a^* = E / (1 + 2\lambda)$ equals
$\frac{1 + 2\lambda}{2}(a - a^*)^2$, showing curvature $\kappa = 1 + 2\lambda$. -/
theorem quadraticInterventionLoss_sub_opt (E lam : ℝ) (hlam : 1 + 2 * lam ≠ 0) (a : ℝ) :
    quadraticInterventionLoss E lam a -
      quadraticInterventionLoss E lam (E / (1 + 2 * lam)) =
      ((1 + 2 * lam) / 2) * (a - E / (1 + 2 * lam)) ^ 2 := by
  rw [quadraticInterventionLoss_eq_sq hlam a,
    quadraticInterventionLoss_eq_sq hlam (E / (1 + 2 * lam))]
  ring

/-- For $\lambda \ge 0$, $a^* = E / (1 + 2\lambda)$ globally minimizes
`quadraticInterventionLoss E lam` on $\mathbb{R}$. -/
theorem quadraticOptimalAction_isMinOn {E lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (quadraticInterventionLoss E lam) univ (E / (1 + 2 * lam)) := by
  rw [isMinOn_iff]
  intro a _
  have hne : 1 + 2 * lam ≠ 0 := by linarith
  have hdiff := quadraticInterventionLoss_sub_opt E lam hne a
  have hnonneg : 0 ≤ ((1 + 2 * lam) / 2) * (a - E / (1 + 2 * lam)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Uniqueness of the global minimizer $a^* = E / (1 + 2\lambda)$ of
`quadraticInterventionLoss E lam` for $\lambda \ge 0$. -/
theorem quadraticOptimalAction_unique {E lam : ℝ} (hlam : 0 ≤ lam) {a : ℝ}
    (ha : IsOptimalActionOn univ (quadraticInterventionLoss E lam) a) :
    a = E / (1 + 2 * lam) := by
  have hne : 1 + 2 * lam ≠ 0 := by linarith
  have hle := (isOptimalActionOn_iff.mp ha).2 (E / (1 + 2 * lam)) (mem_univ _)
  have hdiff := quadraticInterventionLoss_sub_opt E lam hne a
  have hsq_le : ((1 + 2 * lam) / 2) * (a - E / (1 + 2 * lam)) ^ 2 ≤ 0 := by linarith
  have hpos : 0 < (1 + 2 * lam) / 2 := by linarith
  have hsq_zero : (a - E / (1 + 2 * lam)) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_le hpos) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

private theorem quadratic_modelAveragedLoss_sub_opt (E₁ lam p₁ : ℝ)
    (hlam : 1 + 2 * lam ≠ 0) (a : ℝ) :
    modelAveragedLoss (quadraticInterventionLoss E₁ lam)
        (quadraticInterventionLoss 0 lam) p₁ a -
      modelAveragedLoss (quadraticInterventionLoss E₁ lam)
        (quadraticInterventionLoss 0 lam) p₁ (p₁ * (E₁ / (1 + 2 * lam))) =
      ((1 + 2 * lam) / 2) * (a - p₁ * (E₁ / (1 + 2 * lam))) ^ 2 := by
  simp only [modelAveragedLoss_apply, quadraticInterventionLoss_apply]
  field_simp
  ring

/-- For quadratic intervention losses with marginal effect $E_1$ under $\mathcal{G}_1$ and $0$
under $\mathcal{G}_2$ ($\lambda \ge 0$), an action $a_{MA} \in \mathbb{R}$ is model-averaging
optimal iff $a_{MA} = p_1 \frac{E_1}{1 + 2\lambda}$. -/
theorem quadraticModelAveraging_eq {E₁ lam p₁ a_MA : ℝ} (hlam : 0 ≤ lam) :
    IsModelAveragingAction univ (quadraticInterventionLoss E₁ lam)
      (quadraticInterventionLoss 0 lam) p₁ a_MA ↔
      a_MA = p₁ * (E₁ / (1 + 2 * lam)) := by
  have hne : 1 + 2 * lam ≠ 0 := by linarith
  have hpos : 0 < (1 + 2 * lam) / 2 := by linarith
  rw [isModelAveragingAction_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle := hmin (p₁ * (E₁ / (1 + 2 * lam))) (mem_univ _)
    have hdiff := quadratic_modelAveragedLoss_sub_opt E₁ lam p₁ hne a_MA
    simp only [modelAveragedLoss_apply] at hdiff
    have hsq_le : ((1 + 2 * lam) / 2) * (a_MA - p₁ * (E₁ / (1 + 2 * lam))) ^ 2 ≤ 0 := by
      linarith
    have hsq_zero : (a_MA - p₁ * (E₁ / (1 + 2 * lam))) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_le hpos) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl
    refine ⟨mem_univ _, fun x _ ↦ ?_⟩
    have hdiff := quadratic_modelAveragedLoss_sub_opt E₁ lam p₁ hne x
    simp only [modelAveragedLoss_apply] at hdiff
    have hnonneg : 0 ≤ ((1 + 2 * lam) / 2) * (x - p₁ * (E₁ / (1 + 2 * lam))) ^ 2 :=
      mul_nonneg (le_of_lt hpos) (sq_nonneg _)
    linarith

/-- For quadratic intervention losses with marginal effect $E_1$ under $\mathcal{G}_1$ and $0$
under $\mathcal{G}_2$ ($\lambda \ge 0$), an action $a_{MS} \in \mathbb{R}$ is model-selection
optimal iff $a_{MS} = \frac{E_1}{1 + 2\lambda}$ when $p_1 \ge 1/2$ and $a_{MS} = 0$ when
$p_1 < 1/2$. -/
theorem quadraticModelSelection_eq {E₁ lam p₁ a_MS : ℝ} (hlam : 0 ≤ lam) :
    IsModelSelectionAction univ (quadraticInterventionLoss E₁ lam)
      (quadraticInterventionLoss 0 lam) p₁ a_MS ↔
      a_MS = if 2⁻¹ ≤ p₁ then E₁ / (1 + 2 * lam) else 0 := by
  by_cases hp : 2⁻¹ ≤ p₁
  · rw [isModelSelectionAction_of_ge hp, ite_eq_left_iff.mpr (fun hnot ↦ absurd hp hnot)]
    constructor
    · exact quadraticOptimalAction_unique hlam
    · rintro rfl
      rw [isOptimalActionOn_iff]
      exact ⟨mem_univ _, quadraticOptimalAction_isMinOn hlam⟩
  · have hlt : p₁ < 2⁻¹ := lt_of_not_ge hp
    rw [isModelSelectionAction_of_lt hlt, ite_eq_right_iff.mpr (fun hge ↦ absurd hge hp)]
    constructor
    · intro hopt
      simpa using quadraticOptimalAction_unique (E := 0) hlam hopt
    · rintro rfl
      have hopt0 :
          IsOptimalActionOn univ (quadraticInterventionLoss 0 lam) (0 / (1 + 2 * lam)) := by
        rw [isOptimalActionOn_iff]
        exact ⟨mem_univ _, quadraticOptimalAction_isMinOn (E := 0) hlam⟩
      simpa using hopt0

/-- Expected posterior loss difference
$\Delta L = R_{\mathrm{MA}}(a_{MS}) - R_{\mathrm{MA}}(a_{MA})$ for the quadratic intervention
decision problem with marginal effect $E_1$ under $\mathcal{G}_1$ and $0$ under $\mathcal{G}_2$. -/
@[nolint defsWithUnderscore]
noncomputable def quadraticExpectedLossDiff (E₁ lam p₁ : ℝ) : ℝ :=
  modelAveragedLoss (quadraticInterventionLoss E₁ lam) (quadraticInterventionLoss 0 lam) p₁
      (if 2⁻¹ ≤ p₁ then E₁ / (1 + 2 * lam) else 0) -
    modelAveragedLoss (quadraticInterventionLoss E₁ lam) (quadraticInterventionLoss 0 lam) p₁
      (p₁ * (E₁ / (1 + 2 * lam)))

@[simp]
theorem quadraticExpectedLossDiff_apply (E₁ lam p₁ : ℝ) :
    quadraticExpectedLossDiff E₁ lam p₁ =
      modelAveragedLoss (quadraticInterventionLoss E₁ lam) (quadraticInterventionLoss 0 lam) p₁
          (if 2⁻¹ ≤ p₁ then E₁ / (1 + 2 * lam) else 0) -
        modelAveragedLoss (quadraticInterventionLoss E₁ lam) (quadraticInterventionLoss 0 lam) p₁
          (p₁ * (E₁ / (1 + 2 * lam))) := by
  simp [quadraticExpectedLossDiff]

/-- For $\lambda \ge 0$ and $p_1 \in \mathbb{R}$, with optimal-action gap
$\Delta = |E_1 / (1 + 2\lambda) - 0|$, the expected posterior loss advantage of model averaging
over model selection under quadratic intervention loss equals
$\Delta L = \frac{1 + 2\lambda}{2} \Delta^2 \min(p_1, 1 - p_1)^2$. -/
theorem quadratic_expected_loss_diff_exact {E₁ lam : ℝ} (hlam : 0 ≤ lam) (p₁ : ℝ) :
    let Δ : ℝ := |E₁ / (1 + 2 * lam) - 0|
    quadraticExpectedLossDiff E₁ lam p₁ =
      ((1 + 2 * lam) / 2) * Δ ^ 2 * (min p₁ (1 - p₁)) ^ 2 := by
  dsimp only
  have hne : 1 + 2 * lam ≠ 0 := by linarith
  rw [quadraticExpectedLossDiff_apply, quadratic_modelAveragedLoss_sub_opt E₁ lam p₁ hne]
  simp only [sub_zero, sq_abs]
  by_cases hp : 2⁻¹ ≤ p₁
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hp hnot), min_eq_right (by linarith)]
    ring
  · rw [ite_eq_right_iff.mpr (fun hge ↦ absurd hge hp), min_eq_left (by linarith)]
    ring

/-- Explicit closed-form formula for `quadraticExpectedLossDiff` in terms of $E_1$, $\lambda$,
and $p_1$: $\Delta L = \frac{E_1^2}{2(1 + 2\lambda)} \min(p_1, 1 - p_1)^2$. -/
theorem quadratic_expected_loss_diff_formula {E₁ lam : ℝ} (hlam : 0 ≤ lam) (p₁ : ℝ) :
    quadraticExpectedLossDiff E₁ lam p₁ =
      (E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min p₁ (1 - p₁)) ^ 2 := by
  have hne : 1 + 2 * lam ≠ 0 := by linarith
  rw [quadratic_expected_loss_diff_exact hlam p₁]
  simp only [sub_zero, sq_abs]
  field_simp

/-- The model-averaging loss advantage `quadraticExpectedLossDiff E₁ lam p₁` vanishes at certain
structure probabilities $p_1 = 0$ and $p_1 = 1$, and converges to $0$ as $p_1 \to 0$ or
$p_1 \to 1$. -/
theorem quadratic_expected_loss_diff_extreme_certainty (E₁ lam : ℝ) (hlam : 0 ≤ lam) :
    quadraticExpectedLossDiff E₁ lam 0 = 0 ∧
      quadraticExpectedLossDiff E₁ lam 1 = 0 ∧
      Tendsto (fun p₁ ↦ quadraticExpectedLossDiff E₁ lam p₁) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) ∧
      Tendsto (fun p₁ ↦ quadraticExpectedLossDiff E₁ lam p₁) (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 0) := by
  have h0 : quadraticExpectedLossDiff E₁ lam 0 = 0 := by
    rw [quadratic_expected_loss_diff_formula hlam 0]
    simp
  have h1 : quadraticExpectedLossDiff E₁ lam 1 = 0 := by
    rw [quadratic_expected_loss_diff_formula hlam 1]
    simp
  have hcont : Continuous (fun p₁ : ℝ ↦
      (E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min p₁ (1 - p₁)) ^ 2) := by
    fun_prop
  have heq : EqOn (fun p₁ ↦ quadraticExpectedLossDiff E₁ lam p₁)
      (fun p₁ ↦ (E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min p₁ (1 - p₁)) ^ 2) (Icc (0 : ℝ) 1) :=
    fun p₁ _ ↦ quadratic_expected_loss_diff_formula hlam p₁
  refine ⟨h0, h1, ?_, ?_⟩
  · have ht0 : Tendsto (fun p₁ : ℝ ↦
        (E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min p₁ (1 - p₁)) ^ 2) (𝓝[Icc (0 : ℝ) 1] 0)
        (𝓝 ((E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min (0 : ℝ) (1 - 0)) ^ 2)) :=
      hcont.continuousWithinAt.tendsto
    have hval0 : (E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min (0 : ℝ) (1 - 0)) ^ 2 = 0 := by simp
    rw [hval0] at ht0
    exact ht0.congr' (eventuallyEq_nhdsWithin_of_eqOn heq.symm)
  · have ht1 : Tendsto (fun p₁ : ℝ ↦
        (E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min p₁ (1 - p₁)) ^ 2) (𝓝[Icc (0 : ℝ) 1] 1)
        (𝓝 ((E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min (1 : ℝ) (1 - 1)) ^ 2)) :=
      hcont.continuousWithinAt.tendsto
    have hval1 : (E₁ ^ 2 / (2 * (1 + 2 * lam))) * (min (1 : ℝ) (1 - 1)) ^ 2 = 0 := by simp
    rw [hval1] at ht1
    exact ht1.congr' (eventuallyEq_nhdsWithin_of_eqOn heq.symm)

/-- For $\lambda \ge 0$ and $p_1 \in [0, 1]$, the model-averaging loss advantage
`quadraticExpectedLossDiff E₁ lam p₁` is maximized at $p_1 = 1/2$. -/
theorem quadratic_expected_loss_diff_le_midpoint {E₁ lam p₁ : ℝ}
    (hlam : 0 ≤ lam) (hp₀ : 0 ≤ p₁) (hp₁ : p₁ ≤ 1) :
    quadraticExpectedLossDiff E₁ lam p₁ ≤ quadraticExpectedLossDiff E₁ lam 2⁻¹ := by
  rw [quadratic_expected_loss_diff_formula hlam p₁,
    quadratic_expected_loss_diff_formula hlam 2⁻¹]
  have hcoeff : 0 ≤ E₁ ^ 2 / (2 * (1 + 2 * lam)) :=
    div_nonneg (sq_nonneg E₁) (by linarith)
  have hmin_nonneg : 0 ≤ min p₁ (1 - p₁) := le_min hp₀ (by linarith)
  have hmin_le : min p₁ (1 - p₁) ≤ min (2⁻¹ : ℝ) (1 - 2⁻¹) := by
    rw [min_eq_left (by norm_num : (2⁻¹ : ℝ) ≤ 1 - 2⁻¹)]
    by_cases hp : p₁ ≤ 2⁻¹
    · exact le_trans (min_le_left _ _) hp
    · exact le_trans (min_le_right _ _) (by linarith)
  have hsq : (min p₁ (1 - p₁)) ^ 2 ≤ (min (2⁻¹ : ℝ) (1 - 2⁻¹)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg hmin_nonneg, abs_of_nonneg (le_min (by norm_num) (by norm_num))]
      exact hmin_le)
  exact mul_le_mul_of_nonneg_left hsq hcoeff

/-- For fixed intervention cost $\lambda \ge 0$ and structure probability $p_1 \in \mathbb{R}$,
the model-averaging advantage `quadraticExpectedLossDiff E₁ lam p₁` increases monotonically with
causal effect size $|E_1|$. -/
theorem quadratic_expected_loss_diff_mono_effect {E₁ E₁' lam : ℝ}
    (hlam : 0 ≤ lam) (p₁ : ℝ) (hE : |E₁| ≤ |E₁'|) :
    quadraticExpectedLossDiff E₁ lam p₁ ≤ quadraticExpectedLossDiff E₁' lam p₁ := by
  rw [quadratic_expected_loss_diff_formula hlam p₁,
    quadratic_expected_loss_diff_formula hlam p₁]
  have hsq : E₁ ^ 2 ≤ E₁' ^ 2 := sq_le_sq.mpr hE
  have hden : 0 < 2 * (1 + 2 * lam) := by linarith
  have hmin : 0 ≤ (min p₁ (1 - p₁)) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (le_of_lt hden)) hmin

/-- Although higher intervention cost $\lambda$ increases loss curvature $\kappa = 1 + 2\lambda$,
optimal-action shrinkage $a^*_1 = E_1 / (1 + 2\lambda)$ dominates so that
`quadraticExpectedLossDiff E₁ lam p₁` decreases monotonically as $\lambda$ increases
($0 \le \lambda_1 \le \lambda_2$). -/
theorem quadratic_expected_loss_diff_anti_cost {E₁ lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (p₁ : ℝ) :
    quadraticExpectedLossDiff E₁ lam₂ p₁ ≤ quadraticExpectedLossDiff E₁ lam₁ p₁ := by
  have hlam₂ : 0 ≤ lam₂ := le_trans hlam₁ hlam₁₂
  rw [quadratic_expected_loss_diff_formula hlam₂ p₁,
    quadratic_expected_loss_diff_formula hlam₁ p₁]
  have hden₁ : 0 < 2 * (1 + 2 * lam₁) := by linarith
  have hden₁₂ : 2 * (1 + 2 * lam₁) ≤ 2 * (1 + 2 * lam₂) := by linarith
  have hdiv : E₁ ^ 2 / (2 * (1 + 2 * lam₂)) ≤ E₁ ^ 2 / (2 * (1 + 2 * lam₁)) :=
    div_le_div_of_nonneg_left (sq_nonneg E₁) hden₁ hden₁₂
  exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)

end ExamplesAndQuadratic

end Papers.arxiv_2507_23495
