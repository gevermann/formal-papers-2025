module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.Defs
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Section 3: Semicontinuity Lemmas for Measures and Multiplicity

This module formalizes the first part of Section 3 ("Existence of minimizers", Lemma 3.1,
Corollary 3.2, and Proposition 3.3) of Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda,
*"Optimal control for multiagent systems with simultaneous aggregation"* (`arXiv:2503.09168`).

## Main declarations

- `Papers.arxiv_2503_09168.lowerEnvelopeSeq`: the lower semicontinuous envelope sequence
  $u_m(x) = \sup_{U \text{ open}, x \in U} \inf_{n \ge m, y \in U} g_n(y)$ from the proof of
  Lemma 3.1.
- `Papers.arxiv_2503_09168.liminfEnvelope`: the joint lower limit envelope
  $g(x) = \min\{\liminf_{n \to \infty} g_n(x), \liminf_{n \to \infty, y \to x} g_n(y)\}$ of
  Lemma 3.1.
- `Papers.arxiv_2503_09168.lemma_semicont`: Lemma 3.1, Fatou-type
  lower semicontinuity inequality for integrals against weakly converging probability measures.
- `cor_lscabs` and `cor_lscabs_nnreal`: Corollary 3.2, parameter-dependent lower semicontinuity
  of integrals for sequentially
  lower semicontinuous integrands.
- `Papers.arxiv_2503_09168.IsUpperSemicontinuousSetValued`: upper semicontinuity of a set-valued
  map $C : X \rightrightarrows Y$.
- `Papers.arxiv_2503_09168.compositeInnerMap`: the composite map
  $h_{r, C}(x, \theta) = f(x, \theta, (r_\sharp \theta)(C(x)))$ of Proposition 3.3.
- `prop_lscinner`, `prop_lscinner_Icc`: Proposition 3.3, sequential lower semicontinuity of
  $h_{r, C}$.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Topology

/-! ## Lemma 3.1: Fatou-Type Semicontinuity for Weakly Converging Measures -/

/-- The lower envelope sequence $u_m : X \to [0, +\infty]$ constructed in the proof of Lemma 3.1:
$$u_m(x) := \sup\Big\{\inf\{g_n(y) : y \in U, n \in \mathbb{N}, n \ge m\} :
  U \subseteq X, U \text{ open}, x \in U\Big\}.$$ -/
noncomputable def lowerEnvelopeSeq {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ⨆ (U : Set X) (_ : IsOpen U) (_ : x ∈ U),
    ⨅ (n : ℕ) (_ : m ≤ n) (y : X) (_ : y ∈ U), g n y

theorem lowerEnvelopeSeq_def {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (m : ℕ) :
    lowerEnvelopeSeq g m = fun x ↦
      ⨆ (U : Set X) (_ : IsOpen U) (_ : x ∈ U),
        ⨅ (n : ℕ) (_ : m ≤ n) (y : X) (_ : y ∈ U), g n y := by
  rfl

@[simp]
theorem lowerEnvelopeSeq_apply {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (m : ℕ) (x : X) :
    lowerEnvelopeSeq g m x =
      ⨆ (U : Set X) (_ : IsOpen U) (_ : x ∈ U),
        ⨅ (n : ℕ) (_ : m ≤ n) (y : X) (_ : y ∈ U), g n y := by
  rfl

/-- The joint lower-limit envelope $g : X \to [0, +\infty]$ of Lemma 3.1:
$$g(x) := \min\left\{\liminf_{n \to +\infty} g_n(x),
  \liminf_{\substack{n \to +\infty \\ y \to x}} g_n(y)\right\}.$$ -/
noncomputable def liminfEnvelope {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  min (liminf (fun n ↦ g n x) atTop)
    (liminf (fun p : ℕ × X ↦ g p.1 p.2) (atTop ×ˢ 𝓝 x))

theorem liminfEnvelope_def {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) :
    liminfEnvelope g = fun x ↦
      min (liminf (fun n ↦ g n x) atTop)
        (liminf (fun p : ℕ × X ↦ g p.1 p.2) (atTop ×ˢ 𝓝 x)) := by
  rfl

@[simp]
theorem liminfEnvelope_apply {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (x : X) :
    liminfEnvelope g x =
      min (liminf (fun n ↦ g n x) atTop)
        (liminf (fun p : ℕ × X ↦ g p.1 p.2) (atTop ×ˢ 𝓝 x)) := by
  rfl

/-- First step in the proof of Lemma 3.1: for every $m \in \mathbb{N}$,
the envelope $u_m$ is lower semicontinuous on $X$. -/
theorem lowerSemicontinuous_lowerEnvelopeSeq {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (m : ℕ) :
    LowerSemicontinuous (lowerEnvelopeSeq g m) := by
  intro x a ha
  change a < lowerEnvelopeSeq g m x at ha
  rw [lowerEnvelopeSeq_apply, lt_iSup_iff] at ha
  rcases ha with ⟨U, ha⟩
  rw [lt_iSup_iff] at ha
  rcases ha with ⟨hU_open, ha⟩
  rw [lt_iSup_iff] at ha
  rcases ha with ⟨hxU, ha⟩
  filter_upwards [hU_open.mem_nhds hxU] with z hzU
  change a < lowerEnvelopeSeq g m z
  refine ha.trans_le ?_
  rw [lowerEnvelopeSeq_apply]
  exact le_iSup_of_le U (le_iSup_of_le hU_open (le_iSup_of_le hzU le_rfl))

/-- Every lower envelope $u_m$ is Borel measurable on any space with measurable open sets. -/
theorem measurable_lowerEnvelopeSeq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (g : ℕ → X → ℝ≥0∞) (m : ℕ) :
    Measurable (lowerEnvelopeSeq g m) :=
  (lowerSemicontinuous_lowerEnvelopeSeq g m).measurable

/-- The sequence of lower envelopes $\{u_m\}_{m \in \mathbb{N}}$ is monotone non-decreasing in
$m$. -/
theorem monotone_lowerEnvelopeSeq {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) :
    Monotone (lowerEnvelopeSeq g) := by
  intro m₁ m₂ hm x
  simp only [lowerEnvelopeSeq_apply]
  refine iSup_mono fun U ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ ?_
  refine iInf_mono fun n ↦ le_iInf fun h₂ ↦ iInf_le _ (hm.trans h₂)

/-- For every $m \in \mathbb{N}$ and $x \in X$, $u_m(x) \le g_m(x)$. -/
theorem lowerEnvelopeSeq_le {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (m : ℕ) (x : X) :
    lowerEnvelopeSeq g m x ≤ g m x := by
  rw [lowerEnvelopeSeq_apply]
  refine iSup_le fun U ↦ iSup_le fun _ ↦ iSup_le fun hxU ↦ ?_
  exact iInf_le_of_le m (iInf_le_of_le le_rfl (iInf_le_of_le x (iInf_le _ hxU)))

/-- The supremum $\sup_{m \in \mathbb{N}} u_m(x)$ equals the joint lower limit
$\liminf_{n \to \infty, y \to x} g_n(y)$ along `atTop ×ˢ 𝓝 x`. -/
theorem iSup_lowerEnvelopeSeq_eq_liminf_prod {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (x : X) :
    (⨆ m, lowerEnvelopeSeq g m x) =
      liminf (fun p : ℕ × X ↦ g p.1 p.2) (atTop ×ˢ 𝓝 x) := by
  have hbasis := (Filter.atTop_basis (α := ℕ)).prod (nhds_basis_opens x)
  rw [hbasis.liminf_eq_iSup_iInf, iSup_prod]
  refine iSup_congr fun m ↦ ?_
  rw [lowerEnvelopeSeq_apply]
  apply le_antisymm
  · refine iSup_le fun U ↦ iSup_le fun hU_open ↦ iSup_le fun hxU ↦ ?_
    refine le_iSup_of_le U (le_iSup_of_le ⟨trivial, hxU, hU_open⟩ ?_)
    refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    exact iInf_le_of_le p.1 (iInf_le_of_le hp.1 (iInf_le_of_le p.2 (iInf_le _ hp.2)))
  · refine iSup_le fun U ↦ iSup_le fun hU ↦ ?_
    refine le_iSup_of_le U (le_iSup_of_le hU.2.2 (le_iSup_of_le hU.2.1 ?_))
    refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    exact iInf_le_of_le (n, y) (iInf_le _ ⟨hn, hy⟩)

/-- The joint lower limit $\liminf_{n \to \infty, y \to x} g_n(y)$ along `atTop ×ˢ 𝓝 x` is at
most the pointwise lower limit $\liminf_{n \to \infty} g_n(x)$. -/
theorem liminf_prod_nhds_le_liminf_atTop {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (x : X) :
    liminf (fun p : ℕ × X ↦ g p.1 p.2) (atTop ×ˢ 𝓝 x) ≤
      liminf (fun n ↦ g n x) atTop := by
  rw [← iSup_lowerEnvelopeSeq_eq_liminf_prod,
    (Filter.atTop_basis (α := ℕ)).liminf_eq_iSup_iInf]
  refine iSup_mono fun m ↦ ?_
  rw [lowerEnvelopeSeq_apply]
  refine iSup_le fun U ↦ iSup_le fun _ ↦ iSup_le fun hxU ↦ ?_
  refine le_iSup_of_le trivial ?_
  refine iInf_mono fun n ↦ iInf_mono fun _ ↦ ?_
  exact iInf_le_of_le x (iInf_le _ hxU)

/-- Calculation in the proof of Lemma 3.1 (`\label{lemma:semicont}`, lines 220–225):
$\sup_{m \in \mathbb{N}} u_m(x) = g(x) =
\min\{\liminf_{n \to \infty} g_n(x), \liminf_{n \to \infty, y \to x} g_n(y)\}$. -/
theorem iSup_lowerEnvelopeSeq_eq_liminfEnvelope {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (x : X) :
    (⨆ m, lowerEnvelopeSeq g m x) = liminfEnvelope g x := by
  rw [liminfEnvelope_apply, iSup_lowerEnvelopeSeq_eq_liminf_prod,
    min_eq_right (liminf_prod_nhds_le_liminf_atTop g x)]

/-- Equivalence with the punctured neighborhood formulation in lines 222–224 of the paper:
splitting $y \in U$ into $y = x$ and $y \in U \setminus \{x\}$ shows that
$\min\{\liminf_{n \to \infty} g_n(x), \liminf_{n \to \infty, y \to x, y \ne x} g_n(y)\} =
\mathrm{liminfEnvelope}\; g\; x$. -/
theorem liminfEnvelope_eq_min_nhdsWithin_compl_singleton {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ≥0∞) (x : X) :
    liminfEnvelope g x =
      min (liminf (fun n ↦ g n x) atTop)
        (liminf (fun p : ℕ × X ↦ g p.1 p.2) (atTop ×ˢ 𝓝[≠] x)) := by
  rw [← iSup_lowerEnvelopeSeq_eq_liminfEnvelope, iSup_lowerEnvelopeSeq_eq_liminf_prod]
  have hbasis_nhds := (Filter.atTop_basis (α := ℕ)).prod (nhds_basis_opens x)
  have hbasis_atTop := Filter.atTop_basis (α := ℕ)
  have hbasis_punct : (atTop ×ˢ 𝓝[≠] x).HasBasis
      (fun i : ℕ × Set X ↦ True ∧ x ∈ i.2 ∧ IsOpen i.2)
      (fun i : ℕ × Set X ↦ Set.Ici i.1 ×ˢ (i.2 ∩ {x}ᶜ)) :=
    (Filter.atTop_basis (α := ℕ)).prod ((nhds_basis_opens x).inf_principal ({x}ᶜ))
  apply le_antisymm
  · refine le_min (liminf_prod_nhds_le_liminf_atTop g x) ?_
    rw [hbasis_nhds.liminf_eq_iSup_iInf, hbasis_punct.liminf_eq_iSup_iInf]
    refine iSup_mono fun p ↦ iSup_mono fun _ ↦ ?_
    refine le_iInf fun q ↦ le_iInf fun hq ↦ ?_
    exact iInf_le_of_le q (iInf_le _ ⟨hq.1, hq.2.1⟩)
  · rw [hbasis_nhds.liminf_eq_iSup_iInf, hbasis_atTop.liminf_eq_iSup_iInf,
      hbasis_punct.liminf_eq_iSup_iInf]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hc1 : c < ⨆ i, ⨆ (_ : True), ⨅ a ∈ Set.Ici i, g a x :=
      lt_of_lt_of_le hc (min_le_left _ _)
    have hc2 : c < ⨆ i : ℕ × Set X, ⨆ (_ : True ∧ x ∈ i.2 ∧ IsOpen i.2),
        ⨅ a ∈ Set.Ici i.1 ×ˢ (i.2 ∩ {x}ᶜ), g a.1 a.2 :=
      lt_of_lt_of_le hc (min_le_right _ _)
    rw [lt_iSup_iff] at hc1 hc2
    rcases hc1 with ⟨m₁, hc1⟩
    rw [lt_iSup_iff] at hc1
    rcases hc1 with ⟨_, hc1⟩
    rcases hc2 with ⟨⟨m₂, U⟩, hc2⟩
    rw [lt_iSup_iff] at hc2
    rcases hc2 with ⟨⟨_, hxU, hU_open⟩, hc2⟩
    refine le_iSup_of_le (max m₁ m₂, U)
      (le_iSup_of_le ⟨trivial, hxU, hU_open⟩ ?_)
    refine le_iInf fun q ↦ le_iInf fun hq ↦ ?_
    by_cases hqx : q.2 = x
    · refine hc1.le.trans ?_
      refine iInf_le_of_le q.1 (iInf_le_of_le ((le_max_left m₁ m₂).trans hq.1) ?_)
      rw [hqx]
    · refine hc2.le.trans ?_
      exact iInf_le_of_le q (iInf_le _ ⟨(le_max_right m₁ m₂).trans hq.1, hq.2, hqx⟩)

/-- **Lemma 3.1**:
Let $X$ be a separable metric space, $\{g_n\}_{n \in \mathbb{N}}$ be a sequence of Borel functions
$g_n : X \to [0, +\infty]$, and $\{\theta_n\}_{n \in \mathbb{N}} \subseteq \mathscr{P}(X)$,
$\theta_\infty \in \mathscr{P}(X)$ be such that $\theta_n \rightharpoonup \theta_\infty$ as
$n \to +\infty$. Then
$$\int_X \mathrm{liminfEnvelope}\; g\; x \, \mathrm{d}\theta_\infty(x) \le
  \liminf_{n \to +\infty} \int_X g_n(x) \, \mathrm{d}\theta_n(x).$$ -/
theorem lemma_semicont {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (g : ℕ → X → ℝ≥0∞) (hg : ∀ n, Measurable (g n))
    (θ : ℕ → ProbabilityMeasure X) (θ_lim : ProbabilityMeasure X)
    (hθ : Tendsto θ atTop (𝓝 θ_lim)) :
    (∫⁻ x, liminfEnvelope g x ∂(θ_lim : Measure X)) ≤
      liminf (fun n ↦ ∫⁻ x, g n x ∂(θ n : Measure X)) atTop := by
  have h_sup :
      (∫⁻ x, liminfEnvelope g x ∂(θ_lim : Measure X)) =
        ⨆ m, ∫⁻ x, lowerEnvelopeSeq g m x ∂(θ_lim : Measure X) := by
    simp_rw [← iSup_lowerEnvelopeSeq_eq_liminfEnvelope]
    exact lintegral_iSup (measurable_lowerEnvelopeSeq g) (monotone_lowerEnvelopeSeq g)
  rw [h_sup]
  refine iSup_le fun m ↦ ?_
  have h_port :
      (∫⁻ x, lowerEnvelopeSeq g m x ∂(θ_lim : Measure X)) ≤
        liminf (fun n ↦ ∫⁻ x, lowerEnvelopeSeq g m x ∂(θ n : Measure X)) atTop :=
    TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure
      (lowerSemicontinuous_lowerEnvelopeSeq g m) hθ
  refine h_port.trans ?_
  have h_diag :
      liminf (fun n ↦ ∫⁻ x, lowerEnvelopeSeq g m x ∂(θ n : Measure X)) atTop ≤
        liminf (fun n ↦ ∫⁻ x, lowerEnvelopeSeq g n x ∂(θ n : Measure X)) atTop := by
    refine Filter.liminf_le_liminf ?_
    filter_upwards [Filter.eventually_ge_atTop m] with n hmn
    exact lintegral_mono fun x ↦ monotone_lowerEnvelopeSeq g hmn x
  have h_le_g :
      liminf (fun n ↦ ∫⁻ x, lowerEnvelopeSeq g n x ∂(θ n : Measure X)) atTop ≤
        liminf (fun n ↦ ∫⁻ x, g n x ∂(θ n : Measure X)) atTop := by
    refine Filter.liminf_le_liminf ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    simpa only [Measure.restrict_univ] using
      setLIntegral_mono (s := Set.univ) (hg n) (fun x _ ↦ lowerEnvelopeSeq_le g n x)
  exact h_diag.trans h_le_g

/-! ## Corollary 3.2: Parameter-Dependent Semicontinuity of Integrals -/

/-- Pointwise lower bound in the proof of Corollary 3.2 (`\label{cor:lscabs}`, line 245):
if $h : X \times \Lambda \to [0, +\infty]$ is sequentially lower semicontinuous and
$\lambda_n \to \lambda_\infty$ in $\Lambda$, then for every $x \in X$,
$$h(x, \lambda_\infty) \le
  \min\left\{\liminf_{n \to +\infty} h(x, \lambda_n),
    \liminf_{\substack{n \to +\infty \\ y \to x}} h(y, \lambda_n)\right\}.$$ -/
theorem le_liminfEnvelope_of_isSeqLowerSemicontinuous
    {X Λ : Type*} [PseudoMetricSpace X] [TopologicalSpace Λ]
    {h : X × Λ → ℝ≥0∞} (hh : IsSeqLowerSemicontinuous h)
    {lam : ℕ → Λ} {lam_lim : Λ} (hlam : Tendsto lam atTop (𝓝 lam_lim)) (x : X) :
    h (x, lam_lim) ≤ liminfEnvelope (fun n y ↦ h (y, lam n)) x := by
  rw [← iSup_lowerEnvelopeSeq_eq_liminfEnvelope, iSup_lowerEnvelopeSeq_eq_liminf_prod]
  by_contra! h_lt
  obtain ⟨c, hL_lt_c, hc_lt⟩ := exists_between h_lt
  have h_ex : ∀ k : ℕ, ∃ p : ℕ × X,
      k ≤ p.1 ∧ p.2 ∈ Metric.ball x (1 / ((k : ℝ) + 1)) ∧ h (p.2, lam p.1) < c := by
    intro k
    have hball_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hmem : Set.Ici k ×ˢ Metric.ball x (1 / ((k : ℝ) + 1)) ∈ atTop ×ˢ 𝓝 x :=
      Filter.prod_mem_prod (Filter.mem_atTop k) (Metric.ball_mem_nhds x hball_pos)
    have h_inf_le :
        (⨅ p ∈ Set.Ici k ×ˢ Metric.ball x (1 / ((k : ℝ) + 1)), h (p.2, lam p.1)) ≤
          liminf (fun p : ℕ × X ↦ h (p.2, lam p.1)) (atTop ×ˢ 𝓝 x) := by
      rw [Filter.liminf_eq_iSup_iInf]
      exact le_iSup₂_of_le (Set.Ici k ×ˢ Metric.ball x (1 / ((k : ℝ) + 1))) hmem le_rfl
    have h_inf_lt :
        (⨅ p ∈ Set.Ici k ×ˢ Metric.ball x (1 / ((k : ℝ) + 1)), h (p.2, lam p.1)) < c :=
      h_inf_le.trans_lt hL_lt_c
    rw [iInf_lt_iff] at h_inf_lt
    rcases h_inf_lt with ⟨p, hp⟩
    rw [iInf_lt_iff] at hp
    rcases hp with ⟨hp_mem, hp_lt⟩
    exact ⟨p, hp_mem.1, hp_mem.2, hp_lt⟩
  choose p hp_ge hp_ball hp_lt using h_ex
  have hn_tendsto : Tendsto (fun k ↦ (p k).1) atTop atTop :=
    tendsto_atTop_mono hp_ge tendsto_id
  have hy_tendsto : Tendsto (fun k ↦ (p k).2) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hp_ball k).trans_le ?_⟩
    have h_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    exact h_le.trans hN.le
  have hpair_tendsto :
      Tendsto (fun k ↦ ((p k).2, lam (p k).1)) atTop (𝓝 (x, lam_lim)) :=
    hy_tendsto.prodMk_nhds (hlam.comp hn_tendsto)
  have h_lsc := isSeqLowerSemicontinuous_iff.mp hh hpair_tendsto
  have h_liminf_le :
      liminf (fun k ↦ h ((p k).2, lam (p k).1)) atTop ≤ c := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun a ha ↦ ?_
    rcases ha.exists with ⟨k, hk⟩
    exact hk.trans (hp_lt k).le
  exact (h_lsc.trans h_liminf_le).not_gt hc_lt

/-- **Corollary 3.2** (`\label{cor:lscabs}`, $[0, +\infty]$-valued form):
Let $X$ be a metric space, $\Lambda$ be a topological space, and
$h : X \times \Lambda \to [0, +\infty]$ be sequentially lower semicontinuous. If
$(\theta_n, \lambda_n) \to (\theta_\infty, \lambda_\infty)$ in $\mathscr{P}(X) \times \Lambda$,
then
$$\int_X h(x, \lambda_\infty) \, \mathrm{d}\theta_\infty(x) \le
  \liminf_{n \to +\infty} \int_X h(x, \lambda_n) \, \mathrm{d}\theta_n(x).$$ -/
theorem cor_lscabs {X Λ : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Λ]
    (h : X × Λ → ℝ≥0∞) (hh_lsc : IsSeqLowerSemicontinuous h)
    (θ : ℕ → ProbabilityMeasure X) (θ_lim : ProbabilityMeasure X)
    (lam : ℕ → Λ) (lam_lim : Λ)
    (h_conv : Tendsto (fun n ↦ (θ n, lam n)) atTop (𝓝 (θ_lim, lam_lim))) :
    (∫⁻ x, h (x, lam_lim) ∂(θ_lim : Measure X)) ≤
      liminf (fun n ↦ ∫⁻ x, h (x, lam n) ∂(θ n : Measure X)) atTop := by
  rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at h_conv
  have h_meas : ∀ n : ℕ, Measurable fun x : X ↦ h (x, lam n) := fun n ↦ by
    have h_sec : IsSeqLowerSemicontinuous (fun x : X ↦ h (x, lam n)) := by
      rw [isSeqLowerSemicontinuous_iff]
      intro x x_seq hx
      exact isSeqLowerSemicontinuous_iff.mp hh_lsc (hx.prodMk_nhds tendsto_const_nhds)
    exact h_sec.lowerSemicontinuous.measurable
  have h_le :
      (∫⁻ x, h (x, lam_lim) ∂(θ_lim : Measure X)) ≤
        ∫⁻ x, liminfEnvelope (fun n y ↦ h (y, lam n)) x ∂(θ_lim : Measure X) :=
    lintegral_mono (le_liminfEnvelope_of_isSeqLowerSemicontinuous hh_lsc h_conv.2)
  exact h_le.trans
    (lemma_semicont (fun n x ↦ h (x, lam n)) h_meas θ θ_lim h_conv.1)

/-- **Corollary 3.2** (`\label{cor:lscabs}`, $[0, +\infty[$-valued form matching the literal
codomain $h : X \times \Lambda \to [0, +\infty[$ in the statement):
for $h : X \times \Lambda \to \mathbb{R}_{\ge 0}$ sequentially l.s.c.,
$(\theta_n, \lambda_n) \to (\theta_\infty, \lambda_\infty)$ implies
$$\int_X h(x, \lambda_\infty) \, \mathrm{d}\theta_\infty(x) \le
  \liminf_{n \to +\infty} \int_X h(x, \lambda_n) \, \mathrm{d}\theta_n(x).$$ -/
theorem cor_lscabs_nnreal {X Λ : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Λ]
    (h : X × Λ → ℝ≥0)
    (hh_lsc : IsSeqLowerSemicontinuous (fun p : X × Λ ↦ (h p : ℝ≥0∞)))
    (θ : ℕ → ProbabilityMeasure X) (θ_lim : ProbabilityMeasure X)
    (lam : ℕ → Λ) (lam_lim : Λ)
    (h_conv : Tendsto (fun n ↦ (θ n, lam n)) atTop (𝓝 (θ_lim, lam_lim))) :
    (∫⁻ x, (h (x, lam_lim) : ℝ≥0∞) ∂(θ_lim : Measure X)) ≤
      liminf (fun n ↦ ∫⁻ x, (h (x, lam n) : ℝ≥0∞) ∂(θ n : Measure X)) atTop :=
  cor_lscabs (fun p ↦ (h p : ℝ≥0∞)) hh_lsc θ θ_lim lam lam_lim h_conv

/-! ## Proposition 3.3: Semicontinuity of Composite Multiplicity Integrands -/

/-- Upper semicontinuity of a set-valued map $C : X \rightrightarrows Y$: for every $x \in X$ and
every open neighborhood $V \supseteq C(x)$, there exists an open neighborhood $U$ of $x$ such that
$C(z) \subseteq V$ for all $z \in U$. -/
def IsUpperSemicontinuousSetValued {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (C : X → Set Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → C x ⊆ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, C z ⊆ V

theorem isUpperSemicontinuousSetValued_def {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (C : X → Set Y) :
    IsUpperSemicontinuousSetValued C ↔
      ∀ x : X, ∀ V : Set Y, IsOpen V → C x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, C z ⊆ V :=
  Iff.rfl

@[simp]
theorem isUpperSemicontinuousSetValued_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {C : X → Set Y} :
    IsUpperSemicontinuousSetValued C ↔
      ∀ x : X, ∀ V : Set Y, IsOpen V → C x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, C z ⊆ V :=
  Iff.rfl

/-- The composite map $h_{r, C} : X \times \mathscr{P}(W) \to [0, +\infty]$ of Proposition 3.3,
defined by
$$h_{r, C}(x, \theta) := f(x, \theta, (r_\sharp \theta)(C(x))).$$ -/
noncomputable def compositeInnerMap {X Y W : Type*}
    [MeasurableSpace Y] [MeasurableSpace W]
    (f : X × ProbabilityMeasure W × ℝ → ℝ≥0∞)
    (r : W → Y) (C : X → Set Y)
    (p : X × ProbabilityMeasure W) : ℝ≥0∞ :=
  f (p.1, p.2, (((p.2.map r : ProbabilityMeasure Y) : Measure Y) (C p.1)).toReal)

theorem compositeInnerMap_def {X Y W : Type*}
    [MeasurableSpace Y] [MeasurableSpace W]
    (f : X × ProbabilityMeasure W × ℝ → ℝ≥0∞)
    (r : W → Y) (C : X → Set Y) :
    compositeInnerMap f r C = fun p ↦
      f (p.1, p.2, (((p.2.map r : ProbabilityMeasure Y) : Measure Y) (C p.1)).toReal) := by
  rfl

@[simp]
theorem compositeInnerMap_apply {X Y W : Type*}
    [MeasurableSpace Y] [MeasurableSpace W]
    (f : X × ProbabilityMeasure W × ℝ → ℝ≥0∞)
    (r : W → Y) (C : X → Set Y)
    (p : X × ProbabilityMeasure W) :
    compositeInnerMap f r C p =
      f (p.1, p.2, (((p.2.map r : ProbabilityMeasure Y) : Measure Y) (C p.1)).toReal) := by
  rfl

/-- Open $\frac{1}{j+1}$-neighborhoods $V_j = \{y \in Y : \mathrm{dist}(y, C(x)) < \frac{1}{j+1}\}$
used in the proof of Proposition 3.3 (`\label{prop:lscinner}`, line 259). -/
private def infDistOpenNhds {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) (j : ℕ) : Set Y :=
  {y : Y | Metric.infDist y S < 1 / ((j : ℝ) + 1)}

private theorem isOpen_infDistOpenNhds {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) (j : ℕ) :
    IsOpen (infDistOpenNhds S j) :=
  isOpen_lt (Metric.continuous_infDist_pt S) continuous_const

private theorem subset_infDistOpenNhds {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) (j : ℕ) :
    S ⊆ infDistOpenNhds S j := by
  intro y hy
  change Metric.infDist y S < 1 / ((j : ℝ) + 1)
  rw [Metric.infDist_zero_of_mem hy]
  positivity

private theorem closure_infDistOpenNhds_subset {Y : Type*} [PseudoMetricSpace Y]
    (S : Set Y) (j : ℕ) :
    closure (infDistOpenNhds S j) ⊆ {y : Y | Metric.infDist y S ≤ 1 / ((j : ℝ) + 1)} := by
  refine closure_minimal (fun y (hy : Metric.infDist y S < _) ↦ hy.le) ?_
  exact isClosed_le (Metric.continuous_infDist_pt S) continuous_const

private theorem antitone_closure_infDistOpenNhds {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) :
    Antitone (fun j : ℕ ↦ closure (infDistOpenNhds S j)) := by
  intro i j hij
  refine closure_mono fun y (hy : Metric.infDist y S < _) ↦ hy.trans_le ?_
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hij_real : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith

private theorem iInter_closure_infDistOpenNhds {Y : Type*} [PseudoMetricSpace Y]
    {S : Set Y} (hS_closed : IsClosed S) (hS_nonempty : S.Nonempty) :
    (⋂ j : ℕ, closure (infDistOpenNhds S j)) = S := by
  apply Set.Subset.antisymm
  · intro y hy
    rw [Set.mem_iInter] at hy
    rw [hS_closed.mem_iff_infDist_zero hS_nonempty]
    refine le_antisymm ?_ Metric.infDist_nonneg
    by_contra! h_pos
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt h_pos
    have hyN := closure_infDistOpenNhds_subset S N (hy N)
    exact (hyN.trans_lt hN).false
  · intro y hy
    rw [Set.mem_iInter]
    exact fun j ↦ subset_closure (subset_infDistOpenNhds S j hy)

/-- Portmanteau upper semicontinuity inequality in the proof of Proposition 3.3
(`\label{prop:lscinner}`, lines 256–260):
if $C : X \rightrightarrows Y$ is u.s.c. with closed non-empty images, $r : W \to Y$ is continuous,
$z_n \to x$ in $X$, and $\theta_n \rightharpoonup \theta$ in $\mathscr{P}(W)$, then
$$\limsup_{n \to +\infty} (r_\sharp \theta_n)(C(z_n)) \le (r_\sharp \theta)(C(x)).$$ -/
theorem limsup_map_measure_le_of_isUpperSemicontinuousSetValued
    {X Y W : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    {r : W → Y} (hr : Continuous r)
    {C : X → Set Y} (hC_usc : IsUpperSemicontinuousSetValued C)
    (hC_closed : ∀ x, IsClosed (C x)) (hC_nonempty : ∀ x, (C x).Nonempty)
    {x : X} {z_seq : ℕ → X} (hz : Tendsto z_seq atTop (𝓝 x))
    {θ : ProbabilityMeasure W} {θ_seq : ℕ → ProbabilityMeasure W}
    (hθ : Tendsto θ_seq atTop (𝓝 θ)) :
    limsup (fun n ↦ (((θ_seq n).map r : ProbabilityMeasure Y) : Measure Y) (C (z_seq n)))
        atTop ≤
      (((θ.map r : ProbabilityMeasure Y) : Measure Y) (C x)) := by
  have hmap_tendsto :
      Tendsto (fun n ↦ (θ_seq n).map r) atTop (𝓝 (θ.map r)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous θ_seq θ hθ hr
  have h_le_open :
      ∀ V : Set Y, IsOpen V → C x ⊆ V →
        limsup (fun n ↦ (((θ_seq n).map r : ProbabilityMeasure Y) : Measure Y) (C (z_seq n)))
            atTop ≤
          (((θ.map r : ProbabilityMeasure Y) : Measure Y) (closure V)) := by
    intro V hV_open hCxV
    obtain ⟨U, hU_open, hxU, hCU⟩ := hC_usc x V hV_open hCxV
    have h_ev :
        ∀ᶠ n in atTop,
          (((θ_seq n).map r : ProbabilityMeasure Y) : Measure Y) (C (z_seq n)) ≤
            (((θ_seq n).map r : ProbabilityMeasure Y) : Measure Y) (closure V) := by
      filter_upwards [hz (hU_open.mem_nhds hxU)] with n hzn
      exact measure_mono ((hCU (z_seq n) hzn).trans subset_closure)
    have h_limsup_le :
        limsup (fun n ↦ (((θ_seq n).map r : ProbabilityMeasure Y) : Measure Y) (C (z_seq n)))
            atTop ≤
          limsup (fun n ↦ (((θ_seq n).map r : ProbabilityMeasure Y) : Measure Y) (closure V))
            atTop :=
      Filter.limsup_le_limsup h_ev
    exact h_limsup_le.trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hmap_tendsto isClosed_closure)
  let ν : Measure Y := ((θ.map r : ProbabilityMeasure Y) : Measure Y)
  have h_tendsto_inter :
      Tendsto
        (fun j : ℕ ↦ ν (closure (infDistOpenNhds (C x) j)))
        atTop
        (𝓝 (ν (C x))) := by
    have h_inter := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun j : ℕ ↦ closure (infDistOpenNhds (C x) j))
      (fun j ↦ isClosed_closure.measurableSet.nullMeasurableSet)
      (antitone_closure_infDistOpenNhds (C x))
      ⟨0, measure_ne_top ν _⟩
    rwa [iInter_closure_infDistOpenNhds (hC_closed x) (hC_nonempty x)] at h_inter
  refine ge_of_tendsto h_tendsto_inter (Filter.Eventually.of_forall fun j ↦ ?_)
  exact h_le_open (infDistOpenNhds (C x) j) (isOpen_infDistOpenNhds (C x) j)
    (subset_infDistOpenNhds (C x) j)

/-- **Proposition 3.3**:
Let $X, Y, W$ be separable metric spaces,
$f : X \times \mathscr{P}(W) \times \mathbb{R} \to [0, +\infty]$ be sequentially lower
semicontinuous on $X \times \mathscr{P}(W) \times [0, 1]$ with $s \mapsto f(x, \theta, s)$
non-increasing on $[0, 1]$ for every $(x, \theta) \in X \times \mathscr{P}(W)$, $r : W \to Y$ be
continuous, and $C : X \rightrightarrows Y$ be an upper semicontinuous set-valued map with closed
non-empty images. Then $h_{r, C}(x, \theta) = f(x, \theta, (r_\sharp \theta)(C(x)))$ is
sequentially lower semicontinuous on $X \times \mathscr{P}(W)$. -/
theorem prop_lscinner
    {X Y W : Type*} [MetricSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (f : X × ProbabilityMeasure W × ℝ → ℝ≥0∞)
    (hf_lsc : ∀ ⦃x : X⦄ ⦃θ : ProbabilityMeasure W⦄ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃x_seq : ℕ → X⦄ ⦃θ_seq : ℕ → ProbabilityMeasure W⦄ ⦃s_seq : ℕ → ℝ⦄,
        (∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1) →
        Tendsto x_seq atTop (𝓝 x) →
        Tendsto θ_seq atTop (𝓝 θ) →
        Tendsto s_seq atTop (𝓝 s) →
        f (x, θ, s) ≤ liminf (fun n ↦ f (x_seq n, θ_seq n, s_seq n)) atTop)
    (hf_anti : ∀ (x : X) (θ : ProbabilityMeasure W),
      AntitoneOn (fun s ↦ f (x, θ, s)) (Set.Icc (0 : ℝ) 1))
    {r : W → Y} (hr : Continuous r)
    {C : X → Set Y} (hC_usc : IsUpperSemicontinuousSetValued C)
    (hC_closed : ∀ x, IsClosed (C x)) (hC_nonempty : ∀ x, (C x).Nonempty) :
    IsSeqLowerSemicontinuous (compositeInnerMap f r C) := by
  rw [isSeqLowerSemicontinuous_iff]
  intro ⟨x, θ⟩ u hu
  rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at hu
  rcases hu with ⟨hz, hθ⟩
  let a : ℕ → ℝ≥0∞ := fun n ↦
    (((u n).2.map r : ProbabilityMeasure Y) : Measure Y) (C (u n).1)
  let b : ℕ → ℝ≥0∞ := fun n ↦ ⨆ (k : ℕ) (_ : n ≤ k), a k
  have ha_le_one : ∀ n, a n ≤ 1 := fun _ ↦ prob_le_one
  have hb_le_one : ∀ n, b n ≤ 1 := fun _ ↦ iSup₂_le fun k _ ↦ ha_le_one k
  have ha_le_b : ∀ n, a n ≤ b n := fun n ↦ le_iSup₂_of_le n le_rfl le_rfl
  have hb_anti : Antitone b := fun n m hnm ↦
    iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hnm.trans hk) le_rfl
  have h_limsup_eq : limsup a atTop = ⨅ n, b n :=
    Filter.limsup_eq_iInf_iSup_of_nat
  have hb_tendsto : Tendsto b atTop (𝓝 (limsup a atTop)) := by
    rw [h_limsup_eq]
    exact tendsto_atTop_iInf hb_anti
  have h_limsup_le_lim :
      limsup a atTop ≤ (((θ.map r : ProbabilityMeasure Y) : Measure Y) (C x)) :=
    limsup_map_measure_le_of_isUpperSemicontinuousSetValued
      hr hC_usc hC_closed hC_nonempty hz hθ
  have h_lim_le_one :
      (((θ.map r : ProbabilityMeasure Y) : Measure Y) (C x)) ≤ 1 :=
    prob_le_one
  have h_limsup_ne_top : limsup a atTop ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h_limsup_le_lim.trans h_lim_le_one)
  have hb_real_tendsto :
      Tendsto (fun n ↦ (b n).toReal) atTop (𝓝 (limsup a atTop).toReal) :=
    (ENNReal.tendsto_toReal h_limsup_ne_top).comp hb_tendsto
  have ha_real_mem : ∀ n, (a n).toReal ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha_le_one n)⟩
  have hb_real_mem : ∀ n, (b n).toReal ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hb_le_one n)⟩
  have h_limsup_real_mem : (limsup a atTop).toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using h_limsup_le_lim.trans h_lim_le_one)⟩
  have h_lim_real_mem :
      (((θ.map r : ProbabilityMeasure Y) : Measure Y) (C x)).toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h_lim_le_one)⟩
  have h_step1 :
      compositeInnerMap f r C (x, θ) ≤ f (x, θ, (limsup a atTop).toReal) := by
    rw [compositeInnerMap_apply]
    refine hf_anti x θ h_limsup_real_mem h_lim_real_mem ?_
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top h_lim_le_one)
      h_limsup_le_lim
  have h_step2 :
      f (x, θ, (limsup a atTop).toReal) ≤
        liminf (fun n ↦ f ((u n).1, (u n).2, (b n).toReal)) atTop :=
    hf_lsc h_limsup_real_mem hb_real_mem hz hθ hb_real_tendsto
  have h_step3 :
      liminf (fun n ↦ f ((u n).1, (u n).2, (b n).toReal)) atTop ≤
        liminf (fun n ↦ compositeInnerMap f r C (u n)) atTop := by
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [compositeInnerMap_apply]
    refine hf_anti (u n).1 (u n).2 (ha_real_mem n) (hb_real_mem n) ?_
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hb_le_one n)) (ha_le_b n)
  exact (h_step1.trans h_step2).trans h_step3

/-- Companion version of Proposition 3.3 taking a bundled continuous map
$r \in C(W, Y)$. -/
theorem prop_lscinner_continuousMap
    {X Y W : Type*} [MetricSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (f : X × ProbabilityMeasure W × ℝ → ℝ≥0∞)
    (hf_lsc : ∀ ⦃x : X⦄ ⦃θ : ProbabilityMeasure W⦄ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃x_seq : ℕ → X⦄ ⦃θ_seq : ℕ → ProbabilityMeasure W⦄ ⦃s_seq : ℕ → ℝ⦄,
        (∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1) →
        Tendsto x_seq atTop (𝓝 x) →
        Tendsto θ_seq atTop (𝓝 θ) →
        Tendsto s_seq atTop (𝓝 s) →
        f (x, θ, s) ≤ liminf (fun n ↦ f (x_seq n, θ_seq n, s_seq n)) atTop)
    (hf_anti : ∀ (x : X) (θ : ProbabilityMeasure W),
      AntitoneOn (fun s ↦ f (x, θ, s)) (Set.Icc (0 : ℝ) 1))
    (r : C(W, Y))
    {C : X → Set Y} (hC_usc : IsUpperSemicontinuousSetValued C)
    (hC_closed : ∀ x, IsClosed (C x)) (hC_nonempty : ∀ x, (C x).Nonempty) :
    IsSeqLowerSemicontinuous (compositeInnerMap f r C) :=
  prop_lscinner f hf_lsc hf_anti r.continuous hC_usc hC_closed hC_nonempty

/-- Exact `[0, 1]`-domain variant of **Proposition 3.3** taking
$f : X \times \mathscr{P}(W) \times [0, 1] \to [0, +\infty]$ directly. -/
theorem prop_lscinner_Icc
    {X Y W : Type*} [MetricSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (f : X × ProbabilityMeasure W × Set.Icc (0 : ℝ) 1 → ℝ≥0∞)
    (hf_lsc : IsSeqLowerSemicontinuous f)
    (hf_anti : ∀ (x : X) (θ : ProbabilityMeasure W), Antitone (fun s ↦ f (x, θ, s)))
    {r : W → Y} (hr : Continuous r)
    {C : X → Set Y} (hC_usc : IsUpperSemicontinuousSetValued C)
    (hC_closed : ∀ x, IsClosed (C x)) (hC_nonempty : ∀ x, (C x).Nonempty) :
    IsSeqLowerSemicontinuous
      (compositeInnerMap (fun p ↦ f (p.1, p.2.1, Set.projIcc 0 1 zero_le_one p.2.2)) r C) := by
  refine prop_lscinner (fun p ↦ f (p.1, p.2.1, Set.projIcc 0 1 zero_le_one p.2.2))
    (fun x θ s hs x_seq θ_seq s_seq hs_seq hx hθ hs_lim ↦ ?_)
    (fun x θ s₁ _ s₂ _ hle ↦ hf_anti x θ (Set.monotone_projIcc zero_le_one hle))
    hr hC_usc hC_closed hC_nonempty
  have hproj_seq : Tendsto (fun n ↦ Set.projIcc 0 1 zero_le_one (s_seq n)) atTop
      (𝓝 (Set.projIcc 0 1 zero_le_one s)) :=
    (continuous_projIcc : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one)).tendsto s |>.comp hs_lim
  exact isSeqLowerSemicontinuous_iff.mp hf_lsc
    (hx.prodMk_nhds (hθ.prodMk_nhds hproj_seq))

/-! ## Specializations to Singleton Set-Valued Maps and Multiplicity -/

/-- For any continuous map $g : X \to Y$, the singleton-valued map $x \mapsto \{g(x)\}$ is upper
semicontinuous. -/
theorem isUpperSemicontinuousSetValued_singleton {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) :
    IsUpperSemicontinuousSetValued (fun x : X ↦ ({g x} : Set Y)) := by
  intro x V hV_open hgxV
  refine ⟨g ⁻¹' V, hV_open.preimage hg, hgxV (Set.mem_singleton (g x)), ?_⟩
  intro z hz
  exact Set.singleton_subset_iff.mpr hz

/-- The identity singleton set-valued map $y \mapsto \{y\}$ is upper semicontinuous. -/
theorem isUpperSemicontinuousSetValued_singleton_id {Y : Type*} [TopologicalSpace Y] :
    IsUpperSemicontinuousSetValued (fun y : Y ↦ ({y} : Set Y)) :=
  isUpperSemicontinuousSetValued_singleton continuous_id

/-- The first-projection singleton set-valued map $(y, z) \mapsto \{y\}$ used in the proof of
Theorem 3.4 (`\label{thm:butlsc}`, line 294) is upper semicontinuous. -/
theorem isUpperSemicontinuousSetValued_singleton_fst {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] :
    IsUpperSemicontinuousSetValued (fun p : Y × Z ↦ ({p.1} : Set Y)) :=
  isUpperSemicontinuousSetValued_singleton continuous_fst

/-- Under $r = \mathsf{e}_t : \Gamma_I \to \mathbb{R}^d$ and $C(y) = \{y\}$, the composite inner
map $h_{\mathsf{e}_t, C}(y, \boldsymbol{\eta})$ evaluates the third argument at the multiplicity
$\mathrm{Mul}_{\boldsymbol{\eta}}(t, y)$. -/
theorem compositeInnerMap_evalMap_singleton (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (f : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (PathSpace a b d) × ℝ → ℝ≥0∞)
    (p : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (PathSpace a b d)) :
    compositeInnerMap f (evalMap a b d t) (fun y ↦ ({y} : Set (EuclideanSpace ℝ (Fin d)))) p =
      f (p.1, p.2, multiplicity a b t p.1 p.2) := by
  rw [compositeInnerMap_apply, multiplicity_def, multiplicityENNReal_def, evalPushforward_def]

/-- Under $r = \mathsf{e}_t : \Gamma_I \to \mathbb{R}^d$ and $C(y, z) = \{y\}$ (Theorem 3.4,
line 294), the composite inner map $h_{\mathsf{e}_t, C}((y, z), \boldsymbol{\eta})$ evaluates the
third argument at the multiplicity $\mathrm{Mul}_{\boldsymbol{\eta}}(t, y)$. -/
theorem compositeInnerMap_evalMap_singleton_fst (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (f : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      ProbabilityMeasure (PathSpace a b d) × ℝ → ℝ≥0∞)
    (p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      ProbabilityMeasure (PathSpace a b d)) :
    compositeInnerMap f (evalMap a b d t)
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ({q.1} : Set (EuclideanSpace ℝ (Fin d)))) p =
      f (p.1, p.2, multiplicity a b t p.1.1 p.2) := by
  rw [compositeInnerMap_apply, multiplicity_def, multiplicityENNReal_def, evalPushforward_def]

/-- Specialization of Proposition 3.3 to $r = \mathsf{e}_t$ and
$C(y) = \{y\}$: the map $(y, \boldsymbol{\eta}) \mapsto
f(y, \boldsymbol{\eta}, \mathrm{Mul}_{\boldsymbol{\eta}}(t, y))$ is sequentially lower
semicontinuous on $\mathbb{R}^d \times \mathscr{P}(\Gamma_I)$. -/
theorem isSeqLowerSemicontinuous_multiplicity_comp (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (f : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (PathSpace a b d) × ℝ → ℝ≥0∞)
    (hf_lsc : ∀ ⦃y : EuclideanSpace ℝ (Fin d)⦄
      ⦃η : ProbabilityMeasure (PathSpace a b d)⦄ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃y_seq : ℕ → EuclideanSpace ℝ (Fin d)⦄
        ⦃η_seq : ℕ → ProbabilityMeasure (PathSpace a b d)⦄ ⦃s_seq : ℕ → ℝ⦄,
        (∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1) →
        Tendsto y_seq atTop (𝓝 y) →
        Tendsto η_seq atTop (𝓝 η) →
        Tendsto s_seq atTop (𝓝 s) →
        f (y, η, s) ≤ liminf (fun n ↦ f (y_seq n, η_seq n, s_seq n)) atTop)
    (hf_anti : ∀ (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)),
      AntitoneOn (fun s ↦ f (y, η, s)) (Set.Icc (0 : ℝ) 1)) :
    IsSeqLowerSemicontinuous
      (fun p : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (PathSpace a b d) ↦
        f (p.1, p.2, multiplicity a b t p.1 p.2)) := by
  have h := prop_lscinner f hf_lsc hf_anti (continuous_evalMap a b d t)
    isUpperSemicontinuousSetValued_singleton_id
    (fun _ ↦ isClosed_singleton) (fun y ↦ Set.singleton_nonempty y)
  have h_eq :
      (fun p : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (PathSpace a b d) ↦
        f (p.1, p.2, multiplicity a b t p.1 p.2)) =
      compositeInnerMap f (evalMap a b d t)
        (fun y ↦ ({y} : Set (EuclideanSpace ℝ (Fin d)))) := by
    funext p
    exact (compositeInnerMap_evalMap_singleton a b t f p).symm
  rwa [h_eq]

/-- Specialization of Proposition 3.3 to $r = \mathsf{e}_t$ and
$C(y, z) = \{y\}$ as in the proof of Theorem 3.4 (`\label{thm:butlsc}`, lines 293–295):
the map $((y, z), \boldsymbol{\eta}) \mapsto
f((y, z), \boldsymbol{\eta}, \mathrm{Mul}_{\boldsymbol{\eta}}(t, y))$ is sequentially lower
semicontinuous on $(\mathbb{R}^d \times \mathbb{R}^d) \times \mathscr{P}(\Gamma_I)$. -/
theorem isSeqLowerSemicontinuous_multiplicity_comp_fst (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (f : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      ProbabilityMeasure (PathSpace a b d) × ℝ → ℝ≥0∞)
    (hf_lsc : ∀ ⦃yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
      ⦃η : ProbabilityMeasure (PathSpace a b d)⦄ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃yz_seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
        ⦃η_seq : ℕ → ProbabilityMeasure (PathSpace a b d)⦄ ⦃s_seq : ℕ → ℝ⦄,
        (∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1) →
        Tendsto yz_seq atTop (𝓝 yz) →
        Tendsto η_seq atTop (𝓝 η) →
        Tendsto s_seq atTop (𝓝 s) →
        f (yz, η, s) ≤ liminf (fun n ↦ f (yz_seq n, η_seq n, s_seq n)) atTop)
    (hf_anti : ∀ (yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (η : ProbabilityMeasure (PathSpace a b d)),
      AntitoneOn (fun s ↦ f (yz, η, s)) (Set.Icc (0 : ℝ) 1)) :
    IsSeqLowerSemicontinuous
      (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          ProbabilityMeasure (PathSpace a b d) ↦
        f (p.1, p.2, multiplicity a b t p.1.1 p.2)) := by
  have h := prop_lscinner f hf_lsc hf_anti (continuous_evalMap a b d t)
    isUpperSemicontinuousSetValued_singleton_fst
    (fun _ ↦ isClosed_singleton) (fun p ↦ Set.singleton_nonempty p.1)
  have h_eq :
      (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          ProbabilityMeasure (PathSpace a b d) ↦
        f (p.1, p.2, multiplicity a b t p.1.1 p.2)) =
      compositeInnerMap f (evalMap a b d t)
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ({q.1} : Set (EuclideanSpace ℝ (Fin d)))) := by
    funext p
    exact (compositeInnerMap_evalMap_singleton_fst a b t f p).symm
  rwa [h_eq]

end Papers.arxiv_2503_09168

end
