module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.Besicovitch
public import Papers.arxiv_2510_26572.Ergodicity
public import Papers.arxiv_2510_26572.RhoBarMetric

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Group.ErgodicExtreme

/-!
# Generating Continuity Basis and Joining Factor Theorem (Lemma 4.1 & Theorem 4.2)

Formalization of Lemma 4.1 (`\label{lem:Generating_partition}`) and Theorem 4.2
(`\label{joining_thm}`) of `arXiv:2510.26572` (Sejal Babel, Martha Łącka, and Marcel Mroczek,
*Generic Points in a Characteristic Class for Amenable Group Actions Are Closed in the Besicovitch
Pseudometric*).

## Main declarations

- **Lemma 4.1 (`\label{lem:Generating_partition}`)**: `exists_countableBasis_frontier_measure_zero`
  — existence of a countable topological basis of open balls whose boundaries have measure zero for
  a given countable family of finite Borel measures.
- **Theorem 4.2 (`\label{joining_thm}`)**: `exists_countableJoining_isModZeroFactor` and
  `exists_ergodicCountableJoining_isModZeroFactor` — if $(x_m)$ are generic for $(\mu_m)$ along
  a left Følner sequence $\mathcal{F}$ and $D_{B,\mathcal{F}}(x_m, x) \to 0$, then $x$ is generic
  for some $\mu \in \mathcal{M}_G(X)$ and there exists a countable joining
  $\nu \in J(\mu_1, \mu_2, \dots)$ (which can be chosen ergodic when every $\mu_m$ is ergodic) such
  that $(X, G, \mu)$ is a mod-zero measurable factor of $(X^{\mathbb{N}}, G, \nu)$.

## Source correspondence

- `amenable.tex` (`arXiv:2510.26572`, Section 4):
  - Lemma 4.1 (`\label{lem:Generating_partition}`):
    `exists_countableBasis_frontier_measure_zero`.
  - Theorem 4.2 (`\label{joining_thm}`): `exists_countableJoining_isModZeroFactor`,
    `exists_ergodicCountableJoining_isModZeroFactor`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

/-! ### 1. Countable topological basis of continuity sets (Lemma 4.1) -/

section GeneratingBasis

/-- **Lemma 4.1 (`\label{lem:Generating_partition}`)**: Given a second-countable metric space `X`
and a sequence of finite Borel measures `νs : ℕ → Measure X`, there exists a countable basis `β`
for the topology of `X` consisting of open balls such that `νs k (frontier B) = 0` for every
`B ∈ β` and every `k : ℕ`. -/
theorem exists_countableBasis_frontier_measure_zero
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (νs : ℕ → Measure X) (hfin : ∀ k : ℕ, IsFiniteMeasure (νs k)) :
    ∃ β : Set (Set X),
      TopologicalSpace.IsTopologicalBasis β ∧
      β.Countable ∧
      (∀ B ∈ β, IsOpen B) ∧
      (∀ B ∈ β, ∀ k : ℕ, νs k (frontier B) = 0) := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hradius : ∀ (x : X) (m : ℕ),
      ∃ r ∈ Set.Ioo (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1)),
        ∀ k : ℕ, νs k (Metric.sphere x r) = 0 := by
    intro x m
    let I : Set ℝ := Set.Ioo (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1))
    have hlt : (1 : ℝ) / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) := by
      gcongr
      linarith
    have hI_uncount : ¬ I.Countable := fun hc ↦
      not_le_of_gt Cardinal.aleph0_lt_continuum (Cardinal.mk_Ioo_real hlt ▸ hc.le_aleph0)
    have hbad_count : (⋃ k : ℕ, {r : ℝ | 0 < νs k (Metric.sphere x r)}).Countable := by
      refine Set.countable_iUnion fun k ↦ ?_
      have _ := hfin k
      have hdisj : Pairwise (Disjoint on fun r : ℝ ↦ Metric.sphere x r) := fun r₁ r₂ hne ↦
        Set.disjoint_left.mpr fun z hz1 hz2 ↦
          hne (by rw [← Metric.mem_sphere.mp hz1, ← Metric.mem_sphere.mp hz2])
      have hmeas : ∀ r : ℝ, MeasurableSet (Metric.sphere x r) :=
        fun r ↦ Metric.isClosed_sphere.measurableSet
      simpa [pos_iff_ne_zero] using
        Measure.countable_meas_pos_of_disjoint_iUnion (μ := νs k) hmeas hdisj
    have hdiff_ne : (I \ ⋃ k : ℕ, {r : ℝ | 0 < νs k (Metric.sphere x r)}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      exact hI_uncount (hbad_count.mono (Set.sdiff_eq_empty.mp hemp))
    obtain ⟨r, hrI, hr_good⟩ := hdiff_ne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt, nonpos_iff_eq_zero] at hr_good
    exact ⟨r, hrI, hr_good⟩
  choose rad hrad_mem hrad_zero using hradius
  let β : Set (Set X) :=
    Set.range fun p : s × ℕ ↦ Metric.ball (p.1 : X) (rad p.1 p.2)
  have _ : Countable s := hs_count.to_subtype
  refine ⟨β, ?_, Set.countable_range _, ?_, ?_⟩
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun U hU ↦ ?_) (fun y U hyU hU_open ↦ ?_)
    · rcases hU with ⟨⟨x, m⟩, rfl⟩
      exact Metric.isOpen_ball
    · obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU_open y hyU
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by
        rw [div_lt_div_iff₀ hm_pos zero_lt_two, one_mul]
        have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
        nlinarith
      have hr2_pos : 0 < 1 / ((m : ℝ) + 2) := by positivity
      obtain ⟨x, hx_ball, hx_s⟩ :=
        Metric.dense_iff.mp hs_dense y (1 / ((m : ℝ) + 2)) hr2_pos
      refine ⟨Metric.ball x (rad x m), ⟨⟨⟨x, hx_s⟩, m⟩, rfl⟩, ?_, ?_⟩
      · rw [Metric.mem_ball] at hx_ball ⊢
        exact (dist_comm y x ▸ hx_ball).trans (hrad_mem x m).1
      · intro z hz
        rw [Metric.mem_ball] at hz hx_ball
        refine hball_sub (Metric.mem_ball.mpr ?_)
        calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
          _ < rad x m + 1 / ((m : ℝ) + 2) := add_lt_add hz hx_ball
          _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) :=
              add_le_add (hrad_mem x m).2.le (by gcongr; linarith)
          _ < ε / 2 + ε / 2 := add_lt_add hm_lt hm_lt
          _ = ε := add_halves ε
  · rintro _ ⟨⟨x, m⟩, rfl⟩
    exact Metric.isOpen_ball
  · rintro _ ⟨⟨x, m⟩, rfl⟩ k
    exact measure_mono_null frontier_ball_subset_sphere (hrad_zero x m k)

end GeneratingBasis

/-! ### 2. Main Joining Factor Theorem (Theorem 4.2) -/

section MainJoiningTheorem

variable {G X : Type*} [Group G] [DecidableEq G]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

private lemma exists_generic_measure_of_tendsto_besicovitchDist
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → X} {μSeq : ℕ → InvariantProbMeasure G X} {x : X}
    (hxSeq : ∀ m : ℕ, xSeq m ∈ Gen G X F (μSeq m))
    (hdist : Tendsto (fun m ↦ besicovitchDist F (xSeq m) x) atTop (𝓝 0)) :
    ∃ μ : InvariantProbMeasure G X, x ∈ Gen G X F μ := by
  obtain ⟨μ₀P, hμ₀_omega⟩ := omegaHat_nonempty (G := G) F x
  have hμ₀_inv : SMulInvariantMeasure G X (μ₀P : Measure X) :=
    smulInvariantMeasure_of_mem_omegaHat hF hμ₀_omega
  let μ₀ : InvariantProbMeasure G X := ⟨μ₀P, hμ₀_inv⟩
  refine ⟨μ₀, ?_⟩
  rw [isGeneric_iff_omegaHat_eq_singleton]
  ext νP
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hν_omega ↦ ?_, fun h ↦ h ▸ hμ₀_omega⟩
  refine congrArg LevyProkhorov.toMeasure
    (eq_of_forall_dist_le (x := LevyProkhorov.ofMeasure νP)
      (y := LevyProkhorov.ofMeasure μ₀P) fun ε hε ↦ ?_)
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ_hd⟩ := hausdorffDist_omegaHat_lt (G := G) (X := X) (ε / 2) hε2
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdist δ hδ_pos
  have hdist_x : besicovitchDist F x (xSeq M) < δ := by
    rw [besicovitchDist_comm]
    simpa [Real.dist_eq, abs_of_nonneg (besicovitchDist_nonneg F (xSeq M) x)] using hM M le_rfl
  have hhd_lt : Metric.hausdorffDist
      (LevyProkhorov.ofMeasure '' omegaHat G X F x)
      (LevyProkhorov.ofMeasure '' omegaHat G X F (xSeq M)) < ε / 2 :=
    hδ_hd F hF.1 x (xSeq M) hdist_x
  have hsing_M : omegaHat G X F (xSeq M) = {(μSeq M : ProbabilityMeasure X)} :=
    (isGeneric_iff_omegaHat_eq_singleton F (μSeq M) (xSeq M)).mp (hxSeq M)
  rw [hsing_M, Set.image_singleton] at hhd_lt
  have hcomp_x : IsCompact (LevyProkhorov.ofMeasure '' omegaHat G X F x) :=
    (omegaHat_isCompact F x).image LevyProkhorov.continuous_ofMeasure_probabilityMeasure
  have hne_x : (LevyProkhorov.ofMeasure '' omegaHat G X F x).Nonempty :=
    (omegaHat_nonempty F x).image _
  have hne_sing :
      ({LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)} :
        Set (LevyProkhorov (ProbabilityMeasure X))).Nonempty :=
    Set.singleton_nonempty _
  have hfin : Metric.hausdorffEDist
      (LevyProkhorov.ofMeasure '' omegaHat G X F x)
      {LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_x hne_sing
      hcomp_x.isBounded isCompact_singleton.isBounded
  have hν_le : dist (LevyProkhorov.ofMeasure νP)
      (LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)) ≤
      Metric.hausdorffDist (LevyProkhorov.ofMeasure '' omegaHat G X F x)
        {LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)} := by
    have hinf := Metric.infDist_le_hausdorffDist_of_mem
      (Set.mem_image_of_mem LevyProkhorov.ofMeasure hν_omega) hfin
    simpa [Metric.infDist_singleton] using hinf
  have hμ₀_le : dist (LevyProkhorov.ofMeasure μ₀P)
      (LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)) ≤
      Metric.hausdorffDist (LevyProkhorov.ofMeasure '' omegaHat G X F x)
        {LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)} := by
    have hinf := Metric.infDist_le_hausdorffDist_of_mem
      (Set.mem_image_of_mem LevyProkhorov.ofMeasure hμ₀_omega) hfin
    simpa [Metric.infDist_singleton] using hinf
  calc dist (LevyProkhorov.ofMeasure νP) (LevyProkhorov.ofMeasure μ₀P)
      ≤ dist (LevyProkhorov.ofMeasure νP)
          (LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)) +
        dist (LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X))
          (LevyProkhorov.ofMeasure μ₀P) := dist_triangle _ _ _
    _ = dist (LevyProkhorov.ofMeasure νP)
          (LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)) +
        dist (LevyProkhorov.ofMeasure μ₀P)
          (LevyProkhorov.ofMeasure (μSeq M : ProbabilityMeasure X)) := by
        rw [dist_comm (LevyProkhorov.ofMeasure μ₀P)]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hν_le.trans hhd_lt.le) (hμ₀_le.trans hhd_lt.le)
    _ = ε := add_halves ε

omit [DecidableEq G] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  [ContinuousConstSMul G X] in
private lemma empiricalMeasure_prodSeq_map_fst
    {F : ℕ → Finset G} {n : ℕ} (hF : (F n).Nonempty) (x : X) (xSeq : ℕ → X) :
    (empiricalMeasure G (X × (ℕ → X)) F n (x, xSeq)).map
        (Prod.fst : X × (ℕ → X) → X) =
      empiricalMeasure G X F n x := by
  classical
  apply Subtype.ext
  change Measure.map (Prod.fst : X × (ℕ → X) → X)
      (empiricalMeasure G (X × (ℕ → X)) F n (x, xSeq) : Measure (X × (ℕ → X))) =
    (empiricalMeasure G X F n x : Measure X)
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    toMeasure_empiricalMeasure_of_nonempty hF (x, xSeq),
    toMeasure_empiricalMeasure_of_nonempty hF x,
    smul_apply, smul_apply]
  congr 1
  induction F n using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, add_apply, ih,
      Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs]
    rfl

omit [DecidableEq G] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  [ContinuousConstSMul G X] in
private lemma empiricalMeasure_prodSeq_map_coord
    {F : ℕ → Finset G} {n : ℕ} (hF : (F n).Nonempty) (x : X) (xSeq : ℕ → X) (m : ℕ) :
    (empiricalMeasure G (X × (ℕ → X)) F n (x, xSeq)).map
        (fun p : X × (ℕ → X) ↦ p.2 m) =
      empiricalMeasure G X F n (xSeq m) := by
  classical
  have hmeas_m : Measurable (fun p : X × (ℕ → X) ↦ p.2 m) :=
    (measurable_pi_apply m).comp measurable_snd
  apply Subtype.ext
  change Measure.map (fun p : X × (ℕ → X) ↦ p.2 m)
      (empiricalMeasure G (X × (ℕ → X)) F n (x, xSeq) : Measure (X × (ℕ → X))) =
    (empiricalMeasure G X F n (xSeq m) : Measure X)
  ext s hs
  rw [Measure.map_apply hmeas_m hs,
    toMeasure_empiricalMeasure_of_nonempty hF (x, xSeq),
    toMeasure_empiricalMeasure_of_nonempty hF (xSeq m),
    smul_apply, smul_apply]
  congr 1
  induction F n using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, add_apply, ih,
      Measure.dirac_apply' _ (hs.preimage hmeas_m), Measure.dirac_apply' _ hs]
    rfl

omit [ContinuousConstSMul G X] in
private lemma prodSeq_marginals_of_tendsto
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → X} {μSeq : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {x : X}
    (hx : x ∈ Gen G X F μ) (hxSeq : ∀ m : ℕ, xSeq m ∈ Gen G X F (μSeq m))
    {barNu : ProbabilityMeasure (X × (ℕ → X))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq))
      atTop (𝓝 barNu)) :
    (barNu : Measure (X × (ℕ → X))).map Prod.fst = (μ : Measure X) ∧
      ∀ m : ℕ, (barNu : Measure (X × (ℕ → X))).map (fun p : X × (ℕ → X) ↦ p.2 m) =
        (μSeq m : Measure X) := by
  refine ⟨?_, fun m ↦ ?_⟩
  · have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
    have h2 : Tendsto (fun k ↦
        (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq)).map Prod.fst)
        atTop (𝓝 μ) := by
      have heq : (fun k ↦ (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq)).map Prod.fst) =
          fun k ↦ empiricalMeasure G X F (φ k) x :=
        funext fun k ↦ empiricalMeasure_prodSeq_map_fst (hF.1 (φ k)) x xSeq
      rw [heq]
      exact hx.comp hφ.tendsto_atTop
    exact congrArg (Subtype.val : ProbabilityMeasure X → Measure X)
      (tendsto_nhds_unique (X := ProbabilityMeasure X) h1 h2)
  · have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      ((continuous_apply m).comp continuous_snd)
    have h2 : Tendsto (fun k ↦
        (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq)).map
          (fun p : X × (ℕ → X) ↦ p.2 m))
        atTop (𝓝 (μSeq m)) := by
      have heq : (fun k ↦ (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq)).map
            (fun p : X × (ℕ → X) ↦ p.2 m)) =
          fun k ↦ empiricalMeasure G X F (φ k) (xSeq m) :=
        funext fun k ↦ empiricalMeasure_prodSeq_map_coord (hF.1 (φ k)) x xSeq m
      rw [heq]
      exact (hxSeq m).comp hφ.tendsto_atTop
    exact congrArg (Subtype.val : ProbabilityMeasure X → Measure X)
      (tendsto_nhds_unique (X := ProbabilityMeasure X) h1 h2)

private def closedCollar (B : Set X) (δ : ℝ) : Set X :=
  (closure B ∩ Metric.cthickening δ Bᶜ) ∪ (closure Bᶜ ∩ Metric.cthickening δ B)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma isClosed_closedCollar (B : Set X) (δ : ℝ) : IsClosed (closedCollar B δ) :=
  (isClosed_closure.inter Metric.isClosed_cthickening).union
    (isClosed_closure.inter Metric.isClosed_cthickening)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma iInter_closedCollar_eq_frontier (B : Set X) :
    (⋂ m : ℕ, closedCollar B (1 / ((m : ℝ) + 1))) = frontier B := by
  let s : Set ℝ := Set.range fun m : ℕ ↦ 1 / ((m : ℝ) + 1)
  have hs_ioc : ∀ ε : ℝ, 0 < ε → (s ∩ Set.Ioc 0 ε).Nonempty := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlt : 1 / ((m : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ hm_pos]
      have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      nlinarith
    exact ⟨1 / ((m : ℝ) + 1), ⟨m, rfl⟩, Set.mem_Ioc.mpr ⟨by positivity, hlt⟩⟩
  have hcl_compl : (⋂ m : ℕ, Metric.cthickening (1 / ((m : ℝ) + 1)) Bᶜ) = closure Bᶜ := by
    have h := Metric.closure_eq_iInter_cthickening' Bᶜ s hs_ioc
    rw [h]
    ext z
    simp [s]
  have hcl_self : (⋂ m : ℕ, Metric.cthickening (1 / ((m : ℝ) + 1)) B) = closure B := by
    have h := Metric.closure_eq_iInter_cthickening' B s hs_ioc
    rw [h]
    ext z
    simp [s]
  rw [frontier_eq_closure_inter_closure]
  ext z
  simp only [closedCollar, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro hz
    by_cases h1 : ∀ m : ℕ, z ∈ closure B ∧ z ∈ Metric.cthickening (1 / ((m : ℝ) + 1)) Bᶜ
    · refine ⟨(h1 0).1, ?_⟩
      rw [← hcl_compl]
      exact Set.mem_iInter.mpr fun m ↦ (h1 m).2
    · push Not at h1
      obtain ⟨m₀, hm₀⟩ := h1
      have h2 : ∀ m : ℕ, z ∈ closure Bᶜ ∧ z ∈ Metric.cthickening (1 / ((m : ℝ) + 1)) B := by
        intro m
        rcases le_total m m₀ with hle | hle
        · rcases hz m₀ with hleft₀ | hright₀
          · exact False.elim (hm₀ hleft₀.1 hleft₀.2)
          · refine ⟨hright₀.1, Metric.cthickening_mono ?_ B hright₀.2⟩
            gcongr
        · rcases hz m with hleft | hright
          · exfalso
            refine hm₀ hleft.1 (Metric.cthickening_mono ?_ Bᶜ hleft.2)
            gcongr
          · exact hright
      refine ⟨?_, (h2 0).1⟩
      rw [← hcl_self]
      exact Set.mem_iInter.mpr fun m ↦ (h2 m).2
  · rintro ⟨hzB, hzBc⟩ m
    left
    refine ⟨hzB, ?_⟩
    rw [← Metric.cthickening_closure]
    exact Metric.self_subset_cthickening (closure Bᶜ) hzBc

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma mem_closedCollar_of_symmDiff_of_dist_lt {B : Set X} {δ : ℝ}
    {u v : X} (huv : (u ∈ B ∧ v ∉ B) ∨ (u ∉ B ∧ v ∈ B)) (hdist : dist u v < δ) :
    u ∈ closedCollar B δ := by
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · left
    refine ⟨subset_closure hu, Metric.mem_cthickening_iff.mpr ?_⟩
    exact (Metric.infEDist_le_edist_of_mem hv).trans
      (edist_dist u v ▸ ENNReal.ofReal_le_ofReal hdist.le)
  · right
    refine ⟨subset_closure hu, Metric.mem_cthickening_iff.mpr ?_⟩
    exact (Metric.infEDist_le_edist_of_mem hv).trans
      (edist_dist u v ▸ ENNReal.ofReal_le_ofReal hdist.le)

private def openSymmDiff (B : Set X) (N : ℕ) : Set (X × (ℕ → X)) :=
  ((B ×ˢ Set.univ) ∩ (Set.univ ×ˢ {y : ℕ → X | y N ∈ (closure B)ᶜ})) ∪
    (((closure B)ᶜ ×ˢ Set.univ) ∩ (Set.univ ×ˢ {y : ℕ → X | y N ∈ B}))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma isOpen_openSymmDiff {B : Set X} (hB : IsOpen B) (N : ℕ) :
    IsOpen (openSymmDiff B N) := by
  have h1 : IsOpen ((B ×ˢ (Set.univ : Set (ℕ → X))) ∩
      ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ (closure B)ᶜ})) :=
    (hB.prod isOpen_univ).inter
      (isOpen_univ.prod (isClosed_closure.isOpen_compl.preimage (continuous_apply N)))
  have h2 : IsOpen (((closure B)ᶜ ×ˢ (Set.univ : Set (ℕ → X))) ∩
      ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) :=
    (isClosed_closure.isOpen_compl.prod isOpen_univ).inter
      (isOpen_univ.prod (hB.preimage (continuous_apply N)))
  exact h1.union h2

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma openSymmDiff_subset_symmDiff (B : Set X) (N : ℕ) :
    openSymmDiff B N ⊆
      (B ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B}) := by
  rintro ⟨u, y⟩ (⟨⟨hu, _⟩, ⟨_, hy⟩⟩ | ⟨⟨hu, _⟩, ⟨_, hy⟩⟩)
  · left
    exact ⟨⟨hu, trivial⟩, fun h ↦ hy (subset_closure h.2)⟩
  · right
    exact ⟨⟨trivial, hy⟩, fun h ↦ hu (subset_closure h.1)⟩

private lemma measure_symmDiff_eq_openSymmDiff
    {lam : Measure (X × (ℕ → X))}
    {B : Set X} (hB : IsOpen B) (N : ℕ)
    (hfront₀ : (lam.map Prod.fst) (frontier B) = 0)
    (hfrontN : (lam.map (fun p : X × (ℕ → X) ↦ p.2 N)) (frontier B) = 0) :
    lam ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
      ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) =
      lam (openSymmDiff B N) := by
  have hmeasN : Measurable (fun p : X × (ℕ → X) ↦ p.2 N) :=
    (measurable_pi_apply N).comp measurable_snd
  have hsub : ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
      ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) \ openSymmDiff B N ⊆
      (Prod.fst ⁻¹' frontier B) ∪ ((fun p : X × (ℕ → X) ↦ p.2 N) ⁻¹' frontier B) := by
    rintro ⟨u, y⟩ ⟨hsd, hnot_open⟩
    simp only [openSymmDiff, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, and_true, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_and,
      not_not] at hnot_open
    rw [hB.frontier_eq]
    rcases hsd with ⟨⟨hu, _⟩, hy⟩ | ⟨⟨_, hy⟩, hu⟩
    · simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq] at hy
      right
      exact ⟨hnot_open.1 hu, hy⟩
    · simp only [Set.mem_prod, Set.mem_univ, and_true] at hu
      left
      exact ⟨by_contra fun hcl ↦ hnot_open.2 hcl hy, hu⟩
  have hnull_union :
      lam ((Prod.fst ⁻¹' frontier B) ∪ ((fun p : X × (ℕ → X) ↦ p.2 N) ⁻¹' frontier B)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc lam ((Prod.fst ⁻¹' frontier B) ∪ ((fun p : X × (ℕ → X) ↦ p.2 N) ⁻¹' frontier B))
        ≤ lam (Prod.fst ⁻¹' frontier B) +
            lam ((fun p : X × (ℕ → X) ↦ p.2 N) ⁻¹' frontier B) := measure_union_le _ _
      _ = (lam.map Prod.fst) (frontier B) +
            (lam.map (fun p : X × (ℕ → X) ↦ p.2 N)) (frontier B) := by
          rw [Measure.map_apply measurable_fst isClosed_frontier.measurableSet,
            Measure.map_apply hmeasN isClosed_frontier.measurableSet]
      _ = 0 := by rw [hfront₀, hfrontN, add_zero]
  have hdiff_null :
      lam (((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
        ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) \ openSymmDiff B N) = 0 :=
    measure_mono_null hsub hnull_union
  have hmeas_open : MeasurableSet (openSymmDiff B N) := (isOpen_openSymmDiff hB N).measurableSet
  have hdecomp :
      lam ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
        ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) =
      lam (((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
        ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) ∩ openSymmDiff B N) +
      lam (((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
        ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) \ openSymmDiff B N) :=
    (measure_inter_add_sdiff _ hmeas_open).symm
  rw [hdecomp, Set.inter_eq_right.mpr (openSymmDiff_subset_symmDiff B N), hdiff_null, add_zero]

omit [Group G] [DecidableEq G] [ContinuousConstSMul G X] in
private lemma sum_dirac_apply_eq_card_filter
    {α : Type*} [MeasurableSpace α] (s : Finset G) (f : G → α)
    {E : Set α} (hE : MeasurableSet E) [DecidablePred fun g ↦ f g ∈ E] :
    (∑ g ∈ s, Measure.dirac (f g)) E = ((s.filter fun g ↦ f g ∈ E).card : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    by_cases hmem : f a ∈ E
    · rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ hE,
        Set.indicator_of_mem hmem, Pi.one_apply, ih, Finset.filter_insert]
      simp only [hmem, ↓reduceIte,
        Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_filter a h)),
        Nat.cast_add, Nat.cast_one, add_comm]
    · rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ hE,
        Set.indicator_of_notMem hmem, zero_add, ih,
        Finset.filter_insert]
      simp [hmem]

omit [ContinuousConstSMul G X] in
private lemma exists_coord_symmDiff_lt
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → X} {μ : InvariantProbMeasure G X} {x : X}
    (hx : x ∈ Gen G X F μ)
    (hdist : Tendsto (fun m ↦ besicovitchDist F (xSeq m) x) atTop (𝓝 0))
    {barNu : ProbabilityMeasure (X × (ℕ → X))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq))
      atTop (𝓝 barNu))
    {B : Set X} (hB_open : IsOpen B) (hB_front : (μ : Measure X) (frontier B) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (barNu : Measure (X × (ℕ → X))) (openSymmDiff B N) < ENNReal.ofReal ε := by
  classical
  have hε4 : 0 < ε / 4 := by linarith
  have hε5 : 0 < ε / 5 := by linarith
  have hanti : Antitone (fun m : ℕ ↦ closedCollar B (1 / ((m : ℝ) + 1))) := by
    intro m₁ m₂ hle
    exact Set.union_subset_union
      (Set.inter_subset_inter_right _ (Metric.cthickening_mono (by gcongr) Bᶜ))
      (Set.inter_subset_inter_right _ (Metric.cthickening_mono (by gcongr) B))
  have htend_collar : Tendsto (fun m : ℕ ↦ (μ : Measure X) (closedCollar B (1 / ((m : ℝ) + 1))))
      atTop (𝓝 ((μ : Measure X) (frontier B))) := by
    rw [← iInter_closedCollar_eq_frontier]
    exact tendsto_measure_iInter_atTop
      (fun m ↦ (isClosed_closedCollar B _).measurableSet.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  rw [hB_front] at htend_collar
  obtain ⟨m₀, hm₀⟩ := ENNReal.tendsto_atTop_zero.mp htend_collar (ENNReal.ofReal (ε / 5))
    (ENNReal.ofReal_pos.mpr hε5)
  let δ : ℝ := min (1 / ((m₀ : ℝ) + 1)) (ε / 5)
  have hδ_pos : 0 < δ := lt_min (by positivity) hε5
  have hcollar_lt : (μ : Measure X) (closedCollar B δ) < ENNReal.ofReal (ε / 4) := by
    have hsub : closedCollar B δ ⊆ closedCollar B (1 / ((m₀ : ℝ) + 1)) :=
      Set.union_subset_union
        (Set.inter_subset_inter_right _ (Metric.cthickening_mono (min_le_left _ _) Bᶜ))
        (Set.inter_subset_inter_right _ (Metric.cthickening_mono (min_le_left _ _) B))
    exact ((measure_mono hsub).trans (hm₀ m₀ le_rfl)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε4).mpr (by linarith))
  obtain ⟨M_idx, hM_idx⟩ := Metric.tendsto_atTop.mp hdist ((δ / 2) ^ 2) (by positivity)
  have hdist_M : besicovitchSeqDist F (fun g ↦ g • x) (fun g ↦ g • xSeq M_idx) < (δ / 2) ^ 2 := by
    rw [← besicovitchDist_def, besicovitchDist_comm]
    simpa [Real.dist_eq, abs_of_nonneg (besicovitchDist_nonneg F (xSeq M_idx) x)]
      using hM_idx M_idx le_rfl
  have hdens_le : besicovitchDensityDist F (fun g ↦ g • x) (fun g ↦ g • xSeq M_idx) ≤ δ / 2 :=
    besicovitchDensityDist_le_of_besicovitchSeqDist_lt hF.1 (half_pos hδ_pos) hdist_M
  have hdens_lt : upperAsympDensityF F {g : G | δ ≤ dist (g • x) (g • xSeq M_idx)} < ε / 4 := by
    have hlt_δ : besicovitchDensityDist F (fun g ↦ g • x) (fun g ↦ g • xSeq M_idx) < δ :=
      hdens_le.trans_lt (half_lt_self hδ_pos)
    have hne_dens :
        ({r : ℝ | 0 < r ∧
          upperAsympDensityF F {g : G | r ≤ dist (g • x) (g • xSeq M_idx)} < r}).Nonempty :=
      ⟨δ + 1, by positivity, (upperAsympDensityF_le_one F _).trans_lt (by linarith)⟩
    obtain ⟨r, ⟨_, hr_dens⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne_dens hlt_δ
    have hsub_δ : {g : G | δ ≤ dist (g • x) (g • xSeq M_idx)} ⊆
        {g : G | r ≤ dist (g • x) (g • xSeq M_idx)} :=
      fun g hg ↦ hr_lt.le.trans hg
    have hδ_lt_eps : δ < ε / 4 := (min_le_right _ _).trans_lt (by linarith)
    exact (upperAsympDensityF_mono F hsub_δ).trans_lt ((hr_dens.trans hr_lt).trans hδ_lt_eps)
  let K : Set X := closedCollar B δ
  have hK_closed : IsClosed K := isClosed_closedCollar B δ
  have hlim_sub : Tendsto (fun k ↦ empiricalMeasure G X F (φ k) x) atTop (𝓝 ↑μ) :=
    hx.comp hφ.tendsto_atTop
  have hport_K : Filter.limsup (fun k ↦ (empiricalMeasure G X F (φ k) x : Measure X) K) atTop ≤
      (μ : Measure X) K :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim_sub hK_closed
  have hdens_ev : ∀ᶠ k in atTop,
      (((F (φ k)).filter fun f ↦ δ ≤ dist (f • x) (f • xSeq M_idx)).card : ℝ) /
        ((F (φ k)).card : ℝ) < ε / 4 := by
    have hev1 : ∀ᶠ n in atTop,
        (((F n).filter fun f ↦ δ ≤ dist (f • x) (f • xSeq M_idx)).card : ℝ) /
          ((F n).card : ℝ) < ε / 4 := by
      have hdens_lt' : Filter.limsup
          (fun n ↦ (((F n).filter fun f ↦ δ ≤ dist (f • x) (f • xSeq M_idx)).card : ℝ) /
            ((F n).card : ℝ)) atTop < ε / 4 := by
        have hfun : (fun n ↦ (((F n).filter fun f ↦ δ ≤ dist (f • x) (f • xSeq M_idx)).card : ℝ) /
              ((F n).card : ℝ)) =
            (fun n ↦ (({g : G | δ ≤ dist (g • x) (g • xSeq M_idx)} ∩ ↑(F n)).ncard : ℝ) /
              ((F n).card : ℝ)) := by
          ext n
          have hcard : ((F n).filter fun f ↦ δ ≤ dist (f • x) (f • xSeq M_idx)).card =
              ({g : G | δ ≤ dist (g • x) (g • xSeq M_idx)} ∩ ↑(F n)).ncard := by
            rw [← Set.ncard_coe_finset, Finset.coe_filter]
            congr 1; ext g; simp [and_comm]
          rw [hcard]
        rw [hfun]
        exact hdens_lt
      have hbdd : IsBoundedUnder (fun x1 x2 ↦ x2 ≥ x1) atTop
          (fun n : ℕ ↦ (((F n).filter fun f ↦ δ ≤ dist (f • x) (f • xSeq M_idx)).card : ℝ) /
            ((F n).card : ℝ)) :=
        ⟨(1 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦
          ge_iff_le.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _))
            (Nat.cast_nonneg _)))⟩
      exact eventually_lt_of_limsup_lt hdens_lt' hbdd
    exact hφ.tendsto_atTop.eventually hev1
  have hK_ev : ∀ᶠ k in atTop,
      (empiricalMeasure G X F (φ k) x : Measure X) K < ENNReal.ofReal (ε / 4) :=
    eventually_lt_of_limsup_lt (hport_K.trans_lt hcollar_lt)
  have hport_open : (barNu : Measure (X × (ℕ → X))) (openSymmDiff B M_idx) ≤
      Filter.liminf (fun k ↦
        (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq) : Measure (X × (ℕ → X)))
          (openSymmDiff B M_idx)) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (isOpen_openSymmDiff hB_open M_idx)
  have hstep_le : ∀ k : ℕ,
      (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq) : Measure (X × (ℕ → X)))
        (openSymmDiff B M_idx) ≤
      ENNReal.ofReal ((((F (φ k)).filter fun f ↦ δ ≤ dist (f • x) (f • xSeq M_idx)).card : ℝ) /
        ((F (φ k)).card : ℝ)) +
      (empiricalMeasure G X F (φ k) x : Measure X) K := by
    intro k
    let m := φ k
    have hm_ne : (F m).Nonempty := hF.1 m
    let S_bad : Finset G := (F m).filter fun f ↦
      (f • x, f • xSeq) ∈ openSymmDiff B M_idx
    let S_far : Finset G := (F m).filter fun f ↦
      δ ≤ dist (f • x) (f • xSeq M_idx)
    let S_col : Finset G := (F m).filter fun f ↦ f • x ∈ K
    have hcard_le : S_bad.card ≤ S_far.card + S_col.card := by
      refine (Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_union_le S_far S_col)
      simp only [S_bad, S_far, S_col, Finset.mem_filter, Finset.mem_union] at hf ⊢
      by_cases hfar : δ ≤ dist (f • x) (f • xSeq M_idx)
      · exact Or.inl ⟨hf.1, hfar⟩
      · push Not at hfar
        refine Or.inr ⟨hf.1, ?_⟩
        have hsd := openSymmDiff_subset_symmDiff B M_idx hf.2
        have huv : (f • x ∈ B ∧ f • xSeq M_idx ∉ B) ∨
            (f • x ∉ B ∧ f • xSeq M_idx ∈ B) := by
          rcases hsd with ⟨⟨h1, _⟩, h2⟩ | ⟨⟨_, h2⟩, h1⟩
          · exact Or.inl ⟨h1, fun hmB ↦ h2 ⟨trivial, hmB⟩⟩
          · exact Or.inr ⟨fun hmB ↦ h1 ⟨hmB, trivial⟩, h2⟩
        exact mem_closedCollar_of_symmDiff_of_dist_lt huv hfar
    have hmeas_open : MeasurableSet (openSymmDiff B M_idx) :=
      (isOpen_openSymmDiff hB_open M_idx).measurableSet
    have hmeas_K : MeasurableSet K := hK_closed.measurableSet
    have hlhs_eq :
        (empiricalMeasure G (X × (ℕ → X)) F m (x, xSeq) : Measure (X × (ℕ → X)))
          (openSymmDiff B M_idx) =
        ENNReal.ofReal ((S_bad.card : ℝ) / ((F m).card : ℝ)) := by
      rw [toMeasure_empiricalMeasure_of_nonempty hm_ne (x, xSeq), smul_apply]
      change ((F m).card : ℝ≥0∞)⁻¹ *
          (∑ f ∈ F m, Measure.dirac (f • x, f • xSeq)) (openSymmDiff B M_idx) = _
      rw [sum_dirac_apply_eq_card_filter (F m) (fun f ↦ (f • x, f • xSeq)) hmeas_open,
        div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm_ne.card_pos),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hK_eq :
        (empiricalMeasure G X F m x : Measure X) K =
        ENNReal.ofReal ((S_col.card : ℝ) / ((F m).card : ℝ)) := by
      rw [toMeasure_empiricalMeasure_of_nonempty hm_ne x, smul_apply,
        sum_dirac_apply_eq_card_filter (F m) (fun f ↦ f • x) hmeas_K,
        smul_eq_mul, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm_ne.card_pos),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hlhs_eq, hK_eq, ← ENNReal.ofReal_add
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
  have hev_bound : ∀ᶠ k in atTop,
      (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq) : Measure (X × (ℕ → X)))
        (openSymmDiff B M_idx) ≤
      ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
    filter_upwards [hdens_ev, hK_ev] with k hk_d hk_k
    exact (hstep_le k).trans (add_le_add (ENNReal.ofReal_le_ofReal hk_d.le) hk_k.le)
  have hliminf_le : Filter.liminf (fun k ↦
      (empiricalMeasure G (X × (ℕ → X)) F (φ k) (x, xSeq) : Measure (X × (ℕ → X)))
        (openSymmDiff B M_idx)) atTop ≤
      ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
    Filter.liminf_le_of_frequently_le hev_bound.frequently
  refine ⟨M_idx, (hport_open.trans hliminf_le).trans_lt ?_⟩
  rw [← ENNReal.ofReal_add hε4.le hε4.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

omit [DecidableEq G] in
private lemma isModZeroFactor_of_basis_approx
    {lam : Measure (X × (ℕ → X))} [IsProbabilityMeasure lam]
    [SMulInvariantMeasure G (X × (ℕ → X)) lam]
    {μ : InvariantProbMeasure G X}
    (hfst_lam : lam.map Prod.fst = (μ : Measure X))
    {β : Set (Set X)} (hβ_basis : TopologicalSpace.IsTopologicalBasis β)
    (hβ_count : β.Countable)
    (hβ_approx : ∀ B ∈ β, ∀ j : ℕ,
      ∃ N : ℕ, lam ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
        ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) <
        ENNReal.ofReal (2⁻¹ ^ (j + 2))) :
    MulAction.IsModZeroFactor G (μ : Measure X) (lam.map Prod.snd) := by
  let nu : Measure (ℕ → X) := lam.map Prod.snd
  have _ : MeasurableConstSMul G (X × (ℕ → X)) :=
    ⟨fun g ↦ (measurable_const_smul g).prodMap
      (measurable_pi_iff.mpr fun m ↦ (measurable_const_smul g).comp (measurable_pi_apply m))⟩
  have _ : MeasurableConstSMul G (ℕ → X) :=
    ⟨fun g ↦ measurable_pi_iff.mpr fun m ↦ (measurable_const_smul g).comp (measurable_pi_apply m)⟩
  have hswap_join : lam.map Prod.swap ∈ BinaryJoinings G (ℕ → X) X nu (μ : Measure X) := by
    refine ⟨⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩, ⟨fun g s hs ↦ ?_⟩, ?_, ?_⟩
    · have hsmul_swap : Measurable (fun p : (ℕ → X) × X ↦ g • p) := measurable_const_smul g
      rw [Measure.map_apply measurable_swap hs,
        Measure.map_apply measurable_swap (hs.preimage hsmul_swap)]
      have hpre : Prod.swap ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (Prod.swap ⁻¹' s) := by
        ext ⟨a, b⟩; rfl
      rw [hpre]
      exact (inferInstance : SMulInvariantMeasure G (X × (ℕ → X)) lam).measure_preimage_smul g
        (measurable_swap hs)
    · rw [Measure.map_map measurable_fst measurable_swap]; rfl
    · rw [Measure.map_map measurable_snd measurable_swap]; exact hfst_lam
  refine isModZeroFactor_of_exists_joining_ae_preimage hswap_join fun E hE ↦ ?_
  have hbasis_good : ∀ B ∈ β, ∃ A : Set (ℕ → X), MeasurableSet A ∧
      lam ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ A)) = 0 := by
    intro B hB
    choose N hN using hβ_approx B hB
    let C_seq : ℕ → Set (ℕ → X) := fun j ↦ {y : ℕ → X | y (N j) ∈ B}
    have hC_meas : ∀ j, MeasurableSet (C_seq j) := fun j ↦
      (measurable_pi_apply (N j)) (hβ_basis.isOpen hB).measurableSet
    let A : Set (ℕ → X) := ⋃ M : ℕ, ⋂ j ≥ M, C_seq j
    have hA_meas : MeasurableSet A :=
      MeasurableSet.iUnion fun M ↦ MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ hC_meas j
    refine ⟨A, hA_meas, le_antisymm ?_ zero_le⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ε : ℝ))
    have hsub_tail :
        (B ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ A) ⊆
        ⋃ j ≥ M, ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
          ((Set.univ : Set X) ×ˢ C_seq j)) := by
      rintro ⟨u, y⟩ (⟨⟨hu, _⟩, hyA⟩ | ⟨⟨_, hyA⟩, hu⟩)
      · simp only [Set.mem_prod, Set.mem_univ, true_and, A, Set.mem_iUnion, Set.mem_iInter,
          not_exists, not_forall] at hyA
        obtain ⟨j, hjM, hj_not⟩ := hyA M
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjM, Or.inl ⟨⟨hu, trivial⟩, ?_⟩⟩⟩
        simp [C_seq, hj_not]
      · simp only [Set.mem_prod, Set.mem_univ, and_true] at hu
        simp only [A, Set.mem_iUnion, Set.mem_iInter] at hyA
        obtain ⟨M', hM'⟩ := hyA
        let j := max M M'
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨le_max_left M M', Or.inr ⟨?_, ?_⟩⟩⟩
        · exact ⟨trivial, hM' j (le_max_right M M')⟩
        · simp [hu]
    have htail_le :
        lam (⋃ j ≥ M, ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
          ((Set.univ : Set X) ×ˢ C_seq j))) ≤
        ∑' j : {j : ℕ // M ≤ j}, ENNReal.ofReal (2⁻¹ ^ ((j : ℕ) + 2)) := by
      have hrew : (⋃ j ≥ M, ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
          ((Set.univ : Set X) ×ˢ C_seq j))) =
          ⋃ j : {j : ℕ // M ≤ j}, ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
            ((Set.univ : Set X) ×ˢ C_seq j)) := by
        ext z; simp
      rw [hrew]
      exact (measure_iUnion_le _).trans
        (tsum_le_tsum fun j : {j : ℕ // M ≤ j} ↦ (hN j.1).le)
    have hgeom : (∑' j : {j : ℕ // M ≤ j}, ENNReal.ofReal (2⁻¹ ^ ((j : ℕ) + 2))) ≤
        ENNReal.ofReal (2⁻¹ ^ (M + 1)) := by
      have hshift : (∑' j : {j : ℕ // M ≤ j}, ENNReal.ofReal (2⁻¹ ^ ((j : ℕ) + 2))) =
          ∑' k : ℕ, ENNReal.ofReal (2⁻¹ ^ (M + k + 2)) := by
        let e : ℕ ≃ {j : ℕ // M ≤ j} :=
          { toFun := fun k ↦ ⟨M + k, Nat.le_add_right M k⟩
            invFun := fun j ↦ j.1 - M
            left_inv := fun k ↦ Nat.add_sub_cancel_left M k
            right_inv := fun j ↦ Subtype.ext (Nat.add_sub_of_le j.2) }
        rw [← e.tsum_eq]
        refine tsum_congr fun k ↦ ?_
        show ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((e k : ℕ) + 2)) =
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (M + k + 2))
        congr 1
      rw [hshift]
      have hreal_sum : HasSum (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (M + k + 2)) ((2⁻¹ : ℝ) ^ (M + 1)) := by
        have h1 : HasSum (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) (1 - 2⁻¹)⁻¹ :=
          hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)
        have h2 := h1.mul_left ((2⁻¹ : ℝ) ^ (M + 2))
        convert h2 using 1
        · ext k; ring
        · rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]; ring
      have henn_sum : (∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (M + k + 2))) =
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (M + 1)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hreal_sum.summable,
          hreal_sum.tsum_eq]
      exact henn_sum.le
    have hpow_le : ENNReal.ofReal ((2⁻¹ : ℝ) ^ (M + 1)) ≤ (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_lt : (2⁻¹ : ℝ) ^ (M + 1) < (ε : ℝ) := by
        have h2M : (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
          have := Nat.lt_two_pow_self (n := M)
          have hpow : (2 : ℝ) ^ M < (2 : ℝ) ^ (M + 1) :=
            pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self M)
          exact (by exact_mod_cast this : (M : ℝ) < (2 : ℝ) ^ M).trans hpow
        have hε_real : (0 : ℝ) < (ε : ℝ) := hε
        have h1 : 1 < (M : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε_real).mp hM
        have h2 : 1 < (2 : ℝ) ^ (M + 1) * (ε : ℝ) :=
          h1.trans (mul_lt_mul_of_pos_right h2M hε_real)
        rw [inv_pow]
        exact (inv_lt_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M + 1)) hε_real).mpr
          ((inv_lt_iff_one_lt_mul₀ hε_real).mpr h2)
      exact hpow_lt.le
    calc lam ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ A))
        ≤ lam (⋃ j ≥ M, ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
            ((Set.univ : Set X) ×ˢ C_seq j))) := measure_mono hsub_tail
      _ ≤ ∑' j : {j : ℕ // M ≤ j}, ENNReal.ofReal (2⁻¹ ^ ((j : ℕ) + 2)) := htail_le
      _ ≤ ENNReal.ofReal (2⁻¹ ^ (M + 1)) := hgeom
      _ ≤ (ε : ℝ≥0∞) := hpow_le
      _ ≤ 0 + (ε : ℝ≥0∞) := by rw [zero_add]
  let P : Set X → Prop := fun S ↦
    ∃ A : Set (ℕ → X), MeasurableSet A ∧
      lam ((S ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ A)) = 0
  have hP_open : ∀ U : Set X, IsOpen U → P U := by
    intro U hU
    obtain ⟨S_sub, hS_sub_β, hS_union⟩ := hβ_basis.open_eq_sUnion hU
    have hS_count : S_sub.Countable := hβ_count.mono hS_sub_β
    choose A_of hA_meas hA_null using fun B : S_sub ↦ hbasis_good B.1 (hS_sub_β B.2)
    have _ : Countable S_sub := hS_count.to_subtype
    let A_U : Set (ℕ → X) := ⋃ B : S_sub, A_of B
    refine ⟨A_U, MeasurableSet.iUnion hA_meas, le_antisymm ?_ zero_le⟩
    have hsub_U : (U ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ A_U) ⊆
        ⋃ B : S_sub, ((B.1 ×ˢ (Set.univ : Set (ℕ → X))) ∆
          ((Set.univ : Set X) ×ˢ A_of B)) := by
      rw [hS_union]
      rintro ⟨u, y⟩ (⟨⟨hu, _⟩, hy⟩ | ⟨⟨_, hy⟩, hu⟩)
      · simp only [Set.mem_sUnion] at hu
        obtain ⟨B, hBS, huB⟩ := hu
        exact Set.mem_iUnion.mpr ⟨⟨B, hBS⟩, Or.inl ⟨⟨huB, trivial⟩,
          fun h ↦ hy ⟨trivial, Set.mem_iUnion.mpr ⟨⟨B, hBS⟩, h.2⟩⟩⟩⟩
      · simp only [A_U, Set.mem_iUnion] at hy
        obtain ⟨B, hyB⟩ := hy
        exact Set.mem_iUnion.mpr ⟨B, Or.inr ⟨⟨trivial, hyB⟩,
          fun h ↦ hu ⟨Set.mem_sUnion.mpr ⟨B.1, B.2, h.1⟩, trivial⟩⟩⟩
    exact (measure_mono hsub_U).trans (measure_iUnion_null hA_null).le
  have hP_all : ∀ S : Set X, MeasurableSet S → P S := by
    intro S hS
    rw [BorelSpace.measurable_eq (α := X)] at hS
    induction hS with
    | basic U hU => exact hP_open U hU
    | empty =>
        refine ⟨∅, MeasurableSet.empty, ?_⟩
        simp
    | compl T _ ih =>
        obtain ⟨A, hA_meas, hA_null⟩ := ih
        refine ⟨Aᶜ, hA_meas.compl, ?_⟩
        have hcompl_eq :
            (Tᶜ ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ Aᶜ) =
            (T ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ A) := by
          ext ⟨u, y⟩
          simp [symmDiff_def]
          tauto
        rwa [hcompl_eq]
    | iUnion f _ ih =>
        choose A_f hA_meas hA_null using ih
        refine ⟨⋃ n, A_f n, MeasurableSet.iUnion hA_meas, le_antisymm ?_ zero_le⟩
        have hsub_iU : ((⋃ n, f n) ×ˢ (Set.univ : Set (ℕ → X))) ∆
            ((Set.univ : Set X) ×ˢ (⋃ n, A_f n)) ⊆
            ⋃ n, ((f n ×ˢ (Set.univ : Set (ℕ → X))) ∆
              ((Set.univ : Set X) ×ˢ A_f n)) := by
          rintro ⟨u, y⟩ (⟨⟨hu, _⟩, hy⟩ | ⟨⟨_, hy⟩, hu⟩)
          · simp only [Set.mem_iUnion] at hu
            obtain ⟨n, hun⟩ := hu
            exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨⟨hun, trivial⟩,
              fun h ↦ hy ⟨trivial, Set.mem_iUnion.mpr ⟨n, h.2⟩⟩⟩⟩
          · simp only [Set.mem_iUnion] at hy
            obtain ⟨n, hyn⟩ := hy
            exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨⟨trivial, hyn⟩,
              fun h ↦ hu ⟨Set.mem_iUnion.mpr ⟨n, h.1⟩, trivial⟩⟩⟩
        exact (measure_mono hsub_iU).trans (measure_iUnion_null hA_null).le
  obtain ⟨A, hA_meas, hA_null⟩ := hP_all E hE
  refine ⟨A, hA_meas, ?_⟩
  rw [Measure.map_apply measurable_swap]
  · have hpre_swap : Prod.swap ⁻¹' (((Set.univ : Set (ℕ → X)) ×ˢ E) ∆
        (A ×ˢ (Set.univ : Set X))) =
        (E ×ˢ (Set.univ : Set (ℕ → X))) ∆ ((Set.univ : Set X) ×ˢ A) := by
      ext ⟨u, y⟩
      simp [symmDiff_def]
    rwa [hpre_swap]
  · exact symmDiff_def ((Set.univ : Set (ℕ → X)) ×ˢ E) (A ×ˢ (Set.univ : Set X)) ▸
      ((MeasurableSet.univ.prod hE).diff (hA_meas.prod MeasurableSet.univ)).union
      ((hA_meas.prod MeasurableSet.univ).diff (MeasurableSet.univ.prod hE))

omit [DecidableEq G] [CompactSpace X] in
private lemma snd_mem_ergodicCountableJoinings
    {μSeq : ℕ → ErgodicProbMeasure G X}
    {lam : Measure (X × (ℕ → X))} [IsProbabilityMeasure lam]
    (hinv : SMulInvariantMeasure G (X × (ℕ → X)) lam)
    (herg : ErgodicSMul G (X × (ℕ → X)) lam)
    (hcoord : ∀ m : ℕ, lam.map (fun p : X × (ℕ → X) ↦ p.2 m) = (μSeq m : Measure X)) :
    lam.map Prod.snd ∈ ErgodicCountableJoinings G X (fun m ↦ (μSeq m : Measure X)) := by
  have _ : MeasurableConstSMul G (ℕ → X) :=
    ⟨fun g ↦ measurable_pi_iff.mpr fun m ↦ (measurable_const_smul g).comp (measurable_pi_apply m)⟩
  have hinv_snd : SMulInvariantMeasure G (ℕ → X) (lam.map Prod.snd) :=
    ⟨fun g s hs ↦ by
      have hsmul_seq : Measurable (fun y : ℕ → X ↦ g • y) := measurable_const_smul g
      rw [Measure.map_apply measurable_snd hs,
        Measure.map_apply measurable_snd (hs.preimage hsmul_seq)]
      have hpre : (Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' ((g • ·) ⁻¹' s) =
          (g • ·) ⁻¹' ((Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' s) := rfl
      rw [hpre]
      exact hinv.measure_preimage_smul g (measurable_snd hs)⟩
  refine ⟨⟨⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩, hinv_snd, fun m ↦ ?_⟩, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply m) measurable_snd]
    exact hcoord m
  · refine ⟨fun {s} hs hsmul ↦ ?_⟩
    obtain ⟨h_ae⟩ := herg
    have hinv_pre : ∀ g : G, (fun p : X × (ℕ → X) ↦ g • p) ⁻¹' (Prod.snd ⁻¹' s) =ᵐ[lam]
        Prod.snd ⁻¹' s := by
      intro g
      have hpre : (fun p : X × (ℕ → X) ↦ g • p) ⁻¹' (Prod.snd ⁻¹' s) =
          Prod.snd ⁻¹' ((g • ·) ⁻¹' s) := rfl
      rw [hpre]
      refine ae_iff.mpr ?_
      have hset_eq :
          {a : X × (ℕ → X) |
            ¬(a ∈ (Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' ((g • ·) ⁻¹' s) ↔
              a ∈ (Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' s)} =
          ((Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' ((g • ·) ⁻¹' s)) ∆
            ((Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' s) := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_symmDiff]
        tauto
      have hsd_pre : ((Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' ((g • ·) ⁻¹' s)) ∆
          ((Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' s) =
          (Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' (((g • ·) ⁻¹' s) ∆ s) := by
        ext ⟨a, b⟩
        simp [symmDiff_def]
      rw [hset_eq, hsd_pre, ← Measure.map_apply measurable_snd
        (((measurable_const_smul g hs).symmDiff hs))]
      have hsmul' : (Measure.map Prod.snd lam) (((g • ·) ⁻¹' s) ∆ s) = 0 := by
        have h1 := ae_iff.mp (hsmul g)
        rw [← h1]
        congr 1
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_symmDiff]
        tauto
      exact hsmul'
    rw [eventuallyEmptyOrUniv_iff]
    rcases eventuallyEmptyOrUniv_iff.mp (h_ae (measurable_snd hs) hinv_pre) with h0 | h0
    · left
      rw [ae_iff]
      have hset : {a : ℕ → X | a ∉ s} = sᶜ := rfl
      rw [hset, Measure.map_apply measurable_snd hs.compl]
      exact ae_iff.mp h0
    · right
      rw [ae_iff]
      have hset : {a : ℕ → X | ¬a ∉ s} = s := by ext; simp
      rw [hset, Measure.map_apply measurable_snd hs]
      have hset_pre : {a : X × (ℕ → X) | ¬a ∉ Prod.snd ⁻¹' s} = Prod.snd ⁻¹' s := by ext; simp
      have h0' := ae_iff.mp h0
      rwa [hset_pre] at h0'

/-- **Theorem 4.2 (`\label{joining_thm}`, general case)**: If `(xSeq m)` are generic for
`(μSeq m)` along a left Følner sequence `F` and `besicovitchDist F (xSeq m) x → 0`, then `x` is
generic for some `μ : InvariantProbMeasure G X` along `F`, and there exists a countable joining
`nu ∈ CountableJoinings G X (fun m ↦ (μSeq m : Measure X))` such that `(X, G, μ)` is a mod-zero
measurable factor of `(ℕ → X, G, nu)`. -/
theorem exists_countableJoining_isModZeroFactor
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → X} {μSeq : ℕ → InvariantProbMeasure G X} {x : X}
    (hxSeq : ∀ m : ℕ, xSeq m ∈ Gen G X F (μSeq m))
    (hdist : Tendsto (fun m ↦ besicovitchDist F (xSeq m) x) atTop (𝓝 0)) :
    ∃ (μ : InvariantProbMeasure G X) (nu : Measure (ℕ → X)),
      x ∈ Gen G X F μ ∧
      nu ∈ CountableJoinings G X (fun m ↦ (μSeq m : Measure X)) ∧
      MulAction.IsModZeroFactor G (μ : Measure X) nu := by
  let _ : MetricSpace (X × (ℕ → X)) :=
    TopologicalSpace.metrizableSpaceMetric (X × (ℕ → X))
  obtain ⟨μ, hx⟩ := exists_generic_measure_of_tendsto_besicovitchDist hF hxSeq hdist
  obtain ⟨barNu, _, φ, hφ, hlim⟩ :=
    (@isCompact_univ (ProbabilityMeasure (X × (ℕ → X))) _ _).tendsto_subseq
      (x := fun k ↦ empiricalMeasure G (X × (ℕ → X)) F k (x, xSeq)) (fun _ ↦ trivial)
  have hbar_inv : SMulInvariantMeasure G (X × (ℕ → X)) (barNu : Measure (X × (ℕ → X))) :=
    smulInvariantMeasure_of_mem_omegaHat hF ⟨φ, hφ, hlim⟩
  obtain ⟨hfst_bar, hcoord_bar⟩ :=
    prodSeq_marginals_of_tendsto hF
      (μSeq := fun m ↦ (μSeq m : ProbabilityMeasure X)) (μ := (μ : ProbabilityMeasure X))
      hx hxSeq hφ hlim
  let νs : ℕ → Measure X := Nat.rec (μ : Measure X) fun k _ ↦ (μSeq k : Measure X)
  have hfin_νs : ∀ k : ℕ, IsFiniteMeasure (νs k) := fun k ↦
    Nat.rec inferInstance (fun _ _ ↦ inferInstance) k
  obtain ⟨β, hβ_basis, hβ_count, hβ_open, hβ_front⟩ :=
    exists_countableBasis_frontier_measure_zero νs hfin_νs
  have hβ_approx : ∀ B ∈ β, ∀ j : ℕ,
      ∃ N : ℕ, (barNu : Measure (X × (ℕ → X))) ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
        ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) <
        ENNReal.ofReal (2⁻¹ ^ (j + 2)) := by
    intro B hB j
    obtain ⟨N, hN⟩ := exists_coord_symmDiff_lt hF hx hdist hφ hlim (hβ_open B hB)
      (hβ_front B hB 0) (by positivity : (0 : ℝ) < 2⁻¹ ^ (j + 2))
    refine ⟨N, ?_⟩
    rw [measure_symmDiff_eq_openSymmDiff (hβ_open B hB) N
      (hfst_bar.symm ▸ hβ_front B hB 0)
      ((hcoord_bar N).symm ▸ hβ_front B hB (N + 1))]
    exact hN
  let nu : Measure (ℕ → X) := (barNu : Measure (X × (ℕ → X))).map Prod.snd
  have hnu_join : nu ∈ CountableJoinings G X (fun m ↦ (μSeq m : Measure X)) := by
    refine ⟨⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩, ⟨fun g s hs ↦ ?_⟩, fun m ↦ ?_⟩
    · have hsmul_seq : Measurable (fun y : ℕ → X ↦ g • y) := measurable_const_smul g
      rw [Measure.map_apply measurable_snd hs,
        Measure.map_apply measurable_snd (hs.preimage hsmul_seq)]
      have hpre : (Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' ((g • ·) ⁻¹' s) =
          (g • ·) ⁻¹' ((Prod.snd : X × (ℕ → X) → ℕ → X) ⁻¹' s) := rfl
      rw [hpre]
      exact hbar_inv.measure_preimage_smul g (measurable_snd hs)
    · rw [Measure.map_map (measurable_pi_apply m) measurable_snd]
      exact hcoord_bar m
  exact ⟨μ, nu, hx, hnu_join,
    isModZeroFactor_of_basis_approx hfst_bar hβ_basis hβ_count hβ_approx⟩

/-- **Theorem 4.2 (`\label{joining_thm}`, "furthermore" ergodic case)**: If each `μSeq m` is
ergodic in Theorem 4.2, then `μ` is also ergodic and the countable joining
`nu ∈ ErgodicCountableJoinings G X (fun m ↦ (μSeq m : Measure X))` can be chosen ergodic. -/
theorem exists_ergodicCountableJoining_isModZeroFactor [Countable G]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → X} {μSeq : ℕ → ErgodicProbMeasure G X} {x : X}
    (hxSeq : ∀ m : ℕ, xSeq m ∈ Gen G X F (μSeq m))
    (hdist : Tendsto (fun m ↦ besicovitchDist F (xSeq m) x) atTop (𝓝 0)) :
    ∃ (μ : ErgodicProbMeasure G X) (nu : Measure (ℕ → X)),
      x ∈ Gen G X F μ ∧
      nu ∈ ErgodicCountableJoinings G X (fun m ↦ (μSeq m : Measure X)) ∧
      MulAction.IsModZeroFactor G (μ : Measure X) nu := by
  let _ : MetricSpace (X × (ℕ → X)) :=
    TopologicalSpace.metrizableSpaceMetric (X × (ℕ → X))
  let μSeqInv : ℕ → InvariantProbMeasure G X := fun m ↦ ⟨μSeq m, inferInstance⟩
  obtain ⟨μInv, _, hx, _, _⟩ :=
    exists_countableJoining_isModZeroFactor hF (μSeq := μSeqInv) hxSeq hdist
  obtain ⟨μErgP, hx_erg, _⟩ :=
    exists_ergodicProbMeasure_mem_gen_of_tendsto_besicovitchDist hF μSeq xSeq x hxSeq hdist
  have hμ_eq : (μInv : ProbabilityMeasure X) = (μErgP : ProbabilityMeasure X) := by
    rw [isGeneric_iff_omegaHat_eq_singleton] at hx hx_erg
    exact Set.singleton_eq_singleton_iff.mp (hx.symm.trans hx_erg)
  have herg_μ : ErgodicSMul G X (μInv : Measure X) := by
    have hmeas_eq : (μInv : Measure X) = (μErgP : Measure X) := congrArg Subtype.val hμ_eq
    rw [hmeas_eq]
    exact μErgP.ergodic
  let μ : ErgodicProbMeasure G X := ⟨μInv, herg_μ⟩
  obtain ⟨barNu, _, φ, hφ, hlim⟩ :=
    (@isCompact_univ (ProbabilityMeasure (X × (ℕ → X))) _ _).tendsto_subseq
      (x := fun k ↦ empiricalMeasure G (X × (ℕ → X)) F k (x, xSeq)) (fun _ ↦ trivial)
  have hbar_inv : SMulInvariantMeasure G (X × (ℕ → X)) (barNu : Measure (X × (ℕ → X))) :=
    smulInvariantMeasure_of_mem_omegaHat hF ⟨φ, hφ, hlim⟩
  obtain ⟨hfst_bar, hcoord_bar⟩ :=
    prodSeq_marginals_of_tendsto hF
      (μSeq := fun m ↦ (μSeq m : ProbabilityMeasure X)) (μ := (μInv : ProbabilityMeasure X))
      hx hxSeq hφ hlim
  let νs : ℕ → Measure X := Nat.rec (μ : Measure X) fun k _ ↦ (μSeq k : Measure X)
  have hfin_νs : ∀ k : ℕ, IsFiniteMeasure (νs k) := fun k ↦
    Nat.rec inferInstance (fun _ _ ↦ inferInstance) k
  obtain ⟨β, hβ_basis, hβ_count, hβ_open, hβ_front⟩ :=
    exists_countableBasis_frontier_measure_zero νs hfin_νs
  let Ω := X × (ℕ → X)
  let K₀ : Set (ProbabilityMeasure Ω) :=
    {η : ProbabilityMeasure Ω |
      SMulInvariantMeasure G Ω (η : Measure Ω) ∧
      (η : Measure Ω).map Prod.fst = (μ : Measure X) ∧
      ∀ m : ℕ, (η : Measure Ω).map (fun p : Ω ↦ p.2 m) = (μSeq m : Measure X)}
  have hbar_K₀ : barNu ∈ K₀ := ⟨hbar_inv, hfst_bar, hcoord_bar⟩
  have hK₀_closed : IsClosed K₀ := by
    have heq : K₀ =
        (⋂ g : G, {η : ProbabilityMeasure Ω |
          η.map (fun p : Ω ↦ g • p) = η}) ∩
        {η : ProbabilityMeasure Ω |
          η.map (Prod.fst : Ω → X) = (μ : ProbabilityMeasure X)} ∩
        (⋂ m : ℕ, {η : ProbabilityMeasure Ω |
          η.map (fun p : Ω ↦ p.2 m) = (μSeq m : ProbabilityMeasure X)}) := by
      ext η
      simp only [K₀, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨fun ⟨hinv, hfst, hcoord⟩ ↦ ⟨⟨fun g ↦ Subtype.ext ?_, Subtype.ext hfst⟩,
          fun m ↦ Subtype.ext (hcoord m)⟩,
        fun ⟨⟨hinv, hfst⟩, hcoord⟩ ↦ ⟨⟨fun g s hs ↦ ?_⟩, congrArg Subtype.val hfst,
          fun m ↦ congrArg Subtype.val (hcoord m)⟩⟩
      · have hmeas : Measurable (fun p : Ω ↦ g • p) := measurable_const_smul g
        change Measure.map (fun p : Ω ↦ g • p) (η : Measure Ω) = (η : Measure Ω)
        ext s hs
        rw [Measure.map_apply hmeas hs]
        exact hinv.measure_preimage_smul g hs
      · have hg := congrArg (fun p : ProbabilityMeasure Ω ↦ (p : Measure Ω) s) (hinv g)
        change Measure.map (fun p : Ω ↦ g • p) (η : Measure Ω) s = (η : Measure Ω) s at hg
        have hmeas : Measurable (fun p : Ω ↦ g • p) := measurable_const_smul g
        rw [Measure.map_apply hmeas hs] at hg
        exact hg
    rw [heq]
    refine ((isClosed_iInter fun g ↦ isClosed_eq
        (ProbabilityMeasure.continuous_map (continuous_const_smul g)) continuous_id).inter
      (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst))).inter
      (isClosed_iInter fun m ↦ isClosed_singleton.preimage
        (ProbabilityMeasure.continuous_map ((continuous_apply m).comp continuous_snd)))
  have hK₀_conv : ∀ η₁ ∈ K₀, ∀ η₂ ∈ K₀, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ η : ProbabilityMeasure Ω,
        (η : Measure Ω) =
          ENNReal.ofReal a • (η₁ : Measure Ω) + ENNReal.ofReal b • (η₂ : Measure Ω) →
        η ∈ K₀ := by
    rintro η₁ ⟨hinv₁, hfst₁, hcoord₁⟩ η₂ ⟨hinv₂, hfst₂, hcoord₂⟩ a b ha hb hab η hcomb
    refine ⟨⟨fun g s hs ↦ ?_⟩, ?_, fun m ↦ ?_⟩
    · rw [hcomb, add_apply, smul_apply, smul_apply,
        hinv₁.measure_preimage_smul g hs, hinv₂.measure_preimage_smul g hs]
      simp [add_apply, smul_apply]
    · ext s hs
      rw [Measure.map_apply measurable_fst hs, hcomb, add_apply, smul_apply, smul_apply,
        ← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_fst hs,
        hfst₁, hfst₂, ← add_smul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul]
    · have hmeas_m : Measurable (fun p : Ω ↦ p.2 m) :=
        (measurable_pi_apply m).comp measurable_snd
      ext s hs
      rw [Measure.map_apply hmeas_m hs, hcomb, add_apply, smul_apply, smul_apply,
        ← Measure.map_apply hmeas_m hs, ← Measure.map_apply hmeas_m hs,
        hcoord₁ m, hcoord₂ m, ← add_smul, ← ENNReal.ofReal_add ha hb, hab,
        ENNReal.ofReal_one, one_smul]
  have hK₀_face : ∀ η ∈ K₀, ∀ ρ₁ ρ₂ : Measure Ω,
      ρ₁ ∈ TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G Ω 1 →
      ρ₂ ∈ TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G Ω 1 →
      (η : Measure Ω) ∈ openSegment ℝ≥0∞ ρ₁ ρ₂ →
      ∃ (hp₁ : IsProbabilityMeasure ρ₁) (hp₂ : IsProbabilityMeasure ρ₂),
        (⟨ρ₁, hp₁⟩ : ProbabilityMeasure Ω) ∈ K₀ ∧ (⟨ρ₂, hp₂⟩ : ProbabilityMeasure Ω) ∈ K₀ := by
    rintro η ⟨_, hfst_η, hcoord_η⟩ ρ₁ ρ₂ hρ₁_mem hρ₂_mem ⟨a, b, ha, hb, hab, hcomb⟩
    obtain ⟨hinv₁, huniv₁⟩ :=
      TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mp hρ₁_mem
    obtain ⟨hinv₂, huniv₂⟩ :=
      TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mp hρ₂_mem
    have hp₁ : IsProbabilityMeasure ρ₁ := ⟨huniv₁⟩
    have hp₂ : IsProbabilityMeasure ρ₂ := ⟨huniv₂⟩
    have hμ_ext := (ErgodicSMul.iff_mem_extremePoints (G := G)
      (μ := (μ : Measure X))).mp μ.ergodic
    have hfst_open : (μ : Measure X) ∈ openSegment ℝ≥0∞ (ρ₁.map Prod.fst) (ρ₂.map Prod.fst) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext s hs
      have hmap := congrArg (fun m : Measure Ω ↦ m (Prod.fst ⁻¹' s)) hcomb
      simp only [add_apply, smul_apply] at hmap ⊢
      rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs, hmap,
        ← Measure.map_apply measurable_fst hs, hfst_η]
    have hfst_mem₁ := TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff (G := G).mpr
      ⟨⟨fun g s hs ↦ ?_⟩, by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, huniv₁]⟩
    · have hfst_mem₂ := TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff (G := G).mpr
        ⟨⟨fun g s hs ↦ ?_⟩, by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, huniv₂]⟩
      · have hfst_open_sym :
            (μ : Measure X) ∈ openSegment ℝ≥0∞ (ρ₂.map Prod.fst) (ρ₁.map Prod.fst) := by
          obtain ⟨c, d, hc, hd, hcd, heq_cd⟩ := hfst_open
          exact ⟨d, c, hd, hc, add_comm d c ▸ hcd,
            add_comm (c • ρ₁.map Prod.fst) (d • ρ₂.map Prod.fst) ▸ heq_cd⟩
        have hfst₁_eq : ρ₁.map Prod.fst = (μ : Measure X) :=
          hμ_ext.2 hfst_mem₁ hfst_mem₂ hfst_open
        have hfst₂_eq : ρ₂.map Prod.fst = (μ : Measure X) :=
          hμ_ext.2 hfst_mem₂ hfst_mem₁ hfst_open_sym
        have hcoord_eq : ∀ m : ℕ,
            ρ₁.map (fun p : Ω ↦ p.2 m) = (μSeq m : Measure X) ∧
            ρ₂.map (fun p : Ω ↦ p.2 m) = (μSeq m : Measure X) := by
          intro m
          have hmeas_m : Measurable (fun p : Ω ↦ p.2 m) :=
            (measurable_pi_apply m).comp measurable_snd
          have hμm_ext := (ErgodicSMul.iff_mem_extremePoints (G := G)
            (μ := (μSeq m : Measure X))).mp (μSeq m).ergodic
          have hm_open : (μSeq m : Measure X) ∈
              openSegment ℝ≥0∞ (ρ₁.map (fun p : Ω ↦ p.2 m)) (ρ₂.map (fun p : Ω ↦ p.2 m)) := by
            refine ⟨a, b, ha, hb, hab, ?_⟩
            ext s hs
            have hmap := congrArg (fun ν : Measure Ω ↦ ν ((fun p : Ω ↦ p.2 m) ⁻¹' s)) hcomb
            simp only [add_apply, smul_apply] at hmap ⊢
            rw [Measure.map_apply hmeas_m hs, Measure.map_apply hmeas_m hs, hmap,
              ← Measure.map_apply hmeas_m hs, hcoord_η m]
          have hm_open_sym : (μSeq m : Measure X) ∈
              openSegment ℝ≥0∞ (ρ₂.map (fun p : Ω ↦ p.2 m)) (ρ₁.map (fun p : Ω ↦ p.2 m)) := by
            obtain ⟨c, d, hc, hd, hcd, heq_cd⟩ := hm_open
            exact ⟨d, c, hd, hc, add_comm d c ▸ hcd,
              add_comm (c • ρ₁.map (fun p : Ω ↦ p.2 m))
                (d • ρ₂.map (fun p : Ω ↦ p.2 m)) ▸ heq_cd⟩
          have hm_mem₁ :=
            TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff (G := G).mpr
            ⟨⟨fun g s hs ↦ ?_⟩, by
              rw [Measure.map_apply hmeas_m MeasurableSet.univ, Set.preimage_univ, huniv₁]⟩
          · have hm_mem₂ :=
              TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff (G := G).mpr
              ⟨⟨fun g s hs ↦ ?_⟩, by
                rw [Measure.map_apply hmeas_m MeasurableSet.univ, Set.preimage_univ, huniv₂]⟩
            · exact ⟨hμm_ext.2 hm_mem₁ hm_mem₂ hm_open, hμm_ext.2 hm_mem₂ hm_mem₁ hm_open_sym⟩
            · have hsmul_X : Measurable (fun x : X ↦ g • x) := measurable_const_smul g
              rw [Measure.map_apply hmeas_m hs, Measure.map_apply hmeas_m (hs.preimage hsmul_X)]
              exact hinv₂.measure_preimage_smul g (hmeas_m hs)
          · have hsmul_X : Measurable (fun x : X ↦ g • x) := measurable_const_smul g
            rw [Measure.map_apply hmeas_m hs, Measure.map_apply hmeas_m (hs.preimage hsmul_X)]
            exact hinv₁.measure_preimage_smul g (hmeas_m hs)
        exact ⟨hp₁, hp₂, ⟨hinv₁, hfst₁_eq, fun m ↦ (hcoord_eq m).1⟩,
          ⟨hinv₂, hfst₂_eq, fun m ↦ (hcoord_eq m).2⟩⟩
      · have hsmul_X : Measurable (fun x : X ↦ g • x) := measurable_const_smul g
        rw [Measure.map_apply measurable_fst hs,
          Measure.map_apply measurable_fst (hs.preimage hsmul_X)]
        exact hinv₂.measure_preimage_smul g (measurable_fst hs)
    · have hsmul_X : Measurable (fun x : X ↦ g • x) := measurable_const_smul g
      rw [Measure.map_apply measurable_fst hs,
        Measure.map_apply measurable_fst (hs.preimage hsmul_X)]
      exact hinv₁.measure_preimage_smul g (measurable_fst hs)
  have hβ_ne : β.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv_eq : (Set.univ : Set X) = ∅ := by
      rw [← hβ_basis.sUnion_eq, hemp, Set.sUnion_empty]
    have hx_mem : x ∈ (Set.univ : Set X) := trivial
    rw [huniv_eq] at hx_mem
    exact hx_mem
  have _ : Nonempty β := hβ_ne.to_subtype
  have _ : Countable β := hβ_count.to_subtype
  let bSeq : ℕ → β := Classical.choose (exists_surjective_nat β)
  have hbSeq_surj : Surjective bSeq := Classical.choose_spec (exists_surjective_nat β)
  let pairEquiv : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm
  have happrox_bar : ∀ n : ℕ,
      ∃ N : ℕ, (barNu : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 N) <
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (2 * n + (pairEquiv n).2 + 4)) := by
    intro n
    exact exists_coord_symmDiff_lt hF hx hdist hφ hlim
      (hβ_open (bSeq (pairEquiv n).1).1 (bSeq (pairEquiv n).1).2)
      (hβ_front (bSeq (pairEquiv n).1).1 (bSeq (pairEquiv n).1).2 0)
      (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (2 * n + (pairEquiv n).2 + 4))
  choose N_n hN_n using happrox_bar
  let c_n : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ ((pairEquiv n).2 + 2))
  let Φ : ProbabilityMeasure Ω → ℝ≥0∞ := fun η ↦
    ∑' n : ℕ, c_n n * (η : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n))
  have hΦ_lsc_term : ∀ n : ℕ, LowerSemicontinuous
      (fun η : ProbabilityMeasure Ω ↦
        c_n n * (η : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n))) := by
    intro n
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rw [isClosed_iff_forall_filter]
    intro η l hl_ne hle hlim
    have _ : NeBot l := hl_ne
    have hterm_le : ∀ᶠ ζ : ProbabilityMeasure Ω in l,
        c_n n * (ζ : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n)) ≤ r :=
      le_principal_iff.mp hle
    have hopen_n := isOpen_openSymmDiff (hβ_open (bSeq (pairEquiv n).1).1
      (bSeq (pairEquiv n).1).2) (N_n n)
    have hliminf_open :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs := id) hlim hopen_n
    by_cases hc0 : c_n n = 0
    · simp [hc0]
    · have hc_top : c_n n ≠ ⊤ := ENNReal.ofReal_ne_top
      have hterm_div : ∀ᶠ ζ : ProbabilityMeasure Ω in l,
          (ζ : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n)) ≤ r / c_n n := by
        filter_upwards [hterm_le] with ζ hζ
        exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc_top)).mpr
          (mul_comm (c_n n) _ ▸ hζ)
      have hliminf_le : Filter.liminf
          (fun ζ : ProbabilityMeasure Ω ↦
            (ζ : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n))) l ≤ r / c_n n :=
        Filter.liminf_le_of_frequently_le hterm_div.frequently
      calc c_n n * (η : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n))
          ≤ c_n n * Filter.liminf (fun ζ : ProbabilityMeasure Ω ↦
              (ζ : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n))) l :=
            mul_le_mul_right hliminf_open (c_n n)
        _ ≤ c_n n * (r / c_n n) := mul_le_mul_right hliminf_le (c_n n)
        _ ≤ r := ENNReal.mul_div_le
  have hΦ_lsc : LowerSemicontinuous Φ :=
    lowerSemicontinuous_tsum hΦ_lsc_term
  have hΦ_bar_lt : Φ barNu < 1 := by
    have hterm_le : ∀ n : ℕ,
        c_n n * (barNu : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n)) ≤
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (2 * n + 2)) := by
      intro n
      have h1 : c_n n * (barNu : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((pairEquiv n).2 + 2)) *
            ENNReal.ofReal ((2⁻¹ : ℝ) ^ (2 * n + (pairEquiv n).2 + 4)) := by
        gcongr
        exact (hN_n n).le
      rw [← ENNReal.ofReal_mul (by positivity)] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow : (2 : ℝ) ^ ((pairEquiv n).2 + 2) *
          (2⁻¹ : ℝ) ^ (2 * n + (pairEquiv n).2 + 4) =
          (2⁻¹ : ℝ) ^ (2 * n + 2) := by
        rw [inv_pow, inv_pow, ← div_eq_mul_inv,
          show 2 * n + (pairEquiv n).2 + 4 = ((pairEquiv n).2 + 2) + (2 * n + 2) by omega,
          pow_add]
        field_simp
        ring
      exact hpow.le
    have hsum_le : Φ barNu ≤ ∑' n : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (2 * n + 2)) :=
      tsum_le_tsum hterm_le
    have hgeom : (∑' n : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (2 * n + 2))) =
        ENNReal.ofReal (1 / 3) := by
      have hreal : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (2 * n + 2)) (1 / 3) := by
        have h1 : HasSum (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n) (1 - 4⁻¹)⁻¹ :=
          hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)
        have h2 := h1.mul_left (4⁻¹ : ℝ)
        convert h2 using 1
        · ext n
          have : (2⁻¹ : ℝ) ^ (2 * n + 2) = 4⁻¹ * (4⁻¹ : ℝ) ^ n := by
            rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, pow_succ']
            norm_num
          exact this
        · norm_num
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hreal.summable, hreal.tsum_eq]
    rw [hgeom] at hsum_le
    exact hsum_le.trans_lt (ENNReal.ofReal_lt_one.mpr (by norm_num))
  let m₀ : ℝ≥0∞ := sInf (Φ '' K₀)
  have hm₀_le_bar : m₀ ≤ Φ barNu := csInf_le (OrderBot.bddBelow _) ⟨barNu, hbar_K₀, rfl⟩
  let K_approx : ℕ → Set (ProbabilityMeasure Ω) := fun k ↦
    {η ∈ K₀ | Φ η ≤ m₀ + ENNReal.ofReal (1 / ((k : ℝ) + 1))}
  have hKa_ne : ∀ k : ℕ, (K_approx k).Nonempty := by
    intro k
    have hm₀_lt : m₀ < m₀ + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.lt_add_right (ne_top_of_lt (hm₀_le_bar.trans_lt hΦ_bar_lt))
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨_, ⟨η, hη, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (Set.Nonempty.image Φ ⟨barNu, hbar_K₀⟩) hm₀_lt
    exact ⟨η, hη, hlt.le⟩
  have hKa_closed : ∀ k : ℕ, IsClosed (K_approx k) := fun k ↦
    hK₀_closed.inter (hΦ_lsc.isClosed_preimage _)
  have hKa_anti : Antitone K_approx := by
    intro k₁ k₂ hle η ⟨hη0, hηle⟩
    refine ⟨hη0, hηle.trans ?_⟩
    gcongr
  let K_min : Set (ProbabilityMeasure Ω) := {η ∈ K₀ | Φ η = m₀}
  have hK_min_eq_iInter : K_min = ⋂ k : ℕ, K_approx k := by
    ext η
    simp only [K_min, K_approx, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun ⟨h0, heq⟩ k ↦ ⟨h0, heq ▸ le_self_add⟩, fun hall ↦ ⟨(hall 0).1, ?_⟩⟩
    refine le_antisymm ?_ (csInf_le (OrderBot.bddBelow _) ⟨η, (hall 0).1, rfl⟩)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε : ℝ))
    refine ((hall k).2).trans ?_
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hε_real : (0 : ℝ) < (ε : ℝ) := hε
    have hk_lt : 1 / ((k : ℝ) + 1) < (ε : ℝ) := by
      rw [div_lt_iff₀ hk_pos]
      have h1 : 1 < (k : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε_real).mp hk
      nlinarith
    exact hk_lt.le
  have hK_min_ne : K_min.Nonempty := by
    rw [hK_min_eq_iInter]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K_approx (fun k ↦ hKa_anti (Nat.le_succ k)) hKa_ne
      (hK₀_closed.isCompact.of_isClosed_subset (hKa_closed 0) fun _ h ↦ h.1) hKa_closed
  have hK_min_closed : IsClosed K_min := by
    rw [hK_min_eq_iInter]
    exact isClosed_iInter hKa_closed
  have hΦ_affine : ∀ (η η₁ η₂ : ProbabilityMeasure Ω) (a b : ℝ),
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (η : Measure Ω) = ENNReal.ofReal a • (η₁ : Measure Ω) + ENNReal.ofReal b • (η₂ : Measure Ω) →
      Φ η = ENNReal.ofReal a * Φ η₁ + ENNReal.ofReal b * Φ η₂ := by
    intro η η₁ η₂ a b _ _ _ hcomb
    simp only [Φ]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n ↦ ?_
    have heval := congrArg (fun m : Measure Ω ↦
      m (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n))) hcomb
    simp only [add_apply, smul_apply, smul_eq_mul] at heval
    rw [heval]
    ring
  have hK_min_conv : ∀ η₁ ∈ K_min, ∀ η₂ ∈ K_min, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ η : ProbabilityMeasure Ω,
        (η : Measure Ω) =
          ENNReal.ofReal a • (η₁ : Measure Ω) + ENNReal.ofReal b • (η₂ : Measure Ω) →
        η ∈ K_min := by
    rintro η₁ ⟨h1_0, h1_m⟩ η₂ ⟨h2_0, h2_m⟩ a b ha hb hab η hcomb
    refine ⟨hK₀_conv η₁ h1_0 η₂ h2_0 a b ha hb hab η hcomb, ?_⟩
    rw [hΦ_affine η η₁ η₂ a b ha hb hab hcomb, h1_m, h2_m, ← add_mul,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]
  have hK_min_face : ∀ η ∈ K_min, ∀ η₁ ∈ K₀, ∀ η₂ ∈ K₀, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (η : Measure Ω) = ENNReal.ofReal a • (η₁ : Measure Ω) + ENNReal.ofReal b • (η₂ : Measure Ω) →
      η₁ ∈ K_min ∧ η₂ ∈ K_min := by
    rintro η ⟨_, hη_m⟩ η₁ h1_0 η₂ h2_0 a b ha hb hab hcomb
    have hle1 : m₀ ≤ Φ η₁ := csInf_le (OrderBot.bddBelow _) ⟨η₁, h1_0, rfl⟩
    have hle2 : m₀ ≤ Φ η₂ := csInf_le (OrderBot.bddBelow _) ⟨η₂, h2_0, rfl⟩
    have haff := hΦ_affine η η₁ η₂ a b ha.le hb.le hab hcomb
    rw [hη_m] at haff
    have ha_pos : (0 : ℝ≥0∞) < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
    have hb_pos : (0 : ℝ≥0∞) < ENNReal.ofReal b := ENNReal.ofReal_pos.mpr hb
    have ha_top : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hb_top : ENNReal.ofReal b ≠ ⊤ := ENNReal.ofReal_ne_top
    have hm_top : m₀ ≠ ⊤ := ne_top_of_lt (hm₀_le_bar.trans_lt hΦ_bar_lt)
    have hm_sum : ENNReal.ofReal a * m₀ + ENNReal.ofReal b * m₀ = m₀ := by
      rw [← add_mul, ← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one, one_mul]
    have heq1 : Φ η₁ = m₀ := by
      refine le_antisymm ?_ hle1
      by_contra hnot
      push Not at hnot
      have hlt1 : ENNReal.ofReal a * m₀ < ENNReal.ofReal a * Φ η₁ :=
        ENNReal.mul_lt_mul_right ha_pos.ne' ha_top hnot
      have hle2' : ENNReal.ofReal b * m₀ ≤ ENNReal.ofReal b * Φ η₂ := by gcongr
      have hsum_lt : m₀ < ENNReal.ofReal a * Φ η₁ + ENNReal.ofReal b * Φ η₂ := by
        rw [← hm_sum]
        exact ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top hb_top hm_top) hlt1 hle2'
      exact hsum_lt.ne haff
    have heq2 : Φ η₂ = m₀ := by
      refine le_antisymm ?_ hle2
      by_contra hnot
      push Not at hnot
      have hle1' : ENNReal.ofReal a * m₀ ≤ ENNReal.ofReal a * Φ η₁ := by gcongr
      have hlt2 : ENNReal.ofReal b * m₀ < ENNReal.ofReal b * Φ η₂ :=
        ENNReal.mul_lt_mul_right hb_pos.ne' hb_top hnot
      have hsum_lt : m₀ < ENNReal.ofReal a * Φ η₁ + ENNReal.ofReal b * Φ η₂ := by
        rw [← hm_sum]
        exact ENNReal.add_lt_add_of_le_of_lt (ENNReal.mul_ne_top ha_top hm_top) hle1' hlt2
      exact hsum_lt.ne haff
    exact ⟨⟨h1_0, heq1⟩, ⟨h2_0, heq2⟩⟩
  obtain ⟨lam_ext, hlam_min, _, hlam_ext⟩ :=
    exists_extreme_isMinOn_integral_of_isClosed hK_min_closed hK_min_ne hK_min_conv (0 : C(Ω, ℝ))
  have hlam_K₀ : lam_ext ∈ K₀ := hlam_min.1
  have herg_lam : ErgodicSMul G Ω (lam_ext : Measure Ω) := by
    rw [ErgodicSMul.iff_mem_extremePoints]
    refine ⟨TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
      ⟨hlam_K₀.1, measure_univ⟩, fun ρ₁ hρ₁ ρ₂ hρ₂ hopen ↦ ?_⟩
    obtain ⟨hp₁, hp₂, hρ₁_K₀, hρ₂_K₀⟩ := hK₀_face lam_ext hlam_K₀ ρ₁ ρ₂ hρ₁ hρ₂ hopen
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
    have ha_ne : a ≠ ⊤ := by intro htop; rw [htop, top_add] at hab; exact ENNReal.top_ne_one hab
    have hb_ne : b ≠ ⊤ := by intro htop; rw [htop, add_top] at hab; exact ENNReal.top_ne_one hab
    have hreal_ab : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
    have hcomb_real : (lam_ext : Measure Ω) =
        ENNReal.ofReal a.toReal • ρ₁ + ENNReal.ofReal b.toReal • ρ₂ := by
      rw [ENNReal.ofReal_toReal ha_ne, ENNReal.ofReal_toReal hb_ne, hcomb.symm]
    obtain ⟨hρ₁_min, hρ₂_min⟩ := hK_min_face lam_ext hlam_min ⟨ρ₁, hp₁⟩ hρ₁_K₀ ⟨ρ₂, hp₂⟩ hρ₂_K₀
      a.toReal b.toReal (ENNReal.toReal_pos ha.ne' ha_ne) (ENNReal.toReal_pos hb.ne' hb_ne)
      hreal_ab hcomb_real
    have h12 := hlam_ext ⟨ρ₁, hp₁⟩ hρ₁_min ⟨ρ₂, hp₂⟩ hρ₂_min a.toReal b.toReal
      (ENNReal.toReal_pos ha.ne' ha_ne) (ENNReal.toReal_pos hb.ne' hb_ne) hreal_ab hcomb_real
    exact congrArg Subtype.val h12.1
  have hlam_approx : ∀ B ∈ β, ∀ j : ℕ,
      ∃ N : ℕ, (lam_ext : Measure Ω) ((B ×ˢ (Set.univ : Set (ℕ → X))) ∆
        ((Set.univ : Set X) ×ˢ {y : ℕ → X | y N ∈ B})) <
        ENNReal.ofReal (2⁻¹ ^ (j + 2)) := by
    intro B hB j
    obtain ⟨k, hk⟩ := hbSeq_surj ⟨B, hB⟩
    have hBk : (bSeq k).1 = B := congrArg Subtype.val hk
    let n := pairEquiv.symm (k, j)
    have hpair : pairEquiv n = (k, j) := pairEquiv.apply_symm_apply (k, j)
    refine ⟨N_n n, ?_⟩
    rw [measure_symmDiff_eq_openSymmDiff (hβ_open B hB) (N_n n)
      (hlam_K₀.2.1.symm ▸ hβ_front B hB 0)
      ((hlam_K₀.2.2 (N_n n)).symm ▸ hβ_front B hB (N_n n + 1))]
    have hterm_le_Φ :
        c_n n * (lam_ext : Measure Ω) (openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n)) ≤
          Φ lam_ext :=
      le_tsum
        (fun k ↦ c_n k * (lam_ext : Measure Ω) (openSymmDiff (bSeq (pairEquiv k).1).1 (N_n k)))
        n
    have hΦ_lt_one : Φ lam_ext < 1 := (hlam_min.2.trans_le hm₀_le_bar).trans_lt hΦ_bar_lt
    have hprod_lt : c_n n * (lam_ext : Measure Ω) (openSymmDiff B (N_n n)) < 1 := by
      have hrew : openSymmDiff (bSeq (pairEquiv n).1).1 (N_n n) = openSymmDiff B (N_n n) := by
        rw [hpair, hBk]
      rw [← hrew]
      exact hterm_le_Φ.trans_lt hΦ_lt_one
    have hcn_eq : c_n n = ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) := by
      simp [c_n, hpair]
    rw [hcn_eq] at hprod_lt
    have h2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have h2_top : ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv_lt : (lam_ext : Measure Ω) (openSymmDiff B (N_n n)) <
        1 / ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl h2_pos.ne') (Or.inl h2_top)).mpr
        (by simpa [mul_comm] using hprod_lt)
    have hinv_eq : 1 / ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) = ENNReal.ofReal (2⁻¹ ^ (j + 2)) := by
      rw [one_div, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow]
    rwa [hinv_eq] at hdiv_lt
  exact ⟨μ, (lam_ext : Measure Ω).map Prod.snd, hx,
    snd_mem_ergodicCountableJoinings hlam_K₀.1 herg_lam hlam_K₀.2.2,
    isModZeroFactor_of_basis_approx hlam_K₀.2.1 hβ_basis hβ_count hlam_approx⟩

end MainJoiningTheorem

end Papers.arxiv_2510_26572
