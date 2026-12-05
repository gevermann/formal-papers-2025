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

public import PaperLib.Dynamics.Ergodic.LindenstraussErgodic
public import Papers.arxiv_2510_26572.FactorAndJoinings

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Identification of $\overline{D}_{B,\mathcal{F}}$ and $\bar{\rho}$ on Ergodic Measures

Formalization of Section 3.2 of `arXiv:2510.26572` (Sejal Babel, Martha Łącka, and Marcel Mroczek,
*Generic Points in a Characteristic Class for Amenable Group Actions Are Closed in the Besicovitch
Pseudometric*), establishing the coincidence of Ornstein's $\bar{\rho}$ metric with the
Besicovitch-induced distance $\overline{D}_{B,\mathcal{F}}$ on ergodic $G$-invariant probability
measures along any two-sided tempered Følner sequence $\mathcal{F}$.

## Main declarations

- **Lemma 3.7 (`\label{lem:inJ}`)**: `mem_binaryJoinings_of_mem_omegaHat_prod` — any
  quasigeneric measure $\lambda \in \hat{\omega}_{\mathcal{F}}(x, z)$ of generic points
  $x \in \mathrm{Gen}_{\mathcal{F}}(\mu)$ and $z \in \mathrm{Gen}_{\mathcal{F}}(\nu)$ belongs to
  $J(\mu, \nu)$.
- **Theorem 3.12 (`\label{nowy}`) & Remark 3.13**: `rhoBar_le_liminf_folner_dist` and
  `rhoBar_le_besicovitchDist` — for any Følner sequence $\mathcal{F}$ and generic points
  $x \in \mathrm{Gen}_{\mathcal{F}}(\mu)$, $z \in \mathrm{Gen}_{\mathcal{F}}(\nu)$, we have
  $\bar{\rho}(\mu, \nu) \le \liminf_{n \to \infty} |F_n|^{-1} \sum_{f \in F_n} d(fx, fz) \le
  D_{B,\mathcal{F}}(x, z)$.
- **Pointwise ergodic genericity & two-sided invariance**: `ae_mem_gen_of_ergodicSMul`,
  `gen_nonempty_of_ergodicSMul`, `besicovitchDist_smul`, `mem_gen_smul_iff`, and
  `besicovitchMeasureDist_smul`.
- **Lemma 3.10 (`\label{lem:constant}`), Definition 3.11 (`\label{metr}`), Theorem 3.14
  (`\label{follows}`), and Corollary 3.15**: `besicovitchMeasureDist_ae_const`, `rhoBarFolner`,
  `rhoBarFolner_eq_rhoBar`, and `exists_mem_gen_besicovitchDist_lt_of_rhoBar_lt`.

## Source correspondence

- `amenable.tex` (`arXiv:2510.26572`, Section 3.2):
  - Lemma 3.7 (`\label{lem:inJ}`): `mem_binaryJoinings_of_mem_omegaHat_prod`.
  - Definition 3.9 & Lemma 3.10 (`\label{lem:constant}`): `besicovitchMeasureDist_smul`,
    `besicovitchMeasureDist_ae_const`.
  - Definition 3.11 (`\label{metr}`): `rhoBarFolner`.
  - Theorem 3.12 (`\label{nowy}`) & Remark 3.13: `rhoBar_le_liminf_folner_dist`,
    `rhoBar_le_besicovitchDist`.
  - Theorem 3.14 (`\label{follows}`): `rhoBarFolner_eq_rhoBar`.
  - Corollary 3.15: `exists_mem_gen_besicovitchDist_lt_of_rhoBar_lt`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

/-! ### 1. Quasigeneric measures of generic pairs are joinings (Lemma 3.7) -/

section QuasigenericJoinings

variable {G X : Type*} [Group G] [MulAction G X]

private lemma empiricalMeasure_map_fst [MeasurableSpace X]
    {F : ℕ → Finset G} {n : ℕ} (hF : (F n).Nonempty) (x z : X) :
    (empiricalMeasure G (X × X) F n (x, z)).map (Prod.fst : X × X → X) =
      empiricalMeasure G X F n x := by
  classical
  apply Subtype.ext
  change Measure.map (Prod.fst : X × X → X)
      (empiricalMeasure G (X × X) F n (x, z) : Measure (X × X)) =
    (empiricalMeasure G X F n x : Measure X)
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    toMeasure_empiricalMeasure_of_nonempty hF (x, z),
    toMeasure_empiricalMeasure_of_nonempty hF x,
    smul_apply, smul_apply]
  congr 1
  induction F n using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, add_apply, ih,
      Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs]
    rfl

private lemma empiricalMeasure_map_snd [MeasurableSpace X]
    {F : ℕ → Finset G} {n : ℕ} (hF : (F n).Nonempty) (x z : X) :
    (empiricalMeasure G (X × X) F n (x, z)).map (Prod.snd : X × X → X) =
      empiricalMeasure G X F n z := by
  classical
  apply Subtype.ext
  change Measure.map (Prod.snd : X × X → X)
      (empiricalMeasure G (X × X) F n (x, z) : Measure (X × X)) =
    (empiricalMeasure G X F n z : Measure X)
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    toMeasure_empiricalMeasure_of_nonempty hF (x, z),
    toMeasure_empiricalMeasure_of_nonempty hF z,
    smul_apply, smul_apply]
  congr 1
  induction F n using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, add_apply, ih,
      Measure.dirac_apply' _ (hs.preimage measurable_snd), Measure.dirac_apply' _ hs]
    rfl

/-- **Lemma 3.7 (`\label{lem:inJ}`)**: If `F` is a left Følner sequence, `x ∈ Gen G X F μ`,
`z ∈ Gen G X F ν`, and `lam ∈ omegaHat G (X × X) F (x, z)`, then `lam` is a binary joining of `μ`
and `ν`. -/
theorem mem_binaryJoinings_of_mem_omegaHat_prod [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {μ ν : ProbabilityMeasure X} {x z : X}
    (hx : x ∈ Gen G X F μ) (hz : z ∈ Gen G X F ν)
    {lam : ProbabilityMeasure (X × X)} (hlam : lam ∈ omegaHat G (X × X) F (x, z)) :
    (lam : Measure (X × X)) ∈ BinaryJoinings G X X (μ : Measure X) (ν : Measure X) := by
  obtain ⟨φ, hφ, hlim⟩ := hlam
  have hinv : SMulInvariantMeasure G (X × X) (lam : Measure (X × X)) :=
    smulInvariantMeasure_of_mem_omegaHat hF ⟨φ, hφ, hlim⟩
  have hfst_lim1 : Tendsto (fun n ↦ (empiricalMeasure G (X × X) F (φ n) (x, z)).map Prod.fst)
      atTop (𝓝 (lam.map Prod.fst)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
  have hfst_lim2 : Tendsto (fun n ↦ (empiricalMeasure G (X × X) F (φ n) (x, z)).map Prod.fst)
      atTop (𝓝 μ) := by
    have heq : (fun n ↦ (empiricalMeasure G (X × X) F (φ n) (x, z)).map Prod.fst) =
        fun n ↦ empiricalMeasure G X F (φ n) x :=
      funext fun n ↦ empiricalMeasure_map_fst (hF.1 (φ n)) x z
    rw [heq]
    exact hx.comp hφ.tendsto_atTop
  have hsnd_lim1 : Tendsto (fun n ↦ (empiricalMeasure G (X × X) F (φ n) (x, z)).map Prod.snd)
      atTop (𝓝 (lam.map Prod.snd)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_snd
  have hsnd_lim2 : Tendsto (fun n ↦ (empiricalMeasure G (X × X) F (φ n) (x, z)).map Prod.snd)
      atTop (𝓝 ν) := by
    have heq : (fun n ↦ (empiricalMeasure G (X × X) F (φ n) (x, z)).map Prod.snd) =
        fun n ↦ empiricalMeasure G X F (φ n) z :=
      funext fun n ↦ empiricalMeasure_map_snd (hF.1 (φ n)) x z
    rw [heq]
    exact hz.comp hφ.tendsto_atTop
  refine ⟨lam.prop, hinv, ?_, ?_⟩
  · exact congrArg (Subtype.val : ProbabilityMeasure X → Measure X)
      (tendsto_nhds_unique (X := ProbabilityMeasure X) hfst_lim1 hfst_lim2)
  · exact congrArg (Subtype.val : ProbabilityMeasure X → Measure X)
      (tendsto_nhds_unique (X := ProbabilityMeasure X) hsnd_lim1 hsnd_lim2)

end QuasigenericJoinings

/-! ### 2. Lower bound $\bar{\rho}(\mu, \nu) \le D_{B,\mathcal{F}}(x, z)$ (Thm. 3.12 & Rem. 3.13) -/

section RhoBarLowerBound

variable {G X : Type*} [Group G] [MulAction G X]

private lemma exists_dist_bound {Y : Type*} [PseudoMetricSpace Y] [BoundedSpace Y] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : Y, dist x y ≤ D := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp
    (Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace Y))
  exact ⟨max C 0, le_max_right _ _, fun x y ↦
    (hC (Set.mem_univ x) (Set.mem_univ y)).trans (le_max_left _ _)⟩

private lemma folner_avg_dist_le {H Y : Type*} [Group H] [PseudoMetricSpace Y] [MulAction H Y]
    {F : ℕ → Finset H} (hF : ∀ n, (F n).Nonempty) {D : ℝ}
    (hD : ∀ a b : Y, dist a b ≤ D) (x z : Y) (n : ℕ) :
    ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z) ≤ D := by
  have hsum : ∑ f ∈ F n, dist (f • x) (f • z) ≤ ((F n).card : ℝ) * D := by
    calc ∑ f ∈ F n, dist (f • x) (f • z)
        ≤ ∑ _f ∈ F n, D := Finset.sum_le_sum fun f _ ↦ hD (f • x) (f • z)
      _ = ((F n).card : ℝ) * D := by simp
  calc ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)
      ≤ ((F n).card : ℝ)⁻¹ * (((F n).card : ℝ) * D) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ D := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hF n).card_pos.ne'), one_mul]

private lemma exists_subseq_tendsto_liminf_of_bdd {a : ℕ → ℝ} {C : ℝ}
    (hnonneg : ∀ n, 0 ≤ a n) (hbdd : ∀ n, a n ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ a (φ n)) atTop (𝓝 (Filter.liminf a atTop)) := by
  let L := Filter.liminf a atTop
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop a :=
    isCoboundedUnder_ge_of_le atTop hbdd
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hnonneg)⟩
  have hfreq : ∀ k m : ℕ, ∃ n : ℕ, m < n ∧ |a n - L| < 1 / ((k : ℝ) + 1) := by
    intro k m
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hf1 : ∀ᶠ n in atTop, m < n := eventually_gt_atTop m
    have hf2 : ∃ᶠ n in atTop, a n < L + 1 / ((k : ℝ) + 1) :=
      frequently_lt_of_liminf_lt hcobdd_ge (lt_add_of_pos_right L hε)
    have hf3 : ∀ᶠ n in atTop, L - 1 / ((k : ℝ) + 1) < a n :=
      eventually_lt_of_lt_liminf (sub_lt_self L hε) hbdd_ge
    obtain ⟨n, ⟨h1, h3⟩, h2⟩ := ((hf1.and hf3).and_frequently hf2).exists
    exact ⟨n, h1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0 0)) fun k prev ↦
    Classical.choose (hfreq (k + 1) prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hfreq (k + 1) (φ k))).1
  have hφ_abs : ∀ k, |a (φ k) - L| < 1 / ((k : ℝ) + 1)
    | 0 => (Classical.choose_spec (hfreq 0 0)).2
    | k + 1 => (Classical.choose_spec (hfreq (k + 1) (φ k))).2
  refine ⟨φ, hφ_mono, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hφ_abs k).le) ?_
  have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [one_div] using hzero

/-- **Remark 3.13 (Strengthened Theorem 3.12)**: For any left Følner sequence `F` and generic
points `x ∈ Gen G X F μ`, `z ∈ Gen G X F ν`, `rhoBar G X μ ν` is bounded above by the lower
asymptotic Følner distance `liminf_{n → ∞} |F n|⁻¹ ∑_{f ∈ F n} dist (f • x) (f • z)`. -/
theorem rhoBar_le_liminf_folner_dist [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {μ ν : ProbabilityMeasure X} {x z : X}
    (hx : x ∈ Gen G X F μ) (hz : z ∈ Gen G X F ν) :
    rhoBar G X (μ : Measure X) (ν : Measure X) ≤
      Filter.liminf (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)) atTop := by
  let a : ℕ → ℝ := fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)
  obtain ⟨D, _, hD⟩ := exists_dist_bound (Y := X)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have ha_bdd : ∀ n, a n ≤ D := fun n ↦ folner_avg_dist_le hF.1 hD x z n
  obtain ⟨φ, hφ, hφ_lim⟩ := exists_subseq_tendsto_liminf_of_bdd ha_nonneg ha_bdd
  obtain ⟨lam, _, ψ, hψ, hlam_lim⟩ :=
    (@isCompact_univ (ProbabilityMeasure (X × X)) _ _).tendsto_subseq
      (x := fun n ↦ empiricalMeasure G (X × X) F (φ n) (x, z))
      (fun _ ↦ trivial)
  have hlam_omega : lam ∈ omegaHat G (X × X) F (x, z) := ⟨φ ∘ ψ, hφ.comp hψ, hlam_lim⟩
  have hlam_join := mem_binaryJoinings_of_mem_omegaHat_prod hF hx hz hlam_omega
  let dCont : X × X →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : X × X ↦ dist p.1 p.2, continuous_fst.dist continuous_snd⟩
  have hint_lim : Tendsto (fun n ↦ a (φ (ψ n))) atTop
      (𝓝 (∫ p, dist p.1 p.2 ∂(lam : Measure (X × X)))) := by
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlam_lim) dCont
    have heq : (fun i ↦ ∫ ω, dCont ω ∂(((fun n ↦ empiricalMeasure G (X × X) F (φ n) (x, z)) ∘ ψ) i :
          Measure (X × X))) = fun n ↦ a (φ (ψ n)) := by
      ext n
      rw [Function.comp_apply,
        integral_empiricalMeasure (hF.1 (φ (ψ n))) (x, z) (fun p : X × X ↦ dCont p)]
      rfl
    rw [heq] at h1
    exact h1
  have hint_eq : ∫ p, dist p.1 p.2 ∂(lam : Measure (X × X)) = Filter.liminf a atTop :=
    tendsto_nhds_unique hint_lim (hφ_lim.comp hψ.tendsto_atTop)
  rw [← hint_eq]
  exact rhoBar_le_integral_of_mem_binaryJoinings hlam_join

/-- **Theorem 3.12 (`\label{nowy}`)**: For any left Følner sequence `F` (not necessarily two-sided
or tempered) and generic points `x ∈ Gen G X F μ`, `z ∈ Gen G X F ν`, we have
`rhoBar G X (μ : Measure X) (ν : Measure X) ≤ besicovitchDist F x z`. -/
theorem rhoBar_le_besicovitchDist [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {μ ν : ProbabilityMeasure X} {x z : X}
    (hx : x ∈ Gen G X F μ) (hz : z ∈ Gen G X F ν) :
    rhoBar G X (μ : Measure X) (ν : Measure X) ≤ besicovitchDist F x z := by
  let a : ℕ → ℝ := fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)
  obtain ⟨D, _, hD⟩ := exists_dist_bound (Y := X)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have ha_bdd : ∀ n, a n ≤ D := fun n ↦ folner_avg_dist_le hF.1 hD x z n
  refine (rhoBar_le_liminf_folner_dist hF hx hz).trans ?_
  rw [besicovitchDist_def, besicovitchSeqDist_def]
  exact Filter.liminf_le_limsup
    (h := isBoundedUnder_of_eventually_le (Eventually.of_forall ha_bdd))
    (h' := ⟨0, eventually_map.mpr (Eventually.of_forall ha_nonneg)⟩)

end RhoBarLowerBound

/-! ### 3. Pointwise ergodic genericity and two-sided Følner invariance -/

section PointwiseGenericAndTwoSided

variable {G X : Type*} [Group G] [MulAction G X]

/-- By Lindenstrauss's pointwise ergodic theorem and separability of `C(X, ℝ)`, for any ergodic
`G`-invariant probability measure `μ` on a compact metric space `X` and any tempered left Følner
sequence `F`, `μ`-almost every point `x : X` is generic for `μ` along `F`. -/
theorem ae_mem_gen_of_ergodicSMul [Countable G] [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hF_left : IsLeftFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    (μ : ProbabilityMeasure X) [ErgodicSMul G X (μ : Measure X)] :
    ∀ᵐ x ∂(μ : Measure X), x ∈ Gen G X F μ := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace G := ⟨borel_eq_top_of_discrete.symm⟩
  have _ : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  have _ : MeasurableSMul₂ G X :=
    ⟨fun s hs ↦ by
      have hpre : (Function.uncurry fun (x1 : G) (x2 : X) ↦ x1 • x2) ⁻¹' s =
          ⋃ g : G, ({g} : Set G) ×ˢ ((g • ·) ⁻¹' s) := by
        ext ⟨g, x⟩
        simp
      rw [hpre]
      exact MeasurableSet.iUnion fun g ↦
        MeasurableSet.prod trivial ((continuous_const_smul g).measurable hs)⟩
  have hF_comp : MeasureTheory.IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)) :=
    hF_left.isCompactLeftFolnerSeq
  have hT_comp : MeasureTheory.IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)) :=
    hF_temp.isTemperedSeq
  obtain ⟨fSeq, hfSeq_dense⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  have hae_all : ∀ᵐ x ∂(μ : Measure X), ∀ k : ℕ,
      Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x)) atTop
        (𝓝 (∫ y, fSeq k y ∂(μ : Measure X))) := by
    rw [ae_all_iff]
    intro k
    have hint_k : Integrable (fSeq k) (μ : Measure X) :=
      (fSeq k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact MeasureTheory.tendsto_folnerAverage_count_ae_of_ergodicSMul_prob hF_comp hT_comp hint_k
  filter_upwards [hae_all] with x hxk
  rw [mem_gen_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨_, hk_dist, ⟨k, rfl⟩⟩ := hfSeq_dense.inter_open_nonempty
    (Metric.ball f.toContinuousMap (ε / 3)) Metric.isOpen_ball (Metric.nonempty_ball.mpr hε3)
  rw [Metric.mem_ball, dist_comm] at hk_dist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hxk k) (ε / 3) hε3
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [integral_empiricalMeasure (hF_left.1 n) x (fun y ↦ f y)]
  have hdiff1 : |((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x) -
      ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x)| ≤ ‖f.toContinuousMap - fSeq k‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_le : |∑ g ∈ F n, (f (g • x) - fSeq k (g • x))| ≤
        ((F n).card : ℝ) * ‖f.toContinuousMap - fSeq k‖ := by
      calc |∑ g ∈ F n, (f (g • x) - fSeq k (g • x))|
          ≤ ∑ g ∈ F n, |f (g • x) - fSeq k (g • x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _g ∈ F n, ‖f.toContinuousMap - fSeq k‖ :=
            Finset.sum_le_sum fun g _ ↦ (f.toContinuousMap - fSeq k).norm_coe_le_norm (g • x)
        _ = ((F n).card : ℝ) * ‖f.toContinuousMap - fSeq k‖ := by simp
    calc ((F n).card : ℝ)⁻¹ * |∑ g ∈ F n, (f (g • x) - fSeq k (g • x))|
        ≤ ((F n).card : ℝ)⁻¹ * (((F n).card : ℝ) * ‖f.toContinuousMap - fSeq k‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ‖f.toContinuousMap - fSeq k‖ := by
          rw [← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hF_left.1 n).card_pos.ne'), one_mul]
  have hdiff3 : |∫ y, fSeq k y ∂(μ : Measure X) - ∫ y, f y ∂(μ : Measure X)| ≤
      ‖f.toContinuousMap - fSeq k‖ := by
    have hf_int : Integrable (fun y ↦ f y) (μ : Measure X) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfk_int : Integrable (fSeq k) (μ : Measure X) :=
      (fSeq k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [abs_sub_comm, ← integral_sub hf_int hfk_int]
    calc |∫ y, (f y - fSeq k y) ∂(μ : Measure X)|
        ≤ ∫ y, |f y - fSeq k y| ∂(μ : Measure X) := abs_integral_le_integral_abs
      _ ≤ ∫ _y : X, ‖f.toContinuousMap - fSeq k‖ ∂(μ : Measure X) :=
          integral_mono (hf_int.sub hfk_int).abs (integrable_const _) fun y ↦
            (f.toContinuousMap - fSeq k).norm_coe_le_norm y
      _ = ‖f.toContinuousMap - fSeq k‖ := by simp
  have h1_lt : |((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x) -
      ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x)| < ε / 3 :=
    hdiff1.trans_lt (by simpa [dist_eq_norm] using hk_dist)
  have h2_lt : |((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x) -
      ∫ y, fSeq k y ∂(μ : Measure X)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  have h3_lt : |∫ y, fSeq k y ∂(μ : Measure X) - ∫ y, f y ∂(μ : Measure X)| < ε / 3 :=
    hdiff3.trans_lt (by simpa [dist_eq_norm] using hk_dist)
  rw [Real.dist_eq]
  have htri : |((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x) - ∫ y, f y ∂(μ : Measure X)| ≤
      |((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x) -
        ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x)| +
      (|((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x) -
        ∫ y, fSeq k y ∂(μ : Measure X)| +
      |∫ y, fSeq k y ∂(μ : Measure X) - ∫ y, f y ∂(μ : Measure X)|) := by
    calc |((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x) - ∫ y, f y ∂(μ : Measure X)|
        = |(((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x) -
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x)) +
          ((((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, fSeq k (g • x) -
            ∫ y, fSeq k y ∂(μ : Measure X)) +
          (∫ y, fSeq k y ∂(μ : Measure X) - ∫ y, f y ∂(μ : Measure X)))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
  linarith

/-- For any ergodic `G`-invariant probability measure `μ` on a compact metric space `X` and any
tempered left Følner sequence `F`, the set of generic points `Gen G X F μ` is nonempty. -/
theorem gen_nonempty_of_ergodicSMul [Countable G] [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hF_left : IsLeftFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    (μ : ProbabilityMeasure X) [ErgodicSMul G X (μ : Measure X)] :
    (Gen G X F μ).Nonempty :=
  (ae_mem_gen_of_ergodicSMul hF_left hF_temp μ).exists

private lemma tendsto_right_shift_avg_sub [DecidableEq G]
    {F : ℕ → Finset G} (hF : IsRightFolnerSeq F) (g : G) (φ : G → ℝ) {B : ℝ}
    (hφ_bdd : ∀ h : G, |φ h| ≤ B) :
    Tendsto (fun n ↦
      ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, φ (f * g) - ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, φ f)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ ((symmDiff (F n * {g}) (F n)).card : ℝ) / ((F n).card : ℝ) * B)
    (fun n ↦ ?_) ?_
  · have hsum_mul : ∑ f ∈ F n, φ (f * g) = ∑ h ∈ F n * {g}, φ h := by
      have hmul_eq : F n * ({g} : Finset G) = (F n).image (fun f : G ↦ f * g) := by
        ext h
        simp only [Finset.mem_mul, Finset.mem_singleton, Finset.mem_image]
        exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦ ⟨y, hy, hz ▸ hyz⟩,
          fun ⟨y, hy, hyh⟩ ↦ ⟨y, hy, g, rfl, hyh⟩⟩
      rw [hmul_eq, Finset.sum_image (fun a _ b _ hab ↦ mul_right_cancel hab)]
    rw [hsum_mul, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    set A : Finset G := F n * {g}
    set S : Finset G := F n
    have hdiff_sum : (∑ h ∈ A, φ h) - ∑ h ∈ S, φ h =
        (∑ h ∈ A \ S, φ h) - ∑ h ∈ S \ A, φ h := by
      have h1 := Finset.sum_sdiff (f := φ) (Finset.inter_subset_left (s₁ := A) (s₂ := S))
      have h2 := Finset.sum_sdiff (f := φ) (Finset.inter_subset_right (s₁ := A) (s₂ := S))
      rw [Finset.sdiff_inter_self_left] at h1
      rw [Finset.sdiff_inter_self_right] at h2
      linarith
    rw [hdiff_sum]
    have hdisj : Disjoint (A \ S) (S \ A) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hnorm_sum : ‖(∑ h ∈ A \ S, φ h) - ∑ h ∈ S \ A, φ h‖ ≤ ((symmDiff A S).card : ℝ) * B := by
      have hb1 : ‖∑ h ∈ A \ S, φ h‖ ≤ ((A \ S).card : ℝ) * B := by
        calc ‖∑ h ∈ A \ S, φ h‖
            ≤ ∑ h ∈ A \ S, ‖φ h‖ := norm_sum_le _ _
          _ ≤ ∑ _h ∈ A \ S, B :=
              Finset.sum_le_sum fun h _ ↦ by simpa [Real.norm_eq_abs] using hφ_bdd h
          _ = ((A \ S).card : ℝ) * B := by simp
      have hb2 : ‖∑ h ∈ S \ A, φ h‖ ≤ ((S \ A).card : ℝ) * B := by
        calc ‖∑ h ∈ S \ A, φ h‖
            ≤ ∑ h ∈ S \ A, ‖φ h‖ := norm_sum_le _ _
          _ ≤ ∑ _h ∈ S \ A, B :=
              Finset.sum_le_sum fun h _ ↦ by simpa [Real.norm_eq_abs] using hφ_bdd h
          _ = ((S \ A).card : ℝ) * B := by simp
      calc ‖(∑ h ∈ A \ S, φ h) - ∑ h ∈ S \ A, φ h‖
          ≤ ‖∑ h ∈ A \ S, φ h‖ + ‖∑ h ∈ S \ A, φ h‖ := norm_sub_le _ _
        _ ≤ ((A \ S).card : ℝ) * B + ((S \ A).card : ℝ) * B := add_le_add hb1 hb2
        _ = ((A \ S ∪ S \ A).card : ℝ) * B := by
            rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_mul]
        _ = ((symmDiff A S).card : ℝ) * B := by rw [symmDiff_def]
    calc ((F n).card : ℝ)⁻¹ * ‖(∑ h ∈ A \ S, φ h) - ∑ h ∈ S \ A, φ h‖
        ≤ ((F n).card : ℝ)⁻¹ * (((symmDiff A S).card : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((symmDiff A S).card : ℝ) / ((F n).card : ℝ) * B := by ring
  · have hlim : Tendsto
        (fun n ↦ ((symmDiff (F n * {g}) (F n)).card : ℝ) / ((F n).card : ℝ) * B)
        atTop (𝓝 (0 * B)) :=
      (hF.2 g).mul_const B
    rwa [zero_mul] at hlim

/-- Along a right Følner sequence `F` on a bounded metric space `X`, the Besicovitch pseudometric
is invariant under diagonal translation `(x, z) ↦ (g • x, g • z)`. -/
theorem besicovitchDist_smul [DecidableEq G] [PseudoMetricSpace X] [BoundedSpace X]
    {F : ℕ → Finset G} (hF : IsRightFolnerSeq F) (g : G) (x z : X) :
    besicovitchDist F (g • x) (g • z) = besicovitchDist F x z := by
  obtain ⟨D, _, hD⟩ := exists_dist_bound (Y := X)
  have hb : ∀ h : G, |dist (h • x) (h • z)| ≤ D := fun h ↦ by
    rw [abs_of_nonneg dist_nonneg]
    exact hD (h • x) (h • z)
  have hdiff := tendsto_right_shift_avg_sub hF g (fun h ↦ dist (h • x) (h • z)) hb
  have hbdd1 : ∀ n : ℕ, ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z) ≤ D :=
    fun n ↦ folner_avg_dist_le hF.1 hD x z n
  have hbdd2 : ∀ n : ℕ,
      ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z) ≤ D := fun n ↦ by
    have hrew : ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z) =
        ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • (g • x)) (f • (g • z)) := by
      simp only [mul_smul]
    rw [hrew]
    exact folner_avg_dist_le hF.1 hD (g • x) (g • z) n
  have hsmul_eq : (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • (g • x)) (f • (g • z))) =
      fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z) := by
    ext n
    simp only [mul_smul]
  have hlim_eq :
      Filter.limsup (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z))
        atTop =
      Filter.limsup (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)) atTop := by
    refine le_antisymm ?_ ?_
    · have hrew : (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z)) =
          fun n ↦ (((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)) +
            (((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z) -
              ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)) := by
        ext n; ring
      rw [hrew]
      have hle := limsup_add_le
        ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))⟩
        (isBoundedUnder_of_eventually_le (Eventually.of_forall hbdd1))
        (isCoboundedUnder_le_of_le atTop (x := -D) fun n ↦ by
          have h1 : 0 ≤ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z) :=
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
          linarith [hbdd1 n])
        hdiff.isBoundedUnder_le
      rwa [hdiff.limsup_eq, add_zero] at hle
    · have hrew : (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z)) =
          fun n ↦ (((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z)) +
            (-(((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z) -
              ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z))) := by
        ext n; ring
      rw [hrew]
      have hle := limsup_add_le
        ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))⟩
        (isBoundedUnder_of_eventually_le (Eventually.of_forall hbdd2))
        (isCoboundedUnder_le_of_le atTop (x := -D) fun n ↦ by
          have h1 : 0 ≤ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z) :=
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
          linarith [hbdd2 n])
        hdiff.neg.isBoundedUnder_le
      have hneg0 : Tendsto (fun n ↦
          -(((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist ((f * g) • x) ((f * g) • z) -
            ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dist (f • x) (f • z))) atTop (𝓝 0) := by
        simpa using hdiff.neg
      rwa [hneg0.limsup_eq, add_zero] at hle
  rw [besicovitchDist_def, besicovitchSeqDist_def, hsmul_eq, hlim_eq,
    ← besicovitchSeqDist_def, ← besicovitchDist_def]

/-- Along a right Følner sequence `F` on a compact metric space `X`, the set of generic points
`Gen G X F ν` is invariant under the `G`-action. -/
theorem mem_gen_smul_iff [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : ℕ → Finset G} (hF : IsRightFolnerSeq F)
    (g : G) (z : X) (ν : ProbabilityMeasure X) :
    g • z ∈ Gen G X F ν ↔ z ∈ Gen G X F ν := by
  have hfwd : ∀ (h : G) (w : X), w ∈ Gen G X F ν → h • w ∈ Gen G X F ν := by
    intro h w hw
    rw [mem_gen_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hw ⊢
    intro φ
    have hdiff := tendsto_right_shift_avg_sub hF h (fun k ↦ φ (k • w))
      (fun k ↦ by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm (k • w))
    have heq : (fun n ↦ ∫ y, φ y ∂(empiricalMeasure G X F n (h • w) : Measure X)) =
        fun n ↦ (((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, φ ((f * h) • w) -
          ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, φ (f • w)) +
          ∫ y, φ y ∂(empiricalMeasure G X F n w : Measure X) := by
      ext n
      rw [integral_empiricalMeasure (hF.1 n) (h • w) (fun y ↦ φ y),
        integral_empiricalMeasure (hF.1 n) w (fun y ↦ φ y)]
      simp only [mul_smul]
      ring
    rw [heq]
    simpa using hdiff.add (hw φ)
  refine ⟨fun hgz ↦ ?_, hfwd g z⟩
  simpa using hfwd g⁻¹ (g • z) hgz

/-- Along a two-sided Følner sequence `F` on a compact metric space `X`, the point-to-measure
Besicovitch distance `besicovitchMeasureDist F x ν` is `G`-invariant in `x`. -/
theorem besicovitchMeasureDist_smul [DecidableEq G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : ℕ → Finset G} (hF : IsTwoSidedFolnerSeq F)
    (g : G) (x : X) (ν : ProbabilityMeasure X) :
    besicovitchMeasureDist F (g • x) ν = besicovitchMeasureDist F x ν := by
  have himg : (fun w : X ↦ besicovitchDist F (g • x) w) '' Gen G X F ν =
      (fun z : X ↦ besicovitchDist F x z) '' Gen G X F ν := by
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨g⁻¹ • w, (mem_gen_smul_iff hF.2 g⁻¹ w ν).mpr hw, ?_⟩
      calc besicovitchDist F x (g⁻¹ • w)
          = besicovitchDist F (g • x) (g • (g⁻¹ • w)) :=
            (besicovitchDist_smul hF.2 g x (g⁻¹ • w)).symm
        _ = besicovitchDist F (g • x) w := by simp
    · rintro ⟨z, hz, rfl⟩
      exact ⟨g • z, (mem_gen_smul_iff hF.2 g z ν).mpr hz, besicovitchDist_smul hF.2 g x z⟩
  rw [besicovitchMeasureDist_def, besicovitchMeasureDist_def, himg]

end PointwiseGenericAndTwoSided

/-! ### 4. Equivalence of $\overline{D}_{B,\mathcal{F}}$ and $\bar{\rho}$ on ergodic measures -/

section RhoBarFolnerEquivalence

variable {G X : Type*} [Group G] [Countable G] [DecidableEq G]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- Along any tempered two-sided Følner sequence `F` and for any ergodic `G`-invariant probability
measures `μ` and `ν`, for `μ`-almost every `x : X` we have `x ∈ Gen G X F μ` and
`besicovitchMeasureDist F x ν = rhoBar G X (μ : Measure X) (ν : Measure X)`. -/
theorem ae_besicovitchMeasureDist_eq_rhoBar
    {F : ℕ → Finset G} (hF_two : IsTwoSidedFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    (μ ν : ErgodicProbMeasure G X) :
    ∀ᵐ x ∂(μ : Measure X),
      x ∈ Gen G X F μ ∧
        besicovitchMeasureDist F x ν = rhoBar G X (μ : Measure X) (ν : Measure X) := by
  obtain ⟨lam, hlam_join, herg_lam, hlam_int⟩ :=
    exists_ergodic_mem_binaryJoinings_integral_dist_eq_rhoBar (G := G)
      (μ : Measure X) (ν : Measure X)
  have hprob_lam : IsProbabilityMeasure lam := hlam_join.1
  let lamP : ProbabilityMeasure (X × X) := ⟨lam, hprob_lam⟩
  have _ : ErgodicSMul G (X × X) (lamP : Measure (X × X)) := herg_lam
  have hae_gen_prod : ∀ᵐ p ∂lam, p ∈ Gen G (X × X) F lamP :=
    ae_mem_gen_of_ergodicSMul hF_two.1 hF_temp lamP
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace G := ⟨borel_eq_top_of_discrete.symm⟩
  have _ : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  have _ : MeasurableSMul₂ G (X × X) :=
    ⟨fun s hs ↦ by
      have hpre : (Function.uncurry fun (x1 : G) (x2 : X × X) ↦ x1 • x2) ⁻¹' s =
          ⋃ g : G, ({g} : Set G) ×ˢ ((g • ·) ⁻¹' s) := by
        ext ⟨g, p⟩
        simp
      rw [hpre]
      exact MeasurableSet.iUnion fun g ↦
        MeasurableSet.prod trivial ((continuous_const_smul g).measurable hs)⟩
  let dCont : C(X × X, ℝ) := ⟨fun p ↦ dist p.1 p.2, continuous_fst.dist continuous_snd⟩
  have hd_int : Integrable dCont lam :=
    dCont.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae_avg : ∀ᵐ p ∂lam,
      Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, dCont (f • p)) atTop
        (𝓝 (∫ q, dCont q ∂lam)) :=
    MeasureTheory.tendsto_folnerAverage_count_ae_of_ergodicSMul_prob
      hF_two.1.isCompactLeftFolnerSeq hF_temp.isTemperedSeq hd_int
  have hae_good : ∀ᵐ p ∂lam,
      p.1 ∈ Gen G X F μ ∧
        besicovitchMeasureDist F p.1 ν = rhoBar G X (μ : Measure X) (ν : Measure X) := by
    filter_upwards [hae_gen_prod, hae_avg] with p hp_gen hp_avg
    have hp1_gen : p.1 ∈ Gen G X F μ := by
      have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp_gen continuous_fst
      have heq : (fun n ↦ (empiricalMeasure G (X × X) F n p).map Prod.fst) =
          fun n ↦ empiricalMeasure G X F n p.1 :=
        funext fun n ↦ empiricalMeasure_map_fst (hF_two.1.1 n) p.1 p.2
      have hfst_p : lamP.map Prod.fst = μ := Subtype.ext hlam_join.2.2.1
      rwa [heq, hfst_p] at h1
    have hp2_gen : p.2 ∈ Gen G X F ν := by
      have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp_gen continuous_snd
      have heq : (fun n ↦ (empiricalMeasure G (X × X) F n p).map Prod.snd) =
          fun n ↦ empiricalMeasure G X F n p.2 :=
        funext fun n ↦ empiricalMeasure_map_snd (hF_two.1.1 n) p.1 p.2
      have hsnd_p : lamP.map Prod.snd = ν := Subtype.ext hlam_join.2.2.2
      rwa [heq, hsnd_p] at h2
    have hdist_eq : besicovitchDist F p.1 p.2 = rhoBar G X (μ : Measure X) (ν : Measure X) := by
      rw [besicovitchDist_def, besicovitchSeqDist_def, ← hlam_int]
      exact hp_avg.limsup_eq
    refine ⟨hp1_gen, le_antisymm ?_ ?_⟩
    · calc besicovitchMeasureDist F p.1 ν
          ≤ besicovitchDist F p.1 p.2 := besicovitchMeasureDist_le_of_mem_gen hp2_gen
        _ = rhoBar G X (μ : Measure X) (ν : Measure X) := hdist_eq
    · refine le_csInf (Set.Nonempty.image _ ⟨p.2, hp2_gen⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact rhoBar_le_besicovitchDist hF_two.1 hp1_gen hz
  have hX_ne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hu := measure_univ (μ := (μ : Measure X))
    simp [Set.univ_eq_empty_iff.mpr hemp] at hu
  obtain ⟨x₀⟩ := hX_ne
  have _ : Nonempty X := ⟨x₀⟩
  let Bad : Set X := {x : X | ¬ (x ∈ Gen G X F μ ∧
      besicovitchMeasureDist F x ν = rhoBar G X (μ : Measure X) (ν : Measure X))}
  let N : Set (X × X) := toMeasurable lam (Prod.fst ⁻¹' Bad)
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_sub : Prod.fst ⁻¹' Bad ⊆ N := subset_toMeasurable _ _
  have hN_null : lam N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hae_good)
  let κ : Kernel X X := lam.condKernel
  have hκ_dis : (μ : Measure X) ⊗ₘ κ = lam := by
    have hfst_lam : lam.fst = (μ : Measure X) := hlam_join.2.2.1
    rw [← hfst_lam]
    exact Measure.disintegrate lam lam.condKernel
  have hlint_zero : ∫⁻ x, κ x (Prod.mk x ⁻¹' N) ∂(μ : Measure X) = 0 := by
    rw [← Measure.compProd_apply hN_meas, hκ_dis, hN_null]
  have hae_kern : ∀ᵐ x ∂(μ : Measure X), κ x (Prod.mk x ⁻¹' N) = 0 :=
    (lintegral_eq_zero_iff (κ.measurable_kernel_prodMk_left hN_meas)).mp hlint_zero
  filter_upwards [hae_kern] with x hx_null
  by_contra hx_bad
  have hall_N : ∀ y : X, (x, y) ∈ N := fun y ↦ hN_sub hx_bad
  have huniv_eq : Prod.mk x ⁻¹' N = univ := Set.eq_univ_of_forall hall_N
  rw [huniv_eq, measure_univ] at hx_null
  exact one_ne_zero hx_null

/-- **Lemma 3.10 (`\label{lem:constant}`)**: Let `μ` and `ν` be ergodic `G`-invariant probability
measures on a compact metric space `X` and `F` be a tempered two-sided Følner sequence. Then
`x ↦ besicovitchMeasureDist F x ν` is `G`-invariant everywhere and equal to a nonnegative constant
for `μ`-almost every `x ∈ Gen G X F μ`. -/
theorem besicovitchMeasureDist_ae_const
    {F : ℕ → Finset G} (hF_two : IsTwoSidedFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    (μ ν : ErgodicProbMeasure G X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ x ∂(μ : Measure X),
      x ∈ Gen G X F μ ∧ besicovitchMeasureDist F x ν = c :=
  ⟨rhoBar G X (μ : Measure X) (ν : Measure X),
    rhoBar_nonneg G X (μ : Measure X) (ν : Measure X),
    ae_besicovitchMeasureDist_eq_rhoBar hF_two hF_temp μ ν⟩

/-- **Definition 3.11 (`\label{metr}`)**: For a tempered two-sided Følner sequence `F` and ergodic
`G`-invariant probability measures `μ, ν`, `rhoBarFolner` (`\overline{D}_{B,\mathcal{F}}(\mu, \nu)`)
is the `μ`-almost everywhere constant value of `x ↦ besicovitchMeasureDist F x ν` on `Gen G X F μ`
obtained in Lemma 3.10. -/
noncomputable def rhoBarFolner
    {F : ℕ → Finset G} (hF_two : IsTwoSidedFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    (μ ν : ErgodicProbMeasure G X) : ℝ :=
  Classical.choose (besicovitchMeasureDist_ae_const hF_two hF_temp μ ν)

/-- **Theorem 3.14 (`\label{follows}`)**: On ergodic `G`-invariant probability measures `μ, ν` of
a continuous action of a countable group `G` on a compact metric space `X`, `rhoBarFolner`
coincides with Ornstein's metric `rhoBar` for every tempered two-sided Følner sequence `F`. -/
theorem rhoBarFolner_eq_rhoBar
    {F : ℕ → Finset G} (hF_two : IsTwoSidedFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    (μ ν : ErgodicProbMeasure G X) :
    rhoBarFolner hF_two hF_temp μ ν = rhoBar G X (μ : Measure X) (ν : Measure X) := by
  have h1 := (Classical.choose_spec (besicovitchMeasureDist_ae_const hF_two hF_temp μ ν)).2
  have h2 := ae_besicovitchMeasureDist_eq_rhoBar hF_two hF_temp μ ν
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  exact hx1.2.symm.trans hx2.2

/-- **Corollary 3.15**: If ergodic `G`-invariant probability measures `μ` and `ν` satisfy
`rhoBar G X (μ : Measure X) (ν : Measure X) < ε` for some `ε > 0`, and `F` is a tempered
two-sided Følner sequence, then there exist generic points `x ∈ Gen G X F μ` and
`z ∈ Gen G X F ν` with `besicovitchDist F x z < ε`. -/
theorem exists_mem_gen_besicovitchDist_lt_of_rhoBar_lt
    {F : ℕ → Finset G} (hF_two : IsTwoSidedFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    {μ ν : ErgodicProbMeasure G X}
    {ε : ℝ} (hε : rhoBar G X (μ : Measure X) (ν : Measure X) < ε) :
    ∃ x z : X, x ∈ Gen G X F μ ∧ z ∈ Gen G X F ν ∧ besicovitchDist F x z < ε := by
  obtain ⟨x, hx_gen, hx_dist⟩ := (ae_besicovitchMeasureDist_eq_rhoBar hF_two hF_temp μ ν).exists
  have hne_z : ((fun z : X ↦ besicovitchDist F x z) '' Gen G X F ν).Nonempty :=
    (gen_nonempty_of_ergodicSMul hF_two.1 hF_temp ν.toProbabilityMeasure).image _
  have hlt_inf : besicovitchMeasureDist F x ν < ε := hx_dist.symm ▸ hε
  obtain ⟨_, ⟨z, hz_gen, rfl⟩, hz_lt⟩ := exists_lt_of_csInf_lt hne_z hlt_inf
  exact ⟨x, z, hx_gen, hz_gen, hz_lt⟩

end RhoBarFolnerEquivalence

end Papers.arxiv_2510_26572
