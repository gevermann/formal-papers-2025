module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Morales, "A measure-theoretic
   expansion exponent", arXiv:2504.16456, https://arxiv.org/abs/2504.16456. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2504_16456.ExpansionExponent

/-!
# Examples and Erratum Counterexample for the Expansion Exponent

This module formalizes the four examples illustrating the behavior of
`Papers.arxiv_2504_16456.expansionExponentMeasure`, together with a compiling counterexample
witnessing the missing hypothesis in the fourth example:

1. Dirac measures (`example_1_dirac`, `example_1_continuous_witness`): for any self-map
   $T : X \to X$ on a Borel metric space and any $p \in X$, $0 < E_{\delta_p}(T)$ if and only if
   $p$ is a locally expanding point for $T$; in particular, $T(x) = 2x$ on $\mathbb{R}$ is a
   continuous map with $0 < E_{\delta_0}(T)$.
2. Constant maps and uniformly discrete measures (`example_2_const_iff`,
   `example_2_separable_convexCombDirac`): for a constant map $T$, $E_{\mu}(T) \ne -\infty$
   on a Borel probability measure $\mu$ if and only if $(X, \mu)$ is uniformly $\mu$-discrete; when
   $X$ is also separable, $\mu$ is a countable convex combination of Dirac measures.
3. Convex combinations and absolute continuity (`example_3_convexComb`,
   `example_3_min_le_convexComb`, `example_3_convex_superlevel`, `example_3_mono_ac`): for
   $0 < t < 1$, $E_{t\mu + (1 - t)\nu}(T) = \min(E_{\mu}(T), E_{\nu}(T))$; superlevel sets
   $\{\mu \mid E_{\mu}(T) > \lambda\}$ are convex for $0 \le t \le 1$; and $\mu \ll \nu$ implies
   $E_{\nu}(T) \le E_{\mu}(T)$.
4. Distance-preserving maps on Lindelöf spaces (`example_4_of_nullSingletonClass`,
   `example_4_of_perfectSpace`, `erratum_example_4_twoPt_dirac`): every isometry on a Lindelöf
   metric measurable space satisfies $E_{\mu}(T) \le 0$ whenever $\mu$ vanishes on singletons or
   $X$ is a perfect space, whereas on the discrete Lindelöf two-point metric space
   $\{0, 1\} \subseteq \mathbb{R}$ with the identity map and $\mu = \delta_0$, one has
   $E_{\mu}(\mathrm{id}) = +\infty > 0$.

## Main declarations

- `Papers.arxiv_2504_16456.example_1_dirac`
- `Papers.arxiv_2504_16456.example_1_continuous_witness`
- `Papers.arxiv_2504_16456.example_2_const_iff`
- `Papers.arxiv_2504_16456.example_2_separable_convexCombDirac`
- `Papers.arxiv_2504_16456.example_3_convexComb`
- `Papers.arxiv_2504_16456.example_3_min_le_convexComb`
- `Papers.arxiv_2504_16456.example_3_convex_superlevel`
- `Papers.arxiv_2504_16456.example_3_mono_ac`
- `Papers.arxiv_2504_16456.example_4_of_nullSingletonClass`
- `Papers.arxiv_2504_16456.example_4_of_perfectSpace`
- `Papers.arxiv_2504_16456.erratum_example_4_twoPt_dirac`

## Source correspondence

- `main.tex` (`arXiv:2504.16456`):
  - Example 1 (`\label{point}`, lines 148–154): `example_1_dirac`, `example_1_continuous_witness`.
  - Example 2 (lines 162–165): `example_2_const_iff`, `example_2_separable_convexCombDirac`.
  - Example 3 (lines 169–180): `example_3_convexComb`, `example_3_min_le_convexComb`,
    `example_3_convex_superlevel`, `example_3_mono_ac`.
  - Example 4 (`\label{exo}`, lines 185–195, sharpened hypotheses & counterexample):
    `example_4_of_nullSingletonClass`, `example_4_of_perfectSpace`,
    `erratum_example_4_twoPt_dirac`.

## Formalization Notes

In `arXiv:2504.16456` (lines 185–195), the assertion that every Borel
probability measure on a Lindelöf metric space has nonpositive expansion exponent under any
distance-preserving map omits a non-isolation hypothesis (such as `NullSingletonClass μ`
or `PerfectSpace X`): the proof identifies
$\{y \in B(x, \varepsilon) \mid d(T(x), T(y)) < k\, d(x, y)\}$ with $B(x, \varepsilon)$, whereas
the center $x$ satisfies $0 < k \cdot 0$ falsely, so the set equals
$B(x, \varepsilon) \setminus \{x\}$. On a discrete Lindelöf two-point metric space with a Dirac
mass (`erratum_example_4_twoPt_dirac`), the failure set is empty for $\varepsilon = 1 / 2$ and the
exponent equals $+\infty$.
-/

@[expose] public section

namespace Papers.arxiv_2504_16456

open MeasureTheory

section Helpers

private lemma filter_ball_const_eq_sdiff {X : Type*} [MetricSpace X] {T : X → X}
    (hT : ∀ x y : X, T x = T y) {k : ℝ} (hk : 0 < k) (x : X) (ε : ℝ) :
    {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = Metric.ball x ε \ {x} := by
  ext y
  rw [Set.mem_sep_iff, Set.mem_sdiff, Set.mem_singleton_iff, hT x y, dist_self]
  refine and_congr_right fun _ ↦ ?_
  rw [mul_pos_iff_of_pos_left hk, dist_pos, ne_comm]

private lemma filter_ball_isometry_eq_sdiff {X : Type*} [MetricSpace X] {T : X → X}
    (hiso : ∀ x y : X, dist (T x) (T y) = dist x y) {k : ℝ} (hk : 1 < k) (x : X) (ε : ℝ) :
    {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = Metric.ball x ε \ {x} := by
  ext y
  rw [Set.mem_sep_iff, Set.mem_sdiff, Set.mem_singleton_iff, hiso x y]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hlt hyx
    subst hyx
    simp at hlt
  · intro hyx
    exact lt_mul_of_one_lt_left (dist_pos.mpr (Ne.symm hyx)) hk

private lemma measure_ball_sdiff_singleton_eq_zero_iff {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (x : X) {ε : ℝ}
    (hε : 0 < ε) :
    μ (Metric.ball x ε \ {x}) = 0 ↔ μ (Metric.ball x ε) = μ {x} := by
  have hball_eq : Metric.ball x ε = (Metric.ball x ε \ {x}) ∪ {x} :=
    (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))).symm
  have hunion : μ (Metric.ball x ε) = μ (Metric.ball x ε \ {x}) + μ {x} := by
    conv_lhs => rw [hball_eq]
    exact measure_union disjoint_sdiff_self_left (measurableSet_singleton x)
  rw [hunion]
  refine ⟨fun h ↦ by rw [h, zero_add], fun h ↦ ?_⟩
  exact (ENNReal.add_left_inj (measure_ne_top μ {x})).mp (h.trans (zero_add _).symm)

end Helpers

/-! ### Example 1: Dirac measures and local expansion points -/

section Example1

/-- A Dirac measure $\delta_p$ on a Borel metric space has positive expansion exponent for
$T : X \to X$ if and only if $p$ is a locally expanding point of $T$. -/
theorem example_1_dirac {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : X → X) (p : X) :
    0 < expansionExponentMeasure T (Measure.dirac p) ↔ IsLocallyExpandingPt T p := by
  rw [zero_lt_expansionExponentMeasure_iff, isLocallyExpandingPt_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ exists_congr fun ε ↦
    and_congr_right fun _ ↦ ?_
  simp only [Measure.dirac_apply, Set.indicator_apply_eq_zero, Pi.one_apply, one_ne_zero,
    imp_false, Set.mem_ofPred_eq, Metric.mem_ball, not_and, not_lt]
  refine ⟨fun h x hx ↦ ?_, fun h x hpx ↦ ?_⟩
  · rw [dist_comm] at hx
    simpa only [dist_comm] using h x hx
  · rw [dist_comm] at hpx
    simpa only [dist_comm] using h x hpx

/-- Concrete continuous map witness for the Dirac example: `T(x) = 2x` on `ℝ` is continuous and
has strictly positive expansion exponent with respect to `Measure.dirac 0`. -/
theorem example_1_continuous_witness :
    Continuous (fun x : ℝ ↦ 2 * x) ∧
      0 < expansionExponentMeasure (fun x : ℝ ↦ 2 * x) (Measure.dirac 0) := by
  refine ⟨continuous_const.mul continuous_id, (example_1_dirac (fun x : ℝ ↦ 2 * x) 0).mpr ?_⟩
  refine isLocallyExpandingPt_iff.mpr ⟨2, one_lt_two, 1, one_pos, fun x _ ↦ ?_⟩
  simp [Real.dist_eq, abs_mul]

end Example1

/-! ### Example 2: Constant maps and uniformly discrete probability measures -/

section Example2

/-- For a constant map $T : X \to X$ on a Borel metric space and a Borel probability measure
$\mu$, `expansionExponentMeasure T μ ≠ ⊥` if and only if $(X, \mu)$ is uniformly $\mu$-discrete.
-/
theorem example_2_const_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : ∀ x y : X, T x = T y) {μ : Measure X} [IsProbabilityMeasure μ] :
    expansionExponentMeasure T μ ≠ ⊥ ↔ IsUniformlyMeasureDiscrete μ := by
  rw [expansionExponentMeasure_ne_bot_iff, isUniformlyMeasureDiscrete_iff]
  constructor
  · rintro ⟨lam, ε, hε, hnull⟩
    refine ⟨ε, hε, fun x ↦ ?_⟩
    have hx := hnull x
    rw [filter_ball_const_eq_sdiff hT (Real.exp_pos lam) x ε] at hx
    exact (measure_ball_sdiff_singleton_eq_zero_iff μ x hε).mp hx
  · rintro ⟨ε, hε, hdisc⟩
    refine ⟨0, ε, hε, fun x ↦ ?_⟩
    rw [filter_ball_const_eq_sdiff hT (Real.exp_pos 0) x ε]
    exact (measure_ball_sdiff_singleton_eq_zero_iff μ x hε).mpr (hdisc x)

/-- Every uniformly $\mu$-discrete Borel probability measure on a separable metric space is a
countable convex combination of Dirac measures. -/
theorem example_2_separable_convexCombDirac {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : IsUniformlyMeasureDiscrete μ) :
    IsCountableConvexCombDirac μ := by
  classical
  obtain ⟨ε, hε, hdisc⟩ := isUniformlyMeasureDiscrete_iff.mp hμ
  obtain ⟨s, hs_cnt, hs_cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : X ↦ Metric.ball x ε) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩)
  have hs_sub : sᶜ ⊆ ⋃ x ∈ s, (Metric.ball x ε \ {x}) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y))
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hyx, fun heq ↦ hy (heq ▸ hx)⟩
  have hcompl : μ sᶜ = 0 :=
    measure_mono_null hs_sub ((measure_biUnion_null_iff hs_cnt).mpr fun x _ ↦
      (measure_ball_sdiff_singleton_eq_zero_iff μ x hε).mpr (hdisc x))
  have hcnt : Countable s := hs_cnt.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat s
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let x : ℕ → X := Function.extend e (fun a : s ↦ (a : X)) (fun _ ↦ x₀)
  let t : ℕ → ℝ := Function.extend e (fun a : s ↦ μ.real {(a : X)}) 0
  have ht_nonneg : ∀ i : ℕ, 0 ≤ t i := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      dsimp only [t]
      rw [he.extend_apply]
      exact ENNReal.toReal_nonneg
    · dsimp only [t]
      rw [Function.extend_apply' _ _ _ hi]
      exact le_rfl
  have hμ_inter : ∀ A : Set X, μ (A ∩ s) = μ A := by
    intro A
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc
      μ A ≤ μ ((A ∩ s) ∪ sᶜ) := measure_mono fun y hy ↦ by
        by_cases hys : y ∈ s
        · exact Or.inl ⟨hy, hys⟩
        · exact Or.inr hys
      _ ≤ μ (A ∩ s) + μ sᶜ := measure_union_le _ _
      _ = μ (A ∩ s) := by rw [hcompl, add_zero]
  have hμ_inter_tsum : ∀ A : Set X,
      μ (A ∩ s) = ∑' a : s, if (a : X) ∈ A then μ {(a : X)} else 0 := by
    intro A
    let F : s → Set X := fun a ↦ if (a : X) ∈ A then {(a : X)} else ∅
    have hUnion : A ∩ s = ⋃ a : s, F a := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iUnion]
      refine ⟨fun ⟨hyA, hys⟩ ↦ ⟨⟨y, hys⟩, by simp [F, hyA]⟩, fun ⟨a, hya⟩ ↦ ?_⟩
      dsimp only [F] at hya
      split_ifs at hya with haA
      · obtain rfl : y = (a : X) := hya
        exact ⟨haA, a.2⟩
      · cases hya
    have hdisj : Pairwise fun a b : s ↦ Disjoint (F a) (F b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro y hya hyb
      dsimp only [F] at hya hyb
      split_ifs at hya with haA
      · split_ifs at hyb with hbA
        · exact hab (Subtype.ext ((hya : y = a).symm.trans hyb))
        · cases hyb
      · cases hya
    have hmeas : ∀ a : s, MeasurableSet (F a) := by
      intro a
      dsimp only [F]
      split_ifs <;> simp
    rw [hUnion, measure_iUnion hdisj hmeas]
    refine tsum_congr fun a ↦ ?_
    dsimp only [F]
    split_ifs <;> simp
  have htsum_univ : ∑' a : s, μ {(a : X)} = 1 := by
    have h := hμ_inter_tsum Set.univ
    simp only [Set.mem_univ, ↓reduceIte, Set.univ_inter] at h
    rw [← h, ← Set.univ_inter s, hμ_inter Set.univ, measure_univ]
  have h_hasSum_s : HasSum (fun a : s ↦ μ.real {(a : X)}) 1 := by
    let c : s → NNReal := fun a ↦ (μ {(a : X)}).toNNReal
    have hc_eq : ∀ a : s, ((c a : NNReal) : ENNReal) = μ {(a : X)} := fun a ↦
      ENNReal.coe_toNNReal (measure_ne_top μ _)
    have h_enn : HasSum (fun a : s ↦ ((c a : NNReal) : ENNReal)) ((1 : NNReal) : ENNReal) := by
      rw [show (fun a : s ↦ ((c a : NNReal) : ENNReal)) = fun a : s ↦ μ {(a : X)} from
        funext hc_eq, ENNReal.coe_one, ← htsum_univ]
      exact Summable.hasSum CompleteLattice.summable
    exact NNReal.hasSum_coe.mpr (ENNReal.hasSum_coe.mp h_enn)
  have ht_sum : HasSum t 1 := (hasSum_extend_zero he).mpr h_hasSum_s
  refine isCountableConvexCombDirac_iff.mpr ⟨x, t, ht_nonneg, ht_sum, ?_⟩
  ext A hA
  rw [Measure.sum_apply _ hA]
  let f : ℕ → ENNReal := fun i ↦ (ENNReal.ofReal (t i) • Measure.dirac (x i)) A
  have hsupp : Function.support f ⊆ Set.range e := by
    intro i hi
    by_contra hnot
    apply hi
    dsimp only [f]
    rw [smul_apply, smul_eq_mul, show t i = 0 from Function.extend_apply' _ _ _ hnot,
      ENNReal.ofReal_zero, zero_mul]
  calc
    μ A = μ (A ∩ s) := (hμ_inter A).symm
    _ = ∑' a : s, if (a : X) ∈ A then μ {(a : X)} else 0 := hμ_inter_tsum A
    _ = ∑' a : s, f (e a) := by
      refine tsum_congr fun a ↦ ?_
      dsimp only [f, x, t]
      rw [smul_apply, smul_eq_mul, he.extend_apply, he.extend_apply, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _), Measure.dirac_apply, Set.indicator_apply]
      split_ifs <;> simp
    _ = ∑' i : ℕ, f i := he.tsum_eq hsupp

end Example2

/-! ### Example 3: Convex combinations and absolute continuity -/

section Example3

private lemma lt_expansionExponentMeasure_smul_add_smul {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (T : X → X) (a b : ENNReal) {μ ν : Measure X} {lam : ℝ}
    (hμ : (lam : EReal) < expansionExponentMeasure T μ)
    (hν : (lam : EReal) < expansionExponentMeasure T ν) :
    (lam : EReal) < expansionExponentMeasure T (a • μ + b • ν) := by
  obtain ⟨lam₁, hlam₁, ε₁, hε₁, hnull₁⟩ := lt_expansionExponentMeasure_iff.mp hμ
  obtain ⟨lam₂, hlam₂, ε₂, hε₂, hnull₂⟩ := lt_expansionExponentMeasure_iff.mp hν
  refine lt_expansionExponentMeasure_iff.mpr
    ⟨min lam₁ lam₂, lt_min hlam₁ hlam₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun x ↦ ?_⟩
  let S := {y ∈ Metric.ball x (min ε₁ ε₂) | dist (T x) (T y) < Real.exp (min lam₁ lam₂) * dist x y}
  have hsub₁ : S ⊆ {y ∈ Metric.ball x ε₁ | dist (T x) (T y) < Real.exp lam₁ * dist x y} := by
    rintro y ⟨hy, hlt⟩
    refine ⟨Metric.ball_subset_ball (min_le_left ε₁ ε₂) hy, hlt.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (min_le_left lam₁ lam₂)) dist_nonneg
  have hsub₂ : S ⊆ {y ∈ Metric.ball x ε₂ | dist (T x) (T y) < Real.exp lam₂ * dist x y} := by
    rintro y ⟨hy, hlt⟩
    refine ⟨Metric.ball_subset_ball (min_le_right ε₁ ε₂) hy, hlt.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (min_le_right lam₁ lam₂)) dist_nonneg
  have hμS : μ S = 0 := measure_mono_null hsub₁ (hnull₁ x)
  have hνS : ν S = 0 := measure_mono_null hsub₂ (hnull₂ x)
  change (a • μ + b • ν) S = 0
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hμS, hνS, mul_zero, mul_zero,
    add_zero]

private lemma min_le_expansionExponentMeasure_smul_add_smul {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (T : X → X) (a b : ENNReal) (μ ν : Measure X) :
    min (expansionExponentMeasure T μ) (expansionExponentMeasure T ν) ≤
      expansionExponentMeasure T (a • μ + b • ν) := by
  refine le_of_forall_lt_imp_le_of_dense fun d hd ↦ ?_
  induction d using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hd not_top_lt
  | coe lam =>
    rw [lt_min_iff] at hd
    exact (lt_expansionExponentMeasure_smul_add_smul T a b hd.1 hd.2).le

/-- The measure-theoretic expansion exponent is antitone under absolute continuity: if $\mu \ll
\nu$, then $E_{\nu}(T) \le E_{\mu}(T)$. -/
theorem example_3_mono_ac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (T : X → X)
    {μ ν : Measure X} (hμν : μ ≪ ν) :
    expansionExponentMeasure T ν ≤ expansionExponentMeasure T μ := by
  rw [expansionExponentMeasure_le_iff]
  rintro lam ⟨ε, hε, h⟩
  exact le_expansionExponentMeasure hε fun x ↦ hμν (h x)

/-- For $0 < t < 1$, the expansion exponent of a strict convex combination of two measures equals
the minimum of their expansion exponents:
$E_{t\mu + (1 - t)\nu}(T) = \min(E_{\mu}(T), E_{\nu}(T))$. -/
theorem example_3_convexComb {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (T : X → X)
    (μ ν : Measure X) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    expansionExponentMeasure T (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) =
      min (expansionExponentMeasure T μ) (expansionExponentMeasure T ν) := by
  refine le_antisymm ?_ (min_le_expansionExponentMeasure_smul_add_smul T _ _ μ ν)
  refine le_min ?_ ?_
  · refine example_3_mono_ac T ?_
    exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr ht0).ne').add_right _
  · refine example_3_mono_ac T ?_
    exact (Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne').add_right' _

/-- For all $0 \le t \le 1$, the expansion exponent of the convex combination $t\mu + (1 - t)\nu$ is
bounded below by $\min(E_{\mu}(T), E_{\nu}(T))$. -/
theorem example_3_min_le_convexComb {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (T : X → X) (μ ν : Measure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (expansionExponentMeasure T μ) (expansionExponentMeasure T ν) ≤
      expansionExponentMeasure T (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) := by
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp
  rcases ht1.eq_or_lt with rfl | ht1'
  · simp
  exact (example_3_convexComb T μ ν ht0' ht1').ge

/-- Superlevel sets $\{\mu \mid E_{\mu}(T) > \lambda\}$ are convex: if $\lambda < E_{\mu}(T)$
and $\lambda < E_{\nu}(T)$, then $\lambda < E_{t\mu + (1 - t)\nu}(T)$ for all $0 \le t \le 1$.
-/
theorem example_3_convex_superlevel {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (T : X → X) {μ ν : Measure X} {lam : ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hμ : (lam : EReal) < expansionExponentMeasure T μ)
    (hν : (lam : EReal) < expansionExponentMeasure T ν) :
    (lam : EReal) <
      expansionExponentMeasure T (ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) :=
  lt_of_lt_of_le (lt_min hμ hν) (example_3_min_le_convexComb T μ ν ht0 ht1)

end Example3

/-! ### Example 4: Distance-preserving maps on Lindelöf metric spaces -/

section Example4

private lemma exists_ball_sdiff_singleton_null_of_isometry {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {T : X → X} (hiso : ∀ x y : X, dist (T x) (T y) = dist x y)
    {μ : Measure X} (hpos : 0 < expansionExponentMeasure T μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, μ (Metric.ball x ε \ {x}) = 0 := by
  obtain ⟨k, hk, ε, hε, hnull⟩ := zero_lt_expansionExponentMeasure_iff.mp hpos
  refine ⟨ε, hε, fun x ↦ ?_⟩
  rw [← filter_ball_isometry_eq_sdiff hiso hk x ε]
  exact hnull x

/-- Every probability measure vanishing on singletons has nonpositive expansion exponent under
any distance-preserving map of a Lindelöf metric measurable space. -/
theorem example_4_of_nullSingletonClass {X : Type*} [MetricSpace X] [LindelofSpace X]
    [MeasurableSpace X] {T : X → X} (hiso : ∀ x y : X, dist (T x) (T y) = dist x y)
    {μ : Measure X} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    expansionExponentMeasure T μ ≤ 0 := by
  by_contra! hpos
  obtain ⟨ε, hε, hsdiff⟩ := exists_ball_sdiff_singleton_null_of_isometry hiso hpos
  have hball_null : ∀ x : X, μ (Metric.ball x ε) = 0 := by
    intro x
    have hsub : Metric.ball x ε ⊆ (Metric.ball x ε \ {x}) ∪ {x} :=
      Set.subset_sdiff_union (Metric.ball x ε) {x}
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [hsdiff x, measure_singleton, zero_add])))
  obtain ⟨s, hs_cnt, hs_cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : X ↦ Metric.ball x ε) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩)
  have huniv : μ Set.univ = 0 :=
    measure_mono_null hs_cov ((measure_biUnion_null_iff hs_cnt).mpr fun x _ ↦ hball_null x)
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- Every probability measure on a perfect Lindelöf metric measurable space has nonpositive
expansion exponent under any distance-preserving map. -/
theorem example_4_of_perfectSpace {X : Type*} [MetricSpace X] [PerfectSpace X] [LindelofSpace X]
    [MeasurableSpace X] {T : X → X} (hiso : ∀ x y : X, dist (T x) (T y) = dist x y)
    {μ : Measure X} [IsProbabilityMeasure μ] :
    expansionExponentMeasure T μ ≤ 0 := by
  by_contra! hpos
  obtain ⟨ε, hε, hsdiff⟩ := exists_ball_sdiff_singleton_null_of_isometry hiso hpos
  have hnull_sing : ∀ z : X, μ {z} = 0 := by
    intro z
    obtain ⟨x, hx_mem, hxz⟩ := preperfect_iff_nhds.mp PerfectSpace.univ_preperfect z
      (Set.mem_univ z) (Metric.ball z ε) (Metric.ball_mem_nhds z hε)
    have hz_mem : z ∈ Metric.ball x ε \ {x} := by
      refine ⟨?_, hxz.symm⟩
      rw [Metric.mem_ball, dist_comm]
      exact Metric.mem_ball.mp hx_mem.1
    exact measure_mono_null (Set.singleton_subset_iff.mpr hz_mem) (hsdiff x)
  have hinst : NullSingletonClass μ := ⟨hnull_sing⟩
  exact (example_4_of_nullSingletonClass hiso).not_gt hpos

/-- Compiling counterexample to the unguarded statement of Example 4 in `arXiv:2504.16456`:
on the compact (hence Lindelöf) metric space `X = ({(0 : ℝ), 1} : Set ℝ)` with its Borel
`σ`-algebra, the distance-preserving identity map `id`, and the Borel probability measure
`μ = Measure.dirac ⟨0, Or.inl rfl⟩`, every `1 / 2`-ball is a singleton `{x}`, so the failure set
`{y ∈ B(x, 1 / 2) | dist x y < exp lam * dist x y}` is empty for every `lam : ℝ` and
`expansionExponentMeasure id μ = ⊤ > 0`. -/
theorem erratum_example_4_twoPt_dirac :
    ∃ (X : Type) (_ : MetricSpace X) (_ : LindelofSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (_ : ∀ x y : X, dist (T x) (T y) = dist x y)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      expansionExponentMeasure T μ = ⊤ ∧ 0 < expansionExponentMeasure T μ := by
  let X : Type := ({(0 : ℝ), 1} : Set ℝ)
  have hfin : ({(0 : ℝ), 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert 0
  have hcomp : CompactSpace X := isCompact_iff_compactSpace.mp hfin.isCompact
  have hlind : LindelofSpace X := inferInstance
  let x₀ : X := ⟨0, Or.inl rfl⟩
  let μ : Measure X := Measure.dirac x₀
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hiso : ∀ x y : X, dist (id x) (id y) = dist x y := fun _ _ ↦ rfl
  have hexp_top : expansionExponentMeasure (id : X → X) μ = ⊤ := by
    refine expansionExponentMeasure_eq_top_of_forall fun lam ↦ ⟨1 / 2, by norm_num, fun x ↦ ?_⟩
    have hempty :
        {y ∈ Metric.ball x (1 / 2 : ℝ) | dist x y < Real.exp lam * dist x y} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hlt⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
      have hyx : y = x := by
        refine Subtype.ext ?_
        rcases y.2 with hy0 | hy1 <;> rcases x.2 with hx0 | hx1
        · rw [hy0, hx0]
        · rw [hy0, Set.mem_singleton_iff.mp hx1] at hy
          norm_num at hy
        · rw [Set.mem_singleton_iff.mp hy1, hx0] at hy
          norm_num at hy
        · rw [Set.mem_singleton_iff.mp hy1, Set.mem_singleton_iff.mp hx1]
      subst hyx
      simp at hlt
    simpa only [id_eq, hempty] using (measure_empty : μ ∅ = 0)
  exact ⟨X, inferInstance, hlind, inferInstance, inferInstance, id, hiso, μ, hprob, hexp_top,
    by rw [hexp_top]; exact EReal.zero_lt_top⟩

end Example4

end Papers.arxiv_2504_16456
