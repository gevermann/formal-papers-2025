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

public import Papers.arxiv_2510_26572.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Group.ErgodicExtreme

/-!
# Joining Factor Criterion and Metric Properties of $\bar{\rho}$

Formalizes Theorem 2.1 (`\label{thm:Factor}`), weak-$*$ compactness and extreme-point attainment
of `BinaryJoinings` (Remark 3.2), definiteness (`\label{ozn}`, Lemma 3.4), the triangle inequality
via relatively independent joinings over a common marginal (`\label{triangle}`, Lemma 3.5), and
the metric space structure on `InvariantProbMeasure G X` (Corollary 3.6) from `arXiv:2510.26572`.

## Main declarations

- `isModZeroFactor_of_exists_joining_ae_preimage` (Theorem 2.1, `\label{thm:Factor}`): if a joining
  `lam ∈ BinaryJoinings G X Y μ ν` satisfies
  `{X, ∅} ⊗ B(Y) ⊆ B(X) ⊗ {Y, ∅} (mod lam)`, then `(Y, G, ν)` is a mod-zero measurable factor of
  `(X, G, μ)`.
- `probToWeakDual`, `probToWeakDual_injective`, `probToWeakDual_continuous`,
  `exists_isMinOn_integral_of_isClosed`, `exists_extreme_isMinOn_integral_of_isClosed`: weak-$*$
  compactness and Krein–Milman extreme-point attainment for continuous affine functionals on
  weak-$*$ closed convex subsets of `ProbabilityMeasure Ω`.
- `binaryJoinings_nonempty`, `isClosed_binaryJoinings_probSet`,
  `exists_mem_binaryJoinings_integral_dist_eq_rhoBar`,
  `exists_ergodic_mem_binaryJoinings_integral_dist_eq_rhoBar` (Remark 3.2): attainment of
  `rhoBar G X μ ν` by a joining, and by an ergodic joining when `μ` and `ν` are ergodic.
- `rhoBar_eq_zero_iff` (Lemma 3.4, `\label{ozn}`): `rhoBar G X μ ν = 0 ↔ μ = ν`.
- `rhoBar_triangle` (Lemma 3.5, `\label{triangle}`):
  `rhoBar G X μ ν ≤ rhoBar G X μ η + rhoBar G X η ν`.
- `instMetricSpaceInvariantProbMeasure` (Corollary 3.6): `rhoBar` defines a metric on
  `InvariantProbMeasure G X`.

## Source correspondence

- `amenable.tex` (`arXiv:2510.26572`):
  - Section 2.4 (`\label{thm:Factor}`): `isModZeroFactor_of_exists_joining_ae_preimage`.
  - Section 3.1 (Remark 3.2): `binaryJoinings_nonempty`, `isClosed_binaryJoinings_probSet`,
    `exists_mem_binaryJoinings_integral_dist_eq_rhoBar`,
    `exists_ergodic_mem_binaryJoinings_integral_dist_eq_rhoBar`.
  - Section 3.1 (`\label{ozn}`, `\label{triangle}`, Corollary 3.6): `rhoBar_eq_zero_iff`,
    `rhoBar_triangle`, `instMetricSpaceInvariantProbMeasure`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

/-! ### 1. Joining factor criterion (Theorem 2.1) -/

section JoiningFactorCriterion

/-- **Theorem 2.1 (`\label{thm:Factor}`)**: Let `G` be a countable group acting measurably on
standard Borel spaces `X` and `Y`, and let `lam ∈ BinaryJoinings G X Y μ ν` be a joining such that
every measurable rectangle `univ ×ˢ B` agrees `lam`-almost everywhere with some measurable
rectangle `A ×ˢ univ`. Then `(Y, G, ν)` is a mod-zero measurable factor of `(X, G, μ)`. -/
theorem isModZeroFactor_of_exists_joining_ae_preimage
    {G X Y : Type*} [Group G]
    [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MulAction G X] [MulAction G Y]
    [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
    {μ : Measure X} {ν : Measure Y} {lam : Measure (X × Y)}
    (hlam : lam ∈ BinaryJoinings G X Y μ ν)
    (hsub : ∀ B : Set Y, MeasurableSet B →
      ∃ A : Set X, MeasurableSet A ∧ lam ((univ ×ˢ B) ∆ (A ×ˢ univ)) = 0) :
    MulAction.IsModZeroFactor G ν μ := by
  classical
  rcases hlam with ⟨hprob, hinv, hfst, hsnd⟩
  have _ : IsProbabilityMeasure lam := hprob
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [← hfst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ν := ⟨by
    rw [← hsnd, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hY_ne : Nonempty Y := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hu := measure_univ (μ := ν)
    simp [Set.univ_eq_empty_iff.mpr hemp] at hu
  obtain ⟨y₀⟩ := hY_ne
  have _ : Nonempty Y := ⟨y₀⟩
  have _ : MeasurableConstSMul G (X × Y) :=
    ⟨fun g ↦ (measurable_const_smul g).prodMap (measurable_const_smul g)⟩
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let B : ℕ → Set Y := fun k ↦ {y : Y | embeddingReal Y y < (e k : ℝ)}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    measurableSet_lt (measurable_embeddingReal Y) measurable_const
  let A : ℕ → Set X := fun k ↦ (hsub (B k) (hB_meas k)).choose
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (hsub (B k) (hB_meas k)).choose_spec.1
  have hA_null : ∀ k, lam ((univ ×ˢ B k) ∆ (A k ×ˢ univ)) = 0 := fun k ↦
    (hsub (B k) (hB_meas k)).choose_spec.2
  let f : ℕ → X → EReal := fun n ↦
    Nat.rec (fun x ↦ if x ∈ A 0 then ((e 0 : ℝ) : EReal) else ⊤)
      (fun k prev x ↦
        if x ∈ A (k + 1) then min (prev x) ((e (k + 1) : ℝ) : EReal) else prev x) n
  have hf_meas : ∀ n, Measurable (f n) := by
    intro n
    induction n with
    | zero =>
        exact Measurable.ite (hA_meas 0) measurable_const measurable_const
    | succ k ih =>
        exact Measurable.ite (hA_meas (k + 1)) (ih.min measurable_const) ih
  let g : X → ℝ := fun x ↦ (⨅ n : ℕ, f n x).toReal
  have htoReal_meas : Measurable EReal.toReal := by
    refine measurable_of_Ioi fun r ↦ ?_
    have hpre : EReal.toReal ⁻¹' Set.Ioi r =
        if r < 0 then Set.Ioi (r : EReal) ∪ {⊥} else Set.Ioo (r : EReal) ⊤ := by
      ext c
      cases c with
      | bot => split_ifs <;> simp <;> linarith
      | top => split_ifs <;> simp <;> linarith
      | coe x => split_ifs <;> simp
    rw [hpre]
    split_ifs
    · exact measurableSet_Ioi.union (measurableSet_singleton _)
    · exact measurableSet_Ioo
  have hg_meas : Measurable g :=
    htoReal_meas.comp (Measurable.iInf hf_meas)
  let E : Set (X × Y) := ⋃ k : ℕ, ((univ ×ˢ B k) ∆ (A k ×ˢ univ))
  have hE_null : lam E = 0 := measure_iUnion_null hA_null
  have hg_eq_emb : ∀ z ∈ Eᶜ, g z.1 = embeddingReal Y z.2 := by
    rintro ⟨x, y⟩ hzE
    have hiff : ∀ k : ℕ, x ∈ A k ↔ embeddingReal Y y < (e k : ℝ) := by
      intro k
      have hz_not : (x, y) ∉ (univ ×ˢ B k) ∆ (A k ×ˢ univ) := fun hmem ↦
        hzE (mem_iUnion.mpr ⟨k, hmem⟩)
      simp only [symmDiff_def, mem_union, Set.mem_sdiff, mem_prod, mem_univ, true_and, and_true,
        not_or, not_and, not_not] at hz_not
      exact ⟨fun hxA ↦ hz_not.2 hxA, fun hyB ↦ hz_not.1 hyB⟩
    have hlow : ∀ n : ℕ, ((embeddingReal Y y : ℝ) : EReal) ≤ f n x := by
      intro n
      induction n with
      | zero =>
          dsimp [f]
          split_ifs with hx0
          · exact EReal.coe_le_coe_iff.mpr ((hiff 0).mp hx0).le
          · exact le_top
      | succ k ih =>
          dsimp [f]
          split_ifs with hxk
          · exact le_min ih (EReal.coe_le_coe_iff.mpr ((hiff (k + 1)).mp hxk).le)
          · exact ih
    have hhigh : ∀ k : ℕ, x ∈ A k → ⨅ n : ℕ, f n x ≤ ((e k : ℝ) : EReal) := by
      intro k hxk
      refine (iInf_le (fun n ↦ f n x) k).trans ?_
      cases k with
      | zero =>
          simp [f, hxk]
      | succ m =>
          simp [f, hxk]
    have hinf_eq : ⨅ n : ℕ, f n x = ((embeddingReal Y y : ℝ) : EReal) := by
      refine le_antisymm ?_ (le_iInf hlow)
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      cases c with
      | top => exact le_top
      | bot => exact False.elim (not_lt_bot hc)
      | coe r =>
          have hr_gt : embeddingReal Y y < r := EReal.coe_lt_coe_iff.mp hc
          obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hr_gt
          let k : ℕ := e.symm q
          have hek : e k = q := e.apply_symm_apply q
          have hxk : x ∈ A k := (hiff k).mpr (hek ▸ hq_gt)
          exact (hhigh k hxk).trans (EReal.coe_le_coe_iff.mpr (hek ▸ hq_lt.le))
    simp [g, hinf_eq]
  let emb := measurableEmbedding_embeddingReal Y
  let π : X → Y := fun x ↦
    if hx : g x ∈ Set.range (embeddingReal Y) then Function.invFun (embeddingReal Y) (g x) else y₀
  have hπ_meas : Measurable π := by
    intro S hS
    have hpre : π ⁻¹' S =
        if y₀ ∈ S then (g ⁻¹' (embeddingReal Y '' S)) ∪ (g ⁻¹' (Set.range (embeddingReal Y))ᶜ)
        else g ⁻¹' (embeddingReal Y '' S) := by
      ext x
      by_cases hy₀ : y₀ ∈ S
      · simp only [hy₀, ↓reduceIte, mem_preimage, mem_union, mem_image, mem_compl_iff]
        by_cases hx : g x ∈ Set.range (embeddingReal Y)
        · have hπx : π x = Function.invFun (embeddingReal Y) (g x) := dite_eq_left hx
          rw [hπx]
          refine ⟨fun hS' ↦ Or.inl ⟨_, hS', Function.invFun_eq hx⟩, ?_⟩
          rintro (⟨y, hyS, hgy⟩ | hnot)
          · have hinv : Function.invFun (embeddingReal Y) (g x) = y := by
              rw [← hgy]
              exact Function.leftInverse_invFun emb.injective y
            rwa [hinv]
          · exact False.elim (hnot hx)
        · have hπx : π x = y₀ := dite_eq_right hx
          simp [hπx, hx, hy₀]
      · simp only [hy₀, ↓reduceIte, mem_preimage, mem_image]
        by_cases hx : g x ∈ Set.range (embeddingReal Y)
        · have hπx : π x = Function.invFun (embeddingReal Y) (g x) := dite_eq_left hx
          rw [hπx]
          refine ⟨fun hS' ↦ ⟨_, hS', Function.invFun_eq hx⟩, ?_⟩
          rintro ⟨y, hyS, hgy⟩
          have hinv : Function.invFun (embeddingReal Y) (g x) = y := by
            rw [← hgy]
            exact Function.leftInverse_invFun emb.injective y
          rwa [hinv]
        · have hπx : π x = y₀ := dite_eq_right hx
          simp only [hπx, hy₀, false_iff, not_exists, not_and]
          intro y _ hgy
          exact hx ⟨y, hgy⟩
    rw [hpre]
    split_ifs
    · exact (hg_meas (emb.measurableSet_image.mpr hS)).union
        (hg_meas emb.measurableSet_range.compl)
    · exact hg_meas (emb.measurableSet_image.mpr hS)
  have hae_π : ∀ᵐ z ∂lam, π z.1 = z.2 := by
    have hcompl : ∀ᵐ z ∂lam, z ∈ Eᶜ := by
      rw [ae_iff]
      simpa using hE_null
    filter_upwards [hcompl] with z hz
    have hgz : g z.1 = embeddingReal Y z.2 := hg_eq_emb z hz
    have hmem : g z.1 ∈ Set.range (embeddingReal Y) := ⟨z.2, hgz.symm⟩
    have hπz : π z.1 = Function.invFun (embeddingReal Y) (g z.1) := dite_eq_left hmem
    rw [hπz, hgz]
    exact Function.leftInverse_invFun emb.injective z.2
  refine ⟨π, ⟨hπ_meas, ?_⟩, ?_⟩
  · rw [← hfst, ← hsnd, Measure.map_map hπ_meas measurable_fst]
    exact Measure.map_congr hae_π
  · intro g₀
    have hae_shift : ∀ᵐ z ∂lam, π (g₀ • z.1) = g₀ • z.2 := by
      have hmp : MeasurePreserving (fun z : X × Y ↦ g₀ • z) lam lam :=
        measurePreserving_smul g₀ lam
      have hmeas_eq : MeasurableSet {z : X × Y | π z.1 = z.2} :=
        measurableSet_eq_fun (hπ_meas.comp measurable_fst) measurable_snd
      have hnull1 : lam {z : X × Y | π z.1 ≠ z.2} = 0 := ae_iff.mp hae_π
      have hnull2 : lam {z : X × Y | π (g₀ • z.1) ≠ g₀ • z.2} = 0 := by
        have hcompl_eq : {z : X × Y | π (g₀ • z.1) ≠ g₀ • z.2} =
            (fun z : X × Y ↦ g₀ • z) ⁻¹' {z : X × Y | π z.1 = z.2}ᶜ := by
          ext ⟨x, y⟩
          rfl
        rw [hcompl_eq, hmp.measure_preimage hmeas_eq.compl.nullMeasurableSet]
        exact hnull1
      exact ae_iff.mpr hnull2
    have hae_prod : ∀ᵐ z ∂lam, π (g₀ • z.1) = g₀ • π z.1 := by
      filter_upwards [hae_π, hae_shift] with z hz1 hz2
      rw [hz2, hz1]
    rw [← hfst]
    refine (ae_map_iff measurable_fst.aemeasurable ?_).mpr hae_prod
    exact measurableSet_eq_fun (hπ_meas.comp (measurable_const_smul g₀))
      ((measurable_const_smul g₀).comp hπ_meas)

end JoiningFactorCriterion

/-! ### 2. Weak-$*$ compactness and Krein–Milman attainment on `ProbabilityMeasure` -/

section WeakStarAttainment

/-- Embed a Borel probability measure `μ : ProbabilityMeasure Ω` on a compact metric space into
the weak-$*$ dual `WeakDual ℝ C(Ω, ℝ)` via integration. -/
noncomputable def probToWeakDual (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : ProbabilityMeasure Ω) : WeakDual ℝ C(Ω, ℝ) :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous
      { toFun := fun f : C(Ω, ℝ) ↦ ∫ x, f x ∂(μ : Measure Ω)
        map_add' := fun f g ↦ integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
        map_smul' := fun c f ↦ by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c f }
      1 fun f ↦ by
        rw [one_mul, Real.norm_eq_abs]
        calc |∫ x, f x ∂(μ : Measure Ω)|
            ≤ ∫ x, |f x| ∂(μ : Measure Ω) := abs_integral_le_integral_abs
          _ ≤ ∫ _x : Ω, ‖f‖ ∂(μ : Measure Ω) :=
              integral_mono
                (f.continuous.abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const ‖f‖) (fun x ↦ f.norm_coe_le_norm x)
          _ = ‖f‖ := by simp

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

@[simp]
theorem probToWeakDual_apply (μ : ProbabilityMeasure Ω) (f : C(Ω, ℝ)) :
    probToWeakDual Ω μ f = ∫ x, f x ∂(μ : Measure Ω) := rfl

theorem probToWeakDual_injective : Function.Injective (probToWeakDual Ω) := by
  intro μ₁ μ₂ h
  have htend : Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₂) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have heq : ∫ x, f x ∂(μ₁ : Measure Ω) = ∫ x, f x ∂(μ₂ : Measure Ω) :=
      congrArg (fun l : WeakDual ℝ C(Ω, ℝ) ↦ l f.toContinuousMap) h
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds htend

theorem probToWeakDual_continuous : Continuous (probToWeakDual Ω) := by
  rw [continuous_iff_continuousAt]
  intro μ
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ C(Ω, ℝ))
    fun _ _ h ↦ DFunLike.ext _ _ fun f ↦ congrFun (congrArg DFunLike.coe h) f).mpr fun f ↦ ?_
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ))) (BoundedContinuousFunction.mkOfCompact f)

theorem probToWeakDual_convex_combo {μ μ₁ μ₂ : ProbabilityMeasure Ω} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcomb : (μ : Measure Ω) =
      ENNReal.ofReal a • (μ₁ : Measure Ω) + ENNReal.ofReal b • (μ₂ : Measure Ω)) :
    probToWeakDual Ω μ = a • probToWeakDual Ω μ₁ + b • probToWeakDual Ω μ₂ := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  change probToWeakDual Ω μ f = a * probToWeakDual Ω μ₁ f + b * probToWeakDual Ω μ₂ f
  simp only [probToWeakDual_apply]
  have hf1 : Integrable f (μ₁ : Measure Ω) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hf2 : Integrable f (μ₂ : Measure Ω) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [hcomb, integral_add_measure (hf1.smul_measure ENNReal.ofReal_ne_top)
    (hf2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

/-- A nonempty weak-$*$ closed subset of `ProbabilityMeasure Ω` attains the minimum of
`μ ↦ ∫ x, f x ∂μ` for every continuous `f : C(Ω, ℝ)`. -/
theorem exists_isMinOn_integral_of_isClosed {K : Set (ProbabilityMeasure Ω)}
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (f : C(Ω, ℝ)) :
    ∃ μ₀ ∈ K, ∀ μ ∈ K, ∫ x, f x ∂(μ₀ : Measure Ω) ≤ ∫ x, f x ∂(μ : Measure Ω) := by
  have hcont : Continuous (fun μ : ProbabilityMeasure Ω ↦ ∫ x, f x ∂(μ : Measure Ω)) := by
    rw [continuous_iff_continuousAt]
    intro μ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ))) (BoundedContinuousFunction.mkOfCompact f)
  exact hK_closed.isCompact.exists_isMinOn hK_ne hcont.continuousOn

/-- By Krein–Milman, a nonempty weak-$*$ closed measure-convex subset `K` of `ProbabilityMeasure Ω`
attains the minimum of `μ ↦ ∫ x, f x ∂μ` at an extreme point of `K`. -/
theorem exists_extreme_isMinOn_integral_of_isClosed
    {K : Set (ProbabilityMeasure Ω)} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (_hK_conv : ∀ μ₁ ∈ K, ∀ μ₂ ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ μ : ProbabilityMeasure Ω,
        (μ : Measure Ω) =
          ENNReal.ofReal a • (μ₁ : Measure Ω) + ENNReal.ofReal b • (μ₂ : Measure Ω) →
        μ ∈ K)
    (f : C(Ω, ℝ)) :
    ∃ μ₀ ∈ K,
      (∀ μ ∈ K, ∫ x, f x ∂(μ₀ : Measure Ω) ≤ ∫ x, f x ∂(μ : Measure Ω)) ∧
      (∀ μ₁ ∈ K, ∀ μ₂ ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        (μ₀ : Measure Ω) =
          ENNReal.ofReal a • (μ₁ : Measure Ω) + ENNReal.ofReal b • (μ₂ : Measure Ω) →
        μ₁ = μ₀ ∧ μ₂ = μ₀) := by
  obtain ⟨μ_min, hμ_min_mem, hμ_min⟩ := exists_isMinOn_integral_of_isClosed hK_closed hK_ne f
  let m : ℝ := ∫ x, f x ∂(μ_min : Measure Ω)
  let K_min : Set (ProbabilityMeasure Ω) :=
    {μ ∈ K | ∫ x, f x ∂(μ : Measure Ω) = m}
  have hcont : Continuous (fun μ : ProbabilityMeasure Ω ↦ ∫ x, f x ∂(μ : Measure Ω)) := by
    rw [continuous_iff_continuousAt]
    intro μ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ))) (BoundedContinuousFunction.mkOfCompact f)
  have hK_min_closed : IsClosed K_min :=
    hK_closed.inter (isClosed_eq hcont continuous_const)
  have hK_min_ne : K_min.Nonempty := ⟨μ_min, hμ_min_mem, rfl⟩
  let S : Set (WeakDual ℝ C(Ω, ℝ)) := probToWeakDual Ω '' K_min
  have hS_comp : IsCompact S := hK_min_closed.isCompact.image probToWeakDual_continuous
  have hS_ne : S.Nonempty := hK_min_ne.image _
  obtain ⟨l₀, hl₀_ext⟩ := hS_comp.extremePoints_nonempty hS_ne
  obtain ⟨⟨μ₀, hμ₀_mem, hμ₀_eq⟩, hl₀_min⟩ := hl₀_ext
  refine ⟨μ₀, hμ₀_mem.1, ?_, ?_⟩
  · intro μ hμ
    rw [hμ₀_mem.2]
    exact hμ_min μ hμ
  · intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab hcomb
    have hint1 : Integrable f (μ₁ : Measure Ω) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hint2 : Integrable f (μ₂ : Measure Ω) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hm_combo : m = a * ∫ x, f x ∂(μ₁ : Measure Ω) + b * ∫ x, f x ∂(μ₂ : Measure Ω) := by
      rw [← hμ₀_mem.2, hcomb,
        integral_add_measure (hint1.smul_measure ENNReal.ofReal_ne_top)
          (hint2.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
      rfl
    have hle1 : m ≤ ∫ x, f x ∂(μ₁ : Measure Ω) := hμ_min μ₁ hμ₁
    have hle2 : m ≤ ∫ x, f x ∂(μ₂ : Measure Ω) := hμ_min μ₂ hμ₂
    have hm_sum : a * m + b * m = m := by linear_combination m * hab
    have heq1 : ∫ x, f x ∂(μ₁ : Measure Ω) = m := by
      refine le_antisymm ?_ hle1
      by_contra hnot
      push Not at hnot
      have h1 : a * m < a * ∫ x, f x ∂(μ₁ : Measure Ω) := mul_lt_mul_of_pos_left hnot ha
      have h2 : b * m ≤ b * ∫ x, f x ∂(μ₂ : Measure Ω) := mul_le_mul_of_nonneg_left hle2 hb.le
      linarith
    have heq2 : ∫ x, f x ∂(μ₂ : Measure Ω) = m := by
      refine le_antisymm ?_ hle2
      by_contra hnot
      push Not at hnot
      have h1 : a * m ≤ a * ∫ x, f x ∂(μ₁ : Measure Ω) := mul_le_mul_of_nonneg_left hle1 ha.le
      have h2 : b * m < b * ∫ x, f x ∂(μ₂ : Measure Ω) := mul_lt_mul_of_pos_left hnot hb
      linarith
    have hμ₁_min : μ₁ ∈ K_min := ⟨hμ₁, heq1⟩
    have hμ₂_min : μ₂ ∈ K_min := ⟨hμ₂, heq2⟩
    have hl_combo : l₀ = a • probToWeakDual Ω μ₁ + b • probToWeakDual Ω μ₂ := by
      rw [← hμ₀_eq]
      exact probToWeakDual_convex_combo ha.le hb.le hcomb
    have hopen1 : l₀ ∈ openSegment ℝ (probToWeakDual Ω μ₁) (probToWeakDual Ω μ₂) :=
      ⟨a, b, ha, hb, hab, hl_combo.symm⟩
    have hopen2 : l₀ ∈ openSegment ℝ (probToWeakDual Ω μ₂) (probToWeakDual Ω μ₁) := by
      rwa [openSegment_symm]
    have h1 := hl₀_min (mem_image_of_mem _ hμ₁_min) (mem_image_of_mem _ hμ₂_min) hopen1
    have h2 := hl₀_min (mem_image_of_mem _ hμ₂_min) (mem_image_of_mem _ hμ₁_min) hopen2
    refine ⟨probToWeakDual_injective (h1.trans hμ₀_eq.symm),
      probToWeakDual_injective (h2.trans hμ₀_eq.symm)⟩

end WeakStarAttainment

/-! ### 3. Attainment of $\bar{\rho}$ and metric properties (Rem. 3.2, Lem. 3.4–3.5, Cor. 3.6) -/

section RhoBarMetricProperties

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The product measure `μ.prod ν` belongs to `BinaryJoinings G X Y μ ν`, so the set of binary
joinings is always nonempty. -/
theorem binaryJoinings_nonempty [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
    (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν] :
    (BinaryJoinings G X Y μ ν).Nonempty := by
  refine ⟨μ.prod ν, inferInstance, ⟨fun g s hs ↦ ?_⟩,
    by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩
  have hmeas_smul : Measurable (fun p : X × Y ↦ g • p) :=
    (measurable_const_smul g).prodMap (measurable_const_smul g)
  have hprod_map : (μ.prod ν).map (fun p : X × Y ↦ g • p) = μ.prod ν := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hmeas_smul (hA.prod hB)]
    have hpre : (fun p : X × Y ↦ g • p) ⁻¹' (A ×ˢ B) = ((g • ·) ⁻¹' A) ×ˢ ((g • ·) ⁻¹' B) := rfl
    rw [hpre, Measure.prod_prod,
      (inferInstance : SMulInvariantMeasure G X μ).measure_preimage_smul g hA,
      (inferInstance : SMulInvariantMeasure G Y ν).measure_preimage_smul g hB]
  rw [← Measure.map_apply hmeas_smul hs, hprod_map]

/-- The set of probability measures on `X × Y` belonging to `BinaryJoinings G X Y μ ν` is weak-$*$
closed when `G` acts continuously on compact metric spaces `X` and `Y`. -/
theorem isClosed_binaryJoinings_probSet
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (μ : Measure X) (ν : Measure Y) :
    IsClosed {lam : ProbabilityMeasure (X × Y) |
      (lam : Measure (X × Y)) ∈ BinaryJoinings G X Y μ ν} := by
  have hfst_cont :
      Continuous (fun lam : ProbabilityMeasure (X × Y) ↦ lam.map (Prod.fst : X × Y → X)) :=
    ProbabilityMeasure.continuous_map continuous_fst
  have hsnd_cont :
      Continuous (fun lam : ProbabilityMeasure (X × Y) ↦ lam.map (Prod.snd : X × Y → Y)) :=
    ProbabilityMeasure.continuous_map continuous_snd
  have hsmul_cont : ∀ g : G, Continuous (fun lam : ProbabilityMeasure (X × Y) ↦
      lam.map (fun p : X × Y ↦ g • p)) :=
    fun g ↦
      ProbabilityMeasure.continuous_map
        ((continuous_const_smul g : Continuous (fun x : X ↦ g • x)).prodMap
          (continuous_const_smul g : Continuous (fun y : Y ↦ g • y)))
  have heq : {lam : ProbabilityMeasure (X × Y) |
        (lam : Measure (X × Y)) ∈ BinaryJoinings G X Y μ ν} =
      {lam : ProbabilityMeasure (X × Y) |
        (lam.map (Prod.fst : X × Y → X) : Measure X) = μ} ∩
      {lam : ProbabilityMeasure (X × Y) |
        (lam.map (Prod.snd : X × Y → Y) : Measure Y) = ν} ∩
      ⋂ g : G, {lam : ProbabilityMeasure (X × Y) |
        lam.map (fun p : X × Y ↦ g • p) = lam} := by
    ext lam
    simp only [mem_ofPred_eq, mem_binaryJoinings_iff, mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨_, hinv, hfst, hsnd⟩ ↦ ⟨⟨hfst, hsnd⟩, fun g ↦ Subtype.ext ?_⟩,
      fun ⟨⟨hfst, hsnd⟩, hinv⟩ ↦ ⟨lam.prop, ⟨fun g s hs ↦ ?_⟩, hfst, hsnd⟩⟩
    · have hmeas : Measurable (fun p : X × Y ↦ g • p) :=
        (measurable_const_smul g).prodMap (measurable_const_smul g)
      change Measure.map (fun p : X × Y ↦ g • p) (lam : Measure (X × Y)) = (lam : Measure (X × Y))
      ext s hs
      rw [Measure.map_apply hmeas hs]
      exact hinv.measure_preimage_smul g hs
    · have hg := congrArg (fun p : ProbabilityMeasure (X × Y) ↦ (p : Measure (X × Y)) s) (hinv g)
      change Measure.map (fun p : X × Y ↦ g • p) (lam : Measure (X × Y)) s =
        (lam : Measure (X × Y)) s at hg
      have hmeas : Measurable (fun p : X × Y ↦ g • p) :=
        (measurable_const_smul g).prodMap (measurable_const_smul g)
      rw [Measure.map_apply hmeas hs] at hg
      exact hg
  rw [heq]
  have hfst_closed : IsClosed {lam : ProbabilityMeasure (X × Y) |
      (lam.map (Prod.fst : X × Y → X) : Measure X) = μ} := by
    by_cases hμ : IsProbabilityMeasure μ
    · let μP : ProbabilityMeasure X := ⟨μ, hμ⟩
      have heq1 : {lam : ProbabilityMeasure (X × Y) |
          (lam.map (Prod.fst : X × Y → X) : Measure X) = μ} =
          (fun lam : ProbabilityMeasure (X × Y) ↦ lam.map (Prod.fst : X × Y → X)) ⁻¹' {μP} := by
        ext lam
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [heq1]
      exact isClosed_singleton.preimage hfst_cont
    · have hemp : {lam : ProbabilityMeasure (X × Y) |
          (lam.map (Prod.fst : X × Y → X) : Measure X) = μ} = ∅ := by
        ext lam
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro rfl
        exact hμ inferInstance
      rw [hemp]
      exact isClosed_empty
  have hsnd_closed : IsClosed {lam : ProbabilityMeasure (X × Y) |
      (lam.map (Prod.snd : X × Y → Y) : Measure Y) = ν} := by
    by_cases hν : IsProbabilityMeasure ν
    · let νP : ProbabilityMeasure Y := ⟨ν, hν⟩
      have heq2 : {lam : ProbabilityMeasure (X × Y) |
          (lam.map (Prod.snd : X × Y → Y) : Measure Y) = ν} =
          (fun lam : ProbabilityMeasure (X × Y) ↦ lam.map (Prod.snd : X × Y → Y)) ⁻¹' {νP} := by
        ext lam
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [heq2]
      exact isClosed_singleton.preimage hsnd_cont
    · have hemp : {lam : ProbabilityMeasure (X × Y) |
          (lam.map (Prod.snd : X × Y → Y) : Measure Y) = ν} = ∅ := by
        ext lam
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro rfl
        exact hν inferInstance
      rw [hemp]
      exact isClosed_empty
  exact (hfst_closed.inter hsnd_closed).inter
    (isClosed_iInter fun g ↦ isClosed_eq (hsmul_cont g) continuous_id)

/-- **Remark 3.2 (Joining attainment of $\bar{\rho}$)**: For any `G`-invariant probability measures
`μ` and `ν` on a compact metric space `X`, there exists a joining `lam ∈ BinaryJoinings G X X μ ν`
attaining `∫ z, dist z.1 z.2 ∂lam = rhoBar G X μ ν`. -/
theorem exists_mem_binaryJoinings_integral_dist_eq_rhoBar
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G X ν] :
    ∃ lam ∈ BinaryJoinings G X X μ ν, ∫ z, dist z.1 z.2 ∂lam = rhoBar G X μ ν := by
  let K : Set (ProbabilityMeasure (X × X)) :=
    {lam | (lam : Measure (X × X)) ∈ BinaryJoinings G X X μ ν}
  obtain ⟨lam₀, hlam₀⟩ := binaryJoinings_nonempty (G := G) μ ν
  have hK_ne : K.Nonempty := ⟨⟨lam₀, hlam₀.1⟩, hlam₀⟩
  let dCont : C(X × X, ℝ) := ⟨fun z ↦ dist z.1 z.2, continuous_fst.dist continuous_snd⟩
  obtain ⟨lam_min, hlam_min_mem, hlam_min⟩ :=
    exists_isMinOn_integral_of_isClosed (isClosed_binaryJoinings_probSet μ ν) hK_ne dCont
  refine ⟨lam_min, hlam_min_mem, le_antisymm ?_
    (rhoBar_le_integral_of_mem_binaryJoinings hlam_min_mem)⟩
  refine le_csInf (Set.Nonempty.image _ ⟨lam₀, hlam₀⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hlam_min ⟨lam, hlam.1⟩ hlam

/-- **Remark 3.2 (Ergodic joining attainment of $\bar{\rho}$)**: When `μ` and `ν` are ergodic
`G`-invariant probability measures for a countable group `G` on a compact metric space `X`,
`rhoBar G X μ ν` is attained by an ergodic joining `lam ∈ BinaryJoinings G X X μ ν`. -/
theorem exists_ergodic_mem_binaryJoinings_integral_dist_eq_rhoBar [Countable G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [ErgodicSMul G X μ] [ErgodicSMul G X ν] :
    ∃ lam ∈ BinaryJoinings G X X μ ν,
      ErgodicSMul G (X × X) lam ∧ ∫ z, dist z.1 z.2 ∂lam = rhoBar G X μ ν := by
  let K : Set (ProbabilityMeasure (X × X)) :=
    {lam | (lam : Measure (X × X)) ∈ BinaryJoinings G X X μ ν}
  obtain ⟨lam₀, hlam₀⟩ := binaryJoinings_nonempty (G := G) μ ν
  have hK_ne : K.Nonempty := ⟨⟨lam₀, hlam₀.1⟩, hlam₀⟩
  have hK_conv : ∀ lam₁ ∈ K, ∀ lam₂ ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ lam : ProbabilityMeasure (X × X),
        (lam : Measure (X × X)) =
          ENNReal.ofReal a • (lam₁ : Measure (X × X)) +
            ENNReal.ofReal b • (lam₂ : Measure (X × X)) →
        lam ∈ K := by
    intro lam₁ h1 lam₂ h2 a b ha hb hab lam hcomb
    rcases h1 with ⟨_, hinv1, hfst1, hsnd1⟩
    rcases h2 with ⟨_, hinv2, hfst2, hsnd2⟩
    refine ⟨lam.prop, ⟨fun g s hs ↦ ?_⟩, ?_, ?_⟩
    · simp [hcomb, hinv1.measure_preimage_smul g hs, hinv2.measure_preimage_smul g hs]
    · ext s hs
      rw [Measure.map_apply measurable_fst hs, hcomb, add_apply, smul_apply, smul_apply,
        ← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_fst hs,
        hfst1, hfst2, smul_eq_mul, smul_eq_mul, ← add_mul, ← ENNReal.ofReal_add ha hb,
        hab, ENNReal.ofReal_one, one_mul]
    · ext s hs
      rw [Measure.map_apply measurable_snd hs, hcomb, add_apply, smul_apply, smul_apply,
        ← Measure.map_apply measurable_snd hs, ← Measure.map_apply measurable_snd hs,
        hsnd1, hsnd2, smul_eq_mul, smul_eq_mul, ← add_mul, ← ENNReal.ofReal_add ha hb,
        hab, ENNReal.ofReal_one, one_mul]
  let dCont : C(X × X, ℝ) := ⟨fun z ↦ dist z.1 z.2, continuous_fst.dist continuous_snd⟩
  obtain ⟨lam_min, hlam_min_mem, hlam_min, hlam_ext⟩ :=
    exists_extreme_isMinOn_integral_of_isClosed
      (isClosed_binaryJoinings_probSet μ ν) hK_ne hK_conv dCont
  have herg_lam : ErgodicSMul G (X × X) (lam_min : Measure (X × X)) := by
    rw [ErgodicSMul.iff_mem_extremePoints]
    refine ⟨TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
      ⟨hlam_min_mem.2.1, measure_univ⟩, ?_⟩
    rintro ρ₁ hρ₁_mem ρ₂ hρ₂_mem hopen
    rw [TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff] at hρ₁_mem hρ₂_mem
    rcases hρ₁_mem with ⟨hinv₁, huniv₁⟩
    rcases hρ₂_mem with ⟨hinv₂, huniv₂⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
    have hp₁ : IsProbabilityMeasure ρ₁ := ⟨huniv₁⟩
    have hp₂ : IsProbabilityMeasure ρ₂ := ⟨huniv₂⟩
    have hμ_ext := (ErgodicSMul.iff_mem_extremePoints (G := G) (X := X) (μ := μ)).mp inferInstance
    have hν_ext := (ErgodicSMul.iff_mem_extremePoints (G := G) (X := X) (μ := ν)).mp inferInstance
    have hfst₁_inv : SMulInvariantMeasure G X (ρ₁.map Prod.fst) :=
      ⟨fun g s hs ↦ by
        rw [Measure.map_apply measurable_fst hs,
          Measure.map_apply measurable_fst ((measurable_const_smul g) hs)]
        exact hinv₁.measure_preimage_smul g (measurable_fst hs)⟩
    have hfst₂_inv : SMulInvariantMeasure G X (ρ₂.map Prod.fst) :=
      ⟨fun g s hs ↦ by
        rw [Measure.map_apply measurable_fst hs,
          Measure.map_apply measurable_fst ((measurable_const_smul g) hs)]
        exact hinv₂.measure_preimage_smul g (measurable_fst hs)⟩
    have hsnd₁_inv : SMulInvariantMeasure G X (ρ₁.map Prod.snd) :=
      ⟨fun g s hs ↦ by
        rw [Measure.map_apply measurable_snd hs,
          Measure.map_apply measurable_snd ((measurable_const_smul g) hs)]
        exact hinv₁.measure_preimage_smul g (measurable_snd hs)⟩
    have hsnd₂_inv : SMulInvariantMeasure G X (ρ₂.map Prod.snd) :=
      ⟨fun g s hs ↦ by
        rw [Measure.map_apply measurable_snd hs,
          Measure.map_apply measurable_snd ((measurable_const_smul g) hs)]
        exact hinv₂.measure_preimage_smul g (measurable_snd hs)⟩
    have hfst_open : μ ∈ openSegment ℝ≥0∞ (ρ₁.map Prod.fst) (ρ₂.map Prod.fst) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext s hs
      have hmap := congrArg (fun m : Measure (X × X) ↦ m (Prod.fst ⁻¹' s)) hcomb
      simp only [add_apply, smul_apply] at hmap ⊢
      rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs, hmap,
        ← Measure.map_apply measurable_fst hs, hlam_min_mem.2.2.1]
    have hsnd_open : ν ∈ openSegment ℝ≥0∞ (ρ₁.map Prod.snd) (ρ₂.map Prod.snd) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext s hs
      have hmap := congrArg (fun m : Measure (X × X) ↦ m (Prod.snd ⁻¹' s)) hcomb
      simp only [add_apply, smul_apply] at hmap ⊢
      rw [Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd hs, hmap,
        ← Measure.map_apply measurable_snd hs, hlam_min_mem.2.2.2]
    have hfst_open_sym : μ ∈ openSegment ℝ≥0∞ (ρ₂.map Prod.fst) (ρ₁.map Prod.fst) := by
      obtain ⟨c, d, hc, hd, hcd, heq_cd⟩ := hfst_open
      exact ⟨d, c, hd, hc, add_comm d c ▸ hcd,
        add_comm (c • ρ₁.map Prod.fst) (d • ρ₂.map Prod.fst) ▸ heq_cd⟩
    have hsnd_open_sym : ν ∈ openSegment ℝ≥0∞ (ρ₂.map Prod.snd) (ρ₁.map Prod.snd) := by
      obtain ⟨c, d, hc, hd, hcd, heq_cd⟩ := hsnd_open
      exact ⟨d, c, hd, hc, add_comm d c ▸ hcd,
        add_comm (c • ρ₁.map Prod.snd) (d • ρ₂.map Prod.snd) ▸ heq_cd⟩
    have hfst_mem₁ := TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
      ⟨hfst₁_inv, by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, huniv₁]⟩
    have hfst_mem₂ := TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
      ⟨hfst₂_inv, by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, huniv₂]⟩
    have hsnd_mem₁ := TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
      ⟨hsnd₁_inv, by
        rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, huniv₁]⟩
    have hsnd_mem₂ := TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
      ⟨hsnd₂_inv, by
        rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, huniv₂]⟩
    have hfst_eq₁ : ρ₁.map Prod.fst = μ := hμ_ext.2 hfst_mem₁ hfst_mem₂ hfst_open
    have hfst_eq₂ : ρ₂.map Prod.fst = μ := hμ_ext.2 hfst_mem₂ hfst_mem₁ hfst_open_sym
    have hsnd_eq₁ : ρ₁.map Prod.snd = ν := hν_ext.2 hsnd_mem₁ hsnd_mem₂ hsnd_open
    have hsnd_eq₂ : ρ₂.map Prod.snd = ν := hν_ext.2 hsnd_mem₂ hsnd_mem₁ hsnd_open_sym
    have hρ₁_K : (⟨ρ₁, hp₁⟩ : ProbabilityMeasure (X × X)) ∈ K :=
      ⟨hp₁, hinv₁, hfst_eq₁, hsnd_eq₁⟩
    have hρ₂_K : (⟨ρ₂, hp₂⟩ : ProbabilityMeasure (X × X)) ∈ K :=
      ⟨hp₂, hinv₂, hfst_eq₂, hsnd_eq₂⟩
    have ha_ne : a ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at hab
      exact ENNReal.top_ne_one hab
    have hb_ne : b ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hab
      exact ENNReal.top_ne_one hab
    have hreal_ab : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
    have hcomb_real : (lam_min : Measure (X × X)) =
        ENNReal.ofReal a.toReal • ρ₁ + ENNReal.ofReal b.toReal • ρ₂ := by
      rw [ENNReal.ofReal_toReal ha_ne, ENNReal.ofReal_toReal hb_ne, hcomb.symm]
    have h12 := hlam_ext ⟨ρ₁, hp₁⟩ hρ₁_K ⟨ρ₂, hp₂⟩ hρ₂_K a.toReal b.toReal
      (ENNReal.toReal_pos ha.ne' ha_ne) (ENNReal.toReal_pos hb.ne' hb_ne) hreal_ab hcomb_real
    exact congrArg Subtype.val h12.1
  refine ⟨lam_min, hlam_min_mem, herg_lam, le_antisymm ?_
    (rhoBar_le_integral_of_mem_binaryJoinings hlam_min_mem)⟩
  refine le_csInf (Set.Nonempty.image _ ⟨lam₀, hlam₀⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact hlam_min ⟨lam, hlam.1⟩ hlam

/-- **Lemma 3.4 (`\label{ozn}`)**: For `G`-invariant probability measures `μ` and `ν` on a compact
metric space `X`, `rhoBar G X μ ν = 0 ↔ μ = ν`. -/
theorem rhoBar_eq_zero_iff
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G X ν] :
    rhoBar G X μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hzero
    obtain ⟨lam, ⟨hprob, _, hfst, hsnd⟩, hint_zero⟩ :=
      exists_mem_binaryJoinings_integral_dist_eq_rhoBar (G := G) μ ν
    have _ : IsProbabilityMeasure lam := hprob
    rw [hzero] at hint_zero
    have hae_dist : ∀ᵐ z ∂lam, dist z.1 z.2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ dist_nonneg)
        ((continuous_fst.dist continuous_snd).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).mp hint_zero
    have hae_eq : ∀ᵐ z ∂lam, z.1 = z.2 := by
      filter_upwards [hae_dist] with z hz
      exact dist_eq_zero.mp hz
    ext s hs
    have hpre_ae : Prod.fst ⁻¹' s =ᵐ[lam] Prod.snd ⁻¹' s := by
      filter_upwards [hae_eq] with z hz
      simp [hz]
    rw [← hfst, ← hsnd, Measure.map_apply measurable_fst hs, Measure.map_apply measurable_snd hs]
    exact measure_congr hpre_ae
  · rintro rfl
    refine le_antisymm ?_ (rhoBar_nonneg G X μ μ)
    let diag : X → X × X := fun x ↦ (x, x)
    have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
    have hdiag_mem : μ.map diag ∈ BinaryJoinings G X X μ μ := by
      refine ⟨⟨by rw [Measure.map_apply hdiag_meas MeasurableSet.univ, preimage_univ,
        measure_univ]⟩, ⟨fun g s hs ↦ ?_⟩,
        by rw [Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id,
        by rw [Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id⟩
      have hsmul_meas : Measurable (fun p : X × X ↦ g • p) :=
        (measurable_const_smul g).prodMap (measurable_const_smul g)
      rw [Measure.map_apply hdiag_meas hs,
        Measure.map_apply hdiag_meas (hs.preimage hsmul_meas)]
      have hpre : diag ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (diag ⁻¹' s) := by
        ext x; rfl
      rw [hpre]
      exact (inferInstance : SMulInvariantMeasure G X μ).measure_preimage_smul g
        (hdiag_meas hs)
    calc rhoBar G X μ μ
        ≤ ∫ z, dist z.1 z.2 ∂(μ.map diag) :=
          rhoBar_le_integral_of_mem_binaryJoinings hdiag_mem
      _ = ∫ x, dist x x ∂μ :=
          integral_map hdiag_meas.aemeasurable
            (continuous_fst.dist continuous_snd).measurable.aestronglyMeasurable
      _ = 0 := by simp

private lemma swap_mem_binaryJoinings
    [MeasurableSpace X]
    [MeasurableConstSMul G X]
    {α β : Measure X} {lam : Measure (X × X)}
    (hlam : lam ∈ BinaryJoinings G X X α β) :
    lam.map Prod.swap ∈ BinaryJoinings G X X β α := by
  rcases hlam with ⟨_, hinv, hfst, hsnd⟩
  refine ⟨⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ,
    measure_univ]⟩, ⟨fun g s hs ↦ ?_⟩, ?_, ?_⟩
  · have hsmul_meas : Measurable (fun p : X × X ↦ g • p) :=
      (measurable_const_smul g).prodMap (measurable_const_smul g)
    rw [Measure.map_apply measurable_swap hs,
      Measure.map_apply measurable_swap (hs.preimage hsmul_meas)]
    have hpre : Prod.swap ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (Prod.swap ⁻¹' s) := by
      ext ⟨a, b⟩; rfl
    rw [hpre]
    exact hinv.measure_preimage_smul g (measurable_swap hs)
  · rw [Measure.map_map measurable_fst measurable_swap]; exact hsnd
  · rw [Measure.map_map measurable_snd measurable_swap]; exact hfst

/-- **Lemma 3.5 (`\label{triangle}`)**: The function `rhoBar G X` satisfies the triangle
inequality on `G`-invariant Borel probability measures on a compact metric space `X`. -/
theorem rhoBar_triangle
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    (μ η ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G X η] [SMulInvariantMeasure G X ν] :
    rhoBar G X μ ν ≤ rhoBar G X μ η + rhoBar G X η ν := by
  obtain ⟨π₁₂, hπ₁₂_mem, hπ₁₂_int⟩ :=
    exists_mem_binaryJoinings_integral_dist_eq_rhoBar (G := G) μ η
  obtain ⟨π₂₃, hπ₂₃_mem, hπ₂₃_int⟩ :=
    exists_mem_binaryJoinings_integral_dist_eq_rhoBar (G := G) η ν
  have _ : IsProbabilityMeasure π₁₂ := hπ₁₂_mem.1
  have _ : IsProbabilityMeasure π₂₃ := hπ₂₃_mem.1
  have hπ₂₁_mem := swap_mem_binaryJoinings hπ₁₂_mem
  let π₂₁ : Measure (X × X) := π₁₂.map Prod.swap
  have _ : IsProbabilityMeasure π₂₁ := hπ₂₁_mem.1
  have hX_ne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hu := measure_univ (μ := η)
    simp [Set.univ_eq_empty_iff.mpr hemp] at hu
  obtain ⟨x₀⟩ := hX_ne
  have _ : Nonempty X := ⟨x₀⟩
  let κ₁ : Kernel X X := π₂₁.condKernel
  let κ₃ : Kernel X X := π₂₃.condKernel
  have hκ₁_dis : η ⊗ₘ κ₁ = π₂₁ := by
    have hfst21 : π₂₁.fst = η := hπ₂₁_mem.2.2.1
    rw [← hfst21]
    exact Measure.disintegrate π₂₁ π₂₁.condKernel
  have hκ₃_dis : η ⊗ₘ κ₃ = π₂₃ := by
    have hfst23 : π₂₃.fst = η := hπ₂₃_mem.2.2.1
    rw [← hfst23]
    exact Measure.disintegrate π₂₃ π₂₃.condKernel
  let κ : Kernel X (X × X) := κ₁ ×ₖ κ₃
  let ζ : Measure (X × (X × X)) := η ⊗ₘ κ
  have hζ_fst_pair : ζ.map (Prod.map id Prod.fst) = π₂₁ := by
    rw [← hκ₁_dis]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
      Measure.compProd_apply ((measurable_id.prodMap measurable_fst) hs),
      Measure.compProd_apply hs]
    refine lintegral_congr fun y ↦ ?_
    have hpre : (Prod.mk y : X × X → X × (X × X)) ⁻¹'
        ((Prod.map id (Prod.fst : X × X → X)) ⁻¹' s) =
        (Prod.fst : X × X → X) ⁻¹' (Prod.mk y ⁻¹' s) := by
      ext ⟨x, z⟩; rfl
    rw [hpre, ← Measure.map_apply measurable_fst (hs.preimage measurable_prodMk_left),
      Kernel.prod_apply, Measure.map_fst_prod]
    simp
  have hζ_snd_pair : ζ.map (Prod.map id Prod.snd) = π₂₃ := by
    rw [← hκ₃_dis]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hs,
      Measure.compProd_apply ((measurable_id.prodMap measurable_snd) hs),
      Measure.compProd_apply hs]
    refine lintegral_congr fun y ↦ ?_
    have hpre : (Prod.mk y : X × X → X × (X × X)) ⁻¹'
        ((Prod.map id (Prod.snd : X × X → X)) ⁻¹' s) =
        (Prod.snd : X × X → X) ⁻¹' (Prod.mk y ⁻¹' s) := by
      ext ⟨x, z⟩; rfl
    rw [hpre, ← Measure.map_apply measurable_snd (hs.preimage measurable_prodMk_left),
      Kernel.prod_apply, Measure.map_snd_prod]
    simp
  let π₁₃ : Measure (X × X) := ζ.snd
  have hπ₁₃_mem : π₁₃ ∈ BinaryJoinings G X X μ ν := by
    refine ⟨inferInstance, ⟨fun g s hs ↦ ?_⟩, ?_, ?_⟩
    · have hκ₁_equiv : ∀ᵐ y ∂η, (κ₁ (g⁻¹ • y)).map (g • ·) = κ₁ y := by
        let κ₁' : Kernel X X :=
          (ProbabilityTheory.Kernel.comap κ₁ (g⁻¹ • ·) (measurable_const_smul g⁻¹)).map (g • ·)
        have hdis' : π₂₁ = π₂₁.fst ⊗ₘ κ₁' := by
          have hfst21 : π₂₁.fst = η := hπ₂₁_mem.2.2.1
          rw [hfst21]
          ext t ht
          have hsmul21 : Measurable (fun p : X × X ↦ g • p) :=
            (measurable_const_smul g).prodMap (measurable_const_smul g)
          have hmap21 : π₂₁.map (fun p : X × X ↦ g • p) = π₂₁ := by
            ext u hu
            rw [Measure.map_apply hsmul21 hu]
            exact hπ₂₁_mem.2.1.measure_preimage_smul g hu
          rw [← hmap21, Measure.map_apply hsmul21 ht, ← hκ₁_dis,
            Measure.compProd_apply (hsmul21 ht), Measure.compProd_apply ht]
          have hη_mp : MeasurePreserving (g⁻¹ • · : X → X) η η :=
            measurePreserving_smul g⁻¹ η
          rw [← hη_mp.lintegral_comp_emb (Homeomorph.smul g⁻¹).measurableEmbedding]
          refine lintegral_congr fun y ↦ ?_
          have hpre1 : Prod.mk (g⁻¹ • y) ⁻¹' ((fun p : X × X ↦ g • p) ⁻¹' t) =
              (g • ·) ⁻¹' (Prod.mk y ⁻¹' t) := by
            ext x
            simp only [mem_preimage, Prod.smul_mk, smul_inv_smul]
          rw [hpre1,
            ← Measure.map_apply (measurable_const_smul g) (ht.preimage measurable_prodMk_left)]
          dsimp only [κ₁']
          rw [ProbabilityTheory.Kernel.map_apply _ (measurable_const_smul g),
            ProbabilityTheory.Kernel.comap_apply]
        have hae : ∀ᵐ y ∂(π₂₁.map Prod.fst), κ₁' y = π₂₁.condKernel y :=
          ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₁' hdis'
        rw [hπ₂₁_mem.2.2.1] at hae
        filter_upwards [hae] with y hy
        dsimp only [κ₁'] at hy
        rw [ProbabilityTheory.Kernel.map_apply _ (measurable_const_smul g),
          ProbabilityTheory.Kernel.comap_apply] at hy
        exact hy
      have hκ₃_equiv : ∀ᵐ y ∂η, (κ₃ (g⁻¹ • y)).map (g • ·) = κ₃ y := by
        let κ₃' : Kernel X X :=
          (ProbabilityTheory.Kernel.comap κ₃ (g⁻¹ • ·) (measurable_const_smul g⁻¹)).map (g • ·)
        have hdis' : π₂₃ = π₂₃.fst ⊗ₘ κ₃' := by
          have hfst23 : π₂₃.fst = η := hπ₂₃_mem.2.2.1
          rw [hfst23]
          ext t ht
          have hsmul23 : Measurable (fun p : X × X ↦ g • p) :=
            (measurable_const_smul g).prodMap (measurable_const_smul g)
          have hmap23 : π₂₃.map (fun p : X × X ↦ g • p) = π₂₃ := by
            ext u hu
            rw [Measure.map_apply hsmul23 hu]
            exact hπ₂₃_mem.2.1.measure_preimage_smul g hu
          rw [← hmap23, Measure.map_apply hsmul23 ht, ← hκ₃_dis,
            Measure.compProd_apply (hsmul23 ht), Measure.compProd_apply ht]
          have hη_mp : MeasurePreserving (g⁻¹ • · : X → X) η η :=
            measurePreserving_smul g⁻¹ η
          rw [← hη_mp.lintegral_comp_emb (Homeomorph.smul g⁻¹).measurableEmbedding]
          refine lintegral_congr fun y ↦ ?_
          have hpre1 : Prod.mk (g⁻¹ • y) ⁻¹' ((fun p : X × X ↦ g • p) ⁻¹' t) =
              (g • ·) ⁻¹' (Prod.mk y ⁻¹' t) := by
            ext x
            simp only [mem_preimage, Prod.smul_mk, smul_inv_smul]
          rw [hpre1,
            ← Measure.map_apply (measurable_const_smul g) (ht.preimage measurable_prodMk_left)]
          dsimp only [κ₃']
          rw [ProbabilityTheory.Kernel.map_apply _ (measurable_const_smul g),
            ProbabilityTheory.Kernel.comap_apply]
        have hae : ∀ᵐ y ∂(π₂₃.map Prod.fst), κ₃' y = π₂₃.condKernel y :=
          ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₃' hdis'
        rw [hπ₂₃_mem.2.2.1] at hae
        filter_upwards [hae] with y hy
        dsimp only [κ₃'] at hy
        rw [ProbabilityTheory.Kernel.map_apply _ (measurable_const_smul g),
          ProbabilityTheory.Kernel.comap_apply] at hy
        exact hy
      rw [Measure.snd_apply ((measurable_const_smul g) hs), Measure.snd_apply hs,
        Measure.compProd_apply (measurable_snd ((measurable_const_smul g) hs)),
        Measure.compProd_apply (measurable_snd hs)]
      have hη_mp : MeasurePreserving (g⁻¹ • · : X → X) η η :=
        measurePreserving_smul g⁻¹ η
      rw [← hη_mp.lintegral_comp_emb (Homeomorph.smul g⁻¹).measurableEmbedding]
      refine lintegral_congr_ae ?_
      filter_upwards [hκ₁_equiv, hκ₃_equiv] with y hy1 hy3
      have hpre_s1 : Prod.mk (g⁻¹ • y) ⁻¹' (Prod.snd ⁻¹' ((fun p : X × X ↦ g • p) ⁻¹' s)) =
          (fun p : X × X ↦ g • p) ⁻¹' s := by
        ext ⟨x, z⟩; rfl
      have hpre_s2 : Prod.mk y ⁻¹' (Prod.snd ⁻¹' s) = s := by
        ext ⟨x, z⟩; rfl
      have hsmul_meas : Measurable (fun p : X × X ↦ g • p) :=
        (measurable_const_smul g).prodMap (measurable_const_smul g)
      have hprod_g : ((κ₁ (g⁻¹ • y)).prod (κ₃ (g⁻¹ • y))).map (fun p : X × X ↦ g • p) =
          ((κ₁ (g⁻¹ • y)).map (g • ·)).prod ((κ₃ (g⁻¹ • y)).map (g • ·)) := by
        refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
        rw [Measure.map_apply hsmul_meas (hA.prod hB)]
        have hpreAB :
            (fun p : X × X ↦ g • p) ⁻¹' (A ×ˢ B) = ((g • ·) ⁻¹' A) ×ˢ ((g • ·) ⁻¹' B) := rfl
        rw [hpreAB, Measure.prod_prod,
          Measure.map_apply (measurable_const_smul g) hA,
          Measure.map_apply (measurable_const_smul g) hB]
      rw [hpre_s1, hpre_s2, ← Measure.map_apply hsmul_meas hs,
        Kernel.prod_apply, Kernel.prod_apply, hprod_g, hy1, hy3]
    · have hfst13 : π₁₃.map Prod.fst = (ζ.map (Prod.map id Prod.fst)).snd := by
        ext s hs
        rw [Measure.map_apply measurable_fst hs, Measure.snd_apply (measurable_fst hs),
          Measure.snd_apply hs, Measure.map_apply (measurable_id.prodMap measurable_fst)
            (measurable_snd hs)]
        rfl
      rw [hfst13, hζ_fst_pair]
      exact hπ₂₁_mem.2.2.2
    · have hsnd13 : π₁₃.map Prod.snd = (ζ.map (Prod.map id Prod.snd)).snd := by
        ext s hs
        rw [Measure.map_apply measurable_snd hs, Measure.snd_apply (measurable_snd hs),
          Measure.snd_apply hs, Measure.map_apply (measurable_id.prodMap measurable_snd)
            (measurable_snd hs)]
        rfl
      rw [hsnd13, hζ_snd_pair]
      exact hπ₂₃_mem.2.2.2
  have hint_tri : ∫ w, dist w.2.1 w.2.2 ∂ζ ≤
      (∫ w, dist w.2.1 w.1 ∂ζ) + (∫ w, dist w.1 w.2.2 ∂ζ) := by
    have hi12 : Integrable (fun w : X × X × X ↦ dist w.2.1 w.1) ζ :=
      ((continuous_snd.fst.dist continuous_fst).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hi23 : Integrable (fun w : X × X × X ↦ dist w.1 w.2.2) ζ :=
      ((continuous_fst.dist continuous_snd.snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hi13 : Integrable (fun w : X × X × X ↦ dist w.2.1 w.2.2) ζ :=
      ((continuous_snd.fst.dist continuous_snd.snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [← integral_add hi12 hi23]
    exact integral_mono hi13 (hi12.add hi23) fun w ↦ dist_triangle w.2.1 w.1 w.2.2
  have h13_eq : ∫ z, dist z.1 z.2 ∂π₁₃ = ∫ w, dist w.2.1 w.2.2 ∂ζ :=
    integral_map measurable_snd.aemeasurable
      (continuous_fst.dist continuous_snd).measurable.aestronglyMeasurable
  have h12_eq : ∫ w, dist w.2.1 w.1 ∂ζ = ∫ z, dist z.1 z.2 ∂π₁₂ := by
    have hswap : (ζ.map (Prod.map id Prod.fst)).map Prod.swap = π₁₂ := by
      rw [hζ_fst_pair, Measure.map_map measurable_swap measurable_swap]
      have hswap2 : (Prod.swap : X × X → X × X) ∘ Prod.swap = id := funext fun ⟨a, b⟩ ↦ rfl
      rw [hswap2, Measure.map_id]
    rw [← hswap, integral_map measurable_swap.aemeasurable
      (continuous_fst.dist continuous_snd).measurable.aestronglyMeasurable]
    simp_rw [Prod.fst_swap, Prod.snd_swap]
    rw [integral_map (measurable_id.prodMap measurable_fst).aemeasurable
      ((continuous_snd.dist continuous_fst).measurable.aestronglyMeasurable)]
    rfl
  have h23_eq : ∫ w, dist w.1 w.2.2 ∂ζ = ∫ z, dist z.1 z.2 ∂π₂₃ := by
    rw [← hζ_snd_pair,
      integral_map (measurable_id.prodMap measurable_snd).aemeasurable
        (continuous_fst.dist continuous_snd).measurable.aestronglyMeasurable]
    rfl
  calc rhoBar G X μ ν
      ≤ ∫ z, dist z.1 z.2 ∂π₁₃ := rhoBar_le_integral_of_mem_binaryJoinings hπ₁₃_mem
    _ = ∫ w, dist w.2.1 w.2.2 ∂ζ := h13_eq
    _ ≤ (∫ w, dist w.2.1 w.1 ∂ζ) + (∫ w, dist w.1 w.2.2 ∂ζ) := hint_tri
    _ = (∫ z, dist z.1 z.2 ∂π₁₂) + (∫ z, dist z.1 z.2 ∂π₂₃) := by rw [h12_eq, h23_eq]
    _ = rhoBar G X μ η + rhoBar G X η ν := by rw [hπ₁₂_int, hπ₂₃_int]

/-- **Corollary 3.6**: `rhoBar` equips `InvariantProbMeasure G X` with a canonical `MetricSpace`
structure on any compact metric space `X` with a continuous `G`-action. -/
@[instance_reducible]
noncomputable def instMetricSpaceInvariantProbMeasure
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X] :
    MetricSpace (InvariantProbMeasure G X) where
  dist μ ν := rhoBar G X (μ : Measure X) (ν : Measure X)
  dist_self μ := (rhoBar_eq_zero_iff (G := G) (μ : Measure X) (μ : Measure X)).mpr rfl
  dist_comm μ ν := rhoBar_comm G X (μ : Measure X) (ν : Measure X)
  dist_triangle μ η ν := rhoBar_triangle (G := G) (μ : Measure X) (η : Measure X) (ν : Measure X)
  eq_of_dist_eq_zero {μ ν} h := by
    apply InvariantProbMeasure.ext
    apply Subtype.ext
    exact (rhoBar_eq_zero_iff (G := G) (μ : Measure X) (ν : Measure X)).mp h

end RhoBarMetricProperties

end Papers.arxiv_2510_26572
