module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Xu, Wei Zhao, "Privacy-Constrained
   Signals", arXiv:2511.21196 (v1), https://arxiv.org/abs/2511.21196. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.21196/README.md.
-/

public import Papers.arxiv_2511_21196.Model
public import Papers.arxiv_2511_21196.DecompositionTheorem
public import Papers.arxiv_2511_21196.MinInformativeExt
public import Papers.arxiv_2511_21196.ExPostPrivacy
public import Papers.arxiv_2511_21196.InferentialPrivacy
public import Papers.arxiv_2511_21196.InferentialPrivacyNecessity
public import Papers.arxiv_2511_21196.PosteriorMeanPrivacy
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Source Discrepancy Counterexamples and Joint Non-Vacuity Witnesses

This module formalizes compiling counterexamples on genuine canonical carriers for the three
source discrepancies documented in `README.md#formalization-notes` (with respect to compiled
`pcs.tex`, `arXiv:2511.21196v1`), together with explicit
non-degenerate witnesses establishing joint consistency of the standing assumptions and main
theorem hypotheses:

1. **Erratum 1 (`Definition \ref{def:ip}`, Equation `(1)`, `pcs.tex`, lines 480–486)**:
   - `LiteralEq1Posterior`: the literal printed inequality
     `ν(B') / ν(B'') ≤ e^ε · (ν(B') / ν(B''))` with `ν` on both sides.
   - `literalEq1Posterior_of_nonneg`: for every `ε ≥ 0` and every `ν : ProbabilityMeasure Θ`,
     `LiteralEq1Posterior μ₀θ ε ν` holds trivially.
   - `counterexample_def_ip_eq1`: on `Θ = Bool` with fair-coin prior `boolFairPrior` and
     `ε = Real.log 2 > 0`, the full-disclosure Dirac posterior `diracProba true` satisfies
     `LiteralEq1Posterior` yet violates `inferentialPrivacyPosteriorSet boolFairPrior (Real.log 2)`.
   - Repaired statement: `IsInferentialPrivacyPosterior` (`InferentialPrivacy.lean`) and
     Proposition 2 (`dichotomyPosterior_mem_extremePoints`,
     `exists_dichotomyPosterior_of_extremePoint`).

2. **Erratum 2 (`Appendix Lemma \ref{preserving}`, `pcs.tex`, lines 601–608)**:
   - Literal Lemma `\ref{preserving}` states that for any signal `π` with `⟨π⟩^θ ∈ 𝒫`,
     `π ∈ \overline{Π}_𝒫` if and only if no conditionally privacy-preserving signal `q` given `π`
     satisfies `π ≺ π ∨ q`, omitting the frontier requirement `⟨π⟩^θ ∈ \overline{𝒫}`.
   - `counterexample_lemma_preserving`: on `Ω = Bool × Bool`, `Θ = Bool`, `θ = Prod.snd`, fair
     product prior `boolProdFairPrior`, and `𝒫 = Set.univ`, the signal `revealXSignal` revealing
     `X` completely (`⟨π⟩^θ = δ_{μ₀^θ} ∈ 𝒫 \ \overline{𝒫}`) admits no conditionally
     privacy-preserving join `revealXSignal.join q` strictly Blackwell-dominating `revealXSignal`,
     yet `revealXSignal ∉ signalFrontier (Bool × Bool) boolProdFairPrior Prod.snd Set.univ`.
   - Repaired statement: `mem_signalFrontier_iff_decomposition` (`DecompositionTheorem.lean`).

3. **Erratum 3 (`Theorem \ref{prp:least-informative-signal}`, item `(2)`, `pcs.tex`,
   lines 368–376)**:
   - Literal item `(2)` states that for `(τ ×ˢ τ)`-almost every `(μ, \hat{μ})`,
     `μ^θ = \hat{μ}^θ → μ = \hat{μ}`. When `γ` is atomless (`Ω = Bool × ℝ`, `Θ = ℝ`, `θ = Prod.snd`,
     uniform prior on `Bool × [0, 1]`), the product measure `(τ_full ×ˢ τ_full)` gives measure `0`
     to `{(μ, \hat{μ}) : μ^θ = \hat{μ}^θ}`, so item `(2)` holds vacuously for the full-disclosure
     distribution `τ_full` even though
     `¬ IsMinInformativeExt boolRealPrior Prod.snd γ_atomless τ_full`.
   - Repaired statement: `isMinInformativeExt_iff_exists_ae_section` (`MinInformativeExt.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_21196

/-! ### Shared canonical toy priors on `Bool` and `Bool × Bool` -/

section CanonicalWitnesses

private lemma diracProba_toMeasure {α : Type*} [MeasurableSpace α] (x : α) :
    (diracProba x : Measure α) = Measure.dirac x := rfl

lemma measurable_diracProba {α : Type*} [MeasurableSpace α] :
    Measurable (diracProba : α → ProbabilityMeasure α) :=
  Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun S hS ↦ by
    have h_eq : (fun x : α ↦ (Measure.dirac x) S) =
        S.indicator (fun _ : α ↦ (1 : ℝ≥0∞)) := by
      ext x
      rw [Measure.dirac_apply' _ hS]
      rfl
    rw [h_eq]
    exact measurable_const.indicator hS)

lemma measurableSet_range_diracProba (α : Type*) [MeasurableSpace α] [StandardBorelSpace α] :
    MeasurableSet (Set.range (diracProba : α → ProbabilityMeasure α)) := by
  have : StandardBorelSpace (ProbabilityMeasure α) := standardBorelSpace_probabilityMeasure α
  have hinj : Function.Injective (diracProba : α → ProbabilityMeasure α) := fun x y h ↦ by
    have hm := congrArg (fun ν : ProbabilityMeasure α ↦ (ν : Measure α) {x}) h
    simp only [diracProba_toMeasure, Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hm
    by_contra hne
    simp [Ne.symm hne] at hm
  exact (measurable_diracProba.measurableEmbedding hinj).measurableSet_range

/-- Fair-coin probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
def boolFairPrior : ProbabilityMeasure Bool :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false,
    ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

lemma boolFairPrior_apply_true :
    (boolFairPrior : Measure Bool) {true} = ENNReal.ofReal (1 / 2) := by
  change (ENNReal.ofReal (1 / 2) • Measure.dirac true +
    ENNReal.ofReal (1 / 2) • Measure.dirac false) {true} = _
  simp [Measure.dirac_apply']

lemma boolFairPrior_apply_false :
    (boolFairPrior : Measure Bool) {false} = ENNReal.ofReal (1 / 2) := by
  change (ENNReal.ofReal (1 / 2) • Measure.dirac true +
    ENNReal.ofReal (1 / 2) • Measure.dirac false) {false} = _
  simp [Measure.dirac_apply']

lemma boolFairPrior_apply_singleton (b : Bool) :
    (boolFairPrior : Measure Bool) {b} = ENNReal.ofReal (1 / 2) := by
  cases b
  · exact boolFairPrior_apply_false
  · exact boolFairPrior_apply_true

/-- Fair product prior `boolFairPrior ⊗ boolFairPrior` on `Bool × Bool`. -/
def boolProdFairPrior : ProbabilityMeasure (Bool × Bool) :=
  ⟨(boolFairPrior : Measure Bool).prod (boolFairPrior : Measure Bool), inferInstance⟩

/-! ### Erratum 1: Literal Equation `(1)` of Definition `\ref{def:ip}` (`pcs.tex`, lines 480–486) -/

/-- Literal Equation `(1)` of Definition `\ref{def:ip}` (`pcs.tex`, lines 482–485), which repeats
`ν` on the right-hand side instead of the prior `μ₀^θ`. -/
def LiteralEq1Posterior {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) (ε : ℝ) (ν : ProbabilityMeasure Θ) : Prop :=
  ∀ B' B'' : Set Θ, MeasurableSet B' → MeasurableSet B'' →
    0 < (μ₀θ : Measure Θ) B' → 0 < (μ₀θ : Measure Θ) B'' →
    (ν : Measure Θ) B' * (ν : Measure Θ) B'' ≤
      ENNReal.ofReal (Real.exp ε) * ((ν : Measure Θ) B' * (ν : Measure Θ) B'')

/-- For every `ε ≥ 0`, every posterior `ν : ProbabilityMeasure Θ` satisfies `LiteralEq1Posterior`,
since `1 ≤ e^ε`. -/
theorem literalEq1Posterior_of_nonneg {Θ : Type*} [MeasurableSpace Θ]
    (μ₀θ : ProbabilityMeasure Θ) {ε : ℝ} (hε : 0 ≤ ε) (ν : ProbabilityMeasure Θ) :
    LiteralEq1Posterior μ₀θ ε ν := by
  intro B' B'' _ _ _ _
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  calc (ν : Measure Θ) B' * (ν : Measure Θ) B''
      = 1 * ((ν : Measure Θ) B' * (ν : Measure Θ) B'') := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp ε) * ((ν : Measure Θ) B' * (ν : Measure Θ) B'') :=
        mul_le_mul_left h1 _

/-- **Counterexample for Erratum 1 (`Definition \ref{def:ip}`, Equation `(1)`)**: on `Θ = Bool`
with fair-coin prior `boolFairPrior` and `ε = Real.log 2 > 0`, the point-mass posterior
`diracProba true` satisfies `LiteralEq1Posterior` yet is NOT `(Real.log 2)`-inferentially
private under the repaired prior-ratio definition `inferentialPrivacyPosteriorSet`. -/
theorem counterexample_def_ip_eq1 :
    let ε : ℝ := Real.log 2
    0 < ε ∧
    LiteralEq1Posterior boolFairPrior ε (diracProba true) ∧
    diracProba true ∉ inferentialPrivacyPosteriorSet boolFairPrior ε := by
  dsimp only
  have hε : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hε, literalEq1Posterior_of_nonneg boolFairPrior hε.le (diracProba true), ?_⟩
  intro hmem
  have h_viol := hmem {true} {false} (measurableSet_singleton true) (measurableSet_singleton false)
  have h_true_d : (diracProba true : Measure Bool) {true} = 1 := by simp
  have h_false_d : (diracProba true : Measure Bool) {false} = 0 := by simp
  rw [h_true_d, h_false_d, boolFairPrior_apply_false, mul_zero, mul_zero, one_mul] at h_viol
  have h_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge h_viol h_pos

/-- Joint intended-domain non-vacuity witness for Proposition 2 (`\label{prp:ip-froniter}`): on
`Θ = Bool` with `boolFairPrior` and `ε = Real.log 2 > 0`, the two-level dichotomy posterior on
`E = {true}` is a genuine non-trivial extreme point of `inferentialPrivacyPosteriorSet`. -/
theorem nonvacuity_inferentialPrivacy_extremePoint :
    let ε : ℝ := Real.log 2
    dichotomyPosterior boolFairPrior ε (measurableSet_singleton true) ∈
      exPostExtremePoints (inferentialPrivacyPosteriorSet boolFairPrior ε) := by
  dsimp only
  have hε : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine dichotomyPosterior_mem_extremePoints boolFairPrior hε.le
    (measurableSet_singleton true) ?_ ?_
  · rw [boolFairPrior_apply_true]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [boolFairPrior_apply_true, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr (by norm_num)

/-! ### Erratum 2: Omitted frontier condition in Appendix Lemma `\ref{preserving}`
(`pcs.tex`, lines 601–608) -/

/-- Row belief `δ_x ⊗ boolFairPrior` on `Bool × Bool`. -/
def boolRowBelief (x : Bool) : ProbabilityMeasure (Bool × Bool) :=
  ⟨(Measure.dirac x).prod (boolFairPrior : Measure Bool), inferInstance⟩

/-- Signal on `Bool × Bool` (with signal space `Bool × Bool`) revealing the first coordinate `X`
and hiding `Θ = Prod.snd`. -/
def revealXSignal : Signal (Bool × Bool) (Bool × Bool) where
  toFun p := (p.1.1, true)
  measurable_toFun := (measurable_fst.comp measurable_fst).prodMk measurable_const

/-- Full-disclosure identity signal on `Bool × Bool`. -/
def fullDisclosureBoolProd : Signal (Bool × Bool) (Bool × Bool) where
  toFun p := p.1
  measurable_toFun := measurable_fst

lemma revealXSignal_dist :
    (revealXSignal.dist boolProdFairPrior : Measure (Bool × Bool)) =
      (boolFairPrior : Measure Bool).prod (Measure.dirac true) := by
  ext B hB
  rw [Signal.toMeasure_dist_eq_map_prod, Measure.map_apply revealXSignal.measurable_toFun hB]
  have h_pre : (revealXSignal.toFun ⁻¹' B) =
      (((fun x : Bool ↦ (x, true)) ⁻¹' B) ×ˢ Set.univ) ×ˢ Set.univ := by
    ext ⟨⟨x, t⟩, r⟩; simp [revealXSignal]
  rw [h_pre]
  change ((boolProdFairPrior : Measure (Bool × Bool)).prod unitUniformMeasure)
    ((((fun x : Bool ↦ (x, true)) ⁻¹' B) ×ˢ Set.univ) ×ˢ Set.univ) = _
  rw [Measure.prod_prod, measure_univ, mul_one]
  change ((boolFairPrior : Measure Bool).prod (boolFairPrior : Measure Bool))
    (((fun x : Bool ↦ (x, true)) ⁻¹' B) ×ˢ Set.univ) = _
  rw [Measure.prod_prod, measure_univ, mul_one,
    Measure.prod_apply (DiscreteMeasurableSpace.forall_measurableSet B),
    ← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.dirac_apply' _ (measurable_prodMk_left hB)]
  by_cases hx : (x, true) ∈ B <;> simp [hx]

lemma revealXSignal_posteriorBelief (x : Bool) :
    revealXSignal.posteriorBelief boolProdFairPrior (x, true) = boolRowBelief x := by
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  have h_pos : ((boolFairPrior : Measure Bool).prod (Measure.dirac true)) {(x, true)} ≠ 0 := by
    have h_sing : ({(x, true)} : Set (Bool × Bool)) = {x} ×ˢ {true} :=
      (Set.singleton_prod_singleton).symm
    rw [h_sing, Measure.prod_prod, boolFairPrior_apply_singleton,
      Measure.dirac_apply' _ (measurableSet_singleton true)]
    simp
  have h_top : ((boolFairPrior : Measure Bool).prod (Measure.dirac true)) {(x, true)} ≠ ⊤ :=
    measure_ne_top _ _
  suffices h_mul :
      ((boolFairPrior : Measure Bool).prod (Measure.dirac true)) {(x, true)} *
        (revealXSignal.posteriorBelief boolProdFairPrior (x, true) : Measure (Bool × Bool)) A =
      ((boolFairPrior : Measure Bool).prod (Measure.dirac true)) {(x, true)} *
        (boolRowBelief x : Measure (Bool × Bool)) A by
    exact (ENNReal.mul_right_inj h_pos h_top).mp h_mul
  have h_lhs :
      ((boolFairPrior : Measure Bool).prod (Measure.dirac true)) {(x, true)} *
        (revealXSignal.posteriorBelief boolProdFairPrior (x, true) : Measure (Bool × Bool)) A =
      ((revealXSignal.dist boolProdFairPrior : Measure (Bool × Bool)) ⊗ₘ
        revealXSignal.posteriorKernel boolProdFairPrior) ({(x, true)} ×ˢ A) := by
    rw [Measure.compProd_apply ((measurableSet_singleton (x, true)).prod hA), revealXSignal_dist]
    have h_ind : (fun y : Bool × Bool ↦
        (revealXSignal.posteriorKernel boolProdFairPrior y)
          (Prod.mk y ⁻¹' ({(x, true)} ×ˢ A))) =
        Set.indicator {(x, true)} (fun y ↦
          (revealXSignal.posteriorKernel boolProdFairPrior y) A) := by
      ext y
      by_cases hy : y = (x, true)
      · subst hy
        simp
      · simp [hy]
    rw [h_ind, lintegral_indicator (measurableSet_singleton (x, true)),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      Signal.toMeasure_posteriorBelief]
  change ((boolFairPrior : Measure Bool).prod (Measure.dirac true)) {(x, true)} *
      (revealXSignal.posteriorBelief boolProdFairPrior (x, true) : Measure (Bool × Bool)) A =
    ((⇑revealXSignal.kernel ∘ₘ ↑boolProdFairPrior) ⊗ₘ
      revealXSignal.kernel†↑boolProdFairPrior) ({(x, true)} ×ˢ A) at h_lhs
  have h_swap_pre : (Prod.swap : (Bool × Bool) × (Bool × Bool) →
      (Bool × Bool) × (Bool × Bool)) ⁻¹' ({(x, true)} ×ˢ A) = A ×ˢ {(x, true)} := by
    ext ⟨a, b⟩; simp
  rw [h_lhs, compProd_posterior_eq_map_swap,
    Measure.map_apply measurable_swap ((measurableSet_singleton (x, true)).prod hA),
    h_swap_pre, revealXSignal.compProd_kernel_eq_map,
    Measure.map_apply (measurable_fst.prodMk revealXSignal.measurable_toFun)
      (hA.prod (measurableSet_singleton (x, true)))]
  have h_pre :
      (fun p : (Bool × Bool) × I ↦ (p.1, revealXSignal.toFun p)) ⁻¹' (A ×ˢ {(x, true)}) =
        (A ∩ ({x} ×ˢ Set.univ)) ×ˢ Set.univ := by
    ext ⟨⟨x', t'⟩, r⟩
    simp [revealXSignal]
  rw [h_pre, Measure.prod_prod, measure_univ, mul_one]
  have h_sing : ({(x, true)} : Set (Bool × Bool)) = {x} ×ˢ {true} :=
    (Set.singleton_prod_singleton).symm
  rw [h_sing, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton true)]
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one]
  change ((boolFairPrior : Measure Bool).prod (boolFairPrior : Measure Bool))
    (A ∩ ({x} ×ˢ Set.univ)) =
    (boolFairPrior : Measure Bool) {x} *
      ((Measure.dirac x).prod (boolFairPrior : Measure Bool)) A
  have h_sum_bool : ∀ f : Bool → ℝ≥0∞,
      ∫⁻ a, f a ∂(boolFairPrior : Measure Bool) =
        ∑ a : Bool, (boolFairPrior : Measure Bool) {a} * f a := by
    intro f
    have h_coe : (boolFairPrior : Measure Bool) =
        ENNReal.ofReal (1 / 2) • Measure.dirac true +
          ENNReal.ofReal (1 / 2) • Measure.dirac false := rfl
    rw [Fintype.sum_bool, boolFairPrior_apply_true, boolFairPrior_apply_false, h_coe,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp only [smul_eq_mul]
  have h_bool_split : ∀ S : Set (Bool × Bool),
      ((boolFairPrior : Measure Bool).prod (boolFairPrior : Measure Bool)) S =
        ∑ a : Bool, ∑ b : Bool,
          (boolFairPrior : Measure Bool) {a} * (boolFairPrior : Measure Bool) {b} *
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) := by
    intro S
    rw [Measure.prod_apply (DiscreteMeasurableSpace.forall_measurableSet S),
      h_sum_bool (fun a ↦ (boolFairPrior : Measure Bool) (Prod.mk a ⁻¹' S))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet (Prod.mk a ⁻¹' S)),
      h_sum_bool (fun b ↦ (Prod.mk a ⁻¹' S).indicator 1 b),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h_ind : (Prod.mk a ⁻¹' S).indicator (1 : Bool → ℝ≥0∞) b =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) := by
      by_cases hab : (a, b) ∈ S <;> simp [hab]
    rw [h_ind, mul_assoc]
  have h_dirac_split : ∀ S : Set (Bool × Bool),
      ((Measure.dirac x).prod (boolFairPrior : Measure Bool)) S =
        ∑ b : Bool, (boolFairPrior : Measure Bool) {b} *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, b) := by
    intro S
    rw [Measure.prod_apply (DiscreteMeasurableSpace.forall_measurableSet S), lintegral_dirac,
      ← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
      h_sum_bool (fun b ↦ (Prod.mk x ⁻¹' S).indicator 1 b)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hxb : (x, b) ∈ S <;> simp [hxb]
  rw [h_bool_split, h_dirac_split, Finset.mul_sum]
  cases x <;>
    by_cases ht : (true, true) ∈ A <;> by_cases hf : (true, false) ∈ A <;>
    by_cases ht' : (false, true) ∈ A <;> by_cases hf' : (false, false) ∈ A <;>
    simp [ht, hf, ht', hf', mul_assoc]

lemma marginalize_snd_boolRowBelief (x : Bool) :
    marginalize Prod.snd (boolRowBelief x) = boolFairPrior := by
  apply ProbabilityMeasure.toMeasure_injective
  ext B hB
  rw [marginalize_apply measurable_snd _ hB, ← Set.univ_prod]
  change ((Measure.dirac x).prod (boolFairPrior : Measure Bool)) (Set.univ ×ˢ B) = _
  rw [Measure.prod_prod, measure_univ, one_mul]

lemma revealXSignal_privacyBeliefDist :
    revealXSignal.privacyBeliefDist Prod.snd boolProdFairPrior = diracProba boolFairPrior := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [Signal.privacyBeliefDist_def, toMeasure_marginalizeBeliefDist, Signal.toMeasure_beliefDist,
    Measure.map_map (measurable_marginalize measurable_snd) (Signal.measurable_posteriorBelief _ _)]
  have h_ae_const : (marginalize Prod.snd ∘ revealXSignal.posteriorBelief boolProdFairPrior)
      =ᵐ[(revealXSignal.dist boolProdFairPrior : Measure (Bool × Bool))]
      fun _ : Bool × Bool ↦ boolFairPrior := by
    rw [Filter.EventuallyEq, revealXSignal_dist, ae_iff]
    have h_sub : {s : Bool × Bool |
        ¬(marginalize Prod.snd ∘ revealXSignal.posteriorBelief boolProdFairPrior) s =
          boolFairPrior} ⊆ Set.univ ×ˢ ({true} : Set Bool)ᶜ := by
      rintro ⟨x, b⟩ hb
      cases b
      · simp
      · exfalso
        apply hb
        simp [revealXSignal_posteriorBelief, marginalize_snd_boolRowBelief]
    refine measure_mono_null h_sub ?_
    rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton true).compl]
    simp
  rw [Measure.map_congr h_ae_const, Measure.map_const, measure_univ, one_smul]
  rfl

/-- **Counterexample for Erratum 2 (`Appendix Lemma \ref{preserving}`)**: with `𝒫 = Set.univ`,
`revealXSignal` satisfies `IsPrivacyConstrained boolProdFairPrior Prod.snd Set.univ revealXSignal`,
admits no conditionally privacy-preserving signal `q` given `revealXSignal` whose join strictly
Blackwell-dominates `revealXSignal`, and yet `revealXSignal ∉ signalFrontier`. -/
theorem counterexample_lemma_preserving :
    IsPrivacyConstrained boolProdFairPrior Prod.snd Set.univ revealXSignal ∧
    (∀ (Ξ' : Type) [MeasurableSpace Ξ'] [StandardBorelSpace Ξ']
      (q : Signal (Bool × Bool) Ξ'),
      revealXSignal.IsCondPrivacyPreserving boolProdFairPrior Prod.snd q →
      ¬ StrictBlackwellDom
        ((revealXSignal.join q).beliefDist boolProdFairPrior)
        (revealXSignal.beliefDist boolProdFairPrior)) ∧
    revealXSignal ∉ signalFrontier (Bool × Bool) boolProdFairPrior Prod.snd Set.univ := by
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · intro Ξ' _ _ q hcond hstrict
    apply hstrict.2
    have h_ae_row : ∀ᵐ p ∂((revealXSignal.join q).dist boolProdFairPrior :
        Measure ((Bool × Bool) × Ξ')),
        (revealXSignal.join q).posteriorBelief boolProdFairPrior p = boolRowBelief p.1.1 := by
      have h_fst_supp : ∀ᵐ p ∂((revealXSignal.join q).dist boolProdFairPrior :
          Measure ((Bool × Bool) × Ξ')),
          ((revealXSignal.join q).posteriorBelief boolProdFairPrior p : Measure (Bool × Bool))
            {ω : Bool × Bool | ω.1 ≠ p.1.1} = 0 := by
        let bad : Set (((Bool × Bool) × Ξ') × (Bool × Bool)) := {z | z.2.1 ≠ z.1.1.1}
        have hbad_meas : MeasurableSet bad :=
          (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
            (measurable_fst.comp (measurable_fst.comp measurable_fst))).compl
        have h_comp0 : (((revealXSignal.join q).dist boolProdFairPrior :
            Measure ((Bool × Bool) × Ξ')) ⊗ₘ
            (revealXSignal.join q).posteriorKernel boolProdFairPrior) bad = 0 := by
          change ((⇑(revealXSignal.join q).kernel ∘ₘ ↑boolProdFairPrior) ⊗ₘ
            (revealXSignal.join q).kernel†↑boolProdFairPrior) bad = 0
          rw [compProd_posterior_eq_map_swap,
            Measure.map_apply measurable_swap hbad_meas,
            (revealXSignal.join q).compProd_kernel_eq_map,
            Measure.map_apply (measurable_fst.prodMk (revealXSignal.join q).measurable_toFun)
              (measurable_swap hbad_meas)]
          have h_pre : (fun z : (Bool × Bool) × I ↦
              (z.1, (revealXSignal.join q).toFun z)) ⁻¹' (Prod.swap ⁻¹' bad) = ∅ := by
            ext ⟨⟨x', t'⟩, r⟩
            simp [bad, revealXSignal]
          rw [h_pre, measure_empty]
        rw [Measure.compProd_apply hbad_meas] at h_comp0
        have h_sec_eq : (fun a : (Bool × Bool) × Ξ' ↦
            ((revealXSignal.join q).posteriorKernel boolProdFairPrior a) (Prod.mk a ⁻¹' bad)) =
            fun a : (Bool × Bool) × Ξ' ↦
              if a.1.1 = true then
                ((revealXSignal.join q).posteriorKernel boolProdFairPrior a)
                  {ω : Bool × Bool | ω.1 ≠ true}
              else
                ((revealXSignal.join q).posteriorKernel boolProdFairPrior a)
                  {ω : Bool × Bool | ω.1 ≠ false} := by
          ext a
          cases h : a.1.1 <;>
            simp [bad, h, Set.preimage]
        have h_meas_sec : Measurable (fun a : (Bool × Bool) × Ξ' ↦
            ((revealXSignal.join q).posteriorKernel boolProdFairPrior a) (Prod.mk a ⁻¹' bad)) := by
          rw [h_sec_eq]
          exact Measurable.ite
            (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const)
            (Kernel.measurable_coe _ (DiscreteMeasurableSpace.forall_measurableSet _))
            (Kernel.measurable_coe _ (DiscreteMeasurableSpace.forall_measurableSet _))
        have h_ae0 := (lintegral_eq_zero_iff h_meas_sec).mp h_comp0
        filter_upwards [h_ae0] with p hp
        have h_pre_p : Prod.mk p ⁻¹' bad = {ω : Bool × Bool | ω.1 ≠ p.1.1} := by
          ext ω; simp [bad]
        rwa [h_pre_p, ← Signal.toMeasure_posteriorBelief] at hp
      have h_snd_true : ∀ᵐ p ∂((revealXSignal.join q).dist boolProdFairPrior :
          Measure ((Bool × Bool) × Ξ')), p.1.2 = true := by
        rw [ae_iff, Signal.toMeasure_dist_eq_map_prod]
        have h_eq_compl : {p : (Bool × Bool) × Ξ' | ¬p.1.2 = true} =
            ((fun p : (Bool × Bool) × Ξ' ↦ (Prod.snd ∘ Prod.fst) p) ⁻¹' {true})ᶜ := by
          ext p; simp
        rw [h_eq_compl, Measure.map_apply (revealXSignal.join q).measurable_toFun
          ((measurable_snd.comp measurable_fst) (measurableSet_singleton true)).compl]
        have h_pre : (revealXSignal.join q).toFun ⁻¹'
            ((fun p : (Bool × Bool) × Ξ' ↦ (Prod.snd ∘ Prod.fst) p) ⁻¹' {true})ᶜ = ∅ := by
          ext ⟨⟨x', t'⟩, r⟩
          simp [revealXSignal]
        rw [h_pre, measure_empty]
      filter_upwards [hcond, h_fst_supp, h_snd_true] with p hp_marg hp_supp hp_true
      rcases p with ⟨⟨x₀, b₀⟩, ξ₀⟩
      dsimp only at hp_true
      subst hp_true
      rw [revealXSignal_posteriorBelief, marginalize_snd_boolRowBelief] at hp_marg
      apply ProbabilityMeasure.toMeasure_injective
      ext A hA
      have h_row_x : ∀ y : Bool,
          ((revealXSignal.join q).posteriorBelief boolProdFairPrior ((x₀, true), ξ₀) :
            Measure (Bool × Bool)) ({x₀} ×ˢ {y}) = (boolFairPrior : Measure Bool) {y} := by
        intro y
        have hm_y := congrArg (fun ν : ProbabilityMeasure Bool ↦ (ν : Measure Bool) {y}) hp_marg
        rw [marginalize_apply measurable_snd _ (measurableSet_singleton y)] at hm_y
        have h_pre_y : (Prod.snd : Bool × Bool → Bool) ⁻¹' {y} =
            ({x₀} ×ˢ {y}) ∪ ({x₀}ᶜ ×ˢ {y}) := by
          ext ⟨x', t'⟩
          cases x' <;> cases x₀ <;> cases t' <;> cases y <;> simp
        rw [h_pre_y, measure_union
          (Set.disjoint_left.mpr fun ⟨x', t'⟩ h1 h2 ↦
            (Set.mem_prod.mp h2).1 (Set.mem_prod.mp h1).1)
          ((measurableSet_singleton x₀).compl.prod (measurableSet_singleton y))] at hm_y
        have h_compl0 :
            ((revealXSignal.join q).posteriorBelief boolProdFairPrior ((x₀, true), ξ₀) :
              Measure (Bool × Bool)) ({x₀}ᶜ ×ˢ {y}) = 0 :=
          measure_mono_null
            (show ({x₀}ᶜ ×ˢ {y} : Set (Bool × Bool)) ⊆ {ω : Bool × Bool | ω.1 ≠ x₀} from
              fun ⟨x', _⟩ h hx ↦ h.1 hx)
            hp_supp
        rwa [h_compl0, add_zero] at hm_y
      have h_split :
          ((revealXSignal.join q).posteriorBelief boolProdFairPrior ((x₀, true), ξ₀) :
            Measure (Bool × Bool)) A =
            ((revealXSignal.join q).posteriorBelief boolProdFairPrior ((x₀, true), ξ₀) :
              Measure (Bool × Bool)) (A ∩ ({x₀} ×ˢ Set.univ)) := by
        have h := measure_inter_add_sdiff
          (μ := ((revealXSignal.join q).posteriorBelief boolProdFairPrior ((x₀, true), ξ₀) :
            Measure (Bool × Bool)))
          A ((measurableSet_singleton x₀).prod MeasurableSet.univ)
        have h0 :
            ((revealXSignal.join q).posteriorBelief boolProdFairPrior ((x₀, true), ξ₀) :
              Measure (Bool × Bool)) (A \ ({x₀} ×ˢ Set.univ)) = 0 :=
          measure_mono_null
            (show A \ ({x₀} ×ˢ Set.univ) ⊆ {ω : Bool × Bool | ω.1 ≠ x₀} from
              fun ⟨x', _⟩ h hx ↦ h.2 ⟨hx, trivial⟩)
            hp_supp
        rw [← h, h0, add_zero]
      rw [h_split]
      classical
      have h_decomp : A ∩ ({x₀} ×ˢ Set.univ) =
          (if (x₀, true) ∈ A then ({x₀} ×ˢ {true}) else ∅) ∪
            (if (x₀, false) ∈ A then ({x₀} ×ˢ {false}) else ∅) := by
        ext ⟨x', t'⟩
        cases t' <;> by_cases hx : x' = x₀ <;> simp [hx]
      have h_rhs_eval : (boolRowBelief x₀ : Measure (Bool × Bool)) A =
          (if (x₀, true) ∈ A then (boolFairPrior : Measure Bool) {true} else 0) +
            (if (x₀, false) ∈ A then (boolFairPrior : Measure Bool) {false} else 0) := by
        change ((Measure.dirac x₀).prod (boolFairPrior : Measure Bool)) A = _
        rw [Measure.prod_apply (DiscreteMeasurableSpace.forall_measurableSet A), lintegral_dirac]
        have h_coe : (boolFairPrior : Measure Bool) =
            ENNReal.ofReal (1 / 2) • Measure.dirac true +
              ENNReal.ofReal (1 / 2) • Measure.dirac false := rfl
        rw [h_coe]
        simp only [add_apply, smul_apply,
          Measure.dirac_apply' _ (measurable_prodMk_left hA), smul_eq_mul]
        by_cases ht : (x₀, true) ∈ A <;> by_cases hf : (x₀, false) ∈ A <;>
          simp [ht, hf]
      rw [h_decomp, measure_union, h_rhs_eval]
      · split_ifs with ht hf
        · rw [h_row_x true, h_row_x false]
        · rw [h_row_x true, measure_empty]
        · rw [measure_empty, h_row_x false]
        · simp
      · split_ifs <;> simp [Set.disjoint_left]
      · split_ifs <;> measurability
    have h_belief_eq : (revealXSignal.join q).beliefDist boolProdFairPrior =
        revealXSignal.beliefDist boolProdFairPrior := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [Signal.toMeasure_beliefDist, Signal.toMeasure_beliefDist,
        Measure.map_congr h_ae_row]
      have h_fst_dist :
          (((revealXSignal.join q).dist boolProdFairPrior :
            Measure ((Bool × Bool) × Ξ')).map Prod.fst) =
            (revealXSignal.dist boolProdFairPrior : Measure (Bool × Bool)) := by
        rw [Signal.toMeasure_dist_eq_map_prod, Signal.toMeasure_dist_eq_map_prod,
          Measure.map_map measurable_fst (revealXSignal.join q).measurable_toFun]
        rfl
      have h_ae_comp : (fun p : (Bool × Bool) × Ξ' ↦ boolRowBelief p.1.1)
          =ᵐ[((revealXSignal.join q).dist boolProdFairPrior : Measure ((Bool × Bool) × Ξ'))]
          (revealXSignal.posteriorBelief boolProdFairPrior) ∘ Prod.fst := by
        rw [Filter.EventuallyEq, ae_iff, Signal.toMeasure_dist_eq_map_prod]
        have h_eq_set :
            {p : (Bool × Bool) × Ξ' |
              ¬boolRowBelief p.1.1 =
                ((revealXSignal.posteriorBelief boolProdFairPrior) ∘ Prod.fst) p} =
            {p : (Bool × Bool) × Ξ' |
              (fun q : (Bool × Bool) × Ξ' ↦ boolRowBelief q.1.1) p =
                ((revealXSignal.posteriorBelief boolProdFairPrior) ∘ Prod.fst) p}ᶜ := rfl
        have : StandardBorelSpace (ProbabilityMeasure (Bool × Bool)) :=
          standardBorelSpace_probabilityMeasure (Bool × Bool)
        have h_meas_diff : MeasurableSet
            {p : (Bool × Bool) × Ξ' |
              (fun q : (Bool × Bool) × Ξ' ↦ boolRowBelief q.1.1) p =
                ((revealXSignal.posteriorBelief boolProdFairPrior) ∘ Prod.fst) p}ᶜ :=
          (measurableSet_eq_fun
            ((measurable_from_top (f := boolRowBelief)).comp (measurable_fst.comp measurable_fst))
            ((Signal.measurable_posteriorBelief revealXSignal boolProdFairPrior).comp
              measurable_fst)).compl
        rw [h_eq_set, Measure.map_apply (revealXSignal.join q).measurable_toFun h_meas_diff]
        have h_pre : (revealXSignal.join q).toFun ⁻¹'
            {p : (Bool × Bool) × Ξ' |
              (fun q : (Bool × Bool) × Ξ' ↦ boolRowBelief q.1.1) p =
                ((revealXSignal.posteriorBelief boolProdFairPrior) ∘ Prod.fst) p}ᶜ = ∅ := by
          ext ⟨⟨x', t'⟩, r⟩
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
            not_not]
          change boolRowBelief x' = revealXSignal.posteriorBelief boolProdFairPrior (x', true)
          exact (revealXSignal_posteriorBelief x').symm
        rw [h_pre, measure_empty]
      rw [Measure.map_congr h_ae_comp,
        ← Measure.map_map (Signal.measurable_posteriorBelief _ _) measurable_fst, h_fst_dist]
    rw [h_belief_eq]
    exact BlackwellDom.refl _
  · intro hfront
    apply hfront.2
    have h_fd_dist : (fullDisclosureBoolProd.dist boolProdFairPrior : Measure (Bool × Bool)) =
        (boolProdFairPrior : Measure (Bool × Bool)) := by
      ext B hB
      rw [Signal.toMeasure_dist_eq_map_prod,
        Measure.map_apply fullDisclosureBoolProd.measurable_toFun hB]
      have h_pre : fullDisclosureBoolProd.toFun ⁻¹' B = B ×ˢ Set.univ := by
        ext ⟨z, r⟩; simp [fullDisclosureBoolProd]
      rw [h_pre]
      change ((boolProdFairPrior : Measure (Bool × Bool)).prod unitUniformMeasure)
        (B ×ˢ Set.univ) = _
      rw [Measure.prod_prod, measure_univ, mul_one]
    have h_dirac_post_pt : ∀ ω : Bool × Bool,
        fullDisclosureBoolProd.posteriorBelief boolProdFairPrior ω = diracProba ω := by
      intro ω
      apply ProbabilityMeasure.toMeasure_injective
      ext A hA
      have h_pos : (boolProdFairPrior : Measure (Bool × Bool)) {ω} ≠ 0 := by
        rw [← Set.singleton_prod_singleton]
        change ((boolFairPrior : Measure Bool).prod (boolFairPrior : Measure Bool))
          ({ω.1} ×ˢ {ω.2}) ≠ 0
        rw [Measure.prod_prod, boolFairPrior_apply_singleton, boolFairPrior_apply_singleton]
        exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne').ne'
      have h_top : (boolProdFairPrior : Measure (Bool × Bool)) {ω} ≠ ⊤ := measure_ne_top _ _
      suffices h_mul :
          (boolProdFairPrior : Measure (Bool × Bool)) {ω} *
            (fullDisclosureBoolProd.posteriorBelief boolProdFairPrior ω :
              Measure (Bool × Bool)) A =
          (boolProdFairPrior : Measure (Bool × Bool)) {ω} * Measure.dirac ω A by
        exact (ENNReal.mul_right_inj h_pos h_top).mp h_mul
      have h_lhs :
          (boolProdFairPrior : Measure (Bool × Bool)) {ω} *
            (fullDisclosureBoolProd.posteriorBelief boolProdFairPrior ω :
              Measure (Bool × Bool)) A =
          ((fullDisclosureBoolProd.dist boolProdFairPrior : Measure (Bool × Bool)) ⊗ₘ
            fullDisclosureBoolProd.posteriorKernel boolProdFairPrior) ({ω} ×ˢ A) := by
        rw [Measure.compProd_apply ((measurableSet_singleton ω).prod hA), h_fd_dist]
        have h_ind : (fun y : Bool × Bool ↦
            (fullDisclosureBoolProd.posteriorKernel boolProdFairPrior y)
              (Prod.mk y ⁻¹' ({ω} ×ˢ A))) =
            Set.indicator {ω} (fun y ↦
              (fullDisclosureBoolProd.posteriorKernel boolProdFairPrior y) A) := by
          ext y
          by_cases hy : y = ω
          · subst hy; simp
          · simp [hy]
        rw [h_ind, lintegral_indicator (measurableSet_singleton ω),
          Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
          Signal.toMeasure_posteriorBelief]
      change (boolProdFairPrior : Measure (Bool × Bool)) {ω} *
          (fullDisclosureBoolProd.posteriorBelief boolProdFairPrior ω :
            Measure (Bool × Bool)) A =
        ((⇑fullDisclosureBoolProd.kernel ∘ₘ ↑boolProdFairPrior) ⊗ₘ
          fullDisclosureBoolProd.kernel†↑boolProdFairPrior) ({ω} ×ˢ A) at h_lhs
      have h_swap_pre : (Prod.swap : (Bool × Bool) × (Bool × Bool) →
          (Bool × Bool) × (Bool × Bool)) ⁻¹' ({ω} ×ˢ A) = A ×ˢ {ω} := by
        ext ⟨a, b⟩; simp
      rw [h_lhs, compProd_posterior_eq_map_swap,
        Measure.map_apply measurable_swap ((measurableSet_singleton ω).prod hA),
        h_swap_pre, fullDisclosureBoolProd.compProd_kernel_eq_map,
        Measure.map_apply (measurable_fst.prodMk fullDisclosureBoolProd.measurable_toFun)
          (hA.prod (measurableSet_singleton ω))]
      have h_pre : (fun p : (Bool × Bool) × I ↦
          (p.1, fullDisclosureBoolProd.toFun p)) ⁻¹' (A ×ˢ {ω}) =
          (A ∩ {ω}) ×ˢ Set.univ := by
        ext ⟨z, r⟩; simp [fullDisclosureBoolProd]
      rw [h_pre, Measure.prod_prod, measure_univ, mul_one, Measure.dirac_apply' _ hA]
      by_cases hωA : ω ∈ A
      · simp [hωA]
      · have h_inter : A ∩ {ω} = ∅ := Set.inter_singleton_eq_empty.mpr hωA
        simp [hωA, h_inter]
    let K_split : Kernel (ProbabilityMeasure (Bool × Bool)) (ProbabilityMeasure (Bool × Bool)) :=
      ⟨fun μ ↦ (μ : Measure (Bool × Bool)).map diracProba,
        Measure.measurable_of_measurable_coe _ fun U hU ↦ by
          have h_eq : (fun μ : ProbabilityMeasure (Bool × Bool) ↦
              ((μ : Measure (Bool × Bool)).map diracProba) U) =
              fun μ : ProbabilityMeasure (Bool × Bool) ↦
                (μ : Measure (Bool × Bool)) (diracProba ⁻¹' U) := by
            ext μ; exact Measure.map_apply measurable_diracProba hU
          rw [h_eq]
          exact (Measure.measurable_coe (measurable_diracProba hU)).comp measurable_subtype_coe⟩
    have hK_markov : IsMarkovKernel K_split :=
      ⟨fun μ ↦ (μ.map diracProba).prop⟩
    refine ⟨fullDisclosureBoolProd, Set.mem_univ _, ?_, ?_⟩
    · refine ⟨K_split, ⟨hK_markov, ?_⟩, ?_⟩
      · refine ae_of_all _ fun μ ↦ ?_
        ext S hS
        rw [Measure.bind_apply hS (TauCeti.Probability.samplingKernel _).aemeasurable]
        change ∫⁻ ν, (TauCeti.Probability.samplingKernel _ ν) S ∂
          ((μ : Measure (Bool × Bool)).map diracProba) = _
        rw [lintegral_map (Kernel.measurable_coe _ hS) measurable_diracProba]
        simp only [TauCeti.Probability.samplingKernel_apply, diracProba_toMeasure,
          Measure.dirac_apply' _ hS]
        exact lintegral_indicator_one hS
      · ext U hU
        rw [Signal.toMeasure_beliefDist, Measure.map_apply
          (Signal.measurable_posteriorBelief _ _) hU,
          Measure.bind_apply hU K_split.aemeasurable, h_fd_dist]
        have h_pre_u : fullDisclosureBoolProd.posteriorBelief boolProdFairPrior ⁻¹' U =
            diracProba ⁻¹' U := by
          ext ω; simp [h_dirac_post_pt ω]
        rw [h_pre_u]
        have h_plaus := congrArg (fun m : Measure (Bool × Bool) ↦ m (diracProba ⁻¹' U))
          (revealXSignal.samplingKernel_comp_beliefDist boolProdFairPrior)
        rw [Measure.bind_apply (measurable_diracProba hU)
          (TauCeti.Probability.samplingKernel _).aemeasurable] at h_plaus
        simp only [TauCeti.Probability.samplingKernel_apply] at h_plaus
        rw [← h_plaus]
        refine lintegral_congr fun μ ↦ ?_
        exact (Measure.map_apply measurable_diracProba hU).symm
    · rintro ⟨K, ⟨hK_markov, hK_mean⟩, hK_comp⟩
      have h_dirac_ae : ∀ᵐ μ ∂(fullDisclosureBoolProd.beliefDist boolProdFairPrior :
          Measure (ProbabilityMeasure (Bool × Bool))), K μ = Measure.dirac μ := by
        have h_fd_ae : ∀ᵐ μ ∂(fullDisclosureBoolProd.beliefDist boolProdFairPrior :
            Measure (ProbabilityMeasure (Bool × Bool))), ∃ ω, μ = diracProba ω := by
          rw [ae_iff, Signal.toMeasure_beliefDist]
          have h_range_compl : {a : ProbabilityMeasure (Bool × Bool) | ¬∃ ω, a = diracProba ω} =
              (Set.range (diracProba : Bool × Bool → ProbabilityMeasure (Bool × Bool)))ᶜ := by
            ext a; simp [eq_comm]
          rw [h_range_compl, Measure.map_apply (Signal.measurable_posteriorBelief _ _)
            (measurableSet_range_diracProba (Bool × Bool)).compl]
          have h_pre : fullDisclosureBoolProd.posteriorBelief boolProdFairPrior ⁻¹'
              (Set.range (diracProba : Bool × Bool →
                ProbabilityMeasure (Bool × Bool)))ᶜ = ∅ := by
            ext ω
            simp [h_dirac_post_pt ω]
          rw [h_pre, measure_empty]
        filter_upwards [h_fd_ae, hK_mean] with μ ⟨ω, hμ⟩ hmean
        subst hμ
        ext U hU
        rw [Measure.dirac_apply' _ hU]
        have h_eval := congrArg (fun m : Measure (Bool × Bool) ↦ m {ω}ᶜ) hmean
        rw [Measure.bind_apply (measurableSet_singleton ω).compl
          (TauCeti.Probability.samplingKernel _).aemeasurable] at h_eval
        have h_rhs0 : (diracProba ω : Measure (Bool × Bool)) {ω}ᶜ = 0 := by
          simp [diracProba_toMeasure, Measure.dirac_apply' _ (measurableSet_singleton ω).compl]
        rw [h_rhs0] at h_eval
        have h_eval' : ∫⁻ μ', (μ' : Measure (Bool × Bool)) {ω}ᶜ ∂(K (diracProba ω)) = 0 := by
          simpa [TauCeti.Probability.samplingKernel_apply] using h_eval
        have h_ae_dirac : ∀ᵐ μ' ∂(K (diracProba ω)), μ' = diracProba ω := by
          have h0 := (lintegral_eq_zero_iff
            ((Measure.measurable_coe (measurableSet_singleton ω).compl).comp
              measurable_subtype_coe)).mp h_eval'
          filter_upwards [h0] with μ' hμ'
          apply ProbabilityMeasure.toMeasure_injective
          ext B hB
          rw [diracProba_toMeasure, Measure.dirac_apply' _ hB]
          by_cases hωB : ω ∈ B
          · rw [Set.indicator_of_mem hωB, Pi.one_apply]
            have hc := prob_compl_eq_one_sub (μ := (μ' : Measure (Bool × Bool))) hB
            have hBc0 : (μ' : Measure (Bool × Bool)) Bᶜ = 0 :=
              measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hωB)) hμ'
            rw [hBc0] at hc
            exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
          · rw [Set.indicator_of_notMem hωB]
            exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hωB) hμ'
        by_cases hmem : diracProba ω ∈ U
        · rw [Set.indicator_of_mem hmem, Pi.one_apply]
          have hUc0 : K (diracProba ω) Uᶜ = 0 :=
            measure_mono_null
              (show Uᶜ ⊆ {μ' : ProbabilityMeasure (Bool × Bool) | ¬μ' = diracProba ω} from
                fun μ' hμ' h_eq ↦ hμ' (h_eq ▸ hmem))
              (ae_iff.mp h_ae_dirac)
          have hc := prob_compl_eq_one_sub (μ := K (diracProba ω)) hU
          rw [hUc0] at hc
          exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
        · rw [Set.indicator_of_notMem hmem]
          exact measure_mono_null
            (show U ⊆ {μ' : ProbabilityMeasure (Bool × Bool) | ¬μ' = diracProba ω} from
              fun μ' hμ' h_eq ↦ hmem (h_eq ▸ hμ'))
            (ae_iff.mp h_ae_dirac)
      have h_eq_dist : revealXSignal.beliefDist boolProdFairPrior =
          fullDisclosureBoolProd.beliefDist boolProdFairPrior := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [hK_comp, Measure.bind_congr_right h_dirac_ae, Measure.bind_dirac]
      let S_dirac : Set (ProbabilityMeasure (Bool × Bool)) := Set.range diracProba
      have hS_meas : MeasurableSet S_dirac := measurableSet_range_diracProba (Bool × Bool)
      have h_eval_dirac := congrArg (fun γ : ProbabilityMeasure (ProbabilityMeasure (Bool × Bool)) ↦
        (γ : Measure (ProbabilityMeasure (Bool × Bool))) S_dirac) h_eq_dist
      have h_fd_one : (fullDisclosureBoolProd.beliefDist boolProdFairPrior :
          Measure (ProbabilityMeasure (Bool × Bool))) S_dirac = 1 := by
        rw [Signal.toMeasure_beliefDist,
          Measure.map_apply (Signal.measurable_posteriorBelief _ _) hS_meas]
        have h_pre : fullDisclosureBoolProd.posteriorBelief boolProdFairPrior ⁻¹' S_dirac =
            Set.univ := by
          ext ω
          simp [S_dirac, h_dirac_post_pt ω]
        rw [h_pre, measure_univ]
      have h_rev_zero : (revealXSignal.beliefDist boolProdFairPrior :
          Measure (ProbabilityMeasure (Bool × Bool))) S_dirac = 0 := by
        rw [Signal.toMeasure_beliefDist,
          Measure.map_apply (Signal.measurable_posteriorBelief _ _) hS_meas,
          revealXSignal_dist]
        have h_sub : revealXSignal.posteriorBelief boolProdFairPrior ⁻¹' S_dirac ⊆
            Set.univ ×ˢ ({true} : Set Bool)ᶜ := by
          rintro ⟨x, b⟩ ⟨ω, h_eq⟩
          cases b
          · simp
          · exfalso
            rw [revealXSignal_posteriorBelief] at h_eq
            have h_m := congrArg (fun μ : ProbabilityMeasure (Bool × Bool) ↦
              (μ : Measure (Bool × Bool)) {(x, !ω.2)}) h_eq
            have h_lhs_pos : (0 : ℝ≥0∞) <
                (boolRowBelief x : Measure (Bool × Bool)) {(x, !ω.2)} := by
              have h_sing : ({(x, !ω.2)} : Set (Bool × Bool)) = {x} ×ˢ {!ω.2} :=
                (Set.singleton_prod_singleton).symm
              rw [h_sing]
              change (0 : ℝ≥0∞) <
                ((Measure.dirac x).prod (boolFairPrior : Measure Bool)) ({x} ×ˢ {!ω.2})
              rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton x),
                boolFairPrior_apply_singleton]
              simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
              exact ENNReal.mul_pos one_ne_zero
                (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne'
            have h_rhs_zero : (diracProba ω : Measure (Bool × Bool)) {(x, !ω.2)} = 0 := by
              rw [diracProba_toMeasure]
              have h_ne : (x, !ω.2) ≠ ω := by
                intro h
                have h2 := congrArg Prod.snd h
                cases ω.2 <;> simp at h2
              simp [h_ne]
            rw [h_rhs_zero] at h_m
            exact h_lhs_pos.ne' h_m.symm
        refine measure_mono_null h_sub ?_
        rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton true).compl]
        simp
      rw [h_rev_zero, h_fd_one] at h_eval_dirac
      exact zero_ne_one h_eval_dirac

/-! ### Erratum 3: Product-measure a.e. condition in Theorem `\ref{prp:least-informative-signal}`
item `(2)` for atomless `γ` (`pcs.tex`, lines 368–376) -/

private lemma toMeasure_probabilityMeasure_map {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : ProbabilityMeasure α) {f : α → β} :
    ((μ.map f : ProbabilityMeasure β) : Measure β) = (μ : Measure α).map f := rfl

/-- Uniform probability measure on `[0, 1] ⊆ ℝ`. -/
def unitIntervalOnReal : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Icc (0 : ℝ) 1), ⟨by simp⟩⟩

/-- Product prior `boolFairPrior ⊗ unitIntervalOnReal` on `Bool × ℝ`. -/
def boolRealPrior : ProbabilityMeasure (Bool × ℝ) :=
  ⟨(boolFairPrior : Measure Bool).prod (unitIntervalOnReal : Measure ℝ), inferInstance⟩

/-- Atomless belief distribution `γ` on `Δ(ℝ)` induced by `t ↦ δ_t` under `unitIntervalOnReal`. -/
def atomlessRealPrivacyDist : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
  unitIntervalOnReal.map diracProba

/-- Full-disclosure belief distribution `τ_full` on `Δ(Bool × ℝ)`. -/
def fullDisclosureBoolRealBeliefDist : ProbabilityMeasure (ProbabilityMeasure (Bool × ℝ)) :=
  boolRealPrior.map diracProba

/-- Product row belief `boolFairPrior ⊗ δ_t` on `Bool × ℝ`. -/
def boolRealRow (t : ℝ) : ProbabilityMeasure (Bool × ℝ) :=
  ⟨(boolFairPrior : Measure Bool).prod (Measure.dirac t), inferInstance⟩

lemma measurable_boolRealRow : Measurable boolRealRow := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have h_eq : (fun t : ℝ ↦ ((boolFairPrior : Measure Bool).prod (Measure.dirac t)) S) =
      fun t : ℝ ↦
        ENNReal.ofReal (1 / 2) * (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (true, t) +
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (false, t)) := by
    ext t
    rw [Measure.prod_apply hS]
    have h_coe : (boolFairPrior : Measure Bool) =
        ENNReal.ofReal (1 / 2) • Measure.dirac true +
          ENNReal.ofReal (1 / 2) • Measure.dirac false := rfl
    rw [h_coe, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac,
      Measure.dirac_apply' _ (measurable_prodMk_left hS),
      Measure.dirac_apply' _ (measurable_prodMk_left hS)]
    simp only [smul_eq_mul]
    have h1 : (Prod.mk true ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞) t =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (true, t) := by
      by_cases h : (true, t) ∈ S <;> simp [h]
    have h2 : (Prod.mk false ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞) t =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (false, t) := by
      by_cases h : (false, t) ∈ S <;> simp [h]
    rw [h1, h2]
    ring
  rw [h_eq]
  refine Measurable.const_mul ?_ _
  exact ((measurable_const.indicator (measurable_prodMk_left hS)).add
    (measurable_const.indicator (measurable_prodMk_left hS)))

/-- Minimum-informative extension `τ_min` of `atomlessRealPrivacyDist` on `Δ(Bool × ℝ)`. -/
def minExtBoolRealBeliefDist : ProbabilityMeasure (ProbabilityMeasure (Bool × ℝ)) :=
  unitIntervalOnReal.map boolRealRow

/-- **Counterexample for Erratum 3 (`Theorem \ref{prp:least-informative-signal}`, item `(2)`)**:
for the atomless `γ = atomlessRealPrivacyDist`, the full-disclosure belief distribution
`τ_full = fullDisclosureBoolRealBeliefDist` satisfies `marginalizeBeliefDist Prod.snd τ_full = γ`
and satisfies the product-measure `(τ_full ×ˢ τ_full)`-a.e. implication
`μ^θ = \hat{μ}^θ → μ = \hat{μ}` vacuously, yet `τ_full` is NOT a minimum-informative extension
of `γ`. -/
theorem counterexample_theorem2_atomless :
    marginalizeBeliefDist Prod.snd fullDisclosureBoolRealBeliefDist = atomlessRealPrivacyDist ∧
    (∀ᵐ p ∂((fullDisclosureBoolRealBeliefDist : Measure (ProbabilityMeasure (Bool × ℝ))).prod
      (fullDisclosureBoolRealBeliefDist : Measure (ProbabilityMeasure (Bool × ℝ)))),
      marginalize Prod.snd p.1 = marginalize Prod.snd p.2 → p.1 = p.2) ∧
    ¬ IsMinInformativeExt boolRealPrior Prod.snd atomlessRealPrivacyDist
      fullDisclosureBoolRealBeliefDist := by
  have hsb1 : StandardBorelSpace (ProbabilityMeasure ℝ) := standardBorelSpace_probabilityMeasure ℝ
  have hsb2 : StandardBorelSpace (ProbabilityMeasure (Bool × ℝ)) :=
    standardBorelSpace_probabilityMeasure (Bool × ℝ)
  refine ⟨?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_marginalizeBeliefDist, fullDisclosureBoolRealBeliefDist,
      atomlessRealPrivacyDist, toMeasure_probabilityMeasure_map, toMeasure_probabilityMeasure_map,
      Measure.map_map (measurable_marginalize measurable_snd) measurable_diracProba]
    have h_comp : marginalize Prod.snd ∘ (diracProba : Bool × ℝ → ProbabilityMeasure (Bool × ℝ)) =
        diracProba ∘ Prod.snd := by
      funext ⟨x, t⟩
      apply ProbabilityMeasure.toMeasure_injective
      ext B hB
      simp only [Function.comp_apply, marginalize_apply measurable_snd _ hB, diracProba_toMeasure,
        Measure.dirac_apply' _ (measurable_snd hB), Measure.dirac_apply' _ hB]
      rfl
    have h_snd_prior : (boolRealPrior : Measure (Bool × ℝ)).map Prod.snd =
        (unitIntervalOnReal : Measure ℝ) := by
      ext B hB
      rw [Measure.map_apply measurable_snd hB, ← Set.univ_prod]
      change ((boolFairPrior : Measure Bool).prod (unitIntervalOnReal : Measure ℝ))
        (Set.univ ×ˢ B) = _
      rw [Measure.prod_prod, measure_univ, one_mul]
    rw [h_comp, ← Measure.map_map measurable_diracProba measurable_snd, h_snd_prior]
  · rw [ae_iff]
    let E_eq : Set (ProbabilityMeasure (Bool × ℝ) × ProbabilityMeasure (Bool × ℝ)) :=
      {p | marginalize Prod.snd p.1 = marginalize Prod.snd p.2 ∧ p.1 ≠ p.2}
    have hE_meas : MeasurableSet E_eq :=
      (measurableSet_eq_fun ((measurable_marginalize measurable_snd).comp measurable_fst)
        ((measurable_marginalize measurable_snd).comp measurable_snd)).inter
        (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have hE_set :
        {p : ProbabilityMeasure (Bool × ℝ) × ProbabilityMeasure (Bool × ℝ) |
          ¬(marginalize Prod.snd p.1 = marginalize Prod.snd p.2 → p.1 = p.2)} = E_eq := by
      ext p; simp [E_eq, not_imp]
    rw [hE_set]
    have h_prod_map :
        ((fullDisclosureBoolRealBeliefDist : Measure (ProbabilityMeasure (Bool × ℝ))).prod
          (fullDisclosureBoolRealBeliefDist : Measure (ProbabilityMeasure (Bool × ℝ)))) =
        ((boolRealPrior : Measure (Bool × ℝ)).prod (boolRealPrior : Measure (Bool × ℝ))).map
          (Prod.map diracProba diracProba) := by
      rw [fullDisclosureBoolRealBeliefDist, toMeasure_probabilityMeasure_map]
      exact Measure.map_prod_map (boolRealPrior : Measure (Bool × ℝ))
        (boolRealPrior : Measure (Bool × ℝ))
        measurable_diracProba measurable_diracProba
    rw [h_prod_map, Measure.map_apply (measurable_diracProba.prodMap measurable_diracProba) hE_meas]
    have h_sub : (Prod.map diracProba diracProba) ⁻¹' E_eq ⊆
        {z : (Bool × ℝ) × (Bool × ℝ) | z.1.2 = z.2.2} := by
      rintro ⟨⟨x₁, t₁⟩, ⟨x₂, t₂⟩⟩ hmem
      have hm := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {t₁}) hmem.1
      simp only [Prod.map_apply] at hm
      rw [marginalize_apply measurable_snd _ (measurableSet_singleton t₁),
        marginalize_apply measurable_snd _ (measurableSet_singleton t₁),
        diracProba_toMeasure, diracProba_toMeasure,
        Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton t₁)),
        Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton t₁))] at hm
      by_cases h12 : t₁ = t₂
      · exact h12
      · simp [Set.mem_preimage, Set.mem_singleton_iff, Ne.symm h12] at hm
    refine measure_mono_null h_sub ?_
    have h_eq_set : {z : (Bool × ℝ) × (Bool × ℝ) | z.1.2 = z.2.2} =
        {z : (Bool × ℝ) × (Bool × ℝ) | (Prod.snd ∘ Prod.fst) z = (Prod.snd ∘ Prod.snd) z} := rfl
    rw [h_eq_set, Measure.measure_prod_null
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))]
    refine ae_of_all _ fun ⟨x₁, t₁⟩ ↦ ?_
    dsimp only
    have h_sec : Prod.mk (x₁, t₁) ⁻¹'
        {z : (Bool × ℝ) × (Bool × ℝ) | (Prod.snd ∘ Prod.fst) z = (Prod.snd ∘ Prod.snd) z} =
        Set.univ ×ˢ {t₁} := by
      ext ⟨x₂, t₂⟩
      simp [eq_comm]
    rw [h_sec]
    change ((boolFairPrior : Measure Bool).prod (unitIntervalOnReal : Measure ℝ))
      (Set.univ ×ˢ {t₁}) = 0
    rw [Measure.prod_prod, measure_univ, one_mul]
    have h_le : (unitIntervalOnReal : Measure ℝ) {t₁} ≤ volume {t₁} :=
      Measure.restrict_apply_le _ _
    rw [Real.volume_singleton] at h_le
    exact nonpos_iff_eq_zero.mp h_le
  · intro hmin
    have h_min_plaus : IsBayesianPlausible boolRealPrior minExtBoolRealBeliefDist := by
      rw [isBayesianPlausible_iff]
      ext S hS
      rw [Measure.bind_apply hS (TauCeti.Probability.samplingKernel _).aemeasurable,
        minExtBoolRealBeliefDist, toMeasure_probabilityMeasure_map,
        lintegral_map (Kernel.measurable_coe _ hS) measurable_boolRealRow]
      have h_row_coe : ∀ t : ℝ, (boolRealRow t : Measure (Bool × ℝ)) =
          (boolFairPrior : Measure Bool).prod (Measure.dirac t) := fun _ ↦ rfl
      simp_rw [TauCeti.Probability.samplingKernel_apply, h_row_coe, Measure.prod_apply hS]
      have h_ind_eq : (fun p : ℝ × Bool ↦ (Measure.dirac p.1) (Prod.mk p.2 ⁻¹' S)) =
          (S.indicator (fun _ : Bool × ℝ ↦ (1 : ℝ≥0∞))) ∘ Prod.swap := by
        ext ⟨t, x⟩
        rw [Measure.dirac_apply' _ (measurable_prodMk_left hS)]
        rfl
      have h_meas_swap : Measurable
          (fun p : ℝ × Bool ↦ (Measure.dirac p.1) (Prod.mk p.2 ⁻¹' S)) := by
        rw [h_ind_eq]
        exact (measurable_const.indicator hS).comp measurable_swap
      rw [lintegral_lintegral_swap h_meas_swap.aemeasurable]
      have h_dir : ∀ x : Bool, (fun t : ℝ ↦ (Measure.dirac t) (Prod.mk x ⁻¹' S)) =
          (Prod.mk x ⁻¹' S).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) := by
        intro x
        ext t
        rw [Measure.dirac_apply' _ (measurable_prodMk_left hS)]
        rfl
      simp_rw [h_dir]
      change _ = ((boolFairPrior : Measure Bool).prod (unitIntervalOnReal : Measure ℝ)) S
      rw [Measure.prod_apply hS]
      exact lintegral_congr fun y ↦ lintegral_indicator_one (measurable_prodMk_left hS)
    have h_min_marg : marginalizeBeliefDist Prod.snd minExtBoolRealBeliefDist =
        atomlessRealPrivacyDist := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_marginalizeBeliefDist, minExtBoolRealBeliefDist, atomlessRealPrivacyDist,
        toMeasure_probabilityMeasure_map, toMeasure_probabilityMeasure_map,
        Measure.map_map (measurable_marginalize measurable_snd) measurable_boolRealRow]
      refine Measure.map_congr (ae_of_all _ fun t ↦ ?_)
      apply ProbabilityMeasure.toMeasure_injective
      ext B hB
      rw [Function.comp_apply, marginalize_apply measurable_snd _ hB, ← Set.univ_prod]
      change ((boolFairPrior : Measure Bool).prod (Measure.dirac t)) (Set.univ ×ˢ B) =
        (diracProba t : Measure ℝ) B
      rw [Measure.prod_prod, measure_univ, one_mul, diracProba_toMeasure]
    have h_dom : BlackwellDom fullDisclosureBoolRealBeliefDist minExtBoolRealBeliefDist := by
      let K_split : Kernel (ProbabilityMeasure (Bool × ℝ)) (ProbabilityMeasure (Bool × ℝ)) :=
        ⟨fun μ ↦ (μ : Measure (Bool × ℝ)).map diracProba,
          Measure.measurable_of_measurable_coe _ fun U hU ↦ by
            have h_eq : (fun μ : ProbabilityMeasure (Bool × ℝ) ↦
                ((μ : Measure (Bool × ℝ)).map diracProba) U) =
                fun μ : ProbabilityMeasure (Bool × ℝ) ↦
                  (μ : Measure (Bool × ℝ)) (diracProba ⁻¹' U) := by
              ext μ; exact Measure.map_apply measurable_diracProba hU
            rw [h_eq]
            exact (Measure.measurable_coe (measurable_diracProba hU)).comp measurable_subtype_coe⟩
      have hK_markov : IsMarkovKernel K_split :=
        ⟨fun μ ↦ (μ.map diracProba).prop⟩
      refine ⟨K_split, ⟨hK_markov, ?_⟩, ?_⟩
      · refine ae_of_all _ fun μ ↦ ?_
        ext S hS
        rw [Measure.bind_apply hS (TauCeti.Probability.samplingKernel _).aemeasurable]
        change ∫⁻ ν, (TauCeti.Probability.samplingKernel _ ν) S ∂
          ((μ : Measure (Bool × ℝ)).map diracProba) = _
        rw [lintegral_map (Kernel.measurable_coe _ hS) measurable_diracProba]
        simp only [TauCeti.Probability.samplingKernel_apply, diracProba_toMeasure,
          Measure.dirac_apply' _ hS]
        exact lintegral_indicator_one hS
      · ext U hU
        rw [Measure.bind_apply hU K_split.aemeasurable,
          fullDisclosureBoolRealBeliefDist, minExtBoolRealBeliefDist,
          toMeasure_probabilityMeasure_map, toMeasure_probabilityMeasure_map,
          Measure.map_apply measurable_diracProba hU,
          lintegral_map (K_split.measurable_coe hU) measurable_boolRealRow]
        have h_eq : (fun t : ℝ ↦ K_split (boolRealRow t) U) =
            fun t : ℝ ↦ (boolRealRow t : Measure (Bool × ℝ)) (diracProba ⁻¹' U) := by
          ext t
          exact Measure.map_apply measurable_diracProba hU
        simp_rw [h_eq]
        have h_bar := congrArg (fun m : Measure (Bool × ℝ) ↦ m (diracProba ⁻¹' U)) h_min_plaus
        rw [Measure.bind_apply (measurable_diracProba hU)
          (TauCeti.Probability.samplingKernel _).aemeasurable,
          minExtBoolRealBeliefDist, toMeasure_probabilityMeasure_map] at h_bar
        rw [lintegral_map (Kernel.measurable_coe _ (measurable_diracProba hU))
          measurable_boolRealRow] at h_bar
        simp only [TauCeti.Probability.samplingKernel_apply] at h_bar
        exact h_bar.symm
    have h_not_rev : ¬ BlackwellDom minExtBoolRealBeliefDist fullDisclosureBoolRealBeliefDist := by
      rintro ⟨K, ⟨hK_markov, hK_mean⟩, hK_comp⟩
      have h_dirac_ae : ∀ᵐ μ ∂(fullDisclosureBoolRealBeliefDist :
          Measure (ProbabilityMeasure (Bool × ℝ))), K μ = Measure.dirac μ := by
        have h_fd_ae : ∀ᵐ μ ∂(fullDisclosureBoolRealBeliefDist :
            Measure (ProbabilityMeasure (Bool × ℝ))), ∃ ω, μ = diracProba ω := by
          rw [ae_iff, fullDisclosureBoolRealBeliefDist, toMeasure_probabilityMeasure_map]
          have h_range_compl : {a : ProbabilityMeasure (Bool × ℝ) | ¬∃ ω, a = diracProba ω} =
              (Set.range (diracProba : Bool × ℝ → ProbabilityMeasure (Bool × ℝ)))ᶜ := by
            ext a; simp [eq_comm]
          rw [h_range_compl, Measure.map_apply measurable_diracProba
            (measurableSet_range_diracProba _).compl]
          have h_pre : diracProba ⁻¹' (Set.range (diracProba : Bool × ℝ →
              ProbabilityMeasure (Bool × ℝ)))ᶜ = ∅ := by
            ext ω; simp
          rw [h_pre, measure_empty]
        filter_upwards [h_fd_ae, hK_mean] with μ ⟨ω, hμ⟩ hmean
        subst hμ
        ext U hU
        rw [Measure.dirac_apply' _ hU]
        have h_eval := congrArg (fun m : Measure (Bool × ℝ) ↦ m {ω}ᶜ) hmean
        rw [Measure.bind_apply (measurableSet_singleton ω).compl
          (TauCeti.Probability.samplingKernel _).aemeasurable] at h_eval
        have h_rhs0 : (diracProba ω : Measure (Bool × ℝ)) {ω}ᶜ = 0 := by
          simp [diracProba_toMeasure, Measure.dirac_apply' _ (measurableSet_singleton ω).compl]
        rw [h_rhs0] at h_eval
        have h_eval' : ∫⁻ μ', (μ' : Measure (Bool × ℝ)) {ω}ᶜ ∂(K (diracProba ω)) = 0 := by
          simpa [TauCeti.Probability.samplingKernel_apply] using h_eval
        have h_ae_dirac : ∀ᵐ μ' ∂(K (diracProba ω)), μ' = diracProba ω := by
          have h0 := (lintegral_eq_zero_iff
            ((Measure.measurable_coe (measurableSet_singleton ω).compl).comp
              measurable_subtype_coe)).mp h_eval'
          filter_upwards [h0] with μ' hμ'
          apply ProbabilityMeasure.toMeasure_injective
          ext B hB
          rw [diracProba_toMeasure, Measure.dirac_apply' _ hB]
          by_cases hωB : ω ∈ B
          · rw [Set.indicator_of_mem hωB, Pi.one_apply]
            have hc := prob_compl_eq_one_sub (μ := (μ' : Measure (Bool × ℝ))) hB
            have hBc0 : (μ' : Measure (Bool × ℝ)) Bᶜ = 0 :=
              measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hωB)) hμ'
            rw [hBc0] at hc
            exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
          · rw [Set.indicator_of_notMem hωB]
            exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hωB) hμ'
        by_cases hmem : diracProba ω ∈ U
        · rw [Set.indicator_of_mem hmem, Pi.one_apply]
          have hUc0 : K (diracProba ω) Uᶜ = 0 :=
            measure_mono_null
              (show Uᶜ ⊆ {μ' : ProbabilityMeasure (Bool × ℝ) | ¬μ' = diracProba ω} from
                fun μ' hμ' h_eq ↦ hμ' (h_eq ▸ hmem))
              (ae_iff.mp h_ae_dirac)
          have hc := prob_compl_eq_one_sub (μ := K (diracProba ω)) hU
          rw [hUc0] at hc
          exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
        · rw [Set.indicator_of_notMem hmem]
          exact measure_mono_null
            (show U ⊆ {μ' : ProbabilityMeasure (Bool × ℝ) | ¬μ' = diracProba ω} from
              fun μ' hμ' h_eq ↦ hmem (h_eq ▸ hμ'))
            (ae_iff.mp h_ae_dirac)
      have h_eq_dist : minExtBoolRealBeliefDist = fullDisclosureBoolRealBeliefDist := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [hK_comp, Measure.bind_congr_right h_dirac_ae, Measure.bind_dirac]
      let S_dirac : Set (ProbabilityMeasure (Bool × ℝ)) := Set.range diracProba
      have hS_meas : MeasurableSet S_dirac := measurableSet_range_diracProba (Bool × ℝ)
      have h_eval := congrArg (fun γ : ProbabilityMeasure (ProbabilityMeasure (Bool × ℝ)) ↦
        (γ : Measure (ProbabilityMeasure (Bool × ℝ))) S_dirac) h_eq_dist
      have h_fd_one :
          (fullDisclosureBoolRealBeliefDist : Measure (ProbabilityMeasure (Bool × ℝ))) S_dirac =
            1 := by
        rw [fullDisclosureBoolRealBeliefDist, toMeasure_probabilityMeasure_map,
          Measure.map_apply measurable_diracProba hS_meas]
        have h_pre : diracProba ⁻¹' S_dirac = Set.univ := by
          ext ω; simp [S_dirac]
        rw [h_pre, measure_univ]
      have h_min_zero :
          (minExtBoolRealBeliefDist : Measure (ProbabilityMeasure (Bool × ℝ))) S_dirac = 0 := by
        rw [minExtBoolRealBeliefDist, toMeasure_probabilityMeasure_map,
          Measure.map_apply measurable_boolRealRow hS_meas]
        have h_pre : boolRealRow ⁻¹' S_dirac = ∅ := by
          ext t
          simp only [S_dirac, Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false,
            not_exists]
          intro ⟨x, t'⟩ h_eq
          have h_m := congrArg (fun μ : ProbabilityMeasure (Bool × ℝ) ↦
            (μ : Measure (Bool × ℝ)) {(!x, t)}) h_eq
          have h_lhs_pos : (0 : ℝ≥0∞) < (boolRealRow t : Measure (Bool × ℝ)) {(!x, t)} := by
            have h_sing : ({(!x, t)} : Set (Bool × ℝ)) = {!x} ×ˢ {t} :=
              (Set.singleton_prod_singleton).symm
            change (0 : ℝ≥0∞) < ((boolFairPrior : Measure Bool).prod (Measure.dirac t)) {(!x, t)}
            rw [h_sing, Measure.prod_prod, boolFairPrior_apply_singleton,
              Measure.dirac_apply' _ (measurableSet_singleton t)]
            simp
          have h_rhs_zero : (diracProba (x, t') : Measure (Bool × ℝ)) {(!x, t)} = 0 := by
            rw [diracProba_toMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]
            have h_ne : (!x, t) ≠ (x, t') := by
              intro h
              cases x <;> simp at h
            simp
          rw [h_rhs_zero] at h_m
          exact h_lhs_pos.ne' h_m.symm
        rw [h_pre, measure_empty]
      rw [h_min_zero, h_fd_one] at h_eval
      exact zero_ne_one h_eval
    exact hmin.2.2 minExtBoolRealBeliefDist h_min_plaus h_min_marg ⟨h_dom, h_not_rev⟩

end CanonicalWitnesses

end Papers.arxiv_2511_21196
