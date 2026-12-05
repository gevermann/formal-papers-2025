module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.PhaseSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
public import PaperLib.Probability.LevyProcess.PoissonIntegral

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Pure-Jump Lévy Noise and Small-Jump Truncation

This module formalizes the pure-jump Lévy noise ingredients from Section 2 of Hao Yang and
Jian Wang, *Weak irreducibility of stochastic delay differential equation driven by pure jump
noise* (`arXiv:2509.01519`).

## Main declarations

* `IsLevyMeasure`, `IsSymmetricMeasure`: Lévy measure integrability and symmetry condition (A0),
  with $\sigma$-finiteness, finite tail measures, $L^1$/$L^2$ annulus bounds, and vanishing
  annulus mean under symmetry.
* `finJumpSum`, `smallJumpSigma`, `truncSmallJumpLevy`: finite-intensity uncompensated jump sums
  and compensated small-jump processes, with deterministic càdlàg paths, measurability, and
  coordinate agreement with `ProbabilityTheory.poissonIntegral`.
* `truncSmallJumpLevy_moments`, `measure_exists_truncSmallJumpLevy_gt_le`: mean zero, $L^2$
  isometry, and Doob $L^2$ maximal tail inequality on $[0, T]$ for compensated annulus processes.

## Source correspondence

* `8-31.tex`, Section 2: Lévy measure $\nu$, assumption `(A0)`,
  and truncated small-jump martingales.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_01519

/-! ### Lévy measures and symmetry -/

section LevyMeasure

variable {n : ℕ} {ν : Measure (Euc n)}

/-- A Borel measure `ν` on $\mathbb{R}^n$ is a **Lévy measure** if `ν {0} = 0` and
$\int \min(\|z\|^2, 1) \, d\nu(z) < \infty$. -/
def IsLevyMeasure (ν : Measure (Euc n)) : Prop :=
  ν {0} = 0 ∧ ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν < ⊤

/-- Definitional expansion of `IsLevyMeasure`. -/
lemma isLevyMeasure_def (ν : Measure (Euc n)) :
    IsLevyMeasure ν = (ν {0} = 0 ∧ ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν < ⊤) := rfl

/-- Equivalence characterization of `IsLevyMeasure`. -/
@[simp, grind =]
theorem isLevyMeasure_iff :
    IsLevyMeasure ν ↔ ν {0} = 0 ∧ ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν < ⊤ := Iff.rfl

/-- Every Lévy measure assigns finite mass to `{z | ε < ‖z‖}` for `ε > 0`. -/
theorem IsLevyMeasure.measure_norm_gt_lt_top (hν : IsLevyMeasure ν) {ε : ℝ} (hε : 0 < ε) :
    ν {z | ε < ‖z‖} < ⊤ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (min (ε ^ 2) 1)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_min (sq_pos_of_pos hε) zero_lt_one)).ne'
  have hle : c * ν {z | ε < ‖z‖} ≤ ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν := by
    rw [← lintegral_indicator_const (measurableSet_lt measurable_const continuous_norm.measurable)]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : ε < ‖z‖
    · simp only [Set.mem_ofPred_eq, hz, indicator_of_mem, c]
      exact ENNReal.ofReal_le_ofReal (min_le_min_right 1 (by nlinarith))
    · simp [hz]
  exact lt_top_iff_ne_top.mpr fun ht ↦ hν.2.not_ge (by rwa [ht, ENNReal.mul_top hc0] at hle)

/-- Every Lévy measure is `σ`-finite. -/
theorem IsLevyMeasure.sigmaFinite (hν : IsLevyMeasure ν) : SigmaFinite ν := by
  refine ⟨⟨⟨fun k ↦ if k = 0 then {0} else {z : Euc n | 1 / (k : ℝ) < ‖z‖},
    fun _ ↦ trivial, fun k ↦ ?_, ?_⟩⟩⟩
  · by_cases hk : k = 0 <;> [simp [hk, hν.1];
      simpa [hk] using hν.measure_norm_gt_lt_top (by positivity)]
  · ext z; simp only [mem_iUnion, mem_univ, iff_true]
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz)
      exact ⟨k + 1, by simpa [Nat.cast_add, Nat.cast_one] using hk⟩

/-- On `{z | δ < ‖z‖ ∧ ‖z‖ ≤ ε}` with `δ > 0`, `‖z‖` is `ν`-integrable. -/
theorem IsLevyMeasure.integrable_norm_Ioc (hν : IsLevyMeasure ν) {δ ε : ℝ} (hδ : 0 < δ)
    (_hε : δ ≤ ε) : IntegrableOn (fun z ↦ ‖z‖) {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ν := by
  have hS : MeasurableSet {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have : IsFiniteMeasure (ν.restrict {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε}) := isFiniteMeasure_restrict.mpr
    ((measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
      (hν.measure_norm_gt_lt_top hδ)).ne
  refine Integrable.of_bound continuous_norm.aestronglyMeasurable (max ε 0) ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [Real.norm_of_nonneg (norm_nonneg z)]
  exact (Set.mem_ofPred_eq.mp hz).2.trans (le_max_left _ _)

/-- On `{z | δ < ‖z‖ ∧ ‖z‖ ≤ ε}` with `δ > 0`, `id` is `ν`-integrable. -/
theorem IsLevyMeasure.integrable_id_Ioc (hν : IsLevyMeasure ν) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : δ ≤ ε) : IntegrableOn id {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ν :=
  (hν.integrable_norm_Ioc hδ hε).mono' continuous_id.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simp)

/-- On `{z | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}` with `0 ≤ ε ≤ 1`, `‖z‖ ^ 2` is `ν`-integrable. -/
theorem IsLevyMeasure.integrable_norm_sq_Ioc (hν : IsLevyMeasure ν) {ε : ℝ} (_hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) : IntegrableOn (fun z ↦ ‖z‖ ^ 2) {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ν := by
  have hS : MeasurableSet {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem hS fun z hz ↦ ?_)).trans_lt
    ((setLIntegral_le_lintegral _ _).trans_lt hν.2)
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [(Set.mem_ofPred_eq.mp hz).2, norm_nonneg z]
  rw [Real.eNorm_eq_ofReal (sq_nonneg _), min_eq_left hz1]

/-- Symmetry condition on a Borel measure `ν`: `ν C = ν (-C)` for every measurable set `C`. -/
def IsSymmetricMeasure (ν : Measure (Euc n)) : Prop :=
  ∀ C : Set (Euc n), MeasurableSet C → ν C = ν (Neg.neg '' C)

/-- Definitional expansion of `IsSymmetricMeasure`. -/
lemma isSymmetricMeasure_def (ν : Measure (Euc n)) :
    IsSymmetricMeasure ν = ∀ C : Set (Euc n), MeasurableSet C → ν C = ν (Neg.neg '' C) := rfl

/-- Equivalence characterization of `IsSymmetricMeasure`. -/
@[simp, grind =]
theorem isSymmetricMeasure_iff :
    IsSymmetricMeasure ν ↔ ∀ C : Set (Euc n), MeasurableSet C → ν C = ν (Neg.neg '' C) := Iff.rfl

/-- For a symmetric Lévy measure, the mean vector over any bounded annulus vanishes. -/
theorem IsSymmetricMeasure.integral_id_Ioc_eq_zero (_hν : IsLevyMeasure ν)
    (hsym : IsSymmetricMeasure ν) {δ ε : ℝ} (_hδ : 0 < δ) (_hε : δ ≤ ε) :
    ∫ z in {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε}, z ∂ν = 0 := by
  let S : Set (Euc n) := {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hmap : ν.map (Neg.neg : Euc n → Euc n) = ν := by
    ext C hC; rw [Measure.map_apply measurable_neg hC,
      show Neg.neg ⁻¹' C = Neg.neg '' C by
        ext x; exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, h⟩ ↦ by simpa [← h] using hy⟩]
    exact (hsym C hC).symm
  have hneg : ∫ z in S, z ∂ν = -∫ z in S, z ∂ν := by
    change ∫ z in S, id z ∂ν = -∫ z in S, z ∂ν
    conv_lhs => rw [← hmap]
    rw [setIntegral_map hS continuous_id.aestronglyMeasurable measurable_neg.aemeasurable,
      show Neg.neg ⁻¹' S = S by ext z; simp [S]]
    simp only [id_eq]; rw [integral_neg]
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg :
    (2 : ℝ) • ∫ z in S, z ∂ν = 0)).resolve_left two_ne_zero

end LevyMeasure

/-! ### Finite-intensity jump sums and truncated small-jump processes -/

section JumpSum

private noncomputable def truncSetInt {L : Type*} [MeasurableSpace L] (B : Set L) (g : L → ℝ)
    (μ : Measure L) : ℝ :=
  ({ξ : Measure L | ξ B < ⊤}.indicator
      (fun ξ ↦ ∫⁻ x in B, ENNReal.ofReal (max (g x) 0) ∂ξ) μ).toReal -
    ({ξ : Measure L | ξ B < ⊤}.indicator
      (fun ξ ↦ ∫⁻ x in B, ENNReal.ofReal (max (-g x) 0) ∂ξ) μ).toReal

private lemma measurable_truncSetInt {L : Type*} [MeasurableSpace L] {B : Set L}
    (hB : MeasurableSet B) {g : L → ℝ} (hg : Measurable g) : Measurable (truncSetInt B g) := by
  have hm {h : L → ℝ≥0∞} (hh : Measurable h) : Measurable fun μ : Measure L ↦
      ({ξ : Measure L | ξ B < ⊤}.indicator (fun ξ ↦ ∫⁻ x in B, h x ∂ξ) μ).toReal := by
    simp_rw [← lintegral_indicator hB]
    exact ((Measure.measurable_lintegral (hh.indicator hB)).indicator
      (measurableSet_lt (Measure.measurable_coe hB) measurable_const)).ennreal_toReal
  exact (hm (hg.max measurable_const).ennreal_ofReal).sub
    (hm (hg.neg.max measurable_const).ennreal_ofReal)

private lemma truncSetInt_eq_setIntegral {L : Type*} [MeasurableSpace L] {B : Set L}
    {g : L → ℝ} (hg : Measurable g) {μ : Measure L} (hμ : μ B < ⊤) (hint : IntegrableOn g B μ) :
    truncSetInt B g μ = ∫ x in B, g x ∂μ := by
  have h1 : (∫⁻ x in B, ENNReal.ofReal (max (g x) 0) ∂μ).toReal = ∫ x in B, max (g x) 0 ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hg.max measurable_const).aestronglyMeasurable).symm
  have h2 : (∫⁻ x in B, ENNReal.ofReal (max (-g x) 0) ∂μ).toReal = ∫ x in B, max (-g x) 0 ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hg.neg.max measurable_const).aestronglyMeasurable).symm
  simp only [truncSetInt, Set.mem_ofPred_eq, hμ, Set.indicator_of_mem, h1, h2]
  rw [← integral_sub hint.pos_part hint.neg_part]
  exact integral_congr_ae (ae_of_all _ fun x ↦ max_zero_sub_max_neg_zero_eq_self (g x))

private lemma truncSetInt_restrict {L : Type*} [MeasurableSpace L] {B S : Set L}
    (hB : MeasurableSet B) (hBS : B ⊆ S) (g : L → ℝ) (μ : Measure L) :
    truncSetInt B g (μ.restrict S) = truncSetInt B g μ := by
  dsimp only [truncSetInt]
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Measure.restrict_apply hB,
    Set.inter_eq_left.mpr hBS, Measure.restrict_restrict hB, Set.inter_eq_left.mpr hBS]

private lemma truncSetInt_univ_sum_dirac {L : Type*} [MeasurableSpace L] {g : L → ℝ}
    (hg : Measurable g) (n : ℕ) (x : ℕ → L) :
    truncSetInt Set.univ g (∑ i ∈ Finset.range n, Measure.dirac (x i)) =
      ∑ i ∈ Finset.range n, g (x i) := by
  have hd (y : L) : Integrable g (Measure.dirac y) := ⟨hg.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_dirac' y hg.eNorm]; exact eNorm_lt_top⟩
  rw [truncSetInt_eq_setIntegral hg (by simp)
      (integrableOn_univ.mpr (integrable_finsetSum_measure.mpr fun i _ ↦ hd (x i))),
    setIntegral_univ, integral_finsetSum_measure fun i _ ↦ hd (x i)]
  simp [integral_dirac' _ _ hg.stronglyMeasurable]

private def goodSum {n : ℕ} (A : Set (Euc n)) (μ : Measure (Euc n × ℝ≥0)) : Prop :=
  μ (A ×ˢ {0}) = 0 ∧ (∀ k : ℕ, μ (A ×ˢ Set.Iic (k : ℝ≥0)) < ⊤) ∧
    (∀ k : ℕ, ∫⁻ p in A ×ˢ Set.Iic (k : ℝ≥0), ‖p.1‖ₑ ∂μ < ⊤)

private lemma goodSum_restrict {n : ℕ} {A S : Set (Euc n)} (hAS : A ⊆ S)
    (hA : MeasurableSet A) (μ : Measure (Euc n × ℝ≥0)) :
    goodSum A (μ.restrict (S ×ˢ Set.univ)) ↔ goodSum A μ := by
  have h1 : (A ×ˢ ({0} : Set ℝ≥0)) ∩ (S ×ˢ Set.univ) = A ×ˢ {0} :=
    Set.inter_eq_left.mpr (Set.prod_mono hAS (Set.subset_univ _))
  have h2 (k : ℕ) : (A ×ˢ Set.Iic (k : ℝ≥0)) ∩ (S ×ˢ Set.univ) = A ×ˢ Set.Iic (k : ℝ≥0) :=
    Set.inter_eq_left.mpr (Set.prod_mono hAS (Set.subset_univ _))
  simp only [goodSum,
    Measure.restrict_apply (hA.prod (measurableSet_singleton (0 : ℝ≥0))), h1,
    Measure.restrict_apply (hA.prod measurableSet_Iic),
    Measure.restrict_restrict (hA.prod measurableSet_Iic), h2]

private lemma goodSum.integrableOn {n : ℕ} {A : Set (Euc n)} {μ : Measure (Euc n × ℝ≥0)}
    (h : goodSum A μ) (t : ℝ≥0) : IntegrableOn (fun p : Euc n × ℝ≥0 ↦ p.1) (A ×ˢ Set.Iic t) μ :=
  ⟨continuous_fst.aestronglyMeasurable,
    (lintegral_mono_set (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr
      (by exact_mod_cast Nat.le_ceil (t : ℝ))))).trans_lt (h.2.2 ⌈(t : ℝ)⌉₊)⟩

private lemma measurableSet_goodSum {n : ℕ} {A : Set (Euc n)} (hA : MeasurableSet A) :
    MeasurableSet {μ : Measure (Euc n × ℝ≥0) | goodSum A μ} := by
  have heq : {μ : Measure (Euc n × ℝ≥0) | goodSum A μ} =
      ((fun μ : Measure (Euc n × ℝ≥0) ↦ μ (A ×ˢ {0})) ⁻¹' {0}) ∩
        ((⋂ k : ℕ, {μ | μ (A ×ˢ Set.Iic (k : ℝ≥0)) < ⊤}) ∩
          ⋂ k : ℕ, {μ | ∫⁻ p in A ×ˢ Set.Iic (k : ℝ≥0), ‖p.1‖ₑ ∂μ < ⊤}) := by
    ext μ; simp [goodSum]
  have hk1 (k : ℕ) : MeasurableSet {μ : Measure (Euc n × ℝ≥0) |
      μ (A ×ˢ Set.Iic (k : ℝ≥0)) < ⊤} :=
    measurableSet_lt (Measure.measurable_coe (hA.prod measurableSet_Iic)) measurable_const
  have hk2 (k : ℕ) : MeasurableSet {μ : Measure (Euc n × ℝ≥0) |
      ∫⁻ p in A ×ˢ Set.Iic (k : ℝ≥0), ‖p.1‖ₑ ∂μ < ⊤} := by
    refine measurableSet_lt ?_ measurable_const
    simpa only [lintegral_indicator (hA.prod measurableSet_Iic)] using
      Measure.measurable_lintegral ((continuous_fst.eNorm.measurable).indicator
        (hA.prod (measurableSet_Iic : MeasurableSet (Set.Iic (k : ℝ≥0)))))
  rw [heq]
  exact ((measurableSet_singleton (0 : ℝ≥0∞)).preimage
    (Measure.measurable_coe (hA.prod (measurableSet_singleton (0 : ℝ≥0))))).inter
    ((MeasurableSet.iInter hk1).inter (MeasurableSet.iInter hk2))

/-- Uncompensated jump sum $\sum_{0 < s \le t, \Delta L_s \in A} \Delta L_s$ for a point measure `N`
on $\mathbb{R}^n \times \mathbb{R}_{\ge 0}$, guarded so paths are càdlàg and vanish at `0`
identically in `ω`. -/
noncomputable def finJumpSum {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (A : Set (Euc n)) (t : ℝ≥0) (ω : Ω) : Euc n :=
  @ite _ ((N ω) (A ×ˢ {0}) = 0 ∧ (∀ k : ℕ, (N ω) (A ×ˢ Set.Iic (k : ℝ≥0)) < ⊤) ∧
      (∀ k : ℕ, ∫⁻ p in A ×ˢ Set.Iic (k : ℝ≥0), ‖p.1‖ₑ ∂(N ω) < ⊤))
    (Classical.propDecidable _) (∫ p in A ×ˢ Set.Iic t, p.1 ∂(N ω)) 0

/-- Definitional expansion of `finJumpSum`. -/
lemma finJumpSum_def {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (A : Set (Euc n)) (t : ℝ≥0) (ω : Ω) :
    finJumpSum N A t ω =
      @ite _ ((N ω) (A ×ˢ {0}) = 0 ∧ (∀ k : ℕ, (N ω) (A ×ˢ Set.Iic (k : ℝ≥0)) < ⊤) ∧
          (∀ k : ℕ, ∫⁻ p in A ×ˢ Set.Iic (k : ℝ≥0), ‖p.1‖ₑ ∂(N ω) < ⊤))
        (Classical.propDecidable _) (∫ p in A ×ˢ Set.Iic t, p.1 ∂(N ω)) 0 := rfl

private lemma finJumpSum_of_good {Ω : Type*} {n : ℕ} {N : Ω → Measure (Euc n × ℝ≥0)}
    {A : Set (Euc n)} (t : ℝ≥0) {ω : Ω} (h : goodSum A (N ω)) :
    finJumpSum N A t ω = ∫ p in A ×ˢ Set.Iic t, p.1 ∂(N ω) :=
  @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hn ↦ absurd h hn

private lemma finJumpSum_of_not_good {Ω : Type*} {n : ℕ} {N : Ω → Measure (Euc n × ℝ≥0)}
    {A : Set (Euc n)} (t : ℝ≥0) {ω : Ω} (h : ¬ goodSum A (N ω)) : finJumpSum N A t ω = 0 :=
  @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hp ↦ absurd hp h

/-- `finJumpSum N A 0 ω = 0` for every `ω : Ω`. -/
@[simp]
theorem finJumpSum_zero {Ω : Type*} {n : ℕ} (N : Ω → Measure (Euc n × ℝ≥0))
    (A : Set (Euc n)) (ω : Ω) : finJumpSum N A 0 ω = 0 := by
  by_cases h : goodSum A (N ω)
  · rw [finJumpSum_of_good 0 h]
    have hz : (N ω) (A ×ˢ Set.Iic (0 : ℝ≥0)) = 0 := by
      rw [show (0 : ℝ≥0) = ⊥ from rfl, Set.Iic_bot]; exact h.1
    simp [Measure.restrict_eq_zero.mpr hz]
  · exact finJumpSum_of_not_good 0 h

/-- If `(N ω) (A ×ˢ Set.Iic T) = 0`, then `finJumpSum N A t ω = 0` for all `t ≤ T`. -/
theorem finJumpSum_eq_zero_of_measure_eq_zero {Ω : Type*} {n : ℕ}
    {N : Ω → Measure (Euc n × ℝ≥0)} {A : Set (Euc n)} {T t : ℝ≥0} {ω : Ω}
    (h0 : (N ω) (A ×ˢ Set.Iic T) = 0) (ht : t ≤ T) : finJumpSum N A t ω = 0 := by
  by_cases h : goodSum A (N ω)
  · rw [finJumpSum_of_good t h]
    exact by simp [Measure.restrict_eq_zero.mpr (le_antisymm ((measure_mono
      (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr ht))).trans_eq h0) bot_le)]
  · exact finJumpSum_of_not_good t h

private lemma tendsto_setIntegral_Iic_filter {n : ℕ} (A : Set (Euc n)) (μ : Measure (Euc n × ℝ≥0))
    {k : ℕ} (hint : Integrable (fun p : Euc n × ℝ≥0 ↦ p.1) (μ.restrict (A ×ˢ Set.Iic (k : ℝ≥0))))
    {F : Filter ℝ≥0} [F.IsCountablyGenerated] (hFk : ∀ᶠ s in F, s ≤ (k : ℝ≥0)) {L : Set ℝ≥0}
    (hsub : ∀ p : Euc n × ℝ≥0, ∀ᶠ s in F, p.2 ≤ s ↔ p.2 ∈ L) :
    Tendsto (fun s ↦ ∫ p in A ×ˢ Set.Iic s, p.1 ∂μ) F
      (𝓝 (∫ p, (Set.univ ×ˢ L).indicator Prod.fst p ∂(μ.restrict (A ×ˢ Set.Iic (k : ℝ≥0))))) := by
  let μk := μ.restrict (A ×ˢ Set.Iic (k : ℝ≥0))
  have heq : (fun s ↦ ∫ p in A ×ˢ Set.Iic s, p.1 ∂μ) =ᶠ[F]
      fun s ↦ ∫ p, (Set.univ ×ˢ Set.Iic s).indicator Prod.fst p ∂μk :=
    hFk.mono fun s hs ↦ by
      have hs' : A ×ˢ Set.Iic s = (Set.univ ×ˢ Set.Iic s) ∩ (A ×ˢ Set.Iic (k : ℝ≥0)) := by
        ext p; simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, Set.mem_Iic, true_and]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨b, a, b.trans hs⟩, fun ⟨b, a, _⟩ ↦ ⟨a, b⟩⟩
      dsimp only; rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Iic),
        Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Iic), ← hs']
  refine (tendsto_congr' heq).mpr (tendsto_integral_filter_of_dominated_convergence
    (fun p ↦ ‖p.1‖) (Eventually.of_forall fun _ ↦ (continuous_fst.measurable.indicator
      (MeasurableSet.univ.prod measurableSet_Iic)).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ae_of_all _ fun p ↦ by
      by_cases hp : p ∈ Set.univ ×ˢ Set.Iic s <;> simp [hp])
    hint.norm (ae_of_all _ fun p ↦ tendsto_const_nhds.congr' ((hsub p).mono fun s hs ↦ by
      by_cases hpL : p.2 ∈ L <;> simp [hpL, hs])))

/-- Every sample path `t ↦ finJumpSum N A t ω` is càdlàg on `[0, ∞)`. -/
theorem isCadlag_finJumpSum {Ω : Type*} {n : ℕ} (N : Ω → Measure (Euc n × ℝ≥0))
    (A : Set (Euc n)) (ω : Ω) : IsCadlag (fun t ↦ finJumpSum N A t ω) := by
  by_cases h : goodSum A (N ω)
  · rw [show (fun t ↦ finJumpSum N A t ω) = fun t ↦ ∫ p in A ×ˢ Set.Iic t, p.1 ∂(N ω) from
      funext fun t ↦ finJumpSum_of_good t h]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · let k : ℕ := ⌈(t : ℝ)⌉₊ + 1
      have htk : t < (k : ℝ≥0) :=
        (by exact_mod_cast Nat.le_ceil (t : ℝ) : t ≤ (⌈(t : ℝ)⌉₊ : ℝ≥0)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self _)
      have hint : Integrable (fun p : Euc n × ℝ≥0 ↦ p.1)
          ((N ω).restrict (A ×ˢ Set.Iic (k : ℝ≥0))) :=
        ⟨continuous_fst.aestronglyMeasurable, h.2.2 k⟩
      have hten := tendsto_setIntegral_Iic_filter A (N ω) hint (F := 𝓝[Set.Ioi t] t)
        (eventually_nhdsWithin_of_eventually_nhds
          (eventually_of_mem (Iio_mem_nhds htk) fun _ hs ↦ le_of_lt hs))
        (L := Set.Iic t) fun p ↦ by
          by_cases hpt : p.2 ≤ t
          · exact eventually_nhdsWithin_of_forall fun _ hs ↦ by
              simp [Set.mem_Iic, hpt, hpt.trans (le_of_lt (Set.mem_Ioi.mp hs))]
          · exact eventually_nhdsWithin_of_eventually_nhds
              (eventually_of_mem (Iio_mem_nhds (lt_of_not_ge hpt)) fun _ hs ↦ by
                simp [Set.mem_Iic, hpt, not_le_of_gt (Set.mem_Iio.mp hs)])
      have ht' : A ×ˢ Set.Iic t = (Set.univ ×ˢ Set.Iic t) ∩ (A ×ˢ Set.Iic (k : ℝ≥0)) := by
        ext p; simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, Set.mem_Iic, true_and]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨b, a, b.trans htk.le⟩, fun ⟨b, a, _⟩ ↦ ⟨a, b⟩⟩
      change Tendsto _ _ (𝓝 (∫ p in A ×ˢ Set.Iic t, p.1 ∂N ω))
      rwa [integral_indicator (MeasurableSet.univ.prod measurableSet_Iic),
        Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Iic), ← ht'] at hten
    · rcases eq_or_ne t 0 with rfl | _
      · exact ⟨0, by rw [show Set.Iio (0 : ℝ≥0) = ∅ from
          Set.eq_empty_of_forall_notMem fun x hx ↦ not_le_of_gt hx x.coe_nonneg,
          nhdsWithin_empty]; exact tendsto_bot⟩
      · have hint : Integrable (fun p : Euc n × ℝ≥0 ↦ p.1)
            ((N ω).restrict (A ×ˢ Set.Iic (⌈(t : ℝ)⌉₊ : ℝ≥0))) :=
          ⟨continuous_fst.aestronglyMeasurable, h.2.2 _⟩
        exact ⟨_, tendsto_setIntegral_Iic_filter A (N ω) hint (F := 𝓝[Set.Iio t] t)
          (eventually_nhdsWithin_of_forall fun _ hs ↦
            (le_of_lt (Set.mem_Iio.mp hs)).trans (by exact_mod_cast Nat.le_ceil (t : ℝ)))
          (L := Set.Iio t) fun p ↦ by
            by_cases hpt : p.2 < t
            · exact eventually_nhdsWithin_of_eventually_nhds
                (eventually_of_mem (Ioi_mem_nhds hpt) fun _ hs ↦ by
                  simp [Set.mem_Iio, hpt, le_of_lt (Set.mem_Ioi.mp hs)])
            · exact eventually_nhdsWithin_of_forall fun _ hs ↦ by
                simp [Set.mem_Iio, hpt,
                  show ¬ p.2 ≤ _ from fun hle ↦ hpt (hle.trans_lt (Set.mem_Iio.mp hs))]⟩
  · rw [show (fun t ↦ finJumpSum N A t ω) = fun _ ↦ 0 from
      funext fun t ↦ finJumpSum_of_not_good t h]; exact IsCadlag.const

private lemma measurable_finJumpSum_comap {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) {A S : Set (Euc n)} (hA : MeasurableSet A) (hAS : A ⊆ S)
    (t : ℝ≥0) :
    Measurable[MeasurableSpace.comap
        (fun ω ↦ (N ω).restrict (S ×ˢ (Set.univ : Set ℝ≥0))) inferInstance]
      (finJumpSum N A t) := by
  let Φ : Measure (Euc n × ℝ≥0) → Euc n := fun μ ↦ @ite _ (goodSum A μ) (Classical.propDecidable _)
    (WithLp.toLp 2 (fun i : Fin n ↦ truncSetInt (A ×ˢ Set.Iic t) (fun p ↦ p.1.ofLp i) μ)) 0
  have hΦ : Measurable Φ := Measurable.ite (measurableSet_goodSum hA)
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
      measurable_truncSetInt (hA.prod measurableSet_Iic)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst)))
    measurable_zero
  have heq (ω : Ω) : finJumpSum N A t ω = Φ ((N ω).restrict (S ×ˢ (Set.univ : Set ℝ≥0))) := by
    have hgood := goodSum_restrict hAS hA (N ω)
    by_cases hg : goodSum A (N ω)
    · rw [finJumpSum_of_good t hg]; dsimp only [Φ]
      rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun hn ↦ absurd (hgood.mpr hg) hn]
      ext i; have hint := hg.integrableOn t
      have hcoord : (∫ p in A ×ˢ Set.Iic t, p.1 ∂(N ω)).ofLp i =
          ∫ p in A ×ˢ Set.Iic t, p.1.ofLp i ∂(N ω) := by
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
      have htr := truncSetInt_eq_setIntegral
        (by fun_prop : Measurable fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i)
        ((measure_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr
          (by exact_mod_cast Nat.le_ceil (t : ℝ))))).trans_lt (hg.2.1 ⌈(t : ℝ)⌉₊))
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint)
      dsimp only at htr ⊢
      rw [hcoord, ← htr,
        truncSetInt_restrict (hA.prod measurableSet_Iic) (Set.prod_mono hAS (Set.subset_univ _))]
    · rw [finJumpSum_of_not_good t hg]; dsimp only [Φ]
      exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun hp ↦ absurd (hgood.mp hp) hg).symm
  rw [show finJumpSum N A t = fun ω ↦ Φ ((N ω).restrict (S ×ˢ Set.univ)) from funext heq]
  exact hΦ.comp (measurable_iff_comap_le.mpr le_rfl)

/-- Measurability of `finJumpSum N A t` when `N` is measurable and `A` is measurable. -/
@[fun_prop]
theorem measurable_finJumpSum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Measure (Euc n × ℝ≥0)} (hN : Measurable N) {A : Set (Euc n)} (hA : MeasurableSet A)
    (t : ℝ≥0) : Measurable (finJumpSum N A t) := by
  refine (measurable_finJumpSum_comap N hA (Set.subset_univ A) t).mono ?_ le_rfl
  rw [Set.univ_prod_univ]; simpa only [Measure.restrict_univ] using hN.comap_le

private lemma ae_goodSum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {A : Set (Euc n)} (hA : MeasurableSet A)
    (hνA : ν A < ⊤) : ∀ᵐ ω ∂P, goodSum A (N ω) := by
  have h0 : ∀ᵐ ω ∂P, (N ω) (A ×ˢ {0}) = 0 := by
    have hlaw := hprm.hasLaw (hA.prod (measurableSet_singleton 0)) (by simp [Measure.prod_prod])
    refine (ae_map_iff hlaw.aemeasurable (measurableSet_singleton 0)).mp ?_
    rw [hlaw.map_eq]; simp [Measure.prod_prod]
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, (N ω) (A ×ˢ Set.Iic (k : ℝ≥0)) < ⊤ :=
    ae_all_iff.mpr fun k ↦ hprm.ae_lt_top (hA.prod measurableSet_Iic)
      (by simp [Measure.prod_prod, ENNReal.mul_lt_top hνA])
  have h2 : ∀ᵐ ω ∂P, ∀ k : ℕ, ∫⁻ p in A ×ˢ Set.Iic (k : ℝ≥0), ‖p.1‖ₑ ∂(N ω) < ⊤ := by
    rw [ae_all_iff]; intro k
    let E : ℕ → Set (Euc n × ℝ≥0) := fun R ↦ (A ∩ {z : Euc n | (R : ℝ) ≤ ‖z‖}) ×ˢ Set.Iic (k : ℝ≥0)
    have hEm (R : ℕ) : MeasurableSet (E R) :=
      (hA.inter (measurableSet_le measurable_const continuous_norm.measurable)).prod
        measurableSet_Iic
    have hE_anti : Antitone E := fun _ _ hij _ hx ↦
      ⟨⟨hx.1.1, (Nat.cast_le.mpr hij).trans (show (_ : ℝ) ≤ ‖_‖ from hx.1.2)⟩, hx.2⟩
    have hE_empty : (⋂ R : ℕ, E R) = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
      let ⟨R, hR⟩ := exists_nat_gt ‖p.1‖; hR.not_ge (Set.mem_iInter.mp hp R).1.2
    have hE_fin (R : ℕ) : (ν.prod nnvolume) (E R) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top ((measure_mono Set.inter_subset_left).trans_lt hνA) (by simp)
    filter_upwards [hprm.ae_lt_top (hA.prod measurableSet_Iic)
        (by simp [Measure.prod_prod, ENNReal.mul_lt_top hνA]),
      ae_all_iff.mpr fun R ↦ hprm.ae_exists_eq_natCast (hEm R) (hE_fin R)] with ω hωk hωR
    have htend : Tendsto (fun R ↦ (N ω) (E R)) atTop (𝓝 0) := by
      simpa [hE_empty, Function.comp_def] using tendsto_measure_iInter_atTop
        (fun R ↦ (hEm R).nullMeasurableSet) hE_anti
        ⟨0, ((measure_mono (Set.prod_mono Set.inter_subset_left Subset.rfl)).trans_lt hωk).ne⟩
    obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
    obtain ⟨m, hm⟩ := hωR R
    have hER0 : (N ω) (E R) = 0 := by
      have hm0 : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (hm ▸ hR R le_rfl : (m : ℝ≥0∞) < 1))
      simp [hm, hm0]
    let B' : Set (Euc n × ℝ≥0) := (A ∩ {z : Euc n | ‖z‖ < (R : ℝ)}) ×ˢ Set.Iic (k : ℝ≥0)
    have hB'm : MeasurableSet B' :=
      (hA.inter (measurableSet_lt continuous_norm.measurable measurable_const)).prod
        measurableSet_Iic
    have hlinB : ∫⁻ p in B', ‖p.1‖ₑ ∂(N ω) < ⊤ := by
      have hmono : ∫⁻ p in B', ‖p.1‖ₑ ∂(N ω) ≤ ∫⁻ _ in B', ENNReal.ofReal R ∂(N ω) := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem hB'm fun p hp ↦ ?_)
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Set.mem_ofPred_eq.mp hp.1.2).le
      refine hmono.trans_lt ?_; rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono (Set.prod_mono Set.inter_subset_left Subset.rfl)).trans_lt hωk)
    have hlinE : ∫⁻ p in E R, ‖p.1‖ₑ ∂(N ω) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hER0, lintegral_zero_measure]
    have hsub : A ×ˢ Set.Iic (k : ℝ≥0) ⊆ B' ∪ E R := fun p hp ↦ (lt_or_ge ‖p.1‖ R).elim
      (fun hlt ↦ Or.inl ⟨⟨hp.1, hlt⟩, hp.2⟩) (fun hge ↦ Or.inr ⟨⟨hp.1, hge⟩, hp.2⟩)
    exact (lintegral_mono_set hsub).trans_lt
      ((lintegral_union_le _ _ _).trans_lt (by simp [hlinB, hlinE]))
  filter_upwards [h0, h1, h2] with ω a b c; exact ⟨a, b, c⟩

/-- The σ-algebra generated by all small jumps of size at most `ε`. -/
@[instance_reducible]
noncomputable def smallJumpSigma {Ω : Type*} {n : ℕ} (N : Ω → Measure (Euc n × ℝ≥0)) (ε : ℝ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω ↦ (N ω).restrict ({z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ (Set.univ : Set ℝ≥0)))
    inferInstance

/-- Definitional expansion of `smallJumpSigma`. -/
lemma smallJumpSigma_def {Ω : Type*} {n : ℕ} (N : Ω → Measure (Euc n × ℝ≥0)) (ε : ℝ) :
    smallJumpSigma N ε =
      MeasurableSpace.comap
        (fun ω ↦ (N ω).restrict ({z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ (Set.univ : Set ℝ≥0)))
        inferInstance := rfl

/-- The small-jump $\sigma$-algebra `smallJumpSigma N ε` is a sub-$\sigma$-algebra of the ambient
$\sigma$-algebra whenever `N` is measurable. -/
theorem smallJumpSigma_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {N : Ω → Measure (Euc n × ℝ≥0)} (hN : Measurable N) (ε : ℝ) :
    smallJumpSigma N ε ≤ ‹MeasurableSpace Ω› := by
  have hS : MeasurableSet ({z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ (Set.univ : Set ℝ≥0)) :=
    ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)).prod .univ
  have hr : Measurable fun μ : Measure (Euc n × ℝ≥0) ↦
      μ.restrict ({z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ (Set.univ : Set ℝ≥0)) :=
    Measure.measurable_measure.mpr fun A hA ↦ by
      simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hS)
  exact (hr.comp hN).comap_le

private lemma smallJumpSigma_mono {Ω : Type*} {n : ℕ} (N : Ω → Measure (Euc n × ℝ≥0))
    {δ ε : ℝ} (hδε : δ ≤ ε) : smallJumpSigma N δ ≤ smallJumpSigma N ε := by
  let Sδ : Set (Euc n × ℝ≥0) := {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ δ} ×ˢ Set.univ
  let Sε : Set (Euc n × ℝ≥0) := {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ Set.univ
  have hSδ : MeasurableSet Sδ :=
    ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)).prod .univ
  have hr : Measurable fun μ : Measure (Euc n × ℝ≥0) ↦ μ.restrict Sδ :=
    Measure.measurable_measure.mpr fun A hA ↦ by
      simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hSδ)
  have hsub : Sδ ⊆ Sε :=
    Set.prod_mono (Set.ofPred_subset_ofPred.mpr fun _ hz ↦ ⟨hz.1, hz.2.trans hδε⟩) Subset.rfl
  have hcomp : (fun ω ↦ (N ω).restrict Sδ) =
      (fun μ : Measure (Euc n × ℝ≥0) ↦ μ.restrict Sδ) ∘ (fun ω ↦ (N ω).restrict Sε) := by
    ext ω A hA; simp only [Function.comp_apply, Measure.restrict_apply hA,
      Measure.restrict_apply (hA.inter hSδ), Set.inter_assoc, Set.inter_eq_left.mpr hsub]
  rw [smallJumpSigma_def, smallJumpSigma_def, hcomp]
  exact Measurable.comap_le (hr.comp (measurable_iff_comap_le.mpr le_rfl))

/-- Compensated truncated small-jump Lévy integral
$\int_0^t \int_{\delta < \|z\| \le \epsilon} z \, \tilde{N}(dz, ds)$. -/
noncomputable def truncSmallJumpLevy {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (δ ε : ℝ) (t : ℝ≥0) (ω : Ω) :
    Euc n :=
  finJumpSum N {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε} t ω -
    (t : ℝ) • ∫ z in {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε}, z ∂ν

/-- Definitional expansion of `truncSmallJumpLevy`. -/
lemma truncSmallJumpLevy_def {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (δ ε : ℝ) (t : ℝ≥0) (ω : Ω) :
    truncSmallJumpLevy N ν δ ε t ω =
      finJumpSum N {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε} t ω -
        (t : ℝ) • ∫ z in {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε}, z ∂ν := rfl

/-- Every sample path `t ↦ truncSmallJumpLevy N ν δ ε t ω` is càdlàg on `[0, ∞)`. -/
theorem isCadlag_truncSmallJumpLevy {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (δ ε : ℝ) (ω : Ω) :
    IsCadlag (fun t ↦ truncSmallJumpLevy N ν δ ε t ω) :=
  (isCadlag_finJumpSum N _ ω).sub
    (Continuous.isCadlag (NNReal.continuous_coe.smul continuous_const))

/-- `truncSmallJumpLevy N ν δ ε 0 ω = 0` for every `ω : Ω`. -/
@[simp]
theorem truncSmallJumpLevy_zero {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (δ ε : ℝ) (ω : Ω) :
    truncSmallJumpLevy N ν δ ε 0 ω = 0 := by
  simp [truncSmallJumpLevy_def]

/-- For `0 ≤ δ`, `truncSmallJumpLevy N ν δ ε t` is `smallJumpSigma N ε`-measurable. -/
theorem measurable_truncSmallJumpLevy {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) {δ ε : ℝ} (hδ : 0 ≤ δ) (t : ℝ≥0) :
    Measurable[smallJumpSigma N ε] (truncSmallJumpLevy N ν δ ε t) := by
  have hA : MeasurableSet {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hsub : {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ⊆ {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} :=
    Set.ofPred_subset_ofPred.mpr fun _ hz ↦ ⟨hδ.trans_lt hz.1, hz.2⟩
  exact (measurable_finJumpSum_comap N hA hsub t).sub measurable_const

end JumpSum

/-! ### Small-jump moments and continuous-time martingale bound -/

section SmallJumpMomentsAndMartingale

private lemma isPoissonRandomMeasure_poissonLaw {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] : IsPoissonRandomMeasure ℓ.poissonLaw id ℓ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw ℓ hf

private lemma integral_sq_truncSetInt_univ {L : Type*} [MeasurableSpace L] (μ : Measure L)
    [IsFiniteMeasure μ] {g : L → ℝ} (hg : Measurable g) {C : ℝ} (hgb : ∀ x, |g x| ≤ C) :
    Integrable (fun ξ ↦ (truncSetInt Set.univ g ξ - ∫ x, g x ∂μ) ^ 2) μ.poissonLaw ∧
      (∫ ξ, (truncSetInt Set.univ g ξ - ∫ x, g x ∂μ) ∂μ.poissonLaw = 0) ∧
      (∫ ξ, (truncSetInt Set.univ g ξ - ∫ x, g x ∂μ) ^ 2 ∂μ.poissonLaw = ∫ x, g x ^ 2 ∂μ) := by
  let H : Measure L → ℝ := fun ξ ↦ truncSetInt Set.univ g ξ - ∫ x, g x ∂μ
  have hHm : Measurable H := (measurable_truncSetInt MeasurableSet.univ hg).sub measurable_const
  by_cases hμ : μ = 0
  · subst μ; simp only [Measure.poissonLaw_zero]
    have hH0 : H 0 = 0 := by simp [H, truncSetInt, integral_zero_measure]
    refine ⟨⟨hHm.pow_const 2 |>.aestronglyMeasurable, by
        rw [HasFiniteIntegral, lintegral_dirac' 0 (hHm.pow_const 2).eNorm]; exact eNorm_lt_top⟩,
      by rw [integral_dirac' _ 0 hHm.stronglyMeasurable, hH0],
      by rw [integral_dirac' _ 0 (hHm.pow_const 2).stronglyMeasurable, hH0]; simp⟩
  · let : NeZero μ := ⟨hμ⟩; let r : ℝ≥0 := (μ Set.univ).toNNReal
    let Q : Measure L := (μ Set.univ)⁻¹ • μ; let PQ := Measure.infinitePi fun _ : ℕ ↦ Q
    let Φ : ℕ × (ℕ → L) → Measure L := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
    have hΦm : Measurable Φ := measurable_from_prod_countable_right fun n ↦ by
      dsimp only [Φ]
      exact Finset.measurable_sum _ fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)
    have hlaw : μ.poissonLaw = ((poissonMeasure r).prod PQ).map Φ := by
      rw [Measure.poissonLaw_eq_finitePoissonLawOf, Measure.finitePoissonLawOf_def]
      exact finitePoissonLaw_eq_map_prod_infinitePi _ _
    have hsm : (((r : ℝ≥0∞)) • Q) = μ := by
      simp [r, Q, ENNReal.coe_toNNReal (measure_ne_top μ Set.univ), smul_smul,
        ENNReal.mul_inv_cancel (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)]
    let m : ℝ := ∫ y, g y ∂Q
    have hm_μ : ∫ x, g x ∂μ = (r : ℝ) * m := by
      conv_lhs => rw [← hsm]; rw [integral_smul_measure]; simp [r, m, ENNReal.toReal]
    have hsq_μ : ∫ x, g x ^ 2 ∂μ = (r : ℝ) * ∫ y, g y ^ 2 ∂Q := by
      conv_lhs => rw [← hsm]; rw [integral_smul_measure]; simp [r, ENNReal.toReal]
    have hH_eval (n : ℕ) (x : ℕ → L) : H (Φ (n, x)) = ∑ i ∈ Finset.range n, g (x i) - r * m := by
      simp [H, Φ, truncSetInt_univ_sum_dirac hg n x, hm_μ]
    have h1_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
      simpa using integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)
    have h2_int : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
      simpa [Real.rpow_two] using integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)
    have hHP_sq : Integrable (fun p ↦ H (Φ p) ^ 2) ((poissonMeasure r).prod PQ) := by
      refine (((h2_int.const_mul (2 * C ^ 2)).add (integrable_const
          (2 * ((r : ℝ) * m) ^ 2))).comp_fst PQ).mono'
        ((hHm.pow_const 2).comp hΦm).aestronglyMeasurable (ae_of_all _ fun ⟨n, x⟩ ↦ ?_)
      rw [hH_eval, Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
      have hs : |∑ i ∈ Finset.range n, g (x i)| ≤ (n : ℝ) * C :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hgb (x i)).trans (by
          simp))
      have hsq : (∑ i ∈ Finset.range n, g (x i)) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ 2 := by
        simpa [sq_abs, mul_pow, mul_comm] using pow_le_pow_left₀ (abs_nonneg _) hs 2
      nlinarith [sq_nonneg (∑ i ∈ Finset.range n, g (x i) + (r : ℝ) * m)]
    have hHsq_int : Integrable (fun ξ ↦ H ξ ^ 2) μ.poissonLaw :=
      hlaw ▸ (integrable_map_measure ((hHm.pow_const 2).aestronglyMeasurable)
        hΦm.aemeasurable).mpr hHP_sq
    have hH_int : Integrable H μ.poissonLaw :=
      ((memLp_two_iff_integrable_sq hHm.aestronglyMeasurable).mpr hHsq_int).integrable one_le_two
    have hHP_int : Integrable (fun p ↦ H (Φ p)) ((poissonMeasure r).prod PQ) :=
      (integrable_map_measure hHm.aestronglyMeasurable hΦm.aemeasurable).mp (hlaw ▸ hH_int)
    have hgm : MemLp g 2 Q := MemLp.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hgb y)
    have hXm (i : ℕ) : MemLp (fun x : ℕ → L ↦ g (x i)) 2 PQ := MemLp.of_bound
      (hg.comp (measurable_pi_apply i)).aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hgb (x i))
    have hS_mean (n : ℕ) : ∫ x : ℕ → L, (∑ i ∈ Finset.range n, g (x i)) ∂PQ = (n : ℝ) * m := by
      rw [integral_finsetSum _ fun i _ ↦ (hXm i).integrable one_le_two]
      simp [show ∀ i : ℕ, ∫ x : ℕ → L, g (x i) ∂PQ = m from fun i ↦ by
        rw [show m = ∫ y, g y ∂Q from rfl,
          ← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]]
    have hmean : ∫ ξ, H ξ ∂μ.poissonLaw = 0 := by
      rw [hlaw, integral_map hΦm.aemeasurable hHm.aestronglyMeasurable, integral_prod _ hHP_int]
      simp_rw [hH_eval, show ∀ n : ℕ, ∫ x : ℕ → L, (∑ i ∈ Finset.range n, g (x i) - r * m) ∂PQ =
          ((n : ℝ) - r) * m from fun n ↦ by
        rw [integral_sub (integrable_finsetSum _ fun i _ ↦ (hXm i).integrable one_le_two)
          (integrable_const _), hS_mean, integral_const, probReal_univ, one_smul]; ring]
      rw [integral_mul_const, integral_sub h1_int (integrable_const (r : ℝ)),
        integral_natCast_poissonMeasure, integral_const, probReal_univ, one_smul]; simp
    have hinner (n : ℕ) : ∫ x : ℕ → L, H (Φ (n, x)) ^ 2 ∂PQ =
        (n : ℝ) * Var[g; Q] + ((n : ℝ) - (r : ℝ)) ^ 2 * m ^ 2 := by
      let S : (ℕ → L) → ℝ := ∑ i ∈ Finset.range n, fun x : ℕ → L ↦ g (x i)
      have hSm : MemLp S 2 PQ := memLp_finsetSum' _ fun i _ ↦ hXm i
      have hSe (x : ℕ → L) : S x = ∑ i ∈ Finset.range n, g (x i) := Finset.sum_apply x _ _
      have hS_var : Var[S; PQ] = (n : ℝ) * Var[g; Q] := by
        rw [IndepFun.variance_sum (fun i _ ↦ hXm i)
          (fun i _ j _ hij ↦ (iIndepFun_infinitePi (fun _ : ℕ ↦ hg)).indepFun hij)]
        simp [show ∀ i : ℕ, Var[fun x : ℕ → L ↦ g (x i); PQ] = Var[g; Q] from fun i ↦ by
          rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
            variance_map hg.aemeasurable (measurable_pi_apply i).aemeasurable]; rfl]
      have hv := variance_eq_sub (hSm.sub (memLp_const ((r : ℝ) * m)))
      rw [show (S - fun _ ↦ (r : ℝ) * m) = fun x ↦ S x - (r : ℝ) * m from rfl,
        variance_sub_const hSm.aestronglyMeasurable, integral_sub (hSm.integrable one_le_two)
          (integrable_const _), integral_const, probReal_univ, one_smul,
        show ∫ x, S x ∂PQ = (n : ℝ) * m by simp_rw [hSe]; exact hS_mean n, hS_var] at hv
      simp_rw [hH_eval, ← hSe]; linear_combination -hv
    have hvar : ∫ n : ℕ, ((n : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r = (r : ℝ) := by
      have hv := variance_eq_integral (X := fun n : ℕ ↦ (n : ℝ)) (μ := poissonMeasure r)
        (by fun_prop)
      rw [variance_natCast_poissonMeasure, integral_natCast_poissonMeasure] at hv; exact hv.symm
    refine ⟨hHsq_int, hmean, ?_⟩
    rw [hlaw, integral_map hΦm.aemeasurable (hHm.pow_const 2).aestronglyMeasurable,
      integral_prod _ hHP_sq]
    simp_rw [hinner]
    rw [integral_add (h1_int.mul_const _) ((((h2_int.sub (h1_int.const_mul (2 * (r : ℝ)))).add
        (integrable_const ((r : ℝ) ^ 2))).congr (ae_of_all _ fun n ↦ by
          dsimp only [Pi.add_apply, Pi.sub_apply]; ring)).mul_const _),
      integral_mul_const, integral_mul_const, integral_natCast_poissonMeasure, hvar,
      variance_eq_sub hgm, hsq_μ]
    simp only [Pi.pow_apply, m]; ring

/-- The compensated annulus jump process `truncSmallJumpLevy N ν δ ε t` (`0 < δ ≤ ε`) is
integrable and square-integrable with mean zero and second moment
$t \int_{\delta < \|z\| \le \epsilon} \|z\|^2 \, d\nu(z)$. -/
theorem truncSmallJumpLevy_moments {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (t : ℝ≥0) :
    Integrable (truncSmallJumpLevy N ν δ ε t) P ∧
      Integrable (fun ω ↦ ‖truncSmallJumpLevy N ν δ ε t ω‖ ^ 2) P ∧
      ∫ ω, truncSmallJumpLevy N ν δ ε t ω ∂P = 0 ∧
      ∫ ω, ‖truncSmallJumpLevy N ν δ ε t ω‖ ^ 2 ∂P =
        (t : ℝ) * ∫ z in {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν := by
  let := hprm.isProbabilityMeasure; have := hν.sigmaFinite
  let S : Set (Euc n) := {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε}
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hνS : ν S < ⊤ :=
    (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
      (hν.measure_norm_gt_lt_top hδ)
  let U : Set (Euc n × ℝ≥0) := S ×ˢ Set.Iic t
  have hUm : MeasurableSet U := hSm.prod measurableSet_Iic
  let μ : Measure (Euc n × ℝ≥0) := (ν.prod nnvolume).restrict U
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hνS (by simp)).ne)
  have hμ_eq : μ = (ν.restrict S).prod (nnvolume.restrict (Set.Iic t)) :=
    (Measure.prod_restrict S (Set.Iic t)).symm
  have hlaw : P.map (fun ω ↦ (N ω).restrict U) = μ.poissonLaw := by
    simpa only [Measure.map_id] using ((hprm.restrict hUm).identDistrib
      (isPoissonRandomMeasure_poissonLaw μ)).map_eq
  have hres_m : Measurable fun ω ↦ (N ω).restrict U :=
    (Measure.measurable_measure.mpr fun A hA ↦ by
      simp only [Measure.restrictₗ_apply, Measure.restrict_apply hA]
      exact Measure.measurable_coe (hA.inter hUm)).comp hprm.measurable
  have : IsFiniteMeasure (nnvolume.restrict (Set.Iic t)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hcoord (i : Fin n) :
      (fun ω ↦ (truncSmallJumpLevy N ν δ ε t ω).ofLp i) =ᵐ[P] fun ω ↦
        truncSetInt Set.univ (fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i) ((N ω).restrict U) -
          ∫ p, p.1.ofLp i ∂μ := by
    have hint_id := hν.integrable_id_Ioc hδ hδε
    have hmean_i : ∫ p : Euc n × ℝ≥0, p.1.ofLp i ∂μ = (t : ℝ) * (∫ z in S, z ∂ν).ofLp i := by
      have hi_ν : Integrable (fun z : Euc n ↦ z.ofLp i) (ν.restrict S) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_id
      have hcoord_ν : (∫ z in S, z ∂ν).ofLp i = ∫ z in S, z.ofLp i ∂ν := by
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_id).symm
      rw [hμ_eq, integral_prod _ (hi_ν.comp_fst _), hcoord_ν]
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, nnvolume_Iic,
        ENNReal.coe_toReal, smul_eq_mul]
      rw [integral_const_mul]
    filter_upwards [ae_goodSum hprm hSm hνS] with ω hω
    have htr := truncSetInt_eq_setIntegral
      (by fun_prop : Measurable fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i)
      ((measure_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr
        (by exact_mod_cast Nat.le_ceil (t : ℝ))))).trans_lt (hω.2.1 ⌈(t : ℝ)⌉₊))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hω.integrableOn t))
    have htr_u := truncSetInt_eq_setIntegral
      (by fun_prop : Measurable fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i)
      (by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr
          (by exact_mod_cast Nat.le_ceil (t : ℝ))))).trans_lt (hω.2.1 ⌈(t : ℝ)⌉₊))
      (by
        rw [IntegrableOn, Measure.restrict_univ]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hω.integrableOn t))
    rw [setIntegral_univ] at htr_u
    dsimp only at htr htr_u ⊢
    rw [truncSmallJumpLevy_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      finJumpSum_of_good t hω,
      show (∫ p in U, p.1 ∂N ω).ofLp i = ∫ p in U, p.1.ofLp i ∂N ω by
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hω.integrableOn t)).symm,
      htr_u, hmean_i]
  let g (i : Fin n) : Euc n × ℝ≥0 → ℝ := fun p ↦ if p ∈ U then p.1.ofLp i else 0
  have hg_m (i : Fin n) : Measurable (g i) :=
    Measurable.ite hUm (by fun_prop) measurable_zero
  have hg_bd (i : Fin n) (p : Euc n × ℝ≥0) : |g i p| ≤ max ε 0 := by
    by_cases hp : p ∈ U
    · simp only [g, hp, ↓reduceIte]
      have hsq : (p.1.ofLp i) ^ 2 ≤ ‖p.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (p.1.ofLp j)) (Finset.mem_univ i)
      have hp1 : ‖p.1‖ ≤ max ε 0 := ((Set.mem_ofPred_eq.mp hp.1).2).trans (le_max_left _ _)
      exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hp1 2))
        (le_max_right _ _))
    · simp [g, hp]
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.mpr hνS.ne
  have hi_sq (i : Fin n) : Integrable (fun z : Euc n ↦ z.ofLp i ^ 2) (ν.restrict S) := by
    refine Integrable.of_bound (by fun_prop) (max ε 0 ^ 2) ?_
    filter_upwards [ae_restrict_mem hSm] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : (z.ofLp i) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z.ofLp j)) (Finset.mem_univ i)
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((Set.mem_ofPred_eq.mp hz).2.trans (le_max_left _ _)) 2)
  have hmom (i : Fin n) := integral_sq_truncSetInt_univ μ (hg_m i) (hg_bd i)
  have h_eq_g (i : Fin n) (ν₀ : Measure (Euc n × ℝ≥0)) :
      truncSetInt Set.univ (g i) (ν₀.restrict U) =
        truncSetInt Set.univ (fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i) (ν₀.restrict U) := by
    have hae := ae_restrict_mem (μ := ν₀) hUm
    have hae1 : (∫⁻ x in Set.univ, ENNReal.ofReal (max (g i x) 0) ∂(ν₀.restrict U)) =
        ∫⁻ x in Set.univ, ENNReal.ofReal (max (x.1.ofLp i) 0) ∂(ν₀.restrict U) := by
      simp_rw [setLIntegral_univ]; exact lintegral_congr_ae (hae.mono fun p hp ↦ by simp [g, hp])
    have hae2 : (∫⁻ x in Set.univ, ENNReal.ofReal (max (-g i x) 0) ∂(ν₀.restrict U)) =
        ∫⁻ x in Set.univ, ENNReal.ofReal (max (-x.1.ofLp i) 0) ∂(ν₀.restrict U) := by
      simp_rw [setLIntegral_univ]; exact lintegral_congr_ae (hae.mono fun p hp ↦ by simp [g, hp])
    dsimp only [truncSetInt]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]; rw [hae1, hae2]
  have hg_int (i : Fin n) : ∫ p, g i p ∂μ = ∫ p, p.1.ofLp i ∂μ :=
    integral_congr_ae ((ae_restrict_mem hUm).mono fun p hp ↦ by simp [g, hp])
  have hsq_ν (i : Fin n) : ∫ p, g i p ^ 2 ∂μ = (t : ℝ) * ∫ z in S, z.ofLp i ^ 2 ∂ν := by
    rw [integral_congr_ae (g := fun p ↦ p.1.ofLp i ^ 2)
        ((ae_restrict_mem hUm).mono fun p hp ↦ by simp [g, hp])]
    change ∫ p, p.1.ofLp i ^ 2 ∂μ = (t : ℝ) * ∫ z in S, z.ofLp i ^ 2 ∂ν
    rw [hμ_eq, integral_prod _ ((hi_sq i).comp_fst _)]
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, nnvolume_Iic,
      ENNReal.coe_toReal, smul_eq_mul]
    rw [integral_const_mul]
  have hX_m : Measurable (truncSmallJumpLevy N ν δ ε t) :=
    (measurable_truncSmallJumpLevy N ν hδ.le t).mono (smallJumpSigma_le hprm.measurable ε) le_rfl
  have hi_sq_int (i : Fin n) :
      Integrable (fun ω ↦ (truncSmallJumpLevy N ν δ ε t ω).ofLp i ^ 2) P ∧
      ∫ ω, (truncSmallJumpLevy N ν δ ε t ω).ofLp i ∂P = 0 ∧
      ∫ ω, (truncSmallJumpLevy N ν δ ε t ω).ofLp i ^ 2 ∂P =
        (t : ℝ) * ∫ z in S, z.ofLp i ^ 2 ∂ν := by
    let F : Measure (Euc n × ℝ≥0) → ℝ := fun ξ ↦ truncSetInt Set.univ (g i) ξ - ∫ p, g i p ∂μ
    have hFm : Measurable F := (measurable_truncSetInt MeasurableSet.univ (hg_m i)).sub
      measurable_const
    have hae_F : (fun ω ↦ (truncSmallJumpLevy N ν δ ε t ω).ofLp i) =ᵐ[P]
        fun ω ↦ F ((N ω).restrict U) :=
      (hcoord i).mono fun ω hω ↦ by
        dsimp only [F] at hω ⊢; rw [h_eq_g i (N ω), hg_int i]; exact hω
    have h_int_sq : Integrable (fun ω ↦ F ((N ω).restrict U) ^ 2) P :=
      (integrable_map_measure (hFm.pow_const 2).aestronglyMeasurable
        hres_m.aemeasurable).mp (hlaw.symm ▸ (hmom i).1)
    have h_int : Integrable (fun ω ↦ F ((N ω).restrict U)) P :=
      ((memLp_two_iff_integrable_sq (hFm.comp hres_m).aestronglyMeasurable).mpr
        h_int_sq).integrable one_le_two
    refine ⟨h_int_sq.congr (g := fun ω ↦ (truncSmallJumpLevy N ν δ ε t ω).ofLp i ^ 2)
        (hae_F.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]), ?_, ?_⟩
    · rw [integral_congr_ae hae_F, ← integral_map hres_m.aemeasurable hFm.aestronglyMeasurable,
        hlaw]; exact (hmom i).2.1
    · rw [integral_congr_ae (g := fun ω ↦ F ((N ω).restrict U) ^ 2)
          (hae_F.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]),
        ← integral_map hres_m.aemeasurable (hFm.pow_const 2).aestronglyMeasurable, hlaw,
        (hmom i).2.2, hsq_ν i]
  have hX_sq_int : Integrable (fun ω ↦ ‖truncSmallJumpLevy N ν δ ε t ω‖ ^ 2) P := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hi_sq_int i).1
  have hX_norm_memLp : MemLp (fun ω ↦ ‖truncSmallJumpLevy N ν δ ε t ω‖) 2 P :=
    (memLp_two_iff_integrable_sq hX_m.norm.aestronglyMeasurable).mpr
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hX_sq_int)
  have hX_int : Integrable (truncSmallJumpLevy N ν δ ε t) P :=
    ((memLp_norm_iff hX_m.aestronglyMeasurable).mp hX_norm_memLp).integrable one_le_two
  refine ⟨hX_int, hX_sq_int, ?_, ?_⟩
  · ext i
    rw [show (∫ ω, truncSmallJumpLevy N ν δ ε t ω ∂P).ofLp i =
        ∫ ω, (truncSmallJumpLevy N ν δ ε t ω).ofLp i ∂P from by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX_int).symm]
    simp [(hi_sq_int i).2.1]
  · simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hi_sq_int i).1]
    simp_rw [(hi_sq_int _).2.2, ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦
      hi_sq i]; rfl

private noncomputable def timeFilt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (hN : Measurable N) : Filtration ℝ≥0 ‹MeasurableSpace Ω› where
  seq t := MeasurableSpace.comap
    (fun ω ↦ (N ω).restrict ((Set.univ : Set (Euc n)) ×ˢ Set.Iic t)) inferInstance
  mono' s t hst := by
    have hS : MeasurableSet ((Set.univ : Set (Euc n)) ×ˢ Set.Iic s) :=
      .prod .univ measurableSet_Iic
    have hr : Measurable fun μ : Measure (Euc n × ℝ≥0) ↦ μ.restrict (Set.univ ×ˢ Set.Iic s) :=
      Measure.measurable_measure.mpr fun A hA ↦ by
        simp only [Measure.restrict_apply hA]
        exact Measure.measurable_coe (hA.inter hS)
    have hcomp : (fun ω ↦ (N ω).restrict (Set.univ ×ˢ Set.Iic s)) =
        (fun μ : Measure (Euc n × ℝ≥0) ↦ μ.restrict (Set.univ ×ˢ Set.Iic s)) ∘
          (fun ω ↦ (N ω).restrict (Set.univ ×ˢ Set.Iic t)) := by
      ext ω A hA; simp only [Function.comp_apply, Measure.restrict_apply hA,
        Measure.restrict_apply (hA.inter hS), Set.inter_assoc,
        Set.inter_eq_left.mpr (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr hst))]
    change MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.univ ×ˢ Set.Iic s)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.univ ×ˢ Set.Iic t)) inferInstance
    rw [hcomp]; exact Measurable.comap_le (hr.comp (measurable_iff_comap_le.mpr le_rfl))
  le' t := by
    have hS : MeasurableSet ((Set.univ : Set (Euc n)) ×ˢ Set.Iic t) :=
      .prod .univ measurableSet_Iic
    exact ((Measure.measurable_measure.mpr fun A hA ↦ by
      simp only [Measure.restrictₗ_apply, Measure.restrict_apply hA]
      exact Measure.measurable_coe (hA.inter hS)).comp hN).comap_le

private noncomputable def adaptedTruncLevy {Ω : Type*} {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (δ ε : ℝ) (t : ℝ≥0) (ω : Ω) :
    Euc n :=
  WithLp.toLp 2 (fun i : Fin n ↦
    truncSetInt ({z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ Set.Iic t) (fun p ↦ p.1.ofLp i) (N ω)) -
    (t : ℝ) • ∫ z in {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε}, z ∂ν

private lemma stronglyMeasurable_adaptedTruncLevy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → Measure (Euc n × ℝ≥0)) (hN : Measurable N) (ν : Measure (Euc n))
    (δ ε : ℝ) (t : ℝ≥0) :
    StronglyMeasurable[timeFilt N hN t] (adaptedTruncLevy N ν δ ε t) := by
  have hS : MeasurableSet ({z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ Set.Iic t) :=
    ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)).prod measurableSet_Iic
  have heq : adaptedTruncLevy N ν δ ε t = fun ω ↦ (WithLp.toLp 2 fun i : Fin n ↦
      truncSetInt ({z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ Set.Iic t) (fun p ↦ p.1.ofLp i)
        ((N ω).restrict (Set.univ ×ˢ Set.Iic t))) -
      (t : ℝ) • ∫ z in {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε}, z ∂ν := by
    ext ω; dsimp only [adaptedTruncLevy]
    have hfun : (fun i : Fin n ↦
        truncSetInt ({z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ Set.Iic t) (fun p ↦ p.1.ofLp i) (N ω)) =
        (fun i : Fin n ↦
        truncSetInt ({z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ Set.Iic t) (fun p ↦ p.1.ofLp i)
          ((N ω).restrict (Set.univ ×ˢ Set.Iic t))) :=
      funext fun i ↦
        (truncSetInt_restrict hS (Set.prod_mono (Set.subset_univ _) Subset.rfl) _ (N ω)).symm
    rw [hfun]
  rw [heq]
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_truncSetInt hS
      (by fun_prop : Measurable fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i))).comp
    (measurable_iff_comap_le.mpr le_rfl)).sub measurable_const |>.stronglyMeasurable

private lemma adaptedTruncLevy_ae_eq_truncSmallJumpLevy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {δ ε : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, adaptedTruncLevy N ν δ ε t ω = truncSmallJumpLevy N ν δ ε t ω := by
  have hSm : MeasurableSet {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hνS : ν {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε} < ⊤ :=
    (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
      (hν.measure_norm_gt_lt_top hδ)
  filter_upwards [ae_goodSum hprm hSm hνS] with ω hω t
  rw [truncSmallJumpLevy_def, finJumpSum_of_good t hω]; dsimp only [adaptedTruncLevy]
  congr 1; ext i
  have htr := truncSetInt_eq_setIntegral
    (by fun_prop : Measurable fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i)
    ((measure_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr
      (by exact_mod_cast Nat.le_ceil (t : ℝ))))).trans_lt (hω.2.1 ⌈(t : ℝ)⌉₊))
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hω.integrableOn t))
  dsimp only at htr ⊢
  rw [htr]; simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hω.integrableOn t))

private lemma martingale_adaptedTruncLevy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    Martingale (adaptedTruncLevy N ν δ ε) (timeFilt N hprm.measurable) P := by
  let := hprm.isProbabilityMeasure
  let S : Set (Euc n) := {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε}
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hνS : ν S < ⊤ :=
    (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
      (hν.measure_norm_gt_lt_top hδ)
  refine ⟨fun t ↦ stronglyMeasurable_adaptedTruncLevy N hprm.measurable ν δ ε t, fun s t hst ↦ ?_⟩
  have hm_s := stronglyMeasurable_adaptedTruncLevy N hprm.measurable ν δ ε s
  have hint_s : Integrable (adaptedTruncLevy N ν δ ε s) P :=
    (truncSmallJumpLevy_moments hν hprm hδ hδε s).1.congr
      ((adaptedTruncLevy_ae_eq_truncSmallJumpLevy (ε := ε) hν hprm hδ).mono fun _ h ↦ (h s).symm)
  have hint_t : Integrable (adaptedTruncLevy N ν δ ε t) P :=
    (truncSmallJumpLevy_moments hν hprm hδ hδε t).1.congr
      ((adaptedTruncLevy_ae_eq_truncSmallJumpLevy (ε := ε) hν hprm hδ).mono fun _ h ↦ (h t).symm)
  let A_oc : Set (Euc n × ℝ≥0) := Set.univ ×ˢ Set.Ioc s t
  have hAoc : MeasurableSet A_oc := .prod .univ measurableSet_Ioc
  have hm_oc_le : MeasurableSpace.comap (fun ω ↦ (N ω).restrict A_oc) inferInstance ≤
      ‹MeasurableSpace Ω› :=
    Measurable.comap_le
      ((Measure.measurable_measure.mpr fun A hA ↦ by
        simp only [Measure.restrictₗ_apply, Measure.restrict_apply hA]
        exact Measure.measurable_coe (hA.inter hAoc)).comp hprm.measurable)
  let D : Ω → Euc n := fun ω ↦ (WithLp.toLp 2 fun i : Fin n ↦
    truncSetInt (S ×ˢ Set.Ioc s t) (fun p ↦ p.1.ofLp i) ((N ω).restrict A_oc)) -
    ((t : ℝ) - s) • ∫ z in S, z ∂ν
  have hDm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (N ω).restrict A_oc) inferInstance]
      D :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
      measurable_truncSetInt (hSm.prod measurableSet_Ioc)
        (by fun_prop : Measurable fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i))).comp
      (measurable_iff_comap_le.mpr le_rfl)).sub measurable_const |>.stronglyMeasurable
  have hind : Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict A_oc) inferInstance)
      (timeFilt N hprm.measurable s) P := (IndepFun_iff_Indep _ _ _).mp
    (hprm.indepFun_restrict hAoc (.prod .univ measurableSet_Iic) (Set.disjoint_prod.mpr
      (.inr (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.not_ge h2))))
  have hD_ae : D =ᵐ[P] adaptedTruncLevy N ν δ ε t - adaptedTruncLevy N ν δ ε s := by
    filter_upwards [ae_goodSum hprm hSm hνS,
      adaptedTruncLevy_ae_eq_truncSmallJumpLevy (ε := ε) hν hprm hδ] with ω hω hae
    have hsplit : S ×ˢ Set.Iic t = (S ×ˢ Set.Iic s) ∪ (S ×ˢ Set.Ioc s t) := by
      ext p; simp only [Set.mem_prod, Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt p.2 s).imp (fun hle ↦ ⟨h1, hle⟩) (fun hgt ↦ ⟨h1, hgt, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hst⟩) fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hoc_lt : (N ω) (S ×ˢ Set.Ioc s t) < ⊤ :=
      (measure_mono (Set.prod_mono Subset.rfl Set.Ioc_subset_Iic_self)).trans_lt
        ((measure_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr
          (by exact_mod_cast Nat.le_ceil (t : ℝ))))).trans_lt (hω.2.1 ⌈(t : ℝ)⌉₊))
    have hi_oc : IntegrableOn (fun p : Euc n × ℝ≥0 ↦ p.1) (S ×ˢ Set.Ioc s t) (N ω) :=
      (hω.integrableOn t).mono_set (Set.prod_mono Subset.rfl Set.Ioc_subset_Iic_self)
    rw [Pi.sub_apply, hae t, hae s, truncSmallJumpLevy_def, truncSmallJumpLevy_def,
      finJumpSum_of_good t hω, finJumpSum_of_good s hω, hsplit,
      setIntegral_union (Set.disjoint_prod.mpr (.inr (Set.Iic_disjoint_Ioc le_rfl)))
        (hSm.prod measurableSet_Ioc) (hω.integrableOn s) hi_oc]
    dsimp only [D, A_oc]; ext i
    simp only [PiLp.sub_apply]
    rw [truncSetInt_restrict (hSm.prod measurableSet_Ioc) (Set.prod_mono (Set.subset_univ _)
      Subset.rfl) _ (N ω), truncSetInt_eq_setIntegral
      (by fun_prop : Measurable fun p : Euc n × ℝ≥0 ↦ p.1.ofLp i) hoc_lt
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hi_oc)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (∫ p in S ×ˢ Set.Ioc s t, p.1 ∂N ω).ofLp i =
        ∫ p in S ×ˢ Set.Ioc s t, p.1.ofLp i ∂N ω from by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi_oc).symm]; ring
  have hD_int0 : ∫ ω, D ω ∂P = 0 := by
    rw [integral_congr_ae hD_ae,
      show ∫ ω, (adaptedTruncLevy N ν δ ε t - adaptedTruncLevy N ν δ ε s) ω ∂P =
        ∫ ω, adaptedTruncLevy N ν δ ε t ω - adaptedTruncLevy N ν δ ε s ω ∂P from rfl,
      integral_sub hint_t hint_s,
      integral_congr_ae ((adaptedTruncLevy_ae_eq_truncSmallJumpLevy (ε := ε) hν hprm hδ).mono
        fun _ h ↦ h t),
      integral_congr_ae ((adaptedTruncLevy_ae_eq_truncSmallJumpLevy (ε := ε) hν hprm hδ).mono
        fun _ h ↦ h s),
      (truncSmallJumpLevy_moments hν hprm hδ hδε t).2.2.1,
      (truncSmallJumpLevy_moments hν hprm hδ hδε s).2.2.1, sub_self]
  have hce : P[adaptedTruncLevy N ν δ ε t - adaptedTruncLevy N ν δ ε s |
      timeFilt N hprm.measurable s] =ᵐ[P] 0 := by
    refine (condExp_congr_ae hD_ae.symm).trans ?_
    refine (condExp_indep_eq hm_oc_le ((timeFilt N hprm.measurable).le s) hDm hind).trans ?_
    simp [hD_int0]; rfl
  have hsub := condExp_sub hint_t hint_s (timeFilt N hprm.measurable s)
  have hcs := condExp_of_stronglyMeasurable ((timeFilt N hprm.measurable).le s) hm_s hint_s
  filter_upwards [hsub, hce] with ω h1 h2
  rw [h1] at h2; exact sub_eq_zero.mp (h2.trans (Pi.zero_apply ω)) |>.trans (congrFun hcs ω)

/-- Doob's $L^2$ maximal tail inequality on $[0, T]$ for the compensated annulus jump process
`truncSmallJumpLevy N ν δ ε`: for any $T, \eta \ge 0$,
$\eta \, \mathbb{P}(\exists t \le T,\ \|L^{\delta,\epsilon}_t\| > \eta) \le
\sqrt{T \int_{\delta < \|z\| \le \epsilon} \|z\|^2 \, d\nu(z)}$. -/
theorem measure_exists_truncSmallJumpLevy_gt_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (T η : ℝ≥0) :
    (η : ℝ≥0∞) * P {ω | ∃ t ≤ T, (η : ℝ) < ‖truncSmallJumpLevy N ν δ ε t ω‖} ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) *
        ∫ z in {z : Euc n | δ < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν)) := by
  let := hprm.isProbabilityMeasure
  have hae := adaptedTruncLevy_ae_eq_truncSmallJumpLevy (ε := ε) hν hprm hδ
  have hcont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ adaptedTruncLevy N ν δ ε u ω)
      (Set.Ioi t) t := hae.mono fun ω hω t _ ↦
    ((isCadlag_truncSmallJumpLevy N ν δ ε ω).isRightContinuous t).congr
      (fun u _ ↦ hω u) (hω t)
  have hmax := (martingale_adaptedTruncLevy hν hprm hδ hδε).mul_measure_exists_le_norm_lt_le hcont η
  have hset : {ω | ∃ t ≤ T, (η : ℝ) < ‖adaptedTruncLevy N ν δ ε t ω‖} =ᵐ[P]
      {ω | ∃ t ≤ T, (η : ℝ) < ‖truncSmallJumpLevy N ν δ ε t ω‖} :=
    hae.mono fun ω hω ↦ ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, hω t ▸ h⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hω t).symm ▸ h⟩⟩
  rw [measure_congr hset,
    integral_congr_ae (hae.mono fun ω hω ↦ by
      change ‖adaptedTruncLevy N ν δ ε T ω‖ = ‖truncSmallJumpLevy N ν δ ε T ω‖
      rw [hω T])] at hmax
  refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm := truncSmallJumpLevy_moments hν hprm hδ hδε T
  have hv := variance_eq_sub ((memLp_two_iff_integrable_sq hm.1.norm.aestronglyMeasurable).mpr
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hm.2.1))
  simp only [Pi.pow_apply] at hv
  have h0 := variance_nonneg (fun ω ↦ ‖truncSmallJumpLevy N ν δ ε T ω‖) P
  exact Real.le_sqrt_of_sq_le (by linarith [hv, h0, hm.2.2.2])

/-- Additivity of the compensated annulus jump process across adjacent radii `0 < δ₁ ≤ δ₂ ≤ ε`. -/
theorem truncSmallJumpLevy_add {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {δ₁ δ₂ ε : ℝ} (hδ₁ : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) (h23 : δ₂ ≤ ε) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      truncSmallJumpLevy N ν δ₁ ε t ω =
        truncSmallJumpLevy N ν δ₁ δ₂ t ω + truncSmallJumpLevy N ν δ₂ ε t ω := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ h12
  let S₁ : Set (Euc n) := {z | δ₁ < ‖z‖ ∧ ‖z‖ ≤ δ₂}
  let S₂ : Set (Euc n) := {z | δ₂ < ‖z‖ ∧ ‖z‖ ≤ ε}
  let S : Set (Euc n) := {z | δ₁ < ‖z‖ ∧ ‖z‖ ≤ ε}
  have hSm₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hSm₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hνS₁ : ν S₁ < ⊤ := (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
    (hν.measure_norm_gt_lt_top hδ₁)
  have hνS₂ : ν S₂ < ⊤ := (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
    (hν.measure_norm_gt_lt_top hδ₂)
  have hνS : ν S < ⊤ := (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
    (hν.measure_norm_gt_lt_top hδ₁)
  have hS_eq : S = S₁ ∪ S₂ := by
    ext z; simp only [S, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt ‖z‖ δ₂).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans h23⟩) fun ⟨h1, h2⟩ ↦ ⟨h12.trans_lt h1, h2⟩⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
  filter_upwards [ae_goodSum hprm hSm₁ hνS₁, ae_goodSum hprm hSm₂ hνS₂,
    ae_goodSum hprm hSm hνS] with ω hω₁ hω₂ hω t
  simp only [truncSmallJumpLevy_def]
  rw [finJumpSum_of_good t hω, finJumpSum_of_good t hω₁, finJumpSum_of_good t hω₂,
    show S ×ˢ Set.Iic t = (S₁ ×ˢ Set.Iic t) ∪ (S₂ ×ˢ Set.Iic t) by rw [hS_eq, Set.union_prod],
    setIntegral_union (Set.disjoint_prod.mpr (.inl hdisj)) (hSm₂.prod measurableSet_Iic)
      (hω₁.integrableOn t) (hω₂.integrableOn t)]
  change _ - (t : ℝ) • ∫ z in S, z ∂ν =
    (_ - (t : ℝ) • ∫ z in S₁, z ∂ν) + (_ - (t : ℝ) • ∫ z in S₂, z ∂ν)
  have hu := setIntegral_union hdisj hSm₂ (hν.integrable_id_Ioc hδ₁ h12)
    (hν.integrable_id_Ioc hδ₂ h23)
  dsimp only [id] at hu
  rw [hS_eq, hu, smul_add]
  abel

/-- Under symmetry `(A0)` of `ν`, splitting tail jumps at `0 < δ ≤ ε` decomposes the uncompensated
sum over `{z | δ < ‖z‖}` into the compensated annulus process plus the sum over `{z | ε < ‖z‖}`. -/
theorem finJumpSum_ae_eq_add_trunc {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hsym : IsSymmetricMeasure ν) (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finJumpSum N {z : Euc n | δ < ‖z‖} t ω =
        truncSmallJumpLevy N ν δ ε t ω + finJumpSum N {z : Euc n | ε < ‖z‖} t ω := by
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  let S₁ : Set (Euc n) := {z | δ < ‖z‖ ∧ ‖z‖ ≤ ε}
  let S₂ : Set (Euc n) := {z | ε < ‖z‖}
  let S : Set (Euc n) := {z | δ < ‖z‖}
  have hSm₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hSm₂ : MeasurableSet S₂ := measurableSet_lt measurable_const continuous_norm.measurable
  have hSm : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hνS₁ : ν S₁ < ⊤ := (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
    (hν.measure_norm_gt_lt_top hδ)
  have hS_eq : S = S₁ ∪ S₂ := by
    ext z; simp only [S, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h1 ↦ (le_or_gt ‖z‖ ε).imp (fun h ↦ ⟨h1, h⟩) id,
      fun h ↦ h.elim And.left (hδε.trans_lt ·)⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
  filter_upwards [ae_goodSum hprm hSm₁ hνS₁, ae_goodSum hprm hSm₂ (hν.measure_norm_gt_lt_top hε),
    ae_goodSum hprm hSm (hν.measure_norm_gt_lt_top hδ)] with ω hω₁ hω₂ hω t
  simp only [truncSmallJumpLevy_def, hsym.integral_id_Ioc_eq_zero hν hδ hδε, smul_zero, sub_zero]
  rw [finJumpSum_of_good t hω, finJumpSum_of_good t hω₁, finJumpSum_of_good t hω₂,
    show S ×ˢ Set.Iic t = (S₁ ×ˢ Set.Iic t) ∪ (S₂ ×ˢ Set.Iic t) by rw [hS_eq, Set.union_prod],
    setIntegral_union (Set.disjoint_prod.mpr (.inl hdisj)) (hSm₂.prod measurableSet_Iic)
      (hω₁.integrableOn t) (hω₂.integrableOn t)]

end SmallJumpMomentsAndMartingale

end Papers.arxiv_2509_01519
