module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Haim Permuter, Flavio P. Calmon, "Optimized Couplings for Watermarking
   Large Language Models", arXiv:2505.08878 (v1), https://arxiv.org/abs/2505.08878. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding

/-!
# Foundational Watermarking Definitions, Hypothesis Tests, and Correlated Channel Objects

Foundational definitions and structural identities for one-shot and correlated-channel (CC)
watermarking of finite token distributions under standard Lean axioms, built on
`ProbabilityTheory.IsProbDist`, `ProbabilityTheory.finTvDist`, and
`InformationTheory.IsDiscreteMarkovKernel`.

## Main declarations

- `Papers.«arxiv-2505.08878».unifProbDist`, `Papers.«arxiv-2505.08878».marginalWatermarkDist`,
  `Papers.«arxiv-2505.08878».jointWatermarkDist`, `Papers.«arxiv-2505.08878».indepJointDist`:
  uniform side-information law, marginal watermarked law, watermarked joint law, and null joint law.
- `Papers.«arxiv-2505.08878».IsBinaryTest`, `Papers.«arxiv-2505.08878».IsRandomizedWatermarkTest`,
  `Papers.«arxiv-2505.08878».detectionProb`, `Papers.«arxiv-2505.08878».perceptionProb`,
  `Papers.«arxiv-2505.08878».optDetectionProb`, `Papers.«arxiv-2505.08878».optPerceptionProb`:
  deterministic and randomized watermark tests and Bayesian detection/perception probabilities.
- `Papers.«arxiv-2505.08878».hockeyStickDiv`, `Papers.«arxiv-2505.08878».condHockeyStickDiv`,
  `Papers.«arxiv-2505.08878».tvInfo`: hockey-stick ($\mathsf{E}_\gamma$) divergence, event and
  likelihood-ratio characterizations, conditional $\mathsf{E}_\gamma$, and TV-information.
- `Papers.«arxiv-2505.08878».IsBoundedInfDist`, `Papers.«arxiv-2505.08878».partitionDist`,
  `Papers.«arxiv-2505.08878».partitionL1Dev`, `Papers.«arxiv-2505.08878».ccOptimalCoupling`,
  `Papers.«arxiv-2505.08878».ccChannelKernel`, `Papers.«arxiv-2505.08878».ccWatermarkKernel`,
  `Papers.«arxiv-2505.08878».ccIndicatorTest`, `Papers.«arxiv-2505.08878».ccDetectionProb`:
  min-entropy constraint and operational correlated-channel watermarking constructions.

## Source correspondence

Formalizes foundational definitions from `arXiv:2505.08878v1` (`main_arxiv.tex`, `appendix.tex`):

- Section 2.1 (`\label{eq:sample_a}`): `unifProbDist`, `marginalWatermarkDist`,
  `jointWatermarkDist`, `indepJointDist`.
- Section 2.2, Definition 1: `IsBinaryTest`, `IsRandomizedWatermarkTest`, `detectionProb`,
  `perceptionProb`, `optDetectionProb`, `optPerceptionProb`.
- Section 2.3, Remark 1: `hockeyStickDiv`, `hockeyStickDiv_eq_llr_event`,
  `hockeyStickDiv_eq_sSup_event`, `hockeyStickDiv_eq_sup_finset`, `hockeyStickDiv_one_eq_finTvDist`,
  `condHockeyStickDiv`, `condHockeyStickDiv_eq_sum`, `tvInfo`, `tvInfo_eq_condHockeyStickDiv_one`.
- Section 3.1 (`\label{eq:maxmin}`, `\label{eq:ot_wm}`, `\label{prop:optimal_coupling}`,
  `\label{alg:correlated_Channel}`, `\label{eq:wm_dist_channel}`): `IsBoundedInfDist`,
  `exists_isBoundedInfDist_iff`, `partitionDist`, `partitionL1Dev`, `ccOptimalCoupling`,
  `ccChannelKernel`, `ccWatermarkKernel`, `ccIndicatorTest`, `ccDetectionProb`.
-/

@[expose] public section

namespace Papers.arxiv_2505_08878

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators

section Distributions
variable {X S : Type*}

/-- Uniform probability distribution $s \mapsto |S|^{-1}$ on a finite alphabet $S$. -/
noncomputable def unifProbDist (S : Type*) [Fintype S] : S → ℝ := fun _ ↦ (Fintype.card S : ℝ)⁻¹
lemma unifProbDist_def (S : Type*) [Fintype S] :
    unifProbDist S = fun _ ↦ (Fintype.card S : ℝ)⁻¹ := rfl
@[simp, grind =] lemma unifProbDist_apply [Fintype S] (s : S) :
    unifProbDist S s = (Fintype.card S : ℝ)⁻¹ := rfl
lemma unifProbDist_nonneg [Fintype S] (s : S) : 0 ≤ unifProbDist S s := by
  rw [unifProbDist_apply]; positivity
lemma unifProbDist_pos [Fintype S] [Nonempty S] (s : S) : 0 < unifProbDist S s := by
  rw [unifProbDist_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
/-- On a nonempty finite alphabet $S$, `unifProbDist S` is a valid probability distribution. -/
lemma isProbDist_unifProbDist [Fintype S] [Nonempty S] : IsProbDist (unifProbDist S) := by
  refine isProbDist_iff.mpr ⟨unifProbDist_nonneg, ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [hpos.ne']
/-- Marginal watermarked token distribution
$\bar{Q}_X(x) = \sum_{s \in S} P_S(s) Q_{X \mid S}(s, x)$ averaged over $S$. -/
noncomputable def marginalWatermarkDist [Fintype S] (PS : S → ℝ) (QXS : S → X → ℝ) (x : X) : ℝ :=
  ∑ s : S, PS s * QXS s x
lemma marginalWatermarkDist_def [Fintype S] (PS : S → ℝ) (QXS : S → X → ℝ) :
    marginalWatermarkDist PS QXS = fun x ↦ ∑ s : S, PS s * QXS s x := rfl
@[simp, grind =] lemma marginalWatermarkDist_apply [Fintype S] (PS : S → ℝ) (QXS : S → X → ℝ)
    (x : X) : marginalWatermarkDist PS QXS x = ∑ s : S, PS s * QXS s x := rfl
/-- If $P_S$ is a probability distribution on $S$ and $Q_{X \mid S}$ is a discrete Markov kernel,
then `marginalWatermarkDist PS QXS` is a probability distribution on $X$. -/
lemma isProbDist_marginalWatermarkDist [Fintype X] [Fintype S] {PS : S → ℝ} {QXS : S → X → ℝ}
    (hPS : IsProbDist PS) (hQXS : IsDiscreteMarkovKernel QXS) :
    IsProbDist (marginalWatermarkDist PS QXS) := by
  refine isProbDist_iff.mpr ⟨fun x ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hPS.nonneg s) (hQXS.nonneg s x), ?_⟩
  simp_rw [marginalWatermarkDist_apply]; rw [Finset.sum_comm]
  calc ∑ s : S, ∑ x : X, PS s * QXS s x = ∑ s : S, PS s * ∑ x : X, QXS s x :=
      Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 1 := by simp [hQXS.sum_eq_one, hPS.sum_eq_one]
/-- Watermarked joint distribution $(Q_{X \mid S} P_S)(x, s) = P_S(s) Q_{X \mid S}(s, x)$ on
$X \times S$. -/
def jointWatermarkDist (PS : S → ℝ) (QXS : S → X → ℝ) (p : X × S) : ℝ := PS p.2 * QXS p.2 p.1
lemma jointWatermarkDist_def (PS : S → ℝ) (QXS : S → X → ℝ) :
    jointWatermarkDist PS QXS = fun p ↦ PS p.2 * QXS p.2 p.1 := rfl
@[simp, grind =] lemma jointWatermarkDist_apply (PS : S → ℝ) (QXS : S → X → ℝ) (p : X × S) :
    jointWatermarkDist PS QXS p = PS p.2 * QXS p.2 p.1 := rfl
/-- If $P_S$ is a probability distribution on $S$ and $Q_{X \mid S}$ is a discrete Markov kernel,
then `jointWatermarkDist PS QXS` is a probability distribution on $X \times S$. -/
lemma isProbDist_jointWatermarkDist [Fintype X] [Fintype S] {PS : S → ℝ} {QXS : S → X → ℝ}
    (hPS : IsProbDist PS) (hQXS : IsDiscreteMarkovKernel QXS) :
    IsProbDist (jointWatermarkDist PS QXS) := by
  refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (hPS.nonneg p.2) (hQXS.nonneg p.2 p.1), ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ s : S, ∑ x : X, PS s * QXS s x = ∑ s : S, PS s * ∑ x : X, QXS s x :=
      Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 1 := by simp [hQXS.sum_eq_one, hPS.sum_eq_one]
/-- Independent null joint distribution $(Q_X P_S)(x, s) = Q_X(x) P_S(s)$ on $X \times S$. -/
def indepJointDist (QX : X → ℝ) (PS : S → ℝ) (p : X × S) : ℝ := QX p.1 * PS p.2
lemma indepJointDist_def (QX : X → ℝ) (PS : S → ℝ) :
    indepJointDist QX PS = fun p ↦ QX p.1 * PS p.2 := rfl
@[simp, grind =] lemma indepJointDist_apply (QX : X → ℝ) (PS : S → ℝ) (p : X × S) :
    indepJointDist QX PS p = QX p.1 * PS p.2 := rfl
/-- If $Q_X$ and $P_S$ are probability distributions on $X$ and $S$, then `indepJointDist QX PS`
is a probability distribution on $X \times S$. -/
lemma isProbDist_indepJointDist [Fintype X] [Fintype S] {QX : X → ℝ} {PS : S → ℝ}
    (hQX : IsProbDist QX) (hPS : IsProbDist PS) :
    IsProbDist (indepJointDist QX PS) := by
  refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (hQX.nonneg p.1) (hPS.nonneg p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  calc ∑ x : X, ∑ s : S, QX x * PS s = ∑ x : X, QX x * ∑ s : S, PS s :=
      Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 1 := by simp [hPS.sum_eq_one, hQX.sum_eq_one]
end Distributions

section WatermarkTests
variable {Ω X S : Type*}

/-- A deterministic binary hypothesis test $g : \Omega \to \mathbb{R}$ valued in $\{0, 1\}$. -/
def IsBinaryTest (g : Ω → ℝ) : Prop := ∀ ω, g ω = 0 ∨ g ω = 1
lemma isBinaryTest_def (g : Ω → ℝ) : IsBinaryTest g = (∀ ω, g ω = 0 ∨ g ω = 1) := rfl
@[simp, grind =] lemma isBinaryTest_iff {g : Ω → ℝ} : IsBinaryTest g ↔ ∀ ω, g ω = 0 ∨ g ω = 1 :=
  Iff.rfl
/-- A randomized hypothesis test $g : \Omega \to \mathbb{R}$ taking values in $[0, 1]$. -/
def IsRandomizedWatermarkTest (g : Ω → ℝ) : Prop := ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1
lemma isRandomizedWatermarkTest_def (g : Ω → ℝ) :
    IsRandomizedWatermarkTest g = (∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) := rfl
@[simp, grind =] lemma isRandomizedWatermarkTest_iff {g : Ω → ℝ} :
    IsRandomizedWatermarkTest g ↔ ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl
/-- Every deterministic $\{0, 1\}$-valued test is a $[0, 1]$-valued randomized watermark test. -/
lemma IsBinaryTest.isRandomizedWatermarkTest {g : Ω → ℝ} (hg : IsBinaryTest g) :
    IsRandomizedWatermarkTest g := fun ω ↦ by rcases hg ω with h | h <;> simp [h]
lemma IsBinaryTest.sq_eq_self {g : Ω → ℝ} (hg : IsBinaryTest g) (ω : Ω) : g ω ^ 2 = g ω := by
  rcases hg ω with h | h <;> simp [h]
lemma isBinaryTest_zero : IsBinaryTest (fun _ : Ω ↦ (0 : ℝ)) := fun _ ↦ Or.inl rfl
lemma isBinaryTest_indicator (A : Set Ω) : IsBinaryTest (A.indicator 1) := fun ω ↦ by
  by_cases hω : ω ∈ A <;> simp [hω]
/-- Bayesian detection probability $R_d$ of a detector test $g_d : X \times S \to \mathbb{R}$ with
prior weights $(\pi_0, \pi_1)$, null law $Q_X P_S$, and watermarked law $Q_{X \mid S} P_S$. -/
noncomputable def detectionProb [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) (gd : X × S → ℝ) : ℝ :=
  π₀ * (∑ p : X × S, indepJointDist QX PS p * (1 - gd p)) +
    π₁ * (∑ p : X × S, jointWatermarkDist PS QXS p * gd p)
lemma detectionProb_def [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    detectionProb π₀ π₁ PS QX QXS = fun gd ↦
      π₀ * (∑ p : X × S, indepJointDist QX PS p * (1 - gd p)) +
        π₁ * (∑ p : X × S, jointWatermarkDist PS QXS p * gd p) := rfl
@[grind =] lemma detectionProb_apply [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) (gd : X × S → ℝ) :
    detectionProb π₀ π₁ PS QX QXS gd =
      π₀ * (∑ p : X × S, indepJointDist QX PS p * (1 - gd p)) +
        π₁ * (∑ p : X × S, jointWatermarkDist PS QXS p * gd p) := rfl
/-- Affine-linear decomposition of `detectionProb` in the test $g_d$. -/
lemma detectionProb_eq_linear [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) (gd : X × S → ℝ) :
    detectionProb π₀ π₁ PS QX QXS gd =
      π₀ * (∑ p : X × S, indepJointDist QX PS p) +
        ∑ p : X × S, (π₁ * jointWatermarkDist PS QXS p - π₀ * indepJointDist QX PS p) * gd p := by
  rw [detectionProb_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring
/-- Bayesian perception probability $R_p$ of an unkeyed observer test $g_c : X \to \mathbb{R}$
under uniform prior $(1 / 2, 1 / 2)$ between $Q_X$ and $\bar{Q}_X$. -/
noncomputable def perceptionProb [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) (gc : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ x : X, QX x * (1 - gc x)) +
    (1 / 2 : ℝ) * (∑ x : X, marginalWatermarkDist PS QXS x * gc x)
lemma perceptionProb_def [Fintype X] [Fintype S] (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    perceptionProb PS QX QXS = fun gc ↦
      (1 / 2 : ℝ) * (∑ x : X, QX x * (1 - gc x)) +
        (1 / 2 : ℝ) * (∑ x : X, marginalWatermarkDist PS QXS x * gc x) := rfl
@[grind =] lemma perceptionProb_apply [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) (gc : X → ℝ) :
    perceptionProb PS QX QXS gc =
      (1 / 2 : ℝ) * (∑ x : X, QX x * (1 - gc x)) +
        (1 / 2 : ℝ) * (∑ x : X, marginalWatermarkDist PS QXS x * gc x) := rfl
lemma perceptionProb_eq_detectionProb_unit [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) (gc : X → ℝ) :
    perceptionProb PS QX QXS gc =
      detectionProb (1 / 2) (1 / 2) (unifProbDist Unit) QX
        (fun _ : Unit ↦ marginalWatermarkDist PS QXS) (fun p ↦ gc p.1) := by
  rw [perceptionProb_apply, detectionProb_apply, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]; simp
/-- Optimal Bayesian detection probability over all deterministic binary tests
$g_d : X \times S \to \{0, 1\}$. -/
noncomputable def optDetectionProb [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) : ℝ :=
  sSup (detectionProb π₀ π₁ PS QX QXS '' {gd | IsBinaryTest gd})
lemma optDetectionProb_def [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optDetectionProb π₀ π₁ PS QX QXS =
      sSup (detectionProb π₀ π₁ PS QX QXS '' {gd | IsBinaryTest gd}) := rfl
private lemma detectionProb_le_llr_bound [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) {gd : X × S → ℝ}
    (hgd : IsRandomizedWatermarkTest gd) :
    detectionProb π₀ π₁ PS QX QXS gd ≤
      π₀ * (∑ p : X × S, indepJointDist QX PS p) +
        ∑ p : X × S, max 0 (π₁ * jointWatermarkDist PS QXS p - π₀ * indepJointDist QX PS p) := by
  rw [detectionProb_eq_linear]
  refine add_le_add_right (Finset.sum_le_sum fun p _ ↦ ?_) _
  obtain ⟨h0, h1⟩ := hgd p
  rcases le_total 0 (π₁ * jointWatermarkDist PS QXS p - π₀ * indepJointDist QX PS p) with hw | hw
  · exact (mul_le_mul_of_nonneg_left h1 hw).trans_eq (by rw [mul_one, max_eq_right hw])
  · exact (mul_nonpos_of_nonpos_of_nonneg hw h0).trans_eq (max_eq_left hw).symm
private lemma detectionProb_llr_indicator [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    detectionProb π₀ π₁ PS QX QXS
        ({p : X × S | π₀ * indepJointDist QX PS p ≤ π₁ * jointWatermarkDist PS QXS p}.indicator 1) =
      π₀ * (∑ p : X × S, indepJointDist QX PS p) +
        ∑ p : X × S, max 0 (π₁ * jointWatermarkDist PS QXS p - π₀ * indepJointDist QX PS p) := by
  rw [detectionProb_eq_linear]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : π₀ * indepJointDist QX PS p ≤ π₁ * jointWatermarkDist PS QXS p
  · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one, max_eq_right (sub_nonneg.mpr hp)]
  · rw [Set.indicator_of_notMem hp, mul_zero, max_eq_left (sub_nonpos.mpr (le_of_not_ge hp))]

/-- The set of $\{0, 1\}$-valued watermark tests on any type $\Omega$ is nonempty. -/
lemma nonempty_isBinaryTest : ({g : Ω → ℝ | IsBinaryTest g}).Nonempty :=
  ⟨fun _ ↦ 0, isBinaryTest_zero⟩
lemma bddAbove_image_detectionProb_isRandomizedWatermarkTest [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    BddAbove (detectionProb π₀ π₁ PS QX QXS '' {gd | IsRandomizedWatermarkTest gd}) := by
  refine ⟨π₀ * (∑ p : X × S, indepJointDist QX PS p) +
    ∑ p : X × S, max 0 (π₁ * jointWatermarkDist PS QXS p - π₀ * indepJointDist QX PS p), ?_⟩
  rintro _ ⟨gd, hgd, rfl⟩; exact detectionProb_le_llr_bound π₀ π₁ PS QX QXS hgd
lemma bddAbove_image_detectionProb_isBinaryTest [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    BddAbove (detectionProb π₀ π₁ PS QX QXS '' {gd | IsBinaryTest gd}) :=
  (bddAbove_image_detectionProb_isRandomizedWatermarkTest π₀ π₁ PS QX QXS).mono <|
    Set.image_mono fun _ hgd ↦ hgd.isRandomizedWatermarkTest

/-- Closed-form expression for `optDetectionProb` via the positive part of the weighted likelihood
difference, attained at the binary likelihood-ratio test. -/
theorem optDetectionProb_eq_add_sum_max [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optDetectionProb π₀ π₁ PS QX QXS =
      π₀ * (∑ p : X × S, indepJointDist QX PS p) +
        ∑ p : X × S, max 0 (π₁ * jointWatermarkDist PS QXS p - π₀ * indepJointDist QX PS p) := by
  rw [optDetectionProb_def]; apply le_antisymm
  · refine csSup_le (nonempty_isBinaryTest.image _) ?_
    rintro _ ⟨gd, hgd, rfl⟩
    exact detectionProb_le_llr_bound π₀ π₁ PS QX QXS hgd.isRandomizedWatermarkTest
  · rw [← detectionProb_llr_indicator π₀ π₁ PS QX QXS]
    exact le_csSup (bddAbove_image_detectionProb_isBinaryTest π₀ π₁ PS QX QXS)
      ⟨_, isBinaryTest_indicator _, rfl⟩

lemma le_optDetectionProb_of_isBinaryTest [Fintype X] [Fintype S] {π₀ π₁ : ℝ}
    {PS : S → ℝ} {QX : X → ℝ} {QXS : S → X → ℝ} {gd : X × S → ℝ} (hgd : IsBinaryTest gd) :
    detectionProb π₀ π₁ PS QX QXS gd ≤ optDetectionProb π₀ π₁ PS QX QXS :=
  le_csSup (bddAbove_image_detectionProb_isBinaryTest π₀ π₁ PS QX QXS) ⟨gd, hgd, rfl⟩
lemma le_optDetectionProb_of_isRandomizedWatermarkTest [Fintype X] [Fintype S] {π₀ π₁ : ℝ}
    {PS : S → ℝ} {QX : X → ℝ} {QXS : S → X → ℝ} {gd : X × S → ℝ}
    (hgd : IsRandomizedWatermarkTest gd) :
    detectionProb π₀ π₁ PS QX QXS gd ≤ optDetectionProb π₀ π₁ PS QX QXS := by
  rw [optDetectionProb_eq_add_sum_max]; exact detectionProb_le_llr_bound π₀ π₁ PS QX QXS hgd

/-- Optimal Bayesian detection over binary tests coincides with the supremum over all randomized
$[0, 1]$-valued tests. -/
theorem optDetectionProb_eq_sSup_randomized [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optDetectionProb π₀ π₁ PS QX QXS =
      sSup (detectionProb π₀ π₁ PS QX QXS '' {gd | IsRandomizedWatermarkTest gd}) := by
  apply le_antisymm
  · rw [optDetectionProb_def]
    exact csSup_le_csSup (bddAbove_image_detectionProb_isRandomizedWatermarkTest π₀ π₁ PS QX QXS)
      (nonempty_isBinaryTest.image _) (Set.image_mono fun _ hgd ↦ hgd.isRandomizedWatermarkTest)
  · refine csSup_le ⟨_, ⟨fun _ ↦ 0, isBinaryTest_zero.isRandomizedWatermarkTest, rfl⟩⟩ ?_
    rintro _ ⟨gd, hgd, rfl⟩; exact le_optDetectionProb_of_isRandomizedWatermarkTest hgd

/-- Optimal Bayesian detection equals the finite maximum over indicator tests of subsets
$A \subseteq X \times S$. -/
theorem optDetectionProb_eq_sup_finset [Fintype X] [Fintype S] (π₀ π₁ : ℝ)
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optDetectionProb π₀ π₁ PS QX QXS =
      (Finset.univ : Finset (Finset (X × S))).sup' Finset.univ_nonempty (fun A ↦
        detectionProb π₀ π₁ PS QX QXS (by classical exact fun p ↦ if p ∈ A then 1 else 0)) := by
  classical
  apply le_antisymm
  · rw [optDetectionProb_eq_add_sum_max, ← detectionProb_llr_indicator π₀ π₁ PS QX QXS]
    let A₀ : Finset (X × S) :=
      Finset.univ.filter fun p ↦ π₀ * indepJointDist QX PS p ≤ π₁ * jointWatermarkDist PS QXS p
    have hind : ({p : X × S |
        π₀ * indepJointDist QX PS p ≤ π₁ * jointWatermarkDist PS QXS p}.indicator (1 : X × S → ℝ)) =
          fun p ↦ if p ∈ A₀ then 1 else 0 := by
      ext p; by_cases hp : π₀ * indepJointDist QX PS p ≤ π₁ * jointWatermarkDist PS QXS p
      · have hm : p ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
        rw [Set.indicator_of_mem hp, Pi.one_apply]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm
      · have hm : p ∉ A₀ := fun h ↦ hp (Finset.mem_filter.mp h).2
        rw [Set.indicator_of_notMem hp]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm
    rw [hind]
    exact Finset.le_sup'
      (fun A : Finset (X × S) ↦ detectionProb π₀ π₁ PS QX QXS (fun p ↦ if p ∈ A then 1 else 0))
      (Finset.mem_univ A₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦
      le_optDetectionProb_of_isBinaryTest fun p ↦ ?_
    by_cases hp : p ∈ A <;> simp [hp]
/-- Optimal Bayesian perception probability over all deterministic binary observer tests
$g_c : X \to \{0, 1\}$. -/
noncomputable def optPerceptionProb [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) : ℝ :=
  sSup (perceptionProb PS QX QXS '' {gc | IsBinaryTest gc})
lemma optPerceptionProb_def [Fintype X] [Fintype S] (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optPerceptionProb PS QX QXS = sSup (perceptionProb PS QX QXS '' {gc | IsBinaryTest gc}) := rfl
/-- Charlie's optimal perception probability coincides with `optDetectionProb` under uniform priors
$(1 / 2, 1 / 2)$ and trivial side information `Unit`. -/
theorem optPerceptionProb_eq_optDetectionProb_unit [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optPerceptionProb PS QX QXS =
      optDetectionProb (1 / 2) (1 / 2) (unifProbDist Unit) QX
        (fun _ : Unit ↦ marginalWatermarkDist PS QXS) := by
  rw [optPerceptionProb_def, optDetectionProb_def]; congr 1; ext r; constructor
  · rintro ⟨gc, hgc, rfl⟩
    exact ⟨fun p ↦ gc p.1, fun p ↦ hgc p.1,
      (perceptionProb_eq_detectionProb_unit PS QX QXS gc).symm⟩
  · rintro ⟨gd, hgd, rfl⟩
    exact ⟨fun x ↦ gd (x, ()), fun x ↦ hgd (x, ()),
      perceptionProb_eq_detectionProb_unit PS QX QXS _⟩
lemma bddAbove_image_perceptionProb_isRandomizedWatermarkTest [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    BddAbove (perceptionProb PS QX QXS '' {gc | IsRandomizedWatermarkTest gc}) := by
  refine ⟨optDetectionProb (1 / 2) (1 / 2) (unifProbDist Unit) QX
    (fun _ : Unit ↦ marginalWatermarkDist PS QXS), ?_⟩
  rintro _ ⟨gc, hgc, rfl⟩; rw [perceptionProb_eq_detectionProb_unit]
  exact le_optDetectionProb_of_isRandomizedWatermarkTest fun p : X × Unit ↦ hgc p.1
lemma bddAbove_image_perceptionProb_isBinaryTest [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    BddAbove (perceptionProb PS QX QXS '' {gc | IsBinaryTest gc}) :=
  (bddAbove_image_perceptionProb_isRandomizedWatermarkTest PS QX QXS).mono <|
    Set.image_mono fun _ hgc ↦ hgc.isRandomizedWatermarkTest
lemma le_optPerceptionProb_of_isBinaryTest [Fintype X] [Fintype S]
    {PS : S → ℝ} {QX : X → ℝ} {QXS : S → X → ℝ} {gc : X → ℝ} (hgc : IsBinaryTest gc) :
    perceptionProb PS QX QXS gc ≤ optPerceptionProb PS QX QXS :=
  le_csSup (bddAbove_image_perceptionProb_isBinaryTest PS QX QXS) ⟨gc, hgc, rfl⟩
lemma le_optPerceptionProb_of_isRandomizedWatermarkTest [Fintype X] [Fintype S]
    {PS : S → ℝ} {QX : X → ℝ} {QXS : S → X → ℝ} {gc : X → ℝ}
    (hgc : IsRandomizedWatermarkTest gc) :
    perceptionProb PS QX QXS gc ≤ optPerceptionProb PS QX QXS := by
  rw [optPerceptionProb_eq_optDetectionProb_unit, perceptionProb_eq_detectionProb_unit]
  exact le_optDetectionProb_of_isRandomizedWatermarkTest fun p : X × Unit ↦ hgc p.1
/-- Optimal perception over binary tests equals the supremum over randomized $[0, 1]$-valued
observer tests. -/
theorem optPerceptionProb_eq_sSup_randomized [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optPerceptionProb PS QX QXS =
      sSup (perceptionProb PS QX QXS '' {gc | IsRandomizedWatermarkTest gc}) := by
  apply le_antisymm
  · rw [optPerceptionProb_def]
    exact csSup_le_csSup (bddAbove_image_perceptionProb_isRandomizedWatermarkTest PS QX QXS)
      (nonempty_isBinaryTest.image _) (Set.image_mono fun _ hgc ↦ hgc.isRandomizedWatermarkTest)
  · refine csSup_le ⟨_, ⟨fun _ ↦ 0, isBinaryTest_zero.isRandomizedWatermarkTest, rfl⟩⟩ ?_
    rintro _ ⟨gc, hgc, rfl⟩; exact le_optPerceptionProb_of_isRandomizedWatermarkTest hgc
/-- Optimal perception equals the finite maximum over indicator tests of subsets $A \subseteq X$. -/
theorem optPerceptionProb_eq_sup_finset [Fintype X] [Fintype S]
    (PS : S → ℝ) (QX : X → ℝ) (QXS : S → X → ℝ) :
    optPerceptionProb PS QX QXS =
      (Finset.univ : Finset (Finset X)).sup' Finset.univ_nonempty (fun A ↦
        perceptionProb PS QX QXS (by classical exact fun x ↦ if x ∈ A then 1 else 0)) := by
  classical
  apply le_antisymm
  · rw [optPerceptionProb_def]
    refine csSup_le (nonempty_isBinaryTest.image _) ?_
    rintro _ ⟨gc, hgc, rfl⟩
    let A : Finset X := Finset.univ.filter fun x ↦ gc x = 1
    have hgc_eq : gc = fun x ↦ if x ∈ A then 1 else 0 := by
      ext x; rcases hgc x with h0 | h1
      · have hm : x ∉ A := fun h ↦ by have h' := (Finset.mem_filter.mp h).2; linarith
        rw [h0]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm
      · have hm : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩
        rw [h1]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm
    rw [hgc_eq]
    exact Finset.le_sup'
      (fun B : Finset X ↦ perceptionProb PS QX QXS (fun x ↦ if x ∈ B then 1 else 0))
      (Finset.mem_univ A)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦
      le_optPerceptionProb_of_isBinaryTest fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
end WatermarkTests

section HockeyStickAndTVInfo
variable {Ω X S : Type*}

/-- Hockey-stick ($\mathsf{E}_\gamma$) divergence
$\mathsf{E}_\gamma(P, Q) = \sum_{\omega \in \Omega} \max(0, P(\omega) - \gamma Q(\omega))$. -/
noncomputable def hockeyStickDiv [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, max 0 (P ω - γ * Q ω)
lemma hockeyStickDiv_def [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) :
    hockeyStickDiv γ P Q = ∑ ω : Ω, max 0 (P ω - γ * Q ω) := rfl
@[grind =] lemma hockeyStickDiv_apply [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) :
    hockeyStickDiv γ P Q = ∑ ω : Ω, max 0 (P ω - γ * Q ω) := rfl
lemma hockeyStickDiv_nonneg [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) : 0 ≤ hockeyStickDiv γ P Q := by
  rw [hockeyStickDiv_apply]; exact Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

private lemma event_excess_le_hockeyStickDiv [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) (A : Set Ω) :
    (∑ ω : Ω, A.indicator P ω) - γ * (∑ ω : Ω, A.indicator Q ω) ≤ hockeyStickDiv γ P Q := by
  rw [hockeyStickDiv_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact le_max_right _ _
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]; simp

/-- Attainment of `hockeyStickDiv` at the likelihood-ratio rejection region
$\{\omega \in \Omega \mid \gamma Q(\omega) \le P(\omega)\}$. -/
theorem hockeyStickDiv_eq_llr_event [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) :
    hockeyStickDiv γ P Q =
      (∑ ω : Ω, {ω' : Ω | γ * Q ω' ≤ P ω'}.indicator P ω) -
        γ * (∑ ω : Ω, {ω' : Ω | γ * Q ω' ≤ P ω'}.indicator Q ω) := by
  rw [hockeyStickDiv_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : γ * Q ω ≤ P ω
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, max_eq_right (sub_nonneg.mpr hω)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, sub_zero,
      max_eq_left (sub_nonpos.mpr (le_of_not_ge hω))]

/-- Variational characterization of `hockeyStickDiv` as the supremum of $P(A) - \gamma Q(A)$ over
all events $A \subseteq \Omega$. -/
theorem hockeyStickDiv_eq_sSup_event [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) :
    hockeyStickDiv γ P Q =
      sSup ((fun A : Set Ω ↦ (∑ ω : Ω, A.indicator P ω) - γ * ∑ ω : Ω, A.indicator Q ω) ''
        Set.univ) := by
  have hbdd : BddAbove ((fun A : Set Ω ↦
      (∑ ω : Ω, A.indicator P ω) - γ * ∑ ω : Ω, A.indicator Q ω) '' Set.univ) :=
    ⟨hockeyStickDiv γ P Q, by rintro _ ⟨A, -, rfl⟩; exact event_excess_le_hockeyStickDiv γ P Q A⟩
  apply le_antisymm
  · rw [hockeyStickDiv_eq_llr_event]
    exact le_csSup hbdd ⟨{ω' : Ω | γ * Q ω' ≤ P ω'}, Set.mem_univ _, rfl⟩
  · refine csSup_le ⟨_, ⟨∅, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨A, -, rfl⟩; exact event_excess_le_hockeyStickDiv γ P Q A

/-- Finite-event maximum characterization of `hockeyStickDiv` over `Finset Ω`. -/
theorem hockeyStickDiv_eq_sup_finset [Fintype Ω] (γ : ℝ) (P Q : Ω → ℝ) :
    hockeyStickDiv γ P Q =
      (Finset.univ : Finset (Finset Ω)).sup' Finset.univ_nonempty
        (fun A ↦ (∑ ω ∈ A, P ω) - γ * ∑ ω ∈ A, Q ω) := by
  classical
  apply le_antisymm
  · rw [hockeyStickDiv_eq_llr_event]
    let A₀ : Finset Ω := Finset.univ.filter fun ω ↦ γ * Q ω ≤ P ω
    have hsum (R : Ω → ℝ) :
        ∑ ω : Ω, {ω' : Ω | γ * Q ω' ≤ P ω'}.indicator R ω = ∑ ω ∈ A₀, R ω := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : γ * Q ω ≤ P ω <;> simp [hω]
    rw [hsum P, hsum Q]
    exact Finset.le_sup' (fun A : Finset Ω ↦ (∑ ω ∈ A, P ω) - γ * ∑ ω ∈ A, Q ω)
      (Finset.mem_univ A₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦ ?_
    rw [← Finset.sum_indicator_subset P (Finset.subset_univ A),
      ← Finset.sum_indicator_subset Q (Finset.subset_univ A)]
    exact event_excess_le_hockeyStickDiv γ P Q A

/-- At $\gamma = 1$, the hockey-stick divergence between two finite probability distributions
equals their normalized total-variation distance `finTvDist P Q`. -/
theorem hockeyStickDiv_one_eq_finTvDist [Fintype Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    hockeyStickDiv 1 P Q = finTvDist P Q := by
  rw [hockeyStickDiv_apply, finTvDist_apply]
  have hpt : ∀ ω : Ω, 2 * max 0 (P ω - 1 * Q ω) = (P ω - Q ω) + |P ω - Q ω| := fun ω ↦ by
    rw [one_mul]; rcases le_total (Q ω) (P ω) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have hsum : 2 * ∑ ω : Ω, max 0 (P ω - 1 * Q ω) =
      ∑ ω : Ω, (P ω - Q ω) + ∑ ω : Ω, |P ω - Q ω| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ ↦ hpt ω
  rw [Finset.sum_sub_distrib, hP.sum_eq_one, hQ.sum_eq_one, sub_self, zero_add] at hsum; linarith

/-- Conditional hockey-stick divergence
$\mathsf{E}_\gamma(Q_{X \mid S}, Q_X \mid P_S) = \mathsf{E}_\gamma(Q_{X \mid S} P_S, Q_X P_S)$. -/
noncomputable def condHockeyStickDiv [Fintype X] [Fintype S] (γ : ℝ)
    (PS : S → ℝ) (QXS : S → X → ℝ) (QX : X → ℝ) : ℝ :=
  hockeyStickDiv γ (jointWatermarkDist PS QXS) (indepJointDist QX PS)
lemma condHockeyStickDiv_def [Fintype X] [Fintype S] (γ : ℝ)
    (PS : S → ℝ) (QXS : S → X → ℝ) (QX : X → ℝ) :
    condHockeyStickDiv γ PS QXS QX =
      hockeyStickDiv γ (jointWatermarkDist PS QXS) (indepJointDist QX PS) := rfl
@[grind =] lemma condHockeyStickDiv_apply [Fintype X] [Fintype S] (γ : ℝ)
    (PS : S → ℝ) (QXS : S → X → ℝ) (QX : X → ℝ) :
    condHockeyStickDiv γ PS QXS QX =
      hockeyStickDiv γ (jointWatermarkDist PS QXS) (indepJointDist QX PS) := rfl

/-- Tower decomposition of `condHockeyStickDiv` when $P_S \ge 0$: the joint $\mathsf{E}_\gamma$
divergence equals $\sum_{s \in S} P_S(s) \mathsf{E}_\gamma(Q_{X \mid S = s}, Q_X)$. -/
theorem condHockeyStickDiv_eq_sum [Fintype X] [Fintype S] (γ : ℝ)
    {PS : S → ℝ} (hPS : ∀ s, 0 ≤ PS s) (QXS : S → X → ℝ) (QX : X → ℝ) :
    condHockeyStickDiv γ PS QXS QX = ∑ s : S, PS s * hockeyStickDiv γ (QXS s) QX := by
  rw [condHockeyStickDiv_apply, hockeyStickDiv_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hockeyStickDiv_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [jointWatermarkDist_apply, indepJointDist_apply]
  calc
    max 0 (PS s * QXS s x - γ * (QX x * PS s))
      = max (PS s * 0) (PS s * (QXS s x - γ * QX x)) := by congr 1 <;> ring
    _ = PS s * max 0 (QXS s x - γ * QX x) := (mul_max_of_nonneg 0 _ (hPS s)).symm

/-- Total-variation information
$\mathrm{TV}(Q_{X \mid S}, Q_X \mid P_S) = d_{\mathrm{TV}}(Q_{X \mid S} P_S, Q_X P_S)$. -/
noncomputable def tvInfo [Fintype X] [Fintype S]
    (PS : S → ℝ) (QXS : S → X → ℝ) (QX : X → ℝ) : ℝ :=
  finTvDist (jointWatermarkDist PS QXS) (indepJointDist QX PS)
lemma tvInfo_def [Fintype X] [Fintype S] (PS : S → ℝ) (QXS : S → X → ℝ) (QX : X → ℝ) :
    tvInfo PS QXS QX = finTvDist (jointWatermarkDist PS QXS) (indepJointDist QX PS) := rfl
@[grind =] lemma tvInfo_apply [Fintype X] [Fintype S] (PS : S → ℝ) (QXS : S → X → ℝ) (QX : X → ℝ) :
    tvInfo PS QXS QX = finTvDist (jointWatermarkDist PS QXS) (indepJointDist QX PS) := rfl

/-- Tower decomposition of `tvInfo` when $P_S \ge 0$: the total-variation information equals
$\sum_{s \in S} P_S(s) d_{\mathrm{TV}}(Q_{X \mid S = s}, Q_X)$. -/
theorem tvInfo_eq_sum [Fintype X] [Fintype S] {PS : S → ℝ} (hPS : ∀ s, 0 ≤ PS s)
    (QXS : S → X → ℝ) (QX : X → ℝ) :
    tvInfo PS QXS QX = ∑ s : S, PS s * finTvDist (QXS s) QX := by
  rw [tvInfo_apply, finTvDist_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [finTvDist_apply, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [jointWatermarkDist_apply, indepJointDist_apply]
  rw [show PS s * QXS s x - QX x * PS s = PS s * (QXS s x - QX x) by ring,
    abs_mul, abs_of_nonneg (hPS s)]; ring

/-- Under valid probability distributions $P_S, Q_X$ and discrete Markov kernel $Q_{X \mid S}$,
`tvInfo` coincides with `condHockeyStickDiv` at $\gamma = 1$. -/
theorem tvInfo_eq_condHockeyStickDiv_one [Fintype X] [Fintype S]
    {PS : S → ℝ} {QXS : S → X → ℝ} {QX : X → ℝ}
    (hPS : IsProbDist PS) (hQX : IsProbDist QX) (hQXS : IsDiscreteMarkovKernel QXS) :
    tvInfo PS QXS QX = condHockeyStickDiv 1 PS QXS QX := by
  rw [tvInfo_apply, condHockeyStickDiv_apply,
    hockeyStickDiv_one_eq_finTvDist (isProbDist_jointWatermarkDist hPS hQXS)
      (isProbDist_indepJointDist hQX hPS)]

/-- Under uniform priors $(1 / 2, 1 / 2)$, optimal Bayesian detection equals
$\frac{1}{2}(1 + \mathrm{TV}(Q_{X \mid S}, Q_X \mid P_S))$. -/
theorem optDetectionProb_half_eq_tvInfo [Fintype X] [Fintype S]
    {PS : S → ℝ} {QX : X → ℝ} {QXS : S → X → ℝ}
    (hPS : IsProbDist PS) (hQX : IsProbDist QX) (hQXS : IsDiscreteMarkovKernel QXS) :
    optDetectionProb (1 / 2) (1 / 2) PS QX QXS = (1 / 2 : ℝ) * (1 + tvInfo PS QXS QX) := by
  rw [optDetectionProb_eq_add_sum_max, (isProbDist_indepJointDist hQX hPS).sum_eq_one,
    tvInfo_eq_condHockeyStickDiv_one hPS hQX hQXS, condHockeyStickDiv_apply, hockeyStickDiv_apply]
  have hmax : ∑ p : X × S, max 0
      ((1 / 2 : ℝ) * jointWatermarkDist PS QXS p - (1 / 2 : ℝ) * indepJointDist QX PS p) =
      (1 / 2 : ℝ) * ∑ p : X × S, max 0
        (jointWatermarkDist PS QXS p - 1 * indepJointDist QX PS p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc
      max 0 ((1 / 2 : ℝ) * jointWatermarkDist PS QXS p - (1 / 2 : ℝ) * indepJointDist QX PS p)
        = max ((1 / 2 : ℝ) * 0) ((1 / 2 : ℝ) *
            (jointWatermarkDist PS QXS p - 1 * indepJointDist QX PS p)) := by congr 1 <;> ring
      _ = (1 / 2 : ℝ) * max 0 (jointWatermarkDist PS QXS p - 1 * indepJointDist QX PS p) :=
        (mul_max_of_nonneg 0 _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
  rw [hmax]; ring

/-- Optimal Bayesian perception probability equals
$\frac{1}{2} + \frac{1}{2} d_{\mathrm{TV}}(\bar{Q}_X, Q_X)$. -/
theorem optPerceptionProb_eq_half_add_finTvDist [Fintype X] [Fintype S]
    {PS : S → ℝ} {QX : X → ℝ} {QXS : S → X → ℝ}
    (hPS : IsProbDist PS) (hQX : IsProbDist QX) (hQXS : IsDiscreteMarkovKernel QXS) :
    optPerceptionProb PS QX QXS =
      1 / 2 + (1 / 2 : ℝ) * finTvDist (marginalWatermarkDist PS QXS) QX := by
  rw [optPerceptionProb_eq_optDetectionProb_unit,
    optDetectionProb_half_eq_tvInfo isProbDist_unifProbDist hQX
      (fun _ : Unit ↦ isProbDist_marginalWatermarkDist hPS hQXS),
    tvInfo_eq_sum unifProbDist_nonneg, Fintype.sum_unique, unifProbDist_apply, Fintype.card_unique]
  norm_num; ring

end HockeyStickAndTVInfo

section CorrelatedChannelDefs
variable {X S : Type*}

/-- Bounded-infinity-norm (min-entropy) constraint $\|Q_X\|_\infty \le \lambda$ on a finite token
distribution $Q_X : X \to \mathbb{R}$. -/
def IsBoundedInfDist [Fintype X] (lam : ℝ) (QX : X → ℝ) : Prop :=
  IsProbDist QX ∧ ∀ x : X, QX x ≤ lam
lemma isBoundedInfDist_def [Fintype X] (lam : ℝ) (QX : X → ℝ) :
    IsBoundedInfDist lam QX = (IsProbDist QX ∧ ∀ x : X, QX x ≤ lam) := rfl
@[simp, grind =] lemma isBoundedInfDist_iff [Fintype X] {lam : ℝ} {QX : X → ℝ} :
    IsBoundedInfDist lam QX ↔ IsProbDist QX ∧ ∀ x : X, QX x ≤ lam := Iff.rfl
lemma IsBoundedInfDist.isProbDist [Fintype X] {lam : ℝ} {QX : X → ℝ}
    (h : IsBoundedInfDist lam QX) : IsProbDist QX := h.1
lemma IsBoundedInfDist.le [Fintype X] {lam : ℝ} {QX : X → ℝ}
    (h : IsBoundedInfDist lam QX) (x : X) : QX x ≤ lam := h.2 x
/-- On a nonempty finite vocabulary $X$, a distribution satisfying $\|Q_X\|_\infty \le \lambda$
exists if and only if $|X|^{-1} \le \lambda$. -/
theorem exists_isBoundedInfDist_iff [Fintype X] [Nonempty X] {lam : ℝ} :
    (∃ QX : X → ℝ, IsBoundedInfDist lam QX) ↔ (Fintype.card X : ℝ)⁻¹ ≤ lam := by
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_, fun hlam ↦ ⟨unifProbDist X, isProbDist_unifProbDist, fun x ↦ by simpa using hlam⟩⟩
  rintro ⟨QX, hQX, hle⟩; rw [inv_le_iff_one_le_mul₀' hpos]
  calc (1 : ℝ) = ∑ x : X, QX x := hQX.sum_eq_one.symm
    _ ≤ ∑ _ : X, lam := Finset.sum_le_sum fun x _ ↦ hle x
    _ = (Fintype.card X : ℝ) * lam := by simp
/-- Induced partition distribution $P_Y(s) = \sum_{x \in X} \mathbf{1}_{\{b(x) = s\}} Q_X(x)$ of
$Y = b(X)$ under $Q_X$ and partition map $b : X \to S$. -/
noncomputable def partitionDist [Fintype X] (QX : X → ℝ) (b : X → S) (s : S) : ℝ :=
  ∑ x : X, {x' : X | b x' = s}.indicator QX x
lemma partitionDist_def [Fintype X] (QX : X → ℝ) (b : X → S) :
    partitionDist QX b = fun s ↦ ∑ x : X, {x' : X | b x' = s}.indicator QX x := rfl
@[grind =] lemma partitionDist_apply [Fintype X] (QX : X → ℝ) (b : X → S) (s : S) :
    partitionDist QX b s = ∑ x : X, {x' : X | b x' = s}.indicator QX x := rfl
lemma partitionDist_eq_sum_filter [Fintype X] [DecidableEq S] (QX : X → ℝ) (b : X → S) (s : S) :
    partitionDist QX b s = ∑ x ∈ Finset.univ.filter (fun x ↦ b x = s), QX x := by
  rw [partitionDist_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : b x = s <;> simp [hx]
/-- Fiber summation identity pushing expectations of $g(b(x))$ under $Q_X$ forward to
`partitionDist QX b`. -/
lemma sum_mul_comp_eq_sum_partitionDist [Fintype X] [Fintype S]
    (QX : X → ℝ) (b : X → S) (g : S → ℝ) :
    ∑ x : X, QX x * g (b x) = ∑ s : S, partitionDist QX b s * g s := by
  classical
  simp_rw [partitionDist_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrow : ∑ s : S, {x' : X | b x' = s}.indicator QX x * g s =
      ∑ s : S, if b x = s then QX x * g s else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by by_cases h : b x = s <;> simp [h]
  rw [hrow, Finset.sum_ite_eq]; simp
/-- If $Q_X$ is a probability distribution on $X$, then `partitionDist QX b` is a probability
distribution on $S$. -/
lemma isProbDist_partitionDist [Fintype X] [Fintype S] {QX : X → ℝ}
    (hQX : IsProbDist QX) (b : X → S) : IsProbDist (partitionDist QX b) := by
  refine isProbDist_iff.mpr ⟨fun s ↦ ?_, ?_⟩
  · rw [partitionDist_apply]
    exact Finset.sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun x' _ ↦ hQX.nonneg x') x
  · simpa [hQX.sum_eq_one] using (sum_mul_comp_eq_sum_partitionDist QX b (fun _ ↦ 1)).symm
/-- Partition $\ell^1$ deviation $g(Q_X, b) = \sum_{s \in S} |P_Y(s) - |S|^{-1}|$. -/
noncomputable def partitionL1Dev [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) : ℝ :=
  ∑ s : S, |partitionDist QX b s - unifProbDist S s|
lemma partitionL1Dev_def [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) :
    partitionL1Dev QX b = ∑ s : S, |partitionDist QX b s - unifProbDist S s| := rfl
@[grind =] lemma partitionL1Dev_apply [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) :
    partitionL1Dev QX b = ∑ s : S, |partitionDist QX b s - unifProbDist S s| := rfl
/-- The $\ell^1$ deviation `partitionL1Dev QX b` equals $2 \, d_{\mathrm{TV}}(P_Y, P_S)$. -/
theorem partitionL1Dev_eq_two_mul_finTvDist [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) :
    partitionL1Dev QX b = 2 * finTvDist (partitionDist QX b) (unifProbDist S) := by
  rw [partitionL1Dev_apply, finTvDist_apply]; ring
/-- Closed-form correlated-channel optimal coupling $\pi(Y = y, S = s)$ between a partition
distribution $P_Y$ and the uniform distribution on $S$. -/
noncomputable def ccOptimalCoupling [Fintype S] (PY : S → ℝ) (p : S × S) : ℝ := by
  classical
  exact if p.1 = p.2 then min (unifProbDist S p.1) (PY p.1)
    else if unifProbDist S p.1 ≤ PY p.1 ∧ PY p.2 < unifProbDist S p.2 then
      (unifProbDist S p.1 - PY p.1) * (PY p.2 - unifProbDist S p.2) / finTvDist (unifProbDist S) PY
    else 0
lemma ccOptimalCoupling_def [Fintype S] (PY : S → ℝ) (p : S × S) :
    ccOptimalCoupling PY p = (by
      classical
      exact if p.1 = p.2 then min (unifProbDist S p.1) (PY p.1)
        else if unifProbDist S p.1 ≤ PY p.1 ∧ PY p.2 < unifProbDist S p.2 then
          (unifProbDist S p.1 - PY p.1) * (PY p.2 - unifProbDist S p.2) /
            finTvDist (unifProbDist S) PY
        else 0) := rfl
@[simp, grind =] lemma ccOptimalCoupling_diag [Fintype S] (PY : S → ℝ) (s : S) :
    ccOptimalCoupling PY (s, s) = min (unifProbDist S s) (PY s) := by
  rw [ccOptimalCoupling_def]; simp
lemma ccOptimalCoupling_offDiag [Fintype S] (PY : S → ℝ) {y s : S} (hne : y ≠ s) :
    ccOptimalCoupling PY (y, s) = (by
      classical
      exact if unifProbDist S y ≤ PY y ∧ PY s < unifProbDist S s then
        (unifProbDist S y - PY y) * (PY s - unifProbDist S s) / finTvDist (unifProbDist S) PY
      else 0) := by rw [ccOptimalCoupling_def]; simp [hne]
lemma ccOptimalCoupling_offDiag_of_mem [Fintype S] (PY : S → ℝ) {y s : S} (hne : y ≠ s)
    (hy : unifProbDist S y ≤ PY y) (hs : PY s < unifProbDist S s) :
    ccOptimalCoupling PY (y, s) =
      (unifProbDist S y - PY y) * (PY s - unifProbDist S s) / finTvDist (unifProbDist S) PY := by
  rw [ccOptimalCoupling_offDiag PY hne]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy, hs⟩ h
lemma ccOptimalCoupling_offDiag_of_not [Fintype S] (PY : S → ℝ) {y s : S} (hne : y ≠ s)
    (hnot : ¬ (unifProbDist S y ≤ PY y ∧ PY s < unifProbDist S s)) :
    ccOptimalCoupling PY (y, s) = 0 := by
  rw [ccOptimalCoupling_offDiag PY hne]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
/-- Conditional transition kernel $P_{S \mid Y}(s \mid y)$ of the correlated channel induced by
`ccOptimalCoupling PY`, defaulting to `unifProbDist S` on zero-probability inputs $P_Y(y) = 0$. -/
noncomputable def ccChannelKernel [Fintype S] (PY : S → ℝ) (y s : S) : ℝ :=
  if PY y = 0 then unifProbDist S s else ccOptimalCoupling PY (y, s) / PY y
lemma ccChannelKernel_def [Fintype S] (PY : S → ℝ) : ccChannelKernel PY = fun y s ↦
    if PY y = 0 then unifProbDist S s else ccOptimalCoupling PY (y, s) / PY y := rfl
@[grind =] lemma ccChannelKernel_apply [Fintype S] (PY : S → ℝ) (y s : S) :
    ccChannelKernel PY y s =
      if PY y = 0 then unifProbDist S s else ccOptimalCoupling PY (y, s) / PY y := rfl
/-- Correlated-channel watermark kernel
$Q_{X \mid S, b}(s, x) = Q_X(x) \frac{P_{S \mid Y}(s \mid b(x))}{P_S(s)}$. -/
noncomputable def ccWatermarkKernel [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S)
    (s : S) (x : X) : ℝ := QX x * (ccChannelKernel (partitionDist QX b) (b x) s / unifProbDist S s)
lemma ccWatermarkKernel_def [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) :
    ccWatermarkKernel QX b = fun s x ↦
      QX x * (ccChannelKernel (partitionDist QX b) (b x) s / unifProbDist S s) := rfl
@[grind =] lemma ccWatermarkKernel_apply [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) (s : S)
    (x : X) : ccWatermarkKernel QX b s x =
      QX x * (ccChannelKernel (partitionDist QX b) (b x) s / unifProbDist S s) := rfl
/-- Partition-match indicator test $(x, s) \mapsto \mathbf{1}_{\{b(x) = s\}}$ of the correlated
channel detector. -/
noncomputable def ccIndicatorTest (b : X → S) (p : X × S) : ℝ := by
  classical exact if b p.1 = p.2 then 1 else 0
lemma ccIndicatorTest_def (b : X → S) (p : X × S) :
    ccIndicatorTest b p = (by classical exact if b p.1 = p.2 then 1 else 0) := rfl
@[simp, grind =] lemma ccIndicatorTest_same (b : X → S) (x : X) :
    ccIndicatorTest b (x, b x) = 1 := by rw [ccIndicatorTest_def]; simp
lemma ccIndicatorTest_of_eq (b : X → S) {p : X × S} (h : b p.1 = p.2) :
    ccIndicatorTest b p = 1 := by rw [ccIndicatorTest_def]; simp [h]
lemma ccIndicatorTest_of_ne (b : X → S) {p : X × S} (h : b p.1 ≠ p.2) :
    ccIndicatorTest b p = 0 := by rw [ccIndicatorTest_def]; simp [h]
/-- The partition-match detector `ccIndicatorTest b` is a deterministic $\{0, 1\}$-valued test. -/
lemma isBinaryTest_ccIndicatorTest (b : X → S) : IsBinaryTest (ccIndicatorTest b) := fun p ↦ by
  classical
  by_cases hp : b p.1 = p.2
  · exact Or.inr (ccIndicatorTest_of_eq b hp)
  · exact Or.inl (ccIndicatorTest_of_ne b hp)
/-- Operational single-shot Bayesian detection probability $R_d(Q_X, b)$ of the correlated channel
scheme under uniform prior $(1 / 2, 1 / 2)$ and `ccIndicatorTest b`. -/
noncomputable def ccDetectionProb [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) : ℝ :=
  detectionProb (1 / 2) (1 / 2) (unifProbDist S) QX (ccWatermarkKernel QX b) (ccIndicatorTest b)
lemma ccDetectionProb_def [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) :
    ccDetectionProb QX b = detectionProb (1 / 2) (1 / 2) (unifProbDist S) QX
      (ccWatermarkKernel QX b) (ccIndicatorTest b) := rfl
@[grind =] lemma ccDetectionProb_apply [Fintype X] [Fintype S] (QX : X → ℝ) (b : X → S) :
    ccDetectionProb QX b = detectionProb (1 / 2) (1 / 2) (unifProbDist S) QX
      (ccWatermarkKernel QX b) (ccIndicatorTest b) := rfl
end CorrelatedChannelDefs

end Papers.arxiv_2505_08878
