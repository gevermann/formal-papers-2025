module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2503_04315.Defs
public import Papers.arxiv_2503_04315.Discrepancies
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2503.04315v1`)

This module constructs concrete, non-degenerate counterexamples on canonical `Mathlib` and
`TauCeti` carriers demonstrating the three compiled-statement discrepancies in
Liu–Wang–Zhu–Miao–Gao, *Provable Robust Overfitting Mitigation in Wasserstein Distributionally
Robust Optimization* (`arXiv:2503.04315v1`):

1. **Erratum 1 (`lemma-ldp`, `thm: gen`, `thm: robusness`, `thm: robust-shift`)**: on the
   100-dimensional hypercube $\mathcal{Z} = [0, 1 / 4]^{100}$ equipped with the $\ell_\infty$
   metric and the uniform distribution on the $2^{100}$ corners $\{0, 1 / 4\}^{100}$, taking
   $p = 1$, $\varepsilon = 5 / 32$, $\gamma = 1 / 100$, and $n = 1000$ gives $\delta = 1 / 8$,
   internal covering number $m(\mathcal{Z}, \delta) = 1$, and claimed probability lower bound
   $1 - 32 e^{-10} > 31 / 32$, whereas the true probability in Lemma 17 (`lemma-ldp`) and
   Theorems 3, 5, and 18 is literally $0$.
2. **Erratum 2 (`thm: minimax` and Nash equilibrium without compact $\Theta$)**: on the singleton
   compact data space $[0, 0] \subseteq \mathbb{R}$ with $\Theta = \mathbb{R}$ and
   $L(\theta, z) = e^{-\theta}$, `LossAssumption` and convexity hold, yet the minimum over
   $\theta \in \Theta$ is unattained and no zero-sum Nash equilibrium exists.
3. **Erratum 3 (`lemma:KL-dual` literal LHS)**: on $\mathcal{Z} = \mathrm{Bool}$ with
   $\mathcal{D}' = \delta_{\mathrm{false}}$, $L(\mathrm{true}) = 1$, $L(\mathrm{false}) = 0$, and
   $\gamma = \log 2$, the literal LHS using $\mathbb{E}_{\mathcal{D}'}[L]$ equals $0$, whereas
   the KL dual RHS equals $1 / 2$.

## Main declarations

- `Papers.arxiv_2503_04315.Err1Space`, `Papers.arxiv_2503_04315.err1TrueDist`,
  `Papers.arxiv_2503_04315.err1SampleLaw`: ground space, true distribution, and i.i.d. sample
  law for Erratum 1.
- `Papers.arxiv_2503_04315.err1_diam_eq`,
  `Papers.arxiv_2503_04315.err1_coveringNumber_eq_one`,
  `Papers.arxiv_2503_04315.err1_claimed_rhs_gt`: diameter, covering number, and positive
  claimed bound $> 31 / 32$.
- `Papers.arxiv_2503_04315.err1_lemma17_counterexample`,
  `Papers.arxiv_2503_04315.err1_thm3_counterexample`,
  `Papers.arxiv_2503_04315.err1_thm5_counterexample`,
  `Papers.arxiv_2503_04315.err1_thm18_counterexample`: probability-zero counterexamples to the
  literal $(4 / \delta)^{m(\mathcal{Z}, \delta)}$ certificates.
- `Papers.arxiv_2503_04315.err2Loss`,
  `Papers.arxiv_2503_04315.err2_lossAssumption`,
  `Papers.arxiv_2503_04315.err2_not_exists_min_srWdroLoss`,
  `Papers.arxiv_2503_04315.err2_not_exists_nash`: Erratum 2 counterexample without compact
  $\Theta$.
- `Papers.arxiv_2503_04315.err3D'`, `Papers.arxiv_2503_04315.err3Loss`,
  `Papers.arxiv_2503_04315.err3Gamma`,
  `Papers.arxiv_2503_04315.err3_literal_lhs_eq_zero`,
  `Papers.arxiv_2503_04315.err3_rhs_eq_half`,
  `Papers.arxiv_2503_04315.err3_literal_kl_dual_ne`: Erratum 3 literal LHS vs. RHS separation.
-/

public section

namespace Papers.arxiv_2503_04315

open MeasureTheory ProbabilityTheory InformationTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Erratum1

/-- Ground space $[0, 1 / 4]^{100}$ equipped with the $\ell_\infty$ product metric. -/
abbrev Err1Space : Type := Fin 100 → Set.Icc (0 : ℝ) (1 / 4 : ℝ)

/-- Boolean-corner embedding $\{0, 1 / 4\}^{100} \hookrightarrow [0, 1 / 4]^{100}$. -/
noncomputable def err1Corner (b : Fin 100 → Bool) : Err1Space :=
  fun i ↦ if b i then ⟨1 / 4, by norm_num⟩ else ⟨0, by norm_num⟩

/-- Definitional equality for `err1Corner`. -/
theorem err1Corner_def (b : Fin 100 → Bool) :
    err1Corner b = fun i ↦ if b i then ⟨1 / 4, by norm_num⟩ else ⟨0, by norm_num⟩ := by
  rfl

/-- Coordinate evaluation of `err1Corner`. -/
@[simp]
theorem err1Corner_apply (b : Fin 100 → Bool) (i : Fin 100) :
    err1Corner b i = if b i then ⟨1 / 4, by norm_num⟩ else ⟨0, by norm_num⟩ := by
  rfl

/-- The set of all $2^{100}$ Boolean corners in `Err1Space`. -/
noncomputable def err1Corners : Set Err1Space := Set.range err1Corner

/-- Definitional equality for `err1Corners`. -/
theorem err1Corners_def : err1Corners = Set.range err1Corner := by
  rfl

private noncomputable def err1CoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma err1CoinMeasure_univ : err1CoinMeasure Set.univ = 1 := by
  simp [err1CoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma err1CoinMeasure_singleton (b : Bool) : err1CoinMeasure {b} = 1 / 2 := by
  cases b <;> simp [err1CoinMeasure]

/-- Fair coin product measure on `{0, 1} ^ 100` pushed forward to the corners of `Err1Space`. -/
noncomputable def err1TrueDist : ProbabilityMeasure Err1Space :=
  ⟨(Measure.pi (fun _ : Fin 100 ↦ err1CoinMeasure)).map err1Corner, ⟨by
    have : IsProbabilityMeasure err1CoinMeasure := ⟨err1CoinMeasure_univ⟩
    rw [Measure.map_apply (measurable_of_countable err1Corner) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

/-- Independent identically distributed sample law of $n = 1000$ draws from `err1TrueDist`. -/
noncomputable def err1SampleLaw : ProbabilityMeasure (Fin 1000 → Err1Space) :=
  ⟨Measure.pi (fun _ : Fin 1000 ↦ (err1TrueDist : Measure Err1Space)), inferInstance⟩

/-- Each sample coordinate has law `err1TrueDist` under `err1SampleLaw`. -/
theorem err1SampleLaw_hasLaw (i : Fin 1000) :
    HasLaw (fun ω : Fin 1000 → Err1Space ↦ ω i) (err1TrueDist : Measure Err1Space)
      (err1SampleLaw : Measure (Fin 1000 → Err1Space)) :=
  ⟨measurable_pi_apply i |>.aemeasurable, (measurePreserving_eval _ i).map_eq⟩

/-- The $1000$ sample coordinates are mutually independent under `err1SampleLaw`. -/
theorem err1SampleLaw_iIndepFun :
    iIndepFun (fun i (ω : Fin 1000 → Err1Space) ↦ ω i)
      (err1SampleLaw : Measure (Fin 1000 → Err1Space)) :=
  iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Every pair of points in `Err1Space` has $\ell_\infty$-distance at most $1 / 4$. -/
private lemma err1_dist_le (x y : Err1Space) : dist x y ≤ 1 / 4 := by
  rw [dist_pi_le_iff (by norm_num)]
  intro i
  have hx := Set.mem_Icc.mp (x i).2
  have hy := Set.mem_Icc.mp (y i).2
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- The diameter of `Err1Space` is $1 / 4$. -/
theorem err1_diam_eq : Metric.diam (Set.univ : Set Err1Space) = 1 / 4 := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ err1_dist_le x y) ?_
  let z₀ : Err1Space := err1Corner (fun _ ↦ false)
  let z₁ : Err1Space := err1Corner (fun _ ↦ true)
  have h0 : dist (z₀ 0) (z₁ 0) = 1 / 4 := by
    simp [z₀, z₁, Subtype.dist_eq, Real.dist_eq]
  have hle : 1 / 4 ≤ dist z₀ z₁ := h0.symm.trans_le (dist_le_pi_dist z₀ z₁ 0)
  exact hle.trans
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z₀) (mem_univ z₁))

/-- For $\varepsilon = 5 / 32$ and $p = 1$, the paper's $\delta$ formula evaluates to $1 / 8$. -/
theorem err1_delta_eq :
    ((5 / 32 : ℝ) / (Metric.diam (Set.univ : Set Err1Space) + 1)) ^ (1 : ℝ) = 1 / 8 := by
  rw [err1_diam_eq]
  norm_num

/-- The internal $(1 / 8)$-covering number of `Err1Space` is $1$. -/
theorem err1_coveringNumber_eq_one :
    Metric.coveringNumber (1 / 8 : ℝ≥0) (Set.univ : Set Err1Space) = 1 := by
  let c : Err1Space := fun _ ↦ ⟨1 / 8, by norm_num⟩
  have hcov : Metric.IsCover (1 / 8 : ℝ≥0) (Set.univ : Set Err1Space) {c} := by
    intro x _
    refine ⟨c, mem_singleton c, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_pi_le_iff (by norm_num)]
    intro i
    have hx := Set.mem_Icc.mp (x i).2
    have hc : (c i : ℝ) = 1 / 8 := rfl
    have hr : ((1 / 8 : ℝ≥0) : ℝ) = 1 / 8 := by norm_num
    rw [Subtype.dist_eq, Real.dist_eq, hc, hr, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  refine le_antisymm ?_ ?_
  · exact (hcov.coveringNumber_le_encard (Set.subset_univ _)).trans (by simp)
  · exact Order.one_le_iff_pos.2 (Metric.coveringNumber_pos_iff.2 ⟨c, mem_univ c⟩)

/-- The paper's claimed RHS bound $1 - e^{-\gamma n} (4 / \delta)^{m(\mathcal{Z}, \delta)}$
strictly exceeds $31 / 32$ at $\gamma = 1 / 100$, $n = 1000$, $\delta = 1 / 8$. -/
theorem err1_claimed_rhs_gt :
    (31 / 32 : ℝ) <
      1 - Real.exp (-((1 / 100 : ℝ) * (1000 : ℕ))) *
        (4 / ((5 / 32 : ℝ) / (Metric.diam (Set.univ : Set Err1Space) + 1)) ^ (1 : ℝ)) ^
          (Metric.coveringNumber (1 / 8 : ℝ≥0) (Set.univ : Set Err1Space)).toNat := by
  rw [err1_delta_eq, err1_coveringNumber_eq_one]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp10 : (1024 : ℝ) < Real.exp 10 := by
    have hpow : (2 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
      pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num)
    have h10 : Real.exp (10 : ℝ) = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have hexp_neg : Real.exp (-10 : ℝ) < 1 / 1024 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 10)]
    linarith
  norm_num
  linarith

private lemma err1Corner_injective : Function.Injective err1Corner := by
  intro b₁ b₂ h
  funext i
  have hi := congrArg (fun f : Err1Space ↦ (f i : ℝ)) h
  dsimp [err1Corner] at hi
  cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp_all

private lemma err1Corner_dist_of_ne {x y : Err1Space} (hx : x ∈ err1Corners)
    (hy : y ∈ err1Corners) (hne : x ≠ y) : dist x y = 1 / 4 := by
  obtain ⟨bx, rfl⟩ := hx
  obtain ⟨by_, rfl⟩ := hy
  have hne_b : bx ≠ by_ := fun h ↦ hne (congrArg err1Corner h)
  have hex : ∃ i, bx i ≠ by_ i := by
    by_contra! hall
    exact hne_b (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hcoord : dist (err1Corner bx i) (err1Corner by_ i) = 1 / 4 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    cases hbx : bx i <;> cases hby : by_ i <;> simp_all [err1Corner]
  exact le_antisymm (err1_dist_le _ _) (hcoord.symm.trans_le (dist_le_pi_dist _ _ i))

private lemma err1Corners_finite : err1Corners.Finite := Set.finite_range err1Corner

private lemma err1Corners_measurableSet : MeasurableSet err1Corners :=
  err1Corners_finite.measurableSet

private lemma err1TrueDist_corners :
    (err1TrueDist : Measure Err1Space) err1Corners = 1 := by
  have : IsProbabilityMeasure err1CoinMeasure := ⟨err1CoinMeasure_univ⟩
  rw [err1TrueDist, ProbabilityMeasure.coe_mk,
    Measure.map_apply (measurable_of_countable err1Corner) err1Corners_measurableSet]
  have hpre : err1Corner ⁻¹' err1Corners = Set.univ := by
    ext b; simp [err1Corners]
  rw [hpre, measure_univ]

private lemma err1TrueDist_corners_compl :
    (err1TrueDist : Measure Err1Space) err1Cornersᶜ = 0 := by
  rw [measure_compl err1Corners_measurableSet (measure_ne_top _ _), measure_univ,
    err1TrueDist_corners]
  simp

private lemma err1TrueDist_singleton_le (z : Err1Space) :
    (err1TrueDist : Measure Err1Space) {z} ≤ (1 / 2 : ℝ≥0∞) ^ 100 := by
  have : IsProbabilityMeasure err1CoinMeasure := ⟨err1CoinMeasure_univ⟩
  rw [err1TrueDist, ProbabilityMeasure.coe_mk,
    Measure.map_apply (measurable_of_countable err1Corner) (measurableSet_singleton z)]
  by_cases hz : z ∈ err1Corners
  · obtain ⟨b, rfl⟩ := hz
    have hpre : err1Corner ⁻¹' {err1Corner b} = {b} := by
      ext c
      exact err1Corner_injective.eq_iff
    rw [hpre, Measure.pi_singleton]
    simp only [err1CoinMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      le_refl]
  · have hpre : err1Corner ⁻¹' {z} = ∅ := by
      ext c
      exact iff_of_false (fun hc ↦ hz ⟨c, hc⟩) id
    rw [hpre, measure_empty]
    exact bot_le

private lemma err1TrueDist_finset_le {S : Finset Err1Space} (hS : S.card ≤ 1000) :
    (err1TrueDist : Measure Err1Space) (S : Set Err1Space) ≤
      ((1000 * (1 / 2 : ℝ≥0) ^ 100 : ℝ≥0) : ℝ≥0∞) := by
  have hsub : (S : Set Err1Space) ⊆ ⋃ s ∈ S, ({s} : Set Err1Space) := fun s hs ↦
    Set.mem_biUnion hs rfl
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans ?_)
  have hsum : ∑ s ∈ S, (err1TrueDist : Measure Err1Space) {s} ≤
      (S.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 100 := by
    calc ∑ s ∈ S, (err1TrueDist : Measure Err1Space) {s}
        ≤ ∑ _s ∈ S, (1 / 2 : ℝ≥0∞) ^ 100 :=
          Finset.sum_le_sum fun s _ ↦ err1TrueDist_singleton_le s
      _ = (S.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 100 := by simp
  refine hsum.trans ?_
  have hle : (S.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 100 ≤ 1000 * (1 / 2 : ℝ≥0∞) ^ 100 := by
    gcongr
    exact_mod_cast hS
  refine hle.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_div (by norm_num),
    ENNReal.coe_one, ENNReal.coe_ofNat]

/-- Finite nonempty subsets of at most $1000$ corners of `Err1Space`. -/
def err1SupportSet : Set (Finset Err1Space) :=
  {S | S.Nonempty ∧ S.card ≤ 1000 ∧ ∀ s ∈ S, s ∈ err1Corners}

/-- Definitional equality for `err1SupportSet`. -/
theorem err1SupportSet_def :
    err1SupportSet = {S | S.Nonempty ∧ S.card ≤ 1000 ∧ ∀ s ∈ S, s ∈ err1Corners} := by
  rfl

/-- Membership characterization in `err1SupportSet`. -/
@[simp]
theorem mem_err1SupportSet_iff {S : Finset Err1Space} :
    S ∈ err1SupportSet ↔ S.Nonempty ∧ S.card ≤ 1000 ∧ ∀ s ∈ S, s ∈ err1Corners := by
  rfl

/-- Truncated distance loss $L(S, z) = \min(1, 4 \cdot \mathrm{dist}(z, S))$. -/
noncomputable def err1TestLoss (S : Finset Err1Space) (z : Err1Space) : ℝ :=
  min 1 (4 * Metric.infDist z (S : Set Err1Space))

/-- Definitional equality for `err1TestLoss`. -/
theorem err1TestLoss_def (S : Finset Err1Space) :
    err1TestLoss S = fun z ↦ min 1 (4 * Metric.infDist z (S : Set Err1Space)) := by
  rfl

/-- Evaluation of `err1TestLoss`. -/
@[simp]
theorem err1TestLoss_apply (S : Finset Err1Space) (z : Err1Space) :
    err1TestLoss S z = min 1 (4 * Metric.infDist z (S : Set Err1Space)) := by
  rfl

private lemma err1TestLoss_nonneg (S : Finset Err1Space) (z : Err1Space) :
    0 ≤ err1TestLoss S z := by
  simp only [err1TestLoss, le_min_iff]
  exact ⟨zero_le_one, mul_nonneg (by norm_num) Metric.infDist_nonneg⟩

private lemma err1TestLoss_le_one (S : Finset Err1Space) (z : Err1Space) :
    err1TestLoss S z ≤ 1 :=
  min_le_left _ _

private lemma err1TestLoss_continuous (S : Finset Err1Space) : Continuous (err1TestLoss S) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt (S : Set Err1Space)))

private lemma err1_infDist_lintegral_le {S : Finset Err1Space}
    {x : Fin 1000 → Err1Space} (hx_sub : ∀ i, x i ∈ S)
    {D'' : ProbabilityMeasure Err1Space} {r : ℝ≥0}
    (hW : TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure D''.toMeasure ≤ r) :
    ∫⁻ y, ENNReal.ofReal (Metric.infDist y (S : Set Err1Space))
        ∂(D'' : Measure Err1Space) ≤ r := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure D''.toMeasure <
      (r : ℝ≥0∞) + (ε : ℝ≥0∞) :=
    hW.trans_lt (ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.coe_ne_zero.mpr hε.ne'))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have hDn_null : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure Err1Space)
      (S : Set Err1Space)ᶜ = 0 := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply S.measurableSet.compl]
    have hsum :
        ∑ i : Fin 1000, ((S : Set Err1Space)ᶜ).indicator (1 : Err1Space → ℝ≥0∞) (x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hx_sub i]
    simp [hsum]
  have hae_fst : ∀ᵐ z ∂π, z.1 ∈ (S : Set Err1Space) := by
    rw [ae_iff]
    have hpre : {z : Err1Space × Err1Space | ¬ z.1 ∈ (S : Set Err1Space)} =
        Prod.fst ⁻¹' (S : Set Err1Space)ᶜ := rfl
    rw [hpre, ← Measure.fst_apply S.measurableSet.compl, hπ.fst_eq, hDn_null]
  have hmeas_inf : Measurable (fun y : Err1Space ↦
      ENNReal.ofReal (Metric.infDist y (S : Set Err1Space))) :=
    ENNReal.measurable_ofReal.comp (Metric.continuous_infDist_pt (S : Set Err1Space)).measurable
  have hsnd : ∫⁻ y, ENNReal.ofReal (Metric.infDist y (S : Set Err1Space))
      ∂(D'' : Measure Err1Space) =
      ∫⁻ z, ENNReal.ofReal (Metric.infDist z.2 (S : Set Err1Space)) ∂π := by
    rw [← hπ.snd_eq, Measure.snd, lintegral_map hmeas_inf measurable_snd]
  rw [hsnd]
  calc ∫⁻ z, ENNReal.ofReal (Metric.infDist z.2 (S : Set Err1Space)) ∂π
      ≤ ∫⁻ z, edist z.1 z.2 ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_fst] with z hz
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal
          ((Metric.infDist_le_dist_of_mem hz).trans_eq (dist_comm z.2 z.1))
    _ = eLpNorm (fun z : Err1Space × Err1Space ↦ edist z.1 z.2) 1 π := by
        rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
        simp only [eNorm_eq_self]
    _ ≤ (r : ℝ≥0∞) + (ε : ℝ≥0∞) := hπ_lt.le

private lemma err1_thickening_prob_ge {x : Fin 1000 → Err1Space}
    {D'' : ProbabilityMeasure Err1Space} {r : ℝ≥0} (hr : r ≤ 11 / 64)
    (hW : TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure D''.toMeasure ≤ r) :
    let S : Finset Err1Space := Finset.univ.image x
    let U : Set Err1Space := {y | Metric.infDist y (S : Set Err1Space) ≤ 7 / 32}
    (3 / 14 : ℝ) ≤ (D'' : Measure Err1Space).real U := by
  intro S U
  have hx_sub : ∀ i, x i ∈ S := fun i ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hU_meas : MeasurableSet U :=
    (Metric.continuous_infDist_pt (S : Set Err1Space)).measurable measurableSet_Iic
  have hint :
      ∫⁻ y, ENNReal.ofReal (Metric.infDist y (S : Set Err1Space)) ∂(D'' : Measure Err1Space) ≤
        ((11 / 64 : ℝ≥0) : ℝ≥0∞) :=
    (err1_infDist_lintegral_le hx_sub hW).trans (ENNReal.coe_le_coe.mpr hr)
  have hmarkov : ((7 / 32 : ℝ≥0) : ℝ≥0∞) * (D'' : Measure Err1Space) Uᶜ ≤
      ((11 / 64 : ℝ≥0) : ℝ≥0∞) := by
    have hsub : ((7 / 32 : ℝ≥0) : ℝ≥0∞) * (D'' : Measure Err1Space) Uᶜ ≤
        ∫⁻ y in Uᶜ, ENNReal.ofReal (Metric.infDist y (S : Set Err1Space))
          ∂(D'' : Measure Err1Space) := by
      rw [← setLIntegral_const Uᶜ ((7 / 32 : ℝ≥0) : ℝ≥0∞)]
      refine setLIntegral_mono' hU_meas.compl fun y hy ↦ ?_
      have hgt : (7 / 32 : ℝ) < Metric.infDist y (S : Set Err1Space) := by simpa [U] using hy
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hgt.le
    exact hsub.trans ((setLIntegral_le_lintegral _ _).trans hint)
  have hUc_real : (D'' : Measure Err1Space).real Uᶜ ≤ 11 / 14 := by
    have h732_ne0 : ((7 / 32 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
    have hle : (D'' : Measure Err1Space) Uᶜ ≤ ((11 / 14 : ℝ≥0) : ℝ≥0∞) := by
      have hmul : ((7 / 32 : ℝ≥0) : ℝ≥0∞) * (D'' : Measure Err1Space) Uᶜ ≤
          ((7 / 32 : ℝ≥0) : ℝ≥0∞) * ((11 / 14 : ℝ≥0) : ℝ≥0∞) := by
        refine hmarkov.trans_eq ?_
        rw [← ENNReal.coe_mul]
        congr 1
        norm_num
      exact (ENNReal.mul_le_mul_iff_right h732_ne0 ENNReal.coe_ne_top).mp hmul
    have hr' := ENNReal.toReal_mono ENNReal.coe_ne_top hle
    simpa [measureReal_def] using hr'
  have hsum : (D'' : Measure Err1Space).real U + (D'' : Measure Err1Space).real Uᶜ = 1 := by
    have htot := measure_add_measure_compl hU_meas (μ := (D'' : Measure Err1Space))
    rw [measure_univ] at htot
    have hreal := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
    simpa only [measureReal_def] using hreal
  linarith

private lemma err1_trueDist_U_le {x : Fin 1000 → Err1Space} (hx : ∀ i, x i ∈ err1Corners) :
    let S : Finset Err1Space := Finset.univ.image x
    let U : Set Err1Space := {y | Metric.infDist y (S : Set Err1Space) ≤ 7 / 32}
    (err1TrueDist : Measure Err1Space).real U ≤ 1000 * (1 / 2 : ℝ) ^ 100 := by
  intro S U
  have hS_ne : (S : Set Err1Space).Nonempty :=
    ⟨x 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ 0))⟩
  have hS_corners : ∀ s ∈ S, s ∈ err1Corners := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact hx i
  have hU_inter : U ∩ err1Corners ⊆ (S : Set Err1Space) := by
    rintro z ⟨hzU, hzc⟩
    by_contra hzS
    have hdist : ∀ s ∈ (S : Set Err1Space), (1 / 4 : ℝ) ≤ dist z s := fun s hs ↦ by
      have hne : z ≠ s := fun h ↦ hzS (h ▸ hs)
      exact (err1Corner_dist_of_ne hzc (hS_corners s (Finset.mem_coe.mp hs)) hne).ge
    have hinf : (1 / 4 : ℝ) ≤ Metric.infDist z (S : Set Err1Space) :=
      (Metric.le_infDist hS_ne).2 hdist
    have hz_le : Metric.infDist z (S : Set Err1Space) ≤ 7 / 32 := hzU
    linarith
  have hU_meas_le : (err1TrueDist : Measure Err1Space) U ≤
      ((1000 * (1 / 2 : ℝ≥0) ^ 100 : ℝ≥0) : ℝ≥0∞) := by
    calc (err1TrueDist : Measure Err1Space) U
        ≤ (err1TrueDist : Measure Err1Space) ((U ∩ err1Corners) ∪ err1Cornersᶜ) :=
          measure_mono fun z hz ↦ by
            by_cases hzc : z ∈ err1Corners
            · exact Or.inl ⟨hz, hzc⟩
            · exact Or.inr hzc
      _ ≤ (err1TrueDist : Measure Err1Space) (U ∩ err1Corners) +
            (err1TrueDist : Measure Err1Space) err1Cornersᶜ :=
          measure_union_le _ _
      _ = (err1TrueDist : Measure Err1Space) (U ∩ err1Corners) := by
          rw [err1TrueDist_corners_compl, add_zero]
      _ ≤ (err1TrueDist : Measure Err1Space) (S : Set Err1Space) := measure_mono hU_inter
      _ ≤ ((1000 * (1 / 2 : ℝ≥0) ^ 100 : ℝ≥0) : ℝ≥0∞) :=
          err1TrueDist_finset_le (Finset.card_image_le.trans_eq (Fintype.card_fin 1000))
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top hU_meas_le
  simpa [measureReal_def] using hreal

private lemma err1_not_mem_ambiguitySet_of_corners {x : Fin 1000 → Err1Space}
    (hx : ∀ i, x i ∈ err1Corners) :
    err1TrueDist ∉ ambiguitySet 1 (5 / 32) (1 / 100)
      (TauCeti.Probability.empiricalMeasureOfFintype x) := by
  intro hmem
  rw [mem_ambiguitySet_iff] at hmem
  obtain ⟨D'', hW, hK⟩ := hmem
  let S : Finset Err1Space := Finset.univ.image x
  let U : Set Err1Space := {y | Metric.infDist y (S : Set Err1Space) ≤ 7 / 32}
  have hU_meas : MeasurableSet U :=
    (Metric.continuous_infDist_pt (S : Set Err1Space)).measurable measurableSet_Iic
  have hD''_U : (3 / 14 : ℝ) ≤ (D'' : Measure Err1Space).real U :=
    err1_thickening_prob_ge (by exact_mod_cast (by norm_num : (5 / 32 : ℝ) ≤ 11 / 64)) hW
  have hD_U : (err1TrueDist : Measure Err1Space).real U ≤ 1000 * (1 / 2 : ℝ) ^ 100 :=
    err1_trueDist_U_le hx
  have hdiff : (1 / 5 : ℝ) ≤ (D'' : Measure Err1Space).real U -
      (err1TrueDist : Measure Err1Space).real U := by
    have hpow : (1000 : ℝ) * (1 / 2 : ℝ) ^ 100 < 1 / 1000 := by norm_num
    linarith
  have hpinsker := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := (D'' : Measure Err1Space))
    (ν := (err1TrueDist : Measure Err1Space)) hU_meas).trans hK
  have hsq : ENNReal.ofReal (2 * (1 / 5 : ℝ) ^ 2) ≤ ((1 / 100 : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpinsker
    nlinarith
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top hsq
  norm_num at hreal

private lemma err1_srWdroLoss_lt_true_integral {x : Fin 1000 → Err1Space}
    (hx : ∀ i, x i ∈ err1Corners) {r : ℝ≥0} (hr : r ≤ 11 / 64) :
    let S : Finset Err1Space := Finset.univ.image x
    S ∈ err1SupportSet ∧
      srWdroLoss 1 r (1 / 100) (err1TestLoss S)
          (TauCeti.Probability.empiricalMeasureOfFintype x) <
        ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) := by
  intro S
  have hS_ne : S.Nonempty := ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_univ 0)⟩
  have hS_card : S.card ≤ 1000 := Finset.card_image_le.trans_eq (Fintype.card_fin 1000)
  have hS_corners : ∀ s ∈ S, s ∈ err1Corners := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact hx i
  refine ⟨⟨hS_ne, hS_card, hS_corners⟩, ?_⟩
  let U : Set Err1Space := {y | Metric.infDist y (S : Set Err1Space) ≤ 7 / 32}
  have hU_meas : MeasurableSet U :=
    (Metric.continuous_infDist_pt (S : Set Err1Space)).measurable measurableSet_Iic
  have hne_amb : (ambiguitySet 1 r (1 / 100)
      (TauCeti.Probability.empiricalMeasureOfFintype x)).Nonempty :=
    ambiguitySet_nonempty measurable_edist _ _ _ _
  have hsr_le : srWdroLoss 1 r (1 / 100) (err1TestLoss S)
      (TauCeti.Probability.empiricalMeasureOfFintype x) ≤ 55 / 56 := by
    refine srWdroLoss_le hne_amb fun D' hD' ↦ ?_
    obtain ⟨D'', hW, hK⟩ := (mem_ambiguitySet_iff).1 hD'
    have hD''_U : (3 / 14 : ℝ) ≤ (D'' : Measure Err1Space).real U :=
      err1_thickening_prob_ge hr hW
    have hpinsker := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := (D'' : Measure Err1Space))
      (ν := (D' : Measure Err1Space)) hU_meas).trans hK
    have hdiff_le : (D'' : Measure Err1Space).real U - (D' : Measure Err1Space).real U ≤
        1 / 14 := by
      have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top hpinsker
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at hreal
      have hsq : ((D'' : Measure Err1Space).real U - (D' : Measure Err1Space).real U) ^ 2 ≤
          (1 / 14 : ℝ) ^ 2 := by
        norm_num at hreal ⊢
        linarith
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hD'_U : (1 / 7 : ℝ) ≤ (D' : Measure Err1Space).real U := by linarith
    let g : Err1Space → ℝ := fun z ↦ if z ∈ U then 7 / 8 else 1
    have hg_meas : Measurable g := Measurable.ite hU_meas measurable_const measurable_const
    have hg_int : Integrable g (D' : Measure Err1Space) :=
      Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable (.of_forall fun z ↦ by
        dsimp [g]; split_ifs <;> norm_num)
    have hf_int : Integrable (err1TestLoss S) (D' : Measure Err1Space) :=
      (err1TestLoss_continuous S).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ z, err1TestLoss S z ≤ g z := fun z ↦ by
      dsimp [g, err1TestLoss]
      split_ifs with hz
      · have hz_le : 4 * Metric.infDist z (S : Set Err1Space) ≤ 7 / 8 := by
          have hz' : Metric.infDist z (S : Set Err1Space) ≤ 7 / 32 := hz
          linarith
        exact (min_le_right _ _).trans hz_le
      · exact min_le_left _ _
    have hg_val : ∫ z, g z ∂(D' : Measure Err1Space) =
        1 - (1 / 8 : ℝ) * (D' : Measure Err1Space).real U := by
      have hsplit : g = fun z ↦ (1 : ℝ) - U.indicator (fun _ ↦ (1 / 8 : ℝ)) z := by
        ext z
        by_cases hz : z ∈ U
        · simp [g, hz]; norm_num
        · simp [g, hz]
      rw [hsplit, integral_sub (integrable_const 1) ((integrable_const _).indicator hU_meas),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_indicator hU_meas, setIntegral_const, smul_eq_mul, mul_comm]
    calc ∫ z, err1TestLoss S z ∂(D' : Measure Err1Space)
        ≤ ∫ z, g z ∂(D' : Measure Err1Space) := integral_mono hf_int hg_int hpt
      _ = 1 - (1 / 8 : ℝ) * (D' : Measure Err1Space).real U := hg_val
      _ ≤ 1 - (1 / 8 : ℝ) * (1 / 7 : ℝ) := by linarith
      _ = 55 / 56 := by norm_num
  have hf_int_D : Integrable (err1TestLoss S) (err1TrueDist : Measure Err1Space) :=
    (err1TestLoss_continuous S).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let A : Set Err1Space := err1Corners \ (S : Set Err1Space)
  have hA_meas : MeasurableSet A := err1Corners_measurableSet.diff S.measurableSet
  have hA_val : ∀ z ∈ A, err1TestLoss S z = 1 := fun z ⟨hzc, hzS⟩ ↦ by
    have hdist : ∀ s ∈ (S : Set Err1Space), (1 / 4 : ℝ) ≤ dist z s := fun s hs ↦ by
      have hne : z ≠ s := fun h ↦ hzS (h ▸ hs)
      exact (err1Corner_dist_of_ne hzc (hS_corners s (Finset.mem_coe.mp hs)) hne).ge
    have hinf : (1 / 4 : ℝ) ≤ Metric.infDist z (S : Set Err1Space) :=
      (Metric.le_infDist (Finset.coe_nonempty.mpr hS_ne)).2 hdist
    simp only [err1TestLoss, min_eq_left (by linarith : (1 : ℝ) ≤ 4 * Metric.infDist z S)]
  have hA_real : 1 - 1000 * (1 / 2 : ℝ) ^ 100 ≤ (err1TrueDist : Measure Err1Space).real A := by
    have hS_real : (err1TrueDist : Measure Err1Space).real (S : Set Err1Space) ≤
        1000 * (1 / 2 : ℝ) ^ 100 := by
      have hle := ENNReal.toReal_mono ENNReal.coe_ne_top (err1TrueDist_finset_le hS_card)
      simpa [measureReal_def] using hle
    have hcompl : (err1TrueDist : Measure Err1Space).real err1Corners = 1 := by
      simp [measureReal_def, err1TrueDist_corners]
    have hsub_meas :
        (err1TrueDist : Measure Err1Space) err1Corners ≤
          (err1TrueDist : Measure Err1Space) A +
            (err1TrueDist : Measure Err1Space) (S : Set Err1Space) :=
      (measure_mono fun z hz ↦ by
        by_cases h : z ∈ (S : Set Err1Space)
        · exact Or.inr h
        · exact Or.inl ⟨hz, h⟩).trans (measure_union_le _ _)
    have hsub_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) hsub_meas
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsub_real
    simp only [← measureReal_def] at hsub_real
    linarith
  have hint_D : 1 - 1000 * (1 / 2 : ℝ) ^ 100 ≤
      ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) := by
    calc 1 - 1000 * (1 / 2 : ℝ) ^ 100
        ≤ (err1TrueDist : Measure Err1Space).real A := hA_real
      _ = ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z ∂(err1TrueDist : Measure Err1Space) := by
          rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) := by
          refine integral_mono ((integrable_const 1).indicator hA_meas) hf_int_D fun z ↦ ?_
          by_cases hz : z ∈ A
          · rw [Set.indicator_of_mem hz, hA_val z hz]
          · rw [Set.indicator_of_notMem hz]
            exact err1TestLoss_nonneg S z
  have h56 : (55 / 56 : ℝ) < 1 - 1000 * (1 / 2 : ℝ) ^ 100 := by norm_num
  linarith

private lemma err1SampleLaw_ae_corners :
    ∀ᵐ ω ∂(err1SampleLaw : Measure (Fin 1000 → Err1Space)),
      ∀ i : Fin 1000, ω i ∈ err1Corners := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hpre : {ω : Fin 1000 → Err1Space | ¬ ω i ∈ err1Corners} =
      Function.eval i ⁻¹' err1Cornersᶜ := rfl
  change (Measure.pi fun _ : Fin 1000 ↦ (err1TrueDist : Measure Err1Space))
    {ω | ¬ ω i ∈ err1Corners} = 0
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) err1Corners_measurableSet.compl,
    (measurePreserving_eval _ i).map_eq, err1TrueDist_corners_compl]

/-- Counterexample to the finite-sample ambiguity-set inclusion probability bound with
$(4 / \delta)^{m(\mathcal{Z}, \delta)}$: for $p = 1$, $\varepsilon = 5 / 32$, $\gamma = 1 / 100$,
and $n = 1000$, the event $\mathcal{D} \in \mathcal{U}(\mathcal{D}_n)$ has probability $0$ while
the claimed bound exceeds $31 / 32$. -/
theorem err1_lemma17_counterexample :
    (err1SampleLaw : Measure (Fin 1000 → Err1Space)).real
        {x | err1TrueDist ∈ ambiguitySet 1 (5 / 32) (1 / 100)
          (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 ∧
      (31 / 32 : ℝ) <
        1 - Real.exp (-((1 / 100 : ℝ) * (1000 : ℕ))) *
          (4 / ((5 / 32 : ℝ) / (Metric.diam (Set.univ : Set Err1Space) + 1)) ^ (1 : ℝ)) ^
            (Metric.coveringNumber (1 / 8 : ℝ≥0) (Set.univ : Set Err1Space)).toNat := by
  refine ⟨?_, err1_claimed_rhs_gt⟩
  have hnull : (err1SampleLaw : Measure (Fin 1000 → Err1Space))
      {x | err1TrueDist ∈ ambiguitySet 1 (5 / 32) (1 / 100)
        (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp err1SampleLaw_ae_corners)
    intro hall
    exact err1_not_mem_ambiguitySet_of_corners hall hx
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Counterexample to the literal finite-sample generalization certificate with
$(4 / \delta)^{m(\mathcal{Z}, \delta)}$ on `Err1Space`: the certificate holds with probability
$0$ while the claimed bound exceeds $31 / 32$. -/
theorem err1_thm3_counterexample :
    (err1SampleLaw : Measure (Fin 1000 → Err1Space)).real
        {x | ∀ S ∈ err1SupportSet,
          ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) ≤
            srWdroLoss 1 (5 / 32) (1 / 100) (err1TestLoss S)
              (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 ∧
      (31 / 32 : ℝ) <
        1 - Real.exp (-((1 / 100 : ℝ) * (1000 : ℕ))) *
          (4 / ((5 / 32 : ℝ) / (Metric.diam (Set.univ : Set Err1Space) + 1)) ^ (1 : ℝ)) ^
            (Metric.coveringNumber (1 / 8 : ℝ≥0) (Set.univ : Set Err1Space)).toNat := by
  refine ⟨?_, err1_claimed_rhs_gt⟩
  have hnull : (err1SampleLaw : Measure (Fin 1000 → Err1Space))
      {x | ∀ S ∈ err1SupportSet,
        ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) ≤
          srWdroLoss 1 (5 / 32) (1 / 100) (err1TestLoss S)
            (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp err1SampleLaw_ae_corners)
    intro hall
    obtain ⟨hS_mem, hlt⟩ := err1_srWdroLoss_lt_true_integral hall (r := (5 / 32 : ℝ≥0))
      (by exact_mod_cast (by norm_num : (5 / 32 : ℝ) ≤ 11 / 64))
    exact hlt.not_ge (hx _ hS_mem)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Counterexample to the literal adversarial robustness certificate with
$(4 / \delta)^{m(\mathcal{Z}, \delta)}$: taking $\varepsilon_{\mathrm{adv}} = 1 / 64 > 0$ and
$\sigma = 5 / 32 > 0$, the certificate holds with probability $0$ while the claimed bound exceeds
$31 / 32$. -/
theorem err1_thm5_counterexample :
    (err1SampleLaw : Measure (Fin 1000 → Err1Space)).real
        {x | ∀ S ∈ err1SupportSet,
          ∫ z, advLoss (1 / 64) (err1TestLoss S) z ∂(err1TrueDist : Measure Err1Space) ≤
            srWdroLoss 1 (1 / 64 + 5 / 32) (1 / 100) (err1TestLoss S)
              (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 ∧
      (31 / 32 : ℝ) <
        1 - Real.exp (-((1 / 100 : ℝ) * (1000 : ℕ))) *
          (4 / ((5 / 32 : ℝ) / (Metric.diam (Set.univ : Set Err1Space) + 1)) ^ (1 : ℝ)) ^
            (Metric.coveringNumber (1 / 8 : ℝ≥0) (Set.univ : Set Err1Space)).toNat := by
  refine ⟨?_, err1_claimed_rhs_gt⟩
  have hnull : (err1SampleLaw : Measure (Fin 1000 → Err1Space))
      {x | ∀ S ∈ err1SupportSet,
        ∫ z, advLoss (1 / 64) (err1TestLoss S) z ∂(err1TrueDist : Measure Err1Space) ≤
          srWdroLoss 1 (1 / 64 + 5 / 32) (1 / 100) (err1TestLoss S)
            (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp err1SampleLaw_ae_corners)
    intro hall
    obtain ⟨hS_mem, hlt⟩ := err1_srWdroLoss_lt_true_integral hall (r := (1 / 64 + 5 / 32 : ℝ≥0))
      (by exact_mod_cast (by norm_num : (1 / 64 + 5 / 32 : ℝ) ≤ 11 / 64))
    let S : Finset Err1Space := Finset.univ.image x
    have hf_int : Integrable (err1TestLoss S) (err1TrueDist : Measure Err1Space) :=
      (err1TestLoss_continuous S).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let g : Err1Space → ℝ := advLoss (1 / 64) (err1TestLoss S)
    have hadv_meas : Measurable (err1Corners.indicator g) := by
      intro t ht
      have hpre : (err1Corners.indicator g) ⁻¹' t =
          (err1Corners ∩ g ⁻¹' t) ∪ (err1Cornersᶜ ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' t) := by
        ext z
        by_cases hz : z ∈ err1Corners <;> simp [hz]
      rw [hpre]
      exact (err1Corners_finite.subset inter_subset_left).measurableSet.union
        (err1Corners_measurableSet.compl.inter (measurable_const ht))
    have hg_bounds : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z ↦ by
      refine ⟨?_, advLoss_le fun w _ ↦ err1TestLoss_le_one S w⟩
      exact (err1TestLoss_nonneg S z).trans
        (le_advLoss ⟨1, by rintro _ ⟨w, -, rfl⟩; exact err1TestLoss_le_one S w⟩
          (mem_closedBall_self (by norm_num)))
    have hind_int : Integrable (err1Corners.indicator g) (err1TrueDist : Measure Err1Space) :=
      Integrable.of_mem_Icc 0 1 hadv_meas.aemeasurable (.of_forall fun z ↦ by
        by_cases hz : z ∈ err1Corners
        · simp [hz, hg_bounds z]
        · simp [hz])
    have hae_eq : err1Corners.indicator g =ᵐ[(err1TrueDist : Measure Err1Space)] g := by
      filter_upwards [ae_iff.mpr err1TrueDist_corners_compl] with z hz
      simp [hz]
    have hadv_int : Integrable g (err1TrueDist : Measure Err1Space) := hind_int.congr hae_eq
    have hmono : ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) ≤
        ∫ z, g z ∂(err1TrueDist : Measure Err1Space) := by
      refine integral_mono hf_int hadv_int fun z ↦
        le_advLoss ?_ (mem_closedBall_self (by norm_num))
      exact ⟨1, by rintro _ ⟨w, -, rfl⟩; exact err1TestLoss_le_one S w⟩
    exact (hlt.trans_le hmono).not_ge (hx S hS_mem)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Counterexample to the literal distribution-shift certificate with
$(4 / \delta)^{m(\mathcal{Z}, \delta)}$: taking $\mathcal{D}_{\mathrm{test}} = \mathcal{D}$
gives $\mathrm{LP}_{1/64}(\mathcal{D}, \mathcal{D}_{\mathrm{test}}) = 0$, while the certificate
fails with probability $1$ and the claimed bound exceeds $31 / 32$. -/
theorem err1_thm18_counterexample :
    lpShiftDiscrepancy (1 / 64) (err1TrueDist : Measure Err1Space)
        (err1TrueDist : Measure Err1Space) = 0 ∧
      (err1SampleLaw : Measure (Fin 1000 → Err1Space)).real
          {x | ∀ S ∈ err1SupportSet,
            ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) ≤
              srWdroLoss 1 (1 / 64 + 5 / 32) (1 / 100) (err1TestLoss S)
                (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 ∧
      (31 / 32 : ℝ) <
        1 - Real.exp (-((1 / 100 : ℝ) * (1000 : ℕ))) *
          (4 / ((5 / 32 : ℝ) / (Metric.diam (Set.univ : Set Err1Space) + 1)) ^ (1 : ℝ)) ^
            (Metric.coveringNumber (1 / 8 : ℝ≥0) (Set.univ : Set Err1Space)).toNat := by
  refine ⟨?_, ?_, err1_claimed_rhs_gt⟩
  · rw [lpShiftDiscrepancy_eq_zero_iff_exists_coupling]
    refine ⟨TauCeti.graphPlan id (err1TrueDist : Measure Err1Space),
      TauCeti.isCoupling_graphPlan_id _, ?_⟩
    rw [TauCeti.graphPlan_def, ae_iff]
    have hm : Measurable (fun z : Err1Space ↦ (z, id z)) :=
      measurable_id.prodMk measurable_id
    have hopen : IsOpen {w : Err1Space × Err1Space | ¬ dist w.1 w.2 ≤ ((1 / 64 : ℝ≥0) : ℝ)} := by
      simpa only [not_le] using isOpen_lt (continuous_const (y := ((1 / 64 : ℝ≥0) : ℝ)))
        continuous_dist
    rw [Measure.map_apply hm hopen.measurableSet]
    have hpre : (fun z : Err1Space ↦ (z, id z)) ⁻¹'
        {w : Err1Space × Err1Space | ¬ dist w.1 w.2 ≤ ((1 / 64 : ℝ≥0) : ℝ)} = ∅ := by
      ext z
      simp
    rw [hpre, measure_empty]
  · have hnull : (err1SampleLaw : Measure (Fin 1000 → Err1Space))
        {x | ∀ S ∈ err1SupportSet,
          ∫ z, err1TestLoss S z ∂(err1TrueDist : Measure Err1Space) ≤
            srWdroLoss 1 (1 / 64 + 5 / 32) (1 / 100) (err1TestLoss S)
              (TauCeti.Probability.empiricalMeasureOfFintype x)} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp err1SampleLaw_ae_corners)
      intro hall
      obtain ⟨hS_mem, hlt⟩ := err1_srWdroLoss_lt_true_integral hall (r := (1 / 64 + 5 / 32 : ℝ≥0))
        (by exact_mod_cast (by norm_num : (1 / 64 + 5 / 32 : ℝ) ≤ 11 / 64))
      exact hlt.not_ge (hx _ hS_mem)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]

end Erratum1

section Erratum2

/-- Exponential loss on $\Theta_0 = \mathbb{R}$ and a singleton data space, satisfying
`LossAssumption` and convexity without compactness of $\Theta_0$. -/
noncomputable def err2Loss (θ : ℝ) (_ : Set.Icc (0 : ℝ) 0) : ℝ := Real.exp (-θ)

/-- Definitional equality for `err2Loss`. -/
theorem err2Loss_def : err2Loss = fun (θ : ℝ) (_ : Set.Icc (0 : ℝ) 0) ↦ Real.exp (-θ) := by
  rfl

/-- Evaluation of `err2Loss`. -/
@[simp]
theorem err2Loss_apply (θ : ℝ) (z : Set.Icc (0 : ℝ) 0) : err2Loss θ z = Real.exp (-θ) := by
  rfl

/-- `err2Loss` satisfies `LossAssumption` on $\Theta_0 = \mathbb{R}$ for $p = 1$, and is convex in
$\theta$ on the convex set $\mathbb{R}$. -/
theorem err2_lossAssumption :
    LossAssumption (Set.univ : Set ℝ) 1 err2Loss ∧
      Convex ℝ (Set.univ : Set ℝ) ∧
      ∀ z : Set.Icc (0 : ℝ) 0, ConvexOn ℝ Set.univ (fun θ ↦ err2Loss θ z) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, convex_univ, ?_⟩
  · intro θ _ _
    exact (Real.exp_pos (-θ)).le
  · intro θ _
    exact continuous_const.upperSemicontinuous
  · intro _
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.lowerSemicontinuousOn
  · intro θ _
    refine ⟨Real.exp (-θ), Real.exp_pos (-θ), ⟨0, by simp⟩, 1 / 2, by norm_num, by norm_num, ?_⟩
    intro z
    have hz : z = ⟨0, by simp⟩ := Subsingleton.elim _ _
    subst hz
    simp
  · intro _
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa [smul_eq_mul, add_comm (-(b * y)), neg_add, mul_neg] using
      convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab

/-- Without compactness of $\Theta_0$, `srWdroLoss` has no minimizer over $\Theta_0 = \mathbb{R}$.
-/
theorem err2_not_exists_min_srWdroLoss :
    ¬ ∃ θ : ℝ, IsMinOn
      (fun θ ↦ srWdroLoss 1 0 1 (err2Loss θ) (diracProba ⟨0, by simp⟩)) Set.univ θ := by
  have hval : ∀ θ : ℝ,
      srWdroLoss 1 0 1 (err2Loss θ) (diracProba ⟨0, by simp⟩) = Real.exp (-θ) := by
    intro θ
    have hne :
        (ambiguitySet (Z := Set.Icc (0 : ℝ) 0) 1 0 1 (diracProba ⟨0, by simp⟩)).Nonempty :=
      ambiguitySet_nonempty measurable_edist _ _ _ _
    refine le_antisymm ?_ ?_
    · refine srWdroLoss_le hne fun D' _ ↦ ?_
      simp
    · obtain ⟨D', hD'⟩ := hne
      have hbdd : BddAbove ((fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 0) ↦
          ∫ z, err2Loss θ z ∂(μ : Measure _)) ''
            ambiguitySet 1 0 1 (diracProba ⟨0, by simp⟩)) :=
        ⟨Real.exp (-θ), by rintro _ ⟨μ, -, rfl⟩; simp⟩
      have hle := integral_le_srWdroLoss hbdd hD'
      simpa using hle
  rintro ⟨θ, hmin⟩
  have hle : srWdroLoss 1 0 1 (err2Loss θ) (diracProba ⟨0, by simp⟩) ≤
      srWdroLoss 1 0 1 (err2Loss (θ + 1)) (diracProba ⟨0, by simp⟩) := hmin (mem_univ (θ + 1))
  rw [hval θ, hval (θ + 1), Real.exp_le_exp] at hle
  linarith

/-- Without compactness of $\Theta_0$, no zero-sum Nash equilibrium exists even under convexity
and `LossAssumption`. -/
theorem err2_not_exists_nash :
    ¬ ∃ (θ : ℝ) (D' : ProbabilityMeasure (Set.Icc (0 : ℝ) 0)),
      IsZeroSumNashEquilibriumOn Set.univ
        (ambiguitySet 1 0 1 (diracProba ⟨0, by simp⟩))
        (fun θ D' ↦ ∫ z, err2Loss θ z ∂(D' : Measure (Set.Icc (0 : ℝ) 0))) θ D' := by
  rintro ⟨θ, D', hne⟩
  rw [isZeroSumNashEquilibriumOn_iff_isSaddlePointOn] at hne
  have hle := hne.2.2 (θ + 1) (mem_univ _) D' hne.2.1
  simp [Real.exp_le_exp] at hle
  linarith

end Erratum2

section Erratum3

/-- Reference distribution $\mathcal{D}' = \delta_{\mathrm{false}}$ on `Bool` for Erratum 3. -/
noncomputable def err3D' : ProbabilityMeasure Bool := diracProba false

/-- Definitional equality for `err3D'`. -/
theorem err3D'_def : err3D' = diracProba false := by
  rfl

/-- Indicator loss $L(\mathrm{true}) = 1$, $L(\mathrm{false}) = 0$ on `Bool`. -/
def err3Loss : Bool → ℝ := fun b ↦ if b then 1 else 0

/-- Definitional equality for `err3Loss`. -/
theorem err3Loss_def : err3Loss = fun b ↦ if b then 1 else 0 := by
  rfl

/-- Evaluation of `err3Loss`. -/
@[simp]
theorem err3Loss_apply (b : Bool) : err3Loss b = if b then 1 else 0 := by
  rfl

/-- KL radius $\gamma = \log 2 > 0$ for Erratum 3. -/
noncomputable def err3Gamma : ℝ≥0 := ⟨Real.log 2, Real.log_nonneg one_le_two⟩

/-- Definitional equality for `err3Gamma`. -/
theorem err3Gamma_def : err3Gamma = ⟨Real.log 2, Real.log_nonneg one_le_two⟩ := by
  rfl

/-- The KL radius $\gamma = \log 2$ is strictly positive. -/
theorem err3_gamma_pos : 0 < err3Gamma := Real.log_pos one_lt_two

/-- The literal KL-dual LHS integrating against the reference distribution $\mathcal{D}'$
evaluates to $0$. -/
theorem err3_literal_lhs_eq_zero :
    (⨆ Q ∈ klBall err3Gamma err3D',
      ((∫ z, err3Loss z ∂(err3D' : Measure Bool) : ℝ) : EReal)) = 0 := by
  have hint : ∫ z, err3Loss z ∂(err3D' : Measure Bool) = 0 := by
    rw [show (err3D' : Measure Bool) = Measure.dirac false from rfl, integral_dirac]
    simp
  simp_rw [hint]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun _ _ ↦ le_rfl
  · exact le_iSup₂_of_le err3D' (self_mem_klBall _ _) le_rfl

/-- The KL dual objective infimum equals $1 / 2$ for `err3D'`, `err3Loss`, and
$\gamma = \log 2$. -/
theorem err3_rhs_eq_half :
    (⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, err3Loss z ≤ η),
      klDualObj err3Gamma err3Loss err3D' β η) = ((1 / 2 : ℝ) : EReal) := by
  let lhs : EReal :=
    ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, err3Loss z ≤ η),
      klDualObj err3Gamma err3Loss err3D' β η
  have hlb : ((1 / 2 : ℝ) : EReal) ≤ lhs := by
    refine le_iInf₂ fun β hβ ↦ le_iInf₂ fun η hη ↦ ?_
    have h1η : 1 ≤ η := by simpa [err3Loss] using hη true
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · rw [klDualObj_zero, EReal.coe_le_coe_iff]
      linarith
    · by_cases hlt1 : 1 < η
      · have hmargin : ∃ τ > 0, ∀ z, err3Loss z + τ ≤ η := by
          refine ⟨η - 1, sub_pos.2 hlt1, fun z ↦ ?_⟩
          cases z
          · simp [err3Loss]
          · simp [err3Loss]
        rw [klDualObj_of_pos_margin hβ_pos.ne' hmargin, EReal.coe_le_coe_iff]
        have hint : ∫ z, β * Real.log (β / (η - err3Loss z)) ∂(err3D' : Measure Bool) =
            β * Real.log (β / η) := by
          rw [show (err3D' : Measure Bool) = Measure.dirac false from rfl, integral_dirac]
          simp [err3Loss]
        rw [hint]
        have hη0 : 0 < η := by linarith
        have hu : 0 < η / (2 * β) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hu
        have hlog_eq : Real.log (η / (2 * β)) = -(Real.log (β / η) + Real.log 2) := by
          rw [Real.log_div hη0.ne' (by positivity), Real.log_mul (by norm_num) hβ_pos.ne',
            Real.log_div hβ_pos.ne' hη0.ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlog) hβ_pos.le
        have hcancel : β * -(η / (2 * β) - 1) = β - η / 2 := by
          field_simp
          ring
        rw [hcancel] at hmul
        have hgam : (err3Gamma : ℝ) = Real.log 2 := rfl
        rw [hgam]
        linarith
      · have hnotlt : ¬ ∀ z, err3Loss z < η := by
          intro h
          have := h true
          simp [err3Loss] at this
          linarith
        rw [klDualObj_of_not_forall_lt hβ_pos.ne' hnotlt]
        exact le_top
  have hub_one : lhs ≤ ((1 : ℝ) : EReal) :=
    iInf₂_le_of_le 0 le_rfl (iInf₂_le_of_le 1 (fun z ↦ by cases z <;> simp [err3Loss]) (by simp))
  have hlhs_ne_bot : lhs ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlb
  have hlhs_ne_top : lhs ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hub_one
  have hub_real : lhs.toReal ≤ 1 / 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := 1 + 2 * ε
    let β : ℝ := η / 2
    have hη1 : 1 < η := by dsimp [η]; linarith
    have hβ0 : 0 < β := by dsimp [β, η]; linarith
    have hmargin : ∃ τ > 0, ∀ z, err3Loss z + τ ≤ η := by
      refine ⟨2 * ε, by positivity, fun z ↦ ?_⟩
      cases z
      · simp [err3Loss, η]
      · simp [err3Loss, η]
    have hle : lhs ≤ klDualObj err3Gamma err3Loss err3D' β η :=
      iInf₂_le_of_le β hβ0.le
        (iInf₂_le_of_le η (fun z ↦ by cases z <;> simp [err3Loss, η] <;> linarith) le_rfl)
    rw [klDualObj_of_pos_margin hβ0.ne' hmargin] at hle
    have hint : ∫ z, β * Real.log (β / (η - err3Loss z)) ∂(err3D' : Measure Bool) =
        β * Real.log (1 / 2) := by
      rw [show (err3D' : Measure Bool) = Measure.dirac false from rfl, integral_dirac]
      simp only [err3Loss, Bool.false_eq_true, ↓reduceIte, sub_zero]
      congr 2
      dsimp [β]
      field_simp
    rw [hint, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hle
    have hgam : (err3Gamma : ℝ) = Real.log 2 := rfl
    have hval : β * -Real.log 2 + ((err3Gamma : ℝ) - 1) * β + η = 1 / 2 + ε := by
      rw [hgam]
      dsimp [β, η]
      ring
    rw [hval, ← EReal.coe_toReal hlhs_ne_top hlhs_ne_bot, EReal.coe_le_coe_iff] at hle
    exact hle
  refine le_antisymm ?_ hlb
  change lhs ≤ ((1 / 2 : ℝ) : EReal)
  rw [← EReal.coe_toReal hlhs_ne_top hlhs_ne_bot, EReal.coe_le_coe_iff]
  exact hub_real

/-- Counterexample to the literal KL-dual identity when the supremum LHS integrates against the
reference distribution $\mathcal{D}'$ rather than $\mathcal{Q}$. -/
theorem err3_literal_kl_dual_ne :
    (⨆ Q ∈ klBall err3Gamma err3D',
      ((∫ z, err3Loss z ∂(err3D' : Measure Bool) : ℝ) : EReal)) ≠
      ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, err3Loss z ≤ η),
        klDualObj err3Gamma err3Loss err3D' β η := by
  rw [err3_literal_lhs_eq_zero, err3_rhs_eq_half]
  intro h
  have h' : (0 : ℝ) = 1 / 2 := EReal.coe_eq_coe_iff.mp h
  norm_num at h'

end Erratum3

end Papers.arxiv_2503_04315
