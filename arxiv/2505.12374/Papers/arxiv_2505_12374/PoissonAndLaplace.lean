module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut H. Pitters, "Levy's second arcsine
   law via the ballot theorem", arXiv:2505.12374, https://arxiv.org/abs/2505.12374. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_12374.Defs
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Marked Poisson Thinning and Asymmetric Laplace Increments (`arXiv:2505.12374`)

This module formalizes the first part of the Second Step (`main2.tex:123-152`) and Remark 6
(`main2.tex:178-184`) of Helmut H. Pitters, *Lévy's second arcsine law via the ballot theorem*
(`arXiv:2505.12374`):

1. **Marked Poisson Process Thinning & Arrival-Order Combinatorics**
   (`main2.tex:123-127, 140-152`):
   disjoint mark restrictions $\Pi'$ (mark $+1$) and $\Pi''$ (mark $-1$) of a Poisson random
   measure on $X \times \mathbb{Z}$ are independent Poisson random measures (with equal unit
   intensity $\mu$ when the underlying intensity is $(2 \mu) \otimes (\frac{1}{2}\delta_1 +
   \frac{1}{2}\delta_{-1})$), and the prefix sum $S_k = \sum_{j < k} Y_j$ of a $\{-1, 1\}$-valued
   mark sequence satisfies $0 \le S_k$ if and only if $k \le 2 \cdot \mathrm{blackBallCount}(Y, k)$,
   forcing $w \le m - 1$ whenever $\tau_m = m + w$ and $S_{m+w-1} \ge 0$.
2. **Laplace & Asymmetric Laplace Representation of Sampled Brownian Increments**
   (`\eqref{eq:laplace_representation}`, `main2.tex:129-136, 179`):
   characteristic-function identification of the Gaussian-exponential mixture
   $B^{(\mu)}_{T'_1} =_d \sqrt{T'_1} B_1 + \mu T'_1$ with the asymmetric Laplace distribution
   `driftedIncrementMeasure μ` and with $(\kappa^{-1} T'_1 - \kappa T''_1) / \sqrt{2}$ (with
   $\sqrt{2} B_{T'_1} \sim \mathrm{Laplace}(0, 1)$ at $\mu = 0$), extended to $m$ increments of a
   pre-Brownian motion with drift $\mu$ and reducing persistence to the two-Poisson exponential
   clock race (`integral_prob_driftedBrownianMotion_pos_eq_expMeasure_prod`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12374

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-! ### Section 1: Marked Poisson Process Thinning & Arrival-Order Combinatorics -/

/-- The mark subset $X \times \{1\} \subseteq X \times \mathbb{Z}$ of positive Rademacher marks
(black balls, `main2.tex:125, 140`). -/
def posMarkSet (X : Type*) : Set (X × ℤ) :=
  Set.univ ×ˢ {(1 : ℤ)}

/-- The mark subset $X \times \{-1\} \subseteq X \times \mathbb{Z}$ of negative Rademacher marks
(white balls, `main2.tex:125, 140`). -/
def negMarkSet (X : Type*) : Set (X × ℤ) :=
  Set.univ ×ˢ {(-1 : ℤ)}

theorem measurableSet_posMarkSet : MeasurableSet (posMarkSet X) :=
  MeasurableSet.univ.prod (measurableSet_singleton (1 : ℤ))

theorem measurableSet_negMarkSet : MeasurableSet (negMarkSet X) :=
  MeasurableSet.univ.prod (measurableSet_singleton (-1 : ℤ))

omit [MeasurableSpace X] in
theorem disjoint_posMarkSet_negMarkSet : Disjoint (posMarkSet X) (negMarkSet X) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext ⟨x, z⟩
  simp only [Set.mem_inter_iff, posMarkSet, negMarkSet, Set.mem_prod, Set.mem_univ,
    Set.mem_singleton_iff, true_and, Set.mem_empty_iff_false, iff_false, not_and]
  omega

/-- Restricting a Poisson random measure $N$ on $X \times \mathbb{Z}$ to the positive mark slice
$X \times \{1\}$ yields a Poisson random measure (`main2.tex:125-127`). -/
theorem isPoissonRandomMeasure_restrict_posMark {P : Measure Ω} {N : Ω → Measure (X × ℤ)}
    {Λ : Measure (X × ℤ)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (N ω).restrict (posMarkSet X)) (Λ.restrict (posMarkSet X)) :=
  hN.restrict measurableSet_posMarkSet

/-- Restricting a Poisson random measure $N$ on $X \times \mathbb{Z}$ to the negative mark slice
$X \times \{-1\}$ yields a Poisson random measure (`main2.tex:125-127`). -/
theorem isPoissonRandomMeasure_restrict_negMark {P : Measure Ω} {N : Ω → Measure (X × ℤ)}
    {Λ : Measure (X × ℤ)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (N ω).restrict (negMarkSet X)) (Λ.restrict (negMarkSet X)) :=
  hN.restrict measurableSet_negMarkSet

/-- The positive-mark restriction $N|_{X \times \{1\}}$ and negative-mark restriction
$N|_{X \times \{-1\}}$ of a Poisson random measure $N$ are independent (`main2.tex:125-127`). -/
theorem indepFun_restrict_posMark_negMark {P : Measure Ω} {N : Ω → Measure (X × ℤ)}
    {Λ : Measure (X × ℤ)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    IndepFun (fun ω ↦ (N ω).restrict (posMarkSet X))
      (fun ω ↦ (N ω).restrict (negMarkSet X)) P :=
  hN.indepFun_restrict measurableSet_posMarkSet measurableSet_negMarkSet
    disjoint_posMarkSet_negMarkSet

/-- Projecting the positive-mark restriction $N|_{X \times \{1\}}$ onto $X$ yields the thinned
Poisson random measure $\Pi'$ on $X$ (`main2.tex:125-127`). -/
theorem isPoissonRandomMeasure_map_fst_posMark {P : Measure Ω} {N : Ω → Measure (X × ℤ)}
    {Λ : Measure (X × ℤ)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ ((N ω).restrict (posMarkSet X)).map Prod.fst)
      ((Λ.restrict (posMarkSet X)).map Prod.fst) :=
  (isPoissonRandomMeasure_restrict_posMark hN).map measurable_fst

/-- Projecting the negative-mark restriction $N|_{X \times \{-1\}}$ onto $X$ yields the thinned
Poisson random measure $\Pi''$ on $X$ (`main2.tex:125-127`). -/
theorem isPoissonRandomMeasure_map_fst_negMark {P : Measure Ω} {N : Ω → Measure (X × ℤ)}
    {Λ : Measure (X × ℤ)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ ((N ω).restrict (negMarkSet X)).map Prod.fst)
      ((Λ.restrict (negMarkSet X)).map Prod.fst) :=
  (isPoissonRandomMeasure_restrict_negMark hN).map measurable_fst

/-- The projected thinned point processes $\Pi'$ (mark $+1$) and $\Pi''$ (mark $-1$) on $X$ are
independent (`main2.tex:125-127`). -/
theorem indepFun_map_fst_posMark_negMark {P : Measure Ω} {N : Ω → Measure (X × ℤ)}
    {Λ : Measure (X × ℤ)} (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    IndepFun (fun ω ↦ ((N ω).restrict (posMarkSet X)).map Prod.fst)
      (fun ω ↦ ((N ω).restrict (negMarkSet X)).map Prod.fst) P :=
  (indepFun_restrict_posMark_negMark hN).comp (Measure.measurable_map Prod.fst measurable_fst)
    (Measure.measurable_map Prod.fst measurable_fst)

/-- The biased $\{-1, 1\}$-valued Rademacher law on $\mathbb{Z}$ assigning weight $p$ to $+1$
(black ball) and weight $1 - p$ to $-1$ (white ball) (`main2.tex:123, 140, 179`). -/
def rademacherBiasMeasure (p : ℝ) : Measure ℤ :=
  ENNReal.ofReal p • Measure.dirac (1 : ℤ) + ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℤ)

theorem rademacherBiasMeasure_def (p : ℝ) :
    rademacherBiasMeasure p =
      ENNReal.ofReal p • Measure.dirac (1 : ℤ) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℤ) := by rfl

/-- The symmetric Rademacher distribution on $\mathbb{Z}$ (`p = 1 / 2`, `main2.tex:123`). -/
def rademacherIntMeasure : Measure ℤ :=
  rademacherBiasMeasure (1 / 2)

theorem rademacherIntMeasure_def :
    rademacherIntMeasure = rademacherBiasMeasure (1 / 2) := by rfl

@[simp]
theorem rademacherBiasMeasure_singleton_one (p : ℝ) :
    rademacherBiasMeasure p {(1 : ℤ)} = ENNReal.ofReal p := by
  rw [rademacherBiasMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

@[simp]
theorem rademacherBiasMeasure_singleton_neg_one (p : ℝ) :
    rademacherBiasMeasure p {(-1 : ℤ)} = ENNReal.ofReal (1 - p) := by
  rw [rademacherBiasMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem isProbabilityMeasure_rademacherBiasMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (rademacherBiasMeasure p) := by
  constructor
  rw [rademacherBiasMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

instance isProbabilityMeasure_rademacherIntMeasure :
    IsProbabilityMeasure rademacherIntMeasure :=
  isProbabilityMeasure_rademacherBiasMeasure (by norm_num) (by norm_num)

theorem map_fst_restrict_posMark_two_smul_prod_rademacherIntMeasure (μ : Measure X) :
    ((((2 : ℝ≥0∞) • μ).prod rademacherIntMeasure).restrict (posMarkSet X)).map Prod.fst = μ := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
  have hset : Prod.fst ⁻¹' A ∩ posMarkSet X = A ×ˢ {(1 : ℤ)} := by
    ext ⟨x, z⟩
    simp [posMarkSet]
  rw [hset, Measure.prod_prod, smul_apply, smul_eq_mul, rademacherIntMeasure_def,
    rademacherBiasMeasure_singleton_one]
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [mul_comm (2 : ℝ≥0∞) (μ A), mul_assoc, htwo, mul_one]

theorem map_fst_restrict_negMark_two_smul_prod_rademacherIntMeasure (μ : Measure X) :
    ((((2 : ℝ≥0∞) • μ).prod rademacherIntMeasure).restrict (negMarkSet X)).map Prod.fst = μ := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
  have hset : Prod.fst ⁻¹' A ∩ negMarkSet X = A ×ˢ {(-1 : ℤ)} := by
    ext ⟨x, z⟩
    simp [negMarkSet]
  rw [hset, Measure.prod_prod, smul_apply, smul_eq_mul, rademacherIntMeasure_def,
    rademacherBiasMeasure_singleton_neg_one]
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [mul_comm (2 : ℝ≥0∞) (μ A), mul_assoc, htwo, mul_one]

/-- **Marking / Thinning Theorem for intensity-2 Rademacher-marked Poisson processes**
(`main2.tex:123-127`, Kingman 1993): if $N$ is a Poisson random measure on $X \times \mathbb{Z}$
with intensity $(2 \mu) \otimes (\frac{1}{2}\delta_1 + \frac{1}{2}\delta_{-1})$, then the
positive-mark projection $\Pi'$ and negative-mark projection $\Pi''$ are two independent Poisson
random measures on $X$, each with intensity $\mu$. -/
theorem isPoissonRandomMeasure_thinned_unit_intensity {P : Measure Ω} {N : Ω → Measure (X × ℤ)}
    {μ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (((2 : ℝ≥0∞) • μ).prod
      rademacherIntMeasure)) :
    TauCeti.Probability.IsPoissonRandomMeasure P
        (fun ω ↦ ((N ω).restrict (posMarkSet X)).map Prod.fst) μ ∧
      TauCeti.Probability.IsPoissonRandomMeasure P
        (fun ω ↦ ((N ω).restrict (negMarkSet X)).map Prod.fst) μ ∧
      IndepFun (fun ω ↦ ((N ω).restrict (posMarkSet X)).map Prod.fst)
        (fun ω ↦ ((N ω).restrict (negMarkSet X)).map Prod.fst) P := by
  refine ⟨?_, ?_, indepFun_map_fst_posMark_negMark hN⟩
  · simpa only [map_fst_restrict_posMark_two_smul_prod_rademacherIntMeasure μ] using
      isPoissonRandomMeasure_map_fst_posMark hN
  · simpa only [map_fst_restrict_negMark_two_smul_prod_rademacherIntMeasure μ] using
      isPoissonRandomMeasure_map_fst_negMark hN

/-- For a $\{-1, 1\}$-valued mark sequence $Y$, the prefix sum $S_k$ is nonnegative if and only if
at least half of the first $k$ balls drawn are black (`0 ≤ walkPrefixSum Y k ↔
k ≤ 2 * blackBallCount Y k`, `main2.tex:140-151`). -/
theorem walkPrefixSum_nonneg_iff_le_two_mul_blackBallCount {Y : ℕ → ℤ} {k : ℕ}
    (hY : ∀ j < k, Y j = 1 ∨ Y j = -1) :
    0 ≤ walkPrefixSum Y k ↔ k ≤ 2 * blackBallCount Y k := by
  rw [walkPrefixSum_eq_two_mul_blackBallCount_sub hY]
  omega

/-- For a $\{-1, 1\}$-valued mark sequence $Y$, the prefix sum $S_k$ is strictly positive if and
only if strictly more than half of the first $k$ balls drawn are black. -/
theorem walkPrefixSum_pos_iff_lt_two_mul_blackBallCount {Y : ℕ → ℤ} {k : ℕ}
    (hY : ∀ j < k, Y j = 1 ∨ Y j = -1) :
    0 < walkPrefixSum Y k ↔ k < 2 * blackBallCount Y k := by
  rw [walkPrefixSum_eq_two_mul_blackBallCount_sub hY]
  omega

/-- On the event $\tau_m = m + w$ ($m \ge 1$), the prefix sum immediately before the $m$-th black
ball is drawn equals $S_{m+w-1} = m - 1 - w$ (`main2.tex:144-152`). -/
theorem walkPrefixSum_sub_one_eq_of_blackBallHittingTime_eq_add {Y : ℕ → ℤ} {m w : ℕ}
    (hm : 1 ≤ m) (hY : ∀ j < m + w - 1, Y j = 1 ∨ Y j = -1)
    (hτ : blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞)) :
    walkPrefixSum Y (m + w - 1) = (m : ℤ) - 1 - (w : ℤ) := by
  have hcount := ((blackBallHittingTime_eq_add_iff hm w).mp hτ).1
  rw [walkPrefixSum_eq_two_mul_blackBallCount_sub hY, hcount]
  omega

/-- On the event $\tau_m = m + w$ ($m \ge 1$), the prefix sum at time $\tau_m = m + w$ equals
$S_{m+w} = m - w$ (`main2.tex:144-152`). -/
theorem walkPrefixSum_eq_of_blackBallHittingTime_eq_add {Y : ℕ → ℤ} {m w : ℕ}
    (hm : 1 ≤ m) (hY : ∀ j < m + w, Y j = 1 ∨ Y j = -1)
    (hτ : blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞)) :
    walkPrefixSum Y (m + w) = (m : ℤ) - (w : ℤ) := by
  have hmw : m + w - 1 + 1 = m + w := by omega
  have hlast := ((blackBallHittingTime_eq_add_iff hm w).mp hτ).2
  have hprev := walkPrefixSum_sub_one_eq_of_blackBallHittingTime_eq_add hm
    (fun j hj ↦ hY j (by omega)) hτ
  rw [← hmw, walkPrefixSum_succ, hprev, hlast]
  ring

/-- If $\tau_m = m + w$ with $m \ge 1$ and $w \ge m$, then $S_{m+w-1} < 0$, so the walk cannot stay
nonnegative up to time $\tau_m - 1$ (`main2.tex:151-152`). -/
theorem walkPrefixSum_sub_one_lt_zero_of_blackBallHittingTime_eq_add {Y : ℕ → ℤ} {m w : ℕ}
    (hm : 1 ≤ m) (hmw : m ≤ w) (hY : ∀ j < m + w - 1, Y j = 1 ∨ Y j = -1)
    (hτ : blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞)) :
    walkPrefixSum Y (m + w - 1) < 0 := by
  rw [walkPrefixSum_sub_one_eq_of_blackBallHittingTime_eq_add hm hY hτ]
  omega

/-- If $\tau_m = m + w$ ($m \ge 1$) and $S_{m+w-1} \ge 0$, then necessarily $w < m$ (i.e.
$0 \le w \le m - 1$, explaining the upper summation limit in `main2.tex:152`). -/
theorem lt_of_blackBallHittingTime_eq_add_of_walkPrefixSum_nonneg {Y : ℕ → ℤ} {m w : ℕ}
    (hm : 1 ≤ m) (hY : ∀ j < m + w - 1, Y j = 1 ∨ Y j = -1)
    (hτ : blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞))
    (hS : 0 ≤ walkPrefixSum Y (m + w - 1)) :
    w < m := by
  by_contra hge
  have hlt := walkPrefixSum_sub_one_lt_zero_of_blackBallHittingTime_eq_add hm
    (Nat.le_of_not_lt hge) hY hτ
  omega

/-! ### Section 2: Laplace & Asymmetric Laplace Representation of Sampled Brownian Increments -/

/-- The drifted asymmetric Laplace increment law on $\mathbb{R}$ for drift $\mu \in \mathbb{R}$
(`\eqref{eq:laplace_representation}`, `main2.tex:131, 179`), with left rate
$\sqrt{2} \kappa(\mu)^{-1}$ and right rate $\sqrt{2} \kappa(\mu)$. -/
def driftedIncrementMeasure (μ : ℝ) : Measure ℝ :=
  TauCeti.Probability.asymmetricLaplaceMeasure 0
    (√2 * (driftParamKappa μ)⁻¹) (√2 * driftParamKappa μ)

theorem driftedIncrementMeasure_def (μ : ℝ) :
    driftedIncrementMeasure μ =
      TauCeti.Probability.asymmetricLaplaceMeasure 0
        (√2 * (driftParamKappa μ)⁻¹) (√2 * driftParamKappa μ) := by rfl

private theorem leftRate_pos (μ : ℝ) : 0 < √2 * (driftParamKappa μ)⁻¹ :=
  mul_pos (Real.sqrt_pos.mpr zero_lt_two) (inv_pos.mpr (driftParamKappa_pos μ))

private theorem rightRate_pos (μ : ℝ) : 0 < √2 * driftParamKappa μ :=
  mul_pos (Real.sqrt_pos.mpr zero_lt_two) (driftParamKappa_pos μ)

instance isProbabilityMeasure_driftedIncrementMeasure (μ : ℝ) :
    IsProbabilityMeasure (driftedIncrementMeasure μ) :=
  TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure
    (leftRate_pos μ) (rightRate_pos μ) 0

/-- At zero drift $\mu = 0$, `driftedIncrementMeasure 0` is the symmetric Laplace distribution
with scale $1 / \sqrt{2}$ (`main2.tex:131-133`). -/
@[simp]
theorem driftedIncrementMeasure_zero :
    driftedIncrementMeasure 0 = TauCeti.Probability.laplaceMeasure 0 (√2)⁻¹ := by
  rw [driftedIncrementMeasure_def, driftParamKappa_zero, inv_one, mul_one]
  exact TauCeti.Probability.asymmetricLaplaceMeasure_self 0 (√2)

/-- Representation of `driftedIncrementMeasure μ` as the law of
$(\kappa(\mu)^{-1} T'_1 - \kappa(\mu) T''_1) / \sqrt{2}$ for independent unit-rate exponential
variables $(T'_1, T''_1)$ (`\eqref{eq:laplace_representation}`, `main2.tex:131, 179`). -/
theorem driftedIncrementMeasure_eq_map_expMeasure_prod (μ : ℝ) :
    driftedIncrementMeasure μ =
      ((expMeasure 1).prod (expMeasure 1)).map
        (fun z : ℝ × ℝ ↦ ((driftParamKappa μ)⁻¹ * z.1 - driftParamKappa μ * z.2) / √2) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hc₁ : 0 < (√2 * driftParamKappa μ)⁻¹ := inv_pos.mpr (rightRate_pos μ)
  have hc₂ : 0 < (√2 * (driftParamKappa μ)⁻¹)⁻¹ := inv_pos.mpr (leftRate_pos μ)
  have h1 : (expMeasure 1).map ((√2 * driftParamKappa μ)⁻¹ * ·) =
      expMeasure (√2 * driftParamKappa μ) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hc₁, one_div, inv_inv]
  have h2 : (expMeasure 1).map ((√2 * (driftParamKappa μ)⁻¹)⁻¹ * ·) =
      expMeasure (√2 * (driftParamKappa μ)⁻¹) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hc₂, one_div, inv_inv]
  rw [driftedIncrementMeasure_def, TauCeti.Probability.asymmetricLaplaceMeasure_eq_map,
    ← h1, ← h2, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext ⟨z₁, z₂⟩
  dsimp [Prod.map]
  simp only [mul_inv_rev, inv_inv]
  ring

private theorem map_sqrt_mul_add_gaussianReal_zero_one (μ s : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ √s * z + μ * s) =
      gaussianReal (μ * s) s.toNNReal := by
  have hcomp : (fun z : ℝ ↦ √s * z + μ * s) = (· + μ * s) ∘ (√s * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · ring
  · ext
    simp only [mul_one, NNReal.coe_mk]
    by_cases hs : 0 ≤ s
    · rw [Real.sq_sqrt hs, Real.coe_toNNReal s hs]
    · have hs' : s ≤ 0 := le_of_not_ge hs
      rw [Real.sqrt_eq_zero_of_nonpos hs', Real.toNNReal_of_nonpos hs']
      norm_num

private theorem measurable_gaussianReal_drift (μ : ℝ) :
    Measurable (fun t : ℝ ↦ gaussianReal (μ * t) t.toNNReal) :=
  measurable_gaussianReal.comp
    ((measurable_const.mul measurable_id).prodMk measurable_real_toNNReal)

/-- For $(T'_1, B_1) \sim \mathrm{Exp}(1) \otimes \mathcal{N}(0, 1)$, the pushforward under
$(t, z) \mapsto \sqrt{t} z + \mu t$ agrees with the Gaussian-exponential mixture
`(expMeasure 1).bind (fun t ↦ gaussianReal (μ * t) t.toNNReal)` (`main2.tex:131, 179`). -/
theorem map_expMeasure_prod_gaussianReal_eq_bind (μ : ℝ) :
    ((expMeasure 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ √p.1 * p.2 + μ * p.1) =
      (expMeasure 1).bind (fun t : ℝ ↦ gaussianReal (μ * t) t.toNNReal) := by
  rw [Measure.prod_eq_of_sfinite (expMeasure 1) (gaussianReal 0 1),
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable (by fun_prop)]
  congr 1
  funext s
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact map_sqrt_mul_add_gaussianReal_zero_one μ s

/-- Characteristic function of `driftedIncrementMeasure μ` (`main2.tex:131, 179`). -/
theorem charFun_driftedIncrementMeasure (μ t : ℝ) :
    charFun (driftedIncrementMeasure μ) t =
      (-1 : ℂ) / (-1 + (μ : ℂ) * (t : ℂ) * I - (t : ℂ) ^ 2 / 2) := by
  rw [driftedIncrementMeasure_def,
    TauCeti.Probability.charFun_asymmetricLaplaceMeasure (leftRate_pos μ) (rightRate_pos μ) 0 t]
  have hprod : (√2 * driftParamKappa μ) * (√2 * (driftParamKappa μ)⁻¹) = 2 := by
    have h2 : (√(2 : ℝ)) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hκ : driftParamKappa μ * (driftParamKappa μ)⁻¹ = 1 :=
      mul_inv_cancel₀ (driftParamKappa_pos μ).ne'
    calc
      (√2 * driftParamKappa μ) * (√2 * (driftParamKappa μ)⁻¹)
        = (√2 * √2) * (driftParamKappa μ * (driftParamKappa μ)⁻¹) := by ring
      _ = 2 := by rw [h2, hκ, mul_one]
  have hdiff : √2 * (driftParamKappa μ)⁻¹ - √2 * driftParamKappa μ = 2 * μ := by
    have h2 : (√(2 : ℝ)) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    calc
      √2 * (driftParamKappa μ)⁻¹ - √2 * driftParamKappa μ
        = √2 * ((driftParamKappa μ)⁻¹ - driftParamKappa μ) := by ring
      _ = √2 * (√2 * μ) := by rw [inv_sub_driftParamKappa μ]
      _ = (√2 * √2) * μ := by ring
      _ = 2 * μ := by rw [h2]
  have hprodC :
      ((√2 * driftParamKappa μ : ℝ) : ℂ) * ((√2 * (driftParamKappa μ)⁻¹ : ℝ) : ℂ) = 2 := by
    exact_mod_cast hprod
  have hdiffC : ((√2 * (driftParamKappa μ)⁻¹ : ℝ) : ℂ) - ((√2 * driftParamKappa μ : ℝ) : ℂ) =
      2 * (μ : ℂ) := by
    exact_mod_cast hdiff
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  have hdenom :
      (((√2 * driftParamKappa μ : ℝ) : ℂ) - I * (t : ℂ)) *
        (((√2 * (driftParamKappa μ)⁻¹ : ℝ) : ℂ) + I * (t : ℂ)) =
        (-2 : ℂ) * (-1 + (μ : ℂ) * (t : ℂ) * I - (t : ℂ) ^ 2 / 2) := by
    calc
      (((√2 * driftParamKappa μ : ℝ) : ℂ) - I * (t : ℂ)) *
          (((√2 * (driftParamKappa μ)⁻¹ : ℝ) : ℂ) + I * (t : ℂ))
        = ((√2 * driftParamKappa μ : ℝ) : ℂ) * ((√2 * (driftParamKappa μ)⁻¹ : ℝ) : ℂ) -
            (((√2 * (driftParamKappa μ)⁻¹ : ℝ) : ℂ) - ((√2 * driftParamKappa μ : ℝ) : ℂ)) *
              (t : ℂ) * I - (I * I) * (t : ℂ) ^ 2 := by ring
      _ = 2 - (2 * (μ : ℂ)) * (t : ℂ) * I - (-1) * (t : ℂ) ^ 2 := by
          rw [hprodC, hdiffC, I_mul_I]
      _ = (-2 : ℂ) * (-1 + (μ : ℂ) * (t : ℂ) * I - (t : ℂ) ^ 2 / 2) := by ring
  rw [hprodC, hdenom]
  have h2ne : (-2 : ℂ) ≠ 0 := by norm_num
  calc
    (2 : ℂ) / ((-2 : ℂ) * (-1 + (μ : ℂ) * (t : ℂ) * I - (t : ℂ) ^ 2 / 2))
      = ((-2 : ℂ) * (-1 : ℂ)) /
          ((-2 : ℂ) * (-1 + (μ : ℂ) * (t : ℂ) * I - (t : ℂ) ^ 2 / 2)) := by ring
    _ = (-1 : ℂ) / (-1 + (μ : ℂ) * (t : ℂ) * I - (t : ℂ) ^ 2 / 2) :=
        mul_div_mul_left (-1 : ℂ) _ h2ne

/-- **Gaussian-exponential mixture representation of `driftedIncrementMeasure μ`**
(`\eqref{eq:laplace_representation}`, `main2.tex:131, 179`), proved via characteristic functions
(`Measure.ext_of_charFun`). -/
theorem bind_expMeasure_gaussianReal_eq_driftedIncrementMeasure (μ : ℝ) :
    (expMeasure 1).bind (fun t : ℝ ↦ gaussianReal (μ * t) t.toNNReal) =
      driftedIncrementMeasure μ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure
      ((expMeasure 1).bind (fun t : ℝ ↦ gaussianReal (μ * t) t.toNNReal)) := by
    rw [← map_expMeasure_prod_gaussianReal_eq_bind μ]
    infer_instance
  apply Measure.ext_of_charFun
  ext t
  rw [Measure.charFun_bind (expMeasure 1) (measurable_gaussianReal_drift μ).aemeasurable t,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one,
    charFun_driftedIncrementMeasure]
  let a : ℂ := -1 + (μ : ℂ) * (t : ℂ) * I - (t : ℂ) ^ 2 / 2
  have hare : a.re < 0 := by
    have hre : a.re = -1 - t * t / 2 := by
      dsimp [a]
      simp [mul_re, mul_im, div_ofNat_re, sq]
    rw [hre]
    linarith [mul_self_nonneg t]
  have hcongr :
      ∫ s in Ioi (0 : ℝ),
          (1 * Real.exp (-(1 * s))) • charFun (gaussianReal (μ * s) s.toNNReal) t =
        ∫ s in Ioi (0 : ℝ), Complex.exp (a * (s : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [mem_Ioi] at hs
    rw [charFun_gaussianReal, Real.coe_toNNReal s hs.le, one_mul, one_mul,
      Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [a]
    push_cast
    ring
  rw [hcongr, integral_exp_mul_complex_Ioi hare 0]
  simp [a]

/-- For $(T'_1, B_1) \sim \mathrm{Exp}(1) \otimes \mathcal{N}(0, 1)$, the random variable
$\sqrt{T'_1} B_1 + \mu T'_1$ has law `driftedIncrementMeasure μ`
(`\eqref{eq:laplace_representation}`, `main2.tex:131, 179`). -/
theorem map_expMeasure_prod_gaussianReal_eq_driftedIncrementMeasure (μ : ℝ) :
    ((expMeasure 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ √p.1 * p.2 + μ * p.1) =
      driftedIncrementMeasure μ := by
  rw [map_expMeasure_prod_gaussianReal_eq_bind,
    bind_expMeasure_gaussianReal_eq_driftedIncrementMeasure]

/-- At zero drift $\mu = 0$, rescaling by $\sqrt{2}$ yields the standard Laplace distribution
`TauCeti.Probability.laplaceMeasure 0 1` (`main2.tex:133`). -/
theorem map_sqrt_two_mul_driftedIncrementMeasure_zero :
    (driftedIncrementMeasure 0).map (fun x : ℝ ↦ √2 * x) =
      TauCeti.Probability.laplaceMeasure 0 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have : IsProbabilityMeasure ((driftedIncrementMeasure 0).map (fun x : ℝ ↦ √2 * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_mul, charFun_driftedIncrementMeasure,
    TauCeti.Probability.charFun_laplaceMeasure zero_lt_one 0 t]
  have hsq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  simp only [ofReal_zero, zero_mul, mul_zero, add_zero, Complex.exp_zero, ofReal_one, one_pow,
    ofReal_mul]
  rw [mul_pow, hsq]
  have hne1 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, one_re, sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re] at hre
    linarith [mul_self_nonneg t]
  have hne2 : (-1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    convert neg_ne_zero.mpr hne1 using 1
    ring
  rw [show (2 : ℂ) * (t : ℂ) ^ 2 / 2 = (t : ℂ) ^ 2 by ring]
  field_simp [hne1, hne2]
  ring

/-- **Equation (3) at zero drift** (`\eqref{eq:laplace_representation}`, `main2.tex:131`):
$$B_{T'_1} =_d \sqrt{T'_1} B_1 =_d \frac{1}{\sqrt{2}} (T'_1 - T''_1).$$ -/
theorem laplace_representation_zero_drift :
    (expMeasure 1).bind (fun t : ℝ ↦ gaussianReal 0 t.toNNReal) =
        ((expMeasure 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ √p.1 * p.2) ∧
      ((expMeasure 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ √p.1 * p.2) =
        ((expMeasure 1).prod (expMeasure 1)).map (fun z : ℝ × ℝ ↦ (z.1 - z.2) / √2) := by
  have h1 := map_expMeasure_prod_gaussianReal_eq_bind 0
  have h2 := map_expMeasure_prod_gaussianReal_eq_driftedIncrementMeasure 0
  have h3 := driftedIncrementMeasure_eq_map_expMeasure_prod 0
  simp only [zero_mul, add_zero, driftParamKappa_zero, inv_one, one_mul] at h1 h2 h3
  exact ⟨h1.symm, h2.trans h3⟩

/-! #### Product-measure coordinate peeling and $m$-step increment laws -/

private theorem measurePreserving_prodProdProdComm
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving
      (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (measurePreserving_prodAssoc μb μc μd).symm
  have hswap : MeasurePreserving Prod.swap (μb.prod μc) (μc.prod μb) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h4 := measurePreserving_prodAssoc μc μb μd
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  have hmid : MeasurePreserving
      (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2)))
      (μb.prod (μc.prod μd)) (μc.prod (μb.prod μd)) :=
    h4.comp ((hswap.prod (MeasurePreserving.id μd)).comp h2)
  exact h5.comp ((MeasurePreserving.id μa).prod hmid |>.comp h1)

private theorem measurePreserving_piSucc_prod_piSucc
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (m n : ℕ)
    (μ₁ : Measure α) (μ₂ : Measure β) [SigmaFinite μ₁] [SigmaFinite μ₂] :
    MeasurePreserving
      (fun p : (Fin (m + 1) → α) × (Fin (n + 1) → β) ↦
        ((p.1 0, p.2 0), (fun i : Fin m ↦ p.1 i.succ, fun j : Fin n ↦ p.2 j.succ)))
      ((Measure.pi fun _ : Fin (m + 1) ↦ μ₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ μ₂))
      ((μ₁.prod μ₂).prod
        ((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂))) := by
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0
  have h₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₂) 0
  exact (measurePreserving_prodProdProdComm μ₁ (Measure.pi fun _ : Fin m ↦ μ₁)
    μ₂ (Measure.pi fun _ : Fin n ↦ μ₂)).comp (h₁.prod h₂)

private theorem map_pi_prod_pi {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (m : ℕ) (μ₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {g : α × β → γ} (hg : Measurable g) :
    ((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin m ↦ μ₂)).map
      (fun p : (Fin m → α) × (Fin m → β) ↦ fun k : Fin m ↦ g (p.1 k, p.2 k)) =
      Measure.pi fun _ : Fin m ↦ (μ₁.prod μ₂).map g := by
  have : AEMeasurable g (μ₁.prod μ₂) := hg.aemeasurable
  have : IsProbabilityMeasure ((μ₁.prod μ₂).map g) := inferInstance
  induction m with
  | zero =>
      have hconst : (fun p : (Fin 0 → α) × (Fin 0 → β) ↦ fun k : Fin 0 ↦ g (p.1 k, p.2 k)) =
          fun _ ↦ Fin.elim0 := by
        ext p k
        exact Fin.elim0 k
      rw [hconst, Measure.map_const, measure_univ, one_smul,
        Measure.pi_of_empty (fun _ : Fin 0 ↦ (μ₁.prod μ₂).map g) Fin.elim0]
  | succ m ih =>
      have hpeel := (measurePreserving_piSucc_prod_piSucc m m μ₁ μ₂).map_eq
      have hsymm := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ (μ₁.prod μ₂).map g) 0).symm.map_eq
      have hrec : Measurable
          (fun p : (Fin m → α) × (Fin m → β) ↦ fun k : Fin m ↦ g (p.1 k, p.2 k)) := by
        fun_prop
      rw [← hsymm, ← ih, Measure.map_prod_map _ _ hg hrec, ← hpeel,
        Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      ext ⟨x, y⟩ k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro i
        rfl

/-- Cumulative sum $\sum_{j \le k} x_j$ of a vector $x : \mathrm{Fin}\, m \to \mathbb{R}$. -/
def finCumSum (m : ℕ) (x : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), x j

/-- Strict prefix sum $\sum_{j < k} x_j$ of a vector $x : \mathrm{Fin}\, m \to \mathbb{R}$. -/
def finStrictCumSum (m : ℕ) (x : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < k), x j

@[fun_prop]
theorem measurable_finCumSum (m : ℕ) : Measurable (finCumSum m) := by
  unfold finCumSum; fun_prop

theorem finCumSum_eq_finStrictCumSum_add (m : ℕ) (x : Fin m → ℝ) (k : Fin m) :
    finCumSum m x k = finStrictCumSum m x k + x k := by
  unfold finCumSum finStrictCumSum
  have hset : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext j; simp [le_iff_eq_or_lt]
  have hnot : k ∉ Finset.univ.filter (· < k) := by simp
  rw [hset, Finset.sum_insert hnot, add_comm]

theorem finCumSum_sub_finStrictCumSum_comp (m : ℕ) (F : ℝ → ℝ) (x : Fin m → ℝ) (k : Fin m) :
    finCumSum m (fun j ↦ F (finCumSum m x j) - F (finStrictCumSum m x j)) k =
      F (finCumSum m x k) - F 0 := by
  rcases m with _ | n
  · exact Fin.elim0 k
  · induction k using Fin.induction with
    | zero =>
        have hle0 : Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} := by ext j; simp
        have hlt0 : Finset.univ.filter (· < (0 : Fin (n + 1))) = ∅ := by ext j; simp
        change ∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin (n + 1))),
            (F (finCumSum (n + 1) x j) - F (finStrictCumSum (n + 1) x j)) =
          F (finCumSum (n + 1) x 0) - F 0
        rw [hle0, Finset.sum_singleton]
        have hstrict0 : finStrictCumSum (n + 1) x 0 = 0 := by
          unfold finStrictCumSum; rw [hlt0, Finset.sum_empty]
        rw [hstrict0]
    | succ i ih =>
        have hle : Finset.univ.filter (· ≤ i.succ) =
            insert i.succ (Finset.univ.filter (· ≤ i.castSucc)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
          omega
        have hnot : i.succ ∉ Finset.univ.filter (· ≤ i.castSucc) := by
          simp [Fin.le_iff_val_le_val]
        have hstrict : finStrictCumSum (n + 1) x i.succ = finCumSum (n + 1) x i.castSucc := by
          unfold finStrictCumSum finCumSum
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp [Fin.lt_def, Fin.le_iff_val_le_val]
        change ∑ j ∈ Finset.univ.filter (· ≤ i.succ),
            (F (finCumSum (n + 1) x j) - F (finStrictCumSum (n + 1) x j)) =
          F (finCumSum (n + 1) x i.succ) - F 0
        rw [hle, Finset.sum_insert hnot]
        change (F (finCumSum (n + 1) x i.succ) - F (finStrictCumSum (n + 1) x i.succ)) +
            finCumSum (n + 1)
              (fun j ↦ F (finCumSum (n + 1) x j) - F (finStrictCumSum (n + 1) x j)) i.castSucc =
          F (finCumSum (n + 1) x i.succ) - F 0
        rw [ih, hstrict]; ring

/-- For a pre-Brownian motion $B$ and nonnegative time increments $e : \mathrm{Fin}\, m \to
\mathbb{R}$ ($0 \le e_k$) with partial sums $t_k = \sum_{j \le k} e_j$, the drifted increment
vector $(B^{(\mu)}_{t_k} - B^{(\mu)}_{t_{k-1}})_{k \in \mathrm{Fin}\, m}$ has product Gaussian law
`Measure.pi (fun k : Fin m ↦ gaussianReal (μ * e k) (e k).toNNReal)` (`main2.tex:129-136, 179`). -/
theorem hasLaw_driftedBrownianMotion_increments {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (μ : ℝ) {m : ℕ}
    {e : Fin m → ℝ} (he : ∀ k, 0 ≤ e k) :
    HasLaw
      (fun ω (k : Fin m) ↦
        driftedBrownianMotion B μ (finCumSum m e k).toNNReal ω -
          driftedBrownianMotion B μ (finStrictCumSum m e k).toNNReal ω)
      (Measure.pi fun k : Fin m ↦ gaussianReal (μ * e k) (e k).toNNReal) P := by
  have hstrict_nonneg : ∀ k : Fin m, 0 ≤ finStrictCumSum m e k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ he j
  have hcum_nonneg : ∀ k : Fin m, 0 ≤ finCumSum m e k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ he j
  have hsub_time : ∀ k : Fin m,
      ((finCumSum m e k).toNNReal : ℝ) - ((finStrictCumSum m e k).toNNReal : ℝ) = e k := by
    intro k
    rw [Real.coe_toNNReal _ (hcum_nonneg k), Real.coe_toNNReal _ (hstrict_nonneg k),
      finCumSum_eq_finStrictCumSum_add]; ring
  have hnndist : ∀ k : Fin m,
      nndist ((finCumSum m e k).toNNReal : ℝ) ((finStrictCumSum m e k).toNNReal : ℝ) =
        (e k).toNNReal := by
    intro k; ext
    change dist ((finCumSum m e k).toNNReal : ℝ) ((finStrictCumSum m e k).toNNReal : ℝ) =
      ((e k).toNNReal : ℝ)
    rw [Real.dist_eq, hsub_time k, abs_of_nonneg (he k), Real.coe_toNNReal _ (he k)]
  have hinc_eq : ∀ (k : Fin m) (ω : Ω),
      driftedBrownianMotion B μ (finCumSum m e k).toNNReal ω -
          driftedBrownianMotion B μ (finStrictCumSum m e k).toNNReal ω =
        (B (finCumSum m e k).toNNReal ω - B (finStrictCumSum m e k).toNNReal ω) +
          μ * e k := by
    intro k ω
    calc
      driftedBrownianMotion B μ (finCumSum m e k).toNNReal ω -
          driftedBrownianMotion B μ (finStrictCumSum m e k).toNNReal ω
        = (B (finCumSum m e k).toNNReal ω - B (finStrictCumSum m e k).toNNReal ω) +
            μ * (((finCumSum m e k).toNNReal : ℝ) -
              ((finStrictCumSum m e k).toNNReal : ℝ)) := by
          simp only [driftedBrownianMotion_apply]; ring
      _ = (B (finCumSum m e k).toNNReal ω - B (finStrictCumSum m e k).toNNReal ω) +
            μ * e k := by rw [hsub_time k]
  have hlaw_coord : ∀ k : Fin m,
      HasLaw
        (fun ω ↦
          driftedBrownianMotion B μ (finCumSum m e k).toNNReal ω -
            driftedBrownianMotion B μ (finStrictCumSum m e k).toNNReal ω)
        (gaussianReal (μ * e k) (e k).toNNReal) P := by
    intro k
    simp_rw [hinc_eq k]
    have hsub := hB.hasLaw_sub (finCumSum m e k).toNNReal (finStrictCumSum m e k).toNNReal
    have hsub' : HasLaw
        (fun ω ↦ B (finCumSum m e k).toNNReal ω - B (finStrictCumSum m e k).toNNReal ω)
        (gaussianReal 0 (e k).toNNReal) P := by rw [← hnndist k]; exact hsub
    have hadd_meas : Measurable (fun x : ℝ ↦ x + μ * e k) := by fun_prop
    have hmap := (hasLaw_map hadd_meas.aemeasurable).fun_comp hsub'
    rw [gaussianReal_map_add_const, zero_add] at hmap
    exact hmap
  let τ : ℕ → ℝ≥0 := fun n ↦
    (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < n), e j).toNNReal
  have hτ_mono : Monotone τ := by
    intro n₁ n₂ hn
    apply Real.toNNReal_mono
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ he j)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  have hτ_val : ∀ k : Fin m, τ k.val = (finStrictCumSum m e k).toNNReal := fun _ ↦ rfl
  have hτ_succ : ∀ k : Fin m, τ (k.val + 1) = (finCumSum m e k).toNNReal := by
    intro k; dsimp [τ, finCumSum]
    refine congrArg Real.toNNReal (Finset.sum_congr ?_ (fun _ _ ↦ rfl))
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
      Nat.lt_succ_iff]
  have hind_nat := hB.hasIndepIncrements.nat hτ_mono
  have hind_fin : iIndepFun
      (fun (k : Fin m) ω ↦
        B (finCumSum m e k).toNNReal ω - B (finStrictCumSum m e k).toNNReal ω) P := by
    have hpre := hind_nat.precomp (Fin.val_injective (n := m))
    convert hpre using 1; ext k ω; rw [hτ_succ k, hτ_val k]
  have hind : iIndepFun
      (fun (k : Fin m) ω ↦
        driftedBrownianMotion B μ (finCumSum m e k).toNNReal ω -
          driftedBrownianMotion B μ (finStrictCumSum m e k).toNNReal ω) P := by
    have hcomp := hind_fin.comp (g := fun k : Fin m ↦ (· + μ * e k)) (fun k ↦ by fun_prop)
    convert hcomp using 1; ext k ω; exact hinc_eq k ω
  exact hind.hasLaw_pi hlaw_coord

/-- For a pre-Brownian motion $B$ and nonnegative time increments $e : \mathrm{Fin}\, m \to
\mathbb{R}$ ($0 \le e_k$) with partial sums $t_k = \sum_{j \le k} e_j$, the sampled position
vector $(B^{(\mu)}_{t_k})_{k \in \mathrm{Fin}\, m}$ has law
`(Measure.pi fun k : Fin m ↦ gaussianReal (μ * e k) (e k).toNNReal).map (finCumSum m)`
(`main2.tex:129-136, 179`). -/
theorem hasLaw_driftedBrownianMotion_sampled {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (μ : ℝ) {m : ℕ}
    {e : Fin m → ℝ} (he : ∀ k, 0 ≤ e k) :
    HasLaw
      (fun ω (k : Fin m) ↦ driftedBrownianMotion B μ (finCumSum m e k).toNNReal ω)
      ((Measure.pi fun k : Fin m ↦ gaussianReal (μ * e k) (e k).toNNReal).map
        (finCumSum m)) P := by
  have hinc := (hasLaw_map (measurable_finCumSum m).aemeasurable).fun_comp
    (hasLaw_driftedBrownianMotion_increments hB μ he)
  refine hinc.congr ?_
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω0
  ext k
  have htele := finCumSum_sub_finStrictCumSum_comp m
    (fun t : ℝ ↦ driftedBrownianMotion B μ t.toNNReal ω) e k
  rw [htele]; simp [driftedBrownianMotion_apply, hω0]

/-- Integrating the persistence probability $\mathbb{P}\{\forall k \in \mathrm{Fin}\, m,\;
0 < B^{(\mu)}_{t_k}\}$ over i.i.d. unit-rate exponential inter-arrival times
$e \sim \mathrm{Exp}(1)^{\otimes m}$ equates it to the two-Poisson exponential clock race
probability $\mathbb{P}\{\forall k \in \mathrm{Fin}\, m,\;
\kappa(\mu) T''_k < \kappa(\mu)^{-1} T'_k\}$ (`main2.tex:135, 179`). -/
theorem integral_prob_driftedBrownianMotion_pos_eq_expMeasure_prod
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (μ : ℝ) (m : ℕ) :
    ∫ e : Fin m → ℝ,
        P.real {ω | ∀ k : Fin m,
          0 < driftedBrownianMotion B μ
            (∑ j ∈ Finset.univ.filter (· ≤ k), e j).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1) =
      ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin m ↦ expMeasure 1)).real
        {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k : Fin m,
          driftParamKappa μ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.2 j) <
            (driftParamKappa μ)⁻¹ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.1 j)} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let S : Set (Fin m → ℝ) := {x | ∀ k : Fin m, 0 < finCumSum m x k}
  have hS : MeasurableSet S := by
    have hS_eq : S = ⋂ k : Fin m, (fun x : Fin m → ℝ ↦ finCumSum m x k) ⁻¹' Ioi (0 : ℝ) := by
      ext x; simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter fun k ↦ ((measurable_pi_apply k).comp (measurable_finCumSum m))
      measurableSet_Ioi
  have hae_pos : ∀ᵐ e : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1),
      ∀ k : Fin m, 0 ≤ e k := by
    rw [eventually_all]; intro k
    have hev := (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) k).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
    filter_upwards [hev] with e he; exact he.le
  have hcongr :
      (fun e : Fin m → ℝ ↦
        P.real {ω | ∀ k : Fin m,
          0 < driftedBrownianMotion B μ
            (∑ j ∈ Finset.univ.filter (· ≤ k), e j).toNNReal ω}) =ᵐ[
          Measure.pi fun _ : Fin m ↦ expMeasure 1]
      fun e : Fin m → ℝ ↦
        ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
          (fun z : Fin m → ℝ ↦ fun k : Fin m ↦ √(e k) * z k + μ * e k)).real S := by
    filter_upwards [hae_pos] with e he
    have hO : MeasurableSet {y : Fin m → ℝ | ∀ k : Fin m, 0 < y k} := by
      have : {y : Fin m → ℝ | ∀ k : Fin m, 0 < y k} =
          Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)) := by ext y; simp
      rw [this]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have h1 := (hasLaw_driftedBrownianMotion_sampled hB μ he).measureReal_eq
      (p := fun y : Fin m → ℝ ↦ ∀ k : Fin m, 0 < y k) hO
    have h2 : ((Measure.pi fun k : Fin m ↦ gaussianReal (μ * e k) (e k).toNNReal).map
        (finCumSum m)).real {y : Fin m → ℝ | ∀ k : Fin m, 0 < y k} =
        (Measure.pi fun k : Fin m ↦ gaussianReal (μ * e k) (e k).toNNReal).real S := by
      rw [map_measureReal_apply (measurable_finCumSum m) hO]; rfl
    have hpi : (Measure.pi fun k : Fin m ↦ gaussianReal (μ * e k) (e k).toNNReal) =
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
          (fun z : Fin m → ℝ ↦ fun k : Fin m ↦ √(e k) * z k + μ * e k) := by
      rw [Measure.pi_map_pi
        (fun k ↦ (by fun_prop : Measurable fun z : ℝ ↦ √(e k) * z + μ * e k).aemeasurable)]
      congr 1; funext k
      exact (map_sqrt_mul_add_gaussianReal_zero_one μ (e k)).symm
    change P.real {ω | ∀ k : Fin m, 0 < driftedBrownianMotion B μ (finCumSum m e k).toNNReal ω} = _
    rw [h1, h2, hpi]
  rw [integral_congr_ae hcongr]
  let g₁ : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) :=
    fun p k ↦ √(p.1 k) * p.2 k + μ * p.1 k
  have hg₁ : Measurable g₁ := by fun_prop
  have hprod_apply :
      ∫ e : Fin m → ℝ,
          ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
            (fun z : Fin m → ℝ ↦ fun k : Fin m ↦ √(e k) * z k + μ * e k)).real S
          ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1) =
        (((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).map g₁).real S := by
    rw [map_measureReal_apply hg₁ hS, measureReal_def, Measure.prod_apply (hg₁ hS)]
    have hslice_eq : ∀ e : Fin m → ℝ,
        ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
          (fun z : Fin m → ℝ ↦ fun k : Fin m ↦ √(e k) * z k + μ * e k)).real S =
        ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (Prod.mk e ⁻¹' (g₁ ⁻¹' S))).toReal := by
      intro e; rw [map_measureReal_apply (by fun_prop) hS, measureReal_def]; rfl
    simp_rw [hslice_eq]
    have hmeas_slice : Measurable fun e : Fin m → ℝ ↦
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (Prod.mk e ⁻¹' (g₁ ⁻¹' S)) :=
      measurable_measure_prodMk_left (hg₁ hS)
    rw [integral_toReal hmeas_slice.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rw [hprod_apply]
  have hmap₁ : ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).map g₁ =
      Measure.pi fun _ : Fin m ↦ driftedIncrementMeasure μ := by
    rw [map_pi_prod_pi m (expMeasure 1) (gaussianReal 0 1)
      (g := fun q : ℝ × ℝ ↦ √q.1 * q.2 + μ * q.1) (by fun_prop),
      map_expMeasure_prod_gaussianReal_eq_driftedIncrementMeasure]
  let g₂ : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) :=
    fun p k ↦ ((driftParamKappa μ)⁻¹ * p.1 k - driftParamKappa μ * p.2 k) / √2
  have hg₂ : Measurable g₂ := by fun_prop
  have hmap₂ : ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin m ↦ expMeasure 1)).map g₂ =
      Measure.pi fun _ : Fin m ↦ driftedIncrementMeasure μ := by
    rw [map_pi_prod_pi m (expMeasure 1) (expMeasure 1)
      (g := fun q : ℝ × ℝ ↦ ((driftParamKappa μ)⁻¹ * q.1 - driftParamKappa μ * q.2) / √2)
      (by fun_prop), ← driftedIncrementMeasure_eq_map_expMeasure_prod]
  rw [hmap₁, ← hmap₂, map_measureReal_apply hg₂ hS]
  congr 1; ext ⟨e₁, e₂⟩
  simp only [mem_preimage, mem_ofPred_eq, S, g₂, finCumSum]
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  refine forall_congr' fun k ↦ ?_
  rw [← Finset.sum_div, div_pos_iff_of_pos_right hsqrt2, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sub_pos]

end Papers.arxiv_2505_12374
