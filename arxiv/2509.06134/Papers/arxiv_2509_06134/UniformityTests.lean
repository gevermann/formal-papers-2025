module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Cabaña, E. M. Cabaña, "Brownian sheet
   and uniformity tests on the hypercube", arXiv:2509.06134, https://arxiv.org/abs/2509.06134v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BrownianSheet
public import PaperLib.Probability.EmpiricalProcess.PinnedBridge
public import PaperLib.Probability.FunctionalLimit.ContinuousMapping
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2509_06134.RampDecomposition
public import Papers.arxiv_2509_06134.BrownianRamps
public import Papers.arxiv_2509_06134.EmpiricalTents
public import Papers.arxiv_2509_06134.Alternatives

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.EmpiricalProcess.CubeTightness
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Independence.Basic

/-!
# Asymptotic and Finite-Sample $H$-Tent Uniformity Tests on the Hypercube

This module formalizes Sections 3.1, 3.2, 3.3, Figure `\label{eldiag}`, and Section 4.2
(`h = 1` marginal invariance under copula alternatives, Table `\label{lapartial}`) of
A. Cabaña and E. M. Cabaña, *"Brownian sheet and uniformity tests on the hypercube"*
(`arXiv:2509.06134v1`).

## Main definitions and results

- **Asymptotic null weak convergence and asymptotic tests (Section 3.1,
  Eq. (3) `\label{pnH}`)**:
  `empiricalTentSqNormVec`, `continuousTentSqNormVec`,
  `tendstoInDistribution_empiricalTentSqNormVec_null`, `asympTentPValue`, `asympMinPValue`,
  `asympMinLevel`, `asympMinTestReject`, `asympSumStat`, `asympSumCriticalValue`, and
  `asympSumTestReject`.
- **Finite-sample Monte Carlo m-test, s-test, and partial tests (Sections 3.2 & 3.3, Figure
  `\label{eldiag}`)**:
  `partialSubsetFamily`, `partialSubsetFamily_self`, `card_partialSubsetFamily_self`,
  `mcTentPValue`, `mcMinStat`, `mcMinCriticalValue`, `mcMinTestReject`, `mcSumStat`,
  `mcSumCriticalValue`, `mcSumTestReject`, `UniformityTestKind`, and
  `partialUniformityTestReject`.
- **Finite-sample Type I error bounds**:
  `div_le_mcMinCriticalValue`, `measureReal_mcTentPValue_lt_le`,
  `measureReal_mcMinTestReject_le`, `measureReal_mcMinTestReject_singleton_le`, and
  `measureReal_mcMinStat_lt_div_le`.
- **Marginal invariance of $h = 1$ partial tests under copula alternatives (Section 4.2, Table
  `\label{lapartial}`)**:
  `map_empiricalTentSqNorm_singleton_eq_volume`,
  `map_empiricalTentSqNorm_singleton_normalCopulaLaw`,
  `map_mcTentPValue_singleton_eq_volume`, and `map_mcTentPValue_singleton_normalCopulaLaw`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_06134

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Asymptotic Null Weak Convergence and Asymptotic Tests (Section 3.1) -/

/-- Vector of squared $L^2(C_H)$ norms $(\|T_{n,H}\|^2)_{H \neq \emptyset}$ of the empirical
$H$-tents of a finite sample `U : Fin n → Cube01 p`. -/
def empiricalTentSqNormVec {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : {H : Finset (Fin p) // H.Nonempty}) : ℝ :=
  empiricalTentSqNorm n U H.1

theorem empiricalTentSqNormVec_def {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : {H : Finset (Fin p) // H.Nonempty}) :
    empiricalTentSqNormVec n U H = empiricalTentSqNorm n U H.1 := (rfl)

@[simp]
theorem empiricalTentSqNormVec_apply {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : {H : Finset (Fin p) // H.Nonempty}) :
    empiricalTentSqNormVec n U H = empiricalTentSqNorm n U H.1 := (rfl)

theorem empiricalTentSqNormVec_nonneg {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : {H : Finset (Fin p) // H.Nonempty}) :
    0 ≤ empiricalTentSqNormVec n U H :=
  empiricalTentSqNorm_nonneg n U H.1

/-- Continuous functional $f \mapsto (\|\mathcal{T}_H f\|_{L^2(C_H)}^2)_{H \neq \emptyset}$
mapping $f \in C([0,1]^p, \mathbb{R})$ to the vector of squared $L^2(C_H)$ norms of its
$H$-tents. -/
def continuousTentSqNormVec {p : ℕ} (f : C(Cube01 p, ℝ))
    (H : {H : Finset (Fin p) // H.Nonempty}) : ℝ :=
  ∫ u : H.1 → unitInterval,
    (tentOp H.1 f (fun j ↦ if hj : j ∈ H.1 then u ⟨j, hj⟩ else 1)) ^ 2

theorem continuousTentSqNormVec_def {p : ℕ} (f : C(Cube01 p, ℝ))
    (H : {H : Finset (Fin p) // H.Nonempty}) :
    continuousTentSqNormVec f H =
      ∫ u : H.1 → unitInterval,
        (tentOp H.1 f (fun j ↦ if hj : j ∈ H.1 then u ⟨j, hj⟩ else 1)) ^ 2 := (rfl)

@[simp]
theorem continuousTentSqNormVec_apply {p : ℕ} (f : C(Cube01 p, ℝ))
    (H : {H : Finset (Fin p) // H.Nonempty}) :
    continuousTentSqNormVec f H =
      ∫ u : H.1 → unitInterval,
        (tentOp H.1 f (fun j ↦ if hj : j ∈ H.1 then u ⟨j, hj⟩ else 1)) ^ 2 := (rfl)

theorem continuousTentSqNormVec_nonneg {p : ℕ} (f : C(Cube01 p, ℝ))
    (H : {H : Finset (Fin p) // H.Nonempty}) :
    0 ≤ continuousTentSqNormVec f H :=
  integral_nonneg fun _ ↦ sq_nonneg _

private def faceEmbed {p : ℕ} (H : Finset (Fin p)) (u : H → unitInterval) : Cube01 p :=
  fun j ↦ if hj : j ∈ H then u (⟨j, hj⟩ : H) else (1 : unitInterval)

private lemma continuous_faceEmbed {p : ℕ} (H : Finset (Fin p)) :
    Continuous (faceEmbed H) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j ∈ H
  · simp only [faceEmbed, hj, ↓reduceDIte]
    exact continuous_apply (⟨j, hj⟩ : H)
  · simp only [faceEmbed, hj, ↓reduceDIte]
    exact continuous_const

private lemma prod_unitInterval_le_one {p : ℕ} (s : Finset (Fin p)) (t : Cube01 p) :
    ∏ j ∈ s, (t j : ℝ) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc (t a : ℝ) * ∏ j ∈ s, (t j : ℝ)
      _ ≤ 1 * 1 := mul_le_mul (t a).2.2 ih (Finset.prod_nonneg fun j _ ↦ (t j).2.1) zero_le_one
      _ = 1 := one_mul 1

private lemma abs_tentOp_le_two_pow_mul_of_forall_le {p : ℕ} (H : Finset (Fin p))
    (g : Cube01 p → ℝ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t : Cube01 p, |g t| ≤ B)
    (t : Cube01 p) :
    |tentOp H g t| ≤ (2 ^ p : ℝ) * B := by
  rw [tentOp_eq_altTent]
  have hterm : ∀ S ∈ H.powerset,
      |(-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t)| ≤ B := by
    intro S _
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hprod1 : |∏ j ∈ H \ S, (t j : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (t j).2.1)]
      exact prod_unitInterval_le_one (H \ S) t
    calc |∏ j ∈ H \ S, (t j : ℝ)| * |g (faceProj S t)|
      _ ≤ 1 * B := mul_le_mul hprod1 (hB _) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have hcard_le : H.card ≤ p := (Finset.card_le_univ H).trans_eq (Fintype.card_fin p)
  have hpow_le : (2 ^ H.card : ℝ) ≤ (2 ^ p : ℝ) :=
    pow_le_pow_right₀ (by norm_num) hcard_le
  calc |∑ S ∈ H.powerset,
          (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t)|
    _ ≤ ∑ S ∈ H.powerset,
          |(-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * g (faceProj S t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ H.powerset, B := Finset.sum_le_sum hterm
    _ = (H.powerset.card : ℝ) * B := by simp
    _ = (2 ^ H.card : ℝ) * B := by simp
    _ ≤ (2 ^ p : ℝ) * B := mul_le_mul_of_nonneg_right hpow_le hB0

private lemma dist_continuousTentSqNormVec_le {p : ℕ} (f g : C(Cube01 p, ℝ)) :
    dist (continuousTentSqNormVec f) (continuousTentSqNormVec g) ≤
      ((2 ^ p : ℝ) * dist f g) * (2 * ((2 ^ p : ℝ) * ‖g‖) + (2 ^ p : ℝ) * dist f g) := by
  have hdist0 : 0 ≤ dist f g := dist_nonneg
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
  have hnorm0 : 0 ≤ ‖g‖ := norm_nonneg g
  refine (dist_pi_le_iff (by positivity)).mpr fun H ↦ ?_
  rw [continuousTentSqNormVec_apply, continuousTentSqNormVec_apply]
  change ‖(∫ u : H.1 → unitInterval, (tentOp H.1 f (faceEmbed H.1 u)) ^ 2) -
      ∫ u : H.1 → unitInterval, (tentOp H.1 g (faceEmbed H.1 u)) ^ 2‖ ≤ _
  have hint_f : Integrable (fun u : H.1 → unitInterval ↦
      (tentOp H.1 f (faceEmbed H.1 u)) ^ 2) volume := by
    have hcont_f : Continuous (fun u : H.1 → unitInterval ↦
        (tentOp H.1 f (faceEmbed H.1 u)) ^ 2) :=
      ((continuous_tentOp H.1 f.continuous).comp (continuous_faceEmbed H.1)).pow 2
    refine Integrable.of_bound hcont_f.aestronglyMeasurable
      (((2 ^ p : ℝ) * ‖f‖) ^ 2) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := abs_tentOp_le_two_pow_mul_of_forall_le H.1 f hf0
      (fun t ↦ by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm f t)
      (faceEmbed H.1 u)
    have hrhs : |2 ^ p * ‖f‖| = 2 ^ p * ‖f‖ := abs_of_nonneg (mul_nonneg (by positivity) hf0)
    exact sq_le_sq.mpr (hle.trans_eq hrhs.symm)
  have hint_g : Integrable (fun u : H.1 → unitInterval ↦
      (tentOp H.1 g (faceEmbed H.1 u)) ^ 2) volume := by
    have hcont_g : Continuous (fun u : H.1 → unitInterval ↦
        (tentOp H.1 g (faceEmbed H.1 u)) ^ 2) :=
      ((continuous_tentOp H.1 g.continuous).comp (continuous_faceEmbed H.1)).pow 2
    refine Integrable.of_bound hcont_g.aestronglyMeasurable
      (((2 ^ p : ℝ) * ‖g‖) ^ 2) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := abs_tentOp_le_two_pow_mul_of_forall_le H.1 g hnorm0
      (fun t ↦ by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm g t)
      (faceEmbed H.1 u)
    have hrhs : |2 ^ p * ‖g‖| = 2 ^ p * ‖g‖ := abs_of_nonneg (mul_nonneg (by positivity) hnorm0)
    exact sq_le_sq.mpr (hle.trans_eq hrhs.symm)
  rw [← integral_sub hint_f hint_g]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ u : H.1 → unitInterval,
      ‖(tentOp H.1 f (faceEmbed H.1 u)) ^ 2 - (tentOp H.1 g (faceEmbed H.1 u)) ^ 2‖ ≤
        ((2 ^ p : ℝ) * dist f g) * (2 * ((2 ^ p : ℝ) * ‖g‖) + (2 ^ p : ℝ) * dist f g) := by
    intro u
    rw [Real.norm_eq_abs]
    set a := tentOp H.1 f (faceEmbed H.1 u)
    set b := tentOp H.1 g (faceEmbed H.1 u)
    have hdiff_eq : a - b = tentOp H.1 (fun x ↦ f x - g x) (faceEmbed H.1 u) := by
      have hsub : (fun x ↦ f x - g x) = (f : Cube01 p → ℝ) + (-1 : ℝ) • (g : Cube01 p → ℝ) := by
        ext x; simp [sub_eq_add_neg]
      dsimp [a, b]
      rw [hsub, tentOp_add, tentOp_smul]
      simp [sub_eq_add_neg]
    have hab_diff : |a - b| ≤ (2 ^ p : ℝ) * dist f g := by
      rw [hdiff_eq]
      exact abs_tentOp_le_two_pow_mul_of_forall_le H.1 _ hdist0
        (fun t ↦ by
          rw [← Real.dist_eq]
          exact ContinuousMap.dist_apply_le_dist t) _
    have hb_le : |b| ≤ (2 ^ p : ℝ) * ‖g‖ :=
      abs_tentOp_le_two_pow_mul_of_forall_le H.1 _ hnorm0
        (fun t ↦ by
          rw [← Real.norm_eq_abs]
          exact ContinuousMap.norm_coe_le_norm g t) _
    have hsum_le : |a + b| ≤ 2 * ((2 ^ p : ℝ) * ‖g‖) + (2 ^ p : ℝ) * dist f g := by
      have htri := abs_add_le (a - b) (2 * b)
      have heq : (a - b) + 2 * b = a + b := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hsq_eq : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [hsq_eq, abs_mul]
    exact mul_le_mul hab_diff hsum_le (abs_nonneg _) (by positivity)
  calc ∫ u : H.1 → unitInterval,
          ‖(tentOp H.1 f (faceEmbed H.1 u)) ^ 2 - (tentOp H.1 g (faceEmbed H.1 u)) ^ 2‖
    _ ≤ ∫ _u : H.1 → unitInterval,
          ((2 ^ p : ℝ) * dist f g) * (2 * ((2 ^ p : ℝ) * ‖g‖) + (2 ^ p : ℝ) * dist f g) :=
        integral_mono (hint_f.sub hint_g).norm (integrable_const _) hpt
    _ = ((2 ^ p : ℝ) * dist f g) * (2 * ((2 ^ p : ℝ) * ‖g‖) + (2 ^ p : ℝ) * dist f g) := by
        simp [integral_const, probReal_univ]

@[fun_prop]
theorem continuous_continuousTentSqNormVec {p : ℕ} :
    Continuous (continuousTentSqNormVec (p := p)) := by
  rw [Metric.continuous_iff]
  intro g ε hε
  let A : ℝ := 2 * ((2 ^ p : ℝ) * ‖g‖) + 1
  have hA : 0 < A := by positivity
  let δ : ℝ := min ((2 ^ p : ℝ)⁻¹) (ε / (2 * (2 ^ p : ℝ) * A))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun f hf ↦ ?_⟩
  have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  have h2p_δ : (2 ^ p : ℝ) * δ ≤ 1 := by
    calc (2 ^ p : ℝ) * δ
      _ ≤ (2 ^ p : ℝ) * (2 ^ p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) h2p_pos.le
      _ = 1 := mul_inv_cancel₀ h2p_pos.ne'
  have h2p_dist : (2 ^ p : ℝ) * dist f g ≤ 1 :=
    (mul_le_mul_of_nonneg_left hf.le h2p_pos.le).trans h2p_δ
  have hfac2 : 2 * ((2 ^ p : ℝ) * ‖g‖) + (2 ^ p : ℝ) * dist f g ≤ A := by
    dsimp [A]; linarith
  have hdist_lt : dist f g < ε / (2 * (2 ^ p : ℝ) * A) :=
    lt_of_lt_of_le hf (min_le_right _ _)
  calc dist (continuousTentSqNormVec f) (continuousTentSqNormVec g)
    _ ≤ ((2 ^ p : ℝ) * dist f g) * (2 * ((2 ^ p : ℝ) * ‖g‖) + (2 ^ p : ℝ) * dist f g) :=
        dist_continuousTentSqNormVec_le f g
    _ ≤ ((2 ^ p : ℝ) * dist f g) * A :=
        mul_le_mul_of_nonneg_left hfac2 (by positivity)
    _ < ((2 ^ p : ℝ) * (ε / (2 * (2 ^ p : ℝ) * A))) * A :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdist_lt h2p_pos) hA
    _ = ε / 2 := by
        field_simp [h2p_pos.ne', hA.ne']
    _ < ε := half_lt_self hε

private lemma measurable_empiricalTentSqNorm {p : ℕ} (n : ℕ) (H : Finset (Fin p)) :
    Measurable (fun U : Fin n → Cube01 p ↦ empiricalTentSqNorm n U H) := by
  simp_rw [empiricalTentSqNorm_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun h _ ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_prod H fun j _ ↦ ?_)
  have hm_h : Measurable (fun U : Fin n → Cube01 p ↦ (U h j : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_pi_apply h))
  have hm_i : Measurable (fun U : Fin n → Cube01 p ↦ (U i j : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact (((hm_h.pow_const 2).add (hm_i.pow_const 2)).div_const 2).sub (hm_h.max hm_i)
    |>.add measurable_const

private lemma measurable_empiricalTentSqNormVec {p : ℕ} (n : ℕ) :
    Measurable (empiricalTentSqNormVec (p := p) n) :=
  measurable_pi_iff.mpr fun H ↦ measurable_empiricalTentSqNorm n H.1

private lemma tendstoInDistribution_cubeMultilinearInterp_null {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Cube01 p} (hU_meas : ∀ i : ℕ, Measurable (U i))
    (hU_indep : iIndepFun U P) (hU_law : ∀ i : ℕ, P.map (U i) = volume) :
    TendstoInDistribution
      (fun n ω ↦ cubeMultilinearInterp n
        (cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω))
      atTop (id : C(Cube01 p, ℝ) → C(Cube01 p, ℝ)) (fun _ ↦ P)
      (pinnedBridgeLaw (volume : Measure (Cube01 p)) continuous_cubeCdf_volume :
        Measure C(Cube01 p, ℝ)) := by
  have hind_row (n : ℕ) : iIndepFun ((Finset.range n).restrict U) P :=
    hU_indep.precomp (g := fun i : Finset.range n ↦ i.1) Subtype.val_injective
  have hiid_row (n : ℕ) : ∀ i < n, P.map (U i) = P.map (U 0) := fun i _ ↦ by
    rw [hU_law i, hU_law 0]
  have hlip_row (n : ℕ) : HasLipschitzCubeMarginals (P.map (U 0)) := by
    rw [hU_law 0]; exact hasLipschitzCubeMarginals_volume
  have htight : IsTightMeasureSet (Set.range fun n ↦ P.map fun ω ↦
      cubeMultilinearInterp n
        (cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω)) := by
    simpa only [hU_law 0] using
      isTightMeasureSet_range_map_cubeMultilinearInterp (fun n ↦ n)
        (fun _ i _ ↦ hU_meas i) hind_row hiid_row hlip_row
  refine tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset.mpr
    ⟨htight, fun T ↦ ?_⟩
  have hfin := tendstoInDistribution_evalFinset_cubeEmpiricalProcess (l := p)
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) tendsto_id
    (fun _ i _ ↦ hU_meas i) hind_row hiid_row continuous_cubeCdf_volume
    (fun x ↦ tendsto_const_nhds.congr fun n ↦ by rw [hU_law 0]) T
  simp_rw [hU_law 0] at hfin
  let W_n (n : ℕ) (ω : Ω) : C(Cube01 p, ℝ) :=
    cubeMultilinearInterp n (cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω)
  have hWn_meas (n : ℕ) : Measurable (W_n n) :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
      Finset.measurable_sum _ fun m _ ↦ measurable_const.mul <|
        measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (measurable_cubeQuadrantIndicator _).comp (hU_meas i))).sub measurable_const)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hfin
    (fun n ↦ ((ContinuousMap.measurable_evalFinset T).comp (hWn_meas n)).aemeasurable)
    fun ε hε ↦ ?_
  have hdisc := tendsto_measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge (l := p)
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) tendsto_id
    (fun _ i _ ↦ hU_meas i) hind_row hiid_row hlip_row hε
  simp_rw [hU_law 0] at hdisc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdisc
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  have hbdd : BddAbove (Set.range fun x : Cube01 p ↦
      |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω x - W_n n ω x|) := by
    refine ⟨√(n : ℝ) + 1 + ‖W_n n ω‖, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    have h1 : |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω x| ≤
        √(n : ℝ) + 1 := by
      rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr ?_)).trans
        (le_add_of_nonneg_right zero_le_one)
      have hc0 := cubeEmpiricalCdf_nonneg n U ω x
      have hc1 := cubeEmpiricalCdf_le_one n U ω x
      have hf0 := cubeCdf_nonneg (volume : Measure (Cube01 p)) x
      have hf1 := cubeCdf_le_one (volume : Measure (Cube01 p)) x
      constructor <;> linarith
    have h2 : |W_n n ω x| ≤ ‖W_n n ω‖ := ContinuousMap.norm_coe_le_norm (W_n n ω) x
    linarith [abs_sub (cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω x)
      (W_n n ω x)]
  have hnonneg : 0 ≤ sSup (Set.range fun x : Cube01 p ↦
      |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω x - W_n n ω x|) :=
    le_csSup_of_le hbdd ⟨0, rfl⟩ (abs_nonneg _)
  refine hω.trans ((dist_pi_le_iff hnonneg).mpr fun a ↦ ?_)
  simpa [Real.dist_eq, abs_sub_comm, ContinuousMap.evalFinset_apply, W_n] using
    le_csSup hbdd ⟨a.1, rfl⟩

/-- **Asymptotic null weak convergence of the empirical $H$-tent squared norms (Section 3.1)**:
for i.i.d. uniform observations $\mathbf{U}_1, \mathbf{U}_2, \dots$ on
`Cube01 p`, the vector $(\|T_{n,H}\|^2)_{H \neq \emptyset}$ converges in distribution as
$n \to \infty$ to $(\|\mathcal{T}_H W_0\|_{L^2(C_H)}^2)_{H \neq \emptyset}$ where $W_0$ has the
canonical pinned Brownian sheet law `pinnedBridgeLaw volume continuous_cubeCdf_volume`. -/
theorem tendstoInDistribution_empiricalTentSqNormVec_null {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Cube01 p} (hU_meas : ∀ i : ℕ, Measurable (U i))
    (hU_indep : iIndepFun U P) (hU_law : ∀ i : ℕ, P.map (U i) = volume) :
    TendstoInDistribution
      (fun n ω ↦ empiricalTentSqNormVec n (fun i : Fin n ↦ U i.1 ω))
      atTop (continuousTentSqNormVec (p := p)) (fun _ ↦ P)
      (pinnedBridgeLaw (volume : Measure (Cube01 p)) continuous_cubeCdf_volume :
        Measure C(Cube01 p, ℝ)) := by
  let W_n (n : ℕ) (ω : Ω) : C(Cube01 p, ℝ) :=
    cubeMultilinearInterp n (cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω)
  have hW_conv := tendstoInDistribution_cubeMultilinearInterp_null hU_meas hU_indep hU_law
  have hT_conv : TendstoInDistribution (fun n ω ↦ continuousTentSqNormVec (W_n n ω)) atTop
      (continuousTentSqNormVec (p := p)) (fun _ ↦ P)
      (pinnedBridgeLaw (volume : Measure (Cube01 p)) continuous_cubeCdf_volume :
        Measure C(Cube01 p, ℝ)) :=
    hW_conv.continuous_comp continuous_continuousTentSqNormVec
  have h_meas_emp (n : ℕ) :
      Measurable (fun ω ↦ empiricalTentSqNormVec n (fun i : Fin n ↦ U i.1 ω)) :=
    (measurable_empiricalTentSqNormVec n).comp
      (measurable_pi_iff.mpr fun i : Fin n ↦ hU_meas i.1)
  have hind_row (n : ℕ) : iIndepFun ((Finset.range n).restrict U) P :=
    hU_indep.precomp (g := fun i : Finset.range n ↦ i.1) Subtype.val_injective
  have hiid_row (n : ℕ) : ∀ i < n, P.map (U i) = P.map (U 0) := fun i _ ↦ by
    rw [hU_law i, hU_law 0]
  have hlip_row (n : ℕ) : HasLipschitzCubeMarginals (P.map (U 0)) := by
    rw [hU_law 0]; exact hasLipschitzCubeMarginals_volume
  have htight : IsTightMeasureSet (Set.range fun n ↦ P.map (W_n n)) := by
    simpa only [W_n, hU_law 0] using
      isTightMeasureSet_range_map_cubeMultilinearInterp (fun n ↦ n)
        (fun _ i _ ↦ hU_meas i) hind_row hiid_row hlip_row
  have hzero_null : P {ω : Ω | ∃ (i : ℕ) (j : Fin p), (U i ω j : ℝ) = 0} = 0 := by
    rw [show {ω : Ω | ∃ (i : ℕ) (j : Fin p), (U i ω j : ℝ) = 0} =
        ⋃ (i : ℕ) (j : Fin p), {ω : Ω | (U i ω j : ℝ) = 0} by ext ω; simp]
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
    have hm_coord : Measurable (fun u : Cube01 p ↦ (u j : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply j)
    have hpre : {ω : Ω | (U i ω j : ℝ) = 0} =
        ((fun u : Cube01 p ↦ (u j : ℝ)) ∘ U i) ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply (hm_coord.comp (hU_meas i)) (measurableSet_singleton 0),
      ← Measure.map_map hm_coord (hU_meas i), hU_law i]
    have hproj : ((volume : Measure (Cube01 p)).map (fun u : Cube01 p ↦ (u j : ℝ))) =
        (volume : Measure unitInterval).map ((↑) : unitInterval → ℝ) := by
      change ((Measure.pi (fun _ : Fin p ↦ (volume : Measure unitInterval))).map
        (((↑) : unitInterval → ℝ) ∘ Function.eval j)) = _
      rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply j),
        (measurePreserving_eval (fun _ : Fin p ↦ (volume : Measure unitInterval)) j).map_eq]
    rw [hproj, unitInterval.measurePreserving_coe.map_eq,
      Measure.restrict_apply (measurableSet_singleton 0)]
    simp
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hT_conv
    (fun n ↦ (h_meas_emp n).aemeasurable) fun ε hε ↦ ?_
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨K, hK_comp, hK_meas⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
  obtain ⟨M, hM_pos, hK_bdd⟩ := hK_comp.isBounded.exists_pos_norm_le
  have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  let B : ℝ := 2 * ((2 ^ p : ℝ) * M) + 1
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min ((2 ^ p : ℝ)⁻¹) (ε / (2 * (2 ^ p : ℝ) * B))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hdisc := tendsto_measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge (l := p)
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) tendsto_id
    (fun _ i _ ↦ hU_meas i) hind_row hiid_row hlip_row hδ
  simp_rw [hU_law 0] at hdisc
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdisc (η / 2) (half_pos hη)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
  have hdisc_n : P.real {ω : Ω | δ ≤ sSup (Set.range fun x : Cube01 p ↦
      |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω x - W_n n ω x|)} <
      η / 2 := by
    have h1 := hN₀ n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    exact h1
  let E_zero : Set Ω := {ω : Ω | ∃ (i : ℕ) (j : Fin p), (U i ω j : ℝ) = 0}
  let E_comp : Set Ω := {ω : Ω | W_n n ω ∉ K}
  let E_disc : Set Ω := {ω : Ω | δ ≤ sSup (Set.range fun x : Cube01 p ↦
      |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω x - W_n n ω x|)}
  have hsub : {ω : Ω | ε ≤ dist (empiricalTentSqNormVec n (fun i : Fin n ↦ U i.1 ω))
      (continuousTentSqNormVec (W_n n ω))} ⊆ E_zero ∪ E_comp ∪ E_disc := by
    intro ω hω
    by_cases h0 : ω ∈ E_zero
    · exact Or.inl (Or.inl h0)
    · by_cases hK : ω ∈ E_comp
      · exact Or.inl (Or.inr hK)
      · by_cases hD : ω ∈ E_disc
        · exact Or.inr hD
        · exfalso
          have hlt_δ : sSup (Set.range fun x : Cube01 p ↦
              |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω x -
                W_n n ω x|) < δ := lt_of_not_ge hD
          have hU_pos : ∀ (i : Fin n) (j : Fin p), 0 < (U i.1 ω j : ℝ) := by
            intro i j
            have hne : (U i.1 ω j : ℝ) ≠ 0 := fun heq ↦ h0 ⟨i.1, j, heq⟩
            exact lt_of_le_of_ne (U i.1 ω j).2.1 hne.symm
          have hWK : W_n n ω ∈ K := not_not.mp hK
          have hW_norm : ‖W_n n ω‖ ≤ M := hK_bdd (W_n n ω) hWK
          have hdiff_pt : ∀ x : Cube01 p,
              |empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) x - W_n n ω x| ≤ δ := by
            intro x
            rw [empiricalProcessSample_eq_cubeEmpiricalProcess]
            have hbdd : BddAbove (Set.range fun z : Cube01 p ↦
                |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω z -
                  W_n n ω z|) := by
              refine ⟨√(n : ℝ) + 1 + ‖W_n n ω‖, fun _ ⟨z, hz⟩ ↦ hz ▸ ?_⟩
              have h1 : |cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω z| ≤
                  √(n : ℝ) + 1 := by
                rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr ?_)).trans
                  (le_add_of_nonneg_right zero_le_one)
                have hc0 := cubeEmpiricalCdf_nonneg n U ω z
                have hc1 := cubeEmpiricalCdf_le_one n U ω z
                have hf0 := cubeCdf_nonneg (volume : Measure (Cube01 p)) z
                have hf1 := cubeCdf_le_one (volume : Measure (Cube01 p)) z
                constructor <;> linarith
              have h2 : |W_n n ω z| ≤ ‖W_n n ω‖ := ContinuousMap.norm_coe_le_norm (W_n n ω) z
              linarith [abs_sub
                (cubeEmpiricalProcess n U (cubeCdf (volume : Measure (Cube01 p))) ω z)
                (W_n n ω z)]
            exact (le_csSup hbdd ⟨x, rfl⟩).trans hlt_δ.le
          have hdist_vec :
              dist (empiricalTentSqNormVec n (fun i : Fin n ↦ U i.1 ω))
                (continuousTentSqNormVec (W_n n ω)) ≤
              ((2 ^ p : ℝ) * δ) * (2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ) := by
            refine (dist_pi_le_iff (by positivity)).mpr fun H ↦ ?_
            rw [Real.dist_eq, empiricalTentSqNormVec_apply, continuousTentSqNormVec_apply,
              ← integral_sq_empiricalTent (by omega : 0 < n),
              ← tentOp_empiricalProcessSample (by omega : 0 < n) hU_pos H.2]
            have hint_e : Integrable (fun u : H.1 → unitInterval ↦
                (tentOp H.1 (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω))
                  (faceEmbed H.1 u)) ^ 2) volume := by
              have hmeas_t : Measurable (tentOp H.1
                  (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω))) := by
                have heq : tentOp H.1 (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω)) =
                    fun t ↦ ∑ S ∈ H.1.powerset,
                      (-1 : ℝ) ^ (H.1.card - S.card) * (∏ j ∈ H.1 \ S, (t j : ℝ)) *
                        empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) (faceProj S t) :=
                  funext (tentOp_eq_altTent H.1 _)
                rw [heq]
                refine Finset.measurable_sum _ fun S _ ↦ ?_
                refine (measurable_const.mul (Finset.measurable_prod _ fun j _ ↦
                  measurable_subtype_coe.comp (measurable_pi_apply j))).mul ?_
                simp_rw [empiricalProcessSample_apply]
                refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Measurable.sub ?_ ?_)
                · have hset : (fun t : Cube01 p ↦
                      cubeQuadrantIndicator (faceProj S t) (U i.1 ω)) =
                      (Set.Ici (U i.1 ω)).indicator (fun _ ↦ (1 : ℝ)) ∘ faceProj S := by
                    ext t
                    by_cases ht : U i.1 ω ∈ cubeQuadrant (faceProj S t)
                    · rw [cubeQuadrantIndicator_of_mem ht]
                      have hm : faceProj S t ∈ Set.Ici (U i.1 ω) := ht
                      simp [hm]
                    · rw [cubeQuadrantIndicator_of_notMem ht]
                      have hm : faceProj S t ∉ Set.Ici (U i.1 ω) := ht
                      simp [hm]
                  rw [hset]
                  exact (measurable_const.indicator measurableSet_Ici).comp
                    (continuous_faceProj S).measurable
                · have hcp : (fun t : Cube01 p ↦ coordProd (faceProj S t)) =
                      (fun x : Cube01 p ↦ ∏ j : Fin p, (x j : ℝ)) ∘ faceProj S := by
                    ext t; exact coordProd_def (faceProj S t)
                  rw [hcp]
                  exact (Finset.measurable_prod Finset.univ fun j _ ↦
                    measurable_subtype_coe.comp (measurable_pi_apply j)).comp
                      (continuous_faceProj S).measurable
              refine Integrable.of_bound
                ((hmeas_t.comp (continuous_faceEmbed H.1).measurable).pow_const
                  2).aestronglyMeasurable
                (((2 ^ p : ℝ) * (√(n : ℝ) + 1)) ^ 2) (ae_of_all _ fun u ↦ ?_)
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have hle : |tentOp H.1 (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω))
                  (faceEmbed H.1 u)| ≤ (2 ^ p : ℝ) * (√(n : ℝ) + 1) := by
                refine abs_tentOp_le_two_pow_mul_of_forall_le H.1 _ (by positivity) (fun t ↦ ?_) _
                rw [empiricalProcessSample_eq_cubeEmpiricalProcess, cubeEmpiricalProcess_def,
                  abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr ?_)).trans
                  (le_add_of_nonneg_right zero_le_one)
                have hc0 := cubeEmpiricalCdf_nonneg n U ω t
                have hc1 := cubeEmpiricalCdf_le_one n U ω t
                have hf0 := cubeCdf_nonneg (volume : Measure (Cube01 p)) t
                have hf1 := cubeCdf_le_one (volume : Measure (Cube01 p)) t
                constructor <;> linarith
              have hnonneg_b : (0 : ℝ) ≤ (2 ^ p : ℝ) * (√(n : ℝ) + 1) := by positivity
              exact sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg_b]; exact hle)
            have hint_w : Integrable (fun u : H.1 → unitInterval ↦
                (tentOp H.1 (W_n n ω) (faceEmbed H.1 u)) ^ 2) volume := by
              refine Integrable.of_bound
                (((continuous_tentOp H.1 (W_n n ω).continuous).comp
                  (continuous_faceEmbed H.1)).pow 2).aestronglyMeasurable
                (((2 ^ p : ℝ) * ‖W_n n ω‖) ^ 2) (ae_of_all _ fun u ↦ ?_)
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have hle : |tentOp H.1 (W_n n ω) (faceEmbed H.1 u)| ≤ (2 ^ p : ℝ) * ‖W_n n ω‖ :=
                abs_tentOp_le_two_pow_mul_of_forall_le H.1 _ (norm_nonneg _) (fun t ↦ by
                  rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (W_n n ω) t) _
              have hnonneg_w : (0 : ℝ) ≤ (2 ^ p : ℝ) * ‖W_n n ω‖ := by positivity
              exact sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg_w]; exact hle)
            change |(∫ u : H.1 → unitInterval,
                (tentOp H.1 (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω))
                  (faceEmbed H.1 u)) ^ 2) -
              (∫ u : H.1 → unitInterval, (tentOp H.1 (W_n n ω) (faceEmbed H.1 u)) ^ 2)| ≤ _
            rw [← integral_sub hint_e hint_w, ← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans ?_
            have hpt : ∀ u : H.1 → unitInterval,
                ‖(tentOp H.1 (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω))
                    (faceEmbed H.1 u)) ^ 2 -
                  (tentOp H.1 (W_n n ω) (faceEmbed H.1 u)) ^ 2‖ ≤
                ((2 ^ p : ℝ) * δ) * (2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ) := by
              intro u
              rw [Real.norm_eq_abs]
              set a := tentOp H.1 (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω))
                (faceEmbed H.1 u)
              set b := tentOp H.1 (W_n n ω) (faceEmbed H.1 u)
              have hdiff_eq : a - b = tentOp H.1
                  (fun x ↦ empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) x - W_n n ω x)
                  (faceEmbed H.1 u) := by
                have hsub :
                    (fun x ↦ empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) x - W_n n ω x) =
                    empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) +
                      (-1 : ℝ) • (W_n n ω : Cube01 p → ℝ) := by
                  ext x; simp [sub_eq_add_neg]
                dsimp [a, b]
                rw [hsub, tentOp_add, tentOp_smul]
                simp [sub_eq_add_neg]
              have hab_diff : |a - b| ≤ (2 ^ p : ℝ) * δ := by
                rw [hdiff_eq]
                exact abs_tentOp_le_two_pow_mul_of_forall_le H.1 _ hδ.le hdiff_pt _
              have hb_le : |b| ≤ (2 ^ p : ℝ) * ‖W_n n ω‖ :=
                abs_tentOp_le_two_pow_mul_of_forall_le H.1 _ (norm_nonneg _)
                  (fun t ↦ by
                    rw [← Real.norm_eq_abs]
                    exact ContinuousMap.norm_coe_le_norm (W_n n ω) t) _
              have hsum_le : |a + b| ≤ 2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ := by
                have htri := abs_add_le (a - b) (2 * b)
                have heq : (a - b) + 2 * b = a + b := by ring
                rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
                linarith
              have hsq_eq : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
              rw [hsq_eq, abs_mul]
              exact mul_le_mul hab_diff hsum_le (abs_nonneg _) (by positivity)
            calc ∫ u : H.1 → unitInterval,
                    ‖(tentOp H.1 (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω))
                        (faceEmbed H.1 u)) ^ 2 -
                      (tentOp H.1 (W_n n ω) (faceEmbed H.1 u)) ^ 2‖
              _ ≤ ∫ _u : H.1 → unitInterval,
                    ((2 ^ p : ℝ) * δ) * (2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ) :=
                  integral_mono (hint_e.sub hint_w).norm (integrable_const _) hpt
              _ = ((2 ^ p : ℝ) * δ) * (2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ) := by
                  simp [integral_const, probReal_univ]
          have h2p_δ : (2 ^ p : ℝ) * δ ≤ 1 := by
            calc (2 ^ p : ℝ) * δ
              _ ≤ (2 ^ p : ℝ) * (2 ^ p : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_left (min_le_left _ _) h2p_pos.le
              _ = 1 := mul_inv_cancel₀ h2p_pos.ne'
          have hfac2 : 2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ ≤ B := by
            dsimp [B]
            nlinarith
          have hlt_eps :
              ((2 ^ p : ℝ) * δ) * (2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ) < ε := by
            calc ((2 ^ p : ℝ) * δ) * (2 * ((2 ^ p : ℝ) * ‖W_n n ω‖) + (2 ^ p : ℝ) * δ)
              _ ≤ ((2 ^ p : ℝ) * δ) * B := mul_le_mul_of_nonneg_left hfac2 (by positivity)
              _ ≤ ((2 ^ p : ℝ) * (ε / (2 * (2 ^ p : ℝ) * B))) * B :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (min_le_right _ _) h2p_pos.le) hB_pos.le
              _ = ε / 2 := by field_simp [h2p_pos.ne', hB_pos.ne']
              _ < ε := half_lt_self hε
          have hω' : ε ≤ dist (empiricalTentSqNormVec n (fun i : Fin n ↦ U i.1 ω))
              (continuousTentSqNormVec (W_n n ω)) := hω
          linarith
  have hE0_real : P.real E_zero = 0 := by
    rw [measureReal_def, hzero_null, ENNReal.toReal_zero]
  have hEK_real : P.real E_comp ≤ η / 2 := by
    have hpre : E_comp = W_n n ⁻¹' Kᶜ := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable (hW_conv.forall_aemeasurable n)
      hK_comp.isClosed.measurableSet.compl]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hη).le (hK_meas _ ⟨n, rfl⟩)
  have hunion := measureReal_mono (μ := P) hsub
  have hsubadd : P.real (E_zero ∪ E_comp ∪ E_disc) ≤
      P.real E_zero + P.real E_comp + P.real E_disc :=
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Asymptotic marginal $p$-value $p_{n,H} = 1 - P_H(\|T_{n,H}\|^2)$ (Eq. (3)). -/
def asympTentPValue {p : ℕ} (H : Finset (Fin p)) (x : ℝ) : ℝ :=
  1 - brownianTentSqNormCdf H x

theorem asympTentPValue_def {p : ℕ} (H : Finset (Fin p)) (x : ℝ) :
    asympTentPValue H x = 1 - brownianTentSqNormCdf H x := (rfl)

@[simp]
theorem asympTentPValue_apply {p : ℕ} (H : Finset (Fin p)) (x : ℝ) :
    asympTentPValue H x = 1 - brownianTentSqNormCdf H x := (rfl)

theorem asympTentPValue_nonneg {p : ℕ} (H : Finset (Fin p)) (x : ℝ) : 0 ≤ asympTentPValue H x :=
  sub_nonneg.mpr (brownianTentSqNormCdf_le_one H x)

theorem asympTentPValue_le_one {p : ℕ} (H : Finset (Fin p)) (x : ℝ) : asympTentPValue H x ≤ 1 :=
  sub_le_self 1 (brownianTentSqNormCdf_nonneg H x)

theorem asympTentPValue_pos {p : ℕ} {H : Finset (Fin p)} (hH : H.Nonempty) (x : ℝ) :
    0 < asympTentPValue H x := sub_pos.mpr (brownianTentSqNormCdf_lt_one hH x)

theorem antitone_asympTentPValue {p : ℕ} (H : Finset (Fin p)) : Antitone (asympTentPValue H) :=
  fun _ _ hxy ↦ sub_le_sub_left (monotone_brownianTentSqNormCdf H hxy) 1

@[fun_prop]
theorem continuous_asympTentPValue {p : ℕ} {H : Finset (Fin p)} (hH : H.Nonempty) :
    Continuous (asympTentPValue H) := continuous_const.sub (continuous_brownianTentSqNormCdf hH)

/-- Asymptotic minimum test statistic $\mathbf{p}_{\min} = \min_{H \neq \emptyset} p_{n,H}$
(Section 3.1). -/
def asympMinPValue {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) : ℝ :=
  sInf (Set.range fun H : {H : Finset (Fin p) // H.Nonempty} ↦ asympTentPValue H.1 (v H))

theorem asympMinPValue_def {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) :
    asympMinPValue v =
      sInf (Set.range fun H : {H : Finset (Fin p) // H.Nonempty} ↦ asympTentPValue H.1 (v H)) :=
  (rfl)

/-- Asymptotic significance level $\alpha = 1 - (1 - c)^{2^p - 1}$ of the minimum asymptotic test
(`m-as-test`, Section 3.1). -/
def asympMinLevel (p : ℕ) (c : ℝ) : ℝ :=
  1 - (1 - c) ^ (2 ^ p - 1)

theorem asympMinLevel_def (p : ℕ) (c : ℝ) :
    asympMinLevel p c = 1 - (1 - c) ^ (2 ^ p - 1) := (rfl)

@[simp]
theorem asympMinLevel_apply (p : ℕ) (c : ℝ) :
    asympMinLevel p c = 1 - (1 - c) ^ (2 ^ p - 1) := (rfl)

/-- Rejection region $\mathbf{p}_{\min} < c$ of the minimum asymptotic test (`m-as-test`,
Section 3.1). -/
def asympMinTestReject {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) (c : ℝ) : Prop :=
  asympMinPValue v < c

theorem asympMinTestReject_def {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) (c : ℝ) :
    asympMinTestReject v c ↔ asympMinPValue v < c := Iff.rfl

/-- Asymptotic sum test statistic $\mathbf{S} = \sum_{H \neq \emptyset} Q_1(1 - p_{n,H})$
(Section 3.1). -/
def asympSumStat {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) : ℝ :=
  ∑ H : {H : Finset (Fin p) // H.Nonempty},
    (TauCeti.Probability.chiSquaredMeasure 1).quantile (brownianTentSqNormCdf H.1 (v H))

theorem asympSumStat_def {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) :
    asympSumStat v =
      ∑ H : {H : Finset (Fin p) // H.Nonempty},
        (TauCeti.Probability.chiSquaredMeasure 1).quantile (brownianTentSqNormCdf H.1 (v H)) :=
  (rfl)

@[simp]
theorem asympSumStat_apply {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) :
    asympSumStat v =
      ∑ H : {H : Finset (Fin p) // H.Nonempty},
        (TauCeti.Probability.chiSquaredMeasure 1).quantile (brownianTentSqNormCdf H.1 (v H)) :=
  (rfl)

/-- Critical value $Q_{2^p - 1}(1 - \alpha)$ of the sum asymptotic test (`s-as-test`,
Section 3.1). -/
def asympSumCriticalValue (p : ℕ) (α : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure ((2 ^ p - 1 : ℕ) : ℝ)).quantile (1 - α)

theorem asympSumCriticalValue_def (p : ℕ) (α : ℝ) :
    asympSumCriticalValue p α =
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ p - 1 : ℕ) : ℝ)).quantile (1 - α) := (rfl)

@[simp]
theorem asympSumCriticalValue_apply (p : ℕ) (α : ℝ) :
    asympSumCriticalValue p α =
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ p - 1 : ℕ) : ℝ)).quantile (1 - α) := (rfl)

/-- Rejection region $\mathbf{S} > Q_{2^p - 1}(1 - \alpha)$ of the sum asymptotic test
(`s-as-test`, Section 3.1). -/
def asympSumTestReject {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) (α : ℝ) : Prop :=
  asympSumCriticalValue p α < asympSumStat v

theorem asympSumTestReject_def {p : ℕ} (v : {H : Finset (Fin p) // H.Nonempty} → ℝ) (α : ℝ) :
    asympSumTestReject v α ↔ asympSumCriticalValue p α < asympSumStat v := Iff.rfl

/-! ### 2. Finite-Sample Monte Carlo m-Test, s-Test, and Partial Tests (Sections 3.2 & 3.3) -/

/-- Partial subset family $\mathcal{H} = \{H \subset J \mid 1 \le \#H \le h\}$ used in the
full ($h = p$) and partial ($h < p$) finite-sample tests (Section 3.3,
Figure `\label{eldiag}`). -/
def partialSubsetFamily (p h : ℕ) : Finset (Finset (Fin p)) :=
  Finset.univ.filter (fun H ↦ 1 ≤ H.card ∧ H.card ≤ h)

theorem partialSubsetFamily_def (p h : ℕ) :
    partialSubsetFamily p h = Finset.univ.filter (fun H ↦ 1 ≤ H.card ∧ H.card ≤ h) := (rfl)

@[simp]
theorem mem_partialSubsetFamily_iff {p h : ℕ} {H : Finset (Fin p)} :
    H ∈ partialSubsetFamily p h ↔ 1 ≤ H.card ∧ H.card ≤ h := by
  simp [partialSubsetFamily]

theorem nonempty_of_mem_partialSubsetFamily {p h : ℕ} {H : Finset (Fin p)}
    (hH : H ∈ partialSubsetFamily p h) : H.Nonempty :=
  Finset.card_pos.mp (Nat.succ_le_iff.mp (mem_partialSubsetFamily_iff.mp hH).1)

theorem partialSubsetFamily_nonempty {p h : ℕ} (hp : 1 ≤ p) (hh : 1 ≤ h) :
    (partialSubsetFamily p h).Nonempty := by
  refine ⟨{⟨0, hp⟩}, mem_partialSubsetFamily_iff.mpr ?_⟩
  simp [hh]

/-- For $h = p$, `partialSubsetFamily p p` coincides with the full family of all nonempty subsets
of `Fin p` (Section 3.2, Step 1 of `\label{m-test}`). -/
theorem partialSubsetFamily_self (p : ℕ) :
    partialSubsetFamily p p = Finset.univ.filter Finset.Nonempty := by
  ext H
  rw [mem_partialSubsetFamily_iff, Finset.mem_filter]
  have hle : H.card ≤ p := by simpa using Finset.card_le_univ H
  rw [Finset.one_le_card]
  exact ⟨fun ⟨h1, _⟩ ↦ ⟨Finset.mem_univ H, h1⟩, fun ⟨_, hne⟩ ↦ ⟨hne, hle⟩⟩

/-- Cardinality $\#\mathcal{H} = 2^p - 1$ of the full subset family `partialSubsetFamily p p`. -/
theorem card_partialSubsetFamily_self (p : ℕ) :
    (partialSubsetFamily p p).card = 2 ^ p - 1 := by
  rw [partialSubsetFamily_self]
  have huniv : (Finset.univ : Finset (Finset (Fin p))) =
      insert ∅ ((Finset.univ : Finset (Finset (Fin p))).filter Finset.Nonempty) := by
    ext H; simp [Finset.nonempty_iff_ne_empty]; tauto
  have hnot : (∅ : Finset (Fin p)) ∉
      (Finset.univ : Finset (Finset (Fin p))).filter Finset.Nonempty := by
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.not_nonempty_empty, and_false,
      not_false_eq_true]
  have hcard : (Finset.univ : Finset (Finset (Fin p))).card =
      1 + ((Finset.univ : Finset (Finset (Fin p))).filter Finset.Nonempty).card := by
    conv_lhs => rw [huniv]
    rw [Finset.card_insert_of_notMem hnot, add_comm]
  have huniv_card : (Finset.univ : Finset (Finset (Fin p))).card = 2 ^ p := by
    rw [Finset.card_univ, Fintype.card_finset (α := Fin p), Fintype.card_fin]
  omega

theorem mem_partialSubsetFamily_one_iff {p : ℕ} {H : Finset (Fin p)} :
    H ∈ partialSubsetFamily p 1 ↔ ∃ j : Fin p, H = {j} := by
  rw [mem_partialSubsetFamily_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ Finset.card_eq_one.mp (le_antisymm h2 h1), by rintro ⟨j, rfl⟩; simp⟩

/-- Monte Carlo $p$-value estimate
$\hat p_{n,H} = \frac{\sum_{r=1}^R \mathbf{1}_{\{\|T_H^r\|^2 > \|T_{n,H}\|^2\}} + 1}{R + 1}$
(Section 3.2, Step 5 of `\label{m-test}`, Figure `\label{eldiag}`). -/
def mcTentPValue {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (H : Finset (Fin p)) : ℝ :=
  ((Finset.univ.filter (fun r : Fin R ↦
      empiricalTentSqNorm n X H < empiricalTentSqNorm n (U_mc r) H)).card + 1 : ℝ) /
    ((R : ℝ) + 1)

theorem mcTentPValue_def {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (H : Finset (Fin p)) :
    mcTentPValue X U_mc H =
      ((Finset.univ.filter (fun r : Fin R ↦
          empiricalTentSqNorm n X H < empiricalTentSqNorm n (U_mc r) H)).card + 1 : ℝ) /
        ((R : ℝ) + 1) := (rfl)

@[simp]
theorem mcTentPValue_apply {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (H : Finset (Fin p)) :
    mcTentPValue X U_mc H =
      ((Finset.univ.filter (fun r : Fin R ↦
          empiricalTentSqNorm n X H < empiricalTentSqNorm n (U_mc r) H)).card + 1 : ℝ) /
        ((R : ℝ) + 1) := (rfl)

theorem mcTentPValue_pos {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (H : Finset (Fin p)) :
    0 < mcTentPValue X U_mc H := by
  rw [mcTentPValue_def]; positivity

theorem mcTentPValue_le_one {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (H : Finset (Fin p)) :
    mcTentPValue X U_mc H ≤ 1 := by
  rw [mcTentPValue_def]
  have hcard : (Finset.univ.filter (fun r : Fin R ↦
      empiricalTentSqNorm n X H < empiricalTentSqNorm n (U_mc r) H)).card ≤ R := by
    simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin R)) _)
  refine (div_le_one (by positivity)).mpr ?_
  exact_mod_cast Nat.add_le_add_right hcard 1

/-- Finite-sample minimum test statistic $\min_{H \in \mathcal{H}} \hat p_{n,H}$
(Section 3.2, Step 6 of `\label{m-test}`, Figure `\label{eldiag}`). -/
def mcMinStat {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p)))
    (hℋ : ℋ.Nonempty) : ℝ :=
  ℋ.inf' hℋ (fun H ↦ mcTentPValue X U_mc H)

theorem mcMinStat_def {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p)))
    (hℋ : ℋ.Nonempty) :
    mcMinStat X U_mc ℋ hℋ = ℋ.inf' hℋ (fun H ↦ mcTentPValue X U_mc H) := (rfl)

/-- Critical threshold $1 - (1 - \alpha)^{1 / \#\mathcal{H}}$ of the finite-sample minimum test
(Section 3.2, Step 6 of `\label{m-test}`, Figure `\label{eldiag}`). -/
def mcMinCriticalValue {p : ℕ} (ℋ : Finset (Finset (Fin p))) (α : ℝ) : ℝ :=
  1 - (1 - α) ^ (1 / (ℋ.card : ℝ))

theorem mcMinCriticalValue_def {p : ℕ} (ℋ : Finset (Finset (Fin p))) (α : ℝ) :
    mcMinCriticalValue ℋ α = 1 - (1 - α) ^ (1 / (ℋ.card : ℝ)) := (rfl)

@[simp]
theorem mcMinCriticalValue_apply {p : ℕ} (ℋ : Finset (Finset (Fin p))) (α : ℝ) :
    mcMinCriticalValue ℋ α = 1 - (1 - α) ^ (1 / (ℋ.card : ℝ)) := (rfl)

/-- Rejection decision
$\min_{H \in \mathcal{H}} \hat p_{n,H} < 1 - (1 - \alpha)^{1 / \#\mathcal{H}}$ of the
finite-sample minimum test (`m-test`, Section 3.2, Step 6 of `\label{m-test}`,
Figure `\label{eldiag}`). -/
def mcMinTestReject {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p)))
    (hℋ : ℋ.Nonempty) (α : ℝ) : Prop :=
  mcMinStat X U_mc ℋ hℋ < mcMinCriticalValue ℋ α

theorem mcMinTestReject_def {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p)))
    (hℋ : ℋ.Nonempty) (α : ℝ) :
    mcMinTestReject X U_mc ℋ hℋ α ↔ mcMinStat X U_mc ℋ hℋ < mcMinCriticalValue ℋ α := Iff.rfl

@[simp]
theorem mcMinTestReject_iff {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p)))
    (hℋ : ℋ.Nonempty) (α : ℝ) :
    mcMinTestReject X U_mc ℋ hℋ α ↔ ∃ H ∈ ℋ, mcTentPValue X U_mc H < mcMinCriticalValue ℋ α :=
  Finset.inf'_lt_iff hℋ

/-- Finite-sample sum test statistic $\hat S = \sum_{H \in \mathcal{H}} Q_1(1 - \hat p_{n,H})$
(Section 3.2, Step 6 of `\label{s-test}`, Figure `\label{eldiag}`). -/
def mcSumStat {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p))) : ℝ :=
  ∑ H ∈ ℋ, (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - mcTentPValue X U_mc H)

theorem mcSumStat_def {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p))) :
    mcSumStat X U_mc ℋ =
      ∑ H ∈ ℋ, (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - mcTentPValue X U_mc H) :=
  (rfl)

@[simp]
theorem mcSumStat_apply {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p))) :
    mcSumStat X U_mc ℋ =
      ∑ H ∈ ℋ, (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - mcTentPValue X U_mc H) :=
  (rfl)

/-- Critical threshold $Q_{\#\mathcal{H}}(1 - \alpha)$ of the finite-sample sum test
(Section 3.2, Step 7 of `\label{s-test}`, Figure `\label{eldiag}`). -/
def mcSumCriticalValue {p : ℕ} (ℋ : Finset (Finset (Fin p))) (α : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure (ℋ.card : ℝ)).quantile (1 - α)

theorem mcSumCriticalValue_def {p : ℕ} (ℋ : Finset (Finset (Fin p))) (α : ℝ) :
    mcSumCriticalValue ℋ α =
      (TauCeti.Probability.chiSquaredMeasure (ℋ.card : ℝ)).quantile (1 - α) := (rfl)

@[simp]
theorem mcSumCriticalValue_apply {p : ℕ} (ℋ : Finset (Finset (Fin p))) (α : ℝ) :
    mcSumCriticalValue ℋ α =
      (TauCeti.Probability.chiSquaredMeasure (ℋ.card : ℝ)).quantile (1 - α) := (rfl)

/-- Rejection decision $\hat S > Q_{\#\mathcal{H}}(1 - \alpha)$ of the finite-sample sum test
(`s-test`, Section 3.2, Step 7 of `\label{s-test}`, Figure `\label{eldiag}`). -/
def mcSumTestReject {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p))) (α : ℝ) : Prop :=
  mcSumCriticalValue ℋ α < mcSumStat X U_mc ℋ

theorem mcSumTestReject_def {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p))) (α : ℝ) :
    mcSumTestReject X U_mc ℋ α ↔ mcSumCriticalValue ℋ α < mcSumStat X U_mc ℋ := Iff.rfl

@[simp]
theorem mcSumTestReject_iff {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (ℋ : Finset (Finset (Fin p))) (α : ℝ) :
    mcSumTestReject X U_mc ℋ α ↔ mcSumCriticalValue ℋ α < mcSumStat X U_mc ℋ := Iff.rfl

/-- Choice of test procedure (`m-test` vs. `s-test`) in Figure `\label{eldiag}`. -/
inductive UniformityTestKind : Type
  | mTest
  | sTest
  deriving DecidableEq

/-- Complete decision flow of Figure `\label{eldiag}` for testing uniformity of `X` at level `α`
using subset order bound `h`, `R` Monte Carlo uniform replications `U_mc`, and test kind `kind`. -/
def partialUniformityTestReject {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (h : ℕ) (hp : 1 ≤ p) (hh : 1 ≤ h)
    (α : ℝ) (kind : UniformityTestKind) : Prop :=
  match kind with
  | .mTest =>
      mcMinTestReject X U_mc (partialSubsetFamily p h) (partialSubsetFamily_nonempty hp hh) α
  | .sTest =>
      mcSumTestReject X U_mc (partialSubsetFamily p h) α

@[simp]
theorem partialUniformityTestReject_mTest {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (h : ℕ) (hp : 1 ≤ p) (hh : 1 ≤ h) (α : ℝ) :
    partialUniformityTestReject X U_mc h hp hh α .mTest ↔
      mcMinTestReject X U_mc (partialSubsetFamily p h) (partialSubsetFamily_nonempty hp hh) α :=
  Iff.rfl

@[simp]
theorem partialUniformityTestReject_sTest {p n R : ℕ} (X : Fin n → Cube01 p)
    (U_mc : Fin R → Fin n → Cube01 p) (h : ℕ) (hp : 1 ≤ p) (hh : 1 ≤ h) (α : ℝ) :
    partialUniformityTestReject X U_mc h hp hh α .sTest ↔
      mcSumTestReject X U_mc (partialSubsetFamily p h) α :=
  Iff.rfl

/-! ### 3. Finite-Sample Exact Type I Error Bounds for the m-Test -/

private lemma one_sub_mul_le_pow_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hmul := mul_le_mul_of_nonneg_right ih h1t
    nlinarith [sq_nonneg t, ht.1]

/-- By Bernoulli's inequality $(1 - \alpha)^{1 / \#\mathcal{H}} \le 1 - \alpha / \#\mathcal{H}$,
the Šidák threshold `mcMinCriticalValue ℋ α` bounds the Bonferroni threshold
$\alpha / \#\mathcal{H}$ from above for all $\alpha \in [0, 1]$ and nonempty $\mathcal{H}$. -/
theorem div_le_mcMinCriticalValue {p : ℕ} {ℋ : Finset (Finset (Fin p))} (hℋ : ℋ.Nonempty)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α / (ℋ.card : ℝ) ≤ mcMinCriticalValue ℋ α := by
  have hm_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ.card_pos
  have hm_ge1 : (1 : ℝ) ≤ (ℋ.card : ℝ) := Nat.one_le_cast.mpr hℋ.card_pos
  have ht_mem : α / (ℋ.card : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα.1 hm_pos.le, (div_le_one hm_pos).mpr (hα.2.trans hm_ge1)⟩
  have hbern := one_sub_mul_le_pow_of_mem_Icc ht_mem ℋ.card
  rw [mul_div_cancel₀ α hm_pos.ne'] at hbern
  have hrpow : ((1 - α) ^ (1 / (ℋ.card : ℝ))) ^ ℋ.card = 1 - α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hα.2),
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  rw [← hrpow] at hbern
  have hle : (1 - α) ^ (1 / (ℋ.card : ℝ)) ≤ 1 - α / (ℋ.card : ℝ) :=
    (pow_le_pow_iff_left₀ (Real.rpow_nonneg (sub_nonneg.mpr hα.2) _)
      (sub_nonneg.mpr ht_mem.2) hℋ.card_pos.ne').mp hbern
  rw [mcMinCriticalValue_def]
  linarith

theorem mcMinCriticalValue_singleton {p : ℕ} {ℋ : Finset (Finset (Fin p))}
    (hℋ : ℋ.card = 1) (α : ℝ) :
    mcMinCriticalValue ℋ α = α := by
  simp [hℋ]

private def mcRank {R : ℕ} (s : Fin (R + 1) → ℝ) (k : Fin (R + 1)) : ℕ :=
  (Finset.univ.filter (fun j : Fin (R + 1) ↦ s k < s j)).card + 1

private lemma mcRank_zero_eq {p n R : ℕ} (Y : Fin (R + 1) → Fin n → Cube01 p)
    (H : Finset (Fin p)) :
    mcTentPValue (Y 0) (fun r : Fin R ↦ Y r.succ) H =
      (mcRank (fun k : Fin (R + 1) ↦ empiricalTentSqNorm n (Y k) H) 0 : ℝ) / ((R : ℝ) + 1) := by
  rw [mcTentPValue_def, mcRank]
  congr 2
  have hcard :
      (Finset.univ.filter (fun r : Fin R ↦
        empiricalTentSqNorm n (Y 0) H < empiricalTentSqNorm n (Y r.succ) H)).card =
      (Finset.univ.filter (fun j : Fin (R + 1) ↦
        empiricalTentSqNorm n (Y 0) H < empiricalTentSqNorm n (Y j) H)).card := by
    refine Finset.card_bij (fun (r : Fin R) _ ↦ r.succ) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h
      exact Fin.succ_injective R h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj0 : j ≠ 0 := fun h0 ↦ by rw [h0] at hj; exact lt_irrefl _ hj
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      exact ⟨r, by simpa using hj, rfl⟩
  exact_mod_cast congrArg (· + 1) hcard

private lemma mcRank_comp_swap {R : ℕ} (s : Fin (R + 1) → ℝ) (k : Fin (R + 1)) :
    mcRank (s ∘ Equiv.swap 0 k) 0 = mcRank s k := by
  rw [mcRank, mcRank]
  congr 1
  refine Finset.card_bij (fun j _ ↦ Equiv.swap 0 k j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.swap_apply_left] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact (Equiv.swap 0 k).injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨Equiv.swap 0 k j, ?_, Equiv.swap_apply_self 0 k j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_self]
    exact hj

private lemma card_filter_mcRank_le_of_injective {R : ℕ} {s : Fin (R + 1) → ℝ}
    (hinj : Function.Injective s) (m : ℕ) :
    (Finset.univ.filter (fun k : Fin (R + 1) ↦ mcRank s k ≤ m)).card ≤ m := by
  by_contra hgt
  let A := Finset.univ.filter (fun k : Fin (R + 1) ↦ mcRank s k ≤ m)
  have hA_gt : m < A.card := not_le.mp hgt
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k₀, hk₀A, hk₀_min⟩ := Finset.exists_min_image A s hA_ne
  have hsub : A.erase k₀ ⊆ Finset.univ.filter (fun j : Fin (R + 1) ↦ s k₀ < s j) := by
    intro j hj
    have hj_ne : j ≠ k₀ := (Finset.mem_erase.mp hj).1
    have hj_A : j ∈ A := (Finset.mem_erase.mp hj).2
    have hle : s k₀ ≤ s j := hk₀_min j hj_A
    have hne : s k₀ ≠ s j := fun heq ↦ hj_ne (hinj heq).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne hle hne⟩
  have hcard1 : A.card - 1 ≤ (Finset.univ.filter (fun j : Fin (R + 1) ↦ s k₀ < s j)).card := by
    rw [← Finset.card_erase_of_mem hk₀A]
    exact Finset.card_le_card hsub
  have hk₀_rank : mcRank s k₀ ≤ m := (Finset.mem_filter.mp hk₀A).2
  rw [mcRank] at hk₀_rank
  omega

private lemma card_filter_mcRank_div_lt_of_injective {R : ℕ} {s : Fin (R + 1) → ℝ}
    (hinj : Function.Injective s) {c : ℝ} (hc : 0 < c) :
    ((Finset.univ.filter (fun k : Fin (R + 1) ↦
        (mcRank s k : ℝ) / ((R : ℝ) + 1) < c)).card : ℝ) ≤ c * ((R : ℝ) + 1) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  let m : ℕ := Nat.ceil (c * ((R : ℝ) + 1)) - 1
  have hceil_pos : 1 ≤ Nat.ceil (c * ((R : ℝ) + 1)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hc hR_pos)).ne'
  have hm_lt : (m : ℝ) < c * ((R : ℝ) + 1) := by
    dsimp [m]
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (mul_nonneg hc.le hR_pos.le)]
  have hsub : Finset.univ.filter (fun k : Fin (R + 1) ↦ (mcRank s k : ℝ) / ((R : ℝ) + 1) < c) ⊆
      Finset.univ.filter (fun k : Fin (R + 1) ↦ mcRank s k ≤ m) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hlt : (mcRank s k : ℝ) < c * ((R : ℝ) + 1) := (div_lt_iff₀ hR_pos).mp hk
    have hle_ceil : mcRank s k ≤ Nat.ceil (c * ((R : ℝ) + 1)) :=
      Nat.cast_le.mp (hlt.le.trans (Nat.le_ceil _))
    have hne_ceil : mcRank s k ≠ Nat.ceil (c * ((R : ℝ) + 1)) := by
      intro heq
      have hge : c * ((R : ℝ) + 1) ≤ (mcRank s k : ℝ) := by
        rw [heq]; exact Nat.le_ceil _
      linarith
    omega
  have hcard_le : (Finset.univ.filter (fun k : Fin (R + 1) ↦
      (mcRank s k : ℝ) / ((R : ℝ) + 1) < c)).card ≤ m :=
    (Finset.card_le_card hsub).trans (card_filter_mcRank_le_of_injective hinj m)
  exact (Nat.cast_le.mpr hcard_le).trans hm_lt.le

private lemma integrable_finset_sum_measure {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
        (congrArg (∫ ω, f a ω ∂P + ·) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Finite-sample uniform super-uniformity of the Monte Carlo $p$-value**: under the null
hypothesis where the observed sample $Y_0$ and the $R$ Monte Carlo samples $Y_1, \dots, Y_R$ are
i.i.d. and the test statistic $\|T_{n,H}\|^2$ has an atomless distribution,
$\mathbf{P}(\hat p_{n,H} < c) \le \max(0, c)$ for all $c \in \mathbb{R}$. -/
theorem measureReal_mcTentPValue_lt_le {p n R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin (R + 1) → Ω → Fin n → Cube01 p}
    (hY_meas : ∀ k : Fin (R + 1), Measurable (Y k))
    (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ k : Fin (R + 1), P.map (Y k) = P.map (Y 0))
    (H : Finset (Fin p))
    (h_atomless : NullSingletonClass (P.map (fun ω ↦ empiricalTentSqNorm n (Y 0 ω) H)))
    (c : ℝ) :
    P.real {ω | mcTentPValue (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) H < c} ≤ max 0 c := by
  rcases le_or_gt c 0 with hc0 | hc0
  · rw [max_eq_left hc0]
    have hemp : {ω | mcTentPValue (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) H < c} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        not_lt.mpr ((mcTentPValue_pos _ _ _).le.trans' hc0) hω
    rw [hemp, measureReal_empty]
  · rw [max_eq_right hc0.le]
    let S : Fin (R + 1) → Ω → ℝ := fun k ω ↦ empiricalTentSqNorm n (Y k ω) H
    let S_vec : Ω → Fin (R + 1) → ℝ := fun ω k ↦ S k ω
    have hS_meas (k : Fin (R + 1)) : Measurable (S k) :=
      (measurable_empiricalTentSqNorm n H).comp (hY_meas k)
    have hS_vec_meas : Measurable S_vec := measurable_pi_iff.mpr hS_meas
    have hS_indep : iIndepFun S P :=
      hY_indep.comp (fun _ X ↦ empiricalTentSqNorm n X H)
        (fun _ ↦ measurable_empiricalTentSqNorm n H)
    have hS_law (k : Fin (R + 1)) : P.map (S k) = P.map (S 0) := by
      have heq : S k = (fun X ↦ empiricalTentSqNorm n X H) ∘ Y k := rfl
      have heq0 : S 0 = (fun X ↦ empiricalTentSqNorm n X H) ∘ Y 0 := rfl
      rw [heq, heq0, ← Measure.map_map (measurable_empiricalTentSqNorm n H) (hY_meas k),
        ← Measure.map_map (measurable_empiricalTentSqNorm n H) (hY_meas 0), hY_ident k]
    let νS : Measure ℝ := P.map (S 0)
    have : IsProbabilityMeasure νS :=
      (Measure.isProbabilityMeasure_map_iff (hS_meas 0).aemeasurable).mpr inferInstance
    have hS_joint : P.map S_vec = Measure.pi (fun _ : Fin (R + 1) ↦ νS) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hS_meas k).aemeasurable)).mp hS_indep]
      congr 1; ext k; rw [hS_law k]
    have hae_inj : ∀ᵐ ω ∂P, Function.Injective (S_vec ω) := by
      have hpair_null : ∀ (j k : Fin (R + 1)), j ≠ k → P {ω | S j ω = S k ω} = 0 := by
        intro j k hjk
        have hind_jk : IndepFun (S j) (S k) P := hS_indep.indepFun hjk
        have hmap_jk : P.map (fun ω ↦ (S j ω, S k ω)) = νS.prod νS := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map (hS_meas j).aemeasurable
            (hS_meas k).aemeasurable).mp hind_jk, hS_law j, hS_law k]
        have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hpre : {ω | S j ω = S k ω} = (fun ω ↦ (S j ω, S k ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} :=
          rfl
        rw [hpre, ← Measure.map_apply ((hS_meas j).prodMk (hS_meas k)) hdiag_meas,
          hmap_jk, Measure.prod_apply hdiag_meas]
        have hzero : (fun x : ℝ ↦ νS (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2})) = fun _ ↦ 0 := by
          ext x
          have hslice : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; exact eq_comm
          rw [hslice]
          exact h_atomless.measure_singleton x
        rw [hzero]
        exact lintegral_zero
      have hall_ne : ∀ᵐ ω ∂P, ∀ (j k : Fin (R + 1)), j ≠ k → S j ω ≠ S k ω :=
        ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ by
          by_cases hjk : j = k
          · exact Filter.Eventually.of_forall fun _ h ↦ absurd hjk h
          · rw [ae_iff]
            have hset : {ω | ¬ (j ≠ k → S j ω ≠ S k ω)} = {ω | S j ω = S k ω} := by
              ext ω; simp [hjk]
            rw [hset]
            exact hpair_null j k hjk
      filter_upwards [hall_ne] with ω hω j k heq
      by_contra hne
      exact hω j k hne heq
    have hmeas_rank (k : Fin (R + 1)) :
        Measurable (fun s : Fin (R + 1) → ℝ ↦ (mcRank s k : ℝ) / ((R : ℝ) + 1)) := by
      refine ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp ?_).div_const _
      refine Measurable.add_const ?_ 1
      have heq : (fun s : Fin (R + 1) → ℝ ↦
          (Finset.univ.filter (fun j : Fin (R + 1) ↦ s k < s j)).card) =
          fun s ↦ ∑ j : Fin (R + 1),
            ({q : Fin (R + 1) → ℝ | q k < q j}).indicator (fun _ ↦ (1 : ℕ)) s := by
        ext s
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : s k < s j <;> simp [hlt]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact measurable_const.indicator (measurableSet_lt (measurable_pi_apply k)
        (measurable_pi_apply j))
    let E (m : Fin (R + 1)) : Set (Fin (R + 1) → ℝ) :=
      {s | (mcRank s m : ℝ) / ((R : ℝ) + 1) < c}
    have hE_meas (m : Fin (R + 1)) : MeasurableSet (E m) :=
      measurableSet_lt (hmeas_rank m) measurable_const
    have hexch (k : Fin (R + 1)) : P.real (S_vec ⁻¹' E k) = P.real (S_vec ⁻¹' E 0) := by
      have hmp_swap : MeasurePreserving (Equiv.piCongrLeft (fun _ : Fin (R + 1) ↦ ℝ)
          (Equiv.swap (0 : Fin (R + 1)) k))
          (Measure.pi (fun _ : Fin (R + 1) ↦ νS))
          (Measure.pi (fun _ : Fin (R + 1) ↦ νS)) :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (R + 1) ↦ νS)
          (Equiv.swap (0 : Fin (R + 1)) k)
      have hpre_swap :
          (Equiv.piCongrLeft (fun _ : Fin (R + 1) ↦ ℝ) (Equiv.swap (0 : Fin (R + 1)) k)) ⁻¹'
            E 0 = E k := by
        ext s
        simp only [E, Set.mem_preimage, Set.mem_ofPred_eq]
        have hcomp : (Equiv.piCongrLeft (fun _ : Fin (R + 1) ↦ ℝ)
            (Equiv.swap (0 : Fin (R + 1)) k) s) = s ∘ Equiv.swap 0 k := by
          ext j
          simp [Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_swap]
        rw [hcomp, mcRank_comp_swap]
      rw [measureReal_def, measureReal_def, ← Measure.map_apply hS_vec_meas (hE_meas k),
        ← Measure.map_apply hS_vec_meas (hE_meas 0), hS_joint, ← hpre_swap,
        hmp_swap.measure_preimage (hE_meas 0).nullMeasurableSet]
    have hsum_ae : ∀ᵐ ω ∂P,
        ∑ k : Fin (R + 1), (S_vec ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω ≤ c * ((R : ℝ) + 1) := by
      filter_upwards [hae_inj] with ω hω
      have hsum_eq :
          (∑ k : Fin (R + 1), (S_vec ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω) =
          ((Finset.univ.filter (fun k : Fin (R + 1) ↦
            (mcRank (S_vec ω) k : ℝ) / ((R : ℝ) + 1) < c)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : (mcRank (S_vec ω) k : ℝ) / ((R : ℝ) + 1) < c <;> simp [E, hk]
      rw [hsum_eq]
      exact card_filter_mcRank_div_lt_of_injective hω hc0
    have hint_k (k : Fin (R + 1)) :
        Integrable ((S_vec ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hS_vec_meas (hE_meas k))
    have hint_le :
        ∫ ω, (∑ k : Fin (R + 1), (S_vec ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P ≤
        ∫ _ω, c * ((R : ℝ) + 1) ∂P :=
      integral_mono_ae (integrable_finset_sum_measure Finset.univ fun k _ ↦ hint_k k)
        (integrable_const _) hsum_ae
    rw [integral_finset_sum_measure Finset.univ fun k _ ↦ hint_k k, integral_const, probReal_univ,
      one_smul] at hint_le
    have hterm_eq (k : Fin (R + 1)) :
        ∫ ω, (S_vec ⁻¹' E k).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (S_vec ⁻¹' E 0) := by
      rw [integral_indicator_const _ (hS_vec_meas (hE_meas k)), smul_eq_mul, mul_one, hexch k]
    simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hint_le
    have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hdiv : P.real (S_vec ⁻¹' E 0) ≤ c := by nlinarith
    have heq_set : {ω | mcTentPValue (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) H < c} =
        S_vec ⁻¹' E 0 := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, S_vec, S]
      exact mcRank_zero_eq (fun j ↦ Y j ω) H ▸ Iff.rfl
    rwa [heq_set]

private lemma measureReal_mcMinStat_lt_le {p n R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin (R + 1) → Ω → Fin n → Cube01 p}
    (hY_meas : ∀ k : Fin (R + 1), Measurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ k : Fin (R + 1), P.map (Y k) = P.map (Y 0))
    (ℋ : Finset (Finset (Fin p))) (hℋ : ℋ.Nonempty)
    (h_atomless : ∀ H ∈ ℋ, NullSingletonClass (P.map (fun ω ↦ empiricalTentSqNorm n (Y 0 ω) H)))
    {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω | mcMinStat (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) ℋ hℋ < c} ≤
      (ℋ.card : ℝ) * c := by
  have hset : {ω | mcMinStat (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) ℋ hℋ < c} =
      ⋃ H ∈ ℋ, {ω | mcTentPValue (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) H < c} := by
    ext ω; simp [mcMinStat_def, Finset.inf'_lt_iff hℋ]
  rw [hset]
  calc P.real (⋃ H ∈ ℋ, {ω | mcTentPValue (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) H < c})
    _ ≤ ∑ H ∈ ℋ, P.real {ω | mcTentPValue (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) H < c} :=
        measureReal_biUnion_finset_le ℋ _
    _ ≤ ∑ _H ∈ ℋ, c := Finset.sum_le_sum fun H hH ↦ by
        have hb := measureReal_mcTentPValue_lt_le hY_meas hY_indep hY_ident H (h_atomless H hH) c
        rwa [max_eq_right hc] at hb
    _ = (ℋ.card : ℝ) * c := by simp

/-- **Finite-sample union-bound Type I error control for the m-test**: under the null hypothesis,
$\mathbf{P}(\min_{H \in \mathcal{H}} \hat p_{n,H} < 1 - (1 - \alpha)^{1 / \#\mathcal{H}}) \le
\#\mathcal{H} \cdot (1 - (1 - \alpha)^{1 / \#\mathcal{H}})$. -/
theorem measureReal_mcMinTestReject_le {p n R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin (R + 1) → Ω → Fin n → Cube01 p}
    (hY_meas : ∀ k : Fin (R + 1), Measurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ k : Fin (R + 1), P.map (Y k) = P.map (Y 0))
    (ℋ : Finset (Finset (Fin p))) (hℋ : ℋ.Nonempty)
    (h_atomless : ∀ H ∈ ℋ, NullSingletonClass (P.map (fun ω ↦ empiricalTentSqNorm n (Y 0 ω) H)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | mcMinTestReject (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) ℋ hℋ α} ≤
      (ℋ.card : ℝ) * mcMinCriticalValue ℋ α := by
  have hm_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ.card_pos
  have hcrit_nonneg : 0 ≤ mcMinCriticalValue ℋ α :=
    (div_nonneg hα.1 hm_pos.le).trans (div_le_mcMinCriticalValue hℋ hα)
  exact measureReal_mcMinStat_lt_le hY_meas hY_indep hY_ident ℋ hℋ h_atomless hcrit_nonneg

/-- When $\#\mathcal{H} = 1$, the m-test has exact finite-sample Type I error bound $\le \alpha$. -/
theorem measureReal_mcMinTestReject_singleton_le {p n R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin (R + 1) → Ω → Fin n → Cube01 p}
    (hY_meas : ∀ k : Fin (R + 1), Measurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ k : Fin (R + 1), P.map (Y k) = P.map (Y 0))
    (ℋ : Finset (Finset (Fin p))) (hℋ : ℋ.Nonempty) (hcard : ℋ.card = 1)
    (h_atomless : ∀ H ∈ ℋ, NullSingletonClass (P.map (fun ω ↦ empiricalTentSqNorm n (Y 0 ω) H)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | mcMinTestReject (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) ℋ hℋ α} ≤ α := by
  simpa [hcard] using measureReal_mcMinTestReject_le hY_meas hY_indep hY_ident ℋ hℋ h_atomless hα

/-- With the Bonferroni critical threshold $\alpha / \#\mathcal{H}$, the finite-sample minimum
statistic satisfies $\mathbf{P}(\min_{H \in \mathcal{H}} \hat p_{n,H} < \alpha / \#\mathcal{H})
\le \alpha$ for every nonempty family $\mathcal{H}$. -/
theorem measureReal_mcMinStat_lt_div_le {p n R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin (R + 1) → Ω → Fin n → Cube01 p}
    (hY_meas : ∀ k : Fin (R + 1), Measurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ k : Fin (R + 1), P.map (Y k) = P.map (Y 0))
    (ℋ : Finset (Finset (Fin p))) (hℋ : ℋ.Nonempty)
    (h_atomless : ∀ H ∈ ℋ, NullSingletonClass (P.map (fun ω ↦ empiricalTentSqNorm n (Y 0 ω) H)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | mcMinStat (Y 0 ω) (fun r : Fin R ↦ Y r.succ ω) ℋ hℋ <
      α / (ℋ.card : ℝ)} ≤ α := by
  have hm_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ.card_pos
  have hb := measureReal_mcMinStat_lt_le hY_meas hY_indep hY_ident ℋ hℋ h_atomless
    (div_nonneg hα.1 hm_pos.le)
  rwa [mul_div_cancel₀ α hm_pos.ne'] at hb

/-! ### 4. Marginal Invariance of $h = 1$ Partial Tests Under Copula Alternatives (Section 4.2) -/

private def singletonTentSqNorm (n : ℕ) (v : Fin n → unitInterval) : ℝ :=
  (1 / (n : ℝ)) * ∑ h : Fin n, ∑ i : Fin n,
    (((v h : ℝ) ^ 2 + (v i : ℝ) ^ 2) / 2 - max (v h : ℝ) (v i : ℝ) + 1 / 3)

private lemma empiricalTentSqNorm_singleton_eq {p : ℕ} (n : ℕ) (X : Fin n → Cube01 p)
    (j : Fin p) :
    empiricalTentSqNorm n X {j} = singletonTentSqNorm n (fun i : Fin n ↦ X i j) := by
  rw [empiricalTentSqNorm_def, singletonTentSqNorm]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.prod_singleton _ _

private lemma measurable_singletonTentSqNorm (n : ℕ) :
    Measurable (singletonTentSqNorm n) := by
  unfold singletonTentSqNorm
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun h _ ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hm_h : Measurable (fun v : Fin n → unitInterval ↦ (v h : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply h)
  have hm_i : Measurable (fun v : Fin n → unitInterval ↦ (v i : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  exact (((hm_h.pow_const 2).add (hm_i.pow_const 2)).div_const 2).sub (hm_h.max hm_i)
    |>.add measurable_const

private lemma pi_map_coord_eq_pi_volume {p : ℕ} (n : ℕ) (μ : Measure (Cube01 p))
    [IsProbabilityMeasure μ] (hmarg : ∀ j : Fin p, μ.map (fun u : Cube01 p ↦ u j) = volume)
    (j : Fin p) :
    (Measure.pi (fun _ : Fin n ↦ μ)).map (fun X : Fin n → Cube01 p ↦ fun i : Fin n ↦ X i j) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure unitInterval)) := by
  have heq : (fun X : Fin n → Cube01 p ↦ fun i : Fin n ↦ X i j) =
      fun X i ↦ (fun u : Cube01 p ↦ u j) (X i) := rfl
  rw [heq, Measure.pi_map_pi (fun _ ↦ (measurable_pi_apply j).aemeasurable)]
  congr 1; ext _; rw [hmarg j]

/-- **Section 4.2 marginal invariance of $h = 1$ empirical tents under copulas**: for any
probability distribution $\mu$ on `Cube01 p` whose one-dimensional marginals are uniform on
`[0, 1]` and any coordinate $j \in \{1, \dots, p\}$, the pushforward law of the singleton tent
squared norm $\|T_{n,\{j\}}\|^2$ under $\mu^{\otimes n}$ coincides with its null law under
$\mathrm{volume}^{\otimes n}$. -/
theorem map_empiricalTentSqNorm_singleton_eq_volume {p : ℕ} (n : ℕ)
    (μ : Measure (Cube01 p)) [IsProbabilityMeasure μ]
    (hmarg : ∀ j : Fin p, μ.map (fun u : Cube01 p ↦ u j) = volume)
    (j : Fin p) :
    (Measure.pi (fun _ : Fin n ↦ μ)).map
      (fun X : Fin n → Cube01 p ↦ empiricalTentSqNorm n X {j}) =
    (Measure.pi (fun _ : Fin n ↦ (volume : Measure (Cube01 p)))).map
      (fun X : Fin n → Cube01 p ↦ empiricalTentSqNorm n X {j}) := by
  have hcomp : (fun X : Fin n → Cube01 p ↦ empiricalTentSqNorm n X {j}) =
      singletonTentSqNorm n ∘ (fun X : Fin n → Cube01 p ↦ fun i : Fin n ↦ X i j) := by
    ext X; exact empiricalTentSqNorm_singleton_eq n X j
  have hproj_meas : Measurable (fun X : Fin n → Cube01 p ↦ fun i : Fin n ↦ X i j) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hvol_marg : ∀ k : Fin p,
      (volume : Measure (Cube01 p)).map (fun u : Cube01 p ↦ u k) = volume := fun k ↦
    (measurePreserving_eval (fun _ : Fin p ↦ (volume : Measure unitInterval)) k).map_eq
  rw [hcomp, ← Measure.map_map (measurable_singletonTentSqNorm n) hproj_meas,
    ← Measure.map_map (measurable_singletonTentSqNorm n) hproj_meas,
    pi_map_coord_eq_pi_volume n μ hmarg j,
    pi_map_coord_eq_pi_volume n (volume : Measure (Cube01 p)) hvol_marg j]

/-- **Section 4.2 (`\label{compar}`, Table `\label{lapartial}`) null-level power of $h = 1$
partial tests under equicorrelated normal copulas**: for every $p \ge 2$,
$-1 / (p - 1) \le \rho \le 1$, and $j \in \mathrm{Fin}\,p$, the pushforward law of
$\|T_{n,\{j\}}\|^2$ under `normalCopulaLaw p ρ` equals its uniform null law. -/
theorem map_empiricalTentSqNorm_singleton_normalCopulaLaw {p : ℕ} {ρ : ℝ}
    (hp : 2 ≤ p) (hρ1 : -(1 : ℝ) / ((p : ℝ) - 1) ≤ ρ) (hρ2 : ρ ≤ 1)
    (n : ℕ) (j : Fin p) :
    (Measure.pi (fun _ : Fin n ↦ normalCopulaLaw p ρ)).map
      (fun X : Fin n → Cube01 p ↦ empiricalTentSqNorm n X {j}) =
    (Measure.pi (fun _ : Fin n ↦ (volume : Measure (Cube01 p)))).map
      (fun X : Fin n → Cube01 p ↦ empiricalTentSqNorm n X {j}) := by
  have : IsProbabilityMeasure (normalCopulaLaw p ρ) := isProbabilityMeasure_normalCopulaLaw p ρ
  exact map_empiricalTentSqNorm_singleton_eq_volume n (normalCopulaLaw p ρ)
    (map_eval_normalCopulaLaw hp hρ1 hρ2) j

/-- Invariance of the Monte Carlo $p$-value `mcTentPValue X U_mc {j}` for singleton subsets `{j}`
when `X` is drawn from any copula `μ` and `U_mc` is drawn independently from the uniform null. -/
theorem map_mcTentPValue_singleton_eq_volume {p n R : ℕ}
    (μ : Measure (Cube01 p)) [IsProbabilityMeasure μ]
    (hmarg : ∀ j : Fin p, μ.map (fun u : Cube01 p ↦ u j) = volume)
    (j : Fin p) :
    ((Measure.pi (fun _ : Fin n ↦ μ)).prod
        (Measure.pi (fun _ : Fin R ↦ Measure.pi (fun _ : Fin n ↦
          (volume : Measure (Cube01 p)))))).map
      (fun q : (Fin n → Cube01 p) × (Fin R → Fin n → Cube01 p) ↦
        mcTentPValue q.1 q.2 {j}) =
    ((Measure.pi (fun _ : Fin n ↦ (volume : Measure (Cube01 p)))).prod
        (Measure.pi (fun _ : Fin R ↦ Measure.pi (fun _ : Fin n ↦
          (volume : Measure (Cube01 p)))))).map
      (fun q : (Fin n → Cube01 p) × (Fin R → Fin n → Cube01 p) ↦
        mcTentPValue q.1 q.2 {j}) := by
  let g : (Fin n → Cube01 p) → ℝ := fun X ↦ empiricalTentSqNorm n X {j}
  let ψ : ℝ × (Fin R → Fin n → Cube01 p) → ℝ := fun p' ↦
    ((Finset.univ.filter (fun r : Fin R ↦
        p'.1 < empiricalTentSqNorm n (p'.2 r) {j})).card + 1 : ℝ) / ((R : ℝ) + 1)
  have hcomp : (fun q : (Fin n → Cube01 p) × (Fin R → Fin n → Cube01 p) ↦
      mcTentPValue q.1 q.2 {j}) = ψ ∘ Prod.map g id := rfl
  have hg_meas : Measurable g := measurable_empiricalTentSqNorm n {j}
  have hψ_meas : Measurable ψ := by
    refine (Measurable.add_const
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp ?_) 1).div_const _
    have heq : (fun p' : ℝ × (Fin R → Fin n → Cube01 p) ↦
        (Finset.univ.filter (fun r : Fin R ↦ p'.1 < empiricalTentSqNorm n (p'.2 r) {j})).card) =
        fun p' ↦ ∑ r : Fin R, ({q : ℝ × (Fin R → Fin n → Cube01 p) |
          q.1 < empiricalTentSqNorm n (q.2 r) {j}}).indicator (fun _ ↦ (1 : ℕ)) p' := by
      ext p'; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hlt : p'.1 < empiricalTentSqNorm n (p'.2 r) {j} <;> simp [hlt]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.indicator
      (measurableSet_lt measurable_fst ((measurable_empiricalTentSqNorm n {j}).comp
        ((measurable_pi_apply r).comp measurable_snd)))
  rw [hcomp, ← Measure.map_map hψ_meas (hg_meas.prodMap measurable_id),
    ← Measure.map_map hψ_meas (hg_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hg_meas measurable_id,
    ← Measure.map_prod_map _ _ hg_meas measurable_id,
    map_empiricalTentSqNorm_singleton_eq_volume n μ hmarg j]

/-- Specialization of `map_mcTentPValue_singleton_eq_volume` to `normalCopulaLaw p ρ`
(Section 4.2, Table `\label{lapartial}`, $h = 1$). -/
theorem map_mcTentPValue_singleton_normalCopulaLaw {p n R : ℕ} {ρ : ℝ}
    (hp : 2 ≤ p) (hρ1 : -(1 : ℝ) / ((p : ℝ) - 1) ≤ ρ) (hρ2 : ρ ≤ 1)
    (j : Fin p) :
    ((Measure.pi (fun _ : Fin n ↦ normalCopulaLaw p ρ)).prod
        (Measure.pi (fun _ : Fin R ↦ Measure.pi (fun _ : Fin n ↦
          (volume : Measure (Cube01 p)))))).map
      (fun q : (Fin n → Cube01 p) × (Fin R → Fin n → Cube01 p) ↦
        mcTentPValue q.1 q.2 {j}) =
    ((Measure.pi (fun _ : Fin n ↦ (volume : Measure (Cube01 p)))).prod
        (Measure.pi (fun _ : Fin R ↦ Measure.pi (fun _ : Fin n ↦
          (volume : Measure (Cube01 p)))))).map
      (fun q : (Fin n → Cube01 p) × (Fin R → Fin n → Cube01 p) ↦
        mcTentPValue q.1 q.2 {j}) := by
  have : IsProbabilityMeasure (normalCopulaLaw p ρ) := isProbabilityMeasure_normalCopulaLaw p ρ
  exact map_mcTentPValue_singleton_eq_volume (normalCopulaLaw p ρ)
    (map_eval_normalCopulaLaw hp hρ1 hρ2) j

end Papers.arxiv_2509_06134
