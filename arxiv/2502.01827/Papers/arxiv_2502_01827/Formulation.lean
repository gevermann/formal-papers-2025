module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng, "Relatively-Secure LLM-Based
Steganography via Constrained Markov Decision Processes", arXiv:2502.01827 (v1),
https://arxiv.org/abs/2502.01827v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Convex.Integral

/-!
# Two-State Steganography CMDP Formulation and Problem Reduction

Mathematical formulation of relatively-secure LLM-based steganography as a two-state
Constrained Markov Decision Process (CMDP), the functional occupancy optimization problem
$\mathbf{P1}$, the four-variable deterministic policy problem $\mathbf{P2}$, the convex
reparametrization $\mathbf{P3}$ via perspective functions, and the equivalence
$(\mathbf{P1}) = (\mathbf{P2}) = (\mathbf{P3})$ (`arXiv:2502.01827v1`, Sections II–III and
Appendix A).

## Main declarations

* `Papers.arxiv_2502_01827.twoStatePMF`, `Papers.arxiv_2502_01827.stegaTV`: Bernoulli next-token
  distributions on `Fin 2` and total variation divergence `2 * |a - p|`.
* `Papers.arxiv_2502_01827.TwoStateStegaCMDP`: two-state steganography CMDP with original
  next-token transition probabilities `p : Fin 2 → ℝ` in `[0, 1]`, initial state distribution
  `initDist : PMF (Fin 2)`, and discount factor `γ ∈ [0, 1)`.
* `Papers.arxiv_2502_01827.stateMarginal`, `Papers.arxiv_2502_01827.discountedStateFreq`,
  `Papers.arxiv_2502_01827.occupancyOfPolicy`: infinite-horizon discounted Markov chain occupancy
  measures induced by stationary randomized policies.
* `Papers.arxiv_2502_01827.P1Feasible`, `Papers.arxiv_2502_01827.p1Objective`,
  `Papers.arxiv_2502_01827.p1OptVal`: functional occupancy LP $\mathbf{P1}$ over finite Borel
  measures on `[0, 1]`.
* `Papers.arxiv_2502_01827.P2Feasible`, `Papers.arxiv_2502_01827.p2Objective`,
  `Papers.arxiv_2502_01827.p2OptVal`, `Papers.arxiv_2502_01827.visitationDist`:
  deterministic-policy problem $\mathbf{P2}$ and unique state visitation frequencies.
* `Papers.arxiv_2502_01827.p1_eq_p2_optVal`, `Papers.arxiv_2502_01827.p1_jensen_reduction`,
  `Papers.arxiv_2502_01827.p1_density_jensen_reduction`: equivalence
  $(\mathbf{P1}) = (\mathbf{P2})$ and optimality of deterministic policies
  (`\label{thm:reduce_varto2}`, Appendix A `\label{pf:thm1}`).
* `Papers.arxiv_2502_01827.P3Feasible`, `Papers.arxiv_2502_01827.p3Objective`,
  `Papers.arxiv_2502_01827.p3OptVal`, `Papers.arxiv_2502_01827.p2_eq_p3_optVal`,
  `Papers.arxiv_2502_01827.concaveOn_p3Objective`, `Papers.arxiv_2502_01827.convexOn_p3TV`,
  `Papers.arxiv_2502_01827.convex_p3Feasible`: perspective-function reparametrization
  $\mathbf{P3}$ and convexity.

## Source correspondence

* Section II.B–C and Section III.A–B: `twoStatePMF`, `stegaTV`,
  `TwoStateStegaCMDP`, `stateMarginal`, `occupancyOfPolicy`, `P1Feasible`, `p1_flow_state1_iff`.
* Theorem 1 and Appendix A: `P2Feasible`,
  `diracOccupancy_p1Feasible`, `p1_jensen_reduction`, `p1_eq_p2_optVal`,
  `p1_density_jensen_reduction`.
* Section III.B and Eq. (45): `P3Feasible`,
  `p2_eq_p3_optVal`, `concaveOn_p3Objective`, `convexOn_p3TV`, `convex_p3Feasible`,
  `visitationDist`.

## Formalization Notes

None in Sections II–III.A and Appendix A; see `README.md#formalization-notes` for
discrepancies in Eq. (32), Appendix B.2, and Appendix C.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace Papers.arxiv_2502_01827

/-! ### Bernoulli Next-Token Distributions and Total Variation Divergence -/

section BernoulliAndTV

/-- Bernoulli probability mass function `(a, 1 - a)` on `Fin 2` for `a ∈ [0, 1]`. -/
def twoStatePMF (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun s : Fin 2 ↦ if s = 0 then ENNReal.ofReal a else ENNReal.ofReal (1 - a)) (by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, ← ENNReal.ofReal_add ha.1 (sub_nonneg.2 ha.2)]
    simp)

/-- Definitional unfolding of `twoStatePMF`. -/
lemma twoStatePMF_def (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    twoStatePMF a ha = PMF.ofFintype
      (fun s : Fin 2 ↦ if s = 0 then ENNReal.ofReal a else ENNReal.ofReal (1 - a)) (by
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero,
          ← ENNReal.ofReal_add ha.1 (sub_nonneg.2 ha.2)]
        simp) := rfl

/-- Mass assigned to token `0` by `twoStatePMF a ha`. -/
@[simp, grind =] lemma twoStatePMF_apply_zero (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    twoStatePMF a ha 0 = ENNReal.ofReal a := rfl

/-- Mass assigned to token `1` by `twoStatePMF a ha`. -/
@[simp, grind =] lemma twoStatePMF_apply_one (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    twoStatePMF a ha 1 = ENNReal.ofReal (1 - a) := rfl

/-- Shannon entropy of `twoStatePMF a ha` equals `Real.binEntropy a`. -/
@[simp] theorem pmfShannonEntropyReal_twoStatePMF {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    InformationTheory.pmfShannonEntropyReal (twoStatePMF a ha) = Real.binEntropy a := by
  rw [InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two, twoStatePMF_apply_zero,
    twoStatePMF_apply_one, ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.2 ha.2),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Total variation ($\ell_1$) divergence `2 * |a - p|` between `(a, 1 - a)` and `(p, 1 - p)`. -/
def stegaTV (p a : ℝ) : ℝ := 2 * |a - p|

/-- Definitional unfolding of `stegaTV`. -/
lemma stegaTV_def (p a : ℝ) : stegaTV p a = 2 * |a - p| := rfl

/-- Evaluation lemma for `stegaTV`. -/
@[simp, grind =] lemma stegaTV_apply (p a : ℝ) : stegaTV p a = 2 * |a - p| := rfl

/-- `stegaTV p a` is nonnegative. -/
theorem stegaTV_nonneg (p a : ℝ) : 0 ≤ stegaTV p a := by
  rw [stegaTV_def]
  positivity

/-- `stegaTV p a` vanishes if and only if `a = p`. -/
theorem stegaTV_eq_zero_iff (p a : ℝ) : stegaTV p a = 0 ↔ a = p := by
  simp [sub_eq_zero]

/-- `stegaTV p` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_stegaTV (p : ℝ) : Continuous (stegaTV p) := by
  rw [funext (stegaTV_def p)]
  fun_prop

/-- `stegaTV p` is convex on `ℝ`. -/
theorem convexOn_stegaTV (p : ℝ) : ConvexOn ℝ univ (stegaTV p) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [stegaTV_def, smul_eq_mul]
  have hcomb : u * x + v * y - p = u * (x - p) + v * (y - p) := by
    calc
      u * x + v * y - p = u * x + v * y - (u + v) * p := by rw [huv, one_mul]
      _ = u * (x - p) + v * (y - p) := by ring
  calc
    2 * |u * x + v * y - p| = 2 * |u * (x - p) + v * (y - p)| := by rw [hcomb]
    _ ≤ 2 * (|u * (x - p)| + |v * (y - p)|) := by gcongr; exact abs_add_le _ _
    _ = 2 * (u * |x - p| + v * |y - p|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ = u * (2 * |x - p|) + v * (2 * |y - p|) := by ring

/-- `stegaTV p a` coincides with the $\ell_1$ distance between `twoStatePMF a ha` and
`twoStatePMF p hp`. -/
theorem stegaTV_eq_sum_pmf {p a : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∑ s : Fin 2, |(twoStatePMF a ha s).toReal - (twoStatePMF p hp s).toReal| = stegaTV p a := by
  rw [Fin.sum_univ_two, twoStatePMF_apply_zero, twoStatePMF_apply_zero, twoStatePMF_apply_one,
    twoStatePMF_apply_one, ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 ha.2), ENNReal.toReal_ofReal (sub_nonneg.2 hp.2)]
  have hsub : 1 - a - (1 - p) = -(a - p) := by ring
  rw [hsub, abs_neg, ← two_mul, stegaTV_def]

end BernoulliAndTV

/-! ### Two-State Steganography CMDP Carrier -/

section CMDPCarrier

/-- Two-state Constrained Markov Decision Process (CMDP) modeling sequential LLM-based
steganography on state space `Fin 2`. -/
@[ext]
structure TwoStateStegaCMDP where
  /-- Original language model probability `p s = P(S_{t+1} = 0 | S_t = s)` at state `s`. -/
  p : Fin 2 → ℝ
  /-- Each transition probability `p s` lies in `[0, 1]`. -/
  hp : ∀ s : Fin 2, p s ∈ Icc (0 : ℝ) 1
  /-- Initial state distribution `d` on `Fin 2`. -/
  initDist : PMF (Fin 2)
  /-- Discount factor `γ ∈ [0, 1)`. -/
  γ : ℝ
  /-- Nonnegativity of `γ`. -/
  hγ_nonneg : 0 ≤ γ
  /-- Strict upper bound `γ < 1`. -/
  hγ_lt_one : γ < 1

namespace TwoStateStegaCMDP

variable (cmdp : TwoStateStegaCMDP)

/-- Real-valued initial probability `d(s)` at state `s`. -/
def initProb (s : Fin 2) : ℝ := (cmdp.initDist s).toReal

/-- Definitional unfolding of `TwoStateStegaCMDP.initProb`. -/
lemma initProb_def (s : Fin 2) : cmdp.initProb s = (cmdp.initDist s).toReal := rfl

/-- Initial state probability `cmdp.initProb s` is nonnegative. -/
@[simp] theorem initProb_nonneg (s : Fin 2) : 0 ≤ cmdp.initProb s :=
  ENNReal.toReal_nonneg

/-- Initial state probabilities sum to `1`. -/
@[simp] theorem initProb_sum_eq_one : cmdp.initProb 0 + cmdp.initProb 1 = 1 := by
  have hsum : ∑ s : Fin 2, cmdp.initDist s = 1 :=
    (tsum_fintype cmdp.initDist).symm.trans cmdp.initDist.tsum_coe
  have hne : ∀ s ∈ (Finset.univ : Finset (Fin 2)), cmdp.initDist s ≠ ⊤ :=
    fun s _ ↦ cmdp.initDist.apply_ne_top s
  rw [← Fin.sum_univ_two]
  simp only [initProb_def, ← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Initial state probability `cmdp.initProb s` is at most `1`. -/
theorem initProb_le_one (s : Fin 2) : cmdp.initProb s ≤ 1 := by
  fin_cases s <;> dsimp <;>
    linarith [cmdp.initProb_nonneg 0, cmdp.initProb_nonneg 1, cmdp.initProb_sum_eq_one]

/-- Discounted initial state visitation weight `d_s^γ = (1 - γ) * d(s)`. -/
def discountedInit (s : Fin 2) : ℝ := (1 - cmdp.γ) * cmdp.initProb s

/-- Definitional unfolding of `TwoStateStegaCMDP.discountedInit`. -/
lemma discountedInit_def (s : Fin 2) :
    cmdp.discountedInit s = (1 - cmdp.γ) * cmdp.initProb s := rfl

/-- `cmdp.discountedInit s` is nonnegative. -/
@[simp] theorem discountedInit_nonneg (s : Fin 2) : 0 ≤ cmdp.discountedInit s :=
  mul_nonneg (sub_nonneg.2 cmdp.hγ_lt_one.le) (cmdp.initProb_nonneg s)

/-- `cmdp.discountedInit 0 + cmdp.discountedInit 1 = 1 - cmdp.γ`. -/
theorem discountedInit_sum_eq_one_sub :
    cmdp.discountedInit 0 + cmdp.discountedInit 1 = 1 - cmdp.γ := by
  simp only [discountedInit_def, ← mul_add, cmdp.initProb_sum_eq_one, mul_one]

/-- `cmdp.discountedInit s ≤ 1 - cmdp.γ`. -/
theorem discountedInit_le_one_sub (s : Fin 2) : cmdp.discountedInit s ≤ 1 - cmdp.γ := by
  fin_cases s <;> dsimp <;> linarith [cmdp.discountedInit_nonneg 0, cmdp.discountedInit_nonneg 1,
    cmdp.discountedInit_sum_eq_one_sub]

/-- Original next-token Bernoulli distribution `p_s = (p s, 1 - p s)` at state `s`. -/
def originalPMF (s : Fin 2) : PMF (Fin 2) := twoStatePMF (cmdp.p s) (cmdp.hp s)

/-- Definitional unfolding of `TwoStateStegaCMDP.originalPMF`. -/
lemma originalPMF_def (s : Fin 2) :
    cmdp.originalPMF s = twoStatePMF (cmdp.p s) (cmdp.hp s) := rfl

end TwoStateStegaCMDP

end CMDPCarrier

/-! ### Stationary Randomized Policies and Discounted Occupancy Measures -/

section TrajectoryAndOccupancy

/-- A stationary randomized policy `π : Fin 2 → Measure ℝ` assigns to each state `s` a Borel
probability measure supported on `[0, 1]`. -/
def IsStegaPolicy (π : Fin 2 → Measure ℝ) : Prop :=
  ∀ s : Fin 2, IsProbabilityMeasure (π s) ∧ π s (Icc (0 : ℝ) 1)ᶜ = 0

/-- Definitional unfolding of `IsStegaPolicy`. -/
lemma isStegaPolicy_def (π : Fin 2 → Measure ℝ) :
    IsStegaPolicy π ↔ ∀ s : Fin 2, IsProbabilityMeasure (π s) ∧ π s (Icc (0 : ℝ) 1)ᶜ = 0 :=
  Iff.rfl

/-- Mean action `∫ a in [0, 1], a dπ(a | s)` under stationary policy `π` at state `s`. -/
def meanAction (π : Fin 2 → Measure ℝ) (s : Fin 2) : ℝ := ∫ a, a ∂(π s)

/-- Definitional unfolding of `meanAction`. -/
lemma meanAction_def (π : Fin 2 → Measure ℝ) (s : Fin 2) :
    meanAction π s = ∫ a, a ∂(π s) := rfl

private lemma ae_mem_Icc_of_compl_zero {μ : Measure ℝ} (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ a ∂μ, a ∈ Icc (0 : ℝ) 1 :=
  ae_iff.2 hμ

private lemma integrable_on_Icc_of_continuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_of_compl_zero hμ] with a ha
  exact hC a ha

/-- For a stationary policy `π`, `meanAction π s ∈ [0, 1]`. -/
theorem meanAction_mem_Icc {π : Fin 2 → Measure ℝ} (hπ : IsStegaPolicy π) (s : Fin 2) :
    meanAction π s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hprob, hsupp⟩ := hπ s
  have hae : ∀ᵐ a ∂(π s), a ∈ Icc (0 : ℝ) 1 := ae_mem_Icc_of_compl_zero hsupp
  have hint : Integrable (fun a : ℝ ↦ a) (π s) :=
    integrable_on_Icc_of_continuous hsupp continuous_id
  refine ⟨integral_nonneg_of_ae (hae.mono fun a ha ↦ ha.1), ?_⟩
  have hle : ∫ a, a ∂(π s) ≤ ∫ _ : ℝ, (1 : ℝ) ∂(π s) :=
    integral_mono_ae hint (integrable_const 1) (hae.mono fun a ha ↦ ha.2)
  simpa [meanAction_def] using hle

/-- `t`-step state marginal distribution `P_π(S_t = s)` under stationary policy `π`. -/
def stateMarginal (cmdp : TwoStateStegaCMDP) (π : Fin 2 → Measure ℝ) : ℕ → Fin 2 → ℝ
  | 0, s => cmdp.initProb s
  | t + 1, 0 =>
      stateMarginal cmdp π t 0 * meanAction π 0 + stateMarginal cmdp π t 1 * meanAction π 1
  | t + 1, 1 =>
      stateMarginal cmdp π t 0 * (1 - meanAction π 0) +
        stateMarginal cmdp π t 1 * (1 - meanAction π 1)

/-- At `t = 0`, `stateMarginal cmdp π 0 s = cmdp.initProb s`. -/
@[simp, grind =] theorem stateMarginal_zero (cmdp : TwoStateStegaCMDP) (π : Fin 2 → Measure ℝ)
    (s : Fin 2) : stateMarginal cmdp π 0 s = cmdp.initProb s := rfl

/-- Step recurrence for `stateMarginal` at state `0`. -/
@[simp, grind =] theorem stateMarginal_succ_zero (cmdp : TwoStateStegaCMDP)
    (π : Fin 2 → Measure ℝ) (t : ℕ) :
    stateMarginal cmdp π (t + 1) 0 =
      stateMarginal cmdp π t 0 * meanAction π 0 + stateMarginal cmdp π t 1 * meanAction π 1 := rfl

/-- Step recurrence for `stateMarginal` at state `1`. -/
@[simp, grind =] theorem stateMarginal_succ_one (cmdp : TwoStateStegaCMDP)
    (π : Fin 2 → Measure ℝ) (t : ℕ) :
    stateMarginal cmdp π (t + 1) 1 =
      stateMarginal cmdp π t 0 * (1 - meanAction π 0) +
        stateMarginal cmdp π t 1 * (1 - meanAction π 1) := rfl

/-- `stateMarginal cmdp π t s` is nonnegative and sums to `1` over `s : Fin 2`. -/
theorem stateMarginal_nonneg_and_sum (cmdp : TwoStateStegaCMDP) {π : Fin 2 → Measure ℝ}
    (hπ : IsStegaPolicy π) (t : ℕ) :
    (∀ s, 0 ≤ stateMarginal cmdp π t s) ∧
      stateMarginal cmdp π t 0 + stateMarginal cmdp π t 1 = 1 := by
  induction t with
  | zero => exact ⟨cmdp.initProb_nonneg, cmdp.initProb_sum_eq_one⟩
  | succ t ih =>
    obtain ⟨h0, hsum⟩ := ih
    have ha0 := meanAction_mem_Icc hπ 0
    have ha1 := meanAction_mem_Icc hπ 1
    refine ⟨fun s ↦ ?_, ?_⟩
    · fin_cases s
      · exact add_nonneg (mul_nonneg (h0 0) ha0.1) (mul_nonneg (h0 1) ha1.1)
      · exact add_nonneg (mul_nonneg (h0 0) (sub_nonneg.2 ha0.2))
          (mul_nonneg (h0 1) (sub_nonneg.2 ha1.2))
    · simp only [stateMarginal_succ_zero, stateMarginal_succ_one]
      linarith

/-- Discounted state visitation frequency `(1 - γ) ∑_{t=0}^∞ γ^t P_π(S_t = s)`. -/
def discountedStateFreq (cmdp : TwoStateStegaCMDP) (π : Fin 2 → Measure ℝ) (s : Fin 2) : ℝ :=
  (1 - cmdp.γ) * ∑' t : ℕ, cmdp.γ ^ t * stateMarginal cmdp π t s

/-- Definitional unfolding of `discountedStateFreq`. -/
lemma discountedStateFreq_def (cmdp : TwoStateStegaCMDP) (π : Fin 2 → Measure ℝ) (s : Fin 2) :
    discountedStateFreq cmdp π s =
      (1 - cmdp.γ) * ∑' t : ℕ, cmdp.γ ^ t * stateMarginal cmdp π t s := rfl

private theorem summable_gamma_pow_mul_bounded {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℕ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1) :
    Summable (fun t : ℕ ↦ γ ^ t * f t) := by
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ0 t) (hf0 t))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hγ0 t) (hf1 t))
    (summable_geometric_of_lt_one hγ0 hγ1)

private theorem stateMarginal_le_one (cmdp : TwoStateStegaCMDP) {π : Fin 2 → Measure ℝ}
    (hπ : IsStegaPolicy π) (t : ℕ) (s : Fin 2) : stateMarginal cmdp π t s ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := stateMarginal_nonneg_and_sum cmdp hπ t
  fin_cases s <;> dsimp <;> linarith [hnn 0, hnn 1]

/-- `discountedStateFreq cmdp π s` is nonnegative. -/
theorem discountedStateFreq_nonneg (cmdp : TwoStateStegaCMDP) {π : Fin 2 → Measure ℝ}
    (hπ : IsStegaPolicy π) (s : Fin 2) : 0 ≤ discountedStateFreq cmdp π s := by
  rw [discountedStateFreq_def]
  exact mul_nonneg (sub_nonneg.2 cmdp.hγ_lt_one.le)
    (tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg cmdp.hγ_nonneg t)
      ((stateMarginal_nonneg_and_sum cmdp hπ t).1 s))

/-- Total discounted state visitation frequencies sum to `1`. -/
theorem discountedStateFreq_sum_eq_one (cmdp : TwoStateStegaCMDP) {π : Fin 2 → Measure ℝ}
    (hπ : IsStegaPolicy π) :
    discountedStateFreq cmdp π 0 + discountedStateFreq cmdp π 1 = 1 := by
  have hs0 : Summable (fun t : ℕ ↦ cmdp.γ ^ t * stateMarginal cmdp π t 0) :=
    summable_gamma_pow_mul_bounded cmdp.hγ_nonneg cmdp.hγ_lt_one
      (fun t ↦ (stateMarginal_nonneg_and_sum cmdp hπ t).1 0)
      (fun t ↦ stateMarginal_le_one cmdp hπ t 0)
  have hs1 : Summable (fun t : ℕ ↦ cmdp.γ ^ t * stateMarginal cmdp π t 1) :=
    summable_gamma_pow_mul_bounded cmdp.hγ_nonneg cmdp.hγ_lt_one
      (fun t ↦ (stateMarginal_nonneg_and_sum cmdp hπ t).1 1)
      (fun t ↦ stateMarginal_le_one cmdp hπ t 1)
  rw [discountedStateFreq_def, discountedStateFreq_def, ← mul_add, ← hs0.tsum_add hs1]
  have hterm : (fun t : ℕ ↦
      cmdp.γ ^ t * stateMarginal cmdp π t 0 + cmdp.γ ^ t * stateMarginal cmdp π t 1) =
      fun t : ℕ ↦ cmdp.γ ^ t := by
    ext t
    rw [← mul_add, (stateMarginal_nonneg_and_sum cmdp hπ t).2, mul_one]
  rw [hterm, tsum_geometric_of_lt_one cmdp.hγ_nonneg cmdp.hγ_lt_one]
  have hne : 1 - cmdp.γ ≠ 0 := sub_ne_zero.2 cmdp.hγ_lt_one.ne'
  field_simp

/-- Discounted state-action occupancy measure `d(s, ·) = d_s * π(· | s)` on `ℝ`. -/
def occupancyOfPolicy (cmdp : TwoStateStegaCMDP) (π : Fin 2 → Measure ℝ) (s : Fin 2) :
    Measure ℝ :=
  ENNReal.ofReal (discountedStateFreq cmdp π s) • π s

/-- Definitional unfolding of `occupancyOfPolicy`. -/
lemma occupancyOfPolicy_def (cmdp : TwoStateStegaCMDP) (π : Fin 2 → Measure ℝ) (s : Fin 2) :
    occupancyOfPolicy cmdp π s = ENNReal.ofReal (discountedStateFreq cmdp π s) • π s := rfl

end TrajectoryAndOccupancy

/-! ### Optimization Problems P1, P2, P3 and Theorem 1 -/

section ProblemsAndTheorem1

/-- A family `ν : Fin 2 → Measure ℝ` is a valid occupancy measure if each `ν s` is a finite Borel
measure supported on `[0, 1]`. -/
def IsOccupancyMeasure (ν : Fin 2 → Measure ℝ) : Prop :=
  ∀ s : Fin 2, IsFiniteMeasure (ν s) ∧ ν s (Icc (0 : ℝ) 1)ᶜ = 0

/-- Definitional unfolding of `IsOccupancyMeasure`. -/
lemma isOccupancyMeasure_def (ν : Fin 2 → Measure ℝ) :
    IsOccupancyMeasure ν ↔ ∀ s : Fin 2, IsFiniteMeasure (ν s) ∧ ν s (Icc (0 : ℝ) 1)ᶜ = 0 :=
  Iff.rfl

/-- Objective value of $\mathbf{P1}$: `∑ s, ∫ a, H(a) dν_s(a)`. -/
def p1Objective (ν : Fin 2 → Measure ℝ) : ℝ :=
  (∫ a, Real.binEntropy a ∂(ν 0)) + (∫ a, Real.binEntropy a ∂(ν 1))

/-- Definitional unfolding of `p1Objective`. -/
lemma p1Objective_def (ν : Fin 2 → Measure ℝ) :
    p1Objective ν = (∫ a, Real.binEntropy a ∂(ν 0)) + (∫ a, Real.binEntropy a ∂(ν 1)) := rfl

/-- Feasibility predicate for problem $\mathbf{P1}$ (Eqs. (10)–(15)). -/
def P1Feasible (cmdp : TwoStateStegaCMDP) (b : ℝ) (ν : Fin 2 → Measure ℝ) : Prop :=
  IsOccupancyMeasure ν ∧
    (ν 0 univ).toReal - cmdp.γ * ((∫ a, a ∂(ν 0)) + (∫ a, a ∂(ν 1))) = cmdp.discountedInit 0 ∧
    (ν 0 univ).toReal + (ν 1 univ).toReal = 1 ∧
    (∫ a, stegaTV (cmdp.p 0) a ∂(ν 0)) + (∫ a, stegaTV (cmdp.p 1) a ∂(ν 1)) ≤ b

/-- Definitional unfolding of `P1Feasible`. -/
lemma p1Feasible_def (cmdp : TwoStateStegaCMDP) (b : ℝ) (ν : Fin 2 → Measure ℝ) :
    P1Feasible cmdp b ν ↔
      IsOccupancyMeasure ν ∧
      (ν 0 univ).toReal - cmdp.γ * ((∫ a, a ∂(ν 0)) + (∫ a, a ∂(ν 1))) = cmdp.discountedInit 0 ∧
      (ν 0 univ).toReal + (ν 1 univ).toReal = 1 ∧
      (∫ a, stegaTV (cmdp.p 0) a ∂(ν 0)) + (∫ a, stegaTV (cmdp.p 1) a ∂(ν 1)) ≤ b :=
  Iff.rfl

/-- Equivalence of the state-1 flow equation (Eq. (12)) and the unit-mass equation (Eq. (15))
under the state-0 flow equation (Eq. (11)). -/
theorem p1_flow_state1_iff (cmdp : TwoStateStegaCMDP) {ν : Fin 2 → Measure ℝ}
    (hocc : IsOccupancyMeasure ν)
    (h0 : (ν 0 univ).toReal - cmdp.γ * ((∫ a, a ∂(ν 0)) + (∫ a, a ∂(ν 1))) =
      cmdp.discountedInit 0) :
    (ν 1 univ).toReal - cmdp.γ * ((∫ a, (1 - a) ∂(ν 0)) + (∫ a, (1 - a) ∂(ν 1))) =
      cmdp.discountedInit 1 ↔
      (ν 0 univ).toReal + (ν 1 univ).toReal = 1 := by
  have : IsFiniteMeasure (ν 0) := (hocc 0).1
  have : IsFiniteMeasure (ν 1) := (hocc 1).1
  have hi0 : Integrable (fun a : ℝ ↦ a) (ν 0) :=
    integrable_on_Icc_of_continuous (hocc 0).2 continuous_id
  have hi1 : Integrable (fun a : ℝ ↦ a) (ν 1) :=
    integrable_on_Icc_of_continuous (hocc 1).2 continuous_id
  have hsub0 : ∫ a, (1 - a) ∂(ν 0) = (ν 0 univ).toReal - ∫ a, a ∂(ν 0) := by
    rw [integral_sub (integrable_const 1) hi0]
    simp [measureReal_def]
  have hsub1 : ∫ a, (1 - a) ∂(ν 1) = (ν 1 univ).toReal - ∫ a, a ∂(ν 1) := by
    rw [integral_sub (integrable_const 1) hi1]
    simp [measureReal_def]
  rw [hsub0, hsub1]
  have hdsum := cmdp.discountedInit_sum_eq_one_sub
  constructor <;> intro h
  · calc
      (ν 0 univ).toReal + (ν 1 univ).toReal
          = ((ν 0 univ).toReal - cmdp.γ * ((∫ a, a ∂(ν 0)) + (∫ a, a ∂(ν 1)))) +
              ((ν 1 univ).toReal - cmdp.γ * (((ν 0 univ).toReal - ∫ a, a ∂(ν 0)) +
                ((ν 1 univ).toReal - ∫ a, a ∂(ν 1)))) +
              cmdp.γ * ((ν 0 univ).toReal + (ν 1 univ).toReal) := by ring
      _ = cmdp.discountedInit 0 + cmdp.discountedInit 1 +
            cmdp.γ * ((ν 0 univ).toReal + (ν 1 univ).toReal) := by rw [h0, h]
      _ = (1 - cmdp.γ) + cmdp.γ * ((ν 0 univ).toReal + (ν 1 univ).toReal) := by rw [hdsum]
    nlinarith [cmdp.hγ_lt_one]
  · calc
      (ν 1 univ).toReal - cmdp.γ * (((ν 0 univ).toReal - ∫ a, a ∂(ν 0)) +
          ((ν 1 univ).toReal - ∫ a, a ∂(ν 1)))
          = ((ν 0 univ).toReal + (ν 1 univ).toReal) * (1 - cmdp.γ) -
              ((ν 0 univ).toReal - cmdp.γ * ((∫ a, a ∂(ν 0)) + (∫ a, a ∂(ν 1)))) := by ring
      _ = 1 * (1 - cmdp.γ) - cmdp.discountedInit 0 := by rw [h, h0]
      _ = cmdp.discountedInit 1 := by linarith

/-- Optimal value of problem $\mathbf{P1}$. -/
def p1OptVal (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  sSup (p1Objective '' {ν | P1Feasible cmdp b ν})

/-- Objective value of $\mathbf{P2}$: `d 0 * H(a 0) + d 1 * H(a 1)`. -/
def p2Objective (d a : Fin 2 → ℝ) : ℝ :=
  d 0 * Real.binEntropy (a 0) + d 1 * Real.binEntropy (a 1)

/-- Definitional unfolding of `p2Objective`. -/
lemma p2Objective_def (d a : Fin 2 → ℝ) :
    p2Objective d a = d 0 * Real.binEntropy (a 0) + d 1 * Real.binEntropy (a 1) := rfl

/-- Feasibility predicate for problem $\mathbf{P2}$ (Eqs. (17)–(22)). -/
def P2Feasible (cmdp : TwoStateStegaCMDP) (b : ℝ) (d a : Fin 2 → ℝ) : Prop :=
  (1 - cmdp.γ * a 0) * d 0 - cmdp.γ * a 1 * d 1 = cmdp.discountedInit 0 ∧
    d 0 + d 1 = 1 ∧
    d 0 * stegaTV (cmdp.p 0) (a 0) + d 1 * stegaTV (cmdp.p 1) (a 1) ≤ b ∧
    (∀ s : Fin 2, 0 ≤ d s) ∧
    (∀ s : Fin 2, a s ∈ Icc (0 : ℝ) 1)

/-- Definitional unfolding of `P2Feasible`. -/
lemma p2Feasible_def (cmdp : TwoStateStegaCMDP) (b : ℝ) (d a : Fin 2 → ℝ) :
    P2Feasible cmdp b d a ↔
      (1 - cmdp.γ * a 0) * d 0 - cmdp.γ * a 1 * d 1 = cmdp.discountedInit 0 ∧
      d 0 + d 1 = 1 ∧
      d 0 * stegaTV (cmdp.p 0) (a 0) + d 1 * stegaTV (cmdp.p 1) (a 1) ≤ b ∧
      (∀ s : Fin 2, 0 ≤ d s) ∧
      (∀ s : Fin 2, a s ∈ Icc (0 : ℝ) 1) :=
  Iff.rfl

/-- Optimal value of problem $\mathbf{P2}$. -/
def p2OptVal (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  sSup ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p2Objective p.1 p.2) ''
    {p | P2Feasible cmdp b p.1 p.2})

/-- Definitional unfolding of `p2OptVal`. -/
lemma p2OptVal_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    p2OptVal cmdp b =
      sSup ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p2Objective p.1 p.2) ''
        {p | P2Feasible cmdp b p.1 p.2}) := rfl

/-- A pair `(d, a)` is optimal for $\mathbf{P2}$ if it is feasible and attains the maximum
objective value among all feasible pairs. -/
def IsP2Optimal (cmdp : TwoStateStegaCMDP) (b : ℝ) (d a : Fin 2 → ℝ) : Prop :=
  P2Feasible cmdp b d a ∧ ∀ d' a', P2Feasible cmdp b d' a' → p2Objective d' a' ≤ p2Objective d a

/-- Definitional unfolding of `IsP2Optimal`. -/
lemma isP2Optimal_def (cmdp : TwoStateStegaCMDP) (b : ℝ) (d a : Fin 2 → ℝ) :
    IsP2Optimal cmdp b d a ↔
      P2Feasible cmdp b d a ∧
        ∀ d' a', P2Feasible cmdp b d' a' → p2Objective d' a' ≤ p2Objective d a :=
  Iff.rfl

/-- An occupancy measure `ν` is optimal for $\mathbf{P1}$ if it is feasible and attains the
maximum objective value among all feasible occupancy measures. -/
def IsP1Optimal (cmdp : TwoStateStegaCMDP) (b : ℝ) (ν : Fin 2 → Measure ℝ) : Prop :=
  P1Feasible cmdp b ν ∧ ∀ ν', P1Feasible cmdp b ν' → p1Objective ν' ≤ p1Objective ν

/-- Definitional unfolding of `IsP1Optimal`. -/
lemma isP1Optimal_def (cmdp : TwoStateStegaCMDP) (b : ℝ) (ν : Fin 2 → Measure ℝ) :
    IsP1Optimal cmdp b ν ↔
      P1Feasible cmdp b ν ∧ ∀ ν', P1Feasible cmdp b ν' → p1Objective ν' ≤ p1Objective ν :=
  Iff.rfl

/-- Closed-form stationary state visitation frequency `d_s(a_0, a_1)` induced by deterministic
action pair `a : Fin 2 → ℝ` (Eq. (45)). -/
def visitationDist (cmdp : TwoStateStegaCMDP) (a : Fin 2 → ℝ) (s : Fin 2) : ℝ :=
  if s = 0 then
    (cmdp.discountedInit 0 + cmdp.γ * a 1) / (1 - cmdp.γ * a 0 + cmdp.γ * a 1)
  else
    (1 - cmdp.γ * a 0 - cmdp.discountedInit 0) / (1 - cmdp.γ * a 0 + cmdp.γ * a 1)

/-- Evaluation of `visitationDist` at state `0`. -/
@[simp, grind =] theorem visitationDist_zero (cmdp : TwoStateStegaCMDP) (a : Fin 2 → ℝ) :
    visitationDist cmdp a 0 =
      (cmdp.discountedInit 0 + cmdp.γ * a 1) / (1 - cmdp.γ * a 0 + cmdp.γ * a 1) := rfl

/-- Evaluation of `visitationDist` at state `1`. -/
@[simp, grind =] theorem visitationDist_one (cmdp : TwoStateStegaCMDP) (a : Fin 2 → ℝ) :
    visitationDist cmdp a 1 =
      (1 - cmdp.γ * a 0 - cmdp.discountedInit 0) / (1 - cmdp.γ * a 0 + cmdp.γ * a 1) := rfl

/-- Positivity of the denominator `1 - γ * a_0 + γ * a_1` for `a_0, a_1 ∈ [0, 1]`. -/
theorem visitationDenom_pos (cmdp : TwoStateStegaCMDP) {a : Fin 2 → ℝ}
    (ha : ∀ s, a s ∈ Icc (0 : ℝ) 1) : 0 < 1 - cmdp.γ * a 0 + cmdp.γ * a 1 := by
  have h1 : cmdp.γ * a 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (ha 0).2
  have h2 : 0 ≤ cmdp.γ * a 1 := mul_nonneg cmdp.hγ_nonneg (ha 1).1
  linarith [cmdp.hγ_lt_one]

/-- `visitationDist cmdp a s` is nonnegative for any `a : Fin 2 → ℝ` in `[0, 1]`. -/
theorem visitationDist_nonneg (cmdp : TwoStateStegaCMDP) {a : Fin 2 → ℝ}
    (ha : ∀ s, a s ∈ Icc (0 : ℝ) 1) (s : Fin 2) : 0 ≤ visitationDist cmdp a s := by
  have hden := (visitationDenom_pos cmdp ha).le
  fin_cases s <;> dsimp
  · exact div_nonneg (add_nonneg (cmdp.discountedInit_nonneg 0)
      (mul_nonneg cmdp.hγ_nonneg (ha 1).1)) hden
  · have h1 : cmdp.γ * a 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (ha 0).2
    have h2 : cmdp.discountedInit 0 ≤ 1 - cmdp.γ := cmdp.discountedInit_le_one_sub 0
    exact div_nonneg (by linarith) hden

/-- `visitationDist cmdp a 0 + visitationDist cmdp a 1 = 1` for any `a : Fin 2 → ℝ` in `[0, 1]`. -/
theorem visitationDist_sum_eq_one (cmdp : TwoStateStegaCMDP) {a : Fin 2 → ℝ}
    (ha : ∀ s, a s ∈ Icc (0 : ℝ) 1) :
    visitationDist cmdp a 0 + visitationDist cmdp a 1 = 1 := by
  have hden : 1 - cmdp.γ * a 0 + cmdp.γ * a 1 ≠ 0 := (visitationDenom_pos cmdp ha).ne'
  rw [visitationDist_zero, visitationDist_one]
  field_simp
  ring

/-- Flow conservation identity satisfied by `visitationDist cmdp a`. -/
theorem visitationDist_flow_eq (cmdp : TwoStateStegaCMDP) {a : Fin 2 → ℝ}
    (ha : ∀ s, a s ∈ Icc (0 : ℝ) 1) :
    (1 - cmdp.γ * a 0) * visitationDist cmdp a 0 - cmdp.γ * a 1 * visitationDist cmdp a 1 =
      cmdp.discountedInit 0 := by
  have hden : 1 - cmdp.γ * a 0 + cmdp.γ * a 1 ≠ 0 := (visitationDenom_pos cmdp ha).ne'
  rw [visitationDist_zero, visitationDist_one]
  field_simp
  ring

/-- Uniqueness of `visitationDist`: the flow and unit-sum constraints uniquely determine `d` in
terms of `a`. -/
theorem p2_flow_iff_eq_visitationDist (cmdp : TwoStateStegaCMDP) {a d : Fin 2 → ℝ}
    (ha : ∀ s, a s ∈ Icc (0 : ℝ) 1) :
    ((1 - cmdp.γ * a 0) * d 0 - cmdp.γ * a 1 * d 1 = cmdp.discountedInit 0 ∧ d 0 + d 1 = 1) ↔
      d = visitationDist cmdp a := by
  constructor
  · rintro ⟨hflow, hsum⟩
    have hden : 1 - cmdp.γ * a 0 + cmdp.γ * a 1 ≠ 0 := (visitationDenom_pos cmdp ha).ne'
    have hd1 : d 1 = 1 - d 0 := by linarith
    have hd0_eq : d 0 = visitationDist cmdp a 0 := by
      rw [visitationDist_zero]
      apply (eq_div_iff hden).2
      have hmul : (1 - cmdp.γ * a 0) * d 0 - cmdp.γ * a 1 * (1 - d 0) = cmdp.discountedInit 0 := by
        simpa [hd1] using hflow
      linarith
    ext s
    fin_cases s <;> dsimp
    · exact hd0_eq
    · rw [hd1, hd0_eq, visitationDist_zero]
      field_simp
      ring
  · rintro rfl
    exact ⟨visitationDist_flow_eq cmdp ha, visitationDist_sum_eq_one cmdp ha⟩

/-- Induced state-action occupancy measure `d_s * δ_{a_s}` of a deterministic policy `a` with
state visitation frequencies `d` (Appendix A `\label{pf:thm1}`). -/
def diracOccupancy (d a : Fin 2 → ℝ) (s : Fin 2) : Measure ℝ :=
  ENNReal.ofReal (d s) • Measure.dirac (a s)

/-- Definitional unfolding of `diracOccupancy`. -/
lemma diracOccupancy_def (d a : Fin 2 → ℝ) (s : Fin 2) :
    diracOccupancy d a s = ENNReal.ofReal (d s) • Measure.dirac (a s) := rfl

private theorem diracOccupancy_integral (d a : Fin 2 → ℝ) (hd : ∀ s, 0 ≤ d s) (s : Fin 2)
    (f : ℝ → ℝ) : ∫ x, f x ∂(diracOccupancy d a s) = d s * f (a s) := by
  rw [diracOccupancy_def, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hd s),
    smul_eq_mul]

/-- Any feasible solution `(d, a)` of $\mathbf{P2}$ induces a feasible Dirac occupancy measure
`diracOccupancy d a` of $\mathbf{P1}$ with identical objective value (Appendix A). -/
theorem diracOccupancy_p1Feasible (cmdp : TwoStateStegaCMDP) {b : ℝ} {d a : Fin 2 → ℝ}
    (hfeas : P2Feasible cmdp b d a) :
    P1Feasible cmdp b (diracOccupancy d a) ∧
      p1Objective (diracOccupancy d a) = p2Objective d a := by
  rcases hfeas with ⟨hflow, hsum, htv, hd, ha⟩
  have hocc : IsOccupancyMeasure (diracOccupancy d a) := by
    intro s
    refine ⟨⟨by simp [diracOccupancy]⟩, ?_⟩
    rw [diracOccupancy_def, smul_apply]
    rw [Measure.dirac_apply' _ (measurableSet_Icc.compl)]
    simp [ha s]
  have huniv : ∀ s, (diracOccupancy d a s univ).toReal = d s := by
    intro s
    rw [diracOccupancy_def, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (hd s)]
  refine ⟨⟨hocc, ?_, ?_, ?_⟩, ?_⟩
  · rw [huniv 0, diracOccupancy_integral d a hd 0 (fun x : ℝ ↦ x),
      diracOccupancy_integral d a hd 1 (fun x : ℝ ↦ x)]
    linarith
  · rw [huniv 0, huniv 1, hsum]
  · rw [diracOccupancy_integral d a hd 0 (stegaTV (cmdp.p 0)),
      diracOccupancy_integral d a hd 1 (stegaTV (cmdp.p 1))]
    exact htv
  · rw [p1Objective_def, diracOccupancy_integral d a hd 0 Real.binEntropy,
      diracOccupancy_integral d a hd 1 Real.binEntropy, p2Objective_def]

/-- Jensen reduction from $\mathbf{P1}$ to $\mathbf{P2}$ (Appendix A `\label{pf:thm1}`): for every
feasible occupancy measure `ν` of $\mathbf{P1}$, there exists a feasible deterministic policy
`(d, a)` for $\mathbf{P2}$ achieving at least the same objective value. -/
theorem p1_jensen_reduction (cmdp : TwoStateStegaCMDP) {b : ℝ} {ν : Fin 2 → Measure ℝ}
    (hfeas : P1Feasible cmdp b ν) :
    ∃ d a : Fin 2 → ℝ, P2Feasible cmdp b d a ∧ p1Objective ν ≤ p2Objective d a := by
  rcases hfeas with ⟨hocc, hflow, hsum, htv⟩
  let d : Fin 2 → ℝ := fun s ↦ (ν s univ).toReal
  let a : Fin 2 → ℝ := fun s ↦ if d s = 0 then cmdp.p s else (d s)⁻¹ * ∫ x, x ∂(ν s)
  have hd_nn : ∀ s, 0 ≤ d s := fun s ↦ ENNReal.toReal_nonneg
  have hda : ∀ s, d s * a s = ∫ x, x ∂(ν s) := by
    intro s
    by_cases hds : d s = 0
    · simp only [a, hds, ↓reduceIte, zero_mul]
      have hzero : ν s = 0 := by
        have h1 : ν s univ = 0 := by
          have := (hocc s).1.measure_univ_lt_top.ne
          exact (ENNReal.toReal_eq_zero_iff (ν s univ)).1 hds |>.resolve_right this
        exact Measure.measure_univ_eq_zero.1 h1
      simp [hzero]
    · simp only [a, hds, ↓reduceIte]
      field_simp
  have ha_mem : ∀ s, a s ∈ Icc (0 : ℝ) 1 := by
    intro s
    by_cases hds : d s = 0
    · simpa [a, hds] using cmdp.hp s
    · have hne_top : ν s univ ≠ ⊤ := (hocc s).1.measure_univ_lt_top.ne
      have hne_zero : ν s univ ≠ 0 := by
        intro h0
        exact hds (by simp [d, h0])
      let μ : Measure ℝ := (ν s univ)⁻¹ • ν s
      have hprob : IsProbabilityMeasure μ :=
        ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne_zero hne_top]⟩
      have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
        ae_mem_Icc_of_compl_zero (by simp [μ, (hocc s).2])
      have hint : Integrable (fun x : ℝ ↦ x) μ :=
        integrable_on_Icc_of_continuous (by simp [μ, (hocc s).2]) continuous_id
      have hμ_int : ∫ x, x ∂μ = a s := by
        simp [μ, a, hds, integral_smul_measure, d, ENNReal.toReal_inv]
      rw [← hμ_int]
      refine ⟨integral_nonneg_of_ae (hae.mono fun x hx ↦ hx.1), ?_⟩
      have hle := integral_mono_ae hint (integrable_const (1 : ℝ)) (hae.mono fun x hx ↦ hx.2)
      simpa using hle
  have hjensen : ∀ s, d s * stegaTV (cmdp.p s) (a s) ≤ ∫ x, stegaTV (cmdp.p s) x ∂(ν s) ∧
      ∫ x, Real.binEntropy x ∂(ν s) ≤ d s * Real.binEntropy (a s) := by
    intro s
    by_cases hds : d s = 0
    · have hzero : ν s = 0 := by
        have h1 : ν s univ = 0 :=
          (ENNReal.toReal_eq_zero_iff (ν s univ)).1 hds
            |>.resolve_right (hocc s).1.measure_univ_lt_top.ne
        exact Measure.measure_univ_eq_zero.1 h1
      simp [hds, hzero]
    · have hne_top : ν s univ ≠ ⊤ := (hocc s).1.measure_univ_lt_top.ne
      have hne_zero : ν s univ ≠ 0 := fun h0 ↦ hds (by simp [d, h0])
      let μ : Measure ℝ := (ν s univ)⁻¹ • ν s
      have hprob : IsProbabilityMeasure μ :=
        ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne_zero hne_top]⟩
      have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
        ae_mem_Icc_of_compl_zero (by simp [μ, (hocc s).2])
      have hint : Integrable (fun x : ℝ ↦ x) μ :=
        integrable_on_Icc_of_continuous (by simp [μ, (hocc s).2]) continuous_id
      have hμ_int : ∫ x, x ∂μ = a s := by
        simp [μ, a, hds, integral_smul_measure, d, ENNReal.toReal_inv]
      have htv_j := (convexOn_stegaTV (cmdp.p s)).subset (subset_univ _) (convex_Icc 0 1)
        |>.map_integral_le (continuous_stegaTV (cmdp.p s)).continuousOn isClosed_Icc hae hint
        (integrable_on_Icc_of_continuous (by simp [μ, (hocc s).2]) (continuous_stegaTV (cmdp.p s)))
      have hent_j := Real.strictConcave_binEntropy.concaveOn.le_map_integral
        Real.binEntropy_continuous.continuousOn isClosed_Icc hae hint
        (integrable_on_Icc_of_continuous (by simp [μ, (hocc s).2]) Real.binEntropy_continuous)
      rw [hμ_int] at htv_j hent_j
      have hscale : ∀ f : ℝ → ℝ, ∫ x, f x ∂(ν s) = d s * ∫ x, f x ∂μ := by
        intro f
        simp only [μ, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, d]
        rw [← mul_assoc, mul_inv_cancel₀ hds, one_mul]
      rw [hscale (stegaTV (cmdp.p s)), hscale Real.binEntropy]
      exact ⟨mul_le_mul_of_nonneg_left htv_j (hd_nn s),
        mul_le_mul_of_nonneg_left hent_j (hd_nn s)⟩
  refine ⟨d, a, ⟨?_, hsum, ?_, hd_nn, ha_mem⟩, ?_⟩
  · have := hflow
    rw [← hda 0, ← hda 1] at this
    dsimp [d]
    linarith
  · exact le_trans (add_le_add (hjensen 0).1 (hjensen 1).1) htv
  · exact add_le_add (hjensen 0).2 (hjensen 1).2

/-- **Theorem 1**: problems $\mathbf{P1}$ and $\mathbf{P2}$ have
the exact same optimal value (`(P1) = (P2)`), and any optimal solution of $\mathbf{P2}$ yields an
optimal deterministic Dirac occupancy measure for $\mathbf{P1}$. -/
theorem p1_eq_p2_optVal (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    p1OptVal cmdp b = p2OptVal cmdp b := by
  refine le_antisymm ?_ ?_
  · by_cases hne : ({ν | P1Feasible cmdp b ν} : Set (Fin 2 → Measure ℝ)).Nonempty
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨ν, hν, rfl⟩
      obtain ⟨d, a, hda, hle⟩ := p1_jensen_reduction cmdp hν
      have hbdd : BddAbove ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p2Objective p.1 p.2) ''
          {p | P2Feasible cmdp b p.1 p.2}) := by
        refine ⟨2 * Real.log 2, ?_⟩
        rintro _ ⟨⟨d', a'⟩, ⟨_, hsum', _, hd', _⟩, rfl⟩
        change d' 0 * Real.binEntropy (a' 0) + d' 1 * Real.binEntropy (a' 1) ≤ 2 * Real.log 2
        have hsum1 : d' 0 + d' 1 = 1 := hsum'
        have h0 : d' 0 * Real.binEntropy (a' 0) ≤ d' 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (hd' 0)
        have h1 : d' 1 * Real.binEntropy (a' 1) ≤ d' 1 * Real.log 2 :=
          mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (hd' 1)
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith [hd' 0, hd' 1]
      exact hle.trans (le_csSup hbdd ⟨(d, a), hda, rfl⟩)
    · rw [not_nonempty_iff_eq_empty] at hne
      have hemp2 : {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | P2Feasible cmdp b p.1 p.2} = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun ⟨d, a⟩ hda ↦ ?_
        have hmem : diracOccupancy d a ∈ {ν | P1Feasible cmdp b ν} :=
          (diracOccupancy_p1Feasible cmdp hda).1
        rw [hne] at hmem
        exact hmem
      simp [p1OptVal, p2OptVal, hne, hemp2]
  · by_cases hne2 : ({p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | P2Feasible cmdp b p.1 p.2} :
        Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))).Nonempty
    · refine csSup_le (hne2.image _) ?_
      rintro _ ⟨⟨d, a⟩, hda, rfl⟩
      obtain ⟨h1, heq⟩ := diracOccupancy_p1Feasible cmdp hda
      have hbdd : BddAbove (p1Objective '' {ν | P1Feasible cmdp b ν}) := by
        refine ⟨2 * Real.log 2, ?_⟩
        rintro _ ⟨ν, hν, rfl⟩
        obtain ⟨d', a', ⟨_, hsum', _, hd', _⟩, hle⟩ := p1_jensen_reduction cmdp hν
        rw [p2Objective_def] at hle
        have h0 : d' 0 * Real.binEntropy (a' 0) ≤ d' 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (hd' 0)
        have h1' : d' 1 * Real.binEntropy (a' 1) ≤ d' 1 * Real.log 2 :=
          mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (hd' 1)
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith [hd' 0, hd' 1]
      change p2Objective d a ≤ p1OptVal cmdp b
      rw [← heq]
      exact le_csSup hbdd ⟨diracOccupancy d a, h1, rfl⟩
    · rw [not_nonempty_iff_eq_empty] at hne2
      have hemp1 : {ν | P1Feasible cmdp b ν} = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun ν hν ↦ ?_
        obtain ⟨d, a, hda, _⟩ := p1_jensen_reduction cmdp hν
        have hmem : (d, a) ∈ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | P2Feasible cmdp b p.1 p.2} := hda
        rw [hne2] at hmem
        exact hmem
      simp [p1OptVal, p2OptVal, hemp1, hne2]

/-- Optimality transfer from $\mathbf{P2}$ to $\mathbf{P1}$: an optimal solution `(d, a)` of
$\mathbf{P2}$ yields an optimal Dirac occupancy measure `diracOccupancy d a` of $\mathbf{P1}$. -/
theorem isP1Optimal_diracOccupancy (cmdp : TwoStateStegaCMDP) {b : ℝ} {d a : Fin 2 → ℝ}
    (hopt : IsP2Optimal cmdp b d a) : IsP1Optimal cmdp b (diracOccupancy d a) := by
  obtain ⟨hfeas, hmax⟩ := hopt
  obtain ⟨h1, heq⟩ := diracOccupancy_p1Feasible cmdp hfeas
  refine ⟨h1, fun ν hν ↦ ?_⟩
  obtain ⟨d', a', hda', hle⟩ := p1_jensen_reduction cmdp hν
  exact hle.trans ((hmax d' a' hda').trans_eq heq.symm)

/-- Specialization of Theorem 1 to Lebesgue-integrable occupancy density functions `d(s, a)` on
`[0, 1]` (Eqs. (10)–(15) and Appendix A). -/
theorem p1_density_jensen_reduction (cmdp : TwoStateStegaCMDP) {b : ℝ}
    (dens : Fin 2 → ℝ → ℝ)
    (hd_nn : ∀ s a, a ∈ Icc (0 : ℝ) 1 → 0 ≤ dens s a)
    (hd_int : ∀ s, IntegrableOn (dens s) (Icc (0 : ℝ) 1) volume)
    (hflow : (∫ a in Icc (0 : ℝ) 1, dens 0 a) -
      cmdp.γ * ((∫ a in Icc (0 : ℝ) 1, a * dens 0 a) + (∫ a in Icc (0 : ℝ) 1, a * dens 1 a)) =
      cmdp.discountedInit 0)
    (hsum : (∫ a in Icc (0 : ℝ) 1, dens 0 a) + (∫ a in Icc (0 : ℝ) 1, dens 1 a) = 1)
    (htv : (∫ a in Icc (0 : ℝ) 1, stegaTV (cmdp.p 0) a * dens 0 a) +
      (∫ a in Icc (0 : ℝ) 1, stegaTV (cmdp.p 1) a * dens 1 a) ≤ b) :
    ∃ d a : Fin 2 → ℝ, P2Feasible cmdp b d a ∧
      (∫ a in Icc (0 : ℝ) 1, Real.binEntropy a * dens 0 a) +
        (∫ a in Icc (0 : ℝ) 1, Real.binEntropy a * dens 1 a) ≤ p2Objective d a := by
  let ν : Fin 2 → Measure ℝ := fun s ↦
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun a ↦ ENNReal.ofReal (dens s a))
  have hocc : IsOccupancyMeasure ν := by
    intro s
    refine ⟨isFiniteMeasure_withDensity_ofReal (hd_int s).hasFiniteIntegral, ?_⟩
    rw [withDensity_apply _ (measurableSet_Icc.compl)]
    simp
  have hint_eq : ∀ s (f : ℝ → ℝ), Continuous f →
      ∫ a, f a ∂(ν s) = ∫ a in Icc (0 : ℝ) 1, f a * dens s a := by
    intro s f hf
    have hae_nn : ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ dens s a :=
      (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun a ha ↦ hd_nn s a ha)
    have hprod_int : Integrable (fun a ↦ f a * dens s a) (volume.restrict (Icc (0 : ℝ) 1)) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
      refine Integrable.bdd_mul (c := C) (hd_int s) hf.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ fun a ha ↦ hC a ha
    have hmeas : AEMeasurable (fun a ↦ ENNReal.ofReal (dens s a))
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hd_int s).aestronglyMeasurable.aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (hae_nn.mono fun a _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hae_nn.mono fun a ha ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal ha, smul_eq_mul, mul_comm]
  have huniv : ∀ s, (ν s univ).toReal = ∫ a in Icc (0 : ℝ) 1, dens s a := by
    intro s
    have h1 := hint_eq s (fun _ ↦ 1) continuous_const
    simpa [measureReal_def] using h1
  have hν_feas : P1Feasible cmdp b ν := by
    refine ⟨hocc, ?_, ?_, ?_⟩
    · rw [huniv 0, hint_eq 0 (fun x : ℝ ↦ x) continuous_id,
        hint_eq 1 (fun x : ℝ ↦ x) continuous_id]
      exact hflow
    · rw [huniv 0, huniv 1]
      exact hsum
    · rw [hint_eq 0 (stegaTV (cmdp.p 0)) (continuous_stegaTV _),
        hint_eq 1 (stegaTV (cmdp.p 1)) (continuous_stegaTV _)]
      exact htv
  obtain ⟨d, a, hda, hle⟩ := p1_jensen_reduction cmdp hν_feas
  refine ⟨d, a, hda, ?_⟩
  rwa [p1Objective_def, hint_eq 0 Real.binEntropy Real.binEntropy_continuous,
    hint_eq 1 Real.binEntropy Real.binEntropy_continuous] at hle

/-- Objective value of the convex reparametrization $\mathbf{P3}$ via `TauCeti.realPerspective`
(Eq. (24)). -/
def p3Objective (x d : Fin 2 → ℝ) : ℝ :=
  TauCeti.realPerspective Real.binEntropy (x 0, d 0) +
    TauCeti.realPerspective Real.binEntropy (x 1, d 1)

/-- Definitional unfolding of `p3Objective`. -/
lemma p3Objective_def (x d : Fin 2 → ℝ) :
    p3Objective x d =
      TauCeti.realPerspective Real.binEntropy (x 0, d 0) +
        TauCeti.realPerspective Real.binEntropy (x 1, d 1) := rfl

/-- Feasibility predicate for problem $\mathbf{P3}$ (Eqs. (25)–(29)). -/
def P3Feasible (cmdp : TwoStateStegaCMDP) (b : ℝ) (x d : Fin 2 → ℝ) : Prop :=
  (d 0 - cmdp.γ * x 0) - cmdp.γ * x 1 = cmdp.discountedInit 0 ∧
    d 0 + d 1 = 1 ∧
    TauCeti.realPerspective (stegaTV (cmdp.p 0)) (x 0, d 0) +
      TauCeti.realPerspective (stegaTV (cmdp.p 1)) (x 1, d 1) ≤ b ∧
    (∀ s : Fin 2, 0 ≤ d s) ∧
    (∀ s : Fin 2, 0 ≤ x s ∧ x s ≤ d s)

/-- Definitional unfolding of `P3Feasible`. -/
lemma p3Feasible_def (cmdp : TwoStateStegaCMDP) (b : ℝ) (x d : Fin 2 → ℝ) :
    P3Feasible cmdp b x d ↔
      (d 0 - cmdp.γ * x 0) - cmdp.γ * x 1 = cmdp.discountedInit 0 ∧
      d 0 + d 1 = 1 ∧
      TauCeti.realPerspective (stegaTV (cmdp.p 0)) (x 0, d 0) +
        TauCeti.realPerspective (stegaTV (cmdp.p 1)) (x 1, d 1) ≤ b ∧
      (∀ s : Fin 2, 0 ≤ d s) ∧
      (∀ s : Fin 2, 0 ≤ x s ∧ x s ≤ d s) :=
  Iff.rfl

/-- Optimal value of problem $\mathbf{P3}$. -/
def p3OptVal (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  sSup ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p3Objective p.1 p.2) ''
    {p | P3Feasible cmdp b p.1 p.2})

/-- A pair `(x, d)` is optimal for $\mathbf{P3}$ if it is feasible and attains the maximum
objective value among all feasible pairs. -/
def IsP3Optimal (cmdp : TwoStateStegaCMDP) (b : ℝ) (x d : Fin 2 → ℝ) : Prop :=
  P3Feasible cmdp b x d ∧ ∀ x' d', P3Feasible cmdp b x' d' → p3Objective x' d' ≤ p3Objective x d

/-- On `{(x, d) | 0 ≤ d ∧ 0 ≤ x ∧ x ≤ d}`, the perspective of `stegaTV p` equals
`2 * |x - d * p|`. -/
theorem realPerspective_stegaTV_eq {p x d : ℝ} (hd : 0 ≤ d) (hx0 : 0 ≤ x) (hxd : x ≤ d) :
    TauCeti.realPerspective (stegaTV p) (x, d) = 2 * |x - d * p| := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · have hx : x = 0 := le_antisymm hxd hx0
    simp [hx]
  · rw [TauCeti.realPerspective_of_pos _ hd_pos, smul_eq_mul, stegaTV_apply]
    have h1 : d⁻¹ * x - p = d⁻¹ * (x - d * p) := by field_simp [hd_pos.ne']
    rw [h1, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
    field_simp [hd_pos.ne']

/-- Forward map `(d, a) ↦ (a * d, d)` from $\mathbf{P2}$ to $\mathbf{P3}$. -/
theorem p2_to_p3 (cmdp : TwoStateStegaCMDP) {b : ℝ} {d a : Fin 2 → ℝ}
    (hfeas : P2Feasible cmdp b d a) :
    P3Feasible cmdp b (fun s ↦ a s * d s) d ∧
      p3Objective (fun s ↦ a s * d s) d = p2Objective d a := by
  rcases hfeas with ⟨hflow, hsum, htv, hd, ha⟩
  have hpersp_ent : ∀ s, TauCeti.realPerspective Real.binEntropy (a s * d s, d s) =
      d s * Real.binEntropy (a s) := by
    intro s
    rcases (hd s).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [TauCeti.realPerspective_of_pos _ hpos, smul_eq_mul]
      congr 1
      field_simp [hpos.ne']
  have hpersp_tv : ∀ s, TauCeti.realPerspective (stegaTV (cmdp.p s)) (a s * d s, d s) =
      d s * stegaTV (cmdp.p s) (a s) := by
    intro s
    rcases (hd s).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [TauCeti.realPerspective_of_pos _ hpos, smul_eq_mul]
      congr 1
      field_simp [hpos.ne']
  refine ⟨⟨?_, hsum, ?_, hd, fun s ↦ ⟨mul_nonneg (ha s).1 (hd s),
    mul_le_of_le_one_left (hd s) (ha s).2⟩⟩, ?_⟩
  · linarith
  · rw [hpersp_tv 0, hpersp_tv 1]
    exact htv
  · rw [p3Objective_def, hpersp_ent 0, hpersp_ent 1, p2Objective_def]

/-- Backward map `(x, d) ↦ (d, a)` from $\mathbf{P3}$ to $\mathbf{P2}$. -/
theorem p3_to_p2 (cmdp : TwoStateStegaCMDP) {b : ℝ} {x d : Fin 2 → ℝ}
    (hfeas : P3Feasible cmdp b x d) :
    ∃ a : Fin 2 → ℝ, P2Feasible cmdp b d a ∧ p2Objective d a = p3Objective x d := by
  rcases hfeas with ⟨hflow, hsum, htv, hd, hx⟩
  let a : Fin 2 → ℝ := fun s ↦ if d s = 0 then cmdp.p s else x s / d s
  have hda : ∀ s, a s * d s = x s := by
    intro s
    by_cases h0 : d s = 0
    · have hx0 : x s = 0 := le_antisymm ((hx s).2.trans_eq h0) (hx s).1
      simp [a, h0, hx0]
    · simp [a, h0, div_mul_cancel₀ _ h0]
  have ha_mem : ∀ s, a s ∈ Icc (0 : ℝ) 1 := by
    intro s
    by_cases h0 : d s = 0
    · simpa [a, h0] using cmdp.hp s
    · have hpos : 0 < d s := lt_of_le_of_ne (hd s) (Ne.symm h0)
      simp only [a, h0, ↓reduceIte]
      exact ⟨div_nonneg (hx s).1 hpos.le, (div_le_one hpos).2 (hx s).2⟩
  have hpersp_ent : ∀ s, d s * Real.binEntropy (a s) =
      TauCeti.realPerspective Real.binEntropy (x s, d s) := by
    intro s
    rcases (hd s).eq_or_lt with h0 | hpos
    · have hx0 : x s = 0 := le_antisymm ((hx s).2.trans_eq h0.symm) (hx s).1
      simp [← h0, hx0]
    · rw [TauCeti.realPerspective_of_pos _ hpos, smul_eq_mul]
      simp [a, hpos.ne', div_eq_inv_mul]
  have hpersp_tv : ∀ s, d s * stegaTV (cmdp.p s) (a s) =
      TauCeti.realPerspective (stegaTV (cmdp.p s)) (x s, d s) := by
    intro s
    rcases (hd s).eq_or_lt with h0 | hpos
    · have hx0 : x s = 0 := le_antisymm ((hx s).2.trans_eq h0.symm) (hx s).1
      simp [← h0, hx0]
    · rw [TauCeti.realPerspective_of_pos _ hpos, smul_eq_mul]
      simp [a, hpos.ne', div_eq_inv_mul]
  refine ⟨a, ⟨?_, hsum, ?_, hd, ha_mem⟩, ?_⟩
  · have h1 := hflow
    rw [← hda 0, ← hda 1] at h1
    linarith
  · rw [hpersp_tv 0, hpersp_tv 1]
    exact htv
  · rw [p2Objective_def, hpersp_ent 0, hpersp_ent 1, p3Objective_def]

/-- Equivalence of problems $\mathbf{P2}$ and $\mathbf{P3}$ (`p2OptVal = p3OptVal`). -/
theorem p2_eq_p3_optVal (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    p2OptVal cmdp b = p3OptVal cmdp b := by
  have himg : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p2Objective p.1 p.2) ''
      {p | P2Feasible cmdp b p.1 p.2} =
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p3Objective p.1 p.2) ''
      {p | P3Feasible cmdp b p.1 p.2} := by
    ext y
    constructor
    · rintro ⟨⟨d, a⟩, hda, rfl⟩
      obtain ⟨h3, heq⟩ := p2_to_p3 cmdp hda
      exact ⟨(fun s ↦ a s * d s, d), h3, heq⟩
    · rintro ⟨⟨x, d⟩, hxd, rfl⟩
      obtain ⟨a, h2, heq⟩ := p3_to_p2 cmdp hxd
      exact ⟨(d, a), h2, heq⟩
  rw [p2OptVal, p3OptVal, himg]

/-- Equivalence of optimality between `(d, a)` in $\mathbf{P2}$ and `(a * d, d)` in
$\mathbf{P3}$. -/
theorem isP2Optimal_iff_isP3Optimal (cmdp : TwoStateStegaCMDP) {b : ℝ} {d a : Fin 2 → ℝ}
    (hfeas : P2Feasible cmdp b d a) :
    IsP2Optimal cmdp b d a ↔ IsP3Optimal cmdp b (fun s ↦ a s * d s) d := by
  obtain ⟨h3, heq⟩ := p2_to_p3 cmdp hfeas
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨h3, fun x' d' hx'd' ↦ ?_⟩
    obtain ⟨a', hda', heq'⟩ := p3_to_p2 cmdp hx'd'
    exact heq'.symm.trans_le ((hmax d' a' hda').trans_eq heq.symm)
  · rintro ⟨_, hmax⟩
    refine ⟨hfeas, fun d' a' hda' ↦ ?_⟩
    obtain ⟨h3', heq'⟩ := p2_to_p3 cmdp hda'
    exact heq'.symm.trans_le ((hmax (fun s ↦ a' s * d' s) d' h3').trans_eq heq)

private theorem convexOn_realPerspective_closure {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ S f) :
    ConvexOn ℝ {q : ℝ × ℝ | (q.2 = 0 ∧ q.1 = 0) ∨ (0 < q.2 ∧ q.2⁻¹ * q.1 ∈ S)}
      (TauCeti.realPerspective f) := by
  have hopen := TauCeti.convexOn_realPerspective hf
  refine ⟨fun x hx y hy u v hu hv huv ↦ ?_, fun x hx y hy u v hu hv huv ↦ ?_⟩
  · rcases hx with ⟨hx2, hx1⟩ | hx
    · rcases hy with ⟨hy2, hy1⟩ | hy
      · left; simp [hx2, hx1, hy2, hy1]
      · rcases hv.eq_or_lt with rfl | hv_pos
        · left; simp [hx2, hx1]
        · right
          have hpos : 0 < (u • x + v • y).2 := by dsimp; nlinarith [hx2, hy.1, hv_pos]
          refine ⟨hpos, ?_⟩
          have hinv : (u • x + v • y).2⁻¹ * (u • x + v • y).1 = y.2⁻¹ * y.1 := by
            have h0 : u * x.2 = 0 := by simp [hx2]
            have h1 : u * x.1 = 0 := by simp [hx1]
            change (u * x.2 + v * y.2)⁻¹ * (u * x.1 + v * y.1) = y.2⁻¹ * y.1
            rw [h0, h1, zero_add, zero_add]
            field_simp [hv_pos.ne', hy.1.ne']
          change (u • x + v • y).2⁻¹ * (u • x + v • y).1 ∈ S
          rw [hinv]
          exact hy.2
    · rcases hy with ⟨hy2, hy1⟩ | hy
      · rcases hu.eq_or_lt with rfl | hu_pos
        · left; simp [hy2, hy1]
        · right
          have hpos : 0 < (u • x + v • y).2 := by dsimp; nlinarith [hy2, hx.1, hu_pos]
          refine ⟨hpos, ?_⟩
          have hinv : (u • x + v • y).2⁻¹ * (u • x + v • y).1 = x.2⁻¹ * x.1 := by
            have h0 : v * y.2 = 0 := by simp [hy2]
            have h1 : v * y.1 = 0 := by simp [hy1]
            change (u * x.2 + v * y.2)⁻¹ * (u * x.1 + v * y.1) = x.2⁻¹ * x.1
            rw [h0, h1, add_zero, add_zero]
            field_simp [hu_pos.ne', hx.1.ne']
          change (u • x + v • y).2⁻¹ * (u • x + v • y).1 ∈ S
          rw [hinv]
          exact hx.2
      · right
        simpa [smul_eq_mul] using hopen.1 hx hy hu hv huv
  · rcases hx with ⟨hx2, hx1⟩ | hx
    · rcases hy with ⟨hy2, hy1⟩ | hy
      · have h0' : TauCeti.realPerspective f (0, 0) = 0 := by simp
        have hcomb : u • x + v • y = (0, 0) := by ext <;> simp [hx1, hx2, hy1, hy2]
        have hx0 : x = (0, 0) := Prod.ext hx1 hx2
        have hy0 : y = (0, 0) := Prod.ext hy1 hy2
        rw [hcomb, hx0, hy0, h0']
        simp
      · rcases hv.eq_or_lt with rfl | hv_pos
        · have hcomb : u • x + (0 : ℝ) • y = (0, 0) := by ext <;> simp [hx1, hx2]
          have hx0 : x = (0, 0) := Prod.ext hx1 hx2
          rw [hcomb, hx0]
          simp
        · have hcomb : u • x + v • y = v • y := by ext <;> simp [hx1, hx2]
          have hx0 : x = (0, 0) := Prod.ext hx1 hx2
          rw [hcomb, hx0, TauCeti.realPerspective_zero_right,
            TauCeti.realPerspective_smul_of_pos f hv_pos hy.1, smul_eq_mul]
          simp
    · rcases hy with ⟨hy2, hy1⟩ | hy
      · rcases hu.eq_or_lt with rfl | hu_pos
        · have hcomb : (0 : ℝ) • x + v • y = (0, 0) := by ext <;> simp [hy1, hy2]
          have hy0 : y = (0, 0) := Prod.ext hy1 hy2
          rw [hcomb, hy0]
          simp
        · have hcomb : u • x + v • y = u • x := by ext <;> simp [hy1, hy2]
          have hy0 : y = (0, 0) := Prod.ext hy1 hy2
          rw [hcomb, hy0, TauCeti.realPerspective_zero_right,
            TauCeti.realPerspective_smul_of_pos f hu_pos hx.1, smul_eq_mul]
          simp
      · simpa [smul_eq_mul] using hopen.2 hx hy hu hv huv

/-- Concavity of the perspective binary entropy function `(x, d) ↦ d * H(x / d)` on
`{(x, d) | 0 ≤ d ∧ 0 ≤ x ∧ x ≤ d}`. -/
theorem concaveOn_binEntropyPerspective :
    ConcaveOn ℝ {q : ℝ × ℝ | 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2}
      (TauCeti.realPerspective Real.binEntropy) := by
  have hneg : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ -Real.binEntropy t) :=
    Real.strictConcave_binEntropy.concaveOn.neg
  have hpersp := convexOn_realPerspective_closure hneg
  have hset : {q : ℝ × ℝ | (q.2 = 0 ∧ q.1 = 0) ∨ (0 < q.2 ∧ q.2⁻¹ * q.1 ∈ Icc (0 : ℝ) 1)} =
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2} := by
    ext ⟨x, d⟩
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hd, hx0, hx1⟩)
      · exact ⟨le_rfl, le_rfl, le_rfl⟩
      · refine ⟨hd.le, ?_, (inv_mul_le_one₀ hd).1 hx1⟩
        have h := mul_nonneg hd.le hx0
        rwa [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at h
    · rintro ⟨hd, hx0, hxd⟩
      rcases hd.eq_or_lt with rfl | hd_pos
      · left; exact ⟨rfl, le_antisymm hxd hx0⟩
      · right
        exact ⟨hd_pos, mul_nonneg (inv_nonneg.2 hd_pos.le) hx0, (inv_mul_le_one₀ hd_pos).2 hxd⟩
  rw [hset] at hpersp
  refine ⟨hpersp.1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hconv := hpersp.2 hx hy hu hv huv
  have hflip : ∀ q : ℝ × ℝ, TauCeti.realPerspective (fun t ↦ -Real.binEntropy t) q =
      -TauCeti.realPerspective Real.binEntropy q := by
    rintro ⟨a, b⟩
    by_cases hb : 0 < b
    · rw [TauCeti.realPerspective_of_pos _ hb, TauCeti.realPerspective_of_pos _ hb, smul_eq_mul]
      ring
    · rw [TauCeti.realPerspective_of_nonpos _ (not_lt.1 hb),
        TauCeti.realPerspective_of_nonpos _ (not_lt.1 hb), neg_zero]
  simp only [hflip, smul_eq_mul] at hconv ⊢
  linarith

/-- Concavity of `p3Objective` on its closed convex domain (Section III.B). -/
theorem concaveOn_p3Objective :
    ConcaveOn ℝ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | ∀ s, 0 ≤ p.2 s ∧ 0 ≤ p.1 s ∧ p.1 s ≤ p.2 s}
      (fun p ↦ p3Objective p.1 p.2) := by
  refine ⟨fun p hp q hq u v hu hv huv s ↦ ?_, fun p hp q hq u v hu hv huv ↦ ?_⟩
  · exact concaveOn_binEntropyPerspective.1 (x := (p.1 s, p.2 s)) (hp s)
      (y := (q.1 s, q.2 s)) (hq s) hu hv huv
  · have h0 := concaveOn_binEntropyPerspective.2 (x := (p.1 0, p.2 0)) (hp 0)
      (y := (q.1 0, q.2 0)) (hq 0) hu hv huv
    have h1 := concaveOn_binEntropyPerspective.2 (x := (p.1 1, p.2 1)) (hp 1)
      (y := (q.1 1, q.2 1)) (hq 1) hu hv huv
    have h0' : u * TauCeti.realPerspective Real.binEntropy (p.1 0, p.2 0) +
        v * TauCeti.realPerspective Real.binEntropy (q.1 0, q.2 0) ≤
        TauCeti.realPerspective Real.binEntropy
          (u * p.1 0 + v * q.1 0, u * p.2 0 + v * q.2 0) := h0
    have h1' : u * TauCeti.realPerspective Real.binEntropy (p.1 1, p.2 1) +
        v * TauCeti.realPerspective Real.binEntropy (q.1 1, q.2 1) ≤
        TauCeti.realPerspective Real.binEntropy
          (u * p.1 1 + v * q.1 1, u * p.2 1 + v * q.2 1) := h1
    simp only [p3Objective_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [h0', h1']

/-- Convexity of the perspective total variation cost constraint in $\mathbf{P3}$
(Section III.B). -/
theorem convexOn_p3TV (cmdp : TwoStateStegaCMDP) :
    ConvexOn ℝ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | ∀ s, 0 ≤ p.2 s ∧ 0 ≤ p.1 s ∧ p.1 s ≤ p.2 s}
      (fun p ↦ TauCeti.realPerspective (stegaTV (cmdp.p 0)) (p.1 0, p.2 0) +
        TauCeti.realPerspective (stegaTV (cmdp.p 1)) (p.1 1, p.2 1)) := by
  refine ⟨concaveOn_p3Objective.1, fun p hp q hq u v hu hv huv ↦ ?_⟩
  have hpersp : ∀ s,
      TauCeti.realPerspective (stegaTV (cmdp.p s))
        ((u • p + v • q).1 s, (u • p + v • q).2 s) ≤
      u * TauCeti.realPerspective (stegaTV (cmdp.p s)) (p.1 s, p.2 s) +
      v * TauCeti.realPerspective (stegaTV (cmdp.p s)) (q.1 s, q.2 s) := by
    intro s
    have hpq : ∀ t, 0 ≤ (u • p + v • q).2 t ∧ 0 ≤ (u • p + v • q).1 t ∧
        (u • p + v • q).1 t ≤ (u • p + v • q).2 t :=
      concaveOn_p3Objective.1 hp hq hu hv huv
    rw [realPerspective_stegaTV_eq (hpq s).1 (hpq s).2.1 (hpq s).2.2,
      realPerspective_stegaTV_eq (hp s).1 (hp s).2.1 (hp s).2.2,
      realPerspective_stegaTV_eq (hq s).1 (hq s).2.1 (hq s).2.2]
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add,
      Prod.smul_snd]
    have hsplit : u * p.1 s + v * q.1 s - (u * p.2 s + v * q.2 s) * cmdp.p s =
        u * (p.1 s - p.2 s * cmdp.p s) + v * (q.1 s - q.2 s * cmdp.p s) := by ring
    calc
      2 * |u * p.1 s + v * q.1 s - (u * p.2 s + v * q.2 s) * cmdp.p s|
          = 2 * |u * (p.1 s - p.2 s * cmdp.p s) + v * (q.1 s - q.2 s * cmdp.p s)| := by
            rw [hsplit]
      _ ≤ 2 * (|u * (p.1 s - p.2 s * cmdp.p s)| + |v * (q.1 s - q.2 s * cmdp.p s)|) := by
        gcongr; exact abs_add_le _ _
      _ = 2 * (u * |p.1 s - p.2 s * cmdp.p s| + v * |q.1 s - q.2 s * cmdp.p s|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ = u * (2 * |p.1 s - p.2 s * cmdp.p s|) + v * (2 * |q.1 s - q.2 s * cmdp.p s|) := by ring
  simp only [smul_eq_mul]
  linarith [hpersp 0, hpersp 1]

/-- The feasible set `{p | P3Feasible cmdp b p.1 p.2}` of $\mathbf{P3}$ is convex. -/
theorem convex_p3Feasible (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    Convex ℝ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | P3Feasible cmdp b p.1 p.2} := by
  intro p hp q hq u v hu hv huv
  rcases hp with ⟨hp_flow, hp_sum, hp_tv, hp_d, hp_x⟩
  rcases hq with ⟨hq_flow, hq_sum, hq_tv, hq_d, hq_x⟩
  have hdom : ∀ s, 0 ≤ (u • p + v • q).2 s ∧ 0 ≤ (u • p + v • q).1 s ∧
      (u • p + v • q).1 s ≤ (u • p + v • q).2 s :=
    concaveOn_p3Objective.1 (fun s ↦ ⟨hp_d s, hp_x s⟩) (fun s ↦ ⟨hq_d s, hq_x s⟩) hu hv huv
  refine ⟨?_, ?_, ?_, fun s ↦ (hdom s).1, fun s ↦ (hdom s).2⟩
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
      Prod.smul_fst]
    calc
      (u * p.2 0 + v * q.2 0 - cmdp.γ * (u * p.1 0 + v * q.1 0)) -
          cmdp.γ * (u * p.1 1 + v * q.1 1)
          = u * ((p.2 0 - cmdp.γ * p.1 0) - cmdp.γ * p.1 1) +
            v * ((q.2 0 - cmdp.γ * q.1 0) - cmdp.γ * q.1 1) := by ring
      _ = u * cmdp.discountedInit 0 + v * cmdp.discountedInit 0 := by rw [hp_flow, hq_flow]
      _ = cmdp.discountedInit 0 := by rw [← add_mul, huv, one_mul]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (u * p.2 0 + v * q.2 0) + (u * p.2 1 + v * q.2 1)
          = u * (p.2 0 + p.2 1) + v * (q.2 0 + q.2 1) := by ring
      _ = u * 1 + v * 1 := by rw [hp_sum, hq_sum]
      _ = 1 := by linarith
  · have htv_conv := (convexOn_p3TV cmdp).2 (fun s ↦ ⟨hp_d s, hp_x s⟩)
      (fun s ↦ ⟨hq_d s, hq_x s⟩) hu hv huv
    simp only [smul_eq_mul] at htv_conv
    have h1 := mul_le_mul_of_nonneg_left hp_tv hu
    have h2 := mul_le_mul_of_nonneg_left hq_tv hv
    calc
      TauCeti.realPerspective (stegaTV (cmdp.p 0)) ((u • p + v • q).1 0, (u • p + v • q).2 0) +
          TauCeti.realPerspective (stegaTV (cmdp.p 1))
            ((u • p + v • q).1 1, (u • p + v • q).2 1)
          ≤ u * (TauCeti.realPerspective (stegaTV (cmdp.p 0)) (p.1 0, p.2 0) +
              TauCeti.realPerspective (stegaTV (cmdp.p 1)) (p.1 1, p.2 1)) +
            v * (TauCeti.realPerspective (stegaTV (cmdp.p 0)) (q.1 0, q.2 0) +
              TauCeti.realPerspective (stegaTV (cmdp.p 1)) (q.1 1, q.2 1)) := htv_conv
      _ ≤ u * b + v * b := add_le_add h1 h2
      _ = b := by rw [← add_mul, huv, one_mul]

end ProblemsAndTheorem1

end Papers.arxiv_2502_01827

