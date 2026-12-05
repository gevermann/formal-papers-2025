module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Papers.arxiv_2502_05535.SignalAndRates
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# RSMA Rate-Matching Optimization Formulations and Exact Reformulations

This module formalizes the rate-matching (RM) optimization problems for rate-splitting multiple
access (RSMA) multibeam low Earth orbit (LEO) satellite communications, their slack-variable
relaxations and power-regularized reformulations, exact private-rate tightness at optimality,
exact epigraph/slack equivalence, universal zero-tuple feasibility, $L_1$/$L_2$ norm mismatch
relations, global minimizer existence, and asymptotic ($\eta \to 1^-$) minimum-power
quality-of-service (QoS) reduction.

## Main declarations

* `Papers.arxiv_2502_05535.offeredRate`, `Papers.arxiv_2502_05535.l2MismatchObjective`,
  `Papers.arxiv_2502_05535.l1MismatchObjective`, `Papers.arxiv_2502_05535.regObjective`:
  per-user total offered rate, $L_2$ and $L_1$ rate-mismatch objectives, and power-regularized
  rate-matching objective.
* `Papers.arxiv_2502_05535.IsFeasibleP1`, `Papers.arxiv_2502_05535.IsFeasibleP2`,
  `Papers.arxiv_2502_05535.IsFeasibleP4`, `Papers.arxiv_2502_05535.IsFeasibleQoS`,
  `Papers.arxiv_2502_05535.IsOptimalP1`, `Papers.arxiv_2502_05535.IsOptimalP1L1`,
  `Papers.arxiv_2502_05535.IsOptimalP3`, `Papers.arxiv_2502_05535.IsOptimalP4`:
  feasibility and global optimality predicates for the $L_2$/$L_1$ RM formulations, the
  private-rate slack relaxation, the SINR-slack reformulation, and QoS-constrained precoding.
* `Papers.arxiv_2502_05535.isFeasibleP2_of_isFeasibleP1`,
  `Papers.arxiv_2502_05535.isFeasibleP1_of_isFeasibleP2`,
  `Papers.arxiv_2502_05535.sInf_P2_le_sInf_P1`: feasibility maps and infimal value inequality
  between the original RM problem and its private-rate slack relaxation.
* `Papers.arxiv_2502_05535.privateRate_eq_alpha_of_isOptimalP3`: exact equality of each user's
  achievable private rate and private-rate slack variable at any optimal solution of the
  power-regularized problem.
* `Papers.arxiv_2502_05535.isFeasibleP2_of_isFeasibleP4`,
  `Papers.arxiv_2502_05535.isFeasibleP4_of_isFeasibleP2`,
  `Papers.arxiv_2502_05535.sInf_P4_eq_sInf_P3`,
  `Papers.arxiv_2502_05535.isOptimalP4_iff_isOptimalP3`: feasibility correspondence, infimal
  objective equality, and global minimizer equivalence between the power-regularized RM problem and
  its SINR-slack reformulation.
* `Papers.arxiv_2502_05535.isFeasibleP1_zero`, `Papers.arxiv_2502_05535.isFeasibleP2_zero`,
  `Papers.arxiv_2502_05535.isFeasibleP4_zero`: unconditional feasibility of the zero precoder
  and zero rate allocations for any nonnegative power budget and positive noise variance.
* `Papers.arxiv_2502_05535.norm_sq_le_qos_of_isOptimalP3`,
  `Papers.arxiv_2502_05535.rateMismatch_le_qos_of_isOptimalP3`,
  `Papers.arxiv_2502_05535.exists_isOptimalP3`,
  `Papers.arxiv_2502_05535.tendsto_l2MismatchObjective_of_isOptimalP3`,
  `Papers.arxiv_2502_05535.tendsto_offeredRate_of_isOptimalP3`,
  `Papers.arxiv_2502_05535.isFeasibleQoS_and_norm_sq_le_of_tendsto_isOptimalP3`,
  `Papers.arxiv_2502_05535.exists_subseq_isFeasibleQoS_and_norm_sq_le_of_isOptimalP3`,
  `Papers.arxiv_2502_05535.exists_isOptimalP3_and_isFeasibleQoS_pos_witness`: total
  transmit-power dominance, explicit $L_2$ rate-mismatch bound, global minimizer existence,
  asymptotic ($\eta \to 1^-$) exact rate-matching and minimum-power QoS reduction, and a concrete
  positive-demand joint witness.
* `Papers.arxiv_2502_05535.l1MismatchObjective_sq_le`,
  `Papers.arxiv_2502_05535.l2MismatchObjective_le_l1MismatchObjective_sq`: norm comparison
  inequalities between the $L_1$ and $L_2$ rate-matching objectives.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`):

* Section II-D (`\label{PF1CST1}`–`\label{PF1CST3}`, Eqs. (20a)–(20d)): `offeredRate`,
  `l2MismatchObjective`, `IsFeasibleP1`, `IsOptimalP1`.
* Section III (`\label{PF2CST1}`, Eq. (21)): `IsFeasibleP2`, `isFeasibleP2_of_isFeasibleP1`,
  `isFeasibleP1_of_isFeasibleP2`, `sInf_P2_le_sInf_P1`.
* Section III (Eq. (22), lines 702–703): `regObjective`, `IsOptimalP3`,
  `privateRate_eq_alpha_of_isOptimalP3`.
* Section III (`\label{PF4CST1}`–`\label{PF4CST5}`, Eqs. (23a)–(23f), lines 712–749):
  `IsFeasibleP4`, `IsOptimalP4`, `isFeasibleP2_of_isFeasibleP4`, `isFeasibleP4_of_isFeasibleP2`,
  `sInf_P4_eq_sInf_P3`, `isOptimalP4_iff_isOptimalP3`.
* Section III (`Remark 2`, lines 888–896): `IsFeasibleQoS`, `isFeasibleP1_zero`,
  `isFeasibleP2_zero`, `isFeasibleP4_zero`, `norm_sq_le_qos_of_isOptimalP3`,
  `rateMismatch_le_qos_of_isOptimalP3`, `exists_isOptimalP3`,
  `tendsto_l2MismatchObjective_of_isOptimalP3`, `tendsto_offeredRate_of_isOptimalP3`,
  `isFeasibleQoS_and_norm_sq_le_of_tendsto_isOptimalP3`,
  `exists_subseq_isFeasibleQoS_and_norm_sq_le_of_isOptimalP3`,
  `exists_isOptimalP3_and_isFeasibleQoS_pos_witness`.
* Section IV (`\label{L1norm}`, Eqs. (33)–(34)): `l1MismatchObjective`,
  `l2MismatchObjective`, `IsOptimalP1L1`, `l1MismatchObjective_sq_le`,
  `l2MismatchObjective_le_l1MismatchObjective_sq`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2502_05535

/-! ### Objectives and Feasibility Predicates -/

/-- Total offered rate `R_k = R_{p,k} + C_k` of user `k` under RSMA precoder `P` and common rate
allocation `c`. -/
noncomputable def offeredRate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) (P : RSMAPrecoder ι κ) (c : κ → ℝ)
    (k : κ) : ℝ :=
  privateRate (hHat k) δfb δce k σnSq P + c k

/-- Definitional unfolding lemma for `offeredRate`. -/
theorem offeredRate_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) (P : RSMAPrecoder ι κ) (c : κ → ℝ)
    (k : κ) :
    offeredRate hHat δfb δce σnSq P c k = privateRate (hHat k) δfb δce k σnSq P + c k :=
  rfl

/-- Under the zero precoder, `offeredRate` reduces to the common rate portion `c k`. -/
@[simp, grind =]
theorem offeredRate_zero_precoder {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) (c : κ → ℝ) (k : κ) :
    offeredRate hHat δfb δce σnSq (0 : RSMAPrecoder ι κ) c k = c k := by
  simp [offeredRate_def]

/-- Under zero common rate allocation, `offeredRate` reduces to `privateRate`. -/
@[simp, grind =]
theorem offeredRate_zero_common {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (k : κ) :
    offeredRate hHat δfb δce σnSq P 0 k = privateRate (hHat k) δfb δce k σnSq P := by
  simp [offeredRate_def]

/-- Expresses `offeredRate` in terms of `totalUserRate`. -/
theorem offeredRate_eq_totalUserRate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (c : κ → ℝ) (k : κ) :
    offeredRate hHat δfb δce σnSq P c k =
      totalUserRate (privateRate (hHat k) δfb δce k σnSq P) (c k) :=
  rfl

/-- Squared $L_2$ rate-mismatch objective `∑ j, (rTarget j - r j) ^ 2`. -/
def l2MismatchObjective {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) : ℝ :=
  ∑ j : κ, (rTarget j - r j) ^ 2

/-- Definitional unfolding lemma for `l2MismatchObjective`. -/
theorem l2MismatchObjective_def {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) :
    l2MismatchObjective rTarget r = ∑ j : κ, (rTarget j - r j) ^ 2 :=
  rfl

/-- The squared $L_2$ rate-mismatch objective vanishes when `r = rTarget`. -/
@[simp, grind =]
theorem l2MismatchObjective_self {κ : Type*} [Fintype κ] (r : κ → ℝ) :
    l2MismatchObjective r r = 0 := by
  simp [l2MismatchObjective_def]

/-- Nonnegativity of `l2MismatchObjective`. -/
theorem l2MismatchObjective_nonneg {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) :
    0 ≤ l2MismatchObjective rTarget r := by
  rw [l2MismatchObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry of `l2MismatchObjective` in its two rate-vector arguments. -/
theorem l2MismatchObjective_comm {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) :
    l2MismatchObjective rTarget r = l2MismatchObjective r rTarget := by
  rw [l2MismatchObjective_def, l2MismatchObjective_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- $L_1$ rate-mismatch objective `∑ j, |rTarget j - r j|`. -/
def l1MismatchObjective {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) : ℝ :=
  ∑ j : κ, |rTarget j - r j|

/-- Definitional unfolding lemma for `l1MismatchObjective`. -/
theorem l1MismatchObjective_def {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) :
    l1MismatchObjective rTarget r = ∑ j : κ, |rTarget j - r j| :=
  rfl

/-- The $L_1$ rate-mismatch objective vanishes when `r = rTarget`. -/
@[simp, grind =]
theorem l1MismatchObjective_self {κ : Type*} [Fintype κ] (r : κ → ℝ) :
    l1MismatchObjective r r = 0 := by
  simp [l1MismatchObjective_def]

/-- Nonnegativity of `l1MismatchObjective`. -/
theorem l1MismatchObjective_nonneg {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) :
    0 ≤ l1MismatchObjective rTarget r := by
  rw [l1MismatchObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Symmetry of `l1MismatchObjective` in its two rate-vector arguments. -/
theorem l1MismatchObjective_comm {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) :
    l1MismatchObjective rTarget r = l1MismatchObjective r rTarget := by
  rw [l1MismatchObjective_def, l1MismatchObjective_def]
  refine Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _

/-- Power-regularized rate-matching objective
`η * ∑ j, (rTarget j - (c j + αp j)) ^ 2 + (1 - η) * ‖P‖ ^ 2`. -/
noncomputable def regObjective {ι κ : Type*} [Fintype ι] [Fintype κ] (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) : ℝ :=
  η * ∑ j : κ, (rTarget j - (c j + αp j)) ^ 2 + (1 - η) * ‖P‖ ^ 2

/-- Definitional unfolding lemma for `regObjective`. -/
theorem regObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ] (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    regObjective rTarget η P c αp =
      η * ∑ j : κ, (rTarget j - (c j + αp j)) ^ 2 + (1 - η) * ‖P‖ ^ 2 :=
  rfl

/-- For `η = 1`, `regObjective` reduces to the squared $L_2$ rate-mismatch objective. -/
@[simp, grind =]
theorem regObjective_one {ι κ : Type*} [Fintype ι] [Fintype κ] (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    regObjective rTarget 1 P c αp = ∑ j : κ, (rTarget j - (c j + αp j)) ^ 2 := by
  simp [regObjective_def]

/-- For `η = 0`, `regObjective` reduces to the total transmit power `‖P‖ ^ 2`. -/
@[simp, grind =]
theorem regObjective_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    regObjective rTarget 0 P c αp = ‖P‖ ^ 2 := by
  simp [regObjective_def]

/-- Expresses `regObjective` in terms of `l2MismatchObjective`. -/
theorem regObjective_eq_l2MismatchObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (η : ℝ) (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    regObjective rTarget η P c αp =
      η * l2MismatchObjective rTarget (fun j ↦ c j + αp j) + (1 - η) * ‖P‖ ^ 2 :=
  rfl

/-- Nonnegativity of `regObjective` for regularization weights `0 ≤ η ≤ 1`. -/
theorem regObjective_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (rTarget : κ → ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    0 ≤ regObjective rTarget η P c αp := by
  rw [regObjective_def]
  have hsum : 0 ≤ ∑ j : κ, (rTarget j - (c j + αp j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  positivity

/-- Feasibility predicate for the original RSMA rate-matching problem: common-stream decodability
at all users, nonnegativity of common rate portions, and per-feed transmit power limits. -/
def IsFeasibleP1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c : κ → ℝ) : Prop :=
  (∀ k : κ, ∑ j : κ, c j ≤ commonRate (hHat k) δfb δce σnSq P) ∧
    (∀ k : κ, 0 ≤ c k) ∧
    (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι)

/-- Definitional unfolding lemma for `IsFeasibleP1`. -/
theorem isFeasibleP1_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c : κ → ℝ) :
    IsFeasibleP1 hHat δfb δce σnSq Pt P c =
      ((∀ k : κ, ∑ j : κ, c j ≤ commonRate (hHat k) δfb δce σnSq P) ∧
        (∀ k : κ, 0 ≤ c k) ∧
        (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι)) :=
  rfl

/-- Characterization of `IsFeasibleP1` as a conjunction of its three constraint families. -/
@[simp, grind =]
theorem isFeasibleP1_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c : κ → ℝ) :
    IsFeasibleP1 hHat δfb δce σnSq Pt P c ↔
      (∀ k : κ, ∑ j : κ, c j ≤ commonRate (hHat k) δfb δce σnSq P) ∧
        (∀ k : κ, 0 ≤ c k) ∧
        (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι) :=
  Iff.rfl

/-- Feasibility predicate for the private-rate slack relaxation and power-regularized problem:
nonnegative private-rate lower bounds `0 ≤ αp k ≤ R_{p,k}` alongside `IsFeasibleP1`. -/
def IsFeasibleP2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c αp : κ → ℝ) : Prop :=
  (∀ k : κ, αp k ≤ privateRate (hHat k) δfb δce k σnSq P) ∧
    (∀ k : κ, 0 ≤ αp k) ∧
    IsFeasibleP1 hHat δfb δce σnSq Pt P c

/-- Definitional unfolding lemma for `IsFeasibleP2`. -/
theorem isFeasibleP2_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c αp : κ → ℝ) :
    IsFeasibleP2 hHat δfb δce σnSq Pt P c αp =
      ((∀ k : κ, αp k ≤ privateRate (hHat k) δfb δce k σnSq P) ∧
        (∀ k : κ, 0 ≤ αp k) ∧
        IsFeasibleP1 hHat δfb δce σnSq Pt P c) :=
  rfl

/-- Characterization of `IsFeasibleP2`. -/
@[simp, grind =]
theorem isFeasibleP2_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c αp : κ → ℝ) :
    IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ↔
      (∀ k : κ, αp k ≤ privateRate (hHat k) δfb δce k σnSq P) ∧
        (∀ k : κ, 0 ≤ αp k) ∧
        IsFeasibleP1 hHat δfb δce σnSq Pt P c :=
  Iff.rfl

/-- Feasibility predicate for the SINR-slack reformulation introducing auxiliary SINR variables
`ac` and `bp` for the common and private streams. -/
def IsFeasibleP4 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c αp ac bp : κ → ℝ) : Prop :=
  (∀ k : κ, ∑ j : κ, c j ≤ Real.logb 2 (1 + ac k)) ∧
    (∀ k : κ, ac k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) P.common /
      (commonInterference (hHat k) δfb δce P + σnSq)) ∧
    (∀ k : κ, αp k ≤ Real.logb 2 (1 + bp k)) ∧
    (∀ k : κ, bp k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (P.priv k) /
      (privateInterference (hHat k) δfb δce k P + σnSq)) ∧
    (∀ k : κ, 0 ≤ ac k) ∧
    (∀ k : κ, 0 ≤ bp k) ∧
    (∀ k : κ, 0 ≤ αp k) ∧
    (∀ k : κ, 0 ≤ c k) ∧
    (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι)

/-- Definitional unfolding lemma for `IsFeasibleP4`. -/
theorem isFeasibleP4_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c αp ac bp : κ → ℝ) :
    IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp =
      ((∀ k : κ, ∑ j : κ, c j ≤ Real.logb 2 (1 + ac k)) ∧
        (∀ k : κ, ac k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) P.common /
          (commonInterference (hHat k) δfb δce P + σnSq)) ∧
        (∀ k : κ, αp k ≤ Real.logb 2 (1 + bp k)) ∧
        (∀ k : κ, bp k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (P.priv k) /
          (privateInterference (hHat k) δfb δce k P + σnSq)) ∧
        (∀ k : κ, 0 ≤ ac k) ∧
        (∀ k : κ, 0 ≤ bp k) ∧
        (∀ k : κ, 0 ≤ αp k) ∧
        (∀ k : κ, 0 ≤ c k) ∧
        (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι)) :=
  rfl

/-- Characterization of `IsFeasibleP4`. -/
@[simp, grind =]
theorem isFeasibleP4_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (P : RSMAPrecoder ι κ)
    (c αp ac bp : κ → ℝ) :
    IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp ↔
      (∀ k : κ, ∑ j : κ, c j ≤ Real.logb 2 (1 + ac k)) ∧
        (∀ k : κ, ac k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) P.common /
          (commonInterference (hHat k) δfb δce P + σnSq)) ∧
        (∀ k : κ, αp k ≤ Real.logb 2 (1 + bp k)) ∧
        (∀ k : κ, bp k ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (P.priv k) /
          (privateInterference (hHat k) δfb δce k P + σnSq)) ∧
        (∀ k : κ, 0 ≤ ac k) ∧
        (∀ k : κ, 0 ≤ bp k) ∧
        (∀ k : κ, 0 ≤ αp k) ∧
        (∀ k : κ, 0 ≤ c k) ∧
        (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι) :=
  Iff.rfl

/-- Feasibility predicate for quality-of-service (QoS) constrained precoding requiring each
user's offered rate to meet or exceed its traffic demand `rTarget k` alongside `IsFeasibleP1`. -/
def IsFeasibleQoS {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) : Prop :=
  (∀ k : κ, rTarget k ≤ offeredRate hHat δfb δce σnSq P c k) ∧
    IsFeasibleP1 hHat δfb δce σnSq Pt P c

/-- Definitional unfolding lemma for `IsFeasibleQoS`. -/
theorem isFeasibleQoS_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsFeasibleQoS hHat δfb δce σnSq Pt rTarget P c =
      ((∀ k : κ, rTarget k ≤ offeredRate hHat δfb δce σnSq P c k) ∧
        IsFeasibleP1 hHat δfb δce σnSq Pt P c) :=
  rfl

/-- Characterization of `IsFeasibleQoS`. -/
@[simp, grind =]
theorem isFeasibleQoS_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsFeasibleQoS hHat δfb δce σnSq Pt rTarget P c ↔
      (∀ k : κ, rTarget k ≤ offeredRate hHat δfb δce σnSq P c k) ∧
        IsFeasibleP1 hHat δfb δce σnSq Pt P c :=
  Iff.rfl

/-- Global optimality predicate for the original RSMA rate-matching problem `P₁`. -/
def IsOptimalP1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) : Prop :=
  IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
    ∀ P' c', IsFeasibleP1 hHat δfb δce σnSq Pt P' c' →
      l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c) ≤
        l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P' c')

/-- Definitional unfolding lemma for `IsOptimalP1`. -/
theorem isOptimalP1_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsOptimalP1 hHat δfb δce σnSq Pt rTarget P c =
      (IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
        ∀ P' c', IsFeasibleP1 hHat δfb δce σnSq Pt P' c' →
          l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c) ≤
            l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P' c')) :=
  rfl

/-- Characterization of `IsOptimalP1`. -/
@[simp, grind =]
theorem isOptimalP1_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsOptimalP1 hHat δfb δce σnSq Pt rTarget P c ↔
      IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
        ∀ P' c', IsFeasibleP1 hHat δfb δce σnSq Pt P' c' →
          l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c) ≤
            l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P' c') :=
  Iff.rfl

/-- Global optimality predicate for the $L_1$-norm RSMA rate-matching formulation. -/
def IsOptimalP1L1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) : Prop :=
  IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
    ∀ P' c', IsFeasibleP1 hHat δfb δce σnSq Pt P' c' →
      l1MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c) ≤
        l1MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P' c')

/-- Definitional unfolding lemma for `IsOptimalP1L1`. -/
theorem isOptimalP1L1_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsOptimalP1L1 hHat δfb δce σnSq Pt rTarget P c =
      (IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
        ∀ P' c', IsFeasibleP1 hHat δfb δce σnSq Pt P' c' →
          l1MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c) ≤
            l1MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P' c')) :=
  rfl

/-- Characterization of `IsOptimalP1L1`. -/
@[simp, grind =]
theorem isOptimalP1L1_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsOptimalP1L1 hHat δfb δce σnSq Pt rTarget P c ↔
      IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
        ∀ P' c', IsFeasibleP1 hHat δfb δce σnSq Pt P' c' →
          l1MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c) ≤
            l1MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P' c') :=
  Iff.rfl

/-- Global optimality predicate for the private-rate slack relaxation `P₂`. -/
def IsOptimalP2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) : Prop :=
  IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
    ∀ P' c' αp', IsFeasibleP2 hHat δfb δce σnSq Pt P' c' αp' →
      l2MismatchObjective rTarget (fun j ↦ c j + αp j) ≤
        l2MismatchObjective rTarget (fun j ↦ c' j + αp' j)

/-- Definitional unfolding lemma for `IsOptimalP2`. -/
theorem isOptimalP2_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    IsOptimalP2 hHat δfb δce σnSq Pt rTarget P c αp =
      (IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
        ∀ P' c' αp', IsFeasibleP2 hHat δfb δce σnSq Pt P' c' αp' →
          l2MismatchObjective rTarget (fun j ↦ c j + αp j) ≤
            l2MismatchObjective rTarget (fun j ↦ c' j + αp' j)) :=
  rfl

/-- Characterization of `IsOptimalP2`. -/
@[simp, grind =]
theorem isOptimalP2_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    IsOptimalP2 hHat δfb δce σnSq Pt rTarget P c αp ↔
      IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
        ∀ P' c' αp', IsFeasibleP2 hHat δfb δce σnSq Pt P' c' αp' →
          l2MismatchObjective rTarget (fun j ↦ c j + αp j) ≤
            l2MismatchObjective rTarget (fun j ↦ c' j + αp' j) :=
  Iff.rfl

/-- Global optimality predicate for the power-regularized RSMA rate-matching problem `P₃`. -/
def IsOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) : Prop :=
  IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
    ∀ P' c' αp', IsFeasibleP2 hHat δfb δce σnSq Pt P' c' αp' →
      regObjective rTarget η P c αp ≤ regObjective rTarget η P' c' αp'

/-- Definitional unfolding lemma for `IsOptimalP3`. -/
theorem isOptimalP3_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    IsOptimalP3 hHat δfb δce σnSq Pt rTarget η P c αp =
      (IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
        ∀ P' c' αp', IsFeasibleP2 hHat δfb δce σnSq Pt P' c' αp' →
          regObjective rTarget η P c αp ≤ regObjective rTarget η P' c' αp') :=
  rfl

/-- Characterization of `IsOptimalP3`. -/
@[simp, grind =]
theorem isOptimalP3_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp : κ → ℝ) :
    IsOptimalP3 hHat δfb δce σnSq Pt rTarget η P c αp ↔
      IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
        ∀ P' c' αp', IsFeasibleP2 hHat δfb δce σnSq Pt P' c' αp' →
          regObjective rTarget η P c αp ≤ regObjective rTarget η P' c' αp' :=
  Iff.rfl

/-- Global optimality predicate for the SINR-slack reformulation `P₄`. -/
def IsOptimalP4 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp ac bp : κ → ℝ) : Prop :=
  IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp ∧
    ∀ P' c' αp' ac' bp', IsFeasibleP4 hHat δfb δce σnSq Pt P' c' αp' ac' bp' →
      regObjective rTarget η P c αp ≤ regObjective rTarget η P' c' αp'

/-- Definitional unfolding lemma for `IsOptimalP4`. -/
theorem isOptimalP4_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp ac bp : κ → ℝ) :
    IsOptimalP4 hHat δfb δce σnSq Pt rTarget η P c αp ac bp =
      (IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp ∧
        ∀ P' c' αp' ac' bp', IsFeasibleP4 hHat δfb δce σnSq Pt P' c' αp' ac' bp' →
          regObjective rTarget η P c αp ≤ regObjective rTarget η P' c' αp') :=
  rfl

/-- Characterization of `IsOptimalP4`. -/
@[simp, grind =]
theorem isOptimalP4_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ)
    (P : RSMAPrecoder ι κ) (c αp ac bp : κ → ℝ) :
    IsOptimalP4 hHat δfb δce σnSq Pt rTarget η P c αp ac bp ↔
      IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp ∧
        ∀ P' c' αp' ac' bp', IsFeasibleP4 hHat δfb δce σnSq Pt P' c' αp' ac' bp' →
          regObjective rTarget η P c αp ≤ regObjective rTarget η P' c' αp' :=
  Iff.rfl

/-! ### Private-Rate Slack Relaxation and Infimal Value Inequality -/

/-- Any feasible point `(P, c)` of the original RM problem lifts to a feasible point of the
private-rate slack relaxation by setting `αp k := privateRate (hHat k) δfb δce k σnSq P`. -/
theorem isFeasibleP2_of_isFeasibleP1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {P : RSMAPrecoder ι κ} {c : κ → ℝ}
    (hP : IsFeasibleP1 hHat δfb δce σnSq Pt P c) :
    IsFeasibleP2 hHat δfb δce σnSq Pt P c (fun k ↦ privateRate (hHat k) δfb δce k σnSq P) :=
  ⟨fun _ ↦ le_rfl, fun k ↦ privateRate_nonneg (hHat k) δfb δce k hσ P, hP⟩

/-- Lifting `(P, c)` via `αp k := privateRate (hHat k) δfb δce k σnSq P` preserves the exact
squared $L_2$ mismatch objective value. -/
theorem l2MismatchObjective_add_privateRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ)
    (rTarget : κ → ℝ) (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    l2MismatchObjective rTarget (fun k ↦ c k + privateRate (hHat k) δfb δce k σnSq P) =
      l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c) := by
  simp only [l2MismatchObjective_def, offeredRate_def, add_comm]

/-- Projecting any feasible point `(P, c, αp)` of the slack relaxation yields a feasible point
`(P, c)` of the original RM problem. -/
theorem isFeasibleP1_of_isFeasibleP2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {P : RSMAPrecoder ι κ} {c αp : κ → ℝ}
    (hP : IsFeasibleP2 hHat δfb δce σnSq Pt P c αp) :
    IsFeasibleP1 hHat δfb δce σnSq Pt P c :=
  hP.2.2

/-- The infimal $L_2$ mismatch value of the private-rate slack relaxation is at most that of
the original rate-matching problem. -/
theorem sInf_P2_le_sInf_P1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq : ℝ}
    (hσ : 0 < σnSq) (Pt : ℝ) (rTarget : κ → ℝ) :
    sInf {val : ℝ | ∃ (P : RSMAPrecoder ι κ) (c αp : κ → ℝ),
        IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
          val = l2MismatchObjective rTarget (fun j ↦ c j + αp j)} ≤
      sInf {val : ℝ | ∃ (P : RSMAPrecoder ι κ) (c : κ → ℝ),
        IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
          val = l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c)} := by
  let S₁ : Set ℝ := {val : ℝ | ∃ (P : RSMAPrecoder ι κ) (c : κ → ℝ),
    IsFeasibleP1 hHat δfb δce σnSq Pt P c ∧
      val = l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq P c)}
  let S₂ : Set ℝ := {val : ℝ | ∃ (P : RSMAPrecoder ι κ) (c αp : κ → ℝ),
    IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
      val = l2MismatchObjective rTarget (fun j ↦ c j + αp j)}
  change sInf S₂ ≤ sInf S₁
  have hsub : S₁ ⊆ S₂ := by
    rintro val ⟨P, c, hP1, rfl⟩
    exact ⟨P, c, fun k ↦ privateRate (hHat k) δfb δce k σnSq P,
      isFeasibleP2_of_isFeasibleP1 hσ hP1,
      (l2MismatchObjective_add_privateRate hHat δfb δce σnSq rTarget P c).symm⟩
  have hbdd : BddBelow S₂ := by
    refine ⟨0, ?_⟩
    rintro val ⟨P, c, αp, _, rfl⟩
    exact l2MismatchObjective_nonneg rTarget _
  by_cases hne : S₁.Nonempty
  · exact csInf_le_csInf hbdd hne hsub
  · have hS1_empty : S₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hS2_empty : S₂ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro val ⟨P, c, αp, hP2, _⟩
      exact hne ⟨_, P, c, isFeasibleP1_of_isFeasibleP2 hP2, rfl⟩
    rw [hS1_empty, hS2_empty]

/-! ### Exact Private-Rate Tightness in the Power-Regularized Problem -/

/-- At any optimal solution `(P, c, αp)` of the power-regularized problem with `η < 1` and
`0 < σnSq`, every user's private-rate constraint is active: `privateRate = αp k`. -/
theorem privateRate_eq_alpha_of_isOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ}
    (hη1 : η < 1) {P : RSMAPrecoder ι κ} {c αp : κ → ℝ}
    (hopt : IsOptimalP3 hHat δfb δce σnSq Pt rTarget η P c αp) (k : κ) :
    privateRate (hHat k) δfb δce k σnSq P = αp k := by
  obtain ⟨⟨hα_le, hα_nn, hP1⟩, hmin⟩ := hopt
  refine le_antisymm ?_ (hα_le k)
  by_contra! hlt
  have hpriv_ne : P.priv k ≠ 0 := by
    intro hzero
    have hr0 : privateRate (hHat k) δfb δce k σnSq P = 0 := by
      rw [privateRate_def, hzero, quadForm_vec_zero, zero_div, add_zero, Real.logb_one]
    linarith [hα_nn k]
  let f : ℝ → ℝ := fun t ↦ privateRate (hHat k) δfb δce k σnSq (scalePriv P k t)
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    (continuous_privateRate_scalePriv (hHat k) δfb δce k hσ P).continuousOn
  have hf0 : f 0 = 0 := privateRate_scalePriv_zero (hHat k) δfb δce k σnSq P
  have hf1 : f 1 = privateRate (hHat k) δfb δce k σnSq P := by
    simp only [f, scalePriv_one]
  have h0le : f 0 ≤ αp k := by
    rw [hf0]
    exact hα_nn k
  have hle1 : αp k ≤ f 1 := by
    rw [hf1]
    exact hlt.le
  have hmem : αp k ∈ Set.Icc (f 0) (f 1) := ⟨h0le, hle1⟩
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have ht_lt : t < 1 := by
    refine lt_of_le_of_ne ht_mem.2 fun ht_eq ↦ ?_
    have heq : αp k = privateRate (hHat k) δfb δce k σnSq P := by
      calc
        αp k = f t := hft.symm
        _ = f 1 := by rw [ht_eq]
        _ = privateRate (hHat k) δfb δce k σnSq P := hf1
    linarith
  have ht_abs_lt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht_mem.1], ht_lt⟩
  have ht_abs_le : |t| ≤ 1 := ht_abs_lt.le
  let P' : RSMAPrecoder ι κ := scalePriv P k t
  have hP'_feas : IsFeasibleP2 hHat δfb δce σnSq Pt P' c αp := by
    refine ⟨fun j ↦ ?_, hα_nn, fun j ↦ ?_, hP1.2.1, fun m ↦ ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        exact hft.ge
      · exact (hα_le j).trans
          (privateRate_scalePriv_ge_of_ne (hHat j) δfb δce hjk hσ P ht_abs_le)
    · exact (hP1.1 j).trans (commonRate_scalePriv_ge (hHat j) δfb δce hσ P k ht_abs_le)
    · exact (perFeedPower_scalePriv_le P k ht_abs_le m).trans (hP1.2.2 m)
  have hobj_le := hmin P' c αp hP'_feas
  rw [regObjective_def, regObjective_def] at hobj_le
  have hnorm_lt : ‖P'‖ ^ 2 < ‖P‖ ^ 2 := norm_sq_scalePriv_lt ht_abs_lt hpriv_ne
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  nlinarith

/-! ### Exact Equivalence Between the Power-Regularized and SINR-Slack Formulations -/

/-- Projecting any feasible point `(P, c, αp, ac, bp)` of the SINR-slack reformulation yields a
feasible point `(P, c, αp)` of the power-regularized problem. -/
theorem isFeasibleP2_of_isFeasibleP4 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {P : RSMAPrecoder ι κ} {c αp ac bp : κ → ℝ}
    (hP : IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp) :
    IsFeasibleP2 hHat δfb δce σnSq Pt P c αp := by
  obtain ⟨hc_log, hac_le, hα_log, hbp_le, hac_nn, hbp_nn, hα_nn, hc_nn, hpow⟩ := hP
  refine ⟨fun k ↦ ?_, hα_nn, fun k ↦ ?_, hc_nn, hpow⟩
  · rw [privateRate_def]
    refine (hα_log k).trans
      (Real.logb_le_logb_of_le (by norm_num) (by linarith [hbp_nn k]) ?_)
    linarith [hbp_le k]
  · rw [commonRate_def]
    refine (hc_log k).trans
      (Real.logb_le_logb_of_le (by norm_num) (by linarith [hac_nn k]) ?_)
    linarith [hac_le k]

/-- Any feasible point `(P, c, αp)` of the power-regularized problem lifts to a feasible point
`(P, c, αp, ac, bp)` of the SINR-slack reformulation. -/
theorem isFeasibleP4_of_isFeasibleP2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {P : RSMAPrecoder ι κ} {c αp : κ → ℝ}
    (hP : IsFeasibleP2 hHat δfb δce σnSq Pt P c αp) :
    ∃ ac bp : κ → ℝ, IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp := by
  obtain ⟨hα_le, hα_nn, hc_le, hc_nn, hpow⟩ := hP
  refine ⟨
    fun k ↦ quadForm (effectiveFeedbackMatrix (hHat k) δfb) P.common /
      (commonInterference (hHat k) δfb δce P + σnSq),
    fun k ↦ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (P.priv k) /
      (privateInterference (hHat k) δfb δce k P + σnSq),
    ?_⟩
  refine ⟨fun k ↦ ?_, fun _ ↦ le_rfl, fun k ↦ ?_, fun _ ↦ le_rfl,
    fun k ↦ ?_, fun k ↦ ?_, hα_nn, hc_nn, hpow⟩
  · simpa only [commonRate_def] using hc_le k
  · simpa only [privateRate_def] using hα_le k
  · exact div_nonneg (quadForm_effectiveFeedbackMatrix_nonneg (hHat k) δfb P.common)
      (add_pos_of_nonneg_of_pos (commonInterference_nonneg (hHat k) δfb δce P) hσ).le
  · exact div_nonneg (quadForm_effectiveFeedbackMatrix_nonneg (hHat k) δfb (P.priv k))
      (add_pos_of_nonneg_of_pos (privateInterference_nonneg (hHat k) δfb δce k P) hσ).le

/-- Exact equality of infimal objective values between the SINR-slack reformulation and the
power-regularized rate-matching problem. -/
theorem sInf_P4_eq_sInf_P3 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq : ℝ}
    (hσ : 0 < σnSq) (Pt : ℝ) (rTarget : κ → ℝ) (η : ℝ) :
    sInf {val : ℝ | ∃ (P : RSMAPrecoder ι κ) (c αp ac bp : κ → ℝ),
        IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp ∧
          val = regObjective rTarget η P c αp} =
      sInf {val : ℝ | ∃ (P : RSMAPrecoder ι κ) (c αp : κ → ℝ),
        IsFeasibleP2 hHat δfb δce σnSq Pt P c αp ∧
          val = regObjective rTarget η P c αp} := by
  congr 1
  ext val
  constructor
  · rintro ⟨P, c, αp, ac, bp, hP4, rfl⟩
    exact ⟨P, c, αp, isFeasibleP2_of_isFeasibleP4 hP4, rfl⟩
  · rintro ⟨P, c, αp, hP2, rfl⟩
    obtain ⟨ac, bp, hP4⟩ := isFeasibleP4_of_isFeasibleP2 hσ hP2
    exact ⟨P, c, αp, ac, bp, hP4, rfl⟩

/-- Global optimality equivalence between the SINR-slack reformulation `P₄` and the
power-regularized problem `P₃`. -/
theorem isOptimalP4_iff_isOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ} {P : RSMAPrecoder ι κ}
    {c αp ac bp : κ → ℝ} :
    IsOptimalP4 hHat δfb δce σnSq Pt rTarget η P c αp ac bp ↔
      IsFeasibleP4 hHat δfb δce σnSq Pt P c αp ac bp ∧
        IsOptimalP3 hHat δfb δce σnSq Pt rTarget η P c αp := by
  refine ⟨fun ⟨hP4, hmin4⟩ ↦ ⟨hP4, isFeasibleP2_of_isFeasibleP4 hP4, fun P' c' αp' hP2' ↦ ?_⟩,
    fun ⟨hP4, ⟨_, hmin3⟩⟩ ↦ ⟨hP4, fun P' c' αp' ac' bp' hP4' ↦
      hmin3 P' c' αp' (isFeasibleP2_of_isFeasibleP4 hP4')⟩⟩
  obtain ⟨ac', bp', hP4'⟩ := isFeasibleP4_of_isFeasibleP2 hσ hP2'
  exact hmin4 P' c' αp' ac' bp' hP4'

/-! ### Unconditional Feasibility and QoS Power/Mismatch Bounds -/

/-- For positive noise variance `0 < σnSq` and nonnegative power budget `0 ≤ Pt`, the zero
precoder and zero common rate allocation are feasible for the original RM problem. -/
theorem isFeasibleP1_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) :
    IsFeasibleP1 hHat δfb δce σnSq Pt 0 0 := by
  refine ⟨fun k ↦ ?_, fun _ ↦ le_rfl, fun m ↦ ?_⟩
  · simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact commonRate_nonneg (hHat k) δfb δce hσ 0
  · rw [perFeedPower_zero]
    exact div_nonneg hPt (Nat.cast_nonneg _)

/-- For positive noise variance `0 < σnSq` and nonnegative power budget `0 ≤ Pt`, the zero tuple
is feasible for the private-rate slack relaxation and power-regularized problem. -/
theorem isFeasibleP2_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) :
    IsFeasibleP2 hHat δfb δce σnSq Pt 0 0 0 :=
  ⟨fun k ↦ by rw [Pi.zero_apply]; exact privateRate_nonneg (hHat k) δfb δce k hσ 0,
    fun _ ↦ le_rfl, isFeasibleP1_zero hHat δfb δce hσ hPt⟩

/-- For nonnegative power budget `0 ≤ Pt`, the zero tuple is feasible for the SINR-slack
reformulation `P₄`. -/
theorem isFeasibleP4_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq : ℝ) {Pt : ℝ}
    (hPt : 0 ≤ Pt) :
    IsFeasibleP4 hHat δfb δce σnSq Pt 0 0 0 0 0 := by
  refine ⟨fun _ ↦ by simp, fun _ ↦ ?_, fun _ ↦ by simp, fun _ ↦ ?_,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun m ↦ ?_⟩
  · simp [quadForm_vec_zero]
  · simp [quadForm_vec_zero]
  · rw [perFeedPower_zero]
    exact div_nonneg hPt (Nat.cast_nonneg _)

private lemma regObjective_le_qos_power {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ}
    (hr : ∀ k : κ, 0 ≤ rTarget k) (η : ℝ)
    {Pq : RSMAPrecoder ι κ} {cq : κ → ℝ}
    (hqos : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq)
    {Pstar : RSMAPrecoder ι κ} {cstar αstar : κ → ℝ}
    (hopt : IsOptimalP3 hHat δfb δce σnSq Pt rTarget η Pstar cstar αstar) :
    η * ∑ j : κ, (rTarget j - (cstar j + αstar j)) ^ 2 + (1 - η) * ‖Pstar‖ ^ 2 ≤
      (1 - η) * ‖Pq‖ ^ 2 := by
  obtain ⟨hreq, hc_le, hc_nn, hpow⟩ := hqos
  let cq' : κ → ℝ := fun k ↦ min (cq k) (rTarget k)
  let αq' : κ → ℝ := fun k ↦ rTarget k - cq' k
  have hP2 : IsFeasibleP2 hHat δfb δce σnSq Pt Pq cq' αq' := by
    refine ⟨fun k ↦ ?_, fun k ↦ sub_nonneg.mpr (min_le_right _ _),
      fun k ↦ ?_, fun k ↦ le_min (hc_nn k) (hr k), hpow⟩
    · dsimp only [αq', cq']
      rcases le_total (cq k) (rTarget k) with hle | hle
      · rw [min_eq_left hle]
        have hoffered := hreq k
        rw [offeredRate_def] at hoffered
        linarith
      · rw [min_eq_right hle, sub_self]
        exact privateRate_nonneg (hHat k) δfb δce k hσ Pq
    · calc
        ∑ j : κ, cq' j ≤ ∑ j : κ, cq j :=
          Finset.sum_le_sum fun j _ ↦ min_le_left _ _
        _ ≤ commonRate (hHat k) δfb δce σnSq Pq := hc_le k
  have hle := hopt.2 Pq cq' αq' hP2
  rw [regObjective_def, regObjective_def] at hle
  have hzero : ∑ j : κ, (rTarget j - (cq' j + αq' j)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [αq']
  rw [hzero, mul_zero, zero_add] at hle
  exact hle

/-- Whenever QoS constraints are feasible with precoder `Pq` for nonnegative target rates, any
optimal precoder `Pstar` of the power-regularized problem (`0 < η < 1`) satisfies
`‖Pstar‖ ^ 2 ≤ ‖Pq‖ ^ 2`. -/
theorem norm_sq_le_qos_of_isOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ}
    (hr : ∀ k : κ, 0 ≤ rTarget k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {Pq : RSMAPrecoder ι κ} {cq : κ → ℝ}
    (hqos : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq)
    {Pstar : RSMAPrecoder ι κ} {cstar αstar : κ → ℝ}
    (hopt : IsOptimalP3 hHat δfb δce σnSq Pt rTarget η Pstar cstar αstar) :
    ‖Pstar‖ ^ 2 ≤ ‖Pq‖ ^ 2 := by
  have hle := regObjective_le_qos_power hσ hr η hqos hopt
  have hsum_nn : 0 ≤ ∑ j : κ, (rTarget j - (cstar j + αstar j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm_nn : 0 ≤ η * ∑ j : κ, (rTarget j - (cstar j + αstar j)) ^ 2 :=
    mul_nonneg hη0.le hsum_nn
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  nlinarith

/-- Whenever QoS constraints are feasible with precoder `Pq` for nonnegative target rates, any
optimal solution `(Pstar, cstar, αstar)` of the power-regularized problem (`0 < η < 1`) satisfies
`l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq Pstar cstar) ≤`
`((1 - η) / η) * (‖Pq‖ ^ 2 - ‖Pstar‖ ^ 2)`. -/
theorem rateMismatch_le_qos_of_isOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ}
    (hr : ∀ k : κ, 0 ≤ rTarget k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {Pq : RSMAPrecoder ι κ} {cq : κ → ℝ}
    (hqos : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq)
    {Pstar : RSMAPrecoder ι κ} {cstar αstar : κ → ℝ}
    (hopt : IsOptimalP3 hHat δfb δce σnSq Pt rTarget η Pstar cstar αstar) :
    l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq Pstar cstar) ≤
      ((1 - η) / η) * (‖Pq‖ ^ 2 - ‖Pstar‖ ^ 2) := by
  have hle := regObjective_le_qos_power hσ hr η hqos hopt
  have heq :
      l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq Pstar cstar) =
        ∑ j : κ, (rTarget j - (cstar j + αstar j)) ^ 2 := by
    rw [l2MismatchObjective_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [offeredRate_def, privateRate_eq_alpha_of_isOptimalP3 hσ hη1 hopt j, add_comm]
  rw [heq, div_mul_eq_mul_div, le_div_iff₀' hη0]
  linarith

private lemma continuous_rsmaPrecoder_mk {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun pq : EuclideanSpace ℂ ι × (κ → EuclideanSpace ℂ ι) ↦
      (⟨pq.1, pq.2⟩ : RSMAPrecoder ι κ)) := by
  rw [Metric.continuous_iff]
  intro ⟨p₀, q₀⟩ ε hε
  let N : ℝ := 1 + Fintype.card κ
  have hN : 0 < N := by positivity
  let δ : ℝ := ε / Real.sqrt N
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hN)
  refine ⟨δ, hδ, fun ⟨p, q⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  rw [dist_eq_norm]
  have hp_lt : ‖p - p₀‖ < δ := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (le_max_left _ _) hdist
  have hq_lt : ∀ k : κ, ‖q k - q₀ k‖ < δ := fun k ↦ by
    have hk : ‖q k - q₀ k‖ ≤ dist q q₀ :=
      (norm_le_pi_norm (q - q₀) k).trans_eq (dist_eq_norm q q₀).symm
    exact lt_of_le_of_lt (hk.trans (le_max_right (dist p p₀) (dist q q₀))) hdist
  have hsq : ‖(⟨p, q⟩ : RSMAPrecoder ι κ) - ⟨p₀, q₀⟩‖ ^ 2 < ε ^ 2 := by
    rw [RSMAPrecoder.norm_sq_eq]
    simp only [RSMAPrecoder.sub_common, RSMAPrecoder.sub_priv]
    have hp_sq : ‖p - p₀‖ ^ 2 < δ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (p - p₀)]) hp_lt
    have hq_sq : ∑ k : κ, ‖q k - q₀ k‖ ^ 2 ≤ Fintype.card κ * δ ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦
        (sq_lt_sq' (by linarith [norm_nonneg (q k - q₀ k)]) (hq_lt k)).le).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hmul : N * δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt hN.le]
      field_simp [hN.ne']
    have hN_eq : N = 1 + Fintype.card κ := rfl
    nlinarith
  nlinarith [norm_nonneg ((⟨p, q⟩ : RSMAPrecoder ι κ) - ⟨p₀, q₀⟩)]

private lemma continuous_finset_sum' {E R α : Type*} [TopologicalSpace E]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    (s : Finset α) (f : α → E → R) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {α β R : Type*} {l : Filter β}
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    (s : Finset α) (f : α → β → R) (a : α → R)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    Continuous (fun p : EuclideanSpace ℂ ι ↦ quadForm M p) := by
  simp_rw [quadForm_def, dotProduct, Pi.star_apply, Matrix.mulVec]
  refine Complex.continuous_re.comp (continuous_finset_sum' Finset.univ _ fun m _ ↦ ?_)
  refine (continuous_star.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) m)).mul ?_
  exact continuous_finset_sum' Finset.univ _ fun n _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) n)

private lemma continuous_perFeedPower {ι κ : Type*} [Fintype ι] [Fintype κ] (m : ι) :
    Continuous (fun P : RSMAPrecoder ι κ ↦ perFeedPower P m) := by
  simp_rw [perFeedPower_def]
  refine (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) m).comp continuous_common).norm.pow 2).add ?_
  exact continuous_finset_sum' Finset.univ _ fun k _ ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) m).comp (continuous_priv_apply k)).norm.pow 2

private lemma continuous_commonInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) :
    Continuous (fun P : RSMAPrecoder ι κ ↦ commonInterference hHat δfb δce P) := by
  simp_rw [commonInterference_def]
  refine (((continuous_quadForm _).comp continuous_common).add ?_).add ?_
  · exact continuous_finset_sum' Finset.univ _ fun j _ ↦
      (continuous_quadForm _).comp (continuous_priv_apply j)
  · exact continuous_finset_sum' Finset.univ _ fun j _ ↦
      (continuous_quadForm _).comp (continuous_priv_apply j)

private lemma continuous_privateInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) :
    Continuous (fun P : RSMAPrecoder ι κ ↦ privateInterference hHat δfb δce k P) := by
  simp_rw [privateInterference_def]
  refine (((continuous_quadForm _).comp continuous_common).add ?_).add ?_
  · exact continuous_finset_sum' Finset.univ _ fun j _ ↦
      (continuous_quadForm _).comp (continuous_priv_apply j)
  · exact continuous_finset_sum' (Finset.univ.erase k) _ fun j _ ↦
      (continuous_quadForm _).comp (continuous_priv_apply j)

private lemma continuous_commonRate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq : ℝ} (hσ : 0 < σnSq) :
    Continuous (fun P : RSMAPrecoder ι κ ↦ commonRate hHat δfb δce σnSq P) := by
  simp_rw [commonRate_def]
  have hden_pos : ∀ P : RSMAPrecoder ι κ, 0 < commonInterference hHat δfb δce P + σnSq := fun P ↦
    add_pos_of_nonneg_of_pos (commonInterference_nonneg hHat δfb δce P) hσ
  have harg :
      Continuous (fun P : RSMAPrecoder ι κ ↦
        1 + quadForm (effectiveFeedbackMatrix hHat δfb) P.common /
          (commonInterference hHat δfb δce P + σnSq)) :=
    continuous_const.add (((continuous_quadForm _).comp continuous_common).div
      ((continuous_commonInterference hHat δfb δce).add continuous_const)
      fun P ↦ (hden_pos P).ne')
  refine Continuous.logb harg fun P ↦ ne_of_gt ?_
  have hdiv :
      0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) P.common /
        (commonInterference hHat δfb δce P + σnSq) :=
    div_nonneg (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb P.common) (hden_pos P).le
  linarith

private lemma continuous_privateRate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) {σnSq : ℝ}
    (hσ : 0 < σnSq) :
    Continuous (fun P : RSMAPrecoder ι κ ↦ privateRate hHat δfb δce k σnSq P) := by
  simp_rw [privateRate_def]
  have hden_pos : ∀ P : RSMAPrecoder ι κ, 0 < privateInterference hHat δfb δce k P + σnSq :=
    fun P ↦ add_pos_of_nonneg_of_pos (privateInterference_nonneg hHat δfb δce k P) hσ
  have harg :
      Continuous (fun P : RSMAPrecoder ι κ ↦
        1 + quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) /
          (privateInterference hHat δfb δce k P + σnSq)) :=
    continuous_const.add (((continuous_quadForm _).comp (continuous_priv_apply k)).div
      ((continuous_privateInterference hHat δfb δce k).add continuous_const)
      fun P ↦ (hden_pos P).ne')
  refine Continuous.logb harg fun P ↦ ne_of_gt ?_
  have hdiv :
      0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) /
        (privateInterference hHat δfb δce k P + σnSq) :=
    div_nonneg (quadForm_effectiveFeedbackMatrix_nonneg hHat δfb (P.priv k)) (hden_pos P).le
  linarith

private lemma quadForm_effectiveFeedbackMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (p : EuclideanSpace ℂ ι) :
    quadForm (effectiveFeedbackMatrix hHat δfb) p ≤
      (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
  rw [quadForm_effectiveFeedbackMatrix_eq]
  have hexp_nonneg : 0 ≤ Real.exp (-δfb ^ 2) := Real.exp_nonneg _
  have h1_nonneg : 0 ≤ 1 - Real.exp (-δfb ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δfb)))
  have hcs : ‖⟪hHat, p⟫_ℂ‖ ^ 2 ≤ (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm hHat p) 2
  have hentry :
      ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 ≤
        (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
    calc
      ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2
        ≤ ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun j : ι ↦ ‖p.ofLp j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
      _ = (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
          rw [← Finset.sum_mul]
  calc
    Real.exp (-δfb ^ 2) * ‖⟪hHat, p⟫_ℂ‖ ^ 2 +
        (1 - Real.exp (-δfb ^ 2)) * ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2
      ≤ Real.exp (-δfb ^ 2) * ((∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2) +
          (1 - Real.exp (-δfb ^ 2)) * ((∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hcs hexp_nonneg)
          (mul_le_mul_of_nonneg_left hentry h1_nonneg)
    _ = (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by ring

private lemma norm_sq_le_max_zero_of_perFeedPower_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : RSMAPrecoder ι κ} {Pt : ℝ}
    (hpow : ∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι) :
    ‖P‖ ^ 2 ≤ max Pt 0 := by
  by_cases hne : Nonempty ι
  · exact (norm_sq_le_of_perFeedPower_le hpow).trans (le_max_left Pt 0)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [← sum_perFeedPower_eq_norm_sq, Finset.univ_eq_empty, Finset.sum_empty]
    exact le_max_right Pt 0

private abbrev P2Tuple (ι κ : Type*) :=
  EuclideanSpace ℂ ι × (κ → EuclideanSpace ℂ ι) × (κ → ℝ) × (κ → ℝ)

private lemma logb_quadForm_div_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {hHat p : EuclideanSpace ℂ ι} {δfb σnSq S Pt' d : ℝ}
    (hσ : 0 < σnSq) (hS : 0 ≤ S) (hSk : ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 ≤ S)
    (hp : ‖p‖ ^ 2 ≤ Pt') (hd : 0 ≤ d) :
    Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) p / (d + σnSq)) ≤
      Real.logb 2 (1 + S * Pt' / σnSq) := by
  have hden : σnSq ≤ d + σnSq := by linarith
  have hq_nn := quadForm_effectiveFeedbackMatrix_nonneg hHat δfb p
  have hsinr_nn : 0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) p / (d + σnSq) :=
    div_nonneg hq_nn (hσ.trans_le hden).le
  have hsinr_le : quadForm (effectiveFeedbackMatrix hHat δfb) p / (d + σnSq) ≤ S * Pt' / σnSq := by
    calc
      quadForm (effectiveFeedbackMatrix hHat δfb) p / (d + σnSq)
        ≤ quadForm (effectiveFeedbackMatrix hHat δfb) p / σnSq :=
          div_le_div_of_nonneg_left hq_nn hσ hden
      _ ≤ ((∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2) / σnSq :=
          div_le_div_of_nonneg_right (quadForm_effectiveFeedbackMatrix_le hHat δfb p) hσ.le
      _ ≤ (S * Pt') / σnSq :=
          div_le_div_of_nonneg_right (mul_le_mul hSk hp (sq_nonneg _) hS) hσ.le
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

private lemma isCompact_feasibleP2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq : ℝ}
    (hσ : 0 < σnSq) (Pt : ℝ) :
    IsCompact {x : P2Tuple ι κ |
      IsFeasibleP2 hHat δfb δce σnSq Pt ⟨x.1, x.2.1⟩ x.2.2.1 x.2.2.2} := by
  let Pt' : ℝ := max Pt 0
  let S : ℝ := ∑ k : κ, ∑ m : ι, ‖(hHat k).ofLp m‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let L : ℝ := Real.logb 2 (1 + S * Pt' / σnSq)
  let box : Set (P2Tuple ι κ) :=
    Metric.closedBall (0 : EuclideanSpace ℂ ι) (Real.sqrt Pt') ×ˢ
      ((Set.univ.pi fun _ : κ ↦ Metric.closedBall (0 : EuclideanSpace ℂ ι) (Real.sqrt Pt')) ×ˢ
        ((Set.univ.pi fun _ : κ ↦ Set.Icc (0 : ℝ) L) ×ˢ
          (Set.univ.pi fun _ : κ ↦ Set.Icc (0 : ℝ) L)))
  have hbox : IsCompact box :=
    (isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  let mkP : P2Tuple ι κ → RSMAPrecoder ι κ := fun x ↦ ⟨x.1, x.2.1⟩
  have hmkP : Continuous mkP :=
    continuous_rsmaPrecoder_mk.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hc_cont : Continuous (fun x : P2Tuple ι κ ↦ x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hα_cont : Continuous (fun x : P2Tuple ι κ ↦ x.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hclosed :
      IsClosed {x : P2Tuple ι κ | IsFeasibleP2 hHat δfb δce σnSq Pt (mkP x) x.2.2.1 x.2.2.2} := by
    have hset :
        {x : P2Tuple ι κ | IsFeasibleP2 hHat δfb δce σnSq Pt (mkP x) x.2.2.1 x.2.2.2} =
        (⋂ k : κ, {x | x.2.2.2 k ≤ privateRate (hHat k) δfb δce k σnSq (mkP x)}) ∩
          ((⋂ k : κ, {x | 0 ≤ x.2.2.2 k}) ∩
            ((⋂ k : κ, {x | ∑ j : κ, x.2.2.1 j ≤ commonRate (hHat k) δfb δce σnSq (mkP x)}) ∩
              ((⋂ k : κ, {x | 0 ≤ x.2.2.1 k}) ∩
                (⋂ m : ι, {x | perFeedPower (mkP x) m ≤ Pt / Fintype.card ι})))) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [hset]
    refine (isClosed_iInter fun k ↦ isClosed_le ((continuous_apply k).comp hα_cont)
      ((continuous_privateRate (hHat k) δfb δce k hσ).comp hmkP)).inter ?_
    refine (isClosed_iInter fun k ↦ isClosed_le continuous_const
      ((continuous_apply k).comp hα_cont)).inter ?_
    refine (isClosed_iInter fun k ↦ isClosed_le
      (continuous_finset_sum' Finset.univ _ fun j _ ↦ (continuous_apply j).comp hc_cont)
      ((continuous_commonRate (hHat k) δfb δce hσ).comp hmkP)).inter ?_
    refine (isClosed_iInter fun k ↦ isClosed_le continuous_const
      ((continuous_apply k).comp hc_cont)).inter ?_
    exact isClosed_iInter fun m ↦ isClosed_le
      ((continuous_perFeedPower m).comp hmkP) continuous_const
  have hsub :
      {x : P2Tuple ι κ | IsFeasibleP2 hHat δfb δce σnSq Pt (mkP x) x.2.2.1 x.2.2.2} ⊆ box := by
    intro x hx
    obtain ⟨hα_le, hα_nn, hc_le, hc_nn, hpow⟩ := hx
    have hnorm_sq : ‖mkP x‖ ^ 2 ≤ Pt' := norm_sq_le_max_zero_of_perFeedPower_le hpow
    have hcomm_sq : ‖x.1‖ ^ 2 ≤ Pt' := by
      have h1 := RSMAPrecoder.norm_sq_eq (mkP x)
      have h2 : 0 ≤ ∑ j : κ, ‖x.2.1 j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hpriv_sq : ∀ k : κ, ‖x.2.1 k‖ ^ 2 ≤ Pt' := fun k ↦ by
      have h1 := RSMAPrecoder.norm_sq_eq (mkP x)
      have h2 : ‖x.2.1 k‖ ^ 2 ≤ ∑ j : κ, ‖x.2.1 j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : κ ↦ ‖x.2.1 j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      linarith [sq_nonneg ‖x.1‖]
    have hSk : ∀ k : κ, ∑ m : ι, ‖(hHat k).ofLp m‖ ^ 2 ≤ S := fun k ↦
      Finset.single_le_sum (f := fun j : κ ↦ ∑ m : ι, ‖(hHat j).ofLp m‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact Real.le_sqrt_of_sq_le hcomm_sq
    · intro k _
      rw [mem_closedBall_zero_iff]
      exact Real.le_sqrt_of_sq_le (hpriv_sq k)
    · intro k _
      refine ⟨hc_nn k, ?_⟩
      have hck : x.2.2.1 k ≤ commonRate (hHat k) δfb δce σnSq (mkP x) :=
        (Finset.single_le_sum (f := fun j : κ ↦ x.2.2.1 j)
          (fun j _ ↦ hc_nn j) (Finset.mem_univ k)).trans (hc_le k)
      exact hck.trans (logb_quadForm_div_le hσ hS (hSk k) hcomm_sq
        (commonInterference_nonneg (hHat k) δfb δce (mkP x)))
    · intro k _
      exact ⟨hα_nn k, (hα_le k).trans (logb_quadForm_div_le hσ hS (hSk k) (hpriv_sq k)
        (privateInterference_nonneg (hHat k) δfb δce k (mkP x)))⟩
  exact hbox.of_isClosed_subset hclosed hsub

/-- Existence of a global minimizer for the power-regularized rate-matching problem `P₃`:
whenever `0 < σnSq` and `0 ≤ Pt`, the `P₂` feasible set is nonempty and compact, so the continuous
objective `regObjective` attains a global minimum `(Pstar, cstar, αstar)`. -/
theorem exists_isOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq Pt : ℝ} (hσ : 0 < σnSq) (hPt : 0 ≤ Pt)
    (rTarget : κ → ℝ) (η : ℝ) :
    ∃ (Pstar : RSMAPrecoder ι κ) (cstar αstar : κ → ℝ),
      IsOptimalP3 hHat δfb δce σnSq Pt rTarget η Pstar cstar αstar := by
  let S : Set (P2Tuple ι κ) :=
    {x | IsFeasibleP2 hHat δfb δce σnSq Pt ⟨x.1, x.2.1⟩ x.2.2.1 x.2.2.2}
  have hcomp : IsCompact S := isCompact_feasibleP2 hHat δfb δce hσ Pt
  have hzero_mk :
      (⟨(0 : EuclideanSpace ℂ ι), (0 : κ → EuclideanSpace ℂ ι)⟩ : RSMAPrecoder ι κ) = 0 := by
    have h0 : (⟨(0 : RSMAPrecoder ι κ).common, (0 : RSMAPrecoder ι κ).priv⟩ :
        RSMAPrecoder ι κ) = 0 := rfl
    have hpriv : (0 : RSMAPrecoder ι κ).priv = 0 := funext RSMAPrecoder.zero_priv
    simpa only [RSMAPrecoder.zero_common, hpriv] using h0
  have hne : S.Nonempty := by
    refine ⟨(0, 0, 0, 0), ?_⟩
    change IsFeasibleP2 hHat δfb δce σnSq Pt ⟨0, 0⟩ 0 0
    rw [hzero_mk]
    exact isFeasibleP2_zero hHat δfb δce hσ hPt
  let f : P2Tuple ι κ → ℝ := fun x ↦ regObjective rTarget η ⟨x.1, x.2.1⟩ x.2.2.1 x.2.2.2
  have hmkP : Continuous (fun x : P2Tuple ι κ ↦ (⟨x.1, x.2.1⟩ : RSMAPrecoder ι κ)) :=
    continuous_rsmaPrecoder_mk.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hc_cont : Continuous (fun x : P2Tuple ι κ ↦ x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hα_cont : Continuous (fun x : P2Tuple ι κ ↦ x.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hf_cont : Continuous f := by
    have hfun :
        f = fun x ↦ η * ∑ j : κ, (rTarget j - (x.2.2.1 j + x.2.2.2 j)) ^ 2 +
          (1 - η) * ‖(⟨x.1, x.2.1⟩ : RSMAPrecoder ι κ)‖ ^ 2 :=
      funext fun x ↦ regObjective_def rTarget η ⟨x.1, x.2.1⟩ x.2.2.1 x.2.2.2
    rw [hfun]
    refine (continuous_const.mul (continuous_finset_sum' Finset.univ _ fun j _ ↦ ?_)).add
      (continuous_const.mul ((continuous_norm.comp hmkP).pow 2))
    exact (continuous_const.sub
      (((continuous_apply j).comp hc_cont).add ((continuous_apply j).comp hα_cont))).pow 2
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
  refine ⟨⟨xStar.1, xStar.2.1⟩, xStar.2.2.1, xStar.2.2.2, hxStar_mem, fun P' c' αp' hP' ↦ ?_⟩
  have hP'_eq : (⟨P'.common, P'.priv⟩ : RSMAPrecoder ι κ) = P' := rfl
  have hmem : (P'.common, P'.priv, c', αp') ∈ S := by
    change IsFeasibleP2 hHat δfb δce σnSq Pt ⟨P'.common, P'.priv⟩ c' αp'
    rwa [hP'_eq]
  have hmin : f xStar ≤ f (P'.common, P'.priv, c', αp') := hxStar_min hmem
  dsimp only [f] at hmin
  rwa [hP'_eq] at hmin

/-- Asymptotic rate-mismatch vanishing (`Remark 2`): whenever QoS constraints are feasible for
nonnegative target rates and `η n ∈ (0, 1)` approaches `1`, the squared $L_2$ rate mismatch of any
sequence of `P₃(η n)`-optimal solutions converges to `0`. -/
theorem tendsto_l2MismatchObjective_of_isOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ}
    (hr : ∀ k : κ, 0 ≤ rTarget k) {Pq : RSMAPrecoder ι κ} {cq : κ → ℝ}
    (hqos : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq)
    {η : ℕ → ℝ} (hη0 : ∀ n : ℕ, 0 < η n) (hη1 : ∀ n : ℕ, η n < 1)
    (hη_lim : Filter.Tendsto η Filter.atTop (𝓝 1))
    {P : ℕ → RSMAPrecoder ι κ} {c αp : ℕ → κ → ℝ}
    (hopt : ∀ n : ℕ, IsOptimalP3 hHat δfb δce σnSq Pt rTarget (η n) (P n) (c n) (αp n)) :
    Filter.Tendsto
      (fun n ↦ l2MismatchObjective rTarget (offeredRate hHat δfb δce σnSq (P n) (c n)))
      Filter.atTop (𝓝 0) := by
  have hupper :
      Filter.Tendsto (fun n ↦ ((1 - η n) / η n) * ‖Pq‖ ^ 2) Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun n ↦ 1 - η n) Filter.atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hη_lim
    have hdiv : Filter.Tendsto (fun n ↦ (1 - η n) / η n) Filter.atTop (𝓝 ((1 - 1) / 1)) :=
      hsub.div hη_lim one_ne_zero
    have hmul :
        Filter.Tendsto (fun n ↦ ((1 - η n) / η n) * ‖Pq‖ ^ 2)
          Filter.atTop (𝓝 (((1 - 1) / 1) * ‖Pq‖ ^ 2)) :=
      hdiv.mul tendsto_const_nhds
    rw [sub_self, zero_div, zero_mul] at hmul
    exact hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ l2MismatchObjective_nonneg rTarget _) fun n ↦ ?_
  have hbound := rateMismatch_le_qos_of_isOptimalP3 hσ hr (hη0 n) (hη1 n) hqos (hopt n)
  have hcoeff_nn : 0 ≤ (1 - η n) / η n := div_nonneg (sub_nonneg.mpr (hη1 n).le) (hη0 n).le
  have hsub_le : ‖Pq‖ ^ 2 - ‖P n‖ ^ 2 ≤ ‖Pq‖ ^ 2 := by linarith [sq_nonneg ‖P n‖]
  exact hbound.trans (mul_le_mul_of_nonneg_left hsub_le hcoeff_nn)

/-- Asymptotic per-user exact rate matching (`Remark 2`): under the hypotheses of
`tendsto_l2MismatchObjective_of_isOptimalP3`, every user's offered rate converges to its target
rate `rTarget k` as `η n → 1⁻`. -/
theorem tendsto_offeredRate_of_isOptimalP3 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ}
    (hr : ∀ k : κ, 0 ≤ rTarget k) {Pq : RSMAPrecoder ι κ} {cq : κ → ℝ}
    (hqos : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq)
    {η : ℕ → ℝ} (hη0 : ∀ n : ℕ, 0 < η n) (hη1 : ∀ n : ℕ, η n < 1)
    (hη_lim : Filter.Tendsto η Filter.atTop (𝓝 1))
    {P : ℕ → RSMAPrecoder ι κ} {c αp : ℕ → κ → ℝ}
    (hopt : ∀ n : ℕ, IsOptimalP3 hHat δfb δce σnSq Pt rTarget (η n) (P n) (c n) (αp n)) :
    ∀ k : κ,
      Filter.Tendsto (fun n ↦ offeredRate hHat δfb δce σnSq (P n) (c n) k)
        Filter.atTop (𝓝 (rTarget k)) := by
  intro k
  have hl2 := tendsto_l2MismatchObjective_of_isOptimalP3 hσ hr hqos hη0 hη1 hη_lim hopt
  have hsq :
      Filter.Tendsto
        (fun n ↦ (rTarget k - offeredRate hHat δfb δce σnSq (P n) (c n) k) ^ 2)
        Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl2
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    rw [l2MismatchObjective_def]
    exact Finset.single_le_sum
      (f := fun j : κ ↦ (rTarget j - offeredRate hHat δfb δce σnSq (P n) (c n) j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have habs :
      Filter.Tendsto
        (fun n ↦ |offeredRate hHat δfb δce σnSq (P n) (c n) k - rTarget k|)
        Filter.atTop (𝓝 0) := by
    have hsqrt :
        Filter.Tendsto
          (fun n ↦ Real.sqrt ((rTarget k - offeredRate hHat δfb δce σnSq (P n) (c n) k) ^ 2))
          Filter.atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, abs_sub_comm (rTarget k)] at hsqrt
    exact hsqrt
  have hdiff :
      Filter.Tendsto
        (fun n ↦ offeredRate hHat δfb δce σnSq (P n) (c n) k - rTarget k)
        Filter.atTop (𝓝 0) := by
    have hneg :
        Filter.Tendsto
          (fun n ↦ -|offeredRate hHat δfb δce σnSq (P n) (c n) k - rTarget k|)
          Filter.atTop (𝓝 0) := by
      rw [← neg_zero]
      exact habs.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg habs
      (fun n ↦ neg_abs_le _) (fun n ↦ le_abs_self _)
  have hadd := hdiff.add (tendsto_const_nhds (x := rTarget k))
  simpa only [sub_add_cancel, zero_add] using hadd

/-- Asymptotic reduction to minimum-power QoS precoding (`Remark 2`): if a sequence of
`P₃(η n)`-optimal solutions with `η n ∈ (0, 1)` and `η n → 1` converges to `(Plim, clim)`, then
`(Plim, clim)` exactly matches every user's target rate, is QoS-feasible, and achieves minimum
total transmit power among all QoS-feasible precoders. -/
theorem isFeasibleQoS_and_norm_sq_le_of_tendsto_isOptimalP3 {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ}
    (hr : ∀ k : κ, 0 ≤ rTarget k) {Pq : RSMAPrecoder ι κ} {cq : κ → ℝ}
    (hqos : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq)
    {η : ℕ → ℝ} (hη0 : ∀ n : ℕ, 0 < η n) (hη1 : ∀ n : ℕ, η n < 1)
    (hη_lim : Filter.Tendsto η Filter.atTop (𝓝 1))
    {P : ℕ → RSMAPrecoder ι κ} {c αp : ℕ → κ → ℝ}
    (hopt : ∀ n : ℕ, IsOptimalP3 hHat δfb δce σnSq Pt rTarget (η n) (P n) (c n) (αp n))
    {Plim : RSMAPrecoder ι κ} {clim : κ → ℝ}
    (hP_lim : Filter.Tendsto P Filter.atTop (𝓝 Plim))
    (hc_lim : Filter.Tendsto c Filter.atTop (𝓝 clim)) :
    (∀ k : κ, offeredRate hHat δfb δce σnSq Plim clim k = rTarget k) ∧
      IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Plim clim ∧
      ∀ Pq' cq', IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq' cq' →
        ‖Plim‖ ^ 2 ≤ ‖Pq'‖ ^ 2 := by
  have hmatch : ∀ k : κ, offeredRate hHat δfb δce σnSq Plim clim k = rTarget k := fun k ↦ by
    have hlim1 := tendsto_offeredRate_of_isOptimalP3 hσ hr hqos hη0 hη1 hη_lim hopt k
    have hpriv :
        Filter.Tendsto (fun n ↦ privateRate (hHat k) δfb δce k σnSq (P n))
          Filter.atTop (𝓝 (privateRate (hHat k) δfb δce k σnSq Plim)) :=
      ((continuous_privateRate (hHat k) δfb δce k hσ).tendsto Plim).comp hP_lim
    have hck : Filter.Tendsto (fun n ↦ c n k) Filter.atTop (𝓝 (clim k)) :=
      ((continuous_apply k).tendsto clim).comp hc_lim
    have hlim2 :
        Filter.Tendsto (fun n ↦ offeredRate hHat δfb δce σnSq (P n) (c n) k)
          Filter.atTop (𝓝 (offeredRate hHat δfb δce σnSq Plim clim k)) := by
      simpa only [offeredRate_def] using hpriv.add hck
    exact tendsto_nhds_unique hlim2 hlim1
  have hqos_lim : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Plim clim := by
    refine ⟨fun k ↦ (hmatch k).ge, fun k ↦ ?_, fun k ↦ ?_, fun m ↦ ?_⟩
    · have hlhs : Filter.Tendsto (fun n ↦ ∑ j : κ, c n j) Filter.atTop (𝓝 (∑ j : κ, clim j)) :=
        tendsto_finset_sum' Finset.univ (fun j n ↦ c n j) (fun j ↦ clim j) fun j _ ↦
          ((continuous_apply j).tendsto clim).comp hc_lim
      have hrhs :
          Filter.Tendsto (fun n ↦ commonRate (hHat k) δfb δce σnSq (P n))
            Filter.atTop (𝓝 (commonRate (hHat k) δfb δce σnSq Plim)) :=
        ((continuous_commonRate (hHat k) δfb δce hσ).tendsto Plim).comp hP_lim
      exact le_of_tendsto_of_tendsto hlhs hrhs
        (Filter.Eventually.of_forall fun n ↦ (hopt n).1.2.2.1 k)
    · have hck : Filter.Tendsto (fun n ↦ c n k) Filter.atTop (𝓝 (clim k)) :=
        ((continuous_apply k).tendsto clim).comp hc_lim
      exact ge_of_tendsto hck (Filter.Eventually.of_forall fun n ↦ (hopt n).1.2.2.2.1 k)
    · have hpm :
          Filter.Tendsto (fun n ↦ perFeedPower (P n) m) Filter.atTop (𝓝 (perFeedPower Plim m)) :=
        ((continuous_perFeedPower m).tendsto Plim).comp hP_lim
      exact le_of_tendsto hpm (Filter.Eventually.of_forall fun n ↦ (hopt n).1.2.2.2.2 m)
  refine ⟨hmatch, hqos_lim, fun Pq' cq' hqos' ↦ ?_⟩
  have hnorm_lim : Filter.Tendsto (fun n ↦ ‖P n‖ ^ 2) Filter.atTop (𝓝 (‖Plim‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto Plim).comp hP_lim
  exact le_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun n ↦
    norm_sq_le_qos_of_isOptimalP3 hσ hr (hη0 n) (hη1 n) hqos' (hopt n))

/-- Subsequential asymptotic reduction to minimum-power QoS precoding (`Remark 2`): without
assuming convergence of `(P, c)`, any sequence of `P₃(η n)`-optimal solutions with `η n ∈ (0, 1)`
and `η n → 1` admits a convergent subsequence `(P ∘ φ, c ∘ φ) → (Plim, clim)` whose limit exactly
matches all target rates, is QoS-feasible, and achieves minimum total transmit power among all
QoS-feasible precoders. -/
theorem exists_subseq_isFeasibleQoS_and_norm_sq_le_of_isOptimalP3 {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} (hσ : 0 < σnSq) {rTarget : κ → ℝ}
    (hr : ∀ k : κ, 0 ≤ rTarget k) {Pq : RSMAPrecoder ι κ} {cq : κ → ℝ}
    (hqos : IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq)
    {η : ℕ → ℝ} (hη0 : ∀ n : ℕ, 0 < η n) (hη1 : ∀ n : ℕ, η n < 1)
    (hη_lim : Filter.Tendsto η Filter.atTop (𝓝 1))
    {P : ℕ → RSMAPrecoder ι κ} {c αp : ℕ → κ → ℝ}
    (hopt : ∀ n : ℕ, IsOptimalP3 hHat δfb δce σnSq Pt rTarget (η n) (P n) (c n) (αp n)) :
    ∃ (φ : ℕ → ℕ) (Plim : RSMAPrecoder ι κ) (clim : κ → ℝ),
      StrictMono φ ∧
        Filter.Tendsto (P ∘ φ) Filter.atTop (𝓝 Plim) ∧
        Filter.Tendsto (c ∘ φ) Filter.atTop (𝓝 clim) ∧
        (∀ k : κ, offeredRate hHat δfb δce σnSq Plim clim k = rTarget k) ∧
        IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Plim clim ∧
        ∀ Pq' cq', IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq' cq' →
          ‖Plim‖ ^ 2 ≤ ‖Pq'‖ ^ 2 := by
  let S : Set (P2Tuple ι κ) :=
    {x | IsFeasibleP2 hHat δfb δce σnSq Pt ⟨x.1, x.2.1⟩ x.2.2.1 x.2.2.2}
  have hcomp : IsCompact S := isCompact_feasibleP2 hHat δfb δce hσ Pt
  let x : ℕ → P2Tuple ι κ := fun n ↦ ((P n).common, (P n).priv, c n, αp n)
  have hx_mem : ∀ n : ℕ, x n ∈ S := fun n ↦ by
    have hP_eq : (⟨(P n).common, (P n).priv⟩ : RSMAPrecoder ι κ) = P n := rfl
    change IsFeasibleP2 hHat δfb δce σnSq Pt ⟨(P n).common, (P n).priv⟩ (c n) (αp n)
    rw [hP_eq]
    exact (hopt n).1
  obtain ⟨xlim, _, φ, hφ, hx_lim⟩ := hcomp.tendsto_subseq hx_mem
  let Plim : RSMAPrecoder ι κ := ⟨xlim.1, xlim.2.1⟩
  let clim : κ → ℝ := xlim.2.2.1
  have hmkP : Continuous (fun y : P2Tuple ι κ ↦ (⟨y.1, y.2.1⟩ : RSMAPrecoder ι κ)) :=
    continuous_rsmaPrecoder_mk.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hP_sub : Filter.Tendsto (P ∘ φ) Filter.atTop (𝓝 Plim) := by
    have hfun : (fun n ↦ (⟨(x (φ n)).1, (x (φ n)).2.1⟩ : RSMAPrecoder ι κ)) = P ∘ φ :=
      funext fun n ↦ rfl
    rw [← hfun]
    exact (hmkP.tendsto xlim).comp hx_lim
  have hc_sub : Filter.Tendsto (c ∘ φ) Filter.atTop (𝓝 clim) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto xlim).comp hx_lim
  have hmain :=
    isFeasibleQoS_and_norm_sq_le_of_tendsto_isOptimalP3 hσ hr hqos
      (fun n ↦ hη0 (φ n)) (fun n ↦ hη1 (φ n)) (hη_lim.comp hφ.tendsto_atTop)
      (fun n ↦ hopt (φ n)) hP_sub hc_sub
  exact ⟨φ, Plim, clim, hφ, hP_sub, hc_sub, hmain⟩

/-- Concrete non-degenerate witness on a 2-feed, 2-user multibeam RSMA system (`Fin 2 × Fin 2`)
with strictly positive feedback/estimation error variances `δfb = δce = 1`, noise variance
`σnSq = 1`, power budget `Pt = 2`, strictly positive common-rate splitting `cq k > 0` and target
rates `rTarget k > 0`, and a full sequence `η n → 1⁻` of `P₃(η n)`-optimal solutions via
`exists_isOptimalP3`. -/
theorem exists_isOptimalP3_and_isFeasibleQoS_pos_witness :
    ∃ (hHat : Fin 2 → EuclideanSpace ℂ (Fin 2)) (δfb δce σnSq Pt : ℝ)
      (rTarget : Fin 2 → ℝ) (Pq : RSMAPrecoder (Fin 2) (Fin 2)) (cq : Fin 2 → ℝ)
      (η : ℕ → ℝ) (P : ℕ → RSMAPrecoder (Fin 2) (Fin 2)) (c αp : ℕ → Fin 2 → ℝ),
      0 < δfb ∧ 0 < δce ∧ 0 < σnSq ∧ 0 < Pt ∧
        Pq.common ≠ 0 ∧ (∀ k : Fin 2, Pq.priv k ≠ 0) ∧
        (∀ k : Fin 2, 0 < cq k) ∧ (∀ k : Fin 2, 0 < rTarget k) ∧
        IsFeasibleQoS hHat δfb δce σnSq Pt rTarget Pq cq ∧
        (∀ n : ℕ, 0 < η n) ∧ (∀ n : ℕ, η n < 1) ∧
        Filter.Tendsto η Filter.atTop (𝓝 1) ∧
        ∀ n : ℕ, IsOptimalP3 hHat δfb δce σnSq Pt rTarget (η n) (P n) (c n) (αp n) := by
  let hHat : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2]]
  let Pq : RSMAPrecoder (Fin 2) (Fin 2) :=
    ⟨WithLp.toLp 2 ![1 / 2, 1 / 2],
      ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2]]⟩
  have hinner_ne : ∀ k : Fin 2, ⟪hHat k, Pq.common⟫_ℂ ≠ 0 := by
    intro k
    fin_cases k <;> · simp [PiLp.inner_apply, Fin.sum_univ_two, hHat, Pq, map_ofNat]; norm_num
  have hcomm_ne : Pq.common ≠ 0 := fun h ↦ hinner_ne 0 (by simp [h])
  have hpriv_ne : ∀ k : Fin 2, Pq.priv k ≠ 0 := fun k h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp k) h
    fin_cases k <;> simp [Pq] at h0
  have hcomm_pos : ∀ k : Fin 2, 0 < commonRate (hHat k) 1 1 1 Pq := fun k ↦ by
    have hterm1 : 0 < Real.exp (-(1 : ℝ) ^ 2) * ‖⟪hHat k, Pq.common⟫_ℂ‖ ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr (hinner_ne k)))
    have hterm2 :
        0 ≤ (1 - Real.exp (-(1 : ℝ) ^ 2)) *
          ∑ m : Fin 2, ‖(hHat k).ofLp m‖ ^ 2 * ‖Pq.common.ofLp m‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hquad : 0 < quadForm (effectiveFeedbackMatrix (hHat k) 1) Pq.common := by
      rw [quadForm_effectiveFeedbackMatrix_eq]; exact add_pos_of_pos_of_nonneg hterm1 hterm2
    have hden : 0 < commonInterference (hHat k) 1 1 Pq + 1 :=
      add_pos_of_nonneg_of_pos (commonInterference_nonneg _ _ _ _) zero_lt_one
    rw [commonRate_def]
    exact Real.logb_pos one_lt_two (lt_add_of_pos_right _ (div_pos hquad hden))
  let crMin : ℝ := min (commonRate (hHat 0) 1 1 1 Pq) (commonRate (hHat 1) 1 1 1 Pq)
  have hcrMin : 0 < crMin := lt_min (hcomm_pos 0) (hcomm_pos 1)
  let cq : Fin 2 → ℝ := fun _ ↦ crMin / 2
  let rTarget : Fin 2 → ℝ := offeredRate hHat 1 1 1 Pq cq
  have hcq_pos : ∀ k : Fin 2, 0 < cq k := fun _ ↦ half_pos hcrMin
  have hr_pos : ∀ k : Fin 2, 0 < rTarget k := fun k ↦
    add_pos_of_nonneg_of_pos (privateRate_nonneg (hHat k) 1 1 k zero_lt_one Pq) (hcq_pos k)
  have hqos : IsFeasibleQoS hHat 1 1 1 2 rTarget Pq cq := by
    refine ⟨fun _ ↦ le_rfl, fun k ↦ ?_, fun k ↦ (hcq_pos k).le, fun m ↦ ?_⟩
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl <;>
      · simp only [cq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, crMin]
        linarith [min_le_left (commonRate (hHat 0) 1 1 1 Pq) (commonRate (hHat 1) 1 1 1 Pq),
          min_le_right (commonRate (hHat 0) 1 1 1 Pq) (commonRate (hHat 1) 1 1 1 Pq)]
    · fin_cases m <;> · simp [perFeedPower_def, Pq, Fin.sum_univ_two]; norm_num
  let η : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2 : ℝ)
  have hη0 : ∀ n : ℕ, 0 < η n := fun n ↦ by
    have hle : (2 : ℝ) ≤ n + 2 := by exact_mod_cast Nat.le_add_left 2 n
    have hlt : 1 / (n + 2 : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp only [η]; linarith
  have hη1 : ∀ n : ℕ, η n < 1 := fun n ↦ by
    have hpos : 0 < 1 / (n + 2 : ℝ) := by positivity
    dsimp only [η]; linarith
  have hη_lim : Filter.Tendsto η Filter.atTop (𝓝 1) := by
    have hgt : Filter.Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun n hn ↦ by
        have hn' : (Nat.ceil b : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Nat.le_ceil b]⟩
    simpa only [η, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hgt)
  choose P c αp hopt using fun n : ℕ ↦
    exists_isOptimalP3 hHat 1 1 (Pt := 2) zero_lt_one (by norm_num) rTarget (η n)
  exact ⟨hHat, 1, 1, 1, 2, rTarget, Pq, cq, η, P, c, αp, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, hcomm_ne, hpriv_ne, hcq_pos, hr_pos, hqos, hη0, hη1, hη_lim, hopt⟩

/-! ### $L_1$ and $L_2$ Rate-Mismatch Norm Comparisons -/

/-- Cauchy-Schwarz inequality relating the $L_1$ and squared $L_2$ rate-mismatch objectives:
`(l1MismatchObjective rTarget r) ^ 2 ≤ Fintype.card κ * l2MismatchObjective rTarget r`. -/
theorem l1MismatchObjective_sq_le {κ : Type*} [Fintype κ] (rTarget r : κ → ℝ) :
    (l1MismatchObjective rTarget r) ^ 2 ≤
      (Fintype.card κ : ℝ) * l2MismatchObjective rTarget r := by
  rw [l1MismatchObjective_def, l2MismatchObjective_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |rTarget j - r j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  exact hcs

/-- Monotonicity between the squared $L_2$ and squared $L_1$ rate-mismatch objectives:
`l2MismatchObjective rTarget r ≤ (l1MismatchObjective rTarget r) ^ 2`. -/
theorem l2MismatchObjective_le_l1MismatchObjective_sq {κ : Type*} [Fintype κ]
    (rTarget r : κ → ℝ) :
    l2MismatchObjective rTarget r ≤ (l1MismatchObjective rTarget r) ^ 2 := by
  rw [l2MismatchObjective_def, l1MismatchObjective_def]
  calc
    ∑ j : κ, (rTarget j - r j) ^ 2 = ∑ j : κ, |rTarget j - r j| ^ 2 := by
      simp [sq_abs]
    _ ≤ (∑ j : κ, |rTarget j - r j|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

end Papers.arxiv_2502_05535
