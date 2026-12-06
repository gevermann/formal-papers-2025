module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Hien Quoc Ngo, Ardavan
   Rahimian, Anvar Tukmanov, David Townend, Michail Matthaiou, Simon L. Cotton, "Hybrid
   centralized-distributed precoding in fronthaul-constrained CF-mMIMO systems",
   arXiv:2510.12406 (v1), https://arxiv.org/abs/2510.12406v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12406.SystemModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# User Grouping, Cosine Distance, Joint Optimization Problem, and Fronthaul Regimes

This module formalizes the expected per-AP transmit power, the joint user grouping and power
allocation optimization problem, the large-scale fading feature vectors and cosine distance metric
used for K-means user grouping, the total channel gain ranking heuristic, and the fronthaul
user-cardinality bounds and operating regimes of `arXiv:2510.12406v1` under standard Lean axioms.

## Main declarations

* `apTransmitPower`, `sum_user_signal_energy_eq_apTransmitPower`,
  `sum_vecNormSq_transmittedSignalCentralized_basisCol`: expected per-AP transmit power
  $\mathbb{E}\{\mathbf{s}_m^H \mathbf{s}_m\} =
  \sum_{k \in \mathcal{K}_{\mathrm{c}}} \eta_k^{\mathrm{c}} \mu_{mk} +
  \sum_{k \in \mathcal{K}_{\mathrm{d}}} \eta_{mk}^{\mathrm{d}}$
  and its algebraic derivation from the downlink precoded signal.
* `apPowerConstraint`, `qosConstraints`, `IsUserPartition`, `JointProblemFeasible`: constraint
  predicates and joint feasibility for the sum spectral efficiency maximization problem.
* `lsfFeatureVec`, `lsfDot`, `lsfNorm`, `lsfDot_lagrange_identity`, `lsfDot_sq_le_mul_lsfDot`,
  `abs_lsfDot_le_mul_lsfNorm`: large-scale fading feature vector
  $\boldsymbol{\beta}_k = [\beta_{1k}, \dots, \beta_{Mk}]^T \in \mathbb{R}^M$, Euclidean inner
  product and norm on $\mathbb{R}^M$, Lagrange identity, and Cauchy-Schwarz inequality.
* `cosineSimilarity`, `cosineDistance`, `totalChannelGain`: cosine similarity, cosine distance
  $f_d(\boldsymbol{\beta}_k, \boldsymbol{\beta}_{k'}) =
  1 - \frac{\boldsymbol{\beta}_k^T \boldsymbol{\beta}_{k'}}
  {\|\boldsymbol{\beta}_k\| \|\boldsymbol{\beta}_{k'}\|}$
  with symmetry, scale invariance, collinearity, orthogonality, and $[0, 1]$ range on nonnegative
  feature vectors, together with the total channel gain score $\sum_{m=1}^M \beta_{mk}$.
* `kMaxCentralized`, `kMaxDistributed`, `kMaxCentralized_lt_kMaxDistributed`,
  `alpha2_strictMono_L`, `kMaxCentralized_strictAnti_alpha2`: baseline centralized and distributed
  maximum user bounds $K_{\max}^{\mathrm{c}} < K_{\max}^{\mathrm{d}}$ and the antenna-count
  fronthaul trade-off.
* `kMaxCentralizedFixedTotal`, `kMaxCentralizedPaperPrinted`, `fronthaulConstraint_of_add_eq_iff`,
  `fig3_three_regimes`, `fig3_parameters_alpha1_eq_alpha2`,
  `kMaxCentralizedPaperPrinted_counterexample`: fixed-total-user centralized capacity bound,
  characterization of the three operating regimes (distributed-only, hybrid-enabled, and
  centralized-dominated), exact coincidence of the two formulas under the `Fig3.eps` modulation
  order $M_{\mathrm{order}} = 32$ and antenna count $L = 21$ ($\alpha_1 = \alpha_2 = 0.5376$ Gbps),
  and counterexample under the baseline $M_{\mathrm{order}} = 64, L = 14$ parameters.

## Source correspondence

* `Final_Submission.tex`, Section III introduction, lines 421–444, Equation (8): expected AP
  transmit power and joint user
  grouping and power allocation problem formulation.
* `Final_Submission.tex`, Section III-A, lines 449–460: large-scale
  fading feature vectors $\boldsymbol{\beta}_k$ and cosine distance
  $f_d(\boldsymbol{\beta}_k, \boldsymbol{\beta}_{k'})$.
* `Final_Submission.tex`, Section IV, lines 602–678, Figures 1–3: baseline user-count limits
  $K_{\max}^{\mathrm{c}}, K_{\max}^{\mathrm{d}}$,
  antenna-count trade-off in $L$, fixed-total-user regime boundaries, and LSF total channel gain
  ranking.

## Formalization Notes

* `Final_Submission.tex`, Section IV, line 676 (`arXiv:2510.12406v1`): when the total number of
  served users is fixed at $K_{\mathrm{c}} + K_{\mathrm{d}} = K$, substituting
  $K_{\mathrm{c}} + K_{\mathrm{d}} = K$ into the fronthaul constraint
  $K_{\mathrm{c}}\alpha_2 + (K_{\mathrm{c}} + K_{\mathrm{d}})\alpha_1 \le \mathrm{FH}_{\max}$
  (Equation (7)) yields
  $K_{\max}^{\mathrm{c}} = (\mathrm{FH}_{\max} - K\alpha_1)/\alpha_2$
  (`kMaxCentralizedFixedTotal`, `fronthaulConstraint_of_add_eq_iff`), whereas line 676 prints the
  swapped expression $(\mathrm{FH}_{\max} - K\alpha_2)/\alpha_1$ (`kMaxCentralizedPaperPrinted`).
  For the `Fig3.eps` parameter set ($L = 21, M_{\mathrm{order}} = 32$), $\alpha_1 = \alpha_2 =
  537.6 \times 10^6$ bit/s (`fig3_parameters_alpha1_eq_alpha2`), so both expressions evaluate to
  the same number; however, on the baseline parameter set from line 605
  ($L = 14, M_{\mathrm{order}} = 64$), $\alpha_1 = 645.12 \times 10^6 \neq \alpha_2 =
  358.4 \times 10^6$, and the printed expression admits user splits violating the fronthaul
  constraint (`kMaxCentralizedPaperPrinted_counterexample`).
-/

public section

namespace Papers.arxiv_2510_12406

open Finset

/-! ### Expected AP Transmit Power and Joint Optimization Problem -/

/-- Expected downlink transmit signal power
$\mathbb{E}\{\mathbf{s}_m^H \mathbf{s}_m\} =
\sum_{k \in \mathcal{K}_{\mathrm{c}}} \eta_k^{\mathrm{c}} \mu_{mk} +
\sum_{k \in \mathcal{K}_{\mathrm{d}}} \eta_{mk}^{\mathrm{d}}$
at AP $m$. -/
def apTransmitPower {M K : ℕ} (Kc Kd : Finset (Fin K))
    (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (m : Fin M) : ℝ :=
  (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k)

theorem apTransmitPower_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (m : Fin M) :
    apTransmitPower Kc Kd μ ηd ηc m =
      (∑ k ∈ Kc, ηc k * μ m k) + (∑ k ∈ Kd, ηd m k) := by rfl

@[simp, grind =]
theorem apTransmitPower_empty_left {M K : ℕ} (Kd : Finset (Fin K))
    (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (m : Fin M) :
    apTransmitPower ∅ Kd μ ηd ηc m = ∑ k ∈ Kd, ηd m k := by
  simp [apTransmitPower]

@[simp, grind =]
theorem apTransmitPower_empty_right {M K : ℕ} (Kc : Finset (Fin K))
    (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (m : Fin M) :
    apTransmitPower Kc ∅ μ ηd ηc m = ∑ k ∈ Kc, ηc k * μ m k := by
  simp [apTransmitPower]

@[simp, grind =]
theorem apTransmitPower_zero_power {M K : ℕ} (Kc Kd : Finset (Fin K))
    (μ : Fin M → Fin K → ℝ) (m : Fin M) :
    apTransmitPower Kc Kd μ (fun _ _ ↦ 0) (fun _ ↦ 0) m = 0 := by
  simp [apTransmitPower]

theorem apTransmitPower_nonneg {M K : ℕ} (Kc Kd : Finset (Fin K))
    {μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {m : Fin M}
    (hηc : ∀ k ∈ Kc, 0 ≤ ηc k) (hμ : ∀ k ∈ Kc, 0 ≤ μ m k)
    (hηd : ∀ k ∈ Kd, 0 ≤ ηd m k) :
    0 ≤ apTransmitPower Kc Kd μ ηd ηc m := by
  rw [apTransmitPower_def]
  exact add_nonneg
    (sum_nonneg fun k hk ↦ mul_nonneg (hηc k hk) (hμ k hk))
    (sum_nonneg fun k hk ↦ hηd k hk)

/-- When each centralized precoding vector $\mathbf{w}_{mk}^{\mathrm{c}}$ has squared Euclidean
norm $\|\mathbf{w}_{mk}^{\mathrm{c}}\|^2 = \mu_{mk}$ and each distributed precoding vector
$\mathbf{w}_{mk}^{\mathrm{d}}$ has unit squared Euclidean norm
$\|\mathbf{w}_{mk}^{\mathrm{d}}\|^2 = 1$, the sum of per-user precoded signal energies at AP $m$
equals `apTransmitPower`. -/
theorem sum_user_signal_energy_eq_apTransmitPower {M K L : ℕ}
    (Kc Kd : Finset (Fin K)) (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (m : Fin M)
    (hηc : ∀ k ∈ Kc, 0 ≤ ηc k) (hηd : ∀ k ∈ Kd, 0 ≤ ηd m k)
    (hwc : ∀ k ∈ Kc, vecNormSq (wc m k) = μ m k)
    (hwd : ∀ k ∈ Kd, vecNormSq (wd m k) = 1) :
    (∑ k ∈ Kc, vecNormSq (fun l ↦ (Real.sqrt (ηc k) : ℂ) * wc m k l)) +
      (∑ k ∈ Kd, vecNormSq (fun l ↦ (Real.sqrt (ηd m k) : ℂ) * wd m k l)) =
      apTransmitPower Kc Kd μ ηd ηc m := by
  rw [apTransmitPower_def]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg (ηc k)),
      Real.sq_sqrt (hηc k hk), hwc k hk]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [vecNormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg (ηd m k)),
      Real.sq_sqrt (hηd k hk), hwd k hk, mul_one]

/-- Under disjoint user groups $\mathcal{K}_{\mathrm{c}} \cap \mathcal{K}_{\mathrm{d}} = \emptyset$,
activating a single user $k$ via the standard basis symbol vector `basisCol k` in
`transmittedSignalCentralized` and summing the resulting squared signal norms over all active users
$k \in \mathcal{K}_{\mathrm{c}} \cup \mathcal{K}_{\mathrm{d}}$ recovers `apTransmitPower`. -/
theorem sum_vecNormSq_transmittedSignalCentralized_basisCol {M K L : ℕ}
    {Kc Kd : Finset (Fin K)} (hDisj : Disjoint Kc Kd)
    (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ)
    (wc wd : Fin M → Fin K → Fin L → ℂ) (m : Fin M)
    (hηc : ∀ k ∈ Kc, 0 ≤ ηc k) (hηd : ∀ k ∈ Kd, 0 ≤ ηd m k)
    (hwc : ∀ k ∈ Kc, vecNormSq (wc m k) = μ m k)
    (hwd : ∀ k ∈ Kd, vecNormSq (wd m k) = 1) :
    (∑ k ∈ Kc, vecNormSq (transmittedSignalCentralized Kc Kd ηc ηd wc wd (basisCol k) m)) +
      (∑ k ∈ Kd, vecNormSq (transmittedSignalCentralized Kc Kd ηc ηd wc wd (basisCol k) m)) =
      apTransmitPower Kc Kd μ ηd ηc m := by
  rw [ ← sum_user_signal_energy_eq_apTransmitPower Kc Kd μ ηd ηc wc wd m hηc hηd hwc hwd]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkNotKd : k ∉ Kd := Finset.disjoint_left.mp hDisj hk
    congr 1
    ext l
    rw [transmittedSignalCentralized_def, transmittedSignal_apply]
    have hSumC :
        (∑ k' ∈ Kc, (Real.sqrt (ηc k') : ℂ) * wc m k' l * basisCol k k') =
          (Real.sqrt (ηc k) : ℂ) * wc m k l := by
      rw [sum_eq_single k]
      · simp [basisCol_apply]
      · intro k' _ hk'ne
        simp [basisCol_apply, hk'ne]
      · intro hkNotMem
        exact absurd hk hkNotMem
    have hSumD :
        (∑ k' ∈ Kd, (Real.sqrt (ηd m k') : ℂ) * wd m k' l * basisCol k k') = 0 := by
      refine sum_eq_zero fun k' hk' ↦ ?_
      have hk'ne : k' ≠ k := fun hEq ↦ hkNotKd (hEq ▸ hk')
      simp [basisCol_apply, hk'ne]
    rw [hSumC, hSumD, add_zero]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkNotKc : k ∉ Kc := Finset.disjoint_right.mp hDisj hk
    congr 1
    ext l
    rw [transmittedSignalCentralized_def, transmittedSignal_apply]
    have hSumC :
        (∑ k' ∈ Kc, (Real.sqrt (ηc k') : ℂ) * wc m k' l * basisCol k k') = 0 := by
      refine sum_eq_zero fun k' hk' ↦ ?_
      have hk'ne : k' ≠ k := fun hEq ↦ hkNotKc (hEq ▸ hk')
      simp [basisCol_apply, hk'ne]
    have hSumD :
        (∑ k' ∈ Kd, (Real.sqrt (ηd m k') : ℂ) * wd m k' l * basisCol k k') =
          (Real.sqrt (ηd m k) : ℂ) * wd m k l := by
      rw [sum_eq_single k]
      · simp [basisCol_apply]
      · intro k' _ hk'ne
        simp [basisCol_apply, hk'ne]
      · intro hkNotMem
        exact absurd hk hkNotMem
    rw [hSumC, hSumD, zero_add]

/-- Per-AP maximum transmit power constraint
$\sum_{k \in \mathcal{K}_{\mathrm{c}}} \eta_k^{\mathrm{c}} \mu_{mk} +
\sum_{k \in \mathcal{K}_{\mathrm{d}}} \eta_{mk}^{\mathrm{d}} \le \rho$
for all $m \in \mathcal{M}$. -/
def apPowerConstraint {M K : ℕ} (Kc Kd : Finset (Fin K))
    (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (ρ : ℝ) : Prop :=
  ∀ m : Fin M, apTransmitPower Kc Kd μ ηd ηc m ≤ ρ

theorem apPowerConstraint_def {M K : ℕ} (Kc Kd : Finset (Fin K))
    (μ ηd : Fin M → Fin K → ℝ) (ηc : Fin K → ℝ) (ρ : ℝ) :
    apPowerConstraint Kc Kd μ ηd ηc ρ ↔
      ∀ m : Fin M, apTransmitPower Kc Kd μ ηd ηc m ≤ ρ := by rfl

theorem apPowerConstraint_mono_rho {M K : ℕ} {Kc Kd : Finset (Fin K)}
    {μ ηd : Fin M → Fin K → ℝ} {ηc : Fin K → ℝ} {ρ₁ ρ₂ : ℝ}
    (h : apPowerConstraint Kc Kd μ ηd ηc ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    apPowerConstraint Kc Kd μ ηd ηc ρ₂ :=
  fun m ↦ le_trans (h m) hρ

theorem apPowerConstraint_zero_power {M K : ℕ} (Kc Kd : Finset (Fin K))
    (μ : Fin M → Fin K → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    apPowerConstraint Kc Kd μ (fun _ _ ↦ 0) (fun _ ↦ 0) ρ := by
  intro m
  rw [apTransmitPower_zero_power]
  exact hρ

/-- Per-user quality-of-service spectral efficiency constraints
$\mathrm{SE}_k^{\mathrm{c}} \ge \mathcal{S}_k^{\mathrm{c}}$ for all
$k \in \mathcal{K}_{\mathrm{c}}$ and
$\mathrm{SE}_k^{\mathrm{d}} \ge \mathcal{S}_k^{\mathrm{d}}$ for all
$k \in \mathcal{K}_{\mathrm{d}}$. -/
def qosConstraints {M K : ℕ} (τu τ : ℝ) (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd : Fin K → ℝ) : Prop :=
  (∀ k ∈ Kc, Sc k ≤ seCentralized τu τ Kc Kd β γ μ ηd ηc k) ∧
    (∀ k ∈ Kd, Sd k ≤ seDistributed τu τ L Kc Kd β γ μ ηd ηc k)

theorem qosConstraints_def {M K : ℕ} (τu τ : ℝ) (L : ℕ) (Kc Kd : Finset (Fin K))
    (β γ μ ηd : Fin M → Fin K → ℝ) (ηc Sc Sd : Fin K → ℝ) :
    qosConstraints τu τ L Kc Kd β γ μ ηd ηc Sc Sd ↔
      (∀ k ∈ Kc, Sc k ≤ seCentralized τu τ Kc Kd β γ μ ηd ηc k) ∧
        (∀ k ∈ Kd, Sd k ≤ seDistributed τu τ L Kc Kd β γ μ ηd ηc k) := by rfl

theorem qosConstraints.sum_le_sumSpectralEfficiency {M K : ℕ} {τu τ : ℝ} {L : ℕ}
    {Kc Kd : Finset (Fin K)} {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd : Fin K → ℝ}
    (h : qosConstraints τu τ L Kc Kd β γ μ ηd ηc Sc Sd) :
    (∑ k ∈ Kc, Sc k) + (∑ k ∈ Kd, Sd k) ≤
      sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc := by
  rw [sumSpectralEfficiency_def]
  exact add_le_add (sum_le_sum h.1) (sum_le_sum h.2)

/-- Valid partition of the user set $\mathcal{K}$ into disjoint centralized and distributed user
groups $\mathcal{K}_{\mathrm{c}}$ and $\mathcal{K}_{\mathrm{d}}$ satisfying
$\mathcal{K}_{\mathrm{c}} \cap \mathcal{K}_{\mathrm{d}} = \emptyset$ and
$\mathcal{K}_{\mathrm{c}} \cup \mathcal{K}_{\mathrm{d}} = \mathcal{K}$. -/
def IsUserPartition {K : ℕ} (Kc Kd : Finset (Fin K)) : Prop :=
  Disjoint Kc Kd ∧ Kc ∪ Kd = Finset.univ

theorem isUserPartition_def {K : ℕ} (Kc Kd : Finset (Fin K)) :
    IsUserPartition Kc Kd ↔ Disjoint Kc Kd ∧ Kc ∪ Kd = Finset.univ := by rfl

theorem IsUserPartition.disjoint {K : ℕ} {Kc Kd : Finset (Fin K)}
    (h : IsUserPartition Kc Kd) : Disjoint Kc Kd :=
  h.1

theorem IsUserPartition.union_eq_univ {K : ℕ} {Kc Kd : Finset (Fin K)}
    (h : IsUserPartition Kc Kd) : Kc ∪ Kd = Finset.univ :=
  h.2

theorem IsUserPartition.card_add_card {K : ℕ} {Kc Kd : Finset (Fin K)}
    (h : IsUserPartition Kc Kd) : Kc.card + Kd.card = K := by
  rw [← Finset.card_union_of_disjoint h.1, h.2, Finset.card_univ, Fintype.card_fin]

theorem IsUserPartition.symm {K : ℕ} {Kc Kd : Finset (Fin K)}
    (h : IsUserPartition Kc Kd) : IsUserPartition Kd Kc :=
  ⟨h.1.symm, by rw [Finset.union_comm, h.2]⟩

theorem isUserPartition_univ_empty (K : ℕ) :
    IsUserPartition (Finset.univ : Finset (Fin K)) ∅ := by
  simp [IsUserPartition]

theorem isUserPartition_empty_univ (K : ℕ) :
    IsUserPartition (∅ : Finset (Fin K)) Finset.univ := by
  simp [IsUserPartition]

theorem isUserPartition_sdiff_univ {K : ℕ} (Kc : Finset (Fin K)) :
    IsUserPartition Kc (Finset.univ \ Kc) :=
  ⟨disjoint_sdiff, union_sdiff_of_subset (subset_univ Kc)⟩

/-- Feasibility predicate for the joint user grouping and power allocation problem maximizing sum
spectral efficiency subject to user partitioning, nonnegativity of power control coefficients,
per-AP fronthaul capacity, per-user quality-of-service, and per-AP maximum transmit power
constraints. -/
def JointProblemFeasible {M K : ℕ} (τu τ : ℝ) (L : ℕ) (α1 α2 FHmax ρ : ℝ)
    (Kc Kd : Finset (Fin K)) (β γ μ ηd : Fin M → Fin K → ℝ)
    (ηc Sc Sd : Fin K → ℝ) : Prop :=
  IsUserPartition Kc Kd ∧
    (∀ k ∈ Kc, 0 ≤ ηc k) ∧
    (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
    fronthaulConstraint Kc.card Kd.card α1 α2 FHmax ∧
    qosConstraints τu τ L Kc Kd β γ μ ηd ηc Sc Sd ∧
    apPowerConstraint Kc Kd μ ηd ηc ρ

theorem jointProblemFeasible_def {M K : ℕ} (τu τ : ℝ) (L : ℕ) (α1 α2 FHmax ρ : ℝ)
    (Kc Kd : Finset (Fin K)) (β γ μ ηd : Fin M → Fin K → ℝ)
    (ηc Sc Sd : Fin K → ℝ) :
    JointProblemFeasible τu τ L α1 α2 FHmax ρ Kc Kd β γ μ ηd ηc Sc Sd ↔
      IsUserPartition Kc Kd ∧
        (∀ k ∈ Kc, 0 ≤ ηc k) ∧
        (∀ m : Fin M, ∀ k ∈ Kd, 0 ≤ ηd m k) ∧
        fronthaulConstraint Kc.card Kd.card α1 α2 FHmax ∧
        qosConstraints τu τ L Kc Kd β γ μ ηd ηc Sc Sd ∧
        apPowerConstraint Kc Kd μ ηd ηc ρ := by rfl

theorem JointProblemFeasible.card_add_card {M K : ℕ} {τu τ : ℝ} {L : ℕ}
    {α1 α2 FHmax ρ : ℝ} {Kc Kd : Finset (Fin K)}
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd : Fin K → ℝ}
    (h : JointProblemFeasible τu τ L α1 α2 FHmax ρ Kc Kd β γ μ ηd ηc Sc Sd) :
    Kc.card + Kd.card = K :=
  h.1.card_add_card

theorem JointProblemFeasible.sum_qos_le_sumSpectralEfficiency {M K : ℕ} {τu τ : ℝ} {L : ℕ}
    {α1 α2 FHmax ρ : ℝ} {Kc Kd : Finset (Fin K)}
    {β γ μ ηd : Fin M → Fin K → ℝ} {ηc Sc Sd : Fin K → ℝ}
    (h : JointProblemFeasible τu τ L α1 α2 FHmax ρ Kc Kd β γ μ ηd ηc Sc Sd) :
    (∑ k ∈ Kc, Sc k) + (∑ k ∈ Kd, Sd k) ≤
      sumSpectralEfficiency τu τ L Kc Kd β γ μ ηd ηc :=
  h.2.2.2.2.1.sum_le_sumSpectralEfficiency

/-! ### Large-Scale Fading Feature Vectors, Cosine Distance, and LSF Channel Gain -/

/-- Large-scale fading feature vector
$\boldsymbol{\beta}_k = [\beta_{1k}, \dots, \beta_{Mk}]^T \in \mathbb{R}^M$
for user $k$. -/
def lsfFeatureVec {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K) : Fin M → ℝ :=
  fun m ↦ β m k

theorem lsfFeatureVec_def {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K) :
    lsfFeatureVec β k = fun m ↦ β m k := by rfl

@[simp, grind =]
theorem lsfFeatureVec_apply {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K) (m : Fin M) :
    lsfFeatureVec β k m = β m k := by rfl

/-- Euclidean inner product $\mathbf{u}^T \mathbf{v} = \sum_{m=1}^M u_m v_m$ on
$\mathbb{R}^M$. -/
def lsfDot {M : ℕ} (u v : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, u m * v m

theorem lsfDot_def {M : ℕ} (u v : Fin M → ℝ) :
    lsfDot u v = ∑ m : Fin M, u m * v m := by rfl

/-- Euclidean norm $\|\mathbf{u}\| = \sqrt{\mathbf{u}^T \mathbf{u}}$ on $\mathbb{R}^M$. -/
noncomputable def lsfNorm {M : ℕ} (u : Fin M → ℝ) : ℝ :=
  Real.sqrt (lsfDot u u)

theorem lsfNorm_def {M : ℕ} (u : Fin M → ℝ) :
    lsfNorm u = Real.sqrt (lsfDot u u) := by rfl

theorem lsfDot_comm {M : ℕ} (u v : Fin M → ℝ) :
    lsfDot u v = lsfDot v u := by
  simp only [lsfDot, mul_comm]

@[simp, grind =]
theorem lsfDot_zero_left {M : ℕ} (v : Fin M → ℝ) :
    lsfDot 0 v = 0 := by
  simp [lsfDot]

@[simp, grind =]
theorem lsfDot_zero_right {M : ℕ} (u : Fin M → ℝ) :
    lsfDot u 0 = 0 := by
  simp [lsfDot]

theorem lsfDot_add_left {M : ℕ} (u v w : Fin M → ℝ) :
    lsfDot (u + v) w = lsfDot u w + lsfDot v w := by
  simp only [lsfDot, Pi.add_apply, add_mul, sum_add_distrib]

theorem lsfDot_add_right {M : ℕ} (u v w : Fin M → ℝ) :
    lsfDot u (v + w) = lsfDot u v + lsfDot u w := by
  simp only [lsfDot, Pi.add_apply, mul_add, sum_add_distrib]

theorem lsfDot_smul_left {M : ℕ} (c : ℝ) (u v : Fin M → ℝ) :
    lsfDot (fun m ↦ c * u m) v = c * lsfDot u v := by
  simp only [lsfDot, mul_assoc, ← mul_sum]

theorem lsfDot_smul_right {M : ℕ} (c : ℝ) (u v : Fin M → ℝ) :
    lsfDot u (fun m ↦ c * v m) = c * lsfDot u v := by
  rw [lsfDot_comm, lsfDot_smul_left, lsfDot_comm]

theorem lsfDot_nonneg_of_nonneg {M : ℕ} {u v : Fin M → ℝ}
    (hu : ∀ m : Fin M, 0 ≤ u m) (hv : ∀ m : Fin M, 0 ≤ v m) :
    0 ≤ lsfDot u v :=
  sum_nonneg fun m _ ↦ mul_nonneg (hu m) (hv m)

theorem lsfDot_self_nonneg {M : ℕ} (u : Fin M → ℝ) :
    0 ≤ lsfDot u u :=
  sum_nonneg fun m _ ↦ mul_self_nonneg (u m)

theorem lsfNorm_nonneg {M : ℕ} (u : Fin M → ℝ) :
    0 ≤ lsfNorm u :=
  Real.sqrt_nonneg (lsfDot u u)

@[simp, grind =]
theorem lsfNorm_zero {M : ℕ} :
    lsfNorm (0 : Fin M → ℝ) = 0 := by
  simp [lsfNorm]

theorem lsfNorm_sq {M : ℕ} (u : Fin M → ℝ) :
    lsfNorm u ^ 2 = lsfDot u u :=
  Real.sq_sqrt (lsfDot_self_nonneg u)

theorem lsfDot_self_eq_zero_iff {M : ℕ} (u : Fin M → ℝ) :
    lsfDot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hEach : ∀ m ∈ (univ : Finset (Fin M)), u m * u m = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun m _ ↦ mul_self_nonneg (u m))).mp h
    ext m
    exact mul_self_eq_zero.mp (hEach m (mem_univ m))
  · rintro rfl
    exact lsfDot_zero_left 0

theorem lsfDot_self_pos_iff {M : ℕ} (u : Fin M → ℝ) :
    0 < lsfDot u u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lsfDot_self_nonneg u), ne_comm, Ne, lsfDot_self_eq_zero_iff]

theorem lsfNorm_eq_zero_iff {M : ℕ} (u : Fin M → ℝ) :
    lsfNorm u = 0 ↔ u = 0 := by
  rw [lsfNorm_def, Real.sqrt_eq_zero (lsfDot_self_nonneg u), lsfDot_self_eq_zero_iff]

theorem lsfNorm_pos_iff {M : ℕ} (u : Fin M → ℝ) :
    0 < lsfNorm u ↔ u ≠ 0 := by
  rw [lsfNorm_def, Real.sqrt_pos, lsfDot_self_pos_iff]

theorem lsfNorm_smul {M : ℕ} (c : ℝ) (u : Fin M → ℝ) :
    lsfNorm (fun m ↦ c * u m) = |c| * lsfNorm u := by
  rw [lsfNorm_def, lsfDot_smul_left, lsfDot_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← lsfNorm_def]

theorem lsfNorm_smul_of_nonneg {M : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin M → ℝ) :
    lsfNorm (fun m ↦ c * u m) = c * lsfNorm u := by
  rw [lsfNorm_smul, abs_of_nonneg hc]

/-- Lagrange identity on $\mathbb{R}^M$:
$2(\|\mathbf{u}\|^2 \|\mathbf{v}\|^2 - (\mathbf{u}^T \mathbf{v})^2) =
\sum_{m=1}^M \sum_{n=1}^M (u_m v_n - u_n v_m)^2$. -/
theorem lsfDot_lagrange_identity {M : ℕ} (u v : Fin M → ℝ) :
    2 * (lsfDot u u * lsfDot v v - lsfDot u v ^ 2) =
      ∑ m : Fin M, ∑ n : Fin M, (u m * v n - u n * v m) ^ 2 := by
  have hExpand :
      (∑ m : Fin M, ∑ n : Fin M, (u m * v n - u n * v m) ^ 2) =
        (∑ m : Fin M, ∑ n : Fin M, (u m * u m) * (v n * v n)) +
        (∑ m : Fin M, ∑ n : Fin M, (v m * v m) * (u n * u n)) -
        2 * (∑ m : Fin M, ∑ n : Fin M, (u m * v m) * (u n * v n)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    ring
  have h1 :
      (∑ m : Fin M, ∑ n : Fin M, (u m * u m) * (v n * v n)) = lsfDot u u * lsfDot v v := by
    simp_rw [← mul_sum, ← sum_mul, lsfDot_def]
  have h2 :
      (∑ m : Fin M, ∑ n : Fin M, (v m * v m) * (u n * u n)) = lsfDot v v * lsfDot u u := by
    simp_rw [← mul_sum, ← sum_mul, lsfDot_def]
  have h3 :
      (∑ m : Fin M, ∑ n : Fin M, (u m * v m) * (u n * v n)) = lsfDot u v ^ 2 := by
    simp_rw [← mul_sum, ← sum_mul, lsfDot_def, sq]
  rw [hExpand, h1, h2, h3]
  ring

/-- Cauchy-Schwarz inequality in squared form on $\mathbb{R}^M$:
$(\mathbf{u}^T \mathbf{v})^2 \le (\mathbf{u}^T \mathbf{u})(\mathbf{v}^T \mathbf{v})$. -/
theorem lsfDot_sq_le_mul_lsfDot {M : ℕ} (u v : Fin M → ℝ) :
    lsfDot u v ^ 2 ≤ lsfDot u u * lsfDot v v := by
  have hNonneg : 0 ≤ ∑ m : Fin M, ∑ n : Fin M, (u m * v n - u n * v m) ^ 2 :=
    sum_nonneg fun m _ ↦ sum_nonneg fun n _ ↦ sq_nonneg (u m * v n - u n * v m)
  linarith [lsfDot_lagrange_identity u v]

/-- Cauchy-Schwarz inequality on $\mathbb{R}^M$:
$|\mathbf{u}^T \mathbf{v}| \le \|\mathbf{u}\| \|\mathbf{v}\|$. -/
theorem abs_lsfDot_le_mul_lsfNorm {M : ℕ} (u v : Fin M → ℝ) :
    |lsfDot u v| ≤ lsfNorm u * lsfNorm v := by
  rw [← Real.sqrt_sq_eq_abs, lsfNorm_def, lsfNorm_def, ← Real.sqrt_mul (lsfDot_self_nonneg u)]
  exact Real.sqrt_le_sqrt (lsfDot_sq_le_mul_lsfDot u v)

theorem lsfDot_le_mul_lsfNorm {M : ℕ} (u v : Fin M → ℝ) :
    lsfDot u v ≤ lsfNorm u * lsfNorm v :=
  (abs_le.mp (abs_lsfDot_le_mul_lsfNorm u v)).2

theorem neg_mul_lsfNorm_le_lsfDot {M : ℕ} (u v : Fin M → ℝ) :
    -(lsfNorm u * lsfNorm v) ≤ lsfDot u v :=
  (abs_le.mp (abs_lsfDot_le_mul_lsfNorm u v)).1

/-- Cosine similarity
$\frac{\mathbf{u}^T \mathbf{v}}{\|\mathbf{u}\| \|\mathbf{v}\|}$
between two vectors in $\mathbb{R}^M$. -/
noncomputable def cosineSimilarity {M : ℕ} (u v : Fin M → ℝ) : ℝ :=
  lsfDot u v / (lsfNorm u * lsfNorm v)

theorem cosineSimilarity_def {M : ℕ} (u v : Fin M → ℝ) :
    cosineSimilarity u v = lsfDot u v / (lsfNorm u * lsfNorm v) := by rfl

/-- Cosine distance
$f_d(\mathbf{u}, \mathbf{v}) = 1 - \frac{\mathbf{u}^T \mathbf{v}}{\|\mathbf{u}\| \|\mathbf{v}\|}$
between two large-scale fading feature vectors in $\mathbb{R}^M$. -/
noncomputable def cosineDistance {M : ℕ} (u v : Fin M → ℝ) : ℝ :=
  1 - lsfDot u v / (lsfNorm u * lsfNorm v)

theorem cosineDistance_def {M : ℕ} (u v : Fin M → ℝ) :
    cosineDistance u v = 1 - lsfDot u v / (lsfNorm u * lsfNorm v) := by rfl

theorem cosineDistance_eq_one_sub_cosineSimilarity {M : ℕ} (u v : Fin M → ℝ) :
    cosineDistance u v = 1 - cosineSimilarity u v := by rfl

theorem cosineSimilarity_symm {M : ℕ} (u v : Fin M → ℝ) :
    cosineSimilarity u v = cosineSimilarity v u := by
  rw [cosineSimilarity_def, cosineSimilarity_def, lsfDot_comm, mul_comm (lsfNorm u)]

theorem cosineDistance_symm {M : ℕ} (u v : Fin M → ℝ) :
    cosineDistance u v = cosineDistance v u := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, cosineDistance_eq_one_sub_cosineSimilarity,
    cosineSimilarity_symm]

theorem cosineSimilarity_self {M : ℕ} {u : Fin M → ℝ} (hu : u ≠ 0) :
    cosineSimilarity u u = 1 := by
  have hPos : 0 < lsfDot u u := (lsfDot_self_pos_iff u).mpr hu
  rw [cosineSimilarity_def, ← sq, lsfNorm_sq, div_self (ne_of_gt hPos)]

theorem cosineDistance_self {M : ℕ} {u : Fin M → ℝ} (hu : u ≠ 0) :
    cosineDistance u u = 0 := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, cosineSimilarity_self hu, sub_self]

theorem cosineSimilarity_smul_left {M : ℕ} {c : ℝ} (hc : 0 < c) (u v : Fin M → ℝ) :
    cosineSimilarity (fun m ↦ c * u m) v = cosineSimilarity u v := by
  rw [cosineSimilarity_def, lsfDot_smul_left, lsfNorm_smul_of_nonneg (le_of_lt hc), mul_assoc,
    mul_div_mul_left _ _ (ne_of_gt hc), ← cosineSimilarity_def]

theorem cosineSimilarity_smul_right {M : ℕ} {c : ℝ} (hc : 0 < c) (u v : Fin M → ℝ) :
    cosineSimilarity u (fun m ↦ c * v m) = cosineSimilarity u v := by
  rw [cosineSimilarity_symm, cosineSimilarity_smul_left hc, cosineSimilarity_symm]

theorem cosineDistance_smul_left {M : ℕ} {c : ℝ} (hc : 0 < c) (u v : Fin M → ℝ) :
    cosineDistance (fun m ↦ c * u m) v = cosineDistance u v := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, cosineSimilarity_smul_left hc,
    ← cosineDistance_eq_one_sub_cosineSimilarity]

theorem cosineDistance_smul_right {M : ℕ} {c : ℝ} (hc : 0 < c) (u v : Fin M → ℝ) :
    cosineDistance u (fun m ↦ c * v m) = cosineDistance u v := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, cosineSimilarity_smul_right hc,
    ← cosineDistance_eq_one_sub_cosineSimilarity]

/-- Positively collinear nonzero feature vectors have cosine distance $0$. -/
theorem cosineDistance_of_collinear {M : ℕ} {u : Fin M → ℝ} {c : ℝ}
    (hu : u ≠ 0) (hc : 0 < c) :
    cosineDistance u (fun m ↦ c * u m) = 0 := by
  rw [cosineDistance_smul_right hc, cosineDistance_self hu]

/-- Orthogonal feature vectors ($\mathbf{u}^T \mathbf{v} = 0$) have cosine distance $1$. -/
theorem cosineDistance_of_orthog {M : ℕ} {u v : Fin M → ℝ} (h : lsfDot u v = 0) :
    cosineDistance u v = 1 := by
  rw [cosineDistance_def, h, zero_div, sub_zero]

theorem cosineSimilarity_le_one {M : ℕ} (u v : Fin M → ℝ) :
    cosineSimilarity u v ≤ 1 := by
  rw [cosineSimilarity_def]
  have hProd : 0 ≤ lsfNorm u * lsfNorm v := mul_nonneg (lsfNorm_nonneg u) (lsfNorm_nonneg v)
  rcases eq_or_lt_of_le hProd with hZero | hPos
  · rw [← hZero, div_zero]
    exact zero_le_one
  · rw [div_le_one hPos]
    exact lsfDot_le_mul_lsfNorm u v

theorem neg_one_le_cosineSimilarity {M : ℕ} (u v : Fin M → ℝ) :
    -1 ≤ cosineSimilarity u v := by
  rw [cosineSimilarity_def]
  have hProd : 0 ≤ lsfNorm u * lsfNorm v := mul_nonneg (lsfNorm_nonneg u) (lsfNorm_nonneg v)
  rcases eq_or_lt_of_le hProd with hZero | hPos
  · rw [← hZero, div_zero]
    linarith
  · rw [le_div_iff₀ hPos, neg_one_mul]
    exact neg_mul_lsfNorm_le_lsfDot u v

/-- Cosine distance is nonnegative for all vectors $\mathbf{u}, \mathbf{v} \in \mathbb{R}^M$. -/
theorem cosineDistance_nonneg {M : ℕ} (u v : Fin M → ℝ) :
    0 ≤ cosineDistance u v := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, sub_nonneg]
  exact cosineSimilarity_le_one u v

theorem cosineSimilarity_nonneg_of_nonneg {M : ℕ} {u v : Fin M → ℝ}
    (hu : ∀ m : Fin M, 0 ≤ u m) (hv : ∀ m : Fin M, 0 ≤ v m) :
    0 ≤ cosineSimilarity u v := by
  rw [cosineSimilarity_def]
  exact div_nonneg (lsfDot_nonneg_of_nonneg hu hv)
    (mul_nonneg (lsfNorm_nonneg u) (lsfNorm_nonneg v))

/-- For componentwise nonnegative feature vectors (such as large-scale fading vectors
$\boldsymbol{\beta}_k, \boldsymbol{\beta}_{k'} \ge 0$), the cosine distance is at most $1$. -/
theorem cosineDistance_le_one_of_nonneg {M : ℕ} {u v : Fin M → ℝ}
    (hu : ∀ m : Fin M, 0 ≤ u m) (hv : ∀ m : Fin M, 0 ≤ v m) :
    cosineDistance u v ≤ 1 := by
  rw [cosineDistance_eq_one_sub_cosineSimilarity, sub_le_self_iff]
  exact cosineSimilarity_nonneg_of_nonneg hu hv

/-- For componentwise nonnegative feature vectors
$\boldsymbol{\beta}_k, \boldsymbol{\beta}_{k'} \ge 0$, the cosine distance
$f_d(\boldsymbol{\beta}_k, \boldsymbol{\beta}_{k'})$ lies in the unit interval $[0, 1]$. -/
theorem cosineDistance_mem_Icc_of_nonneg {M : ℕ} {u v : Fin M → ℝ}
    (hu : ∀ m : Fin M, 0 ≤ u m) (hv : ∀ m : Fin M, 0 ≤ v m) :
    cosineDistance u v ∈ Set.Icc 0 1 :=
  ⟨cosineDistance_nonneg u v, cosineDistance_le_one_of_nonneg hu hv⟩

theorem cosineDistance_le_two {M : ℕ} {u v : Fin M → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    cosineDistance u v ≤ 2 := by
  have hPos : 0 < lsfNorm u * lsfNorm v :=
    mul_pos ((lsfNorm_pos_iff u).mpr hu) ((lsfNorm_pos_iff v).mpr hv)
  have hNeg : -1 ≤ lsfDot u v / (lsfNorm u * lsfNorm v) := by
    rw [le_div_iff₀ hPos, neg_one_mul]
    exact neg_mul_lsfNorm_le_lsfDot u v
  rw [cosineDistance_def]
  linarith

/-- Total large-scale fading channel gain $\sum_{m=1}^M \beta_{mk}$ of user $k$ across all APs,
used by the LSF channel-gain ranking heuristic to select the top $K_{\max}^{\mathrm{c}}$ users for
centralized ZF precoding. -/
def totalChannelGain {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ m : Fin M, β m k

theorem totalChannelGain_def {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K) :
    totalChannelGain β k = ∑ m : Fin M, β m k := by rfl

theorem totalChannelGain_eq_lsfDot_ones {M K : ℕ} (β : Fin M → Fin K → ℝ) (k : Fin K) :
    totalChannelGain β k = lsfDot (lsfFeatureVec β k) (fun _ ↦ 1) := by
  simp [totalChannelGain, lsfDot, lsfFeatureVec]

theorem totalChannelGain_nonneg {M K : ℕ} {β : Fin M → Fin K → ℝ} {k : Fin K}
    (hβ : ∀ m : Fin M, 0 ≤ β m k) :
    0 ≤ totalChannelGain β k :=
  sum_nonneg fun m _ ↦ hβ m

theorem totalChannelGain_pos {M K : ℕ} [NeZero M] {β : Fin M → Fin K → ℝ} {k : Fin K}
    (hβ : ∀ m : Fin M, 0 < β m k) :
    0 < totalChannelGain β k :=
  sum_pos (fun m _ ↦ hβ m) univ_nonempty

/-! ### Fronthaul User-Cardinality Bounds, Operating Regimes, and Fixed-Total-User Analysis -/

/-- Maximum number of users $K_{\max}^{\mathrm{c}} = \mathrm{FH}_{\max} / (\alpha_1 + \alpha_2)$
that can be served under the fully centralized baseline ($K_{\mathrm{d}} = 0$). -/
noncomputable def kMaxCentralized (FHmax α1 α2 : ℝ) : ℝ :=
  FHmax / (α1 + α2)

theorem kMaxCentralized_def (FHmax α1 α2 : ℝ) :
    kMaxCentralized FHmax α1 α2 = FHmax / (α1 + α2) := by rfl

/-- When $K_{\mathrm{d}} = 0$ and $\alpha_1 + \alpha_2 > 0$, the fronthaul constraint holds if and
only if $K_{\mathrm{c}} \le K_{\max}^{\mathrm{c}}$. -/
theorem fronthaulConstraint_zero_right_iff {Kc : ℕ} {α1 α2 FHmax : ℝ} (hα : 0 < α1 + α2) :
    fronthaulConstraint Kc 0 α1 α2 FHmax ↔ (Kc : ℝ) ≤ kMaxCentralized FHmax α1 α2 := by
  rw [fronthaulConstraint_def, kMaxCentralized_def, le_div_iff₀ hα]
  push_cast
  constructor <;> intro h <;> linarith

/-- Maximum number of users $K_{\max}^{\mathrm{d}} = \mathrm{FH}_{\max} / \alpha_1$ that can be
served under the fully distributed baseline ($K_{\mathrm{c}} = 0$) from the fronthaul constraint
alone. -/
noncomputable def kMaxDistributed (FHmax α1 : ℝ) : ℝ :=
  FHmax / α1

theorem kMaxDistributed_def (FHmax α1 : ℝ) :
    kMaxDistributed FHmax α1 = FHmax / α1 := by rfl

/-- When $K_{\mathrm{c}} = 0$ and $\alpha_1 > 0$, the fronthaul constraint holds if and only if
$K_{\mathrm{d}} \le K_{\max}^{\mathrm{d}}$. -/
theorem fronthaulConstraint_zero_left_iff {Kd : ℕ} {α1 α2 FHmax : ℝ} (hα1 : 0 < α1) :
    fronthaulConstraint 0 Kd α1 α2 FHmax ↔ (Kd : ℝ) ≤ kMaxDistributed FHmax α1 := by
  rw [fronthaulConstraint_def, kMaxDistributed_def, le_div_iff₀ hα1]
  push_cast
  constructor <;> intro h <;> linarith

/-- Because centralized precoding requires transporting both data symbols and precoding weights
($\alpha_1 + \alpha_2 > \alpha_1 > 0$), the maximum number of users supported by the distributed
baseline strictly exceeds that of the centralized baseline:
$K_{\max}^{\mathrm{c}} < K_{\max}^{\mathrm{d}}$. -/
theorem kMaxCentralized_lt_kMaxDistributed {FHmax α1 α2 : ℝ}
    (hFH : 0 < FHmax) (hα1 : 0 < α1) (hα2 : 0 < α2) :
    kMaxCentralized FHmax α1 α2 < kMaxDistributed FHmax α1 := by
  rw [kMaxCentralized_def, kMaxDistributed_def]
  exact div_lt_div_of_pos_left hFH hα1 (by linarith)

/-- Increasing the number of antennas $L$ per AP strictly increases the per-user precoding
fronthaul rate coefficient $\alpha_2$. -/
theorem alpha2_strictMono_L {L₁ L₂ Nbits Ngran eCPReff delayPr : ℝ}
    (hBits : 0 < Nbits) (hGran : 0 < Ngran) (hEff : 0 < eCPReff) (hDelay : 0 < delayPr)
    (hL : L₁ < L₂) :
    alpha2 L₁ Nbits Ngran eCPReff delayPr < alpha2 L₂ Nbits Ngran eCPReff delayPr := by
  rw [alpha2_def, alpha2_def]
  have hDenom : 0 < eCPReff * delayPr := mul_pos hEff hDelay
  refine div_lt_div_of_pos_right ?_ hDenom
  have hFactor : 0 < 2 * Nbits * Ngran := by positivity
  nlinarith

/-- Increasing the precoding fronthaul rate coefficient $\alpha_2$ strictly reduces the maximum
number of centrally served users $K_{\max}^{\mathrm{c}}$. -/
theorem kMaxCentralized_strictAnti_alpha2 {FHmax α1 α2₁ α2₂ : ℝ}
    (hFH : 0 < FHmax) (hα1 : 0 < α1) (hα2₁ : 0 < α2₁) (hα2 : α2₁ < α2₂) :
    kMaxCentralized FHmax α1 α2₂ < kMaxCentralized FHmax α1 α2₁ := by
  rw [kMaxCentralized_def, kMaxCentralized_def]
  exact div_lt_div_of_pos_left hFH (by linarith) (by linarith)

/-- Antenna-count fronthaul trade-off: increasing the per-AP antenna count $L_1 < L_2$ strictly
reduces the maximum number of centrally served users $K_{\max}^{\mathrm{c}}$. -/
theorem kMaxCentralized_strictAnti_L {FHmax α1 L₁ L₂ Nbits Ngran eCPReff delayPr : ℝ}
    (hFH : 0 < FHmax) (hα1 : 0 < α1) (hL₁ : 0 < L₁) (hBits : 0 < Nbits) (hGran : 0 < Ngran)
    (hEff : 0 < eCPReff) (hDelay : 0 < delayPr) (hL : L₁ < L₂) :
    kMaxCentralized FHmax α1 (alpha2 L₂ Nbits Ngran eCPReff delayPr) <
      kMaxCentralized FHmax α1 (alpha2 L₁ Nbits Ngran eCPReff delayPr) :=
  kMaxCentralized_strictAnti_alpha2 hFH hα1 (alpha2_pos hL₁ hBits hGran hEff hDelay)
    (alpha2_strictMono_L hBits hGran hEff hDelay hL)

/-- Exact upper bound
$K_{\max}^{\mathrm{c}} = (\mathrm{FH}_{\max} - K\alpha_1) / \alpha_2$
on the number of centralized users when the total number of served users is fixed at
$K_{\mathrm{c}} + K_{\mathrm{d}} = K$. -/
noncomputable def kMaxCentralizedFixedTotal (FHmax : ℝ) (K : ℕ) (α1 α2 : ℝ) : ℝ :=
  (FHmax - (K : ℝ) * α1) / α2

theorem kMaxCentralizedFixedTotal_def (FHmax : ℝ) (K : ℕ) (α1 α2 : ℝ) :
    kMaxCentralizedFixedTotal FHmax K α1 α2 = (FHmax - (K : ℝ) * α1) / α2 := by rfl

/-- Swapped expression $(\mathrm{FH}_{\max} - K\alpha_2) / \alpha_1$ printed in the text for
$K_{\max}^{\mathrm{c}}$ under fixed total served users $K_{\mathrm{c}} + K_{\mathrm{d}} = K$. -/
noncomputable def kMaxCentralizedPaperPrinted (FHmax : ℝ) (K : ℕ) (α1 α2 : ℝ) : ℝ :=
  (FHmax - (K : ℝ) * α2) / α1

theorem kMaxCentralizedPaperPrinted_def (FHmax : ℝ) (K : ℕ) (α1 α2 : ℝ) :
    kMaxCentralizedPaperPrinted FHmax K α1 α2 = (FHmax - (K : ℝ) * α2) / α1 := by rfl

/-- When the total number of served users is fixed at $K_{\mathrm{c}} + K_{\mathrm{d}} = K$ and
$\alpha_2 > 0$, the fronthaul constraint
$K_{\mathrm{c}}\alpha_2 + (K_{\mathrm{c}} + K_{\mathrm{d}})\alpha_1 \le \mathrm{FH}_{\max}$ holds
if and only if $K_{\mathrm{c}} \le (\mathrm{FH}_{\max} - K\alpha_1) / \alpha_2$. -/
theorem fronthaulConstraint_of_add_eq_iff {Kc Kd K : ℕ} {α1 α2 FHmax : ℝ}
    (hK : Kc + Kd = K) (hα2 : 0 < α2) :
    fronthaulConstraint Kc Kd α1 α2 FHmax ↔
      (Kc : ℝ) ≤ kMaxCentralizedFixedTotal FHmax K α1 α2 := by
  have hKCast : (Kc : ℝ) + (Kd : ℝ) = (K : ℝ) := by exact_mod_cast hK
  rw [fronthaulConstraint_def, kMaxCentralizedFixedTotal_def, le_div_iff₀ hα2, hKCast]
  constructor <;> intro h <;> linarith

/-- Under fixed total served users $K_{\mathrm{c}} + K_{\mathrm{d}} = K$ and $\alpha_2 > 0$, the
centralized user limit satisfies $K_{\max}^{\mathrm{c}} \le 0$ ("Distributed only" regime) if and
only if $\mathrm{FH}_{\max} \le K\alpha_1$. -/
theorem kMaxCentralizedFixedTotal_le_zero_iff {FHmax : ℝ} {K : ℕ} {α1 α2 : ℝ} (hα2 : 0 < α2) :
    kMaxCentralizedFixedTotal FHmax K α1 α2 ≤ 0 ↔ FHmax ≤ (K : ℝ) * α1 := by
  rw [kMaxCentralizedFixedTotal_def, div_le_iff₀ hα2, zero_mul, sub_nonpos]

/-- Under fixed total served users $K_{\mathrm{c}} + K_{\mathrm{d}} = K$ and $\alpha_2 > 0$, the
centralized user limit satisfies $0 < K_{\max}^{\mathrm{c}} < K$ ("Hybrid enabled" regime) if and
only if $K\alpha_1 < \mathrm{FH}_{\max} < K(\alpha_1 + \alpha_2)$. -/
theorem kMaxCentralizedFixedTotal_mem_Ioo_iff {FHmax : ℝ} {K : ℕ} {α1 α2 : ℝ} (hα2 : 0 < α2) :
    0 < kMaxCentralizedFixedTotal FHmax K α1 α2 ∧
        kMaxCentralizedFixedTotal FHmax K α1 α2 < (K : ℝ) ↔
      (K : ℝ) * α1 < FHmax ∧ FHmax < (K : ℝ) * (α1 + α2) := by
  rw [kMaxCentralizedFixedTotal_def, div_pos_iff_of_pos_right hα2, div_lt_iff₀ hα2]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- Under fixed total served users $K_{\mathrm{c}} + K_{\mathrm{d}} = K$ and $\alpha_2 > 0$, the
centralized user limit satisfies $K \le K_{\max}^{\mathrm{c}}$ ("Centralized dominates" regime,
where all $K$ users can be served centrally) if and only if
$K(\alpha_1 + \alpha_2) \le \mathrm{FH}_{\max}$. -/
theorem le_kMaxCentralizedFixedTotal_iff {FHmax : ℝ} {K : ℕ} {α1 α2 : ℝ} (hα2 : 0 < α2) :
    (K : ℝ) ≤ kMaxCentralizedFixedTotal FHmax K α1 α2 ↔
      (K : ℝ) * (α1 + α2) ≤ FHmax := by
  rw [kMaxCentralizedFixedTotal_def, le_div_iff₀ hα2]
  constructor <;> intro h <;> linarith

/-- Complete characterization of the three fronthaul capacity regimes for fixed total served users
$K_{\mathrm{c}} + K_{\mathrm{d}} = K$:
1. Distributed-only regime ($K_{\max}^{\mathrm{c}} \le 0 \leftrightarrow
   \mathrm{FH}_{\max} \le K\alpha_1$),
2. Hybrid-enabled regime ($0 < K_{\max}^{\mathrm{c}} < K \leftrightarrow
   K\alpha_1 < \mathrm{FH}_{\max} < K(\alpha_1 + \alpha_2)$),
3. Centralized-dominated regime ($K \le K_{\max}^{\mathrm{c}} \leftrightarrow
   K(\alpha_1 + \alpha_2) \le \mathrm{FH}_{\max}$). -/
theorem fig3_three_regimes {FHmax : ℝ} {K : ℕ} {α1 α2 : ℝ} (hα2 : 0 < α2) :
    (kMaxCentralizedFixedTotal FHmax K α1 α2 ≤ 0 ↔ FHmax ≤ (K : ℝ) * α1) ∧
      (0 < kMaxCentralizedFixedTotal FHmax K α1 α2 ∧
          kMaxCentralizedFixedTotal FHmax K α1 α2 < (K : ℝ) ↔
        (K : ℝ) * α1 < FHmax ∧ FHmax < (K : ℝ) * (α1 + α2)) ∧
      ((K : ℝ) ≤ kMaxCentralizedFixedTotal FHmax K α1 α2 ↔
        (K : ℝ) * (α1 + α2) ≤ FHmax) :=
  ⟨kMaxCentralizedFixedTotal_le_zero_iff hα2,
    kMaxCentralizedFixedTotal_mem_Ioo_iff hα2,
    le_kMaxCentralizedFixedTotal_iff hα2⟩

theorem kMaxCentralizedFixedTotal_eq_paperPrinted_of_alpha1_eq_alpha2
    (FHmax : ℝ) (K : ℕ) {α1 α2 : ℝ} (hEq : α1 = α2) :
    kMaxCentralizedFixedTotal FHmax K α1 α2 = kMaxCentralizedPaperPrinted FHmax K α1 α2 := by
  rw [kMaxCentralizedFixedTotal_def, kMaxCentralizedPaperPrinted_def, hEq]

/-- For $\alpha_1 > 0$ and $\alpha_2 > 0$, the exact fixed-total-user bound
$(\mathrm{FH}_{\max} - K\alpha_1)/\alpha_2$ equals the printed formula
$(\mathrm{FH}_{\max} - K\alpha_2)/\alpha_1$ if and only if either $\alpha_1 = \alpha_2$ or
$\mathrm{FH}_{\max} = K(\alpha_1 + \alpha_2)$ (at which both formulas evaluate to $K$). -/
theorem kMaxCentralizedFixedTotal_eq_paperPrinted_iff_or {FHmax : ℝ} {K : ℕ} {α1 α2 : ℝ}
    (hα1 : 0 < α1) (hα2 : 0 < α2) :
    kMaxCentralizedFixedTotal FHmax K α1 α2 = kMaxCentralizedPaperPrinted FHmax K α1 α2 ↔
      α1 = α2 ∨ FHmax = (K : ℝ) * (α1 + α2) := by
  rw [kMaxCentralizedFixedTotal_def, kMaxCentralizedPaperPrinted_def,
    div_eq_div_iff (ne_of_gt hα2) (ne_of_gt hα1)]
  have hFactor :
      (FHmax - (K : ℝ) * α1) * α1 - (FHmax - (K : ℝ) * α2) * α2 =
        (α1 - α2) * (FHmax - (K : ℝ) * (α1 + α2)) := by ring
  rw [← sub_eq_zero, hFactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Away from the upper regime boundary $\mathrm{FH}_{\max} = K(\alpha_1 + \alpha_2)$, the exact
fixed-total-user bound $(\mathrm{FH}_{\max} - K\alpha_1)/\alpha_2$ coincides with the printed
expression $(\mathrm{FH}_{\max} - K\alpha_2)/\alpha_1$ if and only if $\alpha_1 = \alpha_2$. -/
theorem kMaxCentralizedFixedTotal_eq_paperPrinted_iff {FHmax : ℝ} {K : ℕ} {α1 α2 : ℝ}
    (hα1 : 0 < α1) (hα2 : 0 < α2) (hFH : FHmax ≠ (K : ℝ) * (α1 + α2)) :
    kMaxCentralizedFixedTotal FHmax K α1 α2 = kMaxCentralizedPaperPrinted FHmax K α1 α2 ↔
      α1 = α2 := by
  rw [kMaxCentralizedFixedTotal_eq_paperPrinted_iff_or hα1 hα2]
  exact or_iff_left hFH

private theorem logb_two_32 : Real.logb 2 32 = 5 := by
  have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog2 : Real.logb 2 2 = 1 :=
    div_self (ne_of_gt (Real.log_pos (by norm_num)))
  rw [h32, Real.logb_pow, hlog2]
  norm_num

private theorem logb_two_64 : Real.logb 2 64 = 6 := by
  have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
  have hlog2 : Real.logb 2 2 = 1 :=
    div_self (ne_of_gt (Real.log_pos (by norm_num)))
  rw [h64, Real.logb_pow, hlog2]
  norm_num

/-- Under the third simulation figure's parameter choices ($L = 21, M_{\mathrm{order}} = 32,
N_{\mathrm{subcarrier}} = 3264, N_{\mathrm{OFDM}} = 14, N_{\mathrm{bits}} = 16,
N_{\mathrm{Gran}} = 136, \mathrm{eCPR}_{\mathrm{eff}} = 0.85,
\mathrm{delay}_{\mathrm{data}} = 5 \times 10^{-4}$, and
$\mathrm{delay}_{\mathrm{pr}} = 2 \times 10^{-4}$), both fronthaul rate coefficients equal
$537.6 \times 10^6$ bit/s ($0.5376$ Gbps), the two regime boundaries for $K = 20$ users occur at
$20\alpha_1 = 10.752$ Gbps and $20(\alpha_1 + \alpha_2) = 21.504$ Gbps, and
`kMaxCentralizedFixedTotal` coincides identically with `kMaxCentralizedPaperPrinted`. -/
theorem fig3_parameters_alpha1_eq_alpha2 :
    let α1 := alpha1 32 3264 14 (85 / 100) (5 / 10000)
    let α2 := alpha2 21 16 136 (85 / 100) (2 / 10000)
    α1 = 537600000 ∧
      α2 = 537600000 ∧
      α1 = α2 ∧
      (20 : ℝ) * α1 = 10752000000 ∧
      (20 : ℝ) * (α1 + α2) = 21504000000 ∧
      ∀ (FHmax : ℝ) (K : ℕ),
        kMaxCentralizedFixedTotal FHmax K α1 α2 =
          kMaxCentralizedPaperPrinted FHmax K α1 α2 := by
  dsimp only
  have hα1 : alpha1 32 3264 14 (85 / 100) (5 / 10000) = 537600000 := by
    rw [alpha1_def, logb_two_32]
    norm_num
  have hα2 : alpha2 21 16 136 (85 / 100) (2 / 10000) = 537600000 := by
    rw [alpha2_def]
    norm_num
  have hEq :
      alpha1 32 3264 14 (85 / 100) (5 / 10000) =
        alpha2 21 16 136 (85 / 100) (2 / 10000) := by
    rw [hα1, hα2]
  refine ⟨hα1, hα2, hEq, by rw [hα1]; norm_num, by rw [hα1, hα2]; norm_num, ?_⟩
  intro FHmax K
  exact kMaxCentralizedFixedTotal_eq_paperPrinted_of_alpha1_eq_alpha2 FHmax K hEq

/-- Under the baseline numerical parameters ($K = 20, L = 14, M_{\mathrm{order}} = 64,
N_{\mathrm{subcarrier}} = 3264, N_{\mathrm{OFDM}} = 14, N_{\mathrm{bits}} = 16,
N_{\mathrm{Gran}} = 136, \mathrm{eCPR}_{\mathrm{eff}} = 0.85,
\mathrm{delay}_{\mathrm{data}} = 5 \times 10^{-4}$, and
$\mathrm{delay}_{\mathrm{pr}} = 2 \times 10^{-4}$), we have
$\alpha_1 = 645.12 \times 10^6$ bit/s and $\alpha_2 = 358.4 \times 10^6$ bit/s. At
$\mathrm{FH}_{\max} = 9$ Gbps, the maximum integer number of distributed users supported by the
fronthaul link is $K_{\mathrm{d}} = 13 = L - 1$, matching the local zero-forcing antenna limit. -/
theorem fig1_distributed_saturation_9gbps :
    let α1 := alpha1 64 3264 14 (85 / 100) (5 / 10000)
    let α2 := alpha2 14 16 136 (85 / 100) (2 / 10000)
    α1 = 645120000 ∧
      α2 = 358400000 ∧
      fronthaulConstraint 0 13 α1 α2 (9 * 10 ^ 9) ∧
      ¬ fronthaulConstraint 0 14 α1 α2 (9 * 10 ^ 9) := by
  dsimp only
  have hα1 : alpha1 64 3264 14 (85 / 100) (5 / 10000) = 645120000 := by
    rw [alpha1_def, logb_two_64]
    norm_num
  have hα2 : alpha2 14 16 136 (85 / 100) (2 / 10000) = 358400000 := by
    rw [alpha2_def]
    norm_num
  refine ⟨hα1, hα2, ?_, ?_⟩
  · rw [fronthaulConstraint_def, hα1, hα2]
    norm_num
  · rw [fronthaulConstraint_def, hα1, hα2]
    norm_num

/-- Counterexample demonstrating that under the baseline numerical parameters
($K = 20, L = 14, M_{\mathrm{order}} = 64, N_{\mathrm{subcarrier}} = 3264, N_{\mathrm{OFDM}} = 14,
N_{\mathrm{bits}} = 16, N_{\mathrm{Gran}} = 136, \mathrm{eCPR}_{\mathrm{eff}} = 0.85,
\mathrm{delay}_{\mathrm{data}} = 5 \times 10^{-4}$, and
$\mathrm{delay}_{\mathrm{pr}} = 2 \times 10^{-4}$) with $\mathrm{FH}_{\max} = 14$ Gbps, the user
split $K_{\mathrm{c}} = 10, K_{\mathrm{d}} = 10$ satisfies $K_{\mathrm{c}} + K_{\mathrm{d}} = 20$,
the local ZF degree-of-freedom condition $K_{\mathrm{d}} \le L - 1 = 13$, and the printed bound
$K_{\mathrm{c}} \le (\mathrm{FH}_{\max} - K\alpha_2)/\alpha_1 = 1525/144 \approx 10.5903$, yet
violates the per-AP fronthaul capacity constraint
($10\alpha_2 + 20\alpha_1 = 16.4864\text{ Gbps} > 14\text{ Gbps}$). -/
theorem kMaxCentralizedPaperPrinted_counterexample :
    let α1 := alpha1 64 3264 14 (85 / 100) (5 / 10000)
    let α2 := alpha2 14 16 136 (85 / 100) (2 / 10000)
    let FHmax : ℝ := 14 * 10 ^ 9
    let Kc : ℕ := 10
    let Kd : ℕ := 10
    Kc + Kd = 20 ∧
      Kd ≤ 14 - 1 ∧
      kMaxCentralizedPaperPrinted FHmax 20 α1 α2 = 1525 / 144 ∧
      (Kc : ℝ) ≤ kMaxCentralizedPaperPrinted FHmax 20 α1 α2 ∧
      ¬ fronthaulConstraint Kc Kd α1 α2 FHmax ∧
      kMaxCentralizedFixedTotal FHmax 20 α1 α2 = 49 / 16 := by
  dsimp only
  have hα1 : alpha1 64 3264 14 (85 / 100) (5 / 10000) = 645120000 := by
    rw [alpha1_def, logb_two_64]
    norm_num
  have hα2 : alpha2 14 16 136 (85 / 100) (2 / 10000) = 358400000 := by
    rw [alpha2_def]
    norm_num
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [kMaxCentralizedPaperPrinted_def, hα1, hα2]
    norm_num
  · rw [kMaxCentralizedPaperPrinted_def, hα1, hα2]
    norm_num
  · rw [fronthaulConstraint_def, hα1, hα2]
    norm_num
  · rw [kMaxCentralizedFixedTotal_def, hα1, hα2]
    norm_num

attribute [nolint defsWithUnderscore]
  apTransmitPower apPowerConstraint qosConstraints IsUserPartition JointProblemFeasible
  lsfFeatureVec lsfDot lsfNorm cosineSimilarity cosineDistance totalChannelGain
  kMaxCentralized kMaxDistributed kMaxCentralizedFixedTotal kMaxCentralizedPaperPrinted

end Papers.arxiv_2510_12406
