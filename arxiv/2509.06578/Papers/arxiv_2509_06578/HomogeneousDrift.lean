module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Papers.arxiv_2509_06578.HeuristicDefs

/-!
# Homogeneous Fluid Indices, Exhaustive Service, and Switch-Potential Foundations

Homogeneous network parameters, closed-form sequence fluid indices, exhaustive service at
non-empty demand points (Property (i)), workload drift identities, and multi-scale switch-potential
definitions and bounds for the $K$-stop heuristic (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.IsHomogeneous`: homogeneous arrival rates, service
  rates, and holding costs across all demand points $i \in D$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.homogeneous_kStop_serves_nonempty`: exhaustive
  service Property (i) of the $K$-stop policy at non-empty demand points on any connected network.
* `Papers.arxiv_2509_06578.SchedulingNetwork.homWorkload`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.exists_scale_gap`: homogeneous workload drift and
  multi-scale pigeonhole separation for fluid-block Lyapunov analysis.

## Source correspondence

* Section 3.2 and Appendix E (`\label{App_homsystem}`, Property (i)
  and fluid index geometry) of `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open SimpleGraph

section HomogeneousFluid

variable {V : Type*} [Fintype V]

/-- Homogeneity of job types across all demand points $i, j \in D$: identical arrival rates
$\lambda_i = \lambda_j$, service rates $\mu_i = \mu_j$, and holding cost rates $c_i = c_j$
(Theorem 3.5). -/
def SchedulingNetwork.IsHomogeneous (P : SchedulingNetwork V) : Prop :=
  (∀ i j : P.DemandPoint, P.lam i = P.lam j) ∧
  (∀ i j : P.DemandPoint, P.mu i = P.mu j) ∧
  (∀ i j : P.DemandPoint, P.cost i = P.cost j)

@[simp]
lemma SchedulingNetwork.isHomogeneous_iff (P : SchedulingNetwork V) :
    P.IsHomogeneous ↔ (∀ i j : P.DemandPoint, P.lam i = P.lam j) ∧
      (∀ i j : P.DemandPoint, P.mu i = P.mu j) ∧
      (∀ i j : P.DemandPoint, P.cost i = P.cost j) := by rfl

/-- Canonical reference demand point chosen from the non-empty set $D$. -/
noncomputable def SchedulingNetwork.defaultDemandPoint (P : SchedulingNetwork V) : P.DemandPoint :=
  ⟨P.demandPoints_nonempty.choose, P.demandPoints_nonempty.choose_spec⟩

/-- Common arrival rate $\lambda$ at the reference demand point of `P`. -/
noncomputable def SchedulingNetwork.homLam (P : SchedulingNetwork V) : ℝ :=
  P.lam P.defaultDemandPoint

/-- Common service rate $\mu$ at the reference demand point of `P`. -/
noncomputable def SchedulingNetwork.homMu (P : SchedulingNetwork V) : ℝ := P.mu P.defaultDemandPoint

/-- Common holding cost rate $c$ at the reference demand point of `P`. -/
noncomputable def SchedulingNetwork.homCost (P : SchedulingNetwork V) : ℝ :=
  P.cost P.defaultDemandPoint

lemma SchedulingNetwork.homLam_pos (P : SchedulingNetwork V) : 0 < P.homLam := P.lam_pos _
lemma SchedulingNetwork.homMu_pos (P : SchedulingNetwork V) : 0 < P.homMu := P.mu_pos _
lemma SchedulingNetwork.homCost_pos (P : SchedulingNetwork V) : 0 < P.homCost := P.cost_pos _

lemma SchedulingNetwork.IsHomogeneous.lam_eq {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (i : P.DemandPoint) : P.lam i = P.homLam := hhom.1 i P.defaultDemandPoint

lemma SchedulingNetwork.IsHomogeneous.mu_eq {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (i : P.DemandPoint) : P.mu i = P.homMu := hhom.2.1 i P.defaultDemandPoint

lemma SchedulingNetwork.IsHomogeneous.cost_eq {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (i : P.DemandPoint) : P.cost i = P.homCost := hhom.2.2 i P.defaultDemandPoint

lemma SchedulingNetwork.card_demandPoint (P : SchedulingNetwork V) :
    Fintype.card P.DemandPoint = P.numDemandPoints :=
  (Fintype.card_coe P.demandPoints).trans P.numDemandPoints_def.symm

lemma SchedulingNetwork.IsHomogeneous.trafficIntensity_eq {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) :
    P.trafficIntensity = (P.numDemandPoints : ℝ) * (P.homLam / P.homMu) := by
  rw [P.trafficIntensity_def, P.numDemandPoints_def]; simp [hhom.lam_eq, hhom.mu_eq]

lemma SchedulingNetwork.IsHomogeneous.holdingCostFn_eq {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (x : State P) :
    P.holdingCostFn x = P.homCost * ∑ i : P.DemandPoint, (x.queue i : ℝ) := by
  rw [P.holdingCostFn_def]; simp [hhom.cost_eq, ← Finset.mul_sum]

lemma SchedulingNetwork.IsHomogeneous.homLam_lt_homMu {P : SchedulingNetwork V}
    (_hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) :
    P.homLam < P.homMu := hsub P.defaultDemandPoint

/-- Homogeneous fluid amplification factor $q = \frac{\mu}{\mu - \lambda}$. -/
noncomputable def SchedulingNetwork.homRatio (P : SchedulingNetwork V) : ℝ :=
  P.homMu / (P.homMu - P.homLam)

lemma SchedulingNetwork.homRatio_def (P : SchedulingNetwork V) :
    P.homRatio = P.homMu / (P.homMu - P.homLam) := by rfl

lemma SchedulingNetwork.one_lt_homRatio {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) :
    1 < P.homRatio := by rw [P.homRatio_def, one_lt_div (sub_pos.mpr hlt)]; linarith [P.homLam_pos]

lemma SchedulingNetwork.homRatio_pos {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) :
    0 < P.homRatio := lt_trans zero_lt_one (P.one_lt_homRatio hlt)

/-- Queue length $x_{s_{k+1}}$ at the $(k+1)$-th stop of `s` ($0$ for $k \ge |s|$). -/
def SchedulingNetwork.seqStopQueue (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (k : ℕ) : ℕ :=
  if hk : k < s.length then x.queue s[k] else 0

lemma SchedulingNetwork.seqStopQueue_of_lt (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) {k : ℕ} (hk : k < s.length) :
    P.seqStopQueue x s k = x.queue s[k] := by simp [SchedulingNetwork.seqStopQueue, hk]

/-- Cumulative fluid switching time $W_{\mathrm{sw}}(\mathbf{x}, s)$ along sequence `s`. -/
noncomputable def SchedulingNetwork.seqSwitchTime (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) : ℝ := ∑ k ∈ Finset.range s.length, P.stepSwitchTime x s k

lemma SchedulingNetwork.seqSwitchTime_def (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) :
    P.seqSwitchTime x s = ∑ k ∈ Finset.range s.length, P.stepSwitchTime x s k := by rfl

/-- Amplified fluid switching-time contribution to homogeneous `seqTotalTime`. -/
noncomputable def SchedulingNetwork.homSwitchAmp (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) : ℝ :=
  ∑ k ∈ Finset.range s.length, P.homRatio ^ (s.length - k) * P.stepSwitchTime x s k

lemma SchedulingNetwork.homSwitchAmp_def (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) : P.homSwitchAmp x s =
      ∑ k ∈ Finset.range s.length, P.homRatio ^ (s.length - k) * P.stepSwitchTime x s k := by rfl

/-- Amplified initial-queue contribution to homogeneous `seqTotalTime`. -/
noncomputable def SchedulingNetwork.homQueueTerm (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) : ℝ := ∑ k ∈ Finset.range s.length,
  P.homRatio ^ (s.length - 1 - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam))

lemma SchedulingNetwork.homQueueTerm_def (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) : P.homQueueTerm x s = ∑ k ∈ Finset.range s.length,
      P.homRatio ^ (s.length - 1 - k) *
        ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam)) := by rfl

private lemma prefixElapsed_hom_eq {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint) (t : ℝ) :
    ∀ {j : ℕ}, j ≤ s.length →
      t + (∑ k ∈ Finset.range j, (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)) =
        P.homRatio ^ j * t + (∑ k ∈ Finset.range j, P.homRatio ^ (j - k) * P.stepSwitchTime x s k) +
          ∑ k ∈ Finset.range j,
            P.homRatio ^ (j - 1 - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam))
  | 0, _ => by simp
  | j + 1, hj => by
    have hjlt : j < s.length := hj
    have hne : P.homMu - P.homLam ≠ 0 := ne_of_gt (sub_pos.mpr (hhom.homLam_lt_homMu hsub))
    rw [Finset.sum_range_succ, ← add_assoc, P.fluidServiceTime_of_lt x s t hjlt, hhom.lam_eq,
      hhom.mu_eq, prefixElapsed_hom_eq hhom hsub x s t (le_of_lt hjlt),
      ← P.seqStopQueue_of_lt x s hjlt]
    set E := P.homRatio ^ j * t +
      (∑ k ∈ Finset.range j, P.homRatio ^ (j - k) * P.stepSwitchTime x s k) + ∑ k ∈ Finset.range j,
        P.homRatio ^ (j - 1 - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam))
    have hstep : E + (P.stepSwitchTime x s j + ((P.seqStopQueue x s j : ℝ) +
          P.homLam * (E + P.stepSwitchTime x s j)) / (P.homMu - P.homLam)) =
        P.homRatio * (E + P.stepSwitchTime x s j) +
          (P.seqStopQueue x s j : ℝ) / (P.homMu - P.homLam) := by
      rw [P.homRatio_def]; field_simp [hne]; ring
    have hsw : P.homRatio * (∑ k ∈ Finset.range j, P.homRatio ^ (j - k) * P.stepSwitchTime x s k) +
          P.homRatio * P.stepSwitchTime x s j =
        ∑ k ∈ Finset.range (j + 1), P.homRatio ^ (j + 1 - k) * P.stepSwitchTime x s k := by
      rw [Finset.sum_range_succ, show j + 1 - j = 1 by omega, pow_one, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk; rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ']; ring
    have hq : P.homRatio * (∑ k ∈ Finset.range j,
            P.homRatio ^ (j - 1 - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam))) +
          (P.seqStopQueue x s j : ℝ) / (P.homMu - P.homLam) = ∑ k ∈ Finset.range (j + 1),
          P.homRatio ^ (j - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk; rw [show j - k = (j - 1 - k) + 1 by omega, pow_succ']; ring
    rw [hstep]; dsimp [E]; rw [← hsw, ← hq, pow_succ']; ring

/-- Closed-form decomposition of `seqTotalTime` in a homogeneous system with $\lambda < \mu$. -/
lemma SchedulingNetwork.IsHomogeneous.seqTotalTime_eq {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : P.seqTotalTime x s t =
      P.homRatio ^ s.length * t + P.homSwitchAmp x s + P.homQueueTerm x s := by
  rw [P.seqTotalTime_def, prefixElapsed_hom_eq hhom hsub x s t le_rfl,
    P.homSwitchAmp_def, P.homQueueTerm_def]

lemma SchedulingNetwork.IsHomogeneous.seqTotalTime_zero_eq {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P)
    (s : List P.DemandPoint) : P.seqTotalTime x s 0 = P.homSwitchAmp x s + P.homQueueTerm x s := by
  rw [hhom.seqTotalTime_eq hsub x s 0]; ring

lemma SchedulingNetwork.IsHomogeneous.seqTotalTime_eq_add_zero {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) :
    P.seqTotalTime x s t = P.homRatio ^ s.length * t + P.seqTotalTime x s 0 := by
  rw [hhom.seqTotalTime_eq hsub x s t, hhom.seqTotalTime_zero_eq hsub x s]; ring

lemma SchedulingNetwork.IsHomogeneous.sum_fluidReward_eq {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (x : State P) (s : List P.DemandPoint) (t : ℝ) {j : ℕ}
    (hj : j ≤ s.length) : ∑ k ∈ Finset.range j, P.fluidReward x s t k =
      P.homCost * P.homMu * ∑ k ∈ Finset.range j, P.fluidServiceTime x s t k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [P.fluidReward_of_lt x s t (lt_of_lt_of_le (Finset.mem_range.mp hk) hj),
    hhom.cost_eq, hhom.mu_eq]

lemma SchedulingNetwork.sum_fluidServiceTime_eq_seqTotalTime_sub (P : SchedulingNetwork V)
    (x : State P) (s : List P.DemandPoint) (t : ℝ) :
    ∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k =
      P.seqTotalTime x s t - t - P.seqSwitchTime x s := by
  rw [P.seqTotalTime_def, P.seqSwitchTime_def, Finset.sum_add_distrib]; ring

lemma SchedulingNetwork.IsHomogeneous.seqAvgReward_eq {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (x : State P) (s : List P.DemandPoint) (t : ℝ)
    (hne : P.seqTotalTime x s t ≠ 0) : P.seqAvgReward x s t =
      P.homCost * P.homMu * (1 - (t + P.seqSwitchTime x s) / P.seqTotalTime x s t) := by
  rw [P.seqAvgReward_def, ← P.seqTotalTime_def, hhom.sum_fluidReward_eq x s t le_rfl,
    P.sum_fluidServiceTime_eq_seqTotalTime_sub]; field_simp [hne]; ring

lemma SchedulingNetwork.dist_pos_of_ne (P : SchedulingNetwork V) {u w : V} (hne : u ≠ w) :
    1 ≤ P.graph.dist u w := by
  obtain ⟨p, hp⟩ := P.connected.exists_walk_length_eq_dist u w
  cases p with | nil => exact absurd rfl hne | cons _ _ => simp only [Walk.length_cons] at hp; omega

lemma SchedulingNetwork.head_ne_loc_of_mem_candidateSeqs (P : SchedulingNetwork V)
    {K : ℕ} {x : State P} {s : List P.DemandPoint} (hs : s ∈ P.candidateSeqs K x)
    (h0 : 0 < s.length) : (s[0] : V) ≠ x.loc := by
  rcases P.mem_candidateSeqs_iff.mp hs with ⟨_, _, _, hhead⟩
  cases s with | nil => cases h0 | cons a _ => exact hhead a rfl

lemma SchedulingNetwork.stepSwitchTime_zero_ge_of_mem_candidateSeqs (P : SchedulingNetwork V)
    {K : ℕ} {x : State P} {s : List P.DemandPoint} (hs : s ∈ P.candidateSeqs K x) :
    1 / P.switchRate ≤ P.stepSwitchTime x s 0 := by
  rcases P.mem_candidateSeqs_iff.mp hs with ⟨hs1, _, _, _⟩
  rw [P.stepSwitchTime_of_lt x s hs1, seqPrevNode_zero]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast P.dist_pos_of_ne (P.head_ne_loc_of_mem_candidateSeqs hs hs1).symm)
    P.switchRate_pos.le

lemma SchedulingNetwork.seqSwitchTime_ge_of_mem_candidateSeqs (P : SchedulingNetwork V)
    {K : ℕ} {x : State P} {s : List P.DemandPoint} (hs : s ∈ P.candidateSeqs K x) :
    1 / P.switchRate ≤ P.seqSwitchTime x s := by
  rcases P.mem_candidateSeqs_iff.mp hs with ⟨hs1, _, _, _⟩; rw [P.seqSwitchTime_def]
  exact le_trans (P.stepSwitchTime_zero_ge_of_mem_candidateSeqs hs)
    (Finset.single_le_sum (fun k _ ↦ P.stepSwitchTime_nonneg x s k) (Finset.mem_range.mpr hs1))

private lemma fluidServiceTime_nonneg {P : SchedulingNetwork V}
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    {t : ℝ} (ht : 0 ≤ t) : ∀ j : ℕ, 0 ≤ P.fluidServiceTime x s t j := fun j ↦ by
  induction j using Nat.strong_induction_on with | ind j ih =>
    by_cases hj : j < s.length
    · rw [P.fluidServiceTime_of_lt x s t hj]
      exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (P.lam_pos _).le (add_nonneg
        (add_nonneg ht (Finset.sum_nonneg fun k hk ↦ add_nonneg (P.stepSwitchTime_nonneg x s k)
          (ih k (Finset.mem_range.mp hk)))) (P.stepSwitchTime_nonneg x s j))))
        (sub_pos.mpr (hsub _)).le
    · rw [P.fluidServiceTime_of_ge x s t (not_lt.mp hj)]

lemma SchedulingNetwork.fluidServiceTime_zero_pos_of_mem_candidateSeqs {P : SchedulingNetwork V}
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {K : ℕ} {x : State P}
    {s : List P.DemandPoint} (hs : s ∈ P.candidateSeqs K x) : 0 < P.fluidServiceTime x s 0 0 := by
  rcases P.mem_candidateSeqs_iff.mp hs with ⟨hs1, _, _, _⟩
  rw [P.fluidServiceTime_of_lt x s 0 hs1]; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (P.lam_pos _)
    (lt_of_lt_of_le (div_pos zero_lt_one P.switchRate_pos)
      (by simpa using P.stepSwitchTime_zero_ge_of_mem_candidateSeqs hs)))) (sub_pos.mpr (hsub _))

lemma SchedulingNetwork.seqTotalTime_zero_pos_of_mem_candidateSeqs {P : SchedulingNetwork V}
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {K : ℕ} {x : State P}
    {s : List P.DemandPoint} (hs : s ∈ P.candidateSeqs K x) : 0 < P.seqTotalTime x s 0 := by
  rcases P.mem_candidateSeqs_iff.mp hs with ⟨hs1, _, _, _⟩; rw [P.seqTotalTime_def, zero_add]
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (P.stepSwitchTime_nonneg x s 0)
      (P.fluidServiceTime_zero_pos_of_mem_candidateSeqs hsub hs))
    (Finset.single_le_sum (fun k _ ↦ add_nonneg (P.stepSwitchTime_nonneg x s k)
      (fluidServiceTime_nonneg hsub x s le_rfl k)) (Finset.mem_range.mpr hs1))

lemma SchedulingNetwork.IsHomogeneous.deriv_seqAvgReward_zero {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P)
    (s : List P.DemandPoint) (hB : 0 < P.seqTotalTime x s 0) :
    deriv (P.seqAvgReward x s) 0 = P.homCost * P.homMu *
      (P.homRatio ^ s.length * P.seqSwitchTime x s - P.seqTotalTime x s 0) /
        (P.seqTotalTime x s 0) ^ 2 := by
  set A := P.homRatio ^ s.length; set B := P.seqTotalTime x s 0; set W := P.seqSwitchTime x s
  have hcont : ContinuousAt (fun t : ℝ ↦ A * t + B) 0 := by fun_prop
  have hne0 : A * (0 : ℝ) + B ≠ 0 := by simp only [mul_zero, zero_add]; exact ne_of_gt hB
  have hd_phi : HasDerivAt (fun t ↦ P.homCost * P.homMu * (1 - (t + W) * (A * t + B)⁻¹))
      (P.homCost * P.homMu * (0 - (1 * (A * 0 + B)⁻¹ + (0 + W) * (-(A * 1) / (A * 0 + B) ^ 2))))
      0 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (((hasDerivAt_id' (0 : ℝ)).add_const W).mul
      ((((hasDerivAt_id' (0 : ℝ)).const_mul A).add_const B).inv hne0))).const_mul
      (P.homCost * P.homMu)
  have heq : P.seqAvgReward x s =ᶠ[nhds 0]
      fun t ↦ P.homCost * P.homMu * (1 - (t + W) * (A * t + B)⁻¹) := by
    filter_upwards [hcont.eventually_ne hne0] with t ht
    have hE := hhom.seqTotalTime_eq_add_zero hsub x s t
    rw [hhom.seqAvgReward_eq x s t (hE ▸ ht), hE, div_eq_mul_inv]
  rw [heq.deriv_eq, hd_phi.deriv]; simp only [mul_zero, zero_add, mul_one]
  field_simp [ne_of_gt hB]; ring

lemma SchedulingNetwork.IsHomogeneous.deriv_seqAvgReward_zero_nonpos_iff
    {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (x : State P) (s : List P.DemandPoint)
    (hB : 0 < P.seqTotalTime x s 0) : deriv (P.seqAvgReward x s) 0 ≤ 0 ↔
      P.homRatio ^ s.length * P.seqSwitchTime x s ≤ P.seqTotalTime x s 0 := by
  rw [hhom.deriv_seqAvgReward_zero hsub x s hB, div_nonpos_iff]
  have hcm := mul_pos P.homCost_pos P.homMu_pos; have hB2 := sq_pos_of_pos hB
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ by nlinarith),
    fun hle ↦ Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hcm.le (by linarith), hB2.le⟩⟩

lemma SchedulingNetwork.IsHomogeneous.deriv_seqAvgReward_singleton_nonpos
    {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) {K : ℕ} {x : State P} {j : P.DemandPoint}
    (hs : [j] ∈ P.candidateSeqs K x) : deriv (P.seqAvgReward x [j]) 0 ≤ 0 := by
  have hlt := hhom.homLam_lt_homMu hsub
  have hB := P.seqTotalTime_zero_pos_of_mem_candidateSeqs hsub hs
  rw [hhom.deriv_seqAvgReward_zero_nonpos_iff hsub x [j] hB, hhom.seqTotalTime_zero_eq hsub x [j]]
  have hamp : P.homSwitchAmp x [j] = P.homRatio ^ ([j].length) * P.seqSwitchTime x [j] := by
    simp [SchedulingNetwork.homSwitchAmp, SchedulingNetwork.seqSwitchTime]
  have hq : 0 ≤ P.homQueueTerm x [j] := Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (pow_nonneg (P.homRatio_pos hlt).le _) (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hlt).le)
  linarith

lemma SchedulingNetwork.IsHomogeneous.gammaThreshold_eq {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (x : State P) (s : List P.DemandPoint) (t : ℝ)
    (hpos : 0 < ∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k) :
    P.gammaThreshold x s t = P.homCost * P.homMu * P.trafficIntensity := by
  rw [P.gammaThreshold_def, hhom.sum_fluidReward_eq x s t le_rfl,
    mul_div_assoc, div_self (ne_of_gt hpos), mul_one]

/-- In a homogeneous network with $\lambda < \mu$, the eligible set of the $K$-stop heuristic is
empty whenever the server is at a non-empty demand point (Appendix E, L1267–1269). -/
lemma SchedulingNetwork.homogeneous_kStopEligible_eq_empty_of_demand_pos
    (P : SchedulingNetwork V) (hhom : P.IsHomogeneous)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (K : ℕ) {x : State P}
    (hD : x.loc ∈ P.demandPoints) (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) :
    P.kStopEligible K x = ∅ := by
  rw [P.kStopEligible_def, P.eligibleSeqsOn_of_demand_pos _ hD hq,
    Finset.eq_empty_iff_forall_notMem]; intro s hs
  rcases P.mem_eligibleCase1On_iff.mp hs with ⟨hcand, _, hbeta⟩
  rcases P.mem_candidateSeqs_iff.mp hcand with ⟨hs1, _, _, _⟩
  have hne0 := P.head_ne_loc_of_mem_candidateSeqs hcand hs1
  have htake : ∀ u ∈ s.take 1, (u : V) ≠ x.loc := by
    cases s with | nil => cases hs1 | cons a _ =>
      intro u hu; simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hu
      exact hu ▸ hne0
  have hT0 := P.fluidServiceTime_zero_pos_of_mem_candidateSeqs hsub hcand
  have hb_eq : P.betaThreshold x hD s 0 0 = P.homCost * P.homMu := by
    rw [P.betaThreshold_of_notMem x hD s 0 hs1 htake, Finset.sum_range_one, Finset.sum_range_one,
      P.fluidReward_of_lt x s 0 hs1, hhom.cost_eq, hhom.mu_eq, hhom.cost_eq ⟨x.loc, hD⟩,
      hhom.mu_eq ⟨x.loc, hD⟩, mul_div_assoc, div_self (ne_of_gt hT0)]; ring
  have hphi_lt : P.prefixAvgReward x s 0 0 < P.homCost * P.homMu := by
    rw [P.prefixAvgReward_of_lt x s (0 : ℝ) hs1, Finset.sum_range_one, Finset.sum_range_one,
      zero_add, P.fluidReward_of_lt x s (0 : ℝ) hs1, hhom.cost_eq, hhom.mu_eq]
    have hsw0 := lt_of_lt_of_le (div_pos zero_lt_one P.switchRate_pos)
      (P.stepSwitchTime_zero_ge_of_mem_candidateSeqs hcand)
    have hret : (0 : ℝ) ≤ (P.graph.dist (s[0] : V) x.loc : ℝ) / P.switchRate :=
      div_nonneg (Nat.cast_nonneg _) P.switchRate_pos.le
    rw [div_lt_iff₀ (add_pos_of_pos_of_nonneg (add_pos hsw0 hT0) hret)]
    have := mul_pos P.homCost_pos P.homMu_pos; nlinarith
  linarith [hbeta 0 (Finset.mem_range.mpr hs1)]

/-- **Property (i) (Exhaustive service at non-empty demand points, Appendix E L1267–1269)**:
in any homogeneous scheduling network with $\lambda < \mu$, whenever the server is located at a
non-empty demand point $i \in D$, the $K$-stop heuristic policy stays at $i$ and processes jobs
there. -/
theorem SchedulingNetwork.homogeneous_kStop_serves_nonempty [LinearOrder V]
    (P : SchedulingNetwork V) (hhom : P.IsHomogeneous)
    (hsub : ∀ i : P.DemandPoint, P.lam i < P.mu i) (K : ℕ) {x : State P}
    (hD : x.loc ∈ P.demandPoints) (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) :
    P.kStopPolicy K x = x.loc := by
  rw [P.kStopPolicy_apply, P.seqHeuristicActionOn_def]
  have hnot : ¬ (P.eligibleSeqsOn (P.candidateSeqs K x) x).Nonempty := by
    rw [← P.kStopEligible_def, P.homogeneous_kStopEligible_eq_empty_of_demand_pos hhom hsub K hD hq]
    exact Finset.not_nonempty_empty
  rw [dite_eq_right hnot]

end HomogeneousFluid

section WorkloadAndSwitchPot

variable {V : Type*} [Fintype V]

/-- Homogeneous system workload $W(\mathbf{x}) = \sum_{i \in D} x_i / \mu$. -/
noncomputable def SchedulingNetwork.homWorkload (P : SchedulingNetwork V) (x : State P) : ℝ :=
  ∑ i : P.DemandPoint, (x.queue i : ℝ) / P.homMu

lemma SchedulingNetwork.homWorkload_def (P : SchedulingNetwork V) (x : State P) :
    P.homWorkload x = ∑ i : P.DemandPoint, (x.queue i : ℝ) / P.homMu := by rfl

lemma SchedulingNetwork.homWorkload_nonneg (P : SchedulingNetwork V) (x : State P) :
    0 ≤ P.homWorkload x := Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) P.homMu_pos.le

lemma SchedulingNetwork.IsHomogeneous.holdingCostFn_eq_mul_homWorkload {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) (x : State P) :
    P.holdingCostFn x = P.homCost * P.homMu * P.homWorkload x := by
  rw [hhom.holdingCostFn_eq, P.homWorkload_def, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [ne_of_gt P.homMu_pos]

@[simp]
lemma SchedulingNetwork.homWorkload_moveTo (P : SchedulingNetwork V) (x : State P) (u : V) :
    P.homWorkload (x.moveTo P u) = P.homWorkload x := by simp [SchedulingNetwork.homWorkload]

lemma SchedulingNetwork.homWorkload_incrQueue (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) : P.homWorkload (x.incrQueue P i) = P.homWorkload x + 1 / P.homMu := by
  classical
  simp only [SchedulingNetwork.homWorkload]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj ↦ by
    rw [State.incrQueue_queue_ne P x (Finset.ne_of_mem_erase hj)]]
  rw [State.incrQueue_queue_same, Nat.cast_add, Nat.cast_one]; ring

lemma SchedulingNetwork.homWorkload_decrQueue (P : SchedulingNetwork V) (x : State P)
    {i : P.DemandPoint} (hpos : 1 ≤ x.queue i) :
    P.homWorkload (x.decrQueue P i) = P.homWorkload x - 1 / P.homMu := by
  classical
  simp only [SchedulingNetwork.homWorkload]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj ↦ by
    rw [State.decrQueue_queue_ne P x (Finset.ne_of_mem_erase hj)]]
  rw [State.decrQueue_queue_same, Nat.cast_sub hpos, Nat.cast_one]; ring

private lemma sum_lam_homWorkload_incrQueue {P : SchedulingNetwork V} (hhom : P.IsHomogeneous)
    (x : State P) : (∑ i : P.DemandPoint, P.lam i * (P.homWorkload (x.incrQueue P i) -
      P.homWorkload x)) = (P.numDemandPoints : ℝ) * (P.homLam / P.homMu) := by
  rw [P.numDemandPoints_def]; simp [P.homWorkload_incrQueue, hhom.lam_eq, div_eq_mul_inv]

lemma SchedulingNetwork.IsHomogeneous.stepExpect_homWorkload_of_serve {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) {x : State P} (hD : x.loc ∈ P.demandPoints)
    (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) : P.stepExpect x x.loc P.homWorkload =
      P.homWorkload x - (1 - P.trafficIntensity) * P.uniformizationStep := by
  rw [P.stepExpect_eq, P.serviceOutTerm_of_serve hD rfl hq, sum_lam_homWorkload_incrQueue hhom,
    P.switchOutTerm_of_not_adj (P.graph.loopless.irrefl x.loc),
    P.homWorkload_decrQueue x hq, hhom.mu_eq, hhom.trafficIntensity_eq]
  field_simp [ne_of_gt P.homMu_pos]; ring

lemma SchedulingNetwork.IsHomogeneous.stepExpect_homWorkload_of_adj {P : SchedulingNetwork V}
    (hhom : P.IsHomogeneous) {x : State P} {a : V} (hadj : P.graph.Adj x.loc a) :
    P.stepExpect x a P.homWorkload =
      P.homWorkload x + P.trafficIntensity * P.uniformizationStep := by
  have ha_ne : a ≠ x.loc := fun h ↦ P.graph.loopless.irrefl x.loc (h ▸ hadj)
  rw [P.stepExpect_eq, P.serviceOutTerm_of_ne_loc ha_ne, P.switchOutTerm_of_adj hadj,
    sum_lam_homWorkload_incrQueue hhom, P.homWorkload_moveTo, sub_self, mul_zero,
    hhom.trafficIntensity_eq]; ring

lemma SchedulingNetwork.abs_queue_sub_le_one_of_mem_stepSupport (P : SchedulingNetwork V)
    {x y : State P} {a : V} (hy : y ∈ P.stepSupport x a) (i : P.DemandPoint) :
    |(y.queue i : ℝ) - (x.queue i : ℝ)| ≤ 1 := by
  rcases P.mem_stepSupport_iff.mp hy with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp
  · simp
  · by_cases hij : i = j <;> [subst hij; rw [State.incrQueue_queue_ne P x hij]] <;> simp
  · by_cases hij : i = j
    · subst hij; rw [State.decrQueue_queue_same]
      rcases Nat.eq_zero_or_pos (x.queue i) with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_sub hpos, Nat.cast_one]; norm_num
    · rw [State.decrQueue_queue_ne P x hij]; simp

lemma SchedulingNetwork.abs_homWorkload_sub_le_of_mem_stepSupport (P : SchedulingNetwork V)
    {x y : State P} {a : V} (hy : y ∈ P.stepSupport x a) :
    |P.homWorkload y - P.homWorkload x| ≤ 1 / P.homMu := by
  have hpos : 0 ≤ 1 / P.homMu := (div_pos zero_lt_one P.homMu_pos).le
  rcases P.mem_stepSupport_iff.mp hy with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simpa using hpos
  · simpa using hpos
  · rw [P.homWorkload_incrQueue, add_sub_cancel_left, abs_of_nonneg hpos]
  · rcases Nat.eq_zero_or_pos (x.queue j) with h0 | hq
    · have heq : x.decrQueue P j = x := by
        ext1; · simp
        funext l; by_cases hlj : l = j <;> [subst hlj; exact State.decrQueue_queue_ne P x hlj]
        simp [h0]
      rw [heq, sub_self, abs_zero]; exact hpos
    · rw [P.homWorkload_decrQueue x hq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hpos]

/-- Strict upper bound `1 + max_{u, w} dist(u, w)` on all shortest-path distances in `P.graph`. -/
noncomputable def SchedulingNetwork.maxNodeDist (P : SchedulingNetwork V) : ℕ :=
  (Finset.univ ×ˢ Finset.univ).sup (fun p : V × V ↦ P.graph.dist p.1 p.2) + 1

lemma SchedulingNetwork.one_le_maxNodeDist (P : SchedulingNetwork V) : 1 ≤ P.maxNodeDist :=
  Nat.le_add_left 1 _

lemma SchedulingNetwork.dist_le_maxNodeDist (P : SchedulingNetwork V) (u w : V) :
    P.graph.dist u w ≤ P.maxNodeDist :=
  le_trans (Finset.le_sup (f := fun p : V × V ↦ P.graph.dist p.1 p.2) (b := (u, w))
    (Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ w⟩)) (Nat.le_succ _)

lemma SchedulingNetwork.length_le_numDemandPoints_of_nodup (P : SchedulingNetwork V)
    {s : List P.DemandPoint} (hnodup : s.Nodup) : s.length ≤ P.numDemandPoints :=
  (hnodup.length_le_card).trans (le_of_eq P.card_demandPoint)

lemma SchedulingNetwork.candidateSeqs_congr_loc (P : SchedulingNetwork V) (K : ℕ)
    {x y : State P} (hloc : x.loc = y.loc) : P.candidateSeqs K x = P.candidateSeqs K y := by
  ext s; simp [hloc]

lemma SchedulingNetwork.seqSwitchTime_congr_loc (P : SchedulingNetwork V) {x y : State P}
    (hloc : x.loc = y.loc) (s : List P.DemandPoint) :
    P.seqSwitchTime x s = P.seqSwitchTime y s := by
  rw [P.seqSwitchTime_def, P.seqSwitchTime_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt := Finset.mem_range.mp hk
  rw [P.stepSwitchTime_of_lt x s hklt, P.stepSwitchTime_of_lt y s hklt]
  cases k with
  | zero => simp [hloc]
  | succ k' => rw [seqPrevNode_succ_of_lt P x s (Nat.lt_of_succ_lt hklt),
      seqPrevNode_succ_of_lt P y s (Nat.lt_of_succ_lt hklt)]

lemma SchedulingNetwork.homQueueTerm_congr_queue (P : SchedulingNetwork V) {x y : State P}
    (hq : x.queue = y.queue) (s : List P.DemandPoint) :
    P.homQueueTerm x s = P.homQueueTerm y s := by
  simp [SchedulingNetwork.homQueueTerm, SchedulingNetwork.seqStopQueue, hq]

lemma SchedulingNetwork.seqSwitchTime_nonneg (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) : 0 ≤ P.seqSwitchTime x s :=
  Finset.sum_nonneg fun k _ ↦ P.stepSwitchTime_nonneg x s k

lemma SchedulingNetwork.seqSwitchTime_le (P : SchedulingNetwork V) (x : State P)
    {s : List P.DemandPoint} (hnodup : s.Nodup) :
    P.seqSwitchTime x s ≤ (P.numDemandPoints : ℝ) * (P.maxNodeDist : ℝ) / P.switchRate := by
  rw [P.seqSwitchTime_def]
  have h1 : ∑ k ∈ Finset.range s.length, P.stepSwitchTime x s k ≤
      (s.length : ℝ) * ((P.maxNodeDist : ℝ) / P.switchRate) := by
    simpa using Finset.sum_le_card_nsmul (Finset.range s.length) (P.stepSwitchTime x s)
      ((P.maxNodeDist : ℝ) / P.switchRate) fun k hk ↦ by
        rw [P.stepSwitchTime_of_lt x s (Finset.mem_range.mp hk)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast P.dist_le_maxNodeDist _ _)
          P.switchRate_pos.le
  have h2 : (s.length : ℝ) * ((P.maxNodeDist : ℝ) / P.switchRate) ≤
      (P.numDemandPoints : ℝ) * ((P.maxNodeDist : ℝ) / P.switchRate) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast P.length_le_numDemandPoints_of_nodup hnodup)
      (div_nonneg (Nat.cast_nonneg _) P.switchRate_pos.le)
  exact (h1.trans h2).trans (le_of_eq (by ring))

lemma SchedulingNetwork.homSwitchAmp_le {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    (x : State P) {s : List P.DemandPoint} (hnodup : s.Nodup) :
    P.homSwitchAmp x s ≤ P.homRatio ^ P.numDemandPoints * P.seqSwitchTime x s := by
  rw [P.homSwitchAmp_def, P.seqSwitchTime_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (P.stepSwitchTime_nonneg x s k)
  exact pow_le_pow_right₀ (P.one_lt_homRatio hlt).le
    ((Nat.sub_le _ _).trans (P.length_le_numDemandPoints_of_nodup hnodup))

lemma SchedulingNetwork.homSwitchAmp_ge_seqSwitchTime {P : SchedulingNetwork V}
    (hlt : P.homLam < P.homMu) (y : State P) (s : List P.DemandPoint) :
    P.seqSwitchTime y s ≤ P.homSwitchAmp y s := by
  rw [P.seqSwitchTime_def, P.homSwitchAmp_def]; refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (P.one_lt_homRatio hlt).le)
    (P.stepSwitchTime_nonneg y s k)

lemma SchedulingNetwork.homSwitchAmp_nonneg {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    (y : State P) (s : List P.DemandPoint) : 0 ≤ P.homSwitchAmp y s :=
  (P.seqSwitchTime_nonneg y s).trans (P.homSwitchAmp_ge_seqSwitchTime hlt y s)

lemma SchedulingNetwork.homQueueTerm_nonneg {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu)
    (x : State P) (s : List P.DemandPoint) : 0 ≤ P.homQueueTerm x s :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (P.homRatio_pos hlt).le _)
    (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hlt).le)

lemma SchedulingNetwork.homQueueTerm_ge_of_mem {P : SchedulingNetwork V}
    (hlt : P.homLam < P.homMu) (x : State P) {s : List P.DemandPoint} {i : P.DemandPoint}
    (hi : i ∈ s) : (x.queue i : ℝ) / (P.homMu - P.homLam) ≤ P.homQueueTerm x s := by
  rcases List.getElem_of_mem hi with ⟨k, hk, rfl⟩; rw [P.homQueueTerm_def]
  have hterm : (x.queue s[k] : ℝ) / (P.homMu - P.homLam) ≤
      P.homRatio ^ (s.length - 1 - k) * ((P.seqStopQueue x s k : ℝ) / (P.homMu - P.homLam)) := by
    rw [P.seqStopQueue_of_lt x s hk]; simpa using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (P.one_lt_homRatio hlt).le) (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hlt).le)
  exact hterm.trans (Finset.single_le_sum
    (fun r _ ↦ mul_nonneg (pow_nonneg (P.homRatio_pos hlt).le _)
      (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hlt).le)) (Finset.mem_range.mpr hk))

lemma SchedulingNetwork.homQueueTerm_cons (P : SchedulingNetwork V) (x : State P)
    (i₀ : P.DemandPoint) (tail : List P.DemandPoint) : P.homQueueTerm x (i₀ :: tail) =
      P.homRatio ^ tail.length * ((x.queue i₀ : ℝ) / (P.homMu - P.homLam)) +
        P.homQueueTerm x tail := by
  rw [P.homQueueTerm_def, P.homQueueTerm_def, List.length_cons, Finset.sum_range_succ',
    P.seqStopQueue_of_lt x (i₀ :: tail) (Nat.zero_lt_succ tail.length)]
  simp only [List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]; rw [add_comm]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt := Finset.mem_range.mp hk
  rw [P.seqStopQueue_of_lt x (i₀ :: tail) (Nat.succ_lt_succ hklt), P.seqStopQueue_of_lt x tail hklt]
  simp [show tail.length - (k + 1) = tail.length - 1 - k by omega]

lemma SchedulingNetwork.seqSwitchTime_cons (P : SchedulingNetwork V) (x : State P)
    (i₀ : P.DemandPoint) (tail : List P.DemandPoint) :
    P.seqSwitchTime x (i₀ :: tail) = (P.graph.dist x.loc (i₀ : V) : ℝ) / P.switchRate +
      P.seqSwitchTime (x.moveTo P i₀) tail := by
  rw [P.seqSwitchTime_def, P.seqSwitchTime_def, List.length_cons, Finset.sum_range_succ',
    P.stepSwitchTime_of_lt x (i₀ :: tail) (Nat.zero_lt_succ tail.length), seqPrevNode_zero,
    add_comm]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt := Finset.mem_range.mp hk; have hk1 := Nat.succ_lt_succ hklt
  rw [P.stepSwitchTime_of_lt x (i₀ :: tail) hk1, P.stepSwitchTime_of_lt (x.moveTo P i₀) tail hklt,
    seqPrevNode_succ_of_lt P x (i₀ :: tail) (Nat.lt_of_succ_lt hk1)]
  cases k with
  | zero => simp [seqPrevNode_zero]
  | succ k' => rw [seqPrevNode_succ_of_lt P (x.moveTo P i₀) tail (Nat.lt_of_succ_lt hklt)]; simp

/-- Maximum queue length $\max_{i \in D} x_i$ cast to $\mathbb{R}$. -/
noncomputable def SchedulingNetwork.maxQueueReal (P : SchedulingNetwork V) (x : State P) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty x.queue : ℕ)

lemma SchedulingNetwork.queue_le_maxQueueReal (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) : (x.queue i : ℝ) ≤ P.maxQueueReal x := by
  unfold SchedulingNetwork.maxQueueReal; exact_mod_cast Finset.le_sup' x.queue (Finset.mem_univ i)

lemma SchedulingNetwork.exists_queue_eq_maxQueueReal (P : SchedulingNetwork V) (x : State P) :
    ∃ i : P.DemandPoint, (x.queue i : ℝ) = P.maxQueueReal x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x.queue
  exact ⟨i, by simp [SchedulingNetwork.maxQueueReal, ← hi]⟩

lemma SchedulingNetwork.maxQueueReal_nonneg (P : SchedulingNetwork V) (x : State P) :
    0 ≤ P.maxQueueReal x := Nat.cast_nonneg _

lemma SchedulingNetwork.maxQueueReal_bounds (P : SchedulingNetwork V) (x : State P) :
    (P.homMu / (P.numDemandPoints : ℝ)) * P.homWorkload x ≤ P.maxQueueReal x ∧
      P.maxQueueReal x ≤ P.homMu * P.homWorkload x := by
  have hμ := P.homMu_pos
  have hd : (0 : ℝ) < P.numDemandPoints := Nat.cast_pos.mpr P.numDemandPoints_pos
  refine ⟨?_, ?_⟩
  · have hsum : P.homWorkload x ≤ (P.numDemandPoints : ℝ) * (P.maxQueueReal x / P.homMu) := by
      rw [P.homWorkload_def, ← P.card_demandPoint]
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (x.queue i : ℝ) / P.homMu)
        (P.maxQueueReal x / P.homMu) fun i _ ↦
          div_le_div_of_nonneg_right (P.queue_le_maxQueueReal x i) hμ.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left hsum hμ.le).trans (le_of_eq (by field_simp [ne_of_gt hμ]))
  · obtain ⟨i, hi⟩ := P.exists_queue_eq_maxQueueReal x
    have hmul := mul_le_mul_of_nonneg_left (b := (x.queue i : ℝ) / P.homMu) (c := P.homWorkload x)
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) hμ.le) (Finset.mem_univ i))
      hμ.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hμ), hi] at hmul

/-- Pigeonhole scale separation across $d + 1$ geometric intervals $(\varepsilon^{r+1} X,
\varepsilon^r X)$. -/
lemma SchedulingNetwork.exists_scale_gap (P : SchedulingNetwork V) (x₀ : State P) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hX : 0 < P.maxQueueReal x₀) :
    ∃ r ≤ P.numDemandPoints, ∀ i : P.DemandPoint,
      (x₀.queue i : ℝ) ≤ ε ^ (r + 1) * P.maxQueueReal x₀ ∨
        ε ^ r * P.maxQueueReal x₀ ≤ (x₀.queue i : ℝ) := by
  classical
  by_contra! hbad
  choose f hf using fun r (hr : r ∈ Finset.range (P.numDemandPoints + 1)) ↦
    hbad r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  let g : {r // r ∈ Finset.range (P.numDemandPoints + 1)} → P.DemandPoint := fun r ↦ f r.1 r.2
  have hlt_imp : ∀ r₁ r₂ : {r // r ∈ Finset.range (P.numDemandPoints + 1)},
      r₁.1 < r₂.1 → g r₁ ≠ g r₂ := fun r₁ r₂ h12 heq ↦ by
    have hpow : ε ^ r₂.1 ≤ ε ^ (r₁.1 + 1) := pow_le_pow_of_le_one hε0.le hε1.le h12
    have h1 : ε ^ (r₁.1 + 1) * P.maxQueueReal x₀ < (x₀.queue (g r₁) : ℝ) := (hf r₁.1 r₁.2).1
    have h2 : (x₀.queue (g r₂) : ℝ) < ε ^ r₂.1 * P.maxQueueReal x₀ := (hf r₂.1 r₂.2).2
    rw [heq] at h1; linarith [mul_le_mul_of_nonneg_right hpow hX.le]
  have hinj : Function.Injective g := fun r₁ r₂ heq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Subtype.ext_iff.not.mp hne) with h | h
    · exact hlt_imp r₁ r₂ h heq
    · exact hlt_imp r₂ r₁ h heq.symm
  have hcard := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe, Finset.card_range, P.card_demandPoint] at hcard; omega

/-- Combined structural constant $C_P = d M_{\mathrm{dist}} q^d \ge 1$. -/
noncomputable def SchedulingNetwork.homComplexity (P : SchedulingNetwork V) : ℝ :=
  (P.numDemandPoints : ℝ) * (P.maxNodeDist : ℝ) * P.homRatio ^ P.numDemandPoints

lemma SchedulingNetwork.homComplexity_def (P : SchedulingNetwork V) : P.homComplexity =
    (P.numDemandPoints : ℝ) * (P.maxNodeDist : ℝ) * P.homRatio ^ P.numDemandPoints := by rfl

lemma SchedulingNetwork.one_le_homComplexity {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) :
    1 ≤ P.homComplexity :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast P.numDemandPoints_pos) (by exact_mod_cast P.one_le_maxNodeDist))
    (one_le_pow₀ (P.one_lt_homRatio hlt).le)

lemma SchedulingNetwork.homComplexity_pos {P : SchedulingNetwork V} (hlt : P.homLam < P.homMu) :
    0 < P.homComplexity := lt_of_lt_of_le zero_lt_one (P.one_le_homComplexity hlt)

lemma SchedulingNetwork.homSwitchAmp_le_complexity {P : SchedulingNetwork V}
    (hlt : P.homLam < P.homMu) (y : State P) {s : List P.DemandPoint} (hnd : s.Nodup) :
    P.homSwitchAmp y s ≤ P.homComplexity / P.switchRate :=
  (P.homSwitchAmp_le hlt y hnd).trans ((mul_le_mul_of_nonneg_left (P.seqSwitchTime_le y hnd)
    (pow_nonneg (P.homRatio_pos hlt).le _)).trans (le_of_eq (by rw [P.homComplexity_def]; ring)))

end WorkloadAndSwitchPot

end Papers.arxiv_2509_06578
