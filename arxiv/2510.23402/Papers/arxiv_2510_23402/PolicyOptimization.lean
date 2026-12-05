module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Daniel Delahaye, "A Sequential
   Planning Framework for the Operational Reality of Interacting Air Traffic Flow Regulations
   and Traffic Flow Programs", arXiv:2510.23402, https://arxiv.org/abs/2510.23402v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.GibbsSimplex
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_23402.Regulations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hierarchical MCTS, Regularized Policy Optimization, and PUCT Equivalence

Hierarchical Monte-Carlo Tree Search components and dual forward/reverse Kullback–Leibler
regularized policy optimization for Sections 3.6–3.7 and Appendix A.1 of Hoang and Delahaye
(`arXiv:2510.23402v1`).

## Main declarations

- `Papers.arxiv_2510_23402.IsPosProbVec`, `Papers.arxiv_2510_23402.factorizedPolicy`:
  strictly positive simplex predicate (complementing `ProbabilityTheory.IsProbDist`) and
  hierarchical policy factorization $\pi(h, r \mid s) = \pi_H(h \mid s)\,\pi_R(r \mid h, s)$.
- `Papers.arxiv_2510_23402.deterministicTransition`,
  `Papers.arxiv_2510_23402.discountedReturn`, `Papers.arxiv_2510_23402.hotspotSeverity`,
  `Papers.arxiv_2510_23402.hotspotSoftmaxPrior`, `Papers.arxiv_2510_23402.hotspotSoftmaxPMF`,
  `Papers.arxiv_2510_23402.puctScore`, `Papers.arxiv_2510_23402.MCTSNodeStats`: Dirac MDP
  transitions, discounted returns, hotspot severity, softmax priors, PUCT scores, and MCTS backups.
- `Papers.arxiv_2510_23402.policyRegularizer`, `Papers.arxiv_2510_23402.regularizedPolicyObj`,
  `Papers.arxiv_2510_23402.existsUnique_innerDualAlpha`,
  `Papers.arxiv_2510_23402.innerDualAlpha`, `Papers.arxiv_2510_23402.optInnerPolicy`,
  `Papers.arxiv_2510_23402.innerOptimalValue`, `Papers.arxiv_2510_23402.optOuterPolicy`,
  `Papers.arxiv_2510_23402.outerOptimalValue`,
  `Papers.arxiv_2510_23402.proposition_one_pi_ref`: regularizer $\Omega_s$, inner/outer optimal
  policies and values, and complete nested variational optimality and uniqueness.
- `Papers.arxiv_2510_23402.smoothedVisitPolicy`,
  `Papers.arxiv_2510_23402.smoothedNatVisitPolicy`,
  `Papers.arxiv_2510_23402.deriv_innerObj_smoothedVisitPolicy`,
  `Papers.arxiv_2510_23402.puctScore_argmax_iff_deriv_argmax`: Laplace-smoothed visit policy
  $\hat{\pi}$ and partial-derivative equivalence between PUCT selection and KL-regularized ascent.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.23402v1`), Section 3.6
(`\label{subsec:regzero-mcts}`, lines 580–693), Section 3.7 (lines 694–710),
and Appendix A.1 (`\label{sec:poliopt}`, lines 1132–1249).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_23402

open scoped BigOperators
open Set

/-! ### 1. Probability Simplex Predicates and Factorized Policies -/

/-- Strictly positive probability vector predicate on `α`: positive entries summing to $1$. -/
def IsPosProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ x, 0 < p x) ∧ ∑ x, p x = 1
lemma isPosProbVec_def {α : Type*} [Fintype α] (p : α → ℝ) :
    IsPosProbVec p ↔ (∀ x, 0 < p x) ∧ ∑ x, p x = 1 := Iff.rfl
@[simp] lemma isPosProbVec_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    IsPosProbVec p ↔ (∀ x, 0 < p x) ∧ ∑ x, p x = 1 := Iff.rfl

/-- Every strictly positive probability vector satisfies `ProbabilityTheory.IsProbDist`. -/
theorem IsPosProbVec.isProbDist {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPosProbVec p) :
    ProbabilityTheory.IsProbDist p := ⟨fun x ↦ (hp.1 x).le, hp.2⟩

/-- Hierarchical joint action policy $\pi(h, r) = \pi_H(h)\,\pi_R(h, r)$ on $H \times R$. -/
def factorizedPolicy {H R : Type*} (piH : H → ℝ) (piR : H → R → ℝ) : H × R → ℝ :=
  fun hr ↦ piH hr.1 * piR hr.1 hr.2
@[simp] lemma factorizedPolicy_apply {H R : Type*} (piH : H → ℝ) (piR : H → R → ℝ) (hr : H × R) :
    factorizedPolicy piH piR hr = piH hr.1 * piR hr.1 hr.2 := rfl

/-- `factorizedPolicy piH piR` is a probability distribution when `piH` and all `piR h` are. -/
theorem isProbDist_factorizedPolicy {H R : Type*} [Fintype H] [Fintype R]
    {piH : H → ℝ} {piR : H → R → ℝ} (hH : ProbabilityTheory.IsProbDist piH)
    (hR : ∀ h, ProbabilityTheory.IsProbDist (piR h)) :
    ProbabilityTheory.IsProbDist (factorizedPolicy piH piR) := by
  refine ⟨fun hr ↦ mul_nonneg (hH.1 hr.1) ((hR hr.1).1 hr.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [factorizedPolicy_apply, ← Finset.mul_sum, (hR _).2, mul_one, hH.2]

/-- `factorizedPolicy piH piR` is strictly positive on the simplex when `piH` and `piR h` are. -/
theorem isPosProbVec_factorizedPolicy {H R : Type*} [Fintype H] [Fintype R]
    {piH : H → ℝ} {piR : H → R → ℝ} (hH : IsPosProbVec piH) (hR : ∀ h, IsPosProbVec (piR h)) :
    IsPosProbVec (factorizedPolicy piH piR) :=
  ⟨fun hr ↦ mul_pos (hH.1 hr.1) ((hR hr.1).1 hr.2),
    (isProbDist_factorizedPolicy hH.isProbDist fun h ↦ (hR h).isProbDist).2⟩

/-! ### 2. Deterministic MDP Transitions, Discounted Return, Priors, PUCT, and Value Backups -/

/-- Deterministic Dirac transition kernel $P(\cdot \mid s, a) = \delta_{\mathrm{step}(s, a)}$. -/
def deterministicTransition {S A : Type*} (step : S → A → S) (s : S) (a : A) : PMF S :=
  PMF.pure (step s a)

/-- Single-step transition probability mass equals the Kronecker indicator of `step s a`. -/
theorem toReal_deterministicTransition_apply {S A : Type*} [DecidableEq S]
    (step : S → A → S) (s : S) (a : A) (s' : S) :
    (deterministicTransition step s a s').toReal = if s' = step s a then 1 else 0 := by
  rw [deterministicTransition, PMF.pure_apply]; split_ifs <;> simp

/-- Discounted cumulative return $\sum_{t=0}^{T-1} \gamma^t r_t$ of a finite reward sequence. -/
def discountedReturn (γ : ℝ) (rewards : List ℝ) : ℝ :=
  ∑ i : Fin rewards.length, γ ^ (i : ℕ) * rewards[i]
@[simp] lemma discountedReturn_nil (γ : ℝ) : discountedReturn γ [] = 0 := by simp [discountedReturn]

/-- Bellman recursive decomposition $G(r_0 :: rs) = r_0 + \gamma\,G(rs)$ of `discountedReturn`. -/
theorem discountedReturn_cons (γ r : ℝ) (rs : List ℝ) :
    discountedReturn γ (r :: rs) = r + γ * discountedReturn γ rs := by
  change (∑ i : Fin (rs.length + 1), γ ^ (i : ℕ) * (r :: rs)[i]) = r + γ * discountedReturn γ rs
  rw [Fin.sum_univ_succ, discountedReturn, Finset.mul_sum]
  simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, List.getElem_cons_zero, one_mul,
    Fin.val_succ, pow_succ', List.getElem_cons_succ]
  exact congrArg (r + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- At $\gamma = 1$, consecutive step improvements $J(s_t) - J(s_{t+1})$ telescope to
$J(s_0) - J(s_T)$. -/
theorem discountedReturn_one_telescoping {α : Type*} {T : ℕ}
    (s : Fin (T + 1) → α) (J : α → ℝ) :
    ∑ t : Fin T, (1 : ℝ) ^ (t : ℕ) * (J (s t.castSucc) - J (s t.succ)) =
      J (s 0) - J (s (Fin.last T)) := by
  induction T with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact (sub_self _).symm
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (T + 1) ↦ s k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hstep : (∑ t : Fin T, (1 : ℝ) ^ (t.castSucc : ℕ) *
        (J (s t.castSucc.castSucc) - J (s t.castSucc.succ))) =
        ∑ t : Fin T, (1 : ℝ) ^ (t : ℕ) * (J (s t.castSucc.castSucc) - J (s t.succ.castSucc)) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [Fin.val_castSucc, Fin.succ_castSucc]
    rw [hstep, hprev]; simp only [one_pow, one_mul, Fin.succ_last]; ring

section HotspotPriors

variable {V F : Type*} [DecidableEq V] [Fintype F]

/-- Cumulative positive overload severity
$\phi(h \mid S) = \sum_{t \in [t_{i,h}, t_{f,h}]_{\mathbb{Z}}} (D_{v_h,t}^{(S)} - C_{v_h,t})_+$. -/
def hotspotSeverity (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) : ℝ :=
  ∑ t ∈ h.bins, max (S.excessDemand C h.volume t : ℝ) 0
lemma hotspotSeverity_def (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) :
    hotspotSeverity S C h = ∑ t ∈ h.bins, max (S.excessDemand C h.volume t : ℝ) 0 := rfl

/-- Hotspot severity $\phi(h \mid S)$ is always nonnegative. -/
theorem hotspotSeverity_nonneg (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) :
    0 ≤ hotspotSeverity S C h := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Every active hotspot segment (`S.IsHotspotSegment C h`) has strictly positive severity. -/
theorem hotspotSeverity_pos {S : TrafficSchedule V F} {C : V → ℤ → ℕ} {h : Hotspot V}
    (hh : S.IsHotspotSegment C h) : 0 < hotspotSeverity S C h :=
  Finset.sum_pos (fun t ht ↦ (Int.cast_pos.mpr (hh.2.2.1 t ht)).trans_le (le_max_left _ _))
    ⟨h.tStart, (Hotspot.mem_bins_iff h _).mpr ⟨le_rfl, hh.1⟩⟩

/-- Tempered softmax hotspot prior $P_H(h \mid S)$ over `S.activeHotspots C` via `gibbsWeight`. -/
def hotspotSoftmaxPrior [Fintype V] (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (τH : ℝ)
    (h : ↥(S.activeHotspots C)) : ℝ :=
  ProbabilityTheory.gibbsWeight τH (fun h' : ↥(S.activeHotspots C) ↦ hotspotSeverity S C h'.1) h

/-- Tempered softmax hotspot `PMF` on `S.activeHotspots C` via `ProbabilityTheory.gibbsPMF`. -/
def hotspotSoftmaxPMF [Fintype V] (S : TrafficSchedule V F) (C : V → ℤ → ℕ)
    [Nonempty ↥(S.activeHotspots C)] (τH : ℝ) : PMF ↥(S.activeHotspots C) :=
  ProbabilityTheory.gibbsPMF τH (fun h' : ↥(S.activeHotspots C) ↦ hotspotSeverity S C h'.1)
@[simp] lemma toReal_hotspotSoftmaxPMF_apply [Fintype V] (S : TrafficSchedule V F)
    (C : V → ℤ → ℕ) [Nonempty ↥(S.activeHotspots C)] (τH : ℝ) (h : ↥(S.activeHotspots C)) :
    (hotspotSoftmaxPMF S C τH h).toReal = hotspotSoftmaxPrior S C τH h :=
  ProbabilityTheory.toReal_gibbsPMF_apply τH _ h

/-- Explicit Boltzmann ratio formula for `hotspotSoftmaxPrior`. -/
theorem hotspotSoftmaxPrior_eq_div [Fintype V] (S : TrafficSchedule V F) (C : V → ℤ → ℕ)
    (τH : ℝ) (h : ↥(S.activeHotspots C)) :
    hotspotSoftmaxPrior S C τH h = Real.exp (hotspotSeverity S C h.1 / τH) /
      ∑ h' ∈ S.activeHotspots C, Real.exp (hotspotSeverity S C h' / τH) := by
  rw [hotspotSoftmaxPrior, ProbabilityTheory.gibbsWeight_def, Finset.univ_eq_attach,
    Finset.sum_attach (S.activeHotspots C) (fun h' ↦ Real.exp (hotspotSeverity S C h' / τH))]

/-- On nonempty `activeHotspots`, `hotspotSoftmaxPrior` is a positive probability vector. -/
theorem isPosProbVec_hotspotSoftmaxPrior [Fintype V] (S : TrafficSchedule V F) (C : V → ℤ → ℕ)
    [Nonempty ↥(S.activeHotspots C)] (τH : ℝ) : IsPosProbVec (hotspotSoftmaxPrior S C τH) :=
  ⟨fun h ↦ ProbabilityTheory.gibbsWeight_pos τH _ h, ProbabilityTheory.sum_gibbsWeight τH _⟩

end HotspotPriors

/-- PUCT score $Q(r) + c_{\mathrm{PUCT}}\,P_R(r)\,\frac{\sqrt{\sum_b n(b)}}{1 + n(r)}$. -/
def puctScore {R : Type*} [Fintype R] (cPUCT : ℝ) (PR Q : R → ℝ) (n : R → ℕ) (r : R) : ℝ :=
  Q r + cPUCT * PR r * (Real.sqrt (∑ b : R, (n b : ℝ)) / (1 + (n r : ℝ)))
lemma puctScore_def {R : Type*} [Fintype R] (cPUCT : ℝ) (PR Q : R → ℝ) (n : R → ℕ) (r : R) :
    puctScore cPUCT PR Q n r =
      Q r + cPUCT * PR r * (Real.sqrt (∑ b : R, (n b : ℝ)) / (1 + (n r : ℝ))) := rfl

/-- Nonnegativity of the PUCT exploration bonus for $c_{\mathrm{PUCT}} \ge 0$ and $P_R(r) \ge 0$. -/
theorem le_puctScore {R : Type*} [Fintype R] {cPUCT : ℝ} {PR : R → ℝ}
    (hc : 0 ≤ cPUCT) (Q : R → ℝ) (n : R → ℕ) {r : R} (hPR : 0 ≤ PR r) :
    Q r ≤ puctScore cPUCT PR Q n r := by rw [puctScore, le_add_iff_nonneg_right]; positivity

/-- Holding exploration counts and prior fixed, `puctScore` is strictly increasing in $Q(r)$. -/
theorem puctScore_lt_of_lt {R : Type*} [Fintype R] (cPUCT : ℝ) (PR : R → ℝ)
    {Q₁ Q₂ : R → ℝ} (n : R → ℕ) {r : R} (hQ : Q₁ r < Q₂ r) :
    puctScore cPUCT PR Q₁ n r < puctScore cPUCT PR Q₂ n r := by dsimp only [puctScore]; linarith

/-- MCTS child statistics $(n, W, Q)$ tracking visits, cumulative return, and empirical mean. -/
@[ext] structure MCTSNodeStats where
  /-- Visit count $n(s, h, r)$. -/
  visits : ℕ
  /-- Cumulative backed-up trajectory return $W(s, h, r)$. -/
  totalValue : ℝ
  /-- Empirical mean value estimate $Q(s, h, r)$. -/
  meanValue : ℝ

/-- Single-simulation MCTS value backup $(n, W, Q) \mapsto (n + 1, W + G, (W + G)/(n + 1))$. -/
def MCTSNodeStats.backup (st : MCTSNodeStats) (G : ℝ) : MCTSNodeStats :=
  ⟨st.visits + 1, st.totalValue + G, (st.totalValue + G) / ((st.visits + 1 : ℕ) : ℝ)⟩

private lemma foldl_backup_visits_totalValue (Gs : List ℝ) (st : MCTSNodeStats) :
    (Gs.foldl MCTSNodeStats.backup st).visits = st.visits + Gs.length ∧
      (Gs.foldl MCTSNodeStats.backup st).totalValue = st.totalValue + Gs.sum := by
  induction Gs generalizing st with
  | nil => simp
  | cons G Gs ih =>
    simp only [List.foldl_cons, List.length_cons, List.sum_cons]
    obtain ⟨hv, ht⟩ := ih (st.backup G)
    rw [hv, ht]; dsimp only [MCTSNodeStats.backup]; exact ⟨by omega, by ring⟩

/-- After any nonempty sequence `Gs` of backed-up returns from initial zero statistics `⟨0, 0, 0⟩`,
`meanValue` equals the sample mean `Gs.sum / Gs.length`. -/
theorem MCTSNodeStats.foldl_backup_zero_meanValue {Gs : List ℝ} (hne : Gs ≠ []) :
    (List.foldl MCTSNodeStats.backup ⟨0, 0, 0⟩ Gs).meanValue = Gs.sum / (Gs.length : ℝ) := by
  have hgen : ∀ (L : List ℝ) (st : MCTSNodeStats), L ≠ [] →
      (L.foldl MCTSNodeStats.backup st).meanValue =
        (st.totalValue + L.sum) / ((st.visits + L.length : ℕ) : ℝ) := by
    intro L; induction L using List.reverseRecOn with
    | nil => intro _ h; exact absurd rfl h
    | append_singleton init G _ =>
      intro st _; rw [List.foldl_concat]
      obtain ⟨hv, ht⟩ := foldl_backup_visits_totalValue init st
      dsimp only [MCTSNodeStats.backup]
      simp only [hv, ht, List.length_append, List.length_singleton, List.sum_append,
        List.sum_singleton]
      push_cast; ring
  simpa using hgen Gs ⟨0, 0, 0⟩ hne

/-! ### 3. Dual Forward/Reverse-KL Regularized Policy Optimization -/

private lemma sub_one_sub_log_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

section RegularizedObjective

variable {H R : Type*} [Fintype H] [Fintype R]

/-- Hierarchical policy regularizer
$\Omega_s(\pi) = \tau_H\,\mathrm{KL}(\pi_H \Vert P_H) +
\sum_{h \in H} \pi_H(h)\,\lambda_R(h)\,\mathrm{KL}(P_R(h) \Vert \pi_R(h))$. -/
def policyRegularizer (τH : ℝ) (PH : H → ℝ) (lamR : H → ℝ) (PR : H → R → ℝ)
    (piH : H → ℝ) (piR : H → R → ℝ) : ℝ :=
  τH * InformationTheory.discreteKLDiv piH PH +
    ∑ h : H, piH h * (lamR h * InformationTheory.discreteKLDiv (PR h) (piR h))
lemma policyRegularizer_def (τH : ℝ) (PH : H → ℝ) (lamR : H → ℝ) (PR : H → R → ℝ)
    (piH : H → ℝ) (piR : H → R → ℝ) :
    policyRegularizer τH PH lamR PR piH piR =
      τH * InformationTheory.discreteKLDiv piH PH +
        ∑ h : H, piH h * (lamR h * InformationTheory.discreteKLDiv (PR h) (piR h)) := rfl

/-- KL-regularized expected value objective
$\sum_{h,r} \pi_H(h)\,\pi_R(h, r)\,q(h, r) - \Omega_s(\pi)$. -/
def regularizedPolicyObj (τH : ℝ) (PH : H → ℝ) (lamR : H → ℝ) (PR : H → R → ℝ)
    (q : H → R → ℝ) (piH : H → ℝ) (piR : H → R → ℝ) : ℝ :=
  (∑ h : H, ∑ r : R, piH h * piR h r * q h r) - policyRegularizer τH PH lamR PR piH piR
lemma regularizedPolicyObj_def (τH : ℝ) (PH : H → ℝ) (lamR : H → ℝ) (PR : H → R → ℝ)
    (q : H → R → ℝ) (piH : H → ℝ) (piR : H → R → ℝ) :
    regularizedPolicyObj τH PH lamR PR q piH piR =
      (∑ h : H, ∑ r : R, piH h * piR h r * q h r) - policyRegularizer τH PH lamR PR piH piR := rfl

/-- Nested inner-outer decomposition of `regularizedPolicyObj`. -/
theorem regularizedPolicyObj_eq (τH : ℝ) (PH : H → ℝ) (lamR : H → ℝ) (PR : H → R → ℝ)
    (q : H → R → ℝ) (piH : H → ℝ) (piR : H → R → ℝ) :
    regularizedPolicyObj τH PH lamR PR q piH piR =
      (∑ h : H, piH h * ((∑ r : R, q h r * piR h r) -
        lamR h * InformationTheory.discreteKLDiv (PR h) (piR h))) -
        τH * InformationTheory.discreteKLDiv piH PH := by
  dsimp only [regularizedPolicyObj, policyRegularizer]
  have hinner : (∑ h : H, ∑ r : R, piH h * piR h r * q h r) -
      (∑ h : H, piH h * (lamR h * InformationTheory.discreteKLDiv (PR h) (piR h))) =
      ∑ h : H, piH h * ((∑ r : R, q h r * piR h r) -
        lamR h * InformationTheory.discreteKLDiv (PR h) (piR h)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_sub, Finset.mul_sum]; exact congrArg (· - _) (Finset.sum_congr rfl fun r _ ↦ by ring)
  linarith

end RegularizedObjective

section InnerForwardKL

variable {R : Type*} [Fintype R] [Nonempty R]

/-- For $\lambda > 0$ and strictly positive prior $P_R$, there exists a unique Lagrange multiplier
$\alpha > \max_{r \in R} q(r)$ with $\sum_{r \in R} \frac{\lambda\,P_R(r)}{\alpha - q(r)} = 1$. -/
theorem existsUnique_innerDualAlpha {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) :
    ∃! α : ℝ, Finset.univ.sup' Finset.univ_nonempty q < α ∧
      ∑ r : R, lam * PR r / (α - q r) = 1 := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty q
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have hq_le : ∀ r : R, q r ≤ M := fun r ↦ Finset.le_sup' q (Finset.mem_univ r)
  have hPR₀_pos : 0 < PR r₀ := hPR.1 r₀
  have hPR₀_le : PR r₀ ≤ 1 :=
    (Finset.single_le_sum (fun r _ ↦ (hPR.1 r).le) (Finset.mem_univ r₀)).trans_eq hPR.2
  set g : ℝ → ℝ := fun x ↦ ∑ r : R, lam * PR r / (x - q r)
  let αLo : ℝ := M + 2⁻¹ * (lam * PR r₀)
  let αHi : ℝ := M + 2 * lam
  have hM_lt_lo : M < αLo := lt_add_of_pos_right M (by positivity)
  have hlo_le_hi : αLo ≤ αHi := by dsimp [αLo, αHi]; nlinarith
  have hg_lo : 1 ≤ g αLo := by
    have hsingle : lam * PR r₀ / (αLo - q r₀) ≤ g αLo :=
      Finset.single_le_sum (fun r _ ↦ div_nonneg (mul_pos hlam (hPR.1 r)).le
        (sub_nonneg.mpr ((hq_le r).trans hM_lt_lo.le))) (Finset.mem_univ r₀)
    have hden : αLo - q r₀ = 2⁻¹ * (lam * PR r₀) := by dsimp [αLo]; linarith
    have hval : lam * PR r₀ / (αLo - q r₀) = 2 := by
      rw [hden]; have := (mul_pos hlam hPR₀_pos).ne'; field_simp
    linarith
  have hg_hi : g αHi ≤ 1 := by
    have hbound : g αHi ≤ ∑ r : R, 2⁻¹ * PR r := Finset.sum_le_sum fun r _ ↦ by
      have hden : 2 * lam ≤ αHi - q r := by dsimp [αHi]; linarith [hq_le r]
      refine (div_le_div_of_nonneg_left (mul_pos hlam (hPR.1 r)).le (by positivity) hden).trans_eq
        (by have := hlam.ne'; field_simp)
    rw [← Finset.mul_sum, hPR.2, mul_one] at hbound; linarith
  have hg_cont : ContinuousOn g (Set.Icc αLo αHi) := fun x hx ↦
    (HasDerivAt.fun_sum fun r (_ : r ∈ (Finset.univ : Finset R)) ↦
      (hasDerivAt_const x (lam * PR r)).fun_div ((hasDerivAt_id' x).sub_const (q r))
        (sub_ne_zero.mpr (ne_of_gt ((hq_le r).trans_lt (hM_lt_lo.trans_le hx.1))))
      ).continuousAt.continuousWithinAt
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc' hlo_le_hi hg_cont ⟨hg_hi, hg_lo⟩
  refine ⟨α, ⟨hM_lt_lo.trans_le hα_mem.1, hα_eq⟩, fun α' ⟨hM_lt', hα'_eq⟩ ↦ ?_⟩
  change g α' = 1 at hα'_eq
  have hanti : ∀ {x y : ℝ}, M < x → x < y → g y < g x := fun hx hxy ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦
      div_lt_div_of_pos_left (mul_pos hlam (hPR.1 r))
        (sub_pos.mpr ((hq_le r).trans_lt hx)) (sub_lt_sub_right hxy (q r))
  rcases lt_trichotomy α' α with hlt | rfl | hgt
  · exact absurd (hanti hM_lt' hlt) (by rw [hα_eq, hα'_eq]; exact lt_irrefl 1)
  · rfl
  · exact absurd (hanti (hM_lt_lo.trans_le hα_mem.1) hgt) (by rw [hα_eq, hα'_eq]; exact lt_irrefl 1)

/-- Dual normalizing multiplier $\alpha_h > \max_r q(r)$ for the inner forward-KL subproblem when
$\lambda > 0$ and `IsPosProbVec PR` (defaulting to $0$ outside that domain). -/
def innerDualAlpha (lam : ℝ) (PR q : R → ℝ) : ℝ := by
  classical
  exact if h : 0 < lam ∧ IsPosProbVec PR then (existsUnique_innerDualAlpha h.1 h.2 q).choose else 0

/-- Under $\lambda > 0$ and `IsPosProbVec PR`, `innerDualAlpha` strictly exceeds $\max_r q(r)$. -/
theorem sup'_lt_innerDualAlpha {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty q < innerDualAlpha lam PR q := by
  rw [innerDualAlpha, dite_eq_left ⟨hlam, hPR⟩]
  exact (existsUnique_innerDualAlpha hlam hPR q).choose_spec.1.1

private lemma q_lt_innerDualAlpha {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) (r : R) :
    q r < innerDualAlpha lam PR q :=
  (Finset.le_sup' q (Finset.mem_univ r)).trans_lt (sup'_lt_innerDualAlpha hlam hPR q)

/-- Normalization equation $\sum_{r \in R} \frac{\lambda\,P_R(r)}{\alpha - q(r)} = 1$. -/
theorem sum_innerDualAlpha_eq_one {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) :
    ∑ r : R, lam * PR r / (innerDualAlpha lam PR q - q r) = 1 := by
  rw [innerDualAlpha, dite_eq_left ⟨hlam, hPR⟩]
  exact (existsUnique_innerDualAlpha hlam hPR q).choose_spec.1.2

/-- Uniqueness characterization of `innerDualAlpha lam PR q`. -/
theorem innerDualAlpha_unique {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) {q : R → ℝ} {α : ℝ}
    (hsup : Finset.univ.sup' Finset.univ_nonempty q < α)
    (hsum : ∑ r : R, lam * PR r / (α - q r) = 1) : α = innerDualAlpha lam PR q := by
  rw [innerDualAlpha, dite_eq_left ⟨hlam, hPR⟩]
  exact (existsUnique_innerDualAlpha hlam hPR q).choose_spec.2 α ⟨hsup, hsum⟩

/-- Optimal inner forward-KL policy $\bar{\pi}_R(r) = \frac{\lambda\,P_R(r)}{\alpha - q(r)}$. -/
def optInnerPolicy (lam : ℝ) (PR q : R → ℝ) (r : R) : ℝ :=
  lam * PR r / (innerDualAlpha lam PR q - q r)
lemma optInnerPolicy_def (lam : ℝ) (PR q : R → ℝ) (r : R) :
    optInnerPolicy lam PR q r = lam * PR r / (innerDualAlpha lam PR q - q r) := rfl

/-- Attained optimal value $U_h$ of the inner forward-KL regularized subproblem. -/
def innerOptimalValue (lam : ℝ) (PR q : R → ℝ) : ℝ :=
  innerDualAlpha lam PR q - lam -
    lam * ∑ r : R, PR r * Real.log ((innerDualAlpha lam PR q - q r) / lam)
lemma innerOptimalValue_def (lam : ℝ) (PR q : R → ℝ) :
    innerOptimalValue lam PR q = innerDualAlpha lam PR q - lam -
      lam * ∑ r : R, PR r * Real.log ((innerDualAlpha lam PR q - q r) / lam) := rfl

/-- For $\lambda > 0$ and `IsPosProbVec PR`, `optInnerPolicy` is a positive probability vector. -/
theorem isPosProbVec_optInnerPolicy {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) :
    IsPosProbVec (optInnerPolicy lam PR q) :=
  ⟨fun r ↦ div_pos (mul_pos hlam (hPR.1 r)) (sub_pos.mpr (q_lt_innerDualAlpha hlam hPR q r)),
    sum_innerDualAlpha_eq_one hlam hPR q⟩

/-- Exact Bregman/Itakura–Saito optimality gap identity for the inner forward-KL subproblem. -/
theorem innerOptimalValue_sub_innerObj_eq {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) {y : R → ℝ} (hy : IsPosProbVec y) :
    innerOptimalValue lam PR q - ((∑ r, q r * y r) - lam * InformationTheory.discreteKLDiv PR y) =
      lam * ∑ r : R, PR r * (y r / optInnerPolicy lam PR q r - 1 -
        Real.log (y r / optInnerPolicy lam PR q r)) := by
  set α := innerDualAlpha lam PR q; set yStar := optInnerPolicy lam PR q
  have hpoint : ∀ r : R, lam * (PR r * (y r / yStar r - 1 - Real.log (y r / yStar r))) =
      α * y r - q r * y r - lam * PR r - lam * (PR r * Real.log ((α - q r) / lam)) +
        lam * (PR r * Real.log (PR r / y r)) := fun r ↦ by
    have hα : 0 < α - q r := sub_pos.mpr (q_lt_innerDualAlpha hlam hPR q r)
    have hPRr := hPR.1 r; have hyr := hy.1 r
    have hrat : y r / yStar r = ((α - q r) / lam) / (PR r / y r) := by
      dsimp [yStar, optInnerPolicy, α]
      have := hlam.ne'; have := hPRr.ne'; have := hyr.ne'; have := hα.ne'; field_simp
    have hmul : lam * (PR r * (y r / yStar r)) = (α - q r) * y r := by
      dsimp [yStar, optInnerPolicy, α]
      have := hlam.ne'; have := hPRr.ne'; have := hα.ne'; field_simp
    rw [hrat, Real.log_div (div_pos hα hlam).ne' (div_pos hPRr hyr).ne', ← hrat]; linarith
  rw [Finset.mul_sum]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hy.2, hPR.2, mul_one, mul_one, ← InformationTheory.discreteKLDiv_eq_sum, innerOptimalValue]
  ring

/-- The inner policy `optInnerPolicy lam PR q` attains `innerOptimalValue lam PR q`. -/
theorem innerObj_optInnerPolicy_eq {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) :
    (∑ r : R, q r * optInnerPolicy lam PR q r) -
        lam * InformationTheory.discreteKLDiv PR (optInnerPolicy lam PR q) =
      innerOptimalValue lam PR q := by
  have hy := isPosProbVec_optInnerPolicy hlam hPR q
  have hgap := innerOptimalValue_sub_innerObj_eq hlam hPR q hy
  have hzero : (∑ r : R, PR r * (optInnerPolicy lam PR q r / optInnerPolicy lam PR q r - 1 -
      Real.log (optInnerPolicy lam PR q r / optInnerPolicy lam PR q r))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [div_self (hy.1 r).ne']
  rw [hzero, mul_zero] at hgap; linarith

/-- Variational upper bound for the inner forward-KL subproblem on strictly positive policies. -/
theorem innerObj_le_innerOptimalValue {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) {y : R → ℝ} (hy : IsPosProbVec y) :
    (∑ r, q r * y r) - lam * InformationTheory.discreteKLDiv PR y ≤ innerOptimalValue lam PR q := by
  have hyStar := isPosProbVec_optInnerPolicy hlam hPR q
  have hgap := innerOptimalValue_sub_innerObj_eq hlam hPR q hy
  have hnn := mul_nonneg hlam.le (Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ : Finset R)) ↦
    mul_nonneg (hPR.1 r).le (sub_one_sub_log_nonneg (div_pos (hy.1 r) (hyStar.1 r))))
  linarith

/-- Equality characterization: `y` attains `innerOptimalValue` iff `y = optInnerPolicy lam PR q`. -/
theorem innerObj_eq_innerOptimalValue_iff {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) {y : R → ℝ} (hy : IsPosProbVec y) :
    (∑ r : R, q r * y r) - lam * InformationTheory.discreteKLDiv PR y =
        innerOptimalValue lam PR q ↔ y = optInnerPolicy lam PR q := by
  refine ⟨fun heq ↦ ?_, fun hEq ↦ hEq ▸ innerObj_optInnerPolicy_eq hlam hPR q⟩
  have hyStar := isPosProbVec_optInnerPolicy hlam hPR q
  have hgap := innerOptimalValue_sub_innerObj_eq hlam hPR q hy
  have h0 : lam * ∑ r : R, PR r * (y r / optInnerPolicy lam PR q r - 1 -
      Real.log (y r / optInnerPolicy lam PR q r)) = 0 := by linarith
  rw [mul_eq_zero, or_iff_right hlam.ne', Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    mul_nonneg (hPR.1 r).le (sub_one_sub_log_nonneg (div_pos (hy.1 r) (hyStar.1 r)))] at h0
  ext r; have hr := h0 r (Finset.mem_univ r)
  rw [mul_eq_zero, or_iff_right (hPR.1 r).ne'] at hr
  have hrat_pos : 0 < y r / optInnerPolicy lam PR q r := div_pos (hy.1 r) (hyStar.1 r)
  have hle : y r / optInnerPolicy lam PR q r - 1 ≤ Real.log (y r / optInnerPolicy lam PR q r) := by
    linarith
  have heq_one : y r / optInnerPolicy lam PR q r = 1 := by
    by_contra hne
    exact absurd hle (not_le_of_gt (Real.log_lt_sub_one_of_pos hrat_pos hne))
  exact (div_eq_one_iff_eq (hyStar.1 r).ne').mp heq_one

/-- Supremum formula for the inner forward-KL regularized subproblem $U_h$. -/
theorem csSup_innerObj_eq {lam : ℝ} {PR : R → ℝ}
    (hlam : 0 < lam) (hPR : IsPosProbVec PR) (q : R → ℝ) :
    sSup { (∑ r : R, q r * y r) - lam * InformationTheory.discreteKLDiv PR y |
        (y : R → ℝ) (_ : IsPosProbVec y) } = innerOptimalValue lam PR q :=
  IsGreatest.csSup_eq ⟨⟨optInnerPolicy lam PR q, isPosProbVec_optInnerPolicy hlam hPR q,
    innerObj_optInnerPolicy_eq hlam hPR q⟩, by
      rintro _ ⟨y, hy, rfl⟩; exact innerObj_le_innerOptimalValue hlam hPR q hy⟩

end InnerForwardKL

private lemma exp_add_mul_log_div {τH : ℝ} (hτ : 0 < τH) {p u : ℝ} (hp : 0 < p) :
    Real.exp ((u + τH * Real.log p) / τH) = p * Real.exp (u / τH) := by
  rw [add_div, mul_div_cancel_left₀ _ hτ.ne', Real.exp_add, Real.exp_log hp, mul_comm]

section OuterAndJointOptimality

variable {H : Type*} [Fintype H]

/-- Optimal outer reverse-KL hotspot policy
$\bar{\pi}_H(h) = \frac{P_H(h)\,\exp(U(h)/\tau_H)}{\sum_{h' \in H} P_H(h')\,\exp(U(h')/\tau_H)}$. -/
def optOuterPolicy (τH : ℝ) (PH U : H → ℝ) (h : H) : ℝ :=
  PH h * Real.exp (U h / τH) / ∑ h' : H, PH h' * Real.exp (U h' / τH)
lemma optOuterPolicy_def (τH : ℝ) (PH U : H → ℝ) (h : H) :
    optOuterPolicy τH PH U h =
      PH h * Real.exp (U h / τH) / ∑ h' : H, PH h' * Real.exp (U h' / τH) := rfl

/-- Optimal outer reverse-KL log-sum-exp value
$G_s(q) = \tau_H \log \sum_{h \in H} P_H(h)\,\exp(U(h)/\tau_H)$. -/
def outerOptimalValue (τH : ℝ) (PH U : H → ℝ) : ℝ :=
  τH * Real.log (∑ h : H, PH h * Real.exp (U h / τH))
lemma outerOptimalValue_def (τH : ℝ) (PH U : H → ℝ) :
    outerOptimalValue τH PH U = τH * Real.log (∑ h : H, PH h * Real.exp (U h / τH)) := rfl

/-- For $\tau_H > 0$ and `IsPosProbVec PH`, `optOuterPolicy` equals shifted `gibbsWeight`. -/
theorem optOuterPolicy_eq_gibbsWeight {τH : ℝ} (hτ : 0 < τH) {PH : H → ℝ}
    (hPH : IsPosProbVec PH) (U : H → ℝ) :
    optOuterPolicy τH PH U =
      ProbabilityTheory.gibbsWeight τH (fun h ↦ U h + τH * Real.log (PH h)) := by
  ext h
  simp only [optOuterPolicy, ProbabilityTheory.gibbsWeight_def, exp_add_mul_log_div hτ (hPH.1 _)]

/-- For $\tau_H > 0$ and `IsPosProbVec PH`, `outerOptimalValue` equals shifted `softMax`. -/
theorem outerOptimalValue_eq_softMax {τH : ℝ} (hτ : 0 < τH) {PH : H → ℝ}
    (hPH : IsPosProbVec PH) (U : H → ℝ) :
    outerOptimalValue τH PH U =
      ProbabilityTheory.softMax τH (fun h ↦ U h + τH * Real.log (PH h)) := by
  simp only [outerOptimalValue, ProbabilityTheory.softMax_def, exp_add_mul_log_div hτ (hPH.1 _)]

/-- For `IsPosProbVec PH` on nonempty finite `H`, `optOuterPolicy` is positive on the simplex. -/
theorem isPosProbVec_optOuterPolicy [Nonempty H] (τH : ℝ) {PH : H → ℝ}
    (hPH : IsPosProbVec PH) (U : H → ℝ) : IsPosProbVec (optOuterPolicy τH PH U) := by
  have hZ : 0 < ∑ h' : H, PH h' * Real.exp (U h' / τH) :=
    Finset.sum_pos (fun h' _ ↦ mul_pos (hPH.1 h') (Real.exp_pos _)) Finset.univ_nonempty
  refine ⟨fun h ↦ div_pos (mul_pos (hPH.1 h) (Real.exp_pos _)) hZ, ?_⟩
  simp only [optOuterPolicy, ← Finset.sum_div, div_self hZ.ne']

end OuterAndJointOptimality

private lemma outerOptimalValue_sub_outerObj_eq {H : Type*} [Fintype H] [Nonempty H]
    {τH : ℝ} (hτ : 0 < τH) {PH : H → ℝ} (hPH : IsPosProbVec PH) (U : H → ℝ)
    {piH : H → ℝ} (hpiH : ProbabilityTheory.IsProbDist piH) :
    outerOptimalValue τH PH U -
        ((∑ h : H, piH h * U h) - τH * InformationTheory.discreteKLDiv piH PH) =
      τH * InformationTheory.discreteKLDiv piH (optOuterPolicy τH PH U) := by
  set Z := ∑ h' : H, PH h' * Real.exp (U h' / τH)
  have hZ := Finset.sum_pos (fun h' (_ : h' ∈ Finset.univ) ↦
    mul_pos (hPH.1 h') (Real.exp_pos (U h' / τH))) Finset.univ_nonempty
  have hpoint : ∀ h : H, τH * (piH h * Real.log (piH h / optOuterPolicy τH PH U h)) =
      piH h * (τH * Real.log Z) - piH h * U h + τH * (piH h * Real.log (piH h / PH h)) := fun h ↦ by
    rcases eq_or_ne (piH h) 0 with hp0 | hp_ne
    · simp [hp0]
    · have hPHh := hPH.1 h; have hexp := Real.exp_pos (U h / τH)
      have hrat : piH h / optOuterPolicy τH PH U h =
          (piH h / PH h) * (Z / Real.exp (U h / τH)) := by
        dsimp [optOuterPolicy, Z]
        have := hPHh.ne'; have := hexp.ne'; have := hZ.ne'; field_simp
      rw [hrat, Real.log_mul (div_ne_zero hp_ne hPHh.ne') (div_pos hZ hexp).ne',
        Real.log_div hZ.ne' hexp.ne', Real.log_exp]
      have : τH * (piH h * (U h / τH)) = piH h * U h := by have := hτ.ne'; field_simp
      linarith
  conv_rhs => rw [InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [hpiH.2, one_mul, ← InformationTheory.discreteKLDiv_eq_sum, outerOptimalValue]; ring

/-- Complete nested decomposition, global optimality, uniqueness, and supremum attainment for the
hierarchical forward/reverse-KL regularized policy optimization problem $G_s(q)$. -/
theorem proposition_one_pi_ref {H R : Type*} [Fintype H] [Nonempty H] [Fintype R] [Nonempty R]
    {τH : ℝ} (hτ : 0 < τH) {PH : H → ℝ} (hPH : IsPosProbVec PH)
    {lamR : H → ℝ} (hlamR : ∀ h, 0 < lamR h) {PR : H → R → ℝ} (hPR : ∀ h, IsPosProbVec (PR h))
    (q : H → R → ℝ) :
    let U : H → ℝ := fun h ↦ innerOptimalValue (lamR h) (PR h) (q h)
    let barPiH : H → ℝ := optOuterPolicy τH PH U
    let barPiR : H → R → ℝ := fun h ↦ optInnerPolicy (lamR h) (PR h) (q h)
    (IsPosProbVec barPiH ∧ ∀ h, IsPosProbVec (barPiR h)) ∧
      regularizedPolicyObj τH PH lamR PR q barPiH barPiR = outerOptimalValue τH PH U ∧
      (∀ (piH : H → ℝ) (piR : H → R → ℝ), ProbabilityTheory.IsProbDist piH →
        (∀ h, IsPosProbVec (piR h)) →
        regularizedPolicyObj τH PH lamR PR q piH piR ≤ outerOptimalValue τH PH U ∧
          (regularizedPolicyObj τH PH lamR PR q piH piR = outerOptimalValue τH PH U ↔
            piH = barPiH ∧ piR = barPiR)) ∧
      sSup { regularizedPolicyObj τH PH lamR PR q piH piR |
        (piH : H → ℝ) (piR : H → R → ℝ)
        (_ : ProbabilityTheory.IsProbDist piH) (_ : ∀ h, IsPosProbVec (piR h)) } =
        outerOptimalValue τH PH U := by
  intro U barPiH barPiR
  have hbarH := isPosProbVec_optOuterPolicy τH hPH U
  have hbarR := fun h ↦ isPosProbVec_optInnerPolicy (hlamR h) (hPR h) (q h)
  have hgap : ∀ (piH : H → ℝ) (piR : H → R → ℝ), ProbabilityTheory.IsProbDist piH →
      outerOptimalValue τH PH U - regularizedPolicyObj τH PH lamR PR q piH piR =
        τH * InformationTheory.discreteKLDiv piH barPiH +
          ∑ h, piH h * (U h - ((∑ r, q h r * piR h r) -
            lamR h * InformationTheory.discreteKLDiv (PR h) (piR h))) := fun piH piR hpiH ↦ by
    have houter := outerOptimalValue_sub_outerObj_eq hτ hPH U hpiH
    have hsum : (∑ h, piH h * U h) - (∑ h, piH h * ((∑ r, q h r * piR h r) -
        lamR h * InformationTheory.discreteKLDiv (PR h) (piR h))) =
        ∑ h, piH h * (U h - ((∑ r, q h r * piR h r) -
          lamR h * InformationTheory.discreteKLDiv (PR h) (piR h))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [regularizedPolicyObj_eq]; linarith
  have hatt : regularizedPolicyObj τH PH lamR PR q barPiH barPiR = outerOptimalValue τH PH U := by
    have hg := hgap barPiH barPiR hbarH.isProbDist
    have hinner := fun h ↦ innerObj_optInnerPolicy_eq (hlamR h) (hPR h) (q h)
    dsimp only [barPiR, U] at hg
    simp only [InformationTheory.discreteKLDiv_self, mul_zero, zero_add, hinner, sub_self,
      Finset.sum_const_zero] at hg; linarith
  have hopt : ∀ (piH : H → ℝ) (piR : H → R → ℝ), ProbabilityTheory.IsProbDist piH →
      (∀ h, IsPosProbVec (piR h)) →
      regularizedPolicyObj τH PH lamR PR q piH piR ≤ outerOptimalValue τH PH U ∧
        (regularizedPolicyObj τH PH lamR PR q piH piR = outerOptimalValue τH PH U ↔
          piH = barPiH ∧ piR = barPiR) := fun piH piR hpiH hpiR ↦ by
    have hg := hgap piH piR hpiH
    have hkl_nn := mul_nonneg hτ.le (InformationTheory.discreteKLDiv_nonneg hpiH.1
      hbarH.isProbDist.1 hpiH.2 hbarH.2 fun h hh0 ↦ absurd hh0 (hbarH.1 h).ne')
    have hterm_nn := fun h ↦ mul_nonneg (hpiH.1 h)
      (sub_nonneg.mpr (innerObj_le_innerOptimalValue (hlamR h) (hPR h) (q h) (hpiR h)))
    have hsum_nn := Finset.sum_nonneg fun h (_ : h ∈ (Finset.univ : Finset H)) ↦ hterm_nn h
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hatt⟩⟩
    have hkl0 : τH * InformationTheory.discreteKLDiv piH barPiH = 0 := by linarith
    have hsum0 : ∑ h, piH h * (U h - ((∑ r, q h r * piR h r) -
        lamR h * InformationTheory.discreteKLDiv (PR h) (piR h))) = 0 := by linarith
    rw [mul_eq_zero, or_iff_right hτ.ne',
      InformationTheory.discreteKLDiv_eq_zero_iff_of_pos hpiH.1 hbarH.1 hpiH.2 hbarH.2] at hkl0
    subst hkl0; rw [Finset.sum_eq_zero_iff_of_nonneg fun h _ ↦ hterm_nn h] at hsum0
    refine ⟨rfl, funext fun h ↦ ?_⟩
    have hh := hsum0 h (Finset.mem_univ h)
    rw [mul_eq_zero, or_iff_right (hbarH.1 h).ne', sub_eq_zero] at hh
    exact (innerObj_eq_innerOptimalValue_iff (hlamR h) (hPR h) (q h) (hpiR h)).mp hh.symm
  refine ⟨⟨hbarH, hbarR⟩, hatt, hopt, IsGreatest.csSup_eq
    ⟨⟨barPiH, barPiR, hbarH.isProbDist, hbarR, hatt⟩, ?_⟩⟩
  rintro _ ⟨piH, piR, hpiH, hpiR, rfl⟩; exact (hopt piH piR hpiH hpiR).1

/-! ### 4. PUCT Partial-Derivative Equivalence -/

private lemma hasDerivAt_update_visit {R : Type*} [DecidableEq R] (n : R → ℕ) (a b : R) :
    HasDerivAt (fun x : ℝ ↦ Function.update (fun c ↦ (n c : ℝ)) a x b)
      (if b = a then 1 else 0) (n a : ℝ) := by
  by_cases hba : b = a
  · subst hba; simpa only [Function.update_self, ↓reduceIte] using hasDerivAt_id' (n b : ℝ)
  · simpa only [Function.update_of_ne hba, hba, ↓reduceIte] using
      hasDerivAt_const (n a : ℝ) (n b : ℝ)

section PUCTDerivativeEquivalence

variable {R : Type*} [Fintype R]

/-- Laplace-smoothed visit distribution $\hat{\pi}(b) = \frac{1 + n(b)}{|R| + \sum_c n(c)}$. -/
def smoothedVisitPolicy (n : R → ℝ) (b : R) : ℝ :=
  (1 + n b) / ((Fintype.card R : ℝ) + ∑ c : R, n c)
lemma smoothedVisitPolicy_def (n : R → ℝ) (b : R) :
    smoothedVisitPolicy n b = (1 + n b) / ((Fintype.card R : ℝ) + ∑ c : R, n c) := rfl

/-- Laplace-smoothed empirical visit distribution for integer counts $n : R \to \mathbb{N}$. -/
def smoothedNatVisitPolicy (n : R → ℕ) (b : R) : ℝ := smoothedVisitPolicy (fun c ↦ (n c : ℝ)) b
lemma smoothedNatVisitPolicy_def (n : R → ℕ) (b : R) :
    smoothedNatVisitPolicy n b = smoothedVisitPolicy (fun c ↦ (n c : ℝ)) b := rfl

/-- On nonempty finite `R`, `smoothedNatVisitPolicy n` is a strictly positive probability vector. -/
theorem isPosProbVec_smoothedNatVisitPolicy [Nonempty R] (n : R → ℕ) :
    IsPosProbVec (smoothedNatVisitPolicy n) := by
  set S : ℝ := (Fintype.card R : ℝ) + ∑ c : R, (n c : ℝ)
  have hS : 0 < S := add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr Fintype.card_pos) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  refine ⟨fun b ↦ div_pos (by positivity) hS, ?_⟩
  simp only [smoothedNatVisitPolicy, smoothedVisitPolicy, ← Finset.sum_div]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hS.ne'

private lemma hasDerivAt_smoothedVisitPolicy [Nonempty R] [DecidableEq R] (n : R → ℕ) (a b : R) :
    HasDerivAt (fun x : ℝ ↦ smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x) b)
      (((Fintype.card R : ℝ) + ∑ c : R, (n c : ℝ))⁻¹ *
        ((if b = a then 1 else 0) - smoothedNatVisitPolicy n b)) (n a : ℝ) := by
  set S : ℝ := (Fintype.card R : ℝ) + ∑ c : R, (n c : ℝ)
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr Fintype.card_pos) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hnum := (hasDerivAt_const (n a : ℝ) (1 : ℝ)).fun_add (hasDerivAt_update_visit n a b)
  have hden := (hasDerivAt_const (n a : ℝ) (Fintype.card R : ℝ)).fun_add
    (HasDerivAt.fun_sum fun c (_ : c ∈ (Finset.univ : Finset R)) ↦ hasDerivAt_update_visit n a c)
  have hden_val : (Fintype.card R : ℝ) +
      (∑ c : R, Function.update (fun c ↦ (n c : ℝ)) a (n a : ℝ) c) = S := by
    simp [Function.update_eq_self, S]
  refine (hnum.fun_div hden (hden_val ▸ hS_pos.ne')).congr_deriv ?_
  rw [hden_val, Function.update_eq_self, show (∑ c : R, if c = a then (1 : ℝ) else 0) = 1 by simp]
  dsimp [smoothedNatVisitPolicy, smoothedVisitPolicy, S]; have := hS_pos.ne'; field_simp; ring

/-- Exact partial derivative of the inner forward-KL regularized objective with respect to visit
count $n(a)$ at $\hat{\pi}$, expressed as an affine rescaling of `puctScore cPUCT PR Q n a`. -/
theorem deriv_innerObj_smoothedVisitPolicy [Nonempty R] [DecidableEq R] {PR : R → ℝ}
    (hPR : IsPosProbVec PR) (Q : R → ℝ) (n : R → ℕ) (cPUCT : ℝ) (a : R) :
    let S : ℝ := (Fintype.card R : ℝ) + ∑ b : R, (n b : ℝ)
    let lamN : ℝ := cPUCT * Real.sqrt (∑ b : R, (n b : ℝ)) / S
    deriv (fun x : ℝ ↦
      (∑ b : R, Q b * smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x) b) -
        lamN * InformationTheory.discreteKLDiv PR
          (smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x))) (n a : ℝ) =
      S⁻¹ * (puctScore cPUCT PR Q n a - ((∑ b : R, Q b * smoothedNatVisitPolicy n b) + lamN)) := by
  intro S lamN
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr Fintype.card_pos) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hpi_pos := isPosProbVec_smoothedNatVisitPolicy n
  simp_rw [InformationTheory.discreteKLDiv_eq_sum]
  have hlin : HasDerivAt
      (fun x : ℝ ↦ ∑ b, Q b * smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x) b)
      (S⁻¹ * (Q a - ∑ b, Q b * smoothedNatVisitPolicy n b)) (n a : ℝ) := by
    refine (HasDerivAt.fun_sum fun b (_ : b ∈ (Finset.univ : Finset R)) ↦
      (hasDerivAt_smoothedVisitPolicy n a b).const_mul (Q b)).congr_deriv ?_
    have hite : ∀ b : R, Q b * (S⁻¹ * ((if b = a then 1 else 0) - smoothedNatVisitPolicy n b)) =
        S⁻¹ * ((if b = a then Q b else 0) - Q b * smoothedNatVisitPolicy n b) := fun b ↦ by
      split_ifs <;> ring
    dsimp only [S] at hite ⊢; simp_rw [hite]; rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
  have hkl : HasDerivAt (fun x : ℝ ↦ ∑ b, PR b *
      Real.log (PR b / smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x) b))
      (S⁻¹ - PR a / (1 + (n a : ℝ))) (n a : ℝ) := by
    have hterm : ∀ b : R, HasDerivAt (fun x : ℝ ↦ PR b *
        Real.log (PR b / smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x) b))
        (PR b * (S⁻¹ - (if b = a then 1 else 0) / (1 + (n b : ℝ)))) (n a : ℝ) := fun b ↦ by
      have hπ : HasDerivAt
          (fun x : ℝ ↦ smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x) b)
          (S⁻¹ * ((if b = a then 1 else 0) - smoothedNatVisitPolicy n b)) (n a : ℝ) :=
        hasDerivAt_smoothedVisitPolicy n a b
      have hπ_val : smoothedVisitPolicy
          (Function.update (fun c ↦ (n c : ℝ)) a (n a : ℝ)) b = smoothedNatVisitPolicy n b := by
        rw [Function.update_eq_self, smoothedNatVisitPolicy]
      have hπ_pos := hpi_pos.1 b; have hPRb := hPR.1 b
      have hquot := (hasDerivAt_const (n a : ℝ) (PR b)).fun_div hπ (hπ_val ▸ hπ_pos.ne')
      refine ((hquot.log (hπ_val ▸ (div_pos hPRb hπ_pos).ne')).const_mul (PR b)).congr_deriv ?_
      rw [hπ_val]; have : 1 + (n b : ℝ) ≠ 0 := by positivity
      have := hS_pos.ne'; have := hPRb.ne'
      dsimp [smoothedNatVisitPolicy, smoothedVisitPolicy, S]; field_simp; ring
    refine (HasDerivAt.fun_sum fun b (_ : b ∈ (Finset.univ : Finset R)) ↦ hterm b).congr_deriv ?_
    have hite : ∀ b : R, PR b * (S⁻¹ - (if b = a then 1 else 0) / (1 + (n b : ℝ))) =
        PR b * S⁻¹ - (if b = a then PR b / (1 + (n b : ℝ)) else 0) := fun b ↦ by split_ifs <;> ring
    simp_rw [hite]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hPR.2, one_mul]; simp
  rw [(hlin.fun_sub (hkl.const_mul lamN)).deriv]; dsimp [puctScore, lamN]
  have : 1 + (n a : ℝ) ≠ 0 := by positivity
  have := hS_pos.ne'; field_simp; ring

/-- Action $a^* \in R$ maximizes the partial derivative of the inner forward-KL objective with
respect to visit count $n(a)$ at $\hat{\pi}$ if and only if $a^*$ maximizes `puctScore` over $R$. -/
theorem puctScore_argmax_iff_deriv_argmax [Nonempty R] [DecidableEq R] {PR : R → ℝ}
    (hPR : IsPosProbVec PR) (Q : R → ℝ) (n : R → ℕ) (cPUCT : ℝ) (aStar : R) :
    let S : ℝ := (Fintype.card R : ℝ) + ∑ b : R, (n b : ℝ)
    let lamN : ℝ := cPUCT * Real.sqrt (∑ b : R, (n b : ℝ)) / S
    let dObj : R → ℝ := fun a ↦ deriv (fun x : ℝ ↦
      (∑ b : R, Q b * smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x) b) -
        lamN * InformationTheory.discreteKLDiv PR
          (smoothedVisitPolicy (Function.update (fun c ↦ (n c : ℝ)) a x))) (n a : ℝ)
    (∀ a : R, dObj a ≤ dObj aStar) ↔
      ∀ a : R, puctScore cPUCT PR Q n a ≤ puctScore cPUCT PR Q n aStar := by
  intro S lamN dObj
  have hS_inv : 0 < S⁻¹ := inv_pos.mpr (add_pos_of_pos_of_nonneg
    (Nat.cast_pos.mpr Fintype.card_pos) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
  refine forall_congr' fun a ↦ ?_
  dsimp only [dObj]
  rw [deriv_innerObj_smoothedVisitPolicy hPR Q n cPUCT a,
    deriv_innerObj_smoothedVisitPolicy hPR Q n cPUCT aStar,
    mul_le_mul_iff_right₀ hS_inv, sub_le_sub_iff_right]

end PUCTDerivativeEquivalence

end Papers.arxiv_2510_23402

end
