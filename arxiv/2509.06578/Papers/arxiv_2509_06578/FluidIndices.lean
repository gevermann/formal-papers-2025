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

public import Papers.arxiv_2509_06578.Policies

/-!
# Fluid Sequence Indices and Thresholds

Candidate demand-point sequences and fluid-model service durations, rewards, average-reward
indices, and eligibility thresholds (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.candidateSeqs`: candidate non-empty distinct
  demand-point sequences $s = (s_1, \dots, s_m)$ with $1 \le m \le K$ and $s_1 \neq v(\mathbf{x})$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.fluidServiceTime`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.fluidReward`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.seqAvgReward`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.prefixAvgReward`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.seqWorkProp`: fluid quantities $T_j, R_j, \psi,
  \phi_j$, and $\xi$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.betaThreshold`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.gammaThreshold`: eligibility thresholds $\beta_j$
  and $\gamma$.

## Source correspondence

* Section 3.2, Equations `\label{Ts_eqn}`, and Appendix C Equation `\label{xi_eqn}` of
  `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open SimpleGraph

section FluidIndices

variable {V : Type*} [Fintype V]

/-- Candidate sequences $\mathcal{S}$ at state `x` for horizon $K$: all non-empty lists
$s = (s_1, \dots, s_m)$ of distinct demand points of length $1 \le m \le K$ whose first element
$s_1$ differs from the server's current node $v(\mathbf{x})$. -/
noncomputable def SchedulingNetwork.candidateSeqs (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) : Finset (List P.DemandPoint) := by
  classical
  exact (Finset.Icc 1 K).biUnion fun m ↦
    ((Finset.univ : Finset (Fin m → P.DemandPoint)).image List.ofFn).filter
      (fun s ↦ s.Nodup ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc)

@[simp]
lemma SchedulingNetwork.mem_candidateSeqs_iff (P : SchedulingNetwork V) {K : ℕ} {x : State P}
    {s : List P.DemandPoint} :
    s ∈ P.candidateSeqs K x ↔
      1 ≤ s.length ∧ s.length ≤ K ∧ s.Nodup ∧ ∀ i, s.head? = some i → (i : V) ≠ x.loc := by
  classical
  simp only [SchedulingNetwork.candidateSeqs, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, ⟨hm1, hmK⟩, ⟨f, rfl⟩, hnodup, hhead⟩
    exact ⟨by simpa using hm1, by simpa using hmK, hnodup, hhead⟩
  · rintro ⟨hs1, hsK, hnodup, hhead⟩
    refine ⟨s.length, ⟨hs1, hsK⟩, ⟨fun k ↦ s[k.1], List.ofFn_getElem⟩, hnodup, hhead⟩

lemma SchedulingNetwork.singleton_mem_candidateSeqs_iff (P : SchedulingNetwork V) {K : ℕ}
    {x : State P} {j : P.DemandPoint} :
    [j] ∈ P.candidateSeqs K x ↔ 1 ≤ K ∧ (j : V) ≠ x.loc := by
  simp

/-- Node $s_k$ preceding the $(k+1)$-th stop in sequence $s$ ($s_0 = v(\mathbf{x})$, and
$s_k = (s[k-1] : V)$ for $1 \le k \le |s|$). -/
def seqPrevNode (P : SchedulingNetwork V) (x : State P) (s : List P.DemandPoint) : ℕ → V
  | 0 => x.loc
  | k + 1 =>
    match s[k]? with
    | some j => (j : V)
    | none => x.loc

@[simp]
lemma seqPrevNode_zero (P : SchedulingNetwork V) (x : State P) (s : List P.DemandPoint) :
    seqPrevNode P x s 0 = x.loc := by
  rfl

lemma seqPrevNode_succ_of_lt (P : SchedulingNetwork V) (x : State P) (s : List P.DemandPoint)
    {k : ℕ} (hk : k < s.length) :
    seqPrevNode P x s (k + 1) = (s[k] : V) := by
  simp [seqPrevNode, hk]

/-- Expected fluid travel time $\delta(s_{k}, s_{k+1}) / \tau$ for the $(k+1)$-th leg of `s`
(0-indexed $k < |s|$, and $0$ for $k \ge |s|$). -/
noncomputable def SchedulingNetwork.stepSwitchTime (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (k : ℕ) : ℝ :=
  if hk : k < s.length then
    (P.graph.dist (seqPrevNode P x s k) (s[k] : V) : ℝ) / P.switchRate
  else 0

lemma SchedulingNetwork.stepSwitchTime_of_lt (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) {k : ℕ} (hk : k < s.length) :
    P.stepSwitchTime x s k =
      (P.graph.dist (seqPrevNode P x s k) (s[k] : V) : ℝ) / P.switchRate := by
  simp [SchedulingNetwork.stepSwitchTime, hk]

lemma SchedulingNetwork.stepSwitchTime_of_ge (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) {k : ℕ} (hk : s.length ≤ k) :
    P.stepSwitchTime x s k = 0 := by
  have hnot : ¬ k < s.length := not_lt.mpr hk
  simp [SchedulingNetwork.stepSwitchTime, hnot]

lemma SchedulingNetwork.stepSwitchTime_nonneg (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (k : ℕ) : 0 ≤ P.stepSwitchTime x s k := by
  unfold SchedulingNetwork.stepSwitchTime
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt P.switchRate_pos)
  · exact le_rfl

/-- Fluid exhaustive service duration $T_{j+1}(\mathbf{x}, s, t)$ at the $(j+1)$-th stop of `s`
(0-indexed $0 \le j < |s|$, and $0$ for $j \ge |s|$), given initial idle time $t$:
$T_j(\mathbf{x}, s, t) = \frac{x_{s_j} + \lambda_{s_j} [t + \sum_{k < j} (\delta/\tau + T_k) +
\delta(s_{j-1}, s_j)/\tau]}{\mu_{s_j} - \lambda_{s_j}}$. -/
noncomputable def SchedulingNetwork.fluidServiceTime (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : ℕ → ℝ
  | j =>
    if hj : j < s.length then
      ((x.queue s[j] : ℝ) + P.lam s[j] * (t +
        ((Finset.range j).attach.sum fun u ↦
          have : u.1 < j := Finset.mem_range.mp u.2
          P.stepSwitchTime x s u.1 + P.fluidServiceTime x s t u.1) +
        P.stepSwitchTime x s j)) / (P.mu s[j] - P.lam s[j])
    else 0
termination_by j => j

lemma SchedulingNetwork.fluidServiceTime_of_lt (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) {j : ℕ} (hj : j < s.length) :
    P.fluidServiceTime x s t j =
      ((x.queue s[j] : ℝ) + P.lam s[j] * (t +
        (∑ k ∈ Finset.range j, (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)) +
        P.stepSwitchTime x s j)) / (P.mu s[j] - P.lam s[j]) := by
  rw [SchedulingNetwork.fluidServiceTime, dite_eq_left hj]
  congr 5
  exact Finset.sum_attach (Finset.range j)
    (fun k ↦ P.stepSwitchTime x s k + P.fluidServiceTime x s t k)

lemma SchedulingNetwork.fluidServiceTime_of_ge (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) {j : ℕ} (hj : s.length ≤ j) :
    P.fluidServiceTime x s t j = 0 := by
  have hnot : ¬ j < s.length := not_lt.mpr hj
  rw [SchedulingNetwork.fluidServiceTime, dite_eq_right hnot]

/-- Fluid reward $R_{j+1}(\mathbf{x}, s, t) = c_{s_{j+1}} \mu_{s_{j+1}} T_{j+1}(\mathbf{x}, s, t)$
earned while serving the $(j+1)$-th stop of `s` (0-indexed $0 \le j < |s|$). -/
noncomputable def SchedulingNetwork.fluidReward (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) (j : ℕ) : ℝ :=
  if hj : j < s.length then
    P.cost s[j] * P.mu s[j] * P.fluidServiceTime x s t j
  else 0

lemma SchedulingNetwork.fluidReward_of_lt (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) {j : ℕ} (hj : j < s.length) :
    P.fluidReward x s t j = P.cost s[j] * P.mu s[j] * P.fluidServiceTime x s t j := by
  simp [SchedulingNetwork.fluidReward, hj]

lemma SchedulingNetwork.fluidReward_of_ge (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) {j : ℕ} (hj : s.length ≤ j) :
    P.fluidReward x s t j = 0 := by
  have hnot : ¬ j < s.length := not_lt.mpr hj
  simp [SchedulingNetwork.fluidReward, hnot]

/-- Fluid total elapsed time
$t + \sum_{k=1}^{|s|} (\delta(s_{k-1}, s_k)/\tau + T_k(\mathbf{x},s,t))$ for sequence `s`. -/
noncomputable def SchedulingNetwork.seqTotalTime (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : ℝ :=
  t + ∑ k ∈ Finset.range s.length, (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)

lemma SchedulingNetwork.seqTotalTime_def (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) :
    P.seqTotalTime x s t =
      t + ∑ k ∈ Finset.range s.length, (P.stepSwitchTime x s k + P.fluidServiceTime x s t k) := by
  rfl

/-- Sequence average reward index $\psi(\mathbf{x}, s, t)$ (Equation `\label{psi_eqn}`). -/
noncomputable def SchedulingNetwork.seqAvgReward (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range s.length, P.fluidReward x s t k) / P.seqTotalTime x s t

lemma SchedulingNetwork.seqAvgReward_def (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) :
    P.seqAvgReward x s t =
      (∑ k ∈ Finset.range s.length, P.fluidReward x s t k) /
      (t + ∑ k ∈ Finset.range s.length,
        (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)) := by
  rfl

/-- Truncated return-trip average reward $\phi_{j+1}(\mathbf{x}, s, t)$ for the first $j+1$ stops
of `s` followed by returning to $v(\mathbf{x})$ (Equation `\label{phi_eqn}`,
0-indexed $j < |s|$). -/
noncomputable def SchedulingNetwork.prefixAvgReward (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) (j : ℕ) : ℝ :=
  if hj : j < s.length then
    (∑ k ∈ Finset.range (j + 1), P.fluidReward x s t k) /
      (t + (∑ k ∈ Finset.range (j + 1), (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)) +
        (P.graph.dist (s[j] : V) x.loc : ℝ) / P.switchRate)
  else 0

lemma SchedulingNetwork.prefixAvgReward_of_lt (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) {j : ℕ} (hj : j < s.length) :
    P.prefixAvgReward x s t j =
      (∑ k ∈ Finset.range (j + 1), P.fluidReward x s t k) /
      (t + (∑ k ∈ Finset.range (j + 1), (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)) +
        (P.graph.dist (s[j] : V) x.loc : ℝ) / P.switchRate) := by
  simp [SchedulingNetwork.prefixAvgReward, hj]

/-- Processing-time proportion $\xi(\mathbf{x}, s, t) = \frac{\sum_{k=1}^{|s|} T_k(\mathbf{x},s,t)}
{t + \sum_{k=1}^{|s|} [\delta(s_{k-1},s_k)/\tau + T_k(\mathbf{x},s,t)]}$ (Equation
`\label{xi_eqn}`). -/
noncomputable def SchedulingNetwork.seqWorkProp (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k) / P.seqTotalTime x s t

lemma SchedulingNetwork.seqWorkProp_def (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) :
    P.seqWorkProp x s t =
      (∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k) /
      (t + ∑ k ∈ Finset.range s.length,
        (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)) := by
  rfl

/-- Non-empty demand-point eligibility threshold $\beta_{j+1}(\mathbf{x}, s, t)$
(Equation `\label{beta_eqn}`, 0-indexed $j < |s|$). -/
noncomputable def SchedulingNetwork.betaThreshold (P : SchedulingNetwork V) (x : State P)
    (hD : x.loc ∈ P.demandPoints) (s : List P.DemandPoint) (t : ℝ) (j : ℕ) : ℝ := by
  classical
  exact if hj : j < s.length then
    if ∀ u ∈ s.take (j + 1), (u : V) ≠ x.loc then
      ((∑ k ∈ Finset.range (j + 1), P.fluidReward x s t k) /
        (∑ k ∈ Finset.range (j + 1), P.fluidServiceTime x s t k)) * P.trafficIntensity +
        P.cost ⟨x.loc, hD⟩ * P.mu ⟨x.loc, hD⟩ * (1 - P.trafficIntensity)
    else 0
  else 0

lemma SchedulingNetwork.betaThreshold_of_notMem (P : SchedulingNetwork V) (x : State P)
    (hD : x.loc ∈ P.demandPoints) (s : List P.DemandPoint) (t : ℝ) {j : ℕ}
    (hj : j < s.length) (h : ∀ u ∈ s.take (j + 1), (u : V) ≠ x.loc) :
    P.betaThreshold x hD s t j =
      ((∑ k ∈ Finset.range (j + 1), P.fluidReward x s t k) /
        (∑ k ∈ Finset.range (j + 1), P.fluidServiceTime x s t k)) * P.trafficIntensity +
        P.cost ⟨x.loc, hD⟩ * P.mu ⟨x.loc, hD⟩ * (1 - P.trafficIntensity) := by
  classical
  unfold SchedulingNetwork.betaThreshold
  rw [dite_eq_left hj, ite_eq_left h]

lemma SchedulingNetwork.betaThreshold_of_mem (P : SchedulingNetwork V) (x : State P)
    (hD : x.loc ∈ P.demandPoints) (s : List P.DemandPoint) (t : ℝ) {j : ℕ}
    (hj : j < s.length) (h : ¬ ∀ u ∈ s.take (j + 1), (u : V) ≠ x.loc) :
    P.betaThreshold x hD s t j = 0 := by
  classical
  unfold SchedulingNetwork.betaThreshold
  rw [dite_eq_left hj, ite_eq_right h]

/-- High-priority threshold $\gamma(\mathbf{x}, s, t) =
\frac{\sum_{k=1}^{|s|} R_k(\mathbf{x},s,t)}{\sum_{k=1}^{|s|} T_k(\mathbf{x},s,t)} \rho$
(Equation `\label{gamma_eqn}`). -/
noncomputable def SchedulingNetwork.gammaThreshold (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) : ℝ :=
  ((∑ k ∈ Finset.range s.length, P.fluidReward x s t k) /
    (∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k)) * P.trafficIntensity

lemma SchedulingNetwork.gammaThreshold_def (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) (t : ℝ) :
    P.gammaThreshold x s t =
      ((∑ k ∈ Finset.range s.length, P.fluidReward x s t k) /
        (∑ k ∈ Finset.range s.length, P.fluidServiceTime x s t k)) * P.trafficIntensity := by
  rfl

/-- Shifting the starting node from `x.loc` to the first stop `i` of `i :: tail` is equivalent to
adding initial idle time $\delta(v(\mathbf{x}), i) / \tau$ at state `x.moveTo P i`. -/
lemma SchedulingNetwork.fluidServiceTime_cons_eq_moveTo (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) (tail : List P.DemandPoint) (t : ℝ) (j : ℕ) :
    P.fluidServiceTime x (i :: tail) t j =
      P.fluidServiceTime (x.moveTo P i) (i :: tail)
        (t + (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let s := i :: tail
    let y := x.moveTo P i
    let t' := t + (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate
    by_cases hj : j < s.length
    · rw [P.fluidServiceTime_of_lt x s t hj, P.fluidServiceTime_of_lt y s t' hj]
      have hsw0_x : P.stepSwitchTime x s 0 = (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate := by
        rw [P.stepSwitchTime_of_lt x s (Nat.zero_lt_succ tail.length)]
        rfl
      have hsw0_y : P.stepSwitchTime y s 0 = 0 := by
        rw [P.stepSwitchTime_of_lt y s (Nat.zero_lt_succ tail.length)]
        simp [seqPrevNode, y, s]
      have hsw_pos : ∀ {k : ℕ}, 0 < k → P.stepSwitchTime x s k = P.stepSwitchTime y s k := by
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          by_cases hklt : k' + 1 < s.length
          · have hk' : k' < s.length := Nat.lt_of_succ_lt hklt
            rw [P.stepSwitchTime_of_lt x s hklt, P.stepSwitchTime_of_lt y s hklt,
              seqPrevNode_succ_of_lt P x s hk', seqPrevNode_succ_of_lt P y s hk']
          · rw [P.stepSwitchTime_of_ge x s (not_lt.mp hklt),
              P.stepSwitchTime_of_ge y s (not_lt.mp hklt)]
      cases j with
      | zero =>
        simp [y, t', hsw0_x, hsw0_y]
      | succ j' =>
        have hsum : t + (∑ k ∈ Finset.range (j' + 1),
              (P.stepSwitchTime x s k + P.fluidServiceTime x s t k)) =
            t' + (∑ k ∈ Finset.range (j' + 1),
              (P.stepSwitchTime y s k + P.fluidServiceTime y s t' k)) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have h0 : P.fluidServiceTime x s t 0 = P.fluidServiceTime y s t' 0 :=
            ih 0 (Nat.zero_lt_succ j')
          have hrest : ∑ k ∈ Finset.range j',
                (P.stepSwitchTime x s (k + 1) + P.fluidServiceTime x s t (k + 1)) =
              ∑ k ∈ Finset.range j',
                (P.stepSwitchTime y s (k + 1) + P.fluidServiceTime y s t' (k + 1)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hsw_pos (Nat.succ_pos k),
              ih (k + 1) (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1)]
          rw [hrest, h0, hsw0_x, hsw0_y]
          dsimp [t']
          ring
        have hlast : P.stepSwitchTime x s (j' + 1) = P.stepSwitchTime y s (j' + 1) :=
          hsw_pos (Nat.succ_pos j')
        have hq : y.queue = x.queue := State.moveTo_queue P x i
        rw [hq, hlast]
        congr 3
        linarith [hsum]
    · rw [P.fluidServiceTime_of_ge x s t (not_lt.mp hj),
        P.fluidServiceTime_of_ge y s t' (not_lt.mp hj)]

lemma SchedulingNetwork.seqTotalTime_cons_eq_moveTo (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) (tail : List P.DemandPoint) (t : ℝ) :
    P.seqTotalTime x (i :: tail) t =
      P.seqTotalTime (x.moveTo P i) (i :: tail)
        (t + (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate) := by
  let s := i :: tail
  let y := x.moveTo P i
  let t' := t + (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate
  unfold SchedulingNetwork.seqTotalTime
  change t + ∑ k ∈ Finset.range (tail.length + 1),
      (P.stepSwitchTime x s k + P.fluidServiceTime x s t k) =
    t' + ∑ k ∈ Finset.range (tail.length + 1),
      (P.stepSwitchTime y s k + P.fluidServiceTime y s t' k)
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hsw0_x : P.stepSwitchTime x s 0 = (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate := by
    rw [P.stepSwitchTime_of_lt x s (Nat.zero_lt_succ tail.length)]
    rfl
  have hsw0_y : P.stepSwitchTime y s 0 = 0 := by
    rw [P.stepSwitchTime_of_lt y s (Nat.zero_lt_succ tail.length)]
    simp [seqPrevNode, y, s]
  have h0 : P.fluidServiceTime x s t 0 = P.fluidServiceTime y s t' 0 :=
    P.fluidServiceTime_cons_eq_moveTo x i tail t 0
  have hrest : ∑ k ∈ Finset.range tail.length,
        (P.stepSwitchTime x s (k + 1) + P.fluidServiceTime x s t (k + 1)) =
      ∑ k ∈ Finset.range tail.length,
        (P.stepSwitchTime y s (k + 1) + P.fluidServiceTime y s t' (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k + 1 < s.length := Nat.add_lt_add_right (Finset.mem_range.mp hk) 1
    have hk' : k < s.length := Nat.lt_of_succ_lt hklt
    have hsw : P.stepSwitchTime x s (k + 1) = P.stepSwitchTime y s (k + 1) := by
      rw [P.stepSwitchTime_of_lt x s hklt, P.stepSwitchTime_of_lt y s hklt,
        seqPrevNode_succ_of_lt P x s hk', seqPrevNode_succ_of_lt P y s hk']
    rw [hsw, P.fluidServiceTime_cons_eq_moveTo x i tail t (k + 1)]
  rw [hrest, h0, hsw0_x, hsw0_y]
  dsimp [t']
  ring

lemma SchedulingNetwork.seqAvgReward_cons_eq_moveTo (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) (tail : List P.DemandPoint) (t : ℝ) :
    P.seqAvgReward x (i :: tail) t =
      P.seqAvgReward (x.moveTo P i) (i :: tail)
        (t + (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate) := by
  unfold SchedulingNetwork.seqAvgReward
  rw [P.seqTotalTime_cons_eq_moveTo]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < (i :: tail).length := Finset.mem_range.mp hk
  rw [P.fluidReward_of_lt _ _ _ hklt, P.fluidReward_of_lt _ _ _ hklt,
    P.fluidServiceTime_cons_eq_moveTo]

lemma SchedulingNetwork.seqWorkProp_cons_eq_moveTo (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) (tail : List P.DemandPoint) (t : ℝ) :
    P.seqWorkProp x (i :: tail) t =
      P.seqWorkProp (x.moveTo P i) (i :: tail)
        (t + (P.graph.dist x.loc (i : V) : ℝ) / P.switchRate) := by
  unfold SchedulingNetwork.seqWorkProp
  rw [P.seqTotalTime_cons_eq_moveTo]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact P.fluidServiceTime_cons_eq_moveTo x i tail t k

end FluidIndices

end Papers.arxiv_2509_06578
