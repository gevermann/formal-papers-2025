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

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2509_06578.FluidIndices

/-!
# $K$-Stop, $(K \text{ from } L)$-Stop, and DVO Heuristics

Definitions of the $K$-stop, impartial and stratified $(K \text{ from } L)$-stop, and DVO
heuristic scheduling policies (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.kStopPolicy`: stationary $K$-stop heuristic policy.
* `Papers.arxiv_2509_06578.SchedulingNetwork.kFromLImpartialPolicy`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.kFromLStratifiedPolicy`: impartial and stratified
  $(K \text{ from } L)$-stop heuristic policies.
* `Papers.arxiv_2509_06578.SchedulingNetwork.dvoAdmissiblePolicy`: non-interruptible DVO
  heuristic formulated as a history-dependent `AdmissiblePolicy`.

## Source correspondence

* Section 3.1 and Appendix B.
* Section 3.2.
* Section 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open SimpleGraph

section KStopHeuristic

variable {V : Type*} [Fintype V]

/-- Lexicographic score key `(toDual (ψ(x, s, 0)), s)` used to select the sequence maximizing
$\psi(\mathbf{x}, s, 0)$ with ties broken lexicographically via the priority order on $D$. -/
noncomputable def seqScoreKey (P : SchedulingNetwork V) (x : State P)
    (s : List P.DemandPoint) : (ℝ)ᵒᵈ ×ₗ List P.DemandPoint :=
  toLex (OrderDual.toDual (P.seqAvgReward x s 0), s)

/-- Sequence $s^* \in \sigma$ maximizing $\psi(\mathbf{x}, s, 0)$ with lexicographic priority
tie-breaking. -/
noncomputable def SchedulingNetwork.selectBestSeq [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (σ : Finset (List P.DemandPoint)) (hσ : σ.Nonempty) : List P.DemandPoint := by
  classical
  exact (ofLex ((σ.image (seqScoreKey P x)).min' (hσ.image _))).2

lemma SchedulingNetwork.selectBestSeq_mem [LinearOrder V] (P : SchedulingNetwork V) (x : State P)
    (σ : Finset (List P.DemandPoint)) (hσ : σ.Nonempty) :
    P.selectBestSeq x σ hσ ∈ σ := by
  classical
  have hmem := Finset.min'_mem (σ.image (seqScoreKey P x)) (hσ.image _)
  rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
  unfold SchedulingNetwork.selectBestSeq
  rw [← heq]
  exact hs

lemma SchedulingNetwork.seqScoreKey_selectBestSeq [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (σ : Finset (List P.DemandPoint)) (hσ : σ.Nonempty) :
    seqScoreKey P x (P.selectBestSeq x σ hσ) =
      (σ.image (seqScoreKey P x)).min' (hσ.image _) := by
  classical
  have hmem := Finset.min'_mem (σ.image (seqScoreKey P x)) (hσ.image _)
  rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
  have hs : P.selectBestSeq x σ hσ = s := by
    unfold SchedulingNetwork.selectBestSeq
    rw [← heq]
    rfl
  rw [hs, heq]

lemma SchedulingNetwork.seqAvgReward_le_selectBestSeq [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (σ : Finset (List P.DemandPoint)) (hσ : σ.Nonempty)
    {s : List P.DemandPoint} (hs : s ∈ σ) :
    P.seqAvgReward x s 0 ≤ P.seqAvgReward x (P.selectBestSeq x σ hσ) 0 := by
  classical
  have hle : seqScoreKey P x (P.selectBestSeq x σ hσ) ≤ seqScoreKey P x s := by
    rw [P.seqScoreKey_selectBestSeq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
  · exact le_of_lt (OrderDual.toDual_lt_toDual.mp hlt)
  · exact le_of_eq (OrderDual.toDual_inj.mp heq).symm

lemma SchedulingNetwork.selectBestSeq_le_of_seqAvgReward_eq [LinearOrder V]
    (P : SchedulingNetwork V) (x : State P) (σ : Finset (List P.DemandPoint)) (hσ : σ.Nonempty)
    {s : List P.DemandPoint} (hs : s ∈ σ)
    (heq : P.seqAvgReward x s 0 = P.seqAvgReward x (P.selectBestSeq x σ hσ) 0) :
    P.selectBestSeq x σ hσ ≤ s := by
  classical
  have hle : seqScoreKey P x (P.selectBestSeq x σ hσ) ≤ seqScoreKey P x s := by
    rw [P.seqScoreKey_selectBestSeq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, hsle⟩
  · exfalso
    exact lt_irrefl _ (heq ▸ OrderDual.toDual_lt_toDual.mp hlt)
  · exact hsle

/-- Eligible sequences in Case 1 (non-empty demand point $v \in D$, $x_v > 0$) drawn from a
candidate pool `cand` (Step 1(b)). -/
noncomputable def SchedulingNetwork.eligibleCase1On (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) (x : State P) (hD : x.loc ∈ P.demandPoints) :
    Finset (List P.DemandPoint) := by
  classical
  exact cand.filter fun s ↦
    deriv (P.seqAvgReward x s) 0 ≤ 0 ∧
      ∀ j ∈ Finset.range s.length, P.betaThreshold x hD s 0 j ≤ P.prefixAvgReward x s 0 j

@[simp]
lemma SchedulingNetwork.mem_eligibleCase1On_iff (P : SchedulingNetwork V)
    {cand : Finset (List P.DemandPoint)} {x : State P} {hD : x.loc ∈ P.demandPoints}
    {s : List P.DemandPoint} :
    s ∈ P.eligibleCase1On cand x hD ↔
      s ∈ cand ∧ deriv (P.seqAvgReward x s) 0 ≤ 0 ∧
        ∀ j ∈ Finset.range s.length, P.betaThreshold x hD s 0 j ≤ P.prefixAvgReward x s 0 j := by
  classical
  simp [SchedulingNetwork.eligibleCase1On]

/-- High-priority eligible sequences $\sigma_1$ in Case 2 (empty demand point or intermediate
stage) drawn from a candidate pool `cand` (Step 2(c)). -/
noncomputable def SchedulingNetwork.sigma1On (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) (x : State P) : Finset (List P.DemandPoint) := by
  classical
  exact cand.filter fun s ↦
    deriv (P.seqAvgReward x s) 0 ≤ 0 ∧
      P.gammaThreshold x s 0 ≤ P.seqAvgReward x s 0 ∧
      (s.length = 1 ∨
        (2 ≤ s.length ∧
          ∀ i, s.head? = some i →
            P.gammaThreshold (x.moveTo P i) s 0 ≤ P.seqAvgReward (x.moveTo P i) s 0))

@[simp]
lemma SchedulingNetwork.mem_sigma1On_iff (P : SchedulingNetwork V)
    {cand : Finset (List P.DemandPoint)} {x : State P} {s : List P.DemandPoint} :
    s ∈ P.sigma1On cand x ↔
      s ∈ cand ∧ deriv (P.seqAvgReward x s) 0 ≤ 0 ∧
        P.gammaThreshold x s 0 ≤ P.seqAvgReward x s 0 ∧
        (s.length = 1 ∨
          (2 ≤ s.length ∧
            ∀ i, s.head? = some i →
              P.gammaThreshold (x.moveTo P i) s 0 ≤ P.seqAvgReward (x.moveTo P i) s 0)) := by
  classical
  simp [SchedulingNetwork.sigma1On]

/-- Low-priority eligible sequences $\sigma_2$ in Case 2 after promoting $\sigma_1$ (Steps
2(b)–2(c)). -/
noncomputable def SchedulingNetwork.sigma2On (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) (x : State P) : Finset (List P.DemandPoint) := by
  classical
  exact (cand.filter fun s ↦ deriv (P.seqAvgReward x s) 0 ≤ 0) \ P.sigma1On cand x

@[simp]
lemma SchedulingNetwork.mem_sigma2On_iff (P : SchedulingNetwork V)
    {cand : Finset (List P.DemandPoint)} {x : State P} {s : List P.DemandPoint} :
    s ∈ P.sigma2On cand x ↔
      (s ∈ cand ∧ deriv (P.seqAvgReward x s) 0 ≤ 0) ∧ s ∉ P.sigma1On cand x := by
  classical
  simp [SchedulingNetwork.sigma2On]

/-- Selected eligible set $\sigma$ at state `x` for candidate pool `cand` (Steps 1(b) and 2(d)). -/
noncomputable def SchedulingNetwork.eligibleSeqsOn (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) (x : State P) : Finset (List P.DemandPoint) := by
  classical
  exact if hD : x.loc ∈ P.demandPoints then
    if 1 ≤ x.queue ⟨x.loc, hD⟩ then
      P.eligibleCase1On cand x hD
    else
      if (P.sigma1On cand x).Nonempty then P.sigma1On cand x else P.sigma2On cand x
  else
    if (P.sigma1On cand x).Nonempty then P.sigma1On cand x else P.sigma2On cand x

lemma SchedulingNetwork.eligibleSeqsOn_of_demand_pos (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) {x : State P} (hD : x.loc ∈ P.demandPoints)
    (hq : 1 ≤ x.queue ⟨x.loc, hD⟩) :
    P.eligibleSeqsOn cand x = P.eligibleCase1On cand x hD := by
  classical
  simp [SchedulingNetwork.eligibleSeqsOn, hD, hq]

lemma SchedulingNetwork.eligibleSeqsOn_of_demand_zero (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) {x : State P} (hD : x.loc ∈ P.demandPoints)
    (hq : x.queue ⟨x.loc, hD⟩ = 0) :
    P.eligibleSeqsOn cand x =
      if (P.sigma1On cand x).Nonempty then P.sigma1On cand x else P.sigma2On cand x := by
  classical
  simp [SchedulingNetwork.eligibleSeqsOn, hD, hq]

lemma SchedulingNetwork.eligibleSeqsOn_of_notMem_demandPoints (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) {x : State P} (hN : x.loc ∉ P.demandPoints) :
    P.eligibleSeqsOn cand x =
      if (P.sigma1On cand x).Nonempty then P.sigma1On cand x else P.sigma2On cand x := by
  classical
  simp [SchedulingNetwork.eligibleSeqsOn, hN]

/-- Action chosen at state `x` by the sequence-heuristic rule over candidate pool `cand`
(Step 1(c) / Step 2(e)). -/
noncomputable def SchedulingNetwork.seqHeuristicActionOn [LinearOrder V] (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) (x : State P) : V := by
  classical
  exact if hσ : (P.eligibleSeqsOn cand x).Nonempty then
    match (P.selectBestSeq x (P.eligibleSeqsOn cand x) hσ).head? with
    | some j => P.shortestPathNext x.loc (j : V)
    | none => x.loc
  else x.loc

lemma SchedulingNetwork.seqHeuristicActionOn_def [LinearOrder V] (P : SchedulingNetwork V)
    (cand : Finset (List P.DemandPoint)) (x : State P) :
    P.seqHeuristicActionOn cand x =
      if hσ : (P.eligibleSeqsOn cand x).Nonempty then
        match (P.selectBestSeq x (P.eligibleSeqsOn cand x) hσ).head? with
        | some j => P.shortestPathNext x.loc (j : V)
        | none => x.loc
      else x.loc := by
  classical
  unfold SchedulingNetwork.seqHeuristicActionOn
  split_ifs <;> rfl

lemma SchedulingNetwork.seqHeuristicActionOn_mem_actionSet [LinearOrder V]
    (P : SchedulingNetwork V) (cand : Finset (List P.DemandPoint)) (x : State P) :
    P.seqHeuristicActionOn cand x ∈ P.actionSet x := by
  classical
  unfold SchedulingNetwork.seqHeuristicActionOn
  split_ifs with hσ
  · cases (P.selectBestSeq x (P.eligibleSeqsOn cand x) hσ).head? with
    | none => exact P.loc_mem_actionSet x
    | some j => exact P.shortestPathNext_mem_actionSet x (j : V)
  · exact P.loc_mem_actionSet x

/-- High-priority set $\sigma_1$ of the $K$-stop heuristic at state `x`. -/
noncomputable def SchedulingNetwork.kStopSigma1 (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) : Finset (List P.DemandPoint) :=
  P.sigma1On (P.candidateSeqs K x) x

lemma SchedulingNetwork.kStopSigma1_def (P : SchedulingNetwork V) (K : ℕ) (x : State P) :
    P.kStopSigma1 K x = P.sigma1On (P.candidateSeqs K x) x := by
  rfl

/-- Low-priority set $\sigma_2$ of the $K$-stop heuristic at state `x`. -/
noncomputable def SchedulingNetwork.kStopSigma2 (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) : Finset (List P.DemandPoint) :=
  P.sigma2On (P.candidateSeqs K x) x

lemma SchedulingNetwork.kStopSigma2_def (P : SchedulingNetwork V) (K : ℕ) (x : State P) :
    P.kStopSigma2 K x = P.sigma2On (P.candidateSeqs K x) x := by
  rfl

/-- Eligible sequence set $\sigma$ of the $K$-stop heuristic at state `x`. -/
noncomputable def SchedulingNetwork.kStopEligible (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) : Finset (List P.DemandPoint) :=
  P.eligibleSeqsOn (P.candidateSeqs K x) x

lemma SchedulingNetwork.kStopEligible_def (P : SchedulingNetwork V) (K : ℕ) (x : State P) :
    P.kStopEligible K x = P.eligibleSeqsOn (P.candidateSeqs K x) x := by
  rfl

/-- Stationary $K$-stop heuristic policy (Section 3.2). -/
noncomputable def SchedulingNetwork.kStopPolicy [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) : StationaryPolicy P where
  act x := P.seqHeuristicActionOn (P.candidateSeqs K x) x
  act_mem x := P.seqHeuristicActionOn_mem_actionSet (P.candidateSeqs K x) x

lemma SchedulingNetwork.kStopPolicy_apply [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) :
    P.kStopPolicy K x = P.seqHeuristicActionOn (P.candidateSeqs K x) x := by
  rfl

end KStopHeuristic

section KFromLHeuristic

/-- Partition of $D$ into clusters together with per-cluster quotas summing to $L$ for the
stratified $(K \text{ from } L)$-stop heuristic. -/
structure DemandClustering {V : Type*} [Fintype V] (P : SchedulingNetwork V) (L : ℕ) where
  /-- Number of clusters. -/
  numClusters : ℕ
  /-- Demand points belonging to cluster `c`. -/
  cluster : Fin numClusters → Finset P.DemandPoint
  /-- Pairwise disjointness of distinct clusters. -/
  pairwiseDisjoint : Pairwise fun c₁ c₂ ↦ Disjoint (cluster c₁) (cluster c₂)
  /-- Exhaustive cover $\bigcup_c \text{cluster}(c) = D$. -/
  cover_univ : ∀ j : P.DemandPoint, ∃ c : Fin numClusters, j ∈ cluster c
  /-- Pre-determined number of demand points selected from cluster `c`. -/
  quota : Fin numClusters → ℕ
  /-- Cluster quota does not exceed cluster size. -/
  quota_le_card : ∀ c, quota c ≤ (cluster c).card
  /-- Total selected demand points across all clusters equals $L$. -/
  sum_quota : ∑ c, quota c = L

variable {V : Type*} [Fintype V]

/-- Single-stop index $\psi(\mathbf{x}, (j), 0)$ extended to $j = v(\mathbf{x})$ by setting
$\psi(\mathbf{x}, (v), 0) = c_v \mu_v$ if $x_v \ge 1$ and $0$ otherwise (Section 3.3). -/
noncomputable def SchedulingNetwork.singleStopIndex (P : SchedulingNetwork V) (x : State P)
    (j : P.DemandPoint) : ℝ := by
  classical
  exact if (j : V) = x.loc then
    if 1 ≤ x.queue j then P.cost j * P.mu j else 0
  else P.seqAvgReward x [j] 0

/-- Single-stop threshold $\gamma(\mathbf{x}, (j), 0)$
(equal to $c_j \mu_j \rho$ when $j \neq v$). -/
noncomputable def SchedulingNetwork.singleStopGamma (P : SchedulingNetwork V) (x : State P)
    (j : P.DemandPoint) : ℝ := by
  classical
  exact if (j : V) = x.loc then P.cost j * P.mu j * P.trafficIntensity
    else P.gammaThreshold x [j] 0

/-- Priority key for ranking demand points in the $(K \text{ from } L)$-stop heuristic: in Case 1
(non-empty demand point), rank purely by `singleStopIndex`; in Case 2 (empty demand point or
intermediate stage), prioritize Set 1 (`singleStopIndex ≥ singleStopGamma`, tier `0`) ahead of
Set 2 (tier `1`), breaking ties via the linear order on $D$. -/
noncomputable def singleStopRankKey [LinearOrder V] (P : SchedulingNetwork V) (x : State P)
    (j : P.DemandPoint) : ℕ ×ₗ ((ℝ)ᵒᵈ ×ₗ P.DemandPoint) := by
  classical
  let tier : ℕ :=
    if hD : x.loc ∈ P.demandPoints then
      if 1 ≤ x.queue ⟨x.loc, hD⟩ then 0
      else if P.singleStopGamma x j ≤ P.singleStopIndex x j then 0 else 1
    else
      if P.singleStopGamma x j ≤ P.singleStopIndex x j then 0 else 1
  exact toLex (tier, toLex (OrderDual.toDual (P.singleStopIndex x j), j))

private def rankKeyPoint (P : SchedulingNetwork V)
    (r : ℕ ×ₗ ((ℝ)ᵒᵈ ×ₗ P.DemandPoint)) : P.DemandPoint :=
  (ofLex (ofLex r).2).2

/-- Select the top `q` demand points from a subset `U ⊆ D` according to `singleStopRankKey`. -/
noncomputable def SchedulingNetwork.selectTopFromCluster [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (U : Finset P.DemandPoint) (q : ℕ) : Finset P.DemandPoint := by
  classical
  let keys := U.image (singleStopRankKey P x)
  exact (((keys.sort (· ≤ ·)).take q).map (rankKeyPoint P)).toFinset

lemma SchedulingNetwork.selectTopFromCluster_subset [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (U : Finset P.DemandPoint) (q : ℕ) :
    P.selectTopFromCluster x U q ⊆ U := by
  classical
  intro j hj
  unfold SchedulingNetwork.selectTopFromCluster at hj
  rw [List.mem_toFinset] at hj
  rcases List.mem_map.mp hj with ⟨r, hr, rfl⟩
  have hrmem : r ∈ U.image (singleStopRankKey P x) :=
    (Finset.mem_sort _).mp (List.mem_of_mem_take hr)
  rcases Finset.mem_image.mp hrmem with ⟨i, hi, rfl⟩
  exact hi

lemma SchedulingNetwork.card_selectTopFromCluster [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (U : Finset P.DemandPoint) {q : ℕ} (hq : q ≤ U.card) :
    (P.selectTopFromCluster x U q).card = q := by
  classical
  let keys := U.image (singleStopRankKey P x)
  have hinj_key : Function.Injective (singleStopRankKey P x) := by
    intro i₁ i₂ h
    exact congr_arg (rankKeyPoint P) h
  have hcard_keys : keys.card = U.card := Finset.card_image_of_injective U hinj_key
  have hinj_on : Set.InjOn (rankKeyPoint P) {r | r ∈ (keys.sort (· ≤ ·)).take q} := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hm₁ : r₁ ∈ keys := (Finset.mem_sort _).mp (List.mem_of_mem_take hr₁)
    have hm₂ : r₂ ∈ keys := (Finset.mem_sort _).mp (List.mem_of_mem_take hr₂)
    rcases Finset.mem_image.mp hm₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨i₂, _, rfl⟩
    change i₁ = i₂ at heq
    rw [heq]
  have hnodup_take : ((keys.sort (· ≤ ·)).take q).Nodup := (keys.sort_nodup _).take
  have hnodup_map : (((keys.sort (· ≤ ·)).take q).map (rankKeyPoint P)).Nodup :=
    List.Nodup.map_on hinj_on hnodup_take
  unfold SchedulingNetwork.selectTopFromCluster
  change (((keys.sort (· ≤ ·)).take q).map (rankKeyPoint P)).toFinset.card = q
  rw [List.toFinset_card_of_nodup hnodup_map, List.length_map, List.length_take,
    keys.length_sort, hcard_keys, Nat.min_eq_left hq]

/-- Subset $\mathcal{L}$ of $L$ demand points chosen by the impartial method (Section 3.3). -/
noncomputable def SchedulingNetwork.impartialTopL [LinearOrder V] (P : SchedulingNetwork V)
    (L : ℕ) (x : State P) : Finset P.DemandPoint :=
  P.selectTopFromCluster x Finset.univ L

lemma SchedulingNetwork.impartialTopL_def [LinearOrder V] (P : SchedulingNetwork V)
    (L : ℕ) (x : State P) :
    P.impartialTopL L x = P.selectTopFromCluster x Finset.univ L := by
  rfl

/-- Subset $\mathcal{L}$ of $L$ demand points chosen by the stratified method (Section 3.3). -/
noncomputable def SchedulingNetwork.stratifiedTopL [LinearOrder V] (P : SchedulingNetwork V)
    {L : ℕ} (C : DemandClustering P L) (x : State P) : Finset P.DemandPoint := by
  classical
  exact Finset.univ.biUnion fun c ↦ P.selectTopFromCluster x (C.cluster c) (C.quota c)

lemma SchedulingNetwork.stratifiedTopL_def [LinearOrder V] (P : SchedulingNetwork V)
    {L : ℕ} (C : DemandClustering P L) (x : State P) :
    P.stratifiedTopL C x =
      Finset.univ.biUnion fun c ↦ P.selectTopFromCluster x (C.cluster c) (C.quota c) := by
  ext j
  simp [SchedulingNetwork.stratifiedTopL]

/-- Impartial $(K \text{ from } L)$-stop heuristic policy (Section 3.3). -/
noncomputable def SchedulingNetwork.kFromLImpartialPolicy [LinearOrder V]
    (P : SchedulingNetwork V) (K L : ℕ) : StationaryPolicy P where
  act x := P.seqHeuristicActionOn
    ((P.candidateSeqs K x).filter fun s ↦ ∀ j ∈ s, j ∈ P.impartialTopL L x) x
  act_mem x := P.seqHeuristicActionOn_mem_actionSet _ x

lemma SchedulingNetwork.kFromLImpartialPolicy_apply [LinearOrder V]
    (P : SchedulingNetwork V) (K L : ℕ) (x : State P) :
    P.kFromLImpartialPolicy K L x = P.seqHeuristicActionOn
      ((P.candidateSeqs K x).filter fun s ↦ ∀ j ∈ s, j ∈ P.impartialTopL L x) x := by
  rfl

/-- Stratified $(K \text{ from } L)$-stop heuristic policy (Section 3.3). -/
noncomputable def SchedulingNetwork.kFromLStratifiedPolicy [LinearOrder V]
    (P : SchedulingNetwork V) (K : ℕ) {L : ℕ} (C : DemandClustering P L) : StationaryPolicy P where
  act x := P.seqHeuristicActionOn
    ((P.candidateSeqs K x).filter fun s ↦ ∀ j ∈ s, j ∈ P.stratifiedTopL C x) x
  act_mem x := P.seqHeuristicActionOn_mem_actionSet _ x

lemma SchedulingNetwork.kFromLStratifiedPolicy_apply [LinearOrder V]
    (P : SchedulingNetwork V) (K : ℕ) {L : ℕ} (C : DemandClustering P L) (x : State P) :
    P.kFromLStratifiedPolicy K C x = P.seqHeuristicActionOn
      ((P.candidateSeqs K x).filter fun s ↦ ∀ j ∈ s, j ∈ P.stratifiedTopL C x) x := by
  rfl

end KFromLHeuristic

section DvoHeuristic

variable {V : Type*} [Fintype V]

/-- DVO Case 1(a) round-trip reward rate $\psi_j = c_j \mu_j
\frac{x_j + \lambda_j \delta(i, j)/\tau}{x_j + \mu_j \delta(i, j)/\tau +
(\mu_j - \lambda_j)\delta(j, i)/\tau}$ (Appendix B, Step 1(a)(ii)). -/
noncomputable def SchedulingNetwork.dvoReturnIndex (P : SchedulingNetwork V) (x : State P)
    (i j : P.DemandPoint) : ℝ :=
  P.cost j * P.mu j *
    (((x.queue j : ℝ) + P.lam j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate)) /
      ((x.queue j : ℝ) + P.mu j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate) +
        (P.mu j - P.lam j) * ((P.graph.dist (j : V) (i : V) : ℝ) / P.switchRate)))

lemma SchedulingNetwork.dvoReturnIndex_def (P : SchedulingNetwork V) (x : State P)
    (i j : P.DemandPoint) :
    P.dvoReturnIndex x i j = P.cost j * P.mu j *
      (((x.queue j : ℝ) + P.lam j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate)) /
        ((x.queue j : ℝ) + P.mu j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate) +
          (P.mu j - P.lam j) * ((P.graph.dist (j : V) (i : V) : ℝ) / P.switchRate))) := by
  rfl

/-- DVO Case 1(b) one-way reward rate $\phi_j = c_j \mu_j
\frac{x_j + \lambda_j \delta(i, j)/\tau}{x_j + \mu_j \delta(i, j)/\tau}$
(Appendix B, Step 1(b)(ii)). -/
noncomputable def SchedulingNetwork.dvoOneWayIndex (P : SchedulingNetwork V) (x : State P)
    (i j : P.DemandPoint) : ℝ :=
  P.cost j * P.mu j *
    (((x.queue j : ℝ) + P.lam j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate)) /
      ((x.queue j : ℝ) + P.mu j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate)))

lemma SchedulingNetwork.dvoOneWayIndex_def (P : SchedulingNetwork V) (x : State P)
    (i j : P.DemandPoint) :
    P.dvoOneWayIndex x i j = P.cost j * P.mu j *
      (((x.queue j : ℝ) + P.lam j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate)) /
        ((x.queue j : ℝ) + P.mu j * ((P.graph.dist (i : V) (j : V) : ℝ) / P.switchRate))) := by
  rfl

/-- Eligible switch targets $\sigma$ in DVO Case 1(a) at non-empty demand point `i` after a job
completion. -/
noncomputable def SchedulingNetwork.dvoCase1aEligible (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) : Finset P.DemandPoint := by
  classical
  exact (Finset.univ.erase i).filter fun j ↦
    P.cost i * P.mu i ≤ P.cost j * P.mu j ∧
      P.cost j * P.mu j * P.trafficIntensity + P.cost i * P.mu i * (1 - P.trafficIntensity) ≤
        P.dvoReturnIndex x i j

@[simp]
lemma SchedulingNetwork.mem_dvoCase1aEligible_iff (P : SchedulingNetwork V) {x : State P}
    {i j : P.DemandPoint} :
    j ∈ P.dvoCase1aEligible x i ↔
      j ≠ i ∧ P.cost i * P.mu i ≤ P.cost j * P.mu j ∧
        P.cost j * P.mu j * P.trafficIntensity + P.cost i * P.mu i * (1 - P.trafficIntensity) ≤
          P.dvoReturnIndex x i j := by
  classical
  simp [SchedulingNetwork.dvoCase1aEligible]

/-- Target demand point chosen in DVO Case 1(a) (`some j` to switch to `j`, `none` to serve one
more job at `i`). -/
noncomputable def SchedulingNetwork.dvoCase1aTarget [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (i : P.DemandPoint) : Option P.DemandPoint := by
  classical
  let σ := P.dvoCase1aEligible x i
  exact if hσ : σ.Nonempty then
    let key : P.DemandPoint → (ℝ)ᵒᵈ ×ₗ P.DemandPoint :=
      fun j ↦ toLex (OrderDual.toDual (P.dvoReturnIndex x i j), j)
    some (ofLex ((σ.image key).min' (hσ.image _))).2
  else none

/-- Target demand point chosen in DVO Case 1(b) at empty/idle demand point `i` (`some j` to switch
to `j`, `none` to remain idle at `i`). -/
noncomputable def SchedulingNetwork.dvoCase1bTarget [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (i : P.DemandPoint) : Option P.DemandPoint := by
  classical
  let others := Finset.univ.erase i
  let σ₁ := others.filter fun j ↦ P.cost j * P.mu j * P.trafficIntensity < P.dvoOneWayIndex x i j
  let σ := if σ₁.Nonempty then σ₁ else others \ σ₁
  exact if hσ : σ.Nonempty then
    let key : P.DemandPoint → (ℝ)ᵒᵈ ×ₗ P.DemandPoint :=
      fun j ↦ toLex (OrderDual.toDual (P.dvoOneWayIndex x i j), j)
    let jStar := (ofLex ((σ.image key).min' (hσ.image _))).2
    if P.lam jStar * ((P.graph.dist (jStar : V) (i : V) : ℝ) / P.switchRate) <
        (x.queue jStar : ℝ) then
      some jStar
    else none
  else none

/-- Commitment mode of the non-interruptible DVO heuristic along a sample path. -/
inductive DvoMode (P : SchedulingNetwork V)
  /-- Non-interruptible service of the front job at demand point `i`. -/
  | serving (i : P.DemandPoint)
  /-- Non-interruptible shortest-path travel toward demand point `target`. -/
  | switching (target : P.DemandPoint)
  /-- Server idling at demand point `i`. -/
  | idle (i : P.DemandPoint)

private noncomputable def dvoModeTransition [LinearOrder V] (P : SchedulingNetwork V)
    (prev next : State P) (m : DvoMode P) : DvoMode P := by
  classical
  exact match m with
  | DvoMode.serving i =>
    if next.queue i + 1 = prev.queue i then
      if 1 ≤ next.queue i then
        match P.dvoCase1aTarget next i with
        | some j => DvoMode.switching j
        | none => DvoMode.serving i
      else
        match P.dvoCase1bTarget next i with
        | some j => DvoMode.switching j
        | none => DvoMode.idle i
    else DvoMode.serving i
  | DvoMode.switching j =>
    if next.loc = (j : V) then
      if 1 ≤ next.queue j then DvoMode.serving j
      else
        match P.dvoCase1bTarget next j with
        | some j' => DvoMode.switching j'
        | none => DvoMode.idle j
    else DvoMode.switching j
  | DvoMode.idle i =>
    if next.queue ≠ prev.queue then
      match P.dvoCase1bTarget next i with
      | some j => DvoMode.switching j
      | none => DvoMode.idle i
    else DvoMode.idle i

private noncomputable def dvoInitMode [LinearOrder V] (P : SchedulingNetwork V)
    (x₀ : State P) : DvoMode P := by
  classical
  exact if hD : x₀.loc ∈ P.demandPoints then
    let i : P.DemandPoint := ⟨x₀.loc, hD⟩
    if 1 ≤ x₀.queue i then DvoMode.serving i
    else
      match P.dvoCase1bTarget x₀ i with
      | some j => DvoMode.switching j
      | none => DvoMode.idle i
  else
    DvoMode.switching (Finset.univ.min' Finset.univ_nonempty)

private noncomputable def dvoHistoryMode [LinearOrder V] (P : SchedulingNetwork V) :
    (t : ℕ) → (Finset.Iic t → State P) → DvoMode P
  | 0, h => dvoInitMode P (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
  | t + 1, h =>
    let hprev : Finset.Iic t → State P := fun u ↦
      h ⟨u.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp u.2))⟩
    dvoModeTransition P (h ⟨t, Finset.mem_Iic.mpr (Nat.le_succ t)⟩)
      (h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩) (dvoHistoryMode P t hprev)

private noncomputable def dvoModeAction [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) : DvoMode P → V
  | DvoMode.serving _ => x.loc
  | DvoMode.idle _ => x.loc
  | DvoMode.switching j => P.shortestPathNext x.loc (j : V)

private lemma dvoModeAction_mem_actionSet [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (m : DvoMode P) : dvoModeAction P x m ∈ P.actionSet x := by
  cases m with
  | serving _ => exact P.loc_mem_actionSet x
  | idle _ => exact P.loc_mem_actionSet x
  | switching j => exact P.shortestPathNext_mem_actionSet x (j : V)

/-- History-dependent deterministic admissible policy implementing the non-interruptible DVO
heuristic (Section 3.1 and Appendix B). -/
noncomputable def SchedulingNetwork.dvoAdmissiblePolicy [LinearOrder V]
    (P : SchedulingNetwork V) : AdmissiblePolicy P where
  rule t h :=
    let x := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩
    let m := dvoHistoryMode P t h
    PMF.pure ⟨dvoModeAction P x m, dvoModeAction_mem_actionSet P x m⟩

end DvoHeuristic

end Papers.arxiv_2509_06578
