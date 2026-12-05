module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutao Chen, Wei Chen, "An Efficient
   Reservation Protocol for Medium Access: When Tree Splitting Meets Reinforcement Learning",
   arXiv:2504.02376 (v1), https://arxiv.org/abs/2504.02376v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02376.GenieMDP
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.FinCases

/-!
# Zero-Terminal Cluster Removal $\mathscr{R}$ and Non-Zero Support Projection

This module defines the zero-terminal cluster removal operator $\mathscr{R}$ and support-projection
operators needed for Lemma 1 (`lem:RemoveZeros`, Section IV-B of Chen and Chen,
`arXiv:2504.02376v1`):

* `nonZeroClusters`, `removeZeros` ($\mathscr{R}$), `restrictActionToNonZero`
  ($\mathscr{R}(\mathbf{p}^s)$), and `extendActionWithZeros`.
* Explicit counterexample `transitionProb_removeZeros_counterexample` showing that literal
  Eq. 38 ($P(\mathscr{R}(s') \mid \mathscr{R}(s), \mathscr{R}(\mathbf{p}^s)) =
  P(s' \mid s, \mathbf{p}^s)$) fails when a positive cluster becomes empty during a
  transition ($s = (1, 1)$, $\mathbf{p} = (1, 0)$, $s' = (0, 1)$).
* Support-projection `projectToSupport` and zero-padding `padZerosOutsideSupport`, together with
  `lemma_1_transitionProb_project`.
-/

@[expose] public section

namespace Papers.arxiv_2504_02376

open Finset BigOperators

theorem clusterState_eq_of_cast {s₁ s₂ : ClusterState}
    (hnum : s₁.numClusters = s₂.numClusters)
    (hcnt : ∀ j : Fin s₁.numClusters, s₁.counts j = s₂.counts (j.cast hnum)) :
    s₁ = s₂ := by
  rcases s₁ with ⟨m₁, hm₁, c₁⟩
  rcases s₂ with ⟨m₂, hm₂, c₂⟩
  dsimp only at hnum hcnt
  subst hnum
  congr 1
  funext j
  exact hcnt j

/-- Set of cluster indices with strictly positive active terminals in state $s$. -/
def nonZeroClusters (s : ClusterState) : Finset (Fin s.numClusters) :=
  Finset.univ.filter (fun i ↦ 0 < s.counts i)

theorem nonZeroClusters_def (s : ClusterState) :
    nonZeroClusters s = Finset.univ.filter (fun i ↦ 0 < s.counts i) := rfl

theorem nonZeroClusters_eq_empty_iff (s : ClusterState) :
    nonZeroClusters s = ∅ ↔ s.IsTarget := by
  unfold nonZeroClusters
  rw [ClusterState.isTarget_def, ClusterState.activeTerminals_def]
  rw [Finset.filter_eq_empty_iff, Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have hnot := h hi
    omega
  · intro h i hi
    have hzero := h i hi
    omega

theorem card_nonZeroClusters_pos_iff (s : ClusterState) :
    0 < (nonZeroClusters s).card ↔ s.IsNonTarget := by
  rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, ne_eq, nonZeroClusters_eq_empty_iff,
    ClusterState.not_isTarget_iff]

/-- Ordered list of strictly positive cluster counts in state $s$. -/
def nonZeroCountList (s : ClusterState) : List ℕ :=
  (List.ofFn s.counts).filter (· ≠ 0)

theorem nonZeroCountList_def (s : ClusterState) :
    nonZeroCountList s = (List.ofFn s.counts).filter (· ≠ 0) := rfl

/-- Construct a `ClusterState` from a list of cluster counts, falling back to `(0)` when empty. -/
def stateOfCountList (l : List ℕ) : ClusterState :=
  if h : 0 < l.length then
    ⟨l.length, h, fun j ↦ l.get j⟩
  else
    ClusterState.singleCluster 0

/-- Operator $\mathscr{R}(s)$ removing all clusters with zero terminals (preserving `(0)` on
target states). -/
def removeZeros (s : ClusterState) : ClusterState :=
  stateOfCountList (nonZeroCountList s)

theorem removeZeros_def (s : ClusterState) :
    removeZeros s = stateOfCountList (nonZeroCountList s) := rfl

private theorem sum_filter_ne_zero_list (l : List ℕ) :
    (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      simpa using ih
    · simpa [ha] using ih

theorem nonZeroCountList_sum (s : ClusterState) :
    (nonZeroCountList s).sum = s.activeTerminals := by
  unfold nonZeroCountList
  rw [ClusterState.activeTerminals_def]
  rw [sum_filter_ne_zero_list, List.sum_ofFn]

theorem nonZeroCountList_eq_nil_iff (s : ClusterState) :
    nonZeroCountList s = [] ↔ s.IsTarget := by
  unfold nonZeroCountList
  rw [ClusterState.isTarget_def, ClusterState.activeTerminals_def]
  rw [List.filter_eq_nil_iff, Finset.sum_eq_zero_iff]
  constructor
  · intro h i _
    have hmem : s.counts i ∈ List.ofFn s.counts := List.mem_ofFn.mpr ⟨i, rfl⟩
    have := h (s.counts i) hmem
    simpa using this
  · intro h x hx
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    simp [h i (Finset.mem_univ i)]

theorem removeZeros_of_isTarget {s : ClusterState} (hs : s.IsTarget) :
    removeZeros s = ClusterState.singleCluster 0 := by
  have hnil : nonZeroCountList s = [] := (nonZeroCountList_eq_nil_iff s).mpr hs
  unfold removeZeros stateOfCountList
  simp [hnil]

theorem removeZeros_activeTerminals (s : ClusterState) :
    (removeZeros s).activeTerminals = s.activeTerminals := by
  by_cases hs : s.IsTarget
  · rw [removeZeros_of_isTarget hs]
    have hs0 : ∑ i : Fin s.numClusters, s.counts i = 0 := hs
    simp [ClusterState.singleCluster_def, ClusterState.activeTerminals_def, hs0]
  · have hnnil : nonZeroCountList s ≠ [] := mt (nonZeroCountList_eq_nil_iff s).mp hs
    have hlen : 0 < (nonZeroCountList s).length := List.length_pos_of_ne_nil hnnil
    unfold removeZeros stateOfCountList
    rw [dite_eq_left hlen]
    simp_rw [ClusterState.activeTerminals_def]
    have hsum := nonZeroCountList_sum s
    rw [ClusterState.activeTerminals_def] at hsum
    rw [← List.sum_ofFn]
    simpa using hsum

@[simp]
theorem removeZeros_isTarget_iff (s : ClusterState) :
    (removeZeros s).IsTarget ↔ s.IsTarget := by
  simp only [ClusterState.isTarget_def, removeZeros_activeTerminals]

theorem removeZeros_counts_pos {s : ClusterState} (hs : s.IsNonTarget)
    (j : Fin (removeZeros s).numClusters) :
    0 < (removeZeros s).counts j := by
  have hnnil : nonZeroCountList s ≠ [] :=
    mt (nonZeroCountList_eq_nil_iff s).mp ((ClusterState.not_isTarget_iff s).mpr hs)
  have hlen : 0 < (nonZeroCountList s).length := List.length_pos_of_ne_nil hnnil
  revert j
  unfold removeZeros stateOfCountList
  rw [dite_eq_left hlen]
  intro j
  dsimp only
  have hmem : (nonZeroCountList s).get j ∈ nonZeroCountList s := List.get_mem _ _
  have hne : (nonZeroCountList s).get j ≠ 0 := by
    have hdec := (List.mem_filter.mp hmem).2
    simpa using hdec
  omega

theorem filter_ne_zero_ofFn_eq_of_strictMono {k m : ℕ}
    (f : Fin k → ℕ) (g : Fin m → ℕ) (ι : Fin k → Fin m)
    (hmono : StrictMono ι) (hfg : ∀ j, f j = g (ι j))
    (hsurj : ∀ i, g i ≠ 0 → ∃ j, ι j = i) :
    (List.ofFn f).filter (· ≠ 0) = (List.ofFn g).filter (· ≠ 0) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' => exact Fin.elim0 (ι 0)
  | succ m' ih =>
    cases k with
    | zero =>
      have hg0 : ∀ i, g i = 0 := by
        intro i
        by_contra hne
        rcases hsurj i hne with ⟨j, _⟩
        exact Fin.elim0 j
      simp [hg0]
    | succ k' =>
      by_cases hlast : ι (Fin.last k') = Fin.last m'
      · have hlt_cast : ∀ j : Fin k', (ι j.castSucc).1 < m' := by
          intro j
          have hlt : ι j.castSucc < ι (Fin.last k') := hmono (Fin.castSucc_lt_last j)
          rw [hlast] at hlt
          exact hlt
        let ι' : Fin k' → Fin m' := fun j ↦ ⟨(ι j.castSucc).1, hlt_cast j⟩
        have hmono' : StrictMono ι' := fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)
        have hfg' : ∀ j : Fin k', f j.castSucc = g (ι' j).castSucc := by
          intro j
          have hcast : (ι' j).castSucc = ι j.castSucc := Fin.ext rfl
          rw [hcast, hfg]
        have hsurj' : ∀ i : Fin m', g i.castSucc ≠ 0 → ∃ j : Fin k', ι' j = i := by
          intro i hne
          rcases hsurj i.castSucc hne with ⟨j, hj⟩
          rcases Fin.lastCases
            (motive := fun x ↦ x = Fin.last k' ∨ ∃ j₀ : Fin k', x = j₀.castSucc)
            (Or.inl rfl) (fun j₀ ↦ Or.inr ⟨j₀, rfl⟩) j with hjl | ⟨j₀, rfl⟩
          · rw [hjl, hlast] at hj
            have hval := congrArg Fin.val hj
            simp at hval
            omega
          · have hval : (ι' j₀).1 = i.1 := congrArg (Fin.val : Fin (m' + 1) → ℕ) hj
            exact ⟨j₀, Fin.ext hval⟩
        rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
          List.filter_append, List.filter_append,
          ih (fun j ↦ f j.castSucc) (fun i ↦ g i.castSucc) ι' hmono' hfg' hsurj']
        congr 1
        have hflast : f (Fin.last k') = g (Fin.last m') := by rw [hfg, hlast]
        simp [hflast]
      · have hlt_last : ∀ j : Fin (k' + 1), (ι j).1 < m' := by
          intro j
          have hle : ι j ≤ ι (Fin.last k') := hmono.monotone (Fin.le_last j)
          have hne_val : (ι (Fin.last k')).1 ≠ m' := fun hv ↦ hlast (Fin.ext hv)
          have hlt_m : (ι (Fin.last k')).1 < m' + 1 := (ι (Fin.last k')).isLt
          have hle_val : (ι j).1 ≤ (ι (Fin.last k')).1 := hle
          omega
        have hglast : g (Fin.last m') = 0 := by
          by_contra hne
          rcases hsurj (Fin.last m') hne with ⟨j, hj⟩
          have := hlt_last j
          rw [hj] at this
          simp at this
        let ι' : Fin (k' + 1) → Fin m' := fun j ↦ ⟨(ι j).1, hlt_last j⟩
        have hmono' : StrictMono ι' := fun a b hab ↦ hmono hab
        have hfg' : ∀ j : Fin (k' + 1), f j = g (ι' j).castSucc := by
          intro j
          have hcast : (ι' j).castSucc = ι j := Fin.ext rfl
          rw [hcast, hfg]
        have hsurj' : ∀ i : Fin m', g i.castSucc ≠ 0 → ∃ j : Fin (k' + 1), ι' j = i := by
          intro i hne
          rcases hsurj i.castSucc hne with ⟨j, hj⟩
          have hval : (ι' j).1 = i.1 := congrArg (Fin.val : Fin (m' + 1) → ℕ) hj
          exact ⟨j, Fin.ext hval⟩
        conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.filter_append]
        rw [ih f (fun i ↦ g i.castSucc) ι' hmono' hfg' hsurj']
        simp [hglast]

theorem removeZeros_eq_orderIso {s : ClusterState} (hs : s.IsNonTarget) :
    let hpos : 0 < (nonZeroClusters s).card := (card_nonZeroClusters_pos_iff s).mpr hs
    let e := (nonZeroClusters s).orderIsoOfFin rfl
    removeZeros s = ⟨(nonZeroClusters s).card, hpos, fun j ↦ s.counts (e j).1⟩ := by
  intro hpos e
  have hlist : nonZeroCountList s =
      List.ofFn (fun j : Fin (nonZeroClusters s).card ↦ s.counts (e j).1) := by
    symm
    have hfilt : (List.ofFn (fun j : Fin (nonZeroClusters s).card ↦ s.counts (e j).1)).filter
        (· ≠ 0) = List.ofFn (fun j : Fin (nonZeroClusters s).card ↦ s.counts (e j).1) := by
      rw [List.filter_eq_self]
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
      have hj := (Finset.mem_filter.mp (e j).2).2
      simp [Nat.ne_of_gt hj]
    rw [← hfilt]
    refine filter_ne_zero_ofFn_eq_of_strictMono
      (fun j ↦ s.counts (e j).1) s.counts (fun j ↦ (e j).1)
      (fun a b hab ↦ e.strictMono hab) (fun _ ↦ rfl) ?_
    intro i hi
    have hmem : i ∈ nonZeroClusters s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
    refine ⟨e.symm ⟨i, hmem⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hmem⟩)
  have hlen : 0 < (nonZeroCountList s).length := by
    rw [hlist, List.length_ofFn]
    exact hpos
  have hr_eq : removeZeros s =
      ⟨(nonZeroCountList s).length, hlen, fun j ↦ (nonZeroCountList s).get j⟩ := by
    unfold removeZeros stateOfCountList
    exact dite_eq_left hlen
  rw [hr_eq]
  refine clusterState_eq_of_cast (by dsimp only; rw [hlist, List.length_ofFn]) fun j ↦ ?_
  dsimp only
  simp only [hlist, List.get_eq_getElem, List.getElem_ofFn]
  congr 2

/-- Restriction of an action $\mathbf{p}^s$ to the non-zero clusters of $s$, corresponding to
$\mathscr{R}(\mathbf{p}^s)$ in Eq. 38. -/
def restrictActionToNonZero (s : ClusterState) (hs : s.IsNonTarget)
    (p : Fin s.numClusters → ℝ) : Fin (removeZeros s).numClusters → ℝ :=
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  fun j ↦
    p (e (j.cast (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))).1

theorem restrictActionToNonZero_def (s : ClusterState) (hs : s.IsNonTarget)
    (p : Fin s.numClusters → ℝ) :
    restrictActionToNonZero s hs p =
      let e := (nonZeroClusters s).orderIsoOfFin rfl
      fun j ↦
        p (e (j.cast (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))).1 := rfl

/-- Extension of an action $\mathbf{q}$ on $\mathscr{R}(s)$ back to $s$ by assigning
transmission probability $0$ to empty clusters. -/
def extendActionWithZeros (s : ClusterState) (hs : s.IsNonTarget)
    (q : Fin (removeZeros s).numClusters → ℝ) : Fin s.numClusters → ℝ :=
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  fun i ↦
    if hi : i ∈ nonZeroClusters s then
      q ((e.symm ⟨i, hi⟩).cast
        (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)).symm)
    else
      0

theorem extendActionWithZeros_def (s : ClusterState) (hs : s.IsNonTarget)
    (q : Fin (removeZeros s).numClusters → ℝ) :
    extendActionWithZeros s hs q =
      let e := (nonZeroClusters s).orderIsoOfFin rfl
      fun i ↦
        if hi : i ∈ nonZeroClusters s then
          q ((e.symm ⟨i, hi⟩).cast
            (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)).symm)
        else
          0 := rfl

theorem isValidAction_restrictActionToNonZero {s : ClusterState} (hs : s.IsNonTarget)
    {p : Fin s.numClusters → ℝ} (hp : IsValidAction s p) :
    IsValidAction (removeZeros s) (restrictActionToNonZero s hs p) :=
  fun _ ↦ hp _

theorem isValidAction_extendActionWithZeros {s : ClusterState} (hs : s.IsNonTarget)
    {q : Fin (removeZeros s).numClusters → ℝ} (hq : IsValidAction (removeZeros s) q) :
    IsValidAction s (extendActionWithZeros s hs q) := by
  intro i
  unfold extendActionWithZeros
  dsimp only
  split_ifs
  · exact hq _
  · exact Set.left_mem_Icc.mpr zero_le_one

/-- Explicit counterexample to literal Eq. 38: for $s = (1, 1)$, $\mathbf{p} = (1, 0)$, and
$s' = (0, 1)$, we have $P(\mathscr{R}(s') \mid \mathscr{R}(s), \mathscr{R}(\mathbf{p})) = 0
\ne 1 = P(s' \mid s, \mathbf{p})$ because $\mathscr{R}(s') = (1)$ drops a newly emptied
cluster. -/
theorem transitionProb_removeZeros_counterexample :
    ∃ (s s' : ClusterState) (p : Fin s.numClusters → ℝ) (hs : s.IsNonTarget),
      s'.IsNonTarget ∧ IsValidAction s p ∧
      transitionProb s p s' = 1 ∧
      transitionProb (removeZeros s)
        (restrictActionToNonZero s hs p) (removeZeros s') = 0 := by
  let s : ClusterState := ⟨2, Nat.succ_pos 1, ![1, 1]⟩
  let s' : ClusterState := ⟨2, Nat.succ_pos 1, ![0, 1]⟩
  let p : Fin 2 → ℝ := ![1, 0]
  have hs_non : s.IsNonTarget := by
    rw [ClusterState.isNonTarget_def, ClusterState.activeTerminals_def]
    simp [s, Fin.sum_univ_two]
  have hs'_non : s'.IsNonTarget := by
    rw [ClusterState.isNonTarget_def, ClusterState.activeTerminals_def]
    simp [s', Fin.sum_univ_two]
  refine ⟨s, s', p, hs_non, hs'_non, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [p]
  · simp_rw [transitionProb_def, transitionProd_def]
    simp [s, s', p, ClusterState.activeTerminals_def, Fin.sum_univ_two, Fin.prod_univ_two]
  · have hlist_s : nonZeroCountList s = [1, 1] := by
      simp [nonZeroCountList, s, List.ofFn_succ]
    have hlist_s' : nonZeroCountList s' = [1] := by
      simp [nonZeroCountList, s', List.ofFn_succ]
    have hnum_s : (removeZeros s).numClusters = 2 := by
      unfold removeZeros stateOfCountList
      simp [hlist_s]
    have hnum_s' : (removeZeros s').numClusters = 1 := by
      unfold removeZeros stateOfCountList
      simp [hlist_s']
    rw [transitionProb_def]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Projecting a state $s'$ onto the non-zero support of $s$ (dropping only clusters that were
already zero in $s$, rather than newly emptied clusters). -/
def projectToSupport (s : ClusterState) (hs : s.IsNonTarget) (s' : ClusterState) : ClusterState :=
  have hpos : 0 < (nonZeroClusters s).card := (card_nonZeroClusters_pos_iff s).mpr hs
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  if h1 : s'.numClusters = s.numClusters + 1 then
    ⟨(nonZeroClusters s).card + 1, Nat.succ_pos _,
      Fin.snoc (fun j ↦ s'.counts ((e j).1.castSucc.cast h1.symm))
        (s'.counts ((Fin.last s.numClusters).cast h1.symm))⟩
  else if h2 : s'.numClusters = s.numClusters then
    ⟨(nonZeroClusters s).card, hpos, fun j ↦ s'.counts ((e j).1.cast h2.symm)⟩
  else
    s'

theorem projectToSupport_def (s : ClusterState) (hs : s.IsNonTarget) (s' : ClusterState) :
    projectToSupport s hs s' =
      have hpos : 0 < (nonZeroClusters s).card := (card_nonZeroClusters_pos_iff s).mpr hs
      let e := (nonZeroClusters s).orderIsoOfFin rfl
      if h1 : s'.numClusters = s.numClusters + 1 then
        ⟨(nonZeroClusters s).card + 1, Nat.succ_pos _,
          Fin.snoc (fun j ↦ s'.counts ((e j).1.castSucc.cast h1.symm))
            (s'.counts ((Fin.last s.numClusters).cast h1.symm))⟩
      else if h2 : s'.numClusters = s.numClusters then
        ⟨(nonZeroClusters s).card, hpos, fun j ↦ s'.counts ((e j).1.cast h2.symm)⟩
      else
        s' := rfl

/-- Padding a state $u$ reachable from $\mathscr{R}(s)$ with zeros at all clusters that are
already empty in $s$. -/
def padZerosOutsideSupport (s : ClusterState) (hs : s.IsNonTarget) (u : ClusterState) :
    ClusterState :=
  have hnum := congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  if h1 : u.numClusters = (removeZeros s).numClusters + 1 then
    ⟨s.numClusters + 1, Nat.succ_pos _,
      Fin.snoc (fun i ↦
        if hi : i ∈ nonZeroClusters s then
          u.counts (((e.symm ⟨i, hi⟩).cast hnum.symm).castSucc.cast h1.symm)
        else 0)
        (u.counts ((Fin.last (removeZeros s).numClusters).cast h1.symm))⟩
  else if h2 : u.numClusters = (removeZeros s).numClusters then
    ⟨s.numClusters, s.numClusters_pos, fun i ↦
      if hi : i ∈ nonZeroClusters s then
        u.counts (((e.symm ⟨i, hi⟩).cast hnum.symm).cast h2.symm)
      else 0⟩
  else
    u

theorem padZerosOutsideSupport_def (s : ClusterState) (hs : s.IsNonTarget) (u : ClusterState) :
    padZerosOutsideSupport s hs u =
      have hnum := congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)
      let e := (nonZeroClusters s).orderIsoOfFin rfl
      if h1 : u.numClusters = (removeZeros s).numClusters + 1 then
        ⟨s.numClusters + 1, Nat.succ_pos _,
          Fin.snoc (fun i ↦
            if hi : i ∈ nonZeroClusters s then
              u.counts (((e.symm ⟨i, hi⟩).cast hnum.symm).castSucc.cast h1.symm)
            else 0)
            (u.counts ((Fin.last (removeZeros s).numClusters).cast h1.symm))⟩
      else if h2 : u.numClusters = (removeZeros s).numClusters then
        ⟨s.numClusters, s.numClusters_pos, fun i ↦
          if hi : i ∈ nonZeroClusters s then
            u.counts (((e.symm ⟨i, hi⟩).cast hnum.symm).cast h2.symm)
          else 0⟩
      else
        u := rfl

theorem removeZeros_projectToSupport {s : ClusterState} (hs : s.IsNonTarget)
    {p : Fin s.numClusters → ℝ} {s' : ClusterState} (hprob : transitionProb s p s' ≠ 0) :
    removeZeros (projectToSupport s hs s') = removeZeros s' := by
  have hpos : 0 < (nonZeroClusters s).card := (card_nonZeroClusters_pos_iff s).mpr hs
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  have hcounts_le := transitionProb_ne_zero_counts_le hprob
  suffices hlist : nonZeroCountList (projectToSupport s hs s') = nonZeroCountList s' by
    unfold removeZeros
    rw [hlist]
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · have hproj_eq : projectToSupport s hs s' =
        ⟨(nonZeroClusters s).card + 1, Nat.succ_pos _,
          Fin.snoc (fun j ↦ s'.counts ((e j).1.castSucc.cast h1.symm))
            (s'.counts ((Fin.last s.numClusters).cast h1.symm))⟩ := by
      unfold projectToSupport
      rw [dite_eq_left h1]
    unfold nonZeroCountList
    rw [hproj_eq]
    dsimp only
    let ι : Fin ((nonZeroClusters s).card + 1) → Fin s'.numClusters := fun k ↦
      if hk : k.1 < (nonZeroClusters s).card then
        ((e ⟨k.1, hk⟩).1.castSucc.cast h1.symm)
      else
        ((Fin.last s.numClusters).cast h1.symm)
    refine filter_ne_zero_ofFn_eq_of_strictMono _ _ ι ?_ ?_ ?_
    · intro a b hab
      dsimp only [ι]
      split_ifs with ha hb hb
      · exact e.strictMono hab
      · have hlt := (e ⟨a.1, ha⟩).1.isLt
        simp only [Fin.lt_def, Fin.val_cast, Fin.val_castSucc, Fin.val_last]
        exact hlt
      · omega
      · omega
    · intro k
      dsimp only [ι]
      split_ifs with hk
      · have hk_eq : k = (⟨k.1, hk⟩ : Fin (nonZeroClusters s).card).castSucc := Fin.ext rfl
        exact (congrArg (Fin.snoc (fun j ↦ s'.counts ((e j).1.castSucc.cast h1.symm))
          (s'.counts ((Fin.last s.numClusters).cast h1.symm))) hk_eq).trans
          (Fin.snoc_castSucc _ _ _)
      · have hk_eq : k = Fin.last (nonZeroClusters s).card := by
          ext; dsimp; have := k.isLt; omega
        exact (congrArg (Fin.snoc (fun j ↦ s'.counts ((e j).1.castSucc.cast h1.symm))
          (s'.counts ((Fin.last s.numClusters).cast h1.symm))) hk_eq).trans
          (Fin.snoc_last _ _)
    · intro i' hi'
      let i_orig : Fin (s.numClusters + 1) := i'.cast h1
      rcases Fin.lastCases
        (motive := fun x ↦ x = Fin.last s.numClusters ∨ ∃ i : Fin s.numClusters, x = i.castSucc)
        (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) i_orig with hlast | ⟨i, hi_eq⟩
      · refine ⟨Fin.last (nonZeroClusters s).card, ?_⟩
        dsimp only [ι]
        simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
        ext; exact (congrArg Fin.val hlast).symm
      · have hi_nz : i ∈ nonZeroClusters s := by
          simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and]
          have hle := hcounts_le.1 h1 i
          have hi'_eq : i.castSucc.cast h1.symm = i' := by
            ext; exact (congrArg Fin.val hi_eq).symm
          rw [hi'_eq] at hle
          omega
        refine ⟨Fin.castSucc (e.symm ⟨i, hi_nz⟩), ?_⟩
        dsimp only [ι]
        simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte]
        have hej : (e (e.symm ⟨i, hi_nz⟩)).1 = i :=
          congrArg Subtype.val (e.apply_symm_apply ⟨i, hi_nz⟩)
        ext; exact (congrArg Fin.val hej).trans (congrArg Fin.val hi_eq).symm
  · have h2 : s'.numClusters = s.numClusters := by
      rw [transitionProb_def] at hprob
      rw [dite_eq_right h1] at hprob
      by_contra h2
      rw [dite_eq_right h2] at hprob
      exact hprob rfl
    have hproj_eq : projectToSupport s hs s' =
        ⟨(nonZeroClusters s).card, hpos, fun j ↦ s'.counts ((e j).1.cast h2.symm)⟩ := by
      unfold projectToSupport
      rw [dite_eq_right h1, dite_eq_left h2]
    unfold nonZeroCountList
    rw [hproj_eq]
    dsimp only
    refine filter_ne_zero_ofFn_eq_of_strictMono _ _ (fun j ↦ ((e j).1.cast h2.symm))
      (fun a b hab ↦ e.strictMono hab) (fun _ ↦ rfl) ?_
    intro i' hi'
    let i_orig : Fin s.numClusters := i'.cast h2
    have hi_nz : i_orig ∈ nonZeroClusters s := by
      simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := hcounts_le.2 h2 i_orig
      have hi'_eq : i_orig.cast h2.symm = i' := by ext; rfl
      rw [hi'_eq] at hle
      omega
    refine ⟨e.symm ⟨i_orig, hi_nz⟩, ?_⟩
    have hej : (e (e.symm ⟨i_orig, hi_nz⟩)).1 = i_orig :=
      congrArg Subtype.val (e.apply_symm_apply ⟨i_orig, hi_nz⟩)
    ext
    dsimp only [Fin.val_cast]
    exact congrArg Fin.val hej

theorem prod_nonZeroClusters_eq {s : ClusterState} (hs : s.IsNonTarget)
    (f : Fin s.numClusters → ℝ) (hf_zero : ∀ i ∉ nonZeroClusters s, f i = 1) :
    ∏ i : Fin s.numClusters, f i =
      ∏ j : Fin (removeZeros s).numClusters,
        f (((nonZeroClusters s).orderIsoOfFin rfl
          (j.cast (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))).1) := by
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  have hcompl : ∏ i ∈ (nonZeroClusters s)ᶜ, f i = 1 :=
    Finset.prod_eq_one fun i hi ↦ hf_zero i (Finset.mem_compl.mp hi)
  calc ∏ i : Fin s.numClusters, f i
      = (∏ i ∈ nonZeroClusters s, f i) * (∏ i ∈ (nonZeroClusters s)ᶜ, f i) :=
          (Finset.prod_mul_prod_compl (nonZeroClusters s) f).symm
    _ = ∏ i ∈ nonZeroClusters s, f i := by rw [hcompl, mul_one]
    _ = ∏ x ∈ (nonZeroClusters s).attach, f x.1 := (Finset.prod_attach _ _).symm
    _ = ∏ k : Fin (nonZeroClusters s).card, f (e k).1 :=
          (Equiv.prod_comp e.toEquiv (fun x : nonZeroClusters s ↦ f x.1)).symm
    _ = ∏ j : Fin (removeZeros s).numClusters,
          f (e (j.cast (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))).1 :=
          (Equiv.prod_comp
            (finCongr (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))
            (fun k : Fin (nonZeroClusters s).card ↦ f (e k).1)).symm

theorem sum_nonZeroClusters_eq {s : ClusterState} (hs : s.IsNonTarget)
    (f : Fin s.numClusters → ℕ) (hf_zero : ∀ i ∉ nonZeroClusters s, f i = 0) :
    ∑ i : Fin s.numClusters, f i =
      ∑ j : Fin (removeZeros s).numClusters,
        f (((nonZeroClusters s).orderIsoOfFin rfl
          (j.cast (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))).1) := by
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  have hcompl : ∑ i ∈ (nonZeroClusters s)ᶜ, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hf_zero i (Finset.mem_compl.mp hi)
  calc ∑ i : Fin s.numClusters, f i
      = (∑ i ∈ nonZeroClusters s, f i) + (∑ i ∈ (nonZeroClusters s)ᶜ, f i) :=
          (Finset.sum_add_sum_compl (nonZeroClusters s) f).symm
    _ = ∑ i ∈ nonZeroClusters s, f i := by rw [hcompl, add_zero]
    _ = ∑ x ∈ (nonZeroClusters s).attach, f x.1 := (Finset.sum_attach _ _).symm
    _ = ∑ k : Fin (nonZeroClusters s).card, f (e k).1 :=
          (Equiv.sum_comp e.toEquiv (fun x : nonZeroClusters s ↦ f x.1)).symm
    _ = ∑ j : Fin (removeZeros s).numClusters,
          f (e (j.cast (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))).1 :=
          (Equiv.sum_comp
            (finCongr (congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)))
            (fun k : Fin (nonZeroClusters s).card ↦ f (e k).1)).symm

theorem lemma_1_transitionProb_project {s : ClusterState} (hs : s.IsNonTarget)
    {p : Fin s.numClusters → ℝ} {s' : ClusterState} (hprob : transitionProb s p s' ≠ 0) :
    transitionProb (removeZeros s) (restrictActionToNonZero s hs p)
      (projectToSupport s hs s') = transitionProb s p s' ∧
    projectToSupport s hs s' ∈ reachableStates (removeZeros s) := by
  have hpos : 0 < (nonZeroClusters s).card := (card_nonZeroClusters_pos_iff s).mpr hs
  have hnum_r := congrArg ClusterState.numClusters (removeZeros_eq_orderIso hs)
  have hnum_r_card : (removeZeros s).numClusters = (nonZeroClusters s).card := hnum_r
  let e := (nonZeroClusters s).orderIsoOfFin rfl
  have hr_cnt : ∀ j : Fin (removeZeros s).numClusters,
      (removeZeros s).counts j = s.counts (e (j.cast hnum_r)).1 := by
    intro j
    have hr_eq := removeZeros_eq_orderIso hs
    dsimp only at hr_eq
    revert j
    generalize removeZeros s = r at hr_eq hnum_r ⊢
    subst hr_eq
    intro j
    rfl
  have hcounts_le := transitionProb_ne_zero_counts_le hprob
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · have hproj_eq : projectToSupport s hs s' =
        ⟨(nonZeroClusters s).card + 1, Nat.succ_pos _,
          Fin.snoc (fun j ↦ s'.counts ((e j).1.castSucc.cast h1.symm))
            (s'.counts ((Fin.last s.numClusters).cast h1.symm))⟩ := by
      unfold projectToSupport; rw [dite_eq_left h1]
    have h1' : (projectToSupport s hs s').numClusters = (removeZeros s).numClusters + 1 := by
      rw [hproj_eq, hnum_r_card]
    have hproj_cnt : ∀ j : Fin (removeZeros s).numClusters,
        (projectToSupport s hs s').counts ((j.castSucc).cast h1'.symm) =
          s'.counts ((e (j.cast hnum_r)).1.castSucc.cast h1.symm) := by
      intro j
      revert j h1'
      rw [hproj_eq]
      intro h1' j
      dsimp only
      have hcast_eq : (j.castSucc).cast h1'.symm = (j.cast hnum_r).castSucc := by ext; rfl
      rw [hcast_eq, Fin.snoc_castSucc]
    have hact_proj : (projectToSupport s hs s').activeTerminals = s'.activeTerminals := by
      rw [hproj_eq]
      simp_rw [ClusterState.activeTerminals_def]
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.snoc_castSucc, Fin.snoc_last]
      have hcast_s' : ∑ i' : Fin s'.numClusters, s'.counts i' =
          ∑ i : Fin (s.numClusters + 1), s'.counts (i.cast h1.symm) :=
        (Equiv.sum_comp (finCongr h1.symm) s'.counts).symm
      rw [hcast_s', Fin.sum_univ_castSucc]
      congr 1
      have hsum_nz := sum_nonZeroClusters_eq hs
        (fun i : Fin s.numClusters ↦ s'.counts (i.castSucc.cast h1.symm)) fun i hi ↦ by
          have hi0 : s.counts i = 0 := by
            simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega
          have hle := hcounts_le.1 h1 i
          omega
      rw [hsum_nz]
      exact (Equiv.sum_comp (finCongr hnum_r)
        (fun k : Fin (nonZeroClusters s).card ↦ s'.counts ((e k).1.castSucc.cast h1.symm))).symm
    have hlast_proj : (projectToSupport s hs s').counts
        ((Fin.last (removeZeros s).numClusters).cast h1'.symm) =
        s'.counts ((Fin.last s.numClusters).cast h1.symm) := by
      clear hproj_cnt
      revert h1'
      rw [hproj_eq]
      intro h1'
      dsimp only
      have hlast_eq : (Fin.last (removeZeros s).numClusters).cast h1'.symm =
          Fin.last (nonZeroClusters s).card := by ext; dsimp; omega
      rw [hlast_eq, Fin.snoc_last]
    have hdiff_proj : ∑ j : Fin (removeZeros s).numClusters,
        ((removeZeros s).counts j -
          (projectToSupport s hs s').counts ((j.castSucc).cast h1'.symm)) =
        ∑ i : Fin s.numClusters, (s.counts i - s'.counts (i.castSucc.cast h1.symm)) := by
      symm
      refine (sum_nonZeroClusters_eq hs
        (fun i : Fin s.numClusters ↦ s.counts i - s'.counts (i.castSucc.cast h1.symm))
        fun i hi ↦ ?_).trans ?_
      · have hi0 : s.counts i = 0 := by
            simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega
        omega
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hr_cnt, hproj_cnt]
    have hprod_proj : transitionProd (removeZeros s) (restrictActionToNonZero s hs p)
        (fun j ↦ (projectToSupport s hs s').counts ((j.castSucc).cast h1'.symm)) =
        transitionProd s p (fun i ↦ s'.counts (i.castSucc.cast h1.symm)) := by
      rw [transitionProd_def]
      symm
      refine (prod_nonZeroClusters_eq hs
        (fun i : Fin s.numClusters ↦
          (Nat.choose (s.counts i) (s'.counts (i.castSucc.cast h1.symm)) : ℝ) *
            (1 - p i) ^ s'.counts (i.castSucc.cast h1.symm) *
            p i ^ (s.counts i - s'.counts (i.castSucc.cast h1.symm)))
        fun i hi ↦ ?_).trans ?_
      · have hi0 : s.counts i = 0 := by
          simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
        have hle := hcounts_le.1 h1 i
        have hs'0 : s'.counts (i.castSucc.cast h1.symm) = 0 := by omega
        simp [hi0, hs'0]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hr_cnt, hproj_cnt]
        rfl
    refine ⟨?_, ?_⟩
    · simp_rw [transitionProb_def]
      rw [dite_eq_left h1', dite_eq_left h1]
      simp only [hact_proj, removeZeros_activeTerminals, hdiff_proj, hprod_proj]
    · rw [reachableStates_def]
      rw [Finset.mem_union]
      right
      rw [Finset.mem_image]
      refine ⟨fun j ↦ (projectToSupport s hs s').counts (j.castSucc.cast h1'.symm), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range, Nat.lt_succ_iff, hproj_cnt, hr_cnt]
        exact hcounts_le.1 h1 (e (j.cast hnum_r)).1
      · refine clusterState_eq_of_cast h1'.symm fun k ↦ ?_
        dsimp only
        rcases Fin.lastCases
          (motive := fun x ↦ x = Fin.last (removeZeros s).numClusters ∨
            ∃ j : Fin (removeZeros s).numClusters, x = j.castSucc)
          (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) k with hkl | ⟨j, rfl⟩
        · rw [hkl, Fin.snoc_last, hlast_proj]
          have hsum_s' : ∑ i' : Fin s'.numClusters, s'.counts i' =
              ∑ i : Fin (s.numClusters + 1), s'.counts (i.cast h1.symm) :=
            (Equiv.sum_comp (finCongr h1.symm) s'.counts).symm
          have hsum_all : ∑ i : Fin s.numClusters,
              (s.counts i - s'.counts (i.castSucc.cast h1.symm)) =
              s'.counts ((Fin.last s.numClusters).cast h1.symm) := by
            rw [transitionProb_def] at hprob
            rw [dite_eq_left h1] at hprob
            dsimp only at hprob
            split_ifs at hprob with hcond
            · have htot : (∑ i : Fin s.numClusters,
                  (s.counts i - s'.counts (i.castSucc.cast h1.symm))) +
                  (∑ i : Fin s.numClusters, s'.counts (i.castSucc.cast h1.symm)) =
                  s.activeTerminals := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hcounts_le.1 h1 i)
              have hact_s' : s'.activeTerminals =
                  (∑ i : Fin s.numClusters, s'.counts (i.castSucc.cast h1.symm)) +
                  s'.counts ((Fin.last s.numClusters).cast h1.symm) := by
                rw [ClusterState.activeTerminals_def]
                rw [hsum_s', Fin.sum_univ_castSucc]
              omega
            · exact absurd rfl hprob
          rw [← hsum_all]
          symm
          refine (sum_nonZeroClusters_eq hs
            (fun i : Fin s.numClusters ↦ s.counts i - s'.counts (i.castSucc.cast h1.symm))
            fun i hi ↦ ?_).trans ?_
          · have hi0 : s.counts i = 0 := by
              simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              omega
            omega
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hr_cnt, hproj_cnt]
        · rw [Fin.snoc_castSucc]
  · have h2 : s'.numClusters = s.numClusters := by
      rw [transitionProb_def] at hprob
      rw [dite_eq_right h1] at hprob
      by_contra h2
      rw [dite_eq_right h2] at hprob
      exact hprob rfl
    have hproj_eq : projectToSupport s hs s' =
        ⟨(nonZeroClusters s).card, hpos, fun j ↦ s'.counts ((e j).1.cast h2.symm)⟩ := by
      unfold projectToSupport
      rw [dite_eq_right h1, dite_eq_left h2]
    have h1' : (projectToSupport s hs s').numClusters ≠ (removeZeros s).numClusters + 1 := by
      rw [hproj_eq, hnum_r_card]; dsimp only; omega
    have h2' : (projectToSupport s hs s').numClusters = (removeZeros s).numClusters := by
      rw [hproj_eq, hnum_r_card]
    have hact_proj : (projectToSupport s hs s').activeTerminals = s'.activeTerminals := by
      rw [hproj_eq]
      simp_rw [ClusterState.activeTerminals_def]
      have hcast_s' : ∑ i' : Fin s'.numClusters, s'.counts i' =
          ∑ i : Fin s.numClusters, s'.counts (i.cast h2.symm) :=
        (Equiv.sum_comp (finCongr h2.symm) s'.counts).symm
      rw [hcast_s']
      have hsum_nz := sum_nonZeroClusters_eq hs
        (fun i : Fin s.numClusters ↦ s'.counts (i.cast h2.symm)) fun i hi ↦ by
          have hi0 : s.counts i = 0 := by
            simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega
          have hle := hcounts_le.2 h2 i
          omega
      rw [hsum_nz]
      exact (Equiv.sum_comp (finCongr hnum_r)
        (fun k : Fin (nonZeroClusters s).card ↦ s'.counts ((e k).1.cast h2.symm))).symm
    have hproj_cnt : ∀ j : Fin (removeZeros s).numClusters,
        (projectToSupport s hs s').counts (j.cast h2'.symm) =
          s'.counts ((e (j.cast hnum_r)).1.cast h2.symm) := by
      intro j
      revert j h2'
      rw [hproj_eq]
      intro h2' j
      rfl
    have hdiff_proj : ∑ j : Fin (removeZeros s).numClusters,
        ((removeZeros s).counts j - (projectToSupport s hs s').counts (j.cast h2'.symm)) =
        ∑ i : Fin s.numClusters, (s.counts i - s'.counts (i.cast h2.symm)) := by
      symm
      refine (sum_nonZeroClusters_eq hs
        (fun i : Fin s.numClusters ↦ s.counts i - s'.counts (i.cast h2.symm))
        fun i hi ↦ ?_).trans ?_
      · have hi0 : s.counts i = 0 := by
            simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega
        omega
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hr_cnt, hproj_cnt]
    have hprod_proj : transitionProd (removeZeros s) (restrictActionToNonZero s hs p)
        (fun j ↦ (projectToSupport s hs s').counts (j.cast h2'.symm)) =
        transitionProd s p (fun i ↦ s'.counts (i.cast h2.symm)) := by
      rw [transitionProd_def]
      symm
      refine (prod_nonZeroClusters_eq hs
        (fun i : Fin s.numClusters ↦
          (Nat.choose (s.counts i) (s'.counts (i.cast h2.symm)) : ℝ) *
            (1 - p i) ^ s'.counts (i.cast h2.symm) *
            p i ^ (s.counts i - s'.counts (i.cast h2.symm)))
        fun i hi ↦ ?_).trans ?_
      · have hi0 : s.counts i = 0 := by
          simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
        have hle := hcounts_le.2 h2 i
        have hs'0 : s'.counts (i.cast h2.symm) = 0 := by omega
        simp [hi0, hs'0]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hr_cnt, hproj_cnt]
        rfl
    have hself_iff : projectToSupport s hs s' = removeZeros s ↔ s' = s := by
      constructor
      · intro heq_r
        refine clusterState_eq_of_cast h2 fun i' ↦ ?_
        let i : Fin s.numClusters := i'.cast h2
        have hi'_eq : i.cast h2.symm = i' := by ext; rfl
        by_cases hi : i ∈ nonZeroClusters s
        · let k := e.symm ⟨i, hi⟩
          let j : Fin (removeZeros s).numClusters := k.cast hnum_r.symm
          have hj_eq : (projectToSupport s hs s').counts (j.cast h2'.symm) =
              (removeZeros s).counts j := by
            generalize projectToSupport s hs s' = p_st at heq_r h2'
            subst heq_r
            rfl
          rw [hproj_cnt, hr_cnt] at hj_eq
          have hek : (e (j.cast hnum_r)).1 = i := by
            have hk_eq : j.cast hnum_r = k := by ext; rfl
            rw [hk_eq]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          have hcast_i : ((e (j.cast hnum_r)).1.cast h2.symm) = i' := by
            rw [← hi'_eq]
            congr 1
          rw [hcast_i, hek] at hj_eq
          exact hj_eq
        · have hi0 : s.counts i = 0 := by
            simp only [nonZeroClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega
          dsimp only [i] at hi0
          have hle := hcounts_le.2 h2 (i'.cast h2)
          rw [hi'_eq] at hle
          omega
      · intro heq_s
        refine clusterState_eq_of_cast h2' fun j ↦ ?_
        let k : Fin (removeZeros s).numClusters := j.cast h2'
        have hj_eq : j = k.cast h2'.symm := by ext; rfl
        rw [hj_eq, hproj_cnt, hr_cnt]
        subst heq_s
        rfl
    refine ⟨?_, ?_⟩
    · simp_rw [transitionProb_def]
      rw [dite_eq_right h1', dite_eq_left h2', dite_eq_right h1, dite_eq_left h2]
      simp only [hact_proj, removeZeros_activeTerminals, hdiff_proj, hself_iff, hprod_proj]
    · rw [reachableStates_def]
      rw [Finset.mem_union]
      left
      rw [Finset.mem_image]
      refine ⟨fun j ↦ (projectToSupport s hs s').counts (j.cast h2'.symm), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range, Nat.lt_succ_iff, hproj_cnt, hr_cnt]
        exact hcounts_le.2 h2 (e (j.cast hnum_r)).1
      · refine clusterState_eq_of_cast h2'.symm fun j ↦ ?_
        rfl

end Papers.arxiv_2504_02376
