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

public import Papers.arxiv_2504_02376.ProtocolModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Order.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Sequences

/-!
# Genie-Aided Goal-MDP, Value Iteration & Truncated State Space Cardinality

This module formalizes Section IV-A (`sec:MDP`, Eqs. 29–35) of Chen and Chen
(`arXiv:2504.02376v1`):

* Expected reservation duration $\mathcal{E} = \sum_{k=1}^{s_N} \frac{1}{k p (1-p)^{k-1}}$ under
  unified transmission probability $p \in (0, 1)$ (Eq. 29) and the adaptive policy $p = 1/k$
  achieving $\mathcal{E} \le s_N e < \infty$ (Eq. 30), establishing target-state reachability.
* The genie-aided Goal-MDP Bellman operator (Eq. 31), Value Iteration Algorithm (VIA) sequence
  $V_i(s)$ (Eq. 32), monotonicity, uniform upper bound $V_i(s) \le s_N e$, unconditional
  convergence $\lim_{i \to \infty} V_i(s) = V(s)$, Bellman fixed-point property, and existence
  of an optimal policy $\pi^*(s)$ attaining the minimum over the compact action cube $[0, 1]^{s_M}$
  (Eq. 33).
* The exact cardinality formula $\sum_{N=1}^{N_{\max}} \sum_{m=1}^{M_{\max}}
  \binom{N + m - 1}{m - 1}$ for the truncated state space (Eq. 34).

## Main declarations

* `uniformExpectedSlots`, `adaptiveExpectedSlots`: expected slots to reach $\mathcal{T}$ (Eqs.
  29–30).
* `adaptiveExpectedSlots_le_mul_exp`: proof that $\mathcal{E}_{\mathrm{opt}}(N) \le N e$ (Eq. 30).
* `genieBellmanOp`, `genieVIAIter`, `genieValueFunction`: Bellman operator, VIA iterates $V_i$,
  and converged value function $V$ for $\mathcal{M}$ (Eqs. 31–32).
* `genieVIAIter_monotone`, `genieVIAIter_le_mul_exp`, `tendsto_genieVIAIter`: convergence of VIA.
* `genieValueFunction_bellman`, `exists_genieOptimalAction`: Bellman optimality and optimal
  policy attainment (Eqs. 31, 33).
* `truncatedStateSpace`, `card_truncatedStateSpace`: truncated state space cardinality (Eq. 34).

## Source correspondence

* Section IV-A (`sec:MDP`), Eqs. 29–34.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02376

open Finset BigOperators

/-! ### Expected Resolution Time & Target Reachability (Eqs. 29–30) -/

/-- Expected number of time slots $\mathcal{E} = \sum_{k=1}^N \frac{1}{k p (1-p)^{k-1}}$ to
resolve $N$ active terminals under unified transmission probability $p$ (Eq. 29). -/
noncomputable def uniformExpectedSlots (N : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) * p * (1 - p) ^ (k - 1))

/-- Expected number of time slots $\mathcal{E} = \sum_{k=1}^N \frac{1}{(1 - 1/k)^{k-1}}$ under
the adaptive unified policy $p = 1/k$ when $k$ active terminals remain (Eq. 30). -/
noncomputable def adaptiveExpectedSlots (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (1 - 1 / (k : ℝ)) ^ (k - 1)

theorem adaptiveExpectedSlots_term_eq {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) * (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (k - 1)) =
      1 / (1 - 1 / (k : ℝ)) ^ (k - 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_ne
  rw [hmul, one_mul]

/-- Fundamental bound $(1 - 1/k)^{k-1} \ge e^{-1}$, equivalently $1 / (1 - 1/k)^{k-1} \le e$,
for every positive integer $k \ge 1$ (Eq. 30). -/
theorem inv_one_sub_inv_pow_le_exp {k : ℕ} (hk : 1 ≤ k) :
    1 / (1 - 1 / (k : ℝ)) ^ (k - 1) ≤ Real.exp 1 := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hgt
  · simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, sub_self,
      Nat.sub_self, pow_zero]
    exact Real.one_le_exp zero_le_one
  · have hk1 : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hgt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hsub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hbase : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
      field_simp
    have hinv : 1 / (1 - 1 / (k : ℝ)) = 1 + 1 / ((k : ℝ) - 1) := by
      rw [hbase]
      field_simp
      ring
    have hexp_step : 1 + 1 / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((k : ℝ) - 1))]
    rw [one_div, ← inv_pow, ← one_div, hinv]
    calc
      (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1)
        ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ (k - 1) := by gcongr
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk, Nat.cast_one]
          rw [hcast, mul_one_div_cancel (ne_of_gt hsub_pos)]

/-- Under the adaptive policy $p = 1/k$, the expected number of time slots to resolve $N$
active terminals satisfies $\mathcal{E} \le N \cdot e < \infty$ (Eq. 30). -/
theorem adaptiveExpectedSlots_le_mul_exp (N : ℕ) :
    adaptiveExpectedSlots N ≤ (N : ℝ) * Real.exp 1 := by
  unfold adaptiveExpectedSlots
  calc
    ∑ k ∈ Finset.Icc 1 N, 1 / (1 - 1 / (k : ℝ)) ^ (k - 1)
      ≤ ∑ _k ∈ Finset.Icc 1 N, Real.exp 1 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact inv_one_sub_inv_pow_le_exp (Finset.mem_Icc.mp hk).1
    _ = (N : ℝ) * Real.exp 1 := by
        simp [Finset.sum_const, Nat.card_Icc]

/-! ### Single-Step Success Probability Under Uniform Action -/

/-- Under a uniform transmission action $p \in [0, 1]$ at any non-target state $s$ with
$s_N = k \ge 1$, the probability of transitioning to a state with $k - 1$ active terminals
equals $k p (1 - p)^{k-1}$. -/
theorem sum_transitionProb_success_uniform (s : ClusterState) (p : ℝ) :
    ∑ s' ∈ (reachableStates s).filter (fun s' ↦ s'.activeTerminals + 1 = s.activeTerminals),
      transitionProb s (uniformAction s p) s' =
      (s.activeTerminals : ℝ) * p * (1 - p) ^ (s.activeTerminals - 1) := by
  let dom := Fintype.piFinset (fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1))
  let fSame : (Fin s.numClusters → ℕ) → ClusterState :=
    fun c ↦ ⟨s.numClusters, s.numClusters_pos, c⟩
  let fNext : (Fin s.numClusters → ℕ) → ClusterState :=
    fun c ↦ ⟨s.numClusters + 1, Nat.succ_pos _,
      Fin.snoc c (∑ i : Fin s.numClusters, (s.counts i - c i))⟩
  have hinjSame : Function.Injective fSame :=
    fun _ _ h ↦ eq_of_heq (ClusterState.mk.inj h).2
  have hdisj : Disjoint (dom.image fSame) (dom.image fNext) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨c₂, _, hc⟩
    have hnum : (fNext c₂).numClusters = (fSame c₁).numClusters :=
      congrArg ClusterState.numClusters hc
    simp [fNext, fSame] at hnum
  have hreach : reachableStates s = dom.image fSame ∪ dom.image fNext := rfl
  rw [hreach, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  have hnext0 : ∑ s' ∈ (dom.image fNext).filter
      (fun s' ↦ s'.activeTerminals + 1 = s.activeTerminals),
      transitionProb s (uniformAction s p) s' = 0 := by
    apply Finset.sum_eq_zero
    intro s' hs'
    rcases Finset.mem_filter.mp hs' with ⟨hmem, hact⟩
    rcases Finset.mem_image.mp hmem with ⟨c, hc, rfl⟩
    have hle : ∀ i, c i ≤ s.counts i := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hc) i))
    have hact_eq : (fNext c).activeTerminals = s.activeTerminals := by
      unfold fNext
      rw [ClusterState.activeTerminals_def]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    omega
  rw [hnext0, add_zero, Finset.filter_image,
    Finset.sum_image (fun _ _ _ _ h ↦ hinjSame h)]
  let dom1 := dom.filter (fun c ↦ (fSame c).activeTerminals + 1 = s.activeTerminals)
  have hterm : ∀ c ∈ dom1,
      transitionProb s (uniformAction s p) (fSame c) =
        (∏ i : Fin s.numClusters, (Nat.choose (s.counts i) (c i) : ℝ)) *
          p * (1 - p) ^ (s.activeTerminals - 1) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcdom, hact⟩
    have hle : ∀ i, c i ≤ s.counts i := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hcdom) i))
    have hsum_add : (∑ i : Fin s.numClusters, (s.counts i - c i)) +
        (fSame c).activeTerminals = s.activeTerminals := by
      unfold fSame
      rw [ClusterState.activeTerminals_def]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    have hdiff1 : ∑ i : Fin s.numClusters, (s.counts i - c i) = 1 := by omega
    have hact_val : (fSame c).activeTerminals = s.activeTerminals - 1 := by omega
    have hne : (fSame c).numClusters ≠ s.numClusters + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    rw [transitionProb_def]
    simp only [hne, ↓reduceDIte]
    rw [dite_eq_left rfl]
    have hcond : ((fSame c).activeTerminals + 1 = s.activeTerminals ∧
        ∑ i : Fin s.numClusters, (s.counts i - (fSame c).counts (i.cast rfl)) = 1) ∨
        fSame c = s := Or.inl ⟨hact, hdiff1⟩
    simp only [hcond, ↓reduceIte]
    rw [transitionProd_def, uniformAction_def]
    have hcounts_eq : ∀ i : Fin s.numClusters, (fSame c).counts (i.cast rfl) = c i := fun _ ↦ rfl
    simp_rw [hcounts_eq]
    have hprod_split : (∏ i : Fin s.numClusters,
        (Nat.choose (s.counts i) (c i) : ℝ) * (1 - p) ^ (c i) * p ^ (s.counts i - c i)) =
        (∏ i : Fin s.numClusters, (Nat.choose (s.counts i) (c i) : ℝ)) *
        ((∏ i : Fin s.numClusters, (1 - p) ^ (c i)) *
         (∏ i : Fin s.numClusters, p ^ (s.counts i - c i))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hprod_split, Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ c i) (1 - p),
      Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ s.counts i - c i) p]
    have hsum_c : ∑ i : Fin s.numClusters, c i = s.activeTerminals - 1 := hact_val
    rw [hsum_c, hdiff1, pow_one]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  have hvand_nat : ∑ c ∈ dom1, (∏ i : Fin s.numClusters, Nat.choose (s.counts i) (c i)) =
      s.activeTerminals := by
    let posClus := Finset.univ.filter (fun i : Fin s.numClusters ↦ 0 < s.counts i)
    let dropOne : Fin s.numClusters → (Fin s.numClusters → ℕ) :=
      fun i₀ i ↦ if i = i₀ then s.counts i - 1 else s.counts i
    have hbij : dom1 = posClus.image dropOne := by
      ext c
      simp only [dom1, dom, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_image, posClus, Finset.mem_univ, true_and, dropOne]
      constructor
      · rintro ⟨hle_lt, hact⟩
        have hle : ∀ i, c i ≤ s.counts i := fun i ↦ Nat.lt_succ_iff.mp (hle_lt i)
        have hsum_add : (∑ i : Fin s.numClusters, (s.counts i - c i)) +
            (fSame c).activeTerminals = s.activeTerminals := by
          unfold fSame
          rw [ClusterState.activeTerminals_def]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
        have hdiff1 : ∑ i : Fin s.numClusters, (s.counts i - c i) = 1 := by omega
        obtain ⟨i₀, _, hi₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
          ∑ i : Fin s.numClusters, (s.counts i - c i) ≠ 0)
        refine ⟨i₀, by omega, funext fun i ↦ ?_⟩
        by_cases hi : i = i₀
        · subst hi
          have hle1 : s.counts i - c i ≤ 1 := by
            calc s.counts i - c i ≤ ∑ j, (s.counts j - c j) :=
              Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s.counts j - c j)) (Finset.mem_univ i)
              _ = 1 := hdiff1
          have hci_lt := hle i
          simp only [↓reduceIte]
          omega
        · have hzero : s.counts i - c i = 0 := by
            by_contra hne0
            have hge2 : 2 ≤ (s.counts i - c i) + (s.counts i₀ - c i₀) := by omega
            have hle_sum : (s.counts i - c i) + (s.counts i₀ - c i₀) ≤
                ∑ j, (s.counts j - c j) :=
              Finset.add_le_sum (fun j _ ↦ Nat.zero_le (s.counts j - c j))
                (Finset.mem_univ i) (Finset.mem_univ i₀) hi
            omega
          have hci_lt := hle i
          simp only [hi, ↓reduceIte]
          omega
      · rintro ⟨i₀, hi₀, rfl⟩
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only
          split_ifs <;> omega
        · unfold fSame; rw [ClusterState.activeTerminals_def, ClusterState.activeTerminals_def]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ s.counts (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase i₀,
              (if x = i₀ then s.counts x - 1 else s.counts x) =
              ∑ x ∈ Finset.univ.erase i₀, s.counts x := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : x ≠ i₀ := Finset.ne_of_mem_erase hx
            simp only [hne, ↓reduceIte]
          rw [hrest]
          omega
    have hinj_drop : Set.InjOn dropOne posClus := by
      intro i₁ hi₁ i₂ hi₂ heq
      by_contra hne
      have h1 := congrFun heq i₁
      have hi₁_pos : 0 < s.counts i₁ := (Finset.mem_filter.mp hi₁).2
      simp only [dropOne, ↓reduceIte, hne] at h1
      omega
    rw [hbij, Finset.sum_image hinj_drop]
    have hterm_nat : ∀ i₀ ∈ posClus,
        (∏ i : Fin s.numClusters, Nat.choose (s.counts i) (dropOne i₀ i)) = s.counts i₀ := by
      intro i₀ hi₀
      have hi₀_pos : 0 < s.counts i₀ := (Finset.mem_filter.mp hi₀).2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hrest1 : ∏ i ∈ Finset.univ.erase i₀, Nat.choose (s.counts i) (dropOne i₀ i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [dropOne, hne]
      rw [hrest1, mul_one]
      simp only [dropOne, ↓reduceIte]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s.counts i₀ ≠ 0) with ⟨m, hm⟩
      rw [hm]
      simp
    rw [Finset.sum_congr rfl hterm_nat, Finset.sum_filter]
    rw [ClusterState.activeTerminals_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hpos
    · rfl
    · omega
  have hcast_eq : ((∑ c ∈ dom1, ∏ i : Fin s.numClusters, Nat.choose (s.counts i) (c i) : ℕ) : ℝ) =
      (s.activeTerminals : ℝ) := congrArg Nat.cast hvand_nat
  simpa only [Nat.cast_sum, Nat.cast_prod] using hcast_eq

/-! ### Genie-Aided Goal-MDP Bellman Operator & Value Iteration (Eqs. 31–33) -/

/-- Set of Bellman backup values $\{C(s) + \sum_{s'} P(s' \mid s, \mathbf{p}) W(s') \mid
\mathbf{p} \in \mathcal{A}^s\}$ at state $s$ for continuation value function $W$. -/
noncomputable def genieBackupSet (W : ClusterState → ℝ) (s : ClusterState) : Set ℝ :=
  {val | ∃ p : Fin s.numClusters → ℝ, IsValidAction s p ∧
    val = stateCost s + ∑ s' ∈ reachableStates s, transitionProb s p s' * W s'}

theorem genieBackupSet_def (W : ClusterState → ℝ) (s : ClusterState) :
    genieBackupSet W s =
      {val | ∃ p : Fin s.numClusters → ℝ, IsValidAction s p ∧
        val = stateCost s + ∑ s' ∈ reachableStates s, transitionProb s p s' * W s'} := rfl

theorem genieBackupSet_nonempty (W : ClusterState → ℝ) (s : ClusterState) :
    (genieBackupSet W s).Nonempty :=
  ⟨_, allTransmitAction s, isValidAction_allTransmit s, rfl⟩

theorem genieBackupSet_bddBelow {W : ClusterState → ℝ} (hW : ∀ s', 0 ≤ W s') (s : ClusterState) :
    BddBelow (genieBackupSet W s) := by
  refine ⟨0, ?_⟩
  rintro val ⟨p, hp, rfl⟩
  have h1 : 0 ≤ stateCost s := stateCost_nonneg s
  have h2 : 0 ≤ ∑ s' ∈ reachableStates s, transitionProb s p s' * W s' :=
    Finset.sum_nonneg fun s' _ ↦ mul_nonneg (transitionProb_nonneg hp s') (hW s')
  linarith

/-- Bellman optimality operator $T$ for the genie-aided Goal-MDP $\mathcal{M}$ (Eq. 31):
$0$ on target states $s \in \mathcal{T}$ and $\inf_{\mathbf{p} \in \mathcal{A}^s}
\{C(s) + \sum_{s'} P(s' \mid s, \mathbf{p}) W(s')\}$ on non-target states $s \in \mathcal{S}$. -/
noncomputable def genieBellmanOp (W : ClusterState → ℝ) (s : ClusterState) : ℝ :=
  if s.IsTarget then 0 else sInf (genieBackupSet W s)

@[simp]
theorem genieBellmanOp_of_isTarget (W : ClusterState → ℝ) {s : ClusterState} (hs : s.IsTarget) :
    genieBellmanOp W s = 0 := by
  simp [genieBellmanOp, hs]

theorem genieBellmanOp_of_isNonTarget (W : ClusterState → ℝ) {s : ClusterState}
    (hs : s.IsNonTarget) :
    genieBellmanOp W s = sInf (genieBackupSet W s) := by
  have hnot : ¬ s.IsTarget := (ClusterState.not_isTarget_iff s).mpr hs
  simp [genieBellmanOp, hnot]

/-- Value Iteration Algorithm (VIA) iterates $V_i(s)$ starting from $V_0(s) = 0$ (Eq. 32). -/
noncomputable def genieVIAIter : ℕ → ClusterState → ℝ
  | 0, _ => 0
  | i + 1, s => genieBellmanOp (genieVIAIter i) s

@[simp]
theorem genieVIAIter_zero (s : ClusterState) : genieVIAIter 0 s = 0 := rfl

theorem genieVIAIter_succ (i : ℕ) (s : ClusterState) :
    genieVIAIter (i + 1) s = genieBellmanOp (genieVIAIter i) s := rfl

@[simp]
theorem genieVIAIter_of_isTarget (i : ℕ) {s : ClusterState} (hs : s.IsTarget) :
    genieVIAIter i s = 0 := by
  cases i with
  | zero => rfl
  | succ i => exact genieBellmanOp_of_isTarget _ hs

theorem genieVIAIter_nonneg (i : ℕ) (s : ClusterState) : 0 ≤ genieVIAIter i s := by
  induction i generalizing s with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases hs : s.IsTarget
    · rw [genieVIAIter_of_isTarget (i + 1) hs]
    · simp only [genieVIAIter, genieBellmanOp, hs, ↓reduceIte]
      exact Real.sInf_nonneg fun val ⟨p, hp, hval⟩ ↦ by
        rw [hval]
        have h1 : 0 ≤ stateCost s := stateCost_nonneg s
        have h2 : 0 ≤ ∑ s' ∈ reachableStates s, transitionProb s p s' * genieVIAIter i s' :=
          Finset.sum_nonneg fun s' _ ↦ mul_nonneg (transitionProb_nonneg hp s') (ih s')
        linarith

theorem genieBellmanOp_mono {W₁ W₂ : ClusterState → ℝ} (hW1 : ∀ s, 0 ≤ W₁ s)
    (hle : ∀ s, W₁ s ≤ W₂ s) (s : ClusterState) :
    genieBellmanOp W₁ s ≤ genieBellmanOp W₂ s := by
  by_cases hs : s.IsTarget
  · simp [genieBellmanOp_of_isTarget _ hs]
  · simp only [genieBellmanOp, hs, ↓reduceIte]
    refine le_csInf (genieBackupSet_nonempty W₂ s) ?_
    rintro val ⟨p, hp, rfl⟩
    refine (csInf_le (genieBackupSet_bddBelow hW1 s) ⟨p, hp, rfl⟩).trans ?_
    gcongr with s' _
    · exact transitionProb_nonneg hp s'
    · exact hle s'

/-- Monotonicity of VIA iterates: $V_i(s) \le V_{i+1}(s)$ for all $i \ge 0$ and all states $s$. -/
theorem genieVIAIter_monotone (s : ClusterState) : Monotone (fun i ↦ genieVIAIter i s) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  revert s
  induction i with
  | zero =>
    intro s
    exact genieVIAIter_nonneg 1 s
  | succ i ih =>
    intro s
    exact genieBellmanOp_mono (genieVIAIter_nonneg i) ih s

/-- Uniform analytical upper bound $V_i(s) \le s_N \cdot e$ for every VIA iteration $i \ge 0$ and
every state $s \in \mathcal{S} \cup \mathcal{T}$, obtained by comparing against the adaptive
policy $p_r = 1 / s_N$. -/
theorem genieVIAIter_le_mul_exp (i : ℕ) (s : ClusterState) :
    genieVIAIter i s ≤ (s.activeTerminals : ℝ) * Real.exp 1 := by
  induction i generalizing s with
  | zero =>
    simp only [genieVIAIter_zero]
    positivity
  | succ i ih =>
    by_cases hs : s.IsTarget
    · rw [genieVIAIter_of_isTarget (i + 1) hs]
      positivity
    · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp hs
      have hk_pos : 1 ≤ s.activeTerminals := hnon
      let k := s.activeTerminals
      let p0 : ℝ := 1 / (k : ℝ)
      have hp0_mem : p0 ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact Nat.one_le_cast.mpr hk_pos
      have hp0_valid : IsValidAction s (uniformAction s p0) := isValidAction_uniform hp0_mem s
      have hbell_le : genieVIAIter (i + 1) s ≤
          stateCost s + ∑ s' ∈ reachableStates s,
            transitionProb s (uniformAction s p0) s' * genieVIAIter i s' := by
        simp only [genieVIAIter, genieBellmanOp, hs, ↓reduceIte]
        exact csInf_le (genieBackupSet_bddBelow (genieVIAIter_nonneg i) s)
          ⟨uniformAction s p0, hp0_valid, rfl⟩
      let succSet := (reachableStates s).filter (fun s' ↦ s'.activeTerminals + 1 = k)
      let staySet := (reachableStates s).filter (fun s' ↦ ¬ (s'.activeTerminals + 1 = k))
      have hsplit : ∑ s' ∈ reachableStates s,
          transitionProb s (uniformAction s p0) s' * genieVIAIter i s' =
          (∑ s' ∈ succSet, transitionProb s (uniformAction s p0) s' * genieVIAIter i s') +
          (∑ s' ∈ staySet, transitionProb s (uniformAction s p0) s' * genieVIAIter i s') := by
        rw [← Finset.sum_filter_add_sum_filter_not (reachableStates s)
          (fun s' ↦ s'.activeTerminals + 1 = k)]
      have hq_eq : ∑ s' ∈ succSet, transitionProb s (uniformAction s p0) s' =
          (1 - 1 / (k : ℝ)) ^ (k - 1) := by
        rw [sum_transitionProb_success_uniform s p0]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [k, p0]
        rw [mul_one_div_cancel hk_ne, one_mul]
      have hsum_tot : (∑ s' ∈ succSet, transitionProb s (uniformAction s p0) s') +
          (∑ s' ∈ staySet, transitionProb s (uniformAction s p0) s') = 1 := by
        calc (∑ s' ∈ succSet, transitionProb s (uniformAction s p0) s') +
              (∑ s' ∈ staySet, transitionProb s (uniformAction s p0) s')
            = ∑ s' ∈ reachableStates s, transitionProb s (uniformAction s p0) s' :=
                Finset.sum_filter_add_sum_filter_not (reachableStates s)
                  (fun s' ↦ s'.activeTerminals + 1 = k)
                  (fun s' ↦ transitionProb s (uniformAction s p0) s')
          _ = 1 := sum_transitionProb_eq_one s (uniformAction s p0)
      have hsucc_bound : ∑ s' ∈ succSet,
          transitionProb s (uniformAction s p0) s' * genieVIAIter i s' ≤
          (∑ s' ∈ succSet, transitionProb s (uniformAction s p0) s') *
            (((k : ℝ) - 1) * Real.exp 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s' hs' ↦ ?_
        have hact : s'.activeTerminals + 1 = k := (Finset.mem_filter.mp hs').2
        have hcast : (s'.activeTerminals : ℝ) = (k : ℝ) - 1 := by
          have : s'.activeTerminals = k - 1 := by omega
          rw [this, Nat.cast_sub hk_pos, Nat.cast_one]
        exact mul_le_mul_of_nonneg_left ((ih s').trans (by rw [hcast]))
          (transitionProb_nonneg hp0_valid s')
      have hstay_bound : ∑ s' ∈ staySet,
          transitionProb s (uniformAction s p0) s' * genieVIAIter i s' ≤
          (∑ s' ∈ staySet, transitionProb s (uniformAction s p0) s') *
            ((k : ℝ) * Real.exp 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s' hs' ↦ ?_
        by_cases hprob0 : transitionProb s (uniformAction s p0) s' = 0
        · simp [hprob0]
        · have ⟨hle, _⟩ := transitionProb_ne_zero_activeTerminals hprob0
          have hcast : (s'.activeTerminals : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
          exact mul_le_mul_of_nonneg_left
            ((ih s').trans (mul_le_mul_of_nonneg_right hcast (Real.exp_nonneg 1)))
            (transitionProb_nonneg hp0_valid s')
      have hinv_e : 1 / (1 - 1 / (k : ℝ)) ^ (k - 1) ≤ Real.exp 1 :=
        inv_one_sub_inv_pow_le_exp hk_pos
      have hq_pos : 0 < (1 - 1 / (k : ℝ)) ^ (k - 1) := by
        rcases Nat.eq_or_lt_of_le hk_pos with h1 | hgt
        · dsimp only [k]
          rw [← h1]
          simp
        · have hk1 : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hgt
          have : 0 < 1 - 1 / (k : ℝ) := by
            rw [sub_pos, div_lt_one (by linarith)]
            exact hk1
          positivity
      have hqe_ge_one : 1 ≤ (1 - 1 / (k : ℝ)) ^ (k - 1) * Real.exp 1 := by
        rw [one_div] at hinv_e
        have hmul := mul_le_mul_of_nonneg_left hinv_e (le_of_lt hq_pos)
        rwa [mul_inv_cancel₀ (ne_of_gt hq_pos)] at hmul
      calc
        genieVIAIter (i + 1) s
          ≤ stateCost s + ∑ s' ∈ reachableStates s,
              transitionProb s (uniformAction s p0) s' * genieVIAIter i s' := hbell_le
        _ = 1 + ((∑ s' ∈ succSet, transitionProb s (uniformAction s p0) s' * genieVIAIter i s') +
              (∑ s' ∈ staySet, transitionProb s (uniformAction s p0) s' * genieVIAIter i s')) := by
            rw [stateCost_of_isNonTarget hnon, hsplit]
        _ ≤ 1 + ((∑ s' ∈ succSet, transitionProb s (uniformAction s p0) s') *
              (((k : ℝ) - 1) * Real.exp 1) +
            (∑ s' ∈ staySet, transitionProb s (uniformAction s p0) s') *
              ((k : ℝ) * Real.exp 1)) := by
            linarith [hsucc_bound, hstay_bound]
        _ = 1 + ((k : ℝ) * Real.exp 1 -
              (1 - 1 / (k : ℝ)) ^ (k - 1) * Real.exp 1) := by
            have hstay_eq : ∑ s' ∈ staySet, transitionProb s (uniformAction s p0) s' =
                1 - (1 - 1 / (k : ℝ)) ^ (k - 1) := by linarith [hq_eq, hsum_tot]
            rw [hq_eq, hstay_eq]
            ring
        _ ≤ (k : ℝ) * Real.exp 1 := by linarith [hqe_ge_one]

/-- Converged value function $V(s) = \lim_{i \to \infty} V_i(s) = \sup_{i \ge 0} V_i(s)$ of the
genie-aided Goal-MDP $\mathcal{M}$. -/
noncomputable def genieValueFunction (s : ClusterState) : ℝ :=
  ⨆ i : ℕ, genieVIAIter i s

theorem genieValueFunction_def (s : ClusterState) :
    genieValueFunction s = ⨆ i : ℕ, genieVIAIter i s := rfl

theorem genieVIAIter_bddAbove (s : ClusterState) :
    BddAbove (Set.range (fun i ↦ genieVIAIter i s)) :=
  ⟨(s.activeTerminals : ℝ) * Real.exp 1, by
    rintro _ ⟨i, rfl⟩
    exact genieVIAIter_le_mul_exp i s⟩

/-- Unconditional convergence of Value Iteration $\lim_{i \to \infty} V_i(s) = V(s)$ (Section
IV-A). -/
theorem tendsto_genieVIAIter (s : ClusterState) :
    Filter.Tendsto (fun i ↦ genieVIAIter i s) Filter.atTop (nhds (genieValueFunction s)) :=
  tendsto_atTop_ciSup (genieVIAIter_monotone s) (genieVIAIter_bddAbove s)

theorem genieValueFunction_nonneg (s : ClusterState) : 0 ≤ genieValueFunction s :=
  (genieVIAIter_nonneg 0 s).trans (le_ciSup (genieVIAIter_bddAbove s) 0)

theorem genieValueFunction_le_mul_exp (s : ClusterState) :
    genieValueFunction s ≤ (s.activeTerminals : ℝ) * Real.exp 1 :=
  ciSup_le fun i ↦ genieVIAIter_le_mul_exp i s

@[simp]
theorem genieValueFunction_of_isTarget {s : ClusterState} (hs : s.IsTarget) :
    genieValueFunction s = 0 := by
  simp [genieValueFunction, hs]

private theorem continuous_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_prod_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_sum_finset {ι : Type*}
    (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the single-step Bellman objective $\mathbf{p} \mapsto C(s) + \sum_{s'}
P(s' \mid s, \mathbf{p}) W(s')$ on the action space $\mathcal{A}^s = [0, 1]^{s_M}$. -/
theorem continuous_genieObjective (W : ClusterState → ℝ) (s : ClusterState) :
    Continuous (fun p : Fin s.numClusters → ℝ ↦
      stateCost s + ∑ s' ∈ reachableStates s, transitionProb s p s' * W s') := by
  refine continuous_const.add (continuous_sum_finset _ _ fun s' _ ↦ ?_)
  refine Continuous.mul ?_ continuous_const
  simp_rw [transitionProb_def]
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · simp only [h1, ↓reduceDIte]
    split_ifs
    · simp_rw [transitionProd_def]
      refine continuous_prod_finset _ _ fun i _ ↦ ?_
      have h1p : Continuous (fun p : Fin s.numClusters → ℝ ↦ 1 - p i) :=
        continuous_const.sub (continuous_apply i)
      exact (continuous_const.mul (h1p.pow _)).mul ((continuous_apply i).pow _)
    · exact continuous_const
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : s'.numClusters = s.numClusters
    · simp only [h2, ↓reduceDIte]
      split_ifs
      · simp_rw [transitionProd_def]
        refine continuous_prod_finset _ _ fun i _ ↦ ?_
        have h1p : Continuous (fun p : Fin s.numClusters → ℝ ↦ 1 - p i) :=
          continuous_const.sub (continuous_apply i)
        exact (continuous_const.mul (h1p.pow _)).mul ((continuous_apply i).pow _)
      · exact continuous_const
    · simp only [h2, ↓reduceDIte]
      exact continuous_const

/-- Compactness of the feasible action cube $\mathcal{A}^s = [0, 1]^{s_M}$. -/
theorem isCompact_validActionSet (s : ClusterState) :
    IsCompact {p : Fin s.numClusters → ℝ | IsValidAction s p} := by
  have heq : {p : Fin s.numClusters → ℝ | IsValidAction s p} =
      Set.pi Set.univ (fun _ : Fin s.numClusters ↦ Set.Icc (0 : ℝ) 1) := by
    ext p
    simp only [Set.mem_ofPred_eq, isValidAction_def, Set.mem_univ_pi, Set.mem_Icc, forall_and]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Attainment of the Bellman minimum at any state $s \in \mathcal{S}$ and non-negative
continuation value $W$: there exists $\mathbf{p}^* \in \mathcal{A}^s$ realizing
`genieBellmanOp W s`. -/
theorem exists_genieBellman_minimizer (W : ClusterState → ℝ) {s : ClusterState}
    (hs : s.IsNonTarget) :
    ∃ p : Fin s.numClusters → ℝ, IsValidAction s p ∧
      genieBellmanOp W s =
        stateCost s + ∑ s' ∈ reachableStates s, transitionProb s p s' * W s' := by
  have hne : {p : Fin s.numClusters → ℝ | IsValidAction s p}.Nonempty :=
    ⟨allTransmitAction s, isValidAction_allTransmit s⟩
  obtain ⟨p, hp, hp_min⟩ := (isCompact_validActionSet s).exists_isMinOn hne
    (continuous_genieObjective W s).continuousOn
  refine ⟨p, hp, ?_⟩
  rw [genieBellmanOp_of_isNonTarget W hs]
  apply le_antisymm
  · exact csInf_le ⟨stateCost s + ∑ s' ∈ reachableStates s, transitionProb s p s' * W s', by
      rintro val ⟨q, hq, rfl⟩
      exact hp_min hq⟩ ⟨p, hp, rfl⟩
  · exact le_csInf (genieBackupSet_nonempty W s) fun val ⟨q, hq, hval⟩ ↦ hval ▸ hp_min hq

/-- Bellman fixed-point equation for the converged value function $V(s)$ (Eq. 31) and
existence of an optimal policy $\pi^*(s) \in \mathcal{A}^s$ attaining the minimum (Eq. 33). -/
theorem genieValueFunction_bellman (s : ClusterState) :
    genieValueFunction s = genieBellmanOp genieValueFunction s := by
  by_cases hs : s.IsTarget
  · simp [hs]
  · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp hs
    apply le_antisymm
    · refine ciSup_le fun i ↦ ?_
      cases i with
      | zero =>
        rw [genieVIAIter_zero, genieBellmanOp_of_isNonTarget _ hnon]
        exact Real.sInf_nonneg fun val ⟨p, hp, hval⟩ ↦ by
          rw [hval]
          have h1 : 0 ≤ stateCost s := stateCost_nonneg s
          have h2 : 0 ≤ ∑ s' ∈ reachableStates s, transitionProb s p s' * genieValueFunction s' :=
            Finset.sum_nonneg fun s' _ ↦
              mul_nonneg (transitionProb_nonneg hp s') (genieValueFunction_nonneg s')
          linarith
      | succ i =>
        exact genieBellmanOp_mono (genieVIAIter_nonneg i)
          (fun s' ↦ le_ciSup (genieVIAIter_bddAbove s') i) s
    · have hex : ∀ i : ℕ, ∃ p : Fin s.numClusters → ℝ, IsValidAction s p ∧
          genieVIAIter (i + 1) s =
            stateCost s + ∑ s' ∈ reachableStates s, transitionProb s p s' * genieVIAIter i s' :=
        fun i ↦ exists_genieBellman_minimizer (genieVIAIter i) hnon
      let pSeq : ℕ → (Fin s.numClusters → ℝ) := fun i ↦ Classical.choose (hex i)
      have hpSeq_valid : ∀ i, IsValidAction s (pSeq i) :=
        fun i ↦ (Classical.choose_spec (hex i)).1
      have hpSeq_eq : ∀ i, genieVIAIter (i + 1) s =
          stateCost s +
            ∑ s' ∈ reachableStates s, transitionProb s (pSeq i) s' * genieVIAIter i s' :=
        fun i ↦ (Classical.choose_spec (hex i)).2
      obtain ⟨pStar, hpStar, φ, hφ_mono, hp_lim⟩ :=
        (isCompact_validActionSet s).isSeqCompact hpSeq_valid
      have hbound_N : ∀ N : ℕ,
          stateCost s + ∑ s' ∈ reachableStates s, transitionProb s pStar s' * genieVIAIter N s' ≤
            genieValueFunction s := by
        intro N
        have htend_lhs : Filter.Tendsto
            (fun k ↦ stateCost s +
              ∑ s' ∈ reachableStates s, transitionProb s (pSeq (φ k)) s' * genieVIAIter N s')
            Filter.atTop
            (nhds (stateCost s +
              ∑ s' ∈ reachableStates s, transitionProb s pStar s' * genieVIAIter N s')) :=
          (continuous_genieObjective (genieVIAIter N) s).continuousAt.tendsto.comp hp_lim
        have htend_rhs : Filter.Tendsto (fun k ↦ genieVIAIter (φ k + 1) s)
            Filter.atTop (nhds (genieValueFunction s)) :=
          (tendsto_genieVIAIter s).comp
            ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
        rw [Filter.EventuallyLE, Filter.eventually_atTop]
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [hpSeq_eq (φ k)]
        have hle_iter : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
        gcongr with s' _
        · exact transitionProb_nonneg (hpSeq_valid (φ k)) s'
        · exact genieVIAIter_monotone s' hle_iter
      have htend_N : Filter.Tendsto
          (fun N ↦ stateCost s +
            ∑ s' ∈ reachableStates s, transitionProb s pStar s' * genieVIAIter N s')
          Filter.atTop
          (nhds (stateCost s +
            ∑ s' ∈ reachableStates s, transitionProb s pStar s' * genieValueFunction s')) := by
        refine tendsto_const_nhds.add (tendsto_sum_finset _ _ _ fun s' _ ↦ ?_)
        exact tendsto_const_nhds.mul (tendsto_genieVIAIter s')
      have hlim_le : stateCost s +
          ∑ s' ∈ reachableStates s, transitionProb s pStar s' * genieValueFunction s' ≤
          genieValueFunction s :=
        le_of_tendsto htend_N (Filter.Eventually.of_forall hbound_N)
      rw [genieBellmanOp_of_isNonTarget _ hnon]
      exact (csInf_le (genieBackupSet_bddBelow genieValueFunction_nonneg s)
        ⟨pStar, hpStar, rfl⟩).trans hlim_le

/-- Existence of an optimal action $\pi^*(s) \in \mathcal{A}^s$ attaining the Bellman minimum for
$V(s)$ at every non-target state $s \in \mathcal{S}$ (Eq. 33). -/
theorem exists_genieOptimalAction {s : ClusterState} (hs : s.IsNonTarget) :
    ∃ p : Fin s.numClusters → ℝ, IsValidAction s p ∧
      genieValueFunction s =
        stateCost s + ∑ s' ∈ reachableStates s, transitionProb s p s' * genieValueFunction s' := by
  rw [genieValueFunction_bellman s]
  exact exists_genieBellman_minimizer genieValueFunction hs

/-! ### Truncated State Space Cardinality (Eq. 34) -/

private theorem count_sum_replicate {α : Type*} [DecidableEq α]
    (s : Finset α) (c : α → ℕ) (j : α) :
    Multiset.count j (∑ i ∈ s, Multiset.replicate (c i) i) = if j ∈ s then c j else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · have hne : a ≠ j := Ne.symm hja
      simp [hne, hja]

/-- Set of cluster states $G^N_m$ with $N$ active terminals distributed across $m$ clusters. -/
def stateSlice (N m : ℕ) (hm : 0 < m) : Finset ClusterState :=
  ((Fintype.piFinset (fun _ : Fin m ↦ Finset.range (N + 1))).filter
    (fun c ↦ ∑ i : Fin m, c i = N)).image (fun c ↦ ⟨m, hm, c⟩)

theorem stateSlice_def (N m : ℕ) (hm : 0 < m) :
    stateSlice N m hm =
      ((Fintype.piFinset (fun _ : Fin m ↦ Finset.range (N + 1))).filter
        (fun c ↦ ∑ i : Fin m, c i = N)).image (fun c ↦ ⟨m, hm, c⟩) := rfl

/-- Cardinality $|G^N_m| = \binom{N + m - 1}{m - 1}$ for $m \ge 1$ via stars-and-bars bijection
with `Sym (Fin m) N`. -/
theorem card_stateSlice (N m : ℕ) (hm : 0 < m) :
    (stateSlice N m hm).card = Nat.choose (N + m - 1) (m - 1) := by
  unfold stateSlice
  have hinj : Function.Injective (fun c : Fin m → ℕ ↦ (⟨m, hm, c⟩ : ClusterState)) :=
    fun _ _ h ↦ eq_of_heq (ClusterState.mk.inj h).2
  rw [Finset.card_image_of_injective _ hinj]
  let dom := (Fintype.piFinset (fun _ : Fin m ↦ Finset.range (N + 1))).filter
    (fun c ↦ ∑ i : Fin m, c i = N)
  let toMultiset (c : Fin m → ℕ) : Multiset (Fin m) :=
    ∑ i : Fin m, Multiset.replicate (c i) i
  have hcard_toMultiset : ∀ c ∈ dom, (toMultiset c).card = N := by
    intro c hc
    have hsum : ∑ i : Fin m, c i = N := (Finset.mem_filter.mp hc).2
    simp [toMultiset, Multiset.card_sum, hsum]
  have hbij : dom.card = (Finset.univ : Finset (Sym (Fin m) N)).card := by
    refine Finset.card_bij (fun c hc ↦ (⟨toMultiset c, hcard_toMultiset c hc⟩ : Sym (Fin m) N))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro c₁ _ c₂ _ h
      have hmult : toMultiset c₁ = toMultiset c₂ := Subtype.mk.inj h
      funext i
      have hcnt := congrArg (Multiset.count i) hmult
      simpa [toMultiset, count_sum_replicate] using hcnt
    · intro s_sym _
      rcases s_sym with ⟨m_sym, hm_card⟩
      refine ⟨fun i ↦ m_sym.count i, ?_, ?_⟩
      · simp only [dom, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        have hsum : ∑ i : Fin m, m_sym.count i = N := by
          have h1 : ∑ i ∈ Finset.univ, m_sym.count i = m_sym.card :=
            Multiset.sum_count_eq_card (fun x _ ↦ Finset.mem_univ x)
          omega
        refine ⟨fun i ↦ ?_, hsum⟩
        have hle : m_sym.count i ≤ N := by
          calc m_sym.count i ≤ ∑ j, m_sym.count j :=
            Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m_sym.count j)) (Finset.mem_univ i)
            _ = N := hsum
        omega
      · ext x
        simp [toMultiset, count_sum_replicate]
  rw [hbij, Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  have hsub : m + N - 1 = N + m - 1 := by omega
  have hsymm : Nat.choose (N + m - 1) N = Nat.choose (N + m - 1) (m - 1) := by
    have hle : N ≤ N + m - 1 := by omega
    rw [← Nat.choose_symm hle]
    congr 1
    omega
  rw [hsub, hsymm]

/-- Truncated non-target state space $\mathcal{S}_{\le N_{\max}, \le M_{\max}}$ with
$1 \le s_N \le N_{\max}$ and $1 \le s_M \le M_{\max}$ (Eq. 34). -/
def truncatedStateSpace (Nmax Mmax : ℕ) : Finset ClusterState :=
  (Finset.Icc 1 Nmax).biUnion fun N ↦
    (Finset.Icc 1 Mmax).attach.biUnion fun ⟨m, hm⟩ ↦
      stateSlice N m (Finset.mem_Icc.mp hm).1

/-- Cardinality of the truncated state space
$|\mathcal{S}_{\le N_{\max}, \le M_{\max}}| = \sum_{N=1}^{N_{\max}} \sum_{m=1}^{M_{\max}}
\binom{N + m - 1}{m - 1}$ (Eq. 34). -/
theorem card_truncatedStateSpace (Nmax Mmax : ℕ) :
    (truncatedStateSpace Nmax Mmax).card =
      ∑ N ∈ Finset.Icc 1 Nmax, ∑ m ∈ Finset.Icc 1 Mmax, Nat.choose (N + m - 1) (m - 1) := by
  unfold truncatedStateSpace
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.card_biUnion]
    · rw [← Finset.sum_attach (Finset.Icc 1 Mmax)]
      refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
      exact card_stateSlice N m (Finset.mem_Icc.mp hm).1
    · intro ⟨m₁, hm₁⟩ _ ⟨m₂, hm₂⟩ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro s hs₁ hs₂
      unfold stateSlice at hs₁ hs₂
      rcases Finset.mem_image.mp hs₁ with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨c₂, _, hc⟩
      have hm_eq : m₁ = m₂ := congrArg ClusterState.numClusters hc.symm
      exact hne (Subtype.ext hm_eq)
  · intro N₁ _ N₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_biUnion.mp hs₁ with ⟨⟨m₁, hm₁⟩, _, hs₁'⟩
    rcases Finset.mem_biUnion.mp hs₂ with ⟨⟨m₂, hm₂⟩, _, hs₂'⟩
    unfold stateSlice at hs₁' hs₂'
    rcases Finset.mem_image.mp hs₁' with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hs₂' with ⟨c₂, hc₂, hc⟩
    have hact1 : (⟨m₁, (Finset.mem_Icc.mp hm₁).1, c₁⟩ : ClusterState).activeTerminals = N₁ :=
      (Finset.mem_filter.mp hc₁).2
    have hact2 : (⟨m₂, (Finset.mem_Icc.mp hm₂).1, c₂⟩ : ClusterState).activeTerminals = N₂ :=
      (Finset.mem_filter.mp hc₂).2
    dsimp only at hc hact1 hact2
    rw [hc.symm] at hact1
    exact hne (hact1.symm.trans hact2)

end Papers.arxiv_2504_02376
