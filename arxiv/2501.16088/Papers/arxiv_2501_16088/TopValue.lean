module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16088.Walks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Limit-Average and Discounted Top Values, Periodicity, and Nonemptiness

This module completes the top-value theory of *Automating the Analysis of Quantitative Automata
with QuAK* (`arXiv:2501.16088`, `main.tex:249,385,548`):

* Cycle decomposition (`path_totalWeight_le_of_short_cycles`) and Karp's maximum-mean cycle
  characterization (`topVal_limitAvg_eq_maxMeanCycle`) for `valLimInfAvg` and `valLimSupAvg`,
  yielding rational top values and ultimately periodic witnesses.
* Bellman optimality (`exists_bellman_optimal_step`) and stationary-policy lasso witnesses for
  `valDSum lam` (`0 < lam < 1`), with rationality of `A.topVal (valDSum lam)`.
* Exact nonemptiness and universality characterizations `A.IsNonEmpty f v ↔ (v : ℝ) ≤ A.topVal f`
  and `A.IsUniversal f v ↔ (v : ℝ) ≤ A.botVal f` (`main.tex:385`) for all seven value functions.
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q : Type*}

/-! ### Cycle Decomposition and Karp's Maximum Mean Cycle Theorem (`LimInfAvg`, `LimSupAvg`) -/

section LimitAverageTopValue

/-- Bound a finite path's total weight by `p.length * μ + card Q * (maxWeight - minWeight)`
whenever every reachable cycle of length `1 ≤ L ≤ card Q` has mean weight `≤ μ`. -/
theorem path_totalWeight_le_of_short_cycles [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {μ : ℝ} (hμ_ge : (A.minWeight : ℝ) ≤ μ)
    (hcyc_bound : ∀ cyc : Path A,
      A.Reachable cyc.start → cyc.finish = cyc.start →
      0 < cyc.length → cyc.length ≤ Fintype.card Q →
      (cyc.totalWeight : ℝ) ≤ (cyc.length : ℝ) * μ) :
    ∀ p : Path A, A.Reachable p.start →
      (p.totalWeight : ℝ) ≤
        (p.length : ℝ) * μ + (Fintype.card Q : ℝ) * ((A.maxWeight : ℝ) - (A.minWeight : ℝ)) := by
  have hwt_le : ∀ p : Path A, (p.totalWeight : ℝ) ≤ (p.length : ℝ) * (A.maxWeight : ℝ) := by
    intro p
    have hsum : (p.totalWeight : ℝ) = ∑ i : Fin p.length,
        (p.weights[i.1]'(by rw [p.weights_length]; exact i.2) : ℝ) := by
      have hlist : ∀ l : List ℚ, (l.sum : ℝ) = ∑ j : Fin l.length, (l[j.1] : ℝ) := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.sum_cons, Rat.cast_add, Fin.sum_univ_succ, List.length_cons, ih]
          rfl
      rw [Path.totalWeight_eq_sum, hlist p.weights]
      exact Finset.sum_equiv (finCongr p.weights_length) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hsum]
    calc ∑ i : Fin p.length, (p.weights[i.1]'(by rw [p.weights_length]; exact i.2) : ℝ)
        ≤ ∑ _i : Fin p.length, (A.maxWeight : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hstep := p.step_at i.2
          have hmem := A.mem_weightSet_of_trans hstep
          exact_mod_cast A.le_maxWeight_of_mem hmem
      _ = (p.length : ℝ) * (A.maxWeight : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hspan : (0 : ℝ) ≤ (A.maxWeight : ℝ) - (A.minWeight : ℝ) := by
    have : (A.minWeight : ℝ) ≤ (A.maxWeight : ℝ) := by exact_mod_cast A.minWeight_le_maxWeight
    linarith
  intro p hp
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hle : n ≤ Fintype.card Q
    · have h1 := hwt_le p
      rw [hn] at h1
      have h2 : (n : ℝ) * (A.minWeight : ℝ) ≤ (n : ℝ) * μ :=
        mul_le_mul_of_nonneg_left hμ_ge (Nat.cast_nonneg n)
      have h3 : (n : ℝ) * ((A.maxWeight : ℝ) - (A.minWeight : ℝ)) ≤
          (Fintype.card Q : ℝ) * ((A.maxWeight : ℝ) - (A.minWeight : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hspan
      linarith
    · push Not at hle
      obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card Q + 1) ↦ p.stateAt k.1 (by omega)) (by simp)
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm hst.symm (by omega)
      have hi_le : i.1 ≤ p.length := by omega
      let p₁ := p.take i.1 hi_le
      let ptail := p.drop i.1 hi_le
      have hji_le : j.1 - i.1 ≤ ptail.length := by rw [p.drop_length]; omega
      let cyc := ptail.take (j.1 - i.1) hji_le
      let p₂ := ptail.drop (j.1 - i.1) hji_le
      have hcyc_closed : cyc.finish = cyc.start := by
        simp only [cyc, Path.take_finish, Path.take_start, ptail, Path.drop_start]
        rw [p.stateAt_drop i.1 hi_le (j.1 - i.1) hji_le]
        have heq : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le (le_of_lt hlt)
        have hst_eq : p.stateAt (i.1 + (j.1 - i.1)) (by omega) = p.stateAt j.1 (by omega) := by
          congr 1
        rw [hst_eq]
        exact hst.symm
      have hjoin12 : p₁.finish = p₂.start := by
        simp only [p₁, p₂, Path.take_finish, Path.drop_start]
        rw [p.stateAt_drop i.1 hi_le (j.1 - i.1) hji_le]
        have heq : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le (le_of_lt hlt)
        have hst_eq : p.stateAt (i.1 + (j.1 - i.1)) (by omega) = p.stateAt j.1 (by omega) := by
          congr 1
        rw [hst_eq]
        exact hst
      let p' : Path A := p₁.append p₂ hjoin12
      have hcyc_len : cyc.length = j.1 - i.1 := ptail.take_length (j.1 - i.1) hji_le
      have hp'_len : p'.length + cyc.length = p.length := by
        simp [p', p₁, p₂, ptail, cyc]; omega
      have hwt_split : p.totalWeight = p'.totalWeight + cyc.totalWeight := by
        have h1 : p.totalWeight = p₁.totalWeight + ptail.totalWeight := by
          have := p.take_append_drop i.1 hi_le
          conv_lhs => rw [← this]
          exact p₁.append_totalWeight ptail (by simp [p₁, ptail])
        have h2 : ptail.totalWeight = cyc.totalWeight + p₂.totalWeight := by
          have := ptail.take_append_drop (j.1 - i.1) hji_le
          conv_lhs => rw [← this]
          exact cyc.append_totalWeight p₂ (by simp [cyc, p₂])
        have h3 : p'.totalWeight = p₁.totalWeight + p₂.totalWeight :=
          p₁.append_totalWeight p₂ hjoin12
        linarith
      have hreach_cyc : A.Reachable cyc.start := by
        have h1 : cyc.start = p₁.finish := by simp [cyc, ptail, p₁]
        rw [h1]
        exact hp.append p₁ (by simp [p₁])
      have hcyc_bd := hcyc_bound cyc hreach_cyc hcyc_closed (by omega) (by omega)
      have hp'_bd := ih p'.length (by omega) p' (by simpa [p', p₁] using hp) rfl
      have hcast_wt : (p.totalWeight : ℝ) = (p'.totalWeight : ℝ) + (cyc.totalWeight : ℝ) := by
        exact_mod_cast hwt_split
      have hcast_len : (n : ℝ) = (p'.length : ℝ) + (cyc.length : ℝ) := by
        exact_mod_cast (hp'_len.trans hn).symm
      rw [hcast_wt, hcast_len]
      linarith

private noncomputable def weightSums [Fintype Sym] [Fintype Q]
    (A : QuantAutomaton Sym Q) : ℕ → Finset ℚ
  | 0 => {0}
  | n + 1 => by
    classical
    exact (weightSums A n).biUnion fun s ↦ A.weightSet.image (s + ·)

/-- Finite set of all rational cycle means achievable by reachable cycles of length
`1 ≤ L ≤ Fintype.card Q`. -/
noncomputable def QuantAutomaton.shortCycleMeans [Fintype Sym] [Fintype Q]
    (A : QuantAutomaton Sym Q) : Finset ℚ := by
  classical
  let allMeans : Finset ℚ :=
    (Finset.Icc 1 (Fintype.card Q)).biUnion fun L ↦ (weightSums A L).image fun s ↦ s / (L : ℚ)
  exact allMeans.filter fun μ ↦
    ∃ cyc : Path A,
      A.Reachable cyc.start ∧ cyc.finish = cyc.start ∧
      0 < cyc.length ∧ cyc.length ≤ Fintype.card Q ∧
      cyc.totalWeight / (cyc.length : ℚ) = μ

/-- Membership characterization of `A.shortCycleMeans`. -/
theorem mem_shortCycleMeans_iff [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q) (μ : ℚ) :
    μ ∈ A.shortCycleMeans ↔
      ∃ cyc : Path A,
        A.Reachable cyc.start ∧ cyc.finish = cyc.start ∧
        0 < cyc.length ∧ cyc.length ≤ Fintype.card Q ∧
        cyc.totalWeight / (cyc.length : ℚ) = μ := by
  classical
  unfold QuantAutomaton.shortCycleMeans
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨cyc, _, _, hpos, hle, rfl⟩
  rw [Finset.mem_biUnion]
  refine ⟨cyc.length, Finset.mem_Icc.2 ⟨hpos, hle⟩, Finset.mem_image.2 ⟨cyc.totalWeight, ?_, rfl⟩⟩
  have hlist_mem : ∀ l : List ℚ, (∀ x ∈ l, x ∈ A.weightSet) → l.sum ∈ weightSums A l.length := by
    intro l
    induction l with
    | nil => intro _; simp [weightSums]
    | cons x tl ih =>
      intro hmem
      simp only [List.length_cons, List.sum_cons, weightSums]
      rw [Finset.mem_biUnion]
      refine ⟨tl.sum, ih (fun y hy ↦ hmem y (List.mem_cons_of_mem x hy)),
        Finset.mem_image.2 ⟨x, hmem x List.mem_cons_self, add_comm _ _⟩⟩
  have hwt_mem : ∀ x ∈ cyc.weights, x ∈ A.weightSet := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < cyc.length := by rwa [cyc.weights_length] at hi
    exact A.mem_weightSet_of_trans (cyc.step_at hi')
  rw [Path.totalWeight_eq_sum]
  simpa [cyc.weights_length] using hlist_mem cyc.weights hwt_mem

/-- Every total finite-state automaton has at least one reachable short cycle. -/
theorem QuantAutomaton.shortCycleMeans_nonempty [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : A.shortCycleMeans.Nonempty := by
  obtain ⟨ρ⟩ := A.nonempty_run (ωSequence.const (Classical.arbitrary Sym))
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card Q + 1) ↦ ρ.states k.1) (by simp)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hst.symm (by omega)
  let cyc := ρ.toPath i.1 (j.1 - i.1)
  have hclosed : cyc.finish = cyc.start := by
    simp only [cyc, Run.toPath_finish, Run.toPath_start, Nat.add_sub_of_le (le_of_lt hlt)]
    exact hst.symm
  have hreach : A.Reachable cyc.start := by
    simpa [cyc] using ρ.reachable_state i.1
  refine ⟨cyc.totalWeight / (cyc.length : ℚ), (mem_shortCycleMeans_iff A _).2 ?_⟩
  exact ⟨cyc, hreach, hclosed, by simp [cyc]; omega, by simp [cyc]; omega, rfl⟩

/-- Maximum mean weight over all reachable short cycles of `A` (Karp's rational value). -/
noncomputable def QuantAutomaton.maxMeanCycle [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : ℚ :=
  A.shortCycleMeans.max' A.shortCycleMeans_nonempty

/-- `A.minWeight ≤ A.maxMeanCycle`. -/
theorem QuantAutomaton.minWeight_le_maxMeanCycle [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : A.minWeight ≤ A.maxMeanCycle := by
  have hmem := Finset.max'_mem A.shortCycleMeans A.shortCycleMeans_nonempty
  rcases (mem_shortCycleMeans_iff A _).1 hmem with ⟨cyc, _, _, hpos, _, heq⟩
  have hwt_ge : (cyc.length : ℚ) * A.minWeight ≤ cyc.totalWeight := by
    have hlist : ∀ l : List ℚ, (∀ x ∈ l, A.minWeight ≤ x) →
        (l.length : ℚ) * A.minWeight ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x tl ih =>
        intro hl
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        have hx := hl x List.mem_cons_self
        have htl := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
        linarith
    have hall : ∀ x ∈ cyc.weights, A.minWeight ≤ x := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hi' : i < cyc.length := by rwa [cyc.weights_length] at hi
      exact A.minWeight_le_of_mem (A.mem_weightSet_of_trans (cyc.step_at hi'))
    rw [Path.totalWeight_eq_sum]
    simpa [cyc.weights_length] using hlist cyc.weights hall
  have hLpos : (0 : ℚ) < (cyc.length : ℚ) := Nat.cast_pos.2 hpos
  have h1 : A.minWeight ≤ cyc.totalWeight / (cyc.length : ℚ) := by
    rw [le_div_iff₀ hLpos]
    linarith
  rwa [heq] at h1

/-- Karp's Maximum Mean Cycle Theorem: `A.topVal valLimInfAvg = A.topVal valLimSupAvg =
(A.maxMeanCycle : ℝ)`, attained on an explicit reachable short-cycle lasso (`main.tex:249,548`). -/
theorem topVal_limitAvg_eq_maxMeanCycle [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    A.topVal valLimInfAvg = (A.maxMeanCycle : ℝ) ∧
    A.topVal valLimSupAvg = (A.maxMeanCycle : ℝ) ∧
    ∃ (stem cyc : Path A) (_ : stem.start = A.init) (_ : stem.finish = cyc.start)
      (_ : cyc.finish = cyc.start) (_ : 0 < cyc.length),
      (cyc.totalWeight : ℝ) / (cyc.length : ℝ) = (A.maxMeanCycle : ℝ) := by
  have hmem := Finset.max'_mem A.shortCycleMeans A.shortCycleMeans_nonempty
  rcases (mem_shortCycleMeans_iff A _).1 hmem with ⟨cyc, hreach, hclosed, hpos, _, heq⟩
  rcases (A.reachable_iff _).1 hreach with ⟨stem, hinit, hjoin⟩
  have hcyc_mean : (cyc.totalWeight : ℝ) / (cyc.length : ℝ) = (A.maxMeanCycle : ℝ) := by
    have : ((cyc.totalWeight / (cyc.length : ℚ) : ℚ) : ℝ) = (A.maxMeanCycle : ℝ) := by
      exact_mod_cast heq
    simpa [Rat.cast_div] using this
  have hupper : ∀ (w : ωSequence Sym) (ρ : Run A w),
      valLimSupAvg ρ.weights ≤ (A.maxMeanCycle : ℝ) := by
    intro w ρ
    have hcyc_bd : ∀ c : Path A, A.Reachable c.start → c.finish = c.start →
        0 < c.length → c.length ≤ Fintype.card Q →
        (c.totalWeight : ℝ) ≤ (c.length : ℝ) * (A.maxMeanCycle : ℝ) := by
      intro c hr hcl hcp hcle
      have hcmem : c.totalWeight / (c.length : ℚ) ∈ A.shortCycleMeans :=
        (mem_shortCycleMeans_iff A _).2 ⟨c, hr, hcl, hcp, hcle, rfl⟩
      have hle : c.totalWeight / (c.length : ℚ) ≤ A.maxMeanCycle :=
        Finset.le_max' A.shortCycleMeans _ hcmem
      have hleR : (c.totalWeight : ℝ) / (c.length : ℝ) ≤ (A.maxMeanCycle : ℝ) := by
        have : ((c.totalWeight / (c.length : ℚ) : ℚ) : ℝ) ≤ (A.maxMeanCycle : ℝ) := by
          exact_mod_cast hle
        simpa [Rat.cast_div] using this
      have hmul := (div_le_iff₀ (Nat.cast_pos.2 hcp)).1 hleR
      linarith
    have hpath_bd := path_totalWeight_le_of_short_cycles A
      (by exact_mod_cast A.minWeight_le_maxMeanCycle) hcyc_bd
    let C : ℝ := (Fintype.card Q : ℝ) * ((A.maxWeight : ℝ) - (A.minWeight : ℝ))
    have havg_le : ∀ n ≥ 1, prefixAvg ρ.weights n ≤ (A.maxMeanCycle : ℝ) + C / (n : ℝ) := by
      intro n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      let hp0 := ρ.toPath 0 n
      have hr0 : A.Reachable hp0.start := by simpa [hp0] using ρ.reachable_state 0
      have hbd := hpath_bd hp0 hr0
      rw [Run.toPath_length, Run.toPath_totalWeight] at hbd
      have hsum_cast : (∑ i ∈ Finset.range n, (ρ.weights i : ℝ)) =
          ((∑ i ∈ Finset.range n, ρ.weights (0 + i) : ℚ) : ℝ) := by
        simp [Rat.cast_sum]
      rw [prefixAvg_eq, hsum_cast, div_le_iff₀ hn0]
      have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn0
      have hadd : ((A.maxMeanCycle : ℝ) + C / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) * (A.maxMeanCycle : ℝ) + C := by
        field_simp
      linarith
    have hb := isBoundedUnder_prefixAvg (fun i ↦ (ρ.weight_bounds i).1)
      (fun i ↦ (ρ.weight_bounds i).2)
    rw [valLimSupAvg_eq]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    let ε : ℝ := c - (A.maxMeanCycle : ℝ)
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
    refine Filter.limsup_le_of_le hb.2.isCoboundedUnder_le
      (eventually_atTop.2 ⟨max 1 (K + 1), fun n hn ↦ ?_⟩)
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hKn : (K : ℝ) < (n : ℝ) := by exact_mod_cast (show K < n by omega)
    have hC : C / (n : ℝ) ≤ ε := by
      have h1 : C / ε < (n : ℝ) := lt_trans hK hKn
      have h2 : C < (n : ℝ) * ε := (div_lt_iff₀ hε).1 h1
      exact le_of_lt ((div_lt_iff₀ (Nat.cast_pos.2 hn1)).2 (by linarith))
    linarith [havg_le n hn1]
  let ρL := lassoRun stem cyc hinit hjoin hclosed hpos
  have hLval := lassoRun_valLimAvg stem cyc hinit hjoin hclosed hpos
  have htopInf : A.topVal valLimInfAvg = (A.maxMeanCycle : ℝ) := by
    apply le_antisymm
    · rw [A.topVal_eq_sSup]
      refine csSup_le ⟨A.val valLimInfAvg (ωSequence.const (Classical.arbitrary Sym)), _, rfl⟩ ?_
      rintro y ⟨w, rfl⟩
      refine A.val_le_of_forall_run fun ρ ↦ ?_
      exact le_trans (valLimInfAvg_le_valLimSupAvg (fun i ↦ (ρ.weight_bounds i).1)
        (fun i ↦ (ρ.weight_bounds i).2)) (hupper w ρ)
    · rw [← hcyc_mean, ← hLval.1]
      exact le_trans (A.le_val_of_run (valBoundedOn_six A).2.2.2.2.1 ρL)
        (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.2.1 _).2
  have htopSup : A.topVal valLimSupAvg = (A.maxMeanCycle : ℝ) := by
    apply le_antisymm
    · rw [A.topVal_eq_sSup]
      refine csSup_le ⟨A.val valLimSupAvg (ωSequence.const (Classical.arbitrary Sym)), _, rfl⟩ ?_
      rintro y ⟨w, rfl⟩
      exact A.val_le_of_forall_run fun ρ ↦ hupper w ρ
    · rw [← hcyc_mean, ← hLval.2]
      exact le_trans (A.le_val_of_run (valBoundedOn_six A).2.2.2.2.2 ρL)
        (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.2.2 _).2
  exact ⟨htopInf, htopSup, stem, cyc, hinit, hjoin, hclosed, hpos, hcyc_mean⟩

/-- Ultimately periodic top-value witness for `valLimInfAvg` (`main.tex:249`). -/
theorem exists_ultimatelyPeriodic_topVal_valLimInfAvg [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧
      A.val valLimInfAvg w = A.topVal valLimInfAvg := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  obtain ⟨htopInf, _, stem, cyc, hinit, hjoin, hclosed, hpos, hmean⟩ :=
    topVal_limitAvg_eq_maxMeanCycle A
  let ρL := lassoRun stem cyc hinit hjoin hclosed hpos
  have hLval := lassoRun_valLimAvg stem cyc hinit hjoin hclosed hpos
  refine ⟨_, isUltimatelyPeriodic_lassoWord stem cyc hpos, le_antisymm ?_ ?_⟩
  · exact (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.2.1 _).2
  · rw [htopInf, ← hmean, ← hLval.1]
    exact A.le_val_of_run (valBoundedOn_six A).2.2.2.2.1 ρL

/-- Ultimately periodic top-value witness for `valLimSupAvg` (`main.tex:249`). -/
theorem exists_ultimatelyPeriodic_topVal_valLimSupAvg [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧
      A.val valLimSupAvg w = A.topVal valLimSupAvg := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  obtain ⟨_, htopSup, stem, cyc, hinit, hjoin, hclosed, hpos, hmean⟩ :=
    topVal_limitAvg_eq_maxMeanCycle A
  let ρL := lassoRun stem cyc hinit hjoin hclosed hpos
  have hLval := lassoRun_valLimAvg stem cyc hinit hjoin hclosed hpos
  refine ⟨_, isUltimatelyPeriodic_lassoWord stem cyc hpos, le_antisymm ?_ ?_⟩
  · exact (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.2.2 _).2
  · rw [htopSup, ← hmean, ← hLval.2]
    exact A.le_val_of_run (valBoundedOn_six A).2.2.2.2.2 ρL

/-- `A.topVal valLimInfAvg = A.topVal valLimSupAvg`. -/
theorem topVal_valLimInfAvg_eq_valLimSupAvg [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    A.topVal valLimInfAvg = A.topVal valLimSupAvg := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  obtain ⟨h1, h2, _⟩ := topVal_limitAvg_eq_maxMeanCycle A
  rw [h1, h2]

end LimitAverageTopValue

/-! ### Bellman Optimality and Ultimately Periodic Top Value for `DSum_λ` -/

section DiscountedTopValue

/-- One-step Bellman splitting of `valDSum lam`:
`valDSum lam x = x 0 + λ * valDSum lam x.tail`. -/
theorem valDSum_split {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1)
    {x : ωSequence ℚ} {m M : ℝ} (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valDSum lam x = (x 0 : ℝ) + (lam : ℝ) * valDSum lam x.tail := by
  have hs := summable_valDSum h0 h1 hm hM
  rw [valDSum_eq, valDSum_eq, ← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, pow_zero, one_mul]
  congr 1
  have hfun : (fun k : ℕ ↦ (lam : ℝ) ^ (k + 1) * (x (k + 1) : ℝ)) =
      fun k : ℕ ↦ (lam : ℝ) * ((lam : ℝ) ^ k * (x.tail k : ℝ)) := by
    ext k
    change (lam : ℝ) ^ (k + 1) * (x (k + 1) : ℝ) = (lam : ℝ) * ((lam : ℝ) ^ k * (x (k + 1) : ℝ))
    rw [pow_succ]
    ring
  rw [hfun, tsum_mul_left]

/-- Bellman optimality equation and stationary optimal transition at every state `q` for
`valDSum`. -/
theorem exists_bellman_optimal_step [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) (q : Q) :
    ∃ (a : Sym) (x : ℚ) (q' : Q), (x, q') ∈ A.trans q a ∧
      (A.withInit q).topVal (valDSum lam) =
        (x : ℝ) + (lam : ℝ) * (A.withInit q').topVal (valDSum lam) := by
  classical
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hr0 : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast h0
  let V : Q → ℝ := fun r ↦ (A.withInit r).topVal (valDSum lam)
  let stepSet : Finset (Sym × ℚ × Q) :=
    (Finset.univ (α := Sym)).biUnion fun a ↦ (A.trans q a).image fun p ↦ (a, p.1, p.2)
  have hne : stepSet.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty Sym›
    obtain ⟨⟨x, q'⟩, hx⟩ := A.total q a
    exact ⟨(a, x, q'), Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a,
      Finset.mem_image.2 ⟨(x, q'), hx, rfl⟩⟩⟩
  let score : Sym × ℚ × Q → ℝ := fun t ↦ (t.2.1 : ℝ) + (lam : ℝ) * V t.2.2
  obtain ⟨⟨aOpt, xOpt, qOpt⟩, hmemOpt, hmax⟩ := Finset.exists_max_image stepSet score hne
  rcases Finset.mem_biUnion.1 hmemOpt with ⟨a₀, _, himg⟩
  rcases Finset.mem_image.1 himg with ⟨⟨x₀, q₀⟩, htr₀, heq₀⟩
  cases heq₀
  refine ⟨aOpt, x₀, q₀, htr₀, le_antisymm ?_ ?_⟩
  · rw [QuantAutomaton.topVal_eq_sSup]
    refine csSup_le ⟨(A.withInit q).val (valDSum lam) (ωSequence.const aOpt), _, rfl⟩ ?_
    rintro y ⟨w, rfl⟩
    refine (A.withInit q).val_le_of_forall_run fun ρ ↦ ?_
    have htr0 : (ρ.weights 0, ρ.states 1) ∈ A.trans q (w 0) := by
      have h := ρ.step 0
      rw [A.withInit_trans, ρ.init_eq, A.withInit_init] at h
      exact h
    let ρtail : Run (A.withInit (ρ.states 1)) w.tail :=
      ⟨ρ.states.tail, ρ.weights.tail, (A.withInit_init _).symm, fun i ↦ by
        have h := ρ.step (i + 1)
        rw [A.withInit_trans] at h ⊢
        exact h⟩
    have hsplit := valDSum_split h0 h1
      (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2)
    have htail_le : valDSum lam ρ.weights.tail ≤ V (ρ.states 1) := by
      have hb' := valBoundedOn_dsum (A.withInit (ρ.states 1)) h0 h1
      exact le_trans ((A.withInit (ρ.states 1)).le_val_of_run hb' ρtail)
        ((A.withInit (ρ.states 1)).botVal_le_val_le_topVal hb' w.tail).2
    have hmem_step : (w 0, ρ.weights 0, ρ.states 1) ∈ stepSet :=
      Finset.mem_biUnion.2 ⟨w 0, Finset.mem_univ _, Finset.mem_image.2 ⟨_, htr0, rfl⟩⟩
    have hle_max := hmax _ hmem_step
    dsimp [score] at hle_max
    rw [hsplit]
    have hmul : (lam : ℝ) * valDSum lam ρ.weights.tail ≤ (lam : ℝ) * V (ρ.states 1) :=
      mul_le_mul_of_nonneg_left htail_le (le_of_lt hr0)
    linarith
  · have hb_q := valBoundedOn_dsum (A.withInit q) h0 h1
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    let c' : ℝ := (c - (x₀ : ℝ)) / (lam : ℝ)
    have hc' : c' < sSup (Set.range ((A.withInit q₀).val (valDSum lam))) := by
      rw [← QuantAutomaton.topVal_eq_sSup]
      dsimp [c']
      exact (div_lt_iff₀ hr0).2 (by linarith)
    have hne_q' : (Set.range ((A.withInit q₀).val (valDSum lam))).Nonempty :=
      ⟨_, ωSequence.const aOpt, rfl⟩
    obtain ⟨y, ⟨w', rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne_q' hc'
    rw [QuantAutomaton.val_eq_sSup] at hy
    obtain ⟨ρ₀⟩ := (A.withInit q₀).nonempty_run w'
    have hne_run :
        { z : ℝ | ∃ ρ : Run (A.withInit q₀) w', z = valDSum lam ρ.weights }.Nonempty :=
      ⟨valDSum lam ρ₀.weights, ρ₀, rfl⟩
    obtain ⟨z, ⟨ρ', rfl⟩, hz⟩ := exists_lt_of_lt_csSup hne_run hy
    let ρ : Run (A.withInit q) (aOpt ::ω w') :=
      ⟨q ::ω ρ'.states, x₀ ::ω ρ'.weights, (A.withInit_init _).symm, fun i ↦ by
        cases i with
        | zero =>
          have h0' : ρ'.states 0 = q₀ := by simpa using ρ'.init_eq
          change (x₀, ρ'.states 0) ∈ (A.withInit q).trans q aOpt
          rw [A.withInit_trans, h0']
          exact htr₀
        | succ k =>
          change (ρ'.weights k, ρ'.states (k + 1)) ∈ (A.withInit q).trans (ρ'.states k) (w' k)
          have h := ρ'.step k
          rw [A.withInit_trans] at h ⊢
          exact h⟩
    have hsplit := valDSum_split h0 h1
      (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2)
    have htail_eq : ρ.weights.tail = ρ'.weights := DFunLike.ext _ _ fun _ ↦ rfl
    have hρ_gt : c < valDSum lam ρ.weights := by
      rw [hsplit, htail_eq]
      change c < (x₀ : ℝ) + (lam : ℝ) * valDSum lam ρ'.weights
      have h1' : c - (x₀ : ℝ) < valDSum lam ρ'.weights * (lam : ℝ) :=
        (div_lt_iff₀ hr0).1 hz
      linarith
    exact le_trans (le_of_lt hρ_gt) (le_trans ((A.withInit q).le_val_of_run hb_q ρ)
      ((A.withInit q).botVal_le_val_le_topVal hb_q (aOpt ::ω w')).2)

/-- Ultimately periodic top-value witness and rationality for `valDSum lam` (`main.tex:249`). -/
theorem exists_ultimatelyPeriodic_topVal_valDSum [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧
      A.val (valDSum lam) w = A.topVal (valDSum lam) ∧
      ∃ r : ℚ, A.topVal (valDSum lam) = (r : ℝ) := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hr0 : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast le_of_lt h0
  have hr1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  let stepChoice := fun q : Q ↦ exists_bellman_optimal_step A h0 h1 q
  let act : Q → Sym := fun q ↦ (stepChoice q).choose
  let wt : Q → ℚ := fun q ↦ (stepChoice q).choose_spec.choose
  let nxt : Q → Q := fun q ↦ (stepChoice q).choose_spec.choose_spec.choose
  have htr : ∀ q, (wt q, nxt q) ∈ A.trans q (act q) :=
    fun q ↦ (stepChoice q).choose_spec.choose_spec.choose_spec.1
  have hbell : ∀ q, (A.withInit q).topVal (valDSum lam) =
      (wt q : ℝ) + (lam : ℝ) * (A.withInit (nxt q)).topVal (valDSum lam) :=
    fun q ↦ (stepChoice q).choose_spec.choose_spec.choose_spec.2
  let qseq : ℕ → Q := fun n ↦ nxt^[n] A.init
  let w : ωSequence Sym := ⟨fun n ↦ act (qseq n)⟩
  let ρ : Run A w :=
    ⟨⟨qseq⟩, ⟨fun n ↦ wt (qseq n)⟩, rfl, fun i ↦ by
      change (wt (qseq i), qseq (i + 1)) ∈ A.trans (qseq i) (act (qseq i))
      have hsucc : qseq (i + 1) = nxt (qseq i) := Function.iterate_succ_apply' nxt i A.init
      rw [hsucc]
      exact htr (qseq i)⟩
  have hteles : ∀ n : ℕ, A.topVal (valDSum lam) =
      (∑ i ∈ Finset.range n, (lam : ℝ) ^ i * (ρ.weights i : ℝ)) +
        (lam : ℝ) ^ n * (A.withInit (qseq n)).topVal (valDSum lam) := by
    intro n
    induction n with
    | zero =>
      simp [qseq]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsucc : qseq (k + 1) = nxt (qseq k) := Function.iterate_succ_apply' nxt k A.init
      rw [hsucc, hbell (qseq k), pow_succ]
      change _ = _ + (lam : ℝ) ^ k * (wt (qseq k) : ℝ) + _
      ring
  have hsum := summable_valDSum h0 h1
    (fun i ↦ (ρ.weight_bounds i).1) (fun i ↦ (ρ.weight_bounds i).2)
  have hrem_zero : Tendsto
      (fun n : ℕ ↦ (lam : ℝ) ^ n * (A.withInit (qseq n)).topVal (valDSum lam))
      atTop (nhds 0) := by
    let M : ℝ :=
      max |(A.minWeight : ℝ) / (1 - (lam : ℝ))| |(A.maxWeight : ℝ) / (1 - (lam : ℝ))|
    have hVbd : ∀ n, |(A.withInit (qseq n)).topVal (valDSum lam)| ≤ M := fun n ↦ by
      have hb' := valBoundedOn_dsum (A.withInit (qseq n)) h0 h1
      have hlow : (A.minWeight : ℝ) / (1 - (lam : ℝ)) ≤
          (A.withInit (qseq n)).topVal (valDSum lam) := by
        have h1' := ((A.withInit (qseq n)).val_mem_Icc hb' w).1
        have h2' := ((A.withInit (qseq n)).botVal_le_val_le_topVal hb' w).2
        rw [A.minWeight_withInit] at h1'; linarith
      have hhigh : (A.withInit (qseq n)).topVal (valDSum lam) ≤
          (A.maxWeight : ℝ) / (1 - (lam : ℝ)) := by
        rw [QuantAutomaton.topVal_eq_sSup]
        refine csSup_le ⟨_, w, rfl⟩ ?_
        rintro _ ⟨w', rfl⟩
        have h1' := ((A.withInit (qseq n)).val_mem_Icc hb' w').2
        rwa [A.maxWeight_withInit] at h1'
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlow),
        le_trans hhigh (le_trans (le_abs_self _) (le_max_right _ _))⟩
    have hzero : Tendsto (fun n : ℕ ↦ (lam : ℝ) ^ n * M) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero ?_ ?_
    · exact Eventually.of_forall fun n ↦ by
        have h1' := (abs_le.1 (hVbd n)).1
        have hp : 0 ≤ (lam : ℝ) ^ n := pow_nonneg hr0 n
        nlinarith
    · exact Eventually.of_forall fun n ↦ by
        have h1' := (abs_le.1 (hVbd n)).2
        have hp : 0 ≤ (lam : ℝ) ^ n := pow_nonneg hr0 n
        nlinarith
  have hval_eq : valDSum lam ρ.weights = A.topVal (valDSum lam) := by
    have hpart : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (lam : ℝ) ^ i * (ρ.weights i : ℝ))
        atTop (nhds (valDSum lam ρ.weights)) := by
      rw [valDSum_eq]
      exact hsum.hasSum.tendsto_sum_nat
    have hconst : Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, (lam : ℝ) ^ i * (ρ.weights i : ℝ)) +
          (lam : ℝ) ^ n * (A.withInit (qseq n)).topVal (valDSum lam))
        atTop (nhds (A.topVal (valDSum lam))) := by
      simp_rw [← hteles]
      exact tendsto_const_nhds
    have hadd := hpart.add hrem_zero
    rw [add_zero] at hadd
    exact tendsto_nhds_unique hadd hconst
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card Q + 1) ↦ qseq k.1) (by simp)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hst.symm (by omega)
  set P : ℕ := j.1 - i.1
  have hP : 0 < P := by omega
  have hper_q : ∀ k : ℕ, qseq (i.1 + k) = qseq (i.1 + k % P) := by
    have hshift : ∀ m : ℕ, qseq (i.1 + (m + P)) = qseq (i.1 + m) := by
      intro m
      induction m with
      | zero =>
        exact (congrArg qseq (by omega : i.1 + (0 + P) = j.1)).trans
          (hst.symm.trans (congrArg qseq (by omega : i.1 = i.1 + 0)))
      | succ t ih =>
        have h1 : i.1 + (t + 1 + P) = (i.1 + (t + P)) + 1 := by omega
        have h2 : i.1 + (t + 1) = (i.1 + t) + 1 := by omega
        rw [h1, h2]
        change nxt^[i.1 + (t + P) + 1] A.init = nxt^[i.1 + t + 1] A.init
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg nxt ih
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < P
      · rw [Nat.mod_eq_of_lt hk]
      · push Not at hk
        have hsub : k = (k - P) + P := (Nat.sub_add_cancel hk).symm
        conv_lhs => rw [hsub, hshift (k - P)]
        rw [ih (k - P) (by omega)]
        congr 2
        exact (Nat.mod_eq_sub_mod hk).symm
  let u : List Sym := List.ofFn fun t : Fin i.1 ↦ w t.1
  let v : List Sym := List.ofFn fun t : Fin P ↦ w (i.1 + t.1)
  have hv_ne : v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [v] at this; omega
  have hw_up : IsUltimatelyPeriodic w := by
    rw [isUltimatelyPeriodic_iff]
    refine ⟨u, v, hv_ne, DFunLike.ext _ _ fun k ↦ ?_⟩
    by_cases hk : k < i.1
    · have hlen : k < u.length := by simpa [u] using hk
      rw [appendωSequence_get_lt u _ hlen]
      simp [u]
    · push Not at hk
      have hlen : u.length ≤ k := by simpa [u] using hk
      rw [appendωSequence_get_ge u _ hlen, periodicWord_apply]
      have hulen : u.length = i.1 := by simp [u]
      have hvlen : v.length = P := by simp [v]
      simp only [hulen, hvlen, v, List.getElem_ofFn]
      have hk_eq : k = i.1 + (k - i.1) := (Nat.add_sub_of_le hk).symm
      conv_lhs => rw [hk_eq]
      change act (qseq (i.1 + (k - i.1))) = act (qseq (i.1 + (k - i.1) % P))
      rw [hper_q (k - i.1)]
  have hVi_eq : (A.withInit (qseq i.1)).topVal (valDSum lam) =
      ((∑ r ∈ Finset.range P, lam ^ r * wt (qseq (i.1 + r))) / (1 - lam ^ P) : ℚ) := by
    have hstep_n : ∀ m : ℕ, (A.withInit (qseq i.1)).topVal (valDSum lam) =
        (∑ r ∈ Finset.range m, (lam : ℝ) ^ r * (wt (qseq (i.1 + r)) : ℝ)) +
          (lam : ℝ) ^ m * (A.withInit (qseq (i.1 + m))).topVal (valDSum lam) := by
      intro m
      induction m with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : qseq (i.1 + (t + 1)) = nxt (qseq (i.1 + t)) := by
          have : i.1 + (t + 1) = (i.1 + t) + 1 := by omega
          rw [this]
          exact Function.iterate_succ_apply' nxt (i.1 + t) A.init
        rw [h1, hbell (qseq (i.1 + t)), pow_succ]
        ring
    have hP_eq := hstep_n P
    have hqi : qseq (i.1 + P) = qseq i.1 := by
      have : i.1 + P = j.1 := by omega
      rw [this]; exact hst.symm
    rw [hqi] at hP_eq
    have h1mP : (1 : ℝ) - (lam : ℝ) ^ P ≠ 0 := by
      have hlt1 : (lam : ℝ) ^ P < 1 := pow_lt_one₀ hr0 hr1 (ne_of_gt hP)
      linarith
    have hrat_cast :
        (((∑ r ∈ Finset.range P, lam ^ r * wt (qseq (i.1 + r))) / (1 - lam ^ P) : ℚ) : ℝ) =
        (∑ r ∈ Finset.range P, (lam : ℝ) ^ r * (wt (qseq (i.1 + r)) : ℝ)) /
          (1 - (lam : ℝ) ^ P) := by
      push_cast
      rfl
    rw [hrat_cast, eq_div_iff h1mP]
    linarith
  let r_top : ℚ := (∑ t ∈ Finset.range i.1, lam ^ t * wt (qseq t)) +
    lam ^ i.1 * ((∑ r ∈ Finset.range P, lam ^ r * wt (qseq (i.1 + r))) / (1 - lam ^ P))
  have htop_rat : A.topVal (valDSum lam) = (r_top : ℝ) := by
    rw [hteles i.1, hVi_eq]
    dsimp [r_top]
    push_cast
    rfl
  refine ⟨w, hw_up, le_antisymm ?_ ?_, r_top, htop_rat⟩
  · exact (A.botVal_le_val_le_topVal (valBoundedOn_dsum A h0 h1) w).2
  · rw [← hval_eq]
    exact A.le_val_of_run (valBoundedOn_dsum A h0 h1) ρ

end DiscountedTopValue

/-! ### Nonemptiness and Universality Characterizations (`main.tex:385`) -/

section NonemptinessUniversality

/-- Universality with respect to `v` is equivalent to `v ≤ A.botVal f` for any bounded value
function (`main.tex:385`). -/
theorem isUniversal_iff_le_botVal [Nonempty Sym] (A : QuantAutomaton Sym Q)
    {f : ωSequence ℚ → ℝ} {L U : ℝ} (hb : ValBoundedOn A f L U) (v : ℚ) :
    A.IsUniversal f v ↔ (v : ℝ) ≤ A.botVal f := by
  rw [A.isUniversal_iff]
  have hne : (Set.range (A.val f)).Nonempty :=
    ⟨A.val f (ωSequence.const (Classical.arbitrary Sym)), _, rfl⟩
  constructor
  · intro huniv
    rw [A.botVal_eq_sInf]
    exact le_csInf hne (by rintro _ ⟨w, rfl⟩; exact huniv w)
  · intro hle w
    exact le_trans hle (A.botVal_le_val_le_topVal hb w).1

/-- Nonemptiness with respect to `v` is equivalent to `v ≤ A.topVal f` whenever `A.topVal f`
is attained (`main.tex:385`). -/
theorem isNonEmpty_iff_le_topVal_of_attained (A : QuantAutomaton Sym Q)
    {f : ωSequence ℚ → ℝ} {L U : ℝ} (hb : ValBoundedOn A f L U)
    (hatt : ∃ w : ωSequence Sym, A.val f w = A.topVal f) (v : ℚ) :
    A.IsNonEmpty f v ↔ (v : ℝ) ≤ A.topVal f := by
  rw [A.isNonEmpty_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact le_trans hw (A.botVal_le_val_le_topVal hb w).2
  · intro hle
    rcases hatt with ⟨w, hw⟩
    exact ⟨w, hw.symm ▸ hle⟩

/-- Nonemptiness characterization `A.IsNonEmpty f v ↔ v ≤ A.topVal f` for all six non-discounted
value functions (`main.tex:385`). -/
theorem isNonEmpty_iff_le_topVal_six [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (v : ℚ) :
    (A.IsNonEmpty valInf v ↔ (v : ℝ) ≤ A.topVal valInf) ∧
    (A.IsNonEmpty valSup v ↔ (v : ℝ) ≤ A.topVal valSup) ∧
    (A.IsNonEmpty valLimInf v ↔ (v : ℝ) ≤ A.topVal valLimInf) ∧
    (A.IsNonEmpty valLimSup v ↔ (v : ℝ) ≤ A.topVal valLimSup) ∧
    (A.IsNonEmpty valLimInfAvg v ↔ (v : ℝ) ≤ A.topVal valLimInfAvg) ∧
    (A.IsNonEmpty valLimSupAvg v ↔ (v : ℝ) ≤ A.topVal valLimSupAvg) := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  have hb := valBoundedOn_six A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, _, hw⟩ := exists_ultimatelyPeriodic_topVal_valInf A
    exact isNonEmpty_iff_le_topVal_of_attained A hb.1 ⟨w, hw⟩ v
  · obtain ⟨w, _, hw⟩ := exists_ultimatelyPeriodic_topVal_valSup A
    exact isNonEmpty_iff_le_topVal_of_attained A hb.2.1 ⟨w, hw⟩ v
  · obtain ⟨w, _, hw⟩ := exists_ultimatelyPeriodic_topVal_valLimInf A
    exact isNonEmpty_iff_le_topVal_of_attained A hb.2.2.1 ⟨w, hw⟩ v
  · obtain ⟨w, _, hw⟩ := exists_ultimatelyPeriodic_topVal_valLimSup A
    exact isNonEmpty_iff_le_topVal_of_attained A hb.2.2.2.1 ⟨w, hw⟩ v
  · obtain ⟨w, _, hw⟩ := exists_ultimatelyPeriodic_topVal_valLimInfAvg A
    exact isNonEmpty_iff_le_topVal_of_attained A hb.2.2.2.2.1 ⟨w, hw⟩ v
  · obtain ⟨w, _, hw⟩ := exists_ultimatelyPeriodic_topVal_valLimSupAvg A
    exact isNonEmpty_iff_le_topVal_of_attained A hb.2.2.2.2.2 ⟨w, hw⟩ v

/-- Nonemptiness characterization `A.IsNonEmpty (valDSum lam) v ↔ v ≤ A.topVal (valDSum lam)`
(`main.tex:385`). -/
theorem isNonEmpty_iff_le_topVal_dsum [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) (v : ℚ) :
    A.IsNonEmpty (valDSum lam) v ↔ (v : ℝ) ≤ A.topVal (valDSum lam) := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  obtain ⟨w, _, hw, _⟩ := exists_ultimatelyPeriodic_topVal_valDSum A h0 h1
  exact isNonEmpty_iff_le_topVal_of_attained A (valBoundedOn_dsum A h0 h1) ⟨w, hw⟩ v

/-- Rationality of `A.topVal` for all six non-discounted value functions. -/
theorem exists_rat_topVal_six [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    (∃ r : ℚ, A.topVal valInf = (r : ℝ)) ∧
    (∃ r : ℚ, A.topVal valSup = (r : ℝ)) ∧
    (∃ r : ℚ, A.topVal valLimInf = (r : ℝ)) ∧
    (∃ r : ℚ, A.topVal valLimSup = (r : ℝ)) ∧
    (∃ r : ℚ, A.topVal valLimInfAvg = (r : ℝ)) ∧
    (∃ r : ℚ, A.topVal valLimSupAvg = (r : ℝ)) := by
  let _ := Fintype.ofFinite Sym
  let _ := Fintype.ofFinite Q
  obtain ⟨⟨rInf, _, hInf, _⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A (f := valInf)
    (fun _ ρ ↦ valInf_mem_finset (fun i ↦ ρ.weight_mem_weightSet i))
  obtain ⟨⟨rSup, _, hSup, _⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A (f := valSup)
    (fun _ ρ ↦ valSup_mem_finset (fun i ↦ ρ.weight_mem_weightSet i))
  obtain ⟨⟨rLI, _, hLI, _⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A (f := valLimInf)
    (fun _ ρ ↦ by
      obtain ⟨r, hr, heq, _, _⟩ := valLimInf_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
      exact ⟨r, hr, heq⟩)
  obtain ⟨⟨rLS, _, hLS, _⟩, _⟩ := exists_topVal_botVal_of_mem_weightSet A (f := valLimSup)
    (fun _ ρ ↦ by
      obtain ⟨r, hr, heq, _, _⟩ := valLimSup_mem_finset (fun i ↦ ρ.weight_mem_weightSet i)
      exact ⟨r, hr, heq⟩)
  obtain ⟨hLA1, hLA2, _⟩ := topVal_limitAvg_eq_maxMeanCycle A
  exact ⟨⟨rInf, hInf⟩, ⟨rSup, hSup⟩, ⟨rLI, hLI⟩, ⟨rLS, hLS⟩,
    ⟨A.maxMeanCycle, hLA1⟩, ⟨A.maxMeanCycle, hLA2⟩⟩

end NonemptinessUniversality

end Papers.arxiv_2501_16088
