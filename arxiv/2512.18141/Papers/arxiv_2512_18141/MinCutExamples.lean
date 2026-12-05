module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Streit, Vijay K. Garg, "Constrained
   Cuts, Flows, and Lattice-Linearity", arXiv:2512.18141, https://arxiv.org/abs/2512.18141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18141.MinCutLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Counterexamples, Sharpness Witnesses, and Network Constructions

Provides compiling standard-Lean-axiom counterexamples for the compiled statement discrepancies
recorded in `Papers/arxiv_2512_18141/README.md` (`## Formalization Notes`), together with the
combinatorial constructions from Figures 1 and 3 and Section 4.2 of Robert Streit and
Vijay K. Garg, *"Constrained Cuts, Flows, and Lattice-Linearity"* (`arXiv:2512.18141`).

## Main results

* `Papers.arxiv_2512_18141.ex_udc_literal_formula_false`: witnesses the `S`/`T` transposition in
  Example `ex:udc` (`main.tex:723`).
* `Papers.arxiv_2512_18141.udc_theta_n_transitions`: proves the `n - 1` transition lower bound
  for uniformly directed cuts on the `n`-vertex path (`main.tex:1064-1076`).
* `Papers.arxiv_2512_18141.alg1Forbidden_not_strong_advancement`: proves Algorithm 1
  (`alg:forbidden`, `main.tex:784-810`) misses forbidden vertices and fails strong advancement on
  the 4-vertex terminal path `s -(2)-> a -(2)-> b -(1)-> t`.
* `Papers.arxiv_2512_18141.alg1RawForbidden_outputs_sink_counterexample`: proves raw Algorithm 1
  outputs the sink `t` on `s -(1)-> a -(2)-> t` at cut `{s, a}`.
* `Papers.arxiv_2512_18141.alg2_with_alg1_takes_n_rounds`: proves Algorithm 2 paired with 1-hop
  Algorithm 1 takes `n` rounds on an `(n + 2)`-vertex terminal path even for the `0`-transition
  predicate `B ≡ True` (refuting an `O(k)` round bound without strong advancement of `B_MC`),
  while `llpConstrainedMinCutStrong` takes `≤ 1` round.
* `Papers.arxiv_2512_18141.alg2_literal_exit_check_bug`: witnesses the line 956 exit-condition
  discrepancy in Algorithm 2 when the top cut is the unique min-cut.
* `Papers.arxiv_2512_18141.fig3_card_minCuts_eq_two_pow` and
  `fig3_unique_maxFlow`: Figure 3 (`main.tex:178-181, 876-908`) has `2^n` min-cuts and a unique
  max-flow.
* `Papers.arxiv_2512_18141.fig1_unique_minCut` and `fig1_at_least_two_pow_maxFlows`:
  Figure 1 (`main.tex:121-174`) has a unique min-cut and at least `2^n` integral max-flows.
-/

public section

namespace Papers.arxiv_2512_18141

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Path Flow Network Family `s -(2)-> 1 -(2)-> ... -(2)-> n -(1)-> t` -/

/-- Terminal directed path network on `Fin (n + 2)` with `s = 0`, `t = Fin.last (n + 1)`,
capacities `2` on `(i, i + 1)` for `i < n`, and capacity `1` on `(n, n + 1)`. -/
@[expose] def bottleneckPathNet (n : ℕ) : Network (Fin (n + 2)) where
  cap u v :=
    if u.val + 1 = v.val then
      if v.val = n + 1 then 1 else 2
    else 0
  s := 0
  t := Fin.last (n + 1)

theorem bottleneckPathNet_s_ne_t (n : ℕ) :
    (bottleneckPathNet n).s ≠ (bottleneckPathNet n).t := by
  intro h
  have := congrArg Fin.val h
  simp [bottleneckPathNet] at this

theorem bottleneckPathNet_terminal (n : ℕ) : IsTerminalNetwork (bottleneckPathNet n) := by
  constructor
  · intro u
    simp [bottleneckPathNet]
  · intro v
    simp only [bottleneckPathNet, Fin.val_last]
    have hv : v.val < n + 2 := v.isLt
    split_ifs <;> omega

/-- Unit flow sending `1` along every edge `(i, i + 1)` of `bottleneckPathNet n`. -/
@[expose] def bottleneckPathFlow (n : ℕ) : (bottleneckPathNet n).Flow where
  toFun u v := if u.val + 1 = v.val then 1 else 0
  le_cap u v := by
    simp only [bottleneckPathNet]
    split_ifs <;> omega
  conserve v hvs hvt := by
    have hvpos : 0 < v.val := by
      by_contra h0
      apply hvs
      apply Fin.ext
      simp only [bottleneckPathNet, Fin.val_zero]
      omega
    have hvlt : v.val < n + 1 := by
      have := v.isLt
      by_contra hge
      apply hvt
      apply Fin.ext
      simp only [bottleneckPathNet, Fin.val_last]
      omega
    let prev : Fin (n + 2) := ⟨v.val - 1, by omega⟩
    let next : Fin (n + 2) := ⟨v.val + 1, by omega⟩
    have hin : (∑ u : Fin (n + 2), if u.val + 1 = v.val then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single prev]
      · simp [prev]; omega
      · intro u _ hne
        split_ifs with h
        · exfalso; apply hne; apply Fin.ext; simp [prev]; omega
        · rfl
      · intro h; exact absurd (Finset.mem_univ prev) h
    have hout : (∑ w : Fin (n + 2), if v.val + 1 = w.val then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single next]
      · simp [next]
      · intro w _ hne
        split_ifs with h
        · exfalso; apply hne; apply Fin.ext; simp [next]; omega
        · rfl
      · intro h; exact absurd (Finset.mem_univ next) h
    rw [hin, hout]

theorem bottleneckPathFlow_value (n : ℕ) : (bottleneckPathFlow n).value = 1 := by
  have h1 : (∑ w : Fin (n + 2), ((bottleneckPathFlow n 0 w : ℕ) : ℤ)) = 1 := by
    let one : Fin (n + 2) := ⟨1, by omega⟩
    rw [Finset.sum_eq_single one]
    · simp [bottleneckPathFlow, one]
    · intro w _ hne
      simp only [bottleneckPathFlow, Fin.val_zero, zero_add]
      split_ifs with h
      · exfalso; apply hne; apply Fin.ext; simp [one, h]
      · rfl
    · intro h; exact absurd (Finset.mem_univ one) h
  have h2 : (∑ u : Fin (n + 2), ((bottleneckPathFlow n u 0 : ℕ) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [bottleneckPathFlow]
  change (∑ w : Fin (n + 2), ((bottleneckPathFlow n 0 w : ℕ) : ℤ)) -
      (∑ u : Fin (n + 2), ((bottleneckPathFlow n u 0 : ℕ) : ℤ)) = 1
  rw [h1, h2, sub_zero]

theorem bottleneckPathNet_topCut_cap (n : ℕ) :
    (bottleneckPathNet n).cutCapacity (Finset.univ.erase (Fin.last (n + 1))) = 1 := by
  unfold Network.cutCapacity
  have hsdiff : Finset.univ \ (Finset.univ.erase (Fin.last (n + 1))) = {Fin.last (n + 1)} := by
    ext v
    simp
  rw [hsdiff]
  simp only [Finset.sum_singleton]
  let lastPred : Fin (n + 2) := ⟨n, by omega⟩
  have hmem : lastPred ∈ Finset.univ.erase (Fin.last (n + 1)) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_last,
      lastPred]
    omega
  rw [Finset.sum_eq_single lastPred]
  · simp [bottleneckPathNet, lastPred]
  · intro u _ hne
    simp only [bottleneckPathNet, Fin.val_last]
    split_ifs with h
    · exfalso; apply hne; apply Fin.ext; simp [lastPred]; omega
    · rfl
  · intro h; exact absurd hmem h

theorem bottleneckPathFlow_isMaxFlow (n : ℕ) : (bottleneckPathFlow n).IsMaxFlow := by
  rw [(bottleneckPathFlow n).isMaxFlow_iff_exists_cut_value_eq (bottleneckPathNet_s_ne_t n)]
  refine ⟨Finset.univ.erase (Fin.last (n + 1)), ?_, ?_⟩
  · refine ⟨?_, by simp [bottleneckPathNet]⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, bottleneckPathNet]
    exact bottleneckPathNet_s_ne_t n
  · rw [bottleneckPathFlow_value, bottleneckPathNet_topCut_cap]
    rfl

/-- The unique min-cut of `bottleneckPathNet n` is the top cut `Finset.univ` (all non-terminals
on the `s`-side). -/
theorem bottleneckPathNet_isMinCut_iff (n : ℕ) (X : Finset (NonTerm (bottleneckPathNet n))) :
    cutPred (bottleneckPathNet n) (bottleneckPathNet n).IsMinCut X ↔ X = Finset.univ := by
  constructor
  · intro hmc
    ext w
    simp only [Finset.mem_univ, iff_true]
    have hreach : ∀ k : ℕ, (hk : k ≤ n) →
        (bottleneckPathFlow n).ResReachable 0 ⟨k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).tail ?_
        unfold Network.Flow.resCap
        have hcap : (bottleneckPathNet n).cap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = 2 := by
          simp only [bottleneckPathNet]
          split_ifs <;> omega
        have hf : bottleneckPathFlow n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = 1 := by
          simp [bottleneckPathFlow]
        omega
    have hwle : w.val.val ≤ n := by
      have hlt := w.val.isLt
      have hne : w.val ≠ Fin.last (n + 1) := w.2.2
      have hvalne : w.val.val ≠ n + 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hsub := residualClosure_subset_minCut (bottleneckPathNet_s_ne_t n)
      (bottleneckPathFlow_isMaxFlow n)
      (Finset.singleton_subset_iff.mpr (source_mem_cutOfNonTerm _ X)) hmc
    have hwIn : w.val ∈ cutOfNonTerm (bottleneckPathNet n) X :=
      hsub ((mem_residualClosure_iff _ _ _).mpr
        ⟨0, Finset.mem_singleton_self 0, by simpa using hreach w.val.val hwle⟩)
    exact (mem_cutOfNonTerm_nonTerm _ X w).mp hwIn
  · rintro rfl
    rw [cutPred_iff, cutOfNonTerm_univ _ (bottleneckPathNet_s_ne_t n)]
    refine (bottleneckPathFlow n).isMinCut_of_value_eq_cutCapacity ?_ ?_
    · refine ⟨?_, by simp [bottleneckPathNet]⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, bottleneckPathNet]
      exact bottleneckPathNet_s_ne_t n
    · rw [bottleneckPathFlow_value]
      change (1 : ℤ) = ((bottleneckPathNet n).cutCapacity (Finset.univ.erase (Fin.last (n + 1))) :
        ℤ)
      rw [bottleneckPathNet_topCut_cap]
      rfl

/-! ### Counterexamples for Algorithm 1, Theorem `thm:min-cuts-ll`, and Theorem `thm:k-trans` -/

/-- **Counterexample to strong advancement of Algorithm 1** (`main.tex:784-836`):
on the 4-vertex terminal flow network `s -(2)-> 1 -(2)-> 2 -(1)-> t` (`bottleneckPathNet 2`) with
max-flow `bottleneckPathFlow 2`, starting from `X = ∅` (cut `{s}`):
1. Both `1` and `2` are forbidden for `B_MC` in `∅`,
2. `alg1Forbidden` returns only `{1}` (missing `2`),
3. Advancing `∅` by `alg1Forbidden` yields `{1}`, which is *not* a min-cut, and
4. `¬ IsStrongAdv (cutPred N N.IsMinCut) (alg1Forbidden N f)`. -/
theorem alg1Forbidden_not_strong_advancement :
    let N := bottleneckPathNet 2
    let f := bottleneckPathFlow 2
    IsTerminalNetwork N ∧ N.s ≠ N.t ∧ f.IsMaxFlow ∧
      (∃ u v : NonTerm N, u ≠ v ∧
        IsForbiddenFinset (cutPred N N.IsMinCut) ∅ u ∧
        IsForbiddenFinset (cutPred N N.IsMinCut) ∅ v ∧
        u ∈ alg1Forbidden N f ∅ ∧ v ∉ alg1Forbidden N f ∅) ∧
      ¬ cutPred N N.IsMinCut (∅ ∪ alg1Forbidden N f ∅) ∧
      ¬ IsStrongAdv (cutPred N N.IsMinCut) (alg1Forbidden N f) := by
  let N := bottleneckPathNet 2
  let f := bottleneckPathFlow 2
  have hst : N.s ≠ N.t := bottleneckPathNet_s_ne_t 2
  have hmax : f.IsMaxFlow := bottleneckPathFlow_isMaxFlow 2
  let u : NonTerm N := ⟨1, by decide, by decide⟩
  let v : NonTerm N := ⟨2, by decide, by decide⟩
  have huv : u ≠ v := by decide
  have hforb_all : ∀ w : NonTerm N, IsForbiddenFinset (cutPred N N.IsMinCut) ∅ w := by
    intro w Y _ hiff hYmc
    have hYuniv : Y = Finset.univ := (bottleneckPathNet_isMinCut_iff 2 Y).mp hYmc
    have hwY : w ∈ Y := hYuniv ▸ Finset.mem_univ w
    exact Finset.notMem_empty w (hiff.mpr hwY)
  have hu_mem : u ∈ alg1Forbidden N f ∅ := by
    rw [mem_alg1Forbidden_iff]
    exact ⟨Finset.notMem_empty u, 0, source_mem_cutOfNonTerm N ∅, by decide⟩
  have hv_not : v ∉ alg1Forbidden N f ∅ := by
    rw [mem_alg1Forbidden_iff]
    simp only [Finset.notMem_empty, not_exists, not_and, cutOfNonTerm_empty, Finset.mem_singleton]
    intro _ x hx
    subst hx
    decide
  have hnot_mc : ¬ cutPred N N.IsMinCut (∅ ∪ alg1Forbidden N f ∅) := by
    intro hmc
    have huniv : ∅ ∪ alg1Forbidden N f ∅ = Finset.univ :=
      (bottleneckPathNet_isMinCut_iff 2 _).mp hmc
    have hv_in : v ∈ ∅ ∪ alg1Forbidden N f ∅ := huniv ▸ Finset.mem_univ v
    simp only [Finset.empty_union] at hv_in
    exact hv_not hv_in
  have hnot_strong : ¬ IsStrongAdv (cutPred N N.IsMinCut) (alg1Forbidden N f) := by
    intro hstrong
    have hex : ∃ Y, ∅ ⊆ Y ∧ cutPred N N.IsMinCut Y :=
      ⟨Finset.univ, Finset.empty_subset _, (bottleneckPathNet_isMinCut_iff 2 _).mpr rfl⟩
    exact hnot_mc (hstrong.sat_of_exists ∅ hex)
  exact ⟨bottleneckPathNet_terminal 2, hst, hmax, ⟨u, v, huv, hforb_all u, hforb_all v, hu_mem,
    hv_not⟩, hnot_mc, hnot_strong⟩

/-- **Counterexample to raw Algorithm 1 returning only non-terminal vertices** (`main.tex:784-829`):
on the 3-vertex terminal network `s -(1)-> 1 -(2)-> t` with max-flow `1`, at cut `S = {s, 1}` raw
Algorithm 1 outputs the sink `t`, certifying that no min-cut refines `{s, 1}`. -/
theorem alg1RawForbidden_outputs_sink_counterexample :
    ∃ (N : Network (Fin 3)) (f : N.Flow),
      IsTerminalNetwork N ∧ N.s ≠ N.t ∧ f.IsMaxFlow ∧
      let S : Finset (Fin 3) := {0, 1}
      N.IsCut S ∧ N.t ∈ alg1RawForbidden N f S ∧ ¬ ∃ T, S ⊆ T ∧ N.IsMinCut T := by
  let N : Network (Fin 3) :=
    { cap := fun u v ↦ if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 2 then 2 else 0
      s := 0
      t := 2 }
  let f : N.Flow :=
    { toFun := fun u v ↦ if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 2 then 1 else 0
      le_cap := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      conserve := fun v hvs hvt ↦ by fin_cases v <;> simp_all [N] }
  have hst : N.s ≠ N.t := by decide
  have hmax : f.IsMaxFlow := by
    rw [f.isMaxFlow_iff_exists_cut_value_eq hst]
    refine ⟨{0}, by decide, by decide⟩
  have hterm : IsTerminalNetwork N := ⟨fun u ↦ by fin_cases u <;> decide,
    fun v ↦ by fin_cases v <;> decide⟩
  have ht_mem : N.t ∈ alg1RawForbidden N f {0, 1} := by decide
  exact ⟨N, f, hterm, hst, hmax, by decide, ht_mem,
    not_exists_minCut_of_sink_mem_alg1Raw hst hmax ht_mem⟩

/-- **Counterexample to the $O(k)$ round bound for Algorithm 2 when paired with 1-hop Algorithm 1**
(`main.tex:1010-1044`): on the `(n + 2)`-vertex terminal path `bottleneckPathNet n` with the
$0$-transition predicate `B ≡ True` (and trivial strong advancement `advB := fun _ ↦ ∅`),
`llpConstrainedMinCut` (using 1-hop `alg1Forbidden`) takes **exactly `n` rounds**, whereas
`llpConstrainedMinCutStrong` (using residual-reachability `strongMinCutAdv`) takes at most `1`
round (`≤ 0 + 1`). -/
theorem alg2_with_alg1_takes_n_rounds (n : ℕ) :
    let N := bottleneckPathNet n
    let f := bottleneckPathFlow n
    let B : Finset (NonTerm N) → Prop := fun _ ↦ True
    let advB : Finset (NonTerm N) → Finset (NonTerm N) := fun _ ↦ ∅
    IsTerminalNetwork N ∧ N.s ≠ N.t ∧ f.IsMaxFlow ∧ IsKTransition B 0 ∧ IsStrongAdv B advB ∧
      (llpConstrainedMinCut N f B advB).2 = n ∧
      (llpConstrainedMinCutStrong N f B advB).2 ≤ 1 := by
  let N := bottleneckPathNet n
  let f := bottleneckPathFlow n
  let B : Finset (NonTerm N) → Prop := fun _ ↦ True
  let advB : Finset (NonTerm N) → Finset (NonTerm N) := fun _ ↦ ∅
  have hst : N.s ≠ N.t := bottleneckPathNet_s_ne_t n
  have hmax : f.IsMaxFlow := bottleneckPathFlow_isMaxFlow n
  have hB0 : IsKTransition B 0 := isKTransition_const True
  have hadvB : IsStrongAdv B advB :=
    { sound := fun _ _ h ↦ absurd h (Finset.notMem_empty _)
      progress := fun _ h _ ↦ absurd trivial h
      empty_of_sat := fun _ _ ↦ rfl
      sat_of_exists := fun _ _ ↦ trivial
      univ_of_infeasible := fun S h ↦ absurd ⟨S, Finset.Subset.rfl, trivial⟩ h }
  let pref : ℕ → Finset (NonTerm N) := fun k ↦
    Finset.univ.filter fun w : NonTerm N ↦ w.val.val ≤ k
  have hpref_zero : pref 0 = ∅ := by
    ext w
    simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have hne : w.val ≠ 0 := w.2.1
    intro hle
    exact hne (Fin.ext (Nat.le_zero.mp hle))
  have hpref_n : pref n = Finset.univ := by
    ext w
    simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt := w.val.isLt
    have hne : w.val ≠ Fin.last (n + 1) := w.2.2
    have hvalne : w.val.val ≠ n + 1 := fun h ↦ hne (Fin.ext h)
    omega
  have hpref_step : ∀ k < n, pref k ∪ alg1Forbidden N f (pref k) = pref (k + 1) := by
    intro k hk
    ext w
    simp only [Finset.mem_union, pref, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_alg1Forbidden_iff]
    constructor
    · rintro (hle | ⟨_, u, huS, hres⟩)
      · omega
      · have hule : u.val ≤ k := by
          rcases (mem_cutOfNonTerm_iff N (pref k) u).mp huS with rfl | ⟨_, hmem⟩
          · simp [N, bottleneckPathNet]
          · exact (Finset.mem_filter.mp hmem).2
        unfold Network.Flow.resCap at hres
        have hstep : u.val + 1 = w.val.val ∨ w.val.val + 1 = u.val := by
          by_contra hneither
          push Not at hneither
          have hcap0 : N.cap u w.val = 0 := by
            simp only [N, bottleneckPathNet, hneither.1, ↓reduceIte]
          have hfb0 : f w.val u = 0 := by
            simp only [f, bottleneckPathFlow, hneither.2, ↓reduceIte]
          omega
        omega
    · intro hle
      by_cases hlek : w.val.val ≤ k
      · exact Or.inl hlek
      · right
        have hweq : w.val.val = k + 1 := by omega
        refine ⟨hlek, ⟨k, by omega⟩, ?_, ?_⟩
        · by_cases hk0 : k = 0
          · subst hk0; exact source_mem_cutOfNonTerm N _
          · have hkn : (⟨k, by omega⟩ : Fin (n + 2)) ≠ N.s ∧
                (⟨k, by omega⟩ : Fin (n + 2)) ≠ N.t := by
              constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
                simp [N, bottleneckPathNet] at hv <;> omega
            exact (mem_cutOfNonTerm_iff N _ _).mpr
              (Or.inr ⟨hkn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
        · unfold Network.Flow.resCap
          have hcap : N.cap ⟨k, by omega⟩ w.val = 2 := by
            simp only [N, bottleneckPathNet]
            have h1 : k + 1 = w.val.val := hweq.symm
            have h2 : w.val.val ≠ n + 1 := by omega
            simp [h1, h2]
          have hf : f ⟨k, by omega⟩ w.val = 1 := by
            simp only [f, bottleneckPathFlow]
            have h1 : k + 1 = w.val.val := hweq.symm
            simp [h1]
          omega
  have hloop : ∀ (d k : ℕ), k + d = n → ∀ fuel, d ≤ fuel →
      (llpLoop (cutPred N N.IsMinCut) B (alg1Forbidden N f) advB fuel (pref k)).2 = d := by
    intro d
    induction d with
    | zero =>
      intro k hk fuel _
      have hkn : k = n := by omega
      rw [hkn]
      have hmc : cutPred N N.IsMinCut (pref n) :=
        (bottleneckPathNet_isMinCut_iff n _).mpr hpref_n
      rw [llpLoop_of_sat ⟨hmc, trivial⟩]
    | succ d ih =>
      intro k hk fuel hfuel
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hklt : k < n := by omega
        let wnext : NonTerm N := ⟨⟨k + 1, by omega⟩,
          by intro h; have hv := congrArg Fin.val h; simp [N, bottleneckPathNet] at hv,
          by intro h; have hv := congrArg Fin.val h; simp [N, bottleneckPathNet] at hv; omega⟩
        have hnotmc : ¬ cutPred N N.IsMinCut (pref k) := by
          intro hmc
          have heq := (bottleneckPathNet_isMinCut_iff n _).mp hmc
          have hwIn : wnext ∈ pref k := heq ▸ Finset.mem_univ wnext
          have hle := (Finset.mem_filter.mp hwIn).2
          simp [wnext] at hle
        have hne : pref k ∪ alg1Forbidden N f (pref k) ∪ advB (pref k) ≠ pref k := by
          rw [Finset.union_empty, hpref_step k hklt]
          intro heq
          have hwIn : wnext ∈ pref (k + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [wnext]⟩
          rw [heq] at hwIn
          have hle := (Finset.mem_filter.mp hwIn).2
          simp [wnext] at hle
        have hnotB : ¬ (cutPred N N.IsMinCut (pref k) ∧ B (pref k)) := fun h ↦ hnotmc h.1
        rw [llpLoop_succ_step hnotB hne]
        dsimp only
        have hstep_eq : pref k ∪ alg1Forbidden N f (pref k) ∪ advB (pref k) = pref (k + 1) := by
          simp only [advB, Finset.union_empty]
          exact hpref_step k hklt
        rw [hstep_eq]
        have hrec := ih (k + 1) (by omega) fuel (by omega)
        omega
  have hcard_nt : Fintype.card (NonTerm N) = n := by
    have heq : Fintype.card (Fin (n + 2)) = Fintype.card (NonTerm N) + 2 := by
      have hsub : (Finset.univ.filter fun v : Fin (n + 2) ↦ v ≠ N.s ∧ v ≠ N.t).card +
          ({N.s, N.t} : Finset (Fin (n + 2))).card = Fintype.card (Fin (n + 2)) := by
        rw [← Finset.card_union_of_disjoint]
        · convert Finset.card_univ
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, iff_true]
          tauto
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hv1).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          tauto
      have hpair : ({N.s, N.t} : Finset (Fin (n + 2))).card = 2 := Finset.card_pair hst
      have hnt : Fintype.card (NonTerm N) =
          (Finset.univ.filter fun v : Fin (n + 2) ↦ v ≠ N.s ∧ v ≠ N.t).card :=
        Fintype.card_subtype _
      omega
    simp only [Fintype.card_fin] at heq
    omega
  have hrounds : (llpConstrainedMinCut N f B advB).2 = n := by
    rw [llpConstrainedMinCut_eq, llpSolve_eq_llpLoop]
    rw [Finset.sdiff_empty, Finset.card_univ, hcard_nt, ← hpref_zero]
    exact hloop n 0 (by omega) n le_rfl
  exact ⟨bottleneckPathNet_terminal n, hst, hmax, hB0, hadvB, hrounds,
    thm_k_trans_strong_advancement hst hmax hadvB hB0⟩

/-- **Witness for the literal exit-condition bug in Algorithm 2 (`main.tex:956`)**:
on the 3-vertex terminal network `s -(2)-> 1 -(1)-> t` (`bottleneckPathNet 1`), the top cut
`Finset.univ` (`{s, 1}`) is the unique min-cut. One advancement round from `∅` produces nonempty
`F_MC = {1}` and updates `X` to `Finset.univ`, so testing `F_MC ≠ ∅` after exiting the loop at
the top cut erroneously rejects the unique min-cut. -/
theorem alg2_literal_exit_check_bug :
    let N := bottleneckPathNet 1
    let f := bottleneckPathFlow 1
    IsTerminalNetwork N ∧ N.s ≠ N.t ∧ f.IsMaxFlow ∧
      (alg1Forbidden N f ∅).Nonempty ∧
      ∅ ∪ alg1Forbidden N f ∅ = Finset.univ ∧
      cutPred N N.IsMinCut (∅ ∪ alg1Forbidden N f ∅) := by
  let N := bottleneckPathNet 1
  let f := bottleneckPathFlow 1
  let u : NonTerm N := ⟨1, by decide, by decide⟩
  have hu_mem : u ∈ alg1Forbidden N f ∅ := by
    rw [mem_alg1Forbidden_iff]
    exact ⟨Finset.notMem_empty u, 0, source_mem_cutOfNonTerm N ∅, by decide⟩
  have huniv : ∅ ∪ alg1Forbidden N f ∅ = Finset.univ := by
    ext w
    simp only [Finset.empty_union, Finset.mem_univ, iff_true]
    have hweq : w = u := by
      rcases w with ⟨val, h1, h2⟩
      apply Subtype.ext
      fin_cases val
      · exact absurd rfl h1
      · rfl
      · exact absurd rfl h2
    exact hweq ▸ hu_mem
  exact ⟨bottleneckPathNet_terminal 1, bottleneckPathNet_s_ne_t 1, bottleneckPathFlow_isMaxFlow 1,
    ⟨u, hu_mem⟩, huniv, (bottleneckPathNet_isMinCut_iff 1 _).mpr huniv⟩

/-! ### Counterexample and Transition Lower Bound for Uniformly Directed Cuts -/

/-- **Counterexample to the literal formula in Example `ex:udc`** (`main.tex:723`):
on the 4-vertex terminal directed path `0 -> 1 -> 2 -> 3`, the cut `S = {0, 1}` is uniformly
directed (no edge from `T = {2, 3}` to `S = {0, 1}`), yet falsifies the literal line 723 formula
`∀ u v, cap u v > 0 → ¬ (u ∈ S ∧ v ∉ S)` (which in fact holds for *no* `(s, t)`-cut at all). -/
theorem ex_udc_literal_formula_false :
    ∃ (N : Network (Fin 4)),
      IsTerminalNetwork N ∧ N.s ≠ N.t ∧
      (∃ S : Finset (Fin 4), N.IsCut S ∧ IsUniformlyDirectedCut N S) ∧
      (∀ S : Finset (Fin 4), N.IsCut S →
        ¬ ∀ u v : Fin 4, 0 < N.cap u v → ¬ (u ∈ S ∧ v ∉ S)) := by
  let N : Network (Fin 4) := bottleneckPathNet 2
  refine ⟨N, bottleneckPathNet_terminal 2, bottleneckPathNet_s_ne_t 2, ?_, ?_⟩
  · refine ⟨{0, 1}, by decide, ?_⟩
    intro u v hcap huS hvS
    fin_cases u <;> fin_cases v <;> simp_all [N, bottleneckPathNet]
  · intro S hS hlit
    have h0 : (0 : Fin 4) ∈ S := hS.1
    have h1 : (1 : Fin 4) ∈ S := by
      by_contra h1; exact hlit 0 1 (by decide) ⟨h0, h1⟩
    have h2 : (2 : Fin 4) ∈ S := by
      by_contra h2; exact hlit 1 2 (by decide) ⟨h1, h2⟩
    have h3 : (3 : Fin 4) ∈ S := by
      by_contra h3; exact hlit 2 3 (by decide) ⟨h2, h3⟩
    exact hS.2 h3

/-- **Transition lower bound for uniformly directed cuts** (`main.tex:1064-1076`):
on the `(n + 2)`-vertex terminal directed path `0 → 1 → … → n → n + 1` with `n ≥ 2`, there is a
monotone chain of `(s, t)`-cuts along which `IsUniformlyDirectedCut` transitions at least `n - 1`
times (proving the `Θ(n)` transition complexity of uniformly directed cuts). -/
theorem udc_theta_n_transitions (n : ℕ) (hn : 2 ≤ n) :
    let N := bottleneckPathNet n
    IsTerminalNetwork N ∧ N.s ≠ N.t ∧
      ∃ (m : ℕ) (x : Fin (m + 1) → Finset (NonTerm N)),
        Monotone x ∧ n - 1 ≤ chainTransitions (cutPred N (IsUniformlyDirectedCut N)) x := by
  let N := bottleneckPathNet n
  let m := 2 * (n / 2)
  have hm_ge : n - 1 ≤ m := by omega
  have hm_le : m ≤ n := by omega
  let x : Fin (m + 1) → Finset (NonTerm N) := fun j ↦
    if j.val % 2 = 0 then
      Finset.univ.filter fun w : NonTerm N ↦ w.val.val ≤ j.val
    else
      Finset.univ.filter fun w : NonTerm N ↦ w.val.val ≤ j.val - 1 ∨ w.val.val = j.val + 1
  have hx_mono : Monotone x := by
    refine Fin.monotone_iff_le_succ.mpr fun j ↦ ?_
    intro w hw
    dsimp only [x] at hw ⊢
    by_cases heven : j.val % 2 = 0
    · have hodd : (j.val + 1) % 2 = 1 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, heven, hodd, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      left
      omega
    · have hodd : j.val % 2 = 1 := by omega
      have heven' : (j.val + 1) % 2 = 0 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, heven, heven', ↓reduceIte,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega
  have hx_udc_even : ∀ j : Fin (m + 1), j.val % 2 = 0 →
      cutPred N (IsUniformlyDirectedCut N) (x j) := by
    intro j heven u v hcap huS hvS
    have hstep : u.val + 1 = v.val := by
      simp only [N, bottleneckPathNet] at hcap
      split_ifs at hcap with h
      · exact h
      · exact h
      · omega
    have hvle : v.val ≤ j.val := by
      rcases (mem_cutOfNonTerm_iff N (x j) v).mp hvS with rfl | ⟨_, hmem⟩
      · simp [N, bottleneckPathNet]
      · simp only [x, heven, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
    have hule : u.val ≤ j.val := by omega
    by_cases hu0 : u = N.s
    · exact huS (hu0 ▸ source_mem_cutOfNonTerm N (x j))
    · have hut : u ≠ N.t := by
        intro h
        have hval := congrArg Fin.val h
        simp [N, bottleneckPathNet] at hval
        omega
      have huin : (⟨u, hu0, hut⟩ : NonTerm N) ∈ x j := by
        simp [x, heven, hule]
      exact huS ((mem_cutOfNonTerm_nonTerm N (x j) ⟨u, hu0, hut⟩).mpr huin)
  have hx_not_udc_odd : ∀ j : Fin (m + 1), j.val % 2 = 1 →
      ¬ cutPred N (IsUniformlyDirectedCut N) (x j) := by
    intro j hodd hudc
    have hjlt : j.val < m := by
      have h1 := j.isLt
      have hm_even : m % 2 = 0 := by omega
      omega
    let u : Fin (n + 2) := ⟨j.val, by omega⟩
    let v : Fin (n + 2) := ⟨j.val + 1, by omega⟩
    have hcap : 0 < N.cap u v := by
      simp only [N, bottleneckPathNet, u, v]
      split_ifs <;> omega
    have huS : u ∉ cutOfNonTerm N (x j) := by
      rw [mem_cutOfNonTerm_iff]
      rintro (hu0 | ⟨_, hmem⟩)
      · have hval := congrArg Fin.val hu0
        simp only [N, bottleneckPathNet, Fin.val_zero, u] at hval
        omega
      · simp only [x, hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, u] at hmem
        omega
    have hvS : v ∈ cutOfNonTerm N (x j) := by
      have hvs : v ≠ N.s := by
        intro h; have hv := congrArg Fin.val h; simp [N, bottleneckPathNet, v] at hv
      have hvt : v ≠ N.t := by
        intro h; have hv := congrArg Fin.val h; simp [N, bottleneckPathNet, v] at hv; omega
      exact (mem_cutOfNonTerm_iff N (x j) v).mpr
        (Or.inr ⟨⟨hvs, hvt⟩, by
          simp only [x, hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and, v]
          exact Or.inr trivial⟩)
    exact hudc u v hcap huS hvS
  refine ⟨bottleneckPathNet_terminal n, bottleneckPathNet_s_ne_t n, m, x, hx_mono, ?_⟩
  classical
  rw [chainTransitions_eq_card_filter]
  have hall : (Finset.univ.filter fun i : Fin m ↦
      (cutPred N (IsUniformlyDirectedCut N) (x i.castSucc) ↔
        ¬ cutPred N (IsUniformlyDirectedCut N) (x i.succ))) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases heven : i.val % 2 = 0
    · have hodd : (i.val + 1) % 2 = 1 := by omega
      exact iff_of_true (hx_udc_even i.castSucc heven) (hx_not_udc_odd i.succ hodd)
    · have hodd : i.val % 2 = 1 := by omega
      have heven' : (i.val + 1) % 2 = 0 := by omega
      exact iff_of_false (hx_not_udc_odd i.castSucc hodd)
        (not_not.mpr (hx_udc_even i.succ heven'))
  rw [hall, Finset.card_univ, Fintype.card_fin]
  exact hm_ge

/-! ### Extremal Networks from Figures 1 and 3 (`main.tex:121-183, 876-908`) -/

/-- The Figure 3 (`fig:hardness`) network of width `n`: `s = 0`, `t = n + 1`, non-terminals
`1, …, n`, with unit-capacity edges `(s, u)` and `(u, t)` for each non-terminal `u`. -/
@[expose] def parallelPathsNet (n : ℕ) : Network (Fin (n + 2)) where
  cap u v :=
    if (u = 0 ∧ 0 < v.val ∧ v.val < n + 1) ∨ (0 < u.val ∧ u.val < n + 1 ∧ v = Fin.last (n + 1))
    then 1 else 0
  s := 0
  t := Fin.last (n + 1)

theorem parallelPathsNet_s_ne_t (n : ℕ) :
    (parallelPathsNet n).s ≠ (parallelPathsNet n).t := by
  intro h
  have := congrArg Fin.val h
  simp [parallelPathsNet] at this

private theorem card_nonTerm_parallelPathsNet (n : ℕ) :
    Fintype.card (NonTerm (parallelPathsNet n)) = n := by
  have hst := parallelPathsNet_s_ne_t n
  have hsub : (Finset.univ.filter fun v : Fin (n + 2) ↦
      v ≠ (parallelPathsNet n).s ∧ v ≠ (parallelPathsNet n).t).card +
      ({(parallelPathsNet n).s, (parallelPathsNet n).t} : Finset (Fin (n + 2))).card =
      Fintype.card (Fin (n + 2)) := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext v; simp; tauto
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hv1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      tauto
  have hpair : ({(parallelPathsNet n).s, (parallelPathsNet n).t} : Finset (Fin (n + 2))).card =
      2 := Finset.card_pair hst
  have hnt : Fintype.card (NonTerm (parallelPathsNet n)) =
      (Finset.univ.filter fun v : Fin (n + 2) ↦
        v ≠ (parallelPathsNet n).s ∧ v ≠ (parallelPathsNet n).t).card :=
    Fintype.card_subtype _
  simp only [Fintype.card_fin] at hsub
  omega

/-- Every `(s, t)`-cut of `parallelPathsNet n` has capacity exactly `n`, so all `2^n` cuts are
min-cuts (`main.tex:178-181, 922`). -/
theorem parallelPathsNet_cutCapacity (n : ℕ) {S : Finset (Fin (n + 2))}
    (hS : (parallelPathsNet n).IsCut S) :
    (parallelPathsNet n).cutCapacity S = n := by
  have hs0 : (0 : Fin (n + 2)) ∈ S := hS.1
  have ht0 : Fin.last (n + 1) ∉ S := hS.2
  unfold Network.cutCapacity
  have hsplit : ∀ u ∈ S,
      (∑ v ∈ Finset.univ \ S, (parallelPathsNet n).cap u v) =
        if u = 0 then (Finset.univ.filter fun w : NonTerm (parallelPathsNet n) ↦ w.val ∉ S).card
        else 1 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      simp only [↓reduceIte]
      have hbij :
          (∑ v ∈ Finset.univ \ S, (parallelPathsNet n).cap 0 v) =
            ∑ v ∈ Finset.univ \ S, if (0 < v.val ∧ v.val < n + 1) then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [parallelPathsNet]
      rw [hbij, Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun v hv ↦
          ⟨v, by
            have h1 := (Finset.mem_filter.mp hv).2.1
            intro h; have hval := congrArg Fin.val h
            simp only [parallelPathsNet, Fin.val_zero] at hval; omega,
            by
            have h2 := (Finset.mem_filter.mp hv).2.2
            intro h; have hval := congrArg Fin.val h
            simp only [parallelPathsNet, Fin.val_last] at hval; omega⟩)
        (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2⟩
      · refine ⟨w.val, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, ?_, ?_⟩, rfl⟩
        · have h1 := w.2.1
          by_contra hle; apply h1; apply Fin.ext
          simp only [parallelPathsNet, Fin.val_zero]; omega
        · have h2 := w.2.2
          have hlt := w.val.isLt
          by_contra hge; apply h2; apply Fin.ext
          simp only [parallelPathsNet, Fin.val_last]; omega
    · simp only [hu0, ↓reduceIte]
      have hu_mid : 0 < u.val ∧ u.val < n + 1 := by
        have hut : u ≠ Fin.last (n + 1) := fun h ↦ ht0 (h ▸ hu)
        have hlt := u.isLt
        have hne0 : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
        have hnelast : u.val ≠ n + 1 := fun h ↦ hut (Fin.ext h)
        omega
      rw [Finset.sum_eq_single (Fin.last (n + 1))]
      · dsimp only [parallelPathsNet]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hu_mid.1, hu_mid.2, rfl⟩) h
      · intro v _ hne
        simp [parallelPathsNet, hu0, hne]
      · intro h
        exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht0⟩) h
  rw [Finset.sum_congr rfl hsplit, ← Finset.add_sum_erase S _ hs0]
  simp only [↓reduceIte]
  have hrest :
      (∑ x ∈ S.erase 0, (if x = 0 then
          (Finset.univ.filter fun w : NonTerm (parallelPathsNet n) ↦ w.val ∉ S).card else 1)) =
        (Finset.univ.filter fun w : NonTerm (parallelPathsNet n) ↦ w.val ∈ S).card := by
    have h1 : (∑ x ∈ S.erase 0, (if x = 0 then
        (Finset.univ.filter fun w : NonTerm (parallelPathsNet n) ↦ w.val ∉ S).card else 1)) =
        (S.erase 0).card := by
      calc (∑ x ∈ S.erase 0, (if x = 0 then
            (Finset.univ.filter fun w : NonTerm (parallelPathsNet n) ↦ w.val ∉ S).card else 1))
          = ∑ _x ∈ S.erase 0, (1 : ℕ) :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
        _ = (S.erase 0).card := by simp
    rw [h1]
    refine Finset.card_bij (fun u hu ↦
        ⟨u, (Finset.mem_erase.mp hu).1,
          fun h ↦ ht0 (by
            change (parallelPathsNet n).t ∈ S
            rw [← h]
            exact (Finset.mem_erase.mp hu).2)⟩)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.val, Finset.mem_erase.mpr ⟨w.2.1, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
  rw [hrest, ← Finset.card_union_of_disjoint]
  · have huniv :
        (Finset.univ.filter fun w : NonTerm (parallelPathsNet n) ↦ w.val ∉ S) ∪
          (Finset.univ.filter fun w : NonTerm (parallelPathsNet n) ↦ w.val ∈ S) = Finset.univ := by
      ext w; by_cases h : w.val ∈ S <;> simp [h]
    rw [huniv, Finset.card_univ, card_nonTerm_parallelPathsNet]
  · rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

/-- **Figure 3 (`fig:hardness`) min-cut count**: `parallelPathsNet n` has exactly `2^n` min-cuts
(`main.tex:178-181`). -/
theorem fig3_card_minCuts_eq_two_pow (n : ℕ) :
    (Finset.univ.filter fun X : Finset (NonTerm (parallelPathsNet n)) ↦
      cutPred (parallelPathsNet n) (parallelPathsNet n).IsMinCut X).card = 2 ^ n := by
  have hall : ∀ X : Finset (NonTerm (parallelPathsNet n)),
      cutPred (parallelPathsNet n) (parallelPathsNet n).IsMinCut X := by
    intro X
    refine ⟨isCut_cutOfNonTerm _ (parallelPathsNet_s_ne_t n) X, fun T hT ↦ ?_⟩
    rw [parallelPathsNet_cutCapacity n (isCut_cutOfNonTerm _ (parallelPathsNet_s_ne_t n) X),
      parallelPathsNet_cutCapacity n hT]
  have hfilt : (Finset.univ.filter fun X : Finset (NonTerm (parallelPathsNet n)) ↦
      cutPred (parallelPathsNet n) (parallelPathsNet n).IsMinCut X) = Finset.univ := by
    ext X; simp [hall X]
  rw [hfilt, Finset.card_univ, Fintype.card_finset, card_nonTerm_parallelPathsNet]

/-- **Figure 3 (`fig:hardness`) unique max-flow**: `parallelPathsNet n` admits a unique max-flow,
which saturates every arc (`main.tex:178-181`). -/
theorem fig3_unique_maxFlow (n : ℕ) :
    ∃! f : (parallelPathsNet n).Flow, f.IsMaxFlow := by
  have hst : (parallelPathsNet n).s ≠ (parallelPathsNet n).t := parallelPathsNet_s_ne_t n
  have hts : (parallelPathsNet n).t ≠ 0 := hst.symm
  let f₀ : (parallelPathsNet n).Flow :=
    { toFun := (parallelPathsNet n).cap
      le_cap := fun _ _ ↦ le_rfl
      conserve := fun v hvs hvt ↦ by
        have hv0 : v ≠ 0 := hvs
        have hvlast : v ≠ Fin.last (n + 1) := hvt
        have hvmid : 0 < v.val ∧ v.val < n + 1 := by
          have hlt := v.isLt
          have hne0 : v.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
          have hnel : v.val ≠ n + 1 := fun h ↦ hvlast (Fin.ext h)
          omega
        have hin : (∑ u : Fin (n + 2), (parallelPathsNet n).cap u v) = 1 := by
          rw [Finset.sum_eq_single (0 : Fin (n + 2))]
          · dsimp only [parallelPathsNet]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, hvmid.1, hvmid.2⟩) h
          · intro u _ hu0
            simp [parallelPathsNet, hu0, hvlast]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hout : (∑ w : Fin (n + 2), (parallelPathsNet n).cap v w) = 1 := by
          rw [Finset.sum_eq_single (Fin.last (n + 1))]
          · dsimp only [parallelPathsNet]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hvmid.1, hvmid.2, rfl⟩) h
          · intro w _ hwt
            simp [parallelPathsNet, hv0, hwt]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hin, hout] }
  have hcut0 : (parallelPathsNet n).IsCut {0} :=
    ⟨Finset.mem_singleton_self 0, by simp [hts]⟩
  have hf₀_max : f₀.IsMaxFlow := by
    rw [f₀.isMaxFlow_iff_exists_cut_value_eq hst]
    refine ⟨{0}, hcut0, f₀.value_eq_cutCapacity_of_resCap_eq_zero hcut0 fun u hu v _ ↦ ?_⟩
    have hu0 : u = 0 := Finset.mem_singleton.mp hu
    subst hu0
    unfold Network.Flow.resCap
    simp [f₀, parallelPathsNet]
  refine ⟨f₀, hf₀_max, fun f hf ↦ ?_⟩
  ext u v
  change f u v = (parallelPathsNet n).cap u v
  by_cases hcap : (parallelPathsNet n).cap u v = 0
  · have hle := f.le_cap u v
    omega
  · simp only [parallelPathsNet] at hcap
    split_ifs at hcap with hcond
    · rcases hcond with ⟨rfl, hv1, hv2⟩ | ⟨hu1, hu2, rfl⟩
      · have hmc : (parallelPathsNet n).IsMinCut {0} := by
          refine ⟨hcut0, fun T hT ↦ ?_⟩
          rw [parallelPathsNet_cutCapacity n hcut0, parallelPathsNet_cutCapacity n hT]
        have hsat := (isMinCut_iff_saturated_and_zero_backward hst hf hmc.1).mp hmc |>.1
        have hvnot : v ∈ Finset.univ \ ({0} : Finset (Fin (n + 2))) := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
          simp only [Finset.mem_singleton]
          intro h; have hval := congrArg Fin.val h; simp only [Fin.val_zero] at hval; omega
        exact hsat 0 (Finset.mem_singleton_self 0) v hvnot
      · let Stop : Finset (Fin (n + 2)) := Finset.univ.erase (Fin.last (n + 1))
        have hStop_cut : (parallelPathsNet n).IsCut Stop :=
          ⟨Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩, by simp [Stop, parallelPathsNet]⟩
        have hmc : (parallelPathsNet n).IsMinCut Stop := by
          refine ⟨hStop_cut, fun T hT ↦ ?_⟩
          rw [parallelPathsNet_cutCapacity n hStop_cut, parallelPathsNet_cutCapacity n hT]
        have hsat := (isMinCut_iff_saturated_and_zero_backward hst hf hmc.1).mp hmc |>.1
        have huIn : u ∈ Stop := Finset.mem_erase.mpr ⟨by
          intro h; have hval := congrArg Fin.val h; simp only [Fin.val_last] at hval; omega,
          Finset.mem_univ u⟩
        have hvOut : Fin.last (n + 1) ∈ Finset.univ \ Stop := by simp [Stop]
        exact hsat u huIn (Fin.last (n + 1)) hvOut
    · exact absurd rfl hcap

/-- Vertex type for the Figure 1 (`fig:exp-maxflow`, `main.tex:121-174`) network of width `n`:
source `s`, sink `t`, and for each `i : Fin n`, three vertices `a_i`, `b_i`, `c_i`. -/
inductive Fig1Vertex (n : ℕ) where
  | s : Fig1Vertex n
  | t : Fig1Vertex n
  | a : Fin n → Fig1Vertex n
  | b : Fin n → Fig1Vertex n
  | c : Fin n → Fig1Vertex n
  deriving DecidableEq

instance instFintypeFig1Vertex (n : ℕ) : Fintype (Fig1Vertex n) :=
  Fintype.ofEquiv (Fin (2 + n + n + n))
    { toFun := fun k ↦
        if h0 : k.val = 0 then .s
        else if h1 : k.val = 1 then .t
        else if h2 : k.val < 2 + n then .a ⟨k.val - 2, by omega⟩
        else if h3 : k.val < 2 + n + n then .b ⟨k.val - (2 + n), by omega⟩
        else .c ⟨k.val - (2 + n + n), by omega⟩
      invFun
        | .s => ⟨0, by omega⟩
        | .t => ⟨1, by omega⟩
        | .a i => ⟨2 + i.val, by omega⟩
        | .b i => ⟨2 + n + i.val, by omega⟩
        | .c i => ⟨2 + n + n + i.val, by omega⟩
      left_inv := fun k ↦ by
        apply Fin.ext
        dsimp only
        split_ifs <;> simp <;> omega
      right_inv := fun x ↦ by
        cases x with
        | s => simp
        | t => simp
        | a i =>
          have hi := i.isLt
          dsimp only
          simp only [show 2 + i.val ≠ 0 by omega, show 2 + i.val ≠ 1 by omega,
            show 2 + i.val < 2 + n by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        | b i =>
          have hi := i.isLt
          dsimp only
          simp only [show 2 + n + i.val ≠ 0 by omega, show 2 + n + i.val ≠ 1 by omega,
            show ¬ (2 + n + i.val < 2 + n) by omega,
            show 2 + n + i.val < 2 + n + n by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        | c i =>
          have hi := i.isLt
          dsimp only
          simp only [show 2 + n + n + i.val ≠ 0 by omega, show 2 + n + n + i.val ≠ 1 by omega,
            show ¬ (2 + n + n + i.val < 2 + n) by omega,
            show ¬ (2 + n + n + i.val < 2 + n + n) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }

/-- The Figure 1 (`fig:exp-maxflow`, `main.tex:121-174`) unit-capacity flow network of width `n`:
for each `i`, edges `s → a_i`, `s → b_i`, `a_i → c_i`, `b_i → c_i`, `c_i → t`, all of capacity 1.
-/
@[expose] def fig1Net (n : ℕ) : Network (Fig1Vertex n) where
  cap
    | .s, .a _ => 1
    | .s, .b _ => 1
    | .a i, .c j => if i = j then 1 else 0
    | .b i, .c j => if i = j then 1 else 0
    | .c _, .t => 1
    | _, _ => 0
  s := .s
  t := .t

private def fig1FlowFun (n : ℕ) (σ : Fin n → Bool) : Fig1Vertex n → Fig1Vertex n → ℕ
  | .s, .a i => if σ i then 1 else 0
  | .s, .b i => if σ i then 0 else 1
  | .a i, .c j => if i = j ∧ σ i then 1 else 0
  | .b i, .c j => if i = j ∧ ¬ σ i then 1 else 0
  | .c _, .t => 1
  | _, _ => 0

/-- For any Boolean choice vector `σ : Fin n → Bool`, the integral flow on `fig1Net n` routing
1 unit along `s → a_i → c_i → t` if `σ i = true` and `s → b_i → c_i → t` if `σ i = false`. -/
def fig1Flow (n : ℕ) (σ : Fin n → Bool) : (fig1Net n).Flow where
  toFun := fig1FlowFun n σ
  le_cap u v := by
    cases u <;> cases v <;> simp [fig1Net, fig1FlowFun] <;> split_ifs <;> omega
  conserve v hvs hvt := by
    cases v with
    | s => exact absurd rfl hvs
    | t => exact absurd rfl hvt
    | a i =>
      have hin : (∑ u : Fig1Vertex n, fig1FlowFun n σ u (.a i)) = if σ i then 1 else 0 := by
        rw [Finset.sum_eq_single Fig1Vertex.s]
        · rfl
        · intro u _ hu; cases u with | s => exact absurd rfl hu | _ => simp [fig1FlowFun]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hout : (∑ w : Fig1Vertex n, fig1FlowFun n σ (.a i) w) = if σ i then 1 else 0 := by
        rw [Finset.sum_eq_single (Fig1Vertex.c i)]
        · simp [fig1FlowFun]
        · intro w _ hw
          cases w with
          | c j =>
            have hij : i ≠ j := fun h ↦ hw (h ▸ rfl)
            simp [fig1FlowFun, hij]
          | _ => simp [fig1FlowFun]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hin.trans hout.symm
    | b i =>
      have hin : (∑ u : Fig1Vertex n, fig1FlowFun n σ u (.b i)) = if σ i then 0 else 1 := by
        rw [Finset.sum_eq_single Fig1Vertex.s]
        · rfl
        · intro u _ hu; cases u with | s => exact absurd rfl hu | _ => simp [fig1FlowFun]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hout : (∑ w : Fig1Vertex n, fig1FlowFun n σ (.b i) w) = if σ i then 0 else 1 := by
        rw [Finset.sum_eq_single (Fig1Vertex.c i)]
        · cases hσ : σ i <;> simp [fig1FlowFun, hσ]
        · intro w _ hw
          cases w with
          | c j =>
            have hij : i ≠ j := fun h ↦ hw (h ▸ rfl)
            simp [fig1FlowFun, hij]
          | _ => simp [fig1FlowFun]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hin.trans hout.symm
    | c i =>
      have hout : (∑ w : Fig1Vertex n, fig1FlowFun n σ (.c i) w) = 1 := by
        rw [Finset.sum_eq_single Fig1Vertex.t]
        · rfl
        · intro w _ hw; cases w with | t => exact absurd rfl hw | _ => simp [fig1FlowFun]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hin : (∑ u : Fig1Vertex n, fig1FlowFun n σ u (.c i)) = 1 := by
        cases hσ : σ i
        · rw [Finset.sum_eq_single (Fig1Vertex.b i)]
          · simp [fig1FlowFun, hσ]
          · intro u _ hu
            cases u with
            | a j =>
              by_cases hji : j = i
              · subst hji; simp [fig1FlowFun, hσ]
              · simp [fig1FlowFun, hji]
            | b j =>
              have hji : j ≠ i := fun h ↦ hu (h ▸ rfl)
              simp [fig1FlowFun, hji]
            | _ => simp [fig1FlowFun]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single (Fig1Vertex.a i)]
          · simp [fig1FlowFun, hσ]
          · intro u _ hu
            cases u with
            | a j =>
              have hji : j ≠ i := fun h ↦ hu (h ▸ rfl)
              simp [fig1FlowFun, hji]
            | b j =>
              by_cases hji : j = i
              · subst hji; simp [fig1FlowFun, hσ]
              · simp [fig1FlowFun, hji]
            | _ => simp [fig1FlowFun]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact hin.trans hout.symm

/-- Every flow `fig1Flow n σ` is a max-flow on `fig1Net n` (saturating the top cut `V \ {t}`),
giving `2^n` distinct integral max-flows (`main.tex:121-125`). -/
theorem fig1Flow_isMaxFlow (n : ℕ) (σ : Fin n → Bool) : (fig1Flow n σ).IsMaxFlow := by
  have hst : (fig1Net n).s ≠ (fig1Net n).t := by simp [fig1Net]
  rw [(fig1Flow n σ).isMaxFlow_iff_exists_cut_value_eq hst]
  let Stop : Finset (Fig1Vertex n) := Finset.univ.erase Fig1Vertex.t
  have hStop_cut : (fig1Net n).IsCut Stop :=
    ⟨Finset.mem_erase.mpr ⟨by simp [fig1Net], Finset.mem_univ _⟩, by simp [Stop, fig1Net]⟩
  refine ⟨Stop, hStop_cut, (fig1Flow n σ).value_eq_cutCapacity_of_resCap_eq_zero hStop_cut ?_⟩
  intro u _ v hv
  have hvt : v = Fig1Vertex.t := by
    simpa [Stop] using (Finset.mem_sdiff.mp hv).2
  subst hvt
  unfold Network.Flow.resCap
  cases u <;> simp [fig1Net, fig1Flow, fig1FlowFun]

/-- **Figure 1 (`fig:exp-maxflow`)**: `fig1Flow n` is an injective family of `2^n` integral
max-flows on `fig1Net n` (`main.tex:121-125`). -/
theorem fig1_at_least_two_pow_maxFlows (n : ℕ) :
    Function.Injective (fig1Flow n) ∧ ∀ σ : Fin n → Bool, (fig1Flow n σ).IsMaxFlow := by
  refine ⟨fun σ₁ σ₂ h ↦ ?_, fig1Flow_isMaxFlow n⟩
  funext i
  have hval := congrArg (fun f : (fig1Net n).Flow ↦ f .s (.a i)) h
  simp only [fig1Flow, fig1FlowFun] at hval
  cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all

/-- **Figure 1 (`fig:exp-maxflow`) unique min-cut**: the top cut `Finset.univ.erase .t` is the
unique min-cut of `fig1Net n` (`main.tex:121-125`). -/
theorem fig1_unique_minCut (n : ℕ) :
    ∃! S : Finset (Fig1Vertex n), (fig1Net n).IsMinCut S := by
  have hst : (fig1Net n).s ≠ (fig1Net n).t := by simp [fig1Net]
  let Stop : Finset (Fig1Vertex n) := Finset.univ.erase Fig1Vertex.t
  have hStop_cut : (fig1Net n).IsCut Stop :=
    ⟨Finset.mem_erase.mpr ⟨by simp [fig1Net], Finset.mem_univ _⟩, by simp [Stop, fig1Net]⟩
  let fT := fig1Flow n (fun _ ↦ true)
  let fF := fig1Flow n (fun _ ↦ false)
  have hfT : fT.IsMaxFlow := fig1Flow_isMaxFlow n _
  have hfF : fF.IsMaxFlow := fig1Flow_isMaxFlow n _
  have hStop_mc : (fig1Net n).IsMinCut Stop := by
    rw [isMinCut_iff_resCap_eq_zero hst hfT hStop_cut]
    intro u _ v hv
    have hvt : v = Fig1Vertex.t := by
      simpa [Stop] using (Finset.mem_sdiff.mp hv).2
    subst hvt
    unfold Network.Flow.resCap
    cases u <;> simp [fig1Net, fT, fig1Flow, fig1FlowFun]
  refine ⟨Stop, hStop_mc, fun S hS ↦ ?_⟩
  ext v
  simp only [Stop, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hvS hvt
    rw [hvt] at hvS
    exact hS.1.2 hvS
  · intro hvt
    have hresT := (isMinCut_iff_resCap_eq_zero hst hfT hS.1).mp hS
    have hresF := (isMinCut_iff_resCap_eq_zero hst hfF hS.1).mp hS
    cases v with
    | s => exact hS.1.1
    | t => exact absurd rfl hvt
    | a i =>
      by_contra ha
      have h0 := hresF .s hS.1.1 (.a i) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩)
      simp [Network.Flow.resCap, fig1Net, fF, fig1Flow, fig1FlowFun] at h0
    | b i =>
      by_contra hb
      have h0 := hresT .s hS.1.1 (.b i) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩)
      simp [Network.Flow.resCap, fig1Net, fT, fig1Flow, fig1FlowFun] at h0
    | c i =>
      have ha : Fig1Vertex.a i ∈ S := by
        by_contra ha
        have h0 := hresF .s hS.1.1 (.a i) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩)
        simp [Network.Flow.resCap, fig1Net, fF, fig1Flow, fig1FlowFun] at h0
      by_contra hc
      have h0 := hresF (.a i) ha (.c i) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩)
      simp [Network.Flow.resCap, fig1Net, fF, fig1Flow, fig1FlowFun] at h0

end Papers.arxiv_2512_18141
