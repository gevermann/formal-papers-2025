module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20896.Defs
public import Papers.arxiv_2502_20896.Gaps
public import Papers.arxiv_2502_20896.DummyOrdering

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Exact ILP Formulation for OSCM-kG (`ilp:oscmkg`, `main.tex:280-316`)

Formalization of Integer Linear Program 1 (`ilp:oscmkg`, Section 4, `main.tex:280-316`) of
`arXiv:2502.20896`, proving exactness of the repaired ILP formulation for OSCM-kG and providing
formalization-note counterexamples for:
1. The literal transitivity constraint `x_{ij} + x_{jk} + x_{ik} ≤ 3` (`main.tex:297`), which is a
   tautology for binary variables and admits a Condorcet 3-cycle with objective `12 < 13`.
2. The literal gap-count constraint `∑ g_{ij} ≤ k - 1` (`main.tex:300`), which becomes `0 ≤ -1`
   (infeasible) when `V₂^dm = ∅` and `k = 0`.
3. The literal side-gap wording in Section 2 (`main.tex:194`, *"leftmost or rightmost dummy nodes"*
   instead of *"leftmost or rightmost nodes"*).

## Main definitions

- `ILPAssignment`: binary variable assignment `(x, g)` for `ilp:oscmkg`.
- `IsDummyPred`, `dummyPredPairs`: consecutive dummy-node pairs `N` in `π₂^dm` (`main.tex:283`).
- `ilpObj`: linear crossing objective (`main.tex:294`).
- `IsRepairedILPFeasible`: repaired ILP feasibility predicate with 3-cycle elimination
  `x_{ij} + x_{jk} + x_{ki} ≤ 2` and empty-dummy guard on the gap count.
- `IsLiteralPaperILPFeasible`: literal ILP predicate as printed in `main.tex:295-300`.

## Main results

- `gapCount_eq_dummy_indicator_add_card_separated`: exact identity relating `gapCount` to the
  number of consecutive dummy pairs in `N` separated by a real node (`main.tex:282`).
- `ilp_sound`, `ilp_complete`, `ilp_exact_optOSCMKGaps`: soundness, completeness, and optimality
  of the repaired ILP for `optOSCMKGaps`.
- `literal_ilp_transitivity_counterexample`: Condorcet 3-cycle witness (`main.tex:297`).
- `literal_ilp_empty_dummy_zero_gaps_infeasible`: `V₂^dm = ∅, k = 0` witness (`main.tex:300`).
- `literal_sidegap_wording_differs_from_sidegap`: side-gap wording witness (`main.tex:194`).
-/

public section

namespace Papers.arxiv_2502_20896

/-! ### Consecutive Dummy Predecessors and Gap Counting (`main.tex:282-283`) -/

section DummyPredecessors

variable {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]

/-- `IsDummyPred isDummy π_dm u v` holds when `u` and `v` are dummy nodes and `u` is the immediate
predecessor of `v` in `π_dm` (`(u, v) ∈ N`, `main.tex:283`). -/
def IsDummyPred (isDummy : V₂ → Bool) (π_dm : PermList {v : V₂ // isDummy v = true})
    (u v : V₂) : Prop :=
  ∃ (hu : isDummy u = true) (hv : isDummy v = true),
    π_dm.pos ⟨u, hu⟩ + 1 = π_dm.pos ⟨v, hv⟩

instance instDecidableIsDummyPred (isDummy : V₂ → Bool)
    (π_dm : PermList {v : V₂ // isDummy v = true}) (u v : V₂) :
    Decidable (IsDummyPred isDummy π_dm u v) :=
  if hu : isDummy u = true then
    if hv : isDummy v = true then
      if h : π_dm.pos ⟨u, hu⟩ + 1 = π_dm.pos ⟨v, hv⟩ then
        isTrue (by unfold IsDummyPred; exact ⟨hu, hv, h⟩)
      else
        isFalse (fun h' ↦ by unfold IsDummyPred at h'; rcases h' with ⟨_, _, h''⟩; exact h h'')
    else
      isFalse (fun h' ↦ by unfold IsDummyPred at h'; rcases h' with ⟨_, hv', _⟩; exact hv hv')
  else
    isFalse (fun h' ↦ by unfold IsDummyPred at h'; rcases h' with ⟨hu', _, _⟩; exact hu hu')

/-- Finite set `N` of consecutive dummy-node pairs in `π_dm` (`main.tex:283`). -/
def dummyPredPairs (isDummy : V₂ → Bool)
    (π_dm : PermList {v : V₂ // isDummy v = true}) : Finset (V₂ × V₂) :=
  Finset.univ.filter (fun p ↦ IsDummyPred isDummy π_dm p.1 p.2)

/-- Membership characterization for `dummyPredPairs`. -/
theorem mem_dummyPredPairs_iff (isDummy : V₂ → Bool)
    (π_dm : PermList {v : V₂ // isDummy v = true}) (p : V₂ × V₂) :
    p ∈ dummyPredPairs isDummy π_dm ↔ IsDummyPred isDummy π_dm p.1 p.2 := by
  simp [dummyPredPairs]

/-- Every pair `(u, v) ∈ N` has distinct endpoints `u ≠ v`. -/
theorem ne_of_isDummyPred {isDummy : V₂ → Bool}
    {π_dm : PermList {v : V₂ // isDummy v = true}} {u v : V₂}
    (h : IsDummyPred isDummy π_dm u v) : u ≠ v := by
  rcases h with ⟨hu, hv, hpos⟩
  intro heq
  subst heq
  omega

/-- **Exact gap-count identity (`main.tex:282`)**: if `π₂` induces `π_dm` on the dummy nodes, then
`gapCount isDummy π₂` equals `(1 if V₂^dm ≠ ∅ else 0)` plus the number of consecutive dummy pairs
`(u, v) ∈ N` that have at least one real node between `u` and `v` in `π₂`. -/
theorem gapCount_eq_dummy_indicator_add_card_separated (isDummy : V₂ → Bool)
    (π_dm : PermList {v : V₂ // isDummy v = true}) (π₂ : PermList V₂)
    (hdum : π₂.induced (fun v ↦ isDummy v = true) = π_dm) :
    gapCount isDummy π₂ =
      (if ∃ v : V₂, isDummy v = true then 1 else 0) +
      ((dummyPredPairs isDummy π_dm).filter
        (fun p ↦ ∃ r : V₂, isDummy r = false ∧ π₂.Before p.1 r ∧ π₂.Before r p.2)).card := by
  classical
  by_cases hex : ∃ v : V₂, isDummy v = true
  · simp only [hex, ↓reduceIte]
    -- Use `countTrueRuns_eq_card_starts` to count gap-starting indices in `π₂.toList`
    rw [gapCount_eq, countTrueRuns_eq_card_starts]
    let starts : Finset (Fin (π₂.toList.map isDummy).length) :=
      Finset.univ.filter (fun i ↦
        (π₂.toList.map isDummy)[i.1]'i.2 = true ∧
        ∀ (h : 0 < i.1), (π₂.toList.map isDummy)[i.1 - 1]'(by omega) = false)
    -- Identify the unique first dummy vertex `d₀` in `π_dm`
    have hd_pos : 0 < π_dm.toList.length := by
      rcases hex with ⟨v, hv⟩
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (π_dm.pos_lt_length ⟨v, hv⟩)
    let d₀ : {v : V₂ // isDummy v = true} := π_dm.toList[0]'hd_pos
    have hd0_pos : π_dm.pos d₀ = 0 := π_dm.pos_getElem hd_pos
    let i₀ : Fin (π₂.toList.map isDummy).length :=
      ⟨π₂.pos d₀.1, by simp [π₂.pos_lt_card]⟩
    -- Helper: `π₂.Before` agrees with `π_dm.Before` on dummy vertices
    have hbef_dm : ∀ (a b : {v : V₂ // isDummy v = true}),
        π₂.Before a.1 b.1 ↔ π_dm.Before a b := fun a b ↦ by
      rw [← hdum, π₂.induced_before_iff]
    -- `i₀` is always a gap start (no dummy precedes `d₀`)
    have hi0_mem : i₀ ∈ starts := by
      simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [i₀, d₀.2], fun hpos ↦ ?_⟩
      simp only [List.getElem_map]
      let prev := π₂.toList[i₀.1 - 1]'(by
        have hlt : i₀.1 < π₂.toList.length := by simpa [List.length_map] using i₀.2
        omega)
      cases hp : isDummy prev with
      | false => rfl
      | true =>
        have hbef : π₂.Before prev d₀.1 := by
          rw [PermList.before_iff_pos_lt, π₂.pos_getElem]
          have hi0_val : i₀.1 = π₂.pos d₀.1 := rfl
          have hpos' : 0 < π₂.pos d₀.1 := hpos
          rw [hi0_val]
          omega
        have hdm_bef : π_dm.Before ⟨prev, hp⟩ d₀ := (hbef_dm ⟨prev, hp⟩ d₀).mp hbef
        rw [PermList.before_iff_pos_lt, hd0_pos] at hdm_bef
        omega
    -- Split `starts` into `{i₀}` and `starts.erase i₀`
    have hsplit : starts.card = 1 + (starts.erase i₀).card := by
      have := Finset.card_erase_add_one hi0_mem
      omega
    change starts.card = _
    rw [hsplit]
    congr 1
    -- Bijection between `starts.erase i₀` and separated consecutive dummy pairs!
    let sep := (dummyPredPairs isDummy π_dm).filter
      (fun p ↦ ∃ r : V₂, isDummy r = false ∧ π₂.Before p.1 r ∧ π₂.Before r p.2)
    refine Finset.card_bij
      (fun (i : Fin (π₂.toList.map isDummy).length) (hi : i ∈ starts.erase i₀) ↦
        let v := π₂.toList[i.1]'(by simpa using i.2)
        let hv : isDummy v = true := by
          have hm := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.1
          simpa [v] using hm
        let t := π_dm.pos ⟨v, hv⟩
        let ht_pos : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          have heq_v : (⟨v, hv⟩ : {x : V₂ // isDummy x = true}) = d₀ :=
            π_dm.pos_injective (ht0.trans hd0_pos.symm)
          have heq_i : i = i₀ := by
            ext
            have h1 : v = d₀.1 := congrArg Subtype.val heq_v
            dsimp only [i₀]
            rw [← h1]
            exact (π₂.pos_getElem _).symm
          exact (Finset.mem_erase.mp hi).1 heq_i
        let u := (π_dm.toList[t - 1]'(by have := π_dm.pos_lt_length ⟨v, hv⟩; omega)).1
        (u, v)) ?_ ?_ ?_
    · -- Map lands in `sep`
      intro i hi
      have hne_i0 := (Finset.mem_erase.mp hi).1
      have hi_st := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      let v := π₂.toList[i.1]'(by simpa using i.2)
      have hv : isDummy v = true := by simpa [v] using hi_st.1
      let t := π_dm.pos ⟨v, hv⟩
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        have heq_v : (⟨v, hv⟩ : {x : V₂ // isDummy x = true}) = d₀ :=
          π_dm.pos_injective (ht0.trans hd0_pos.symm)
        have heq_i : i = i₀ := by
          ext; dsimp only [i₀]; rw [← congrArg Subtype.val heq_v]
          exact (π₂.pos_getElem _).symm
        exact hne_i0 heq_i
      have htm1_lt : t - 1 < π_dm.toList.length := by
        have := π_dm.pos_lt_length ⟨v, hv⟩; omega
      let u_sub := π_dm.toList[t - 1]'htm1_lt
      have hu_pos : π_dm.pos u_sub = t - 1 := π_dm.pos_getElem htm1_lt
      have hpred : IsDummyPred isDummy π_dm u_sub.1 v :=
        ⟨u_sub.2, hv, by rw [hu_pos]; dsimp only [t]; omega⟩
      have huv_bef : π₂.Before u_sub.1 v := by
        rw [hbef_dm u_sub ⟨v, hv⟩, PermList.before_iff_pos_lt, hu_pos]
        dsimp only [t]; omega
      have hi_pos : 0 < i.1 := by
        have h1 : π₂.pos u_sub.1 < π₂.pos v := (π₂.before_iff_pos_lt _ _).mp huv_bef
        have hv_pos : π₂.pos v = i.1 := π₂.pos_getElem _
        omega
      let r := π₂.toList[i.1 - 1]'(by have := i.2; simp only [List.length_map] at this; omega)
      have hr_real : isDummy r = false := by
        have h := hi_st.2 hi_pos
        simpa [r] using h
      have hr_bef_v : π₂.Before r v := by
        rw [PermList.before_iff_pos_lt, π₂.pos_getElem, π₂.pos_getElem]
        omega
      have hu_bef_r : π₂.Before u_sub.1 r := by
        rw [PermList.before_iff_pos_lt, π₂.pos_getElem]
        have h1 : π₂.pos u_sub.1 < π₂.pos v := (π₂.before_iff_pos_lt _ _).mp huv_bef
        have hv_pos : π₂.pos v = i.1 := π₂.pos_getElem _
        have hne_ur : π₂.pos u_sub.1 ≠ i.1 - 1 := by
          intro heq
          have hget : u_sub.1 = r := by
            have := π₂.getElem_pos u_sub.1
            simpa [heq, r] using this.symm
          have h1' := u_sub.2
          rw [hget, hr_real] at h1'
          exact Bool.noConfusion h1'
        omega
      simp only [Finset.mem_filter, mem_dummyPredPairs_iff]
      exact ⟨hpred, ⟨r, hr_real, hu_bef_r, hr_bef_v⟩⟩
    · -- Injectivity: second coordinate `v = π₂.toList[i.1]` determines `i`
      intro i₁ hi₁ i₂ hi₂ heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h2
      have hpos := congrArg π₂.pos h2
      rw [π₂.pos_getElem, π₂.pos_getElem] at hpos
      exact Fin.ext hpos
    · -- Surjectivity: for every separated `(u, v) ∈ N`, `π₂.pos v` is in `starts.erase i₀`
      intro p hp
      simp only [Finset.mem_filter, mem_dummyPredPairs_iff] at hp
      rcases hp with ⟨⟨hu, hv, hpos_dm⟩, ⟨r, hr_real, hur, hrv⟩⟩
      let i : Fin (π₂.toList.map isDummy).length :=
        ⟨π₂.pos p.2, by simp [π₂.pos_lt_card]⟩
      have hi_ne : i ≠ i₀ := by
        intro heq
        have hv_eq : p.2 = d₀.1 := π₂.pos_injective (congrArg Fin.val heq)
        have hsub : (⟨p.2, hv⟩ : {x : V₂ // isDummy x = true}) = d₀ := Subtype.ext hv_eq
        rw [hsub, hd0_pos] at hpos_dm
        omega
      have hi_mem : i ∈ starts.erase i₀ := by
        refine Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · simp [i, hv]
        · intro hpos
          simp only [List.getElem_map]
          let prev := π₂.toList[i.1 - 1]'(by
            have hlt := i.2; simp only [List.length_map] at hlt; omega)
          cases hp_prev : isDummy prev with
          | false => rfl
          | true =>
            -- `prev` is a dummy node with `π₂.pos prev = π₂.pos p.2 - 1`.
            -- Since `π₂.pos p.1 < π₂.pos r < π₂.pos p.2`, `π₂.pos p.1 < π₂.pos prev < π₂.pos p.2`!
            -- This gives `π_dm.pos p.1 < π_dm.pos prev < π_dm.pos p.2`, contradicting `hpos_dm`!
            have h1 : π₂.pos p.1 < π₂.pos r := (π₂.before_iff_pos_lt _ _).mp hur
            have h2 : π₂.pos r < π₂.pos p.2 := (π₂.before_iff_pos_lt _ _).mp hrv
            have hprev_pos : π₂.pos prev = π₂.pos p.2 - 1 := π₂.pos_getElem _
            have hbef1 : π₂.Before p.1 prev := by
              rw [PermList.before_iff_pos_lt, hprev_pos]; omega
            have hbef2 : π₂.Before prev p.2 := by
              rw [PermList.before_iff_pos_lt, hprev_pos]; omega
            have hdm1 : π_dm.pos ⟨p.1, hu⟩ < π_dm.pos ⟨prev, hp_prev⟩ :=
              (π_dm.before_iff_pos_lt _ _).mp ((hbef_dm ⟨p.1, hu⟩ ⟨prev, hp_prev⟩).mp hbef1)
            have hdm2 : π_dm.pos ⟨prev, hp_prev⟩ < π_dm.pos ⟨p.2, hv⟩ :=
              (π_dm.before_iff_pos_lt _ _).mp ((hbef_dm ⟨prev, hp_prev⟩ ⟨p.2, hv⟩).mp hbef2)
            omega
      refine ⟨i, hi_mem, ?_⟩
      apply Prod.ext
      · dsimp only
        have hget : π₂.toList[i.1]'(by simpa using i.2) = p.2 := π₂.getElem_pos p.2
        have hsub : (⟨π₂.toList[i.1]'(by simpa using i.2), by simp [i, hv]⟩ :
            {x : V₂ // isDummy x = true}) = ⟨p.2, hv⟩ := Subtype.ext hget
        have ht_eq : π_dm.pos ⟨π₂.toList[i.1]'(by simpa using i.2), by simp [i, hv]⟩ - 1 =
            π_dm.pos ⟨p.1, hu⟩ := by
          rw [hsub, ← hpos_dm]; omega
        simp only [ht_eq, PermList.getElem_pos]
      · exact π₂.getElem_pos p.2
  · -- Empty dummy set `V₂^dm = ∅`: both sides are `0`!
    simp only [hex, ↓reduceIte, zero_add]
    have hall_false : ∀ v : V₂, isDummy v = false := fun v ↦
      Bool.eq_false_iff.mpr (fun hv ↦ hex ⟨v, hv⟩)
    have hgap0 : gapCount isDummy π₂ = 0 := by
      rw [gapCount_eq, countTrueRuns_eq_card_starts, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _
      simp [hall_false]
    have hsep0 :
        ((dummyPredPairs isDummy π_dm).filter
          (fun p ↦ ∃ r : V₂, isDummy r = false ∧ π₂.Before p.1 r ∧ π₂.Before r p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      exfalso
      rcases (mem_dummyPredPairs_iff isDummy π_dm p).mp hp with ⟨hu, _, _⟩
      exact hex ⟨p.1, hu⟩
    rw [hgap0, hsep0]

end DummyPredecessors

/-! ### Exact ILP Formulation (`ilp:oscmkg`, `main.tex:292-316`) -/

section ILPFormulation

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- Binary variable assignment `(x, g)` for Integer Linear Program 1 (`ilp:oscmkg`,
`main.tex:286-289`). -/
@[ext]
structure ILPAssignment (V₂ : Type*) where
  /-- Precedence variable `x_{uv} ∈ {0, 1}` (`true` means `u ≺ v`). -/
  x : V₂ → V₂ → Bool
  /-- Gap indicator variable `g_{uv} ∈ {0, 1}` for consecutive dummy pairs `(u, v) ∈ N`. -/
  g : V₂ → V₂ → Bool

/-- Linear crossing objective of `ilp:oscmkg` (`main.tex:294`):
`∑_{u ≠ v} x_{uv} · cr(G, {u}, {v})`. -/
def ilpObj (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (sol : ILPAssignment V₂) : ℕ :=
  ∑ u : V₂, ∑ v : V₂, if u ≠ v then (sol.x u v).toNat * vertexPairCrossings G π₁ u v else 0

/-- Repaired feasibility predicate for `ilp:oscmkg` (`main.tex:295-300`), fixing:
1. the 3-cycle transitivity inequality `x_{uv} + x_{vw} + x_{wu} ≤ 2` (`main.tex:297`), and
2. the empty-dummy guard `(1 if V₂^dm ≠ ∅ else 0) + ∑_{(u,v) ∈ N} g_{uv} ≤ k` (`main.tex:300`). -/
def IsRepairedILPFeasible (isDummy : V₂ → Bool)
    (π_dm : PermList {v : V₂ // isDummy v = true}) (k : ℕ) (sol : ILPAssignment V₂) : Prop :=
  (∀ u v : V₂, u ≠ v → (sol.x u v).toNat + (sol.x v u).toNat = 1) ∧
  (∀ u v w : V₂, u ≠ v → v ≠ w → u ≠ w →
    (sol.x u v).toNat + (sol.x v w).toNat + (sol.x w u).toNat ≤ 2) ∧
  (∀ p ∈ dummyPredPairs isDummy π_dm, sol.x p.1 p.2 = true) ∧
  (∀ p ∈ dummyPredPairs isDummy π_dm, ∀ r : V₂, isDummy r = false →
    ((sol.x p.1 r).toNat : ℤ) + ((sol.x r p.2).toNat : ℤ) - 1 ≤ ((sol.g p.1 p.2).toNat : ℤ)) ∧
  ((if ∃ v : V₂, isDummy v = true then 1 else 0) +
    ∑ p ∈ dummyPredPairs isDummy π_dm, (sol.g p.1 p.2).toNat ≤ k)

/-- Whenever `V₂^dm ≠ ∅`, the repaired gap-count constraint is identical to the paper's
`∑_{(u,v) ∈ N} g_{uv} ≤ k - 1` over `ℤ` (`main.tex:300`). -/
theorem repaired_gap_count_iff_paper_of_nonempty (isDummy : V₂ → Bool)
    (π_dm : PermList {v : V₂ // isDummy v = true}) (k : ℕ) (sol : ILPAssignment V₂)
    (hex : ∃ v : V₂, isDummy v = true) :
    ((if ∃ v : V₂, isDummy v = true then 1 else 0) +
      ∑ p ∈ dummyPredPairs isDummy π_dm, (sol.g p.1 p.2).toNat ≤ k) ↔
    ((∑ p ∈ dummyPredPairs isDummy π_dm, (sol.g p.1 p.2).toNat : ℕ) : ℤ) ≤ (k : ℤ) - 1 := by
  simp only [hex, ↓reduceIte]
  omega

/-- **ILP Soundness (`main.tex:305-315`)**: every feasible solution `sol` of the repaired ILP
defines a layer-2 permutation `π₂` inducing `π_dm` on dummy nodes, having at most `k` gaps, and
having crossing count equal to `ilpObj G π₁ sol`. -/
theorem ilp_sound (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool) (π₁ : PermList V₁)
    (π_dm : PermList {v : V₂ // isDummy v = true}) (k : ℕ) (sol : ILPAssignment V₂)
    (hfeas : IsRepairedILPFeasible isDummy π_dm k sol) :
    ∃ π₂ : PermList V₂,
      (∀ u v : V₂, u ≠ v → (π₂.Before u v ↔ sol.x u v = true)) ∧
      π₂.induced (fun v ↦ isDummy v = true) = π_dm ∧
      gapCount isDummy π₂ ≤ k ∧
      crossings G π₁ π₂ = ilpObj G π₁ sol := by
  rcases hfeas with ⟨hanti, htrans, hord, hgap_ind, hgap_cnt⟩
  -- Define strict total order `r u v := u ≠ v ∧ sol.x u v = true`
  let r : V₂ → V₂ → Prop := fun u v ↦ u ≠ v ∧ sol.x u v = true
  have hr_irr : ∀ u, ¬r u u := fun u h ↦ h.1 rfl
  have hr_trans : ∀ u v w, r u v → r v w → r u w := by
    intro u v w ⟨huv, hxuv⟩ ⟨hvw, hxvw⟩
    have huw : u ≠ w := by
      intro heq
      subst heq
      have h1 := hanti u v huv
      rw [hxuv, hxvw] at h1
      simp at h1
    refine ⟨huw, ?_⟩
    by_contra hnot
    have hxuw : sol.x u w = false := Bool.eq_false_iff.mpr hnot
    have hxwu : sol.x w u = true := by
      have h1 := hanti u w huw
      cases hwu : sol.x w u
      · rw [hxuw, hwu] at h1; simp at h1
      · rfl
    have hcyc := htrans u v w huv hvw huw
    rw [hxuv, hxvw, hxwu] at hcyc
    simp at hcyc
  have hr_trich : ∀ u v, u ≠ v → r u v ∨ r v u := by
    intro u v huv
    have h1 := hanti u v huv
    cases hxuv : sol.x u v
    · cases hxvu : sol.x v u
      · rw [hxuv, hxvu] at h1; simp at h1
      · exact Or.inr ⟨huv.symm, hxvu⟩
    · exact Or.inl ⟨huv, hxuv⟩
  let π₂ : PermList V₂ := PermList.ofStrictTotalOrder r hr_irr hr_trans hr_trich
  have hbef_eq : ∀ u v : V₂, u ≠ v → (π₂.Before u v ↔ sol.x u v = true) := by
    intro u v huv
    rw [PermList.ofStrictTotalOrder_before_iff]
    simp [r, huv]
  -- Induced order on dummy vertices equals `π_dm` (by induction on `π_dm.pos` difference)
  have hdum_eq : π₂.induced (fun v ↦ isDummy v = true) = π_dm := by
    have hstep : ∀ m (a b : {v : V₂ // isDummy v = true}),
        π_dm.pos a + (m + 1) = π_dm.pos b → π₂.Before a.1 b.1 := by
      intro m
      induction m with
      | zero =>
        intro a b hpos
        have hpred : IsDummyPred isDummy π_dm a.1 b.1 := ⟨a.2, b.2, hpos⟩
        have hx : sol.x a.1 b.1 = true := hord (a.1, b.1) ((mem_dummyPredPairs_iff _ _ _).mpr hpred)
        exact (hbef_eq a.1 b.1 (ne_of_isDummyPred hpred)).mpr hx
      | succ m ih =>
        intro a b hpos
        have hlt_c : π_dm.pos a + (m + 1) < π_dm.toList.length := by
          have := π_dm.pos_lt_length b; omega
        let c := π_dm.toList[π_dm.pos a + (m + 1)]'hlt_c
        have hc_pos : π_dm.pos c = π_dm.pos a + (m + 1) := π_dm.pos_getElem hlt_c
        have hac : π₂.Before a.1 c.1 := ih a c hc_pos.symm
        have hpred_cb : IsDummyPred isDummy π_dm c.1 b.1 :=
          ⟨c.2, b.2, by simp only [Subtype.eta]; omega⟩
        have hcb : π₂.Before c.1 b.1 :=
          (hbef_eq c.1 b.1 (ne_of_isDummyPred hpred_cb)).mpr
            (hord (c.1, b.1) ((mem_dummyPredPairs_iff _ _ _).mpr hpred_cb))
        exact π₂.before_trans hac hcb
    apply PermList.ext_before
    intro a b
    rw [PermList.induced_before_iff]
    constructor
    · intro hab
      by_contra hnot
      have hne : a ≠ b := fun h ↦ by subst h; exact π₂.before_irrefl a.1 hab
      have hba : π_dm.Before b a := (π_dm.not_before_iff hne).mp hnot
      have hlt : π_dm.pos b < π_dm.pos a := (π_dm.before_iff_pos_lt b a).mp hba
      exact π₂.before_asymm hab (hstep (π_dm.pos a - π_dm.pos b - 1) b a (by omega))
    · intro hab
      have hlt : π_dm.pos a < π_dm.pos b := (π_dm.before_iff_pos_lt a b).mp hab
      exact hstep (π_dm.pos b - π_dm.pos a - 1) a b (by omega)
  -- Bound `gapCount isDummy π₂ ≤ k` via `gapCount_eq_dummy_indicator_add_card_separated`
  have hgap_le : gapCount isDummy π₂ ≤ k := by
    rw [gapCount_eq_dummy_indicator_add_card_separated isDummy π_dm π₂ hdum_eq]
    have hcard_le :
        ((dummyPredPairs isDummy π_dm).filter
          (fun p ↦ ∃ r : V₂, isDummy r = false ∧ π₂.Before p.1 r ∧ π₂.Before r p.2)).card ≤
        ∑ p ∈ dummyPredPairs isDummy π_dm, (sol.g p.1 p.2).toNat := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      split_ifs with hsep
      · rcases hsep with ⟨w, hw_real, h1, h2⟩
        have hx1 : sol.x p.1 w = true := (hbef_eq p.1 w (π₂.before_ne h1)).mp h1
        have hx2 : sol.x w p.2 = true := (hbef_eq w p.2 (π₂.before_ne h2)).mp h2
        have hg := hgap_ind p hp w hw_real
        rw [hx1, hx2] at hg
        cases hgp : sol.g p.1 p.2
        · rw [hgp] at hg; simp at hg
        · simp
      · exact Nat.zero_le _
    omega
  -- Objective equals `crossings G π₁ π₂`
  have hobj_eq : crossings G π₁ π₂ = ilpObj G π₁ sol := by
    rw [crossings_eq_sum]
    unfold ilpObj
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [π₂.before_irrefl]
    · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, hbef_eq u v huv]
      cases sol.x u v <;> simp
  exact ⟨π₂, hbef_eq, hdum_eq, hgap_le, hobj_eq⟩

/-- **ILP Completeness (`main.tex:286-315`)**: every layer-2 permutation `π₂` inducing `π_dm` on
dummy nodes with `gapCount isDummy π₂ ≤ k` gives a feasible solution of the repaired ILP with
objective equal to `crossings G π₁ π₂`. -/
theorem ilp_complete (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool) (π₁ : PermList V₁)
    (π_dm : PermList {v : V₂ // isDummy v = true}) (k : ℕ) (π₂ : PermList V₂)
    (hdum : π₂.induced (fun v ↦ isDummy v = true) = π_dm)
    (hgaps : gapCount isDummy π₂ ≤ k) :
    ∃ sol : ILPAssignment V₂,
      IsRepairedILPFeasible isDummy π_dm k sol ∧
      ilpObj G π₁ sol = crossings G π₁ π₂ := by
  classical
  let sol : ILPAssignment V₂ :=
    { x := fun u v ↦ decide (π₂.Before u v)
      g := fun u v ↦ decide (∃ r : V₂, isDummy r = false ∧ π₂.Before u r ∧ π₂.Before r v) }
  refine ⟨sol, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Anti-symmetry
    intro u v huv
    dsimp only [sol]
    rcases π₂.before_trichotomous huv with h | h
    · have h' := π₂.before_asymm h
      simp [h, h']
    · have h' := π₂.before_asymm h
      simp [h, h']
  · -- 3-cycle transitivity
    intro u v w _ _ _
    dsimp only [sol]
    by_cases huv : π₂.Before u v
    · by_cases hvw : π₂.Before v w
      · have hwu : ¬π₂.Before w u := π₂.before_asymm (π₂.before_trans huv hvw)
        simp [huv, hvw, hwu]
      · simp only [huv, hvw, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
        cases decide (π₂.Before w u) <;> simp
    · simp only [huv, decide_false, Bool.toNat_false, zero_add]
      cases decide (π₂.Before v w) <;> cases decide (π₂.Before w u) <;> simp
  · -- Dummy order `N`
    intro p hp
    rcases (mem_dummyPredPairs_iff isDummy π_dm p).mp hp with ⟨hu, hv, hpos⟩
    have hdm_bef : π_dm.Before ⟨p.1, hu⟩ ⟨p.2, hv⟩ := by
      rw [PermList.before_iff_pos_lt]; omega
    have hbef : π₂.Before p.1 p.2 := by
      rw [← hdum, PermList.induced_before_iff] at hdm_bef
      exact hdm_bef
    simp [sol, hbef]
  · -- Gap indicator constraint
    intro p _ r hr_real
    dsimp only [sol]
    by_cases h1 : π₂.Before p.1 r
    · by_cases h2 : π₂.Before r p.2
      · have hex : ∃ w : V₂, isDummy w = false ∧ π₂.Before p.1 w ∧ π₂.Before w p.2 :=
          ⟨r, hr_real, h1, h2⟩
        simp [h1, h2, hex]
      · simp only [h1, h2, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
        omega
    · simp only [h1, decide_false, Bool.toNat_false]
      cases decide (π₂.Before r p.2) <;> simp
  · -- Gap count constraint
    have hsum :
        (∑ p ∈ dummyPredPairs isDummy π_dm, (sol.g p.1 p.2).toNat) =
        ((dummyPredPairs isDummy π_dm).filter
          (fun p ↦ ∃ r : V₂, isDummy r = false ∧ π₂.Before p.1 r ∧ π₂.Before r p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [sol]
      by_cases h : ∃ r : V₂, isDummy r = false ∧ π₂.Before p.1 r ∧ π₂.Before r p.2 <;> simp [h]
    rw [hsum, ← gapCount_eq_dummy_indicator_add_card_separated isDummy π_dm π₂ hdum]
    exact hgaps
  · -- Objective equals `crossings G π₁ π₂`
    rw [crossings_eq_sum]
    unfold ilpObj
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [sol]
    by_cases huv : u = v
    · subst huv; simp [π₂.before_irrefl]
    · by_cases hbef : π₂.Before u v <;> simp [huv, hbef]

/-- **Exactness of Integer Linear Program 1 (`ilp:oscmkg`, `main.tex:292-316`)**: for any feasible
OSCM-kG instance with degree-1 dummy nodes and any sorted dummy ordering `π_dm` (from Lemma 1),
the minimum objective value over all repaired ILP feasible solutions equals `optOSCMKGaps`. -/
theorem ilp_exact_optOSCMKGaps (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁)
    (π_dm : PermList {v : V₂ // isDummy v = true})
    (hsort : IsDummySorted G isDummy hunit π₁ π_dm) (k : ℕ)
    (hfeas : HasFeasibleKGaps isDummy k) :
    (∀ sol : ILPAssignment V₂, IsRepairedILPFeasible isDummy π_dm k sol →
      optOSCMKGaps G isDummy π₁ k hfeas ≤ ilpObj G π₁ sol) ∧
    (∃ sol : ILPAssignment V₂, IsRepairedILPFeasible isDummy π_dm k sol ∧
      ilpObj G π₁ sol = optOSCMKGaps G isDummy π₁ k hfeas) := by
  constructor
  · intro sol hsol
    obtain ⟨π₂, _, _, hgaps, hcr⟩ := ilp_sound G isDummy π₁ π_dm k sol hsol
    rw [← hcr]
    exact optOSCMKGaps_le G isDummy π₁ k hfeas hgaps
  · obtain ⟨π_opt, hgaps_opt, hcr_opt⟩ := exists_optOSCMKGaps G isDummy π₁ k hfeas
    obtain ⟨π_s, hdm_s, _, hcr_s, hgap_s, _⟩ :=
      exists_sortedDummy_le G isDummy hunit π₁ π_opt π_dm hsort
    have hgaps_s : gapCount isDummy π_s ≤ k := by rw [hgap_s]; exact hgaps_opt
    obtain ⟨sol, hsol_feas, hsol_obj⟩ := ilp_complete G isDummy π₁ π_dm k π_s hdm_s hgaps_s
    refine ⟨sol, hsol_feas, le_antisymm ?_ ?_⟩
    · rw [hsol_obj, ← hcr_opt]
      exact hcr_s
    · rw [hsol_obj]
      exact optOSCMKGaps_le G isDummy π₁ k hfeas hgaps_s

end ILPFormulation

/-! ### Formalization-Note Counterexamples (`main.tex:194, 297, 300`) -/

section Counterexamples

/-- The literal ILP feasibility predicate as printed in `main.tex:295-300`, with the tautological
transitivity constraint `x_{ij} + x_{jk} + x_{ik} ≤ 3` (`main.tex:297`) and unguarded
`∑ g_{ij} ≤ k - 1` (`main.tex:300`). -/
def IsLiteralPaperILPFeasible {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (isDummy : V₂ → Bool) (π_dm : PermList {v : V₂ // isDummy v = true}) (k : ℕ)
    (sol : ILPAssignment V₂) : Prop :=
  (∀ u v : V₂, u ≠ v → (sol.x u v).toNat + (sol.x v u).toNat = 1) ∧
  (∀ u v w : V₂, u ≠ v → v ≠ w → u ≠ w →
    (sol.x u v).toNat + (sol.x v w).toNat + (sol.x u w).toNat ≤ 3) ∧
  (∀ p ∈ dummyPredPairs isDummy π_dm, sol.x p.1 p.2 = true) ∧
  (∀ p ∈ dummyPredPairs isDummy π_dm, ∀ r : V₂, isDummy r = false →
    ((sol.x p.1 r).toNat : ℤ) + ((sol.x r p.2).toNat : ℤ) - 1 ≤ ((sol.g p.1 p.2).toNat : ℤ)) ∧
  (((∑ p ∈ dummyPredPairs isDummy π_dm, (sol.g p.1 p.2).toNat : ℕ) : ℤ) ≤ (k : ℤ) - 1)

/-- **Formalization note (`main.tex:297`)**: the literal inequality `x_{ij} + x_{jk} + x_{ik} ≤ 3`
is trivially satisfied by every binary assignment and admits a directed 3-cycle whose objective
(`12`) is strictly smaller than the true optimum (`13`) on a simple 9×3 bipartite graph. -/
theorem literal_ilp_transitivity_counterexample :
    ∃ (G : TwoLayerGraph (Fin 9) (Fin 3)) (isDummy : Fin 3 → Bool) (π₁ : PermList (Fin 9))
      (π_dm : PermList {v : Fin 3 // isDummy v = true}) (sol : ILPAssignment (Fin 3)),
      G.IsSimple ∧ G.HasUnitDummyDegree isDummy ∧
      IsLiteralPaperILPFeasible isDummy π_dm 1 sol ∧
      ilpObj G π₁ sol = 12 ∧
      (∀ π₂ : PermList (Fin 3), 13 ≤ crossings G π₁ π₂) := by
  let G : TwoLayerGraph (Fin 9) (Fin 3) :=
    ⟨fun u v ↦
      if (v = 0 ∧ (u = 1 ∨ u = 5 ∨ u = 6)) ∨
         (v = 1 ∧ (u = 2 ∨ u = 3 ∨ u = 7)) ∨
         (v = 2 ∧ (u = 0 ∨ u = 4 ∨ u = 8)) then 1 else 0⟩
  let isDummy : Fin 3 → Bool := fun _ ↦ false
  let π₁ : PermList (Fin 9) := PermList.finRange 9
  let π_dm : PermList {v : Fin 3 // isDummy v = true} :=
    ⟨[], List.nodup_nil, fun v ↦ by exfalso; exact Bool.noConfusion v.2⟩
  let sol : ILPAssignment (Fin 3) :=
    { x := fun u v ↦ (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)
      g := fun _ _ ↦ false }
  have hN_empty : dummyPredPairs isDummy π_dm = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases (mem_dummyPredPairs_iff isDummy π_dm p).mp hp with ⟨hu, _, _⟩
    exact Bool.noConfusion hu
  refine ⟨G, isDummy, π₁, π_dm, sol, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [TwoLayerGraph.isSimple_iff]; intro u v; fin_cases u <;> fin_cases v <;> decide
  · rw [TwoLayerGraph.hasUnitDummyDegree_iff]; intro v hv; exact absurd hv (by simp [isDummy])
  · intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [sol]
  · intro u v w _ _ _
    cases sol.x u v <;> cases sol.x v w <;> cases sol.x u w <;> decide
  · intro p hp; rw [hN_empty] at hp; exact absurd hp (Finset.notMem_empty _)
  · intro p hp; rw [hN_empty] at hp; exact absurd hp (Finset.notMem_empty _)
  · rw [hN_empty]; simp
  · unfold ilpObj
    simp only [vertexPairCrossings_eq_sum, π₁, PermList.finRange_before_iff]
    decide
  · intro π₂
    have h01 : vertexPairCrossings G π₁ 0 1 = 4 := by
      rw [vertexPairCrossings_eq_sum]; simp only [π₁, PermList.finRange_before_iff]; decide
    have h10 : vertexPairCrossings G π₁ 1 0 = 5 := by
      rw [vertexPairCrossings_eq_sum]; simp only [π₁, PermList.finRange_before_iff]; decide
    have h12 : vertexPairCrossings G π₁ 1 2 = 4 := by
      rw [vertexPairCrossings_eq_sum]; simp only [π₁, PermList.finRange_before_iff]; decide
    have h21 : vertexPairCrossings G π₁ 2 1 = 5 := by
      rw [vertexPairCrossings_eq_sum]; simp only [π₁, PermList.finRange_before_iff]; decide
    have h20 : vertexPairCrossings G π₁ 2 0 = 4 := by
      rw [vertexPairCrossings_eq_sum]; simp only [π₁, PermList.finRange_before_iff]; decide
    have h02 : vertexPairCrossings G π₁ 0 2 = 5 := by
      rw [vertexPairCrossings_eq_sum]; simp only [π₁, PermList.finRange_before_iff]; decide
    rw [crossings_eq_sum, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, PermList.before_irrefl, ↓reduceIte, zero_add, add_zero,
      h01, h10, h12, h21, h20, h02]
    rcases π₂.before_trichotomous (u := 0) (v := 1) (by decide) with b01 | b10 <;>
      rcases π₂.before_trichotomous (u := 1) (v := 2) (by decide) with b12 | b21 <;>
      rcases π₂.before_trichotomous (u := 2) (v := 0) (by decide) with b20 | b02
    · exact absurd (π₂.before_trans (π₂.before_trans b01 b12) b20) (π₂.before_irrefl 0)
    · simp [b01, b12, b02, π₂.before_asymm b01, π₂.before_asymm b12, π₂.before_asymm b02]
    · simp [b01, b21, b20, π₂.before_asymm b01, π₂.before_asymm b21, π₂.before_asymm b20]
    · simp [b01, b21, b02, π₂.before_asymm b01, π₂.before_asymm b21, π₂.before_asymm b02]
    · simp [b10, b12, b20, π₂.before_asymm b10, π₂.before_asymm b12, π₂.before_asymm b20]
    · simp [b10, b12, b02, π₂.before_asymm b10, π₂.before_asymm b12, π₂.before_asymm b02]
    · simp [b10, b21, b20, π₂.before_asymm b10, π₂.before_asymm b21, π₂.before_asymm b20]
    · exact absurd (π₂.before_trans (π₂.before_trans b10 b02) b21) (π₂.before_irrefl 1)

/-- **Formalization note (`main.tex:300`)**: when `V₂^dm = ∅` and `k = 0`, the instance is
trivially feasible (`gapCount = 0 ≤ 0`), yet the literal ILP constraint `∑ g_{ij} ≤ k - 1` reduces
to `0 ≤ -1` and has no feasible assignment. -/
theorem literal_ilp_empty_dummy_zero_gaps_infeasible :
    ∃ (isDummy : Fin 1 → Bool) (π_dm : PermList {v : Fin 1 // isDummy v = true}),
      HasFeasibleKGaps isDummy 0 ∧
      ∀ sol : ILPAssignment (Fin 1), ¬IsLiteralPaperILPFeasible isDummy π_dm 0 sol := by
  let isDummy : Fin 1 → Bool := fun _ ↦ false
  let π_dm : PermList {v : Fin 1 // isDummy v = true} :=
    ⟨[], List.nodup_nil, fun v ↦ by exfalso; exact Bool.noConfusion v.2⟩
  refine ⟨isDummy, π_dm, ?_, ?_⟩
  · rw [hasFeasibleKGaps_iff]
    exact Or.inr (fun _ ↦ rfl)
  · intro sol hfeas
    have hcnt := hfeas.2.2.2.2
    have hN : dummyPredPairs isDummy π_dm = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases (mem_dummyPredPairs_iff isDummy π_dm p).mp hp with ⟨hu, _, _⟩
      exact Bool.noConfusion hu
    rw [hN] at hcnt
    simp at hcnt

/-- **Formalization note (`main.tex:194`)**: on the 5-vertex ordering `[r₀, d₁, r₂, d₃, r₄]`,
every gap interval contains either the leftmost dummy index (`1`) or the rightmost dummy index
(`3`) (matching the literal wording *"contains the leftmost or rightmost dummy nodes"* at
`main.tex:194`), yet the permutation is NOT a side-gap permutation (`IsSideGapPerm` fails, because
neither gap contains the leftmost or rightmost vertex of the layer). -/
theorem literal_sidegap_wording_differs_from_sidegap :
    ∃ (isDummy : Fin 5 → Bool) (π₂ : PermList (Fin 5)),
      (∀ l r, IsGapInterval (π₂.toList.map isDummy) l r →
        (l ≤ 1 ∧ 1 ≤ r) ∨ (l ≤ 3 ∧ 3 ≤ r)) ∧
      ¬IsSideGapPerm isDummy π₂ := by
  let isDummy : Fin 5 → Bool := fun v ↦ (v == 1) || (v == 3)
  let π₂ : PermList (Fin 5) := PermList.finRange 5
  refine ⟨isDummy, π₂, ?_, ?_⟩
  · intro l r hgap
    rcases (isGapInterval_iff _ l r).mp hgap with ⟨hlr, hr, hall, _, _⟩
    have hlen : (π₂.toList.map isDummy).length = 5 := by simp [π₂]
    have hl5 : l < 5 := by omega
    have hl_true : (π₂.toList.map isDummy)[l]'(by omega) = true := hall l (by omega) le_rfl hlr
    have hl_cases : l = 1 ∨ l = 3 := by
      have hmask : π₂.toList.map isDummy = [false, true, false, true, false] := by
        simp only [π₂, PermList.finRange_toList, isDummy]; decide
      have hl_true' : ([false, true, false, true, false] : List Bool)[l]'(by omega) = true := by
        simpa [hmask] using hl_true
      interval_cases l <;> simp at hl_true' ⊢
    rcases hl_cases with rfl | rfl
    · exact Or.inl ⟨le_rfl, hlr⟩
    · exact Or.inr ⟨le_rfl, hlr⟩
  · intro hsg
    have hno := (isSideGapMask_iff_no_false_true_false (π₂.toList.map isDummy)).mp
      ((isSideGapPerm_iff_mask isDummy π₂).mp hsg)
    have hmask : π₂.toList.map isDummy = [false, true, false, true, false] := by
      simp only [π₂, PermList.finRange_toList, isDummy]; decide
    rw [hmask] at hno
    exact hno 0 1 2 (by omega) (by omega) (by decide) ⟨rfl, rfl, rfl⟩

end Counterexamples

end Papers.arxiv_2502_20896
