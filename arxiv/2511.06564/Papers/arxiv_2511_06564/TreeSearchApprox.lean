module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06564.Levels
public import Papers.arxiv_2511_06564.SeparatorFPTAS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `(4 + ε)`-Approximation Algorithm for the Tree Search Problem (Section 3.1)

This module formalizes Section 3.1 (`main.tex:424-588`) of Michał Szyfelbein's *Approximating the
Average-Case Graph Search Problem with Non-Uniform Costs* (`arXiv:2511.06564`):

## Main definitions

* `treeSearchDelta`: `δ = ε / (4 + ε)`, satisfying `4 / (1 - δ) = 4 + ε`.
* `treeSearchOn`, `treeSearch`: Algorithm 1 (`createDecisionTree`, `main.tex:440-460`), recursively
  calling `separatorFPTASOn` with `α = 2` and `δ = ε / (4 + ε)`, building a partial decision tree
  on the separator, and grafting recursive solutions for each remaining component.
* `treeSearchFamily`: the laminar family of positive-weight candidate subtrees visited during
  Algorithm 1.
* `treeSearchWorkOn`, `treeSearchWork`: explicit operation count of Algorithm 1.

## Main results

* `treeSearch_up_trees`: **Lemma `up_trees`** (`main.tex:570-575`), bounding the double sum over
  visited subtrees `𝒯` and levels `k` by `∑_{k=0}^{w(T)} c(S_{⌊k/2⌋}^*)`.
* `treeSearch_approx_theorem`: **Section 3.1 Theorem** (`main.tex:433-435`), proving
  `c_T(D) ≤ (4 + ε) · OPT(T)` and the `O(n^4 / ε^2)` work bound (`≤ 25 · n^4 · ((4 + ε)/ε)^2` for
  all `ε > 0`, and `≤ 625 · n^4 / ε^2` for `0 < ε ≤ 1`).
* `treeSearch_nonvacuity_witness`: concrete non-degenerate instantiation on the 4-vertex path `P_4`
  with non-uniform costs and weights.
-/

public section

namespace Papers.arxiv_2511_06564

section TreeSearchAlgorithm

variable {V : Type*}

/-- Slack parameter `δ = ε / (4 + ε)` used by Algorithm 1 (`main.tex:447`). -/
noncomputable def treeSearchDelta (ε : ℝ) : ℝ :=
  ε / (4 + ε)

/-- For `ε > 0`, `treeSearchDelta ε` is positive. -/
theorem treeSearchDelta_pos {ε : ℝ} (hε : 0 < ε) : 0 < treeSearchDelta ε := by
  unfold treeSearchDelta
  positivity

/-- For `ε > 0`, `treeSearchDelta ε < 1`. -/
theorem treeSearchDelta_lt_one {ε : ℝ} (hε : 0 < ε) : treeSearchDelta ε < 1 := by
  unfold treeSearchDelta
  rw [div_lt_one (by linarith)]
  linarith

/-- Key algebraic identity `4 / (1 - δ) = 4 + ε` (`main.tex:577`). -/
theorem four_div_one_sub_treeSearchDelta {ε : ℝ} (hε : 0 < ε) :
    4 / (1 - treeSearchDelta ε) = 4 + ε := by
  unfold treeSearchDelta
  have h4ε : (4 + ε : ℝ) ≠ 0 := by linarith
  have h1m : (1 - ε / (4 + ε) : ℝ) ≠ 0 := by
    have hlt : ε / (4 + ε) < 1 := treeSearchDelta_lt_one hε
    linarith
  field_simp [h4ε, h1m]
  ring

/-- When `w(U) > 0` and `0 < δ < 1`, the bicriteria separator returned by `separatorFPTASOn` at
`α = 2` is nonempty (because every remaining component has weight at most `((1 + δ) / 2) · w(U) <
w(U)`). -/
theorem separatorFPTASOn_nonempty_of_pos [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hw : 0 < setWeight w U) :
    (separatorFPTASOn T hAcyc U hU c w 2 δ).Nonempty := by
  by_contra hempty
  have hEq : separatorFPTASOn T hAcyc U hU c w 2 δ = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hempty
  have hUmem : U ∈ componentsAfterDelete T U (separatorFPTASOn T hAcyc U hU c w 2 δ) := by
    rw [hEq, componentsAfterDelete_empty_of_connected hU]
    exact Finset.mem_singleton_self U
  have hbd := separatorFPTASOn_component_weight_le T hAcyc U hU c w (by norm_num : (0 : ℝ) < 2)
    hδ0 hUmem
  have hwPos : (0 : ℝ) < (setWeight w U : ℝ) := Nat.cast_pos.mpr hw
  nlinarith

/-- Helper separator lookup for an arbitrary subset `U'`: equals `separatorFPTASOn` with `α = 2`
and `δ = treeSearchDelta ε` when `U'` is connected, and `∅` otherwise. -/
noncomputable def treeSearchSep [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (c w : V → ℕ) (ε : ℝ) (U : Finset V) : Finset V := by
  classical
  exact if hU : IsConnectedSubset T U then
    separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε)
  else ∅

/-- On a connected subset `U`, `treeSearchSep` coincides with `separatorFPTASOn` at `α = 2`. -/
theorem treeSearchSep_of_connected [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (c w : V → ℕ) (ε : ℝ) {U : Finset V} (hU : IsConnectedSubset T U) :
    treeSearchSep T hAcyc c w ε U =
      separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε) := by
  classical
  simp [treeSearchSep, hU]

/-- **Algorithm 1 (`DecisionTree`, `main.tex:440-460`)** on a connected subtree `U` of an acyclic
graph `T`: terminates immediately with an arbitrary tree if `w(U) = 0`; otherwise computes the
bicriteria `2`-separator `S_U`, builds a partial decision tree on `S_U`, and recursively grafts
solutions on every component `H ∈ T[U \ S_U]`. -/
noncomputable def treeSearchOn [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε) :
    DecisionTreeOn T U :=
  if hw : 0 < setWeight w U then
    let S := separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε)
    have hSU : S ⊆ U := separatorFPTASOn_subset T hAcyc U hU c w 2 (treeSearchDelta ε)
    have hSne : S.Nonempty := separatorFPTASOn_nonempty_of_pos T hAcyc U hU c w
      (treeSearchDelta_pos hε) (treeSearchDelta_lt_one hε) hw
    let P := buildPartialOnSeparator T U hU S hSU
    P.graft fun H hH =>
      have hHcomp : H ∈ componentsAfterDelete T U S := by
        rwa [stopLeaves_buildPartialOnSeparator T U hU S hSU] at hH
      have _hlt : H.card < U.card :=
        card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hHcomp
      treeSearchOn T hAcyc H (isConnectedSubset_of_mem_componentsAfterDelete hHcomp) c w ε hε
  else
    arbitraryDecisionTreeOn T U hU
termination_by U.card

/-- Whole-tree **Algorithm 1 (`DecisionTree`, `main.tex:440-460`)**. -/
noncomputable def treeSearch [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε) : DecisionTree T :=
  treeSearchOn T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected) c w ε hε

/-- The finset of all positive-weight subtrees `𝒯` on which Algorithm 1 invokes
`separatorFPTASOn`. -/
noncomputable def treeSearchFamily [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε) :
    Finset (Finset V) :=
  if hw : 0 < setWeight w U then
    let S := separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε)
    have hSU : S ⊆ U := separatorFPTASOn_subset T hAcyc U hU c w 2 (treeSearchDelta ε)
    have hSne : S.Nonempty := separatorFPTASOn_nonempty_of_pos T hAcyc U hU c w
      (treeSearchDelta_pos hε) (treeSearchDelta_lt_one hε) hw
    insert U ((componentsAfterDelete T U S).attach.biUnion fun ⟨H, hH⟩ =>
      have _hlt : H.card < U.card :=
        card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH
      treeSearchFamily T hAcyc H (isConnectedSubset_of_mem_componentsAfterDelete hH) c w ε hε)
  else ∅
termination_by U.card

/-- Explicit operation count of Algorithm 1 on `U`: `|U|^2` on a zero-weight leaf, and
`separatorFPTASOnWork + |U|^2` (building the partial decision tree on `S_U`, `main.tex:429`) plus
recursive work on each component when `w(U) > 0`. -/
noncomputable def treeSearchWorkOn [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  if hw : 0 < setWeight w U then
    let S := separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε)
    have hSU : S ⊆ U := separatorFPTASOn_subset T hAcyc U hU c w 2 (treeSearchDelta ε)
    have hSne : S.Nonempty := separatorFPTASOn_nonempty_of_pos T hAcyc U hU c w
      (treeSearchDelta_pos hε) (treeSearchDelta_lt_one hε) hw
    separatorFPTASOnWork T hAcyc U hU w (treeSearchDelta ε) + U.card ^ 2 +
      ∑ H ∈ (componentsAfterDelete T U S).attach,
        have _hlt : H.1.card < U.card :=
          card_lt_of_mem_componentsAfterDelete_nonempty
            ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ H.2
        treeSearchWorkOn T hAcyc H.1 (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε
  else U.card ^ 2
termination_by U.card

/-- Whole-tree operation count of Algorithm 1 (`main.tex:434, 587`). -/
noncomputable def treeSearchWork [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  treeSearchWorkOn T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected) c w ε hε

/-- Every subtree in `treeSearchFamily` is a connected, positive-weight subset of `U`. -/
theorem mem_treeSearchFamily_spec [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε)
    {U' : Finset V} (hU' : U' ∈ treeSearchFamily T hAcyc U hU c w ε hε) :
    U' ⊆ U ∧ IsConnectedSubset T U' ∧ 0 < setWeight w U' := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [treeSearchFamily] at hU'
    by_cases hw : 0 < setWeight w U
    · simp only [hw, ↓reduceDIte, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Subtype.exists] at hU'
      rcases hU' with rfl | ⟨H, hH, hU'H⟩
      · exact ⟨Finset.Subset.refl U', hU, hw⟩
      · let S := separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε)
        have hSU : S ⊆ U := separatorFPTASOn_subset T hAcyc U hU c w 2 (treeSearchDelta ε)
        have hSne : S.Nonempty := separatorFPTASOn_nonempty_of_pos T hAcyc U hU c w
          (treeSearchDelta_pos hε) (treeSearchDelta_lt_one hε) hw
        have hlt : H.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH
        obtain ⟨hsub, hconn, hpos⟩ := ih H.card hlt H
          (isConnectedSubset_of_mem_componentsAfterDelete hH) hU'H rfl
        exact ⟨hsub.trans (subset_of_mem_componentsAfterDelete hH), hconn, hpos⟩
    · rw [dite_eq_right_of_eq_false (eq_false hw)] at hU'
      exact absurd hU' (Finset.notMem_empty _)

/-- Laminarity of `treeSearchFamily`: any two distinct overlapping subtrees visited by Algorithm 1
satisfy that one lies inside a component of the other after removing its bicriteria separator. -/
theorem treeSearchFamily_laminar [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε)
    {U₁ U₂ : Finset V}
    (hU₁ : U₁ ∈ treeSearchFamily T hAcyc U hU c w ε hε)
    (hU₂ : U₂ ∈ treeSearchFamily T hAcyc U hU c w ε hε)
    (hne : U₁ ≠ U₂) (hOverlap : ¬Disjoint U₁ U₂) :
    (∃ H ∈ componentsAfterDelete T U₁ (treeSearchSep T hAcyc c w ε U₁), U₂ ⊆ H) ∨
    (∃ H ∈ componentsAfterDelete T U₂ (treeSearchSep T hAcyc c w ε U₂), U₁ ⊆ H) := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [treeSearchFamily] at hU₁ hU₂
    by_cases hw : 0 < setWeight w U
    · let S := separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε)
      have hSU : S ⊆ U := separatorFPTASOn_subset T hAcyc U hU c w 2 (treeSearchDelta ε)
      have hSne : S.Nonempty := separatorFPTASOn_nonempty_of_pos T hAcyc U hU c w
        (treeSearchDelta_pos hε) (treeSearchDelta_lt_one hε) hw
      simp only [hw, ↓reduceDIte, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Subtype.exists] at hU₁ hU₂
      rcases hU₁ with rfl | ⟨H₁, hH₁, hU₁H₁⟩
      · rcases hU₂ with rfl | ⟨H₂, hH₂, hU₂H₂⟩
        · exact absurd rfl hne
        · left
          refine ⟨H₂, ?_, (mem_treeSearchFamily_spec T hAcyc H₂
            (isConnectedSubset_of_mem_componentsAfterDelete hH₂) c w ε hε hU₂H₂).1⟩
          rwa [treeSearchSep_of_connected T hAcyc c w ε hU]
      · rcases hU₂ with rfl | ⟨H₂, hH₂, hU₂H₂⟩
        · right
          refine ⟨H₁, ?_, (mem_treeSearchFamily_spec T hAcyc H₁
            (isConnectedSubset_of_mem_componentsAfterDelete hH₁) c w ε hε hU₁H₁).1⟩
          rwa [treeSearchSep_of_connected T hAcyc c w ε hU]
        · have hsub₁ := (mem_treeSearchFamily_spec T hAcyc H₁
            (isConnectedSubset_of_mem_componentsAfterDelete hH₁) c w ε hε hU₁H₁).1
          have hsub₂ := (mem_treeSearchFamily_spec T hAcyc H₂
            (isConnectedSubset_of_mem_componentsAfterDelete hH₂) c w ε hε hU₂H₂).1
          have hEq : H₁ = H₂ := by
            by_contra hneH
            exact hOverlap (Disjoint.mono hsub₁ hsub₂
              (pairwiseDisjoint_componentsAfterDelete T U S hH₁ hH₂ hneH))
          subst hEq
          have hlt : H₁.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
            ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH₁
          exact ih H₁.card hlt H₁ (isConnectedSubset_of_mem_componentsAfterDelete hH₁)
            hU₁H₁ hU₂H₂ rfl
    · rw [dite_eq_right_of_eq_false (eq_false hw)] at hU₁
      exact absurd hU₁ (Finset.notMem_empty _)

/-- Cost upper bound for Algorithm 1 in terms of the visited subtrees (`main.tex:579`):
`c_U(D) ≤ ∑_{𝒯 ∈ family} w(𝒯) · c(S_𝒯)`. -/
theorem treeSearchOn_costOn_le [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε) :
    (treeSearchOn T hAcyc U hU c w ε hε).costOn c w ≤
      ∑ U' ∈ treeSearchFamily T hAcyc U hU c w ε hε,
        setWeight w U' * setCost c (treeSearchSep T hAcyc c w ε U') := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [treeSearchOn, treeSearchFamily]
    by_cases hw : 0 < setWeight w U
    · simp only [hw, ↓reduceDIte]
      let S := separatorFPTASOn T hAcyc U hU c w 2 (treeSearchDelta ε)
      have hSU : S ⊆ U := separatorFPTASOn_subset T hAcyc U hU c w 2 (treeSearchDelta ε)
      have hSne : S.Nonempty := separatorFPTASOn_nonempty_of_pos T hAcyc U hU c w
        (treeSearchDelta_pos hε) (treeSearchDelta_lt_one hε) hw
      let P := buildPartialOnSeparator T U hU S hSU
      have hq : P.queriedSet = S := queriedSet_buildPartialOnSeparator T U hU S hSU
      have hs : P.stopLeaves = componentsAfterDelete T U S :=
        stopLeaves_buildPartialOnSeparator T U hU S hSU
      have hgraft := P.graft_costOn_le c w (fun H hH =>
        have hHcomp : H ∈ componentsAfterDelete T U S := by rwa [hs] at hH
        treeSearchOn T hAcyc H (isConnectedSubset_of_mem_componentsAfterDelete hHcomp) c w ε hε)
      rw [hq] at hgraft
      have hRecSum :
          (∑ H ∈ P.stopLeaves.attach,
            (treeSearchOn T hAcyc H.1
              (isConnectedSubset_of_mem_componentsAfterDelete
                (Eq.mp (congrArg (H.1 ∈ ·) hs) H.2))
              c w ε hε).costOn c w) ≤
          ∑ H ∈ (componentsAfterDelete T U S).attach,
            ∑ U' ∈ treeSearchFamily T hAcyc H.1
              (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε,
              setWeight w U' * setCost c (treeSearchSep T hAcyc c w ε U') := by
        let g : Finset V → ℕ := fun H =>
          if hH : H ∈ componentsAfterDelete T U S then
            (treeSearchOn T hAcyc H
              (isConnectedSubset_of_mem_componentsAfterDelete hH) c w ε hε).costOn c w
          else 0
        have hLHS : (∑ H ∈ P.stopLeaves.attach,
            (treeSearchOn T hAcyc H.1
              (isConnectedSubset_of_mem_componentsAfterDelete
                (Eq.mp (congrArg (H.1 ∈ ·) hs) H.2))
              c w ε hε).costOn c w) = ∑ H ∈ componentsAfterDelete T U S, g H := by
          have h1 : (∑ H ∈ P.stopLeaves.attach,
              (treeSearchOn T hAcyc H.1
                (isConnectedSubset_of_mem_componentsAfterDelete
                  (Eq.mp (congrArg (H.1 ∈ ·) hs) H.2))
                c w ε hε).costOn c w) = ∑ H ∈ P.stopLeaves.attach, g H.1 := by
            apply Finset.sum_congr rfl
            intro H _
            rcases H with ⟨Hval, hH2⟩
            have hHcomp : Hval ∈ componentsAfterDelete T U S := by rwa [hs] at hH2
            simp [g, hHcomp]
          rw [h1, Finset.sum_attach P.stopLeaves g, hs]
        rw [hLHS, ← Finset.sum_attach (componentsAfterDelete T U S) g]
        apply Finset.sum_le_sum
        intro H _
        simp only [g, H.2, ↓reduceDIte]
        have hlt : H.1.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ H.2
        exact ih H.1.card hlt H.1 (isConnectedSubset_of_mem_componentsAfterDelete H.2) rfl
      have hUnotMem : U ∉ (componentsAfterDelete T U S).attach.biUnion (fun H =>
          treeSearchFamily T hAcyc H.1
            (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε) := by
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, not_exists]
        intro H hH hUinH
        have hUsubH := (mem_treeSearchFamily_spec T hAcyc H
          (isConnectedSubset_of_mem_componentsAfterDelete hH) c w ε hε hUinH).1
        have hlt := card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH
        have hle := Finset.card_le_card hUsubH
        omega
      have hDisjFam : ((componentsAfterDelete T U S).attach :
          Set {H // H ∈ componentsAfterDelete T U S}).PairwiseDisjoint
          (fun H => treeSearchFamily T hAcyc H.1
            (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε) := by
        intro H₁ _ H₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro U' hU'₁ hU'₂
        obtain ⟨hsub₁, hconn₁, _⟩ := mem_treeSearchFamily_spec T hAcyc H₁.1
          (isConnectedSubset_of_mem_componentsAfterDelete H₁.2) c w ε hε hU'₁
        obtain ⟨hsub₂, _, _⟩ := mem_treeSearchFamily_spec T hAcyc H₂.1
          (isConnectedSubset_of_mem_componentsAfterDelete H₂.2) c w ε hε hU'₂
        obtain ⟨v, hv⟩ := hconn₁.nonempty
        have hne' : H₁.1 ≠ H₂.1 := fun h => hne (Subtype.ext h)
        exact Finset.disjoint_left.mp
          (pairwiseDisjoint_componentsAfterDelete T U S H₁.2 H₂.2 hne') (hsub₁ hv) (hsub₂ hv)
      rw [Finset.sum_insert hUnotMem, Finset.sum_biUnion hDisjFam,
        treeSearchSep_of_connected T hAcyc c w ε hU]
      exact hgraft.trans (Nat.add_le_add_left hRecSum _)
    · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]
      have hw0 : setWeight w U = 0 := Nat.eq_zero_of_not_pos hw
      rw [DecisionTreeOn.costOn_eq_zero_of_weight_zero c w _ hw0]
      exact Nat.zero_le _

/-- **Lemma `up_trees` (`main.tex:570-575`)**:
summing over all visited subtrees `𝒯 ∈ treeSearchFamily` and integer levels
`k ∈ [⌊((1 + δ) / 2) · w(𝒯)⌋ + 1, w(𝒯)]`, the active subtrees at each fixed level `k` are
pairwise disjoint, so the double sum is bounded by `∑_{k = 0}^{w(T)} c(S_{⌊k/2⌋}^*)`. -/
theorem treeSearch_up_trees [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) (D : DecisionTree T) (ε : ℝ) (hε : 0 < ε) :
    ∑ U' ∈ treeSearchFamily T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected)
        c w ε hε,
      ∑ k ∈ Finset.Icc (⌊((1 + treeSearchDelta ε) / 2) * (setWeight w U' : ℝ)⌋₊ + 1)
          (setWeight w U'),
        setCost c (levelSeparator D w (k / 2) ∩ U') ≤
      ∑ k ∈ Finset.range (totalWeight w + 1), setCost c (levelSeparator D w (k / 2)) := by
  let F := treeSearchFamily T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected)
    c w ε hε
  let δ := treeSearchDelta ε
  have hδ0 : 0 < δ := treeSearchDelta_pos hε
  let lo : Finset V → ℕ := fun U' => ⌊((1 + δ) / 2) * (setWeight w U' : ℝ)⌋₊ + 1
  -- Rewrite the LHS by pushing the inner sum over `Finset.range (totalWeight w + 1)`
  have hSwap :
      (∑ U' ∈ F, ∑ k ∈ Finset.Icc (lo U') (setWeight w U'),
        setCost c (levelSeparator D w (k / 2) ∩ U')) =
      ∑ k ∈ Finset.range (totalWeight w + 1),
        ∑ U' ∈ F.filter (fun U' => lo U' ≤ k ∧ k ≤ setWeight w U'),
          setCost c (levelSeparator D w (k / 2) ∩ U') := by
    have hInner : ∀ U' ∈ F,
        (∑ k ∈ Finset.Icc (lo U') (setWeight w U'),
          setCost c (levelSeparator D w (k / 2) ∩ U')) =
        ∑ k ∈ Finset.range (totalWeight w + 1),
          if lo U' ≤ k ∧ k ≤ setWeight w U' then
            setCost c (levelSeparator D w (k / 2) ∩ U')
          else 0 := by
      intro U' _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        have hle : setWeight w U' ≤ totalWeight w := setWeight_le_totalWeight w U'
        omega
      · intro _ _
        rfl
    rw [Finset.sum_congr rfl hInner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_filter]
  rw [hSwap]
  apply Finset.sum_le_sum
  intro k _
  let Ak := F.filter (fun U' => lo U' ≤ k ∧ k ≤ setWeight w U')
  -- Subtrees active at level `k` are pairwise disjoint
  have hDisjAk : (Ak : Set (Finset V)).PairwiseDisjoint
      (fun U' => levelSeparator D w (k / 2) ∩ U') := by
    intro U₁ hU₁ U₂ hU₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hU₁ hU₂
    have hDisjU : Disjoint U₁ U₂ := by
      by_contra hOverlap
      rcases treeSearchFamily_laminar T hT.isAcyclic Finset.univ
          (isConnectedSubset_univ hT.connected) c w ε hε hU₁.1 hU₂.1 hne hOverlap with
          ⟨H, hH, hU₂H⟩ | ⟨H, hH, hU₁H⟩
      · have hconn₁ := (mem_treeSearchFamily_spec T hT.isAcyclic Finset.univ
          (isConnectedSubset_univ hT.connected) c w ε hε hU₁.1).2.1
        rw [treeSearchSep_of_connected T hT.isAcyclic c w ε hconn₁] at hH
        have hHbd := separatorFPTASOn_component_weight_le T hT.isAcyclic U₁ hconn₁ c w
          (by norm_num : (0 : ℝ) < 2) hδ0 hH
        have hU₂leH : (setWeight w U₂ : ℝ) ≤ (setWeight w H : ℝ) :=
          Nat.cast_le.mpr (setWeight_mono w hU₂H)
        have hloLt : ((1 + δ) / 2) * (setWeight w U₁ : ℝ) < (lo U₁ : ℝ) := by
          dsimp only [lo]
          push_cast
          exact Nat.lt_floor_add_one _
        have hloLeK : (lo U₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hU₁.2.1
        have hkLeU₂ : (k : ℝ) ≤ (setWeight w U₂ : ℝ) := Nat.cast_le.mpr hU₂.2.2
        linarith
      · have hconn₂ := (mem_treeSearchFamily_spec T hT.isAcyclic Finset.univ
          (isConnectedSubset_univ hT.connected) c w ε hε hU₂.1).2.1
        rw [treeSearchSep_of_connected T hT.isAcyclic c w ε hconn₂] at hH
        have hHbd := separatorFPTASOn_component_weight_le T hT.isAcyclic U₂ hconn₂ c w
          (by norm_num : (0 : ℝ) < 2) hδ0 hH
        have hU₁leH : (setWeight w U₁ : ℝ) ≤ (setWeight w H : ℝ) :=
          Nat.cast_le.mpr (setWeight_mono w hU₁H)
        have hloLt : ((1 + δ) / 2) * (setWeight w U₂ : ℝ) < (lo U₂ : ℝ) := by
          dsimp only [lo]
          push_cast
          exact Nat.lt_floor_add_one _
        have hloLeK : (lo U₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hU₂.2.1
        have hkLeU₁ : (k : ℝ) ≤ (setWeight w U₁ : ℝ) := Nat.cast_le.mpr hU₁.2.2
        linarith
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjU
  rw [← setCost_biUnion c hDisjAk]
  apply setCost_mono c
  intro v hv
  rw [Finset.mem_biUnion] at hv
  obtain ⟨U', _, hvU'⟩ := hv
  exact (Finset.mem_inter.mp hvU').1

/-- Work bound on any connected subtree `U`:
`treeSearchWorkOn ≤ 25 · |U|^4 / δ^2`. -/
theorem treeSearchWorkOn_le [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (ε : ℝ) (hε : 0 < ε) :
    (treeSearchWorkOn T hAcyc U hU c w ε hε : ℝ) ≤
      25 * (U.card : ℝ) ^ 4 / (treeSearchDelta ε) ^ 2 := by
  let δ := treeSearchDelta ε
  have hδ0 : 0 < δ := treeSearchDelta_pos hε
  have hδ1 : δ < 1 := treeSearchDelta_lt_one hε
  have hδsq_le : δ ^ 2 ≤ 1 := by nlinarith
  have hδsq_pos : 0 < δ ^ 2 := by positivity
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [treeSearchWorkOn]
    have hcard1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr hU.nonempty.card_pos
    by_cases hw : 0 < setWeight w U
    · simp only [hw, ↓reduceDIte, Nat.cast_add, Nat.cast_pow, Nat.cast_sum]
      let S := separatorFPTASOn T hAcyc U hU c w 2 δ
      have hSU : S ⊆ U := separatorFPTASOn_subset T hAcyc U hU c w 2 δ
      have hSne : S.Nonempty := separatorFPTASOn_nonempty_of_pos T hAcyc U hU c w hδ0 hδ1 hw
      have hFptas : (separatorFPTASOnWork T hAcyc U hU w δ : ℝ) ≤
          24 * (U.card : ℝ) ^ 3 / δ ^ 2 :=
        separatorFPTASOnWork_le_cubic T hAcyc U hU w hδ0 hδ1.le
      have hQuad : (U.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 3 / δ ^ 2 := by
        rw [le_div_iff₀ hδsq_pos]
        have h1 : (U.card : ℝ) ^ 2 * δ ^ 2 ≤ (U.card : ℝ) ^ 2 * 1 := by nlinarith
        have h2 : (U.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 3 := by nlinarith
        linarith
      have hRec :
          (∑ H ∈ (componentsAfterDelete T U S).attach,
            (treeSearchWorkOn T hAcyc H.1
              (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε : ℝ)) ≤
          25 * ((U.card : ℝ) - 1) * (U.card : ℝ) ^ 3 / δ ^ 2 := by
        have hEach : ∀ H ∈ (componentsAfterDelete T U S).attach,
            (treeSearchWorkOn T hAcyc H.1
              (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε : ℝ) ≤
            (H.1.card : ℝ) * (25 * (U.card : ℝ) ^ 3 / δ ^ 2) := by
          intro H _
          have hlt : H.1.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
            ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ H.2
          have hih := ih H.1.card hlt H.1 (isConnectedSubset_of_mem_componentsAfterDelete H.2) rfl
          have hHleU : (H.1.card : ℝ) ≤ (U.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (subset_of_mem_componentsAfterDelete H.2))
          have hH3 : (H.1.card : ℝ) ^ 3 ≤ (U.card : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hHleU 3
          have hH4 : (H.1.card : ℝ) ^ 4 ≤ (H.1.card : ℝ) * (U.card : ℝ) ^ 3 := by
            have : (H.1.card : ℝ) ^ 4 = (H.1.card : ℝ) * (H.1.card : ℝ) ^ 3 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hH3 (Nat.cast_nonneg _)
          calc (treeSearchWorkOn T hAcyc H.1
                (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε : ℝ)
              ≤ 25 * (H.1.card : ℝ) ^ 4 / δ ^ 2 := hih
            _ ≤ 25 * ((H.1.card : ℝ) * (U.card : ℝ) ^ 3) / δ ^ 2 := by gcongr
            _ = (H.1.card : ℝ) * (25 * (U.card : ℝ) ^ 3 / δ ^ 2) := by ring
        have hSumCardNat :
            (∑ H ∈ (componentsAfterDelete T U S).attach, H.1.card) ≤ U.card - 1 := by
          have h1 : (∑ H ∈ (componentsAfterDelete T U S).attach, H.1.card) =
              ∑ H ∈ componentsAfterDelete T U S, H.card :=
            Finset.sum_attach (componentsAfterDelete T U S) Finset.card
          have h2 : (∑ H ∈ componentsAfterDelete T U S, H.card) =
              ((componentsAfterDelete T U S).biUnion id).card :=
            (Finset.card_biUnion (pairwiseDisjoint_componentsAfterDelete T U S)).symm
          rw [h1, h2, biUnion_componentsAfterDelete T U S, Finset.card_sdiff,
            Finset.inter_eq_left.mpr hSU]
          have hScard : 1 ≤ S.card := hSne.card_pos
          omega
        have hSumCard :
            (∑ H ∈ (componentsAfterDelete T U S).attach, (H.1.card : ℝ)) ≤ (U.card : ℝ) - 1 := by
          have hcast : ((∑ H ∈ (componentsAfterDelete T U S).attach, H.1.card : ℕ) : ℝ) ≤
              ((U.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hSumCardNat
          rw [Nat.cast_sum, Nat.cast_sub hU.nonempty.card_pos, Nat.cast_one] at hcast
          exact hcast
        calc (∑ H ∈ (componentsAfterDelete T U S).attach,
              (treeSearchWorkOn T hAcyc H.1
                (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε : ℝ))
            ≤ ∑ H ∈ (componentsAfterDelete T U S).attach,
                (H.1.card : ℝ) * (25 * (U.card : ℝ) ^ 3 / δ ^ 2) := Finset.sum_le_sum hEach
          _ = (∑ H ∈ (componentsAfterDelete T U S).attach, (H.1.card : ℝ)) *
                (25 * (U.card : ℝ) ^ 3 / δ ^ 2) := (Finset.sum_mul ..).symm
          _ ≤ ((U.card : ℝ) - 1) * (25 * (U.card : ℝ) ^ 3 / δ ^ 2) := by gcongr
          _ = 25 * ((U.card : ℝ) - 1) * (U.card : ℝ) ^ 3 / δ ^ 2 := by ring
      have hTot :
          24 * (U.card : ℝ) ^ 3 / δ ^ 2 + (U.card : ℝ) ^ 3 / δ ^ 2 +
            25 * ((U.card : ℝ) - 1) * (U.card : ℝ) ^ 3 / δ ^ 2 =
          25 * (U.card : ℝ) ^ 4 / δ ^ 2 := by
        ring
      rw [← hN]
      change (separatorFPTASOnWork T hAcyc U hU w δ : ℝ) + (U.card : ℝ) ^ 2 +
          ∑ H ∈ (componentsAfterDelete T U S).attach,
            (treeSearchWorkOn T hAcyc H.1
              (isConnectedSubset_of_mem_componentsAfterDelete H.2) c w ε hε : ℝ) ≤
        25 * (U.card : ℝ) ^ 4 / δ ^ 2
      linarith
    · rw [dite_eq_right_of_eq_false (eq_false hw), ← hN]
      push_cast
      change (U.card : ℝ) ^ 2 ≤ 25 * (U.card : ℝ) ^ 4 / δ ^ 2
      rw [le_div_iff₀ hδsq_pos]
      have h1 : (U.card : ℝ) ^ 2 * δ ^ 2 ≤ (U.card : ℝ) ^ 2 * 1 := by nlinarith
      have h2 : (U.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 4 := by
        have hsq : (1 : ℝ) ≤ (U.card : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((U.card : ℝ))]
      have h3 : (0 : ℝ) ≤ (U.card : ℝ) ^ 4 := by positivity
      linarith

/-- **Section 3.1 Main Theorem (`main.tex:433-435`)**:
For any finite tree `T`, vertex costs `c`, vertex weights `w`, and `ε > 0`, Algorithm 1
(`treeSearch`) computes a decision tree `D` satisfying:
1. `(cost T c w D : ℝ) ≤ (4 + ε) * (optCost T c w : ℝ)`, and
2. `(treeSearchWork T hT c w ε hε : ℝ) ≤ 25 * (Fintype.card V : ℝ) ^ 4 * ((4 + ε) / ε) ^ 2`
   (which is `O(n^4 / ε^2)`; see `treeSearchWork_le_quartic` for `0 < ε ≤ 1`). -/
theorem treeSearch_approx_theorem [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) {ε : ℝ} (hε : 0 < ε) :
    (cost T c w (treeSearch T hT c w ε hε) : ℝ) ≤ (4 + ε) * (optCost T c w : ℝ) ∧
    (treeSearchWork T hT c w ε hε : ℝ) ≤
      25 * (Fintype.card V : ℝ) ^ 4 * ((4 + ε) / ε) ^ 2 := by
  let δ := treeSearchDelta ε
  have hδ0 : 0 < δ := treeSearchDelta_pos hε
  have hδ1 : δ < 1 := treeSearchDelta_lt_one hε
  have h1mδ : 0 < 1 - δ := by linarith
  refine ⟨?_, ?_⟩
  · -- Approximation ratio `(4 + ε)`
    obtain ⟨Dopt, hDopt⟩ := exists_optDecisionTree (G := T) hT.connected c w
    let F := treeSearchFamily T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected)
      c w ε hε
    have hCostLe : (cost T c w (treeSearch T hT c w ε hε) : ℝ) ≤
        ∑ U' ∈ F,
          (setWeight w U' : ℝ) * (setCost c (treeSearchSep T hT.isAcyclic c w ε U') : ℝ) := by
      have hnat := treeSearchOn_costOn_le T hT.isAcyclic Finset.univ
        (isConnectedSubset_univ hT.connected) c w ε hε
      have hcast : ((treeSearchOn T hT.isAcyclic Finset.univ
          (isConnectedSubset_univ hT.connected) c w ε hε).costOn c w : ℝ) ≤
          ((∑ U' ∈ F,
            setWeight w U' * setCost c (treeSearchSep T hT.isAcyclic c w ε U') : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [treeSearch, cost_eq_costOn, Nat.cast_sum, Nat.cast_mul] using hcast
    have hEachTerm : ∀ U' ∈ F,
        (setWeight w U' : ℝ) * (setCost c (treeSearchSep T hT.isAcyclic c w ε U') : ℝ) ≤
        (2 / (1 - δ)) *
          ∑ k ∈ Finset.Icc (⌊((1 + δ) / 2) * (setWeight w U' : ℝ)⌋₊ + 1) (setWeight w U'),
            (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) := by
      intro U' hU'
      have hconn := (mem_treeSearchFamily_spec T hT.isAcyclic Finset.univ
        (isConnectedSubset_univ hT.connected) c w ε hε hU').2.1
      rw [treeSearchSep_of_connected T hT.isAcyclic c w ε hconn]
      let Sstar := levelSeparator Dopt w (setWeight w U' / 2) ∩ U'
      have hAlphaStar : IsAlphaSeparatorOn T U' w 2 Sstar := by
        rw [isAlphaSeparatorOn_iff]
        refine ⟨Finset.inter_subset_right, fun H hH => ?_⟩
        have hnat := levelSeparator_inter_component_weight_le Dopt w (setWeight w U' / 2) U' hH
        have hdiv : ((setWeight w U' / 2 : ℕ) : ℝ) ≤ (setWeight w U' : ℝ) / 2 := by
          have : 2 * (setWeight w U' / 2) ≤ setWeight w U' := Nat.mul_div_le _ 2
          have hcast : (2 : ℝ) * ((setWeight w U' / 2 : ℕ) : ℝ) ≤ (setWeight w U' : ℝ) := by
            exact_mod_cast this
          linarith
        exact (Nat.cast_le.mpr hnat).trans hdiv
      have hFptasCost :
          (setCost c (separatorFPTASOn T hT.isAcyclic U' hconn c w 2 δ) : ℝ) ≤
          (setCost c Sstar : ℝ) :=
        Nat.cast_le.mpr (separatorFPTASOn_cost_le T hT.isAcyclic U' hconn c w
          (by norm_num : (0 : ℝ) < 2) hδ0 hAlphaStar)
      have hβ0 : (0 : ℝ) ≤ (1 - δ) / 2 := by linarith
      have hβ1 : (1 - δ) / 2 ≤ 1 := by linarith
      have hSplit := splitting_bound_real Dopt c w U' hβ0 hβ1
      have h1mβ : 1 - (1 - δ) / 2 = (1 + δ) / 2 := by ring
      rw [h1mβ] at hSplit
      have h2div : 0 < (2 / (1 - δ) : ℝ) := by positivity
      calc (setWeight w U' : ℝ) *
            (setCost c (separatorFPTASOn T hT.isAcyclic U' hconn c w 2 δ) : ℝ)
          ≤ (setWeight w U' : ℝ) * (setCost c Sstar : ℝ) :=
            mul_le_mul_of_nonneg_left hFptasCost (Nat.cast_nonneg _)
        _ = (2 / (1 - δ)) * (((1 - δ) / 2) * (setWeight w U' : ℝ) * (setCost c Sstar : ℝ)) := by
            field_simp [h1mδ.ne']
        _ ≤ (2 / (1 - δ)) *
              ∑ k ∈ Finset.Icc (⌊((1 + δ) / 2) * (setWeight w U' : ℝ)⌋₊ + 1) (setWeight w U'),
                (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) :=
            mul_le_mul_of_nonneg_left hSplit h2div.le
    have hUpTrees :
        (∑ U' ∈ F, ∑ k ∈ Finset.Icc (⌊((1 + δ) / 2) * (setWeight w U' : ℝ)⌋₊ + 1) (setWeight w U'),
          (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ)) ≤
        ∑ k ∈ Finset.range (totalWeight w + 1),
          (setCost c (levelSeparator Dopt w (k / 2)) : ℝ) := by
      have hnat := treeSearch_up_trees T hT c w Dopt ε hε
      have hcast : ((∑ U' ∈ F,
          ∑ k ∈ Finset.Icc (⌊((1 + δ) / 2) * (setWeight w U' : ℝ)⌋₊ + 1) (setWeight w U'),
            setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℕ) : ℝ) ≤
          ((∑ k ∈ Finset.range (totalWeight w + 1),
            setCost c (levelSeparator Dopt w (k / 2)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_sum] using hcast
    have hLbOpt :
        (∑ k ∈ Finset.range (totalWeight w + 1), (setCost c (levelSeparator Dopt w (k / 2)) : ℝ)) ≤
        2 * (optCost T c w : ℝ) := by
      have hnat := sum_levelSeparator_half_le_two_mul_optCost c w hDopt
      have hcast : ((∑ k ∈ Finset.range (totalWeight w + 1),
          setCost c (levelSeparator Dopt w (k / 2)) : ℕ) : ℝ) ≤
          ((2 * optCost T c w : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast
    have h2div_nn : 0 ≤ (2 / (1 - δ) : ℝ) := by positivity
    calc (cost T c w (treeSearch T hT c w ε hε) : ℝ)
        ≤ ∑ U' ∈ F, (setWeight w U' : ℝ) *
            (setCost c (treeSearchSep T hT.isAcyclic c w ε U') : ℝ) := hCostLe
      _ ≤ ∑ U' ∈ F, (2 / (1 - δ)) *
            ∑ k ∈ Finset.Icc (⌊((1 + δ) / 2) * (setWeight w U' : ℝ)⌋₊ + 1) (setWeight w U'),
              (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) :=
          Finset.sum_le_sum hEachTerm
      _ = (2 / (1 - δ)) *
            ∑ U' ∈ F, ∑ k ∈ Finset.Icc (⌊((1 + δ) / 2) * (setWeight w U' : ℝ)⌋₊ + 1)
              (setWeight w U'), (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ (2 / (1 - δ)) *
            ∑ k ∈ Finset.range (totalWeight w + 1),
              (setCost c (levelSeparator Dopt w (k / 2)) : ℝ) :=
          mul_le_mul_of_nonneg_left hUpTrees h2div_nn
      _ ≤ (2 / (1 - δ)) * (2 * (optCost T c w : ℝ)) :=
          mul_le_mul_of_nonneg_left hLbOpt h2div_nn
      _ = (4 / (1 - δ)) * (optCost T c w : ℝ) := by ring
      _ = (4 + ε) * (optCost T c w : ℝ) := by rw [four_div_one_sub_treeSearchDelta hε]
  · -- Work bound `≤ 25 · n^4 · ((4 + ε) / ε)^2`
    have hW := treeSearchWorkOn_le T hT.isAcyclic Finset.univ
      (isConnectedSubset_univ hT.connected) c w ε hε
    have hInv : (1 : ℝ) / δ = (4 + ε) / ε := by
      dsimp only [δ, treeSearchDelta]
      rw [one_div_div]
    calc (treeSearchWork T hT c w ε hε : ℝ)
        ≤ 25 * ((Finset.univ : Finset V).card : ℝ) ^ 4 / δ ^ 2 := hW
      _ = 25 * (Fintype.card V : ℝ) ^ 4 * (1 / δ) ^ 2 := by
          rw [Finset.card_univ]; ring
      _ = 25 * (Fintype.card V : ℝ) ^ 4 * ((4 + ε) / ε) ^ 2 := by rw [hInv]

/-- Literal `O(n^4 / ε^2)` work bound for `0 < ε ≤ 1`:
`(treeSearchWork T hT c w ε hε : ℝ) ≤ 625 * (Fintype.card V : ℝ) ^ 4 / ε ^ 2`. -/
theorem treeSearchWork_le_quartic [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (treeSearchWork T hT c w ε hε0 : ℝ) ≤ 625 * (Fintype.card V : ℝ) ^ 4 / ε ^ 2 := by
  have h := (treeSearch_approx_theorem T hT c w hε0).2
  have h1 : (4 + ε) / ε ≤ 5 / ε := by
    apply div_le_div_of_nonneg_right (by linarith) hε0.le
  have h2 : ((4 + ε) / ε) ^ 2 ≤ (5 / ε) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc (treeSearchWork T hT c w ε hε0 : ℝ)
      ≤ 25 * (Fintype.card V : ℝ) ^ 4 * ((4 + ε) / ε) ^ 2 := h
    _ ≤ 25 * (Fintype.card V : ℝ) ^ 4 * (5 / ε) ^ 2 := by gcongr
    _ = 625 * (Fintype.card V : ℝ) ^ 4 / ε ^ 2 := by ring

end TreeSearchAlgorithm

section NonVacuityWitness

/-- Concrete 4-vertex path graph `0 — 1 — 2 — 3` on `Fin 4`. -/
private def path4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

private theorem path4Graph_isTree : path4Graph.IsTree := by
  have hconn : path4Graph.Connected := by
    refine ⟨fun u v => ?_⟩
    have h0 : ∀ x : Fin 4, path4Graph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (Or.inl rfl)
      · exact (SimpleGraph.Adj.reachable (Or.inl rfl : path4Graph.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (Or.inl rfl : path4Graph.Adj 1 2))
      · exact ((SimpleGraph.Adj.reachable (Or.inl rfl : path4Graph.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (Or.inl rfl : path4Graph.Adj 1 2))).trans
          (SimpleGraph.Adj.reachable (Or.inl rfl : path4Graph.Adj 2 3))
    exact (h0 u).symm.trans (h0 v)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let E : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
  have hedge : path4Graph.edgeSet = (E : Set (Sym2 (Fin 4))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, path4Graph, E, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Joint non-vacuity witness for `treeSearch_approx_theorem` on the non-degenerate 4-vertex path
`P_4` with positive non-uniform costs and weights and `ε = 1`. -/
theorem treeSearch_nonvacuity_witness :
    ∃ (T : SimpleGraph (Fin 4)) (hT : T.IsTree) (c w : Fin 4 → ℕ),
      (∀ v, 0 < c v ∧ 0 < w v) ∧ c 0 ≠ c 1 ∧ w 0 ≠ w 1 ∧
      (cost T c w (treeSearch T hT c w 1 one_pos) : ℝ) ≤ 5 * (optCost T c w : ℝ) ∧
      0 < optCost T c w := by
  let c : Fin 4 → ℕ := fun i => match i.1 with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 5
  let w : Fin 4 → ℕ := fun i => match i.1 with | 0 => 2 | 1 => 4 | 2 => 1 | _ => 3
  refine ⟨path4Graph, path4Graph_isTree, c, w, ?_, by decide, by decide, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · have h := (treeSearch_approx_theorem path4Graph path4Graph_isTree c w one_pos).1
    norm_num at h
    exact h
  · obtain ⟨D, hD⟩ := exists_optDecisionTree (G := path4Graph) path4Graph_isTree.connected c w
    rw [← hD, cost_eq_sum_candidateSet]
    have h0 : 0 < setWeight w (D.candidateSet 0) * c 0 := by
      have hmem : (0 : Fin 4) ∈ D.candidateSet 0 := D.self_mem_candidateSet (Finset.mem_univ 0)
      have hw0 : 2 ≤ setWeight w (D.candidateSet 0) := by
        have hsub : ({0} : Finset (Fin 4)) ⊆ D.candidateSet 0 :=
          Finset.singleton_subset_iff.mpr hmem
        have := setWeight_mono w hsub
        rw [setWeight_singleton] at this
        exact this
      have hc0 : c 0 = 3 := rfl
      rw [hc0]
      omega
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_univ 0, h0⟩

end NonVacuityWitness

end Papers.arxiv_2511_06564
