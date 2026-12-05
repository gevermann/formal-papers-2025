module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A Lane, Dan E Browne, "Ordering
   Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas",
   arXiv:2505.04240, https://arxiv.org/abs/2505.04240. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04240.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CslibFrontier.Foundations.Quantum.Pauli

import Papers.arxiv_2505_04240.SuzukiTrees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid (Algorithm 1) and Fractional Term-Ordering Heuristics

Formalization of Section 2.2 (`sec:term_ordering`, `main.tex:154-206`) of Matthew A Lane and
Dan E Browne, *Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product
Formulas* (`arXiv:2505.04240`).

## Main definitions

* `Papers.arxiv_2505_04240.selectHybridStep`: greedy local-error-bound step selector over all
  `(term, StepKind)` candidates (`main.tex:177-180`).
* `Papers.arxiv_2505_04240.hybridSuzukiTree`: Algorithm 1 (Hybrid Suzuki Decomposition,
  `main.tex:165-192`).
* `Papers.arxiv_2505_04240.fractionalSuzukiTree`, `fractionalSuzukiTreeOfRatio`: non-adaptive
  fractional decomposition enforcing `w` wide steps followed by shallow steps (`main.tex:200-206`).

## Main results

* `Papers.arxiv_2505_04240.wideLocalBound_sub_shallowLocalBound`,
  `wideLocalBound_lt_shallowLocalBound_iff`: exact characterization showing that a wide step has
  strictly smaller local error bound than a shallow step if and only if
  `‖[H_a, [H_a, R_a]]‖ < ‖[R_a, [H_a, R_a]]‖` (`main.tex:158-163`, `372`).
* `Papers.arxiv_2505_04240.hybridSuzukiTree_validFor`, `hybridSuzukiTree_isSymmetric`,
  `hybridSuzukiTree_seqLength_bounds`, `hybridSuzukiTree_error_le`,
  `hybridSuzukiTree_seqLength_eq_max_of_wide_preferred`: correctness, symmetry, universal length
  and `O(δt^3)` error bounds for Algorithm 1, plus exact criterion for convergence to the maximal
  `2^m - 1` all-wide decomposition (`main.tex:257`, `273`, `356`).
* `Papers.arxiv_2505_04240.fractionalSuzukiTree_validFor`,
  `fractionalSuzukiTree_isSymmetric`, `fractionalSuzukiTree_seqLength`,
  `fractionalSuzukiTree_single_wide_seqLength`, `fractionalSuzukiTree_error_le`: correctness,
  exact closed-form length `2^{w+1}(m - w) - 1`, linear `4m - 5` length for a single wide step,
  and `O(δt^3)` error guarantees for fractional decompositions (`main.tex:200-206`, `305`, `366`).
* `Papers.arxiv_2505_04240.pauli_wide_and_shallow_preference_witness`: concrete non-degenerate
  Pauli witness showing both the wide-preferred and shallow-preferred regimes occur.
-/

public section

namespace Papers.arxiv_2505_04240

/-! ### Exact Shallow-vs-Wide Local Commutator Comparison -/

section LocalComparison

variable {α 𝔸 : Type*} [NormedRing 𝔸]

/-- Swapping `A` and `B` in `localCommutatorBound` exchanges the two nested commutator norms. -/
theorem localCommutatorBound_swap (A B : 𝔸) :
    localCommutatorBound B A = ‖comm B (comm A B)‖ + 2 * ‖comm A (comm A B)‖ := by
  rw [localCommutatorBound_eq, comm_nested_swap_right A B, comm_nested_swap_left A B,
    norm_neg, norm_neg]

/-- Exact difference `wideLocalBound - shallowLocalBound = ‖[H_a, [H_a, R]]‖ - ‖[R, [H_a, R]]‖`,
where `R = ∑_{b ∈ s.erase a} H b`. -/
theorem wideLocalBound_sub_shallowLocalBound [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) :
    wideLocalBound H s a - shallowLocalBound H s a =
      ‖comm (H a) (comm (H a) (∑ b ∈ s.erase a, H b))‖ -
        ‖comm (∑ b ∈ s.erase a, H b) (comm (H a) (∑ b ∈ s.erase a, H b))‖ := by
  rw [wideLocalBound_eq, shallowLocalBound_eq, localCommutatorBound_swap, localCommutatorBound_eq]
  ring

/-- Sharp criterion for a wide step to strictly beat a shallow step under `eq:step_error`:
`wideLocalBound H s a < shallowLocalBound H s a ↔ ‖[H_a, [H_a, R]]‖ < ‖[R, [H_a, R]]‖`. -/
theorem wideLocalBound_lt_shallowLocalBound_iff [DecidableEq α] (H : α → 𝔸) (s : Finset α)
    (a : α) :
    wideLocalBound H s a < shallowLocalBound H s a ↔
      ‖comm (H a) (comm (H a) (∑ b ∈ s.erase a, H b))‖ <
        ‖comm (∑ b ∈ s.erase a, H b) (comm (H a) (∑ b ∈ s.erase a, H b))‖ := by
  have h := wideLocalBound_sub_shallowLocalBound H s a
  constructor <;> intro hlt <;> linarith

/-- Non-strict criterion for a wide step to match or beat a shallow step under `eq:step_error`. -/
theorem wideLocalBound_le_shallowLocalBound_iff [DecidableEq α] (H : α → 𝔸) (s : Finset α)
    (a : α) :
    wideLocalBound H s a ≤ shallowLocalBound H s a ↔
      ‖comm (H a) (comm (H a) (∑ b ∈ s.erase a, H b))‖ ≤
        ‖comm (∑ b ∈ s.erase a, H b) (comm (H a) (∑ b ∈ s.erase a, H b))‖ := by
  have h := wideLocalBound_sub_shallowLocalBound H s a
  constructor <;> intro hle <;> linarith

end LocalComparison

/-! ### Algorithm 1: Hybrid Suzuki Decomposition (`main.tex:165-192`) -/

section HybridAlgorithm

variable {α 𝔸 : Type*} [DecidableEq α] [NormedRing 𝔸]

private lemma exists_min_hybrid_candidate (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    ∃ p ∈ s ×ˢ ({.shallow, .wide} : Finset StepKind),
      ∀ q ∈ s ×ˢ ({.shallow, .wide} : Finset StepKind),
        stepLocalBound H s p.1 p.2 ≤ stepLocalBound H s q.1 q.2 := by
  have hne : (s ×ˢ ({.shallow, .wide} : Finset StepKind)).Nonempty :=
    hs.product ⟨.shallow, by simp⟩
  exact Finset.exists_min_image _ (fun p : α × StepKind ↦ stepLocalBound H s p.1 p.2) hne

/-- Greedy local-error-bound minimizer selecting `(H_i, kind)` for Algorithm 1
(`main.tex:177-180`). -/
noncomputable def selectHybridStep (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    α × StepKind :=
  Classical.choose (exists_min_hybrid_candidate H s hs)

/-- The term selected by `selectHybridStep` belongs to `s`. -/
theorem selectHybridStep_mem (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    (selectHybridStep H s hs).1 ∈ s :=
  (Finset.mem_product.mp (Classical.choose_spec (exists_min_hybrid_candidate H s hs)).1).1

/-- Optimality of `selectHybridStep`: no other candidate `(a, kind)` with `a ∈ s` achieves a
strictly smaller local error bound (`main.tex:180`). -/
theorem selectHybridStep_minimal (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty)
    {a : α} (ha : a ∈ s) (kind : StepKind) :
    stepLocalBound H s (selectHybridStep H s hs).1 (selectHybridStep H s hs).2 ≤
      stepLocalBound H s a kind := by
  have hmem : (a, kind) ∈ s ×ˢ ({.shallow, .wide} : Finset StepKind) := by
    rw [Finset.mem_product]
    refine ⟨ha, ?_⟩
    cases kind <;> simp
  exact (Classical.choose_spec (exists_min_hybrid_candidate H s hs)).2 (a, kind) hmem

/-- If every term `a ∈ s` has strictly smaller wide bound than shallow bound, then
`selectHybridStep` must choose `.wide`. -/
theorem selectHybridStep_wide_of_lt (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty)
    (hlt : ∀ a ∈ s, wideLocalBound H s a < shallowLocalBound H s a) :
    (selectHybridStep H s hs).2 = .wide := by
  set p := selectHybridStep H s hs with hp_def
  cases hk : p.2 with
  | wide => rfl
  | shallow =>
    have hmem : p.1 ∈ s := selectHybridStep_mem H s hs
    have hmin := selectHybridStep_minimal H s hs hmem .wide
    rw [← hp_def, hk, stepLocalBound_shallow, stepLocalBound_wide] at hmin
    exact absurd (hlt p.1 hmem) (not_lt.mpr hmin)

/-- If every term `a ∈ s` has strictly smaller shallow bound than wide bound, then
`selectHybridStep` must choose `.shallow`. -/
theorem selectHybridStep_shallow_of_lt (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty)
    (hlt : ∀ a ∈ s, shallowLocalBound H s a < wideLocalBound H s a) :
    (selectHybridStep H s hs).2 = .shallow := by
  set p := selectHybridStep H s hs with hp_def
  cases hk : p.2 with
  | shallow => rfl
  | wide =>
    have hmem : p.1 ∈ s := selectHybridStep_mem H s hs
    have hmin := selectHybridStep_minimal H s hs hmem .shallow
    rw [← hp_def, hk, stepLocalBound_shallow, stepLocalBound_wide] at hmin
    exact absurd (hlt p.1 hmem) (not_lt.mpr hmin)

private lemma erase_nonempty_of_card_ne_one {s : Finset α} (hs : s.Nonempty)
    (h1 : s.card ≠ 1) {a : α} (ha : a ∈ s) : (s.erase a).Nonempty := by
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  have hcard : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
  exact Finset.card_pos.mp (by omega)

/-- Algorithm 1: Hybrid Suzuki Decomposition (`main.tex:165-192`).
Recursively selects the term `H_i` and step kind (`shallow` or `wide`) minimizing the local
commutator error bound, stopping at a leaf when a single term remains. -/
noncomputable def hybridSuzukiTree (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) : SuzukiTree α :=
  if h1 : s.card = 1 then
    .leaf (Classical.choose (Finset.card_eq_one.mp h1))
  else
    let p := selectHybridStep H s hs
    have hmem : p.1 ∈ s := selectHybridStep_mem H s hs
    have hne : (s.erase p.1).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
    have _hdec : (s.erase p.1).card < s.card := Finset.card_erase_lt_of_mem hmem
    let sub := hybridSuzukiTree H (s.erase p.1) hne
    match p.2 with
    | .shallow => .shallow p.1 sub
    | .wide => .wide sub p.1 sub
termination_by s.card

/-- Algorithm 1 always produces a valid decomposition tree covering `s`. -/
theorem hybridSuzukiTree_validFor (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    (hybridSuzukiTree H s hs).ValidFor s := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    unfold hybridSuzukiTree
    split_ifs with h1
    · rw [SuzukiTree.validFor_leaf_iff]
      exact Classical.choose_spec (Finset.card_eq_one.mp h1)
    · dsimp only
      set p := selectHybridStep H s hs
      have hmem : p.1 ∈ s := selectHybridStep_mem H s hs
      have hne : (s.erase p.1).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
      have hlt : (s.erase p.1).card < n := hn ▸ Finset.card_erase_lt_of_mem hmem
      have hsub : (hybridSuzukiTree H (s.erase p.1) hne).ValidFor (s.erase p.1) :=
        ih (s.erase p.1).card hlt (s.erase p.1) hne rfl
      cases hk : p.2 with
      | shallow =>
        dsimp only
        rw [SuzukiTree.validFor_shallow_iff]
        exact ⟨hmem, hsub⟩
      | wide =>
        dsimp only
        rw [SuzukiTree.validFor_wide_iff]
        exact ⟨hmem, hsub, hsub⟩

/-- Algorithm 1 always produces a symmetric decomposition tree. -/
theorem hybridSuzukiTree_isSymmetric (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    (hybridSuzukiTree H s hs).IsSymmetric := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    unfold hybridSuzukiTree
    split_ifs with h1
    · exact SuzukiTree.isSymmetric_leaf _
    · dsimp only
      set p := selectHybridStep H s hs
      have hmem : p.1 ∈ s := selectHybridStep_mem H s hs
      have hne : (s.erase p.1).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
      have hlt : (s.erase p.1).card < n := hn ▸ Finset.card_erase_lt_of_mem hmem
      have hsub : (hybridSuzukiTree H (s.erase p.1) hne).IsSymmetric :=
        ih (s.erase p.1).card hlt (s.erase p.1) hne rfl
      cases hk : p.2 with
      | shallow =>
        dsimp only
        rw [SuzukiTree.isSymmetric_shallow_iff]
        exact hsub
      | wide =>
        dsimp only
        rw [SuzukiTree.isSymmetric_wide_iff]
        exact ⟨rfl, hsub⟩

/-- Universal sequence-length bounds `2m - 1 ≤ seqLength ≤ 2^m - 1` for Algorithm 1. -/
theorem hybridSuzukiTree_seqLength_bounds (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    2 * s.card - 1 ≤ (hybridSuzukiTree H s hs).seqLength ∧
      (hybridSuzukiTree H s hs).seqLength ≤ 2 ^ s.card - 1 :=
  SuzukiTree.seqLength_bounds (hybridSuzukiTree_validFor H s hs)

/-- Exact criterion for Algorithm 1 to select the maximal `2^m - 1` wide decomposition
(`main.tex:257`, `273`, `356`, `372`): if on every subset `s' ⊆ s` with `|s'| ≥ 2` each term
satisfies `‖[H_a, [H_a, R]]‖ < ‖[R, [H_a, R]]‖`, then `hybridSuzukiTree` produces length
`2^{|s|} - 1`. -/
theorem hybridSuzukiTree_seqLength_eq_max_of_wide_preferred (H : α → 𝔸) (s : Finset α)
    (hs : s.Nonempty)
    (hwide : ∀ s' : Finset α, s' ⊆ s → 2 ≤ s'.card → ∀ a ∈ s',
      ‖comm (H a) (comm (H a) (∑ b ∈ s'.erase a, H b))‖ <
        ‖comm (∑ b ∈ s'.erase a, H b) (comm (H a) (∑ b ∈ s'.erase a, H b))‖) :
    (hybridSuzukiTree H s hs).seqLength = 2 ^ s.card - 1 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    subst hn
    unfold hybridSuzukiTree
    split_ifs with h1
    · rw [SuzukiTree.seqLength_leaf, h1]
      norm_num
    · dsimp only
      set p := selectHybridStep H s hs with hp_def
      have hmem : p.1 ∈ s := selectHybridStep_mem H s hs
      have hne : (s.erase p.1).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
      have hge2 : 2 ≤ s.card := by
        have hpos : 0 < s.card := Finset.card_pos.mpr hs
        omega
      have hpk : p.2 = .wide :=
        selectHybridStep_wide_of_lt H s hs fun a ha ↦
          (wideLocalBound_lt_shallowLocalBound_iff H s a).mpr (hwide s Finset.Subset.rfl hge2 a ha)
      have hlt : (s.erase p.1).card < s.card := Finset.card_erase_lt_of_mem hmem
      have hsub_len : (hybridSuzukiTree H (s.erase p.1) hne).seqLength =
          2 ^ (s.erase p.1).card - 1 :=
        ih (s.erase p.1).card hlt (s.erase p.1) hne
          (fun s' hs' h2 a ha ↦ hwide s' (hs'.trans (Finset.erase_subset p.1 s)) h2 a ha) rfl
      rw [hpk]
      dsimp only
      rw [SuzukiTree.seqLength_wide, hsub_len, Finset.card_erase_of_mem hmem]
      have hpow : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpos1 : 1 ≤ 2 ^ (s.card - 1) := Nat.one_le_two_pow
      omega

/-- Exact criterion for Algorithm 1 to select the minimal `2m - 1` shallow decomposition:
if on every subset `s' ⊆ s` with `|s'| ≥ 2` each term satisfies
`‖[R, [H_a, R]]‖ < ‖[H_a, [H_a, R]]‖`, then `hybridSuzukiTree` produces length `2|s| - 1`. -/
theorem hybridSuzukiTree_seqLength_eq_min_of_shallow_preferred (H : α → 𝔸) (s : Finset α)
    (hs : s.Nonempty)
    (hshallow : ∀ s' : Finset α, s' ⊆ s → 2 ≤ s'.card → ∀ a ∈ s',
      ‖comm (∑ b ∈ s'.erase a, H b) (comm (H a) (∑ b ∈ s'.erase a, H b))‖ <
        ‖comm (H a) (comm (H a) (∑ b ∈ s'.erase a, H b))‖) :
    (hybridSuzukiTree H s hs).seqLength = 2 * s.card - 1 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    subst hn
    unfold hybridSuzukiTree
    split_ifs with h1
    · rw [SuzukiTree.seqLength_leaf, h1]
    · dsimp only
      set p := selectHybridStep H s hs with hp_def
      have hmem : p.1 ∈ s := selectHybridStep_mem H s hs
      have hne : (s.erase p.1).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
      have hge2 : 2 ≤ s.card := by
        have hpos : 0 < s.card := Finset.card_pos.mpr hs
        omega
      have hpk : p.2 = .shallow :=
        selectHybridStep_shallow_of_lt H s hs fun a ha ↦ by
          have hdiff := wideLocalBound_sub_shallowLocalBound H s a
          linarith [hshallow s Finset.Subset.rfl hge2 a ha]
      have hlt : (s.erase p.1).card < s.card := Finset.card_erase_lt_of_mem hmem
      have hsub_len : (hybridSuzukiTree H (s.erase p.1) hne).seqLength =
          2 * (s.erase p.1).card - 1 :=
        ih (s.erase p.1).card hlt (s.erase p.1) hne
          (fun s' hs' h2 a ha ↦ hshallow s' (hs'.trans (Finset.erase_subset p.1 s)) h2 a ha) rfl
      rw [hpk]
      dsimp only
      rw [SuzukiTree.seqLength_shallow, hsub_len, Finset.card_erase_of_mem hmem]
      omega

end HybridAlgorithm

/-! ### Fractional Suzuki Decomposition (`main.tex:200-206`, `276-297`) -/

section FractionalAlgorithm

variable {α 𝔸 : Type*} [DecidableEq α] [NormedRing 𝔸]

/-- Greedy selector for a term minimizing `wideLocalBound` over `s` (`main.tex:202`). -/
noncomputable def selectWideTerm (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) : α :=
  Classical.choose (Finset.exists_min_image s (wideLocalBound H s) hs)

theorem selectWideTerm_mem (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    selectWideTerm H s hs ∈ s :=
  (Classical.choose_spec (Finset.exists_min_image s (wideLocalBound H s) hs)).1

theorem selectWideTerm_minimal (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty)
    {a : α} (ha : a ∈ s) :
    wideLocalBound H s (selectWideTerm H s hs) ≤ wideLocalBound H s a :=
  (Classical.choose_spec (Finset.exists_min_image s (wideLocalBound H s) hs)).2 a ha

/-- Greedy selector for a term minimizing `shallowLocalBound` over `s` (`main.tex:202`). -/
noncomputable def selectShallowTerm (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) : α :=
  Classical.choose (Finset.exists_min_image s (shallowLocalBound H s) hs)

theorem selectShallowTerm_mem (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty) :
    selectShallowTerm H s hs ∈ s :=
  (Classical.choose_spec (Finset.exists_min_image s (shallowLocalBound H s) hs)).1

theorem selectShallowTerm_minimal (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty)
    {a : α} (ha : a ∈ s) :
    shallowLocalBound H s (selectShallowTerm H s hs) ≤ shallowLocalBound H s a :=
  (Classical.choose_spec (Finset.exists_min_image s (shallowLocalBound H s) hs)).2 a ha

/-- Non-adaptive fractional Suzuki decomposition (`main.tex:200-206`): performs `w` leading greedy
wide steps followed by greedy shallow steps until a single term remains. -/
noncomputable def fractionalSuzukiTree (H : α → 𝔸) (w : ℕ) (s : Finset α) (hs : s.Nonempty) :
    SuzukiTree α :=
  if h1 : s.card = 1 then
    .leaf (Classical.choose (Finset.card_eq_one.mp h1))
  else
    match w with
    | 0 =>
      let a := selectShallowTerm H s hs
      have hmem : a ∈ s := selectShallowTerm_mem H s hs
      have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
      have _hdec : (s.erase a).card < s.card := Finset.card_erase_lt_of_mem hmem
      .shallow a (fractionalSuzukiTree H 0 (s.erase a) hne)
    | k + 1 =>
      let a := selectWideTerm H s hs
      have hmem : a ∈ s := selectWideTerm_mem H s hs
      have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
      have _hdec : (s.erase a).card < s.card := Finset.card_erase_lt_of_mem hmem
      let sub := fractionalSuzukiTree H k (s.erase a) hne
      .wide sub a sub
termination_by s.card

/-- Ratio-parameterized fractional Suzuki decomposition for a target proportion `ratio ∈ [0, 1]`
of wide steps (`main.tex:200-206`, `278-285`). -/
noncomputable def fractionalSuzukiTreeOfRatio (H : α → 𝔸) (ratio : ℝ)
    (s : Finset α) (hs : s.Nonempty) : SuzukiTree α :=
  fractionalSuzukiTree H ⌊ratio * ((s.card - 1 : ℕ) : ℝ)⌋₊ s hs

/-- `fractionalSuzukiTree` always produces a valid decomposition tree on `s`. -/
theorem fractionalSuzukiTree_validFor (H : α → 𝔸) (w : ℕ) (s : Finset α) (hs : s.Nonempty) :
    (fractionalSuzukiTree H w s hs).ValidFor s := by
  induction hn : s.card using Nat.strong_induction_on generalizing s w with
  | ind n ih =>
    unfold fractionalSuzukiTree
    split_ifs with h1
    · rw [SuzukiTree.validFor_leaf_iff]
      exact Classical.choose_spec (Finset.card_eq_one.mp h1)
    · cases w with
      | zero =>
        dsimp only
        set a := selectShallowTerm H s hs
        have hmem : a ∈ s := selectShallowTerm_mem H s hs
        have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
        have hlt : (s.erase a).card < n := hn ▸ Finset.card_erase_lt_of_mem hmem
        rw [SuzukiTree.validFor_shallow_iff]
        exact ⟨hmem, ih (s.erase a).card hlt 0 (s.erase a) hne rfl⟩
      | succ k =>
        dsimp only
        set a := selectWideTerm H s hs
        have hmem : a ∈ s := selectWideTerm_mem H s hs
        have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
        have hlt : (s.erase a).card < n := hn ▸ Finset.card_erase_lt_of_mem hmem
        have hsub := ih (s.erase a).card hlt k (s.erase a) hne rfl
        rw [SuzukiTree.validFor_wide_iff]
        exact ⟨hmem, hsub, hsub⟩

/-- `fractionalSuzukiTree` always produces a symmetric decomposition tree. -/
theorem fractionalSuzukiTree_isSymmetric (H : α → 𝔸) (w : ℕ) (s : Finset α) (hs : s.Nonempty) :
    (fractionalSuzukiTree H w s hs).IsSymmetric := by
  induction hn : s.card using Nat.strong_induction_on generalizing s w with
  | ind n ih =>
    subst hn
    unfold fractionalSuzukiTree
    split_ifs with h1
    · exact SuzukiTree.isSymmetric_leaf _
    · cases w with
      | zero =>
        dsimp only
        set a := selectShallowTerm H s hs
        have hmem : a ∈ s := selectShallowTerm_mem H s hs
        have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
        have hlt : (s.erase a).card < s.card := Finset.card_erase_lt_of_mem hmem
        rw [SuzukiTree.isSymmetric_shallow_iff]
        exact ih (s.erase a).card hlt 0 (s.erase a) hne rfl
      | succ k =>
        dsimp only
        set a := selectWideTerm H s hs
        have hmem : a ∈ s := selectWideTerm_mem H s hs
        have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
        have hlt : (s.erase a).card < s.card := Finset.card_erase_lt_of_mem hmem
        rw [SuzukiTree.isSymmetric_wide_iff]
        exact ⟨rfl, ih (s.erase a).card hlt k (s.erase a) hne rfl⟩

/-- Exact closed-form sequence length of `fractionalSuzukiTree` for `w ≤ s.card - 1`:
`(fractionalSuzukiTree H w s hs).seqLength = 2^{w + 1} * (s.card - w) - 1`. -/
theorem fractionalSuzukiTree_seqLength (H : α → 𝔸) (w : ℕ) (s : Finset α) (hs : s.Nonempty)
    (hw : w ≤ s.card - 1) :
    (fractionalSuzukiTree H w s hs).seqLength = 2 ^ (w + 1) * (s.card - w) - 1 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s w with
  | ind n ih =>
    subst hn
    unfold fractionalSuzukiTree
    split_ifs with h1
    · have hw0 : w = 0 := by omega
      subst hw0
      rw [SuzukiTree.seqLength_leaf, h1]
      norm_num
    · have hge2 : 2 ≤ s.card := by
        have hpos : 0 < s.card := Finset.card_pos.mpr hs
        omega
      cases w with
      | zero =>
        dsimp only
        set a := selectShallowTerm H s hs
        have hmem : a ∈ s := selectShallowTerm_mem H s hs
        have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
        have hlt : (s.erase a).card < s.card := Finset.card_erase_lt_of_mem hmem
        rw [SuzukiTree.seqLength_shallow, ih (s.erase a).card hlt 0 (s.erase a) hne (by omega) rfl,
          Finset.card_erase_of_mem hmem]
        simp only [Nat.zero_add, pow_one, Nat.sub_zero]
        omega
      | succ k =>
        dsimp only
        set a := selectWideTerm H s hs
        have hmem : a ∈ s := selectWideTerm_mem H s hs
        have hne : (s.erase a).Nonempty := erase_nonempty_of_card_ne_one hs h1 hmem
        have hlt : (s.erase a).card < s.card := Finset.card_erase_lt_of_mem hmem
        have hcard : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem hmem
        rw [SuzukiTree.seqLength_wide,
          ih (s.erase a).card hlt k (s.erase a) hne (by omega) rfl, hcard]
        have hsub : s.card - 1 - k = s.card - (k + 1) := by omega
        have hpos1 : 1 ≤ 2 ^ (k + 1) * (s.card - (k + 1)) :=
          Nat.mul_pos Nat.one_le_two_pow (by omega)
        have hpow : 2 ^ (k + 1 + 1) * (s.card - (k + 1)) =
            2 * (2 ^ (k + 1) * (s.card - (k + 1))) := by
          rw [pow_succ']
          ring
        rw [hsub, hpow]
        omega

/-- A single wide step (`w = 1`) in a fractional decomposition on `m ≥ 2` terms yields linear
sequence length `4m - 5` (`main.tex:305`, `366`), avoiding the exponential `2^m - 1` overhead of
all-wide decompositions. -/
theorem fractionalSuzukiTree_single_wide_seqLength (H : α → 𝔸) (s : Finset α) (hs : s.Nonempty)
    (h2 : 2 ≤ s.card) :
    (fractionalSuzukiTree H 1 s hs).seqLength = 4 * s.card - 5 := by
  rw [fractionalSuzukiTree_seqLength H 1 s hs (by omega)]
  have hpow : 2 ^ (1 + 1) = 4 := by norm_num
  rw [hpow]
  omega

end FractionalAlgorithm

/-! ### Unitarity and `O(δt^3)` Error Guarantees for Hybrid and Fractional Heuristics -/

section HeuristicAccuracy

variable {α 𝔸 : Type*} [DecidableEq α] [CStarAlgebra 𝔸]

/-- Algorithm 1 produces a unitary approximant with `O(δt^3)` local error (`main.tex:163-195`). -/
theorem hybridSuzukiTree_error_le {H : α → 𝔸} {s : Finset α} (hs : s.Nonempty)
    (hH : ∀ x ∈ s, IsSelfAdjoint (H x)) {δt : ℝ} (hδt : 0 ≤ δt) :
    (hybridSuzukiTree H s hs).eval H (-Complex.I * (δt : ℂ)) ∈ unitary 𝔸 ∧
    ‖timeEvol (∑ x ∈ s, H x) δt - (hybridSuzukiTree H s hs).eval H (-Complex.I * (δt : ℂ))‖ ≤
      δt ^ 3 * (hybridSuzukiTree H s hs).errorConstant H s := by
  have hv := hybridSuzukiTree_validFor H s hs
  refine ⟨?_, SuzukiTree.norm_timeEvol_sum_sub_eval_le hv hH hδt⟩
  refine SuzukiTree.eval_mem_unitary ?_ δt
  rwa [SuzukiTree.validFor_termSet hv]

/-- The fractional decomposition produces a unitary approximant with `O(δt^3)` local error
(`main.tex:200-206`). -/
theorem fractionalSuzukiTree_error_le {H : α → 𝔸} (w : ℕ) {s : Finset α} (hs : s.Nonempty)
    (hH : ∀ x ∈ s, IsSelfAdjoint (H x)) {δt : ℝ} (hδt : 0 ≤ δt) :
    (fractionalSuzukiTree H w s hs).eval H (-Complex.I * (δt : ℂ)) ∈ unitary 𝔸 ∧
    ‖timeEvol (∑ x ∈ s, H x) δt - (fractionalSuzukiTree H w s hs).eval H (-Complex.I * (δt : ℂ))‖ ≤
      δt ^ 3 * (fractionalSuzukiTree H w s hs).errorConstant H s := by
  have hv := fractionalSuzukiTree_validFor H w s hs
  refine ⟨?_, SuzukiTree.norm_timeEvol_sum_sub_eval_le hv hH hδt⟩
  refine SuzukiTree.eval_mem_unitary ?_ δt
  rwa [SuzukiTree.validFor_termSet hv]

end HeuristicAccuracy

/-! ### Non-Degenerate Pauli Witness for Both Shallow-Preferred and Wide-Preferred Steps -/

section PauliWitness

open scoped Matrix.Norms.L2Operator

private lemma norm_pauliX_eq_one : ‖Cslib.Quantum.pauliX‖ = 1 := by
  have hu : Cslib.Quantum.pauliX ∈ unitary (Matrix Bool Bool ℂ) := by
    simpa [Matrix.mem_unitaryGroup_iff'] using Cslib.Quantum.pauliX_mem_unitaryGroup
  exact CStarRing.norm_of_mem_unitary hu

private lemma norm_pauliZ_eq_one : ‖Cslib.Quantum.pauliZ‖ = 1 := by
  have hu : Cslib.Quantum.pauliZ ∈ unitary (Matrix Bool Bool ℂ) := by
    simpa [Matrix.mem_unitaryGroup_iff'] using Cslib.Quantum.pauliZ_mem_unitaryGroup
  exact CStarRing.norm_of_mem_unitary hu

/-- Concrete non-degenerate 2-term Pauli witness (`H₀ = c • X`, `H₁ = Z` on `Matrix Bool Bool ℂ`):
* for `c = 1/2` (extracted term smaller than remainder), `wideLocalBound < shallowLocalBound`,
  so the local error bound strictly prefers a **wide** step;
* for `c = 2` (extracted term larger than remainder), `shallowLocalBound < wideLocalBound`,
  so the local error bound strictly prefers a **shallow** step. -/
theorem pauli_wide_and_shallow_preference_witness :
    let Hsmall : Bool → Matrix Bool Bool ℂ :=
      fun b ↦ if b then Cslib.Quantum.pauliZ else ((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.pauliX
    let Hlarge : Bool → Matrix Bool Bool ℂ :=
      fun b ↦ if b then Cslib.Quantum.pauliZ else ((2 : ℝ) : ℂ) • Cslib.Quantum.pauliX
    (∀ b, IsSelfAdjoint (Hsmall b)) ∧
    (∀ b, IsSelfAdjoint (Hlarge b)) ∧
    wideLocalBound Hsmall Finset.univ false < shallowLocalBound Hsmall Finset.univ false ∧
    shallowLocalBound Hlarge Finset.univ false < wideLocalBound Hlarge Finset.univ false := by
  have hcomm_X_Z : comm Cslib.Quantum.pauliX Cslib.Quantum.pauliZ =
      (2 : ℂ) • (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ) := by
    rw [comm_eq, Cslib.Quantum.pauliZ_mul_pauliX, sub_neg_eq_add, two_smul]
  have hXXZ : comm Cslib.Quantum.pauliX (comm Cslib.Quantum.pauliX Cslib.Quantum.pauliZ) =
      (4 : ℂ) • Cslib.Quantum.pauliZ := by
    rw [hcomm_X_Z, comm_smul_right, comm_eq, ← mul_assoc, Cslib.Quantum.pauliX_mul_self, one_mul,
      mul_assoc, Cslib.Quantum.pauliZ_mul_pauliX, mul_neg, ← mul_assoc,
      Cslib.Quantum.pauliX_mul_self, one_mul, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  have hZXZ : comm Cslib.Quantum.pauliZ (comm Cslib.Quantum.pauliX Cslib.Quantum.pauliZ) =
      (-4 : ℂ) • Cslib.Quantum.pauliX := by
    rw [hcomm_X_Z, comm_smul_right, comm_eq, ← mul_assoc, Cslib.Quantum.pauliZ_mul_pauliX, neg_mul,
      mul_assoc, Cslib.Quantum.pauliZ_mul_self, mul_one]
    have hsub : -Cslib.Quantum.pauliX - Cslib.Quantum.pauliX =
        (-2 : ℂ) • Cslib.Quantum.pauliX := by
      have h1 : (-2 : ℂ) = (-1 : ℂ) + (-1 : ℂ) := by norm_num
      rw [h1, add_smul, neg_one_smul, sub_eq_add_neg]
    rw [hsub, smul_smul]
    norm_num
  have hbounds : ∀ c : ℝ,
      let H : Bool → Matrix Bool Bool ℂ :=
        fun b ↦ if b then Cslib.Quantum.pauliZ else (c : ℂ) • Cslib.Quantum.pauliX
      shallowLocalBound H Finset.univ false = 4 * |c| ^ 2 + 8 * |c| ∧
      wideLocalBound H Finset.univ false = 4 * |c| + 8 * |c| ^ 2 := by
    intro c H
    have hsum : ∑ b ∈ (Finset.univ : Finset Bool).erase false, H b = Cslib.Quantum.pauliZ := by
      have her : (Finset.univ : Finset Bool).erase false = {true} := by decide
      rw [her, Finset.sum_singleton]
      rfl
    have h0 : H false = (c : ℂ) • Cslib.Quantum.pauliX := rfl
    have hnorm1 : ‖comm (H false) (comm (H false) (∑ b ∈ Finset.univ.erase false, H b))‖ =
        4 * |c| ^ 2 := by
      rw [hsum, h0, comm_smul_left, comm_smul_left, comm_smul_right, hXXZ, smul_smul, smul_smul,
        norm_smul, norm_pauliZ_eq_one, mul_one, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      norm_num
      ring
    have hnorm2 :
        ‖comm (∑ b ∈ Finset.univ.erase false, H b)
          (comm (H false) (∑ b ∈ Finset.univ.erase false, H b))‖ = 4 * |c| := by
      rw [hsum, h0, comm_smul_left, comm_smul_right, hZXZ, smul_smul, norm_smul,
        norm_pauliX_eq_one, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      norm_num
      ring
    constructor
    · rw [shallowLocalBound_eq, localCommutatorBound_eq, hnorm1, hnorm2]
      ring
    · rw [wideLocalBound_eq, localCommutatorBound_swap, hnorm1, hnorm2]
      ring
  have hself : ∀ (c : ℝ) (b : Bool),
      IsSelfAdjoint (if b then Cslib.Quantum.pauliZ else (c : ℂ) • Cslib.Quantum.pauliX) := by
    intro c b
    cases b with
    | true =>
      exact Matrix.isHermitian_iff_isSelfAdjoint.mp Cslib.Quantum.pauliZ_isHermitian
    | false =>
      change IsSelfAdjoint ((c : ℂ) • Cslib.Quantum.pauliX)
      rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
        (Matrix.isHermitian_iff_isSelfAdjoint.mp Cslib.Quantum.pauliX_isHermitian).star_eq]
  obtain ⟨hs1, hw1⟩ := hbounds (1 / 2)
  obtain ⟨hs2, hw2⟩ := hbounds 2
  refine ⟨hself (1 / 2), hself 2, ?_, ?_⟩
  · rw [hs1, hw1]; norm_num
  · rw [hs2, hw2]; norm_num

end PauliWitness

end Papers.arxiv_2505_04240
