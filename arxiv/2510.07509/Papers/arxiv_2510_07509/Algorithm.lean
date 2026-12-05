module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Bell Pan, Damon L. Woodard,
   "Efficient Generalization via Multimodal Co-Training under Data Scarcity and Distribution
   Shift", arXiv:2510.07509 (v1), https://arxiv.org/abs/2510.07509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.List.Sort

/-!
# Multimodal Co-Training Algorithm (`arXiv:2510.07509v1`)

This module formalizes the discrete state machine of the multimodal co-training procedure
(Section 2.4, Algorithm 1) from Tianyu Bell Pan and Damon L. Woodard, *Efficient Generalization
via Multimodal Co-Training under Data Scarcity and Distribution Shift* (`arXiv:2510.07509v1`).

## Main declarations

- `Papers.«arxiv-2510.07509».CoTrainingParams`: hyperparameter record (`maxRounds`,
  `tauPseudo`, `tauAgree`, `kPseudo`, `lambdaAgree`).
- `Papers.«arxiv-2510.07509».CoTrainingState`,
  `Papers.«arxiv-2510.07509».initCoTrainingState`: loop state carrying the two view classifiers
  `h₁`, `h₂`, the remaining unlabeled pool `pool : Finset (Fin N_U)`, `activeRounds`, and `halted`,
  with `@[simp]` accessor lemmas.
- `Papers.«arxiv-2510.07509».confidentCandidates`,
  `Papers.«arxiv-2510.07509».mem_confidentCandidates_iff`,
  `Papers.«arxiv-2510.07509».confidentCandidates_subset_pool`,
  `Papers.«arxiv-2510.07509».rankedCandidates`,
  `Papers.«arxiv-2510.07509».mem_rankedCandidates_iff`,
  `Papers.«arxiv-2510.07509».rankedCandidates_nodup`,
  `Papers.«arxiv-2510.07509».selectTopKPseudo`: confidence filtering above `τ` and
  top-`k` selection ordered by descending confidence with index tie-breaking, together with
  `selectTopKPseudo_subset_confidentCandidates`, `selectTopKPseudo_subset_pool`,
  `lt_conf_of_mem_selectTopKPseudo`, `card_selectTopKPseudo_le`, `selectTopKPseudo_nonempty`, and
  `selectTopKPseudo_top_conf`.
- `Papers.«arxiv-2510.07509».pseudoPoolForTwo`,
  `Papers.«arxiv-2510.07509».pseudoPoolForOne`,
  `Papers.«arxiv-2510.07509».coTrainingStep`,
  `Papers.«arxiv-2510.07509».runCoTraining`: single-round cross-view pseudo-label selection,
  sequential frozen-peer updates, unlabeled pool removal, early halting on empty selection, and
  `K`-round iteration.
- Algorithmic invariants: `coTrainingStep_of_halted`, `coTrainingStep_of_empty_selection`,
  `coTrainingStep_of_active`, `coTrainingStep_pool_subset`, `coTrainingStep_disjoint_selected`,
  `coTrainingStep_pool_card_lt`, `runCoTraining_pool_subset`,
  `runCoTraining_pool_card_add_activeRounds`, `runCoTraining_activeRounds_le`, and
  `runCoTraining_of_halted`.

## Source correspondence

- `templateArxiv.tex`, Section 2.4, Algorithm 1
  (`\label{alg:multimodal_cotraining_concise}`, lines 167–197).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

/-- Hyperparameters governing the multimodal co-training algorithm. -/
@[ext]
structure CoTrainingParams where
  /-- Maximum number of co-training rounds `K`. -/
  maxRounds : ℕ
  /-- Confidence threshold `\tau_{\mathrm{pseudo}}` for candidate pseudo-labeling. -/
  tauPseudo : ℝ
  /-- Confidence threshold `\tau_{\mathrm{agree}}` for cross-view agreement. -/
  tauAgree : ℝ
  /-- Per-view pseudo-label selection budget `k_{\mathrm{pseudo}}` per round. -/
  kPseudo : ℕ
  /-- Weight `\lambda_{\mathrm{agree}}` on the inter-view agreement loss. -/
  lambdaAgree : ℝ

/-- Discrete state of the multimodal co-training loop over `N_U` unlabeled examples. -/
@[ext]
structure CoTrainingState (X₁ X₂ : Type*) (N_U : ℕ) where
  /-- Current classifier on modality 1. -/
  h₁ : X₁ → Bool
  /-- Current classifier on modality 2. -/
  h₂ : X₂ → Bool
  /-- Remaining unlabeled pool `\mathcal{U}_{\mathrm{pool}}` indexed by `Fin N_U`. -/
  pool : Finset (Fin N_U)
  /-- Number of completed active co-training rounds. -/
  activeRounds : ℕ
  /-- Flag indicating whether execution has halted early due to empty pseudo-label selection. -/
  halted : Bool

/-- Initial co-training state with classifiers `(h₁₀, h₂₀)`, full unlabeled pool `Finset.univ`,
zero active rounds, and `halted = false`. -/
def initCoTrainingState {X₁ X₂ : Type*} (N_U : ℕ)
    (h₁₀ : X₁ → Bool) (h₂₀ : X₂ → Bool) : CoTrainingState X₁ X₂ N_U where
  h₁ := h₁₀
  h₂ := h₂₀
  pool := Finset.univ
  activeRounds := 0
  halted := false

@[simp]
theorem initCoTrainingState_h₁ {X₁ X₂ : Type*} (N_U : ℕ)
    (h₁₀ : X₁ → Bool) (h₂₀ : X₂ → Bool) :
    (initCoTrainingState N_U h₁₀ h₂₀).h₁ = h₁₀ := rfl

@[simp]
theorem initCoTrainingState_h₂ {X₁ X₂ : Type*} (N_U : ℕ)
    (h₁₀ : X₁ → Bool) (h₂₀ : X₂ → Bool) :
    (initCoTrainingState N_U h₁₀ h₂₀).h₂ = h₂₀ := rfl

@[simp]
theorem initCoTrainingState_pool {X₁ X₂ : Type*} (N_U : ℕ)
    (h₁₀ : X₁ → Bool) (h₂₀ : X₂ → Bool) :
    (initCoTrainingState N_U h₁₀ h₂₀).pool = Finset.univ := rfl

@[simp]
theorem initCoTrainingState_activeRounds {X₁ X₂ : Type*} (N_U : ℕ)
    (h₁₀ : X₁ → Bool) (h₂₀ : X₂ → Bool) :
    (initCoTrainingState N_U h₁₀ h₂₀).activeRounds = 0 := rfl

@[simp]
theorem initCoTrainingState_halted {X₁ X₂ : Type*} (N_U : ℕ)
    (h₁₀ : X₁ → Bool) (h₂₀ : X₂ → Bool) :
    (initCoTrainingState N_U h₁₀ h₂₀).halted = false := rfl

/-- Unlabeled indices in `pool` whose prediction confidence strictly exceeds `τ`. -/
noncomputable def confidentCandidates {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) : Finset (Fin N_U) :=
  let _ := Classical.propDecidable
  pool.filter fun j ↦ τ < conf j

@[simp]
theorem mem_confidentCandidates_iff {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) (j : Fin N_U) :
    j ∈ confidentCandidates pool conf τ ↔ j ∈ pool ∧ τ < conf j := by
  classical
  simp [confidentCandidates]

/-- Every confident candidate belongs to `pool`. -/
theorem confidentCandidates_subset_pool {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) :
    confidentCandidates pool conf τ ⊆ pool := by
  intro j hj
  exact ((mem_confidentCandidates_iff pool conf τ j).mp hj).1

/-- Confident candidates sorted in descending order of confidence, breaking ties by ascending
index. -/
noncomputable def rankedCandidates {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) : List (Fin N_U) :=
  let base := (confidentCandidates pool conf τ).sort (· ≤ ·)
  let _ := Classical.propDecidable
  base.mergeSort fun a b ↦ decide (conf b < conf a ∨ (conf a = conf b ∧ a ≤ b))

@[simp]
theorem mem_rankedCandidates_iff {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) (j : Fin N_U) :
    j ∈ rankedCandidates pool conf τ ↔ j ∈ confidentCandidates pool conf τ := by
  rw [rankedCandidates, (List.mergeSort_perm _ _).mem_iff, Finset.mem_sort]

/-- The ranked candidate list contains no duplicate indices. -/
theorem rankedCandidates_nodup {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) :
    (rankedCandidates pool conf τ).Nodup := by
  rw [rankedCandidates, (List.mergeSort_perm _ _).nodup_iff]
  exact Finset.sort_nodup _ _

/-- Top-`k` confident candidates selected by descending confidence. -/
noncomputable def selectTopKPseudo {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) (k : ℕ) : Finset (Fin N_U) :=
  ((rankedCandidates pool conf τ).take k).toFinset

@[simp]
theorem selectTopKPseudo_zero {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) :
    selectTopKPseudo pool conf τ 0 = ∅ := by
  simp [selectTopKPseudo]

/-- Every element selected by `selectTopKPseudo` belongs to `confidentCandidates`. -/
theorem selectTopKPseudo_subset_confidentCandidates {N_U : ℕ}
    (pool : Finset (Fin N_U)) (conf : Fin N_U → ℝ) (τ : ℝ) (k : ℕ) :
    selectTopKPseudo pool conf τ k ⊆ confidentCandidates pool conf τ := by
  intro j hj
  rw [selectTopKPseudo, List.mem_toFinset] at hj
  exact (mem_rankedCandidates_iff pool conf τ j).mp (List.mem_of_mem_take hj)

/-- Every element selected by `selectTopKPseudo` belongs to `pool`. -/
theorem selectTopKPseudo_subset_pool {N_U : ℕ}
    (pool : Finset (Fin N_U)) (conf : Fin N_U → ℝ) (τ : ℝ) (k : ℕ) :
    selectTopKPseudo pool conf τ k ⊆ pool := by
  intro j hj
  exact confidentCandidates_subset_pool pool conf τ
    (selectTopKPseudo_subset_confidentCandidates pool conf τ k hj)

/-- Every element selected by `selectTopKPseudo` has confidence strictly above `τ`. -/
theorem lt_conf_of_mem_selectTopKPseudo {N_U : ℕ}
    (pool : Finset (Fin N_U)) (conf : Fin N_U → ℝ) (τ : ℝ) (k : ℕ) :
    ∀ j ∈ selectTopKPseudo pool conf τ k, τ < conf j := by
  intro j hj
  exact ((mem_confidentCandidates_iff pool conf τ j).mp
    (selectTopKPseudo_subset_confidentCandidates pool conf τ k hj)).2

/-- At most `k` candidates are selected by `selectTopKPseudo`. -/
theorem card_selectTopKPseudo_le {N_U : ℕ}
    (pool : Finset (Fin N_U)) (conf : Fin N_U → ℝ) (τ : ℝ) (k : ℕ) :
    (selectTopKPseudo pool conf τ k).card ≤ k :=
  (List.toFinset_card_le _).trans (List.length_take_le k _)

/-- When `0 < k` and `confidentCandidates` is nonempty, `selectTopKPseudo` is nonempty. -/
theorem selectTopKPseudo_nonempty {N_U : ℕ}
    (pool : Finset (Fin N_U)) (conf : Fin N_U → ℝ) (τ : ℝ) (k : ℕ)
    (hk : 0 < k) (hne : (confidentCandidates pool conf τ).Nonempty) :
    (selectTopKPseudo pool conf τ k).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have hxRanked : x ∈ rankedCandidates pool conf τ :=
    (mem_rankedCandidates_iff pool conf τ x).mpr hx
  have hLenPos : 0 < ((rankedCandidates pool conf τ).take k).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨hk, List.length_pos_of_mem hxRanked⟩
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hLenPos
  exact ⟨y, List.mem_toFinset.mpr hy⟩

private lemma rankCmp_total {N_U : ℕ} (conf : Fin N_U → ℝ) (a b : Fin N_U) :
    (let _ := Classical.propDecidable
     (decide (conf b < conf a ∨ (conf a = conf b ∧ a ≤ b)) ||
      decide (conf a < conf b ∨ (conf b = conf a ∧ b ≤ a)))) = true := by
  classical
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (conf a) (conf b) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨heq, hab⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
  · exact Or.inl (Or.inl hgt)

private lemma rankCmp_trans {N_U : ℕ} (conf : Fin N_U → ℝ) (a b c : Fin N_U) :
    (let _ := Classical.propDecidable
     decide (conf b < conf a ∨ (conf a = conf b ∧ a ≤ b))) = true →
    (let _ := Classical.propDecidable
     decide (conf c < conf b ∨ (conf b = conf c ∧ b ≤ c))) = true →
    (let _ := Classical.propDecidable
     decide (conf c < conf a ∨ (conf a = conf c ∧ a ≤ c))) = true := by
  classical
  simp only [decide_eq_true_eq]
  rintro (hab | ⟨habEq, habLe⟩) (hbc | ⟨hbcEq, hbcLe⟩)
  · exact Or.inl (hbc.trans hab)
  · exact Or.inl (hbcEq ▸ hab)
  · exact Or.inl (habEq ▸ hbc)
  · exact Or.inr ⟨habEq.trans hbcEq, habLe.trans hbcLe⟩

private lemma rankedCandidates_pairwise {N_U : ℕ} (pool : Finset (Fin N_U))
    (conf : Fin N_U → ℝ) (τ : ℝ) :
    (rankedCandidates pool conf τ).Pairwise
      (fun a b ↦ conf b < conf a ∨ (conf a = conf b ∧ a ≤ b)) := by
  have hRaw := List.pairwise_mergeSort (rankCmp_trans conf) (rankCmp_total conf)
    ((confidentCandidates pool conf τ).sort (· ≤ ·))
  refine hRaw.imp ?_
  intro a b hab
  classical
  simpa [decide_eq_true_eq] using hab

/-- Every candidate selected by `selectTopKPseudo` has confidence at least as high as any
unselected confident candidate. -/
theorem selectTopKPseudo_top_conf {N_U : ℕ}
    (pool : Finset (Fin N_U)) (conf : Fin N_U → ℝ) (τ : ℝ) (k : ℕ)
    {x y : Fin N_U} (hx : x ∈ selectTopKPseudo pool conf τ k)
    (hy : y ∈ confidentCandidates pool conf τ \ selectTopKPseudo pool conf τ k) :
    conf y ≤ conf x := by
  rw [Finset.mem_sdiff, selectTopKPseudo, List.mem_toFinset] at hy
  rw [selectTopKPseudo, List.mem_toFinset] at hx
  set l := rankedCandidates pool conf τ
  have hyRanked : y ∈ l := (mem_rankedCandidates_iff pool conf τ y).mpr hy.1
  have hyDrop : y ∈ l.drop k := by
    have hyApp : y ∈ l.take k ++ l.drop k := by
      simpa [List.take_append_drop] using hyRanked
    exact (List.mem_append.mp hyApp).resolve_left hy.2
  have hAppPair : (l.take k ++ l.drop k).Pairwise
      (fun a b ↦ conf b < conf a ∨ (conf a = conf b ∧ a ≤ b)) := by
    simpa [List.take_append_drop] using rankedCandidates_pairwise pool conf τ
  rcases (List.pairwise_append.mp hAppPair).2.2 x hx y hyDrop with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

/-- Top-`k` unlabeled indices selected by modality 1 (`h₁`) to pseudo-label modality 2. -/
noncomputable def pseudoPoolForTwo {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (st : CoTrainingState X₁ X₂ N_U) : Finset (Fin N_U) :=
  selectTopKPseudo st.pool (fun j ↦ (predict₁ st.h₁ j).2)
    params.tauPseudo params.kPseudo

/-- Unfolding lemma for `pseudoPoolForTwo`. -/
theorem pseudoPoolForTwo_def {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (st : CoTrainingState X₁ X₂ N_U) :
    pseudoPoolForTwo params predict₁ st =
      selectTopKPseudo st.pool (fun j ↦ (predict₁ st.h₁ j).2)
        params.tauPseudo params.kPseudo := rfl

/-- Every index in `pseudoPoolForTwo` belongs to `st.pool`. -/
theorem pseudoPoolForTwo_subset_pool {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (st : CoTrainingState X₁ X₂ N_U) :
    pseudoPoolForTwo params predict₁ st ⊆ st.pool :=
  selectTopKPseudo_subset_pool st.pool _ _ _

/-- Top-`k` unlabeled indices selected by modality 2 (`h₂`) to pseudo-label modality 1. -/
noncomputable def pseudoPoolForOne {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (st : CoTrainingState X₁ X₂ N_U) : Finset (Fin N_U) :=
  selectTopKPseudo st.pool (fun j ↦ (predict₂ st.h₂ j).2)
    params.tauPseudo params.kPseudo

/-- Unfolding lemma for `pseudoPoolForOne`. -/
theorem pseudoPoolForOne_def {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (st : CoTrainingState X₁ X₂ N_U) :
    pseudoPoolForOne params predict₂ st =
      selectTopKPseudo st.pool (fun j ↦ (predict₂ st.h₂ j).2)
        params.tauPseudo params.kPseudo := rfl

/-- Every index in `pseudoPoolForOne` belongs to `st.pool`. -/
theorem pseudoPoolForOne_subset_pool {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (st : CoTrainingState X₁ X₂ N_U) :
    pseudoPoolForOne params predict₂ st ⊆ st.pool :=
  selectTopKPseudo_subset_pool st.pool _ _ _

/-- Execute one round of multimodal co-training: if `st.halted` or no confident candidates are
selected by either view, mark `halted := true`; otherwise sequentially update `h₁` using frozen
`h₂` and pre-round `st.h₂` pseudo-labels on `pseudoPoolForOne`, update `h₂` using frozen `h₁'`
and pre-round `st.h₁` pseudo-labels on `pseudoPoolForTwo`, remove all selected indices from
`st.pool`, and increment `activeRounds`. -/
noncomputable def coTrainingStep {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U) : CoTrainingState X₁ X₂ N_U :=
  let selForOne := pseudoPoolForOne params predict₂ st
  let selForTwo := pseudoPoolForTwo params predict₁ st
  if st.halted ∨ selForOne ∪ selForTwo = ∅ then
    { st with halted := true }
  else
    let h₁' := update₁ st.h₁ st.h₂ selForOne (fun j ↦ (predict₂ st.h₂ j).1)
    let h₂' := update₂ st.h₂ h₁' selForTwo (fun j ↦ (predict₁ st.h₁ j).1)
    { h₁ := h₁'
      h₂ := h₂'
      pool := st.pool \ (selForOne ∪ selForTwo)
      activeRounds := st.activeRounds + 1
      halted := false }

private lemma coTrainingStep_eq_halted {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U)
    (h : st.halted ∨
      pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅) :
    coTrainingStep params predict₁ predict₂ update₁ update₂ st =
      { st with halted := true } := by
  simp only [coTrainingStep, h, ↓reduceIte]

/-- When both views select no confident candidates, `coTrainingStep` halts without modifying
the classifiers, pool, or `activeRounds`. -/
theorem coTrainingStep_of_empty_selection {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U)
    (hEmpty :
      pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅) :
    coTrainingStep params predict₁ predict₂ update₁ update₂ st =
      { st with halted := true } := by
  by_cases hCond :
      st.halted ∨ pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅
  · exact coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st hCond
  · exact False.elim (hCond (Or.inr hEmpty))

/-- Explicit state transition of `coTrainingStep` in an active round (`¬ st.halted` and
nonempty pseudo-label selection). -/
theorem coTrainingStep_of_active {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U)
    (hHalted : ¬ st.halted)
    (hNonempty :
      (pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st).Nonempty) :
    coTrainingStep params predict₁ predict₂ update₁ update₂ st =
      let selForOne := pseudoPoolForOne params predict₂ st
      let selForTwo := pseudoPoolForTwo params predict₁ st
      let h₁' := update₁ st.h₁ st.h₂ selForOne (fun j ↦ (predict₂ st.h₂ j).1)
      let h₂' := update₂ st.h₂ h₁' selForTwo (fun j ↦ (predict₁ st.h₁ j).1)
      { h₁ := h₁'
        h₂ := h₂'
        pool := st.pool \ (selForOne ∪ selForTwo)
        activeRounds := st.activeRounds + 1
        halted := false } := by
  by_cases hCond :
      st.halted ∨ pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅
  · exact False.elim (hCond.elim hHalted hNonempty.ne_empty)
  · simp only [coTrainingStep, hCond, ↓reduceIte]

/-- Execute up to `K` rounds of multimodal co-training starting from `st₀`. -/
noncomputable def runCoTraining {X₁ X₂ : Type*} {N_U : ℕ}
    (K : ℕ) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U) : CoTrainingState X₁ X₂ N_U :=
  Nat.iterate (coTrainingStep params predict₁ predict₂ update₁ update₂) K st₀

@[simp]
theorem runCoTraining_zero {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U) :
    runCoTraining 0 params predict₁ predict₂ update₁ update₂ st₀ = st₀ := rfl

@[simp]
theorem runCoTraining_succ {X₁ X₂ : Type*} {N_U : ℕ}
    (K : ℕ) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U) :
    runCoTraining (K + 1) params predict₁ predict₂ update₁ update₂ st₀ =
      runCoTraining K params predict₁ predict₂ update₁ update₂
        (coTrainingStep params predict₁ predict₂ update₁ update₂ st₀) := rfl

/-- Right-associative step recurrence for `runCoTraining`. -/
theorem runCoTraining_succ_apply {X₁ X₂ : Type*} {N_U : ℕ}
    (K : ℕ) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U) :
    runCoTraining (K + 1) params predict₁ predict₂ update₁ update₂ st₀ =
      coTrainingStep params predict₁ predict₂ update₁ update₂
        (runCoTraining K params predict₁ predict₂ update₁ update₂ st₀) := by
  induction K generalizing st₀ with
  | zero => rfl
  | succ K ih =>
    rw [runCoTraining_succ, ih (coTrainingStep params predict₁ predict₂ update₁ update₂ st₀),
      ← runCoTraining_succ]

/-- Each co-training step shrinks or preserves the unlabeled pool. -/
theorem coTrainingStep_pool_subset {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U) :
    (coTrainingStep params predict₁ predict₂ update₁ update₂ st).pool ⊆ st.pool := by
  by_cases hH : st.halted
  · rw [coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st (Or.inl hH)]
  · by_cases hE :
        pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅
    · rw [coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st (Or.inr hE)]
    · rw [coTrainingStep_of_active params predict₁ predict₂ update₁ update₂ st hH
        (Finset.nonempty_iff_ne_empty.mpr hE)]
      exact Finset.sdiff_subset

/-- In an active round (`¬ st.halted` and nonempty pseudo-label selection), the updated unlabeled
pool is disjoint from the newly selected pseudo-labeled indices. -/
theorem coTrainingStep_disjoint_selected {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U)
    (hHalted : ¬ st.halted)
    (hNonempty :
      (pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st).Nonempty) :
    Disjoint (coTrainingStep params predict₁ predict₂ update₁ update₂ st).pool
      (pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st) := by
  by_cases hCond :
      st.halted ∨ pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅
  · exact False.elim (hCond.elim hHalted hNonempty.ne_empty)
  · have hH : ¬ st.halted := fun h ↦ hCond (Or.inl h)
    have hNe :
        (pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h ↦ hCond (Or.inr h)
    rw [coTrainingStep_of_active params predict₁ predict₂ update₁ update₂ st hH hNe]
    exact Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 hx2

/-- In an active round (`¬ st.halted` and nonempty pseudo-label selection), the cardinality of
the unlabeled pool strictly decreases. -/
theorem coTrainingStep_pool_card_lt {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U)
    (hHalted : ¬ st.halted)
    (hNonempty :
      (pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st).Nonempty) :
    (coTrainingStep params predict₁ predict₂ update₁ update₂ st).pool.card < st.pool.card := by
  by_cases hCond :
      st.halted ∨ pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅
  · exact False.elim (hCond.elim hHalted hNonempty.ne_empty)
  · have hH : ¬ st.halted := fun h ↦ hCond (Or.inl h)
    have hNe :
        (pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h ↦ hCond (Or.inr h)
    rw [coTrainingStep_of_active params predict₁ predict₂ update₁ update₂ st hH hNe]
    have hSub :
        pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st ⊆ st.pool :=
      Finset.union_subset
        (pseudoPoolForOne_subset_pool params predict₂ st)
        (pseudoPoolForTwo_subset_pool params predict₁ st)
    exact Finset.card_lt_card (Finset.sdiff_ssubset hSub hNe)

/-- Once halted, `coTrainingStep` is a fixed point. -/
theorem coTrainingStep_of_halted {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U)
    (hHalted : st.halted = true) :
    coTrainingStep params predict₁ predict₂ update₁ update₂ st = st := by
  rw [coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st (Or.inl hHalted)]
  ext <;> simp [hHalted]

/-- Once halted, `runCoTraining` leaves the state unchanged for any number of rounds. -/
theorem runCoTraining_of_halted {X₁ X₂ : Type*} {N_U : ℕ}
    (K : ℕ) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U)
    (hHalted : st₀.halted = true) :
    runCoTraining K params predict₁ predict₂ update₁ update₂ st₀ = st₀ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [runCoTraining_succ, coTrainingStep_of_halted params predict₁ predict₂ update₁ update₂
      st₀ hHalted]
    exact ih

/-- Running `K` rounds of co-training leaves the unlabeled pool as a subset of the initial pool. -/
theorem runCoTraining_pool_subset {X₁ X₂ : Type*} {N_U : ℕ}
    (K : ℕ) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U) :
    (runCoTraining K params predict₁ predict₂ update₁ update₂ st₀).pool ⊆ st₀.pool := by
  induction K generalizing st₀ with
  | zero => exact Finset.Subset.rfl
  | succ K ih =>
    rw [runCoTraining_succ]
    exact Finset.Subset.trans
      (ih (coTrainingStep params predict₁ predict₂ update₁ update₂ st₀))
      (coTrainingStep_pool_subset params predict₁ predict₂ update₁ update₂ st₀)

private lemma coTrainingStep_pool_card_add_activeRounds {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U) :
    (coTrainingStep params predict₁ predict₂ update₁ update₂ st).pool.card +
        (coTrainingStep params predict₁ predict₂ update₁ update₂ st).activeRounds ≤
      st.pool.card + st.activeRounds := by
  by_cases hH : st.halted
  · rw [coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st (Or.inl hH)]
  · by_cases hE :
        pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅
    · rw [coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st (Or.inr hE)]
    · have hNe :
          (pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hE
      have hLt := coTrainingStep_pool_card_lt params predict₁ predict₂ update₁ update₂ st hH hNe
      have hRounds :
          (coTrainingStep params predict₁ predict₂ update₁ update₂ st).activeRounds =
            st.activeRounds + 1 := by
        rw [coTrainingStep_of_active params predict₁ predict₂ update₁ update₂ st hH hNe]
      omega

/-- The sum `pool.card + activeRounds` is non-increasing over `K` rounds of co-training. -/
theorem runCoTraining_pool_card_add_activeRounds {X₁ X₂ : Type*} {N_U : ℕ}
    (K : ℕ) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U) :
    (runCoTraining K params predict₁ predict₂ update₁ update₂ st₀).pool.card +
        (runCoTraining K params predict₁ predict₂ update₁ update₂ st₀).activeRounds ≤
      st₀.pool.card + st₀.activeRounds := by
  induction K generalizing st₀ with
  | zero => exact le_rfl
  | succ K ih =>
    rw [runCoTraining_succ]
    exact le_trans
      (ih (coTrainingStep params predict₁ predict₂ update₁ update₂ st₀))
      (coTrainingStep_pool_card_add_activeRounds params predict₁ predict₂ update₁ update₂ st₀)

private lemma coTrainingStep_activeRounds_le {X₁ X₂ : Type*} {N_U : ℕ}
    (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st : CoTrainingState X₁ X₂ N_U) :
    (coTrainingStep params predict₁ predict₂ update₁ update₂ st).activeRounds ≤
      st.activeRounds + 1 := by
  by_cases hH : st.halted
  · rw [coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st (Or.inl hH)]
    exact Nat.le_succ _
  · by_cases hE :
        pseudoPoolForOne params predict₂ st ∪ pseudoPoolForTwo params predict₁ st = ∅
    · rw [coTrainingStep_eq_halted params predict₁ predict₂ update₁ update₂ st (Or.inr hE)]
      exact Nat.le_succ _
    · rw [coTrainingStep_of_active params predict₁ predict₂ update₁ update₂ st hH
        (Finset.nonempty_iff_ne_empty.mpr hE)]

private lemma runCoTraining_activeRounds_le_add {X₁ X₂ : Type*} {N_U : ℕ}
    (K : ℕ) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool))
    (st₀ : CoTrainingState X₁ X₂ N_U) :
    (runCoTraining K params predict₁ predict₂ update₁ update₂ st₀).activeRounds ≤
      st₀.activeRounds + K := by
  induction K generalizing st₀ with
  | zero => simp
  | succ K ih =>
    rw [runCoTraining_succ]
    have h1 := ih (coTrainingStep params predict₁ predict₂ update₁ update₂ st₀)
    have h2 := coTrainingStep_activeRounds_le params predict₁ predict₂ update₁ update₂ st₀
    omega

/-- Starting from `initCoTrainingState N_U h₁₀ h₂₀`, the number of completed active co-training
rounds after `K` iterations is bounded above by `min K N_U`. -/
theorem runCoTraining_activeRounds_le {X₁ X₂ : Type*} (N_U K : ℕ)
    (h₁₀ : X₁ → Bool) (h₂₀ : X₂ → Bool) (params : CoTrainingParams)
    (predict₁ : (X₁ → Bool) → Fin N_U → Bool × ℝ)
    (predict₂ : (X₂ → Bool) → Fin N_U → Bool × ℝ)
    (update₁ : (X₁ → Bool) → (X₂ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₁ → Bool))
    (update₂ : (X₂ → Bool) → (X₁ → Bool) → Finset (Fin N_U) →
      (Fin N_U → Bool) → (X₂ → Bool)) :
    (runCoTraining K params predict₁ predict₂ update₁ update₂
      (initCoTrainingState N_U h₁₀ h₂₀)).activeRounds ≤ min K N_U := by
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · simpa using runCoTraining_activeRounds_le_add K params predict₁ predict₂ update₁ update₂
      (initCoTrainingState N_U h₁₀ h₂₀)
  · have hSum := runCoTraining_pool_card_add_activeRounds K params predict₁ predict₂
      update₁ update₂ (initCoTrainingState N_U h₁₀ h₂₀)
    simp only [initCoTrainingState_pool, Finset.card_univ, Fintype.card_fin,
      initCoTrainingState_activeRounds, add_zero] at hSum
    omega

end Papers.arxiv_2510_07509
