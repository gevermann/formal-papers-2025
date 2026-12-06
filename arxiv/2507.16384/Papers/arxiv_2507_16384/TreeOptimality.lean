module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sturma, Michèle Wigger, "Typicality
   with Feedback", arXiv:2507.16384 (v1), https://arxiv.org/abs/2507.16384v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16384.FeedbackTypes

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Labeled Feedback Trees and Well-Ordered Reduction

Formalization of the tree representation and Stage 1 well-ordered reduction from Section 2.1.1
and Appendix A of *Typicality with Feedback* (`arXiv:2507.16384v1`).

## Main declarations

- `LabeledTree`, `strategyTreeEquiv`: bijection between `FeedbackStrategy X Y n` and full
  `|Y|`-ary `X`-labeled trees of depth `n`.
- `treeLeafInputs`, `treeScore`, `treeWeight`, `treeSuccessProb`,
  `treeSuccessProb_strategyTreeEquiv`: tree formulation of the exceedance probability.
- `IsWellOrdered`: trees in which only nodes labeled `a` can have descendants labeled `a`.
- `augmentTree`, `expected_treeSuccessProb_augmentTree`, `exists_treeSuccessProb_le_augmentTree`:
  random subtree augmentation preserving expected success probability.
- `wellOrderedPotential`, `wellOrderedPotential_augmentTree_lt`,
  `exists_isWellOrdered_treeSuccessProb_le`: Stage 1 reduction to well-ordered trees.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Section 2.1.1 (`main.tex:207-274`): `LabeledTree`, `strategyTreeEquiv`, `treeScore`, `treeWeight`,
  `treeSuccessProb` (`main.tex:265`), `treeSuccessProb_strategyTreeEquiv`.
- Stage 1 (`main.tex:276-310`) and Appendix A (`main.tex:597-659`):
  `IsWellOrdered`, `augmentTree`, `expected_treeSuccessProb_augmentTree` (`main.tex:307`),
  `wellOrderedPotential`, `exists_isWellOrdered_treeSuccessProb_le`.
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2507_16384

/-! ### Labeled trees and correspondence with feedback strategies -/

section LabeledTrees

variable {X Y : Type*}

/-- Full `|Y|`-ary rooted tree of depth `n` whose internal nodes at depth `k : Fin n` (indexed
by root-to-node edge paths `Fin k.1 → Y`) carry input labels in `X`. -/
@[ext, nolint defsWithUnderscore]
structure LabeledTree (X Y : Type*) (n : ℕ) where
  /-- Label assigned to the node at depth `k` reached along path `Fin k.1 → Y`. -/
  label : ∀ k : Fin n, (Fin k.1 → Y) → X

attribute [nolint defsWithUnderscore] LabeledTree.label

/-- Equivalence between causal feedback strategies and labeled full `|Y|`-ary trees of
depth `n`. -/
@[expose, nolint defsWithUnderscore]
def strategyTreeEquiv {n : ℕ} : FeedbackStrategy X Y n ≃ LabeledTree X Y n where
  toFun h := ⟨h⟩
  invFun T := T.label
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `strategyTreeEquiv` on a strategy. -/
@[simp, grind =]
theorem strategyTreeEquiv_apply {n : ℕ} (h : FeedbackStrategy X Y n) (k : Fin n)
    (p : Fin k.1 → Y) : (strategyTreeEquiv h).label k p = h k p := rfl

/-- Evaluation of `strategyTreeEquiv.symm` on a labeled tree. -/
@[simp, grind =]
theorem strategyTreeEquiv_symm_apply {n : ℕ} (T : LabeledTree X Y n) (k : Fin n)
    (p : Fin k.1 → Y) : strategyTreeEquiv.symm T k p = T.label k p := rfl

/-- Sequence of node labels along the root-to-leaf path `y : Fin n → Y` in tree `T`. -/
@[expose, nolint defsWithUnderscore]
def treeLeafInputs {n : ℕ} (T : LabeledTree X Y n) (y : Fin n → Y) (i : Fin n) : X :=
  T.label i (fun j : Fin i.1 ↦ y ⟨j.1, j.2.trans i.isLt⟩)

/-- Definitional unfolding of `treeLeafInputs`. -/
lemma treeLeafInputs_def {n : ℕ} (T : LabeledTree X Y n) (y : Fin n → Y) (i : Fin n) :
    treeLeafInputs T y i = T.label i (fun j : Fin i.1 ↦ y ⟨j.1, j.2.trans i.isLt⟩) := rfl

/-- `treeLeafInputs` on `strategyTreeEquiv h` coincides with `strategyInputs h`. -/
@[simp, grind =]
theorem treeLeafInputs_strategyTreeEquiv {n : ℕ} (h : FeedbackStrategy X Y n)
    (y : Fin n → Y) (i : Fin n) :
    treeLeafInputs (strategyTreeEquiv h) y i = strategyInputs h y i := by
  rw [treeLeafInputs_def, strategyInputs_def, strategyTreeEquiv_apply]

/-- `treeLeafInputs T` coincides with `strategyInputs (strategyTreeEquiv.symm T)`. -/
theorem treeLeafInputs_eq_strategyInputs_symm {n : ℕ} (T : LabeledTree X Y n)
    (y : Fin n → Y) (i : Fin n) :
    treeLeafInputs T y i = strategyInputs (strategyTreeEquiv.symm T) y i := by
  rw [treeLeafInputs_def, strategyInputs_def, strategyTreeEquiv_symm_apply]

/-- Cumulative deviation score `s_n(y^n, T)` along leaf `y : Fin n → Y`. -/
@[expose, nolint defsWithUnderscore]
def treeScore [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (T : LabeledTree X Y n) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n,
    if treeLeafInputs T y i = a then
      ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)
    else 0

/-- Definitional unfolding of `treeScore`. -/
lemma treeScore_def [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (a : X) (b : Y) (T : LabeledTree X Y n) (y : Fin n → Y) :
    treeScore W a b T y =
      ∑ i : Fin n,
        if treeLeafInputs T y i = a then
          ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal)
        else 0 := rfl

/-- `treeScore` on `strategyTreeEquiv h` coincides with `feedbackScore W a b h`. -/
@[simp, grind =]
theorem treeScore_strategyTreeEquiv [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    {n : ℕ} (a : X) (b : Y) (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    treeScore W a b (strategyTreeEquiv h) y = feedbackScore W a b h y := by
  rw [treeScore_def, feedbackScore_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [treeLeafInputs_strategyTreeEquiv]

/-- `treeScore` on `T` coincides with `feedbackScore` of `strategyTreeEquiv.symm T`. -/
theorem treeScore_eq_feedbackScore_symm [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (T : LabeledTree X Y n)
    (y : Fin n → Y) :
    treeScore W a b T y = feedbackScore W a b (strategyTreeEquiv.symm T) y := by
  rw [← treeScore_strategyTreeEquiv, Equiv.apply_symm_apply]

/-- Channel probability weight `∏ i, W(y_i | x_i(y^{i-1}))` along leaf `y` in tree `T`. -/
@[expose, nolint defsWithUnderscore]
def treeWeight (W : DiscreteChannel X Y) {n : ℕ} (T : LabeledTree X Y n)
    (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, (W (treeLeafInputs T y i) (y i)).toReal

/-- Definitional unfolding of `treeWeight`. -/
lemma treeWeight_def (W : DiscreteChannel X Y) {n : ℕ} (T : LabeledTree X Y n)
    (y : Fin n → Y) :
    treeWeight W T y = ∏ i : Fin n, (W (treeLeafInputs T y i) (y i)).toReal := rfl

/-- Every `treeWeight` is nonnegative. -/
theorem treeWeight_nonneg (W : DiscreteChannel X Y) {n : ℕ} (T : LabeledTree X Y n)
    (y : Fin n → Y) : 0 ≤ treeWeight W T y := by
  rw [treeWeight_def]
  exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `treeWeight` on `strategyTreeEquiv h` equals `(feedbackOutputPMF W h y).toReal`. -/
theorem treeWeight_strategyTreeEquiv [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (h : FeedbackStrategy X Y n) (y : Fin n → Y) :
    treeWeight W (strategyTreeEquiv h) y = (feedbackOutputPMF W h y).toReal := by
  rw [treeWeight_def, toReal_feedbackOutputPMF_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [treeLeafInputs_strategyTreeEquiv]

/-- `treeWeight W T y` equals `(feedbackOutputPMF W (strategyTreeEquiv.symm T) y).toReal`. -/
theorem treeWeight_eq_toReal_feedbackOutputPMF [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (T : LabeledTree X Y n) (y : Fin n → Y) :
    treeWeight W T y = (feedbackOutputPMF W (strategyTreeEquiv.symm T) y).toReal := by
  rw [← treeWeight_strategyTreeEquiv, Equiv.apply_symm_apply]

/-- Total `treeWeight` over all leaves `Fin n → Y` is `1`. -/
theorem sum_treeWeight_eq_one [Fintype Y] (W : DiscreteChannel X Y) {n : ℕ}
    (T : LabeledTree X Y n) : ∑ y : Fin n → Y, treeWeight W T y = 1 := by
  simp_rw [treeWeight_eq_toReal_feedbackOutputPMF]
  exact PMF.sum_toReal_eq_one (feedbackOutputPMF W (strategyTreeEquiv.symm T))

/-- Tree exceedance probability `P(T) = ∑_{y^n : |s_n(y^n, T)| > n μ} ∏_i W(y_i | x_i)`. -/
@[expose, nolint defsWithUnderscore]
def treeSuccessProb [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ) (T : LabeledTree X Y n) : ℝ :=
  ∑ y : Fin n → Y, if |treeScore W a b T y| > (n : ℝ) * μ then treeWeight W T y else 0

/-- Definitional unfolding of `treeSuccessProb`. -/
lemma treeSuccessProb_def [Fintype Y] [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y)
    {n : ℕ} (a : X) (b : Y) (μ : ℝ) (T : LabeledTree X Y n) :
    treeSuccessProb W a b μ T =
      ∑ y : Fin n → Y, if |treeScore W a b T y| > (n : ℝ) * μ then treeWeight W T y else 0 :=
  rfl

/-- Every `treeSuccessProb` is nonnegative. -/
theorem treeSuccessProb_nonneg [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ) (T : LabeledTree X Y n) :
    0 ≤ treeSuccessProb W a b μ T := by
  rw [treeSuccessProb_def]
  exact Finset.sum_nonneg fun y _ ↦ by
    split_ifs
    · exact treeWeight_nonneg W T y
    · exact le_rfl

/-- Every `treeSuccessProb` is at most `1`. -/
theorem treeSuccessProb_le_one [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ) (T : LabeledTree X Y n) :
    treeSuccessProb W a b μ T ≤ 1 := by
  rw [treeSuccessProb_def, ← sum_treeWeight_eq_one W T]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact treeWeight_nonneg W T y

/-- Tree success probability of `strategyTreeEquiv h` equals `feedbackExceedProb W a b μ h`. -/
theorem treeSuccessProb_strategyTreeEquiv [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ)
    (h : FeedbackStrategy X Y n) :
    treeSuccessProb W a b μ (strategyTreeEquiv h) = feedbackExceedProb W a b μ h := by
  rw [treeSuccessProb_def, feedbackExceedProb_def]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [treeScore_strategyTreeEquiv, treeWeight_strategyTreeEquiv]

end LabeledTrees

/-! ### Prefix extensions, well-ordered trees, and augmented subtrees -/

section WellOrderedAndAugment

variable {X Y : Type*}

/-- Predicate stating that path `p : Fin k → Y` extends prefix `p₀ : Fin k₀ → Y`. -/
@[expose, nolint defsWithUnderscore]
def ExtendsPrefix {k₀ k : ℕ} (p₀ : Fin k₀ → Y) (p : Fin k → Y) : Prop :=
  ∃ hk : k₀ ≤ k, ∀ j : Fin k₀, p ⟨j.1, j.2.trans_le hk⟩ = p₀ j

/-- Definitional unfolding of `ExtendsPrefix`. -/
lemma extendsPrefix_def {k₀ k : ℕ} (p₀ : Fin k₀ → Y) (p : Fin k → Y) :
    ExtendsPrefix p₀ p ↔ ∃ hk : k₀ ≤ k, ∀ j : Fin k₀, p ⟨j.1, j.2.trans_le hk⟩ = p₀ j :=
  Iff.rfl

/-- Every path extends itself. -/
theorem extendsPrefix_self {k : ℕ} (p : Fin k → Y) : ExtendsPrefix p p :=
  ⟨le_rfl, fun _ ↦ rfl⟩

/-- `Fin.snoc p₀ y₀` extends `p₀`. -/
theorem extendsPrefix_snoc {k : ℕ} (p₀ : Fin k → Y) (y₀ : Y) :
    ExtendsPrefix p₀ (Fin.snoc p₀ y₀) :=
  ⟨Nat.le_succ k, fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Y) y₀ p₀ j⟩

/-- If `p : Fin k → Y` does not extend `p₀`, neither does any strict prefix of `p`. -/
theorem not_extendsPrefix_restrict {k₀ m k : ℕ} (hm : m ≤ k) {p₀ : Fin k₀ → Y}
    {p : Fin k → Y} (hnot : ¬ ExtendsPrefix p₀ p) :
    ¬ ExtendsPrefix p₀ (fun j : Fin m ↦ p ⟨j.1, j.2.trans_le hm⟩) := by
  intro ⟨hk₀m, hpre⟩
  exact hnot ⟨hk₀m.trans hm, fun j ↦ hpre j⟩

/-- A labeled tree is well-ordered for `a` if only nodes labeled `a` can have descendants
labeled `a`. -/
@[expose, nolint defsWithUnderscore]
def IsWellOrdered {n : ℕ} (a : X) (T : LabeledTree X Y n) : Prop :=
  ∀ (k₁ k₂ : Fin n) (hk : k₁.1 ≤ k₂.1) (p₁ : Fin k₁.1 → Y) (p₂ : Fin k₂.1 → Y),
    (∀ j : Fin k₁.1, p₂ ⟨j.1, j.2.trans_le hk⟩ = p₁ j) →
      T.label k₂ p₂ = a → T.label k₁ p₁ = a

/-- Characterization of `IsWellOrdered` via restricted descendant paths. -/
theorem isWellOrdered_iff {n : ℕ} (a : X) (T : LabeledTree X Y n) :
    IsWellOrdered a T ↔
      ∀ (k₁ k₂ : Fin n) (hk : k₁.1 ≤ k₂.1) (p : Fin k₂.1 → Y),
        T.label k₂ p = a → T.label k₁ (fun j : Fin k₁.1 ↦ p ⟨j.1, j.2.trans_le hk⟩) = a := by
  constructor
  · intro hwo k₁ k₂ hk p hp
    exact hwo k₁ k₂ hk _ p (fun _ ↦ rfl) hp
  · intro hwo k₁ k₂ hk p₁ p₂ hpre hp₂
    have hfun : p₁ = fun j : Fin k₁.1 ↦ p₂ ⟨j.1, j.2.trans_le hk⟩ :=
      funext fun j ↦ (hpre j).symm
    rw [hfun]
    exact hwo k₁ k₂ hk p₂ hp₂

/-- Every ancestor of a node labeled `a` in a well-ordered tree is labeled `a`. -/
theorem IsWellOrdered.label_ancestor {n : ℕ} {a : X} {T : LabeledTree X Y n}
    (hwo : IsWellOrdered a T) {k₁ k₂ : Fin n} (hk : k₁.1 ≤ k₂.1) {p : Fin k₂.1 → Y}
    (hp : T.label k₂ p = a) :
    T.label k₁ (fun j : Fin k₁.1 ↦ p ⟨j.1, j.2.trans_le hk⟩) = a :=
  (isWellOrdered_iff a T).mp hwo k₁ k₂ hk p hp

/-- Insert symbol `y'` at index `m ≤ k` into `p : Fin k → Y`, producing a path of length
`k + 1`. -/
@[expose, nolint defsWithUnderscore]
def insertSymbol {k : ℕ} (m : ℕ) (hm : m ≤ k) (y' : Y) (p : Fin k → Y) :
    Fin (k + 1) → Y :=
  fun i ↦
    if hlt : i.1 < m then p ⟨i.1, hlt.trans_le hm⟩
    else if _ : i.1 = m then y'
    else p ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `insertSymbol`. -/
lemma insertSymbol_def {k : ℕ} (m : ℕ) (hm : m ≤ k) (y' : Y) (p : Fin k → Y) :
    insertSymbol m hm y' p = fun i ↦
      if hlt : i.1 < m then p ⟨i.1, hlt.trans_le hm⟩
      else if _ : i.1 = m then y'
      else p ⟨i.1 - 1, by omega⟩ := rfl

/-- Evaluation of `insertSymbol` below insertion index `m`. -/
@[simp, grind =]
theorem insertSymbol_apply_lt {k m : ℕ} (hm : m ≤ k) (y' : Y) (p : Fin k → Y)
    {i : Fin (k + 1)} (hi : i.1 < m) :
    insertSymbol m hm y' p i = p ⟨i.1, hi.trans_le hm⟩ := by
  rw [insertSymbol_def]
  dsimp only
  split_ifs
  rfl

/-- Evaluation of `insertSymbol` at insertion index `m`. -/
@[simp, grind =]
theorem insertSymbol_apply_eq {k m : ℕ} (hm : m ≤ k) (y' : Y) (p : Fin k → Y)
    {i : Fin (k + 1)} (hi : i.1 = m) :
    insertSymbol m hm y' p i = y' := by
  rw [insertSymbol_def]
  dsimp only
  split_ifs <;> first | rfl | omega

/-- Evaluation of `insertSymbol` above insertion index `m`. -/
theorem insertSymbol_apply_gt {k m : ℕ} (hm : m ≤ k) (y' : Y) (p : Fin k → Y)
    {i : Fin (k + 1)} (hi : m < i.1) :
    insertSymbol m hm y' p i = p ⟨i.1 - 1, by omega⟩ := by
  rw [insertSymbol_def]
  dsimp only
  split_ifs <;> first | rfl | omega

/-- Inserting `y'` at `m = k` recovers `Fin.snoc`. -/
@[simp, grind =]
theorem insertSymbol_snoc {k : ℕ} (y' : Y) (p : Fin k → Y) :
    insertSymbol k le_rfl y' p = Fin.snoc p y' := by
  ext i
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
  · rw [insertSymbol_apply_lt le_rfl y' p hlt]
    exact (Fin.snoc_castSucc (α := fun _ ↦ Y) y' p ⟨i.1, hlt⟩).symm
  · rw [insertSymbol_apply_eq le_rfl y' p heq]
    have hlast : i = Fin.last k := Fin.ext heq
    rw [hlast, Fin.snoc_last]

/-- Remove the symbol at index `m ≤ k` from `q : Fin (k + 1) → Y`. -/
private def removeSymbol {k : ℕ} (m : ℕ) (hm : m ≤ k) (q : Fin (k + 1) → Y) : Fin k → Y :=
  fun i ↦
    if hi : i.1 < m then q ⟨i.1, Nat.lt_trans hi (Nat.lt_succ_of_le hm)⟩
    else q ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩

private lemma removeSymbol_insertSymbol {k m : ℕ} (hm : m ≤ k) (y' : Y) (p : Fin k → Y) :
    removeSymbol m hm (insertSymbol m hm y' p) = p := by
  ext i
  dsimp [removeSymbol]
  split_ifs with hi
  · rw [insertSymbol_apply_lt hm y' p hi]
  · rw [insertSymbol_apply_gt hm y' p (by dsimp only; omega)]
    rfl

private lemma insertSymbol_removeSymbol {k m : ℕ} (hm : m ≤ k) {y' : Y}
    {q : Fin (k + 1) → Y} (hq : q ⟨m, Nat.lt_succ_of_le hm⟩ = y') :
    insertSymbol m hm y' (removeSymbol m hm q) = q := by
  ext i
  rcases lt_trichotomy i.1 m with hlt | heq | hgt
  · rw [insertSymbol_apply_lt hm y' _ hlt]
    dsimp [removeSymbol]
    split_ifs <;> rfl
  · rw [insertSymbol_apply_eq hm y' _ heq, ← hq]
    congr 1; exact Fin.ext heq.symm
  · rw [insertSymbol_apply_gt hm y' _ hgt]
    dsimp [removeSymbol]
    split_ifs
    · omega
    · congr 1; exact Fin.ext (by dsimp only; omega)

private lemma extendsPrefix_insertSymbol_iff {k₀ k : ℕ} (hm : k₀ ≤ k) (y' : Y)
    {p₀ : Fin k₀ → Y} {p : Fin k → Y} :
    ExtendsPrefix p₀ (insertSymbol k₀ hm y' p) ↔ ExtendsPrefix p₀ p := by
  constructor
  · intro ⟨_, h⟩
    refine ⟨hm, fun j ↦ ?_⟩
    have hj := h j
    rw [insertSymbol_apply_lt hm y' p j.isLt] at hj
    exact hj
  · intro ⟨_, h⟩
    exact ⟨hm.trans (Nat.le_succ k), fun j ↦ by
      rw [insertSymbol_apply_lt hm y' p j.isLt]; exact h j⟩

/-- Augmented realization `A_{y'}` replacing the subtree of `T` rooted at `(k₀, p₀)` with the
augmented `B_{y'}` subtree whose depth-`n - 1` nodes carry label `a_tilde`. -/
@[nolint defsWithUnderscore]
def augmentTree {n : ℕ} (T : LabeledTree X Y n) (k₀ : Fin n) (p₀ : Fin k₀.1 → Y)
    (a_tilde : X) (y' : Y) : LabeledTree X Y n :=
  ⟨fun k p ↦ by
    classical
    exact
      if hk₀k : k₀.1 ≤ k.1 then
        if ExtendsPrefix p₀ p then
          if hk1 : k.1 + 1 < n then
            T.label ⟨k.1 + 1, hk1⟩ (insertSymbol k₀.1 hk₀k y' p)
          else a_tilde
        else T.label k p
      else T.label k p⟩

/-- Label of `augmentTree` at any node not extending `(k₀, p₀)`. -/
theorem augmentTree_label_of_not_extends {n : ℕ} (T : LabeledTree X Y n) (k₀ : Fin n)
    (p₀ : Fin k₀.1 → Y) (a_tilde : X) (y' : Y) {k : Fin n} {p : Fin k.1 → Y}
    (hnot : ¬ ExtendsPrefix p₀ p) :
    (augmentTree T k₀ p₀ a_tilde y').label k p = T.label k p := by
  classical
  change (if hk₀k : k₀.1 ≤ k.1 then
    if ExtendsPrefix p₀ p then _ else T.label k p else T.label k p) = _
  by_cases hk₀k : k₀.1 ≤ k.1
  · simp only [hk₀k, ↓reduceDIte, ite_eq_right_iff]
    exact fun h ↦ False.elim (hnot h)
  · simp only [hk₀k, ↓reduceDIte]

/-- Label of `augmentTree` at an internal node extending `(k₀, p₀)` strictly above the bottom
level (`k.1 + 1 < n`). -/
theorem augmentTree_label_of_extends_lt {n : ℕ} (T : LabeledTree X Y n) (k₀ : Fin n)
    (p₀ : Fin k₀.1 → Y) (a_tilde : X) (y' : Y) {k : Fin n} (hk1 : k.1 + 1 < n)
    {p : Fin k.1 → Y} (hpre : ExtendsPrefix p₀ p) :
    (augmentTree T k₀ p₀ a_tilde y').label k p =
      T.label ⟨k.1 + 1, hk1⟩ (insertSymbol k₀.1 hpre.1 y' p) := by
  classical
  have hk₀k : k₀.1 ≤ k.1 := hpre.1
  change (if hk₀k' : k₀.1 ≤ k.1 then
    if ExtendsPrefix p₀ p then
      if hk1' : k.1 + 1 < n then
        T.label ⟨k.1 + 1, hk1'⟩ (insertSymbol k₀.1 hk₀k' y' p)
      else a_tilde
    else T.label k p else T.label k p) = _
  simp only [hk₀k, hk1, ↓reduceDIte, ite_eq_left_iff]
  exact fun h ↦ False.elim (h hpre)

/-- Label of `augmentTree` at a bottom internal node (`k.1 + 1 = n`) extending `(k₀, p₀)`. -/
theorem augmentTree_label_of_extends_last {n : ℕ} (T : LabeledTree X Y n) (k₀ : Fin n)
    (p₀ : Fin k₀.1 → Y) (a_tilde : X) (y' : Y) {k : Fin n} (hlast : ¬ k.1 + 1 < n)
    {p : Fin k.1 → Y} (hpre : ExtendsPrefix p₀ p) :
    (augmentTree T k₀ p₀ a_tilde y').label k p = a_tilde := by
  classical
  have hk₀k : k₀.1 ≤ k.1 := hpre.1
  change (if hk₀k' : k₀.1 ≤ k.1 then
    if ExtendsPrefix p₀ p then
      if _ : k.1 + 1 < n then _ else a_tilde
    else T.label k p else T.label k p) = _
  simp only [hk₀k, hlast, ↓reduceDIte, ite_eq_left_iff]
  exact fun h ↦ False.elim (h hpre)

end WellOrderedAndAugment

/-! ### Appendix A: expected success probability of the random augmented tree -/

section AppendixA

variable {X Y : Type*}

private def shiftIdxFun {n : ℕ} (k₀ : Fin n) (_hk : k₀.1 + 1 < n) (i : Fin n) : Fin n :=
  if _ : i.1 < k₀.1 then i
  else if hi : i.1 + 1 < n then ⟨i.1 + 1, hi⟩
  else k₀

private def unshiftIdxFun {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (j : Fin n) : Fin n :=
  if _ : j.1 < k₀.1 then j
  else if _ : j.1 = k₀.1 then ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  else ⟨j.1 - 1, by omega⟩

private lemma shiftIdxFun_last {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) :
    shiftIdxFun k₀ hk ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = k₀ := by
  dsimp [shiftIdxFun]
  split_ifs <;> simp only [Fin.ext_iff] <;> omega

private lemma shiftIdxFun_lt {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) {i : Fin n}
    (hi : i.1 < k₀.1) : shiftIdxFun k₀ hk i = i := by
  dsimp [shiftIdxFun]
  split_ifs
  rfl

private lemma shiftIdxFun_ge {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) {i : Fin n}
    (hge : k₀.1 ≤ i.1) (hi : i.1 + 1 < n) :
    shiftIdxFun k₀ hk i = ⟨i.1 + 1, hi⟩ := by
  dsimp [shiftIdxFun]
  split_ifs <;> first | rfl | omega

private def shiftIdx {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) : Fin n ≃ Fin n where
  toFun := shiftIdxFun k₀ hk
  invFun := unshiftIdxFun k₀ hk
  left_inv i := by
    rcases lt_or_ge i.1 k₀.1 with hlt | hge
    · rw [shiftIdxFun_lt k₀ hk hlt]
      dsimp [unshiftIdxFun]
      split_ifs <;> omega
    · by_cases hi : i.1 + 1 < n
      · rw [shiftIdxFun_ge k₀ hk hge hi]
        dsimp [unshiftIdxFun]
        split_ifs <;> simp only [Fin.ext_iff] <;> omega
      · have heq : i = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, shiftIdxFun_last k₀ hk]
        dsimp [unshiftIdxFun]
        split_ifs <;> simp only [Fin.ext_iff] <;> omega
  right_inv j := by
    rcases lt_trichotomy j.1 k₀.1 with hlt | heq | hgt
    · have hun : unshiftIdxFun k₀ hk j = j := by
        dsimp [unshiftIdxFun]; split_ifs <;> omega
      rw [hun]; exact shiftIdxFun_lt k₀ hk hlt
    · have hjk : j = k₀ := Fin.ext heq
      have hun : unshiftIdxFun k₀ hk k₀ = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
        dsimp [unshiftIdxFun]; split_ifs <;> simp only [Fin.ext_iff] <;> omega
      rw [hjk, hun]; exact shiftIdxFun_last k₀ hk
    · have hun : unshiftIdxFun k₀ hk j = ⟨j.1 - 1, by omega⟩ := by
        dsimp [unshiftIdxFun]; split_ifs <;> simp only [Fin.ext_iff] <;> omega
      rw [hun, shiftIdxFun_ge k₀ hk (by dsimp only; omega) (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)

private lemma shiftIdx_last {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) :
    shiftIdx k₀ hk ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = k₀ :=
  shiftIdxFun_last k₀ hk

private lemma shiftIdx_lt {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) {i : Fin n}
    (hi : i.1 < k₀.1) : shiftIdx k₀ hk i = i :=
  shiftIdxFun_lt k₀ hk hi

private lemma shiftIdx_ge {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) {i : Fin n}
    (hge : k₀.1 ≤ i.1) (hi : i.1 + 1 < n) :
    shiftIdx k₀ hk i = ⟨i.1 + 1, hi⟩ :=
  shiftIdxFun_ge k₀ hk hge hi

private def shiftLeaf {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (y' : Y)
    (ytilde : Fin n → Y) : Fin n → Y :=
  fun j ↦ if j = k₀ then y' else ytilde ((shiftIdx k₀ hk).symm j)

private def unshiftLeaf {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (y : Fin n → Y)
    (z : Y) : Fin n → Y :=
  fun i ↦ if i = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ then z
    else y (shiftIdx k₀ hk i)

private lemma shiftLeaf_at_k₀ {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (y' : Y)
    (ytilde : Fin n → Y) : shiftLeaf k₀ hk y' ytilde k₀ = y' :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private lemma shiftLeaf_shiftIdx_ne {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (y' : Y)
    (ytilde : Fin n → Y) {i : Fin n}
    (hi : i ≠ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) :
    shiftLeaf k₀ hk y' ytilde (shiftIdx k₀ hk i) = ytilde i := by
  dsimp [shiftLeaf]
  have hne : shiftIdx k₀ hk i ≠ k₀ := fun heq ↦
    hi ((shiftIdx k₀ hk).injective (heq.trans (shiftIdx_last k₀ hk).symm))
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), Equiv.symm_apply_apply]

private lemma shiftLeaf_unshiftLeaf {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) {y' : Y}
    {y : Fin n → Y} (hy : y k₀ = y') (z : Y) :
    shiftLeaf k₀ hk y' (unshiftLeaf k₀ hk y z) = y := by
  ext j
  by_cases hj : j = k₀
  · rw [hj, shiftLeaf_at_k₀, hy]
  · dsimp [shiftLeaf, unshiftLeaf]
    have hne : (shiftIdx k₀ hk).symm j ≠ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
      intro heq
      apply hj
      have h1 := congrArg (shiftIdx k₀ hk) heq
      rwa [Equiv.apply_symm_apply, shiftIdx_last] at h1
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), Equiv.apply_symm_apply]

private lemma unshiftLeaf_shiftLeaf {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (y' : Y)
    (ytilde : Fin n → Y) :
    unshiftLeaf k₀ hk (shiftLeaf k₀ hk y' ytilde)
      (ytilde ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) = ytilde := by
  ext i
  by_cases hi : i = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  · dsimp [unshiftLeaf]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi), hi]
  · dsimp [unshiftLeaf]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]
    exact shiftLeaf_shiftIdx_ne k₀ hk y' ytilde hi

private lemma unshiftLeaf_last {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (y : Fin n → Y)
    (z : Y) : unshiftLeaf k₀ hk y z ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = z :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private lemma extendsPrefix_shiftLeaf_iff {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n)
    (p₀ : Fin k₀.1 → Y) (y' : Y) (ytilde : Fin n → Y) :
    ExtendsPrefix p₀ (shiftLeaf k₀ hk y' ytilde) ↔ ExtendsPrefix p₀ ytilde := by
  have heq : ∀ j : Fin k₀.1,
      shiftLeaf k₀ hk y' ytilde ⟨j.1, j.2.trans k₀.isLt⟩ =
        ytilde ⟨j.1, j.2.trans k₀.isLt⟩ := fun j ↦ by
    have hjlt : (⟨j.1, j.2.trans k₀.isLt⟩ : Fin n).1 < k₀.1 := j.isLt
    have hlast : (⟨j.1, j.2.trans k₀.isLt⟩ : Fin n) ≠
        ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simpa [shiftIdx_lt k₀ hk hjlt] using
      shiftLeaf_shiftIdx_ne k₀ hk y' ytilde hlast
  constructor <;> intro ⟨_, h⟩ <;> refine ⟨k₀.isLt.le, fun j ↦ ?_⟩
  · rw [← heq j]; exact h j
  · rw [heq j]; exact h j

private def leafEquiv {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (y' : Y) :
    { ytilde : Fin n → Y // ExtendsPrefix p₀ ytilde } ≃
      { y : Fin n → Y // ExtendsPrefix p₀ y ∧ y k₀ = y' } × Y where
  toFun ytilde :=
    (⟨shiftLeaf k₀ hk y' ytilde.1,
        (extendsPrefix_shiftLeaf_iff k₀ hk p₀ y' ytilde.1).mpr ytilde.2,
        shiftLeaf_at_k₀ k₀ hk y' ytilde.1⟩,
      ytilde.1 ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
  invFun yz :=
    ⟨unshiftLeaf k₀ hk yz.1.1 yz.2,
      (extendsPrefix_shiftLeaf_iff k₀ hk p₀ y' _).mp (by
        rw [shiftLeaf_unshiftLeaf k₀ hk yz.1.2.2 yz.2]
        exact yz.1.2.1)⟩
  left_inv ytilde := Subtype.ext (unshiftLeaf_shiftLeaf k₀ hk y' ytilde.1)
  right_inv yz := Prod.ext
    (Subtype.ext (shiftLeaf_unshiftLeaf k₀ hk yz.1.2.2 yz.2))
    (unshiftLeaf_last k₀ hk yz.1.1 yz.2)

private lemma insertSymbol_prefix_shiftLeaf {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n)
    (y' : Y) (ytilde : Fin n → Y) {i : Fin n} (hge : k₀.1 ≤ i.1) (hi : i.1 + 1 < n) :
    insertSymbol k₀.1 hge y' (fun j : Fin i.1 ↦ ytilde ⟨j.1, j.2.trans i.isLt⟩) =
      fun j : Fin (i.1 + 1) ↦ shiftLeaf k₀ hk y' ytilde ⟨j.1, j.2.trans hi⟩ := by
  ext j
  rcases lt_trichotomy j.1 k₀.1 with hlt | heq | hgt
  · rw [insertSymbol_apply_lt hge y' _ hlt]
    have hlt' : (⟨j.1, j.2.trans hi⟩ : Fin n).1 < k₀.1 := hlt
    have hlast : (⟨j.1, j.2.trans hi⟩ : Fin n) ≠
        ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have hs := shiftLeaf_shiftIdx_ne k₀ hk y' ytilde hlast
    rw [shiftIdx_lt k₀ hk hlt'] at hs
    exact hs.symm
  · rw [insertSymbol_apply_eq hge y' _ heq]
    have hjk : (⟨j.1, j.2.trans hi⟩ : Fin n) = k₀ := Fin.ext heq
    rw [hjk, shiftLeaf_at_k₀]
  · rw [insertSymbol_apply_gt hge y' _ hgt]
    let r : Fin n := ⟨j.1 - 1, by omega⟩
    have hr_ge : k₀.1 ≤ r.1 := by dsimp [r]; omega
    have hr_lt : r.1 + 1 < n := by dsimp [r]; omega
    have hr_last : r ≠ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
      Fin.ne_of_val_ne (by dsimp [r]; omega)
    have hs := shiftLeaf_shiftIdx_ne k₀ hk y' ytilde hr_last
    rw [shiftIdx_ge k₀ hk hr_ge hr_lt] at hs
    have hr_eq : (⟨r.1 + 1, hr_lt⟩ : Fin n) = ⟨j.1, j.2.trans hi⟩ := Fin.ext (by dsimp [r]; omega)
    rw [hr_eq] at hs
    exact hs.symm

private lemma treeLeafInputs_augmentTree_of_not_extends {n : ℕ} (T : LabeledTree X Y n)
    (k₀ : Fin n) (p₀ : Fin k₀.1 → Y) (a_tilde : X) (y' : Y) {y : Fin n → Y}
    (hnot : ¬ ExtendsPrefix p₀ y) (i : Fin n) :
    treeLeafInputs (augmentTree T k₀ p₀ a_tilde y') y i = treeLeafInputs T y i := by
  rw [treeLeafInputs_def, treeLeafInputs_def]
  exact augmentTree_label_of_not_extends T k₀ p₀ a_tilde y'
    (not_extendsPrefix_restrict i.isLt.le hnot)

private lemma treeLeafInputs_augmentTree_of_extends {n : ℕ} (T : LabeledTree X Y n)
    (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (a_tilde : X) (y' : Y)
    {ytilde : Fin n → Y} (hext : ExtendsPrefix p₀ ytilde) (i : Fin n) :
    treeLeafInputs (augmentTree T k₀ p₀ a_tilde y') ytilde i =
      if _ : i.1 + 1 < n then
        treeLeafInputs T (shiftLeaf k₀ hk y' ytilde) (shiftIdx k₀ hk i)
      else a_tilde := by
  rw [treeLeafInputs_def]
  by_cases hi : i.1 + 1 < n
  · rw [dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hi)]
    by_cases hlt : i.1 < k₀.1
    · have hnot : ¬ ExtendsPrefix p₀ (fun j : Fin i.1 ↦ ytilde ⟨j.1, j.2.trans i.isLt⟩) :=
        fun ⟨hge, _⟩ ↦ absurd (hge.trans_lt hlt) (lt_irrefl _)
      rw [augmentTree_label_of_not_extends T k₀ p₀ a_tilde y' hnot,
        shiftIdx_lt k₀ hk hlt, treeLeafInputs_def]
      congr 1; ext j
      have hjlt : (⟨j.1, j.2.trans i.isLt⟩ : Fin n).1 < k₀.1 := j.isLt.trans hlt
      have hlast : (⟨j.1, j.2.trans i.isLt⟩ : Fin n) ≠
          ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hs := shiftLeaf_shiftIdx_ne k₀ hk y' ytilde hlast
      rw [shiftIdx_lt k₀ hk hjlt] at hs
      exact hs.symm
    · have hge : k₀.1 ≤ i.1 := not_lt.mp hlt
      have hpre_i : ExtendsPrefix p₀ (fun j : Fin i.1 ↦ ytilde ⟨j.1, j.2.trans i.isLt⟩) :=
        ⟨hge, fun j ↦ hext.2 j⟩
      rw [augmentTree_label_of_extends_lt T k₀ p₀ a_tilde y' hi hpre_i,
        shiftIdx_ge k₀ hk hge hi, treeLeafInputs_def]
      congr 1
      exact insertSymbol_prefix_shiftLeaf k₀ hk y' ytilde hge hi
  · rw [dite_eq_right_iff.mpr fun hpos ↦ False.elim (hi hpos)]
    have hge : k₀.1 ≤ i.1 := by omega
    have hpre_i : ExtendsPrefix p₀ (fun j : Fin i.1 ↦ ytilde ⟨j.1, j.2.trans i.isLt⟩) :=
      ⟨hge, fun j ↦ hext.2 j⟩
    exact augmentTree_label_of_extends_last T k₀ p₀ a_tilde y' hi hpre_i

private lemma treeLeafInputs_at_k₀_of_extends {n : ℕ} (T : LabeledTree X Y n) (k₀ : Fin n)
    (p₀ : Fin k₀.1 → Y) {y : Fin n → Y} (hext : ExtendsPrefix p₀ y) :
    treeLeafInputs T y k₀ = T.label k₀ p₀ := by
  rw [treeLeafInputs_def]
  congr 1; ext j
  exact hext.2 j

private lemma shiftIdx_erase_bij {n : ℕ} (k₀ : Fin n) (hk : k₀.1 + 1 < n) :
    let iLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    (∀ i ∈ Finset.univ.erase iLast, shiftIdx k₀ hk i ∈ Finset.univ.erase k₀) ∧
    (∀ i₁ ∈ Finset.univ.erase iLast, ∀ i₂ ∈ Finset.univ.erase iLast,
      shiftIdx k₀ hk i₁ = shiftIdx k₀ hk i₂ → i₁ = i₂) ∧
    (∀ j ∈ Finset.univ.erase k₀, ∃ i ∈ Finset.univ.erase iLast, shiftIdx k₀ hk i = j) := by
  refine ⟨fun i hi ↦ ?_, fun i₁ _ i₂ _ h ↦ (shiftIdx k₀ hk).injective h, fun j hj ↦ ?_⟩
  · rw [Finset.mem_erase] at hi ⊢
    refine ⟨fun heq ↦ hi.1 ((shiftIdx k₀ hk).injective (heq.trans (shiftIdx_last k₀ hk).symm)),
      Finset.mem_univ _⟩
  · rw [Finset.mem_erase] at hj
    refine ⟨(shiftIdx k₀ hk).symm j, Finset.mem_erase.mpr ⟨fun heq ↦ hj.1 ?_, Finset.mem_univ _⟩,
      Equiv.apply_symm_apply _ _⟩
    rw [← Equiv.apply_symm_apply (shiftIdx k₀ hk) j, heq, shiftIdx_last]

private lemma treeScore_augmentTree_of_extends [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (T : LabeledTree X Y n) (a : X) (b : Y)
    (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (hne : T.label k₀ p₀ ≠ a)
    (y' : Y) {ytilde : Fin n → Y} (hext : ExtendsPrefix p₀ ytilde) :
    treeScore W a b (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde =
      treeScore W a b T (shiftLeaf k₀ hk y' ytilde) := by
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let y := shiftLeaf k₀ hk y' ytilde
  have hext_y : ExtendsPrefix p₀ y := (extendsPrefix_shiftLeaf_iff k₀ hk p₀ y' ytilde).mpr hext
  rw [treeScore_def, treeScore_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iLast),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hlast_term :
      (if treeLeafInputs (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde iLast = a then
        ((if ytilde iLast = b then (1 : ℝ) else 0) - (W a b).toReal) else 0) = 0 := by
    rw [treeLeafInputs_augmentTree_of_extends T k₀ hk p₀ _ y' hext iLast,
      dite_eq_right_iff.mpr (by dsimp [iLast]; omega)]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
  have hk₀_term :
      (if treeLeafInputs T y k₀ = a then
        ((if y k₀ = b then (1 : ℝ) else 0) - (W a b).toReal) else 0) = 0 := by
    rw [treeLeafInputs_at_k₀_of_extends T k₀ p₀ hext_y]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
  rw [hlast_term, hk₀_term, zero_add, zero_add]
  obtain ⟨hmap, hinj, hsurj⟩ := shiftIdx_erase_bij k₀ hk
  refine Finset.sum_bij (fun i _ ↦ shiftIdx k₀ hk i) hmap hinj
    (fun j hj ↦ by obtain ⟨i, hi, rfl⟩ := hsurj j hj; exact ⟨i, hi, rfl⟩) fun i hi ↦ ?_
  have hne_last : i ≠ iLast := (Finset.mem_erase.mp hi).1
  have hlt_n : i.1 + 1 < n := by have : i.1 ≠ n - 1 := fun h ↦ hne_last (Fin.ext h); omega
  rw [treeLeafInputs_augmentTree_of_extends T k₀ hk p₀ _ y' hext i,
    dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt_n),
    shiftLeaf_shiftIdx_ne k₀ hk y' ytilde hne_last]

private lemma treeWeight_augmentTree_mul_of_extends (W : DiscreteChannel X Y) {n : ℕ}
    (T : LabeledTree X Y n) (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (y' : Y)
    {ytilde : Fin n → Y} (hext : ExtendsPrefix p₀ ytilde) :
    (W (T.label k₀ p₀) y').toReal *
        treeWeight W (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde =
      (W (T.label k₀ p₀) (ytilde ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)).toReal *
        treeWeight W T (shiftLeaf k₀ hk y' ytilde) := by
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let y := shiftLeaf k₀ hk y' ytilde
  have hext_y : ExtendsPrefix p₀ y := (extendsPrefix_shiftLeaf_iff k₀ hk p₀ y' ytilde).mpr hext
  rw [treeWeight_def, treeWeight_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iLast),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hlast_fac :
      (W (treeLeafInputs (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde iLast)
          (ytilde iLast)).toReal =
        (W (T.label k₀ p₀) (ytilde iLast)).toReal := by
    rw [treeLeafInputs_augmentTree_of_extends T k₀ hk p₀ _ y' hext iLast,
      dite_eq_right_iff.mpr (by dsimp [iLast]; omega)]
  have hk₀_fac : (W (treeLeafInputs T y k₀) (y k₀)).toReal = (W (T.label k₀ p₀) y').toReal := by
    rw [treeLeafInputs_at_k₀_of_extends T k₀ p₀ hext_y]
    change (W (T.label k₀ p₀) (shiftLeaf k₀ hk y' ytilde k₀)).toReal = _
    rw [shiftLeaf_at_k₀]
  rw [hlast_fac, hk₀_fac, mul_left_comm]
  refine congrArg ((W (T.label k₀ p₀) (ytilde iLast)).toReal * ·) ?_
  refine congrArg ((W (T.label k₀ p₀) y').toReal * ·) ?_
  obtain ⟨hmap, hinj, hsurj⟩ := shiftIdx_erase_bij k₀ hk
  refine Finset.prod_bij (fun i _ ↦ shiftIdx k₀ hk i) hmap hinj
    (fun j hj ↦ by obtain ⟨i, hi, rfl⟩ := hsurj j hj; exact ⟨i, hi, rfl⟩) fun i hi ↦ ?_
  have hne_last : i ≠ iLast := (Finset.mem_erase.mp hi).1
  have hlt_n : i.1 + 1 < n := by have : i.1 ≠ n - 1 := fun h ↦ hne_last (Fin.ext h); omega
  rw [treeLeafInputs_augmentTree_of_extends T k₀ hk p₀ _ y' hext i,
    dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt_n),
    shiftLeaf_shiftIdx_ne k₀ hk y' ytilde hne_last]

/-- **Appendix A (`eq:ineq`, `app:same`)**: The expected success probability of the random
augmented tree equals the success probability of the original tree `T`. -/
theorem expected_treeSuccessProb_augmentTree [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ) (T : LabeledTree X Y n)
    (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (hne : T.label k₀ p₀ ≠ a) :
    ∑ y' : Y, (W (T.label k₀ p₀) y').toReal *
        treeSuccessProb W a b μ (augmentTree T k₀ p₀ (T.label k₀ p₀) y') =
      treeSuccessProb W a b μ T := by
  classical
  have hsplit : ∀ T' : LabeledTree X Y n,
      treeSuccessProb W a b μ T' =
        (∑ y : Fin n → Y, if ExtendsPrefix p₀ y then
          (if |treeScore W a b T' y| > (n : ℝ) * μ then treeWeight W T' y else 0) else 0) +
        (∑ y : Fin n → Y, if ¬ ExtendsPrefix p₀ y then
          (if |treeScore W a b T' y| > (n : ℝ) * μ then treeWeight W T' y else 0) else 0) :=
    fun T' ↦ by
      rw [treeSuccessProb_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : ExtendsPrefix p₀ y <;> simp [hy]
  have hnonext : ∀ y' : Y,
      (∑ y : Fin n → Y, if ¬ ExtendsPrefix p₀ y then
        (if |treeScore W a b (augmentTree T k₀ p₀ (T.label k₀ p₀) y') y| > (n : ℝ) * μ then
          treeWeight W (augmentTree T k₀ p₀ (T.label k₀ p₀) y') y else 0) else 0) =
      ∑ y : Fin n → Y, if ¬ ExtendsPrefix p₀ y then
        (if |treeScore W a b T y| > (n : ℝ) * μ then treeWeight W T y else 0) else 0 := by
    intro y'
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hnot : ¬ ExtendsPrefix p₀ y
    · have hsc : treeScore W a b (augmentTree T k₀ p₀ (T.label k₀ p₀) y') y =
          treeScore W a b T y := by
        rw [treeScore_def, treeScore_def]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [treeLeafInputs_augmentTree_of_not_extends T k₀ p₀ _ y' hnot i]
      have hwt : treeWeight W (augmentTree T k₀ p₀ (T.label k₀ p₀) y') y =
          treeWeight W T y := by
        rw [treeWeight_def, treeWeight_def]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [treeLeafInputs_augmentTree_of_not_extends T k₀ p₀ _ y' hnot i]
      simp [hnot, hsc, hwt]
    · simp [hnot]
  have hext_term : ∀ y' : Y,
      (W (T.label k₀ p₀) y').toReal *
        (∑ ytilde : Fin n → Y, if ExtendsPrefix p₀ ytilde then
          (if |treeScore W a b (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde| > (n : ℝ) * μ
            then treeWeight W (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde else 0)
          else 0) =
      ∑ y : Fin n → Y, if ExtendsPrefix p₀ y ∧ y k₀ = y' then
        (if |treeScore W a b T y| > (n : ℝ) * μ then treeWeight W T y else 0) else 0 := by
    intro y'
    rw [Finset.mul_sum]
    have hsub1 :
        (∑ ytilde : Fin n → Y, (W (T.label k₀ p₀) y').toReal *
          if ExtendsPrefix p₀ ytilde then
            (if |treeScore W a b (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde| > (n : ℝ) * μ
              then treeWeight W (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde else 0)
            else 0) =
        ∑ ytilde : { ytilde : Fin n → Y // ExtendsPrefix p₀ ytilde },
          (if |treeScore W a b T (shiftLeaf k₀ hk y' ytilde.1)| > (n : ℝ) * μ then
            (W (T.label k₀ p₀) (ytilde.1 ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)).toReal *
              treeWeight W T (shiftLeaf k₀ hk y' ytilde.1) else 0) := by
      have hrew : ∀ ytilde : Fin n → Y,
          ((W (T.label k₀ p₀) y').toReal *
            if ExtendsPrefix p₀ ytilde then
              (if |treeScore W a b (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde| > (n : ℝ) * μ
                then treeWeight W (augmentTree T k₀ p₀ (T.label k₀ p₀) y') ytilde else 0)
              else 0) =
          if ExtendsPrefix p₀ ytilde then
            (if |treeScore W a b T (shiftLeaf k₀ hk y' ytilde)| > (n : ℝ) * μ then
              (W (T.label k₀ p₀) (ytilde ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)).toReal *
                treeWeight W T (shiftLeaf k₀ hk y' ytilde) else 0)
          else 0 := fun ytilde ↦ by
        by_cases hext : ExtendsPrefix p₀ ytilde
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hext),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hext),
            treeScore_augmentTree_of_extends W T a b k₀ hk p₀ hne y' hext, mul_ite, mul_zero,
            treeWeight_augmentTree_mul_of_extends W T k₀ hk p₀ y' hext]
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hext h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hext h), mul_zero]
      simp_rw [hrew]
      rw [← Finset.sum_filter (p := fun ytilde ↦ ExtendsPrefix p₀ ytilde)]
      exact Finset.sum_subtype (Finset.univ.filter fun ytilde ↦ ExtendsPrefix p₀ ytilde)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun ytilde ↦ if |treeScore W a b T (shiftLeaf k₀ hk y' ytilde)| > (n : ℝ) * μ then
          (W (T.label k₀ p₀) (ytilde ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)).toReal *
            treeWeight W T (shiftLeaf k₀ hk y' ytilde) else 0)
    rw [hsub1, ← (leafEquiv k₀ hk p₀ y').symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ y : { y : Fin n → Y // ExtendsPrefix p₀ y ∧ y k₀ = y' },
        (∑ z : Y,
          if |treeScore W a b T (shiftLeaf k₀ hk y' ((leafEquiv k₀ hk p₀ y').symm (y, z)).1)| >
            (n : ℝ) * μ then
          (W (T.label k₀ p₀) (((leafEquiv k₀ hk p₀ y').symm (y, z)).1
            ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)).toReal *
          treeWeight W T (shiftLeaf k₀ hk y' ((leafEquiv k₀ hk p₀ y').symm (y, z)).1) else 0) =
        if |treeScore W a b T y.1| > (n : ℝ) * μ then treeWeight W T y.1 else 0 := by
      intro y
      have hsimp : ∀ z : Y,
          shiftLeaf k₀ hk y' ((leafEquiv k₀ hk p₀ y').symm (y, z)).1 = y.1 ∧
          ((leafEquiv k₀ hk p₀ y').symm (y, z)).1 ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = z :=
        fun z ↦ ⟨shiftLeaf_unshiftLeaf k₀ hk y.2.2 z, unshiftLeaf_last k₀ hk y.1 z⟩
      simp_rw [hsimp]
      by_cases hgt : |treeScore W a b T y.1| > (n : ℝ) * μ
      · simp_rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt), ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, one_mul]
      · simp [hgt]
    simp_rw [hinner]
    rw [← Finset.sum_filter (p := fun y ↦ ExtendsPrefix p₀ y ∧ y k₀ = y')]
    exact (Finset.sum_subtype (Finset.univ.filter fun y ↦ ExtendsPrefix p₀ y ∧ y k₀ = y')
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun y ↦ if |treeScore W a b T y| > (n : ℝ) * μ then treeWeight W T y else 0)).symm
  simp_rw [hsplit (augmentTree T k₀ p₀ (T.label k₀ p₀) _), mul_add, Finset.sum_add_distrib,
    hext_term, hnonext, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hsplit T]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hext : ExtendsPrefix p₀ y
  · simp [hext]
  · simp [hext]

/-- There exists an augmented realization `augmentTree T k₀ p₀ (T.label k₀ p₀) y'` whose success
probability is at least that of `T`. -/
theorem exists_treeSuccessProb_le_augmentTree [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ) (T : LabeledTree X Y n)
    (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (hne : T.label k₀ p₀ ≠ a) :
    ∃ y' : Y, treeSuccessProb W a b μ T ≤
      treeSuccessProb W a b μ (augmentTree T k₀ p₀ (T.label k₀ p₀) y') := by
  by_contra hno
  push Not at hno
  have hneY : Nonempty Y := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hsum := PMF.sum_toReal_eq_one (W (T.label k₀ p₀))
    simp at hsum
  have hex_pos : ∃ y₀ : Y, 0 < (W (T.label k₀ p₀) y₀).toReal := by
    by_contra hzero
    push Not at hzero
    have hall0 : ∀ y' : Y, (W (T.label k₀ p₀) y').toReal = 0 := fun y' ↦
      le_antisymm (hzero y') ENNReal.toReal_nonneg
    have hsum := PMF.sum_toReal_eq_one (W (T.label k₀ p₀))
    simp [hall0] at hsum
  obtain ⟨y₀, hy₀⟩ := hex_pos
  have hlt :
      (∑ y' : Y, (W (T.label k₀ p₀) y').toReal *
        treeSuccessProb W a b μ (augmentTree T k₀ p₀ (T.label k₀ p₀) y')) <
      ∑ y' : Y, (W (T.label k₀ p₀) y').toReal * treeSuccessProb W a b μ T := by
    refine Finset.sum_lt_sum ?_ ⟨y₀, Finset.mem_univ y₀, ?_⟩
    · intro y' _
      exact mul_le_mul_of_nonneg_left (hno y').le ENNReal.toReal_nonneg
    · exact mul_lt_mul_of_pos_left (hno y₀) hy₀
  rw [expected_treeSuccessProb_augmentTree W a b μ T k₀ hk p₀ hne, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul] at hlt
  exact lt_irrefl _ hlt

end AppendixA

/-! ### Stage 1: termination potential and reduction to well-ordered trees -/

section Stage1

variable {X Y : Type*}

/-- Termination potential `∑_{k < n} ∑_{p : Y^k} (k + 1) · 1{T.label k p = a}` used to prove
finite termination of the well-ordered tree reduction. -/
@[expose, nolint defsWithUnderscore]
def wellOrderedPotential [Fintype Y] [DecidableEq X] {n : ℕ} (a : X)
    (T : LabeledTree X Y n) : ℕ :=
  ∑ k : Fin n, ∑ p : Fin k.1 → Y, if T.label k p = a then k.1 + 1 else 0

/-- Definitional unfolding of `wellOrderedPotential`. -/
lemma wellOrderedPotential_def [Fintype Y] [DecidableEq X] {n : ℕ} (a : X)
    (T : LabeledTree X Y n) :
    wellOrderedPotential a T =
      ∑ k : Fin n, ∑ p : Fin k.1 → Y, if T.label k p = a then k.1 + 1 else 0 := rfl

private def potNonExt [Fintype Y] [DecidableEq X] {n : ℕ} {k₀ : Fin n} (p₀ : Fin k₀.1 → Y)
    (a : X) (T : LabeledTree X Y n) (k : Fin n) : ℕ := by
  classical
  exact ∑ p : Fin k.1 → Y,
    if ¬ ExtendsPrefix p₀ p then (if T.label k p = a then k.1 + 1 else 0) else 0

private def potExt [Fintype Y] [DecidableEq X] {n : ℕ} {k₀ : Fin n} (p₀ : Fin k₀.1 → Y)
    (a : X) (T : LabeledTree X Y n) (k : Fin n) : ℕ := by
  classical
  exact ∑ p : Fin k.1 → Y,
    if ExtendsPrefix p₀ p then (if T.label k p = a then k.1 + 1 else 0) else 0

private lemma wellOrderedPotential_eq_add [Fintype Y] [DecidableEq X] {n : ℕ} {k₀ : Fin n}
    (p₀ : Fin k₀.1 → Y) (a : X) (T : LabeledTree X Y n) :
    wellOrderedPotential a T =
      (∑ k : Fin n, potNonExt p₀ a T k) + (∑ k : Fin n, potExt p₀ a T k) := by
  classical
  rw [wellOrderedPotential_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [potNonExt, potExt]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : ExtendsPrefix p₀ p <;> simp [hp]

private lemma potExt_augmentTree_le_succ [Fintype Y] [DecidableEq X] {n : ℕ}
    (T : LabeledTree X Y n) (k₀ : Fin n) (p₀ : Fin k₀.1 → Y) (a : X) (y' : Y)
    {k : Fin n} (hk1 : k.1 + 1 < n) :
    potExt p₀ a (augmentTree T k₀ p₀ (T.label k₀ p₀) y') k ≤
      potExt p₀ a T ⟨k.1 + 1, hk1⟩ := by
  classical
  dsimp [potExt]
  by_cases hk₀k : k₀.1 ≤ k.1
  · have hinj : Function.Injective
        (insertSymbol k₀.1 hk₀k y' : (Fin k.1 → Y) → Fin (k.1 + 1) → Y) :=
      fun p₁ p₂ h ↦ by
        have := congrArg (removeSymbol k₀.1 hk₀k) h
        rwa [removeSymbol_insertSymbol, removeSymbol_insertSymbol] at this
    have hstep :
        (∑ p : Fin k.1 → Y,
          if ExtendsPrefix p₀ p then
            (if (augmentTree T k₀ p₀ (T.label k₀ p₀) y').label k p = a then k.1 + 1 else 0)
          else 0) ≤
        ∑ p : Fin k.1 → Y,
          if ExtendsPrefix p₀ (insertSymbol k₀.1 hk₀k y' p) then
            (if T.label ⟨k.1 + 1, hk1⟩ (insertSymbol k₀.1 hk₀k y' p) = a then
              (k.1 + 1) + 1 else 0)
          else 0 := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hpre : ExtendsPrefix p₀ p
      · have hpre' : ExtendsPrefix p₀ (insertSymbol k₀.1 hk₀k y' p) :=
          (extendsPrefix_insertSymbol_iff hk₀k y').mpr hpre
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpre),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hpre'),
          augmentTree_label_of_extends_lt T k₀ p₀ _ y' hk1 hpre]
        split_ifs <;> omega
      · simp [hpre]
    refine hstep.trans ?_
    let g : (Fin (k.1 + 1) → Y) → ℕ := fun q ↦
      if ExtendsPrefix p₀ q then
        (if T.label ⟨k.1 + 1, hk1⟩ q = a then (k.1 + 1) + 1 else 0) else 0
    change (∑ p : Fin k.1 → Y, g (insertSymbol k₀.1 hk₀k y' p)) ≤ ∑ q : Fin (k.1 + 1) → Y, g q
    rw [← Finset.sum_image (f := g) (g := insertSymbol k₀.1 hk₀k y') fun _ _ _ _ h ↦ hinj h]
    exact Finset.sum_le_sum_of_subset (f := g) (Finset.subset_univ _)
  · have hzero :
        (∑ p : Fin k.1 → Y,
          if ExtendsPrefix p₀ p then
            (if (augmentTree T k₀ p₀ (T.label k₀ p₀) y').label k p = a then k.1 + 1 else 0)
          else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hnot : ¬ ExtendsPrefix p₀ p := fun ⟨hge, _⟩ ↦ hk₀k hge
        simp [hnot]
    rw [hzero]
    exact Nat.zero_le _

private lemma potExt_augmentTree_lt_succ [Fintype Y] [DecidableEq X] {n : ℕ}
    (T : LabeledTree X Y n) (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (a : X)
    (y' y₀ : Y) (hchild : T.label ⟨k₀.1 + 1, hk⟩ (Fin.snoc p₀ y₀) = a) :
    potExt p₀ a (augmentTree T k₀ p₀ (T.label k₀ p₀) y') k₀ <
      potExt p₀ a T ⟨k₀.1 + 1, hk⟩ := by
  classical
  dsimp [potExt]
  have huniq : ∀ p : Fin k₀.1 → Y, ExtendsPrefix p₀ p ↔ p = p₀ := fun p ↦
    ⟨fun ⟨_, h⟩ ↦ funext fun j ↦ h j, fun heq ↦ heq ▸ extendsPrefix_self p₀⟩
  simp_rw [huniq]
  rw [Finset.sum_ite_eq' Finset.univ p₀,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ p₀)),
    augmentTree_label_of_extends_lt T k₀ p₀ _ y' hk (extendsPrefix_self p₀),
    insertSymbol_snoc]
  let q₀ : Fin (k₀.1 + 1) → Y := Fin.snoc (α := fun _ ↦ Y) p₀ y₀
  let q' : Fin (k₀.1 + 1) → Y := Fin.snoc (α := fun _ ↦ Y) p₀ y'
  have hext0 : ExtendsPrefix p₀ q₀ := extendsPrefix_snoc p₀ y₀
  have hext1 : ExtendsPrefix p₀ q' := extendsPrefix_snoc p₀ y'
  change (if T.label ⟨k₀.1 + 1, hk⟩ q' = a then k₀.1 + 1 else 0) < _
  by_cases hy : y' = y₀
  · have hqq : q' = q₀ := by dsimp [q', q₀]; rw [hy]
    rw [hqq, ite_eq_left_iff.mpr fun h ↦ False.elim (h hchild),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hext0),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hchild)]
    omega
  · by_cases hlab' : T.label ⟨k₀.1 + 1, hk⟩ q' = a
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlab')]
      have hne_snoc : q' ≠ q₀ := fun heq ↦ by
        have hlast := congrArg (fun q : Fin (k₀.1 + 1) → Y ↦ q (Fin.last k₀.1)) heq
        dsimp [q', q₀] at hlast
        simp only [Fin.snoc_last] at hlast
        exact hy hlast
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q'),
        ← Finset.add_sum_erase (Finset.univ.erase q') _
          (Finset.mem_erase.mpr ⟨hne_snoc.symm, Finset.mem_univ _⟩),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hext1),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hlab'),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hext0),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hchild)]
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlab' h),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hext0),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hchild)]
      omega

/-- Strictly decreasing termination potential when augmenting a non-`a` node `(k₀, p₀)` that has
a child `(k₀ + 1, p₀ ⌢ y₀)` labeled `a`. -/
theorem wellOrderedPotential_augmentTree_lt [Fintype Y] [DecidableEq X] {n : ℕ} {a : X}
    {T : LabeledTree X Y n} (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y)
    (hne : T.label k₀ p₀ ≠ a) (y₀ y' : Y)
    (hchild : T.label ⟨k₀.1 + 1, hk⟩ (Fin.snoc p₀ y₀) = a) :
    wellOrderedPotential a (augmentTree T k₀ p₀ (T.label k₀ p₀) y') <
      wellOrderedPotential a T := by
  classical
  let T' := augmentTree T k₀ p₀ (T.label k₀ p₀) y'
  rw [wellOrderedPotential_eq_add p₀ a T', wellOrderedPotential_eq_add p₀ a T]
  have hnonext : (∑ k : Fin n, potNonExt p₀ a T' k) = ∑ k : Fin n, potNonExt p₀ a T k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [potNonExt]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hnot : ¬ ExtendsPrefix p₀ p
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hnot),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hnot),
        augmentTree_label_of_not_extends T k₀ p₀ _ y' hnot]
    · simp [hnot]
  rw [hnonext]
  refine Nat.add_lt_add_left ?_ _
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 + 1 < n
  let f : Fin n → Fin n := fun k ↦ if hk1 : k.1 + 1 < n then ⟨k.1 + 1, hk1⟩ else k
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 + 1 < n)]
  have hnot_lt0 :
      (∑ k ∈ Finset.univ.filter fun k : Fin n ↦ ¬ k.1 + 1 < n, potExt p₀ a T' k) = 0 := by
    refine Finset.sum_eq_zero fun k hk_mem ↦ ?_
    have hlast : ¬ k.1 + 1 < n := (Finset.mem_filter.mp hk_mem).2
    dsimp [potExt]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : ExtendsPrefix p₀ p
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hp),
        augmentTree_label_of_extends_last T k₀ p₀ _ y' hlast hp,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    · simp [hp]
  rw [hnot_lt0, add_zero]
  have hk₀_mem : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk⟩
  have hsum_lt : (∑ k ∈ S, potExt p₀ a T' k) < ∑ k ∈ S, potExt p₀ a T (f k) := by
    refine Finset.sum_lt_sum ?_ ⟨k₀, hk₀_mem, ?_⟩
    · intro k hk_mem
      have hlt_n : k.1 + 1 < n := (Finset.mem_filter.mp hk_mem).2
      simp only [f, hlt_n, ↓reduceDIte]
      exact potExt_augmentTree_le_succ T k₀ p₀ a y' hlt_n
    · simp only [f, hk, ↓reduceDIte]
      exact potExt_augmentTree_lt_succ T k₀ hk p₀ a y' y₀ hchild
  refine hsum_lt.trans_le ?_
  have hinj : Set.InjOn f S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁.1 + 1 < n := (Finset.mem_filter.mp hk₁).2
    have h2 : k₂.1 + 1 < n := (Finset.mem_filter.mp hk₂).2
    simp only [f, h1, h2, ↓reduceDIte] at heq
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma exists_non_a_with_a_child_of_not_isWellOrdered {n : ℕ} {a : X}
    {T : LabeledTree X Y n} (hnot : ¬ IsWellOrdered a T) :
    ∃ (k₀ : Fin n) (hk : k₀.1 + 1 < n) (p₀ : Fin k₀.1 → Y) (y₀ : Y),
      T.label k₀ p₀ ≠ a ∧ T.label ⟨k₀.1 + 1, hk⟩ (Fin.snoc p₀ y₀) = a := by
  classical
  rw [isWellOrdered_iff] at hnot
  push Not at hnot
  obtain ⟨k₁, k₂, hk₁₂, p₂, hp₂a, hp₁ne⟩ := hnot
  let S : Finset ℕ := (Finset.Icc 0 k₂.1).filter fun m ↦
    ∃ hm : m ≤ k₂.1, T.label ⟨m, hm.trans_lt k₂.isLt⟩
      (fun j : Fin m ↦ p₂ ⟨j.1, j.2.trans_le hm⟩) ≠ a
  have hS_ne : S.Nonempty := ⟨k₁.1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk₁₂⟩, hk₁₂, hp₁ne⟩⟩
  generalize hm₀_def : S.max' hS_ne = m₀
  have hm₀_mem := Finset.mem_filter.mp (hm₀_def ▸ Finset.max'_mem S hS_ne)
  obtain ⟨hm₀_le, hm₀_ne⟩ := hm₀_mem.2
  have hm₀_lt : m₀ < k₂.1 := by
    rcases lt_or_eq_of_le hm₀_le with hlt | heq
    · exact hlt
    · exfalso
      subst heq
      exact hm₀_ne hp₂a
  have hm₀1_le : m₀ + 1 ≤ k₂.1 := Nat.succ_le_of_lt hm₀_lt
  have hm₀1_n : m₀ + 1 < n := hm₀1_le.trans_lt k₂.isLt
  have hchild_a :
      T.label ⟨m₀ + 1, hm₀1_n⟩ (fun j : Fin (m₀ + 1) ↦ p₂ ⟨j.1, j.2.trans_le hm₀1_le⟩) = a := by
    by_contra hne'
    have hmem' : m₀ + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm₀1_le⟩, hm₀1_le, hne'⟩
    have hle_max : m₀ + 1 ≤ m₀ := hm₀_def ▸ Finset.le_max' S (m₀ + 1) hmem'
    exact Nat.not_succ_le_self m₀ hle_max
  let k₀ : Fin n := ⟨m₀, hm₀_lt.trans k₂.isLt⟩
  let p₀ : Fin m₀ → Y := fun j ↦ p₂ ⟨j.1, j.2.trans_le hm₀_le⟩
  let y₀ : Y := p₂ ⟨m₀, hm₀_lt⟩
  have hsnoc_eq :
      (fun j : Fin (m₀ + 1) ↦ p₂ ⟨j.1, j.2.trans_le hm₀1_le⟩) = Fin.snoc p₀ y₀ := by
    ext j
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
    · have hj : j = (⟨j.1, hlt⟩ : Fin m₀).castSucc := Fin.ext rfl
      rw [hj, Fin.snoc_castSucc]
      rfl
    · have hj : j = Fin.last m₀ := Fin.ext heq
      rw [hj, Fin.snoc_last]
      rfl
  rw [hsnoc_eq] at hchild_a
  exact ⟨k₀, hm₀1_n, p₀, y₀, hm₀_ne, hchild_a⟩

/-- **Stage 1 (`main.tex:276-310`)**: For every labeled tree `T`, there exists a well-ordered
labeled tree `T'` whose success probability is at least `treeSuccessProb W a b μ T`. -/
theorem exists_isWellOrdered_treeSuccessProb_le [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (a : X) (b : Y) (μ : ℝ) (T : LabeledTree X Y n) :
    ∃ T' : LabeledTree X Y n,
      IsWellOrdered a T' ∧ treeSuccessProb W a b μ T ≤ treeSuccessProb W a b μ T' := by
  suffices h : ∀ (M : ℕ) (T : LabeledTree X Y n),
      wellOrderedPotential a T = M →
      ∃ T' : LabeledTree X Y n,
        IsWellOrdered a T' ∧ treeSuccessProb W a b μ T ≤ treeSuccessProb W a b μ T' from
    h (wellOrderedPotential a T) T rfl
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro T hM
    by_cases hwo : IsWellOrdered a T
    · exact ⟨T, hwo, le_rfl⟩
    · obtain ⟨k₀, hk, p₀, y₀, hne, hchild⟩ :=
        exists_non_a_with_a_child_of_not_isWellOrdered hwo
      obtain ⟨y', hle⟩ := exists_treeSuccessProb_le_augmentTree W a b μ T k₀ hk p₀ hne
      let T₁ := augmentTree T k₀ p₀ (T.label k₀ p₀) y'
      have hpot_lt : wellOrderedPotential a T₁ < M :=
        hM ▸ wellOrderedPotential_augmentTree_lt k₀ hk p₀ hne y₀ y' hchild
      obtain ⟨T', hwo', hle'⟩ := ih (wellOrderedPotential a T₁) hpot_lt T₁ rfl
      exact ⟨T', hwo', hle.trans hle'⟩

end Stage1

end Papers.arxiv_2507_16384

end
