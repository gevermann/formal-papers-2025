module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Optimization.GameTheory.SocialChoice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Programming Framework for Weak-Order Rank Aggregation

This module formalizes the base integer programming framework for weak-order rank aggregation
(`sec:IPF`, model `mod:empates`), its canonical correspondence with total preorders (`IsPreorder`
and `Std.Total`) on `Fin n`, its linear-order equality specialization (`IsLinearOrder`), and the
Hamming-distance solution-exclusion cut used to detect and enumerate alternative optimal solutions.

## Main declarations

* `Papers.arxiv_2511_19345.HasWeakOrderComparability`,
  `Papers.arxiv_2511_19345.HasWeakOrderTransitivity`,
  `Papers.arxiv_2511_19345.HasOffDiagBinary`,
  `Papers.arxiv_2511_19345.IsWeakOrderFeasible`: constraints `eq:antes_o_despues_1`,
  `eq:transitividad_1`, `eq:naturaleza_x_1`, and feasible set of model `mod:empates`.
* `Papers.arxiv_2511_19345.weakOrderRel`,
  `Papers.arxiv_2511_19345.weakOrderMatrixOfRel`,
  `Papers.arxiv_2511_19345.IsWeakOrderFeasible.toWeakOrderPref`: canonical correspondence between
  feasible binary precedence-or-tie matrices, total preorders, and `GameTheory.WeakOrderPref`
  on `Fin n`.
* `Papers.arxiv_2511_19345.IsLinearOrderFeasible`: equality specialization characterizing
  linear orders (`IsLinearOrder`).
* `Papers.arxiv_2511_19345.exclusionCutSum`,
  `Papers.arxiv_2511_19345.one_le_exclusionCutSum_iff`,
  `Papers.arxiv_2511_19345.forall_le_exclusionCutSum_iff`: alternative-optimum exclusion cuts.

## Source correspondence

* `arXiv:2511.19345`, `main.tex` §2 (`\label{sec:IPF}`, model `\label{mod:empates}`,
  equations `\label{eq:antes_o_despues_1}`, linear-order remark L350, exclusion cut L352–360).

## Formalization Notes

None in the section covered by this module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

/-! ### Pairwise binary encoding of weak orders -/

/-- Comparability constraint `x_{rs} + x_{sr} ≥ 1` for all `r < s` in `Fin n`, encoding that every
pair of distinct items is comparable in a weak order. -/
def HasWeakOrderComparability {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ r s : Fin n, r < s → 1 ≤ x r s + x s r

theorem hasWeakOrderComparability_def {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    HasWeakOrderComparability x = (∀ r s : Fin n, r < s → 1 ≤ x r s + x s r) := by rfl

@[simp]
theorem hasWeakOrderComparability_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    HasWeakOrderComparability x ↔ ∀ r s : Fin n, r < s → 1 ≤ x r s + x s r := Iff.rfl

/-- Under `HasWeakOrderComparability`, `1 ≤ x r s + x s r` holds for all distinct pairs `r ≠ s`. -/
theorem HasWeakOrderComparability.le_add_of_ne {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (h : HasWeakOrderComparability x) {r s : Fin n} (hrs : r ≠ s) :
    1 ≤ x r s + x s r := by
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact h r s hlt
  · exact absurd rfl hrs
  · have hsr := h s r hgt
    linarith

/-- Triangle transitivity constraint `x_{rs} + x_{st} ≤ 1 + x_{rt}` for all pairwise distinct
`r, s, t ∈ Fin n`. -/
def HasWeakOrderTransitivity {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ r s t : Fin n, r ≠ s → s ≠ t → t ≠ r → x r s + x s t ≤ 1 + x r t

theorem hasWeakOrderTransitivity_def {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    HasWeakOrderTransitivity x =
      (∀ r s t : Fin n, r ≠ s → s ≠ t → t ≠ r → x r s + x s t ≤ 1 + x r t) := by rfl

@[simp]
theorem hasWeakOrderTransitivity_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    HasWeakOrderTransitivity x ↔
      ∀ r s t : Fin n, r ≠ s → s ≠ t → t ≠ r → x r s + x s t ≤ 1 + x r t := Iff.rfl

/-- Off-diagonal integrality constraint `x_{rs} ∈ {0, 1}` for all distinct `r, s ∈ Fin n`. -/
def HasOffDiagBinary {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ r s : Fin n, r ≠ s → x r s = 0 ∨ x r s = 1

theorem hasOffDiagBinary_def {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    HasOffDiagBinary x = (∀ r s : Fin n, r ≠ s → x r s = 0 ∨ x r s = 1) := by rfl

@[simp]
theorem hasOffDiagBinary_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    HasOffDiagBinary x ↔ ∀ r s : Fin n, r ≠ s → x r s = 0 ∨ x r s = 1 := Iff.rfl

/-- Every off-diagonal entry of a binary precedence-or-tie matrix is nonnegative. -/
theorem HasOffDiagBinary.nonneg {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (h : HasOffDiagBinary x) {r s : Fin n} (hrs : r ≠ s) : 0 ≤ x r s := by
  rcases h r s hrs with h0 | h1 <;> linarith

/-- Every off-diagonal entry of a binary precedence-or-tie matrix is at most `1`. -/
theorem HasOffDiagBinary.le_one {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (h : HasOffDiagBinary x) {r s : Fin n} (hrs : r ≠ s) : x r s ≤ 1 := by
  rcases h r s hrs with h0 | h1 <;> linarith

/-- Feasibility predicate for the base weak-order integer programming framework: comparability,
transitivity, and binary off-diagonal entries. -/
def IsWeakOrderFeasible {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧ HasOffDiagBinary x

theorem isWeakOrderFeasible_def {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    IsWeakOrderFeasible x =
      (HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧ HasOffDiagBinary x) := by rfl

@[simp]
theorem isWeakOrderFeasible_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    IsWeakOrderFeasible x ↔
      HasWeakOrderComparability x ∧ HasWeakOrderTransitivity x ∧ HasOffDiagBinary x := Iff.rfl

/-- Comparability projection of `IsWeakOrderFeasible`. -/
theorem IsWeakOrderFeasible.comparability {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : HasWeakOrderComparability x := hx.1

/-- Transitivity projection of `IsWeakOrderFeasible`. -/
theorem IsWeakOrderFeasible.transitivity {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : HasWeakOrderTransitivity x := hx.2.1

/-- Binary off-diagonal projection of `IsWeakOrderFeasible`. -/
theorem IsWeakOrderFeasible.binary {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : HasOffDiagBinary x := hx.2.2

/-- Three-way classification of any distinct pair `(r, s)` in a feasible weak-order matrix:
either `r` strictly precedes `s`, `r` and `s` are tied, or `s` strictly precedes `r`. -/
theorem IsWeakOrderFeasible.trichotomy {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) {r s : Fin n} (hrs : r ≠ s) :
    (x r s = 1 ∧ x s r = 0) ∨ (x r s = 1 ∧ x s r = 1) ∨ (x r s = 0 ∧ x s r = 1) := by
  have hcomp := hx.comparability.le_add_of_ne hrs
  rcases hx.binary r s hrs with hrs0 | hrs1 <;> rcases hx.binary s r (Ne.symm hrs) with hsr0 | hsr1
  · linarith
  · exact Or.inr (Or.inr ⟨hrs0, hsr1⟩)
  · exact Or.inl ⟨hrs1, hsr0⟩
  · exact Or.inr (Or.inl ⟨hrs1, hsr1⟩)

/-! ### Correspondence with total preorders and linear orders -/

/-- Binary relation on `Fin n` induced by a precedence-or-tie matrix `x`, where `r` is related to
`s` when `r = s` or `x r s = 1`. -/
def weakOrderRel {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n) : Prop :=
  r = s ∨ x r s = 1

theorem weakOrderRel_def {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n) :
    weakOrderRel x r s = (r = s ∨ x r s = 1) := by rfl

@[simp]
theorem weakOrderRel_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} {r s : Fin n} :
    weakOrderRel x r s ↔ r = s ∨ x r s = 1 := Iff.rfl

theorem weakOrderRel_refl {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) :
    weakOrderRel x r r := Or.inl rfl

theorem weakOrderRel_of_ne_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} {r s : Fin n}
    (hrs : r ≠ s) : weakOrderRel x r s ↔ x r s = 1 := by
  simp [hrs]

/-- Every feasible matrix of the weak-order IP model induces a preorder on `Fin n`. -/
theorem IsWeakOrderFeasible.isPreorder_weakOrderRel {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : IsPreorder (Fin n) (weakOrderRel x) where
  refl r := Or.inl rfl
  trans r s t hrs hst := by
    rcases hrs with rfl | hrs1
    · exact hst
    rcases hst with rfl | hst1
    · exact Or.inr hrs1
    by_cases hrt : r = t
    · exact Or.inl hrt
    · by_cases hrs_ne : r = s
      · subst hrs_ne
        exact Or.inr hst1
      · by_cases hst_ne : s = t
        · subst hst_ne
          exact Or.inr hrs1
        · have htr := hx.transitivity r s t hrs_ne hst_ne (Ne.symm hrt)
          rcases hx.binary r t hrt with h0 | h1
          · linarith
          · exact Or.inr h1

/-- Every feasible matrix of the weak-order IP model induces a total relation on `Fin n`. -/
theorem IsWeakOrderFeasible.total_weakOrderRel {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : Std.Total (weakOrderRel x) where
  total r s := by
    by_cases hrs : r = s
    · exact Or.inl (Or.inl hrs)
    · rcases hx.trichotomy hrs with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)

/-- Canonical `0`-`1` precedence-or-tie matrix encoding a binary relation `R` on `Fin n`
(with diagonal normalized to `1` on reflexive relations). -/
noncomputable def weakOrderMatrixOfRel {n : ℕ} (R : Fin n → Fin n → Prop) :
    Matrix (Fin n) (Fin n) ℝ :=
  have := Classical.decPred fun p : Fin n × Fin n ↦ R p.1 p.2
  Matrix.of fun r s ↦ if R (r, s).1 (r, s).2 then 1 else 0

theorem weakOrderMatrixOfRel_def {n : ℕ} (R : Fin n → Fin n → Prop) (r s : Fin n) :
    weakOrderMatrixOfRel R r s = (by classical exact if R r s then 1 else 0) := by
  classical
  simp [weakOrderMatrixOfRel]

@[simp]
theorem weakOrderMatrixOfRel_eq_one_iff {n : ℕ} (R : Fin n → Fin n → Prop) (r s : Fin n) :
    weakOrderMatrixOfRel R r s = 1 ↔ R r s := by
  classical
  rw [weakOrderMatrixOfRel_def]
  split_ifs with h <;> simp [h]

@[simp]
theorem weakOrderMatrixOfRel_eq_zero_iff {n : ℕ} (R : Fin n → Fin n → Prop) (r s : Fin n) :
    weakOrderMatrixOfRel R r s = 0 ↔ ¬ R r s := by
  classical
  rw [weakOrderMatrixOfRel_def]
  split_ifs with h <;> simp [h]

private lemma weakOrderMatrixOfRel_nonneg {n : ℕ} (R : Fin n → Fin n → Prop) (r s : Fin n) :
    0 ≤ weakOrderMatrixOfRel R r s := by
  by_cases h : R r s
  · rw [(weakOrderMatrixOfRel_eq_one_iff R r s).2 h]; norm_num
  · rw [(weakOrderMatrixOfRel_eq_zero_iff R r s).2 h]

private lemma weakOrderMatrixOfRel_le_one {n : ℕ} (R : Fin n → Fin n → Prop) (r s : Fin n) :
    weakOrderMatrixOfRel R r s ≤ 1 := by
  by_cases h : R r s
  · rw [(weakOrderMatrixOfRel_eq_one_iff R r s).2 h]
  · rw [(weakOrderMatrixOfRel_eq_zero_iff R r s).2 h]; norm_num

/-- Any total preorder `R` on `Fin n` yields a feasible matrix of the weak-order IP model. -/
theorem isWeakOrderFeasible_weakOrderMatrixOfRel {n : ℕ} (R : Fin n → Fin n → Prop)
    [IsPreorder (Fin n) R] [Std.Total R] :
    IsWeakOrderFeasible (weakOrderMatrixOfRel R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s _
    rcases Std.Total.total (r := R) r s with hrs | hsr
    · have h1 : weakOrderMatrixOfRel R r s = 1 := (weakOrderMatrixOfRel_eq_one_iff R r s).2 hrs
      have h2 := weakOrderMatrixOfRel_nonneg R s r
      linarith
    · have h1 : weakOrderMatrixOfRel R s r = 1 := (weakOrderMatrixOfRel_eq_one_iff R s r).2 hsr
      have h2 := weakOrderMatrixOfRel_nonneg R r s
      linarith
  · intro r s t _ _ _
    by_cases hrs : R r s <;> by_cases hst : R s t
    · have hrt : R r t := IsTrans.trans r s t hrs hst
      simp [(weakOrderMatrixOfRel_eq_one_iff R _ _).2 hrs,
        (weakOrderMatrixOfRel_eq_one_iff R _ _).2 hst,
        (weakOrderMatrixOfRel_eq_one_iff R _ _).2 hrt]
    · have h0 : weakOrderMatrixOfRel R s t = 0 := (weakOrderMatrixOfRel_eq_zero_iff R s t).2 hst
      have h1 := weakOrderMatrixOfRel_le_one R r s
      have h2 := weakOrderMatrixOfRel_nonneg R r t
      linarith
    · have h0 : weakOrderMatrixOfRel R r s = 0 := (weakOrderMatrixOfRel_eq_zero_iff R r s).2 hrs
      have h1 := weakOrderMatrixOfRel_le_one R s t
      have h2 := weakOrderMatrixOfRel_nonneg R r t
      linarith
    · have h0 : weakOrderMatrixOfRel R r s = 0 := (weakOrderMatrixOfRel_eq_zero_iff R r s).2 hrs
      have h1 : weakOrderMatrixOfRel R s t = 0 := (weakOrderMatrixOfRel_eq_zero_iff R s t).2 hst
      have h2 := weakOrderMatrixOfRel_nonneg R r t
      linarith
  · intro r s _
    by_cases h : R r s
    · exact Or.inr ((weakOrderMatrixOfRel_eq_one_iff R r s).2 h)
    · exact Or.inl ((weakOrderMatrixOfRel_eq_zero_iff R r s).2 h)

@[simp]
theorem weakOrderRel_weakOrderMatrixOfRel {n : ℕ} (R : Fin n → Fin n → Prop) [Std.Refl R] :
    weakOrderRel (weakOrderMatrixOfRel R) = R := by
  ext r s
  simp only [weakOrderRel_iff, weakOrderMatrixOfRel_eq_one_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ refl_of R r) id, Or.inr⟩

theorem weakOrderMatrixOfRel_weakOrderRel_eq_of_ne {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : HasOffDiagBinary x) {r s : Fin n} (hrs : r ≠ s) :
    weakOrderMatrixOfRel (weakOrderRel x) r s = x r s := by
  rcases hx r s hrs with h0 | h1
  · rw [(weakOrderMatrixOfRel_eq_zero_iff _ r s).2]
    · exact h0.symm
    · simp [hrs, h0]
  · rw [(weakOrderMatrixOfRel_eq_one_iff _ r s).2]
    · exact h1.symm
    · simp [h1]

/-- Every feasible matrix of the weak-order IP model induces a preference relation
`Order.IsPreferenceRel` on `Fin n`. -/
theorem IsWeakOrderFeasible.isPreferenceRel_weakOrderRel {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : Order.IsPreferenceRel (weakOrderRel x) :=
  Order.isPreferenceRel_iff_isPreorder_and_stdTotal.2
    ⟨hx.isPreorder_weakOrderRel, hx.total_weakOrderRel⟩

/-- Canonical conversion of a weak-order feasible binary matrix on `Fin n` into a
`GameTheory.WeakOrderPref (Fin n)`. -/
def IsWeakOrderFeasible.toWeakOrderPref {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) : GameTheory.WeakOrderPref (Fin n) :=
  ⟨weakOrderRel x, hx.isPreferenceRel_weakOrderRel⟩

@[simp]
theorem IsWeakOrderFeasible.toWeakOrderPref_apply {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsWeakOrderFeasible x) (r s : Fin n) :
    hx.toWeakOrderPref r s ↔ weakOrderRel x r s := Iff.rfl

/-- Every `GameTheory.WeakOrderPref` on `Fin n` induces a feasible matrix of the weak-order
integer programming model. -/
theorem isWeakOrderFeasible_weakOrderMatrixOfRel_weakOrderPref {n : ℕ}
    (w : GameTheory.WeakOrderPref (Fin n)) :
    IsWeakOrderFeasible (weakOrderMatrixOfRel w.rel) := by
  have hpre : IsPreorder (Fin n) w.rel := { refl := w.refl, trans := fun _ _ _ ↦ w.trans }
  have htot : Std.Total w.rel := { total := w.complete }
  exact isWeakOrderFeasible_weakOrderMatrixOfRel w.rel

@[simp]
theorem weakOrderPref_weakOrderMatrixOfRel {n : ℕ} (w : GameTheory.WeakOrderPref (Fin n)) :
    (isWeakOrderFeasible_weakOrderMatrixOfRel_weakOrderPref w).toWeakOrderPref = w := by
  have hrefl : Std.Refl w.rel := { refl := w.refl }
  exact GameTheory.WeakOrderPref.ext_rel_iff.2 fun r s ↦
    iff_of_eq (congrFun₂ (weakOrderRel_weakOrderMatrixOfRel w.rel) r s)

/-- Linear-order specialization of the IP framework obtained by strengthening comparability
`x_{rs} + x_{sr} ≥ 1` (`r < s`) to the equality `x_{rs} + x_{sr} = 1` (`r < s`). -/
def IsLinearOrderFeasible {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ r s : Fin n, r < s → x r s + x s r = 1) ∧
    HasWeakOrderTransitivity x ∧ HasOffDiagBinary x

theorem isLinearOrderFeasible_def {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    IsLinearOrderFeasible x =
      ((∀ r s : Fin n, r < s → x r s + x s r = 1) ∧
        HasWeakOrderTransitivity x ∧ HasOffDiagBinary x) := by rfl

@[simp]
theorem isLinearOrderFeasible_iff {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    IsLinearOrderFeasible x ↔
      (∀ r s : Fin n, r < s → x r s + x s r = 1) ∧
        HasWeakOrderTransitivity x ∧ HasOffDiagBinary x := Iff.rfl

/-- Every linear-order feasible matrix is weak-order feasible. -/
theorem IsLinearOrderFeasible.isWeakOrderFeasible {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsLinearOrderFeasible x) : IsWeakOrderFeasible x :=
  ⟨fun r s hrs ↦ (hx.1 r s hrs).ge, hx.2.1, hx.2.2⟩

/-- Replacing the comparability inequality with `x_{rs} + x_{sr} = 1` characterizes linear orders
on `Fin n`. -/
theorem IsLinearOrderFeasible.isLinearOrder_weakOrderRel {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsLinearOrderFeasible x) : IsLinearOrder (Fin n) (weakOrderRel x) := by
  have hwo := hx.isWeakOrderFeasible
  have hpre := hwo.isPreorder_weakOrderRel
  have htot := hwo.total_weakOrderRel
  refine { toIsPreorder := hpre, toTotal := htot, antisymm := ?_ }
  intro r s hrs hsr
  by_contra hne
  have hrs1 : x r s = 1 := (weakOrderRel_of_ne_iff hne).1 hrs
  have hsr1 : x s r = 1 := (weakOrderRel_of_ne_iff (Ne.symm hne)).1 hsr
  rcases lt_trichotomy r s with hlt | h_eq | hgt
  · have heq := hx.1 r s hlt; linarith
  · exact hne h_eq
  · have heq := hx.1 s r hgt; linarith

/-- Conversely, every linear order `R` on `Fin n` produces a matrix satisfying
`IsLinearOrderFeasible`. -/
theorem isLinearOrderFeasible_weakOrderMatrixOfRel {n : ℕ} (R : Fin n → Fin n → Prop)
    [IsLinearOrder (Fin n) R] : IsLinearOrderFeasible (weakOrderMatrixOfRel R) := by
  have hwo := isWeakOrderFeasible_weakOrderMatrixOfRel R
  refine ⟨?_, hwo.transitivity, hwo.binary⟩
  intro r s hlt
  rcases Std.Total.total (r := R) r s with hrs | hsr
  · have hnsr : ¬ R s r := fun hsr ↦ hlt.ne (antisymm_of R hrs hsr)
    rw [(weakOrderMatrixOfRel_eq_one_iff R r s).2 hrs,
      (weakOrderMatrixOfRel_eq_zero_iff R s r).2 hnsr]
    ring
  · have hnrs : ¬ R r s := fun hrs ↦ hlt.ne (antisymm_of R hrs hsr)
    rw [(weakOrderMatrixOfRel_eq_zero_iff R r s).2 hnrs,
      (weakOrderMatrixOfRel_eq_one_iff R s r).2 hsr]
    ring

/-! ### Solution-exclusion cut for alternative optima -/

/-- Linear Hamming-distance expression used to exclude a previously found binary solution `xHat`
when enumerating alternative optimal weak orders. -/
def exclusionCutSum {n : ℕ} (xHat x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r, ((1 - xHat r s) * x r s + xHat r s * (1 - x r s))

theorem exclusionCutSum_def {n : ℕ} (xHat x : Matrix (Fin n) (Fin n) ℝ) :
    exclusionCutSum xHat x =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
        ((1 - xHat r s) * x r s + xHat r s * (1 - x r s)) := by rfl

private lemma binary_mismatch_term_eq {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((1 - a) * b + a * (1 - b) = 0 ∧ b = a) ∨
      ((1 - a) * b + a * (1 - b) = 1 ∧ b ≠ a) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- The exclusion cut `1 ≤ exclusionCutSum xHat x` holds on off-diagonal binary matrices if and
only if `x` differs from `xHat` on at least one off-diagonal pair `(r, s)` with `r ≠ s`. -/
theorem one_le_exclusionCutSum_iff {n : ℕ} {xHat x : Matrix (Fin n) (Fin n) ℝ}
    (hxHat : HasOffDiagBinary xHat) (hx : HasOffDiagBinary x) :
    1 ≤ exclusionCutSum xHat x ↔ ∃ r s : Fin n, r ≠ s ∧ x r s ≠ xHat r s := by
  constructor
  · intro hle
    by_contra h_all
    push Not at h_all
    have hzero : exclusionCutSum xHat x = 0 := by
      rw [exclusionCutSum_def]
      apply Finset.sum_eq_zero
      intro r _
      apply Finset.sum_eq_zero
      intro s hs
      have hrs : r ≠ s := (Finset.mem_erase.1 hs).1.symm
      rw [h_all r s hrs]
      rcases hxHat r s hrs with h0 | h1
      · rw [h0]; ring
      · rw [h1]; ring
    linarith
  · rintro ⟨r₀, s₀, hrs₀, hne₀⟩
    have hnonneg : ∀ r : Fin n, ∀ s ∈ Finset.univ.erase r,
        0 ≤ (1 - xHat r s) * x r s + xHat r s * (1 - x r s) := by
      intro r s hs
      have hrs : r ≠ s := (Finset.mem_erase.1 hs).1.symm
      rcases binary_mismatch_term_eq (hxHat r s hrs) (hx r s hrs) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        linarith
    have hterm1 : (1 - xHat r₀ s₀) * x r₀ s₀ + xHat r₀ s₀ * (1 - x r₀ s₀) = 1 := by
      rcases binary_mismatch_term_eq (hxHat r₀ s₀ hrs₀) (hx r₀ s₀ hrs₀) with ⟨_, heq⟩ | ⟨h1, _⟩
      · exact absurd heq hne₀
      · exact h1
    have hs₀_mem : s₀ ∈ Finset.univ.erase r₀ :=
      Finset.mem_erase.2 ⟨hrs₀.symm, Finset.mem_univ s₀⟩
    have hinner : 1 ≤ ∑ s ∈ Finset.univ.erase r₀,
        ((1 - xHat r₀ s) * x r₀ s + xHat r₀ s * (1 - x r₀ s)) := by
      calc
        (1 : ℝ) = (1 - xHat r₀ s₀) * x r₀ s₀ + xHat r₀ s₀ * (1 - x r₀ s₀) := hterm1.symm
        _ ≤ ∑ s ∈ Finset.univ.erase r₀,
              ((1 - xHat r₀ s) * x r₀ s + xHat r₀ s * (1 - x r₀ s)) :=
          Finset.single_le_sum (hnonneg r₀) hs₀_mem
    have houter_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∑ s ∈ Finset.univ.erase r,
          ((1 - xHat r s) * x r s + xHat r s * (1 - x r s)) :=
      fun r _ ↦ Finset.sum_nonneg (hnonneg r)
    rw [exclusionCutSum_def]
    exact le_trans hinner (Finset.single_le_sum houter_nonneg (Finset.mem_univ r₀))

/-- Iterative multi-solution exclusion cuts hold for a finite set `S` of off-diagonal binary
matrices if and only if `x` differs from every previously found solution `xHat ∈ S` on at least
one off-diagonal pair `(r, s)` with `r ≠ s`. -/
theorem forall_le_exclusionCutSum_iff {n : ℕ}
    {S : Finset (Matrix (Fin n) (Fin n) ℝ)} (hS : ∀ xHat ∈ S, HasOffDiagBinary xHat)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : HasOffDiagBinary x) :
    (∀ xHat ∈ S, 1 ≤ exclusionCutSum xHat x) ↔
      ∀ xHat ∈ S, ∃ r s : Fin n, r ≠ s ∧ x r s ≠ xHat r s :=
  forall₂_congr fun xHat hxHat ↦ one_le_exclusionCutSum_iff (hS xHat hxHat) hx

end

end Papers.arxiv_2511_19345
