module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.Quotient
public import Papers.arxiv_2501_14567.CommonCause

import Mathlib.Order.Atoms.Finite

/-!
# Finite Boolean Algebra Obstruction, Null-Ideal Quotients, and Sharpness

This module formalizes the finite Boolean algebra common-cause completeness obstruction from
Section 3 of Dominika Burešová, *"A countable Boolean algebra that is Reichenbach's common cause
complete"* (`arXiv:2501.14567v1`), together with its null-ideal quotient reduction and sharpness
counterexample without strict positivity:

1. **Finite Boolean algebra obstruction under strict positivity**: impossibility of nontrivial
   common cause completeness on finite Boolean algebras equipped with strictly positive probability
   measures (`isTriviallyCommonCauseComplete_of_finite_of_strictPos`,
   `not_isNontriviallyCommonCauseComplete_of_finite_of_strictPos`).
2. **Null-ideal quotient reduction**: unconditional descent of any probability measure
   `p : ProbMeasure B` to the strictly positive quotient measure `quotientProbMeasure p` on
   `B / nullIdeal p` (`nullIdeal`, `quotientProbMeasure`,
   `quotientProbMeasure_isStrictlyPositive`,
   `quotientProbMeasure_not_isNontriviallyCommonCauseComplete_of_finite`).
3. **Sharpness counterexample**: the 16-element finite probability space `(Set (Fin 4),
   finFourSplitProb)` with weights `(1/2, 1/2, 0, 0)` demonstrating that strict positivity cannot
   be omitted on raw finite Boolean algebras with nonzero null elements
   (`finFourSplitProb_isNontriviallyCommonCauseComplete`).

## Main declarations

- `Papers.arxiv_2501_14567.isTriviallyCommonCauseComplete_of_finite_of_strictPos`,
  `Papers.arxiv_2501_14567.not_isNontriviallyCommonCauseComplete_of_finite_of_strictPos`
- `Papers.arxiv_2501_14567.nullIdeal`, `Papers.arxiv_2501_14567.quotientProbMeasure`,
  `Papers.arxiv_2501_14567.quotientProbMeasure_isStrictlyPositive`,
  `Papers.arxiv_2501_14567.quotientProbMeasure_isTriviallyCommonCauseComplete_of_finite`,
  `Papers.arxiv_2501_14567.quotientProbMeasure_not_isNontriviallyCommonCauseComplete_of_finite`
- `Papers.arxiv_2501_14567.finFourSplitProb`,
  `Papers.arxiv_2501_14567.not_isStrictlyPositive_finFourSplitProb`,
  `Papers.arxiv_2501_14567.finFourSplitProb_isCommonCauseComplete`,
  `Papers.arxiv_2501_14567.not_isTriviallyCommonCauseComplete_finFourSplitProb`,
  `Papers.arxiv_2501_14567.finFourSplitProb_isNontriviallyCommonCauseComplete`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Section 3, line 217):
  - Finite Boolean algebra remark (`main.tex` line 217):
    `isTriviallyCommonCauseComplete_of_finite_of_strictPos`,
    `not_isNontriviallyCommonCauseComplete_of_finite_of_strictPos`,
    `nullIdeal`, `quotientProbMeasure`, `quotientProbMeasure_isStrictlyPositive`,
    `quotientProbMeasure_isTriviallyCommonCauseComplete_of_finite`,
    `quotientProbMeasure_not_isNontriviallyCommonCauseComplete_of_finite`,
    `finFourSplitProb`, `finFourSplitProb_isNontriviallyCommonCauseComplete`.

## Formalization Notes

1. **Strict positivity in the finite Boolean algebra remark (`arXiv:2501.14567v1`, `main.tex` line
   217)**:
   The remark that finite Boolean algebras can be only trivially common cause complete holds for
   every strictly positive probability measure on a finite Boolean algebra
   (`isTriviallyCommonCauseComplete_of_finite_of_strictPos`), and therefore unconditionally on the
   reduced quotient Boolean algebra modulo the measure-zero ideal
   (`quotientProbMeasure_not_isNontriviallyCommonCauseComplete_of_finite`). Without strict
   positivity, splitting atoms by zero-measure elements allows nontrivial common cause completeness
   on finite Boolean algebras, witnessed on `Set (Fin 4)` with weights `(1/2, 1/2, 0, 0)`
   (`finFourSplitProb_isNontriviallyCommonCauseComplete`). See `README.md#formalization-notes`.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2501_14567

open BooleanAlgebra

/-! ### Finite Boolean algebra obstruction and null-ideal quotient reduction -/

section FiniteObstructionAndQuotient

variable {B : Type*} [BooleanAlgebra B]

/-- Every strictly positive common-cause-complete probability measure on a finite Boolean algebra
is trivially common cause complete. -/
theorem isTriviallyCommonCauseComplete_of_finite_of_strictPos [Finite B]
    {p : ProbMeasure B} (hp : p.IsStrictlyPositive) (hccc : IsCommonCauseComplete p) :
    IsTriviallyCommonCauseComplete p := by
  rw [isTriviallyCommonCauseComplete_iff]
  intro a₀ b₀ hab₀
  by_contra hcov_not
  have hcov₀ : 0 < p.cov a₀ b₀ := lt_of_not_ge hcov_not
  let d₁ : B := a₀ ⊓ b₀
  let d₂ : B := (a₀ ⊔ b₀) \ (a₀ ⊓ b₀)
  let d₃ : B := (a₀ ⊔ b₀)ᶜ
  have hd₁ : d₁ ≠ ⊥ := hp.map_pos_iff.mp (p.map_inf_pos_of_cov_pos hcov₀)
  have hd₂ : d₂ ≠ ⊥ := by
    intro h0
    have hle : a₀ ⊔ b₀ ≤ a₀ ⊓ b₀ := sdiff_eq_bot_iff.mp h0
    exact hab₀ (le_antisymm (le_sup_left.trans (hle.trans inf_le_right))
      (le_sup_right.trans (hle.trans inf_le_left)))
  have hd₃ : d₃ ≠ ⊥ := by
    have hpos : 0 < p d₃ := by
      change 0 < p (a₀ ⊔ b₀)ᶜ
      rw [compl_sup, p.map_compl_inf_compl]
      exact p.one_add_map_inf_sub_pos_of_cov_pos hcov₀
    exact hp.map_pos_iff.mp hpos
  obtain ⟨e₁, he₁, he₁_le⟩ := (eq_bot_or_exists_atom_le d₁).resolve_left hd₁
  obtain ⟨e₂, he₂, he₂_le⟩ := (eq_bot_or_exists_atom_le d₂).resolve_left hd₂
  have hdisj₁₂ : Disjoint e₁ e₂ :=
    (disjoint_sdiff_self_right : Disjoint d₁ d₂).mono he₁_le he₂_le
  have he₁_lt : e₁ < e₁ ⊔ e₂ := by
    refine lt_of_le_of_ne le_sup_left fun h ↦ he₂.ne_bot ?_
    have he₂_le_e₁ : e₂ ≤ e₁ := le_sup_right.trans h.symm.le
    exact hdisj₁₂.symm.eq_bot_of_le he₂_le_e₁
  have hsup_ne_top : e₁ ⊔ e₂ ≠ ⊤ := by
    intro htop
    have hab_top : a₀ ⊔ b₀ = ⊤ := top_unique <| by
      rw [← htop, ← sup_sdiff_cancel_right (inf_le_sup : a₀ ⊓ b₀ ≤ a₀ ⊔ b₀)]
      exact sup_le_sup he₁_le he₂_le
    exact hd₃ (by change (a₀ ⊔ b₀)ᶜ = ⊥; rw [hab_top, compl_top])
  have hcov_e : 0 < p.cov e₁ (e₁ ⊔ e₂) := by
    have hcov_eq : p.cov e₁ (e₁ ⊔ e₂) = p e₁ * (1 - p (e₁ ⊔ e₂)) := by
      rw [ProbMeasure.cov_def, inf_eq_left.mpr le_sup_left]
      ring
    rw [hcov_eq]
    exact mul_pos (hp.map_pos_iff.mpr he₁.ne_bot)
      (sub_pos.mpr (hp.map_lt_one_iff.mpr hsup_ne_top))
  obtain ⟨c, hcc⟩ := (isCommonCauseComplete_iff p).mp hccc _ _ he₁_lt.ne hcov_e
  obtain ⟨hc_gt, hc_lt⟩ := lt_and_lt_of_isCommonCause_of_le_of_strictPos hp le_sup_left hcc
  have hc_decomp : c = e₁ ⊔ (c ⊓ e₂) := by
    calc
      c = c ⊓ (e₁ ⊔ e₂) := (inf_eq_left.mpr hc_lt.le).symm
      _ = (c ⊓ e₁) ⊔ (c ⊓ e₂) := inf_sup_left c e₁ e₂
      _ = e₁ ⊔ (c ⊓ e₂) := by rw [inf_eq_right.mpr hc_gt.le]
  rcases he₂.le_iff.mp inf_le_right with hbot | hfull
  · rw [hbot, sup_bot_eq] at hc_decomp
    exact hc_gt.ne' hc_decomp
  · rw [hfull] at hc_decomp
    exact hc_lt.ne hc_decomp

/-- No strictly positive probability measure on a finite Boolean algebra is nontrivially common
cause complete. -/
theorem not_isNontriviallyCommonCauseComplete_of_finite_of_strictPos [Finite B]
    {p : ProbMeasure B} (hp : p.IsStrictlyPositive) :
    ¬ IsNontriviallyCommonCauseComplete p := by
  rw [isNontriviallyCommonCauseComplete_iff]
  exact fun ⟨hccc, hnot_triv⟩ ↦
    hnot_triv (isTriviallyCommonCauseComplete_of_finite_of_strictPos hp hccc)

/-- The null order ideal `{x : B | p x = 0}` of measure-zero elements of a probability measure `p`
on a Boolean algebra `B`. -/
@[nolint defsWithUnderscore]
def nullIdeal (p : ProbMeasure B) : Order.Ideal B where
  carrier := {x : B | p x = 0}
  lower' {_ _} hxy hy := le_antisymm ((p.mono hxy).trans_eq hy) (p.nonneg _)
  nonempty' := ⟨⊥, p.map_bot⟩
  directed' x hx y hy :=
    ⟨x ⊔ y,
      le_antisymm ((p.map_sup_le x y).trans_eq (by rw [hx, hy, add_zero])) (p.nonneg (x ⊔ y)),
      le_sup_left, le_sup_right⟩

lemma nullIdeal_def (p : ProbMeasure B) : (nullIdeal p : Set B) = {x : B | p x = 0} := by
  delta nullIdeal; rfl

@[simp, grind =]
lemma mem_nullIdeal (p : ProbMeasure B) {x : B} : x ∈ nullIdeal p ↔ p x = 0 := Iff.rfl

/-- The null ideal `nullIdeal p` of any probability measure `p` is proper (`⊤ ∉ nullIdeal p`). -/
instance instIsProperNullIdeal (p : ProbMeasure B) : (nullIdeal p).IsProper :=
  Order.Ideal.isProper_iff_top_notMem.mpr (by rw [mem_nullIdeal, p.map_top]; exact one_ne_zero)

/-- Any two elements whose symmetric difference lies in `nullIdeal p` have equal probability. -/
lemma map_eq_of_symmDiff_mem_nullIdeal (p : ProbMeasure B) {x y : B}
    (hxy : x ∆ y ∈ nullIdeal p) : p x = p y := by
  have hx_sdiff : p (x \ y) = 0 :=
    (nullIdeal p).lower (by rw [symmDiff_def]; exact le_sup_left) hxy
  have hy_sdiff : p (y \ x) = 0 :=
    (nullIdeal p).lower (by rw [symmDiff_def]; exact le_sup_right) hxy
  have hx := p.map_sdiff x y
  have hy := p.map_sdiff y x
  rw [inf_comm] at hy
  linarith

/-- Reduced probability measure on the quotient Boolean algebra `(nullIdeal p).BooleanQuotient`
(`B / nullIdeal p`) obtained by descending `p` modulo measure-zero symmetric differences. -/
@[nolint defsWithUnderscore]
def quotientProbMeasure (p : ProbMeasure B) : ProbMeasure (nullIdeal p).BooleanQuotient where
  toFun := Quotient.lift p fun _ _ hxy ↦ map_eq_of_symmDiff_mem_nullIdeal p hxy
  map_bot' := p.map_bot
  nonneg' := Order.Ideal.BooleanQuotient.ind fun x ↦ p.nonneg x
  map_sup_disjoint' {q₁ q₂} hdisj := by
    induction q₁ using Order.Ideal.BooleanQuotient.ind with | h x =>
    induction q₂ using Order.Ideal.BooleanQuotient.ind with | h y =>
    have hinf_zero : p (x ⊓ y) = 0 := by
      rw [← mem_nullIdeal p, ← Order.Ideal.mkBooleanQuotient_eq_bot_iff,
        map_inf (nullIdeal p).mkBooleanQuotient]
      exact hdisj.eq_bot
    change p (x ⊔ y) = p x + p y
    rw [p.map_sup x y, hinf_zero, sub_zero]
  map_top' := p.map_top

@[simp, grind =]
lemma quotientProbMeasure_mk (p : ProbMeasure B) (x : B) :
    quotientProbMeasure p ((nullIdeal p).mkBooleanQuotient x) = p x := by
  delta quotientProbMeasure; rfl

@[simp, grind =]
lemma quotientProbMeasure_comap_mk (p : ProbMeasure B) :
    (quotientProbMeasure p).comap (nullIdeal p).mkBooleanQuotient = p :=
  ProbMeasure.ext fun x ↦ by rw [ProbMeasure.comap_apply, quotientProbMeasure_mk]

/-- The descended probability measure `quotientProbMeasure p` on `(nullIdeal p).BooleanQuotient`
is always strictly positive. -/
theorem quotientProbMeasure_isStrictlyPositive (p : ProbMeasure B) :
    (quotientProbMeasure p).IsStrictlyPositive := by
  rw [ProbMeasure.isStrictlyPositive_iff]
  refine Order.Ideal.BooleanQuotient.ind fun x hx ↦ ?_
  rw [quotientProbMeasure_mk, ← mem_nullIdeal p] at hx
  exact Order.Ideal.mkBooleanQuotient_eq_bot_iff.mpr hx

/-- On any finite Boolean algebra `B`, if the reduced quotient measure `quotientProbMeasure p` is
common cause complete, then it is trivially common cause complete. -/
theorem quotientProbMeasure_isTriviallyCommonCauseComplete_of_finite [Finite B]
    (p : ProbMeasure B) (hccc : IsCommonCauseComplete (quotientProbMeasure p)) :
    IsTriviallyCommonCauseComplete (quotientProbMeasure p) := by
  have : Finite (nullIdeal p).BooleanQuotient :=
    Finite.of_surjective _ (nullIdeal p).mkBooleanQuotient_surjective
  exact isTriviallyCommonCauseComplete_of_finite_of_strictPos
    (quotientProbMeasure_isStrictlyPositive p) hccc

/-- On any finite Boolean algebra `B`, the reduced quotient measure `quotientProbMeasure p` on
`(nullIdeal p).BooleanQuotient` is never nontrivially common cause complete. -/
theorem quotientProbMeasure_not_isNontriviallyCommonCauseComplete_of_finite [Finite B]
    (p : ProbMeasure B) :
    ¬ IsNontriviallyCommonCauseComplete (quotientProbMeasure p) := by
  rw [isNontriviallyCommonCauseComplete_iff]
  exact fun ⟨hccc, hnot_triv⟩ ↦
    hnot_triv (quotientProbMeasure_isTriviallyCommonCauseComplete_of_finite p hccc)

end FiniteObstructionAndQuotient

/-! ### Finite non-strictly-positive sharpness counterexample on `Set (Fin 4)` -/

section FiniteCounterexample

/-- Probability measure on the 16-element finite Boolean algebra `Set (Fin 4)` assigning weights
`(1/2, 1/2, 0, 0)` to `(0, 1, 2, 3)`. The two null points `2` and `3` split each atom of mass `1/2`
into a four-element equivalence class, making `finFourSplitProb` nontrivially common cause complete
despite finiteness of `Set (Fin 4)`. -/
@[nolint defsWithUnderscore]
noncomputable def finFourSplitProb : ProbMeasure (Set (Fin 4)) :=
  ProbMeasure.ofWeights (fun i : Fin 4 ↦ if i.val < 2 then 1 / 2 else 0)
    (fun i ↦ by split_ifs <;> norm_num)
    (by rw [(by decide : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3})]; norm_num)

lemma finFourSplitProb_def :
    finFourSplitProb =
      ProbMeasure.ofWeights (fun i : Fin 4 ↦ if i.val < 2 then 1 / 2 else 0)
        (fun i ↦ by split_ifs <;> norm_num)
        (by rw [(by decide : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3})]; norm_num) := by
  delta finFourSplitProb; rfl

/-- Explicit two-point indicator evaluation of `finFourSplitProb` on `s : Set (Fin 4)`. -/
lemma finFourSplitProb_apply (s : Set (Fin 4)) :
    finFourSplitProb s =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) 0 + s.indicator (fun _ ↦ (1 / 2 : ℝ)) 1 := by
  rw [finFourSplitProb_def, ProbMeasure.ofWeights_apply]
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have h0 : s.indicator (fun i : Fin 4 ↦ if i.val < 2 then (1 / 2 : ℝ) else 0) 0 =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) 0 := by by_cases hm : (0 : Fin 4) ∈ s <;> simp [hm]
  have h1 : s.indicator (fun i : Fin 4 ↦ if i.val < 2 then (1 / 2 : ℝ) else 0) 1 =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) 1 := by by_cases hm : (1 : Fin 4) ∈ s <;> simp [hm]
  have h2 : s.indicator (fun i : Fin 4 ↦ if i.val < 2 then (1 / 2 : ℝ) else 0) 2 = 0 := by
    by_cases hm : (2 : Fin 4) ∈ s <;> simp [hm]
  have h3 : s.indicator (fun i : Fin 4 ↦ if i.val < 2 then (1 / 2 : ℝ) else 0) 3 = 0 := by
    by_cases hm : (3 : Fin 4) ∈ s <;> simp [hm]
  rw [huniv]
  simp only [Finset.mem_insert, Fin.isValue, Fin.reduceEq, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [h0, h1, h2, h3]; ring

@[simp, grind =]
lemma finFourSplitProb_singleton_zero : finFourSplitProb {0} = 1 / 2 := by
  rw [finFourSplitProb_def, ProbMeasure.ofWeights_singleton]; norm_num

@[simp, grind =]
lemma finFourSplitProb_singleton_one : finFourSplitProb {1} = 1 / 2 := by
  rw [finFourSplitProb_def, ProbMeasure.ofWeights_singleton]; norm_num

@[simp, grind =]
lemma finFourSplitProb_singleton_two : finFourSplitProb {2} = 0 := by
  rw [finFourSplitProb_def, ProbMeasure.ofWeights_singleton]; norm_num

@[simp, grind =]
lemma finFourSplitProb_singleton_three : finFourSplitProb {3} = 0 := by
  rw [finFourSplitProb_def, ProbMeasure.ofWeights_singleton]; norm_num

/-- `finFourSplitProb` is not strictly positive (since `{2} ≠ ∅` has probability `0`). -/
theorem not_isStrictlyPositive_finFourSplitProb : ¬ finFourSplitProb.IsStrictlyPositive := by
  rw [finFourSplitProb_def, ProbMeasure.isStrictlyPositive_ofWeights_iff]
  push Not
  exact ⟨2, by norm_num⟩

private lemma finFourSplitProb_eq_zero_of_notMem {s : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∉ s) (h1 : (1 : Fin 4) ∉ s) : finFourSplitProb s = 0 := by
  rw [finFourSplitProb_apply, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, add_zero]

private lemma finFourSplitProb_eq_one_of_mem {s : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∈ s) (h1 : (1 : Fin 4) ∈ s) : finFourSplitProb s = 1 := by
  rw [finFourSplitProb_apply, Set.indicator_of_mem h0, Set.indicator_of_mem h1]
  norm_num

private lemma finFourSplitProb_eq_half_of_zero {s : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∈ s) (h1 : (1 : Fin 4) ∉ s) : finFourSplitProb s = 1 / 2 := by
  rw [finFourSplitProb_apply, Set.indicator_of_mem h0, Set.indicator_of_notMem h1, add_zero]

private lemma finFourSplitProb_eq_half_of_one {s : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∉ s) (h1 : (1 : Fin 4) ∈ s) : finFourSplitProb s = 1 / 2 := by
  rw [finFourSplitProb_apply, Set.indicator_of_notMem h0, Set.indicator_of_mem h1, zero_add]

private lemma finFourSplitProb_mem_dichotomy_of_pos_of_lt_one {s : Set (Fin 4)}
    (hpos : 0 < finFourSplitProb s) (hlt : finFourSplitProb s < 1) :
    ((0 : Fin 4) ∈ s ∧ (1 : Fin 4) ∉ s) ∨ ((0 : Fin 4) ∉ s ∧ (1 : Fin 4) ∈ s) := by
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s
  · linarith [finFourSplitProb_eq_one_of_mem h0 h1]
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · linarith [finFourSplitProb_eq_zero_of_notMem h0 h1]

private lemma finFourSplitProb_mem_dichotomy_of_cov_pos {a b : Set (Fin 4)}
    (hcov : 0 < finFourSplitProb.cov a b) :
    ((0 : Fin 4) ∈ a ∧ (1 : Fin 4) ∉ a ∧ (0 : Fin 4) ∈ b ∧ (1 : Fin 4) ∉ b) ∨
      ((0 : Fin 4) ∉ a ∧ (1 : Fin 4) ∈ a ∧ (0 : Fin 4) ∉ b ∧ (1 : Fin 4) ∈ b) := by
  have ha := finFourSplitProb_mem_dichotomy_of_pos_of_lt_one
    (finFourSplitProb.map_pos_left_of_cov_pos hcov)
    (finFourSplitProb.map_lt_one_left_of_cov_pos hcov)
  have hb := finFourSplitProb_mem_dichotomy_of_pos_of_lt_one
    (finFourSplitProb.map_pos_right_of_cov_pos hcov)
    (finFourSplitProb.map_lt_one_right_of_cov_pos hcov)
  have hab_pos := finFourSplitProb.map_inf_pos_of_cov_pos hcov
  rcases ha with ⟨h0a, h1a⟩ | ⟨h0a, h1a⟩ <;> rcases hb with ⟨h0b, h1b⟩ | ⟨h0b, h1b⟩
  · exact Or.inl ⟨h0a, h1a, h0b, h1b⟩
  · exfalso
    have h0ab : (0 : Fin 4) ∉ a ⊓ b := fun hm ↦ h0b hm.2
    have h1ab : (1 : Fin 4) ∉ a ⊓ b := fun hm ↦ h1a hm.1
    linarith [finFourSplitProb_eq_zero_of_notMem h0ab h1ab]
  · exfalso
    have h0ab : (0 : Fin 4) ∉ a ⊓ b := fun hm ↦ h0a hm.1
    have h1ab : (1 : Fin 4) ∉ a ⊓ b := fun hm ↦ h1b hm.2
    linarith [finFourSplitProb_eq_zero_of_notMem h0ab h1ab]
  · exact Or.inr ⟨h0a, h1a, h0b, h1b⟩

private lemma finFourSplitProb_isCommonCause_of_same_atom {a b c : Set (Fin 4)}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (h0a : (0 : Fin 4) ∈ a ↔ (0 : Fin 4) ∈ c) (h1a : (1 : Fin 4) ∈ a ↔ (1 : Fin 4) ∈ c)
    (h0b : (0 : Fin 4) ∈ b ↔ (0 : Fin 4) ∈ c) (h1b : (1 : Fin 4) ∈ b ↔ (1 : Fin 4) ∈ c)
    (hc_exact : ((0 : Fin 4) ∈ c ∧ (1 : Fin 4) ∉ c) ∨ ((0 : Fin 4) ∉ c ∧ (1 : Fin 4) ∈ c)) :
    IsCommonCause finFourSplitProb a b c := by
  have hpc : finFourSplitProb c = 1 / 2 := by
    rcases hc_exact with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact finFourSplitProb_eq_half_of_zero h0 h1
    · exact finFourSplitProb_eq_half_of_one h0 h1
  have hpcc : finFourSplitProb cᶜ = 1 / 2 := by rw [finFourSplitProb.map_compl, hpc]; norm_num
  have h_inf_c : ∀ {s : Set (Fin 4)},
      ((0 : Fin 4) ∈ s ↔ (0 : Fin 4) ∈ c) → ((1 : Fin 4) ∈ s ↔ (1 : Fin 4) ∈ c) →
        finFourSplitProb (s ⊓ c) = 1 / 2 ∧ finFourSplitProb (s ⊓ cᶜ) = 0 := by
    intro s hs0 hs1
    refine ⟨?_, ?_⟩
    · rcases hc_exact with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact finFourSplitProb_eq_half_of_zero ⟨hs0.mpr h0, h0⟩ fun hm ↦ h1 hm.2
      · exact finFourSplitProb_eq_half_of_one (fun hm ↦ h0 hm.2) ⟨hs1.mpr h1, h1⟩
    · rcases hc_exact with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact finFourSplitProb_eq_zero_of_notMem (fun hm ↦ hm.2 h0) fun hm ↦ h1 (hs1.mp hm.1)
      · exact finFourSplitProb_eq_zero_of_notMem (fun hm ↦ h0 (hs0.mp hm.1)) fun hm ↦ hm.2 h1
  obtain ⟨hac, hac'⟩ := h_inf_c h0a h1a
  obtain ⟨hbc, hbc'⟩ := h_inf_c h0b h1b
  obtain ⟨habc, habc'⟩ := h_inf_c (s := a ⊓ b)
    (by simp [Set.mem_inter_iff, h0a, h0b]) (by simp [Set.mem_inter_iff, h1a, h1b])
  refine (isCommonCause_iff finFourSplitProb a b c).mpr
    ⟨hab, hca, hcb, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [ProbMeasure.condProb_def, ProbMeasure.condProb_def, ProbMeasure.condProb_def,
      habc, hac, hbc, hpc]
    norm_num
  · rw [ProbMeasure.condProb_def, ProbMeasure.condProb_def, ProbMeasure.condProb_def,
      habc', hac', hbc', hpcc]
    norm_num
  · rw [ProbMeasure.condProb_def, ProbMeasure.condProb_def, hac', hac, hpc, hpcc]; norm_num
  · rw [ProbMeasure.condProb_def, ProbMeasure.condProb_def, hbc', hbc, hpc, hpcc]; norm_num

private lemma exists_ne_of_three_sets {c₁ c₂ c₃ : Set (Fin 4)}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (a b : Set (Fin 4)) :
    ∃ c : Set (Fin 4), (c = c₁ ∨ c = c₂ ∨ c = c₃) ∧ c ≠ a ∧ c ≠ b := by
  by_cases h1a : c₁ = a
  · by_cases h2b : c₂ = b
    · exact ⟨c₃, Or.inr (Or.inr rfl), fun h ↦ h13 (h1a.trans h.symm),
        fun h ↦ h23 (h2b.trans h.symm)⟩
    · exact ⟨c₂, Or.inr (Or.inl rfl), fun h ↦ h12 (h1a.trans h.symm), h2b⟩
  · by_cases h1b : c₁ = b
    · by_cases h2a : c₂ = a
      · exact ⟨c₃, Or.inr (Or.inr rfl), fun h ↦ h23 (h2a.trans h.symm),
          fun h ↦ h13 (h1b.trans h.symm)⟩
      · exact ⟨c₂, Or.inr (Or.inl rfl), h2a, fun h ↦ h12 (h1b.trans h.symm)⟩
    · exact ⟨c₁, Or.inl rfl, h1a, h1b⟩

private lemma ne_of_notMem_mem (x : Fin 4) {s t : Set (Fin 4)} (hxs : x ∉ s) (hxt : x ∈ t) :
    s ≠ t := fun h ↦ hxs (h.symm ▸ hxt)

/-- The finite non-strictly-positive probability measure `finFourSplitProb` on `Set (Fin 4)` is
common cause complete. -/
theorem finFourSplitProb_isCommonCauseComplete : IsCommonCauseComplete finFourSplitProb := by
  rw [isCommonCauseComplete_iff]
  intro a b hab hcov
  rcases finFourSplitProb_mem_dichotomy_of_cov_pos hcov with
      ⟨h0a, h1a, h0b, h1b⟩ | ⟨h0a, h1a, h0b, h1b⟩
  · obtain ⟨c, hc_mem, hca, hcb⟩ := exists_ne_of_three_sets
      (ne_of_notMem_mem 2 (s := {0}) (t := {0, 2}) (by simp) (by simp))
      (ne_of_notMem_mem 3 (s := {0}) (t := {0, 3}) (by simp) (by simp))
      (ne_of_notMem_mem 3 (s := {0, 2}) (t := {0, 3}) (by simp) (by simp)) a b
    have hc0 : (0 : Fin 4) ∈ c := by rcases hc_mem with rfl | rfl | rfl <;> simp
    have hc1 : (1 : Fin 4) ∉ c := by rcases hc_mem with rfl | rfl | rfl <;> simp
    exact ⟨c, finFourSplitProb_isCommonCause_of_same_atom hab hca hcb
      (iff_of_true h0a hc0) (iff_of_false h1a hc1)
      (iff_of_true h0b hc0) (iff_of_false h1b hc1) (Or.inl ⟨hc0, hc1⟩)⟩
  · obtain ⟨c, hc_mem, hca, hcb⟩ := exists_ne_of_three_sets
      (ne_of_notMem_mem 2 (s := {1}) (t := {1, 2}) (by simp) (by simp))
      (ne_of_notMem_mem 3 (s := {1}) (t := {1, 3}) (by simp) (by simp))
      (ne_of_notMem_mem 3 (s := {1, 2}) (t := {1, 3}) (by simp) (by simp)) a b
    have hc0 : (0 : Fin 4) ∉ c := by rcases hc_mem with rfl | rfl | rfl <;> simp
    have hc1 : (1 : Fin 4) ∈ c := by rcases hc_mem with rfl | rfl | rfl <;> simp
    exact ⟨c, finFourSplitProb_isCommonCause_of_same_atom hab hca hcb
      (iff_of_false h0a hc0) (iff_of_true h1a hc1)
      (iff_of_false h0b hc0) (iff_of_true h1b hc1) (Or.inr ⟨hc0, hc1⟩)⟩

/-- `finFourSplitProb` is not trivially common cause complete (`{0}` and `{0, 2}` are distinct with
positive covariance `1 / 4`). -/
theorem not_isTriviallyCommonCauseComplete_finFourSplitProb :
    ¬ IsTriviallyCommonCauseComplete finFourSplitProb := by
  rw [not_isTriviallyCommonCauseComplete_iff]
  refine ⟨{0}, {0, 2}, ne_of_notMem_mem 2 (by simp) (by simp), ?_⟩
  have h_inf : finFourSplitProb (({0} : Set (Fin 4)) ⊓ {0, 2}) = 1 / 2 :=
    finFourSplitProb_eq_half_of_zero ⟨by simp, by simp⟩ (fun hm ↦ by simp at hm)
  have h_b : finFourSplitProb ({0, 2} : Set (Fin 4)) = 1 / 2 :=
    finFourSplitProb_eq_half_of_zero (by simp) (by simp)
  rw [ProbMeasure.cov_def, h_inf, finFourSplitProb_singleton_zero, h_b]
  norm_num

/-- Sharpness of `IsStrictlyPositive` in the finite Boolean algebra obstruction: `Set (Fin 4)` is a
finite Boolean algebra on which `finFourSplitProb` is nontrivially common cause complete. -/
theorem finFourSplitProb_isNontriviallyCommonCauseComplete :
    IsNontriviallyCommonCauseComplete finFourSplitProb :=
  (isNontriviallyCommonCauseComplete_iff finFourSplitProb).mpr
    ⟨finFourSplitProb_isCommonCauseComplete, not_isTriviallyCommonCauseComplete_finFourSplitProb⟩

end FiniteCounterexample

end Papers.arxiv_2501_14567
