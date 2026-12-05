module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Weiling Yang, "A
   recursive definition for the polymatroid Tutte polynomial", arXiv:2510.11046,
   https://arxiv.org/abs/2510.11046. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polymatroid.DeletionContraction
public import PaperLib.Combinatorics.Polymatroid.Slice
public import PaperLib.Combinatorics.Polymatroid.Tutte

/-!
# Polymatroids, Minors, Coordinate Slices, and the Recursive Tutte Operator

Foundational definitions and preliminary minor/slice identities from Section 1 and Section 2 of
Guan, Jin, and Yang, *A recursive definition for the polymatroid Tutte polynomial*
(`arXiv:2510.11046`):

- Polymatroids via canonical `BasePolymatroid α` (and nonnegative `Polymatroid α` / `Matroid α`),
  deletion `P.delete {t}`, contraction `P.contract {t}`, coordinate intervals `P.coordRange t`,
  slices `P.slice ht hj`, and projected slices `P.eraseSlice ht hj`.
- The Bernardi–Kálmán–Postnikov bivariate Tutte polynomial `P.tuttePoly` and its deletion–slice
  recurrence.
- The single-step recursive operator `tutteRecStep`, choice-dependent recursive evaluation
  `recTuttePolyWith`, canonical recursive Tutte polynomial `recTuttePoly`, and specification
  predicate `IsRecTuttePoly`.
- Preliminary slice rank formula and minor commutation identities.

## Main declarations

- `Papers.arxiv_2510_11046.tuttePolyOrd_indep`: order-independence of `\mathscr{T}_P`
  (Theorem 1.7).
- `Papers.arxiv_2510_11046.matroid_tuttePoly_eq_toBasePolymatroid`: Bernardi–Kálmán–Postnikov
  matroid Tutte specialization formula.
- `Papers.arxiv_2510_11046.tutteRecStep`: single-step recursion at `t ∈ P.E` distinguishing
  `(P.coordRange t).card = 1` and `2 ≤ (P.coordRange t).card`.
- `Papers.arxiv_2510_11046.recTuttePolyWith`: well-founded recursive evaluation along an
  element-selection rule `choose`.
- `Papers.arxiv_2510_11046.recTuttePoly`: canonical recursive polymatroid Tutte polynomial.
- `Papers.arxiv_2510_11046.IsRecTuttePoly`: relational specification of the recursive Tutte
  polynomial.
- `Papers.arxiv_2510_11046.eraseSlice_rank_formula`: rank formula for projected slices
  `\widehat{P}^t_j`.
- `Papers.arxiv_2510_11046.delete_delete_comm`, `Papers.arxiv_2510_11046.delete_contract_comm`,
  `Papers.arxiv_2510_11046.contract_delete_comm`,
  `Papers.arxiv_2510_11046.contract_contract_comm`: minor commutation identities.

## Source correspondence

In `arXiv:2510.11046` (`arXiv:2510.11046`,
`An_independent_recursive_definition_of_the_polymatroid_Tutte_polynomial.tex`):
- Section 1: `tuttePolyOrd_indep`, `matroid_tuttePoly_eq_toBasePolymatroid`,
  `tutteRecStep`, `recTuttePolyWith`, `recTuttePoly`, `IsRecTuttePoly`, `tuttePoly_tutteRecStep`.
- Section 2: `eraseSlice_rank_formula`,
  `delete_delete_comm`, `delete_contract_comm`, `contract_delete_comm`, `contract_contract_comm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11046

open scoped BigOperators

section RecursiveDefinition
variable {α : Type*}

/-- The interior coordinate interval `T_t \setminus \{\alpha_t, \beta_t\}` coincides with the
open integer interval `Finset.Ioo (P.minCoord t) (P.maxCoord t)`. -/
theorem coordRange_sdiff_endpoints_eq_Ioo (P : BasePolymatroid α) (t : α) :
    (P.coordRange t \ {P.minCoord t, P.maxCoord t}) =
      Finset.Ioo (P.minCoord t) (P.maxCoord t) := by
  ext j
  simp only [Finset.mem_sdiff, BasePolymatroid.mem_coordRange_iff, Finset.mem_insert,
    Finset.mem_singleton, not_or, Finset.mem_Ioo]
  omega

/-- For `t ∈ P.E`, `(P.coordRange t).card = 1` if and only if `P.maxCoord t = P.minCoord t`. -/
theorem card_coordRange_eq_one_iff {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    (P.coordRange t).card = 1 ↔ P.maxCoord t = P.minCoord t := by
  have hle : P.minCoord t ≤ P.maxCoord t := P.minCoord_le_maxCoord ht
  rw [BasePolymatroid.coordRange_def, Int.card_Icc]
  omega

/-- For `t ∈ P.E`, `2 ≤ (P.coordRange t).card` if and only if `P.minCoord t < P.maxCoord t`. -/
theorem two_le_card_coordRange_iff {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    2 ≤ (P.coordRange t).card ↔ P.minCoord t < P.maxCoord t := by
  have hle : P.minCoord t ≤ P.maxCoord t := P.minCoord_le_maxCoord ht
  rw [BasePolymatroid.coordRange_def, Int.card_Icc]
  omega

/-- Single-step recursion operator for the polymatroid Tutte polynomial at `t ∈ P.E`:
returns `(x + y - 1) * F (P \ {t})` when `|T_t| = 1`, and
`x * F (P \ {t}) + y * F (P / {t}) + ∑_{j ∈ T_t \ {α_t, β_t}} F (\widehat{P}^t_j)` when
`|T_t| ≥ 2`. -/
noncomputable def tutteRecStep (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) : MvPolynomial (Fin 2) ℤ :=
  if P.maxCoord t = P.minCoord t then
    (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F (P.delete {t})
  else
    MvPolynomial.X 0 * F (P.delete {t}) + MvPolynomial.X 1 * F (P.contract {t}) +
      ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        F (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2))

/-- Definitional unfolding of `tutteRecStep`. -/
theorem tutteRecStep_def (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    tutteRecStep F P ht =
      if P.maxCoord t = P.minCoord t then
        (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F (P.delete {t})
      else
        MvPolynomial.X 0 * F (P.delete {t}) + MvPolynomial.X 1 * F (P.contract {t}) +
          ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
            F (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)) := by
  rw [tutteRecStep]

/-- Evaluation of `tutteRecStep` in the degenerate case `|T_t| = 1`
(`P.maxCoord t = P.minCoord t`). -/
theorem tutteRecStep_of_maxCoord_eq_minCoord (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    tutteRecStep F P ht = (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F (P.delete {t}) := by
  rw [tutteRecStep_def, ite_eq_left_iff.mpr fun h ↦ (h hdeg).elim]

/-- Evaluation of `tutteRecStep` in the non-degenerate case `|T_t| ≥ 2`
(`P.minCoord t < P.maxCoord t`). -/
theorem tutteRecStep_of_minCoord_lt_maxCoord (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) (hlt : P.minCoord t < P.maxCoord t) :
    tutteRecStep F P ht =
      MvPolynomial.X 0 * F (P.delete {t}) + MvPolynomial.X 1 * F (P.contract {t}) +
        ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          F (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)) := by
  rw [tutteRecStep_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Unified algebraic expansion of `tutteRecStep` valid for every `t ∈ P.E`. -/
theorem tutteRecStep_eq_unified (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    tutteRecStep F P ht =
      MvPolynomial.X 0 * F (P.delete {t}) + MvPolynomial.X 1 * F (P.contract {t}) +
        ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          F (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)) -
        if P.maxCoord t = P.minCoord t then F (P.delete {t}) else 0 := by
  rcases eq_or_lt_of_le (P.minCoord_le_maxCoord ht) with heq | hlt
  · have hdeg : P.maxCoord t = P.minCoord t := heq.symm
    have hemp : (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach = ∅ := by
      rw [Finset.attach_eq_empty_iff]
      ext j
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    rw [tutteRecStep_of_maxCoord_eq_minCoord F P ht hdeg,
      ite_eq_left_iff.mpr fun h ↦ (h hdeg).elim, hemp, Finset.sum_empty, add_zero,
      BasePolymatroid.delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord
        ht hdeg]
    ring
  · have hndeg : P.maxCoord t ≠ P.minCoord t := by omega
    rw [tutteRecStep_of_minCoord_lt_maxCoord F P ht hlt,
      ite_eq_right_iff.mpr fun h ↦ (hndeg h).elim, sub_zero]

/-- The Bernardi–Kálmán–Postnikov Tutte polynomial `P.tuttePoly` satisfies the recursive step
`tutteRecStep` at every element `t ∈ P.E`. -/
theorem tuttePoly_tutteRecStep (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    P.tuttePoly = tutteRecStep BasePolymatroid.tuttePoly P ht := by
  rcases eq_or_lt_of_le (P.minCoord_le_maxCoord ht) with heq | hlt
  · rw [tutteRecStep_of_maxCoord_eq_minCoord _ P ht heq.symm]
    exact P.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht heq.symm
  · rw [tutteRecStep_of_minCoord_lt_maxCoord _ P ht hlt]
    exact P.tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt

private lemma delete_singleton_card_lt {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    (P.delete {t}).E.card < P.E.card := by
  classical
  rw [BasePolymatroid.delete_E, Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_lt_of_mem ht

private lemma contract_singleton_card_lt {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    (P.contract {t}).E.card < P.E.card := by
  classical
  rw [BasePolymatroid.contract_E, Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_lt_of_mem ht

private lemma eraseSlice_card_lt {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) : (P.eraseSlice ht hj).E.card < P.E.card := by
  classical
  rw [BasePolymatroid.eraseSlice_E]
  exact Finset.card_erase_lt_of_mem ht

/-- Recursive polymatroid Tutte polynomial `\mathscr{T}'_P(x, y)` evaluated along an arbitrary
element-choice rule `choose : ∀ Q, Q.E.Nonempty → {t // t ∈ Q.E}` by recursion on `|P.E|`. -/
noncomputable def recTuttePolyWith
    (choose : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {t // t ∈ Q.E})
    (P : BasePolymatroid α) : MvPolynomial (Fin 2) ℤ :=
  if hE : P.E.Nonempty then
    let t := choose P hE
    if P.maxCoord t.1 = P.minCoord t.1 then
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * recTuttePolyWith choose (P.delete {t.1})
    else
      MvPolynomial.X 0 * recTuttePolyWith choose (P.delete {t.1}) +
        MvPolynomial.X 1 * recTuttePolyWith choose (P.contract {t.1}) +
        ∑ j ∈ (Finset.Ioo (P.minCoord t.1) (P.maxCoord t.1)).attach,
          recTuttePolyWith choose (P.eraseSlice t.2 (P.mem_coordRange_of_mem_Ioo j.2))
  else
    1
termination_by P.E.card
decreasing_by
  all_goals simp_wf
  · exact delete_singleton_card_lt t.2
  · exact delete_singleton_card_lt t.2
  · exact contract_singleton_card_lt t.2
  · exact eraseSlice_card_lt t.2 (P.mem_coordRange_of_mem_Ioo j.2)

/-- Base case: `recTuttePolyWith choose P = 1` when `P.E = ∅`. -/
theorem recTuttePolyWith_of_E_eq_empty
    (choose : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {t // t ∈ Q.E})
    {P : BasePolymatroid α} (hE : P.E = ∅) :
    recTuttePolyWith choose P = 1 := by
  rw [recTuttePolyWith]
  split_ifs with h
  · exact (Finset.not_nonempty_iff_eq_empty.mpr hE h).elim
  · rfl

/-- Recursive unfolding of `recTuttePolyWith choose P` at `t = choose P hE` when `P.E.Nonempty`. -/
theorem recTuttePolyWith_of_nonempty
    (choose : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {t // t ∈ Q.E})
    {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    recTuttePolyWith choose P =
      tutteRecStep (recTuttePolyWith choose) P (choose P hE).2 := by
  conv_lhs => rw [recTuttePolyWith]
  split_ifs
  rfl

/-- Canonical recursive polymatroid Tutte polynomial `\mathscr{T}'_P(x, y)`. -/
noncomputable def recTuttePoly (P : BasePolymatroid α) : MvPolynomial (Fin 2) ℤ :=
  recTuttePolyWith (fun _ hQ ↦ ⟨hQ.choose, hQ.choose_spec⟩) P

/-- Definitional unfolding of `recTuttePoly`. -/
theorem recTuttePoly_def (P : BasePolymatroid α) :
    recTuttePoly P = recTuttePolyWith (fun _ hQ ↦ ⟨hQ.choose, hQ.choose_spec⟩) P := by
  rw [recTuttePoly]

/-- Base case: `recTuttePoly P = 1` when `P.E = ∅`. -/
@[simp] theorem recTuttePoly_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) :
    recTuttePoly P = 1 := by
  rw [recTuttePoly_def]
  exact recTuttePolyWith_of_E_eq_empty _ hE

/-- Relational specification of the recursive polymatroid Tutte polynomial: `F P = 1` on the
empty ground set and `F P = tutteRecStep F P ht` for a chosen `t ∈ P.E` on every nonempty ground
set. -/
def IsRecTuttePoly (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ) : Prop :=
  (∀ P : BasePolymatroid α, P.E = ∅ → F P = 1) ∧
    (∀ (P : BasePolymatroid α) (_ : P.E.Nonempty), ∃ (t : α) (ht : t ∈ P.E),
      F P = tutteRecStep F P ht)

/-- Definitional unfolding of `IsRecTuttePoly`. -/
theorem isRecTuttePoly_def (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ) :
    IsRecTuttePoly F ↔
      (∀ P : BasePolymatroid α, P.E = ∅ → F P = 1) ∧
        (∀ (P : BasePolymatroid α) (_ : P.E.Nonempty), ∃ (t : α) (ht : t ∈ P.E),
          F P = tutteRecStep F P ht) := by
  rw [IsRecTuttePoly]

/-- Every choice-rule instantiation `recTuttePolyWith choose` satisfies `IsRecTuttePoly`. -/
theorem isRecTuttePoly_recTuttePolyWith
    (choose : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {t // t ∈ Q.E}) :
    IsRecTuttePoly (recTuttePolyWith choose) := by
  rw [isRecTuttePoly_def]
  exact ⟨fun _ hE ↦ recTuttePolyWith_of_E_eq_empty choose hE,
    fun P hE ↦ ⟨(choose P hE).1, (choose P hE).2, recTuttePolyWith_of_nonempty choose hE⟩⟩

/-- The canonical recursive Tutte polynomial `recTuttePoly` satisfies `IsRecTuttePoly`. -/
theorem isRecTuttePoly_recTuttePoly : IsRecTuttePoly (recTuttePoly (α := α)) := by
  have h : recTuttePoly (α := α) =
      recTuttePolyWith (fun _ hQ ↦ ⟨hQ.choose, hQ.choose_spec⟩) := by
    funext P; exact recTuttePoly_def P
  rw [h]
  exact isRecTuttePoly_recTuttePolyWith _

/-- The Bernardi–Kálmán–Postnikov Tutte polynomial `BasePolymatroid.tuttePoly` satisfies
`IsRecTuttePoly`. -/
theorem isRecTuttePoly_tuttePoly : IsRecTuttePoly (BasePolymatroid.tuttePoly (α := α)) := by
  rw [isRecTuttePoly_def]
  exact ⟨fun _ hE ↦ BasePolymatroid.tuttePoly_of_E_eq_empty hE,
    fun P ⟨t, ht⟩ ↦ ⟨t, ht, tuttePoly_tutteRecStep P ht⟩⟩

end RecursiveDefinition

section Preliminaries
variable {α : Type*}

/-- **Theorem 1.7** (`\label{polymatroid-T}`, Bernardi–Kálmán–Postnikov / Guan–Jin):
the polymatroid Tutte polynomial `\mathscr{T}_P(x, y)` is independent of the choice of linear
order on the ground set. -/
theorem tuttePolyOrd_indep (P : BasePolymatroid α) (l₁ l₂ : LinearOrder α) :
    @BasePolymatroid.tuttePolyOrd α l₁ P = @BasePolymatroid.tuttePolyOrd α l₂ P :=
  BasePolymatroid.tuttePolyOrd_congr P l₁ l₂

/-- **Matroid Tutte specialization** (Section 1, Bernardi–Kálmán–Postnikov): for a finite matroid
`M` on `α` with ground-set size `n` and rank `d`, its classical Tutte polynomial `T_M(x, y)`
evaluates in terms of `\mathscr{T}_{P(M)}` via
`T_M(x, y) = ((x +
  y - x * y)^n / (x^(n - d) * y^d)) * \mathscr{T}_{P(M)}(x/(x+y-xy), y/(x+y-xy))`. -/
theorem matroid_tuttePoly_eq_toBasePolymatroid {K : Type*} [Field K] (M : Matroid α) [M.Finite]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y - x * y ≠ 0) :
    MvPolynomial.aeval ![x, y] M.tuttePoly =
      (x + y - x * y) ^ M.E.ncard / (x ^ (M.E.ncard - M.rank) * y ^ M.rank) *
        MvPolynomial.aeval ![x / (x + y - x * y), y / (x + y - x * y)]
          M.toBasePolymatroid.tuttePoly :=
  Matroid.aeval_tuttePoly_eq_toBasePolymatroid M hx hy hxy

/-- **Rank function of projected slices** (Proposition 2.1): for
`t ∈ P.E`, `j ∈ P.coordRange t`, and `I ⊆ P.E \ {t}`, the rank function `f^t_j` of
`\widehat{P}^t_j` satisfies `f^t_j(I) = min (f(I)) (f(I ∪ {t}) - j)`. -/
theorem eraseSlice_rank_formula [DecidableEq α] (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) {I : Finset α} (hI : I ⊆ P.E \ {t}) :
    (P.eraseSlice ht hj).rk I = min (P.rk I) (P.rk (I ∪ {t}) - j) := by
  have hI' : I ⊆ P.E.erase t := by rwa [← Finset.sdiff_singleton_eq_erase]
  rw [P.eraseSlice_rk_of_subset ht hj hI', Finset.union_comm, Finset.singleton_union]

/-- Commutativity of single-element deletions (Proposition 2.2):
`(P \ {s}) \ {t} = (P \ {t}) \ {s}`. -/
theorem delete_delete_comm (P : BasePolymatroid α) (s t : α) :
    (P.delete {s}).delete {t} = (P.delete {t}).delete {s} := by
  classical
  rw [BasePolymatroid.delete_delete, BasePolymatroid.delete_delete, Finset.union_comm]

/-- Commutativity of single-element deletion and contraction for distinct elements `s ≠ t`
(Proposition 2.2): `(P \ {s}) / {t} = (P / {t}) \ {s}`. -/
theorem delete_contract_comm (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) :
    (P.delete {s}).contract {t} = (P.contract {t}).delete {s} :=
  P.delete_contract_comm (Finset.disjoint_singleton.mpr hst)

/-- Commutativity of single-element contraction and deletion for distinct elements `s ≠ t`
(Proposition 2.2): `(P / {s}) \ {t} = (P \ {t}) / {s}`. -/
theorem contract_delete_comm (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) :
    (P.contract {s}).delete {t} = (P.delete {t}).contract {s} :=
  (delete_contract_comm P hst.symm).symm

/-- Commutativity of single-element contractions (Proposition 2.2):
`(P / {s}) / {t} = (P / {t}) / {s}`. -/
theorem contract_contract_comm (P : BasePolymatroid α) (s t : α) :
    (P.contract {s}).contract {t} = (P.contract {t}).contract {s} := by
  classical
  rw [BasePolymatroid.contract_contract, BasePolymatroid.contract_contract, Finset.union_comm]

end Preliminaries

end Papers.arxiv_2510_11046
