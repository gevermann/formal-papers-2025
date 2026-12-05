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

public import Papers.arxiv_2510_11046.FiberIdentities

/-!
# Two-Step Expansion Commutativity of the Tutte Recursion Operator

Two-step commutativity of the single-step recursion operator `tutteRecStep` across Cases 1, 2,
and 3 of Section 2 of Guan, Jin, and Yang, *A recursive definition for the polymatroid Tutte
polynomial* (`arXiv:2510.11046`).

## Main declarations

- `Papers.arxiv_2510_11046.tutteRecStep_two_step_comm`: for any `F`, any signed integer base
  polymatroid `P`, and any two elements `s, t ∈ P.E`, expanding `tutteRecStep` first at `t` and
  then at `s` equals expanding first at `s` and then at `t`.

## Source correspondence

In `arXiv:2510.11046` (`arXiv:2510.11046`,
`An_independent_recursive_definition_of_the_polymatroid_Tutte_polynomial.tex`):
- Section 2, Proof of Theorem 1.12, Cases 1, 2, and 3:
  `tutteRecStep_two_step_comm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11046

open scoped BigOperators

section TwoStepCommutativity
variable {α : Type*}

private lemma maxCoord_contract_eq_minCoord_of_deg {P : BasePolymatroid α} {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) (hdegt : P.maxCoord t = P.minCoord t) :
    (P.contract {s}).maxCoord t = (P.contract {s}).minCoord t := by
  classical
  have h1 : P.rk {t, s} ≤ P.rk {t} + P.rk {s} := by
    have h := P.rk_submod {t} {s}
    have hInt : ({t} : Finset α) ∩ {s} = ∅ := by ext x; simp [hst.symm]
    have hU : ({t} : Finset α) ∪ {s} = {t, s} := by ext x; simp
    rw [hInt, P.rk_empty, zero_add, hU] at h
    exact h
  have hmax_t : P.maxCoord t = P.rk {t} := rfl
  have hmin_t : P.minCoord t = P.rk P.E - P.rk (P.E \ {t}) := by
    rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase]
  have htC : t ∈ (P.contract {s}).E := by simp [BasePolymatroid.contract_E, ht, hst.symm]
  have hle := (P.contract {s}).minCoord_le_maxCoord htC
  rw [contract_singleton_maxCoord P t s, contract_singleton_minCoord P hst.symm hs] at hle ⊢
  omega

private noncomputable def stepAt
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (s : α) (Q : BasePolymatroid α) : MvPolynomial (Fin 2) ℤ := by
  classical
  exact if hsQ : s ∈ Q.E then tutteRecStep F Q hsQ else F Q

private lemma stepAt_of_mem {F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ}
    {s : α} {Q : BasePolymatroid α} (hsQ : s ∈ Q.E) :
    stepAt F s Q = tutteRecStep F Q hsQ := by
  classical
  unfold stepAt
  exact dite_eq_left hsQ

private lemma tutteRecStep_two_step_case1
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (hdegt : P.maxCoord t = P.minCoord t) (hdegs : P.maxCoord s = P.minCoord s) :
    tutteRecStep (stepAt F s) P ht =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) *
        ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F ((P.delete {t}).delete {s})) := by
  classical
  have hsD : s ∈ (P.delete {t}).E := by simp [BasePolymatroid.delete_E, hs, hst]
  have hsD_deg : (P.delete {t}).maxCoord s = (P.delete {t}).minCoord s :=
    maxCoord_delete_eq_minCoord_of_deg hst hs ht hdegt hdegs
  rw [tutteRecStep_of_maxCoord_eq_minCoord _ P ht hdegt,
    stepAt_of_mem hsD,
    tutteRecStep_of_maxCoord_eq_minCoord F (P.delete {t}) hsD hsD_deg]

private lemma tutteRecStep_two_step_case2a
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (hdegt : P.maxCoord t = P.minCoord t) (hs2 : P.minCoord s < P.maxCoord s) :
    tutteRecStep (stepAt F s) P ht = tutteRecStep (stepAt F t) P hs := by
  classical
  have hsD : s ∈ (P.delete {t}).E := by simp [BasePolymatroid.delete_E, hs, hst]
  have htD : t ∈ (P.delete {s}).E := by simp [BasePolymatroid.delete_E, ht, hst.symm]
  have htC : t ∈ (P.contract {s}).E := by simp [BasePolymatroid.contract_E, ht, hst.symm]
  obtain ⟨hmin_Ds, hmax_Ds, _⟩ := coordRange_delete_eq_of_deg hst hs ht hdegt
  have hsD_lt : (P.delete {t}).minCoord s < (P.delete {t}).maxCoord s := by
    rw [hmin_Ds, hmax_Ds]; exact hs2
  have hlhs : tutteRecStep (stepAt F s) P ht =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) *
        (MvPolynomial.X 0 * F ((P.delete {t}).delete {s}) +
          MvPolynomial.X 1 * F ((P.delete {t}).contract {s}) +
          ∑ i ∈ (Finset.Ioo ((P.delete {t}).minCoord s) ((P.delete {t}).maxCoord s)).attach,
            F ((P.delete {t}).eraseSlice hsD ((P.delete {t}).mem_coordRange_of_mem_Ioo i.2))) := by
    rw [tutteRecStep_of_maxCoord_eq_minCoord _ P ht hdegt,
      stepAt_of_mem hsD,
      tutteRecStep_of_minCoord_lt_maxCoord F (P.delete {t}) hsD hsD_lt]
  have hlhs_ioo :
      ∑ i ∈ (Finset.Ioo ((P.delete {t}).minCoord s) ((P.delete {t}).maxCoord s)).attach,
        F ((P.delete {t}).eraseSlice hsD ((P.delete {t}).mem_coordRange_of_mem_Ioo i.2)) =
      ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) := by
    refine Finset.sum_bij
      (fun i _ ↦ ⟨i.1, by have := Finset.mem_Ioo.mp i.2; simp only [Finset.mem_Ioo]; omega⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, by have := Finset.mem_Ioo.mp i.2; simp only [Finset.mem_Ioo]; omega⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩)
      (fun i _ ↦ ?_)
    congr 1
    have hiP : i.1 ∈ P.coordRange s :=
      P.mem_coordRange_of_mem_Ioo
        (by have := Finset.mem_Ioo.mp i.2; simp only [Finset.mem_Ioo]; omega)
    have hiD : i.1 ∈ (P.delete {t}).coordRange s :=
      (P.delete {t}).mem_coordRange_of_mem_Ioo i.2
    exact (eraseSlice_delete_comm P hsD hs hiD hiP).symm
  have hrhs : tutteRecStep (stepAt F t) P hs =
      MvPolynomial.X 0 *
        ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F ((P.delete {s}).delete {t})) +
      MvPolynomial.X 1 *
        ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F ((P.contract {s}).delete {t})) +
      ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1) *
          F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t})) := by
    rw [tutteRecStep_of_minCoord_lt_maxCoord _ P hs hs2]
    have h1 : stepAt F t (P.delete {s}) =
        (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F ((P.delete {s}).delete {t}) := by
      have hsub : P.rk P.E + P.rk (P.E \ {s, t}) ≤ P.rk (P.E \ {s}) + P.rk (P.E \ {t}) := by
        have h := P.rk_submod (P.E \ {s}) (P.E \ {t})
        have hInt : (P.E \ {s}) ∩ (P.E \ {t}) = P.E \ {s, t} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        have hU : (P.E \ {s}) ∪ (P.E \ {t}) = P.E := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (⟨hxE, _⟩ | ⟨hxE, _⟩) <;> exact hxE
          · intro hxE
            by_cases hxs : x = s
            · exact Or.inr ⟨hxE, hxs ▸ hst⟩
            · exact Or.inl ⟨hxE, hxs⟩
        rw [hInt, hU] at h
        omega
      have hmin_ge : P.minCoord t ≤ (P.delete {s}).minCoord t := by
        rw [delete_singleton_minCoord P, BasePolymatroid.minCoord_eq,
          ← Finset.sdiff_singleton_eq_erase, Finset.pair_comm t s]
        omega
      have hmax_Dt : (P.delete {s}).maxCoord t = P.maxCoord t :=
        delete_singleton_maxCoord P hst.symm
      have hle_Dt := (P.delete {s}).minCoord_le_maxCoord htD
      rw [stepAt_of_mem htD,
        tutteRecStep_of_maxCoord_eq_minCoord F (P.delete {s}) htD (by omega)]
    have h2 : stepAt F t (P.contract {s}) =
        (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * F ((P.contract {s}).delete {t}) := by
      rw [stepAt_of_mem htC,
        tutteRecStep_of_maxCoord_eq_minCoord F (P.contract {s}) htC
          (maxCoord_contract_eq_minCoord_of_deg hst hs ht hdegt)]
    have h3 : ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        stepAt F t (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)) =
        ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
          ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1) *
            F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t})) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiP := P.mem_coordRange_of_mem_Ioo i.2
      have ht_er : t ∈ (P.eraseSlice hs hiP).E := by
        simp [BasePolymatroid.eraseSlice_E, ht, hst.symm]
      rw [stepAt_of_mem ht_er,
        tutteRecStep_of_maxCoord_eq_minCoord F (P.eraseSlice hs hiP) ht_er
          (eraseSlice_maxCoord_eq_minCoord_of_deg hst hs ht hdegt hiP)]
    rw [h1, h2, h3]
  rw [hlhs, hlhs_ioo, hrhs, delete_delete_comm P t s, ← delete_contract_comm P hst.symm,
    ← Finset.mul_sum]
  ring

private lemma tutteRecStep_two_step_case3
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (ht2 : P.minCoord t < P.maxCoord t) (hs2 : P.minCoord s < P.maxCoord s) :
    tutteRecStep (stepAt F s) P ht = tutteRecStep (stepAt F t) P hs := by
  classical
  have hsD : s ∈ (P.delete {t}).E := by simp [BasePolymatroid.delete_E, hs, hst]
  have hsC : s ∈ (P.contract {t}).E := by simp [BasePolymatroid.contract_E, hs, hst]
  have htD : t ∈ (P.delete {s}).E := by simp [BasePolymatroid.delete_E, ht, hst.symm]
  have htC : t ∈ (P.contract {s}).E := by simp [BasePolymatroid.contract_E, ht, hst.symm]
  have hs_er : ∀ {j : ℤ} (hj : j ∈ P.coordRange t), s ∈ (P.eraseSlice ht hj).E := by
    intro j _; simp [BasePolymatroid.eraseSlice_E, hs, hst]
  have ht_er : ∀ {i : ℤ} (hi : i ∈ P.coordRange s), t ∈ (P.eraseSlice hs hi).E := by
    intro i _; simp [BasePolymatroid.eraseSlice_E, ht, hst.symm]
  have hlhs_exp :
      tutteRecStep (stepAt F s) P ht =
      MvPolynomial.X 0 * (MvPolynomial.X 0 * F ((P.delete {t}).delete {s})) +
      MvPolynomial.X 0 * (MvPolynomial.X 1 * F ((P.delete {t}).contract {s})) +
      MvPolynomial.X 1 * (MvPolynomial.X 0 * F ((P.contract {t}).delete {s})) +
      MvPolynomial.X 1 * (MvPolynomial.X 1 * F ((P.contract {t}).contract {s})) +
      MvPolynomial.X 0 *
        (∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
            F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) +
          ∑ i ∈ (Finset.Ioo ((P.delete {t}).minCoord s) ((P.delete {t}).maxCoord s)).attach,
            F ((P.delete {t}).eraseSlice hsD ((P.delete {t}).mem_coordRange_of_mem_Ioo i.2)) -
          (if (P.delete {t}).maxCoord s = (P.delete {t}).minCoord s then
            F ((P.delete {t}).delete {s}) else 0)) +
      MvPolynomial.X 1 *
        (∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
            F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).contract {s}) +
          ∑ i ∈ (Finset.Ioo ((P.contract {t}).minCoord s) ((P.contract {t}).maxCoord s)).attach,
            F ((P.contract {t}).eraseSlice hsC ((P.contract {t}).mem_coordRange_of_mem_Ioo i.2)) -
          (if (P.contract {t}).maxCoord s = (P.contract {t}).minCoord s then
            F ((P.contract {t}).delete {s}) else 0)) +
      (∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        ∑ i ∈ (Finset.Ioo ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s)
          ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s)).attach,
          F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).eraseSlice
            (hs_er (P.mem_coordRange_of_mem_Ioo j.2))
            ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).mem_coordRange_of_mem_Ioo i.2))) -
      (∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        (if (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s =
            (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s then
          F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) else 0)) := by
    rw [tutteRecStep_of_minCoord_lt_maxCoord _ P ht ht2,
      stepAt_of_mem hsD,
      stepAt_of_mem hsC,
      tutteRecStep_eq_unified F (P.delete {t}) hsD,
      tutteRecStep_eq_unified F (P.contract {t}) hsC]
    have hsum : ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        stepAt F s (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)) =
        ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          (MvPolynomial.X 0 *
              F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) +
            MvPolynomial.X 1 *
              F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).contract {s}) +
            ∑ i ∈ (Finset.Ioo ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s)
              ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s)).attach,
              F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).eraseSlice
                (hs_er (P.mem_coordRange_of_mem_Ioo j.2))
                ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).mem_coordRange_of_mem_Ioo
                  i.2)) -
            (if (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s =
                (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s then
              F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stepAt_of_mem (hs_er (P.mem_coordRange_of_mem_Ioo j.2)),
        tutteRecStep_eq_unified]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hrhs_exp :
      tutteRecStep (stepAt F t) P hs =
      MvPolynomial.X 0 * (MvPolynomial.X 0 * F ((P.delete {s}).delete {t})) +
      MvPolynomial.X 0 * (MvPolynomial.X 1 * F ((P.delete {s}).contract {t})) +
      MvPolynomial.X 1 * (MvPolynomial.X 0 * F ((P.contract {s}).delete {t})) +
      MvPolynomial.X 1 * (MvPolynomial.X 1 * F ((P.contract {s}).contract {t})) +
      MvPolynomial.X 0 *
        (∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
            F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) +
          ∑ j ∈ (Finset.Ioo ((P.delete {s}).minCoord t) ((P.delete {s}).maxCoord t)).attach,
            F ((P.delete {s}).eraseSlice htD ((P.delete {s}).mem_coordRange_of_mem_Ioo j.2)) -
          (if (P.delete {s}).maxCoord t = (P.delete {s}).minCoord t then
            F ((P.delete {s}).delete {t}) else 0)) +
      MvPolynomial.X 1 *
        (∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
            F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).contract {t}) +
          ∑ j ∈ (Finset.Ioo ((P.contract {s}).minCoord t) ((P.contract {s}).maxCoord t)).attach,
            F ((P.contract {s}).eraseSlice htC ((P.contract {s}).mem_coordRange_of_mem_Ioo j.2)) -
          (if (P.contract {s}).maxCoord t = (P.contract {s}).minCoord t then
            F ((P.contract {s}).delete {t}) else 0)) +
      (∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        ∑ j ∈ (Finset.Ioo ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t)
          ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t)).attach,
          F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).eraseSlice
            (ht_er (P.mem_coordRange_of_mem_Ioo i.2))
            ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).mem_coordRange_of_mem_Ioo j.2))) -
      (∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        (if (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t =
            (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t then
          F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) else 0)) := by
    rw [tutteRecStep_of_minCoord_lt_maxCoord _ P hs hs2,
      stepAt_of_mem htD,
      stepAt_of_mem htC,
      tutteRecStep_eq_unified F (P.delete {s}) htD,
      tutteRecStep_eq_unified F (P.contract {s}) htC]
    have hsum : ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        stepAt F t (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)) =
        ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
          (MvPolynomial.X 0 *
              F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) +
            MvPolynomial.X 1 *
              F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).contract {t}) +
            ∑ j ∈ (Finset.Ioo ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t)
              ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t)).attach,
              F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).eraseSlice
                (ht_er (P.mem_coordRange_of_mem_Ioo i.2))
                ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).mem_coordRange_of_mem_Ioo
                  j.2)) -
            (if (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t =
                (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t then
              F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stepAt_of_mem (ht_er (P.mem_coordRange_of_mem_Ioo i.2)),
        tutteRecStep_eq_unified]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hlhs_exp, hrhs_exp,
    sum_eraseSlice_delete_eq F P hst hs ht ht2 hs2,
    delete_delete_comm P t s,
    delete_contract_comm P hst.symm,
    delete_contract_comm P hst,
    contract_contract_comm P t s,
    sum_eraseSlice_contract_eq F P hst hs ht ht2 hs2,
    sum_double_eraseSlice_eq F P hst hs ht,
    sum_interior_deg_indicator_eq F P hst hs ht ht2 hs2]
  ring

/-- **Two-step expansion symmetry**: for any evaluation map `F`, any signed integer base
polymatroid `P`, and any `s, t ∈ P.E`, expanding `tutteRecStep` at `t` and then `s` gives the exact
same bivariate polynomial as expanding at `s` and then `t`. -/
theorem tutteRecStep_two_step_comm
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hs : s ∈ P.E) (ht : t ∈ P.E) :
    tutteRecStep (fun Q ↦ by classical exact if hsQ : s ∈ Q.E then tutteRecStep F Q hsQ else F Q)
        P ht =
      tutteRecStep (fun Q ↦ by classical exact if htQ : t ∈ Q.E then tutteRecStep F Q htQ else F Q)
        P hs := by
  change tutteRecStep (stepAt F s) P ht = tutteRecStep (stepAt F t) P hs
  by_cases hst : s = t
  · subst hst; rfl
  · rcases eq_or_lt_of_le (P.minCoord_le_maxCoord ht) with hlt_t | hlt_t
    · rcases eq_or_lt_of_le (P.minCoord_le_maxCoord hs) with hlt_s | hlt_s
      · rw [tutteRecStep_two_step_case1 F P hst hs ht hlt_t.symm hlt_s.symm,
          tutteRecStep_two_step_case1 F P (Ne.symm hst) ht hs hlt_s.symm hlt_t.symm,
          delete_delete_comm P t s]
      · exact tutteRecStep_two_step_case2a F P hst hs ht hlt_t.symm hlt_s
    · rcases eq_or_lt_of_le (P.minCoord_le_maxCoord hs) with hlt_s | hlt_s
      · exact (tutteRecStep_two_step_case2a F P (Ne.symm hst) ht hs hlt_s.symm hlt_t).symm
      · exact tutteRecStep_two_step_case3 F P hst hs ht hlt_t hlt_s

end TwoStepCommutativity

end Papers.arxiv_2510_11046
