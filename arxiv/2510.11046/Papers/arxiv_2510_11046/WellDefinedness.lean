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

public import Papers.arxiv_2510_11046.Commutativity

/-!
# Well-Definedness of the Recursive Polymatroid Tutte Polynomial

Completion of the proof of Theorem 1.12 of Guan, Jin, and Yang,
*A recursive definition for the polymatroid Tutte polynomial* (`arXiv:2510.11046`):

- Choice-rule independence (`recTuttePolyWith_congr`) by strong induction on `|P.E|` combined with
  two-step expansion symmetry (`tutteRecStep_two_step_comm`).
- Universal validity of the recursive relation `recTuttePoly P = tutteRecStep recTuttePoly P ht` at
  every element `t ∈ P.E` (`recTuttePoly_eq_tutteRecStep`) and uniqueness among all maps satisfying
  `IsRecTuttePoly` (`eq_recTuttePoly_of_isRecTuttePoly`).
- Coincidence `\mathscr{T}'_P(x, y) = \mathscr{T}_P(x, y)` with the Bernardi–Kálmán–Postnikov
  polymatroid Tutte polynomial (`recTuttePoly_eq_tuttePoly`), including specializations to
  nonnegative polymatroids and matroids.
- Concrete non-degenerate instantiation on the rank-`2` uniform base polymatroid on `Fin 3`
  (`nondegenerate_uniformTop_witness`).

## Main declarations

- `Papers.arxiv_2510_11046.recTuttePolyWith_congr`: Theorem 1.12, first claim (independence of
  `recTuttePolyWith` from the element-selection rule `choose`).
- `Papers.arxiv_2510_11046.recTuttePoly_eq_tutteRecStep`: `recTuttePoly` satisfies the recursive
  formula at every `t ∈ P.E`.
- `Papers.arxiv_2510_11046.eq_recTuttePoly_of_isRecTuttePoly`,
  `Papers.arxiv_2510_11046.existsUnique_isRecTuttePoly`,
  `Papers.arxiv_2510_11046.existsUnique_tutteRecStep`: existence and uniqueness of any function
  satisfying the recursive definition.
- `Papers.arxiv_2510_11046.recTuttePoly_eq_tuttePoly`: Theorem 1.12, second claim
  (`\mathscr{T}'_P(x, y) = \mathscr{T}_P(x, y)`).
- `Papers.arxiv_2510_11046.mapEquiv_recTuttePoly`: relabeling invariance of `recTuttePoly`.

## Source correspondence

In `arXiv:2510.11046` (`arXiv:2510.11046`,
`An_independent_recursive_definition_of_the_polymatroid_Tutte_polynomial.tex`):
- Section 1 & Section 2, Theorem 1.12:
  `recTuttePolyWith_congr`, `recTuttePoly_eq_tutteRecStep`, `eq_recTuttePoly_of_isRecTuttePoly`,
  `existsUnique_isRecTuttePoly`, `existsUnique_tutteRecStep`, `recTuttePoly_eq_tuttePoly`,
  `mapEquiv_recTuttePoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11046

open scoped BigOperators

section WellDefinedness
variable {α : Type*}

private lemma delete_card_lt {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    (P.delete {t}).E.card < P.E.card := by
  classical
  rw [BasePolymatroid.delete_E, Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_lt_of_mem ht

private lemma contract_card_lt {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    (P.contract {t}).E.card < P.E.card := by
  classical
  rw [BasePolymatroid.contract_E, Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_lt_of_mem ht

private lemma eraseSlice_card_lt_aux {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) : (P.eraseSlice ht hj).E.card < P.E.card := by
  classical
  rw [BasePolymatroid.eraseSlice_E]
  exact Finset.card_erase_lt_of_mem ht

private lemma tutteRecStep_congr_of_card_lt
    {F₁ F₂ : BasePolymatroid α → MvPolynomial (Fin 2) ℤ}
    {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    (h : ∀ R : BasePolymatroid α, R.E.card < P.E.card → F₁ R = F₂ R) :
    tutteRecStep F₁ P ht = tutteRecStep F₂ P ht := by
  simp only [tutteRecStep_def]
  rw [h (P.delete {t}) (delete_card_lt ht), h (P.contract {t}) (contract_card_lt ht)]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact h (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)) (eraseSlice_card_lt_aux ht _)

/-- **Well-definedness of `\mathscr{T}'_P`**: for any two element-selection rules `choose₁` and
`choose₂` and any signed integer base polymatroid `P`,
`recTuttePolyWith choose₁ P = recTuttePolyWith choose₂ P`. -/
theorem recTuttePolyWith_congr
    (choose₁ choose₂ : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {t // t ∈ Q.E})
    (P : BasePolymatroid α) :
    recTuttePolyWith choose₁ P = recTuttePolyWith choose₂ P := by
  classical
  suffices h : ∀ (n : ℕ) (Q : BasePolymatroid α), Q.E.card = n →
      ∀ (c₁ c₂ : ∀ R : BasePolymatroid α, R.E.Nonempty → {u // u ∈ R.E}),
        recTuttePolyWith c₁ Q = recTuttePolyWith c₂ Q from
    h P.E.card P rfl choose₁ choose₂
  intro n
  refine Nat.strongRecOn n fun n ih Q hn c₁ c₂ ↦ ?_
  by_cases hE : Q.E.Nonempty
  · have ihR : ∀ R : BasePolymatroid α, R.E.card < Q.E.card →
        ∀ (d₁ d₂ : ∀ S : BasePolymatroid α, S.E.Nonempty → {v // v ∈ S.E}),
          recTuttePolyWith d₁ R = recTuttePolyWith d₂ R :=
      fun R hR d₁ d₂ ↦ ih R.E.card (hn ▸ hR) R rfl d₁ d₂
    let override (u : α) (d : ∀ R : BasePolymatroid α, R.E.Nonempty → {v // v ∈ R.E}) :
        ∀ R : BasePolymatroid α, R.E.Nonempty → {v // v ∈ R.E} :=
      fun R hR ↦ if hu : u ∈ R.E then ⟨u, hu⟩ else d R hR
    have hoverride : ∀ (R : BasePolymatroid α) (_hR : R.E.card < Q.E.card) (u : α),
        recTuttePolyWith c₂ R =
          if hu : u ∈ R.E then tutteRecStep (recTuttePolyWith c₂) R hu
          else recTuttePolyWith c₂ R := by
      intro R hR u
      by_cases hu : u ∈ R.E
      · rw [dite_eq_left hu,
          ihR R hR c₂ (override u c₂),
          recTuttePolyWith_of_nonempty (override u c₂) ⟨u, hu⟩]
        have hch : override u c₂ R ⟨u, hu⟩ = ⟨u, hu⟩ := by
          dsimp only [override]
          exact dite_eq_left hu
        simp only [hch]
        exact tutteRecStep_congr_of_card_lt hu fun S hS ↦
          ihR S (hS.trans hR) (override u c₂) c₂
      · rw [dite_eq_right_iff.mpr fun h ↦ (hu h).elim]
    let t := (c₁ Q hE).1
    have ht : t ∈ Q.E := (c₁ Q hE).2
    let s := (c₂ Q hE).1
    have hs : s ∈ Q.E := (c₂ Q hE).2
    rw [recTuttePolyWith_of_nonempty c₁ hE,
      tutteRecStep_congr_of_card_lt ht (fun R hR ↦ ihR R hR c₁ c₂),
      tutteRecStep_congr_of_card_lt ht (fun R hR ↦ hoverride R hR s),
      tutteRecStep_two_step_comm (recTuttePolyWith c₂) Q hs ht,
      ← tutteRecStep_congr_of_card_lt hs (fun R hR ↦ hoverride R hR t),
      ← recTuttePolyWith_of_nonempty c₂ hE]
  · have hE0 : Q.E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [recTuttePolyWith_of_E_eq_empty c₁ hE0, recTuttePolyWith_of_E_eq_empty c₂ hE0]

/-- `recTuttePoly` agrees with `recTuttePolyWith choose` for every selection rule `choose`. -/
theorem recTuttePoly_eq_recTuttePolyWith
    (choose : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {t // t ∈ Q.E})
    (P : BasePolymatroid α) :
    recTuttePoly P = recTuttePolyWith choose P := by
  rw [recTuttePoly_def]
  exact recTuttePolyWith_congr _ choose P

/-- **Recursive formula at every element**: for every signed integer base polymatroid `P` and
every element `t ∈ P.E`, `recTuttePoly P` satisfies the deletion–contraction–slice recurrence
at `t`. -/
theorem recTuttePoly_eq_tutteRecStep (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    recTuttePoly P = tutteRecStep recTuttePoly P ht := by
  classical
  let choose : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {u // u ∈ Q.E} :=
    fun Q hQ ↦ if htQ : t ∈ Q.E then ⟨t, htQ⟩ else ⟨hQ.choose, hQ.choose_spec⟩
  have hch : choose P ⟨t, ht⟩ = ⟨t, ht⟩ := by
    dsimp only [choose]
    exact dite_eq_left ht
  rw [recTuttePoly_eq_recTuttePolyWith choose P, recTuttePolyWith_of_nonempty choose ⟨t, ht⟩]
  simp only [hch]
  exact tutteRecStep_congr_of_card_lt ht fun R _ ↦
    (recTuttePoly_eq_recTuttePolyWith choose R).symm

/-- **Uniqueness of the recursive polymatroid Tutte polynomial**: any map `F` satisfying the
initial and recursive conditions `IsRecTuttePoly F` coincides with `recTuttePoly`. -/
theorem eq_recTuttePoly_of_isRecTuttePoly
    {F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ} (hF : IsRecTuttePoly F)
    (P : BasePolymatroid α) :
    F P = recTuttePoly P := by
  obtain ⟨hF0, hFstep⟩ := (isRecTuttePoly_def F).mp hF
  suffices h : ∀ (n : ℕ) (Q : BasePolymatroid α), Q.E.card = n → F Q = recTuttePoly Q from
    h P.E.card P rfl
  intro n
  refine Nat.strongRecOn n fun n ih Q hn ↦ ?_
  by_cases hE : Q.E.Nonempty
  · obtain ⟨t, ht, hQt⟩ := hFstep Q hE
    rw [hQt, recTuttePoly_eq_tutteRecStep Q ht]
    exact tutteRecStep_congr_of_card_lt ht fun R hR ↦ ih R.E.card (hn ▸ hR) R rfl
  · have hE0 : Q.E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [hF0 Q hE0, recTuttePoly_of_E_eq_empty hE0]

/-- **Existence and uniqueness (Theorem 1.12, relational form)**: there is a unique function
`F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ` satisfying `IsRecTuttePoly F`. -/
theorem existsUnique_isRecTuttePoly :
    ∃! F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ, IsRecTuttePoly F :=
  ⟨recTuttePoly, isRecTuttePoly_recTuttePoly,
    fun _ hF ↦ funext (eq_recTuttePoly_of_isRecTuttePoly hF)⟩

/-- **Existence and uniqueness (Theorem 1.12, universal recurrence form)**: there is a unique
function `F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ` with `F P = 1` whenever `P.E = ∅`
and `F P = tutteRecStep F P ht` for every `P` and every `t ∈ P.E`. -/
theorem existsUnique_tutteRecStep :
    ∃! F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ,
      (∀ P : BasePolymatroid α, P.E = ∅ → F P = 1) ∧
        (∀ (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E), F P = tutteRecStep F P ht) := by
  refine ⟨recTuttePoly, ⟨fun _ hE ↦ recTuttePoly_of_E_eq_empty hE,
    fun P _ ht ↦ recTuttePoly_eq_tutteRecStep P ht⟩, fun F ⟨hF0, hFstep⟩ ↦ ?_⟩
  refine funext (eq_recTuttePoly_of_isRecTuttePoly ?_)
  exact (isRecTuttePoly_def F).mpr ⟨hF0, fun P ⟨t, ht⟩ ↦ ⟨t, ht, hFstep P ht⟩⟩

/-- **Equivalence with `\mathscr{T}_P(x, y)`**: for every signed integer base polymatroid `P`,
the recursive polymatroid Tutte polynomial `recTuttePoly P` equals the
Bernardi–Kálmán–Postnikov Tutte polynomial `P.tuttePoly`. -/
theorem recTuttePoly_eq_tuttePoly (P : BasePolymatroid α) :
    recTuttePoly P = P.tuttePoly :=
  (eq_recTuttePoly_of_isRecTuttePoly isRecTuttePoly_tuttePoly P).symm

/-- Every choice-rule evaluation `recTuttePolyWith choose P` equals `P.tuttePoly`. -/
theorem recTuttePolyWith_eq_tuttePoly
    (choose : ∀ Q : BasePolymatroid α, Q.E.Nonempty → {t // t ∈ Q.E})
    (P : BasePolymatroid α) :
    recTuttePolyWith choose P = P.tuttePoly := by
  rw [← recTuttePoly_eq_recTuttePolyWith choose P, recTuttePoly_eq_tuttePoly P]

/-- Relabeling invariance of `recTuttePoly` under ground-set equivalences `e : α ≃ β`. -/
theorem mapEquiv_recTuttePoly {β : Type*} (P : BasePolymatroid α) (e : α ≃ β) :
    recTuttePoly (P.mapEquiv e) = recTuttePoly P := by
  rw [recTuttePoly_eq_tuttePoly, recTuttePoly_eq_tuttePoly, BasePolymatroid.mapEquiv_tuttePoly]

/-- Specialization of `recTuttePoly_eq_tuttePoly` to nonnegative polymatroids
`P : Polymatroid α`. -/
theorem recTuttePoly_polymatroid_eq_tuttePoly (P : Polymatroid α) :
    recTuttePoly P.toBasePolymatroid = P.toBasePolymatroid.tuttePoly :=
  recTuttePoly_eq_tuttePoly P.toBasePolymatroid

/-- Specialization of `recTuttePoly_eq_tuttePoly` to finite matroids `M : Matroid α`. -/
theorem recTuttePoly_matroid_eq_tuttePoly (M : Matroid α) [M.Finite] :
    recTuttePoly M.toBasePolymatroid = M.toBasePolymatroid.tuttePoly :=
  recTuttePoly_eq_tuttePoly M.toBasePolymatroid

/-- Non-degenerate intended-domain verification on the rank-`2` uniform base polymatroid `P` on
`Fin 3`, where `|P.E| = 3`, `|T_0| = 3 ≥ 2`, `IsRecTuttePoly recTuttePoly` holds, choosing minimum
vs. maximum ground-set elements yields identical polynomials, and `recTuttePoly P = P.tuttePoly`. -/
theorem nondegenerate_uniformTop_witness :
    let P : BasePolymatroid (Fin 3) :=
      BasePolymatroid.uniformTop (Finset.univ : Finset (Fin 3)) 2 (by norm_num)
    P.E.card = 3 ∧ 2 ≤ (P.coordRange 0).card ∧ IsRecTuttePoly (recTuttePoly (α := Fin 3)) ∧
      recTuttePolyWith (fun Q hQ ↦ ⟨Q.E.min' hQ, Finset.min'_mem Q.E hQ⟩) P =
        recTuttePolyWith (fun Q hQ ↦ ⟨Q.E.max' hQ, Finset.max'_mem Q.E hQ⟩) P ∧
      recTuttePoly P = P.tuttePoly := by
  dsimp only
  let P : BasePolymatroid (Fin 3) :=
    BasePolymatroid.uniformTop (Finset.univ : Finset (Fin 3)) 2 (by norm_num)
  have hmin0 : P.minCoord 0 = 0 := by
    rw [BasePolymatroid.minCoord_eq]
    dsimp only [P, BasePolymatroid.uniformTop_E]
    rw [BasePolymatroid.uniformTop_rk_of_exists (by norm_num)
        ⟨0, Finset.mem_univ 0, Finset.mem_univ 0⟩,
      BasePolymatroid.uniformTop_rk_of_exists (by norm_num)
        ⟨1, Finset.mem_univ 1, by decide⟩]
    omega
  have hmax0 : P.maxCoord 0 = 2 :=
    BasePolymatroid.uniformTop_rk_singleton (by norm_num) (Finset.mem_univ 0)
  refine ⟨by simp, ?_, isRecTuttePoly_recTuttePoly, recTuttePolyWith_congr _ _ P,
    recTuttePoly_eq_tuttePoly P⟩
  rw [BasePolymatroid.coordRange_def, hmin0, hmax0, Int.card_Icc]
  omega

end WellDefinedness

end Papers.arxiv_2510_11046
