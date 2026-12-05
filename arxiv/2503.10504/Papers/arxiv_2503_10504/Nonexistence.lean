module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation",
   arXiv:2503.10504v2, https://arxiv.org/abs/2503.10504, DOI: https://doi.org/10.37236/13960.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10504.Defs

/-!
# Combinatorial Nonexistence Proofs for Myrvold Pair Types and Subsquare `Ω₁`

Complete, conceptual combinatorial proofs under standard Lean axioms for all impossibility results
on coloured transversal representation pairs (coloured TRPs) of order `10` in
`arXiv:2503.10504v2`:
1. Impossibility of subsquare consistency with the cyclic order-`4` Latin square
   `omega1 = LatinSquare.order4Rep 0` whenever a validly coloured square contains a row of form
   `p_4` (`rowOmegaWhiteCount = 4`), ruling out `omega1` for Myrvold types `V`, `R`, and `T` and
   in particular for the satisfiable pair type `(V, X)`.
2. Dark bipartite degree bound (`rowDarkCount_le_nonP1Rows` and
   `two_mul_le_nonP1_typeCount_of_isColouredTRP`), bounding the dark count in any row of `P` by
   the number of rows of `Q` not of form `p_1`, which eliminates `18` of the `20` unsatisfiable
   unordered Myrvold pair types.
3. Unified `p_4` versus type-`X` white-dark bound
   (`rowOmegaWhiteCount_add_rowDarkCount_le_six_of_hasMyrvoldType_X`), showing that if `Q` has
   Myrvold type `X` and row `i₄` of `P` has form `p_4`, then every row `i ≠ i₄` of `P` satisfies
   `P.rowOmegaWhiteCount i + P.rowDarkCount i ≤ 6`, eliminating the remaining `2` pair types
   `(R, X)` and `(T, X)`.
4. Master theorem `not_exists_colouredTRP_of_not_satisfiablePairType` ruling out all `20`
   unordered Myrvold pair types outside `IsSatisfiablePairType`.

## Main declarations

- `not_isSquareSubsquareConsistentWith_omega1_of_rowOmegaWhiteCount_eq_four`,
  `not_isSquareSubsquareConsistentWith_omega1_of_typeCount_three_pos`,
  `not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_V`,
  `not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_R`,
  `not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_T`
- `not_exists_VX_subsquareConsistentWith_omega1`, `not_exists_RX_subsquareConsistentWith_omega1`,
  `not_exists_TX_subsquareConsistentWith_omega1`,
  `not_isSubsquareConsistentWith_omega1_of_hasMyrvoldPairType_VX`,
  `isSubsquareConsistentWith_omega2_of_hasMyrvoldPairType_VX`
- `rowDarkCount_le_nonP1Rows`, `two_mul_le_nonP1_typeCount_of_isColouredTRP`
- `rowOmegaWhiteCount_add_rowDarkCount_le_six_of_hasMyrvoldType_X`,
  `not_exists_colouredTRP_RX`, `not_exists_colouredTRP_TX`
- `not_exists_colouredTRP_of_not_satisfiablePairType`, `isSatisfiablePairType_of_isColouredTRP`

## Source correspondence

- `main-arxiv.tex` (`arXiv:2503.10504v2`):
  - Section 2.2 (`\label{sec:trans_rep_types}`, `\label{tbl:transtypes}`, lines 386–393) and
    Section 5 (`\label{sec:results}`, lines 1282–1291): elimination of all `20` unsatisfiable
    Myrvold pair types (`rowDarkCount_le_nonP1Rows`,
    `two_mul_le_nonP1_typeCount_of_isColouredTRP`,
    `rowOmegaWhiteCount_add_rowDarkCount_le_six_of_hasMyrvoldType_X`,
    `not_exists_colouredTRP_RX`, `not_exists_colouredTRP_TX`,
    `not_exists_colouredTRP_of_not_satisfiablePairType`,
    `isSatisfiablePairType_of_isColouredTRP`).
  - Section 5 (`\label{sec:results}`, lines 1319–1323): impossibility of `Ω₁` for squares with a
    `p_4` row (`V`, `R`, `T`) and for pair type `(V, X)`
    (`not_isSquareSubsquareConsistentWith_omega1_of_rowOmegaWhiteCount_eq_four`,
    `not_isSquareSubsquareConsistentWith_omega1_of_typeCount_three_pos`,
    `not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_V`,
    `not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_R`,
    `not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_T`,
    `not_exists_VX_subsquareConsistentWith_omega1`,
    `not_exists_RX_subsquareConsistentWith_omega1`,
    `not_exists_TX_subsquareConsistentWith_omega1`,
    `not_isSubsquareConsistentWith_omega1_of_hasMyrvoldPairType_VX`,
    `isSubsquareConsistentWith_omega2_of_hasMyrvoldPairType_VX`).
-/

public section

namespace Papers.arxiv_2503_10504

open LatinSquare

/-! ### Row-cardinality and block-index helpers -/

private lemma sigmaIdx_ne_omegaIdx (j : Fin 6) (c : Fin 4) : sigmaIdx j ≠ omegaIdx c := fun h ↦ by
  have hv : (sigmaIdx j).val = (omegaIdx c).val := congrArg Fin.val h
  simp only [sigmaIdx_val, omegaIdx_val] at hv; omega

private lemma forall_of_card_filter_univ_eq {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p]
    (hcard : ((Finset.univ : Finset α).filter p).card = Fintype.card α) (x : α) : p x := by
  have hle : (Finset.univ : Finset α).card ≤ ((Finset.univ : Finset α).filter p).card := by
    rw [hcard, Finset.card_univ]
  exact (Finset.mem_filter.mp
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hle ▸ Finset.mem_univ x)).2

private lemma col_omegaIdx_eq_white_of_rowOmegaWhiteCount_eq_four {P : ColouredSquare}
    {i : Fin 10} (hi : P.rowOmegaWhiteCount i = 4) (c : Fin 4) :
    P.col i (omegaIdx c) = .white :=
  forall_of_card_filter_univ_eq
    ((P.rowOmegaWhiteCount_def i).symm.trans (hi.trans (Fintype.card_fin 4).symm)) c

private lemma col_sigmaIdx_eq_dark_of_rowDarkCount_eq_six {P : ColouredSquare}
    {i : Fin 10} (hi : P.rowDarkCount i = 6) (j : Fin 6) :
    P.col i (sigmaIdx j) = .dark :=
  forall_of_card_filter_univ_eq
    ((P.rowDarkCount_def i).symm.trans (hi.trans (Fintype.card_fin 6).symm)) j

private lemma exists_row_of_typeCount_pos {P : ColouredSquare} {mt : MyrvoldType}
    (hP : P.HasMyrvoldType mt) {m : Fin 4} (hm : 0 < mt.typeCount m) :
    ∃ i : Fin 10, P.rowOmegaWhiteCount i = m.val + 1 ∧ P.rowDarkCount i = 2 * m.val := by
  obtain ⟨hval, hcnt⟩ := ColouredSquare.hasMyrvoldType_iff.mp hP
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hcnt m ▸ hm)
  have hiw : P.rowOmegaWhiteCount i = m.val + 1 := (Finset.mem_filter.mp hi).2
  have hid := ((ColouredSquare.isValidColouring_iff.mp hval).2.2.2 i).2
  exact ⟨i, hiw, by omega⟩

private lemma exists_two_rows_of_two_le_typeCount {P : ColouredSquare} {mt : MyrvoldType}
    (hP : P.HasMyrvoldType mt) {m : Fin 4} (hm : 2 ≤ mt.typeCount m) :
    ∃ i₁ i₂ : Fin 10, i₁ ≠ i₂ ∧
      P.rowOmegaWhiteCount i₁ = m.val + 1 ∧ P.rowOmegaWhiteCount i₂ = m.val + 1 := by
  have hlt : 1 < ((Finset.univ : Finset (Fin 10)).filter
      fun i ↦ P.rowOmegaWhiteCount i = m.val + 1).card := by
    rw [(ColouredSquare.hasMyrvoldType_iff.mp hP).2 m]; omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hlt
  exact ⟨i₁, i₂, hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩

/-! ### Impossibility of `p_4` rows and types `V`, `R`, `T` with `Ω₁` -/

/-- If a validly coloured `10 × 10` Latin square `P` contains a row `i` of form `p_4`
(`P.rowOmegaWhiteCount i = 4`), then `P.sq` cannot be subsquare-consistent with the cyclic
order-`4` Latin square `omega1`, because the four white entries in the last four columns of row
`i` would induce a row-selection transversal of `omega1 = LatinSquare.order4Rep 0`. -/
theorem not_isSquareSubsquareConsistentWith_omega1_of_rowOmegaWhiteCount_eq_four
    {P : ColouredSquare} (hP : P.IsValidColouring) {i : Fin 10}
    (hi : P.rowOmegaWhiteCount i = 4) :
    ¬ IsSquareSubsquareConsistentWith P.sq omega1 := by
  intro hcons
  rw [isSquareSubsquareConsistentWith_iff] at hcons
  have hw := (ColouredSquare.isValidColouring_iff.mp hP).1
  have hlt : ∀ c : Fin 4, (P.sq i (omegaIdx c)).val < 4 := fun c ↦
    (hw i (omegaIdx c)).mp (col_omegaIdx_eq_white_of_rowOmegaWhiteCount_eq_four hi c)
  let s : Fin 4 → Fin 4 := fun c ↦ ⟨(P.sq i (omegaIdx c)).val, hlt c⟩
  have hs : ∀ c : Fin 4, whiteSym (s c) = P.sq i (omegaIdx c) := fun c ↦ by ext; simp [s]
  have hs_bij : Function.Bijective s := Finite.injective_iff_bijective.mp fun c₁ c₂ heq ↦
    omegaIdx_injective (P.sq.row_injective i ((hs c₁).symm.trans ((congrArg whiteSym heq).trans
      (hs c₂))))
  let r : Fin 4 → Fin 4 := fun c ↦ omega1.rdiv (s c) c
  have hr_eq : ∀ c : Fin 4, omega1 (r c) c = s c := fun c ↦ omega1.apply_rdiv (s c) c
  have hcell : ∀ c : Fin 4, P.sq i (omegaIdx c) = whiteSym (omega1 (r c) c) := fun c ↦ by
    rw [hr_eq c, hs c]
  have hr_bij : Function.Bijective r := Finite.injective_iff_bijective.mp fun c₁ c₂ hrc ↦
    hcons i (r c₁) c₁ c₂ (hcell c₁) (hrc ▸ hcell c₂)
  have hdiag : (fun c : Fin 4 ↦ LatinSquare.order4Rep 0 (r c) c) = s :=
    funext fun c ↦ omega1_def ▸ hr_eq c
  exact LatinSquare.not_exists_row_transversal_order4Rep_zero ⟨r, hr_bij, hdiag.symm ▸ hs_bij⟩

/-- No coloured square of a Myrvold type `mt` with `0 < mt.typeCount 3` (at least one `p_4` row)
is subsquare-consistent with `omega1`. -/
theorem not_isSquareSubsquareConsistentWith_omega1_of_typeCount_three_pos
    {P : ColouredSquare} {mt : MyrvoldType} (hP : P.HasMyrvoldType mt)
    (h3 : 0 < mt.typeCount 3) :
    ¬ IsSquareSubsquareConsistentWith P.sq omega1 := by
  obtain ⟨i, hi, -⟩ := exists_row_of_typeCount_pos hP h3
  exact not_isSquareSubsquareConsistentWith_omega1_of_rowOmegaWhiteCount_eq_four
    (ColouredSquare.hasMyrvoldType_iff.mp hP).1 hi

/-- No coloured square of Myrvold type `V` is subsquare-consistent with `omega1`. -/
theorem not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_V
    {P : ColouredSquare} (hP : P.HasMyrvoldType .V) :
    ¬ IsSquareSubsquareConsistentWith P.sq omega1 :=
  not_isSquareSubsquareConsistentWith_omega1_of_typeCount_three_pos hP (by decide)

/-- No coloured square of Myrvold type `R` is subsquare-consistent with `omega1`. -/
theorem not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_R
    {P : ColouredSquare} (hP : P.HasMyrvoldType .R) :
    ¬ IsSquareSubsquareConsistentWith P.sq omega1 :=
  not_isSquareSubsquareConsistentWith_omega1_of_typeCount_three_pos hP (by decide)

/-- No coloured square of Myrvold type `T` is subsquare-consistent with `omega1`. -/
theorem not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_T
    {P : ColouredSquare} (hP : P.HasMyrvoldType .T) :
    ¬ IsSquareSubsquareConsistentWith P.sq omega1 :=
  not_isSquareSubsquareConsistentWith_omega1_of_typeCount_three_pos hP (by decide)

/-- No pair `(P, Q)` of coloured squares of Myrvold types `V` and `X` is subsquare-consistent with
`omega1`. -/
theorem not_exists_VX_subsquareConsistentWith_omega1 :
    ¬ ∃ P Q : ColouredSquare,
        P.HasMyrvoldType .V ∧ Q.HasMyrvoldType .X ∧
          IsSubsquareConsistentWith P.sq Q.sq omega1 := fun ⟨_, _, hP, _, hsub⟩ ↦
  not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_V hP
    (isSubsquareConsistentWith_iff.mp hsub).1

/-- No pair `(P, Q)` of coloured squares of Myrvold types `R` and `X` is subsquare-consistent with
`omega1`. -/
theorem not_exists_RX_subsquareConsistentWith_omega1 :
    ¬ ∃ P Q : ColouredSquare,
        P.HasMyrvoldType .R ∧ Q.HasMyrvoldType .X ∧
          IsSubsquareConsistentWith P.sq Q.sq omega1 := fun ⟨_, _, hP, _, hsub⟩ ↦
  not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_R hP
    (isSubsquareConsistentWith_iff.mp hsub).1

/-- No pair `(P, Q)` of coloured squares of Myrvold types `T` and `X` is subsquare-consistent with
`omega1`. -/
theorem not_exists_TX_subsquareConsistentWith_omega1 :
    ¬ ∃ P Q : ColouredSquare,
        P.HasMyrvoldType .T ∧ Q.HasMyrvoldType .X ∧
          IsSubsquareConsistentWith P.sq Q.sq omega1 := fun ⟨_, _, hP, _, hsub⟩ ↦
  not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_T hP
    (isSubsquareConsistentWith_iff.mp hsub).1

/-- No pair `(P, Q)` of unordered Myrvold pair type `s(.V, .X)` is subsquare-consistent with
`omega1`. -/
theorem not_isSubsquareConsistentWith_omega1_of_hasMyrvoldPairType_VX
    {P Q : ColouredSquare} (hp : HasMyrvoldPairType P Q s(.V, .X)) :
    ¬ IsSubsquareConsistentWith P.sq Q.sq omega1 := by
  intro hsub
  obtain ⟨mt₁, mt₂, heq, hP, hQ⟩ := hasMyrvoldPairType_iff.mp hp
  obtain ⟨hsubP, hsubQ⟩ := isSubsquareConsistentWith_iff.mp hsub
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_V hP hsubP
  · exact not_isSquareSubsquareConsistentWith_omega1_of_hasMyrvoldType_V hQ hsubQ

/-- Any subsquare-consistent pair `(P, Q)` of unordered Myrvold pair type `s(.V, .X)` must be
subsquare-consistent with the Klein four-group subsquare `omega2`. -/
theorem isSubsquareConsistentWith_omega2_of_hasMyrvoldPairType_VX
    {P Q : ColouredSquare} (hp : HasMyrvoldPairType P Q s(.V, .X))
    (hsub : IsSubsquareConsistent P.sq Q.sq) :
    IsSubsquareConsistentWith P.sq Q.sq omega2 :=
  (isSubsquareConsistent_iff.mp hsub).resolve_left
    (not_isSubsquareConsistentWith_omega1_of_hasMyrvoldPairType_VX hp)

/-! ### Column-matching row map and dark bipartite degree bound (18 of 20 pair types) -/

/-- Unique row index `r` in column `j` of `M` matching symbol `S i j` (`M r j = S i j`). -/
private noncomputable def targetRow (S M : LatinSquare (Fin 10)) (i j : Fin 10) : Fin 10 :=
  M.rdiv (S i j) j

private lemma apply_targetRow (S M : LatinSquare (Fin 10)) (i j : Fin 10) :
    M (targetRow S M i j) j = S i j := M.apply_rdiv (S i j) j

private lemma targetRow_row_injective {S M : LatinSquare (Fin 10)}
    (htrp : S.toColLatinSquare.IsTRP M.toColLatinSquare) (i : Fin 10) :
    Function.Injective (targetRow S M i) := fun j₁ j₂ h ↦
  htrp i (targetRow S M i j₁) j₁ j₂ (apply_targetRow S M i j₁).symm
    (h ▸ (apply_targetRow S M i j₂).symm)

private lemma targetRow_col_injective (S M : LatinSquare (Fin 10)) (j : Fin 10) :
    Function.Injective (fun i ↦ targetRow S M i j) := fun i₁ i₂ h ↦
  S.col_injective j ((apply_targetRow S M i₁ j).symm.trans
    ((congrArg (fun r ↦ M r j) h).trans (apply_targetRow S M i₂ j)))

private lemma two_le_rowOmegaWhiteCount_targetRow_of_dark {P Q : ColouredSquare}
    (hQ : Q.IsValidColouring) (hcons : AreColourConsistent P Q) {i : Fin 10} {j : Fin 6}
    (hd : P.col i (sigmaIdx j) = .dark) :
    2 ≤ Q.rowOmegaWhiteCount (targetRow P.sq Q.sq i (sigmaIdx j)) := by
  have hsym := (apply_targetRow P.sq Q.sq i (sigmaIdx j)).symm
  set r : Fin 10 := targetRow P.sq Q.sq i (sigmaIdx j)
  have hQd : Q.col r (sigmaIdx j) = .dark := ((areColourConsistent_iff.mp hcons) i r j hsym).mp hd
  have hpos : 0 < Q.rowDarkCount r :=
    (Q.rowDarkCount_def r).symm ▸
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hQd⟩⟩
  have hrel := ((ColouredSquare.isValidColouring_iff.mp hQ).2.2.2 r).2
  omega

private lemma col_targetRow_eq_white {P Q : ColouredSquare}
    (hP : P.IsValidColouring) (hQ : Q.IsValidColouring) {i j : Fin 10}
    (hw : P.col i j = .white) :
    Q.col (targetRow P.sq Q.sq i j) j = .white := by
  refine ((ColouredSquare.isValidColouring_iff.mp hQ).1 (targetRow P.sq Q.sq i j) j).mpr ?_
  rw [apply_targetRow]
  exact ((ColouredSquare.isValidColouring_iff.mp hP).1 i j).mp hw

private lemma card_nonP1Rows_of_hasMyrvoldType {Q : ColouredSquare} {mt : MyrvoldType}
    (hQ : Q.HasMyrvoldType mt) :
    ((Finset.univ : Finset (Fin 10)).filter fun i' ↦ Q.rowOmegaWhiteCount i' ≠ 1).card =
      mt.typeCount 1 + mt.typeCount 2 + mt.typeCount 3 := by
  have h0 :
      ((Finset.univ : Finset (Fin 10)).filter fun i' ↦ Q.rowOmegaWhiteCount i' = 1).card =
        mt.typeCount 0 := (ColouredSquare.hasMyrvoldType_iff.mp hQ).2 0
  have hcompl :
      ((Finset.univ : Finset (Fin 10)).filter fun i' ↦ Q.rowOmegaWhiteCount i' = 1).card +
        ((Finset.univ : Finset (Fin 10)).filter fun i' ↦ Q.rowOmegaWhiteCount i' ≠ 1).card =
          (Finset.univ : Finset (Fin 10)).card :=
    Finset.card_filter_add_card_filter_not (fun i' : Fin 10 ↦ Q.rowOmegaWhiteCount i' = 1)
  have hcard10 : (Finset.univ : Finset (Fin 10)).card = 10 := by decide
  have hmt : mt.typeCount 0 + (mt.typeCount 1 + mt.typeCount 2 + mt.typeCount 3) = 10 := by
    cases mt <;> decide
  omega

/-- Dark bipartite degree bound: in any coloured TRP `(P, Q)`, the number of dark entries in row
`i` of `P` is bounded above by the number of rows of `Q` not of form `p_1`
(`Q.rowOmegaWhiteCount i' ≠ 1`), because the dark entries of row `i` match dark entries in
pairwise distinct rows of `Q` via `IsTRP` and `AreColourConsistent`. -/
theorem rowDarkCount_le_nonP1Rows {P Q : ColouredSquare} (hTRP : IsColouredTRP P Q)
    (i : Fin 10) :
    P.rowDarkCount i ≤
      ((Finset.univ : Finset (Fin 10)).filter fun i' ↦ Q.rowOmegaWhiteCount i' ≠ 1).card := by
  obtain ⟨-, hQ, htrp, hcons⟩ := isColouredTRP_iff.mp hTRP
  let D : Finset (Fin 6) :=
    (Finset.univ : Finset (Fin 6)).filter fun j ↦ P.col i (sigmaIdx j) = .dark
  let φ : Fin 6 → Fin 10 := fun j ↦ targetRow P.sq Q.sq i (sigmaIdx j)
  have hφ : Function.Injective φ := (targetRow_row_injective htrp i).comp sigmaIdx_injective
  have hsub :
      D.image φ ⊆
        (Finset.univ : Finset (Fin 10)).filter fun i' ↦ Q.rowOmegaWhiteCount i' ≠ 1 := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    have hge := two_le_rowOmegaWhiteCount_targetRow_of_dark hQ hcons (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [φ]; omega⟩
  calc
    P.rowDarkCount i = D.card := P.rowDarkCount_def i
    _ = (D.image φ).card := (Finset.card_image_of_injective D hφ).symm
    _ ≤ ((Finset.univ : Finset (Fin 10)).filter fun i' ↦ Q.rowOmegaWhiteCount i' ≠ 1).card :=
      Finset.card_le_card hsub

/-- Myrvold type-count degree bound: if `(P, Q)` is a coloured TRP with `P` of Myrvold type `mt₁`
and `Q` of Myrvold type `mt₂`, then every transversal form `p_{m+1}` present in `P`
(`0 < mt₁.typeCount m`) satisfies
`2 * m.val ≤ mt₂.typeCount 1 + mt₂.typeCount 2 + mt₂.typeCount 3`. -/
theorem two_mul_le_nonP1_typeCount_of_isColouredTRP {P Q : ColouredSquare}
    {mt₁ mt₂ : MyrvoldType} (hTRP : IsColouredTRP P Q)
    (hP : P.HasMyrvoldType mt₁) (hQ : Q.HasMyrvoldType mt₂)
    {m : Fin 4} (hm : 0 < mt₁.typeCount m) :
    2 * m.val ≤ mt₂.typeCount 1 + mt₂.typeCount 2 + mt₂.typeCount 3 := by
  obtain ⟨i, -, hid⟩ := exists_row_of_typeCount_pos hP hm
  have hle := rowDarkCount_le_nonP1Rows hTRP i
  rwa [hid, card_nonP1Rows_of_hasMyrvoldType hQ] at hle

/-! ### Unified `p_4` versus type-`X` white-dark bound (ruling out `(R, X)` and `(T, X)`) -/

private lemma not_rowOmegaWhiteCount_eq_of_typeCount_zero {Q : ColouredSquare} {mt : MyrvoldType}
    (hQ : Q.HasMyrvoldType mt) {m : Fin 4} (hm : mt.typeCount m = 0) (r : Fin 10) :
    Q.rowOmegaWhiteCount r ≠ m.val + 1 := by
  intro heq
  have hempty := Finset.card_eq_zero.mp (((ColouredSquare.hasMyrvoldType_iff.mp hQ).2 m).trans hm)
  exact Finset.notMem_empty r (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)

private lemma rowOmegaWhiteCount_eq_one_or_two_of_hasMyrvoldType_X
    {Q : ColouredSquare} (hQ : Q.HasMyrvoldType .X) (r : Fin 10) :
    Q.rowOmegaWhiteCount r = 1 ∨ Q.rowOmegaWhiteCount r = 2 := by
  have hb := (ColouredSquare.hasMyrvoldType_iff.mp hQ).1.rowOmegaWhiteCount_bounds r
  have hne3 := not_rowOmegaWhiteCount_eq_of_typeCount_zero hQ (m := 2) rfl r
  have hne4 := not_rowOmegaWhiteCount_eq_of_typeCount_zero hQ (m := 3) rfl r
  omega

private lemma rowOmegaWhiteCount_targetRow_eq_two_of_dark {P Q : ColouredSquare}
    (hQ : Q.HasMyrvoldType .X) (hcons : AreColourConsistent P Q) {i : Fin 10} {j : Fin 6}
    (hd : P.col i (sigmaIdx j) = .dark) :
    Q.rowOmegaWhiteCount (targetRow P.sq Q.sq i (sigmaIdx j)) = 2 := by
  have hge := two_le_rowOmegaWhiteCount_targetRow_of_dark
    (ColouredSquare.hasMyrvoldType_iff.mp hQ).1 hcons hd
  have h12 := rowOmegaWhiteCount_eq_one_or_two_of_hasMyrvoldType_X hQ
    (targetRow P.sq Q.sq i (sigmaIdx j))
  omega

private lemma eq_targetRow_of_rowOmegaWhiteCount_eq_one {P Q : ColouredSquare}
    (hTRP : IsColouredTRP P Q) (hQ : Q.HasMyrvoldType .X)
    {i₄ : Fin 10} (hi₄ : P.rowOmegaWhiteCount i₄ = 4)
    {y : Fin 10} (hy : Q.rowOmegaWhiteCount y = 1)
    {c : Fin 4} (hw : Q.col y (omegaIdx c) = .white) :
    y = targetRow P.sq Q.sq i₄ (omegaIdx c) := by
  obtain ⟨hPval, hQval, htrp, hcons⟩ := isColouredTRP_iff.mp hTRP
  have hcnt := (ColouredSquare.hasMyrvoldType_iff.mp hQ).2
  have hd₄ : P.rowDarkCount i₄ = 6 := by
    have hrel := ((ColouredSquare.isValidColouring_iff.mp hPval).2.2.2 i₄).2; omega
  let S₁ : Finset (Fin 10) := (Finset.univ : Finset (Fin 10)).filter fun r ↦
    Q.rowOmegaWhiteCount r = 1
  let S₂ : Finset (Fin 10) := (Finset.univ : Finset (Fin 10)).filter fun r ↦
    Q.rowOmegaWhiteCount r = 2
  have hS₁_card : S₁.card = 4 := hcnt 0
  have hS₂_card : S₂.card = 6 := hcnt 1
  let φ₄ : Fin 6 → Fin 10 := fun j ↦ targetRow P.sq Q.sq i₄ (sigmaIdx j)
  have hφ₄_inj : Function.Injective φ₄ :=
    (targetRow_row_injective htrp i₄).comp sigmaIdx_injective
  have hφ₄_sub : (Finset.univ : Finset (Fin 6)).image φ₄ ⊆ S₂ := by
    intro r hr; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rowOmegaWhiteCount_targetRow_eq_two_of_dark hQ
      hcons (col_sigmaIdx_eq_dark_of_rowDarkCount_eq_six hd₄ j)⟩
  have hφ₄_eq : (Finset.univ : Finset (Fin 6)).image φ₄ = S₂ := by
    refine Finset.eq_of_subset_of_card_le hφ₄_sub ?_
    rw [Finset.card_image_of_injective _ hφ₄_inj, hS₂_card]; decide
  let ψ : Fin 4 → Fin 10 := fun d ↦ targetRow P.sq Q.sq i₄ (omegaIdx d)
  have hψ_inj : Function.Injective ψ := (targetRow_row_injective htrp i₄).comp omegaIdx_injective
  have hψ_white : ∀ d : Fin 4, Q.col (ψ d) (omegaIdx d) = .white := fun d ↦
    col_targetRow_eq_white hPval hQval
      (col_omegaIdx_eq_white_of_rowOmegaWhiteCount_eq_four hi₄ d)
  have hψ_sub : (Finset.univ : Finset (Fin 4)).image ψ ⊆ S₁ := by
    intro r hr; obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hr
    have hnotS₂ : ψ d ∉ S₂ := by
      rw [← hφ₄_eq]; intro hmem; obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hmem
      exact sigmaIdx_ne_omegaIdx j d (targetRow_row_injective htrp i₄ heq)
    rcases rowOmegaWhiteCount_eq_one_or_two_of_hasMyrvoldType_X hQ (ψ d) with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · have hm2 : ψ d ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      exact absurd hm2 hnotS₂
  have hψ_eq : (Finset.univ : Finset (Fin 4)).image ψ = S₁ := by
    refine Finset.eq_of_subset_of_card_le hψ_sub ?_
    rw [Finset.card_image_of_injective _ hψ_inj, hS₁_card]; decide
  have hy_mem : y ∈ (Finset.univ : Finset (Fin 4)).image ψ :=
    hψ_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
  obtain ⟨c', -, hc'⟩ := Finset.mem_image.mp hy_mem
  let Wy : Finset (Fin 4) :=
    (Finset.univ : Finset (Fin 4)).filter fun d ↦ Q.col y (omegaIdx d) = .white
  have hWy_le : Wy.card ≤ 1 := by rw [← Q.rowOmegaWhiteCount_def y, hy]
  have hc_mem : c ∈ Wy := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hw⟩
  have hc'_mem : c' ∈ Wy := Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc' ▸ hψ_white c'⟩
  exact hc'.symm.trans (congrArg ψ (Finset.card_le_one.mp hWy_le c' hc'_mem c hc_mem))

/-- Unified `p_4` versus type-`X` white-dark bound: if `(P, Q)` is a coloured TRP with `Q` of
Myrvold type `X` and row `i₄` of `P` has form `p_4` (`P.rowOmegaWhiteCount i₄ = 4`), then every
other row `i ≠ i₄` of `P` satisfies `P.rowOmegaWhiteCount i + P.rowDarkCount i ≤ 6`. -/
theorem rowOmegaWhiteCount_add_rowDarkCount_le_six_of_hasMyrvoldType_X
    {P Q : ColouredSquare} (hTRP : IsColouredTRP P Q) (hQ : Q.HasMyrvoldType .X)
    {i₄ i : Fin 10} (hi₄ : P.rowOmegaWhiteCount i₄ = 4) (hne : i ≠ i₄) :
    P.rowOmegaWhiteCount i + P.rowDarkCount i ≤ 6 := by
  obtain ⟨hPval, hQval, htrp, hcons⟩ := isColouredTRP_iff.mp hTRP
  let S₂ : Finset (Fin 10) :=
    (Finset.univ : Finset (Fin 10)).filter fun r ↦ Q.rowOmegaWhiteCount r = 2
  have hS₂_card : S₂.card = 6 := (ColouredSquare.hasMyrvoldType_iff.mp hQ).2 1
  let Wi : Finset (Fin 4) :=
    (Finset.univ : Finset (Fin 4)).filter fun c ↦ P.col i (omegaIdx c) = .white
  let Di : Finset (Fin 6) :=
    (Finset.univ : Finset (Fin 6)).filter fun j ↦ P.col i (sigmaIdx j) = .dark
  let θ : Fin 4 → Fin 10 := fun c ↦ targetRow P.sq Q.sq i (omegaIdx c)
  let φ : Fin 6 → Fin 10 := fun j ↦ targetRow P.sq Q.sq i (sigmaIdx j)
  have hθ_inj : Function.Injective θ := (targetRow_row_injective htrp i).comp omegaIdx_injective
  have hφ_inj : Function.Injective φ := (targetRow_row_injective htrp i).comp sigmaIdx_injective
  have hW_sub : Wi.image θ ⊆ S₂ := by
    intro r hr; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    have hQw := col_targetRow_eq_white hPval hQval (Finset.mem_filter.mp hc).2
    rcases rowOmegaWhiteCount_eq_one_or_two_of_hasMyrvoldType_X hQ (θ c) with h1 | h2
    · exact absurd (targetRow_col_injective P.sq Q.sq (omegaIdx c)
        (eq_targetRow_of_rowOmegaWhiteCount_eq_one hTRP hQ hi₄ h1 hQw)) hne
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have hD_sub : Di.image φ ⊆ S₂ := by
    intro r hr; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      rowOmegaWhiteCount_targetRow_eq_two_of_dark hQ hcons (Finset.mem_filter.mp hj).2⟩
  have hdisj : Disjoint (Wi.image θ) (Di.image φ) := by
    refine Finset.disjoint_left.mpr fun r hrW hrD ↦ ?_
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hrW
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hrD
    exact sigmaIdx_ne_omegaIdx j c (targetRow_row_injective htrp i (hj.trans hc.symm))
  calc
    P.rowOmegaWhiteCount i + P.rowDarkCount i
      = Wi.card + Di.card := by rw [P.rowOmegaWhiteCount_def, P.rowDarkCount_def]
    _ = (Wi.image θ).card + (Di.image φ).card := by
      rw [Finset.card_image_of_injective Wi hθ_inj, Finset.card_image_of_injective Di hφ_inj]
    _ = (Wi.image θ ∪ Di.image φ).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ S₂.card := Finset.card_le_card (Finset.union_subset hW_sub hD_sub)
    _ = 6 := hS₂_card

/-- No coloured TRP `(P, Q)` has Myrvold types `R` and `X`: type `R` contains two distinct `p_4`
rows (`rowOmegaWhiteCount = 4`, `rowDarkCount = 6`), violating `4 + 6 ≤ 6`. -/
theorem not_exists_colouredTRP_RX :
    ¬ ∃ P Q : ColouredSquare,
        IsColouredTRP P Q ∧ P.HasMyrvoldType .R ∧ Q.HasMyrvoldType .X := by
  rintro ⟨P, Q, hTRP, hP, hQ⟩
  obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := exists_two_rows_of_two_le_typeCount hP (m := 3) (by decide)
  have hd₁ := ((ColouredSquare.isValidColouring_iff.mp
    (ColouredSquare.hasMyrvoldType_iff.mp hP).1).2.2.2 i₁).2
  have hle := rowOmegaWhiteCount_add_rowDarkCount_le_six_of_hasMyrvoldType_X hTRP hQ hi₂ hne
  omega

/-- No coloured TRP `(P, Q)` has Myrvold types `T` and `X`: type `T` contains both a `p_4` row and
a `p_3` row (`rowOmegaWhiteCount = 3`, `rowDarkCount = 4`), violating `3 + 4 ≤ 6`. -/
theorem not_exists_colouredTRP_TX :
    ¬ ∃ P Q : ColouredSquare,
        IsColouredTRP P Q ∧ P.HasMyrvoldType .T ∧ Q.HasMyrvoldType .X := by
  rintro ⟨P, Q, hTRP, hP, hQ⟩
  obtain ⟨i₄, hi₄, -⟩ := exists_row_of_typeCount_pos hP (m := 3) (by decide)
  obtain ⟨i₃, hi₃, hd₃⟩ := exists_row_of_typeCount_pos hP (m := 2) (by decide)
  have hne : i₃ ≠ i₄ := fun heq ↦ by
    have hval : P.rowOmegaWhiteCount i₃ = P.rowOmegaWhiteCount i₄ := congrArg _ heq; omega
  have hle := rowOmegaWhiteCount_add_rowDarkCount_le_six_of_hasMyrvoldType_X hTRP hQ hi₄ hne
  omega

/-! ### Master 20-case Myrvold nonexistence theorem -/

/-- Master Myrvold pair-type nonexistence theorem: for every unordered Myrvold pair type `p`
outside the `8` satisfiable pair types `(S,X), (U,U), (U,W), (U,X), (V,X), (W,W), (W,X), (X,X)`
(`¬ IsSatisfiablePairType p`), there exist no coloured squares `P, Q` forming a coloured TRP of
pair type `p`. -/
theorem not_exists_colouredTRP_of_not_satisfiablePairType {p : MyrvoldPairType}
    (hp : ¬ IsSatisfiablePairType p) :
    ¬ ∃ P Q : ColouredSquare, IsColouredTRP P Q ∧ HasMyrvoldPairType P Q p := by
  rintro ⟨P, Q, hTRP, hpPQ⟩
  obtain ⟨mt₁, mt₂, rfl, hP, hQ⟩ := hasMyrvoldPairType_iff.mp hpPQ
  simp only [isSatisfiablePairType_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk] at hp
  have hbound :
      (∀ m : Fin 4, 0 < mt₁.typeCount m →
          2 * m.val ≤ mt₂.typeCount 1 + mt₂.typeCount 2 + mt₂.typeCount 3) ∧
        (∀ m : Fin 4, 0 < mt₂.typeCount m →
          2 * m.val ≤ mt₁.typeCount 1 + mt₁.typeCount 2 + mt₁.typeCount 3) :=
    ⟨fun m hm ↦ two_mul_le_nonP1_typeCount_of_isColouredTRP hTRP hP hQ hm,
      fun m hm ↦ two_mul_le_nonP1_typeCount_of_isColouredTRP hTRP.symm hQ hP hm⟩
  cases mt₁ <;> cases mt₂
  all_goals first
    | exact hp (by decide)
    | exact absurd hbound (by decide)
    | exact not_exists_colouredTRP_RX ⟨P, Q, hTRP, hP, hQ⟩
    | exact not_exists_colouredTRP_RX ⟨Q, P, hTRP.symm, hQ, hP⟩
    | exact not_exists_colouredTRP_TX ⟨P, Q, hTRP, hP, hQ⟩
    | exact not_exists_colouredTRP_TX ⟨Q, P, hTRP.symm, hQ, hP⟩

/-- Every coloured TRP `(P, Q)` of unordered Myrvold pair type `p` must have `p` among the `8`
satisfiable pair types `(S,X), (U,U), (U,W), (U,X), (V,X), (W,W), (W,X), (X,X)`. -/
theorem isSatisfiablePairType_of_isColouredTRP {P Q : ColouredSquare} {p : MyrvoldPairType}
    (hTRP : IsColouredTRP P Q) (hp : HasMyrvoldPairType P Q p) :
    IsSatisfiablePairType p := by
  by_contra hnot
  exact not_exists_colouredTRP_of_not_satisfiablePairType hnot ⟨P, Q, hTRP, hp⟩

end Papers.arxiv_2503_10504
