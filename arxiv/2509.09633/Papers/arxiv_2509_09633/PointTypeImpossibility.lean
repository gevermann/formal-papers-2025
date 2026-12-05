module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Orthogonal Latin Squares of Order Ten with Two Relations: A SAT Investigation",
   arXiv:2509.09633, https://arxiv.org/abs/2509.09633, DOI:
   https://doi.org/10.1142/S1793830925501563. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09633.Background

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Point-Type Counting Impossibility for Cases 2–4

Formalization of the point-type counting obstruction ruling out Cases 2, 3, and 4 from Section 5
of Bright, Keita, and Stevens, *Orthogonal Latin Squares of Order Ten with Two Relations: A SAT
Investigation* (`arXiv:2509.09633`).

## Main declarations

- `Papers.arxiv_2509_09633.PointType`, `Papers.arxiv_2509_09633.PointType.IsValid`,
  `Papers.arxiv_2509_09633.card_validPointType`,
  `Papers.arxiv_2509_09633.pointTypeOfCell`,
  `Papers.arxiv_2509_09633.pointTypeOfCell_isValid`: four-class relational point types, the
  `64` parity-consistent valid types, and validity of cell types under `IsCaseMOLS`.
- `Papers.arxiv_2509_09633.pointTypeCount`,
  `Papers.arxiv_2509_09633.pointTypeCount_eq_zero_of_not_isValid`,
  `Papers.arxiv_2509_09633.classCodeSize`,
  `Papers.arxiv_2509_09633.sum_pointTypeCount_two_eq`: point-type multiplicities `t_{ijkl}` and
  the `96` two-position counting equations.
- `Papers.arxiv_2509_09633.not_isCaseMOLS_case2`,
  `Papers.arxiv_2509_09633.not_isCaseMOLS_case4`,
  `Papers.arxiv_2509_09633.eight_mul_pointType_0123_sub_3210`,
  `Papers.arxiv_2509_09633.not_isCaseMOLS_case3`,
  `Papers.arxiv_2509_09633.thm_pointtype`: explicit `ℝ`-inconsistency certificates for Cases 2
  and 4, the integrality obstruction `8 * t_{0123} - 8 * t_{3210} = -4` for Case 3, and
  impossibility of `IsCaseMOLS` across Cases 2–4.
- `Papers.arxiv_2509_09633.not_exists_iso_case_two_three_four`,
  `Papers.arxiv_2509_09633.exists_caseOne_or_caseFive_iso_of_two_nontrivialRelations`:
  abstract `4`-net(10) impossibility for Cases 2–4 and reduction of two independent relations to
  Cases 1 or 5.

## Source correspondence

- Section 5 (`nets-arxiv.tex`, lines 756–792), `\label{thm:pointtype}`: parity constraints on
  `t_{ijkl}`, two-coordinate marginal equations, real inconsistency of Cases 2 and 4, and
  half-integer integrality obstruction `t_{0123} - t_{3210} = -1/2` in Case 3.
-/

@[expose] public section

namespace Papers.arxiv_2509_09633

/-! ### Point types and valid parity-consistent types -/

section PointTypes

/-- A point type in a `4`-net(10) with two binary relations, assigning a relational code
`0..3` to each of the four parallel classes. -/
abbrev PointType : Type := Fin 4 → Fin 4

/-- Parity-consistency condition on a point type `t`: both the `R₂`-parity
`(t₀ + t₁ + t₂ + t₃) % 2 = 0` and the `R₁`-parity
`(t₀ / 2 + t₁ / 2 + t₂ / 2 + t₃ / 2) % 2 = 0` must hold. -/
def PointType.IsValid (t : PointType) : Prop :=
  ((t 0).1 + (t 1).1 + (t 2).1 + (t 3).1) % 2 = 0 ∧
    ((t 0).1 / 2 + (t 1).1 / 2 + (t 2).1 / 2 + (t 3).1 / 2) % 2 = 0

/-- Definitional unfolding of `PointType.IsValid`. -/
lemma PointType.isValid_def (t : PointType) :
    t.IsValid = (((t 0).1 + (t 1).1 + (t 2).1 + (t 3).1) % 2 = 0 ∧
      ((t 0).1 / 2 + (t 1).1 / 2 + (t 2).1 / 2 + (t 3).1 / 2) % 2 = 0) := rfl

/-- Equivalence characterization of `PointType.IsValid`. -/
lemma PointType.isValid_iff (t : PointType) :
    t.IsValid ↔ ((t 0).1 + (t 1).1 + (t 2).1 + (t 3).1) % 2 = 0 ∧
      ((t 0).1 / 2 + (t 1).1 / 2 + (t 2).1 / 2 + (t 3).1 / 2) % 2 = 0 := Iff.rfl

/-- Decidability of `PointType.IsValid`. -/
instance instDecidablePointTypeIsValid (t : PointType) : Decidable t.IsValid :=
  inferInstanceAs (Decidable (((t 0).1 + (t 1).1 + (t 2).1 + (t 3).1) % 2 = 0 ∧
    ((t 0).1 / 2 + (t 1).1 / 2 + (t 2).1 / 2 + (t 3).1 / 2) % 2 = 0))

private lemma valid_triple_prop (a b c : Fin 4) :
    let d : Fin 4 := ⟨2 * ((a.1 / 2 + b.1 / 2 + c.1 / 2) % 2) + (a.1 + b.1 + c.1) % 2, by omega⟩
    (a.1 + b.1 + c.1 + d.1) % 2 = 0 ∧ (a.1 / 2 + b.1 / 2 + c.1 / 2 + d.1 / 2) % 2 = 0 := by
  dsimp only; omega

private lemma valid_last_coord (a b c d : Fin 4)
    (h1 : (a.1 + b.1 + c.1 + d.1) % 2 = 0)
    (h2 : (a.1 / 2 + b.1 / 2 + c.1 / 2 + d.1 / 2) % 2 = 0) :
    d = ⟨2 * ((a.1 / 2 + b.1 / 2 + c.1 / 2) % 2) + (a.1 + b.1 + c.1) % 2, by omega⟩ := by
  ext; dsimp; omega

private def validPointTypeEquivTriple :
    {t : PointType // t.IsValid} ≃ Fin 4 × Fin 4 × Fin 4 where
  toFun t := (t.1 0, t.1 1, t.1 2)
  invFun q :=
    let a := q.1; let b := q.2.1; let c := q.2.2
    let d : Fin 4 := ⟨2 * ((a.1 / 2 + b.1 / 2 + c.1 / 2) % 2) + (a.1 + b.1 + c.1) % 2, by omega⟩
    ⟨![a, b, c, d], valid_triple_prop a b c⟩
  left_inv t := by
    refine Subtype.ext (funext fun p ↦ ?_)
    fin_cases p
    · rfl
    · rfl
    · rfl
    · exact (valid_last_coord (t.1 0) (t.1 1) (t.1 2) (t.1 3) t.2.1 t.2.2).symm
  right_inv _ := rfl

/-- Exactly `64` of the `256` point types satisfy the two binary-relation parity conditions. -/
theorem card_validPointType : (Finset.univ.filter PointType.IsValid).card = 64 := by
  rw [← Fintype.card_subtype, Fintype.card_congr validPointTypeEquivTriple,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]

/-- Relational point type `(c.codeOf 0 i, c.codeOf 1 j, c.codeOf 2 (A i j), c.codeOf 3 (B i j))`
of cell `(i, j)` for normal form `c` and Latin squares `(A, B)`. -/
def pointTypeOfCell (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (i j : Fin 10) : PointType :=
  ![c.codeOf 0 i, c.codeOf 1 j, c.codeOf 2 (A i j), c.codeOf 3 (B i j)]

/-- Definitional unfolding of `pointTypeOfCell`. -/
lemma pointTypeOfCell_def (c : TwoRelCase) (A B : LatinSquare (Fin 10)) (i j : Fin 10) :
    pointTypeOfCell c A B i j =
      ![c.codeOf 0 i, c.codeOf 1 j, c.codeOf 2 (A i j), c.codeOf 3 (B i j)] := rfl

/-- Parallel-class `0` coordinate of `pointTypeOfCell`. -/
@[simp, grind =] lemma pointTypeOfCell_zero (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (i j : Fin 10) : pointTypeOfCell c A B i j 0 = c.codeOf 0 i := rfl

/-- Parallel-class `1` coordinate of `pointTypeOfCell`. -/
@[simp, grind =] lemma pointTypeOfCell_one (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (i j : Fin 10) : pointTypeOfCell c A B i j 1 = c.codeOf 1 j := rfl

/-- Parallel-class `2` coordinate of `pointTypeOfCell`. -/
@[simp, grind =] lemma pointTypeOfCell_two (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (i j : Fin 10) : pointTypeOfCell c A B i j 2 = c.codeOf 2 (A i j) := rfl

/-- Parallel-class `3` coordinate of `pointTypeOfCell`. -/
@[simp, grind =] lemma pointTypeOfCell_three (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (i j : Fin 10) : pointTypeOfCell c A B i j 3 = c.codeOf 3 (B i j) := rfl

private lemma boolCode_eq_implies_parity :
    ∀ q0 q1 q2 q3 : Fin 4,
      (let a0 := decide (q0 = 0 ∨ q0 = 1)
       let a1 := decide (q1 = 0 ∨ q1 = 1)
       let a2 := decide (q2 = 0 ∨ q2 = 1)
       let a3 := decide (q3 = 0 ∨ q3 = 1)
       let b0 := decide (q0 = 0 ∨ q0 = 2)
       let b1 := decide (q1 = 0 ∨ q1 = 2)
       let b2 := decide (q2 = 0 ∨ q2 = 2)
       let b3 := decide (q3 = 0 ∨ q3 = 2)
       (if a0 == a1 then (if b0 == b1 then (0 : Fin 4) else 1)
        else (if b0 == b1 then 2 else 3)) =
       (if a2 == a3 then (if b2 == b3 then (0 : Fin 4) else 1)
        else (if b2 == b3 then 2 else 3))) →
      (q0.1 + q1.1 + q2.1 + q3.1) % 2 = 0 ∧
        (q0.1 / 2 + q1.1 / 2 + q2.1 / 2 + q3.1 / 2) % 2 = 0 := by
  decide

/-- Under `IsCaseMOLS c A B`, every cell `(i, j)` has a parity-consistent valid point type. -/
theorem pointTypeOfCell_isValid {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (h : IsCaseMOLS c A B) (i j : Fin 10) : (pointTypeOfCell c A B i j).IsValid := by
  have hrc := (isCaseMOLS_iff_rc_eq_st c h.1).mp h i j
  rw [rcCode_def, stCode_def, TwoRelCase.inRel1_def, TwoRelCase.inRel1_def,
    TwoRelCase.inRel1_def, TwoRelCase.inRel1_def, TwoRelCase.inRel2_def,
    TwoRelCase.inRel2_def, TwoRelCase.inRel2_def, TwoRelCase.inRel2_def] at hrc
  exact boolCode_eq_implies_parity (c.codeOf 0 i) (c.codeOf 1 j)
    (c.codeOf 2 (A i j)) (c.codeOf 3 (B i j)) hrc

end PointTypes

/-! ### Point-type multiplicities and two-coordinate marginal equations -/

section MarginalEquations

/-- Number of points `(i, j) : Fin 10 × Fin 10` realizing point type `t` (denoted `t_{ijkl}`). -/
def pointTypeCount (c : TwoRelCase) (A B : LatinSquare (Fin 10)) (t : PointType) : ℕ :=
  (Finset.univ.filter fun p : Fin 10 × Fin 10 ↦ pointTypeOfCell c A B p.1 p.2 = t).card

/-- Definitional unfolding of `pointTypeCount`. -/
lemma pointTypeCount_def (c : TwoRelCase) (A B : LatinSquare (Fin 10)) (t : PointType) :
    pointTypeCount c A B t =
      (Finset.univ.filter fun p : Fin 10 × Fin 10 ↦ pointTypeOfCell c A B p.1 p.2 = t).card := rfl

/-- Under `IsCaseMOLS c A B`, every invalid point type occurs zero times. -/
theorem pointTypeCount_eq_zero_of_not_isValid {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (h : IsCaseMOLS c A B) {t : PointType} (ht : ¬ t.IsValid) :
    pointTypeCount c A B t = 0 := by
  rw [pointTypeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _ hEq
  exact ht (hEq ▸ pointTypeOfCell_isValid h i j)

/-- Number of lines in parallel class `p` having relational code `q` under normal form `c`. -/
def classCodeSize (c : TwoRelCase) (p q : Fin 4) : ℕ :=
  (Finset.univ.filter fun idx : Fin 10 ↦ c.codeOf p idx = q).card

/-- Definitional unfolding of `classCodeSize`. -/
lemma classCodeSize_def (c : TwoRelCase) (p q : Fin 4) :
    classCodeSize c p q =
      (Finset.univ.filter fun idx : Fin 10 ↦ c.codeOf p idx = q).card := rfl

private def lineCoord (A B : LatinSquare (Fin 10)) (p : Fin 4) (ij : Fin 10 × Fin 10) : Fin 10 :=
  match p with | 0 => ij.1 | 1 => ij.2 | 2 => A ij.1 ij.2 | 3 => B ij.1 ij.2

private lemma pointTypeOfCell_apply (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (ij : Fin 10 × Fin 10) (p : Fin 4) :
    pointTypeOfCell c A B ij.1 ij.2 p = c.codeOf p (lineCoord A B p ij) := by
  fin_cases p <;> rfl

private lemma bijective_lineCoord_pair {A B : LatinSquare (Fin 10)} (hAB : A.Orthogonal B)
    {p₁ p₂ : Fin 4} (hp : p₁ ≠ p₂) :
    Function.Bijective (fun ij : Fin 10 × Fin 10 ↦ (lineCoord A B p₁ ij, lineCoord A B p₂ ij)) := by
  refine Finite.injective_iff_bijective.mp fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq ↦ ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
  fin_cases p₁ <;> fin_cases p₂ <;> dsimp only [lineCoord] at h1 h2
  · exact absurd rfl hp
  · exact Prod.ext h1 h2
  · subst h1; exact Prod.ext rfl (A.row_injective i₁ h2)
  · subst h1; exact Prod.ext rfl (B.row_injective i₁ h2)
  · exact Prod.ext h2 h1
  · exact absurd rfl hp
  · subst h1; exact Prod.ext (A.col_injective j₁ h2) rfl
  · subst h1; exact Prod.ext (B.col_injective j₁ h2) rfl
  · subst h2; exact Prod.ext rfl (A.row_injective i₁ h1)
  · subst h2; exact Prod.ext (A.col_injective j₁ h1) rfl
  · exact absurd rfl hp
  · exact (LatinSquare.orthogonal_iff_injective.mp hAB) (Prod.ext h1 h2)
  · subst h2; exact Prod.ext rfl (B.row_injective i₁ h1)
  · subst h2; exact Prod.ext (B.col_injective j₁ h1) rfl
  · exact (LatinSquare.orthogonal_iff_injective.mp hAB) (Prod.ext h2 h1)
  · exact absurd rfl hp

/-- **Two-position marginal equation**: for any distinct parallel classes `p₁ ≠ p₂` and relational
codes `q₁, q₂`, the sum of `pointTypeCount c A B t` over valid `t` with `t p₁ = q₁` and
`t p₂ = q₂` equals `classCodeSize c p₁ q₁ * classCodeSize c p₂ q₂`. -/
theorem sum_pointTypeCount_two_eq (c : TwoRelCase) {A B : LatinSquare (Fin 10)}
    (h : IsCaseMOLS c A B) {p₁ p₂ : Fin 4} (hp : p₁ ≠ p₂) (q₁ q₂ : Fin 4) :
    (Finset.univ.filter fun t : PointType ↦ t.IsValid ∧ t p₁ = q₁ ∧ t p₂ = q₂).sum
        (pointTypeCount c A B) =
      classCodeSize c p₁ q₁ * classCodeSize c p₂ q₂ := by
  let f : Fin 10 × Fin 10 → PointType := fun ij ↦ pointTypeOfCell c A B ij.1 ij.2
  let T : Finset PointType := Finset.univ.filter fun t : PointType ↦ t p₁ = q₁ ∧ t p₂ = q₂
  let S : Finset (Fin 10 × Fin 10) :=
    Finset.univ.filter fun ij ↦ f ij p₁ = q₁ ∧ f ij p₂ = q₂
  have hvalid : (Finset.univ.filter fun t : PointType ↦ t.IsValid ∧ t p₁ = q₁ ∧ t p₂ = q₂).sum
      (pointTypeCount c A B) = T.sum (pointTypeCount c A B) := by
    rw [show (Finset.univ.filter fun t : PointType ↦ t.IsValid ∧ t p₁ = q₁ ∧ t p₂ = q₂) =
        T.filter PointType.IsValid from Finset.ext fun t ↦ by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; tauto]
    exact Finset.sum_filter_of_ne fun t _ hne ↦ not_not.mp fun hnot ↦
      hne (pointTypeCount_eq_zero_of_not_isValid h hnot)
  have hfiber : T.sum (pointTypeCount c A B) = S.card := by
    have hmap : ∀ ij ∈ S, f ij ∈ T := fun ij hij ↦ by
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [pointTypeCount_def]
    refine congrArg Finset.card (Finset.ext fun ij ↦ ?_)
    simp only [f, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨fun h1 ↦ ⟨⟨h1 ▸ ht.1, h1 ▸ ht.2⟩, h1⟩, fun h1 ↦ h1.2⟩
  let e := Equiv.ofBijective _ (bijective_lineCoord_pair h.1 hp)
  have hS_card : S.card = classCodeSize c p₁ q₁ * classCodeSize c p₂ q₂ := by
    let P₁ := Finset.univ.filter fun idx : Fin 10 ↦ c.codeOf p₁ idx = q₁
    let P₂ := Finset.univ.filter fun idx : Fin 10 ↦ c.codeOf p₂ idx = q₂
    have hcard : S.card = (P₁ ×ˢ P₂).card := by
      refine Finset.card_bij (fun ij _ ↦ e ij) (fun ij hij ↦ ?_)
        (fun _ _ _ _ hEq ↦ e.injective hEq) (fun uv huv ↦ ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩)
      · simp only [S, P₁, P₂, e, Equiv.ofBijective_apply, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_product, true_and, f, pointTypeOfCell_apply] at hij ⊢
        exact hij
      · simp only [S, P₁, P₂, e, Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
          true_and, f, pointTypeOfCell_apply] at huv ⊢
        have huv' : (lineCoord A B p₁ (e.symm uv), lineCoord A B p₂ (e.symm uv)) = uv :=
          e.apply_symm_apply uv
        rw [show lineCoord A B p₁ (e.symm uv) = uv.1 from congrArg Prod.fst huv',
          show lineCoord A B p₂ (e.symm uv) = uv.2 from congrArg Prod.snd huv']
        exact huv
    rw [hcard, Finset.card_product, classCodeSize_def, classCodeSize_def]
  exact hvalid.trans (hfiber.trans hS_card)

end MarginalEquations

/-! ### Explicit counting certificates for Cases 2, 3, and 4 -/

section CaseCertificates

private lemma pointType_eq_vec (t : PointType) : t = ![t 0, t 1, t 2, t 3] := by
  ext p; fin_cases p <;> rfl

private lemma valid_pair03_iff_pair12_fin :
    ∀ a b c d : Fin 4,
      ((a.1 + b.1 + c.1 + d.1) % 2 = 0 ∧ (a.1 / 2 + b.1 / 2 + c.1 / 2 + d.1 / 2) % 2 = 0) →
      ((a = 0 ∧ d = 1) ∨ (a = 1 ∧ d = 0) ∨ (a = 2 ∧ d = 3) ∨ (a = 3 ∧ d = 2) ↔
        (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) ∨ (b = 2 ∧ c = 3) ∨ (b = 3 ∧ c = 2)) := by
  decide

private lemma valid_pair03_iff_pair12 (t : PointType) (ht : t.IsValid) :
    ((t 0 = 0 ∧ t 3 = 1) ∨ (t 0 = 1 ∧ t 3 = 0) ∨
      (t 0 = 2 ∧ t 3 = 3) ∨ (t 0 = 3 ∧ t 3 = 2)) ↔
    ((t 1 = 0 ∧ t 2 = 1) ∨ (t 1 = 1 ∧ t 2 = 0) ∨
      (t 1 = 2 ∧ t 2 = 3) ∨ (t 1 = 3 ∧ t 2 = 2)) :=
  valid_pair03_iff_pair12_fin (t 0) (t 1) (t 2) (t 3) ht

private lemma sum_valid_fourPairs_eq {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (h : IsCaseMOLS c A B) {p₁ p₂ : Fin 4} (hp : p₁ ≠ p₂) :
    (Finset.univ.filter fun t : PointType ↦ t.IsValid ∧
        ((t p₁ = 0 ∧ t p₂ = 1) ∨ (t p₁ = 1 ∧ t p₂ = 0) ∨
          (t p₁ = 2 ∧ t p₂ = 3) ∨ (t p₁ = 3 ∧ t p₂ = 2))).sum (pointTypeCount c A B) =
      classCodeSize c p₁ 0 * classCodeSize c p₂ 1 +
      classCodeSize c p₁ 1 * classCodeSize c p₂ 0 +
      classCodeSize c p₁ 2 * classCodeSize c p₂ 3 +
      classCodeSize c p₁ 3 * classCodeSize c p₂ 2 := by
  let F (q₁ q₂ : Fin 4) : Finset PointType :=
    Finset.univ.filter fun t : PointType ↦ t.IsValid ∧ t p₁ = q₁ ∧ t p₂ = q₂
  have hpart : (Finset.univ.filter fun t : PointType ↦ t.IsValid ∧
      ((t p₁ = 0 ∧ t p₂ = 1) ∨ (t p₁ = 1 ∧ t p₂ = 0) ∨
        (t p₁ = 2 ∧ t p₂ = 3) ∨ (t p₁ = 3 ∧ t p₂ = 2))) =
      F 0 1 ∪ (F 1 0 ∪ (F 2 3 ∪ F 3 2)) := Finset.ext fun t ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hd23 : Disjoint (F 2 3) (F 3 2) := Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ by
    have := h1.2.1.symm.trans h2.2.1; revert this; decide
  have hd10 : Disjoint (F 1 0) (F 2 3 ∪ F 3 2) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ by
        have := h1.2.1.symm.trans h2.2.1; revert this; decide,
     Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ by
        have := h1.2.1.symm.trans h2.2.1; revert this; decide⟩
  have hd01 : Disjoint (F 0 1) (F 1 0 ∪ (F 2 3 ∪ F 3 2)) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ by
        have := h1.2.1.symm.trans h2.2.1; revert this; decide,
     Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ by
          have := h1.2.1.symm.trans h2.2.1; revert this; decide,
       Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ by
          have := h1.2.1.symm.trans h2.2.1; revert this; decide⟩⟩
  rw [hpart, Finset.sum_union hd01, Finset.sum_union hd10, Finset.sum_union hd23,
    sum_pointTypeCount_two_eq c h hp 0 1, sum_pointTypeCount_two_eq c h hp 1 0,
    sum_pointTypeCount_two_eq c h hp 2 3, sum_pointTypeCount_two_eq c h hp 3 2]
  ring

private lemma pair03_sum_eq_pair12_sum {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (h : IsCaseMOLS c A B) :
    classCodeSize c 0 0 * classCodeSize c 3 1 + classCodeSize c 0 1 * classCodeSize c 3 0 +
      classCodeSize c 0 2 * classCodeSize c 3 3 + classCodeSize c 0 3 * classCodeSize c 3 2 =
    classCodeSize c 1 0 * classCodeSize c 2 1 + classCodeSize c 1 1 * classCodeSize c 2 0 +
      classCodeSize c 1 2 * classCodeSize c 2 3 + classCodeSize c 1 3 * classCodeSize c 2 2 := by
  rw [← sum_valid_fourPairs_eq h (by decide : (0 : Fin 4) ≠ 3),
    ← sum_valid_fourPairs_eq h (by decide : (1 : Fin 4) ≠ 2)]
  refine Finset.sum_congr (Finset.ext fun t ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨ht, h03⟩ ↦ ⟨ht, (valid_pair03_iff_pair12 t ht).mp h03⟩,
    fun ⟨ht, h12⟩ ↦ ⟨ht, (valid_pair03_iff_pair12 t ht).mpr h12⟩⟩

/-- **Case 2 impossibility**: no orthogonal pair `(A, B)` of order `10` satisfies
`IsCaseMOLS .case2 A B` (since the `(0, 3)` and `(1, 2)` parity-paired sums give `26 = 24`). -/
theorem not_isCaseMOLS_case2 (A B : LatinSquare (Fin 10)) :
    ¬ IsCaseMOLS .case2 A B := fun h ↦ by
  have heq := pair03_sum_eq_pair12_sum h
  have hval :
      classCodeSize .case2 0 0 * classCodeSize .case2 3 1 +
        classCodeSize .case2 0 1 * classCodeSize .case2 3 0 +
        classCodeSize .case2 0 2 * classCodeSize .case2 3 3 +
        classCodeSize .case2 0 3 * classCodeSize .case2 3 2 = 26 ∧
      classCodeSize .case2 1 0 * classCodeSize .case2 2 1 +
        classCodeSize .case2 1 1 * classCodeSize .case2 2 0 +
        classCodeSize .case2 1 2 * classCodeSize .case2 2 3 +
        classCodeSize .case2 1 3 * classCodeSize .case2 2 2 = 24 := by
    decide
  omega

/-- **Case 4 impossibility**: no orthogonal pair `(A, B)` of order `10` satisfies
`IsCaseMOLS .case4 A B` (since the `(0, 3)` and `(1, 2)` parity-paired sums give `26 = 24`). -/
theorem not_isCaseMOLS_case4 (A B : LatinSquare (Fin 10)) :
    ¬ IsCaseMOLS .case4 A B := fun h ↦ by
  have heq := pair03_sum_eq_pair12_sum h
  have hval :
      classCodeSize .case4 0 0 * classCodeSize .case4 3 1 +
        classCodeSize .case4 0 1 * classCodeSize .case4 3 0 +
        classCodeSize .case4 0 2 * classCodeSize .case4 3 3 +
        classCodeSize .case4 0 3 * classCodeSize .case4 3 2 = 26 ∧
      classCodeSize .case4 1 0 * classCodeSize .case4 2 1 +
        classCodeSize .case4 1 1 * classCodeSize .case4 2 0 +
        classCodeSize .case4 1 2 * classCodeSize .case4 2 3 +
        classCodeSize .case4 1 3 * classCodeSize .case4 2 2 = 24 := by
    decide
  omega

private def case3Weights : List ((Fin 4 × Fin 4 × Fin 4 × Fin 4) × ℤ) :=
  [ ((0, 0, 1, 1), 3),  ((0, 0, 1, 2), 1),  ((0, 1, 1, 0), 1),
    ((0, 1, 1, 2), 1),  ((0, 2, 1, 0), -1), ((0, 2, 1, 1), -1),
    ((0, 0, 2, 1), 1),  ((0, 0, 2, 2), 3),  ((0, 1, 2, 0), -1),
    ((0, 1, 2, 2), -1), ((0, 2, 2, 0), 1),  ((0, 2, 2, 1), 1),
    ((0, 0, 3, 1), -2), ((0, 0, 3, 2), -2), ((0, 1, 3, 0), 2),
    ((0, 2, 3, 0), 2),  ((1, 1, 2, 2), 2),  ((1, 2, 2, 1), -2),
    ((1, 0, 3, 1), 1),  ((1, 0, 3, 2), -1), ((1, 1, 3, 0), -1),
    ((1, 1, 3, 2), -1), ((1, 2, 3, 0), -3), ((1, 2, 3, 1), 1),
    ((2, 0, 3, 1), -1), ((2, 0, 3, 2), 1),  ((2, 1, 3, 0), -3),
    ((2, 1, 3, 2), 1),  ((2, 2, 3, 0), -1), ((2, 2, 3, 1), -1) ]

private def certCoeff (L : List ((Fin 4 × Fin 4 × Fin 4 × Fin 4) × ℤ)) (t : PointType) : ℤ :=
  (L.map fun e ↦ if t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2 then e.2 else 0).sum

private lemma case3_coeff_fin :
    ∀ a b c d : Fin 4,
      ((a.1 + b.1 + c.1 + d.1) % 2 = 0 ∧ (a.1 / 2 + b.1 / 2 + c.1 / 2 + d.1 / 2) % 2 = 0) →
      certCoeff case3Weights ![a, b, c, d] =
        if a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 then 8
        else if a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0 then -8
        else 0 := by
  decide

private lemma case3_coeff_valid (t : PointType) (ht : t.IsValid) :
    certCoeff case3Weights t =
      if t = ![0, 1, 2, 3] then 8
      else if t = ![3, 2, 1, 0] then -8
      else 0 := by
  have hfin := case3_coeff_fin (t 0) (t 1) (t 2) (t 3) ht
  have hvec : ![t 0, t 1, t 2, t 3] = t := (pointType_eq_vec t).symm
  rw [hvec] at hfin
  have heq1 : (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 2 ∧ t 3 = 3) ↔ t = ![0, 1, 2, 3] :=
    ⟨fun ⟨h0, h1, h2, h3⟩ ↦ funext fun p ↦ by fin_cases p <;> assumption,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  have heq2 : (t 0 = 3 ∧ t 1 = 2 ∧ t 2 = 1 ∧ t 3 = 0) ↔ t = ![3, 2, 1, 0] :=
    ⟨fun ⟨h0, h1, h2, h3⟩ ↦ funext fun p ↦ by fin_cases p <;> assumption,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  simpa only [heq1, heq2] using hfin

private lemma sum_certCoeff_mul (L : List ((Fin 4 × Fin 4 × Fin 4 × Fin 4) × ℤ))
    (S : Finset PointType) (f : PointType → ℕ) :
    ∑ t ∈ S, certCoeff L t * (f t : ℤ) =
      (L.map fun e ↦ e.2 *
        (((S.filter fun t ↦ t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2).sum f : ℕ) : ℤ)).sum := by
  induction L with
  | nil => simp [certCoeff]
  | cons e L ih =>
    simp only [certCoeff, List.map_cons, List.sum_cons] at ih ⊢
    simp_rw [add_mul, Finset.sum_add_distrib, ih]
    congr 1
    calc
      ∑ t ∈ S, (if t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2 then e.2 else 0) * (f t : ℤ)
          = ∑ t ∈ S, if t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2 then e.2 * (f t : ℤ)
            else 0 := Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      _ = ∑ t ∈ S.filter (fun t ↦ t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2),
            e.2 * (f t : ℤ) := (Finset.sum_filter _ _).symm
      _ = e.2 *
            (((S.filter fun t ↦ t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2).sum f : ℕ) :
              ℤ) := by
            rw [← Finset.mul_sum, Nat.cast_sum]

private lemma case3Weights_all_ne :
    ∀ e ∈ case3Weights, e.1.1 ≠ e.1.2.2.1 := by
  have hdec : (case3Weights.all fun e ↦ decide (e.1.1 ≠ e.1.2.2.1)) = true := by decide
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hdec e he)

private lemma case3Weights_rhs_val :
    (case3Weights.map fun e ↦
      e.2 * ((classCodeSize .case3 e.1.1 e.1.2.1 *
        classCodeSize .case3 e.1.2.2.1 e.1.2.2.2 : ℕ) : ℤ)).sum = -4 := by
  decide

/-- **Case 3 integrality obstruction**: for any `(A, B)` satisfying `IsCaseMOLS .case3 A B`,
the integer combination of two-coordinate marginal equations yields
`8 * t_{0123} - 8 * t_{3210} = -4` (equivalently `t_{0123} - t_{3210} = -1/2`). -/
theorem eight_mul_pointType_0123_sub_3210 {A B : LatinSquare (Fin 10)}
    (h : IsCaseMOLS .case3 A B) :
    8 * (pointTypeCount .case3 A B ![0, 1, 2, 3] : ℤ) -
      8 * (pointTypeCount .case3 A B ![3, 2, 1, 0] : ℤ) = -4 := by
  let S : Finset PointType := Finset.univ.filter PointType.IsValid
  have hsum := sum_certCoeff_mul case3Weights S (pointTypeCount .case3 A B)
  have hlhs : ∑ t ∈ S, certCoeff case3Weights t * (pointTypeCount .case3 A B t : ℤ) =
      8 * (pointTypeCount .case3 A B ![0, 1, 2, 3] : ℤ) -
        8 * (pointTypeCount .case3 A B ![3, 2, 1, 0] : ℤ) := by
    have h0123 : (![0, 1, 2, 3] : PointType) ∈ S := by
      simp [S, PointType.isValid_iff]
    have h3210 : (![3, 2, 1, 0] : PointType) ∈ S := by
      simp [S, PointType.isValid_iff]
    have hne : (![0, 1, 2, 3] : PointType) ≠ ![3, 2, 1, 0] := by
      intro heq; exact absurd (congrFun heq 0) (by decide)
    have hterm : ∑ t ∈ S, certCoeff case3Weights t * (pointTypeCount .case3 A B t : ℤ) =
        ∑ t ∈ S, ((if t = ![0, 1, 2, 3] then 8 * (pointTypeCount .case3 A B t : ℤ) else 0) +
          (if t = ![3, 2, 1, 0] then -8 * (pointTypeCount .case3 A B t : ℤ) else 0)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [case3_coeff_valid t (Finset.mem_filter.mp ht).2]
      by_cases h1 : t = ![0, 1, 2, 3]
      · subst h1; simp [hne]
      · by_cases h2 : t = ![3, 2, 1, 0]
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' S ![0, 1, 2, 3],
      Finset.sum_ite_eq' S ![3, 2, 1, 0],
      ite_eq_left_iff.mpr fun hnot ↦ absurd h0123 hnot,
      ite_eq_left_iff.mpr fun hnot ↦ absurd h3210 hnot]
    ring
  have hrhs : (case3Weights.map fun e ↦ e.2 *
      (((S.filter fun t ↦ t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2).sum
        (pointTypeCount .case3 A B) : ℕ) : ℤ)).sum = -4 := by
    rw [← case3Weights_rhs_val]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hfilter : (S.filter fun t ↦ t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2) =
        Finset.univ.filter fun t : PointType ↦
          t.IsValid ∧ t e.1.1 = e.1.2.1 ∧ t e.1.2.2.1 = e.1.2.2.2 := Finset.ext fun t ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilter, sum_pointTypeCount_two_eq .case3 h (case3Weights_all_ne e he) e.1.2.1 e.1.2.2.2]
  exact hlhs.symm.trans (hsum.trans hrhs)

/-- **Case 3 impossibility**: no orthogonal pair `(A, B)` of order `10` satisfies
`IsCaseMOLS .case3 A B`, since `8 * t_{0123} - 8 * t_{3210} = -4` has no integer solutions. -/
theorem not_isCaseMOLS_case3 (A B : LatinSquare (Fin 10)) :
    ¬ IsCaseMOLS .case3 A B := fun h ↦ by
  have := eight_mul_pointType_0123_sub_3210 h
  omega

end CaseCertificates

/-! ### Main point-type impossibility theorem and abstract `4`-net(10) corollaries -/

section MainTheorem

/-- **Cases 2–4 MOLS impossibility**: no orthogonal pair of Latin squares of order `10` admits any
of the two-relation normal forms `case2`, `case3`, or `case4`. -/
theorem thm_pointtype :
    ∀ c ∈ ({TwoRelCase.case2, TwoRelCase.case3, TwoRelCase.case4} : Finset TwoRelCase),
      ∀ A B : LatinSquare (Fin 10), ¬ IsCaseMOLS c A B := by
  intro c hc A B
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact not_isCaseMOLS_case2 A B
  · exact not_isCaseMOLS_case3 A B
  · exact not_isCaseMOLS_case4 A B

private lemma orthogonal_of_isNet_molsLine {A B : LatinSquare (Fin 10)}
    [Configuration.IsNet (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10] :
    A.Orthogonal B := by
  classical
  have hfl : Finite (Configuration.MOLSLine (molsPairToFamily A B)) :=
    Configuration.IsNet.finite_lines (P := Fin 10 × Fin 10) (k := 4) (n := 10)
  cases nonempty_fintype (Configuration.MOLSLine (molsPairToFamily A B))
  let c₀ := Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
    (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (.symbol 0 0)
  have hcls0 : ∀ s : Fin 10,
      Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (.symbol 0 s) = c₀ := fun s ↦ by
    rw [Configuration.IsNet.parallelClass_eq_iff (P := Fin 10 × Fin 10)
      (L := Configuration.MOLSLine (molsPairToFamily A B)) (k := 4) (n := 10)]
    by_cases hs : s = 0
    · rw [hs]
    · rw [Configuration.parallel_iff_disjoint_of_ne
          (fun heq ↦ hs (Configuration.MOLSLine.symbol.inj heq).2)]
      rintro ⟨i, j⟩ ⟨h1, h2⟩
      exact hs (h1.symm.trans h2)
  let φ : Fin 10 →
      {l : Configuration.MOLSLine (molsPairToFamily A B) //
        Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
          (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 l = c₀} :=
    fun s ↦ ⟨.symbol 0 s, hcls0 s⟩
  have hφ_inj : Function.Injective φ := fun s₁ s₂ heq ↦
    (Configuration.MOLSLine.symbol.inj (congrArg Subtype.val heq)).2
  have hφ_card : Fintype.card (Fin 10) = Fintype.card
      {l : Configuration.MOLSLine (molsPairToFamily A B) //
        Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
          (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 l = c₀} := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Configuration.IsNet.card_parallelClass_eq (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 c₀]
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hφ_card⟩).2
  have hnp : ∀ s t : Fin 10,
      ¬ Configuration.Parallel (Fin 10 × Fin 10)
        (Configuration.MOLSLine.symbol 0 s :
          Configuration.MOLSLine (molsPairToFamily A B))
        (Configuration.MOLSLine.symbol 1 t) := fun s t hpar ↦ by
    have hct : Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (.symbol 1 t) = c₀ := by
      rw [← hcls0 s]
      exact ((Configuration.IsNet.parallelClass_eq_iff (P := Fin 10 × Fin 10)
        (L := Configuration.MOLSLine (molsPairToFamily A B)) (k := 4) (n := 10)).mpr hpar).symm
    obtain ⟨s', hs'⟩ := hφ_surj ⟨.symbol 1 t, hct⟩
    have h01 := (Configuration.MOLSLine.symbol.inj (congrArg Subtype.val hs')).1
    exact absurd h01 (by decide)
  rw [LatinSquare.orthogonal_iff_surjective]
  rintro ⟨s, t⟩
  obtain ⟨⟨i, j⟩, ⟨h1, h2⟩, _⟩ :=
    Configuration.IsNet.existsUnique_inter_of_not_parallel (k := 4) (n := 10) (hnp s t)
  exact ⟨(i, j), Prod.ext h1 h2⟩

/-- **Abstract `4`-net(10) impossibility for Cases 2–4**: no `4`-net(10) `(P, L)` with two
binary relations `(R₁, R₂)` is isomorphic to `(c.molsRel1 A B, c.molsRel2 A B)` for
`c ∈ {case2, case3, case4}`. -/
theorem not_exists_iso_case_two_three_four (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] {R₁ R₂ : Set L}
    (h₁ : Configuration.IsBinaryRelation P L R₁)
    (h₂ : Configuration.IsBinaryRelation P L R₂)
    {c : TwoRelCase}
    (hc : c ∈ ({TwoRelCase.case2, TwoRelCase.case3, TwoRelCase.case4} : Finset TwoRelCase))
    {A B : LatinSquare (Fin 10)}
    (e : Configuration.Iso P L (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)))
    (he₁ : e.lineEquiv '' R₁ = c.molsRel1 A B)
    (he₂ : e.lineEquiv '' R₂ = c.molsRel2 A B) : False := by
  let _ : Configuration.IsNet (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 := e.isNet
  have hAB : A.Orthogonal B := orthogonal_of_isNet_molsLine
  have hR₁ : Configuration.IsBinaryRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel1 A B) := by
    rw [← he₁, iso_isBinaryRelation_iff]
    exact h₁
  have hR₂ : Configuration.IsBinaryRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel2 A B) := by
    rw [← he₂, iso_isBinaryRelation_iff]
    exact h₂
  exact thm_pointtype c hc A B ⟨hAB, hR₁, hR₂⟩

/-- Every `4`-net(10) admitting two `ZMod 2`-linearly independent binary relations modulo
`trivialRelationSubmodule` is isomorphic (up to trivial-relation translation) to the standard
`4`-net(10) of an orthogonal pair `(A, B)` of order `10` in Case 1 or Case 5. -/
theorem exists_caseOne_or_caseFive_iso_of_two_nontrivialRelations (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] {R₁ R₂ : Set L}
    (h₁ : Configuration.IsBinaryRelation P L R₁)
    (h₂ : Configuration.IsBinaryRelation P L R₂)
    (hli : LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₁),
        Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₂)]) :
    ∃ (R₁' R₂' : Set L) (c : TwoRelCase) (A B : LatinSquare (Fin 10))
      (e : Configuration.Iso P L (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B))),
      (c = .case1 ∨ c = .case5) ∧
      Configuration.lineIndicator R₁' - Configuration.lineIndicator R₁ ∈
        Configuration.trivialRelationSubmodule P L 4 10 ∧
      Configuration.lineIndicator R₂' - Configuration.lineIndicator R₂ ∈
        Configuration.trivialRelationSubmodule P L 4 10 ∧
      IsCaseMOLS c A B ∧
      e.lineEquiv '' R₁' = c.molsRel1 A B ∧
      e.lineEquiv '' R₂' = c.molsRel2 A B := by
  obtain ⟨R₁', R₂', c, A, B, e, hsub₁, hsub₂, hcase, he₁, he₂⟩ :=
    exists_fiveCase_iso_of_two_nontrivialRelations P L h₁ h₂ hli
  have hc15 : c = .case1 ∨ c = .case5 := by
    cases c
    · exact Or.inl rfl
    · exact absurd hcase (thm_pointtype .case2 (by decide) A B)
    · exact absurd hcase (thm_pointtype .case3 (by decide) A B)
    · exact absurd hcase (thm_pointtype .case4 (by decide) A B)
    · exact Or.inr rfl
  exact ⟨R₁', R₂', c, A, B, e, hc15, hsub₁, hsub₂, hcase, he₁, he₂⟩

end MainTheorem

end Papers.arxiv_2509_09633
end
