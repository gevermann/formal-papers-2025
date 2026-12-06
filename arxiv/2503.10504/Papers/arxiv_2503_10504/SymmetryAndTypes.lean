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

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2503_10504.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Myrvold Transversal Representation Types, Symmetry Group, and Normal Form

Section 2.2 (block decomposition of `L`, Lemma 1, Myrvold's `7` types, `28` pair types) and
Section 4.5 (`SymmetryGroup`, `ColouredTRPEquiv`, Lemma 6, Theorem 4.1) of `arXiv:2503.10504v2`.

## Main declarations
- `Papers.«arxiv-2503.10504».inducedColouredSquare`, `lemma1_darkcount`,
  `diophantine_iff_myrvoldType`, `existsUnique_hasMyrvoldType`
- `Papers.«arxiv-2503.10504».SymmetryGroup`, `card_symmetryGroup`, `ColouredTRPEquiv`,
  `lemma6_order4_isotopic_fixing_zero`, `theorem2_normalForm_with_L`,
  `exists_colouredTRPEquiv_normalForm`, `exists_colouredTRPEquiv_normalForm_subsquareConsistent`

## Source correspondence
- `main-arxiv.tex` (`arXiv:2503.10504v2`): Section 2.2 (Lemma 1, Table 1), Section 4.5 (Lemma 6,
  Theorem 4.1).
-/
public section
namespace Papers.arxiv_2503_10504

open LatinSquare

/-! ### Block-partition and finite-counting helpers on `Fin 10` -/
private def split10Equiv (m n : ℕ) (hm : m + n = 10) : Fin m ⊕ Fin n ≃ Fin 10 where
  toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨m + j.val, by omega⟩)
  invFun x := if h : x.val < m then .inl ⟨x.val, h⟩ else .inr ⟨x.val - m, by omega⟩
  left_inv s := by rcases s with i | j <;> [simp [i.isLt]; simp [show ¬ m + j.val < m by omega]]
  right_inv x := by by_cases h : x.val < m <;> simp [h, Fin.ext_iff]; omega
private def idxEq : Fin 6 ⊕ Fin 4 ≃ Fin 10 := split10Equiv 6 4 rfl
private def symEq : Fin 4 ⊕ Fin 6 ≃ Fin 10 := split10Equiv 4 6 rfl
@[simp] private lemma idxEq_inl (i : Fin 6) : idxEq (.inl i) = sigmaIdx i := by rfl
@[simp] private lemma idxEq_inr (j : Fin 4) : idxEq (.inr j) = omegaIdx j := by rfl
@[simp] private lemma symEq_inl (s : Fin 4) : symEq (.inl s) = whiteSym s := by rfl
@[simp] private lemma symEq_inr (s : Fin 6) : symEq (.inr s) = nonWhiteSym s := by rfl
@[simp] private lemma perm_one_symm {α : Type*} : (1 : Equiv.Perm α).symm = 1 := rfl
private lemma card_filter_fin10_split (p : Fin 10 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter (fun i ↦ p (sigmaIdx i))).card +
      (Finset.univ.filter (fun j ↦ p (omegaIdx j))).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Fintype.sum_equiv idxEq _ (fun x ↦ if p x then 1 else 0) (fun _ ↦ rfl),
    Fintype.sum_sum_type]; simp
private lemma card_filter_bijective {α β : Type*} [Fintype α] [Fintype β] {f : α → β}
    (hf : Function.Bijective f) (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x ↦ p (f x))).card = (Finset.univ.filter p).card := by
  simpa [Finset.card_filter] using
    Fintype.sum_bijective f hf _ (fun y ↦ if p y then 1 else 0) (fun _ ↦ rfl)
private lemma card_filter_val_lt_four {f : Fin 10 → Fin 10} (hf : Function.Bijective f) :
    (Finset.univ.filter (fun x ↦ (f x).val < 4)).card = 4 := by
  rw [card_filter_bijective hf (fun y : Fin 10 ↦ y.val < 4)]; decide
private lemma card_filter_compl_eq {n : ℕ} (p q : Fin n → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ x, q x ↔ ¬ p x) :
    (Finset.univ.filter q).card = n - (Finset.univ.filter p).card := by
  have := Finset.card_filter_add_card_filter_not p (s := (Finset.univ : Finset (Fin n)))
  rw [show Finset.univ.filter q = Finset.univ.filter (¬ p ·) by ext; simp [h], Finset.card_fin]
    at *; omega
private lemma sigma_bijection_counts {f : Fin 10 → Fin 10} (hf : Function.Bijective f)
    (hom : ∀ j : Fin 4, 4 ≤ (f (omegaIdx j)).val) :
    (Finset.univ.filter (fun i ↦ (f (sigmaIdx i)).val < 4)).card = 4 ∧
      (Finset.univ.filter (fun i ↦ 4 ≤ (f (sigmaIdx i)).val)).card = 2 := by
  have htot := card_filter_val_lt_four hf; rw [card_filter_fin10_split] at htot
  have h0 : (Finset.univ.filter (fun j ↦ (f (omegaIdx j)).val < 4)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ by have := hom j; omega)
  exact ⟨by omega, by rw [card_filter_compl_eq _ _ (fun _ ↦ not_lt.symm)]; omega⟩

/-! ### Block decomposition of `L` and dark-cell counting on transversals -/
namespace HasOrder4Subsquare
/-- In `Ω`, every cell of `L` is coloured `white`. -/
theorem decompColour_omega {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (i j : Fin 4) : decompColour L (omegaIdx i) (omegaIdx j) = .white :=
  decompColour_eq_white_iff.mpr (hasOrder4Subsquare_iff.mp hL i j)
/-- In `Δ`, every cell of `L` takes a symbol in `{4, ..., 9}`. -/
theorem val_ge_four_delta {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (i : Fin 4) (j : Fin 6) : 4 ≤ (L (omegaIdx i) (sigmaIdx j)).val := by
  by_contra hlt; obtain ⟨j', hj'⟩ := hL.omegaSubsquare.row_surjective i ⟨_, Nat.lt_of_not_ge hlt⟩
  have heq : L (omegaIdx i) (omegaIdx j') = L (omegaIdx i) (sigmaIdx j) := by
    rw [← hL.whiteSym_omegaSubsquare_apply]; exact Fin.ext (by simpa using congrArg Fin.val hj')
  have hv : 6 + j'.val = j.val := congrArg Fin.val (L.row_injective _ heq); omega
/-- In `Δ`, every cell of `L` is coloured `light`. -/
theorem decompColour_delta {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (i : Fin 4) (j : Fin 6) : decompColour L (omegaIdx i) (sigmaIdx j) = .light :=
  decompColour_eq_light_iff.mpr ⟨hL.val_ge_four_delta i j, Or.inl (by simp)⟩
/-- In `Γ`, every cell of `L` takes a symbol in `{4, ..., 9}`. -/
theorem val_ge_four_gamma {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (i : Fin 6) (j : Fin 4) : 4 ≤ (L (sigmaIdx i) (omegaIdx j)).val :=
  val_ge_four_delta (L := L.transpose)
    (hasOrder4Subsquare_iff.mpr fun a b ↦ hasOrder4Subsquare_iff.mp hL b a) j i
/-- In `Γ`, every cell of `L` is coloured `light`. -/
theorem decompColour_gamma {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (i : Fin 6) (j : Fin 4) : decompColour L (sigmaIdx i) (omegaIdx j) = .light :=
  decompColour_eq_light_iff.mpr ⟨hL.val_ge_four_gamma i j, Or.inr (by simp)⟩
/-- Each row `sigmaIdx i` of `Σ` contains `4` `white` cells and `2` `dark` cells. -/
theorem sigma_row_counts {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L) (i : Fin 6) :
    (Finset.univ.filter (fun j ↦ decompColour L (sigmaIdx i) (sigmaIdx j) = .white)).card = 4 ∧
      (Finset.univ.filter
        (fun j ↦ decompColour L (sigmaIdx i) (sigmaIdx j) = .dark)).card = 2 := by
  obtain ⟨hw, hd⟩ := sigma_bijection_counts (L.row_bijective _) (hL.val_ge_four_gamma i)
  simpa [decompColour_eq_white_iff, decompColour_eq_dark_iff, i.isLt] using And.intro hw hd
/-- Each column `sigmaIdx j` of `Σ` (and of `L`) contains `4` `white` (in `Σ`) and `2` `dark`. -/
theorem sigma_col_counts {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L) (j : Fin 6) :
    (Finset.univ.filter (fun i ↦ decompColour L (sigmaIdx i) (sigmaIdx j) = .white)).card = 4 ∧
      (Finset.univ.filter (fun i ↦ decompColour L (sigmaIdx i) (sigmaIdx j) = .dark)).card = 2 ∧
      (Finset.univ.filter (fun r ↦ decompColour L r (sigmaIdx j) = .dark)).card = 2 := by
  obtain ⟨hw, hd⟩ := sigma_bijection_counts (L.col_bijective _) fun i ↦ hL.val_ge_four_delta i j
  have hd' : (Finset.univ.filter fun i ↦ decompColour L (sigmaIdx i) (sigmaIdx j) = .dark).card =
      2 := by simpa [decompColour_eq_dark_iff, j.isLt] using hd
  refine ⟨by simpa [decompColour_eq_white_iff] using hw, hd', ?_⟩
  rw [card_filter_fin10_split, hd', Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun i _ ↦ by simp [hL.decompColour_delta])]
end HasOrder4Subsquare
/-- For any `10 × 10` Latin square `L` with a `4 × 4` subsquare `Ω` and any transversal
`j ↦ (r j, j)` of `L`, if `k` entries of `(r j, j)` in `Ω` (columns `6..9`) are `white` and `d`
entries in `Σ` (columns `0..5`) are `dark`, then `Σ` contains `4 - k` `white` entries, `Ω` contains
`4 - k` `light` entries, `d + 2 * (4 - k) = 6`, `1 ≤ k`, and `d = 2 * k - 2`. -/
theorem lemma1_transversal_darkcount {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    {r : Fin 10 → Fin 10} (hr : Function.Bijective r)
    (hsym : Function.Bijective (fun j ↦ L (r j) j)) :
    let c j := decompColour L (r j) j
    let k := (Finset.univ.filter fun j ↦ c (omegaIdx j) = .white).card
    let d := (Finset.univ.filter fun j ↦ c (sigmaIdx j) = .dark).card
    (Finset.univ.filter fun j ↦ c (sigmaIdx j) = .white).card = 4 - k ∧
      (Finset.univ.filter fun j ↦ c (omegaIdx j) = .light).card = 4 - k ∧
      d + 2 * (4 - k) = 6 ∧ 1 ≤ k ∧ d = 2 * k - 2 := by
  intro c k d; have hk_le : k ≤ 4 := le_trans (Finset.card_le_univ _) (by decide)
  have hwt := card_filter_val_lt_four hsym
  simp_rw [← decompColour_eq_white_iff] at hwt; rw [card_filter_fin10_split] at hwt
  have hsw : (Finset.univ.filter fun j ↦ c (sigmaIdx j) = .white).card = 4 - k := by
    dsimp only [c, k] at *; omega
  have hol : (Finset.univ.filter fun j ↦ c (omegaIdx j) = .light).card = 4 - k :=
    card_filter_compl_eq _ _ fun j ↦ by
      simp [c, decompColour_eq_light_iff, decompColour_eq_white_iff]
  have hrt := card_filter_bijective hr (fun y : Fin 10 ↦ y.val < 6)
  rw [show (Finset.univ.filter (fun y : Fin 10 ↦ y.val < 6)).card = 6 by decide,
    card_filter_fin10_split] at hrt
  have hsr : (Finset.univ.filter fun j ↦ (r (sigmaIdx j)).val < 6).card = (4 - k) + d := by
    dsimp only [d]; rw [← hsw, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨a | b, hu⟩ := idxEq.surjective (r (sigmaIdx j)) <;> simp only [c, ← hu] <;>
      [by_cases h4 : (L (sigmaIdx a) (sigmaIdx j)).val < 4 <;>
        simp [decompColour_eq_white_iff, decompColour_eq_dark_iff, a.isLt, j.isLt, h4];
       simp [hL.decompColour_delta b j]]
  have hor : Finset.univ.filter (fun j ↦ (r (omegaIdx j)).val < 6) =
      Finset.univ.filter fun j ↦ c (omegaIdx j) = .light := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
    obtain ⟨a | b, hu⟩ := idxEq.surjective (r (omegaIdx j)) <;> rw [← hu] <;>
      [simp [a.isLt, hL.decompColour_gamma]; simp [hL.decompColour_omega]]
  rw [hsr, hor, hol] at hrt; exact ⟨hsw, hol, by omega, by omega, by omega⟩

/-- Equip a `10 × 10` Latin square `P` with `inducedMateColour P L`. -/
noncomputable def inducedColouredSquare (P L : LatinSquare (Fin 10)) : ColouredSquare :=
  ⟨P, inducedMateColour P L⟩
@[simp] lemma inducedColouredSquare_sq (P L : LatinSquare (Fin 10)) :
    (inducedColouredSquare P L).sq = P := by rfl
@[simp] lemma inducedColouredSquare_col (P L : LatinSquare (Fin 10)) :
    (inducedColouredSquare P L).col = inducedMateColour P L := by rfl
/-- When `L` has a `4 × 4` subsquare `Ω` and `(P, L)` is a TRP, each row `i` of
`inducedColouredSquare P L` with `k` `white` cells in `6..9` has `4 - k` `white` cells in `0..5`,
`4 - k` `light` cells in `6..9`, `rowDarkCount i + 2 * (4 - k) = 6`, `1 ≤ k`, and
`rowDarkCount i = 2 * k - 2`. -/
theorem lemma1_darkcount {P L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (hPL : P.toColLatinSquare.IsTRP L.toColLatinSquare) (i : Fin 10) :
    let Pc := inducedColouredSquare P L; let k := Pc.rowOmegaWhiteCount i
    (Finset.univ.filter (fun j ↦ Pc.col i (sigmaIdx j) = .white)).card = 4 - k ∧
      (Finset.univ.filter (fun j ↦ Pc.col i (omegaIdx j) = .light)).card = 4 - k ∧
      Pc.rowDarkCount i + 2 * (4 - k) = 6 ∧ 1 ≤ k ∧ Pc.rowDarkCount i = 2 * k - 2 := by
  have htr := (ColLatinSquare.isTRP_toColLatinSquare_iff_isTransversal_transpose.mp hPL) i
  rw [LatinSquare.isTransversal_iff] at htr
  simpa [ColouredSquare.rowOmegaWhiteCount_def, ColouredSquare.rowDarkCount_def] using
    lemma1_transversal_darkcount hL htr.1 (by simpa [L.apply_rdiv] using P.row_bijective i)
/-- Whenever `L` has a `4 × 4` subsquare and `(P, L)` is a TRP, every row `i` of
`inducedColouredSquare P L` has `rowOmegaWhiteCount i ≠ 0` (excluding pattern `p_0`). -/
theorem not_rowOmegaWhiteCount_eq_zero {P L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (hPL : P.toColLatinSquare.IsTRP L.toColLatinSquare) (i : Fin 10) :
    (inducedColouredSquare P L).rowOmegaWhiteCount i ≠ 0 := by
  have hk := (lemma1_darkcount hL hPL i).2.2.2.1; omega
/-- `inducedColouredSquare P L` satisfies `IsValidColouring` whenever `(P, L)` is a TRP. -/
theorem isValidColouring_inducedColouredSquare {P L : LatinSquare (Fin 10)}
    (hL : HasOrder4Subsquare L) (hPL : P.toColLatinSquare.IsTRP L.toColLatinSquare) :
    (inducedColouredSquare P L).IsValidColouring := by
  rw [ColouredSquare.isValidColouring_iff]
  refine ⟨fun i j ↦ by simp, fun i j ↦ by simp, fun j ↦ ?_,
    fun i ↦ (lemma1_darkcount hL hPL i).2.2.2⟩
  rw [ColouredSquare.colDarkCount_def]
  have hbij := (L.rdiv_bijective (sigmaIdx j)).comp (P.col_bijective (sigmaIdx j))
  simpa using (card_filter_bijective hbij (fun r ↦ decompColour L r (sigmaIdx j) = .dark)).trans
    (hL.sigma_col_counts j).2.2
/-- When `(P, L)` is a TRP, `P` is subsquare-consistent with `hL.omegaSubsquare`. -/
theorem isSquareSubsquareConsistentWith_of_isTRP {P L : LatinSquare (Fin 10)}
    (hL : HasOrder4Subsquare L) (hPL : P.toColLatinSquare.IsTRP L.toColLatinSquare) :
    IsSquareSubsquareConsistentWith P hL.omegaSubsquare := by
  rw [isSquareSubsquareConsistentWith_iff]; intro i r c₁ c₂ hc₁ hc₂
  rw [hL.whiteSym_omegaSubsquare_apply] at hc₁ hc₂
  exact omegaIdx_injective (hPL i (omegaIdx r) (omegaIdx c₁) (omegaIdx c₂) hc₁ hc₂)
/-- Mutual TRPs `(P, Q, L)` with `HasOrder4Subsquare L` induce a coloured TRP. -/
theorem isColouredTRP_inducedColouredSquare {P Q L : LatinSquare (Fin 10)}
    (hL : HasOrder4Subsquare L) (hPQ : P.toColLatinSquare.IsTRP Q.toColLatinSquare)
    (hPL : P.toColLatinSquare.IsTRP L.toColLatinSquare)
    (hQL : Q.toColLatinSquare.IsTRP L.toColLatinSquare) :
    IsColouredTRP (inducedColouredSquare P L) (inducedColouredSquare Q L) :=
  isColouredTRP_iff.mpr ⟨isValidColouring_inducedColouredSquare hL hPL,
    isValidColouring_inducedColouredSquare hL hQL, hPQ,
    areColourConsistent_iff.mpr fun _ _ _ h ↦ by simp_all⟩
/-- Mutual TRPs `(P, Q, L)` induce a coloured TRP and subsquare consistency with `Ω`. -/
theorem isColouredTRP_and_subsquareConsistentWith_inducedColouredSquare
    {P Q L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (hPQ : P.toColLatinSquare.IsTRP Q.toColLatinSquare)
    (hPL : P.toColLatinSquare.IsTRP L.toColLatinSquare)
    (hQL : Q.toColLatinSquare.IsTRP L.toColLatinSquare) :
    IsColouredTRP (inducedColouredSquare P L) (inducedColouredSquare Q L) ∧
      IsSubsquareConsistentWith P Q hL.omegaSubsquare :=
  ⟨isColouredTRP_inducedColouredSquare hL hPQ hPL hQL, isSubsquareConsistentWith_iff.mpr
    ⟨isSquareSubsquareConsistentWith_of_isTRP hL hPL,
      isSquareSubsquareConsistentWith_of_isTRP hL hQL⟩⟩

/-! ### Diophantine linear system and Myrvold's 7 types -/
/-- Number of rows of `P` of transversal form `p_{m+1}` (`m : Fin 4`). -/
def ColouredSquare.rowTypeCount (P : ColouredSquare) (m : Fin 4) : ℕ :=
  (Finset.univ.filter fun i ↦ P.rowOmegaWhiteCount i = m.val + 1).card
lemma ColouredSquare.rowTypeCount_def (P : ColouredSquare) (m : Fin 4) :
    P.rowTypeCount m = (Finset.univ.filter fun i ↦ P.rowOmegaWhiteCount i = m.val + 1).card :=
  by rfl
/-- For any `P.IsValidColouring`, `rowTypeCount` satisfies the Myrvold Diophantine system. -/
theorem ColouredSquare.IsValidColouring.diophantine_counts {P : ColouredSquare}
    (hP : P.IsValidColouring) :
    P.rowTypeCount 0 + P.rowTypeCount 1 + P.rowTypeCount 2 + P.rowTypeCount 3 = 10 ∧
      P.rowTypeCount 0 + 2 * P.rowTypeCount 1 + 3 * P.rowTypeCount 2 +
        4 * P.rowTypeCount 3 = 16 := by
  have hsum_rows : ∑ i : Fin 10, P.rowOmegaWhiteCount i = 16 := by
    simp_rw [ColouredSquare.rowOmegaWhiteCount_def, Finset.card_filter]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (by decide : ∑ _ : Fin 4, 4 = 16)
    rw [← Finset.card_filter]; simp_rw [(ColouredSquare.isValidColouring_iff.mp hP).1 _ _]
    exact card_filter_val_lt_four (P.sq.col_bijective _)
  simp only [rowTypeCount_def, Finset.card_filter, Fin.val_zero, Fin.val_one, Fin.isValue,
    Nat.succ_mul, Nat.zero_mul, zero_add, ← Finset.sum_add_distrib]
  refine ⟨(Finset.sum_congr rfl fun i _ ↦ ?_).trans (by decide : ∑ _ : Fin 10, 1 = 10),
    (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum_rows⟩ <;>
    (have := hP.rowOmegaWhiteCount_bounds i; split_ifs <;> omega)
private lemma typeCount_injective : Function.Injective MyrvoldType.typeCount := by
  intro mt₁ mt₂ h; have h0 := congrFun h 0; have h1 := congrFun h 1
  cases mt₁ <;> cases mt₂ <;>
    first | rfl | exact absurd h0 (by decide) | exact absurd h1 (by decide)
/-- Solutions to the Diophantine system correspond bijectively to the `7` Myrvold types. -/
theorem diophantine_iff_myrvoldType (c : Fin 4 → ℕ) :
    (c 0 + c 1 + c 2 + c 3 = 10 ∧ c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 = 16) ↔
      ∃! mt : MyrvoldType, c = mt.typeCount := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨mt, hmt, _⟩ ↦ by subst hmt; cases mt <;> decide⟩
  let mt : MyrvoldType :=
    if c 3 = 2 then .R else if c 3 = 1 then (if c 2 = 1 then .T else .V)
    else if c 2 = 3 then .S else if c 2 = 2 then .U else if c 2 = 1 then .W else .X
  have hmt : c = mt.typeCount := by
    dsimp [mt]; split_ifs <;>
      exact funext fun m ↦ by fin_cases m <;> simp [MyrvoldType.typeCount_def] <;> omega
  exact ⟨mt, hmt, fun _ h' ↦ typeCount_injective (h'.symm.trans hmt)⟩
/-- Every validly coloured square `P` conforms to a unique Myrvold type `mt : MyrvoldType`. -/
theorem existsUnique_hasMyrvoldType {P : ColouredSquare} (hP : P.IsValidColouring) :
    ∃! mt : MyrvoldType, P.HasMyrvoldType mt := by
  obtain ⟨mt, hmt, huniq⟩ := (diophantine_iff_myrvoldType P.rowTypeCount).mp hP.diophantine_counts
  refine ⟨mt, ColouredSquare.hasMyrvoldType_iff.mpr ⟨hP, fun m ↦ ?_⟩, fun mt' hmt' ↦
    huniq mt' (funext fun m ↦ by
      rw [P.rowTypeCount_def]; exact (ColouredSquare.hasMyrvoldType_iff.mp hmt').2 m)⟩
  rw [← P.rowTypeCount_def]; exact congrFun hmt m
/-- Every coloured TRP `(P, Q)` has a unique unordered Myrvold pair type `p : MyrvoldPairType`. -/
theorem IsColouredTRP.existsUnique_hasMyrvoldPairType {P Q : ColouredSquare}
    (hPQ : IsColouredTRP P Q) : ∃! p : MyrvoldPairType, HasMyrvoldPairType P Q p := by
  rw [isColouredTRP_iff] at hPQ; obtain ⟨mt₁, hmt₁, hu₁⟩ := existsUnique_hasMyrvoldType hPQ.1
  obtain ⟨mt₂, hmt₂, hu₂⟩ := existsUnique_hasMyrvoldType hPQ.2.1
  refine ⟨s(mt₁, mt₂), hasMyrvoldPairType_iff.mpr ⟨mt₁, mt₂, rfl, hmt₁, hmt₂⟩, fun p hp ↦ ?_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := hasMyrvoldPairType_iff.mp hp; rw [hu₁ a ha, hu₂ b hb]
/-- Total cardinality `28` of the unordered Myrvold pair type `MyrvoldPairType`. -/
@[simp] theorem card_myrvoldPairType : Fintype.card MyrvoldPairType = 28 := by decide
/-- Exactly `8` of the `28` unordered Myrvold pair types satisfy `IsSatisfiablePairType`. -/
theorem card_satisfiablePairTypes : (Finset.univ.filter IsSatisfiablePairType).card = 8 := by
  rw [show Finset.univ.filter IsSatisfiablePairType =
    {s(.S, .X), s(.U, .U), s(.U, .W), s(.U, .X), s(.V, .X), s(.W, .W), s(.W, .X), s(.X, .X)} by
    ext p; simp [isSatisfiablePairType_iff]]; decide
/-- Exactly `20` of the `28` unordered Myrvold pair types fail `IsSatisfiablePairType`. -/
theorem card_unsatisfiablePairTypes :
    (Finset.univ.filter (fun p ↦ ¬ IsSatisfiablePairType p)).card = 20 := by
  have h := Finset.card_filter_add_card_filter_not IsSatisfiablePairType (s := Finset.univ)
  rw [card_satisfiablePairTypes, Finset.card_univ, card_myrvoldPairType] at h; omega

/-! ### Symmetry group, action, and coloured TRP equivalence -/
private lemma isTRP_isotopicMap {α : Type*} {A B : LatinSquare α}
    (hAB : A.toColLatinSquare.IsTRP B.toColLatinSquare) (σRA σRB σC σS : Equiv.Perm α) :
    (A.isotopicMap σRA σC σS).toColLatinSquare.IsTRP
      (B.isotopicMap σRB σC σS).toColLatinSquare := fun i i' j j' hj hj' ↦ by
  simp only [LatinSquare.toColLatinSquare_apply, LatinSquare.isotopicMap_apply] at hj hj'
  exact σC.symm.injective (hAB _ _ _ _ (σS.injective hj) (σS.injective hj'))
/-- Symmetry group of order `(10!)^2 * (6!)^2 * (4!)^2` acting on pairs of coloured squares. -/
@[ext] structure SymmetryGroup : Type where
  /-- Row permutation of `P`. -/ rowP : Equiv.Perm (Fin 10)
  /-- Row permutation of `Q`. -/ rowQ : Equiv.Perm (Fin 10)
  /-- Simultaneous column permutation of `{0, ..., 5}`. -/ colSigma : Equiv.Perm (Fin 6)
  /-- Simultaneous column permutation of `{6, 7, 8, 9}`. -/ colOmega : Equiv.Perm (Fin 4)
  /-- Simultaneous symbol permutation of `{0, 1, 2, 3}`. -/ symWhite : Equiv.Perm (Fin 4)
  /-- Simultaneous symbol permutation of `{4, ..., 9}`. -/ symNonWhite : Equiv.Perm (Fin 6)
  deriving DecidableEq
/-- Group structure on `SymmetryGroup` via componentwise permutation multiplication. -/
instance instGroupSymmetryGroup : Group SymmetryGroup where
  one := ⟨1, 1, 1, 1, 1, 1⟩
  mul g h := ⟨g.1 * h.1, g.2 * h.2, g.3 * h.3, g.4 * h.4, g.5 * h.5, g.6 * h.6⟩
  inv g := ⟨g.1⁻¹, g.2⁻¹, g.3⁻¹, g.4⁻¹, g.5⁻¹, g.6⁻¹⟩
  mul_assoc _ _ _ := by ext1 <;> exact mul_assoc _ _ _
  one_mul _ := by ext1 <;> exact one_mul _
  mul_one _ := by ext1 <;> exact mul_one _
  inv_mul_cancel _ := by ext1 <;> exact inv_mul_cancel _
/-- Product equivalence witnessing the `6` independent permutation factors of `SymmetryGroup`. -/
def SymmetryGroup.equivProd : SymmetryGroup ≃ Equiv.Perm (Fin 10) × Equiv.Perm (Fin 10) ×
    Equiv.Perm (Fin 6) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 6) :=
  ⟨fun g ↦ (g.1, g.2, g.3, g.4, g.5, g.6),
    fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `Fintype` instance on `SymmetryGroup`. -/
instance instFintypeSymmetryGroup : Fintype SymmetryGroup :=
  Fintype.ofEquiv _ SymmetryGroup.equivProd.symm
/-- Exact cardinality `(10!)^2 * (6!)^2 * (4!)^2` of `SymmetryGroup`. -/
theorem card_symmetryGroup : Fintype.card SymmetryGroup =
    (Nat.factorial 10) ^ 2 * (Nat.factorial 6) ^ 2 * (Nat.factorial 4) ^ 2 := by
  rw [Fintype.card_congr SymmetryGroup.equivProd]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, pow_two]; ac_rfl

namespace SymmetryGroup
/-- Combined `Fin 10` column permutation induced by `(g.colSigma, g.colOmega)`. -/
def colPerm (g : SymmetryGroup) : Equiv.Perm (Fin 10) := idxEq.permCongr (g.3.sumCongr g.4)
/-- Combined `Fin 10` symbol permutation induced by `(g.symWhite, g.symNonWhite)`. -/
def symPerm (g : SymmetryGroup) : Equiv.Perm (Fin 10) := symEq.permCongr (g.5.sumCongr g.6)
@[simp] lemma colPerm_sigmaIdx (g : SymmetryGroup) (j : Fin 6) :
    g.colPerm (sigmaIdx j) = sigmaIdx (g.colSigma j) := by
  change (idxEq.permCongr (g.colSigma.sumCongr g.colOmega)) (sigmaIdx j) = _; simp [← idxEq_inl]
@[simp] lemma colPerm_omegaIdx (g : SymmetryGroup) (j : Fin 4) :
    g.colPerm (omegaIdx j) = omegaIdx (g.colOmega j) := by
  change (idxEq.permCongr (g.colSigma.sumCongr g.colOmega)) (omegaIdx j) = _; simp [← idxEq_inr]
@[simp] lemma symPerm_whiteSym (g : SymmetryGroup) (s : Fin 4) :
    g.symPerm (whiteSym s) = whiteSym (g.symWhite s) := by
  change (symEq.permCongr (g.symWhite.sumCongr g.symNonWhite)) (whiteSym s) = _
  simp [← symEq_inl]
@[simp] lemma symPerm_nonWhiteSym (g : SymmetryGroup) (s : Fin 6) :
    g.symPerm (nonWhiteSym s) = nonWhiteSym (g.symNonWhite s) := by
  change (symEq.permCongr (g.symWhite.sumCongr g.symNonWhite)) (nonWhiteSym s) = _
  simp [← symEq_inr]
@[simp] private lemma mk_colPerm_one (rP rQ sW sN) : (mk rP rQ 1 1 sW sN).colPerm = 1 :=
  Equiv.ext fun x ↦ by obtain ⟨s, rfl⟩ := idxEq.surjective x; rcases s <;> simp
@[simp] private lemma mk_symPerm_one (rP rQ cS cO) : (mk rP rQ cS cO 1 1).symPerm = 1 :=
  Equiv.ext fun x ↦ by obtain ⟨s, rfl⟩ := symEq.surjective x; rcases s <;> simp
private lemma colPerm_mul (g h : SymmetryGroup) : (g * h).colPerm = g.colPerm * h.colPerm :=
  Equiv.ext fun x ↦ by obtain ⟨s, rfl⟩ := idxEq.surjective x; rcases s <;> simp <;> rfl
private lemma symPerm_mul (g h : SymmetryGroup) : (g * h).symPerm = g.symPerm * h.symPerm :=
  Equiv.ext fun x ↦ by obtain ⟨s, rfl⟩ := symEq.surjective x; rcases s <;> simp <;> rfl
@[simp] lemma colPerm_symm_sigmaIdx (g : SymmetryGroup) (j : Fin 6) :
    g.colPerm.symm (sigmaIdx j) = sigmaIdx (g.colSigma.symm j) :=
  g.colPerm.symm_apply_eq.mpr (by simp)
@[simp] lemma colPerm_symm_omegaIdx (g : SymmetryGroup) (j : Fin 4) :
    g.colPerm.symm (omegaIdx j) = omegaIdx (g.colOmega.symm j) :=
  g.colPerm.symm_apply_eq.mpr (by simp)
@[simp] lemma symPerm_val_lt_four_iff (g : SymmetryGroup) (s : Fin 10) :
    (g.symPerm s).val < 4 ↔ s.val < 4 := by
  obtain ⟨a | b, rfl⟩ := symEq.surjective s <;> [simp [a.isLt, (g.symWhite a).isLt]; simp]
@[simp] lemma colPerm_val_lt_six_iff (g : SymmetryGroup) (c : Fin 10) :
    (g.colPerm c).val < 6 ↔ c.val < 6 := by
  obtain ⟨a | b, rfl⟩ := idxEq.surjective c <;> [simp [a.isLt, (g.colSigma a).isLt]; simp]
/-- Action of `g : SymmetryGroup` with row permutation `σR` on a single `ColouredSquare`. -/
def actSquare (g : SymmetryGroup) (σR : Equiv.Perm (Fin 10))
    (S : ColouredSquare) : ColouredSquare :=
  ⟨S.sq.isotopicMap σR g.colPerm g.symPerm, fun i j ↦ S.col (σR.symm i) (g.colPerm.symm j)⟩
@[simp] lemma actSquare_sq_apply (g : SymmetryGroup) (σR) (S : ColouredSquare) (i j : Fin 10) :
    (g.actSquare σR S).sq i j = g.symPerm (S.sq (σR.symm i) (g.colPerm.symm j)) := by rfl
@[simp] lemma actSquare_col (g : SymmetryGroup) (σR : Equiv.Perm (Fin 10)) (S : ColouredSquare)
    (i j : Fin 10) : (g.actSquare σR S).col i j = S.col (σR.symm i) (g.colPerm.symm j) := by rfl
@[simp] lemma actSquare_one (S : ColouredSquare) : (1 : SymmetryGroup).actSquare 1 S = S := by
  ext i j <;> simp [show (1 : SymmetryGroup).colPerm = 1 from mk_colPerm_one 1 1 1 1,
    show (1 : SymmetryGroup).symPerm = 1 from mk_symPerm_one 1 1 1 1]
lemma actSquare_mul (g h : SymmetryGroup) (σR₁ σR₂ : Equiv.Perm (Fin 10)) (S : ColouredSquare) :
    g.actSquare σR₁ (h.actSquare σR₂ S) = (g * h).actSquare (σR₁ * σR₂) S := by
  ext i j <;> simp only [actSquare_sq_apply, actSquare_col, colPerm_mul, symPerm_mul] <;> rfl
@[simp] lemma rowOmegaWhiteCount_actSquare (g : SymmetryGroup) (σR) (S : ColouredSquare) (i) :
    (g.actSquare σR S).rowOmegaWhiteCount i = S.rowOmegaWhiteCount (σR.symm i) := by
  simp only [ColouredSquare.rowOmegaWhiteCount_def, actSquare_col, colPerm_symm_omegaIdx]
  exact card_filter_bijective g.colOmega.symm.bijective
    (fun j ↦ S.col (σR.symm i) (omegaIdx j) = .white)
private lemma isValidColouring_actSquare_of {g : SymmetryGroup} {σR : Equiv.Perm (Fin 10)}
    {S : ColouredSquare} (hS : S.IsValidColouring) : (g.actSquare σR S).IsValidColouring := by
  rw [ColouredSquare.isValidColouring_iff] at hS ⊢; obtain ⟨hw, hnd, hcd, hrd⟩ := hS
  refine ⟨fun i j ↦ by simp [hw], fun i j ↦ by simp [hnd], fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [ColouredSquare.colDarkCount_def, actSquare_col, colPerm_symm_sigmaIdx]
    rw [card_filter_bijective σR.symm.bijective
      (fun i ↦ S.col i (sigmaIdx (g.colSigma.symm j)) = .dark), ← S.colDarkCount_def]; exact hcd _
  · simp only [ColouredSquare.rowDarkCount_def, actSquare_col, colPerm_symm_sigmaIdx,
      rowOmegaWhiteCount_actSquare]; rw [card_filter_bijective g.colSigma.symm.bijective
      (fun j ↦ S.col (σR.symm i) (sigmaIdx j) = .dark), ← S.rowDarkCount_def]; exact hrd _
/-- `SymmetryGroup.actSquare` preserves and reflects `ColouredSquare.IsValidColouring`. -/
theorem isValidColouring_actSquare_iff (g : SymmetryGroup) (σR : Equiv.Perm (Fin 10))
    (S : ColouredSquare) : (g.actSquare σR S).IsValidColouring ↔ S.IsValidColouring :=
  ⟨fun h ↦ by have h' := isValidColouring_actSquare_of (g := g⁻¹) (σR := σR⁻¹) h
              rwa [actSquare_mul, inv_mul_cancel, inv_mul_cancel, actSquare_one] at h',
    isValidColouring_actSquare_of⟩
/-- `SymmetryGroup.actSquare` preserves and reflects `ColouredSquare.HasMyrvoldType`. -/
theorem hasMyrvoldType_actSquare_iff (g : SymmetryGroup) (σR : Equiv.Perm (Fin 10))
    (S : ColouredSquare) (mt : MyrvoldType) :
    (g.actSquare σR S).HasMyrvoldType mt ↔ S.HasMyrvoldType mt := by
  rw [ColouredSquare.hasMyrvoldType_iff, ColouredSquare.hasMyrvoldType_iff,
    g.isValidColouring_actSquare_iff σR S]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_; simp_rw [rowOmegaWhiteCount_actSquare]
  rw [card_filter_bijective σR.symm.bijective (fun i ↦ S.rowOmegaWhiteCount i = m.val + 1)]
end SymmetryGroup
/-- Group action of `SymmetryGroup` on `ColouredSquare × ColouredSquare`. -/
instance instMulActionSymmetryGroup :
    MulAction SymmetryGroup (ColouredSquare × ColouredSquare) where
  smul g pq := (g.actSquare g.rowP pq.1, g.actSquare g.rowQ pq.2)
  one_smul pq := Prod.ext (SymmetryGroup.actSquare_one pq.1) (SymmetryGroup.actSquare_one pq.2)
  mul_smul g h pq := Prod.ext (SymmetryGroup.actSquare_mul g h g.rowP h.rowP pq.1).symm
    (SymmetryGroup.actSquare_mul g h g.rowQ h.rowQ pq.2).symm
@[simp] lemma SymmetryGroup.smul_fst (g : SymmetryGroup) (pq : ColouredSquare × ColouredSquare) :
    (g • pq).1 = g.actSquare g.rowP pq.1 := by rfl
@[simp] lemma SymmetryGroup.smul_snd (g : SymmetryGroup) (pq : ColouredSquare × ColouredSquare) :
    (g • pq).2 = g.actSquare g.rowQ pq.2 := by rfl
private lemma isColouredTRP_smul_of {P Q : ColouredSquare} (hPQ : IsColouredTRP P Q)
    (g : SymmetryGroup) : IsColouredTRP (g • (P, Q)).1 (g • (P, Q)).2 := by
  rw [isColouredTRP_iff] at hPQ ⊢; obtain ⟨hP, hQ, htrp, hcons⟩ := hPQ
  refine ⟨(g.isValidColouring_actSquare_iff g.rowP P).mpr hP,
    (g.isValidColouring_actSquare_iff g.rowQ Q).mpr hQ,
    isTRP_isotopicMap htrp g.rowP g.rowQ g.colPerm g.symPerm, areColourConsistent_iff.mpr ?_⟩
  intro i i' j heq; simp only [SymmetryGroup.smul_fst, SymmetryGroup.smul_snd,
    SymmetryGroup.actSquare_sq_apply, SymmetryGroup.actSquare_col,
    SymmetryGroup.colPerm_symm_sigmaIdx] at heq ⊢
  exact areColourConsistent_iff.mp hcons _ _ _ (g.symPerm.injective heq)
/-- The action of `SymmetryGroup` preserves and reflects `IsColouredTRP`. -/
theorem SymmetryGroup.isColouredTRP_smul_iff (g : SymmetryGroup) (P Q : ColouredSquare) :
    IsColouredTRP (g • (P, Q)).1 (g • (P, Q)).2 ↔ IsColouredTRP P Q :=
  ⟨fun h ↦ by have h' := isColouredTRP_smul_of h g⁻¹; rwa [inv_smul_smul] at h',
    fun h ↦ isColouredTRP_smul_of h g⟩
/-- The action of `SymmetryGroup` preserves and reflects `HasMyrvoldPairType`. -/
theorem SymmetryGroup.hasMyrvoldPairType_smul_iff (g : SymmetryGroup) (P Q : ColouredSquare)
    (p : MyrvoldPairType) :
    HasMyrvoldPairType (g • (P, Q)).1 (g • (P, Q)).2 p ↔ HasMyrvoldPairType P Q p := by
  simp only [hasMyrvoldPairType_iff, smul_fst, smul_snd,
    g.hasMyrvoldType_actSquare_iff g.rowP P, g.hasMyrvoldType_actSquare_iff g.rowQ Q]
/-- Equivalence of coloured square pairs `(P₁, Q₁)` and `(P₂, Q₂)` under the action of
`SymmetryGroup`. -/
def ColouredTRPEquiv (P₁ Q₁ P₂ Q₂ : ColouredSquare) : Prop :=
  ∃ g : SymmetryGroup, g • (P₁, Q₁) = (P₂, Q₂)
@[simp] lemma colouredTRPEquiv_iff {P₁ Q₁ P₂ Q₂ : ColouredSquare} :
    ColouredTRPEquiv P₁ Q₁ P₂ Q₂ ↔ ∃ g : SymmetryGroup, g • (P₁, Q₁) = (P₂, Q₂) := by rfl
/-- Reflexivity of `ColouredTRPEquiv`. -/
theorem ColouredTRPEquiv.refl (P Q : ColouredSquare) : ColouredTRPEquiv P Q P Q :=
  ⟨1, one_smul _ _⟩
/-- Symmetry of `ColouredTRPEquiv`. -/
theorem ColouredTRPEquiv.symm {P₁ Q₁ P₂ Q₂ : ColouredSquare} (h : ColouredTRPEquiv P₁ Q₁ P₂ Q₂) :
    ColouredTRPEquiv P₂ Q₂ P₁ Q₁ := let ⟨g, hg⟩ := h; ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
/-- Transitivity of `ColouredTRPEquiv`. -/
theorem ColouredTRPEquiv.trans {P₁ Q₁ P₂ Q₂ P₃ Q₃ : ColouredSquare}
    (h₁₂ : ColouredTRPEquiv P₁ Q₁ P₂ Q₂) (h₂₃ : ColouredTRPEquiv P₂ Q₂ P₃ Q₃) :
    ColouredTRPEquiv P₁ Q₁ P₃ Q₃ :=
  let ⟨g₁, hg₁⟩ := h₁₂; let ⟨g₂, hg₂⟩ := h₂₃; ⟨g₂ * g₁, by rw [mul_smul, hg₁, hg₂]⟩
/-- `ColouredTRPEquiv` is an equivalence relation on `ColouredSquare × ColouredSquare`. -/
theorem equivalence_colouredTRPEquiv :
    Equivalence (fun a b : ColouredSquare × ColouredSquare ↦ ColouredTRPEquiv a.1 a.2 b.1 b.2) :=
  ⟨fun pq ↦ ColouredTRPEquiv.refl pq.1 pq.2, ColouredTRPEquiv.symm, ColouredTRPEquiv.trans⟩

/-! ### Order-4 anchored isotopy representatives and normal-form reduction -/
/-- Third `0`-reduced Latin square `LatinSquare.order4Reduced 2` of order `4`. -/
def omega3 : LatinSquare (Fin 4) := LatinSquare.order4Reduced 2
lemma omega3_def : omega3 = LatinSquare.order4Reduced 2 := by rfl
/-- Fourth `0`-reduced Latin square `LatinSquare.order4Reduced 3` of order `4`. -/
def omega4 : LatinSquare (Fin 4) := LatinSquare.order4Reduced 3
lemma omega4_def : omega4 = LatinSquare.order4Reduced 3 := by rfl
/-- Diagonal conjugation by `Equiv.swap 1 2` transforms `omega3` (`Ω₃`) into `omega1` (`Ω₁`). -/
theorem conjIsotopism_omega3 : omega3.conjIsotopism (.swap 1 2) = omega1 :=
  LatinSquare.conjIsotopism_order4Reduced_two
/-- Diagonal conjugation by `Equiv.swap 2 3` transforms `omega4` (`Ω₄`) into `omega1` (`Ω₁`). -/
theorem conjIsotopism_omega4 : omega4.conjIsotopism (.swap 2 3) = omega1 :=
  LatinSquare.conjIsotopism_order4Reduced_three
/-- Every `Ω : LatinSquare (Fin 4)` is isotopic to `omega1` or `omega2` via permutations fixing
column `0` and symbol `0` (in both explicit `isotopicMap` and bundled `Isotopism` forms). -/
theorem lemma6_order4_isotopic_fixing_zero (Ω : LatinSquare (Fin 4)) :
    (∃ σR σC σS : Equiv.Perm (Fin 4), σC 0 = 0 ∧ σS 0 = 0 ∧
        (Ω.isotopicMap σR σC σS = omega1 ∨ Ω.isotopicMap σR σC σS = omega2)) ∧
      ((∃ φ : LatinSquare.Isotopism Ω omega1, φ.colEquiv 0 = 0 ∧ φ.symEquiv 0 = 0) ∨
        ∃ φ : LatinSquare.Isotopism Ω omega2, φ.colEquiv 0 = 0 ∧ φ.symEquiv 0 = 0) := by
  obtain ⟨k, σR, σC, σS, hC, hS, hm⟩ := LatinSquare.exists_isotopicMap_order4Rep_fixing_zero Ω
  obtain ⟨k', φ, hφC, hφS⟩ := LatinSquare.exists_isotopism_order4Rep_fixing_zero Ω
  exact ⟨⟨σR, σC, σS, hC, hS, by fin_cases k <;> [exact Or.inl hm; exact Or.inr hm]⟩,
    by fin_cases k' <;> [exact Or.inl ⟨φ, hφC, hφS⟩; exact Or.inr ⟨φ, hφC, hφS⟩]⟩
private lemma isSquareSubsquareConsistentWith_actSquare {S : LatinSquare (Fin 10)}
    {Ω : LatinSquare (Fin 4)} (h : IsSquareSubsquareConsistentWith S Ω)
    (g : SymmetryGroup) (σRS : Equiv.Perm (Fin 10)) (σRΩ : Equiv.Perm (Fin 4)) :
    IsSquareSubsquareConsistentWith (S.isotopicMap σRS g.colPerm g.symPerm)
      (Ω.isotopicMap σRΩ g.colOmega g.symWhite) := by
  rw [isSquareSubsquareConsistentWith_iff] at h ⊢; intro i r c₁ c₂ hc₁ hc₂
  simp only [LatinSquare.isotopicMap_apply, SymmetryGroup.colPerm_symm_omegaIdx,
    ← g.symPerm_whiteSym] at hc₁ hc₂
  exact g.colOmega.symm.injective (h _ _ _ _ (g.symPerm.injective hc₁) (g.symPerm.injective hc₂))
private lemma symPerm_eq_self_of_lt_four {g : SymmetryGroup} (hw : g.symWhite = 1) {s : Fin 10}
    (hs : s.val < 4) : g.symPerm s = s := by
  obtain ⟨a | b, rfl⟩ := symEq.surjective s <;> [simp [hw]; simp at hs]
private lemma sigma_white_card_eq_three {S : ColouredSquare} (hS : S.IsValidColouring)
    {i : Fin 10} (hk : S.rowOmegaWhiteCount i = 1) :
    (Finset.univ.filter (fun j : Fin 6 ↦ (S.sq i (sigmaIdx j)).val < 4)).card = 3 := by
  have h := card_filter_val_lt_four (S.sq.row_bijective i); rw [card_filter_fin10_split] at h
  simp_rw [← (ColouredSquare.isValidColouring_iff.mp hS).1 i (omegaIdx _),
    ← ColouredSquare.rowOmegaWhiteCount_def, hk] at h; omega
private lemma sort_zero_eq_zero {n : ℕ} {α : Type*} [LinearOrder α] {f : Fin (n + 1) → α}
    (hf : Function.Injective f) (hmin : ∀ i, f 0 ≤ f i) : Tuple.sort f 0 = 0 := by
  have hle := Tuple.monotone_sort f (Fin.zero_le ((Tuple.sort f).symm 0))
  rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at hle
  exact hf (le_antisymm hle (hmin _))
private lemma initialRowColour_sigmaIdx (j : Fin 6) :
    initialRowColour (sigmaIdx j) = if j.val < 3 then .white else .light := by
  fin_cases j <;> decide
private lemma initialRowColour_omegaIdx (j : Fin 4) :
    initialRowColour (omegaIdx j) = if j = 0 then .white else .light := by fin_cases j <;> decide
private lemma cellColour_eq_ite {c : CellColour} {p : Prop} [Decidable p]
    (hnd : c ≠ .dark) (hw : c = .white ↔ p) : c = if p then .white else .light := by
  by_cases hp : p <;> cases c <;> simp_all
private lemma eq_initialRow_of_entries {r : Fin 10 → Fin 10} (hr : Function.Injective r)
    (h0 : r 0 = 0) (h1 : (r 1).val < 4) (h2 : (r 2).val < 4) (h6 : (r 6).val < 4)
    (h12 : r 1 < r 2) (hl : ∀ u : Fin 6, r (![3, 4, 5, 7, 8, 9] u) = nonWhiteSym u) :
    r = initialRow1 ∨ r = initialRow2 ∨ r = initialRow3 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 4, r 1 = whiteSym a := ⟨⟨_, h1⟩, Fin.ext rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 4, r 2 = whiteSym b := ⟨⟨_, h2⟩, Fin.ext rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, r 6 = whiteSym c := ⟨⟨_, h6⟩, Fin.ext rfl⟩
  have hr_eq : r = ![0, whiteSym a, whiteSym b, 4, 5, 6, whiteSym c, 7, 8, 9] := funext fun j ↦ by
    have := hl 0; have := hl 1; have := hl 2; have := hl 3; have := hl 4; have := hl 5
    fin_cases j <;> assumption
  have hne : r 1 ≠ 0 ∧ r 6 ≠ 0 ∧ r 1 ≠ r 6 ∧ r 2 ≠ r 6 := ⟨h0 ▸ hr.ne (by decide),
    h0 ▸ hr.ne (by decide), hr.ne (by decide), hr.ne (by decide)⟩
  rw [hr_eq]; simp only [ha, hb, hc] at hne h12; revert hne h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma step1_to_3 {P : ColouredSquare} (hP : P.IsValidColouring)
    (Ω : LatinSquare (Fin 4)) : ∃ (g : SymmetryGroup) (σRΩ : Equiv.Perm (Fin 4)),
      (g.actSquare g.rowP P).sq 0 (sigmaIdx 0) = whiteSym 0 ∧
      (∀ j : Fin 4, (g.actSquare g.rowP P).col 0 (omegaIdx j) = .white ↔ j = 0) ∧
      (Ω.isotopicMap σRΩ g.colOmega g.symWhite = omega1 ∨
        Ω.isotopicMap σRΩ g.colOmega g.symWhite = omega2) := by
  obtain ⟨mt, hmt, -⟩ := existsUnique_hasMyrvoldType hP
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp (show 0 < P.rowTypeCount 0 by
    rw [P.rowTypeCount_def, (ColouredSquare.hasMyrvoldType_iff.mp hmt).2 0]; cases mt <;> decide)
  have hk₀ : P.rowOmegaWhiteCount i₀ = 1 := (Finset.mem_filter.mp hi₀_mem).2
  obtain ⟨jω, hjω_eq⟩ := Finset.card_eq_one.mp (ColouredSquare.rowOmegaWhiteCount_def P i₀ ▸ hk₀)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [sigma_white_card_eq_three hP hk₀]; decide)
  let s₀ : Fin 4 := ⟨(P.sq i₀ (sigmaIdx j₀)).val, (Finset.mem_filter.mp hj₀).2⟩
  let g₂ : SymmetryGroup := ⟨.swap i₀ 0, 1, .swap j₀ 0, .swap jω 0, .swap s₀ 0, 1⟩
  obtain ⟨⟨σR₃, σC₃, σS₃, hC0, hS0, hΩ₃⟩, -⟩ :=
    lemma6_order4_isotopic_fixing_zero (Ω.isotopicMap 1 g₂.colOmega g₂.symWhite)
  let g₃ : SymmetryGroup := ⟨1, 1, 1, σC₃, σS₃, 1⟩
  have hs₀ : P.sq i₀ (sigmaIdx j₀) = whiteSym s₀ := Fin.ext rfl
  have hjω_iff (x : Fin 4) : P.col i₀ (omegaIdx x) = .white ↔ x = jω := by
    simpa using Finset.ext_iff.mp hjω_eq x
  refine ⟨g₃ * g₂, σR₃ * 1, ?_, fun j ↦ ?_, by rwa [LatinSquare.isotopicMap_isotopicMap] at hΩ₃⟩
  · rw [show (g₃ * g₂).rowP = 1 * g₂.rowP from rfl, ← g₃.actSquare_mul]; simp [g₃, g₂, hs₀, hS0]
  · rw [show (g₃ * g₂).rowP = 1 * g₂.rowP from rfl, ← g₃.actSquare_mul]
    simp only [SymmetryGroup.actSquare_col, SymmetryGroup.colPerm_symm_omegaIdx, perm_one_symm,
      Equiv.Perm.coe_one, id_eq, g₃, g₂, Equiv.symm_swap, Equiv.swap_apply_right, hjω_iff]
    rw [← Equiv.symm_swap, Equiv.symm_apply_eq, Equiv.swap_apply_left, Equiv.symm_apply_eq, hC0]
private lemma step4_to_5 {P₃ : ColouredSquare} (hP₃ : P₃.IsValidColouring)
    (h00₃ : P₃.sq 0 (sigmaIdx 0) = whiteSym 0)
    (hω₃ : ∀ j : Fin 4, P₃.col 0 (omegaIdx j) = .white ↔ j = 0) :
    ∃ g : SymmetryGroup, g.rowP = 1 ∧ g.colOmega = 1 ∧ g.symWhite = 1 ∧
      (g.actSquare 1 P₃).col 0 = initialRowColour ∧ ((g.actSquare 1 P₃).sq 0 = initialRow1 ∨
        (g.actSquare 1 P₃).sq 0 = initialRow2 ∨ (g.actSquare 1 P₃).sq 0 = initialRow3) := by
  have hk₃ : P₃.rowOmegaWhiteCount 0 = 1 := by
    rw [P₃.rowOmegaWhiteCount_def]; simp_rw [hω₃]; decide
  let f : Fin 6 → Fin 10 := fun j ↦ P₃.sq 0 (sigmaIdx j); let τ := Tuple.sort f
  have hf_inj : Function.Injective f := fun a b h ↦ sigmaIdx_injective (P₃.sq.row_injective 0 h)
  have hstrict := (Tuple.monotone_sort f).strictMono_of_injective (hf_inj.comp τ.injective)
  have hτ0 : τ 0 = 0 := sort_zero_eq_zero hf_inj fun j ↦ by
    dsimp [f]; rw [h00₃]; exact Fin.zero_le _
  have hτ_lt4 (j : Fin 6) : (f (τ j)).val < 4 ↔ j.val < 3 := by
    have hle3 (x : Fin 10) : x ≤ 3 ↔ x.val < 4 := by omega
    have hcard : (Finset.univ.filter (fun x ↦ (f ∘ τ) x ≤ 3)).card = 3 := by
      simpa [Function.comp_apply, hle3] using (card_filter_bijective τ.bijective
        (fun x ↦ (f x).val < 4)).trans (sigma_white_card_eq_three hP₃ hk₃)
    have hiff := Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := (3 : Fin 10))
      (Tuple.monotone_sort f); rw [hcard, Function.comp_apply, hle3] at hiff; exact hiff.symm
  let g₄ : SymmetryGroup := ⟨1, 1, τ.symm, 1, 1, 1⟩; let P₄ := g₄.actSquare 1 P₃
  have hP₄ : P₄.IsValidColouring := (g₄.isValidColouring_actSquare_iff 1 P₃).mpr hP₃
  have hcol₄ : P₄.col 0 = initialRowColour := funext fun x ↦ by
    have hd₄ : P₄.rowDarkCount 0 = 0 := by
      have := (ColouredSquare.isValidColouring_iff.mp hP₄).2.2.2 0; simp [P₄, hk₃] at this; omega
    rw [ColouredSquare.rowDarkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd₄
    obtain ⟨j | j, rfl⟩ := idxEq.surjective x <;> simp only [idxEq_inl, idxEq_inr,
      initialRowColour_sigmaIdx, initialRowColour_omegaIdx]
    · exact cellColour_eq_ite (hd₄ (Finset.mem_univ j))
        (((ColouredSquare.isValidColouring_iff.mp hP₄).1 0 _).trans
          (by simpa [P₄, g₄, f] using hτ_lt4 j))
    · exact cellColour_eq_ite ((ColouredSquare.isValidColouring_iff.mp hP₄).2.1 0 _)
        (by simpa [P₄, g₄] using hω₃ j)
  have hw₄ (j : Fin 10) : (P₄.sq 0 j).val < 4 ↔ initialRowColour j = .white := by
    rw [← hcol₄]; exact ((ColouredSquare.isValidColouring_iff.mp hP₄).1 0 j).symm
  let lp : Fin 6 → Fin 10 := ![3, 4, 5, 7, 8, 9]
  have hge4 (u : Fin 6) : 4 ≤ (P₄.sq 0 (lp u)).val := Nat.le_of_not_lt fun h ↦ by
    have hw := (hw₄ (lp u)).mp h; fin_cases u <;> exact absurd hw (by decide)
  let φ : Fin 6 → Fin 6 := fun u ↦ ⟨(P₄.sq 0 (lp u)).val - 4, by have := hge4 u; omega⟩
  have hφ_eq (u : Fin 6) : P₄.sq 0 (lp u) = nonWhiteSym (φ u) :=
    Fin.ext (by simp [φ]; have := hge4 u; omega)
  have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp fun a b hab ↦
    (by decide : Function.Injective lp) (P₄.sq.row_injective 0
      ((hφ_eq a).trans ((congrArg nonWhiteSym hab).trans (hφ_eq b).symm)))
  let g₅ : SymmetryGroup := ⟨1, 1, 1, 1, 1, (Equiv.ofBijective φ hφ_bij).symm⟩
  let P₅ := g₅.actSquare 1 P₄
  have hw_fix (j : Fin 10) (hj : initialRowColour j = .white) : P₅.sq 0 j = P₄.sq 0 j := by
    simpa [P₅, g₅] using symPerm_eq_self_of_lt_four rfl ((hw₄ j).mpr hj)
  have h00₄ : P₄.sq 0 (sigmaIdx 0) = whiteSym 0 := by simpa [P₄, g₄, f, hτ0] using h00₃
  have hlt₄ : P₄.sq 0 (sigmaIdx 1) < P₄.sq 0 (sigmaIdx 2) := by
    simpa [P₄, g₄, f] using hstrict (by decide : (1 : Fin 6) < 2)
  have hmul : (g₅ * g₄).actSquare 1 P₃ = P₅ := (g₅.actSquare_mul g₄ 1 1 P₃).symm
  refine ⟨g₅ * g₄, rfl, one_mul 1, one_mul 1, ?_, ?_⟩ <;> rw [hmul]
  · ext j; simp [P₅, g₅, hcol₄]
  · exact eq_initialRow_of_entries (P₅.sq.row_injective 0) ((hw_fix 0 rfl).trans h00₄)
      (hw_fix 1 rfl ▸ (hw₄ 1).mpr rfl) (hw_fix 2 rfl ▸ (hw₄ 2).mpr rfl)
      (hw_fix 6 rfl ▸ (hw₄ 6).mpr rfl) (by rwa [hw_fix 1 rfl, hw_fix 2 rfl])
      (fun u ↦ by simp [P₅, g₅, lp, hφ_eq u])
private def rKey (S : ColouredSquare) (i : Fin 10) := toLex (S.rowOmegaWhiteCount i, S.sq i 0)
private lemma rKey_inj (S : ColouredSquare) : Function.Injective (rKey S) :=
  fun _ _ h ↦ S.sq.col_injective 0 (congrArg (fun x ↦ (ofLex x).2) h)
private lemma isRowsSorted_mk_sort (rP rQ : Equiv.Perm (Fin 10)) (S : ColouredSquare) :
    ((SymmetryGroup.mk rP rQ 1 1 1 1).actSquare (Tuple.sort (rKey S)).symm S).IsRowsSorted := by
  let τ := Tuple.sort (rKey S); let S' := (SymmetryGroup.mk rP rQ 1 1 1 1).actSquare τ.symm S
  have hkey (i : Fin 10) : rKey S' i = rKey S (τ i) := by simp [rKey, S']
  have hmono : Monotone (rKey S') := fun i i' hle ↦ by
    rw [hkey i, hkey i']; exact Tuple.monotone_sort (rKey S) hle
  have hstrict : StrictMono (rKey S') := hmono.strictMono_of_injective fun i i' h ↦
    τ.injective (rKey_inj S ((hkey i).symm.trans (h.trans (hkey i'))))
  change S'.IsRowsSorted; rw [ColouredSquare.isRowsSorted_iff]
  refine ⟨fun i i' hle ↦ ?_, fun i i' hlt _ ↦ ?_⟩
  · rcases Prod.Lex.toLex_le_toLex.mp (hmono hle) with hlt' | ⟨heq', _⟩ <;> omega
  · rw [row_lex_lt_iff_col_zero_lt S'.sq (ne_of_lt hlt)]
    rcases Prod.Lex.toLex_lt_toLex.mp (hstrict hlt) with _ | ⟨_, hc⟩ <;> [omega; exact hc]
private lemma exists_symmetryGroup_normalForm_and_omega {P Q : ColouredSquare}
    (hPQ : IsColouredTRP P Q) (Ω : LatinSquare (Fin 4)) :
    ∃ (g : SymmetryGroup) (σRΩ : Equiv.Perm (Fin 4)),
      IsInNormalForm (g • (P, Q)).1 (g • (P, Q)).2 ∧
        (Ω.isotopicMap σRΩ g.colOmega g.symWhite = omega1 ∨
          Ω.isotopicMap σRΩ g.colOmega g.symWhite = omega2) := by
  have hP : P.IsValidColouring := (isColouredTRP_iff.mp hPQ).1
  obtain ⟨g₁₃, σRΩ, h00₃, hω₃, hΩ₃⟩ := step1_to_3 hP Ω
  obtain ⟨g₄₅, hrP, hco₄₅, hsw₄₅, hcol₅, hrow₅⟩ :=
    step4_to_5 ((g₁₃.isValidColouring_actSquare_iff g₁₃.rowP P).mpr hP) h00₃ hω₃
  let g₁₅ := g₄₅ * g₁₃; let P₅ := g₁₅.actSquare g₁₅.rowP P; let Q₅ := g₁₅.actSquare g₁₅.rowQ Q
  have hP₅_eq : P₅ = g₄₅.actSquare 1 (g₁₃.actSquare g₁₃.rowP P) := by
    dsimp [P₅, g₁₅]; rw [show (g₄₅ * g₁₃).rowP = 1 * g₁₃.rowP from congrArg (· * _) hrP,
      ← g₄₅.actSquare_mul]
  rw [← hP₅_eq] at hcol₅ hrow₅
  have hP₅ : P₅.IsValidColouring := (g₁₅.isValidColouring_actSquare_iff g₁₅.rowP P).mpr hP
  let τP := Tuple.sort (rKey P₅); let τQ := Tuple.sort (rKey Q₅)
  have hτP0 : τP 0 = 0 := sort_zero_eq_zero (rKey_inj P₅) fun i ↦ by
    have hk0 : P₅.rowOmegaWhiteCount 0 = 1 := by
      rw [ColouredSquare.rowOmegaWhiteCount_def]; simp_rw [hcol₅]; decide
    have h00₅ : P₅.sq 0 0 = 0 := by rcases hrow₅ with h | h | h <;> rw [h] <;> rfl
    rw [rKey, rKey, hk0, h00₅, Prod.Lex.toLex_le_toLex]
    rcases lt_or_eq_of_le ((ColouredSquare.isValidColouring_iff.mp hP₅).2.2.2 i).1 with
      hlt | heq <;> [exact Or.inl hlt; exact Or.inr ⟨heq, Fin.zero_le _⟩]
  let g₆ : SymmetryGroup := ⟨τP.symm, τQ.symm, 1, 1, 1, 1⟩
  have ⟨hco, hsw⟩ : (g₆ * g₁₅).colOmega = g₁₃.colOmega ∧ (g₆ * g₁₅).symWhite = g₁₃.symWhite :=
    ⟨by change 1 * (g₄₅.colOmega * _) = _; simp [hco₄₅],
      by change 1 * (g₄₅.symWhite * _) = _; simp [hsw₄₅]⟩
  refine ⟨g₆ * g₁₅, σRΩ, ?_, by rwa [hco, hsw]⟩; rw [mul_smul, isInNormalForm_iff]
  refine ⟨isRowsSorted_mk_sort τP.symm τQ.symm P₅,
    isRowsSorted_mk_sort τP.symm τQ.symm Q₅, ?_, ?_⟩
  · change (g₆.actSquare g₆.rowP P₅).col 0 = initialRowColour; ext j; simp [g₆, hτP0, hcol₅]
  · rwa [show (g₆ • (g₁₅ • (P, Q))).1.sq 0 = P₅.sq 0 from
      funext fun j ↦ by change (g₆.actSquare g₆.rowP P₅).sq 0 j = _; simp [g₆, hτP0]]

/-- Given mutual TRPs `(P, Q, L)` of `10 × 10` Latin squares with `HasOrder4Subsquare L`, there
exists `g : SymmetryGroup` and row permutation `σRL : Equiv.Perm (Fin 10)` transforming `(P, Q)`
to normal form while transforming `L` to a `10 × 10` Latin square `L'` whose `4 × 4` lower-right
subsquare is `omega1` or `omega2` and preserving the induced colourings and mutual TRPs. -/
theorem theorem2_normalForm_with_L {P Q L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L)
    (hPQ : P.toColLatinSquare.IsTRP Q.toColLatinSquare)
    (hPL : P.toColLatinSquare.IsTRP L.toColLatinSquare)
    (hQL : Q.toColLatinSquare.IsTRP L.toColLatinSquare) :
    ∃ (g : SymmetryGroup) (σRL : Equiv.Perm (Fin 10)),
      let L' := L.isotopicMap σRL g.colPerm g.symPerm
      let pq := g • (inducedColouredSquare P L, inducedColouredSquare Q L)
      ∃ hL' : HasOrder4Subsquare L',
        ColouredTRPEquiv (inducedColouredSquare P L) (inducedColouredSquare Q L) pq.1 pq.2 ∧
          IsInNormalForm pq.1 pq.2 ∧
          pq.1 = inducedColouredSquare pq.1.sq L' ∧ pq.2 = inducedColouredSquare pq.2.sq L' ∧
          pq.1.sq.toColLatinSquare.IsTRP pq.2.sq.toColLatinSquare ∧
          pq.1.sq.toColLatinSquare.IsTRP L'.toColLatinSquare ∧
          pq.2.sq.toColLatinSquare.IsTRP L'.toColLatinSquare ∧
          (hL'.omegaSubsquare = omega1 ∨ hL'.omegaSubsquare = omega2) := by
  obtain ⟨g, σRΩ, hnf, hΩ⟩ := exists_symmetryGroup_normalForm_and_omega
    (isColouredTRP_inducedColouredSquare hL hPQ hPL hQL) hL.omegaSubsquare
  let σRL := (SymmetryGroup.mk 1 1 1 σRΩ 1 1).colPerm
  let L' := L.isotopicMap σRL g.colPerm g.symPerm
  have hL' : HasOrder4Subsquare L' := hasOrder4Subsquare_iff.mpr fun i j ↦ by
    simpa [L', σRL, LatinSquare.isotopicMap_apply] using
      hasOrder4Subsquare_iff.mp hL (σRΩ.symm i) (g.colOmega.symm j)
  have hsub : hL'.omegaSubsquare = hL.omegaSubsquare.isotopicMap σRΩ g.colOmega g.symWhite := by
    apply LatinSquare.ext; intro i j; apply whiteSym_injective
    simp only [L', σRL, hL'.whiteSym_omegaSubsquare_apply, LatinSquare.isotopicMap_apply,
      SymmetryGroup.colPerm_symm_omegaIdx]
    rw [← hL.whiteSym_omegaSubsquare_apply, g.symPerm_whiteSym]
  have hind (S : LatinSquare (Fin 10)) (σRS : Equiv.Perm (Fin 10)) :
      g.actSquare σRS (inducedColouredSquare S L) =
        inducedColouredSquare (S.isotopicMap σRS g.colPerm g.symPerm) L' := by
    ext i j; · rfl
    simp only [SymmetryGroup.actSquare_col, inducedColouredSquare_col, inducedMateColour_apply]
    have hrdiv : L'.rdiv ((S.isotopicMap σRS g.colPerm g.symPerm) i j) j =
        σRL (L.rdiv (S (σRS.symm i) (g.colPerm.symm j)) (g.colPerm.symm j)) :=
      LatinSquare.rdiv_eq_iff.mpr (by simp [L', LatinSquare.isotopicMap_apply])
    rw [hrdiv, decompColour_def, decompColour_def]
    simp [L', σRL, (g.colPerm_val_lt_six_iff (g.colPerm.symm j)).symm]
  exact ⟨g, σRL, hL', ⟨g, rfl⟩, hnf, hind P g.rowP, hind Q g.rowQ,
    isTRP_isotopicMap hPQ g.rowP g.rowQ g.colPerm g.symPerm,
    isTRP_isotopicMap hPL g.rowP σRL g.colPerm g.symPerm,
    isTRP_isotopicMap hQL g.rowQ σRL g.colPerm g.symPerm, hsub ▸ hΩ⟩

/-- Every coloured TRP `(P, Q)` is equivalent under `SymmetryGroup` to a coloured TRP `(P', Q')`
in normal form, preserving all Myrvold types. -/
theorem exists_colouredTRPEquiv_normalForm {P Q : ColouredSquare} (hPQ : IsColouredTRP P Q) :
    ∃ P' Q' : ColouredSquare, ColouredTRPEquiv P Q P' Q' ∧ IsColouredTRP P' Q' ∧
      IsInNormalForm P' Q' ∧ (∀ mt, P'.HasMyrvoldType mt ↔ P.HasMyrvoldType mt) ∧
      ∀ mt, Q'.HasMyrvoldType mt ↔ Q.HasMyrvoldType mt := by
  obtain ⟨g, -, hnf, -⟩ := exists_symmetryGroup_normalForm_and_omega hPQ omega1
  exact ⟨(g • (P, Q)).1, (g • (P, Q)).2, ⟨g, rfl⟩, (g.isColouredTRP_smul_iff P Q).mpr hPQ, hnf,
    fun mt ↦ g.hasMyrvoldType_actSquare_iff g.rowP P mt,
    fun mt ↦ g.hasMyrvoldType_actSquare_iff g.rowQ Q mt⟩
/-- Every coloured TRP `(P, Q)` satisfying `IsSubsquareConsistentWith P.sq Q.sq Ω` for an
arbitrary order-`4` Latin square `Ω` is equivalent under `SymmetryGroup` to a normal-form coloured
TRP `(P', Q')` satisfying `IsSubsquareConsistent P'.sq Q'.sq`, preserving all Myrvold types. -/
theorem exists_colouredTRPEquiv_normalForm_of_subsquareConsistentWith {P Q : ColouredSquare}
    {Ω : LatinSquare (Fin 4)} (hPQ : IsColouredTRP P Q)
    (hΩ : IsSubsquareConsistentWith P.sq Q.sq Ω) :
    ∃ P' Q' : ColouredSquare, ColouredTRPEquiv P Q P' Q' ∧ IsColouredTRP P' Q' ∧
      IsInNormalForm P' Q' ∧ IsSubsquareConsistent P'.sq Q'.sq ∧
      (∀ mt, P'.HasMyrvoldType mt ↔ P.HasMyrvoldType mt) ∧
      ∀ mt, Q'.HasMyrvoldType mt ↔ Q.HasMyrvoldType mt := by
  obtain ⟨g, σRΩ, hnf, hΩ_rep⟩ := exists_symmetryGroup_normalForm_and_omega hPQ Ω
  have hc := isSubsquareConsistentWith_iff.mpr
    ⟨isSquareSubsquareConsistentWith_actSquare (isSubsquareConsistentWith_iff.mp hΩ).1 g g.rowP
      σRΩ, isSquareSubsquareConsistentWith_actSquare (isSubsquareConsistentWith_iff.mp hΩ).2 g
      g.rowQ σRΩ⟩
  exact ⟨(g • (P, Q)).1, (g • (P, Q)).2, ⟨g, rfl⟩, (g.isColouredTRP_smul_iff P Q).mpr hPQ, hnf,
    isSubsquareConsistent_iff.mpr (hΩ_rep.elim (fun h ↦ .inl (h ▸ hc)) (fun h ↦ .inr (h ▸ hc))),
    fun mt ↦ g.hasMyrvoldType_actSquare_iff g.rowP P mt,
    fun mt ↦ g.hasMyrvoldType_actSquare_iff g.rowQ Q mt⟩
/-- Every coloured TRP `(P, Q)` satisfying `IsSubsquareConsistent P.sq Q.sq` is equivalent under
`SymmetryGroup` to a normal-form, subsquare-consistent coloured TRP `(P', Q')`, preserving all
Myrvold types. -/
theorem exists_colouredTRPEquiv_normalForm_subsquareConsistent {P Q : ColouredSquare}
    (hPQ : IsColouredTRP P Q) (hsub : IsSubsquareConsistent P.sq Q.sq) :
    ∃ P' Q' : ColouredSquare, ColouredTRPEquiv P Q P' Q' ∧ IsColouredTRP P' Q' ∧
      IsInNormalForm P' Q' ∧ IsSubsquareConsistent P'.sq Q'.sq ∧
      (∀ mt, P'.HasMyrvoldType mt ↔ P.HasMyrvoldType mt) ∧
      ∀ mt, Q'.HasMyrvoldType mt ↔ Q.HasMyrvoldType mt :=
  (isSubsquareConsistent_iff.mp hsub).elim
    (exists_colouredTRPEquiv_normalForm_of_subsquareConsistentWith hPQ)
    (exists_colouredTRPEquiv_normalForm_of_subsquareConsistentWith hPQ)

attribute [nolint defsWithUnderscore]
  SymmetryGroup.actSquare SymmetryGroup.colOmega ColouredSquare.rowTypeCount SymmetryGroup.symPerm
  SymmetryGroup.symWhite inducedColouredSquare SymmetryGroup.rowQ instDecidableEqSymmetryGroup
  SymmetryGroup.colSigma SymmetryGroup.equivProd ColouredTRPEquiv instFintypeSymmetryGroup omega4
  SymmetryGroup.rowP instDecidableEqSymmetryGroup.decEq instGroupSymmetryGroup
  instMulActionSymmetryGroup omega3 SymmetryGroup.symNonWhite SymmetryGroup.colPerm

end Papers.arxiv_2503_10504
