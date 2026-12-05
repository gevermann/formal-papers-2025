module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Inversion

/-!
# GBPR Diagrams, Tunnel Hook Coverings, and Bijection with Permutations

Formalization of the second half of Section 2 (GBPR diagrams, Procedure `A:THC`, `Th:THC_and_Perms`,
`delta-and-permutation`, `lem:dom-lem-thc`, `lem: perm-id-iff-shape-is-content`, and
`fig:THC permutation`) and the Lehmer code lemma (Appendix A) of `arXiv:2511.18156v1`, using
0-based coordinates `(i, j) : ℕ × ℕ` and 0-based diagonal `diag0 i j := (i : ℤ) - (j : ℤ)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18156

open Finset

/-! ### GBPR Diagrams, Boundary Cells, and Terminal Cells -/

/-- The four colors of cells in a GBPR diagram $D_{a/\nu}$. -/
inductive GBPRColor | grey | blue | red | purple deriving DecidableEq, Repr

/-- Color of cell `(i, j)` (0-based) in the GBPR diagram $D_{a/\nu}$. -/
def gbprColor {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) : GBPRColor :=
  if j < ν i then .grey
  else if 0 < a i ∧ (ν i : ℤ) ≤ a i then (if (j : ℤ) < a i then .blue else .purple)
  else (if (j : ℤ) < 2 * (ν i : ℤ) - a i then .red else .purple)

theorem gbprColor_def {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) :
    gbprColor a ν i j = if j < ν i then .grey
      else if 0 < a i ∧ (ν i : ℤ) ≤ a i then (if (j : ℤ) < a i then .blue else .purple)
      else (if (j : ℤ) < 2 * (ν i : ℤ) - a i then .red else .purple) := rfl

@[simp] theorem gbprColor_eq_grey_iff {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ)
    (i : Fin ℓ) (j : ℕ) : gbprColor a ν i j = .grey ↔ j < ν i := by
  rw [gbprColor_def]; split_ifs <;> simp_all

/-- The 0-based diagonal $(i : \mathbb{Z}) - (j : \mathbb{Z})$ of cell `(i, j)`. -/
def diag0 (i j : ℕ) : ℤ := (i : ℤ) - (j : ℤ)
theorem diag0_def (i j : ℕ) : diag0 i j = (i : ℤ) - (j : ℤ) := rfl

/-- Cell `(i, j)` is adjacent to a grey cell (including the implicit left wall at `-1`). -/
def isAdjacentToGrey {ℓ : ℕ} (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) : Prop :=
  j = 0 ∨ ∃ i' : Fin ℓ, ((i' : ℤ) - (i : ℤ)).natAbs ≤ 1 ∧
    ∃ j' : Fin (ν i'), ((j'.1 : ℤ) - (j : ℤ)).natAbs ≤ 1

instance {ℓ : ℕ} (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) :
    Decidable (isAdjacentToGrey ν i j) := inferInstanceAs (Decidable (j = 0 ∨ _))

/-- A boundary cell of $D_{a/\nu}$ is a non-grey cell adjacent to at least one grey cell. -/
def isBoundaryCell {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) : Prop :=
  gbprColor a ν i j ≠ .grey ∧ isAdjacentToGrey ν i j

instance {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) :
    Decidable (isBoundaryCell a ν i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- A terminal cell of $D_{a/\nu}$ is a boundary cell whose immediate left neighbor is grey
(or which lies on the left border `j = 0`). -/
def isTerminalCell {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) : Prop :=
  isBoundaryCell a ν i j ∧ (j = 0 ∨ gbprColor a ν i (j - 1) = .grey)

instance {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) (j : ℕ) :
    Decidable (isTerminalCell a ν i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- Every cell `(i, j)` is terminal in $D_{a/\nu}$ if and only if `j = ν i`. -/
@[simp] theorem isTerminalCell_iff {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ)
    (i : Fin ℓ) (j : ℕ) : isTerminalCell a ν i j ↔ j = ν i := by
  rw [isTerminalCell, isBoundaryCell, ne_eq, gbprColor_eq_grey_iff, not_lt]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | hlt; · omega
    rw [gbprColor_eq_grey_iff] at hlt; omega
  · subst h; by_cases h0 : ν i = 0
    · exact ⟨⟨le_rfl, Or.inl h0⟩, Or.inl h0⟩
    · exact ⟨⟨le_rfl, Or.inr ⟨i, by simp, ⟨ν i - 1, by omega⟩, by dsimp; omega⟩⟩,
        Or.inr (by rw [gbprColor_eq_grey_iff]; omega)⟩

/-- Characterization of boundary cells in row `i > r` when `ν` is antitone on `[r, ℓ)`. -/
theorem isBoundaryCell_iff_of_antitone {ℓ : ℕ} (a : Fin ℓ → ℤ) {ν : Fin ℓ → ℕ} {r : ℕ}
    (hanti : ∀ u v : Fin ℓ, r ≤ u.1 → u ≤ v → ν v ≤ ν u)
    {i : Fin ℓ} (hri : r < i.1) (j : ℕ) :
    isBoundaryCell a ν i j ↔ ν i ≤ j ∧ j ≤ ν ⟨i.1 - 1, by omega⟩ := by
  rw [isBoundaryCell, ne_eq, gbprColor_eq_grey_iff, not_lt, isAdjacentToGrey]
  refine ⟨?_, fun ⟨hge, hle⟩ ↦ ?_⟩
  · rintro ⟨hge, rfl | ⟨i', _, j', _⟩⟩; · exact ⟨hge, Nat.zero_le _⟩
    exact ⟨hge, (by have := j'.2; omega : j ≤ ν i').trans
      (hanti ⟨i.1 - 1, by omega⟩ i' (by dsimp; omega) (Nat.sub_le_of_le_add (by omega)))⟩
  · by_cases hj0 : j = 0; · exact ⟨hge, Or.inl hj0⟩
    exact ⟨hge, Or.inr ⟨⟨i.1 - 1, by omega⟩, by simp; omega, ⟨j - 1, by omega⟩, by simp; omega⟩⟩

/-! ### Tunnel Hook Cells and Procedure `A:THC` -/

/-- Cells in starting row `r` of $\mathfrak{h}(r, \tau_r)$: all blue/red cells in row `r`,
or the single purple cell `(r, ν r)` if there are none. -/
def rowCellsInStartRow {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) : Finset (ℕ × ℕ) :=
  if a r = (ν r : ℤ) then {(r.1, ν r)}
  else (Finset.range (a r - (ν r : ℤ)).natAbs).image fun k ↦ (r.1, ν r + k)

/-- All boundary cells of $D_{a/\nu}$ in row `i`. -/
def boundaryRowCells {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Finset.univ.sup ν + 1)).filter (fun j ↦ isBoundaryCell a ν i j)).image (i.1, ·)

/-- Cells of the tunnel hook $\mathfrak{h}(r, \tau_r)$ starting in row `r` and ending in row `p`. -/
def tunnelHookCells {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) (p : ℕ) :
    Finset (ℕ × ℕ) :=
  rowCellsInStartRow a ν r ∪
    ((Finset.univ.filter fun i : Fin ℓ ↦ r.1 < i.1 ∧ i.1 ≤ p).biUnion (boundaryRowCells a ν))

/-- Contribution $\Delta_r = |\mathfrak{h}(r, \tau_r)| - 2\rho_r - \psi_r$ of step `r`. -/
def stepDelta {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) (p : ℕ) : ℤ :=
  let redCount := ((rowCellsInStartRow a ν r).filter fun c ↦ gbprColor a ν r c.2 = .red).card
  let purpCount := ((rowCellsInStartRow a ν r).filter fun c ↦ gbprColor a ν r c.2 = .purple).card
  ((tunnelHookCells a ν r p).card : ℤ) - 2 * (redCount : ℤ) - (purpCount : ℤ)

/-- Sign $(-1)^{p_r - r}$ of the $r$-th tunnel hook. -/
def stepSgn {ℓ : ℕ} (r : Fin ℓ) (p : ℕ) : ℤˣ := (-1 : ℤˣ) ^ (p - r.1)

/-- Updated grey profile $\nu^{(r)}_i = \nu^{(r-1)}_i + \eta^{(r)}_i$. -/
def nextNu {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) (p : ℕ) : Fin ℓ → ℕ :=
  fun i ↦ ν i + ((tunnelHookCells a ν r p).filter fun c ↦ c.1 = i.1).card

private lemma mem_rowCellsInStartRow_fst {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ)
    (r : Fin ℓ) {c : ℕ × ℕ} (hc : c ∈ rowCellsInStartRow a ν r) : c.1 = r.1 := by
  rw [rowCellsInStartRow] at hc; split_ifs at hc
  · rw [Finset.mem_singleton] at hc; rw [hc]
  · rcases Finset.mem_image.mp hc with ⟨_, _, rfl⟩; rfl

private lemma mem_boundaryRowCells_iff {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ)
    (c : ℕ × ℕ) : c ∈ boundaryRowCells a ν i ↔ c.1 = i.1 ∧ isBoundaryCell a ν i c.2 := by
  rw [boundaryRowCells, Finset.mem_image]
  refine ⟨fun ⟨_, hj, h⟩ ↦ ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2 ▸
    (mem_filter.mp hj).2⟩, fun ⟨hc1, hbc⟩ ↦ ⟨c.2, mem_filter.mpr ⟨mem_range.mpr ?_, hbc⟩,
      Prod.ext hc1.symm rfl⟩⟩
  rcases hbc with ⟨_, hc0 | ⟨i', _, j', _⟩⟩; · rw [hc0]; omega
  have := j'.2; have := le_sup (f := ν) (mem_univ i'); omega

private lemma card_boundaryRowCells_of_antitone {ℓ : ℕ} (a : Fin ℓ → ℤ) {ν : Fin ℓ → ℕ}
    {r : ℕ} (hanti : ∀ u v : Fin ℓ, r ≤ u.1 → u ≤ v → ν v ≤ ν u) {i : Fin ℓ} (hri : r < i.1) :
    (boundaryRowCells a ν i).card = ν ⟨i.1 - 1, by omega⟩ - ν i + 1 := by
  have heq : boundaryRowCells a ν i = (Icc (ν i) (ν ⟨i.1 - 1, by omega⟩)).image (i.1, ·) := by
    ext ⟨x, y⟩; rw [mem_boundaryRowCells_iff, mem_image, isBoundaryCell_iff_of_antitone a hanti hri]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨y, mem_Icc.mpr hy, Prod.ext hx.symm rfl⟩,
      fun ⟨_, hj, h⟩ ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, mem_Icc.mp hj⟩⟩
  rw [heq, card_image_of_injective _ (Prod.mk_right_injective i.1), Nat.card_Icc]
  have := hanti ⟨i.1 - 1, by omega⟩ i (by dsimp; omega) (Nat.sub_le _ 1); omega

private lemma filter_tunnelHookCells_eq_boundary {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ)
    (r : Fin ℓ) (p : ℕ) {i : Fin ℓ} (hri : r.1 < i.1) (hip : i.1 ≤ p) :
    (tunnelHookCells a ν r p).filter (fun c ↦ c.1 = i.1) = boundaryRowCells a ν i := by
  ext c; simp only [tunnelHookCells, mem_filter, mem_union, mem_biUnion, mem_univ, true_and]
  refine ⟨fun ⟨hc, hci⟩ ↦ ?_,
    fun hc ↦ ⟨Or.inr ⟨i, ⟨hri, hip⟩, hc⟩, (mem_boundaryRowCells_iff a ν i c).mp hc |>.1⟩⟩
  rcases hc with hc | ⟨u, _, hcu⟩; · have := mem_rowCellsInStartRow_fst a ν r hc; omega
  exact (Fin.ext (hci ▸ (mem_boundaryRowCells_iff a ν u c).mp hcu |>.1).symm : u = i) ▸ hcu

private lemma filter_tunnelHookCells_eq_empty {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ)
    (r : Fin ℓ) {p : ℕ} (hrp : r.1 ≤ p) {i : Fin ℓ} (hgt : p < i.1) :
    (tunnelHookCells a ν r p).filter (fun c ↦ c.1 = i.1) = ∅ := by
  ext c; simp only [tunnelHookCells, mem_filter, mem_union, mem_biUnion, mem_univ, true_and,
    notMem_empty, iff_false, not_and]
  rintro (hc | ⟨u, _, hcu⟩) hci; · have := mem_rowCellsInStartRow_fst a ν r hc; omega
  have := (mem_boundaryRowCells_iff a ν u c).mp hcu |>.1; omega

private lemma card_tunnelHookCells {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) (p : ℕ) :
    (tunnelHookCells a ν r p).card = (rowCellsInStartRow a ν r).card +
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ r.1 < i.1 ∧ i.1 ≤ p),
        (boundaryRowCells a ν i).card := by
  rw [tunnelHookCells, card_union_of_disjoint, card_biUnion]
  · intro u _ v _ huv; rw [Function.onFun, disjoint_left]; intro c hcu hcv
    rw [mem_boundaryRowCells_iff] at hcu hcv; exact huv (Fin.ext (hcu.1.symm.trans hcv.1))
  · rw [disjoint_left]; intro c hc hbi; rcases mem_biUnion.mp hbi with ⟨i, hi, hci⟩
    have := mem_rowCellsInStartRow_fst a ν r hc; have := (mem_boundaryRowCells_iff a ν i c).mp hci
    have := (mem_filter.mp hi).2.1; omega

private lemma startRow_delta_contribution {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) :
    ((rowCellsInStartRow a ν r).card : ℤ) -
        2 * (((rowCellsInStartRow a ν r).filter fun c ↦ gbprColor a ν r c.2 = .red).card : ℤ) -
        (((rowCellsInStartRow a ν r).filter fun c ↦ gbprColor a ν r c.2 = .purple).card : ℤ) =
      a r - (ν r : ℤ) := by
  rw [rowCellsInStartRow]; split_ifs with heq
  · have hp : gbprColor a ν r (ν r) = .purple := by
      rw [gbprColor_def, heq]; split_ifs <;> first | rfl | omega
    rw [filter_singleton, filter_singleton, hp]; simp [heq]
  · set S := (Finset.range (a r - (ν r : ℤ)).natAbs).image fun k ↦ (r.1, ν r + k)
    have hcard : S.card = (a r - (ν r : ℤ)).natAbs := by
      rw [card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel (Prod.mk.inj h).2), card_range]
    have hcol : ∀ c ∈ S, gbprColor a ν r c.2 = if a r < (ν r : ℤ) then .red else .blue := by
      rintro _ hxy; rcases mem_image.mp hxy with ⟨_, hk, rfl⟩
      rw [mem_range] at hk; rw [gbprColor_def]; split_ifs <;> first | rfl | omega
    have hp : S.filter (fun c ↦ gbprColor a ν r c.2 = .purple) = ∅ :=
      filter_eq_empty_iff.mpr fun c hc ↦ by rw [hcol c hc]; split_ifs <;> decide
    by_cases hlt : a r < (ν r : ℤ)
    · rw [filter_eq_self.mpr fun c hc ↦ by simp [hcol c hc, hlt], hp, card_empty, hcard]; omega
    · rw [filter_eq_empty_iff.mpr fun c hc ↦ by simp [hcol c hc, hlt], hp, card_empty, hcard]; omega

private lemma stepDelta_eq_telescoping {ℓ : ℕ} (a : Fin ℓ → ℤ) {ν : Fin ℓ → ℕ} {r : Fin ℓ}
    (hanti : ∀ u v : Fin ℓ, r.1 ≤ u.1 → u ≤ v → ν v ≤ ν u) {p : ℕ} (hrp : r.1 ≤ p)
    (hp : p < ℓ) : stepDelta a ν r p = a r + diag0 p (ν ⟨p, hp⟩) - (r.1 : ℤ) := by
  have hb : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ r.1 < i.1 ∧ i.1 ≤ p),
      ((boundaryRowCells a ν i).card : ℤ) =
        (ν r : ℤ) - (ν ⟨p, hp⟩ : ℤ) + ((p : ℤ) - (r.1 : ℤ)) := by
    induction p, hrp using Nat.le_induction with
    | base => rw [filter_eq_empty_iff.mpr (fun _ _ ↦ by omega), sum_empty, Fin.eta]; ring
    | succ p hrp ih =>
      have hsplit : Finset.univ.filter (fun i : Fin ℓ ↦ r.1 < i.1 ∧ i.1 ≤ p + 1) =
          insert ⟨p + 1, hp⟩ (Finset.univ.filter fun i : Fin ℓ ↦ r.1 < i.1 ∧ i.1 ≤ p) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hle := hanti ⟨p, by omega⟩ ⟨p + 1, hp⟩ (by dsimp; omega) (Nat.le_succ p)
      rw [hsplit, sum_insert (by simp), ih (by omega), card_boundaryRowCells_of_antitone a
          hanti (by dsimp; omega), show (⟨(p + 1) - 1, by omega⟩ : Fin ℓ) = ⟨p, by omega⟩ from rfl,
        Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  rw [stepDelta, card_tunnelHookCells, Nat.cast_add, Nat.cast_sum, hb, diag0_def]
  linarith [startRow_delta_contribution a ν r]

/-! ### Tunnel Hook Coverings, Invariants, and Bijection with Permutations -/

/-- Sequence of grey row-length profiles $\nu^{(0)}, \dots, \nu^{(\ell)}$ in `A:THC`. -/
def nuSeq {ℓ : ℕ} (a : Fin ℓ → ℤ) (termRow : Fin ℓ → ℕ) : ℕ → Fin ℓ → ℕ
  | 0 => fun _ ↦ 0
  | r + 1 =>
    if hr : r < ℓ then nextNu a (nuSeq a termRow r) ⟨r, hr⟩ (termRow ⟨r, hr⟩)
    else nuSeq a termRow r

/-- A tunnel hook covering (THC) of integer sequence shape `a : Fin ℓ → ℤ`. -/
@[ext]
structure TunnelHookCovering {ℓ : ℕ} (a : Fin ℓ → ℤ) where
  /-- The 0-based terminal row $p_r$ of the $r$-th tunnel hook $\mathfrak{h}(r, \tau_r)$. -/
  termRow : Fin ℓ → ℕ
  /-- Each tunnel hook ends in a row at or below its starting row. -/
  row_le_termRow : ∀ r : Fin ℓ, r.1 ≤ termRow r
  /-- Each terminal row is strictly below $\ell$. -/
  termRow_lt : ∀ r : Fin ℓ, termRow r < ℓ
  /-- At step $r$, $(p_r, \nu^{(r)}_{p_r})$ is a terminal cell of $D_{a/\nu^{(r)}}$. -/
  terminal_spec : ∀ r : Fin ℓ,
    isTerminalCell a (nuSeq a termRow r.1) ⟨termRow r, termRow_lt r⟩
      (nuSeq a termRow r.1 ⟨termRow r, termRow_lt r⟩)

instance {ℓ : ℕ} (a : Fin ℓ → ℤ) : DecidableEq (TunnelHookCovering a) :=
  fun T₁ T₂ ↦ decidable_of_iff (∀ r : Fin ℓ, T₁.termRow r = T₂.termRow r)
    ⟨fun h ↦ TunnelHookCovering.ext (funext h), fun h r ↦ congrArg (fun T ↦ T.termRow r) h⟩

/-- A tunnel hook covering of strong composition shape `β : List ℕ+`. -/
abbrev THC (β : List ℕ+) : Type := TunnelHookCovering (fun i : Fin β.length ↦ (β[i].val : ℤ))

private def diagAt {ℓ : ℕ} (a : Fin ℓ → ℤ) (termRow : Fin ℓ → ℕ) (k : ℕ) (u : Fin ℓ) : ℤ :=
  diag0 u.1 (nuSeq a termRow k u)

private def diagFinset {ℓ : ℕ} (a : Fin ℓ → ℤ) (termRow : Fin ℓ → ℕ) (k : ℕ) : Finset ℤ :=
  (Finset.univ.filter fun u : Fin ℓ ↦ k ≤ u.1).image (diagAt a termRow k)

private lemma diagAt_injOn {ℓ : ℕ} (a : Fin ℓ → ℤ) (termRow : Fin ℓ → ℕ) {k : ℕ}
    (hmono : ∀ u v : Fin ℓ, k ≤ u.1 → u < v → diagAt a termRow k u < diagAt a termRow k v)
    {S : Set (Fin ℓ)} (hS : ∀ u ∈ S, k ≤ u.1) : Set.InjOn (diagAt a termRow k) S :=
  fun u hu v hv h ↦ by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd h (hmono u v (hS u hu) hlt).ne
    · rfl
    · exact absurd h.symm (hmono v u (hS v hv) hgt).ne

private lemma antitone_of_strictMono_diagAt {ℓ : ℕ} (a : Fin ℓ → ℤ) (termRow : Fin ℓ → ℕ) {k : ℕ}
    (hmono : ∀ u v : Fin ℓ, k ≤ u.1 → u < v → diagAt a termRow k u < diagAt a termRow k v) :
    ∀ u v : Fin ℓ, k ≤ u.1 → u ≤ v → nuSeq a termRow k v ≤ nuSeq a termRow k u := by
  intro u v hku huv
  suffices ∀ m, u.1 ≤ m → ∀ hm : m < ℓ, nuSeq a termRow k ⟨m, hm⟩ ≤ nuSeq a termRow k u from
    this v.1 huv v.2
  intro m hum; induction m, hum using Nat.le_induction with
  | base => intro _; exact (congrArg (nuSeq a termRow k) (Fin.ext rfl)).le
  | succ m hum ih =>
    intro hm1; have hlt := hmono ⟨m, by omega⟩ ⟨m + 1, hm1⟩ (by dsimp; omega) (Nat.lt_succ_self m)
    simp only [diagAt, diag0_def] at hlt; have := ih (by omega); omega

private lemma diagAt_invariant {ℓ : ℕ} (a : Fin ℓ → ℤ) (termRow : Fin ℓ → ℕ)
    (hge : ∀ r : Fin ℓ, r.1 ≤ termRow r) (hlt : ∀ r : Fin ℓ, termRow r < ℓ) :
    ∀ k : ℕ, ∀ hk : k ≤ ℓ,
      (∀ u v : Fin ℓ, k ≤ u.1 → u < v → diagAt a termRow k u < diagAt a termRow k v) ∧
      (∀ u : Fin ℓ, k ≤ u.1 → 0 ≤ diagAt a termRow k u ∧ diagAt a termRow k u < ℓ) ∧
      (∀ r : ℕ, ∀ hr : r < k, diagFinset a termRow (r + 1) = (diagFinset a termRow r).erase
        (diagAt a termRow r ⟨termRow ⟨r, hr.trans_le hk⟩, hlt _⟩)) := by
  intro k; induction k with
  | zero =>
    intro _; refine ⟨fun _ _ _ huv ↦ ?_, fun u _ ↦ ?_, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    · simp only [diagAt, nuSeq, diag0_def]; exact Int.ofNat_lt.mpr huv
    · simp only [diagAt, nuSeq, diag0_def]; exact ⟨Int.natCast_nonneg u.1, Int.ofNat_lt.mpr u.2⟩
  | succ k ih =>
    intro hkℓ; rcases ih (by omega) with ⟨hmono_k, hmem_k, her_k⟩
    have hanti_k := antitone_of_strictMono_diagAt a termRow hmono_k
    let r : Fin ℓ := ⟨k, hkℓ⟩; let p : ℕ := termRow r
    have hrp : k ≤ p := hge r; have hplt : p < ℓ := hlt r
    have hstep_diag : ∀ u : Fin ℓ, k + 1 ≤ u.1 → diagAt a termRow (k + 1) u =
        if u.1 ≤ p then diagAt a termRow k ⟨u.1 - 1, by omega⟩ else diagAt a termRow k u := by
      intro u hku
      have hnu : nuSeq a termRow (k + 1) u = nextNu a (nuSeq a termRow k) r p u := by
        simp only [nuSeq, show k < ℓ by omega, ↓reduceDIte]; rfl
      by_cases hup : u.1 ≤ p
      · have hle := hanti_k ⟨u.1 - 1, by omega⟩ u (by dsimp; omega) (Nat.sub_le _ 1)
        rw [diagAt, diagAt, hnu, nextNu, filter_tunnelHookCells_eq_boundary a _ r p
          (by dsimp [r]; omega) hup, card_boundaryRowCells_of_antitone a hanti_k (by omega),
          diag0_def, diag0_def]; simp only [hup, ↓reduceIte]; omega
      · rw [diagAt, diagAt, hnu, nextNu, filter_tunnelHookCells_eq_empty a _ r hrp
          (Nat.lt_of_not_le hup), card_empty, Nat.add_zero]; simp only [hup, ↓reduceIte]; rfl
    have her_step : diagFinset a termRow (k + 1) =
        (diagFinset a termRow k).erase (diagAt a termRow k ⟨p, hplt⟩) := by
      ext x; simp only [diagFinset, mem_erase, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨u, hku, hu⟩ ↦ ?_, fun ⟨hne, v, hkv, hv⟩ ↦ ?_⟩
      · rw [← hu, hstep_diag u hku]; split_ifs with hup
        · exact ⟨(hmono_k ⟨u.1 - 1, by omega⟩ ⟨p, hplt⟩ (by dsimp; omega)
            (Fin.mk_lt_mk.mpr (by omega))).ne, ⟨u.1 - 1, by omega⟩, by dsimp; omega, rfl⟩
        · exact ⟨(hmono_k ⟨p, hplt⟩ u (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega))).ne',
            u, by omega, rfl⟩
      · subst hv; rcases Nat.lt_trichotomy v.1 p with hltp | heqp | hgtp
        · refine ⟨⟨v.1 + 1, by omega⟩, by dsimp; omega, ?_⟩
          rw [hstep_diag _ (by dsimp; omega)]
          simp only [show v.1 + 1 ≤ p by omega, ↓reduceIte]; exact congrArg _ (Fin.ext rfl)
        · exact absurd (congrArg (diagAt a termRow k) (Fin.ext heqp)) hne
        · exact ⟨v, by omega, by rw [hstep_diag v (by omega)]; simp [show ¬v.1 ≤ p by omega]⟩
    refine ⟨fun u v hku huv ↦ ?_, fun u hku ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hstep_diag u hku, hstep_diag v (by omega)]; split_ifs <;> first
        | exact hmono_k _ _ (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega))
        | omega | exact hmono_k u v (by omega) huv
    · rw [hstep_diag u hku]; split_ifs
      exacts [hmem_k _ (by dsimp; omega), hmem_k _ (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl; exacts [her_k j hjk, her_step]

private lemma diagFinset_subset_of_le {ℓ : ℕ} (a : Fin ℓ → ℤ) (termRow : Fin ℓ → ℕ)
    (hge : ∀ r : Fin ℓ, r.1 ≤ termRow r) (hlt : ∀ r : Fin ℓ, termRow r < ℓ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ ℓ) :
    diagFinset a termRow k₂ ⊆ diagFinset a termRow k₁ := by
  induction k₂, hk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k₂ hk ih =>
    have hstep := (diagAt_invariant a termRow hge hlt (k₂ + 1) hk₂).2.2 k₂ (Nat.lt_succ_self k₂)
    exact (hstep ▸ erase_subset _ _).trans (ih (by omega))

private lemma termDiag_bounds {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) (r : Fin ℓ) :
    0 ≤ diagAt a T.termRow r.1 ⟨T.termRow r, T.termRow_lt r⟩ ∧
      diagAt a T.termRow r.1 ⟨T.termRow r, T.termRow_lt r⟩ < ℓ :=
  (diagAt_invariant a T.termRow T.row_le_termRow T.termRow_lt r.1 r.2.le).2.1 _
    (T.row_le_termRow r)

private lemma termDiag_injective {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) :
    Function.Injective fun r : Fin ℓ ↦ diagAt a T.termRow r.1 ⟨T.termRow r, T.termRow_lt r⟩ := by
  have hne : ∀ {r₁ r₂ : Fin ℓ}, r₁ < r₂ → diagAt a T.termRow r₁.1 ⟨T.termRow r₁, T.termRow_lt r₁⟩ ≠
      diagAt a T.termRow r₂.1 ⟨T.termRow r₂, T.termRow_lt r₂⟩ := fun {r₁ r₂} hlt heq ↦
    ((diagAt_invariant a T.termRow T.row_le_termRow T.termRow_lt (r₁.1 + 1) r₁.2).2.2 r₁.1
      (Nat.lt_succ_self r₁.1) ▸ notMem_erase _ _) (heq ▸ diagFinset_subset_of_le a T.termRow
        T.row_le_termRow T.termRow_lt hlt r₂.2.le (mem_image.mpr ⟨⟨T.termRow r₂, T.termRow_lt r₂⟩,
          mem_filter.mpr ⟨mem_univ _, T.row_le_termRow r₂⟩, rfl⟩))
  intro r₁ r₂ heq; rcases lt_trichotomy r₁ r₂ with h | rfl | h
  exacts [absurd heq (hne h), rfl, absurd heq.symm (hne h)]

namespace TunnelHookCovering

variable {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a)

/-- The grey profile $\nu^{(k)}$ at stage `k` of `T`. -/
def nu (k : ℕ) : Fin ℓ → ℕ := nuSeq a T.termRow k
theorem nu_def (k : ℕ) : T.nu k = nuSeq a T.termRow k := rfl

/-- The 0-based terminal column $q_r$ of the $r$-th tunnel hook of `T`. -/
def termCol (r : Fin ℓ) : ℕ := nuSeq a T.termRow r.1 ⟨T.termRow r, T.termRow_lt r⟩
theorem termCol_def (r : Fin ℓ) :
    T.termCol r = nuSeq a T.termRow r.1 ⟨T.termRow r, T.termRow_lt r⟩ := rfl

/-- The 0-based terminal cell $\tau_r = (p_r, q_r)$ of the $r$-th tunnel hook of `T`. -/
def termCell (r : Fin ℓ) : ℕ × ℕ := (T.termRow r, T.termCol r)

/-- The cells of the $r$-th tunnel hook $\mathfrak{h}(r, \tau_r)$ of `T`. -/
def hookCells (r : Fin ℓ) : Finset (ℕ × ℕ) := tunnelHookCells a (T.nu r.1) r (T.termRow r)

/-- The $\Delta$-sequence $\Delta(T) = (\Delta_0, \dots, \Delta_{\ell-1})$ of `T`. -/
def delta (r : Fin ℓ) : ℤ := stepDelta a (T.nu r.1) r (T.termRow r)
theorem delta_def (r : Fin ℓ) : T.delta r = stepDelta a (T.nu r.1) r (T.termRow r) := rfl

/-- The content $\mathrm{flat}(\Delta(T))$ of `T`, keeping the positive entries of `T.delta`. -/
def content : List ℕ+ := NSym.flattenIntSeq T.delta
theorem content_def : T.content = NSym.flattenIntSeq T.delta := rfl

/-- The sign $\mathrm{sgn}(T) = \prod_r (-1)^{p_r - r}$ of `T`. -/
def sgn : ℤˣ := ∏ r : Fin ℓ, stepSgn r (T.termRow r)
theorem sgn_def : T.sgn = ∏ r : Fin ℓ, stepSgn r (T.termRow r) := rfl

/-- The 0-based diagonal of the `r`-th terminal cell of `T` as an element of `Fin ℓ`. -/
def termDiag (r : Fin ℓ) : Fin ℓ :=
  let d := diag0 (T.termRow r) (T.termCol r)
  ⟨d.natAbs, by have hb := termDiag_bounds T r; change 0 ≤ d ∧ d < ℓ at hb; omega⟩

private lemma termDiag_cast (r : Fin ℓ) :
    ((T.termDiag r : ℕ) : ℤ) = diag0 (T.termRow r) (T.termCol r) := by
  have hb := termDiag_bounds T r
  change 0 ≤ diag0 (T.termRow r) (T.termCol r) ∧ _ at hb; dsimp [termDiag]; omega

private lemma termDiag_inj : Function.Injective T.termDiag := fun _ _ h ↦ termDiag_injective T
  (by simpa only [diagAt, termDiag_cast, ← termCol_def] using
    congrArg (fun x : Fin ℓ ↦ (x.1 : ℤ)) h)

/-- The permutation $\mathrm{perm}(T) \in S_\ell$ associated to `T`. -/
def perm : Equiv.Perm (Fin ℓ) where
  toFun := T.termDiag
  invFun j := match (List.finRange ℓ).find? (fun r ↦ T.termDiag r == j) with
    | some r => r | none => j
  left_inv r := by
    dsimp only; cases h : (List.finRange ℓ).find? (fun s ↦ T.termDiag s == T.termDiag r) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp h r (List.mem_finRange r))
    | some s => exact T.termDiag_inj (by simpa using List.find?_some h)
  right_inv j := by
    dsimp only; rcases Finite.injective_iff_surjective.mp T.termDiag_inj j with ⟨r, hr⟩
    cases h : (List.finRange ℓ).find? (fun s ↦ T.termDiag s == j) with
    | none =>
      exact absurd (hr ▸ beq_self_eq_true _) (List.find?_eq_none.mp h r (List.mem_finRange r))
    | some s => simpa using List.find?_some h

/-- The 0-based diagonal of the $r$-th terminal cell of `T` equals `T.perm r`. -/
@[simp] theorem perm_apply (r : Fin ℓ) :
    ((T.perm r : ℕ) : ℤ) = diag0 (T.termRow r) (T.termCol r) := T.termDiag_cast r

/-- Formula (`delta-and-permutation`) expressing `T.delta i` via `a i` and `T.perm i`:
$\Delta_i(T) = a_i + \mathrm{perm}(T)_i - i$. -/
theorem delta_eq (i : Fin ℓ) : T.delta i = a i + (T.perm i : ℕ) - (i : ℕ) := by
  have hanti := antitone_of_strictMono_diagAt a T.termRow
    (diagAt_invariant a T.termRow T.row_le_termRow T.termRow_lt i.1 i.2.le).1
  rw [delta_def, nu_def, stepDelta_eq_telescoping a hanti (T.row_le_termRow i) (T.termRow_lt i),
    perm_apply, termCol_def]

end TunnelHookCovering

/-! ### Lehmer Code Lemma, Sign Equality, and `Th:THC_and_Perms` -/

/-- The Lehmer code $L(\sigma)_i = \#\{j \in \mathrm{Fin}\,\ell \mid i < j \wedge \sigma(j) <
\sigma(i)\}$ of a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,\ell)$. -/
def lehmerCode {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) : ℕ :=
  (Finset.univ.filter fun j : Fin ℓ ↦ i < j ∧ σ j < σ i).card

theorem lehmerCode_def {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) :
    lehmerCode σ i = (Finset.univ.filter fun j : Fin ℓ ↦ i < j ∧ σ j < σ i).card := rfl

/-- Boundedness of the Lehmer code: `i.1 + lehmerCode σ i < ℓ`. -/
theorem lehmerCode_add_lt {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) :
    i.1 + lehmerCode σ i < ℓ := by
  have hsub : (Finset.univ.filter fun j : Fin ℓ ↦ i < j ∧ σ j < σ i) ⊆ Finset.Ioi i :=
    fun _ hj ↦ mem_Ioi.mpr (mem_filter.mp hj).2.1
  have := (card_le_card hsub).trans_eq (Fin.card_Ioi i); have := i.2; rw [lehmerCode_def]; omega

/-- A permutation of `Fin ℓ` is uniquely determined by its Lehmer code. -/
theorem lehmerCode_injective {ℓ : ℕ} : Function.Injective (lehmerCode (ℓ := ℓ)) := by
  intro σ τ h; ext i; obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let i : Fin ℓ := ⟨k, hk⟩; let U : Finset (Fin ℓ) := Finset.Ici i
    have hS : U.image σ = U.image τ := by
      have hmem : ∀ π : Equiv.Perm (Fin ℓ), ∀ y, y ∈ U.image π ↔ ∀ j < i, π j ≠ y := fun π y ↦ by
        simp only [U, mem_image, mem_Ici]
        exact ⟨fun ⟨j, hij, hjy⟩ j' hj' he ↦ absurd (π.injective (he.trans hjy.symm) ▸ hj')
          (not_lt.mpr hij), fun hn ↦ ⟨π.symm y, not_lt.mp fun hlt ↦ hn _ hlt (by simp), by simp⟩⟩
      ext y; rw [hmem σ y, hmem τ y]; exact forall₂_congr fun j hj ↦ by rw [Fin.ext (ih j.1 hj j.2)]
    have hcnt (π : Equiv.Perm (Fin ℓ)) :
        ((U.image π).filter (· < π i)).card = lehmerCode π i := by
      rw [filter_image, card_image_of_injective _ π.injective, lehmerCode_def]
      congr 1; ext j; simp only [U, mem_filter, mem_Ici, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (fun e ↦ lt_irrefl _ (e ▸ h2)), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
    have hclt {x y : Fin ℓ} (hx : x ∈ U.image σ) (hxy : x < y) :
        ((U.image σ).filter (· < x)).card < ((U.image σ).filter (· < y)).card :=
      card_lt_card ⟨fun _ hz ↦ by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩,
        not_subset.mpr ⟨x, mem_filter.mpr ⟨hx, hxy⟩, fun hm ↦ lt_irrefl _ (mem_filter.mp hm).2⟩⟩
    have hσS : σ i ∈ U.image σ := mem_image_of_mem σ (mem_Ici.mpr le_rfl)
    have hτS : τ i ∈ U.image σ := hS ▸ mem_image_of_mem τ (mem_Ici.mpr le_rfl)
    have heq : ((U.image σ).filter (· < σ i)).card = ((U.image σ).filter (· < τ i)).card := by
      rw [hcnt σ, congrFun h i, ← hcnt τ, hS]
    rcases lt_trichotomy (σ i) (τ i) with hlt | h' | hgt
    exacts [absurd heq (hclt hσS hlt).ne, congrArg Fin.val h', absurd heq.symm (hclt hτS hgt).ne]

private lemma diagFinset_eq_image_perm {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a)
    (i : Fin ℓ) :
    diagFinset a T.termRow i.1 = (Finset.Ici i).image fun j ↦ ((T.perm j : ℕ) : ℤ) := by
  have hsub :
      (Finset.Ici i).image (fun j ↦ ((T.perm j : ℕ) : ℤ)) ⊆ diagFinset a T.termRow i.1 := by
    intro y hy; rcases mem_image.mp hy with ⟨j, hj, rfl⟩
    rw [T.perm_apply j, TunnelHookCovering.termCol_def]
    exact diagFinset_subset_of_le a T.termRow T.row_le_termRow T.termRow_lt
      (Fin.le_def.mp (mem_Ici.mp hj)) j.2.le (mem_image.mpr ⟨⟨T.termRow j, T.termRow_lt j⟩,
        mem_filter.mpr ⟨mem_univ _, T.row_le_termRow j⟩, rfl⟩)
  have hmono := (diagAt_invariant a T.termRow T.row_le_termRow T.termRow_lt i.1 i.2.le).1
  have hcardS : (diagFinset a T.termRow i.1).card = ℓ - i.1 := by
    rw [diagFinset, card_image_of_injOn (diagAt_injOn a T.termRow hmono fun _ hu ↦
      (mem_filter.mp hu).2), show Finset.univ.filter (fun u : Fin ℓ ↦ i.1 ≤ u.1) =
        Finset.Ici i from by ext; simp, Fin.card_Ici]
  have hcardA : ((Finset.Ici i).image fun j ↦ ((T.perm j : ℕ) : ℤ)).card = ℓ - i.1 := by
    rw [card_image_of_injective _ fun _ _ h ↦ T.perm.injective (Fin.ext (by omega)), Fin.card_Ici]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-- Lehmer code characterization (`[AllenMason25EJC, Lemma 35]`): the height excess
`T.termRow i - i.1` equals the Lehmer code `lehmerCode T.perm i`. -/
theorem TunnelHookCovering.termRow_sub_eq_lehmerCode {ℓ : ℕ} {a : Fin ℓ → ℤ}
    (T : TunnelHookCovering a) (i : Fin ℓ) : T.termRow i - i.1 = lehmerCode T.perm i := by
  have hmono := (diagAt_invariant a T.termRow T.row_le_termRow T.termRow_lt i.1 i.2.le).1
  have hdiag : ((T.perm i : ℕ) : ℤ) = diagAt a T.termRow i.1 ⟨T.termRow i, T.termRow_lt i⟩ :=
    T.perm_apply i
  have h1 : (diagFinset a T.termRow i.1 |>.filter (· < ((T.perm i : ℕ) : ℤ))).card =
      T.termRow i - i.1 := by
    dsimp only [diagFinset]
    rw [filter_image, card_image_of_injOn (diagAt_injOn a T.termRow hmono fun _ hu ↦
      (mem_filter.mp (mem_filter.mp hu).1).2)]
    have hfilt : (Finset.univ.filter fun u : Fin ℓ ↦ i.1 ≤ u.1).filter
        (fun u ↦ diagAt a T.termRow i.1 u < ((T.perm i : ℕ) : ℤ)) =
        Finset.Ico i ⟨T.termRow i, T.termRow_lt i⟩ := by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_Ico, Fin.le_def, Fin.lt_def, hdiag]
      refine ⟨fun ⟨hiu, hlt⟩ ↦ ⟨hiu, ?_⟩,
        fun ⟨hiu, hut⟩ ↦ ⟨hiu, hmono u _ hiu (Fin.mk_lt_mk.mpr hut)⟩⟩
      by_contra hle; rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with heq | hgt
      · exact lt_irrefl _ (congrArg (diagAt a T.termRow i.1) (Fin.ext heq :
          (⟨T.termRow i, T.termRow_lt i⟩ : Fin ℓ) = u) ▸ hlt)
      · exact lt_asymm hlt (hmono _ u (T.row_le_termRow i) (Fin.mk_lt_mk.mpr hgt))
    rw [hfilt, Fin.card_Ico]
  have h2 : (diagFinset a T.termRow i.1 |>.filter (· < ((T.perm i : ℕ) : ℤ))).card =
      lehmerCode T.perm i := by
    rw [diagFinset_eq_image_perm T i, filter_image,
      card_image_of_injective _ (fun _ _ h ↦ T.perm.injective (Fin.ext (by omega))), lehmerCode_def]
    congr 1; ext j; simp only [mem_filter, mem_Ici, mem_univ, true_and]
    exact ⟨fun ⟨hij, hj⟩ ↦ ⟨lt_of_le_of_ne hij (fun he ↦ by subst he; simp at hj),
      by exact_mod_cast hj⟩, fun ⟨hij, hj⟩ ↦ ⟨hij.le, by exact_mod_cast hj⟩⟩
  exact h1.symm.trans h2

/-- Sign equality (`Th:THC_and_Perms`): `T.sgn = Equiv.Perm.sign T.perm`. -/
theorem TunnelHookCovering.sgn_eq {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) :
    T.sgn = Equiv.Perm.sign T.perm := by
  have hsum : ∑ i : Fin ℓ, lehmerCode T.perm i = (Finset.univ.inversions T.perm).card := by
    rw [inversions_univ]; simp only [lehmerCode_def, card_filter]; symm
    exact Fintype.sum_prod_type fun p : Fin ℓ × Fin ℓ ↦
      if p.1 < p.2 ∧ T.perm p.2 < T.perm p.1 then 1 else 0
  rw [sgn_def]; simp only [stepSgn, T.termRow_sub_eq_lehmerCode, prod_pow_eq_pow_sum, hsum]
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion]

/-- Construct the unique tunnel hook covering of shape `a` with permutation `σ`. -/
def permToTHC {ℓ : ℕ} (a : Fin ℓ → ℤ) (σ : Equiv.Perm (Fin ℓ)) : TunnelHookCovering a where
  termRow r := r.1 + lehmerCode σ r
  row_le_termRow _ := Nat.le_add_right _ _
  termRow_lt r := lehmerCode_add_lt σ r
  terminal_spec _ := (isTerminalCell_iff _ _ _ _).mpr rfl

/-- Explicit bijection (`Th:THC_and_Perms`) between tunnel hook coverings of shape `a` and
permutations `Equiv.Perm (Fin ℓ)`. -/
def thcEquivPerm {ℓ : ℕ} (a : Fin ℓ → ℤ) : TunnelHookCovering a ≃ Equiv.Perm (Fin ℓ) where
  toFun T := T.perm
  invFun σ := permToTHC a σ
  left_inv T := TunnelHookCovering.ext <| funext fun r ↦ by
    have := T.termRow_sub_eq_lehmerCode r; have := T.row_le_termRow r; dsimp [permToTHC]; omega
  right_inv σ := lehmerCode_injective <| funext fun r ↦ by
    rw [← (permToTHC a σ).termRow_sub_eq_lehmerCode r]; dsimp [permToTHC]; omega

@[simp] theorem thcEquivPerm_apply {ℓ : ℕ} (a : Fin ℓ → ℤ) (T : TunnelHookCovering a) :
    thcEquivPerm a T = T.perm := rfl
@[simp] theorem thcEquivPerm_symm_apply {ℓ : ℕ} (a : Fin ℓ → ℤ) (σ : Equiv.Perm (Fin ℓ)) :
    (thcEquivPerm a).symm σ = permToTHC a σ := rfl
@[simp] theorem perm_permToTHC {ℓ : ℕ} (a : Fin ℓ → ℤ) (σ : Equiv.Perm (Fin ℓ)) :
    (permToTHC a σ).perm = σ := (thcEquivPerm a).right_inv σ

instance {ℓ : ℕ} (a : Fin ℓ → ℤ) : Fintype (TunnelHookCovering a) :=
  Fintype.ofEquiv (Equiv.Perm (Fin ℓ)) (thcEquivPerm a).symm

/-! ### `thcSet`, Prefix-Sum Dominance Inequalities, and Uniqueness -/

/-- The finite set $\mathrm{THC}_{\alpha,\beta}$ of tunnel hook coverings of shape `β` with
nonnegative $\Delta$-entries and content `α`. -/
def thcSet (α β : List ℕ+) : Finset (THC β) :=
  Finset.univ.filter fun T : THC β ↦ (∀ i, 0 ≤ T.delta i) ∧ T.content = α

@[simp] theorem mem_thcSet_iff (α β : List ℕ+) (T : THC β) :
    T ∈ thcSet α β ↔ (∀ i, 0 ≤ T.delta i) ∧ T.content = α := by simp [thcSet]

/-- Total sum of the $\Delta$-entries of a tunnel hook covering equals the sum of `a`. -/
theorem sum_delta_eq {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) :
    ∑ i : Fin ℓ, T.delta i = ∑ i : Fin ℓ, a i := by
  simp_rw [T.delta_eq]
  have hperm : ∑ i : Fin ℓ, ((T.perm i : ℕ) : ℤ) = ∑ i : Fin ℓ, (i.1 : ℤ) :=
    Equiv.sum_comp T.perm (fun x : Fin ℓ ↦ (x.1 : ℤ))
  simp only [sum_sub_distrib, sum_add_distrib, hperm, add_sub_cancel_right]

private lemma sum_fin_le_sum_of_injective {k : ℕ} {f : Fin k → ℕ} (hf : Function.Injective f) :
    ∑ j : Fin k, j.1 ≤ ∑ j : Fin k, f j := by
  let S := Finset.univ.image f
  have hc : S.card = k := by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  let e := S.orderEmbOfFin hc
  have hle : ∀ j : Fin k, j.1 ≤ e j := fun ⟨m, _⟩ ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (e.strictMono (by simp)))
  calc ∑ j : Fin k, j.1 ≤ ∑ j : Fin k, e j := sum_le_sum fun j _ ↦ hle j
    _ = ∑ x ∈ S, x := by
      rw [← image_orderEmbOfFin_univ S hc, sum_image (fun _ _ _ _ h ↦ e.injective h)]
    _ = ∑ j : Fin k, f j := sum_image (fun _ _ _ _ h ↦ hf h)

/-- Prefix-sum dominance inequality for any tunnel hook covering: for every $k \le \ell$,
$\sum_{j < k} a_j \le \sum_{j < k} \Delta_j(T)$. -/
theorem sum_take_le_sum_take_delta {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a)
    {k : ℕ} (hk : k ≤ ℓ) : (∑ j : Fin k, a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ≤
      ∑ j : Fin k, T.delta ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  have hinj : Function.Injective fun j : Fin k ↦ (T.perm ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℕ) :=
    fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := ℓ)) (T.perm.injective (Fin.ext h)))
  have hle := Int.ofNat_le.mpr (sum_fin_le_sum_of_injective hinj)
  simp only [T.delta_eq, sum_sub_distrib, sum_add_distrib]; push_cast at hle; linarith

private lemma length_flattenIntList_le (l : List ℤ) :
    (NSym.flattenIntList l).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons m ms ih =>
    by_cases hm : 0 < m
    · rw [NSym.flattenIntList_cons_pos hm, List.length_cons, List.length_cons]; omega
    · rw [NSym.flattenIntList_cons_nonpos (not_lt.mp hm), List.length_cons]; omega

private lemma sum_take_le_sum_take_succ (l : List ℤ) (hl : ∀ x ∈ l, 0 ≤ x) (k : ℕ) :
    (l.take k).sum ≤ (l.take (k + 1)).sum := by
  induction l generalizing k with
  | nil => simp
  | cons m ms ih => cases k with
    | zero => simpa using hl m List.mem_cons_self
    | succ k => simpa [List.take_succ_cons] using ih (fun _ h ↦ hl _ (List.mem_cons_of_mem m h)) k

private lemma sum_take_le_sum_take_flattenIntList (l : List ℤ) (hl : ∀ x ∈ l, 0 ≤ x) (k : ℕ) :
    (l.take k).sum ≤ (((NSym.flattenIntList l).take k).map PNat.val).sum := by
  induction l generalizing k with
  | nil => simp
  | cons m ms ih =>
    have hm := hl m List.mem_cons_self
    have hms : ∀ x ∈ ms, 0 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem m hx)
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_eq_of_le hm with hpos | rfl
      · rw [List.take_succ_cons, List.sum_cons, NSym.flattenIntList_cons_pos hpos,
          List.take_succ_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.toPNat,
          PNat.mk_coe, Int.toNat_of_nonneg hm]; linarith [ih hms k]
      · rw [List.take_succ_cons, List.sum_cons, zero_add, NSym.flattenIntList_cons_zero]
        exact (sum_take_le_sum_take_succ ms hms k).trans (ih hms (k + 1))

private lemma sum_take_flattenIntSeq_le {ℓ : ℕ} (v : Fin ℓ → ℤ) (hv : ∀ i, 0 ≤ v i)
    {k : ℕ} (hk : k ≤ ℓ) : ∑ j : Fin k, v ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ≤
      ((((NSym.flattenIntSeq v).take k).map PNat.val).sum : ℤ) := by
  have htake : (List.ofFn v).take k = List.ofFn (fun j : Fin k ↦ v ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :=
    List.ext_getElem (by simp [hk]) fun _ _ _ ↦ by simp
  rw [← List.sum_ofFn, ← htake, NSym.flattenIntSeq_def]
  exact sum_take_le_sum_take_flattenIntList _ (fun _ h ↦ by
    rcases List.mem_ofFn.mp h with ⟨i, rfl⟩; exact hv i) k

private lemma sum_take_pnat_eq_sum_fin (β : List ℕ+) {k : ℕ} (hk : k ≤ β.length) :
    ((β.take k).map PNat.val).sum = ∑ j : Fin k, (β[j.1]'(lt_of_lt_of_le j.2 hk)).val := by
  rw [show β.take k = List.ofFn (fun j : Fin k ↦ β[j.1]'(lt_of_lt_of_le j.2 hk)) from
    List.ext_getElem (by simp [hk]) (fun _ _ _ ↦ by simp), List.map_ofFn, List.sum_ofFn]; rfl

private lemma sum_fin_pnat_cast (α : List ℕ+) :
    ∑ i : Fin α.length, (α[i].val : ℤ) = (NSym.compWeight α : ℤ) := by
  have h := sum_take_pnat_eq_sum_fin α le_rfl
  rw [List.take_length, ← NSym.compWeight_def] at h; exact_mod_cast h.symm

/-- Weight preservation for `thcSet`: any $T \in \mathrm{THC}_{\alpha,\beta}$ satisfies
$|\alpha| = |\beta|$. -/
theorem compWeight_eq_of_mem_thcSet {α β : List ℕ+} {T : THC β} (hT : T ∈ thcSet α β) :
    NSym.compWeight α = NSym.compWeight β := by
  rcases (mem_thcSet_iff α β T).mp hT with ⟨hpos, hcont⟩
  exact_mod_cast show (NSym.compWeight α : ℤ) = NSym.compWeight β by
    rw [← hcont, TunnelHookCovering.content_def, NSym.compWeight_flattenIntSeq hpos,
      sum_delta_eq T, sum_fin_pnat_cast]

/-- Prefix-sum dominance inequality (`lem:dom-lem-thc`): if $T \in \mathrm{THC}_{\alpha,\beta}$,
then for every $k \in \mathbb{N}$, $\sum_{j < k} \beta_j \le \sum_{j < k} \alpha_j$. -/
theorem sum_take_le_of_thc {α β : List ℕ+} {T : THC β} (hT : T ∈ thcSet α β) (k : ℕ) :
    ((β.map PNat.val).take k).sum ≤ ((α.map PNat.val).take k).sum := by
  rw [← List.map_take, ← List.map_take]
  rcases (mem_thcSet_iff α β T).mp hT with ⟨hpos, hcont⟩
  by_cases hk : k ≤ β.length
  · have h2 := sum_take_flattenIntSeq_le T.delta hpos hk
    rw [← TunnelHookCovering.content_def, hcont] at h2; rw [sum_take_pnat_eq_sum_fin β hk]
    exact_mod_cast (by simpa [Nat.cast_sum] using (sum_take_le_sum_take_delta T hk).trans h2 :
      ((∑ j : Fin k, (β[j.1]'(lt_of_lt_of_le j.2 hk)).val : ℕ) : ℤ) ≤
        (((α.take k).map PNat.val).sum : ℤ))
  · have hα_len : α.length ≤ β.length := by
      rw [← hcont, TunnelHookCovering.content_def, NSym.flattenIntSeq_def]
      exact (length_flattenIntList_le _).trans (by simp)
    rw [List.take_of_length_le (Nat.le_of_not_le hk),
      List.take_of_length_le (hα_len.trans (Nat.le_of_not_le hk)),
      ← NSym.compWeight_def, ← NSym.compWeight_def, compWeight_eq_of_mem_thcSet hT]

private lemma nonneg_of_compWeight_flattenIntList_eq_sum (l : List ℤ) :
    l.sum ≤ (NSym.compWeight (NSym.flattenIntList l) : ℤ) ∧
      ((NSym.compWeight (NSym.flattenIntList l) : ℤ) = l.sum → ∀ x ∈ l, 0 ≤ x) := by
  induction l with
  | nil => simp
  | cons m ms ih =>
    by_cases hm : 0 < m
    · rw [NSym.flattenIntList_cons_pos hm, NSym.compWeight_cons, Nat.cast_add, Nat.toPNat,
        PNat.mk_coe, Int.toNat_of_nonneg hm.le, List.sum_cons]
      exact ⟨by linarith [ih.1], fun heq x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hm.le) (ih.2 (by linarith) x)⟩
    · rw [NSym.flattenIntList_cons_nonpos (not_lt.mp hm), List.sum_cons]
      exact ⟨by linarith [ih.1], fun heq x hx ↦ (List.mem_cons.mp hx).elim
        (fun h ↦ h ▸ by linarith [ih.1]) (ih.2 (by linarith [ih.1]) x)⟩

/-- If a tunnel hook covering `T : THC α` has content equal to its shape `α`, then `T.perm = 1`
(one direction of `lem: perm-id-iff-shape-is-content`). -/
theorem eq_one_of_content_eq_shape {α : List ℕ+} {T : THC α} (h : T.content = α) : T.perm = 1 := by
  have hcw : (NSym.compWeight (NSym.flattenIntList (List.ofFn T.delta)) : ℤ) =
      (List.ofFn T.delta).sum := by
    rw [← NSym.flattenIntSeq_def, ← TunnelHookCovering.content_def, h, List.sum_ofFn,
      sum_delta_eq T]; exact (sum_fin_pnat_cast α).symm
  have hpos : ∀ i : Fin α.length, 0 ≤ T.delta i := fun i ↦
    (nonneg_of_compWeight_flattenIntList_eq_sum _).2 hcw _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hpref (k : ℕ) (hk : k ≤ α.length) : ∑ j : Fin k, T.delta ⟨j.1, lt_of_lt_of_le j.2 hk⟩ =
      ∑ j : Fin k, ((α[j.1]'(lt_of_lt_of_le j.2 hk)).val : ℤ) := by
    have h2 := sum_take_flattenIntSeq_le T.delta hpos hk
    rw [← TunnelHookCovering.content_def, h, sum_take_pnat_eq_sum_fin α hk] at h2
    exact le_antisymm (by simpa [Nat.cast_sum] using h2) (sum_take_le_sum_take_delta T hk)
  ext i; have hlo := hpref i.1 i.2.le; have hhi := hpref (i.1 + 1) i.2
  simp only [Fin.sum_univ_castSucc] at hhi
  change (∑ j : Fin i.1, T.delta ⟨j.1, lt_of_lt_of_le j.2 i.2.le⟩) + T.delta i =
    (∑ j : Fin i.1, ((α[j.1]'(lt_of_lt_of_le j.2 i.2.le)).val : ℤ)) + (α[i.1].val : ℤ) at hhi
  rw [hlo] at hhi; have := T.delta_eq i; dsimp at this
  simp only [Equiv.Perm.coe_one, id_eq]; omega

/-- Content equals shape if and only if the permutation is the identity
(`lem: perm-id-iff-shape-is-content`). -/
theorem content_eq_shape_iff_perm_eq_one {α : List ℕ+} (T : THC α) :
    T.content = α ↔ T.perm = 1 := by
  refine ⟨eq_one_of_content_eq_shape, fun h1 ↦ ?_⟩
  have hdelta : T.delta = fun i : Fin α.length ↦ (α[i.1].val : ℤ) := by
    ext i; rw [T.delta_eq, h1]; simp
  rw [TunnelHookCovering.content_def, hdelta, NSym.flattenIntSeq_def, show (List.ofFn fun i :
      Fin α.length ↦ (α[i.1].val : ℤ)) = α.map (fun b : ℕ+ ↦ (b.val : ℤ)) from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, NSym.flattenIntList_map_pnat]

/-- The unique tunnel hook covering of shape `a` with identity permutation has sign `1`. -/
theorem sgn_permToTHC_one {ℓ : ℕ} (a : Fin ℓ → ℤ) : (permToTHC a 1).sgn = 1 := by
  rw [(permToTHC a 1).sgn_eq, perm_permToTHC, map_one]

/-- Uniqueness for `lem:dom-lem-thc`: $\mathrm{THC}_{\alpha,\alpha} = \{T_{\mathrm{id}}\}$. -/
theorem thc_self_unique (α : List ℕ+) :
    thcSet α α = ({(permToTHC _ 1 : THC α)} : Finset (THC α)) := by
  ext T; rw [mem_thcSet_iff, mem_singleton]
  refine ⟨fun ⟨_, h⟩ ↦ (thcEquivPerm _).injective (by simpa using eq_one_of_content_eq_shape h),
    fun h ↦ ?_⟩
  subst h; refine ⟨fun i ↦ ?_, (content_eq_shape_iff_perm_eq_one _).mpr (perm_permToTHC _ 1)⟩
  rw [(permToTHC _ 1).delta_eq]; simp

/-- Cardinality of $\mathrm{THC}_{\alpha,\alpha}$ is $1$. -/
theorem card_thcSet_self (α : List ℕ+) : (thcSet α α).card = 1 := by
  rw [thc_self_unique, card_singleton]

/-! ### Concrete Witness (`fig:THC permutation`) -/

/-- Concrete tunnel hook covering of shape $\beta = [8, 7, 7, 4]$ with 0-based permutation
`[0, 2, 3, 1]` and sign `1` (`fig:THC permutation`). -/
def figThcPermExample : THC [(8 : ℕ+), 7, 7, 4] :=
  permToTHC _ (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3)

/-- Verification of `perm`, `termRow`, `sgn`, `delta`, and `content` for `figThcPermExample`. -/
theorem figThcPermExample_spec :
    (∀ i : Fin 4, (figThcPermExample.perm i : ℕ) = ![0, 2, 3, 1] i) ∧
    (∀ i : Fin 4, figThcPermExample.termRow i = ![0, 2, 3, 3] i) ∧
    figThcPermExample.sgn = 1 ∧
    (∀ i : Fin 4, figThcPermExample.delta i = ![8, 8, 8, 2] i) ∧
    figThcPermExample.content = [(8 : ℕ+), 8, 8, 2] := by
  have hp : figThcPermExample.perm = Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 :=
    perm_permToTHC _ _
  have hperm (i : Fin 4) : (figThcPermExample.perm i : ℕ) = ![0, 2, 3, 1] i := by
    rw [hp]; fin_cases i <;> decide
  have hdelta (i : Fin 4) : figThcPermExample.delta i = ![8, 8, 8, 2] i := by
    rw [figThcPermExample.delta_eq, hperm i]; fin_cases i <;> decide
  refine ⟨hperm, fun i ↦ by dsimp [figThcPermExample, permToTHC]; fin_cases i <;> decide,
    ?_, hdelta, ?_⟩
  · rw [figThcPermExample.sgn_eq, hp, map_mul,
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]; rfl
  · rw [TunnelHookCovering.content_def, NSym.flattenIntSeq_def, show List.ofFn
        figThcPermExample.delta = ([(8 : ℕ+), 8, 8, 2]).map fun b : ℕ+ ↦ (b.val : ℤ) from by
      simp only [hdelta, List.ofFn_succ, List.ofFn_zero]; rfl, NSym.flattenIntList_map_pnat]

end Papers.arxiv_2511_18156
