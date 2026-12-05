module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salim Rostam, "A window to the Bruhat order
   on the affine symmetric group", arXiv:2503.06975 (v1), https://arxiv.org/abs/2503.06975.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06975.BruhatWindowAbacus
public import PaperLib.Combinatorics.Young.RimHookRemoval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inductive Rim-Hook Procedure on Partitions

This module formalizes Section 3.3 (`subsection:inductive_construction_partitions`,
`main.tex:1217-1352`) and Theorem C (`theoremintro`, `theorem:procedure_partitions`,
`main.tex:308-319, 1325-1352`) of Salim Rostam, *A window to the Bruhat order on the affine
symmetric group* (`arXiv:2503.06975v1`), under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2503.06975».dropFirstCol`: deletion of the first column of a Young diagram.
- `Papers.«arxiv-2503.06975».rimHookFoot`, `Papers.«arxiv-2503.06975».rimHookHand`,
  `Papers.«arxiv-2503.06975».rimHookHandResidue`: foot node, hand node, and charged hand residue
  of the rim hook indexed by a cell `γ ∈ lam`.
- `Papers.«arxiv-2503.06975».IsValidAddedRimHook`: predicate asserting that `mu` is obtained from
  `lam` by adding a rim hook with exactly one node in column `0` (below the first column of `lam`)
  and prescribed charged hand residue.

## Main results

- `Papers.«arxiv-2503.06975».isLeast_leftmostGap_of_isMayaSet`,
  `Papers.«arxiv-2503.06975».leftmostGap_shiftedBetaSet`,
  `Papers.«arxiv-2503.06975».procedure_two_moves`: leftmost gap characterization and the two-move
  abacus decomposition (`lemma:procedure_two_moves`).
- `Papers.«arxiv-2503.06975».shiftedBetaSet_dropFirstCol_add_one`: inserting a bead at the leftmost
  gap removes the first column and increases the charge by `1`.
- `Papers.«arxiv-2503.06975».mem_rimHookCells_iff_paper`,
  `Papers.«arxiv-2503.06975».isGreatest_rimHookFoot`,
  `Papers.«arxiv-2503.06975».isGreatest_rimHookHand`,
  `Papers.«arxiv-2503.06975».colLen_removeRimHook_add_card_colZero`,
  `Papers.«arxiv-2503.06975».colLen_removeRimHook_eq_sub`: geometric rim-hook characterization,
  foot/hand maximality, and column-zero node count (`lemma:number_nodes_rimhook_first_column`).
- `Papers.«arxiv-2503.06975».shiftedBetaSet_removeRimHook`,
  `Papers.«arxiv-2503.06975».exists_removeRimHook_of_abacus_move`,
  `Papers.«arxiv-2503.06975».exists_rimHook_iff_abacus`: abacus characterization of rim-hook
  removal with prescribed length and hand residue (`proposition:remove_hook_abacus`).
- `Papers.«arxiv-2503.06975».card_rimHookCells_colZero_eq_one_iff`: unit column-zero intersection
  criterion for moving a bead into the leftmost gap (`lemma:move_leftmost`).
- `Papers.«arxiv-2503.06975».isValidAddedRimHook_iff_abacus_move`,
  `Papers.«arxiv-2503.06975».theorem_procedure_partitions`,
  `Papers.«arxiv-2503.06975».dropFirstCol_eq_affAct_of_isMin_addedRimHook`: partition-level
  inductive construction of `w • ⊥` at charge `c` from charge `c - 1` by adding the smallest valid
  rim hook and deleting the first column (`theorem:procedure_partitions`, Theorem C).
-/

public section

namespace Papers.arxiv_2503_06975

open YoungDiagram AlgebraicGeometry.Parahoric

/-! ### Leftmost gap, two-move decomposition, and first-column deletion -/

/-- For any Maya set `A ⊆ ℤ`, `leftmostGap A` is the least integer not belonging to `A`. -/
theorem isLeast_leftmostGap_of_isMayaSet {A : Set ℤ} (hA : Abacus.IsMayaSet A) :
    IsLeast {z : ℤ | z ∉ A} (leftmostGap A) := by
  rcases Abacus.isMayaSet_iff.mp hA with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hne : {z : ℤ | z ∉ A}.Nonempty :=
    ⟨b + 1, fun hmem ↦ by have := hb (b + 1) hmem; omega⟩
  have hbdd : BddBelow {z : ℤ | z ∉ A} :=
    ⟨a, fun z hz ↦ by
      by_contra hlt
      exact hz (ha z (by omega))⟩
  rw [leftmostGap_def]
  exact ⟨Int.csInf_mem hne hbdd, fun _ hz ↦ csInf_le hbdd hz⟩

/-- The leftmost gap of the `c`-charged abacus of `lam` is `c - lam.colLen 0 + 1`. -/
theorem leftmostGap_shiftedBetaSet (c : ℤ) (lam : YoungDiagram) :
    leftmostGap (lam.shiftedBetaSet c) = c - (lam.colLen 0 : ℤ) + 1 := by
  set m : ℤ := c - (lam.colLen 0 : ℤ) + 1
  have hle_mem : ∀ q ≤ c - (lam.colLen 0 : ℤ), q ∈ lam.shiftedBetaSet c :=
    (forall_le_mem_shiftedBetaSet_iff c (c - (lam.colLen 0 : ℤ)) lam).mpr le_rfl
  have hm_not : m ∉ lam.shiftedBetaSet c := by
    intro hm
    have hall : ∀ q ≤ m, q ∈ lam.shiftedBetaSet c := by
      intro q hq
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact hm
      · exact hle_mem q (by omega)
    have hcontra := (forall_le_mem_shiftedBetaSet_iff c m lam).mp hall
    omega
  have hleast : IsLeast {z : ℤ | z ∉ lam.shiftedBetaSet c} m := by
    refine ⟨hm_not, fun z hz ↦ ?_⟩
    by_contra hlt
    exact hz (hle_mem z (by omega))
  rw [leftmostGap_def]
  exact hleast.csInf_eq

/-- Two-move abacus decomposition: adding a bead at a gap `x ∉ A` of a Maya set `A` is equivalent
to moving the bead at `y = leftmostGap A - 1` to `x` and then inserting a bead back at `y`. -/
theorem procedure_two_moves {A : Set ℤ} (hA : Abacus.IsMayaSet A) {x : ℤ} (hx : x ∉ A) :
    let y : ℤ := leftmostGap A - 1
    y ∈ A ∧ y < x ∧ y ∉ insert x (A \ {y}) ∧
      insert x A = insert y (insert x (A \ {y})) := by
  have hl : IsLeast {z : ℤ | z ∉ A} (leftmostGap A) := isLeast_leftmostGap_of_isMayaSet hA
  set y : ℤ := leftmostGap A - 1
  have hyA : y ∈ A := by
    by_contra hnot
    have hle : leftmostGap A ≤ y := hl.2 hnot
    omega
  have hyx : y < x := by
    have hle : leftmostGap A ≤ x := hl.2 hx
    omega
  have hynot : y ∉ insert x (A \ {y}) := by
    rintro (rfl | ⟨_, hne⟩)
    · omega
    · exact hne rfl
  refine ⟨hyA, hyx, hynot, ?_⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hzy : z = y
  · subst hzy
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr hyA⟩
  · constructor
    · rintro (rfl | hzA)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hzA, hzy⟩)
    · rintro (rfl | rfl | ⟨hzA, _⟩)
      · exact False.elim (hzy rfl)
      · exact Or.inl rfl
      · exact Or.inr hzA

/-- Moving the bead at `leftmostGap A - 1` to any gap `z ∉ A` makes `leftmostGap A - 1` the new
leftmost gap. -/
theorem leftmostGap_insert_sdiff_pred_leftmostGap {A : Set ℤ} (hA : Abacus.IsMayaSet A) {z : ℤ}
    (hz : z ∉ A) :
    leftmostGap (insert z (A \ {leftmostGap A - 1})) = leftmostGap A - 1 := by
  have hl : IsLeast {q : ℤ | q ∉ A} (leftmostGap A) := isLeast_leftmostGap_of_isMayaSet hA
  have htwo := procedure_two_moves hA hz
  set y : ℤ := leftmostGap A - 1
  have hleast : IsLeast {q : ℤ | q ∉ insert z (A \ {y})} y := by
    refine ⟨htwo.2.2.1, fun q hq ↦ ?_⟩
    by_contra hlt
    apply hq
    refine Set.mem_insert_of_mem z ⟨?_, fun hqy ↦ by rw [Set.mem_singleton_iff] at hqy; omega⟩
    by_contra hqnot
    have := hl.2 hqnot
    omega
  rw [leftmostGap_def]
  exact hleast.csInf_eq

/-- Deletion of the first column of a Young diagram: row `r` has length `mu.rowLen r - 1`. -/
def dropFirstCol (mu : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (mu.colLen 0) ↦ mu.rowLen i - 1)
    ((fun i j hij ↦ Nat.sub_le_sub_right (mu.rowLen_anti i j hij) 1) :
      Antitone (fun i : Fin (mu.colLen 0) ↦ mu.rowLen i - 1))

/-- Definitional formula for `dropFirstCol`. -/
theorem dropFirstCol_def (mu : YoungDiagram) :
    dropFirstCol mu =
      ofRowLensFin (fun i : Fin (mu.colLen 0) ↦ mu.rowLen i - 1)
        ((fun i j hij ↦ Nat.sub_le_sub_right (mu.rowLen_anti i j hij) 1) :
          Antitone (fun i : Fin (mu.colLen 0) ↦ mu.rowLen i - 1)) := by
  rfl

/-- Row lengths after deleting the first column: `(dropFirstCol mu).rowLen r = mu.rowLen r - 1`. -/
@[simp]
theorem rowLen_dropFirstCol (mu : YoungDiagram) (r : ℕ) :
    (dropFirstCol mu).rowLen r = mu.rowLen r - 1 := by
  rw [dropFirstCol_def]
  by_cases hr : r < mu.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨r, hr⟩
  · have hle : mu.colLen 0 ≤ r := Nat.not_lt.mp hr
    exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ hle).trans
      (by rw [rowLen_eq_zero_of_colLen_le hle])

/-- Cell membership after deleting the first column: `(r, s) ∈ dropFirstCol mu` if and only if
`(r, s + 1) ∈ mu`. -/
@[simp]
theorem mem_dropFirstCol (mu : YoungDiagram) (r s : ℕ) :
    (r, s) ∈ dropFirstCol mu ↔ (r, s + 1) ∈ mu := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_dropFirstCol]
  omega

/-- Deleting the first column of `mu` and incrementing its charge by `1` inserts a bead at the
leftmost gap of `mu.shiftedBetaSet c`. -/
theorem shiftedBetaSet_dropFirstCol_add_one (c : ℤ) (mu : YoungDiagram) :
    (dropFirstCol mu).shiftedBetaSet (c + 1) =
      insert (leftmostGap (mu.shiftedBetaSet c)) (mu.shiftedBetaSet c) := by
  rw [leftmostGap_shiftedBetaSet]
  ext q
  simp only [YoungDiagram.mem_shiftedBetaSet_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [YoungDiagram.intBetaNumber_apply, rowLen_dropFirstCol]
    rcases lt_trichotomy k (mu.colLen 0) with hlt | rfl | hgt
    · right
      have hpos : 0 < mu.rowLen k :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      refine ⟨k, ?_⟩
      rw [YoungDiagram.intBetaNumber_apply]
      omega
    · left
      rw [rowLen_eq_zero_of_colLen_le le_rfl]
      omega
    · right
      refine ⟨k - 1, ?_⟩
      have hle : mu.colLen 0 ≤ k - 1 := by omega
      rw [mu.intBetaNumber_eq_neg_of_colLen_le hle, rowLen_eq_zero_of_colLen_le (by omega)]
      omega
  · rintro (rfl | ⟨k, rfl⟩)
    · refine ⟨mu.colLen 0, ?_⟩
      rw [YoungDiagram.intBetaNumber_apply, rowLen_dropFirstCol,
        rowLen_eq_zero_of_colLen_le le_rfl]
      omega
    · by_cases hk : k < mu.colLen 0
      · refine ⟨k, ?_⟩
        have hpos : 0 < mu.rowLen k :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hk)
        rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply,
          rowLen_dropFirstCol]
        omega
      · refine ⟨k + 1, ?_⟩
        have hle : mu.colLen 0 ≤ k := Nat.not_lt.mp hk
        rw [YoungDiagram.intBetaNumber_apply, mu.intBetaNumber_eq_neg_of_colLen_le hle,
          rowLen_dropFirstCol, rowLen_eq_zero_of_colLen_le (by omega)]
        omega

/-! ### Rim hooks, foot, hand, and column-zero node count -/

/-- Geometric characterization of the rim hook indexed by `γ ∈ lam`: a cell `p` belongs to
`lam.rimHookCells γ` if and only if `p ∈ lam`, `γ.1 ≤ p.1`, `γ.2 ≤ p.2`, and
`(p.1 + 1, p.2 + 1) ∉ lam`. -/
theorem mem_rimHookCells_iff_paper {lam : YoungDiagram} {γ : ℕ × ℕ} (hγ : γ ∈ lam) (p : ℕ × ℕ) :
    p ∈ lam.rimHookCells γ ↔
      p ∈ lam ∧ γ.1 ≤ p.1 ∧ γ.2 ≤ p.2 ∧ (p.1 + 1, p.2 + 1) ∉ lam := by
  rw [YoungDiagram.mem_rimHookCells]
  refine ⟨fun ⟨_, hp, hpnot⟩ ↦ ?_, fun ⟨hp, h1, h2, hdiag⟩ ↦ ⟨hγ, hp, ?_⟩⟩
  · have hprow : p.2 < lam.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
    have hrem : lam.removeRimHookRowLen γ p.1 ≤ p.2 := by
      rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_removeRimHook hγ] at hpnot
      omega
    rw [YoungDiagram.removeRimHookRowLen_def] at hrem
    split_ifs at hrem with hlt1 hlt2 heq2
    · omega
    · have hrow_succ : γ.2 < lam.rowLen (p.1 + 1) :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt2)
      refine ⟨hp, by omega, by omega, ?_⟩
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    · refine ⟨hp, by omega, by omega, ?_⟩
      intro hmem
      have hsub : (p.1 + 1, γ.2) ∈ lam :=
        lam.isLowerSet (show (p.1 + 1, γ.2) ≤ (p.1 + 1, p.2 + 1) from ⟨le_rfl, by omega⟩) hmem
      have := YoungDiagram.mem_iff_lt_colLen.mp hsub
      omega
    · omega
  · rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_removeRimHook hγ,
      YoungDiagram.removeRimHookRowLen_def]
    have hdiag' : lam.rowLen (p.1 + 1) ≤ p.2 + 1 := by
      rw [YoungDiagram.mem_iff_lt_rowLen] at hdiag
      omega
    have hpcol : p.1 < lam.colLen γ.2 := by
      have hsub : (p.1, γ.2) ∈ lam :=
        lam.isLowerSet (show (p.1, γ.2) ≤ p from ⟨le_rfl, h2⟩) hp
      exact YoungDiagram.mem_iff_lt_colLen.mp hsub
    split_ifs <;> omega

/-- The foot node of the rim hook `lam.rimHookCells γ`: `(lam.colLen γ.2 - 1, γ.2)`. -/
def rimHookFoot (lam : YoungDiagram) (γ : ℕ × ℕ) : ℕ × ℕ :=
  (lam.colLen γ.2 - 1, γ.2)

/-- Definitional formula for `rimHookFoot`. -/
theorem rimHookFoot_def (lam : YoungDiagram) (γ : ℕ × ℕ) :
    rimHookFoot lam γ = (lam.colLen γ.2 - 1, γ.2) := by
  rfl

/-- Row index of `rimHookFoot`. -/
@[simp]
theorem rimHookFoot_fst (lam : YoungDiagram) (γ : ℕ × ℕ) :
    (rimHookFoot lam γ).1 = lam.colLen γ.2 - 1 := by
  rfl

/-- Column index of `rimHookFoot`. -/
@[simp]
theorem rimHookFoot_snd (lam : YoungDiagram) (γ : ℕ × ℕ) :
    (rimHookFoot lam γ).2 = γ.2 := by
  rfl

/-- The hand node of the rim hook `lam.rimHookCells γ`: `(γ.1, lam.rowLen γ.1 - 1)`. -/
def rimHookHand (lam : YoungDiagram) (γ : ℕ × ℕ) : ℕ × ℕ :=
  (γ.1, lam.rowLen γ.1 - 1)

/-- Definitional formula for `rimHookHand`. -/
theorem rimHookHand_def (lam : YoungDiagram) (γ : ℕ × ℕ) :
    rimHookHand lam γ = (γ.1, lam.rowLen γ.1 - 1) := by
  rfl

/-- Row index of `rimHookHand`. -/
@[simp]
theorem rimHookHand_fst (lam : YoungDiagram) (γ : ℕ × ℕ) :
    (rimHookHand lam γ).1 = γ.1 := by
  rfl

/-- Column index of `rimHookHand`. -/
@[simp]
theorem rimHookHand_snd (lam : YoungDiagram) (γ : ℕ × ℕ) :
    (rimHookHand lam γ).2 = lam.rowLen γ.1 - 1 := by
  rfl

/-- The foot node lies in `lam.rimHookCells γ` and maximizes the row coordinate among cells of
`lam.rimHookCells γ` in column `γ.2`. -/
theorem isGreatest_rimHookFoot {lam : YoungDiagram} {γ : ℕ × ℕ} (hγ : γ ∈ lam) :
    rimHookFoot lam γ ∈ lam.rimHookCells γ ∧
      ∀ x : ℕ, (x, γ.2) ∈ lam.rimHookCells γ → x ≤ (rimHookFoot lam γ).1 := by
  have hcol : γ.1 < lam.colLen γ.2 := YoungDiagram.mem_iff_lt_colLen.mp hγ
  refine ⟨?_, ?_⟩
  · rw [mem_rimHookCells_iff_paper hγ, rimHookFoot_def]
    refine ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), by omega, le_rfl, ?_⟩
    intro hmem
    have hsub : (lam.colLen γ.2, γ.2) ∈ lam :=
      lam.isLowerSet (show (lam.colLen γ.2, γ.2) ≤ (lam.colLen γ.2 - 1 + 1, γ.2 + 1) from
        ⟨by omega, Nat.le_succ _⟩) hmem
    have := YoungDiagram.mem_iff_lt_colLen.mp hsub
    omega
  · intro x hx
    have hxmem : (x, γ.2) ∈ lam := (YoungDiagram.mem_rimHookCells.mp hx).2.1
    have := YoungDiagram.mem_iff_lt_colLen.mp hxmem
    simp only [rimHookFoot_fst]
    omega

/-- The hand node lies in `lam.rimHookCells γ` and maximizes the column coordinate among cells of
`lam.rimHookCells γ` in row `γ.1`. -/
theorem isGreatest_rimHookHand {lam : YoungDiagram} {γ : ℕ × ℕ} (hγ : γ ∈ lam) :
    rimHookHand lam γ ∈ lam.rimHookCells γ ∧
      ∀ y : ℕ, (γ.1, y) ∈ lam.rimHookCells γ → y ≤ (rimHookHand lam γ).2 := by
  have hrow : γ.2 < lam.rowLen γ.1 := YoungDiagram.mem_iff_lt_rowLen.mp hγ
  refine ⟨?_, ?_⟩
  · rw [mem_rimHookCells_iff_paper hγ, rimHookHand_def]
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega), le_rfl, by omega, ?_⟩
    intro hmem
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    dsimp only at hlt
    have hanti := lam.rowLen_anti γ.1 (γ.1 + 1) (Nat.le_succ γ.1)
    omega
  · intro y hy
    have hymem : (γ.1, y) ∈ lam := (YoungDiagram.mem_rimHookCells.mp hy).2.1
    have := YoungDiagram.mem_iff_lt_rowLen.mp hymem
    simp only [rimHookHand_snd]
    omega

/-- The `c`-charged `e`-residue of the hand of the rim hook `lam.rimHookCells γ`. -/
def rimHookHandResidue (e : ℕ) (c : ℤ) (lam : YoungDiagram) (γ : ℕ × ℕ) : ZMod e :=
  chargedResidue e c (rimHookHand lam γ)

/-- Definitional formula for `rimHookHandResidue`. -/
theorem rimHookHandResidue_def (e : ℕ) (c : ℤ) (lam : YoungDiagram) (γ : ℕ × ℕ) :
    rimHookHandResidue e c lam γ = chargedResidue e c (rimHookHand lam γ) := by
  rfl

private theorem card_cells_filter_colZero (d : YoungDiagram) :
    (d.cells.filter fun p : ℕ × ℕ ↦ p.2 = 0).card = d.colLen 0 := by
  have hEq :
      (d.cells.filter fun p : ℕ × ℕ ↦ p.2 = 0) =
        (Finset.range (d.colLen 0)).image (fun r ↦ (r, 0)) := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hmem, rfl⟩
      exact ⟨r, YoungDiagram.mem_iff_lt_colLen.mp hmem, rfl, rfl⟩
    · rintro ⟨r', hr', rfl, rfl⟩
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hr', rfl⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]

/-- Removing a rim hook reduces the number of parts (`colLen 0`) by the number of rim-hook nodes
lying in column `0`. -/
theorem colLen_removeRimHook_add_card_colZero {lam : YoungDiagram} {γ : ℕ × ℕ} (hγ : γ ∈ lam) :
    (lam.removeRimHook γ).colLen 0 +
        ((lam.rimHookCells γ).filter fun p ↦ p.2 = 0).card =
      lam.colLen 0 := by
  rw [← card_cells_filter_colZero (lam.removeRimHook γ), ← card_cells_filter_colZero lam]
  have hsub : (lam.removeRimHook γ).cells.filter (fun p : ℕ × ℕ ↦ p.2 = 0) ⊆
      lam.cells.filter (fun p : ℕ × ℕ ↦ p.2 = 0) :=
    Finset.filter_subset_filter _ (YoungDiagram.cells_subset_iff.mpr (lam.removeRimHook_le γ))
  have hsdiff :
      (lam.rimHookCells γ).filter (fun p : ℕ × ℕ ↦ p.2 = 0) =
        (lam.cells.filter fun p : ℕ × ℕ ↦ p.2 = 0) \
          ((lam.removeRimHook γ).cells.filter fun p : ℕ × ℕ ↦ p.2 = 0) := by
    ext p
    simp only [Finset.mem_filter, YoungDiagram.mem_rimHookCells, Finset.mem_sdiff,
      YoungDiagram.mem_cells]
    tauto
  rw [hsdiff, add_comm]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Subtraction form of `colLen_removeRimHook_add_card_colZero`. -/
theorem colLen_removeRimHook_eq_sub {lam : YoungDiagram} {γ : ℕ × ℕ} (hγ : γ ∈ lam) :
    (lam.removeRimHook γ).colLen 0 =
      lam.colLen 0 - ((lam.rimHookCells γ).filter fun p ↦ p.2 = 0).card := by
  have h := colLen_removeRimHook_add_card_colZero hγ
  omega

/-! ### Rim-hook removal on abaci and moving a bead to the leftmost gap -/

/-- Abacus effect of removing the rim hook indexed by `γ ∈ lam`: letting
`x = lam.intBetaNumber γ.1 + c` and `h = (lam.rimHookCells γ).card`, we have `1 ≤ h`, `x` is a
bead of residue `rimHookHandResidue e c lam γ + 1`, `x - h` is a gap, and removing the rim hook
moves the bead from `x` to `x - h`. -/
theorem shiftedBetaSet_removeRimHook (e : ℕ) (c : ℤ) {lam : YoungDiagram} {γ : ℕ × ℕ}
    (hγ : γ ∈ lam) :
    let x : ℤ := lam.intBetaNumber γ.1 + c
    let h : ℕ := (lam.rimHookCells γ).card
    1 ≤ h ∧ x ∈ lam.shiftedBetaSet c ∧ x - (h : ℤ) ∉ lam.shiftedBetaSet c ∧
      (x : ZMod e) = rimHookHandResidue e c lam γ + 1 ∧
      (lam.removeRimHook γ).shiftedBetaSet c =
        insert (x - (h : ℤ)) (lam.shiftedBetaSet c \ {x}) := by
  set x : ℤ := lam.intBetaNumber γ.1 + c
  set h : ℕ := (lam.rimHookCells γ).card
  have hh_eq : h = lam.hookLength γ := YoungDiagram.card_rimHookCells_eq_hookLength hγ
  have hh_pos : 1 ≤ h := by
    rw [hh_eq]
    exact lam.hookLength_pos γ
  have hx_mem : x ∈ lam.shiftedBetaSet c :=
    YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨γ.1, rfl⟩
  have hxh_eq : x - (h : ℤ) = (γ.2 : ℤ) + 1 - (lam.colLen γ.2 : ℤ) + c := by
    have hhook := lam.hookLength_int_eq_intBetaNumber_sub hγ
    dsimp only [x]
    rw [hh_eq]
    linarith
  have hxh_not : x - (h : ℤ) ∉ lam.shiftedBetaSet c := by
    intro hmem
    rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hmem with ⟨k, hk⟩
    have hnot := (lam.exists_mem_and_hookLength_eq_iff γ.1 hh_pos).mp ⟨γ.2, hγ, hh_eq.symm⟩
    apply hnot
    refine ⟨k, ?_⟩
    dsimp only [x] at hk
    linarith
  have hrow0 : γ.1 < lam.colLen 0 := by
    have h0 : (γ.1, 0) ∈ lam :=
      lam.isLowerSet (show (γ.1, 0) ≤ γ from ⟨le_rfl, Nat.zero_le _⟩) hγ
    exact YoungDiagram.mem_iff_lt_colLen.mp h0
  have hres : (x : ZMod e) = rimHookHandResidue e c lam γ + 1 := by
    rw [rimHookHandResidue_def, rimHookHand_def]
    exact (chargedResidue_rowEnd e c lam hrow0).symm
  have hγ_col : γ.1 < lam.colLen γ.2 := YoungDiagram.mem_iff_lt_colLen.mp hγ
  have hset :
      (lam.removeRimHook γ).shiftedBetaSet c =
        insert (x - (h : ℤ)) (lam.shiftedBetaSet c \ {x}) := by
    ext q
    simp only [YoungDiagram.mem_shiftedBetaSet_iff, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_removeRimHook hγ,
        YoungDiagram.removeRimHookRowLen_def]
      split_ifs with h1 h2 h3
      · right
        refine ⟨⟨i, by rw [YoungDiagram.intBetaNumber_apply]⟩, ?_⟩
        intro heq
        have hinj : i = γ.1 := lam.strictAnti_intBetaNumber.injective (by
          dsimp only [x] at heq
          simp only [YoungDiagram.intBetaNumber_apply] at heq ⊢
          linarith)
        omega
      · right
        have hpos : 0 < lam.rowLen (i + 1) := by
          have : γ.2 < lam.rowLen (i + 1) :=
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h2)
          omega
        have hEqBeta :
            ((lam.rowLen (i + 1) - 1 : ℕ) : ℤ) - (i : ℤ) + c = lam.intBetaNumber (i + 1) + c := by
          rw [YoungDiagram.intBetaNumber_apply]
          omega
        refine ⟨⟨i + 1, hEqBeta.symm⟩, ?_⟩
        intro heq
        have hinj : i + 1 = γ.1 := lam.strictAnti_intBetaNumber.injective (by
          dsimp only [x] at heq
          linarith)
        omega
      · left
        rw [hxh_eq]
        omega
      · right
        refine ⟨⟨i, by rw [YoungDiagram.intBetaNumber_apply]⟩, ?_⟩
        intro heq
        have hinj : i = γ.1 := lam.strictAnti_intBetaNumber.injective (by
          dsimp only [x] at heq
          simp only [YoungDiagram.intBetaNumber_apply] at heq ⊢
          linarith)
        omega
    · rintro (rfl | ⟨⟨j, rfl⟩, hjne⟩)
      · refine ⟨lam.colLen γ.2 - 1, ?_⟩
        rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_removeRimHook hγ,
          YoungDiagram.removeRimHookRowLen_def]
        split_ifs
        · omega
        · omega
        · rw [hxh_eq]
          omega
        · omega
      · have hjne_idx : j ≠ γ.1 := fun hEq ↦ hjne (by subst hEq; rfl)
        rcases lt_or_gt_of_ne hjne_idx with hlt | hgt
        · refine ⟨j, ?_⟩
          rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_removeRimHook hγ,
            YoungDiagram.removeRimHookRowLen_def]
          split_ifs
          · rw [YoungDiagram.intBetaNumber_apply]
          · omega
        · by_cases hjcol : j < lam.colLen γ.2
          · refine ⟨j - 1, ?_⟩
            have hpos : 0 < lam.rowLen j := by
              have : γ.2 < lam.rowLen j :=
                YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hjcol)
              omega
            rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_removeRimHook hγ,
              YoungDiagram.removeRimHookRowLen_def]
            split_ifs with h1 h2 h3
            · omega
            · have hj1 : j - 1 + 1 = j := by omega
              rw [hj1, YoungDiagram.intBetaNumber_apply]
              omega
            · omega
            · omega
          · refine ⟨j, ?_⟩
            rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_removeRimHook hγ,
              YoungDiagram.removeRimHookRowLen_def]
            split_ifs
            · omega
            · omega
            · omega
            · rw [YoungDiagram.intBetaNumber_apply]
  exact ⟨hh_pos, hx_mem, hxh_not, hres, hset⟩

/-- Converse abacus move: if `x ∈ lam.shiftedBetaSet c` has residue `i + 1` and `x - h` is a gap
(`1 ≤ h`), then `lam` has an `h`-rim hook with hand residue `i` whose removal moves `x` to
`x - h`. -/
theorem exists_removeRimHook_of_abacus_move (e : ℕ) (c : ℤ) {lam : YoungDiagram} {h : ℕ}
    (hh : 1 ≤ h) {x : ℤ} {i : ZMod e} (hx : x ∈ lam.shiftedBetaSet c)
    (hxh : x - (h : ℤ) ∉ lam.shiftedBetaSet c) (hmod : (x : ZMod e) = i + 1) :
    ∃ γ ∈ lam, (lam.rimHookCells γ).card = h ∧ rimHookHandResidue e c lam γ = i ∧
      (lam.removeRimHook γ).shiftedBetaSet c =
        insert (x - (h : ℤ)) (lam.shiftedBetaSet c \ {x}) := by
  rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hx with ⟨a, ha⟩
  have hnot_range : lam.intBetaNumber a - (h : ℤ) ∉ Set.range lam.intBetaNumber := by
    rintro ⟨k, hk⟩
    apply hxh
    exact YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨k, by linarith⟩
  rcases (lam.exists_mem_and_hookLength_eq_iff a hh).mpr hnot_range with ⟨b, hab, hlen⟩
  refine ⟨(a, b), hab, ?_, ?_, ?_⟩
  · rw [YoungDiagram.card_rimHookCells_eq_hookLength hab, hlen]
  · have hrem := shiftedBetaSet_removeRimHook e c hab
    have hres : (x : ZMod e) = rimHookHandResidue e c lam (a, b) + 1 := by
      simpa only [ha] using hrem.2.2.2.1
    exact add_right_cancel (hres.symm.trans hmod)
  · have hrem := shiftedBetaSet_removeRimHook e c hab
    have hcard : (lam.rimHookCells (a, b)).card = h := by
      rw [YoungDiagram.card_rimHookCells_eq_hookLength hab, hlen]
    simpa only [ha, hcard] using hrem.2.2.2.2

/-- Abacus characterization of removable `h`-rim hooks with hand residue `i`. -/
theorem exists_rimHook_iff_abacus (e : ℕ) (c : ℤ) (lam : YoungDiagram) {h : ℕ} (hh : 1 ≤ h)
    (i : ZMod e) :
    (∃ γ ∈ lam, (lam.rimHookCells γ).card = h ∧ rimHookHandResidue e c lam γ = i) ↔
      ∃ x ∈ lam.shiftedBetaSet c, x - (h : ℤ) ∉ lam.shiftedBetaSet c ∧
        (x : ZMod e) = i + 1 := by
  constructor
  · rintro ⟨γ, hγ, hcard, hres⟩
    have hrem := shiftedBetaSet_removeRimHook e c hγ
    refine ⟨lam.intBetaNumber γ.1 + c, hrem.2.1, ?_, ?_⟩
    · simpa only [hcard] using hrem.2.2.1
    · rw [hrem.2.2.2.1, hres]
  · rintro ⟨x, hx, hxh, hmod⟩
    rcases exists_removeRimHook_of_abacus_move e c hh hx hxh hmod with ⟨γ, hγ, hcard, hres, _⟩
    exact ⟨γ, hγ, hcard, hres⟩

/-- If the `c`-charged abacus of `lam` contains a bead strictly to the right of its leftmost gap,
then `lam` is nonempty. -/
theorem ne_bot_of_leftmostGap_lt {c : ℤ} {lam : YoungDiagram} {x : ℤ}
    (hx : x ∈ lam.shiftedBetaSet c) (hmx : leftmostGap (lam.shiftedBetaSet c) < x) :
    lam ≠ ⊥ := by
  intro hbot
  subst hbot
  rw [leftmostGap_shiftedBetaSet, YoungDiagram.colLen_bot] at hmx
  rw [YoungDiagram.shiftedBetaSet_bot] at hx
  have hxle : x ≤ c := hx
  omega

/-- Criterion for a rim hook corresponding to moving a bead `x` to the leftmost gap `m` to have
exactly one node in column `0`: this holds if and only if `x = m + 1` or `m + 1 ∉ A`. -/
theorem card_rimHookCells_colZero_eq_one_iff {c : ℤ} {lam : YoungDiagram} {x : ℤ} {γ : ℕ × ℕ}
    (hmx : leftmostGap (lam.shiftedBetaSet c) < x)
    (hγ : γ ∈ lam)
    (hrem : (lam.removeRimHook γ).shiftedBetaSet c =
      insert (leftmostGap (lam.shiftedBetaSet c)) (lam.shiftedBetaSet c \ {x})) :
    ((lam.rimHookCells γ).filter fun p ↦ p.2 = 0).card = 1 ↔
      x = leftmostGap (lam.shiftedBetaSet c) + 1 ∨
        leftmostGap (lam.shiftedBetaSet c) + 1 ∉ lam.shiftedBetaSet c := by
  set A : Set ℤ := lam.shiftedBetaSet c
  set m : ℤ := leftmostGap A
  set B : Set ℤ := (lam.removeRimHook γ).shiftedBetaSet c
  have hcol := colLen_removeRimHook_add_card_colZero hγ
  have hm_eq : m = c - (lam.colLen 0 : ℤ) + 1 := leftmostGap_shiftedBetaSet c lam
  have hmB_eq : leftmostGap B = c - ((lam.removeRimHook γ).colLen 0 : ℤ) + 1 :=
    leftmostGap_shiftedBetaSet c (lam.removeRimHook γ)
  have hle_B : ∀ q ≤ m, q ∈ B := by
    intro q hq
    rw [hrem]
    rcases eq_or_lt_of_le hq with rfl | hlt
    · exact Set.mem_insert m _
    · refine Set.mem_insert_of_mem m ⟨?_, fun hqx ↦ by
        rw [Set.mem_singleton_iff] at hqx
        dsimp only [m, A] at hlt
        omega⟩
      have hlA := isLeast_leftmostGap_of_isMayaSet (Abacus.isMayaSet_shiftedBetaSet c lam)
      by_contra hqnot
      have hle := hlA.2 hqnot
      dsimp only [m, A] at hlt
      omega
  have hcard_iff : ((lam.rimHookCells γ).filter fun p ↦ p.2 = 0).card = 1 ↔
      leftmostGap B = m + 1 := by
    omega
  have hgap_iff : leftmostGap B = m + 1 ↔ m + 1 ∉ B := by
    have hlB := isLeast_leftmostGap_of_isMayaSet
      (Abacus.isMayaSet_shiftedBetaSet c (lam.removeRimHook γ))
    constructor
    · intro hEq
      rw [← hEq]
      exact hlB.1
    · intro hnot
      have hleast : IsLeast {z : ℤ | z ∉ B} (m + 1) := by
        refine ⟨hnot, fun z hz ↦ ?_⟩
        by_contra hlt
        exact hz (hle_B z (by omega))
      rw [leftmostGap_def]
      exact hleast.csInf_eq
  rw [hcard_iff, hgap_iff, hrem]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro hnot
    by_cases hmem : m + 1 ∈ A
    · left
      by_contra hne
      exact hnot (Or.inr ⟨hmem, fun heq ↦ hne heq.symm⟩)
    · exact Or.inr hmem
  · rintro (hEq | hnot) (hcontra | ⟨hmem, hne⟩)
    · omega
    · exact hne hEq.symm
    · omega
    · exact hnot hmem

/-! ### Partition-level inductive procedure (Theorem C) -/

/-- `IsValidAddedRimHook e c res lam mu` holds when `mu` is obtained from `lam` by adding a rim
hook that has exactly one node in column `0` (below the first column of `lam`) and `c`-charged
hand residue `res`. -/
def IsValidAddedRimHook (e : ℕ) (c : ℤ) (res : ZMod e) (lam mu : YoungDiagram) : Prop :=
  ∃ γ ∈ mu, mu.removeRimHook γ = lam ∧
    ((mu.rimHookCells γ).filter fun p ↦ p.2 = 0).card = 1 ∧
    rimHookHandResidue e c mu γ = res

/-- Definitional characterization of `IsValidAddedRimHook`. -/
theorem isValidAddedRimHook_def (e : ℕ) (c : ℤ) (res : ZMod e) (lam mu : YoungDiagram) :
    IsValidAddedRimHook e c res lam mu ↔
      ∃ γ ∈ mu, mu.removeRimHook γ = lam ∧
        ((mu.rimHookCells γ).filter fun p ↦ p.2 = 0).card = 1 ∧
        rimHookHandResidue e c mu γ = res :=
  Iff.rfl

/-- Cardinality formula for an abacus move from `leftmostGap (lam.shiftedBetaSet c) - 1` to a gap
`z ∉ lam.shiftedBetaSet c`. -/
theorem card_eq_add_toNat_of_shiftedBetaSet_eq_move {c : ℤ} {lam mu : YoungDiagram} {z : ℤ}
    (hz : z ∉ lam.shiftedBetaSet c)
    (hmu : mu.shiftedBetaSet c =
      insert z (lam.shiftedBetaSet c \ {leftmostGap (lam.shiftedBetaSet c) - 1})) :
    mu.card = lam.card + (z - (leftmostGap (lam.shiftedBetaSet c) - 1)).toNat := by
  have hA := Abacus.isMayaSet_shiftedBetaSet c lam
  have htwo := procedure_two_moves hA hz
  set y : ℤ := leftmostGap (lam.shiftedBetaSet c) - 1
  set h : ℕ := (z - y).toNat
  have hyA : y ∈ lam.shiftedBetaSet c := htwo.1
  have hyz : y < z := htwo.2.1
  have hh_pos : 1 ≤ h := by omega
  have hzh : z - (h : ℤ) = y := by omega
  have hz_mu : z ∈ mu.shiftedBetaSet c := by
    rw [hmu]
    exact Set.mem_insert z _
  have hy_not_mu : z - (h : ℤ) ∉ mu.shiftedBetaSet c := by
    rw [hzh, hmu]
    exact htwo.2.2.1
  have hmod1 : (z : ZMod 1) = (0 : ZMod 1) + 1 := Subsingleton.elim _ _
  rcases exists_removeRimHook_of_abacus_move 1 c hh_pos hz_mu hy_not_mu hmod1 with
    ⟨γ, hγ, hcard, _, hrem_set⟩
  have hback :
      insert (z - (h : ℤ)) (mu.shiftedBetaSet c \ {z}) = lam.shiftedBetaSet c := by
    rw [hzh, hmu]
    ext q
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨rfl | ⟨hqA, _⟩, hqz⟩)
      · exact hyA
      · exact False.elim (hqz rfl)
      · exact hqA
    · intro hqA
      by_cases hqy : q = y
      · exact Or.inl hqy
      · exact Or.inr ⟨Or.inr ⟨hqA, hqy⟩, fun hqz ↦ hz (hqz ▸ hqA)⟩
  rw [hback] at hrem_set
  have hrem_eq : mu.removeRimHook γ = lam := (YoungDiagram.shiftedBetaSet_inj.mp hrem_set).2
  have hsum := YoungDiagram.card_removeRimHook_add_hookLength hγ
  rw [hrem_eq, ← YoungDiagram.card_rimHookCells_eq_hookLength hγ, hcard] at hsum
  exact hsum.symm

/-- Abacus characterization of `IsValidAddedRimHook`: adding a rim hook with one node in column `0`
and hand residue `res` corresponds precisely to moving the bead at
`leftmostGap (lam.shiftedBetaSet c) - 1` to a gap `z ∉ lam.shiftedBetaSet c` with
`(z : ZMod e) = res + 1`. -/
theorem isValidAddedRimHook_iff_abacus_move (e : ℕ) (c : ℤ) (res : ZMod e)
    (lam mu : YoungDiagram) :
    IsValidAddedRimHook e c res lam mu ↔
      ∃ z : ℤ, z ∉ lam.shiftedBetaSet c ∧ (z : ZMod e) = res + 1 ∧
        mu.shiftedBetaSet c =
          insert z (lam.shiftedBetaSet c \ {leftmostGap (lam.shiftedBetaSet c) - 1}) := by
  set A : Set ℤ := lam.shiftedBetaSet c
  set y : ℤ := leftmostGap A - 1
  constructor
  · rintro ⟨γ, hγ, hrem, hcol1, hres⟩
    have hmove := shiftedBetaSet_removeRimHook e c hγ
    set z : ℤ := mu.intBetaNumber γ.1 + c
    set h : ℕ := (mu.rimHookCells γ).card
    have hh_pos : 1 ≤ h := hmove.1
    have hz_mu : z ∈ mu.shiftedBetaSet c := hmove.2.1
    have hzh_not : z - (h : ℤ) ∉ mu.shiftedBetaSet c := hmove.2.2.1
    have hz_mod : (z : ZMod e) = res + 1 := by
      rw [hmove.2.2.2.1, hres]
    have hA_eq : A = insert (z - (h : ℤ)) (mu.shiftedBetaSet c \ {z}) := by
      simpa only [A, hrem] using hmove.2.2.2.2
    have hcol_mu : mu.colLen 0 = lam.colLen 0 + 1 := by
      have hc := colLen_removeRimHook_add_card_colZero hγ
      rw [hrem, hcol1] at hc
      omega
    have hγ2 : γ.2 = 0 := by
      have hne : ((mu.rimHookCells γ).filter fun p ↦ p.2 = 0).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨p, hp⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_rim, hp2⟩
      have hle2 := ((mem_rimHookCells_iff_paper hγ p).mp hp_rim).2.2.1
      omega
    have hzh_eq_y : z - (h : ℤ) = y := by
      have hhook : mu.intBetaNumber γ.1 - ((γ.2 : ℤ) + 1 - (mu.colLen γ.2 : ℤ)) =
          (mu.hookLength γ : ℤ) := mu.hookLength_int_eq_intBetaNumber_sub hγ
      have hh_eq : h = mu.hookLength γ := YoungDiagram.card_rimHookCells_eq_hookLength hγ
      have hm_lam : leftmostGap A = c - (lam.colLen 0 : ℤ) + 1 :=
        leftmostGap_shiftedBetaSet c lam
      rw [hγ2, hcol_mu] at hhook
      dsimp only [y, z]
      rw [hh_eq]
      omega
    have hz_not_A : z ∉ A := by
      rw [hA_eq]
      rintro (h1 | ⟨_, h2⟩)
      · omega
      · exact h2 rfl
    refine ⟨z, hz_not_A, hz_mod, ?_⟩
    rw [hA_eq, hzh_eq_y]
    ext q
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hq
      by_cases hqz : q = z
      · exact Or.inl hqz
      · exact Or.inr ⟨Or.inr ⟨hq, hqz⟩, fun hqy ↦ hzh_not (hzh_eq_y.symm ▸ (hqy ▸ hq))⟩
    · rintro (rfl | ⟨rfl | ⟨hq, _⟩, hqy⟩)
      · exact hz_mu
      · exact False.elim (hqy rfl)
      · exact hq
  · rintro ⟨z, hz_not, hz_mod, hmu_set⟩
    have hA : Abacus.IsMayaSet A := Abacus.isMayaSet_shiftedBetaSet c lam
    have htwo := procedure_two_moves hA hz_not
    have hyA : y ∈ A := htwo.1
    have hyz : y < z := htwo.2.1
    set h : ℕ := (z - y).toNat
    have hh_pos : 1 ≤ h := by omega
    have hzh : z - (h : ℤ) = y := by omega
    have hz_mu : z ∈ mu.shiftedBetaSet c := by
      rw [hmu_set]
      exact Set.mem_insert z _
    have hy_not_mu : z - (h : ℤ) ∉ mu.shiftedBetaSet c := by
      rw [hzh, hmu_set]
      exact htwo.2.2.1
    rcases exists_removeRimHook_of_abacus_move e c hh_pos hz_mu hy_not_mu hz_mod with
      ⟨γ, hγ, _, hres, hrem_set⟩
    have hrem_back : insert y (mu.shiftedBetaSet c \ {z}) = A := by
      rw [hmu_set]
      ext q
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨rfl | ⟨hqA, _⟩, hqz⟩)
        · exact hyA
        · exact False.elim (hqz rfl)
        · exact hqA
      · intro hqA
        by_cases hqy : q = y
        · exact Or.inl hqy
        · exact Or.inr ⟨Or.inr ⟨hqA, hqy⟩, fun hqz ↦ hz_not (hqz ▸ hqA)⟩
    have hrem_eq : mu.removeRimHook γ = lam := by
      have hEq : (mu.removeRimHook γ).shiftedBetaSet c = lam.shiftedBetaSet c := by
        rw [hrem_set, hzh, hrem_back]
      exact (YoungDiagram.shiftedBetaSet_inj.mp hEq).2
    have hgap_mu : leftmostGap (mu.shiftedBetaSet c) = y := by
      rw [hmu_set]
      exact leftmostGap_insert_sdiff_pred_leftmostGap hA hz_not
    have hcol1 : ((mu.rimHookCells γ).filter fun p ↦ p.2 = 0).card = 1 := by
      rw [card_rimHookCells_colZero_eq_one_iff (c := c) (x := z) (by omega) hγ
        (by rw [hgap_mu, ← hzh]; exact hrem_set)]
      rw [hgap_mu, hmu_set]
      by_cases hEq : z = y + 1
      · exact Or.inl hEq
      · right
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_and]
        refine ⟨fun h1 ↦ hEq h1.symm, fun hmem _ ↦ ?_⟩
        have hlA := isLeast_leftmostGap_of_isMayaSet hA
        have hy1 : y + 1 = leftmostGap A := by omega
        rw [hy1] at hmem
        exact hlA.1 hmem
    exact ⟨γ, hγ, hrem_eq, hcol1, hres⟩

private theorem exists_diag_shiftedBetaSet_eq_move (c : ℤ) (lam : YoungDiagram) {y z : ℤ}
    (hy : y ∈ lam.shiftedBetaSet c) (hz : z ∉ lam.shiftedBetaSet c) :
    ∃ mu : YoungDiagram, mu.shiftedBetaSet c = insert z (lam.shiftedBetaSet c \ {y}) := by
  set A : Set ℤ := lam.shiftedBetaSet c
  set B : Set ℤ := insert z (A \ {y})
  have hB : Abacus.IsMayaSet B := by
    rcases Abacus.isMayaSet_iff.mp (Abacus.isMayaSet_shiftedBetaSet c lam) with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [Abacus.isMayaSet_iff]
    refine ⟨⟨min a (y - 1), fun q hq ↦ ?_⟩, ⟨max b z, fun q hq ↦ ?_⟩⟩
    · exact Set.mem_insert_of_mem z ⟨ha q (le_trans hq (min_le_left _ _)), fun hqy ↦ by
        rw [Set.mem_singleton_iff] at hqy
        have := le_trans hq (min_le_right _ _)
        omega⟩
    · rcases hq with rfl | ⟨hqA, _⟩
      · exact le_max_right b q
      · exact le_trans (hb q hqA) (le_max_left b z)
  set K : ℤ := min (c - (lam.colLen 0 : ℤ)) (min y z) - 1
  have hK_le : K ≤ c - (lam.colLen 0 : ℤ) := by
    have := min_le_left (c - (lam.colLen 0 : ℤ)) (min y z)
    omega
  have hK_lt_y : K < y := by
    have := le_trans (min_le_right (c - (lam.colLen 0 : ℤ)) (min y z)) (min_le_left y z)
    omega
  have hK_lt_z : K < z := by
    have := le_trans (min_le_right (c - (lam.colLen 0 : ℤ)) (min y z)) (min_le_right y z)
    omega
  have hK_A : ∀ q ≤ K, q ∈ A := (forall_le_mem_shiftedBetaSet_iff c K lam).mpr hK_le
  have hK_B : ∀ q ≤ K, q ∈ B := fun q hq ↦
    Set.mem_insert_of_mem z ⟨hK_A q hq, fun hqy ↦ by
      rw [Set.mem_singleton_iff] at hqy
      omega⟩
  have hSfin : (Set.Ioi K ∩ A).Finite := finite_inter_Ioi_shiftedBetaSet c K lam
  have hyS : y ∈ Set.Ioi K ∩ A := ⟨hK_lt_y, hy⟩
  have hzS : z ∉ Set.Ioi K ∩ A := fun h ↦ hz h.2
  have hSB : Set.Ioi K ∩ B = insert z ((Set.Ioi K ∩ A) \ {y}) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, B]
    constructor
    · rintro ⟨hqK, rfl | ⟨hqA, hqy⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hqK, hqA⟩, hqy⟩
    · rintro (rfl | ⟨⟨hqK, hqA⟩, hqy⟩)
      · exact ⟨hK_lt_z, Or.inl rfl⟩
      · exact ⟨hqK, Or.inr ⟨hqA, hqy⟩⟩
  have hcard_eq : (Set.Ioi K ∩ B).ncard = (Set.Ioi K ∩ A).ncard := by
    have hdiff_fin : ((Set.Ioi K ∩ A) \ {y}).Finite := hSfin.sdiff
    have h1 : (insert z ((Set.Ioi K ∩ A) \ {y})).ncard =
        ((Set.Ioi K ∩ A) \ {y}).ncard + 1 :=
      Set.ncard_insert_of_notMem (fun h ↦ hzS h.1) hdiff_fin
    have h2 : (Set.Ioi K ∩ A).ncard = ((Set.Ioi K ∩ A) \ {y}).ncard + 1 := by
      have hre : insert y ((Set.Ioi K ∩ A) \ {y}) = Set.Ioi K ∩ A :=
        Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hyS)
      conv_lhs => rw [← hre]
      exact Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl) hdiff_fin
    rw [hSB, h1, h2]
  have hcharge : chargeOfAbacus hB = c := by
    have hcB := chargeOfAbacus_eq_add_ncard_inter_Ioi hB hK_B
    have hcA := ncard_inter_Ioi_shiftedBetaSet c lam hK_le
    rw [hcard_eq] at hcB
    change (Set.Ioi K ∩ A).ncard = (c - K).toNat at hcA
    omega
  refine ⟨diagOfAbacus hB, ?_⟩
  rw [← hcharge, shiftedBetaSet_diagOfAbacus]

/-- Main inductive partition procedure (Theorem C): for `w ∈ affineSymmSubgroup e` and
`1 ≤ c < e`, there is a unique smallest partition `mu` obtained from `w • ⊥` (at charge `c - 1`)
by adding a rim hook with exactly one node in column `0` and `(c - 1)`-charged hand residue
`w(c) - 1 (mod e)`, and deleting the first column of `mu` produces `w • ⊥` at charge `c`. -/
theorem theorem_procedure_partitions {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) {c : ℕ} (hc1 : 1 ≤ c) (hce : c < e) :
    let cPrev : ℤ := ((c - 1 : ℕ) : ℤ)
    let lamPrev : YoungDiagram := affAct e cPrev w ⊥
    let lamCurr : YoungDiagram := affAct e (c : ℤ) w ⊥
    let handRes : ZMod e := (((w : AffinePerm e) (c : ℤ) - 1 : ℤ) : ZMod e)
    (∃! mu : YoungDiagram,
      IsValidAddedRimHook e cPrev handRes lamPrev mu ∧
        ∀ mu' : YoungDiagram, IsValidAddedRimHook e cPrev handRes lamPrev mu' →
          mu.card ≤ mu'.card) ∧
    ∀ mu : YoungDiagram,
      IsValidAddedRimHook e cPrev handRes lamPrev mu →
      (∀ mu' : YoungDiagram, IsValidAddedRimHook e cPrev handRes lamPrev mu' →
        mu.card ≤ mu'.card) →
      dropFirstCol mu = lamCurr := by
  dsimp only
  set cPrev : ℤ := ((c - 1 : ℕ) : ℤ)
  set lamPrev : YoungDiagram := affAct e cPrev w ⊥
  set lamCurr : YoungDiagram := affAct e (c : ℤ) w ⊥
  set z₀ : ℤ := (w : AffinePerm e) (c : ℤ)
  set handRes : ZMod e := ((z₀ - 1 : ℤ) : ZMod e)
  set A : Set ℤ := lamPrev.shiftedBetaSet cPrev
  set y : ℤ := leftmostGap A - 1
  have hA_eq : A = abacusWindowSeq e w (c - 1) :=
    shiftedBetaSet_affAct_bot_eq_abacusWindowSeq w (c - 1)
  have hleast := isLeast_gap_zmod_abacusWindowSeq_self w hc1 hce
  have hz₀_not : z₀ ∉ A := by
    rw [hA_eq]
    exact hleast.1
  have hz₀_le : ∀ z : ℤ, z ∉ A → (z : ZMod e) = (z₀ : ZMod e) → z₀ ≤ z := fun z hz hmod ↦
    hleast.2.2 ⟨by rwa [← hA_eq], hmod⟩
  have hA_maya : Abacus.IsMayaSet A := Abacus.isMayaSet_shiftedBetaSet cPrev lamPrev
  have htwo := procedure_two_moves hA_maya hz₀_not
  have hyA : y ∈ A := htwo.1
  have hyz₀ : y < z₀ := htwo.2.1
  have hz₀_mod : (z₀ : ZMod e) = handRes + 1 := by
    dsimp only [handRes]
    push_cast
    ring
  rcases exists_diag_shiftedBetaSet_eq_move cPrev lamPrev hyA hz₀_not with ⟨mu₀, hmu₀⟩
  have hvalid₀ : IsValidAddedRimHook e cPrev handRes lamPrev mu₀ :=
    (isValidAddedRimHook_iff_abacus_move e cPrev handRes lamPrev mu₀).mpr
      ⟨z₀, hz₀_not, hz₀_mod, hmu₀⟩
  have hcard₀ : mu₀.card = lamPrev.card + (z₀ - y).toNat :=
    card_eq_add_toNat_of_shiftedBetaSet_eq_move hz₀_not hmu₀
  have hmin₀ : ∀ mu' : YoungDiagram, IsValidAddedRimHook e cPrev handRes lamPrev mu' →
      mu₀.card ≤ mu'.card := by
    intro mu' hvalid'
    rcases (isValidAddedRimHook_iff_abacus_move e cPrev handRes lamPrev mu').mp hvalid' with
      ⟨z', hz'_not, hz'_mod, hmu'⟩
    have hz₀_le_z' : z₀ ≤ z' := hz₀_le z' hz'_not (hz'_mod.trans hz₀_mod.symm)
    have hcard' : mu'.card = lamPrev.card + (z' - y).toNat :=
      card_eq_add_toNat_of_shiftedBetaSet_eq_move hz'_not hmu'
    omega
  have huniq : ∀ mu' : YoungDiagram,
      IsValidAddedRimHook e cPrev handRes lamPrev mu' →
      (∀ mu'' : YoungDiagram, IsValidAddedRimHook e cPrev handRes lamPrev mu'' →
        mu'.card ≤ mu''.card) →
      mu' = mu₀ := by
    intro mu' hvalid' hmin'
    rcases (isValidAddedRimHook_iff_abacus_move e cPrev handRes lamPrev mu').mp hvalid' with
      ⟨z', hz'_not, hz'_mod, hmu'⟩
    have hz₀_le_z' : z₀ ≤ z' := hz₀_le z' hz'_not (hz'_mod.trans hz₀_mod.symm)
    have hcard' : mu'.card = lamPrev.card + (z' - y).toNat :=
      card_eq_add_toNat_of_shiftedBetaSet_eq_move hz'_not hmu'
    have hle_back : mu'.card ≤ mu₀.card := hmin' mu₀ hvalid₀
    have hz'_eq : z' = z₀ := by omega
    rw [hz'_eq] at hmu'
    exact (YoungDiagram.shiftedBetaSet_inj.mp (hmu'.trans hmu₀.symm)).2
  have hdrop₀ : dropFirstCol mu₀ = lamCurr := by
    have hc_eq : cPrev + 1 = (c : ℤ) := by
      dsimp only [cPrev]
      omega
    have hgap_mu₀ : leftmostGap (mu₀.shiftedBetaSet cPrev) = y := by
      rw [hmu₀]
      exact leftmostGap_insert_sdiff_pred_leftmostGap hA_maya hz₀_not
    have hbeta : (dropFirstCol mu₀).shiftedBetaSet (c : ℤ) = lamCurr.shiftedBetaSet (c : ℤ) := by
      rw [← hc_eq, shiftedBetaSet_dropFirstCol_add_one cPrev mu₀, hgap_mu₀, hmu₀,
        ← htwo.2.2.2, hc_eq]
      exact (shiftedBetaSet_affAct_bot_eq_insert_pred w hc1).symm
    exact (YoungDiagram.shiftedBetaSet_inj.mp hbeta).2
  refine ⟨⟨mu₀, ⟨hvalid₀, hmin₀⟩, fun mu' ⟨hv', hm'⟩ ↦ huniq mu' hv' hm'⟩, ?_⟩
  intro mu hv hm
  rw [huniq mu hv hm]
  exact hdrop₀

/-- Direct corollary of `theorem_procedure_partitions`: for any minimal valid added rim hook `mu`
over `affAct e ((c - 1 : ℕ) : ℤ) w ⊥`, deleting its first column yields `affAct e (c : ℤ) w ⊥`. -/
theorem dropFirstCol_eq_affAct_of_isMin_addedRimHook {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) {c : ℕ} (hc1 : 1 ≤ c) (hce : c < e) {mu : YoungDiagram}
    (hvalid : IsValidAddedRimHook e ((c - 1 : ℕ) : ℤ)
      ((((w : AffinePerm e) (c : ℤ) - 1 : ℤ) : ZMod e))
      (affAct e ((c - 1 : ℕ) : ℤ) w ⊥) mu)
    (hmin : ∀ mu' : YoungDiagram,
      IsValidAddedRimHook e ((c - 1 : ℕ) : ℤ)
        ((((w : AffinePerm e) (c : ℤ) - 1 : ℤ) : ZMod e))
        (affAct e ((c - 1 : ℕ) : ℤ) w ⊥) mu' →
      mu.card ≤ mu'.card) :
    dropFirstCol mu = affAct e (c : ℤ) w ⊥ :=
  (theorem_procedure_partitions w hc1 hce).2 mu hvalid hmin

end Papers.arxiv_2503_06975
