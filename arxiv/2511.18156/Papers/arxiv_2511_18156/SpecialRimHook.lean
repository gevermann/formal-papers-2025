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

public import PaperLib.Combinatorics.Young.RimHookRemoval
public import Papers.arxiv_2511_18156.Tableaux
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Special Rim Hook Tableaux, Associated Permutations, and Jacobi--Trudi

Formalizes Sections 6.1–6.2 of Allen, Celano, and Mason (`arXiv:2511.18156v1`): `SRT_λ`,
`lem:uniqueDiagonals`, `def:findperm` (`permSRT`), `eq:permSRT-recurrence`,
`thm:SRT-and-Permutations`, `lem:SRT-sizes-perm`, `cor:SRT-Perm-wt-preserving-bijection`, and
the Eğecioğlu--Remmel Jacobi--Trudi corollary (`EgeRem90`, Theorem 1) under standard Lean axioms.
All coordinates `(i, j) : ℕ × ℕ` are 0-based with `cellDiag (i, j) := (i : ℤ) - (j : ℤ)`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2511_18156

open Finset
open Equiv (Perm)
open Equiv.Perm (viaFintypeEmbedding_apply_notMem_range viaFintypeEmbedding_apply_image
  viaFintypeEmbedding_sign)
open YoungDiagram (rowLen_lt_of_rimHookRows_eq_Icc mem_iff_lt_rowLen mem_iff_lt_colLen mem_cells
  ofPartition colLen_zero_ofPartition rowLen_ofPartition mem_rimHookRows rowLen_removeRimHook
  removeRimHookRowLen_def removeRimHook_le rimHookRows_removeRimHook lt_colLen_zero_of_mem
  cells_subset_iff card_eq_sum_range_rowLen card_ofPartition rimHookTopLeftCell
  rimHookTopLeftCell_coe removeRimHook_rimHookTopLeftCell)

/-! ### Rim Hook Cells, Geometry, and 2-Hook Step Lemma -/
section RimHookGeometry
variable {g : Finset (ℕ × ℕ)}

/-- A finite set of 0-based cells `g` is a *rim hook* if `g = μ.cells \ ν.cells`. -/
def IsRimHookCells (g : Finset (ℕ × ℕ)) : Prop :=
  ∃ μ ν : YoungDiagram, μ.IsRimHook ν ∧ g = μ.cells \ ν.cells
/-- A *special rim hook* is a rim hook cell set containing at least one cell in column `0`. -/
def IsSpecialRimHookCells (g : Finset (ℕ × ℕ)) : Prop := IsRimHookCells g ∧ ∃ r : ℕ, (r, 0) ∈ g
private lemma rlt {μ ν : YoungDiagram} {a b r : ℕ} (hr : μ.rimHookRows ν = Icc a b) (h1 : a ≤ r)
    (h2 : r ≤ b) : ν.rowLen r < μ.rowLen r := rowLen_lt_of_rimHookRows_eq_Icc hr h1 h2
private lemma mrl {μ : YoungDiagram} {i j : ℕ} : (i, j) ∈ μ ↔ j < μ.rowLen i := mem_iff_lt_rowLen
private lemma mcl {μ : YoungDiagram} {i j : ℕ} : (i, j) ∈ μ ↔ i < μ.colLen j := mem_iff_lt_colLen
private lemma mc {μ : YoungDiagram} {c : ℕ × ℕ} : c ∈ μ.cells ↔ c ∈ μ := mem_cells c
private lemma rhcEq {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) : μ.rimHookCells x =
    μ.cells \ (μ.removeRimHook x).cells := by rw [μ.rimHookCells_def, ite_eq_left hx]
private lemma msd {μ ν : YoungDiagram} {r c : ℕ} : (r, c) ∈ μ.cells \ ν.cells ↔
    ν.rowLen r ≤ c ∧ c < μ.rowLen r := by simp [mem_cells, mem_iff_lt_rowLen, and_comm]
private lemma rowLen_rem_last {μ : YoungDiagram} {r : ℕ} (hr : (r, 0) ∈ μ) :
    (μ.removeRimHook (r, 0)).rowLen (μ.colLen 0 - 1) = 0 := by
  have := mcl.mp hr; rw [rowLen_removeRimHook hr, removeRimHookRowLen_def]
  dsimp; split_ifs <;> omega
private lemma colLen_rem_le {k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 = k + 1) {r : ℕ}
    (hr : r ≤ k) : (μ.removeRimHook (r, 0)).colLen 0 ≤ k := not_lt.mp fun hn ↦ by
  have := mrl.mp (mcl.mpr hn)
  rw [show k = μ.colLen 0 - 1 by omega, rowLen_rem_last (mcl.mpr (by omega))] at this; omega
theorem isRimHookCells_rimHookCells {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    IsRimHookCells (μ.rimHookCells x) :=
  ⟨μ, μ.removeRimHook x, μ.isRimHook_removeRimHook hx, rhcEq hx⟩
theorem isSpecialRimHookCells_rimHookCells {μ : YoungDiagram} {r : ℕ} (hr : (r, 0) ∈ μ) :
    IsSpecialRimHookCells (μ.rimHookCells (r, 0)) := by
  have hc := mcl.mp hr; refine ⟨isRimHookCells_rimHookCells hr, μ.colLen 0 - 1,
    YoungDiagram.mem_rimHookCells.mpr ⟨hr, mcl.mpr (by omega), fun hm ↦ by
      have := mrl.mp hm; rw [rowLen_rem_last hr] at this; omega⟩⟩

/-- The 0-based diagonal `i - j` of a grid cell `(i, j)`. -/
def cellDiag (c : ℕ × ℕ) : ℤ := (c.1 : ℤ) - (c.2 : ℤ)
@[simp] theorem cellDiag_mk (i j : ℕ) : cellDiag (i, j) = (i : ℤ) - (j : ℤ) := rfl
/-- Minimum row index of `g` (`0` if empty). -/
def initRow (g : Finset (ℕ × ℕ)) : ℕ :=
  if h : g.Nonempty then (g.image Prod.fst).min' (h.image _) else 0
/-- Maximum column index in `initRow g` (`0` if empty). -/
def initCol (g : Finset (ℕ × ℕ)) : ℕ := if h : (g.filter fun c ↦ c.1 = initRow g).Nonempty
  then ((g.filter fun c ↦ c.1 = initRow g).image Prod.snd).max' (h.image _) else 0
/-- Northeastern-most (initial) cell of `g`. -/
def initCell (g : Finset (ℕ × ℕ)) : ℕ × ℕ := (initRow g, initCol g)
/-- Diagonal `i - j` of `initCell g`. -/
def initDiag (g : Finset (ℕ × ℕ)) : ℤ := cellDiag (initCell g)
/-- Maximum row index of `g` (`0` if empty). -/
def termRow (g : Finset (ℕ × ℕ)) : ℕ :=
  if h : g.Nonempty then (g.image Prod.fst).max' (h.image _) else 0
/-- Minimum column index in `termRow g` (`0` if empty). -/
def termCol (g : Finset (ℕ × ℕ)) : ℕ := if h : (g.filter fun c ↦ c.1 = termRow g).Nonempty
  then ((g.filter fun c ↦ c.1 = termRow g).image Prod.snd).min' (h.image _) else 0
/-- Southwestern-most (terminal) cell of `g`. -/
def termCell (g : Finset (ℕ × ℕ)) : ℕ × ℕ := (termRow g, termCol g)
/-- Defining equation of `termCell`. -/
theorem termCell_def (g : Finset (ℕ × ℕ)) : termCell g = (termRow g, termCol g) := rfl
/-- Diagonal `i - j` of `termCell g`. -/
def termDiag (g : Finset (ℕ × ℕ)) : ℤ := cellDiag (termCell g)

private lemma rhSpec (hg : IsRimHookCells g) : ∃ μ ν : YoungDiagram, μ.IsRimHook ν ∧
    g = μ.cells \ ν.cells ∧ μ.rimHookRows ν = Icc (initRow g) (termRow g) ∧ initRow g ≤ termRow g ∧
    initCol g = μ.rowLen (initRow g) - 1 ∧ termCol g = ν.rowLen (termRow g) := by
  obtain ⟨μ, ν, hrim, rfl⟩ := hg; obtain ⟨a, b, hab, hr⟩ := hrim.exists_rimHookRows_eq_Icc
  let S := μ.cells \ ν.cells
  have hi : S.image Prod.fst = Icc a b := by
    ext i; simp only [S, mem_image, Prod.exists, msd, ← hr, mem_rimHookRows]
    exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h.1.trans_lt h.2, fun h ↦ ⟨i, ν.rowLen i, ⟨le_rfl, h⟩, rfl⟩⟩
  have hne : S.Nonempty := ⟨_, msd.mpr ⟨le_rfl, rlt hr le_rfl hab⟩⟩
  have ha : initRow S = a := by
    rw [initRow, dite_eq_left hne, min'_eq_iff, hi]
    exact ⟨mem_Icc.mpr ⟨le_rfl, hab⟩, fun _ hx ↦ (mem_Icc.mp hx).1⟩
  have hb : termRow S = b := by rw [termRow, dite_eq_left hne, max'_eq_iff, hi]; simp [hab]
  have hrow r : (S.filter (·.1 = r)).image Prod.snd = Ico (ν.rowLen r) (μ.rowLen r) := by
    ext j; simp only [S, mem_image, mem_filter, Prod.exists, msd, mem_Ico]
    exact ⟨fun ⟨_, _, ⟨h, rfl⟩, rfl⟩ ↦ h, fun h ↦ ⟨r, j, ⟨h, rfl⟩, rfl⟩⟩
  have hner r h1 h2 : (S.filter (·.1 = r)).Nonempty :=
    ⟨(r, ν.rowLen r), mem_filter.mpr ⟨msd.mpr ⟨le_rfl, rlt hr h1 h2⟩, rfl⟩⟩
  refine ⟨μ, ν, hrim, rfl, ha ▸ hb ▸ hr, ha ▸ hb ▸ hab, ?_, ?_⟩
  · rw [initCol, dite_eq_left (ha ▸ hner a le_rfl hab), max'_eq_iff, ha, hrow a]
    have := rlt hr le_rfl hab
    exact ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun _ hj ↦ by have := mem_Ico.mp hj; omega⟩
  · rw [termCol, dite_eq_left (hb ▸ hner b hab le_rfl), min'_eq_iff, hb, hrow b]
    exact ⟨mem_Ico.mpr ⟨le_rfl, rlt hr hab le_rfl⟩, fun _ hj ↦ (mem_Ico.mp hj).1⟩

theorem initCell_mem (hg : IsRimHookCells g) : initCell g ∈ g := by
  obtain ⟨_, _, _, rfl, hr, hle, hc, _⟩ := rhSpec hg; have := rlt hr le_rfl hle
  rw [initCell, hc, msd]; omega
theorem nonempty_of_isRimHookCells (hg : IsRimHookCells g) : g.Nonempty := ⟨_, initCell_mem hg⟩
theorem termCell_mem (hg : IsRimHookCells g) : termCell g ∈ g := by
  obtain ⟨_, _, _, rfl, hr, hle, _, hc⟩ := rhSpec hg; have := rlt hr hle le_rfl
  rw [termCell, hc, msd]; omega
theorem initRow_le_fst {c : ℕ × ℕ} (hc : c ∈ g) : initRow g ≤ c.1 := by
  rw [initRow, dite_eq_left ⟨c, hc⟩]; exact min'_le _ _ (mem_image_of_mem _ hc)
theorem fst_le_termRow {c : ℕ × ℕ} (hc : c ∈ g) : c.1 ≤ termRow g := by
  rw [termRow, dite_eq_left ⟨c, hc⟩]; exact le_max' _ _ (mem_image_of_mem _ hc)
theorem termCol_eq_zero_of_isSpecial (hg : IsSpecialRimHookCells g) : termCol g = 0 := by
  obtain ⟨hrc, r, hr⟩ := hg; obtain ⟨_, ν, _, hEq, _, _, _, hc⟩ := rhSpec hrc
  have := fst_le_termRow hr; rw [hEq, msd] at hr; have := ν.rowLen_anti r _ ‹_›; omega
theorem termCell_of_isSpecial (hg : IsSpecialRimHookCells g) : termCell g = (termRow g, 0) :=
  Prod.ext rfl (termCol_eq_zero_of_isSpecial hg)
private lemma term_zero_mem (hg : IsSpecialRimHookCells g) : (termRow g, 0) ∈ g :=
  termCell_of_isSpecial hg ▸ termCell_mem hg.1
@[simp] theorem termDiag_of_isSpecial (hg : IsSpecialRimHookCells g) : termDiag g = termRow g := by
  rw [termDiag, termCell_of_isSpecial hg, cellDiag_mk, Nat.cast_zero, sub_zero]
/-- Total number of cells of a rim hook equals `termDiag g - initDiag g + 1`. -/
theorem card_isRimHookCells (hg : IsRimHookCells g) :
    (g.card : ℤ) = termDiag g - initDiag g + 1 := by
  obtain ⟨μ, ν, hrim, hEq, hr, hle, hi, ht⟩ := rhSpec hg; have := rlt hr le_rfl hle
  have hs := card_sdiff_add_card_eq_card (cells_subset_iff.mpr hrim.le); rw [← hEq] at hs
  have hc := hrim.card_add_rowLen hr; simp_rw [YoungDiagram.card] at hc
  rw [termDiag, initDiag, termCell, initCell, cellDiag_mk, cellDiag_mk, hi, ht]; omega
theorem initRow_rimHookCells {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    initRow (μ.rimHookCells x) = x.1 := by
  have hEq := rhcEq hx; have hr := isRimHookCells_rimHookCells hx
  have := rlt (rimHookRows_removeRimHook hx) le_rfl (Nat.le_sub_one_of_lt (mcl.mp hx))
  have h1 := initRow_le_fst (hEq ▸ (msd (r := x.1) (c := μ.rowLen x.1 - 1)).mpr
    ⟨by omega, by have := mrl.mp hx; omega⟩)
  have h2 := initCell_mem hr; rw [initCell, hEq, msd] at h2
  have h3 := mem_Icc.mp (rimHookRows_removeRimHook hx ▸ mem_rimHookRows.mpr (h2.1.trans_lt h2.2))
  rw [hEq] at h1 ⊢; dsimp at h1 h3; omega
theorem snd_le_snd_of_fst_lt (hg : IsRimHookCells g) {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∈ g)
    (hc₂ : c₂ ∈ g) (hlt : c₁.1 < c₂.1) : c₂.2 ≤ c₁.2 := by
  obtain ⟨_, ν, hrim, hEq, hr, _⟩ := rhSpec hg; have := initRow_le_fst hc₁
  have := fst_le_termRow hc₂; rw [hEq, msd] at hc₁ hc₂
  have hs := hrim.rowLen_succ (c₂.1 - 1)
    (rlt hr (by omega) (by omega)) (rlt hr (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at hs
  have := ν.rowLen_anti c₁.1 (c₂.1 - 1) (by omega); omega
theorem cellDiag_lt_of_fst_lt (hg : IsRimHookCells g) {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∈ g)
    (hc₂ : c₂ ∈ g) (hlt : c₁.1 < c₂.1) : cellDiag c₁ < cellDiag c₂ := by
  have := snd_le_snd_of_fst_lt hg hc₁ hc₂ hlt; rw [cellDiag, cellDiag]; omega
/-- Unique-diagonal property within a single rim hook: `cellDiag` is injective on `g`. -/
theorem injOn_cellDiag (hg : IsRimHookCells g) : Set.InjOn cellDiag (g : Set (ℕ × ℕ)) := by
  intro c₁ hc₁ c₂ hc₂ hd; rcases lt_trichotomy c₁.1 c₂.1 with h | h | h
  · exact absurd hd (cellDiag_lt_of_fst_lt hg hc₁ hc₂ h).ne
  · rw [cellDiag, cellDiag, h] at hd; exact Prod.ext h (by omega)
  · exact absurd hd.symm (cellDiag_lt_of_fst_lt hg hc₂ hc₁ h).ne
theorem cellDiag_le_termDiag (hg : IsRimHookCells g) {c : ℕ × ℕ} (hc : c ∈ g) :
    cellDiag c ≤ termDiag g := by
  rcases eq_or_lt_of_le (fst_le_termRow hc) with heq | hlt
  · obtain ⟨_, ν, _, hEq, _, _, _, hc'⟩ := rhSpec hg; rcases c with ⟨r, j⟩; dsimp at heq
    rw [hEq, heq, msd] at hc; rw [termDiag, termCell, cellDiag_mk, cellDiag_mk, heq, hc']; omega
  · exact (cellDiag_lt_of_fst_lt hg hc (termCell_mem hg) hlt).le
private lemma notMem_init_succ : (initRow g, initCol g + 1) ∉ g := fun hm ↦ by
  have hne : (g.filter fun c ↦ c.1 = initRow g).Nonempty := ⟨_, mem_filter.mpr ⟨hm, rfl⟩⟩
  have h := le_max' ((g.filter fun c ↦ c.1 = initRow g).image Prod.snd) (initCol g + 1)
    (mem_image.mpr ⟨_, mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)
  dsimp [initCol] at h; rw [dite_eq_left hne] at h; omega
private lemma rightmost_step (hg : IsRimHookCells g) {r c : ℕ} (hrc : (r, c) ∈ g)
    (hr1 : (r, c + 1) ∉ g) (hne : initCell g ≠ (r, c)) : 1 ≤ r ∧ (r - 1, c) ∈ g := by
  obtain ⟨μ, ν, hrim, hEq, hr, _, hc, _⟩ := rhSpec hg; have := initRow_le_fst hrc
  have := fst_le_termRow hrc; rw [hEq, msd] at hrc hr1
  have hlt : initRow g < r := lt_of_le_of_ne ‹_› fun h ↦
    hne (Prod.ext h (by dsimp [initCell]; rw [hc, h]; omega))
  have hs := hrim.rowLen_succ (r - 1) (rlt hr (by omega) (by omega)) (rlt hr (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at hs; have := rlt hr (by omega) (by omega : r - 1 ≤ _)
  exact ⟨by omega, hEq ▸ msd.mpr ⟨by omega, by omega⟩⟩
/-- **2-hook step lemma**: if `g₁, g₂` are disjoint rim hooks with `g₁` special, `(r, c) ∈ g₂`,
and `(r - 1, c) ∈ g₁` (`r ≥ 1, c ≥ 1`), then `(r - 1, c - 1) ∈ g₁`. -/
theorem two_hook_step {g₁ g₂ : Finset (ℕ × ℕ)} (hg₁ : IsSpecialRimHookCells g₁)
    (hdisj : Disjoint g₁ g₂) {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) (hr₂ : (r, c) ∈ g₂)
    (hr₁ : (r - 1, c) ∈ g₁) : (r - 1, c - 1) ∈ g₁ := by
  obtain ⟨_, ν, hrim, hEq, hrows, _, _, hcol⟩ := rhSpec hg₁.1
  have hinit := initRow_le_fst hr₁; have hrm := fst_le_termRow hr₁
  have hm₁ := hEq ▸ hr₁; rw [msd] at hm₁; by_contra hnot; rw [hEq, msd] at hnot
  have hterm : r - 1 < termRow g₁ := lt_of_le_of_ne hrm fun h ↦ by
    have := hcol.symm.trans (termCol_eq_zero_of_isSpecial hg₁); rw [← h] at this; omega
  have hs := hrim.mem_succ_rowLen
    (rlt hrows hinit hterm.le) (rlt hrows (hinit.trans (by omega)) hterm)
  rw [Nat.sub_add_cancel hr, show ν.rowLen (r - 1) = c by omega] at hs
  exact disjoint_left.mp hdisj (hEq ▸ mem_sdiff.mpr ⟨mc.mpr hs.1, mt mc.mp hs.2⟩) hr₂
end RimHookGeometry

/-! ### Special Rim Hook Tableaux, `lem:uniqueDiagonals`, and `permSRT` -/
section SpecialRimHookTableaux

/-- A **special rim hook tableau** (`SRT`) of shape `μ : YoungDiagram` is a partition of
`μ.cells` into pairwise disjoint special rim hooks. -/
@[ext] structure SpecialRimHookTableau (μ : YoungDiagram) where
  /-- Constituent pairwise-disjoint special rim hook cell sets covering `μ.cells`. -/
  blocks : Finset (Finset (ℕ × ℕ))
  isSpecial : ∀ g ∈ blocks, IsSpecialRimHookCells g
  disjoint : (blocks : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id
  cover : blocks.biUnion id = μ.cells
private abbrev SRT := SpecialRimHookTableau
namespace SpecialRimHookTableau
instance instDecidableEq (μ : YoungDiagram) : DecidableEq (SpecialRimHookTableau μ) :=
  fun R₁ R₂ ↦ decidable_of_iff (R₁.blocks = R₂.blocks) SpecialRimHookTableau.ext_iff.symm
instance instFinite (μ : YoungDiagram) : Finite (SpecialRimHookTableau μ) :=
  Finite.of_injective (fun R : SpecialRimHookTableau μ ↦ (⟨R.blocks, mem_powerset.mpr fun _ hg ↦
    mem_powerset.mpr (R.cover ▸ subset_biUnion_of_mem id hg)⟩ : μ.cells.powerset.powerset))
    fun _ _ h ↦ SpecialRimHookTableau.ext (congrArg Subtype.val h)
noncomputable instance instFintype (μ : YoungDiagram) : Fintype (SpecialRimHookTableau μ) :=
  .ofFinite _
section
variable {μ : YoungDiagram}
/-- The sign `(-1) ^ ∑ g (termRow g - initRow g)` of a special rim hook tableau. -/
def sgn (R : SpecialRimHookTableau μ) : ℤˣ := ∏ g ∈ R.blocks, (-1 : ℤˣ) ^ (termRow g - initRow g)
theorem sgn_def (R : SpecialRimHookTableau μ) :
    R.sgn = ∏ g ∈ R.blocks, (-1 : ℤˣ) ^ (termRow g - initRow g) := rfl
lemma exists_block_mem (R : SpecialRimHookTableau μ) {c : ℕ × ℕ} (hc : c ∈ μ) :
    ∃ g ∈ R.blocks, c ∈ g := mem_biUnion.mp (R.cover ▸ mc.mpr hc)
lemma block_eq_of_mem (R : SpecialRimHookTableau μ) {g₁ g₂ : Finset (ℕ × ℕ)} (hg₁ : g₁ ∈ R.blocks)
    (hg₂ : g₂ ∈ R.blocks) {c : ℕ × ℕ} (hc₁ : c ∈ g₁) (hc₂ : c ∈ g₂) : g₁ = g₂ :=
  R.disjoint.eq hg₁ hg₂ (not_disjoint_iff.mpr ⟨c, hc₁, hc₂⟩)
lemma subset_cells (R : SpecialRimHookTableau μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) :
    g ⊆ μ.cells := R.cover ▸ subset_biUnion_of_mem id hg
lemma termRow_lt_colLen (R : SpecialRimHookTableau μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) :
    termRow g < μ.colLen 0 :=
  lt_colLen_zero_of_mem (mc.mp (R.subset_cells hg (term_zero_mem (R.isSpecial g hg))))
private lemma isRim (R : SRT μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) : IsRimHookCells g :=
  (R.isSpecial g hg).1
private lemma cmem (R : SRT μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) {c : ℕ × ℕ}
    (hc : c ∈ g) : c ∈ μ := mc.mp (R.subset_cells hg hc)
private lemma ir (_R : SRT μ) {g : Finset (ℕ × ℕ)} (_hg : g ∈ _R.blocks) {c : ℕ × ℕ} (hc : c ∈ g) :
    initRow g ≤ c.1 := initRow_le_fst hc
private lemma tr (_R : SRT μ) {g : Finset (ℕ × ℕ)} (_hg : g ∈ _R.blocks) {c : ℕ × ℕ} (hc : c ∈ g) :
    c.1 ≤ termRow g := fst_le_termRow hc
private lemma tz (R : SRT μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) : (termRow g, 0) ∈ g :=
  term_zero_mem (R.isSpecial g hg)
private lemma ic (R : SRT μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) : initCell g ∈ g :=
  initCell_mem (R.isRim hg)
private lemma unique_init_aux (R : SRT μ) {g₁ g₂ : Finset (ℕ × ℕ)} (hg₁ : g₁ ∈ R.blocks)
    (hg₂ : g₂ ∈ R.blocks) (hd : initDiag g₁ = initDiag g₂) (hc : initCol g₁ < initCol g₂) :
    False := by
  have hr₂ : initRow g₂ = initRow g₁ + (initCol g₂ - initCol g₁) := by
    rw [initDiag, initDiag, initCell, initCell, cellDiag_mk, cellDiag_mk] at hd; omega
  have hstep k (hk : k ≤ initCol g₂ - initCol g₁) : ∃ h ∈ R.blocks, (initRow g₂ - k,
      initCol g₂ - k) ∈ h ∧ ((k = 0 ∧ h = g₂) ∨ (initRow g₂ - k, initCol g₂ - k + 1) ∈ h) := by
    induction k with
    | zero =>
      simp_rw [Nat.sub_zero]; exact ⟨g₂, hg₂, R.ic hg₂, .inl ⟨trivial, rfl⟩⟩
    | succ k ih =>
      obtain ⟨h, hh, hcm, hor⟩ := ih (by omega)
      obtain ⟨h', hh', hc'⟩ := R.exists_block_mem
        (μ.up_left_mem (Nat.sub_le _ 1) le_rfl (R.cmem hh hcm))
      have hne : h' ≠ h := fun heq ↦ by
        rcases hor with ⟨_, hEq⟩ | hcr
        · have := R.ir hg₂ (hEq ▸ heq ▸ hc'); dsimp at this; omega
        · have := congrArg Prod.fst (injOn_cellDiag (R.isRim hh) hcr (heq ▸ hc')
            (by rw [cellDiag, cellDiag]; dsimp; omega)); dsimp at this; omega
      have h1 := two_hook_step (R.isSpecial h' hh')
        (R.disjoint hh' hh hne) (by omega) (by omega) hcm hc'
      simp_rw [← Nat.sub_sub]; rw [Nat.sub_add_cancel (by omega)]; exact ⟨h', hh', h1, .inr hc'⟩
  obtain ⟨h, hh, hcm, ⟨_, _⟩ | hcr⟩ := hstep (initCol g₂ - initCol g₁) le_rfl; · omega
  rw [show initRow g₂ - (initCol g₂ - initCol g₁) = initRow g₁ by omega,
    show initCol g₂ - (initCol g₂ - initCol g₁) = initCol g₁ by omega] at hcm hcr
  exact notMem_init_succ ((R.block_eq_of_mem hh hg₁ hcm (R.ic hg₁)) ▸ hcr)
/-- **`lem:uniqueDiagonals`**: at most one block of `R` starts on diagonal `d`. -/
theorem unique_initCell_on_diag (R : SpecialRimHookTableau μ) {g₁ g₂ : Finset (ℕ × ℕ)}
    (hg₁ : g₁ ∈ R.blocks) (hg₂ : g₂ ∈ R.blocks) (hd : initDiag g₁ = initDiag g₂) : g₁ = g₂ := by
  rcases lt_trichotomy (initCol g₁) (initCol g₂) with hlt | heq | hgt
  · exact (R.unique_init_aux hg₁ hg₂ hd hlt).elim
  · have hrow : initRow g₁ = initRow g₂ := by
      rw [initDiag, initDiag, initCell, initCell, cellDiag_mk, cellDiag_mk] at hd; omega
    exact R.block_eq_of_mem hg₁ hg₂ (R.ic hg₁)
      ((Prod.ext hrow heq : initCell g₁ = initCell g₂) ▸ R.ic hg₂)
  · exact (R.unique_init_aux hg₂ hg₁ hd.symm hgt).elim
private lemma filter_initDiag (R : SRT μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) {d : ℤ}
    (hd : initDiag g = d) : R.blocks.filter (fun x ↦ initDiag x = d) = {g} := by
  ext x; simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hx, hdx⟩ ↦ R.unique_initCell_on_diag hx hg (hdx.trans hd.symm), fun h ↦ h ▸ ⟨hg, hd⟩⟩
end
end SpecialRimHookTableau

/-- Integer-valued permutation function for `R : SpecialRimHookTableau μ` (`def:findperm`). -/
def permSRTDiagFun (μ : YoungDiagram) (R : SpecialRimHookTableau μ) (i : ℕ) : ℤ :=
  let s := R.blocks.filter fun g ↦ initDiag g = (i : ℤ) - (μ.rowLen i : ℤ) + 1
  if s.Nonempty then ∑ g ∈ s, (termRow g : ℤ) else (i : ℤ) - (μ.rowLen i : ℤ)
/-- Integer-valued permutation function (`def:findperm`) for `R` of partition shape `λ`. -/
def permSRTFun {n : ℕ} {lam : n.Partition} (R : SpecialRimHookTableau (ofPartition lam))
    (i : Fin lam.parts.card) : ℤ := permSRTDiagFun (ofPartition lam) R i.1
theorem permSRTDiagFun_of_mem {μ : YoungDiagram} (R : SpecialRimHookTableau μ) {i : ℕ}
    {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) (hd : initDiag g = (i : ℤ) - (μ.rowLen i : ℤ) + 1) :
    permSRTDiagFun μ R i = termRow g := by
  simp only [permSRTDiagFun, R.filter_initDiag hg hd, singleton_nonempty, ↓reduceIte, sum_singleton]
theorem permSRTDiagFun_of_notMem {μ : YoungDiagram} (R : SpecialRimHookTableau μ) {i : ℕ}
    (hnone : ∀ g ∈ R.blocks, initDiag g ≠ (i : ℤ) - (μ.rowLen i : ℤ) + 1) :
    permSRTDiagFun μ R i = (i : ℤ) - (μ.rowLen i : ℤ) := by
  simp [permSRTDiagFun, filter_eq_empty_iff.mpr hnone]

private lemma no_init_chain {μ : YoungDiagram} (R : SRT μ) {r c : ℕ} (hmem : (r, c) ∈ μ)
    (hr1 : (r, c + 1) ∉ μ) (hn : ∀ g ∈ R.blocks, initDiag g ≠ cellDiag (r, c)) :
    ∀ k ≤ r, k ≤ c → ∃ h ∈ R.blocks, (r - k, c - k) ∈ h ∧ 1 ≤ r - k ∧ (r - k - 1, c - k) ∈ h := by
  intro k; induction k with
  | zero =>
    intro _ _; obtain ⟨h, hh, hch⟩ := R.exists_block_mem hmem
    obtain ⟨h1, hup⟩ := rightmost_step (R.isRim hh) hch (fun h1 ↦ hr1 (R.cmem hh h1))
      (fun he ↦ hn h hh (by rw [initDiag, he])); exact ⟨h, hh, hch, h1, hup⟩
  | succ k ih =>
    intro _ _; obtain ⟨h, hh, hcm, _, hup⟩ := ih (by omega) (by omega)
    obtain ⟨h', hh', hch'⟩ := R.exists_block_mem
      (μ.up_left_mem le_rfl (Nat.sub_le _ 1) (R.cmem hh hup))
    have hne : h' ≠ h := fun heq ↦ by have := congrArg Prod.fst (injOn_cellDiag (R.isRim hh) hcm
      (heq ▸ hch') (by rw [cellDiag, cellDiag]; dsimp; omega)); dsimp at this; omega
    have hnot : (r - k - 1, c - k - 1 + 1) ∉ h' := fun hm ↦ disjoint_left.mp
      (R.disjoint hh' hh hne) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ c - k)] at hm) hup
    obtain ⟨h1', hup'⟩ := rightmost_step (R.isRim hh') hch' hnot
      fun heq ↦ hn h' hh' (by rw [initDiag, heq, cellDiag_mk, cellDiag_mk]; omega)
    simp_rw [← Nat.sub_sub]; exact ⟨h', hh', hch', h1', hup'⟩
private lemma not_term_no_init {μ : YoungDiagram} (R : SRT μ) {i : ℕ} (hi : i < μ.colLen 0)
    (hn : ∀ g ∈ R.blocks, initDiag g ≠ (i : ℤ) - (μ.rowLen i : ℤ) + 1) :
    μ.rowLen i ≤ i ∧ ∀ g ∈ R.blocks, termRow g ≠ i - μ.rowLen i := by
  have := mrl.mp (mcl.mpr hi); set c := μ.rowLen i - 1
  have hm : (i, c) ∈ μ := mrl.mpr (by omega); have hr1 : (i, c + 1) ∉ μ := by rw [mrl]; omega
  have hn' : ∀ g ∈ R.blocks, initDiag g ≠ cellDiag (i, c) := fun g hg ↦ by
    rw [cellDiag_mk]; have := hn g hg; omega
  have hle : c < i := by_contra fun _ ↦ by
    obtain ⟨_, _, _, h1, _⟩ := no_init_chain R hm hr1 hn' i le_rfl (by omega); omega
  refine ⟨by omega, fun g hg hterm ↦ ?_⟩
  obtain ⟨h, hh, hcm, _, hup⟩ := no_init_chain R hm hr1 hn' c hle.le le_rfl
  rw [Nat.sub_self] at hcm hup; have := R.tr hg ((R.block_eq_of_mem hh hg
    ((by omega : i - c - 1 = i - μ.rowLen i) ▸ hup) (hterm ▸ R.tz hg)) ▸ hcm); omega
private lemma diag_inj {μ : YoungDiagram} {a b : ℕ} (hlt : a < μ.colLen 0 ∨ b < μ.colLen 0)
    (h : (a : ℤ) - μ.rowLen a = (b : ℤ) - μ.rowLen b) : a = b := by
  rcases lt_trichotomy a b with h1 | rfl | h2
  · have := μ.rowLen_anti a b h1.le; omega
  · rfl
  · have := μ.rowLen_anti b a h2.le; omega
private lemma lt_col_init {μ : YoungDiagram} (R : SRT μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks)
    {i : ℕ} (hd : initDiag g = (i : ℤ) - μ.rowLen i + 1) : i < μ.colLen 0 := by
  by_contra hge; have hr0 := μ.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hge)
  have hle := cellDiag_le_termDiag (R.isRim hg) (R.ic hg)
  rw [termDiag_of_isSpecial (R.isSpecial g hg), ← initDiag, hd, hr0] at hle
  have := R.termRow_lt_colLen hg; omega
private lemma diagFun_ne_term {μ : YoungDiagram} (R : SRT μ) {a : ℕ}
    (hn : ∀ g ∈ R.blocks, initDiag g ≠ (a : ℤ) - μ.rowLen a + 1) {g : Finset (ℕ × ℕ)}
    (hg : g ∈ R.blocks) : (a : ℤ) - μ.rowLen a ≠ termRow g := by
  rcases lt_or_ge a (μ.colLen 0) with ha | ha
  · exact fun hb ↦ (not_term_no_init R ha hn).2 g hg (by omega)
  · have := R.termRow_lt_colLen hg; rw [μ.rowLen_eq_zero_of_colLen_le ha]; omega

theorem permSRTDiagFun_bounds {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k)
    (R : SpecialRimHookTableau μ) {i : ℕ} (hi : i < k) :
    0 ≤ permSRTDiagFun μ R i ∧ permSRTDiagFun μ R i < k := by
  by_cases hex : ∃ g ∈ R.blocks, initDiag g = (i : ℤ) - (μ.rowLen i : ℤ) + 1
  · obtain ⟨g, hg, hd⟩ := hex; have := R.termRow_lt_colLen hg
    rw [permSRTDiagFun_of_mem R hg hd]; omega
  · push Not at hex; rw [permSRTDiagFun_of_notMem R hex]
    rcases lt_or_ge i (μ.colLen 0) with hiμ | hiμ
    · have ⟨_, _⟩ := not_term_no_init R hiμ hex; omega
    · rw [μ.rowLen_eq_zero_of_colLen_le hiμ]; omega
theorem permSRTDiagFun_injOn {μ : YoungDiagram} {k : ℕ} (R : SpecialRimHookTableau μ) :
    Set.InjOn (permSRTDiagFun μ R) (Set.Iio k) := fun i₁ _ i₂ _ heq ↦ by
  have has {a b : ℕ} {g} (hg : g ∈ R.blocks) (hd : initDiag g = (a : ℤ) - μ.rowLen a + 1)
      (hn : ∀ x ∈ R.blocks, initDiag x ≠ (b : ℤ) - μ.rowLen b + 1) :
      permSRTDiagFun μ R a ≠ permSRTDiagFun μ R b := by
    rw [permSRTDiagFun_of_mem R hg hd, permSRTDiagFun_of_notMem R hn]
    exact (diagFun_ne_term R hn hg).symm
  by_cases h₁ : ∃ g ∈ R.blocks, initDiag g = (i₁ : ℤ) - μ.rowLen i₁ + 1 <;>
    by_cases h₂ : ∃ g ∈ R.blocks, initDiag g = (i₂ : ℤ) - μ.rowLen i₂ + 1
  · obtain ⟨g₁, hg₁, hd₁⟩ := h₁; obtain ⟨g₂, hg₂, hd₂⟩ := h₂
    rw [permSRTDiagFun_of_mem R hg₁ hd₁, permSRTDiagFun_of_mem R hg₂ hd₂] at heq
    have := R.block_eq_of_mem hg₁ hg₂ (R.tz hg₁) ((by omega : termRow g₁ = termRow g₂) ▸ R.tz hg₂)
    subst this; exact diag_inj (Or.inl (lt_col_init R hg₁ hd₁)) (by omega)
  · push Not at h₂; obtain ⟨g₁, hg₁, hd₁⟩ := h₁; exact absurd heq (has hg₁ hd₁ h₂)
  · push Not at h₁; obtain ⟨g₂, hg₂, hd₂⟩ := h₂; exact absurd heq.symm (has hg₂ hd₂ h₁)
  · push Not at h₁ h₂; rw [permSRTDiagFun_of_notMem R h₁, permSRTDiagFun_of_notMem R h₂] at heq
    by_cases hi : i₁ < μ.colLen 0 ∨ i₂ < μ.colLen 0; · exact diag_inj hi heq
    rw [not_or, not_lt, not_lt] at hi
    rw [μ.rowLen_eq_zero_of_colLen_le hi.1, μ.rowLen_eq_zero_of_colLen_le hi.2] at heq; omega

/-- Permutation in `Perm (Fin k)` associated to `R : SpecialRimHookTableau μ`. -/
noncomputable def permSRTDiag {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k)
    (R : SpecialRimHookTableau μ) : Perm (Fin k) :=
  let f : Fin k → Fin k := fun i ↦ ⟨(permSRTDiagFun μ R i.1).toNat, by
    have hb := permSRTDiagFun_bounds hk R i.2; omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ Fin.ext <|
    permSRTDiagFun_injOn R i₁.2 i₂.2 <| by
      have hb₁ := permSRTDiagFun_bounds hk R i₁.2; have hb₂ := permSRTDiagFun_bounds hk R i₂.2
      have hv := congrArg Fin.val h; dsimp [f] at hv; omega)
@[simp] theorem permSRTDiag_apply {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k)
    (R : SpecialRimHookTableau μ) (i : Fin k) :
    ((permSRTDiag hk R i : ℕ) : ℤ) = permSRTDiagFun μ R i.1 := by
  have hb := permSRTDiagFun_bounds hk R i.2
  change ((permSRTDiagFun μ R i.1).toNat : ℤ) = permSRTDiagFun μ R i.1; omega
/-- Permutation `permSRT R : Perm (Fin λ.parts.card)` associated to `R` (`def:findperm`). -/
noncomputable def permSRT {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) : Perm (Fin lam.parts.card) :=
  permSRTDiag (colLen_zero_ofPartition lam).le R
@[simp] theorem permSRT_apply {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) (i : Fin lam.parts.card) :
    ((permSRT R i : ℕ) : ℤ) = permSRTFun R i := permSRTDiag_apply _ R i
/-- Well-definedness of `def:findperm`. -/
theorem permSRT_mem_perm {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) :
    (∀ i : Fin lam.parts.card, 0 ≤ permSRTFun R i ∧ permSRTFun R i < lam.parts.card) ∧
      Function.Injective (permSRTFun R) :=
  ⟨fun i ↦ permSRTDiagFun_bounds (colLen_zero_ofPartition lam).le R i.2,
    fun i₁ i₂ h ↦ Fin.ext <| permSRTDiagFun_injOn R i₁.2 i₂.2 h⟩
private lemma permSRTDiag_cast_succ {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k) (R : SRT μ) :
    permSRTDiag (hk.trans (Nat.le_succ k)) R =
      (permSRTDiag hk R).viaFintypeEmbedding Fin.castSuccEmb := by
  ext i; cases i using Fin.lastCases with
  | last =>
    have hn : ∀ g ∈ R.blocks, initDiag g ≠ (k : ℤ) - μ.rowLen k + 1 := fun g hg hd ↦ by
      have := lt_col_init R hg hd; omega
    have hv := permSRTDiag_apply (hk.trans (Nat.le_succ k)) R (Fin.last k)
    rw [Fin.val_last, permSRTDiagFun_of_notMem R hn, μ.rowLen_eq_zero_of_colLen_le hk] at hv
    rw [viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj,
      Fin.val_last]; omega
  | cast j =>
    rw [← Fin.castSuccEmb_apply, viaFintypeEmbedding_apply_image, Fin.castSuccEmb_apply]
    have h1 := permSRTDiag_apply (hk.trans (Nat.le_succ k)) R j.castSucc
    have h2 := permSRTDiag_apply hk R j; rw [Fin.val_castSucc] at h1
    rw [Fin.castSuccEmb_apply, Fin.val_castSucc]; omega
end SpecialRimHookTableaux

/-! ### Outer Rim Peel-Off and `thm:SRT-and-Permutations` -/
section PeelAndInjectivity
open SpecialRimHookTableau (sgn_def)

private lemma lt_snd_absurd {g₁ g₂ : Finset (ℕ × ℕ)} (hg₁ : IsSpecialRimHookCells g₁)
    (hg₂ : IsSpecialRimHookCells g₂) (hdisj : Disjoint g₁ g₂) (hterm : termRow g₁ < termRow g₂)
    {k j₁ j₂ : ℕ} (h₁ : (k, j₁) ∈ g₁) (h₂ : (k, j₂) ∈ g₂) (hjl : j₂ < j₁) : False := by
  obtain ⟨μ₁, ν₁, hrim₁, hEq₁, hr₁, _⟩ := rhSpec hg₁.1
  obtain ⟨μ₂, ν₂, hrim₂, hEq₂, hr₂, _⟩ := rhSpec hg₂.1
  have hk₁ := initRow_le_fst h₁; have hk₁' := fst_le_termRow h₁
  have hk₂ := initRow_le_fst h₂; have hk₂' := fst_le_termRow h₂
  rw [hEq₁, msd] at h₁; rw [hEq₂, msd] at h₂
  have hstep t (ht₁ : initRow g₁ ≤ t ∧ t ≤ termRow g₁) (ht₂ : initRow g₂ ≤ t ∧ t ≤ termRow g₂)
      (hν₂ : ν₂.rowLen t < μ₁.rowLen t) : μ₂.rowLen t ≤ ν₁.rowLen t := by_contra fun _ ↦
    disjoint_left.mp hdisj
      (hEq₁ ▸ msd.mpr ⟨le_max_left _ _, max_lt (rlt hr₁ ht₁.1 ht₁.2) hν₂⟩)
      (hEq₂ ▸ msd.mpr ⟨le_max_right _ _, max_lt (by omega) (rlt hr₂ ht₂.1 ht₂.2)⟩)
  have hind t (hkt : k ≤ t) (ht : t ≤ termRow g₁) : μ₂.rowLen t ≤ ν₁.rowLen t := by
    induction t, hkt using Nat.le_induction with
    | base => exact hstep k ⟨hk₁, hk₁'⟩ ⟨hk₂, hk₂'⟩ (by omega)
    | succ t _ ih =>
      have := hrim₁.rowLen_succ t (rlt hr₁ (by omega) (by omega)) (rlt hr₁ (by omega) ht)
      have := hrim₂.rowLen_succ t (rlt hr₂ (by omega) (by omega))
        (rlt hr₂ (by omega) (ht.trans_lt hterm).le)
      have := rlt hr₂ (by omega) ((by omega : t ≤ _).trans hterm.le)
      have := ν₂.rowLen_anti t (t + 1) (Nat.le_succ t); have := ih (by omega)
      exact hstep (t + 1) ⟨by omega, ht⟩ ⟨by omega, (ht.trans_lt hterm).le⟩ (by omega)
  have := hind (termRow g₁) hk₁' le_rfl; have := termCol_eq_zero_of_isSpecial hg₁
  have := rlt hr₂ (hk₂.trans hk₁') hterm.le; omega

private lemma outer_upper {μ : YoungDiagram} {k : ℕ} (hμ : μ.colLen 0 = k + 1) (R : SRT μ)
    {h : Finset (ℕ × ℕ)} (hh : h ∈ R.blocks) (hk0 : (k, 0) ∈ h) (p q : ℕ × ℕ) (hp : p ∈ h)
    (hq : q ∈ μ) (hpq : p ≤ q) : q ∈ h := by
  have hterm_h : termRow h = k :=
    le_antisymm (by have := R.termRow_lt_colLen hh; omega) (R.tr hh hk0)
  have hlt {g} (hg : g ∈ R.blocks) (hne : g ≠ h) : termRow g < termRow h := by
    have := R.termRow_lt_colLen hg; have : termRow g ≠ k := fun heq ↦
      hne (R.block_eq_of_mem hg hh (heq ▸ R.tz hg) hk0); omega
  have hstep_r i j (hij : (i, j) ∈ h) (hij1 : (i, j + 1) ∈ μ) : (i, j + 1) ∈ h := by
    obtain ⟨g, hg, hcg⟩ := R.exists_block_mem hij1; by_cases hgh : g = h; · exact hgh ▸ hcg
    exact (lt_snd_absurd (R.isSpecial g hg) (R.isSpecial h hh) (R.disjoint hg hh hgh)
      (hlt hg hgh) hcg hij (Nat.lt_succ_self j)).elim
  have hstep_d i j (hij : (i, j) ∈ h) (hij1 : (i + 1, j) ∈ μ) : (i + 1, j) ∈ h := by
    obtain ⟨g, hg, hcg⟩ := R.exists_block_mem hij1; by_cases hgh : g = h; · exact hgh ▸ hcg
    obtain ⟨_, νh, hrimh, hEqh, hrowsh, _⟩ := rhSpec (R.isRim hh)
    have hij' := hEqh ▸ hij; rw [msd] at hij'; have htg := hlt hg hgh
    have hg_le : i + 1 ≤ termRow h := (R.tr hg hcg).trans htg.le
    have hs := hrimh.mem_succ_rowLen (rlt hrowsh (R.ir hh hij) (by omega))
      (rlt hrowsh ((R.ir hh hij).trans (by omega)) hg_le)
    have hm : (i + 1, νh.rowLen i) ∈ h := hEqh ▸ mem_sdiff.mpr ⟨mc.mpr hs.1, mt mc.mp hs.2⟩
    exact (lt_snd_absurd (R.isSpecial g hg) (R.isSpecial h hh) (R.disjoint hg hh hgh) htg hcg hm
      (lt_of_le_of_ne hij'.1 fun heq ↦ hgh (R.block_eq_of_mem hg hh hcg (heq ▸ hm)))).elim
  have Hc i (hi : p.1 ≤ i) : (i, p.2) ∈ μ → (i, p.2) ∈ h := Nat.le_induction (fun _ ↦ hp)
    (fun _ _ ih hm ↦ hstep_d _ _ (ih (μ.up_left_mem (Nat.le_succ _) le_rfl hm)) hm) i hi
  have Hr j (hj : p.2 ≤ j) : (q.1, j) ∈ μ → (q.1, j) ∈ h := Nat.le_induction (Hc q.1 hpq.1)
    (fun _ _ ih hm ↦ hstep_r _ _ (ih (μ.up_left_mem le_rfl (Nat.le_succ _) hm)) hm) j hj
  exact Hr q.2 hpq.2 hq

private lemma outer_term {μ : YoungDiagram} {k : ℕ} (hμ : μ.colLen 0 = k + 1) (R : SRT μ)
    {h : Finset (ℕ × ℕ)} (hh : h ∈ R.blocks) (hk0 : (k, 0) ∈ h) : initRow h ≤ k ∧
    termRow h = k ∧ (initRow h, 0) ∈ μ ∧
    initDiag h = (initRow h : ℤ) - μ.rowLen (initRow h) + 1 := by
  have hi := R.ir hh hk0; have ht : termRow h = k :=
    le_antisymm (by have := R.termRow_lt_colLen hh; omega) (R.tr hh hk0)
  have hr₀ : (initRow h, 0) ∈ μ := μ.up_left_mem hi le_rfl (mcl.mpr (by omega))
  have := mrl.mp (R.cmem hh (R.ic hh)); have hnot : (initRow h, initCol h + 1) ∉ μ := fun hm ↦
    notMem_init_succ (outer_upper hμ R hh hk0 _ _ (R.ic hh) hm ⟨le_rfl, Nat.le_succ _⟩)
  have := mrl.mp hr₀; rw [mrl] at hnot
  exact ⟨hi, ht, hr₀, by rw [initDiag, initCell, cellDiag_mk]; omega⟩

private lemma peel_outer {μ : YoungDiagram} {k : ℕ} (hμ : μ.colLen 0 = k + 1) (R : SRT μ) :
    ∃ h ∈ R.blocks, (k, 0) ∈ h ∧ let ν := μ.removeRimHook (initRow h, 0)
    μ.IsRimHook ν ∧ ν.colLen 0 ≤ k ∧ h = μ.cells \ ν.cells ∧
    ∃ R' : SRT ν, R'.blocks = R.blocks.erase h := by
  obtain ⟨h, hh, hk0⟩ := R.exists_block_mem (mcl.mpr (by omega : k < μ.colLen 0))
  have hup := outer_upper hμ R hh hk0; obtain ⟨hinit_le, hterm_h, hr0, _⟩ := outer_term hμ R hh hk0
  obtain ⟨α, β, hrimα, hEqα, hrowsα, _⟩ := rhSpec (R.isRim hh)
  let ν : YoungDiagram := ⟨μ.cells \ h, fun p q hpq hp ↦ by
    rw [mem_coe, mem_sdiff] at hp ⊢
    exact ⟨mc.mpr (μ.isLowerSet hpq (mc.mp hp.1)), fun hqh ↦ hp.2 (hup q p hqh (mc.mp hp.1) hpq)⟩⟩
  have hν_le : ν ≤ μ := cells_subset_iff.mp sdiff_subset
  have hh_eq : h = μ.cells \ ν.cells := (Finset.sdiff_sdiff_eq_self (R.subset_cells hh)).symm
  have hrow i : (ν.rowLen i < μ.rowLen i ↔ β.rowLen i < α.rowLen i) ∧
      (β.rowLen i < α.rowLen i → ν.rowLen i = β.rowLen i ∧ μ.rowLen i = α.rowLen i) := by
    have heq j : (ν.rowLen i ≤ j ∧ j < μ.rowLen i) ↔ (β.rowLen i ≤ j ∧ j < α.rowLen i) := by
      simp only [← msd, ← hh_eq, hEqα]
    refine ⟨⟨fun h ↦ by have := (heq (ν.rowLen i)).mp ⟨le_rfl, h⟩; omega,
      fun h ↦ by have := (heq (β.rowLen i)).mpr ⟨le_rfl, h⟩; omega⟩, fun h ↦ ?_⟩
    have h1 := (heq (β.rowLen i)).mpr ⟨le_rfl, h⟩
    have h2 := (heq (ν.rowLen i)).mp ⟨le_rfl, by omega⟩
    have h3 := (heq (α.rowLen i - 1)).mpr ⟨by omega, by omega⟩
    have h4 := (heq (μ.rowLen i - 1)).mp ⟨by omega, by omega⟩; omega
  have hrimν : μ.IsRimHook ν :=
    { le := hν_le
      ne := fun he ↦ by
        obtain ⟨r, hr⟩ := hrimα.rimHookRows_nonempty
        have := (hrow r).1.mpr (mem_rimHookRows.mp hr); rw [he] at this; omega
      ordConnected := (Set.ext fun i ↦ (hrow i).1 : {i | ν.rowLen i < μ.rowLen i} =
        {i | β.rowLen i < α.rowLen i}) ▸ hrimα.ordConnected
      rowLen_succ := fun i hi hi' ↦ by
        have ha := (hrow i).1.mp hi; have hb := (hrow (i + 1)).1.mp hi'
        have := (hrow i).2 ha; have := (hrow (i + 1)).2 hb
        have := hrimα.rowLen_succ i ha hb; omega }
  have hrowsν : μ.rimHookRows ν = Icc (initRow h) k := by
    rw [← hterm_h, ← hrowsα]; ext i; simp only [mem_rimHookRows, (hrow i).1]
  have htop : (rimHookTopLeftCell hrimν : ℕ × ℕ) = (initRow h, 0) := by
    have hmin : (μ.rimHookRows ν).min' hrimν.rimHookRows_nonempty = initRow h := by
      rw [min'_eq_iff, hrowsν]
      exact ⟨mem_Icc.mpr ⟨le_rfl, hinit_le⟩, fun _ hx ↦ (mem_Icc.mp hx).1⟩
    have hmax : (μ.rimHookRows ν).max' hrimν.rimHookRows_nonempty = k := by
      rw [max'_eq_iff, hrowsν]
      exact ⟨mem_Icc.mpr ⟨hinit_le, le_rfl⟩, fun _ hx ↦ (mem_Icc.mp hx).2⟩
    rw [rimHookTopLeftCell_coe, hmin, hmax]
    have := (msd.mp (hh_eq ▸ hk0)).1; exact Prod.ext rfl (by omega)
  have hν_eq : μ.removeRimHook (initRow h, 0) = ν := htop ▸ removeRimHook_rimHookTopLeftCell hrimν
  have hcover' : (R.blocks.erase h).biUnion id = ν.cells := by
    ext c; simp only [mem_biUnion, mem_erase]
    refine ⟨fun ⟨g, ⟨hne, hg⟩, hcg⟩ ↦ by_contra fun hn ↦ hne (R.block_eq_of_mem hg hh hcg
      (hh_eq ▸ mem_sdiff.mpr ⟨R.subset_cells hg hcg, hn⟩)), fun hcν ↦ ?_⟩
    obtain ⟨g, hg, hcg⟩ := R.exists_block_mem (hν_le (mc.mp hcν))
    exact ⟨g, ⟨fun heq ↦ (mem_sdiff.mp (hh_eq ▸ heq ▸ hcg)).2 (mc.mp hcν), hg⟩, hcg⟩
  exact ⟨h, hh, hk0, μ.isRimHook_removeRimHook hr0, colLen_rem_le hμ hinit_le, hν_eq.symm ▸ hh_eq,
    ⟨R.blocks.erase h, fun g hg ↦ R.isSpecial g (erase_subset _ _ hg),
      R.disjoint.subset (coe_subset.mpr (erase_subset _ _)), hν_eq.symm ▸ hcover'⟩, rfl⟩

private lemma outer_perm_last {μ : YoungDiagram} {k : ℕ} (hμ : μ.colLen 0 = k + 1) (R : SRT μ)
    {h} (hh : h ∈ R.blocks) (hk0 : (k, 0) ∈ h) :
    permSRTDiag hμ.le R ⟨initRow h, Nat.lt_succ_of_le (R.ir hh hk0)⟩ = Fin.last k := by
  obtain ⟨_, ht, _, hd⟩ := outer_term hμ R hh hk0
  have hv := permSRTDiag_apply hμ.le R ⟨initRow h, Nat.lt_succ_of_le (R.ir hh hk0)⟩
  rw [permSRTDiagFun_of_mem R hh hd, ht] at hv; exact Fin.ext (by simp only [Fin.val_last]; omega)
private lemma cycleIcc_last_castSucc {k : ℕ} (r₀ : Fin (k + 1)) (j : Fin k) :
    Fin.cycleIcc r₀ (Fin.last k) j.castSucc = r₀.succAbove j := by
  simpa only [Function.comp_apply, Fin.succAbove_last] using
    congrFun (Fin.cycleIcc_comp_succAbove r₀ (Fin.last k) (Fin.le_last r₀)) j
private lemma rowLen_rem_succAbove {μ : YoungDiagram} {k : ℕ} (hμ : μ.colLen 0 = k + 1)
    (r₀ : Fin (k + 1)) (j : Fin k) : ((μ.removeRimHook (r₀.1, 0)).rowLen j.1 : ℤ) - j.1 =
      (μ.rowLen (r₀.succAbove j).1 : ℤ) - (r₀.succAbove j).1 := by
  have hr₀ : (r₀.1, 0) ∈ μ := mcl.mpr (by omega)
  rw [rowLen_removeRimHook hr₀, removeRimHookRowLen_def]; dsimp
  rcases lt_or_ge j.1 r₀.1 with hj | hj
  · rw [ite_eq_left hj, Fin.succAbove_of_castSucc_lt r₀ j (Fin.mk_lt_mk.mpr hj)]; rfl
  · have := mrl.mp (mcl.mpr (by omega : j.1 + 1 < μ.colLen 0))
    rw [ite_eq_right (not_lt.mpr hj), ite_eq_left (by omega : j.1 + 1 < μ.colLen 0),
      Fin.succAbove_of_le_castSucc r₀ j (Fin.mk_le_mk.mpr hj)]; dsimp; omega

/-- **`eq:permSRT-recurrence`**: removing the outer special rim hook `h` containing `(k, 0)`
factors `permSRTDiag` via `Fin.cycleIcc`. -/
theorem permSRTDiag_recurrence {μ : YoungDiagram} {k : ℕ} (hμ : μ.colLen 0 = k + 1)
    (R : SpecialRimHookTableau μ) {h : Finset (ℕ × ℕ)} (hh : h ∈ R.blocks) (hk0 : (k, 0) ∈ h)
    {ν : YoungDiagram} (hν_eq : ν = μ.removeRimHook (initRow h, 0)) (hν_col : ν.colLen 0 ≤ k)
    (R' : SpecialRimHookTableau ν) (hR' : R'.blocks = R.blocks.erase h) :
    permSRTDiag hμ.le R = ((permSRTDiag hν_col R').viaFintypeEmbedding Fin.castSuccEmb) *
      (Fin.cycleIcc ⟨initRow h, by have := R.ir hh hk0; omega⟩ (Fin.last k))⁻¹ := by
  obtain ⟨hinit_le, _, _, _⟩ := outer_term hμ R hh hk0
  let r₀ : Fin (k + 1) := ⟨initRow h, by omega⟩; rw [eq_mul_inv_iff_mul_eq]; ext x
  cases x using Fin.lastCases with
  | last =>
    rw [Perm.mul_apply, Fin.cycleIcc_of_last hinit_le, viaFintypeEmbedding_apply_notMem_range
      _ _ fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj, outer_perm_last hμ R hh hk0]
  | cast j =>
    rw [Perm.mul_apply, cycleIcc_last_castSucc, ← Fin.castSuccEmb_apply,
      viaFintypeEmbedding_apply_image, Fin.castSuccEmb_apply]
    have hsub := rowLen_rem_succAbove hμ r₀ j; rw [← hν_eq] at hsub
    have hneq : initDiag h ≠ (j.1 : ℤ) - ν.rowLen j.1 + 1 := fun heq ↦ (r₀.succAbove_ne j).symm <|
      Fin.ext <| diag_inj (Or.inl (by omega : r₀.1 < μ.colLen 0)) (by dsimp [r₀] at *; omega)
    have hfun : permSRTDiagFun μ R (r₀.succAbove j).1 = permSRTDiagFun ν R' j.1 := by
      by_cases hex : ∃ g ∈ R'.blocks, initDiag g = (j.1 : ℤ) - ν.rowLen j.1 + 1
      · obtain ⟨g, hg, hdg⟩ := hex
        rw [permSRTDiagFun_of_mem R (erase_subset _ _ (hR' ▸ hg)) (hdg.trans (by omega)),
          permSRTDiagFun_of_mem R' hg hdg]
      · push Not at hex
        have hexR : ∀ g ∈ R.blocks, initDiag g ≠ ((r₀.succAbove j).1 : ℤ) -
            μ.rowLen (r₀.succAbove j).1 + 1 := fun g hg hdg ↦
          by_cases (fun hgh : g = h ↦ hneq (hgh ▸ hdg.trans (by omega))) fun hgh ↦
            hex g (hR' ▸ mem_erase.mpr ⟨hgh, hg⟩) (hdg.trans (by omega))
        rw [permSRTDiagFun_of_notMem R hexR, permSRTDiagFun_of_notMem R' hex]; omega
    have h1 := permSRTDiag_apply hμ.le R (r₀.succAbove j); have h2 := permSRTDiag_apply hν_col R' j
    rw [Fin.val_castSucc]; exact Int.ofNat.inj (h1.trans (hfun.trans h2.symm))

private lemma viaEmb_inj {k : ℕ} : Function.Injective
    (fun σ : Perm (Fin k) ↦ σ.viaFintypeEmbedding Fin.castSuccEmb) := fun _ _ h ↦ by
  ext j; have hv := congrArg (fun τ : Perm (Fin (k + 1)) ↦ τ j.castSucc) h
  simp only [← Fin.castSuccEmb_apply, viaFintypeEmbedding_apply_image] at hv
  exact congrArg Fin.val (Fin.castSuccEmb.injective hv)
private lemma permSRT_cast {k : ℕ} {ν₁ ν₂ : YoungDiagram} (hν : ν₁ = ν₂) (hk : ν₂.colLen 0 ≤ k)
    (R : SRT ν₂) : permSRTDiag (hν ▸ hk) (hν ▸ R) = permSRTDiag hk R := by subst hν; rfl
private lemma blocks_cast {ν₁ ν₂ : YoungDiagram} (hν : ν₁ = ν₂) (R : SRT ν₂) :
    (hν ▸ R).blocks = R.blocks := by subst hν; rfl

/-- **`thm:SRT-and-Permutations` (diagram form)**: `permSRTDiag` is injective. -/
theorem permSRTDiag_injective {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k) :
    Function.Injective (permSRTDiag hk) := by
  induction k generalizing μ with
  | zero =>
    intro R₁ R₂ _; ext g; have hemp (R : SRT μ) : R.blocks = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun g hg ↦ by have := R.termRow_lt_colLen hg; omega
    rw [hemp R₁, hemp R₂]
  | succ k ih =>
    intro R₁ R₂ heq; rcases Nat.eq_or_lt_of_le hk with hμ | hlt
    · obtain ⟨h₁, hh₁, hk₁, _, hν₁, hh₁_eq, R₁', hR₁'⟩ := peel_outer hμ R₁
      obtain ⟨h₂, hh₂, hk₂, _, hν₂, hh₂_eq, R₂', hR₂'⟩ := peel_outer hμ R₂
      have hinit : initRow h₁ = initRow h₂ := congrArg Fin.val ((permSRTDiag hμ.le R₁).injective
        ((outer_perm_last hμ R₁ hh₁ hk₁).trans (heq ▸ (outer_perm_last hμ R₂ hh₂ hk₂).symm)))
      have := R₁.ir hh₁ hk₁; have := R₂.ir hh₂ hk₂
      have h1 := permSRTDiag_recurrence hμ R₁ hh₁ hk₁ rfl hν₁ R₁' hR₁'
      have h2 := permSRTDiag_recurrence hμ R₂ hh₂ hk₂ rfl hν₂ R₂' hR₂'
      rw [heq, show (Fin.cycleIcc ⟨initRow h₁, by omega⟩ (Fin.last k) : Perm (Fin (k + 1))) =
        Fin.cycleIcc ⟨initRow h₂, by omega⟩ (Fin.last k) from
        congrArg (Fin.cycleIcc · (Fin.last k)) (Fin.ext hinit)] at h1
      have hrec := viaEmb_inj ((mul_left_inj _).mp (h1.symm.trans h2))
      have hν_eq : μ.removeRimHook (initRow h₁, 0) = μ.removeRimHook (initRow h₂, 0) :=
        congrArg (fun r ↦ μ.removeRimHook (r, 0)) hinit
      have hR'_eq := congrArg SpecialRimHookTableau.blocks
        (ih hν₁ (hrec.trans (permSRT_cast hν_eq hν₂ R₂').symm))
      exact SpecialRimHookTableau.ext (by rw [← insert_erase hh₁, ← insert_erase hh₂, ← hR₁',
        hR'_eq, blocks_cast hν_eq, hR₂', hh₁_eq, hh₂_eq, hinit])
    · have hk' : μ.colLen 0 ≤ k := Nat.lt_succ_iff.mp hlt
      rw [permSRTDiag_cast_succ hk', permSRTDiag_cast_succ hk'] at heq
      exact ih hk' (viaEmb_inj heq)
/-- **`thm:SRT-and-Permutations` (injectivity)**. -/
theorem permSRT_injective {n : ℕ} {lam : n.Partition} :
    Function.Injective (permSRT (lam := lam)) :=
  permSRTDiag_injective (colLen_zero_ofPartition lam).le

/-- **`thm:SRT-and-Permutations` (sign preservation, diagram form)**. -/
theorem sgn_permSRTDiag {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k)
    (R : SpecialRimHookTableau μ) : R.sgn = Perm.sign (permSRTDiag hk R) := by
  induction k generalizing μ with
  | zero =>
    have hemp : R.blocks = ∅ := eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
      have := R.termRow_lt_colLen hg; omega
    rw [sgn_def, hemp, prod_empty, Subsingleton.elim (permSRTDiag hk R) 1, map_one]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with hμ | hlt
    · obtain ⟨h, hh, hk0, _, hν_col, _, R', hR'⟩ := peel_outer hμ R
      obtain ⟨hinit, hterm_h, _, _⟩ := outer_term hμ R hh hk0
      have hsgn_R : R.sgn = (-1 : ℤˣ) ^ (k - initRow h) * R'.sgn := by
        rw [sgn_def, ← mul_prod_erase R.blocks _ hh, hterm_h, sgn_def, hR']
      let r₀ : Fin (k + 1) := ⟨initRow h, by omega⟩
      rw [hsgn_R, ih hν_col R', permSRTDiag_recurrence hμ R hh hk0 rfl hν_col R' hR', map_mul,
        viaFintypeEmbedding_sign, Perm.sign_inv,
        Fin.sign_cycleIcc_of_le (show r₀ ≤ Fin.last k from hinit)]
      simp only [Fin.val_last, r₀, mul_comm]
    · have hk' : μ.colLen 0 ≤ k := Nat.lt_succ_iff.mp hlt
      rw [permSRTDiag_cast_succ hk', viaFintypeEmbedding_sign, ih hk' R]
/-- **`thm:SRT-and-Permutations` (sign)**: `R.sgn = Equiv.Perm.sign (permSRT R)`. -/
theorem sgn_permSRT {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) : R.sgn = Perm.sign (permSRT R) :=
  sgn_permSRTDiag (colLen_zero_ofPartition lam).le R
end PeelAndInjectivity

/-! ### Hook Sizes, Constructive Inverse, and Weight-Preserving Bijection -/
section SizeAndInverse

/-- Weak composition entry `Γ_i(R)` evaluated on row `i` of `μ`. -/
def gammaDiagFun (μ : YoungDiagram) (R : SpecialRimHookTableau μ) (i : ℕ) : ℕ :=
  let s := R.blocks.filter fun g ↦ initDiag g = (i : ℤ) - (μ.rowLen i : ℤ) + 1
  if s.Nonempty then ∑ g ∈ s, g.card else 0
/-- The weak composition `Γ(R)` recording the hook size starting on diagonal `i - λ_i + 1`. -/
def SpecialRimHookTableau.gamma {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) (i : Fin lam.parts.card) : ℕ :=
  gammaDiagFun (ofPartition lam) R i.1
theorem gammaDiag_eq {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k)
    (R : SpecialRimHookTableau μ) (i : Fin k) : (gammaDiagFun μ R i.1 : ℤ) =
      (μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + ((permSRTDiag hk R i : ℕ) : ℤ) := by
  have hp := permSRTDiag_apply hk R i
  by_cases hex : ∃ g ∈ R.blocks, initDiag g = (i.1 : ℤ) - (μ.rowLen i.1 : ℤ) + 1
  · obtain ⟨g, hg, hd⟩ := hex; have hc := card_isRimHookCells (R.isRim hg)
    rw [termDiag_of_isSpecial (R.isSpecial g hg), hd] at hc
    rw [permSRTDiagFun_of_mem R hg hd] at hp
    simp only [gammaDiagFun, R.filter_initDiag hg hd, singleton_nonempty, ↓reduceIte, sum_singleton]
    omega
  · push Not at hex; rw [permSRTDiagFun_of_notMem R hex] at hp
    rw [gammaDiagFun, filter_eq_empty_iff.mpr hex, ite_eq_right Finset.not_nonempty_empty]; omega
/-- **`lem:SRT-sizes-perm` (1)**: `(R.gamma i : ℤ) = λ_i - i + permSRT R i`. -/
theorem gamma_eq {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) (i : Fin lam.parts.card) : (R.gamma i : ℤ) =
      ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℤ) + ((permSRT R i : ℕ) : ℤ) :=
  gammaDiag_eq _ R i

theorem content_weight_eq {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) :
    NSym.compWeight (NSym.flattenIntSeq fun i ↦ (R.gamma i : ℤ)) = n := by
  have hp : ∑ i : Fin lam.parts.card, ((permSRT R i : ℕ) : ℤ) = ∑ i : Fin lam.parts.card,
      (i.1 : ℤ) := Equiv.sum_comp (permSRT R) (fun x : Fin lam.parts.card ↦ (x.1 : ℤ))
  have hs : ∑ i : Fin lam.parts.card, (R.gamma i : ℤ) = (n : ℤ) := by
    simp_rw [gamma_eq R, sum_add_distrib, sum_sub_distrib, hp, sub_add_cancel]
    have hc := card_eq_sum_range_rowLen (ofPartition lam) (colLen_zero_ofPartition lam).le
    rw [← Fin.sum_univ_eq_sum_range _ lam.parts.card] at hc
    exact_mod_cast hc.symm.trans (card_ofPartition lam)
  have := NSym.compWeight_flattenIntSeq (fun i ↦ Nat.cast_nonneg (R.gamma i)); omega
/-- The content partition `dec(fl(Γ(R)))` of a special rim hook tableau `R`. -/
noncomputable def SpecialRimHookTableau.content {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) : n.Partition :=
  Equiv.cast (congrArg Nat.Partition (content_weight_eq R))
    (decComp (NSym.flattenIntSeq fun i ↦ (R.gamma i : ℤ)))
/-- Defining equation of `SpecialRimHookTableau.content`. -/
theorem SpecialRimHookTableau.content_def {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) :
    R.content = Equiv.cast (congrArg Nat.Partition (content_weight_eq R))
      (decComp (NSym.flattenIntSeq fun i ↦ (R.gamma i : ℤ))) := rfl

/-- Restriction of a permutation fixing `Fin.last k` to `Perm (Fin k)`. -/
def restrictFixLast {k : ℕ} (σ : Perm (Fin (k + 1)))
    (hfix : σ (Fin.last k) = Fin.last k) : Perm (Fin k) where
  toFun j := ⟨(σ j.castSucc : ℕ), Nat.lt_of_le_of_ne (Fin.is_le _) fun hv ↦
    (Fin.castSucc_lt_last j).ne (σ.injective (Fin.ext (hv.trans (congrArg Fin.val hfix).symm)))⟩
  invFun j := ⟨(σ.symm j.castSucc : ℕ), Nat.lt_of_le_of_ne (Fin.is_le _) fun hv ↦
    (Fin.castSucc_lt_last j).ne ((σ.symm_apply_eq.mp (Fin.ext hv)).trans hfix)⟩
  left_inv j := Fin.ext <| (congrArg (fun x : Fin (k + 1) ↦ (σ.symm x : ℕ)) (Fin.ext rfl)).trans
    (congrArg Fin.val (σ.symm_apply_apply j.castSucc))
  right_inv j := Fin.ext <| (congrArg (fun x : Fin (k + 1) ↦ (σ x : ℕ)) (Fin.ext rfl)).trans
    (congrArg Fin.val (σ.apply_symm_apply j.castSucc))
theorem viaFintypeEmbedding_restrictFixLast {k : ℕ} (σ : Perm (Fin (k + 1)))
    (hfix : σ (Fin.last k) = Fin.last k) :
    (restrictFixLast σ hfix).viaFintypeEmbedding Fin.castSuccEmb = σ := by
  ext x; cases x using Fin.lastCases with
  | last => rw [viaFintypeEmbedding_apply_notMem_range _ _
      fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj, hfix]
  | cast j => rw [← Fin.castSuccEmb_apply, viaFintypeEmbedding_apply_image]; rfl

theorem permToSRT_fix_last {k : ℕ} {μ : YoungDiagram} (hlt : μ.colLen 0 ≤ k)
    {σ : Perm (Fin (k + 1))}
    (hσ : ∀ i : Fin (k + 1), 0 ≤ (μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ)) :
    σ (Fin.last k) = Fin.last k := by
  have h0 := hσ (Fin.last k); simp only [Fin.val_last, μ.rowLen_eq_zero_of_colLen_le hlt] at h0
  exact Fin.ext (by have := (σ (Fin.last k)).is_le; simp only [Fin.val_last]; omega)
theorem permToSRT_step_col {k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 = k + 1)
    (r₀ : Fin (k + 1)) : (μ.removeRimHook (r₀.1, 0)).colLen 0 ≤ k :=
  colLen_rem_le hμ (Nat.lt_succ_iff.mp r₀.2)
theorem permToSRT_step_cond {k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 = k + 1)
    (σ : Perm (Fin (k + 1)))
    (hσ : ∀ i : Fin (k + 1), 0 ≤ (μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ))
    (hfix : (σ * Fin.cycleIcc (σ.symm (Fin.last k)) (Fin.last k)) (Fin.last k) = Fin.last k) :
    let r₀ := σ.symm (Fin.last k)
    let σ' := restrictFixLast (σ * Fin.cycleIcc r₀ (Fin.last k)) hfix
    ∀ j : Fin k, 0 ≤ ((μ.removeRimHook (r₀.1, 0)).rowLen j.1 : ℤ) - (j.1 : ℤ) + (σ' j : ℕ) := by
  intro r₀ σ' j; have hv : (σ' j : ℕ) = (σ (r₀.succAbove j) : ℕ) := by
    change ((σ * Fin.cycleIcc r₀ (Fin.last k)) j.castSucc : ℕ) = _
    rw [Perm.mul_apply, cycleIcc_last_castSucc]
  have := rowLen_rem_succAbove hμ r₀ j; have := hσ (r₀.succAbove j); rw [hv]; omega
theorem permToSRT_cons_notMem {μ : YoungDiagram} {r : ℕ} (hr : (r, 0) ∈ μ)
    (R' : SpecialRimHookTableau (μ.removeRimHook (r, 0))) : μ.rimHookCells (r, 0) ∉ R'.blocks :=
  fun hm ↦ by obtain ⟨c, hc⟩ := nonempty_of_isRimHookCells (isRimHookCells_rimHookCells hr); exact
    (mem_sdiff.mp (rhcEq hr ▸ hc)).2 (R'.subset_cells hm hc)
/-- Cons a special rim hook at row `r` onto an SRT of `μ.removeRimHook (r, 0)`. -/
def permToSRTCons {μ : YoungDiagram} {r : ℕ} (hr : (r, 0) ∈ μ)
    (R' : SpecialRimHookTableau (μ.removeRimHook (r, 0))) : SpecialRimHookTableau μ where
  blocks := insert (μ.rimHookCells (r, 0)) R'.blocks
  isSpecial g hg := (mem_insert.mp hg).elim
    (fun h ↦ h ▸ isSpecialRimHookCells_rimHookCells hr) (R'.isSpecial g)
  disjoint := by
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (permToSRT_cons_notMem hr R')]
    exact ⟨R'.disjoint, fun g hg ↦ disjoint_left.mpr fun c hc hcg ↦
      (mem_sdiff.mp (rhcEq hr ▸ hc)).2 (R'.subset_cells hg hcg)⟩
  cover := by
    rw [biUnion_insert, id_eq, R'.cover, rhcEq hr, sdiff_union_self_eq_union]
    exact union_eq_left.mpr (cells_subset_iff.mpr (removeRimHook_le μ (r, 0)))
/-- The blocks of `permToSRTCons hr R'` are obtained by inserting `μ.rimHookCells (r, 0)`. -/
@[simp] theorem permToSRTCons_blocks {μ : YoungDiagram} {r : ℕ} (hr : (r, 0) ∈ μ)
    (R' : SpecialRimHookTableau (μ.removeRimHook (r, 0))) :
    (permToSRTCons hr R').blocks = insert (μ.rimHookCells (r, 0)) R'.blocks := rfl
theorem permToSRT_cons_perm {k : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 = k + 1)
    (σ : Perm (Fin (k + 1)))
    (hfix : (σ * Fin.cycleIcc (σ.symm (Fin.last k)) (Fin.last k)) (Fin.last k) = Fin.last k)
    (R' : SpecialRimHookTableau (μ.removeRimHook ((σ.symm (Fin.last k)).1, 0)))
    (hR' : permSRTDiag (permToSRT_step_col hμ (σ.symm (Fin.last k))) R' =
      restrictFixLast (σ * Fin.cycleIcc (σ.symm (Fin.last k)) (Fin.last k)) hfix) :
    permSRTDiag hμ.le (permToSRTCons (mem_iff_lt_colLen.mpr (by omega)) R') = σ := by
  let r₀ := σ.symm (Fin.last k); have hr₀ : (r₀.1, 0) ∈ μ := mcl.mpr (by omega)
  let h := μ.rimHookCells (r₀.1, 0); have hinit : initRow h = r₀.1 := initRow_rimHookCells hr₀
  have hlast := rowLen_rem_last hr₀
  have hk0 : (k, 0) ∈ h := YoungDiagram.mem_rimHookCells.mpr ⟨hr₀, mcl.mpr (by omega), fun hm ↦ by
    have := mrl.mp hm; rw [show μ.colLen 0 - 1 = k by omega] at hlast; omega⟩
  have hrec := permSRTDiag_recurrence hμ (permToSRTCons hr₀ R') (mem_insert_self _ _) hk0
    (by rw [hinit]) (permToSRT_step_col hμ r₀) R'
    (by dsimp [permToSRTCons]; rw [erase_insert (permToSRT_cons_notMem hr₀ R')])
  rw [hrec, hR', viaFintypeEmbedding_restrictFixLast,
    show (⟨initRow h, by omega⟩ : Fin (k + 1)) = r₀ from Fin.ext hinit, mul_inv_cancel_right]

/-- Empty SRT of a zero-row diagram. -/
def permToSRTEmpty {μ : YoungDiagram} (hμ : μ.colLen 0 = 0) : SpecialRimHookTableau μ where
  blocks := ∅; isSpecial _ h := absurd h (notMem_empty _); disjoint := by simp
  cover := by rw [biUnion_empty]; ext c; exact ⟨fun h ↦ absurd h (notMem_empty _), fun hc ↦ by
    have := lt_colLen_zero_of_mem (mc.mp hc); omega⟩
/-- Inductive construction of a special rim hook tableau from a bounded permutation. -/
def permToSRTDiagAux : ∀ (k : ℕ) (μ : YoungDiagram) (hk : μ.colLen 0 ≤ k) (σ : Perm (Fin k)),
    (∀ i : Fin k, 0 ≤ (μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ)) →
    {R : SpecialRimHookTableau μ // permSRTDiag hk R = σ}
  | 0, μ, hk, σ, _ => ⟨permToSRTEmpty (Nat.eq_zero_of_le_zero hk), Subsingleton.elim _ _⟩
  | k + 1, μ, hk, σ, hσ =>
    if hlt : μ.colLen 0 ≤ k then
      let hfix := permToSRT_fix_last hlt hσ
      let ih := permToSRTDiagAux k μ hlt (restrictFixLast σ hfix)
        (fun j ↦ by simpa [restrictFixLast] using hσ j.castSucc)
      ⟨ih.1, by rw [permSRTDiag_cast_succ hlt, ih.2, viaFintypeEmbedding_restrictFixLast]⟩
    else
      have hμ : μ.colLen 0 = k + 1 := by omega
      let r₀ := σ.symm (Fin.last k)
      let hfix : (σ * Fin.cycleIcc r₀ (Fin.last k)) (Fin.last k) = Fin.last k := by
        rw [Perm.mul_apply, Fin.cycleIcc_of_last (Fin.le_last _)]; exact σ.apply_symm_apply _
      let ih := permToSRTDiagAux k (μ.removeRimHook (r₀.1, 0)) (permToSRT_step_col hμ r₀)
        (restrictFixLast (σ * Fin.cycleIcc r₀ (Fin.last k)) hfix)
        (permToSRT_step_cond hμ σ hσ hfix)
      ⟨permToSRTCons (mem_iff_lt_colLen.mpr (by omega)) ih.1,
        permToSRT_cons_perm hμ σ hfix ih.1 ih.2⟩
/-- Constructive inverse (`lem:SRT-sizes-perm` (2)) sending `σ` to `R` with `permSRT R = σ`. -/
def permToSRT {n : ℕ} (lam : n.Partition) (σ : Perm (Fin lam.parts.card))
    (hσ : ∀ i : Fin lam.parts.card,
      0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ)) :
    SpecialRimHookTableau (ofPartition lam) :=
  (permToSRTDiagAux lam.parts.card (ofPartition lam) (colLen_zero_ofPartition lam).le σ hσ).1
theorem permSRT_permToSRT {n : ℕ} (lam : n.Partition) (σ : Perm (Fin lam.parts.card))
    (hσ : ∀ i : Fin lam.parts.card,
      0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ)) :
    permSRT (permToSRT lam σ hσ) = σ :=
  (permToSRTDiagAux lam.parts.card (ofPartition lam) (colLen_zero_ofPartition lam).le σ hσ).2

/-- **`cor:SRT-Perm-wt-preserving-bijection`**: weight-preserving bijection between `SRT_λ` and
bounded permutations. -/
noncomputable def srtEquivPermNonneg {n : ℕ} (lam : n.Partition) :
    SpecialRimHookTableau (ofPartition lam) ≃ {σ : Perm (Fin lam.parts.card) //
      ∀ i : Fin lam.parts.card, 0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ)}
    where
  toFun R := ⟨permSRT R, fun i ↦ by rw [← gamma_eq R i]; exact Nat.cast_nonneg _⟩
  invFun σ := permToSRT lam σ.1 σ.2
  left_inv R := permSRT_injective (permSRT_permToSRT lam (permSRT R) _)
  right_inv σ := Subtype.ext (permSRT_permToSRT lam σ.1 σ.2)
@[simp] theorem srtEquivPermNonneg_apply {n : ℕ} (lam : n.Partition)
    (R : SpecialRimHookTableau (ofPartition lam)) : (srtEquivPermNonneg lam R).1 = permSRT R := rfl
@[simp] theorem srtEquivPermNonneg_symm_apply {n : ℕ} (lam : n.Partition)
    (σ : {σ : Perm (Fin lam.parts.card) // ∀ i : Fin lam.parts.card,
      0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ)}) :
    (srtEquivPermNonneg lam).symm σ = permToSRT lam σ.1 σ.2 := rfl
end SizeAndInverse

/-! ### Eğecioğlu--Remmel Jacobi--Trudi Corollary and Concrete Witness -/
section JacobiTrudiAndWitness
open SpecialRimHookTableau (sgn_def)

/-- **Eğecioğlu--Remmel Jacobi--Trudi determinant expansion**. -/
theorem det_hsymmInt_eq_sum_srt (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    (Matrix.of fun i j : Fin lam.parts.card ↦ TauCeti.hsymmInt ι R
        (((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ))).det =
      ∑ T : SpecialRimHookTableau (ofPartition lam), ((T.sgn : ℤ) : MvPolynomial ι R) *
        ∏ i : Fin lam.parts.card, MvPolynomial.hsymm ι R (T.gamma i) := by
  let M : Matrix (Fin lam.parts.card) (Fin lam.parts.card) (MvPolynomial ι R) := Matrix.of
    fun i j ↦ TauCeti.hsymmInt ι R (((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ))
  rw [← Matrix.det_transpose M, Matrix.det_apply, ← sum_filter_of_ne
    (p := fun σ : Perm (Fin lam.parts.card) ↦
      ∀ i, 0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ)) fun σ _ hn ↦ by
    by_contra h; push Not at h; obtain ⟨i₀, hi₀⟩ := h
    exact hn (by rw [prod_eq_zero (mem_univ i₀) (TauCeti.hsymmInt_of_neg hi₀), smul_zero]),
    ← sum_coe_sort (univ.filter _)]
  refine (Fintype.sum_equiv ((srtEquivPermNonneg lam).trans (Equiv.subtypeEquivRight fun _ ↦
    by simp only [mem_filter, mem_univ, true_and])) _ _ fun T ↦ ?_).symm
  symm; have hsgn : Perm.sign (permSRT T) • (1 : MvPolynomial ι R) = ((T.sgn : ℤ) : _) := by
    rw [← sgn_permSRT T, Units.smul_def, zsmul_one]
  change (Perm.sign (permSRT T) • ∏ i : Fin lam.parts.card, M i (permSRT T i)) = _
  rw [← one_mul (∏ i, M i (permSRT T i)), ← smul_mul_assoc, hsgn]; congr 1
  refine prod_congr rfl fun i _ ↦ ?_; have hγ := gamma_eq T i
  have hn : 0 ≤ ((ofPartition lam).rowLen i.1 : ℤ) - (i.1 : ℕ) + ((permSRT T i : ℕ) : ℤ) := by
    omega
  simp only [M, Matrix.of_apply, TauCeti.hsymmInt_of_nonneg hn]; congr 1; omega
/-- **Eğecioğlu--Remmel Schur polynomial expansion** (`EgeRem90`, Theorem 1). -/
theorem schurPoly_eq_sum_srt (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) : TauCeti.schurPoly ι R lam =
      ∑ T : SpecialRimHookTableau (ofPartition lam), ((T.sgn : ℤ) : MvPolynomial ι R) *
        ∏ i : Fin lam.parts.card, MvPolynomial.hsymm ι R (T.gamma i) := by
  rw [TauCeti.schurPoly_eq_det_hsymmInt lam le_rfl, det_hsymmInt_eq_sum_srt]

/-- Concrete partition `λ = (3, 2, 1)` of `6`. -/
def lam321 : Nat.Partition 6 := Nat.Partition.ofSums 6 [3, 2, 1] (by decide)
private lemma l321_parts : lam321.parts = ↑[3, 2, 1] := by
  rw [lam321, Nat.Partition.ofSums_parts]; simp
private lemma l321_card : lam321.parts.card = 3 := by rw [l321_parts]; simp
private lemma l321_row (r : ℕ) : (ofPartition lam321).rowLen r =
    if r = 0 then 3 else if r = 1 then 2 else if r = 2 then 1 else 0 := by
  rw [rowLen_ofPartition, l321_parts, show (↑[3, 2, 1] : Multiset ℕ) = 3 ::ₘ 2 ::ₘ {1} from rfl,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  rcases r with _ | _ | _ | r <;> rfl
/-- Concrete witness SRT on `λ = (3, 2, 1)` (`fig:SRHT-def`). -/
noncomputable def srtWitness321 : SpecialRimHookTableau (ofPartition lam321) where
  blocks := {{(0, 0), (0, 1), (0, 2)}, {(1, 0), (1, 1), (2, 0)}}
  isSpecial g hg := by
    let μ := ofPartition lam321; let ν := μ.removeRimHook (1, 0)
    have h10 : (1, 0) ∈ μ := mrl.mpr (by rw [l321_row]; decide)
    have hνr r : ν.rowLen r = if r = 0 then 3 else 0 := by
      rw [rowLen_removeRimHook h10, removeRimHookRowLen_def, colLen_zero_ofPartition, l321_card]
      dsimp [μ]; simp_rw [l321_row]; split_ifs <;> omega
    have h00 : (0, 0) ∈ ν := mrl.mpr (by rw [hνr]; decide)
    have hνc : ν.colLen 0 = 1 := le_antisymm (not_lt.mp fun h ↦ by
      have := mrl.mp (mcl.mpr h); rw [hνr] at this; split_ifs at this <;> omega) (mcl.mp h00)
    rcases mem_insert.mp hg with rfl | hg'
    · exact (show ({(0, 0), (0, 1), (0, 2)} : Finset (ℕ × ℕ)) = ν.rimHookCells (0, 0) from by
        rw [rhcEq h00]; ext ⟨i, j⟩; rw [msd, rowLen_removeRimHook h00, removeRimHookRowLen_def,
          hνc]; dsimp; simp_rw [hνr]; simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        split_ifs <;> omega) ▸ isSpecialRimHookCells_rimHookCells h00
    · rw [mem_singleton.mp hg']
      exact (show ({(1, 0), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) = μ.rimHookCells (1, 0) from by
        rw [rhcEq h10]; ext ⟨i, j⟩; rw [msd, hνr]; dsimp [μ]
        simp_rw [l321_row, mem_insert, mem_singleton, Prod.mk.injEq]; split_ifs <;> omega) ▸
        isSpecialRimHookCells_rimHookCells h10
  disjoint := by rw [coe_insert, coe_singleton, Set.pairwiseDisjoint_insert]; exact
    ⟨Set.pairwiseDisjoint_singleton _ _, fun _ hx _ ↦ by rw [hx]; decide⟩
  cover := by
    have hc : (ofPartition lam321).cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by
      ext ⟨i, j⟩; simp only [mem_cells, mrl, l321_row, mem_insert, mem_singleton, Prod.mk.injEq]
      split_ifs <;> omega
    rw [hc]; decide
/-- Witness check on `λ = (3, 2, 1)` exercising both Case (1) and Case (2) of `permSRT`. -/
theorem srtWitness321_spec :
    lam321.parts.card = 3 ∧ (∀ i : Fin lam321.parts.card, (permSRT srtWitness321 i : ℕ) =
      [0, 2, 1].getD i.1 0) ∧ srtWitness321.sgn = -1 ∧
    (∀ i : Fin lam321.parts.card, srtWitness321.gamma i = [3, 3, 0].getD i.1 0) := by
  let b₁ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2)}
  let b₂ : Finset (ℕ × ℕ) := {(1, 0), (1, 1), (2, 0)}
  have hb : srtWitness321.blocks = {b₁, b₂} := rfl
  have hr : (ofPartition lam321).rowLen 0 = 3 ∧ (ofPartition lam321).rowLen 1 = 2 ∧
      (ofPartition lam321).rowLen 2 = 1 := by simp only [l321_row]; decide
  have h1 : initRow b₁ = 0 ∧ termRow b₁ = 0 ∧
      initDiag b₁ = (0 : ℤ) - (ofPartition lam321).rowLen 0 + 1 := by rw [hr.1]; decide
  have h2 : initRow b₂ = 1 ∧ termRow b₂ = 2 ∧
      initDiag b₂ = (1 : ℤ) - (ofPartition lam321).rowLen 1 + 1 := by rw [hr.2.1]; decide
  have hnone : ∀ g ∈ srtWitness321.blocks,
      initDiag g ≠ (2 : ℤ) - ((ofPartition lam321).rowLen 2 : ℤ) + 1 := by
    rw [hb, hr.2.2]; simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; decide
  have hboth (i : Fin lam321.parts.card) : (permSRT srtWitness321 i : ℕ) = [0, 2, 1].getD i.1 0 ∧
      srtWitness321.gamma i = [3, 3, 0].getD i.1 0 := by
    have hm := permSRT_apply srtWitness321 i; have hg := gamma_eq srtWitness321 i
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · rw [permSRTFun, permSRTDiagFun_of_mem _ (hb ▸ mem_insert_self _ _) h1.2.2, h1.2.1] at hm
      rw [hr.1] at hg; dsimp at hm hg ⊢; exact ⟨by change _ = 0; omega, by change _ = 3; omega⟩
    · rw [permSRTFun, permSRTDiagFun_of_mem _ (hb ▸ mem_insert_of_mem (mem_singleton_self _))
        h2.2.2, h2.2.1] at hm
      rw [hr.2.1] at hg; dsimp at hm hg ⊢; exact ⟨by change _ = 2; omega, by change _ = 3; omega⟩
    · rw [permSRTFun, permSRTDiagFun_of_notMem _ hnone, hr.2.2] at hm; rw [hr.2.2] at hg
      dsimp at hm hg ⊢; exact ⟨by change _ = 1; omega, by change _ = 0; omega⟩
    · exfalso; have := l321_card; omega
  refine ⟨l321_card, fun i ↦ (hboth i).1, ?_, fun i ↦ (hboth i).2⟩
  rw [sgn_def, hb, prod_pair (by decide : b₁ ≠ b₂), h1.1, h1.2.1, h2.1, h2.2.1]; decide
end JacobiTrudiAndWitness

end Papers.arxiv_2511_18156
