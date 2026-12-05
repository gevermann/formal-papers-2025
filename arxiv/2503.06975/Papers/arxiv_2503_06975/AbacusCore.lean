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

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.ResidueQuotient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Corner

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Partitions, Abaci, Charged Residues, and Cores

This module formalizes Section 1 of Salim Rostam, *A window to the Bruhat order on the affine
symmetric group* (`arXiv:2503.06975v1`), building directly on the canonical `YoungDiagram`,
`YoungDiagram.IsAddable`, `YoungDiagram.addCell`, `YoungDiagram.IsCorner`, `YoungDiagram.erase`,
`YoungDiagram.IsCore`, `YoungDiagram.shiftedBetaSet`, `Abacus.IsMayaSet`, and
`YoungDiagram.cellResidue` APIs under standard Lean axioms.

## Main declarations

- **Addable and removable nodes**: `isAddable_iff_exists_cells_eq_insert`,
  `isCorner_iff_exists_cells_eq_erase`, `isCorner_iff_rowLen`, `isCorner_of_le_of_isCorner`, and
  `mem_or_isAddable_of_le_of_isAddable`.
- **Abaci and charge**: `PaperIsAbacus`, `paperIsAbacus_iff_isMayaSet`, `abacusDiagram`,
  `diagOfAbacus`, `chargeOfAbacus`, `shiftedBetaSet_diagOfAbacus`,
  `eq_diagOfAbacus_of_shiftedBetaSet_eq`, `finite_inter_Ioi_shiftedBetaSet`,
  `ncard_inter_Ioi_shiftedBetaSet`, and `charge_eq_of_ncard_inter_Ioi_eq`.
- **Charged residues and cores**: `chargedResidue`, `chargedResidue_zero_zero`,
  `chargedResidue_zero_eq_cellResidue`, `HasAddableRes`, `HasRemovableRes`,
  `chargedResidue_rowEnd`, `isAddable_iff_abacus`, `isCorner_iff_abacus`,
  `hasAddableRes_iff_abacus`, `hasRemovableRes_iff_abacus`,
  `isCore_iff_shiftedBetaSet_sub_mem`, and `not_hasAddableRes_and_hasRemovableRes`.
-/

public section

namespace Papers.arxiv_2503_06975

open YoungDiagram Abacus

/-! ### Addable and removable nodes -/

/-- Row-length characterization of removable (corner) nodes. -/
theorem isCorner_iff_rowLen (lam : YoungDiagram) (r s : ℕ) :
    lam.IsCorner (r, s) ↔ s + 1 = lam.rowLen r ∧ lam.rowLen (r + 1) ≤ s := by
  rw [YoungDiagram.isCorner_def]
  simp only [YoungDiagram.mem_iff_lt_rowLen, not_lt]
  omega

/-- A node `x` is addable for `lam` if and only if `x ∉ lam` and `insert x lam.cells` is the cell
set of a Young diagram (`main.tex:361`). -/
theorem isAddable_iff_exists_cells_eq_insert (lam : YoungDiagram) (x : ℕ × ℕ) :
    lam.IsAddable x ↔ x ∉ lam ∧ ∃ mu : YoungDiagram, mu.cells = insert x lam.cells := by
  constructor
  · intro hx
    exact ⟨hx.notMem, lam.addCell x, hx.cells_addCell_eq_insert⟩
  · rintro ⟨hxnot, mu, hmu⟩
    rw [YoungDiagram.isAddable_iff_isLowerSet]
    refine ⟨hxnot, ?_⟩
    have hlow := mu.isLowerSet
    rwa [← Finset.coe_insert, ← hmu]

/-- A node `x` is removable (a corner) for `lam` if and only if `x ∈ lam` and `lam.cells.erase x`
is the cell set of a Young diagram (`main.tex:362`). -/
theorem isCorner_iff_exists_cells_eq_erase (lam : YoungDiagram) (x : ℕ × ℕ) :
    lam.IsCorner x ↔ x ∈ lam ∧ ∃ mu : YoungDiagram, mu.cells = lam.cells.erase x := by
  constructor
  · intro hx
    exact ⟨hx.mem, lam.erase x, hx.cells_erase⟩
  · rintro ⟨hxmem, mu, hmu⟩
    rw [YoungDiagram.isCorner_def]
    refine ⟨hxmem, fun hright ↦ ?_, fun hbelow ↦ ?_⟩
    · have hne : (x.1, x.2 + 1) ≠ x := fun h ↦ by
        have := congrArg Prod.snd h
        omega
      have hmem : (x.1, x.2 + 1) ∈ mu := by
        change (x.1, x.2 + 1) ∈ mu.cells
        rw [hmu]
        exact Finset.mem_erase.mpr ⟨hne, hright⟩
      have hxmu : x ∈ mu :=
        mu.isLowerSet (show x ≤ (x.1, x.2 + 1) from ⟨le_rfl, Nat.le_succ _⟩) hmem
      change x ∈ mu.cells at hxmu
      rw [hmu] at hxmu
      exact Finset.notMem_erase x lam.cells hxmu
    · have hne : (x.1 + 1, x.2) ≠ x := fun h ↦ by
        have := congrArg Prod.fst h
        omega
      have hmem : (x.1 + 1, x.2) ∈ mu := by
        change (x.1 + 1, x.2) ∈ mu.cells
        rw [hmu]
        exact Finset.mem_erase.mpr ⟨hne, hbelow⟩
      have hxmu : x ∈ mu :=
        mu.isLowerSet (show x ≤ (x.1 + 1, x.2) from ⟨Nat.le_succ _, le_rfl⟩) hmem
      change x ∈ mu.cells at hxmu
      rw [hmu] at hxmu
      exact Finset.notMem_erase x lam.cells hxmu

/-- If `lam ≤ mu` and `x ∈ lam` is removable for `mu`, then `x` is removable for `lam`. -/
theorem isCorner_of_le_of_isCorner {lam mu : YoungDiagram} {x : ℕ × ℕ} (hle : lam ≤ mu)
    (hx : x ∈ lam) (hmu : mu.IsCorner x) : lam.IsCorner x := by
  rw [YoungDiagram.isCorner_def]
  exact ⟨hx, fun h ↦ hmu.right_notMem (hle h), fun h ↦ hmu.below_notMem (hle h)⟩

/-- If `lam ≤ mu` and `x` is addable for `lam`, then either `x ∈ mu` or `x` is addable for
`mu`. -/
theorem mem_or_isAddable_of_le_of_isAddable {lam mu : YoungDiagram} {x : ℕ × ℕ} (hle : lam ≤ mu)
    (hlam : lam.IsAddable x) : x ∈ mu ∨ mu.IsAddable x := by
  by_cases hx : x ∈ mu
  · exact Or.inl hx
  · exact Or.inr ((YoungDiagram.isAddable_def mu x).mpr ⟨hx, fun _ hd ↦ hle (hlam.mem_of_lt hd)⟩)

/-! ### Abaci and charge -/

/-- A subset `A ⊆ ℤ` is an abacus if there exists `s : ℕ` containing all integers `≤ -s` and
disjoint from all integers `≥ s`. -/
def PaperIsAbacus (A : Set ℤ) : Prop :=
  ∃ s : ℕ, (∀ q : ℤ, q ≤ -(s : ℤ) → q ∈ A) ∧ (∀ q : ℤ, (s : ℤ) ≤ q → q ∉ A)

/-- Definitional characterization of `PaperIsAbacus`. -/
theorem paperIsAbacus_def (A : Set ℤ) :
    PaperIsAbacus A ↔
      ∃ s : ℕ, (∀ q : ℤ, q ≤ -(s : ℤ) → q ∈ A) ∧ (∀ q : ℤ, (s : ℤ) ≤ q → q ∉ A) :=
  Iff.rfl

/-- `PaperIsAbacus` is equivalent to the canonical Maya-set predicate `Abacus.IsMayaSet`. -/
theorem paperIsAbacus_iff_isMayaSet (A : Set ℤ) : PaperIsAbacus A ↔ Abacus.IsMayaSet A := by
  rw [paperIsAbacus_def, Abacus.isMayaSet_iff]
  constructor
  · rintro ⟨s, hlo, hhi⟩
    exact ⟨⟨-(s : ℤ), hlo⟩, ⟨(s : ℤ) - 1, fun q hq ↦ by
      by_contra hlt
      exact hhi q (by omega) hq⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨a.natAbs + b.natAbs + 1, fun q hq ↦ ha q ?_, fun q hq hmem ↦ ?_⟩
    · rcases Int.natAbs_eq a with h | h <;> omega
    · have hqb : q ≤ b := hb q hmem
      rcases Int.natAbs_eq b with h | h <;> omega

/-- The `c`-charged abacus diagram of a Young diagram `lam`, equal to `lam.shiftedBetaSet c`. -/
def abacusDiagram (c : ℤ) (lam : YoungDiagram) : Set ℤ :=
  lam.shiftedBetaSet c

/-- Definitional identity relating `abacusDiagram` and `YoungDiagram.shiftedBetaSet`. -/
theorem abacusDiagram_def (c : ℤ) (lam : YoungDiagram) :
    abacusDiagram c lam = lam.shiftedBetaSet c := by
  rfl

/-- The `c`-charged abacus of the empty Young diagram is `{q : ℤ | q ≤ c}`. -/
@[simp]
theorem abacusDiagram_bot (c : ℤ) : abacusDiagram c ⊥ = {q : ℤ | q ≤ c} :=
  YoungDiagram.shiftedBetaSet_bot c

/-- Every charged abacus diagram of a Young diagram satisfies `PaperIsAbacus`. -/
theorem paperIsAbacus_abacusDiagram (c : ℤ) (lam : YoungDiagram) :
    PaperIsAbacus (abacusDiagram c lam) :=
  (paperIsAbacus_iff_isMayaSet _).mpr (Abacus.isMayaSet_shiftedBetaSet c lam)

/-- The unique Young diagram associated with a Maya set (abacus) `A`. -/
noncomputable def diagOfAbacus {A : Set ℤ} (hA : Abacus.IsMayaSet A) : YoungDiagram :=
  hA.existsUnique_shiftedBetaSet.choose.2

/-- The unique charge associated with a Maya set (abacus) `A`. -/
noncomputable def chargeOfAbacus {A : Set ℤ} (hA : Abacus.IsMayaSet A) : ℤ :=
  hA.existsUnique_shiftedBetaSet.choose.1

/-- Recovering an abacus `A` from `diagOfAbacus hA` and `chargeOfAbacus hA`. -/
@[simp]
theorem shiftedBetaSet_diagOfAbacus {A : Set ℤ} (hA : Abacus.IsMayaSet A) :
    (diagOfAbacus hA).shiftedBetaSet (chargeOfAbacus hA) = A :=
  hA.existsUnique_shiftedBetaSet.choose_spec.1

/-- Uniqueness of the Young diagram and charge representing a Maya set `A`. -/
theorem eq_diagOfAbacus_of_shiftedBetaSet_eq {A : Set ℤ} (hA : Abacus.IsMayaSet A)
    {c : ℤ} {lam : YoungDiagram} (h : lam.shiftedBetaSet c = A) :
    lam = diagOfAbacus hA ∧ c = chargeOfAbacus hA := by
  have heq : lam.shiftedBetaSet c = (diagOfAbacus hA).shiftedBetaSet (chargeOfAbacus hA) :=
    h.trans (shiftedBetaSet_diagOfAbacus hA).symm
  have ⟨hc, hlam⟩ := YoungDiagram.shiftedBetaSet_inj.mp heq
  exact ⟨hlam, hc⟩

/-- The Young diagram recovered from `lam.shiftedBetaSet c` is `lam`. -/
@[simp]
theorem diagOfAbacus_shiftedBetaSet (c : ℤ) (lam : YoungDiagram) :
    diagOfAbacus (Abacus.isMayaSet_shiftedBetaSet c lam) = lam :=
  ((eq_diagOfAbacus_of_shiftedBetaSet_eq (Abacus.isMayaSet_shiftedBetaSet c lam) rfl).1).symm

/-- The charge recovered from `lam.shiftedBetaSet c` is `c`. -/
@[simp]
theorem chargeOfAbacus_shiftedBetaSet (c : ℤ) (lam : YoungDiagram) :
    chargeOfAbacus (Abacus.isMayaSet_shiftedBetaSet c lam) = c :=
  ((eq_diagOfAbacus_of_shiftedBetaSet_eq (Abacus.isMayaSet_shiftedBetaSet c lam) rfl).2).symm

/-- Every integer `q ≤ K` lies in `lam.shiftedBetaSet c` if and only if `K ≤ c - lam.colLen 0`. -/
theorem forall_le_mem_shiftedBetaSet_iff (c K : ℤ) (lam : YoungDiagram) :
    (∀ q ≤ K, q ∈ lam.shiftedBetaSet c) ↔ K ≤ c - (lam.colLen 0 : ℤ) := by
  constructor
  · intro hall
    by_cases h0 : lam.colLen 0 = 0
    · by_contra hgt
      push Not at hgt
      have hmem : c + 1 ∈ lam.shiftedBetaSet c := hall (c + 1) (by omega)
      rw [YoungDiagram.mem_shiftedBetaSet_iff] at hmem
      rcases hmem with ⟨k, hk⟩
      have hneg := lam.intBetaNumber_eq_neg_of_colLen_le (show lam.colLen 0 ≤ k by omega)
      omega
    · by_contra hgt
      push Not at hgt
      have hmem : c - (lam.colLen 0 : ℤ) + 1 ∈ lam.shiftedBetaSet c :=
        hall (c - (lam.colLen 0 : ℤ) + 1) (by omega)
      rw [YoungDiagram.mem_shiftedBetaSet_iff] at hmem
      rcases hmem with ⟨k, hk⟩
      by_cases hkle : lam.colLen 0 ≤ k
      · have hneg := lam.intBetaNumber_eq_neg_of_colLen_le hkle
        omega
      · have hklt : k < lam.colLen 0 := by omega
        have hrow : 0 < lam.rowLen k :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hklt)
        rw [YoungDiagram.intBetaNumber_apply] at hk
        omega
  · intro hK q hq
    rw [YoungDiagram.mem_shiftedBetaSet_iff]
    refine ⟨(c - q).toNat, ?_⟩
    have hle : lam.colLen 0 ≤ (c - q).toNat := by omega
    rw [lam.intBetaNumber_eq_neg_of_colLen_le hle]
    omega

/-- The set of beads in `lam.shiftedBetaSet c` strictly above any cutoff `K` is finite. -/
theorem finite_inter_Ioi_shiftedBetaSet (c K : ℤ) (lam : YoungDiagram) :
    (Set.Ioi K ∩ lam.shiftedBetaSet c).Finite := by
  rcases (Abacus.isMayaSet_iff.mp (Abacus.isMayaSet_shiftedBetaSet c lam)).2 with ⟨B, hB⟩
  refine (Set.finite_Icc K B).subset ?_
  rintro q ⟨hqK, hq⟩
  exact ⟨le_of_lt hqK, hB q hq⟩

/-- Cutoff bead-count formula: for any `K ≤ c - lam.colLen 0`, the beads of `lam.shiftedBetaSet c`
strictly greater than `K` are in bijection with `Fin (c - K).toNat` via
`k ↦ lam.intBetaNumber k + c`, so their `Set.ncard` equals `(c - K).toNat`. -/
theorem ncard_inter_Ioi_shiftedBetaSet (c : ℤ) (lam : YoungDiagram) {K : ℤ}
    (hK : K ≤ c - (lam.colLen 0 : ℤ)) :
    (Set.Ioi K ∩ lam.shiftedBetaSet c).ncard = (c - K).toNat := by
  set N : ℕ := (c - K).toNat
  let f : Fin N → ℤ := fun k ↦ lam.intBetaNumber k.1 + c
  have hfinj : Function.Injective f := by
    intro a b hab
    have hbeta : lam.intBetaNumber a.1 = lam.intBetaNumber b.1 := by
      dsimp [f] at hab
      omega
    exact Fin.ext (lam.strictAnti_intBetaNumber.injective hbeta)
  have hrange : Set.range f = Set.Ioi K ∩ lam.shiftedBetaSet c := by
    ext q
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_Ioi,
      YoungDiagram.mem_shiftedBetaSet_iff, f]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨?_, ⟨k.1, rfl⟩⟩
      rw [YoungDiagram.intBetaNumber_apply]
      have hk : (k.1 : ℤ) < c - K := by omega
      omega
    · rintro ⟨hqK, k, rfl⟩
      by_cases hkN : k < N
      · exact ⟨⟨k, hkN⟩, rfl⟩
      · exfalso
        have hcol : lam.colLen 0 ≤ k := by omega
        have hneg := lam.intBetaNumber_eq_neg_of_colLen_le hcol
        omega
  rw [← hrange, Set.ncard_range_of_injective hfinj, Nat.card_fin]

/-- Two charged Young diagrams having the same number of beads strictly above a common cutoff `K`
lying below both solid tails must have the same charge. -/
theorem charge_eq_of_ncard_inter_Ioi_eq {c₁ c₂ K : ℤ} {lam₁ lam₂ : YoungDiagram}
    (hK₁ : K ≤ c₁ - (lam₁.colLen 0 : ℤ)) (hK₂ : K ≤ c₂ - (lam₂.colLen 0 : ℤ))
    (hcard : (Set.Ioi K ∩ lam₁.shiftedBetaSet c₁).ncard =
      (Set.Ioi K ∩ lam₂.shiftedBetaSet c₂).ncard) : c₁ = c₂ := by
  rw [ncard_inter_Ioi_shiftedBetaSet c₁ lam₁ hK₁,
      ncard_inter_Ioi_shiftedBetaSet c₂ lam₂ hK₂] at hcard
  omega

/-- Sliding-left charge formula for an arbitrary Maya set containing all integers `≤ K`. -/
theorem chargeOfAbacus_eq_add_ncard_inter_Ioi {A : Set ℤ} (hA : Abacus.IsMayaSet A) {K : ℤ}
    (hK : ∀ q ≤ K, q ∈ A) :
    chargeOfAbacus hA = K + ((Set.Ioi K ∩ A).ncard : ℤ) := by
  have hA' : (diagOfAbacus hA).shiftedBetaSet (chargeOfAbacus hA) = A :=
    shiftedBetaSet_diagOfAbacus hA
  have hK' : K ≤ chargeOfAbacus hA - ((diagOfAbacus hA).colLen 0 : ℤ) := by
    rw [← forall_le_mem_shiftedBetaSet_iff, hA']
    exact hK
  have hcard := ncard_inter_Ioi_shiftedBetaSet (chargeOfAbacus hA) (diagOfAbacus hA) hK'
  rw [hA'] at hcard
  omega

/-! ### Charged residues and core partitions -/

/-- The `e`-residue of a 0-indexed node `x = (r, s)` with respect to charge `c`:
`s - r + c (mod e)`. -/
def chargedResidue (e : ℕ) (c : ℤ) (x : ℕ × ℕ) : ZMod e :=
  (((x.2 : ℤ) - (x.1 : ℤ) + c : ℤ) : ZMod e)

/-- Definitional formula for `chargedResidue`. -/
theorem chargedResidue_def (e : ℕ) (c : ℤ) (x : ℕ × ℕ) :
    chargedResidue e c x = (((x.2 : ℤ) - (x.1 : ℤ) + c : ℤ) : ZMod e) := by
  rfl

/-- Shifting the charge adds `(c : ZMod e)` to the uncharged residue. -/
theorem chargedResidue_eq_zero_add (e : ℕ) (c : ℤ) (x : ℕ × ℕ) :
    chargedResidue e c x = chargedResidue e 0 x + (c : ZMod e) := by
  simp only [chargedResidue_def, add_zero, Int.cast_add]

/-- The top-left node `(0, 0)` always has charged residue `c (mod e)`. -/
@[simp]
theorem chargedResidue_zero_zero (e : ℕ) (c : ℤ) :
    chargedResidue e c (0, 0) = (c : ZMod e) := by
  simp [chargedResidue_def]

/-- Bridge between `chargedResidue e 0` and `YoungDiagram.cellResidue e`. -/
theorem chargedResidue_zero_eq_cellResidue {e : ℕ} (he : 0 < e) (x : ℕ × ℕ) :
    chargedResidue e 0 x = (YoungDiagram.cellResidue e x : ZMod e) := by
  rw [chargedResidue_def, add_zero, ← ZMod.intCast_mod ((x.2 : ℤ) - (x.1 : ℤ)) e,
      ← YoungDiagram.intCast_cellResidue he x, Int.cast_natCast]

/-- Predicate asserting that `lam` has an addable node of charged `e`-residue `i`. -/
def HasAddableRes (e : ℕ) (c : ℤ) (lam : YoungDiagram) (i : ZMod e) : Prop :=
  ∃ x : ℕ × ℕ, lam.IsAddable x ∧ chargedResidue e c x = i

/-- Definitional characterization of `HasAddableRes`. -/
theorem hasAddableRes_def (e : ℕ) (c : ℤ) (lam : YoungDiagram) (i : ZMod e) :
    HasAddableRes e c lam i ↔ ∃ x : ℕ × ℕ, lam.IsAddable x ∧ chargedResidue e c x = i :=
  Iff.rfl

/-- Predicate asserting that `lam` has a removable (corner) node of charged `e`-residue `i`. -/
def HasRemovableRes (e : ℕ) (c : ℤ) (lam : YoungDiagram) (i : ZMod e) : Prop :=
  ∃ x : ℕ × ℕ, lam.IsCorner x ∧ chargedResidue e c x = i

/-- Definitional characterization of `HasRemovableRes`. -/
theorem hasRemovableRes_def (e : ℕ) (c : ℤ) (lam : YoungDiagram) (i : ZMod e) :
    HasRemovableRes e c lam i ↔ ∃ x : ℕ × ℕ, lam.IsCorner x ∧ chargedResidue e c x = i :=
  Iff.rfl

/-- For any nonempty row `k < lam.colLen 0`, the bead `lam.intBetaNumber k + c` satisfies
`chargedResidue e c (k, lam.rowLen k - 1) + 1 = (lam.intBetaNumber k + c : ZMod e)`. -/
theorem chargedResidue_rowEnd (e : ℕ) (c : ℤ) (lam : YoungDiagram) {k : ℕ}
    (hk : k < lam.colLen 0) :
    chargedResidue e c (k, lam.rowLen k - 1) + 1 = ((lam.intBetaNumber k + c : ℤ) : ZMod e) := by
  have hpos : 0 < lam.rowLen k :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hk)
  rw [chargedResidue_def, YoungDiagram.intBetaNumber_apply]
  dsimp only
  have hcast : ((lam.rowLen k - 1 : ℕ) : ℤ) = (lam.rowLen k : ℤ) - 1 := by omega
  rw [hcast]
  push_cast
  ring

private theorem add_one_notMem_shiftedBetaSet_iff (c : ℤ) (lam : YoungDiagram) (r : ℕ) :
    lam.intBetaNumber r + c + 1 ∉ lam.shiftedBetaSet c ↔
      r = 0 ∨ lam.rowLen r < lam.rowLen (r - 1) := by
  rw [YoungDiagram.mem_shiftedBetaSet_iff]
  constructor
  · intro hnot
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have hanti : lam.rowLen r ≤ lam.rowLen (r - 1) := lam.rowLen_anti (r - 1) r (Nat.sub_le _ _)
      by_contra hlt
      have heq : lam.rowLen (r - 1) = lam.rowLen r := by omega
      apply hnot
      refine ⟨r - 1, ?_⟩
      simp only [YoungDiagram.intBetaNumber_apply]
      omega
  · rintro hcond ⟨j, hj⟩
    rcases hcond with rfl | hlt
    · have hle : lam.intBetaNumber j ≤ lam.intBetaNumber 0 :=
        lam.strictAnti_intBetaNumber.antitone (Nat.zero_le j)
      omega
    · by_cases hjr : r ≤ j
      · have hle : lam.intBetaNumber j ≤ lam.intBetaNumber r :=
          lam.strictAnti_intBetaNumber.antitone hjr
        omega
      · have hjle : j ≤ r - 1 := by omega
        have hge : lam.intBetaNumber (r - 1) ≤ lam.intBetaNumber j :=
          lam.strictAnti_intBetaNumber.antitone hjle
        simp only [YoungDiagram.intBetaNumber_apply] at hge hj
        omega

private theorem sub_one_notMem_shiftedBetaSet_iff (c : ℤ) (lam : YoungDiagram) (r : ℕ) :
    lam.intBetaNumber r + c - 1 ∉ lam.shiftedBetaSet c ↔
      lam.rowLen (r + 1) < lam.rowLen r := by
  rw [YoungDiagram.mem_shiftedBetaSet_iff]
  constructor
  · intro hnot
    have hanti : lam.rowLen (r + 1) ≤ lam.rowLen r := lam.rowLen_anti r (r + 1) (Nat.le_succ r)
    by_contra hlt
    have heq : lam.rowLen (r + 1) = lam.rowLen r := by omega
    apply hnot
    refine ⟨r + 1, ?_⟩
    simp only [YoungDiagram.intBetaNumber_apply]
    omega
  · rintro hlt ⟨j, hj⟩
    by_cases hjr : j ≤ r
    · have hge : lam.intBetaNumber r ≤ lam.intBetaNumber j :=
        lam.strictAnti_intBetaNumber.antitone hjr
      omega
    · have hjge : r + 1 ≤ j := by omega
      have hle : lam.intBetaNumber j ≤ lam.intBetaNumber (r + 1) :=
        lam.strictAnti_intBetaNumber.antitone hjge
      simp only [YoungDiagram.intBetaNumber_apply] at hle hj
      omega

/-- Abacus characterization of an individual addable node `(r, s)`. -/
theorem isAddable_iff_abacus (c : ℤ) (lam : YoungDiagram) (r s : ℕ) :
    lam.IsAddable (r, s) ↔
      s = lam.rowLen r ∧ lam.intBetaNumber r + c + 1 ∉ lam.shiftedBetaSet c := by
  rw [YoungDiagram.isAddable_iff_rowLen, add_one_notMem_shiftedBetaSet_iff]
  cases r with
  | zero => simp
  | succ r' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h r' rfl⟩
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, fun i' hi' ↦ ?_⟩
      obtain rfl : i' = r' := by omega
      exact h

/-- Cell-level abacus characterization of an addable `i`-node `(r, s)`. -/
theorem isAddable_and_chargedResidue_iff (e : ℕ) (c : ℤ) (lam : YoungDiagram) (r s : ℕ)
    (i : ZMod e) :
    (lam.IsAddable (r, s) ∧ chargedResidue e c (r, s) = i) ↔
      s = lam.rowLen r ∧ ((lam.intBetaNumber r + c : ℤ) : ZMod e) = i ∧
        lam.intBetaNumber r + c + 1 ∉ lam.shiftedBetaSet c := by
  rw [isAddable_iff_abacus c]
  constructor
  · rintro ⟨⟨rfl, hnot⟩, hres⟩
    refine ⟨rfl, ?_, hnot⟩
    simpa only [chargedResidue_def, YoungDiagram.intBetaNumber_apply] using hres
  · rintro ⟨rfl, hres, hnot⟩
    refine ⟨⟨rfl, hnot⟩, ?_⟩
    simpa only [chargedResidue_def, YoungDiagram.intBetaNumber_apply] using hres

/-- Abacus characterization of an individual removable (corner) node `(r, s)`. -/
theorem isCorner_iff_abacus (c : ℤ) (lam : YoungDiagram) (r s : ℕ) :
    lam.IsCorner (r, s) ↔
      s + 1 = lam.rowLen r ∧ lam.intBetaNumber r + c - 1 ∉ lam.shiftedBetaSet c := by
  rw [isCorner_iff_rowLen, sub_one_notMem_shiftedBetaSet_iff]
  omega

/-- Cell-level abacus characterization of a removable `i`-node `(r, s)`. -/
theorem isCorner_and_chargedResidue_iff (e : ℕ) (c : ℤ) (lam : YoungDiagram) (r s : ℕ)
    (i : ZMod e) :
    (lam.IsCorner (r, s) ∧ chargedResidue e c (r, s) = i) ↔
      s + 1 = lam.rowLen r ∧ ((lam.intBetaNumber r + c : ℤ) : ZMod e) = i + 1 ∧
        lam.intBetaNumber r + c - 1 ∉ lam.shiftedBetaSet c := by
  rw [isCorner_iff_abacus c]
  constructor
  · rintro ⟨⟨hs, hnot⟩, hres⟩
    refine ⟨hs, ?_, hnot⟩
    have hk : r < lam.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hs' : s = lam.rowLen r - 1 := by omega
    rw [← chargedResidue_rowEnd e c lam hk, ← hs', hres]
  · rintro ⟨hs, hres, hnot⟩
    refine ⟨⟨hs, hnot⟩, ?_⟩
    have hk : r < lam.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hs' : s = lam.rowLen r - 1 := by omega
    have hrow := chargedResidue_rowEnd e c lam hk
    rw [← hs', hres] at hrow
    exact add_right_cancel hrow

/-- A charged Young diagram `lam` has an addable `i`-node if and only if its abacus contains a
bead `x ≡ i (mod e)` with `x + 1` a gap. -/
theorem hasAddableRes_iff_abacus (e : ℕ) (c : ℤ) (lam : YoungDiagram) (i : ZMod e) :
    HasAddableRes e c lam i ↔
      ∃ x ∈ lam.shiftedBetaSet c, (x : ZMod e) = i ∧ x + 1 ∉ lam.shiftedBetaSet c := by
  rw [hasAddableRes_def]
  constructor
  · rintro ⟨⟨r, s⟩, hadd, hres⟩
    have ⟨_, hmod, hnot⟩ := (isAddable_and_chargedResidue_iff e c lam r s i).mp ⟨hadd, hres⟩
    exact ⟨lam.intBetaNumber r + c, YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨r, rfl⟩, hmod, hnot⟩
  · rintro ⟨x, hx, hmod, hnot⟩
    rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hx with ⟨r, rfl⟩
    refine ⟨(r, lam.rowLen r), ?_⟩
    exact (isAddable_and_chargedResidue_iff e c lam r (lam.rowLen r) i).mpr ⟨rfl, hmod, hnot⟩

/-- A charged Young diagram `lam` has a removable `i`-node if and only if its abacus contains a
bead `y ≡ i + 1 (mod e)` with `y - 1` a gap. -/
theorem hasRemovableRes_iff_abacus (e : ℕ) (c : ℤ) (lam : YoungDiagram) (i : ZMod e) :
    HasRemovableRes e c lam i ↔
      ∃ y ∈ lam.shiftedBetaSet c, (y : ZMod e) = i + 1 ∧ y - 1 ∉ lam.shiftedBetaSet c := by
  rw [hasRemovableRes_def]
  constructor
  · rintro ⟨⟨r, s⟩, hcor, hres⟩
    have ⟨_, hmod, hnot⟩ := (isCorner_and_chargedResidue_iff e c lam r s i).mp ⟨hcor, hres⟩
    exact ⟨lam.intBetaNumber r + c, YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨r, rfl⟩, hmod, hnot⟩
  · rintro ⟨y, hy, hmod, hnot⟩
    rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hy with ⟨r, rfl⟩
    have hlt : lam.rowLen (r + 1) < lam.rowLen r :=
      (sub_one_notMem_shiftedBetaSet_iff c lam r).mp hnot
    refine ⟨(r, lam.rowLen r - 1), ?_⟩
    exact (isCorner_and_chargedResidue_iff e c lam r (lam.rowLen r - 1) i).mpr
      ⟨by omega, hmod, hnot⟩

/-- A Young diagram `lam` is an `e`-core (`e ≥ 1`) if and only if its `c`-charged abacus is closed
under subtracting `e`. -/
theorem isCore_iff_shiftedBetaSet_sub_mem {e : ℕ} (he : 1 ≤ e) (c : ℤ) (lam : YoungDiagram) :
    lam.IsCore e ↔ ∀ x ∈ lam.shiftedBetaSet c, x - (e : ℤ) ∈ lam.shiftedBetaSet c := by
  rw [YoungDiagram.isCore_iff_intBetaNumber_sub_mem he]
  constructor
  · intro h x hx
    rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hx with ⟨i, rfl⟩
    rcases h i with ⟨j, hj⟩
    rw [YoungDiagram.mem_shiftedBetaSet_iff]
    exact ⟨j, by omega⟩
  · intro h i
    have hmem := h (lam.intBetaNumber i + c) (YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨i, rfl⟩)
    rcases YoungDiagram.mem_shiftedBetaSet_iff.mp hmem with ⟨j, hj⟩
    exact ⟨j, by omega⟩

private theorem sub_mul_mem_shiftedBetaSet_of_isCore {e : ℕ} (he : 1 ≤ e) (c : ℤ)
    {lam : YoungDiagram} (hcore : lam.IsCore e) {x : ℤ} (hx : x ∈ lam.shiftedBetaSet c) (k : ℕ) :
    x - (k : ℤ) * (e : ℤ) ∈ lam.shiftedBetaSet c := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hstep := (isCore_iff_shiftedBetaSet_sub_mem he c lam).mp hcore _ ih
    have heq : x - ((k + 1 : ℕ) : ℤ) * (e : ℤ) = x - (k : ℤ) * (e : ℤ) - (e : ℤ) := by
      push_cast
      ring
    rwa [heq]

private theorem lt_of_mem_of_notMem_of_zmod_eq {e : ℕ} (he : 1 ≤ e) (c : ℤ)
    {lam : YoungDiagram} (hcore : lam.IsCore e) {x z : ℤ}
    (hx : x ∈ lam.shiftedBetaSet c) (hz : z ∉ lam.shiftedBetaSet c)
    (hmod : (x : ZMod e) = (z : ZMod e)) : x < z := by
  by_contra hle
  push Not at hle
  have hdvd : ((e : ℤ) ∣ z - x) := (ZMod.intCast_eq_intCast_iff_dvd_sub x z e).mp hmod
  rcases hdvd with ⟨m, hm⟩
  have hsub : x - z = (-m) * (e : ℤ) := by linarith
  have hm_nonneg : 0 ≤ -m := by nlinarith
  have hzeq : z = x - ((-m).toNat : ℤ) * (e : ℤ) := by
    have hcast : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg hm_nonneg
    rw [hcast]
    linarith
  rw [hzeq] at hz
  exact hz (sub_mul_mem_shiftedBetaSet_of_isCore he c hcore hx (-m).toNat)

/-- An `e`-core (`e ≥ 1`) cannot have both an addable `i`-node and a removable `i`-node. -/
theorem not_hasAddableRes_and_hasRemovableRes {e : ℕ} (he : 1 ≤ e) (c : ℤ)
    {lam : YoungDiagram} (hcore : lam.IsCore e) (i : ZMod e) :
    ¬ (HasAddableRes e c lam i ∧ HasRemovableRes e c lam i) := by
  rintro ⟨hadd, hrem⟩
  rcases (hasAddableRes_iff_abacus e c lam i).mp hadd with ⟨x, hxmem, hxmod, hxnot⟩
  rcases (hasRemovableRes_iff_abacus e c lam i).mp hrem with ⟨y, hymem, hymod, hynot⟩
  have h1 : x < y - 1 := by
    refine lt_of_mem_of_notMem_of_zmod_eq he c hcore hxmem hynot ?_
    simp [hxmod, hymod]
  have h2 : y < x + 1 := by
    refine lt_of_mem_of_notMem_of_zmod_eq he c hcore hymem hxnot ?_
    simp [hxmod, hymod]
  omega

end Papers.arxiv_2503_06975
