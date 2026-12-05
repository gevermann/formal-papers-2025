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
public import PaperLib.Combinatorics.Young.ImmaculateTableau
public import TauCeti.Combinatorics.Young.Kostka

/-!
# Compositions, Immaculate Tableaux, Standardization, and the Dominance Lemma

Formalizes the first half of Section 2 (`sec:background`) of Allen, Celano, and Mason
(`arXiv:2511.18156v1`): 0-indexed composition diagrams, bridges to `Composition` and
`Nat.Partition`/`YoungDiagram`, dominance and lexicographic orders on strong compositions,
immaculate tableaux, SSYT embedding via bad cells, weak-composition standardization, and the
Dominance Lemma for immaculate tableaux (`lem:dom-lem-IT`) under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18156

open Finset

/-! ### Compositions, Ferrers Diagrams, and Bridges -/

section Diagrams

/-- The 0-indexed Ferrers diagram $C_\alpha \subset \mathbb{N} \times \mathbb{N}$ of a strong
composition $\alpha : \mathrm{List}\,\mathbb{N}_+$. -/
def compDiagramList (α : List ℕ+) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin α.length)).biUnion fun i ↦
    (Finset.range α[i].val).image ((i : ℕ), ·)

theorem compDiagramList_def (α : List ℕ+) : compDiagramList α =
    (Finset.univ : Finset (Fin α.length)).biUnion fun i ↦
      (Finset.range α[i].val).image ((i : ℕ), ·) := rfl

@[simp] theorem mem_compDiagramList {α : List ℕ+} {p : ℕ × ℕ} :
    p ∈ compDiagramList α ↔ ∃ h : p.1 < α.length, p.2 < α[p.1].val := by
  rcases p with ⟨r, c⟩
  simp only [compDiagramList_def, mem_biUnion, mem_univ, mem_image, mem_range, true_and,
    Prod.mk.injEq]
  exact ⟨by rintro ⟨i, j, hj, rfl, rfl⟩; exact ⟨i.2, hj⟩,
    by rintro ⟨hr, hc⟩; exact ⟨⟨r, hr⟩, c, hc, rfl, rfl⟩⟩

theorem firstCol_mem_compDiagramList {α : List ℕ+} {i : ℕ} (hi : i < α.length) :
    (i, 0) ∈ compDiagramList α := mem_compDiagramList.mpr ⟨hi, α[i].pos⟩

theorem firstCol_mem_of_mem_compDiagramList {α : List ℕ+} {i j : ℕ}
    (h : (i, j) ∈ compDiagramList α) : (i, 0) ∈ compDiagramList α :=
  firstCol_mem_compDiagramList (mem_compDiagramList.mp h).1

/-- The number of cells in `compDiagramList α` equals `NSym.compWeight α`. -/
@[simp] theorem card_compDiagramList (α : List ℕ+) :
    (compDiagramList α).card = NSym.compWeight α := by
  rw [compDiagramList_def, card_biUnion fun i _ j _ hij ↦ disjoint_left.mpr fun p hpi hpj ↦ by
    rcases mem_image.mp hpi with ⟨_, _, rfl⟩; rcases mem_image.mp hpj with ⟨_, _, hpj'⟩
    exact hij (Fin.ext (Prod.ext_iff.mp hpj').1.symm)]
  have hsum : ∑ i : Fin α.length, ((Finset.range α[i].val).image ((i : ℕ), ·)).card =
      ∑ i : Fin α.length, α[i].val := sum_congr rfl fun i _ ↦ by
    rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), card_range]
  rw [hsum, NSym.compWeight_def,
    show α.map PNat.val = List.ofFn fun i : Fin α.length ↦ α[i].val from
      List.ext_getElem (by simp) fun i _ _ ↦ by simp, List.sum_ofFn]

@[simp] theorem card_filter_fst_compDiagramList (α : List ℕ+) (r : ℕ) :
    ((compDiagramList α).filter fun c ↦ c.1 = r).card = (α.map PNat.val).getD r 0 := by
  by_cases hr : r < α.length
  · have hsub : (compDiagramList α).filter (fun c ↦ c.1 = r) =
        (Finset.range α[r].val).image (r, ·) := by
      ext ⟨i, j⟩; simp only [mem_filter, mem_compDiagramList, mem_image, mem_range, Prod.mk.injEq]
      exact ⟨by rintro ⟨⟨_, hj⟩, rfl⟩; exact ⟨j, hj, rfl, rfl⟩,
        by rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨hr, hj⟩, rfl⟩⟩
    rw [hsub, card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), card_range,
      List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]
  · have hemp : (compDiagramList α).filter (fun c ↦ c.1 = r) = ∅ :=
      filter_eq_empty_iff.mpr fun _ hc hEq ↦ hr (hEq ▸ (mem_compDiagramList.mp hc).1)
    rw [hemp, card_empty, List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hr)]

/-- Equivalence between `{α : List ℕ+ // NSym.compWeight α = n}` and `Composition n`. -/
def posCompEquivComposition (n : ℕ) : {α : List ℕ+ // NSym.compWeight α = n} ≃ Composition n where
  toFun α := { blocks := α.1.map PNat.val
               blocks_pos := fun hx ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact a.pos
               blocks_sum := by simpa only [NSym.compWeight_def] using α.2 }
  invFun c := ⟨c.blocks.attach.map fun x ↦ Nat.toPNat x.1 (c.blocks_pos x.2), by
    have hmap : (c.blocks.attach.map fun x ↦ Nat.toPNat x.1 (c.blocks_pos x.2)).map PNat.val =
        c.blocks := List.ext_getElem (by simp) fun i _ _ ↦ by
      simp only [List.getElem_map, List.getElem_attach]; rfl
    rw [NSym.compWeight_def, hmap, c.blocks_sum]⟩
  left_inv α := by
    ext : 1; exact List.ext_getElem (by simp) fun i _ _ ↦ PNat.eq (by
      simp only [List.getElem_map, List.getElem_attach]; rfl)
  right_inv c := by
    ext1; exact List.ext_getElem (by simp) fun i _ _ ↦ by
      simp only [List.getElem_map, List.getElem_attach]; rfl

@[simp] theorem posCompEquivComposition_apply_blocks {n : ℕ}
    (α : {α : List ℕ+ // NSym.compWeight α = n}) :
    (posCompEquivComposition n α).blocks = α.1.map PNat.val := rfl
@[simp] theorem posCompEquivComposition_symm_apply_map_val {n : ℕ} (c : Composition n) :
    ((posCompEquivComposition n).symm c).1.map PNat.val = c.blocks :=
  congrArg Composition.blocks ((posCompEquivComposition n).apply_symm_apply c)

/-- `compDiagramList α.1` agrees with `Composition.compDiagram` under `posCompEquivComposition`.
-/
theorem compDiagramList_eq_compDiagram {n : ℕ} (α : {α : List ℕ+ // NSym.compWeight α = n}) :
    compDiagramList α.1 = (posCompEquivComposition n α).compDiagram := by
  ext ⟨i, j⟩; rw [mem_compDiagramList, Composition.mem_compDiagram_iff, Composition.length,
    posCompEquivComposition_apply_blocks, List.length_map]
  exact ⟨fun ⟨hi, hj⟩ ↦ ⟨hi, by rwa [List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map]⟩, fun ⟨hi, hj⟩ ↦ ⟨hi, by rwa [List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map] at hj⟩⟩

/-- Convert `μ : n.Partition` into the composition of row lengths of `YoungDiagram.ofPartition μ`.
-/
def partitionToComp {n : ℕ} (μ : n.Partition) : List ℕ+ :=
  (YoungDiagram.ofPartition μ).rowLens.attach.map fun x ↦
    Nat.toPNat x.1 ((YoungDiagram.ofPartition μ).pos_of_mem_rowLens x.1 x.2)

theorem map_val_partitionToComp {n : ℕ} (μ : n.Partition) :
    (partitionToComp μ).map PNat.val = (YoungDiagram.ofPartition μ).rowLens :=
  List.ext_getElem (by simp [partitionToComp]) fun i _ _ ↦ by
    simp only [partitionToComp, List.getElem_map, List.getElem_attach]; rfl

@[simp] theorem compWeight_partitionToComp {n : ℕ} (μ : n.Partition) :
    NSym.compWeight (partitionToComp μ) = n := by
  rw [NSym.compWeight_def, map_val_partitionToComp, YoungDiagram.sum_rowLens_eq_card,
    YoungDiagram.card_ofPartition]

@[simp] theorem length_partitionToComp {n : ℕ} (μ : n.Partition) :
    (partitionToComp μ).length = μ.parts.card := by
  rw [partitionToComp, List.length_map, List.length_attach,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.length_sort]

@[simp] theorem partitionToComp_getElem {n : ℕ} (μ : n.Partition) (i : ℕ)
    (hi : i < (partitionToComp μ).length) : ((partitionToComp μ)[i]).val =
      (μ.parts.sort (· ≥ ·))[i]'(by simpa [length_partitionToComp] using hi) := by
  simp only [partitionToComp, List.getElem_map, List.getElem_attach]
  change (YoungDiagram.ofPartition μ).rowLens[i]'(by simpa [partitionToComp] using hi) = _
  simp only [YoungDiagram.rowLens_ofPartition_eq_sort_parts]

theorem partitionToComp_getElem_eq_rowLen {n : ℕ} (μ : n.Partition) (i : ℕ)
    (hi : i < (partitionToComp μ).length) :
    ((partitionToComp μ)[i]).val = (YoungDiagram.ofPartition μ).rowLen i := by
  rw [partitionToComp_getElem μ i hi, YoungDiagram.rowLen_ofPartition,
    List.getD_eq_getElem _ _ (by simpa [length_partitionToComp] using hi)]

theorem partitionToComp_injective {n : ℕ} : Function.Injective (partitionToComp (n := n)) :=
  fun _ _ h ↦ Nat.Partition.sort_parts_injective (by
    simpa only [map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts] using
      congrArg (List.map PNat.val) h)

@[simp] theorem partitionToComp_inj {n : ℕ} {μ ν : n.Partition} :
    partitionToComp μ = partitionToComp ν ↔ μ = ν := partitionToComp_injective.eq_iff

@[simp] theorem compDiagramList_partitionToComp {n : ℕ} (μ : n.Partition) :
    compDiagramList (partitionToComp μ) = (YoungDiagram.ofPartition μ).cells := by
  ext ⟨i, j⟩; rw [mem_compDiagramList, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun ⟨hi, hj⟩ ↦ by rwa [← partitionToComp_getElem_eq_rowLen μ i hi], fun hj ↦ ?_⟩
  have hi : i < (partitionToComp μ).length := by
    simpa [YoungDiagram.colLen_zero_ofPartition] using
      YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
  exact ⟨hi, by rwa [partitionToComp_getElem_eq_rowLen μ i hi]⟩

/-- The partition `dec(α)` obtained by sorting the parts of `α : List ℕ+` in decreasing order. -/
def decComp (α : List ℕ+) : (NSym.compWeight α).Partition :=
  Nat.Partition.ofSums (NSym.compWeight α) (α.map PNat.val) (by simp [NSym.compWeight_def])

@[simp] theorem decComp_parts (α : List ℕ+) : (decComp α).parts = ↑(α.map PNat.val) := by
  rw [decComp, Nat.Partition.ofSums_parts, Multiset.filter_coe]; congr 1
  exact List.filter_eq_self.mpr fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact decide_eq_true a.pos.ne'

/-- `decComp` is a left inverse to `partitionToComp` (cast along `compWeight_partitionToComp`). -/
theorem decComp_partitionToComp {n : ℕ} (μ : n.Partition) : Equiv.cast
    (congrArg Nat.Partition (compWeight_partitionToComp μ)) (decComp (partitionToComp μ)) = μ :=
  Nat.Partition.ext (by rw [TauCeti.parts_equivCast (compWeight_partitionToComp μ),
    decComp_parts, map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.sort_eq])

theorem rowLen_ofPartition_decComp (α : List ℕ+) (i : ℕ) :
    (YoungDiagram.ofPartition (decComp α)).rowLen i =
      ((α.map PNat.val).mergeSort (fun a b ↦ decide (b ≤ a))).getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition, decComp_parts, Multiset.coe_sort]

end Diagrams

/-! ### Dominance and Lexicographic Order on Compositions -/

section Orders

/-- Composition dominance `α ▷= β`: partial sums of `α` dominate partial sums of `β`. -/
def CompDominates (α β : List ℕ+) : Prop :=
  ∀ k : ℕ, ((β.map PNat.val).take k).sum ≤ ((α.map PNat.val).take k).sum
theorem compDominates_iff (α β : List ℕ+) : CompDominates α β ↔
    ∀ k : ℕ, ((β.map PNat.val).take k).sum ≤ ((α.map PNat.val).take k).sum := Iff.rfl
@[simp, refl] theorem compDominates_refl (α : List ℕ+) : CompDominates α α := fun _ ↦ le_rfl
@[trans] theorem CompDominates.trans {α β γ : List ℕ+} (h₁ : CompDominates α β)
    (h₂ : CompDominates β γ) : CompDominates α γ := fun k ↦ (h₂ k).trans (h₁ k)

@[simp] theorem compDominates_partitionToComp_iff {n : ℕ} {μ ν : n.Partition} :
    CompDominates (partitionToComp μ) (partitionToComp ν) ↔ μ.Dominates ν := by
  rw [compDominates_iff, Nat.Partition.dominates_iff]
  simp only [map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts]

/-- Composition lexicographic order `α ≥_ℓ β`: either `α = β` or at the first differing index
`α_i > β_i` (padding shorter lists with `0`). -/
def CompLexGe (α β : List ℕ+) : Prop := α = β ∨ List.Lex (· < ·) β α
theorem compLexGe_iff (α β : List ℕ+) : CompLexGe α β ↔ α = β ∨ List.Lex (· < ·) β α := Iff.rfl
@[simp, refl] theorem compLexGe_refl (α : List ℕ+) : CompLexGe α α := Or.inl rfl

private lemma list_lex_cons_head_inv {T : Type*} {r : T → T → Prop} {x y : T} {u v : List T}
    (h : List.Lex r (x :: u) (y :: v)) : r x y ∨ (x = y ∧ List.Lex r u v) := by
  cases h with | rel hlt => exact Or.inl hlt | cons ht => exact Or.inr ⟨rfl, ht⟩

private lemma list_lex_iff_first_diff : ∀ (α β : List ℕ+), List.Lex (· < ·) β α ↔
    ∃ i : ℕ, (∀ j < i, (α.map PNat.val).getD j 0 = (β.map PNat.val).getD j 0) ∧
      (β.map PNat.val).getD i 0 < (α.map PNat.val).getD i 0
  | [], [] | [], _ :: _ => by simp
  | a :: _, [] => ⟨fun _ ↦ ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp [a.pos]⟩,
      fun _ ↦ List.Lex.nil⟩
  | a :: α', b :: β' => ⟨fun h ↦ by cases h with
      | rel hab => exact ⟨0, fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _), hab⟩
      | cons ht => obtain ⟨i, hp, hl⟩ := (list_lex_iff_first_diff α' β').mp ht
                   exact ⟨i + 1, fun j hj ↦ by cases j with
                     | zero => rfl | succ j => exact hp j (Nat.succ_lt_succ_iff.mp hj), hl⟩,
    fun ⟨i, hp, hl⟩ ↦ by cases i with
      | zero => exact List.Lex.rel hl
      | succ i => have h0 : a = b := PNat.eq (hp 0 (Nat.succ_pos i)); subst h0
                  exact List.Lex.cons ((list_lex_iff_first_diff α' β').mpr
                    ⟨i, fun j hj ↦ hp (j + 1) (Nat.succ_lt_succ hj), hl⟩)⟩

/-- Characterization of `CompLexGe` at the first differing index (padding with `0`). -/
theorem compLexGe_iff_first_diff {α β : List ℕ+} : CompLexGe α β ↔ α = β ∨ ∃ i : ℕ,
    (∀ j < i, (α.map PNat.val).getD j 0 = (β.map PNat.val).getD j 0) ∧
      (β.map PNat.val).getD i 0 < (α.map PNat.val).getD i 0 := by
  rw [compLexGe_iff, list_lex_iff_first_diff]

private lemma list_lex_map_val_iff : ∀ (α β : List ℕ+),
    List.Lex (· < ·) (β.map PNat.val) (α.map PNat.val) ↔ List.Lex (· < ·) β α
  | [], [] | [], _ :: _ | _ :: _, [] => by simp
  | a :: α', b :: β' => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact ⟨fun h ↦ (list_lex_cons_head_inv h).elim (fun hl ↦ absurd hl (not_lt.mpr hab.le))
          fun ⟨he, _⟩ ↦ absurd (PNat.eq he.symm) hab.ne, fun h ↦ (list_lex_cons_head_inv h).elim
          (fun hl ↦ absurd hl (not_lt.mpr hab.le)) fun ⟨he, _⟩ ↦ absurd he.symm hab.ne⟩
    · exact ⟨fun h ↦ (list_lex_cons_head_inv h).elim (fun hl ↦ absurd hl (lt_irrefl _))
          fun ⟨_, ht⟩ ↦ List.Lex.cons ((list_lex_map_val_iff α' β').mp ht),
        fun h ↦ (list_lex_cons_head_inv h).elim (fun hl ↦ absurd hl (lt_irrefl _))
          fun ⟨_, ht⟩ ↦ List.Lex.cons ((list_lex_map_val_iff α' β').mpr ht)⟩
    · exact ⟨fun _ ↦ List.Lex.rel hba, fun _ ↦ List.Lex.rel hba⟩

/-- Dominance implies lexicographic comparison for strong compositions. -/
theorem CompDominates.compLexGe {α β : List ℕ+} (h : CompDominates α β) : CompLexGe α β := by
  by_cases heq : α = β
  · exact Or.inl heq
  · exact Or.inr ((list_lex_map_val_iff α β).mp (List.lex_lt_of_sum_take_le
      (fun x hx ↦ by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.pos) h
      fun hm ↦ heq (List.map_injective_iff.mpr (fun _ _ hxy ↦ PNat.eq hxy) hm)))

end Orders

/-! ### Immaculate Tableaux and Embedding of Semistandard Young Tableaux -/

section ImmaculateTableaux

/-- An immaculate tableau `T` of shape `α : List ℕ+` is a 0-indexed filling `ℕ → ℕ → ℕ`
vanishing outside `compDiagramList α`, weakly increasing along rows, and strictly increasing down
the first column. -/
@[ext] structure ImmaculateTableau (α : List ℕ+) where
  /-- `entry i j` is the 0-indexed entry at row `i`, col `j` (`0` outside `compDiagramList α`). -/
  entry : ℕ → ℕ → ℕ
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ compDiagramList α → entry i j₁ ≤ entry i j₂
  firstCol_strict' : ∀ {i₁ i₂ : ℕ}, i₁ < i₂ → (i₂, 0) ∈ compDiagramList α →
    entry i₁ 0 < entry i₂ 0
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ compDiagramList α → entry i j = 0

namespace ImmaculateTableau
variable {α : List ℕ+}

instance instFunLike : FunLike (ImmaculateTableau α) ℕ (ℕ → ℕ) where
  coe := ImmaculateTableau.entry
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

@[simp] theorem to_fun_eq_coe {T : ImmaculateTableau α} : T.entry = (T : ℕ → ℕ → ℕ) := rfl
theorem ext_apply {T₁ T₂ : ImmaculateTableau α} (h : ∀ i j, T₁ i j = T₂ i j) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ fun _ ↦ funext (h _)

instance instDecidableEq (α : List ℕ+) : DecidableEq (ImmaculateTableau α) := fun T₁ T₂ ↦
  decidable_of_iff (∀ p ∈ compDiagramList α, T₁ p.1 p.2 = T₂ p.1 p.2)
    ⟨fun h ↦ ext_apply fun i j ↦ by
      by_cases hij : (i, j) ∈ compDiagramList α
      · exact h (i, j) hij
      · exact (T₁.zeros' hij).trans (T₂.zeros' hij).symm, fun h _ _ ↦ h ▸ rfl⟩

theorem row_weak (T : ImmaculateTableau α) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (hcell : (i, j₂) ∈ compDiagramList α) : T i j₁ ≤ T i j₂ := T.row_weak' hj hcell
theorem row_weak_of_le (T : ImmaculateTableau α) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hcell : (i, j₂) ∈ compDiagramList α) : T i j₁ ≤ T i j₂ :=
  (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ le_rfl) fun h ↦ T.row_weak h hcell
theorem firstCol_strict (T : ImmaculateTableau α) {i₁ i₂ : ℕ} (hi : i₁ < i₂)
    (hcell : (i₂, 0) ∈ compDiagramList α) : T i₁ 0 < T i₂ 0 := T.firstCol_strict' hi hcell
theorem zeros (T : ImmaculateTableau α) {i j : ℕ} (hnot : (i, j) ∉ compDiagramList α) :
    T i j = 0 := T.zeros' hnot

/-- First-column strictness implies `i ≤ T i 0` for every row `i < α.length`. -/
theorem firstCol_ge_row (T : ImmaculateTableau α) {i : ℕ} (hi : i < α.length) : i ≤ T i 0 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hi)).trans_lt
      (T.firstCol_strict m.lt_succ_self (firstCol_mem_compDiagramList hi)))

/-- Every cell `(i, j) ∈ compDiagramList α` of an immaculate tableau satisfies `i ≤ T i j`. -/
theorem entry_ge_row (T : ImmaculateTableau α) {i j : ℕ} (h : (i, j) ∈ compDiagramList α) :
    i ≤ T i j :=
  (T.firstCol_ge_row (mem_compDiagramList.mp h).1).trans (T.row_weak_of_le (Nat.zero_le j) h)

/-- The content of an immaculate tableau `T`, recording the multiplicity of each entry `k : ℕ`. -/
noncomputable def content (T : ImmaculateTableau α) : ℕ →₀ ℕ :=
  ((compDiagramList α).val.map fun c ↦ T c.1 c.2).toFinsupp

theorem content_apply (T : ImmaculateTableau α) (k : ℕ) :
    T.content k = ((compDiagramList α).filter fun c ↦ T c.1 c.2 = k).card := by
  rw [content, Multiset.toFinsupp_apply, Multiset.count_map]; simp [card, filter_val, eq_comm]

@[simp] theorem support_content (T : ImmaculateTableau α) :
    T.content.support = (compDiagramList α).image fun c ↦ T c.1 c.2 := by
  rw [content, Multiset.toFinsupp_support, Multiset.toFinset_map, Finset.val_toFinset]

theorem sum_content_eq_card_filter (T : ImmaculateTableau α) (N : ℕ) :
    ∑ i ∈ Finset.range N, T.content i =
      ((compDiagramList α).filter fun c ↦ T c.1 c.2 < N).card := by
  symm
  calc ((compDiagramList α).filter fun c ↦ T c.1 c.2 < N).card
      = ∑ i ∈ Finset.range N, (((compDiagramList α).filter fun c ↦
          T c.1 c.2 < N).filter fun c ↦ T c.1 c.2 = i).card :=
        card_eq_sum_card_fiberwise fun c hc ↦ mem_range.mpr (mem_filter.mp hc).2
    _ = ∑ i ∈ Finset.range N, T.content i := sum_congr rfl fun i hi ↦ by
        rw [content_apply]; refine congrArg card (Finset.ext fun c ↦ ?_)
        simp only [mem_filter, and_assoc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2 ▸ mem_range.mp hi, h.2⟩⟩

theorem sum_content_eq_compWeight {T : ImmaculateTableau α} {N : ℕ}
    (hN : ∀ c ∈ compDiagramList α, T c.1 c.2 < N) :
    ∑ i ∈ Finset.range N, T.content i = NSym.compWeight α := by
  rw [sum_content_eq_card_filter, filter_true_of_mem hN, card_compDiagramList]

/-- The highest-weight immaculate tableau of shape `α`, placing `i` in every cell of row `i`. -/
def highestWeightIT (α : List ℕ+) : ImmaculateTableau α where
  entry i j := if (i, j) ∈ compDiagramList α then i else 0
  row_weak' {i j₁ j₂} hj hc := by
    have h₁ : (i, j₁) ∈ compDiagramList α := mem_compDiagramList.mpr
      ⟨(mem_compDiagramList.mp hc).1, hj.trans (mem_compDiagramList.mp hc).2⟩
    simp [h₁, hc]
  firstCol_strict' {i₁ i₂} hi hc := by
    simp [firstCol_mem_compDiagramList (hi.trans (mem_compDiagramList.mp hc).1), hc, hi]
  zeros' hnot := by simp [hnot]

instance instInhabited (α : List ℕ+) : Inhabited (ImmaculateTableau α) := ⟨highestWeightIT α⟩
@[simp] theorem highestWeightIT_apply (α : List ℕ+) (i j : ℕ) :
    highestWeightIT α i j = if (i, j) ∈ compDiagramList α then i else 0 := rfl

@[simp] theorem content_highestWeightIT (α : List ℕ+) (k : ℕ) :
    (highestWeightIT α).content k = (α.map PNat.val).getD k 0 := by
  rw [content_apply, ← card_filter_fst_compDiagramList α k]
  refine congrArg Finset.card (Finset.ext fun c ↦ ?_); simp only [mem_filter]
  exact ⟨by rintro ⟨hc, h⟩; exact ⟨hc, by simpa [hc] using h⟩,
    by rintro ⟨hc, h⟩; exact ⟨hc, by simpa [hc] using h⟩⟩

theorem content_le_and_row_eq_of_prefix (T : ImmaculateTableau α) {r : ℕ}
    (hpref : ∀ i < r, ∀ j, (i, j) ∈ compDiagramList α → T i j = i) :
    T.content r ≤ (α.map PNat.val).getD r 0 ∧ (T.content r = (α.map PNat.val).getD r 0 →
      ∀ j, (r, j) ∈ compDiagramList α → T r j = r) := by
  have hsub : (compDiagramList α).filter (fun c ↦ T c.1 c.2 = r) ⊆
      (compDiagramList α).filter fun c ↦ c.1 = r := fun ⟨i, j⟩ hc ↦ by
    obtain ⟨hcell, hEq⟩ := mem_filter.mp hc; refine mem_filter.mpr ⟨hcell, ?_⟩
    rcases lt_trichotomy i r with hlt | rfl | hgt
    · exact absurd ((hpref i hlt j hcell).symm.trans hEq) (Nat.ne_of_lt hlt)
    · rfl
    · exact absurd (hEq ▸ T.entry_ge_row hcell) (Nat.not_le_of_gt hgt)
  refine ⟨by rw [T.content_apply r, ← card_filter_fst_compDiagramList α r]; exact card_le_card hsub,
    fun heq j hrj ↦ ?_⟩
  have hcards : ((compDiagramList α).filter fun c ↦ c.1 = r).card ≤
      ((compDiagramList α).filter fun c ↦ T c.1 c.2 = r).card := by
    rw [card_filter_fst_compDiagramList α r, ← T.content_apply r]; exact heq.ge
  have hmem : (r, j) ∈ (compDiagramList α).filter fun c ↦ T c.1 c.2 = r := by
    rw [Finset.eq_of_subset_of_card_le hsub hcards, mem_filter]; exact ⟨hrj, rfl⟩
  exact (mem_filter.mp hmem).2

/-- Uniqueness of `highestWeightIT α` as the sole tableau of shape `α` with content `α`. -/
theorem eq_highestWeightIT_of_content_eq {T : ImmaculateTableau α}
    (h : ∀ r : ℕ, T.content r = (α.map PNat.val).getD r 0) : T = highestWeightIT α := by
  have hrow : ∀ r j, (r, j) ∈ compDiagramList α → T r j = r := fun r ↦ by
    induction r using Nat.strong_induction_on with
    | ind r ih => exact (content_le_and_row_eq_of_prefix T ih).2 (h r)
  ext i j; by_cases hij : (i, j) ∈ compDiagramList α
  · simp [to_fun_eq_coe, hrow i j hij, hij]
  · simp [to_fun_eq_coe, T.zeros hij, hij]

end ImmaculateTableau

/-- Canonical embedding of a semistandard Young tableau of shape `μ` into an immaculate tableau
of shape `partitionToComp μ`, preserving `entry` and `content` identically. -/
def toImmaculateTableau {n : ℕ} {μ : n.Partition}
    (S : SemistandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ImmaculateTableau (partitionToComp μ) where
  entry := S
  row_weak' hj hc := S.row_weak hj (by simpa using hc)
  firstCol_strict' hi hc := S.col_strict hi (by simpa using hc)
  zeros' hn := S.zeros (by simpa using hn)

@[simp] theorem toImmaculateTableau_apply {n : ℕ} {μ : n.Partition}
    (S : SemistandardYoungTableau (YoungDiagram.ofPartition μ)) (i j : ℕ) :
    toImmaculateTableau S i j = S i j := rfl

@[simp] theorem content_toImmaculateTableau {n : ℕ} {μ : n.Partition}
    (S : SemistandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (toImmaculateTableau S).content = SemistandardYoungTableau.content S := by
  ext k; rw [ImmaculateTableau.content_apply, SemistandardYoungTableau.content_apply,
    compDiagramList_partitionToComp]; rfl

theorem toImmaculateTableau_injective {n : ℕ} {μ : n.Partition} :
    Function.Injective (toImmaculateTableau (n := n) (μ := μ)) := fun _ _ h ↦
  SemistandardYoungTableau.ext fun i j ↦ by
    simpa using congrArg (fun T : ImmaculateTableau (partitionToComp μ) ↦ T i j) h

/-- A cell `(i, j) ∈ compDiagramList α` is a *bad cell* of `T : ImmaculateTableau α` if `1 ≤ i`
and either `(i - 1, j)` is outside `compDiagramList α` or `T i j ≤ T (i - 1) j`. -/
def IsBadCell {α : List ℕ+} (T : ImmaculateTableau α) (i j : ℕ) : Prop :=
  (i, j) ∈ compDiagramList α ∧ 1 ≤ i ∧
    ((i - 1, j) ∉ compDiagramList α ∨ T i j ≤ T (i - 1) j)

instance instDecidableIsBadCell {α : List ℕ+} (T : ImmaculateTableau α) (i j : ℕ) :
    Decidable (IsBadCell T i j) := inferInstanceAs (Decidable ((i, j) ∈ compDiagramList α ∧
  1 ≤ i ∧ ((i - 1, j) ∉ compDiagramList α ∨ T i j ≤ T (i - 1) j)))

/-- An immaculate tableau of partition shape `partitionToComp μ` has no bad cells iff it lies in
the image of `toImmaculateTableau`. -/
theorem no_badCell_iff {n : ℕ} {μ : n.Partition} (T : ImmaculateTableau (partitionToComp μ)) :
    (∀ i j, ¬ IsBadCell T i j) ↔
      ∃ S : SemistandardYoungTableau (YoungDiagram.ofPartition μ), toImmaculateTableau S = T := by
  constructor
  · intro hnobad
    have hstep : ∀ i j, 1 ≤ i → (i, j) ∈ YoungDiagram.ofPartition μ → T (i - 1) j < T i j :=
      fun i j hi hij ↦ by
        by_contra hle; exact hnobad i j ⟨by simpa using hij, hi, Or.inr (Nat.le_of_not_lt hle)⟩
    have hadd : ∀ d i₁ j, (i₁ + d + 1, j) ∈ YoungDiagram.ofPartition μ →
        T i₁ j < T (i₁ + d + 1) j := fun d ↦ by
      induction d with
      | zero => intro i₁ j hij; simpa using hstep (i₁ + 1) j (Nat.succ_pos i₁) hij
      | succ d ih =>
        intro i₁ j hij
        exact (ih i₁ j ((YoungDiagram.ofPartition μ).up_left_mem (by omega) le_rfl hij)).trans
          (by simpa [Nat.add_assoc] using hstep (i₁ + (d + 1) + 1) j (by omega) hij)
    refine ⟨{ entry := T, row_weak' := fun hj hc ↦ T.row_weak hj (by simpa using hc)
              col_strict' := fun {i₁ i₂ j} hi hij ↦ by
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
                simpa [Nat.add_assoc] using hadd d i₁ j (by simpa [Nat.add_assoc] using hij)
              zeros' := fun hn ↦ T.zeros (by simpa using hn) }, rfl⟩
  · rintro ⟨S, rfl⟩ i j ⟨hij, hi, hbad⟩
    have hij' : (i, j) ∈ YoungDiagram.ofPartition μ := by simpa using hij
    rcases hbad with hnot | hle
    · exact hnot (by simpa using (YoungDiagram.ofPartition μ).up_left_mem (by omega) le_rfl hij')
    · exact Nat.not_le_of_lt (S.col_strict (show i - 1 < i by omega) hij') (by simpa using hle)

/-- Equivalence between `SemistandardYoungTableau (YoungDiagram.ofPartition μ)` and immaculate
tableaux of shape `partitionToComp μ` having no bad cells. -/
noncomputable def ssytEquivNoBadCellIT {n : ℕ} (μ : n.Partition) :
    SemistandardYoungTableau (YoungDiagram.ofPartition μ) ≃
      {T : ImmaculateTableau (partitionToComp μ) // ∀ i j, ¬ IsBadCell T i j} where
  toFun S := ⟨toImmaculateTableau S, (no_badCell_iff _).mpr ⟨S, rfl⟩⟩
  invFun T := Classical.choose ((no_badCell_iff T.1).mp T.2)
  left_inv S := toImmaculateTableau_injective
    (Classical.choose_spec ((no_badCell_iff _).mp ((no_badCell_iff _).mpr ⟨S, rfl⟩)))
  right_inv T := Subtype.ext (Classical.choose_spec ((no_badCell_iff T.1).mp T.2))

end ImmaculateTableaux

/-! ### Bounded Immaculate Tableaux, Standardization, and Dominance Lemma -/

section BoundedAndDominance

/-- Immaculate tableaux of shape `α` with entries bounded strictly by `m`. -/
abbrev BoundedIT (m : ℕ) (α : List ℕ+) : Type :=
  {T : ImmaculateTableau α // ∀ i j : ℕ, (i, j) ∈ compDiagramList α → T i j < m}

instance instFiniteBoundedIT (m : ℕ) (α : List ℕ+) : Finite (BoundedIT m α) :=
  Finite.of_injective (β := compDiagramList α → Fin m)
    (fun T c ↦ ⟨T.1 c.1.1 c.1.2, T.2 c.1.1 c.1.2 c.2⟩) fun T₁ T₂ h ↦ by
      ext i j; by_cases hij : (i, j) ∈ compDiagramList α
      · exact congrArg Fin.val (congrFun h ⟨(i, j), hij⟩)
      · exact (T₁.1.zeros hij).trans (T₂.1.zeros hij).symm

noncomputable instance instFintypeBoundedIT (m : ℕ) (α : List ℕ+) : Fintype (BoundedIT m α) :=
  .ofFinite _

/-- The finset of immaculate tableaux of shape `α` and strong composition content `β`. -/
noncomputable def itFinset (α β : List ℕ+) : Finset (BoundedIT β.length α) := by
  classical exact Finset.univ.filter fun T ↦ ∀ k : Fin β.length, T.1.content k = β[k].val

@[simp] theorem mem_itFinset {α β : List ℕ+} {T : BoundedIT β.length α} :
    T ∈ itFinset α β ↔ ∀ k : Fin β.length, T.1.content k = β[k].val := by
  classical simp [itFinset]

theorem mem_itFinset_iff_content {α β : List ℕ+} {T : BoundedIT β.length α} :
    T ∈ itFinset α β ↔ ∀ r : ℕ, T.1.content r = (β.map PNat.val).getD r 0 := by
  rw [mem_itFinset]; refine ⟨fun h r ↦ ?_, fun h k ↦ ?_⟩
  · by_cases hr : r < β.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]; exact h ⟨r, hr⟩
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hr),
        ImmaculateTableau.content_apply, card_eq_zero, filter_eq_empty_iff]
      intro c hc hcr; have hlt := T.2 c.1 c.2 hc; omega
  · have hk := h k.1; rwa [List.getD_eq_getElem _ _ (by simp), List.getElem_map] at hk

/-- The finset of immaculate tableaux of shape `α` and weak composition content `w : Fin m → ℕ`. -/
noncomputable def itFinsetWeak (m : ℕ) (α : List ℕ+) (w : Fin m → ℕ) : Finset (BoundedIT m α) := by
  classical exact Finset.univ.filter fun T ↦ ∀ k : Fin m, T.1.content k = w k

@[simp] theorem mem_itFinsetWeak {m : ℕ} {α : List ℕ+} {w : Fin m → ℕ} {T : BoundedIT m α} :
    T ∈ itFinsetWeak m α w ↔ ∀ k : Fin m, T.1.content k = w k := by
  classical simp [itFinsetWeak]

/-- The number `K̃_{α, β} = |IT_{α, β}|` of immaculate tableaux of shape `α` and content `β`. -/
noncomputable def itCard (α β : List ℕ+) : ℕ := (itFinset α β).card
/-- The number of immaculate tableaux of shape `α` and weak composition content `w`. -/
noncomputable def itCardWeak {m : ℕ} (α : List ℕ+) (w : Fin m → ℕ) : ℕ := (itFinsetWeak m α w).card

private lemma flattenIntList_map_nat_eq_filter {m : ℕ} (w : Fin m → ℕ) :
    ∀ l : List (Fin m), (NSym.flattenIntList (l.map fun i ↦ (w i : ℤ))).map PNat.val =
      (l.filter fun i ↦ 0 < w i).map w
  | [] => by simp
  | i :: l => by
    by_cases hi : 0 < w i
    · rw [List.map_cons, NSym.flattenIntList_cons_pos (Int.natCast_pos.mpr hi), List.map_cons,
        List.filter_cons_of_pos (by simp [hi]), List.map_cons,
        flattenIntList_map_nat_eq_filter w l]; simp [Nat.toPNat, PNat.mk_coe]
    · rw [List.map_cons, NSym.flattenIntList_cons_nonpos (by omega),
        List.filter_cons_of_neg (by simp [hi]), flattenIntList_map_nat_eq_filter w l]

private lemma sort_filter_finRange {m : ℕ} (w : Fin m → ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ 0 < w i).sort (· ≤ ·) =
      (List.finRange m).filter (fun i ↦ 0 < w i) := by
  let s := Finset.univ.filter fun i : Fin m ↦ 0 < w i
  have hperm : List.Perm (s.sort (· ≤ ·)) ((List.finRange m).filter (fun i ↦ 0 < w i)) := by
    rw [List.perm_iff_count]; intro i; by_cases hi : i ∈ s
    · rw [List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simpa [s] using hi),
        List.count_eq_one_of_mem ((List.nodup_finRange m).filter _) (by simpa [s] using hi)]
    · rw [List.count_eq_zero_of_not_mem (by simpa [s] using hi),
        List.count_eq_zero_of_not_mem (by simpa [s] using hi)]
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort s (· ≤ ·))
    (((List.pairwise_lt_finRange m).imp fun h ↦ h.le).filter _)

theorem card_pos_eq_length_flattenIntSeq {m : ℕ} (w : Fin m → ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ 0 < w i).card =
      (NSym.flattenIntSeq (fun i ↦ (w i : ℤ))).length := by
  have hlen : ((NSym.flattenIntSeq (fun i ↦ (w i : ℤ))).map PNat.val).length =
      ((Finset.univ.filter fun i : Fin m ↦ 0 < w i).sort (· ≤ ·)).length := by
    rw [NSym.flattenIntSeq_def, List.ofFn_eq_map, flattenIntList_map_nat_eq_filter,
      sort_filter_finRange, List.length_map]
  simpa [Finset.length_sort] using hlen.symm

theorem flattenIntSeq_getElem_val {m : ℕ} (w : Fin m → ℕ)
    (r : Fin (NSym.flattenIntSeq (fun i ↦ (w i : ℤ))).length) :
    (NSym.flattenIntSeq (fun i ↦ (w i : ℤ)))[r].val =
      w ((Finset.univ.filter fun i : Fin m ↦ 0 < w i).orderIsoOfFin
        (card_pos_eq_length_flattenIntSeq w) r).1 := by
  let s := Finset.univ.filter fun i : Fin m ↦ 0 < w i
  have hmap : (NSym.flattenIntSeq (fun i ↦ (w i : ℤ))).map PNat.val = (s.sort (· ≤ ·)).map w := by
    rw [NSym.flattenIntSeq_def, List.ofFn_eq_map, flattenIntList_map_nat_eq_filter,
      sort_filter_finRange]
  have hr1 : (r : ℕ) < ((NSym.flattenIntSeq fun i ↦ (w i : ℤ)).map PNat.val).length := by simp [r.2]
  have hr2 : (r : ℕ) < ((s.sort (· ≤ ·)).map w).length := by
    rw [List.length_map, Finset.length_sort, card_pos_eq_length_flattenIntSeq]; exact r.2
  have he := congrArg (fun l : List ℕ ↦ l[(r : ℕ)]?) hmap
  rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2, Option.some.injEq,
    List.getElem_map, List.getElem_map] at he
  simpa [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply] using he

section Reindex
variable {m m' : ℕ} {α : List ℕ+} (T : BoundedIT m α) (g : ℕ → ℕ)
  (hbd : ∀ a b, (a, b) ∈ compDiagramList α → g (T.1 a b) < m')
  (hmono : ∀ {a b c d}, (a, b) ∈ compDiagramList α → (c, d) ∈ compDiagramList α →
    T.1 a b ≤ T.1 c d → g (T.1 a b) ≤ g (T.1 c d))
  (hstrict : ∀ {a b c d}, (a, b) ∈ compDiagramList α → (c, d) ∈ compDiagramList α →
    T.1 a b < T.1 c d → g (T.1 a b) < g (T.1 c d))

/-- Reindex entries of a bounded immaculate tableau along a map preserving `≤` and `<`. -/
def reindexBoundedIT : BoundedIT m' α :=
  ⟨{ entry := fun a b ↦ if (a, b) ∈ compDiagramList α then g (T.1 a b) else 0
     row_weak' := fun {a j₁ j₂} hj h₂ ↦ by
       have h₁ : (a, j₁) ∈ compDiagramList α := mem_compDiagramList.mpr
         ⟨(mem_compDiagramList.mp h₂).1, hj.trans (mem_compDiagramList.mp h₂).2⟩
       simp only [h₁, h₂, ↓reduceIte]; exact hmono h₁ h₂ (T.1.row_weak hj h₂)
     firstCol_strict' := fun {i₁ i₂} hi h₂ ↦ by
       have h₁ := firstCol_mem_compDiagramList (hi.trans (mem_compDiagramList.mp h₂).1)
       simp only [h₁, h₂, ↓reduceIte]; exact hstrict h₁ h₂ (T.1.firstCol_strict hi h₂)
     zeros' := fun hnot ↦ by simp [hnot] },
   fun a b hab ↦ by
     change (if (a, b) ∈ compDiagramList α then g (T.1 a b) else 0) < m'; simp [hab, hbd a b hab]⟩

@[simp] theorem reindexBoundedIT_apply (a b : ℕ) : (reindexBoundedIT T g hbd hmono hstrict).1 a b =
    if (a, b) ∈ compDiagramList α then g (T.1 a b) else 0 := rfl

theorem content_reindexBoundedIT {x y : ℕ}
    (hiff : ∀ a b, (a, b) ∈ compDiagramList α → (g (T.1 a b) = y ↔ T.1 a b = x)) :
    (reindexBoundedIT T g hbd hmono hstrict).1.content y = T.1.content x := by
  rw [ImmaculateTableau.content_apply, ImmaculateTableau.content_apply]
  refine congrArg Finset.card (Finset.ext fun c ↦ ?_); simp only [mem_filter]
  exact ⟨by rintro ⟨h, hg⟩; exact ⟨h, (hiff c.1 c.2 h).mp (by simpa [h] using hg)⟩,
    by rintro ⟨h, hx⟩; exact ⟨h, by simpa [h] using (hiff c.1 c.2 h).mpr hx⟩⟩
end Reindex

/-- Standardization equivalence between immaculate tableaux of shape `α` with weak composition
content `w : Fin m → ℕ` and those with strong composition content
`NSym.flattenIntSeq (fun i ↦ (w i : ℤ))`. -/
def itWeakEquivItComp {m : ℕ} (α : List ℕ+) (w : Fin m → ℕ) :
    ↥(itFinsetWeak m α w) ≃ ↥(itFinset α (NSym.flattenIntSeq (fun i ↦ (w i : ℤ)))) := by
  let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < w i
  let iso : Fin (NSym.flattenIntSeq (fun i ↦ (w i : ℤ))).length ≃o s :=
    s.orderIsoOfFin (card_pos_eq_length_flattenIntSeq w)
  let f : ℕ → ℕ := fun k ↦
    if hk : k < m then if hmem : ⟨k, hk⟩ ∈ s then (iso.symm ⟨⟨k, hk⟩, hmem⟩ : ℕ) else 0 else 0
  let g : ℕ → ℕ := fun r ↦
    if hr : r < (NSym.flattenIntSeq (fun i ↦ (w i : ℤ))).length then ((iso ⟨r, hr⟩).1 : ℕ) else 0
  have hmem_of : ∀ (T : ↥(itFinsetWeak m α w)) a b (hab : (a, b) ∈ compDiagramList α),
      ⟨T.1.1 a b, T.1.2 a b hab⟩ ∈ s := fun T a b hab ↦ mem_filter.mpr ⟨mem_univ _, by
    rw [← (mem_itFinsetWeak.mp T.2) ⟨T.1.1 a b, T.1.2 a b hab⟩,
      ImmaculateTableau.content_apply, Finset.card_pos]
    exact ⟨(a, b), mem_filter.mpr ⟨hab, rfl⟩⟩⟩
  have hf_eq : ∀ (T : ↥(itFinsetWeak m α w)) a b (hab : (a, b) ∈ compDiagramList α),
      f (T.1.1 a b) = (iso.symm ⟨⟨T.1.1 a b, T.1.2 a b hab⟩, hmem_of T a b hab⟩ : ℕ) :=
    fun T a b hab ↦ by simp only [f, T.1.2 a b hab, ↓reduceDIte, hmem_of T a b hab]
  have hg_eq : ∀ (T' : ↥(itFinset α (NSym.flattenIntSeq fun i ↦ (w i : ℤ)))) a b
      (hab : (a, b) ∈ compDiagramList α),
      g (T'.1.1 a b) = ((iso ⟨T'.1.1 a b, T'.1.2 a b hab⟩).1 : ℕ) :=
    fun T' a b hab ↦ by simp only [g, T'.1.2 a b hab, ↓reduceDIte]
  refine
    { toFun := fun T ↦ ⟨reindexBoundedIT T.1 f
        (fun a b hab ↦ by rw [hf_eq T a b hab]; exact (iso.symm _).2)
        (fun h₁ h₂ hle ↦ by
          rw [hf_eq T _ _ h₁, hf_eq T _ _ h₂]
          exact Fin.val_le_of_le (iso.symm.monotone (Subtype.mk_le_mk.mpr (Fin.mk_le_mk.mpr hle))))
        (fun h₁ h₂ hlt ↦ by
          rw [hf_eq T _ _ h₁, hf_eq T _ _ h₂]
          exact Fin.lt_def.mp (iso.symm.strictMono (Subtype.mk_lt_mk.mpr (Fin.mk_lt_mk.mpr hlt)))),
        mem_itFinset.mpr fun r ↦ by
          rw [content_reindexBoundedIT (x := ((iso r).1 : ℕ)) _ _ _ _ _ fun a b hab ↦ ?_,
            mem_itFinsetWeak.mp T.2 (iso r).1, flattenIntSeq_getElem_val w r]
          rw [hf_eq T a b hab]
          exact ⟨fun hr ↦ congrArg Fin.val (congrArg Subtype.val
              (iso.symm_apply_eq.mp (Fin.ext hr))),
            fun hk ↦ by rw [show (⟨⟨T.1.1 a b, T.1.2 a b hab⟩, hmem_of T a b hab⟩ : s) = iso r
              from Subtype.ext (Fin.ext hk), iso.symm_apply_apply]⟩⟩
      invFun := fun T' ↦ ⟨reindexBoundedIT T'.1 g
        (fun a b hab ↦ by rw [hg_eq T' a b hab]; exact (iso _).1.2)
        (fun h₁ h₂ hle ↦ by
          rw [hg_eq T' _ _ h₁, hg_eq T' _ _ h₂]
          exact Fin.val_le_of_le (Subtype.mk_le_mk.mp (iso.monotone (Fin.mk_le_mk.mpr hle))))
        (fun h₁ h₂ hlt ↦ by
          rw [hg_eq T' _ _ h₁, hg_eq T' _ _ h₂]
          exact Fin.lt_def.mp (Subtype.mk_lt_mk.mp (iso.strictMono (Fin.mk_lt_mk.mpr hlt)))),
        mem_itFinsetWeak.mpr fun k ↦ by
          by_cases hk : k ∈ s
          · let r := iso.symm ⟨k, hk⟩
            have hr : (iso r).1 = k := congrArg Subtype.val (iso.apply_symm_apply ⟨k, hk⟩)
            rw [← hr, ← flattenIntSeq_getElem_val w r, ← (mem_itFinset.mp T'.2) r]
            refine content_reindexBoundedIT _ _ _ _ _ fun a b hab ↦ ?_
            rw [hg_eq T' a b hab]
            exact ⟨fun heq ↦ congrArg Fin.val (iso.injective (Subtype.ext (Fin.ext heq))),
              fun heq ↦ by rw [show (⟨T'.1.1 a b, T'.1.2 a b hab⟩ : _) = r from Fin.ext heq]⟩
          · have hw0 : w k = 0 :=
              Nat.eq_zero_of_not_pos fun hp ↦ hk (mem_filter.mpr ⟨mem_univ _, hp⟩)
            rw [hw0, ImmaculateTableau.content_apply, card_eq_zero, filter_eq_empty_iff]
            intro ⟨a, b⟩ hab heq
            simp only [reindexBoundedIT_apply, hab, ↓reduceIte, hg_eq T' a b hab] at heq
            exact hk ((Fin.ext heq : (iso _).1 = k) ▸ (iso _).2)⟩
      left_inv := fun T ↦ Subtype.ext (Subtype.ext (ImmaculateTableau.ext_apply fun a b ↦ by
        by_cases hab : (a, b) ∈ compDiagramList α
        · simp only [reindexBoundedIT_apply, hab, ↓reduceIte, hf_eq T a b hab, g, (iso.symm _).2,
            ↓reduceDIte]; exact congrArg Fin.val (congrArg Subtype.val (iso.apply_symm_apply _))
        · simp only [reindexBoundedIT_apply, hab, ↓reduceIte]; exact (T.1.1.zeros hab).symm))
      right_inv := fun T' ↦ Subtype.ext (Subtype.ext (ImmaculateTableau.ext_apply fun a b ↦ by
        by_cases hab : (a, b) ∈ compDiagramList α
        · simp only [reindexBoundedIT_apply, hab, ↓reduceIte, hg_eq T' a b hab]
          let r : Fin (NSym.flattenIntSeq (fun i ↦ (w i : ℤ))).length :=
            ⟨T'.1.1 a b, T'.1.2 a b hab⟩
          change f ((iso r).1 : ℕ) = r.1; simp only [f, (iso r).1.2, ↓reduceDIte, (iso r).2]
          rw [show (⟨⟨((iso r).1 : ℕ), (iso r).1.2⟩, (iso r).2⟩ : s) = iso r from
            Subtype.ext (Fin.ext rfl), iso.symm_apply_apply]
        · simp only [reindexBoundedIT_apply, hab, ↓reduceIte]; exact (T'.1.1.zeros hab).symm)) }

theorem itCardWeak_eq_itCard {m : ℕ} (α : List ℕ+) (w : Fin m → ℕ) :
    itCardWeak α w = itCard α (NSym.flattenIntSeq (fun i ↦ (w i : ℤ))) := by
  rw [itCardWeak, itCard, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (itWeakEquivItComp α w)

/-- The highest-weight tableau bundled in `BoundedIT α.length α`. -/
def highestWeightBoundedIT (α : List ℕ+) : BoundedIT α.length α :=
  ⟨ImmaculateTableau.highestWeightIT α, fun _ _ h ↦ by simp [h, (mem_compDiagramList.mp h).1]⟩

/-- **Dominance Lemma for Immaculate Tableaux** (`lem:dom-lem-IT`): if `(itFinset α β).Nonempty`,
then `CompLexGe α β` (`α ≥_ℓ β`). -/
theorem dom_lem_IT {α β : List ℕ+} (hne : (itFinset α β).Nonempty) : CompLexGe α β := by
  by_cases heq : α = β
  · exact Or.inl heq
  · obtain ⟨T, hT⟩ := hne; have hcnt := mem_itFinset_iff_content.mp hT
    have hex : ∃ k : ℕ, (α.map PNat.val).getD k 0 ≠ (β.map PNat.val).getD k 0 := by
      by_contra hnone; push Not at hnone
      refine heq (List.map_injective_iff.mpr (fun _ _ hxy ↦ PNat.eq hxy) (List.ext_getElem ?_ ?_))
      · by_contra hlen; rcases lt_or_gt_of_ne hlen with hlt | hgt
        · have h0 := hnone α.length
          rw [List.getD_eq_default _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hlt),
            List.getElem_map] at h0; exact (β[α.length]'(by simpa using hlt)).pos.ne h0
        · have h0 := hnone β.length
          rw [List.getD_eq_getElem _ _ (by simpa using hgt), List.getElem_map,
            List.getD_eq_default _ _ (by simp)] at h0
          exact (α[β.length]'(by simpa using hgt)).pos.ne' h0
      · intro i h₁ h₂; have hi := hnone i
        rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at hi
    classical
    let k := Nat.find hex
    have hpref : ∀ i < k, (α.map PNat.val).getD i 0 = (β.map PNat.val).getD i 0 := fun i hi ↦
      not_ne_iff.mp (Nat.find_min hex hi)
    have hrows : ∀ i < k, ∀ j, (i, j) ∈ compDiagramList α → T.1 i j = i := fun i ↦ by
      induction i using Nat.strong_induction_on with
      | ind i ih => exact fun hik j hij ↦ (ImmaculateTableau.content_le_and_row_eq_of_prefix T.1
          (fun m hm ↦ ih m hm (hm.trans hik))).2 ((hcnt i).trans (hpref i hik).symm) j hij
    have hle := (ImmaculateTableau.content_le_and_row_eq_of_prefix T.1 hrows).1; rw [hcnt k] at hle
    exact compLexGe_iff_first_diff.mpr
      (Or.inr ⟨k, hpref, lt_of_le_of_ne hle (Nat.find_spec hex).symm⟩)

theorem itFinset_self_eq_singleton (α : List ℕ+) : itFinset α α = {highestWeightBoundedIT α} := by
  rw [eq_singleton_iff_unique_mem]
  refine ⟨mem_itFinset.mpr fun k ↦ ?_, fun T hT ↦ Subtype.ext
      (ImmaculateTableau.eq_highestWeightIT_of_content_eq (mem_itFinset_iff_content.mp hT))⟩
  have h := ImmaculateTableau.content_highestWeightIT α k.1
  rwa [List.getD_eq_getElem _ _ (by simp), List.getElem_map] at h

@[simp] theorem itCard_self (α : List ℕ+) : itCard α α = 1 := by
  rw [itCard, itFinset_self_eq_singleton, card_singleton]

end BoundedAndDominance

/-! ### Concrete Witness (`fig:ferrer`) -/

section Witnesses

/-- Weight check for $\alpha = (2, 3, 4, 2) \vDash 11$ of `fig:ferrer`. -/
theorem ferrer_fig_compWeight : NSym.compWeight [(2 : ℕ+), 3, 4, 2] = 11 := by decide
/-- Box count check for `compDiagramList [(2 : ℕ+), 3, 4, 2]` of `fig:ferrer`. -/
theorem ferrer_fig_card : (compDiagramList [(2 : ℕ+), 3, 4, 2]).card = 11 := by
  rw [card_compDiagramList, ferrer_fig_compWeight]
/-- Membership and diagonal immaculate Kostka witness on $\alpha = (2, 3, 4, 2)$. -/
theorem ferrer_fig_witness : ((2, 3) ∈ compDiagramList [(2 : ℕ+), 3, 4, 2] ∧
    (0, 2) ∉ compDiagramList [(2 : ℕ+), 3, 4, 2]) ∧
    itCard [(2 : ℕ+), 3, 4, 2] [(2 : ℕ+), 3, 4, 2] = 1 := by
  refine ⟨⟨?_, ?_⟩, itCard_self _⟩ <;> decide

end Witnesses

end Papers.arxiv_2511_18156
