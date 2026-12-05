module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Levent Kargın, Mümün Can,
   "Partial Deranged Bell Numbers and Their Combinatorial Properties", arXiv:2507.21643 (v1),
   https://arxiv.org/abs/2507.21643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2507_21643.Defs

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Sort

/-!
# Canonical Block Orderings and Combinatorial Identities for Partial Deranged Bell Numbers

This module formalizes the canonical increasing-minimum block indexing of set partitions and the
combinatorial proofs of the two main enumerative identities of Section 2 in `arXiv:2507.21643v1`
under standard Lean axioms:

1. **Canonical minimum-element block ordering**: For a finite partition `P : Finpartition s` over
   a linearly ordered ground type `α`, every block `B ∈ P.parts` is nonempty and pairwise disjoint
   blocks have strictly distinct minimum elements. Using `Finset.orderIsoOfFin` on the finset of
   block minima, we construct the unique increasing-minimum block indexing
   `minOrderedBlockEquiv P : Fin #P.parts ≃ P.parts` satisfying
   $\min(B_1) < \min(B_2) < \cdots < \min(B_k)$ and deduce the fixed-point-preserving equivalence
   `orderedBlockPartitionEquivFinPerm s :
     OrderedBlockPartition s ≃ (P : Finpartition s) × Equiv.Perm (Fin #P.parts)`.
2. **Combinatorial decomposition of $r$-partial deranged Bell numbers**: Over any finite set
   `s : Finset α`, we construct the explicit bijection `partialDerangedPartitionsEquiv s r`
   decomposing each $r$-partial deranged partition $\pi = (P, \sigma)$ into the union
   $t \subseteq s$ of its $r$ fixed blocks, a partition of $t$ into $r$ blocks, and a deranged
   ordered block partition of $s \setminus t$, yielding
   $$\tilde{w}_{n, r} = \sum_{k=r}^n \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{r} \tilde{w}_{n-k}
     = \sum_{k=0}^n \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{r} \tilde{w}_{n-k}.$$
3. **Inclusion–exclusion via truncated ordered Bell numbers**: Using
   `Finset.inclusion_exclusion_card_inf_compl` on the family of block-fixing permutation finsets
   and counting permutations fixing a prescribed $r$-subset of a $k$-block partition as
   $(k - r)!$, we prove over any characteristic-zero field $K$ (and in particular over
   $\mathbb{Q}$ and $\mathbb{R}$) that
   $$\tilde{w}_n = \sum_{r=0}^n \frac{(-1)^r}{r!} \, {}_r w_n.$$

## Main declarations

- `Papers.«arxiv-2507.21643».blockMin`,
  `Papers.«arxiv-2507.21643».minOrderedBlockEquiv`,
  `Papers.«arxiv-2507.21643».strictMono_min'_minOrderedBlockEquiv`,
  `Papers.«arxiv-2507.21643».eq_minOrderedBlockEquiv_of_strictMono`,
  `Papers.«arxiv-2507.21643».orderedBlockPartitionEquivFinPerm`,
  `Papers.«arxiv-2507.21643».fixedPointCount_orderedBlockPartitionEquivFinPerm`: canonical
  increasing-minimum block indexing and transport of ordered block partitions to `Fin #P.parts`.
- `Papers.«arxiv-2507.21643».fixedBlockUnion`,
  `Papers.«arxiv-2507.21643».partialDerangedPartitionsEquiv`,
  `Papers.«arxiv-2507.21643».partialDerangedBell_eq_sum_Icc_choose_stirlingSecond_derangedBell`,
  `Papers.«arxiv-2507.21643».partialDerangedBell_eq_sum_range_choose_stirlingSecond_derangedBell`:
  combinatorial bijection by fixed-block union and resulting convolution identity.
- `Papers.«arxiv-2507.21643».card_perm_fixing_subset`,
  `Papers.«arxiv-2507.21643».card_perm_fixing_blocks_of_subset`,
  `Papers.«arxiv-2507.21643».card_rencontres_zero_eq_inclusion_exclusion`,
  `Papers.«arxiv-2507.21643».derangedBell_eq_sum_truncatedOrderedBell_of_charZero`,
  `Papers.«arxiv-2507.21643».derangedBell_eq_sum_truncatedOrderedBell`,
  `Papers.«arxiv-2507.21643».derangedBell_eq_sum_truncatedOrderedBell_real`: inclusion–exclusion
  formula for deranged Bell numbers via truncated ordered Bell numbers.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Section 1.2 (`DKC-.tex` L168–187): `blockMin`, `minOrderedBlockEquiv`,
  `strictMono_min'_minOrderedBlockEquiv`, `eq_minOrderedBlockEquiv_of_strictMono`,
  `orderedBlockPartitionEquivFinPerm`, `fixedPointCount_orderedBlockPartitionEquivFinPerm`.
- Section 2, Theorem 1 (`\label{teo1}`, `DKC-.tex` L311–339): `fixedBlockUnion`,
  `partialDerangedPartitionsEquiv`,
  `partialDerangedBell_eq_sum_Icc_choose_stirlingSecond_derangedBell`,
  `partialDerangedBell_eq_sum_range_choose_stirlingSecond_derangedBell`.
- Section 2, unlabelled Theorem (`DKC-.tex` L341–389): `card_perm_fixing_subset`,
  `card_perm_fixing_blocks_of_subset`, `sum_powersetCard_card_perm_fixing_subset`,
  `sum_finpartition_card_parts_eq_sum_fixing_subset`,
  `sum_finpartition_card_parts_eq_sum_fixing_subset_of_charZero`,
  `card_rencontres_zero_eq_inclusion_exclusion`,
  `derangedBell_eq_sum_truncatedOrderedBell_of_charZero`,
  `derangedBell_eq_sum_truncatedOrderedBell`, `derangedBell_eq_sum_truncatedOrderedBell_real`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped Finset

/-! ### Canonical minimum-element block ordering of a partition -/

/-- The minimum element $\min(B)$ of a block `B : P.parts` of a partition `P : Finpartition s`
over a linearly ordered type `α`, well-defined because every block of `P` is nonempty. -/
def blockMin {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) (B : P.parts) : α :=
  B.1.min' (P.nonempty_of_mem_parts B.2)

theorem blockMin_def {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) :
    blockMin P = fun B : P.parts ↦ B.1.min' (P.nonempty_of_mem_parts B.2) := by
  rfl

@[simp, grind =]
theorem blockMin_apply {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s)
    (B : P.parts) :
    blockMin P B = B.1.min' (P.nonempty_of_mem_parts B.2) := by
  rfl

theorem blockMin_mem {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s)
    (B : P.parts) :
    blockMin P B ∈ B.1 :=
  Finset.min'_mem B.1 (P.nonempty_of_mem_parts B.2)

theorem blockMin_mem_ground {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s)
    (B : P.parts) :
    blockMin P B ∈ s :=
  P.le B.2 (blockMin_mem P B)

theorem blockMin_le_of_mem {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s)
    (B : P.parts) {x : α} (hx : x ∈ B.1) :
    blockMin P B ≤ x :=
  Finset.min'_le B.1 x hx

theorem part_blockMin_eq {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s)
    (B : P.parts) :
    P.part (blockMin P B) = B.1 := by
  have hm : blockMin P B ∈ s := blockMin_mem_ground P B
  exact P.eq_of_mem_parts (P.part_mem.2 hm) B.2 (P.mem_part_self.2 hm) (blockMin_mem P B)

/-- Distinct blocks of `P` are disjoint and therefore have strictly distinct minimum elements. -/
theorem blockMin_injective {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) :
    Function.Injective (blockMin P) := by
  intro B₁ B₂ hEq
  apply Subtype.ext
  have h₁ : blockMin P B₁ ∈ B₁.1 := blockMin_mem P B₁
  have h₂ : blockMin P B₁ ∈ B₂.1 := hEq ▸ blockMin_mem P B₂
  exact P.eq_of_mem_parts B₁.2 B₂.2 h₁ h₂

/-- The finset of minimum elements $\{\min(B) : B \in P\}$ of the blocks of `P`, of cardinality
`#P.parts`. -/
def blockMinFinset {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) : Finset α :=
  P.parts.attach.map ⟨blockMin P, blockMin_injective P⟩

theorem blockMinFinset_def {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) :
    blockMinFinset P = P.parts.attach.map ⟨blockMin P, blockMin_injective P⟩ := by
  rfl

@[simp]
theorem card_blockMinFinset {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) :
    #(blockMinFinset P) = #P.parts := by
  rw [blockMinFinset, Finset.card_map, Finset.card_attach]

private lemma mem_ground_of_mem_blockMinFinset {α : Type*} [LinearOrder α] {s : Finset α}
    {P : Finpartition s} {m : α} (hm : m ∈ blockMinFinset P) :
    m ∈ s := by
  rcases Finset.mem_map.1 hm with ⟨B, -, rfl⟩
  exact blockMin_mem_ground P B

/-- Canonical equivalence between the finset `blockMinFinset P` of block minima and `P.parts`,
sending each minimum `m` to its enclosing block `P.part m`. -/
def blockMinFinsetEquivParts {α : Type*} [LinearOrder α] {s : Finset α}
    (P : Finpartition s) :
    blockMinFinset P ≃ P.parts where
  toFun m := ⟨P.part m.1, P.part_mem.2 (mem_ground_of_mem_blockMinFinset m.2)⟩
  invFun B := ⟨blockMin P B, Finset.mem_map.2 ⟨B, Finset.mem_attach _ B, rfl⟩⟩
  left_inv m := by
    rcases m with ⟨m, hm⟩
    rcases Finset.mem_map.1 hm with ⟨B, -, rfl⟩
    apply Subtype.ext
    exact congrArg (blockMin P) (Subtype.ext (part_blockMin_eq P B))
  right_inv B := by
    apply Subtype.ext
    exact part_blockMin_eq P B

private lemma blockMin_blockMinFinsetEquivParts {α : Type*} [LinearOrder α] {s : Finset α}
    (P : Finpartition s) (m : blockMinFinset P) :
    blockMin P (blockMinFinsetEquivParts P m) = m.1 :=
  congrArg Subtype.val ((blockMinFinsetEquivParts P).left_inv m)

/-- The canonical indexing `Fin #P.parts ≃ P.parts` arranging the blocks
$B_1 \mid \cdots \mid B_k$ of `P` in strictly increasing order of their minimum elements. -/
def minOrderedBlockEquiv {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) :
    Fin #P.parts ≃ P.parts :=
  ((blockMinFinset P).orderIsoOfFin (card_blockMinFinset P)).toEquiv.trans
    (blockMinFinsetEquivParts P)

theorem minOrderedBlockEquiv_def {α : Type*} [LinearOrder α] {s : Finset α}
    (P : Finpartition s) :
    minOrderedBlockEquiv P =
      ((blockMinFinset P).orderIsoOfFin (card_blockMinFinset P)).toEquiv.trans
        (blockMinFinsetEquivParts P) := by
  rfl

/-- The minimum elements of the blocks indexed by `minOrderedBlockEquiv P` are strictly
increasing: $\min(B_1) < \min(B_2) < \cdots < \min(B_k)$. -/
theorem strictMono_blockMin_minOrderedBlockEquiv {α : Type*} [LinearOrder α] {s : Finset α}
    (P : Finpartition s) :
    StrictMono fun i : Fin #P.parts ↦ blockMin P (minOrderedBlockEquiv P i) := by
  intro i j hij
  change blockMin P (blockMinFinsetEquivParts P
      ((blockMinFinset P).orderIsoOfFin (card_blockMinFinset P) i)) <
    blockMin P (blockMinFinsetEquivParts P
      ((blockMinFinset P).orderIsoOfFin (card_blockMinFinset P) j))
  rw [blockMin_blockMinFinsetEquivParts, blockMin_blockMinFinsetEquivParts]
  exact ((blockMinFinset P).orderIsoOfFin (card_blockMinFinset P)).strictMono hij

/-- Direct `Finset.min'` form of `strictMono_blockMin_minOrderedBlockEquiv`: the canonical block
indexing orders blocks strictly by their smallest elements. -/
theorem strictMono_min'_minOrderedBlockEquiv {α : Type*} [LinearOrder α] {s : Finset α}
    (P : Finpartition s) :
    StrictMono fun i : Fin #P.parts ↦
      (minOrderedBlockEquiv P i : Finset α).min'
        (P.nonempty_of_mem_parts (minOrderedBlockEquiv P i).2) :=
  strictMono_blockMin_minOrderedBlockEquiv P

private lemma strictMono_equiv_eq_refl {β : Type*} [LinearOrder β] [Finite β]
    (g : β ≃ β) (hg : StrictMono g) (x : β) : g x = x := by
  let _ := Fintype.ofFinite β
  by_contra hx
  let bad : Finset β := Finset.univ.filter fun y ↦ g y ≠ y
  have hbad : bad.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩⟩
  let m : β := bad.min' hbad
  have hm_mem : m ∈ bad := Finset.min'_mem bad hbad
  have hm_ne : g m ≠ m := (Finset.mem_filter.1 hm_mem).2
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hgm_ne : g (g m) ≠ g m := fun hEq ↦ hm_ne (g.injective hEq)
    have hgm_mem : g m ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgm_ne⟩
    exact not_lt_of_ge (Finset.min'_le bad (g m) hgm_mem) hlt
  · let j : β := g.symm m
    have hj_lt : j < m := hg.lt_iff_lt.1 (by simpa [j] using hgt)
    have hj_ne : g j ≠ j := by
      rw [show g j = m from g.apply_symm_apply m]
      exact ne_of_gt hj_lt
    have hj_mem : j ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_ne⟩
    exact not_lt_of_ge (Finset.min'_le bad j hj_mem) hj_lt

/-- Uniqueness of the canonical increasing-minimum block arrangement: any equivalence
`e : Fin #P.parts ≃ P.parts` with strictly increasing block minima equals
`minOrderedBlockEquiv P`. -/
theorem eq_minOrderedBlockEquiv_of_strictMono {α : Type*} [LinearOrder α] {s : Finset α}
    {P : Finpartition s} {e : Fin #P.parts ≃ P.parts}
    (he : StrictMono fun i : Fin #P.parts ↦ blockMin P (e i)) :
    e = minOrderedBlockEquiv P := by
  let g : Fin #P.parts ≃ Fin #P.parts := e.trans (minOrderedBlockEquiv P).symm
  have hg : StrictMono g := by
    intro i j hij
    exact (strictMono_blockMin_minOrderedBlockEquiv P).lt_iff_lt.1 (by simpa [g] using he hij)
  refine Equiv.ext fun i ↦ ?_
  have hi : (minOrderedBlockEquiv P).symm (e i) = i := strictMono_equiv_eq_refl g hg i
  exact (minOrderedBlockEquiv P).symm.injective
    (hi.trans ((minOrderedBlockEquiv P).symm_apply_apply _).symm)

private lemma fixedPointCount_permCongr {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (e : β ≃ γ) (σ : Equiv.Perm β) :
    Equiv.Perm.fixedPointCount (Equiv.permCongr e σ) = Equiv.Perm.fixedPointCount σ := by
  have hbij : (Equiv.Perm.fixedPointFinset (Equiv.permCongr e σ)) =
      (Equiv.Perm.fixedPointFinset σ).map e.toEmbedding := by
    ext y
    simp only [Equiv.Perm.mem_fixedPointFinset_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have h1 := congrArg e.symm hy
      simpa [Equiv.permCongr_apply] using h1
    · rintro ⟨x, hx, rfl⟩
      simp [Equiv.permCongr_apply, hx]
  rw [Equiv.Perm.fixedPointCount_def, Equiv.Perm.fixedPointCount_def, hbij, Finset.card_map]

/-- Equivalence between `OrderedBlockPartition s` and pairs `(P, τ)` consisting of a partition
`P : Finpartition s` and a permutation `τ : Equiv.Perm (Fin #P.parts)` of its canonically
minimum-ordered blocks $B_1 \mid B_2 \mid \cdots \mid B_k$. -/
def orderedBlockPartitionEquivFinPerm {α : Type*} [LinearOrder α] (s : Finset α) :
    OrderedBlockPartition s ≃ (P : Finpartition s) × Equiv.Perm (Fin #P.parts) :=
  Equiv.sigmaCongrRight fun P ↦ Equiv.permCongr (minOrderedBlockEquiv P).symm

theorem orderedBlockPartitionEquivFinPerm_def {α : Type*} [LinearOrder α] (s : Finset α) :
    orderedBlockPartitionEquivFinPerm s =
      Equiv.sigmaCongrRight fun P ↦ Equiv.permCongr (minOrderedBlockEquiv P).symm := by
  rfl

theorem orderedBlockPartitionEquivFinPerm_apply {α : Type*} [LinearOrder α] (s : Finset α)
    (π : OrderedBlockPartition s) :
    orderedBlockPartitionEquivFinPerm s π =
      ⟨π.1, Equiv.permCongr (minOrderedBlockEquiv π.1).symm π.2⟩ := by
  rfl

@[simp]
theorem orderedBlockPartitionEquivFinPerm_fst {α : Type*} [LinearOrder α] (s : Finset α)
    (π : OrderedBlockPartition s) :
    (orderedBlockPartitionEquivFinPerm s π).1 = π.1 := by
  rfl

/-- Transporting an ordered block partition across `orderedBlockPartitionEquivFinPerm` preserves
the number of fixed blocks. -/
@[simp]
theorem fixedPointCount_orderedBlockPartitionEquivFinPerm {α : Type*} [LinearOrder α]
    (s : Finset α) (π : OrderedBlockPartition s) :
    Equiv.Perm.fixedPointCount (orderedBlockPartitionEquivFinPerm s π).2 =
      Equiv.Perm.fixedPointCount π.2 :=
  fixedPointCount_permCongr (minOrderedBlockEquiv π.1).symm π.2

/-! ### Combinatorial decomposition of $r$-partial deranged Bell numbers -/

/-- The subset of `s` formed by taking the union of all fixed blocks of an ordered block partition
`π = (P, σ)`. -/
def fixedBlockUnion {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) : Finset α :=
  (Equiv.Perm.fixedPointFinset π.2).sup Subtype.val

theorem fixedBlockUnion_def {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) :
    fixedBlockUnion π = (Equiv.Perm.fixedPointFinset π.2).sup Subtype.val := by
  rfl

theorem fixedBlockUnion_subset {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) :
    fixedBlockUnion π ⊆ s :=
  Finset.sup_le fun B _ ↦ π.1.le B.2

private lemma orderedBlockPartition_ext {α : Type*} [DecidableEq α] {s : Finset α}
    {π₁ π₂ : OrderedBlockPartition s} (hP : π₁.1.parts = π₂.1.parts)
    (hσ : ∀ (B₁ : π₁.1.parts) (B₂ : π₂.1.parts), B₁.1 = B₂.1 → (π₁.2 B₁).1 = (π₂.2 B₂).1) :
    π₁ = π₂ := by
  rcases π₁ with ⟨P₁, σ₁⟩
  rcases π₂ with ⟨P₂, σ₂⟩
  have hP' : P₁ = P₂ := Finpartition.ext hP
  subst hP'
  congr 1
  exact Equiv.ext fun B ↦ Subtype.ext (hσ B B rfl)

private lemma decomp_ext {α : Type*} [DecidableEq α] {s : Finset α} {r : ℕ}
    {x y : Σ t : s.powerset,
      {P_fix : Finpartition t.1 // #P_fix.parts = r} × derangedPartitions (s \ t.1)}
    (ht : x.1.1 = y.1.1)
    (hfix : x.2.1.1.parts = y.2.1.1.parts)
    (hder_parts : x.2.2.1.1.parts = y.2.2.1.1.parts)
    (hder_perm : ∀ (B₁ : x.2.2.1.1.parts) (B₂ : y.2.2.1.1.parts),
      B₁.1 = B₂.1 → (x.2.2.1.2 B₁).1 = (y.2.2.1.2 B₂).1) :
    x = y := by
  rcases x with ⟨⟨t₁, ht₁⟩, ⟨⟨P₁, hP₁⟩, ⟨π₁, hπ₁⟩⟩⟩
  rcases y with ⟨⟨t₂, ht₂⟩, ⟨⟨P₂, hP₂⟩, ⟨π₂, hπ₂⟩⟩⟩
  dsimp only at ht hfix hder_parts hder_perm
  subst ht
  congr 1
  refine Prod.ext (Subtype.ext (Finpartition.ext hfix)) (Subtype.ext ?_)
  exact orderedBlockPartition_ext hder_parts hder_perm

private lemma sup_compl_fixedPointFinset_eq_sdiff {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) :
    (Equiv.Perm.fixedPointFinset π.2)ᶜ.sup Subtype.val = s \ fixedBlockUnion π := by
  set F := Equiv.Perm.fixedPointFinset π.2
  have hunion : fixedBlockUnion π ∪ Fᶜ.sup Subtype.val = s := by
    change F.sup Subtype.val ⊔ Fᶜ.sup Subtype.val = s
    rw [← Finset.sup_union, Finset.union_compl]
    have hattach : (Finset.univ : Finset π.1.parts).sup Subtype.val = π.1.parts.sup id := by
      ext x
      simp [Finset.mem_sup]
    exact hattach.trans π.1.sup_parts
  have hdisj : Disjoint (fixedBlockUnion π) (Fᶜ.sup Subtype.val) := by
    rw [fixedBlockUnion_def, Finset.disjoint_sup_left]
    intro A hA
    rw [Finset.disjoint_sup_right]
    intro B hB
    refine π.1.disjoint A.2 B.2 ?_
    intro hEq
    exact (Finset.mem_compl.1 hB) (Subtype.ext hEq ▸ hA)
  have hsdiff := Finset.union_sdiff_cancel_left hdisj
  rw [hunion] at hsdiff
  exact hsdiff.symm

private def fixedSubpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) : Finpartition (fixedBlockUnion π) :=
  π.1.ofSubset
    (parts := (Equiv.Perm.fixedPointFinset π.2).map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun B hB ↦ by
      rcases Finset.mem_map.1 hB with ⟨C, -, rfl⟩
      exact C.2)
    (by simp [fixedBlockUnion_def, Finset.sup_map])

private def derangedSubpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) : Finpartition (s \ fixedBlockUnion π) :=
  π.1.ofSubset
    (parts := (Equiv.Perm.fixedPointFinset π.2)ᶜ.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun B hB ↦ by
      rcases Finset.mem_map.1 hB with ⟨C, -, rfl⟩
      exact C.2)
    (by
      rw [Finset.sup_map]
      exact sup_compl_fixedPointFinset_eq_sdiff π)

private lemma mem_parts_of_mem_derangedSubpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) {B : Finset α} (hB : B ∈ (derangedSubpartition π).parts) :
    B ∈ π.1.parts := by
  rcases Finset.mem_map.1 hB with ⟨C, -, rfl⟩
  exact C.2

private lemma notMem_fixed_of_mem_derangedSubpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) {B : Finset α} (hB : B ∈ (derangedSubpartition π).parts) :
    (⟨B, mem_parts_of_mem_derangedSubpartition π hB⟩ : π.1.parts) ∉
      Equiv.Perm.fixedPointFinset π.2 := by
  rcases Finset.mem_map.1 hB with ⟨C, hC, rfl⟩
  exact Finset.mem_compl.1 hC

private lemma apply_mem_derangedSubpartition {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) (τ : Equiv.Perm π.1.parts)
    (hτ : Equiv.Perm.fixedPointFinset τ = Equiv.Perm.fixedPointFinset π.2)
    {B : Finset α} (hB : B ∈ (derangedSubpartition π).parts) :
    (τ ⟨B, mem_parts_of_mem_derangedSubpartition π hB⟩).1 ∈ (derangedSubpartition π).parts := by
  set x : π.1.parts := ⟨B, mem_parts_of_mem_derangedSubpartition π hB⟩
  have hx : x ∉ Equiv.Perm.fixedPointFinset τ := by
    rw [hτ]
    exact notMem_fixed_of_mem_derangedSubpartition π hB
  refine Finset.mem_map.2 ⟨τ x, Finset.mem_compl.2 ?_, rfl⟩
  rw [← hτ, Equiv.Perm.mem_fixedPointFinset_iff]
  intro hfix
  exact hx (Equiv.Perm.mem_fixedPointFinset_iff.2 (τ.injective hfix))

private def derangedSubperm {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) : Equiv.Perm (derangedSubpartition π).parts where
  toFun B := ⟨(π.2 ⟨B.1, mem_parts_of_mem_derangedSubpartition π B.2⟩).1,
    apply_mem_derangedSubpartition π π.2 rfl B.2⟩
  invFun B := ⟨(π.2.symm ⟨B.1, mem_parts_of_mem_derangedSubpartition π B.2⟩).1,
    apply_mem_derangedSubpartition π π.2⁻¹ (Equiv.Perm.fixedPointFinset_inv π.2) B.2⟩
  left_inv B := by
    apply Subtype.ext
    simp
  right_inv B := by
    apply Subtype.ext
    simp

private lemma derangedSubperm_mem_derangements {α : Type*} [DecidableEq α] {s : Finset α}
    (π : OrderedBlockPartition s) :
    derangedSubperm π ∈ derangements (derangedSubpartition π).parts := by
  rw [Equiv.Perm.mem_derangements]
  intro B hEq
  have hval : (π.2 ⟨B.1, mem_parts_of_mem_derangedSubpartition π B.2⟩).1 = B.1 :=
    congrArg Subtype.val hEq
  have hfix : π.2 ⟨B.1, mem_parts_of_mem_derangedSubpartition π B.2⟩ =
      ⟨B.1, mem_parts_of_mem_derangedSubpartition π B.2⟩ := Subtype.ext hval
  exact notMem_fixed_of_mem_derangedSubpartition π B.2
    (Equiv.Perm.mem_fixedPointFinset_iff.2 hfix)

private lemma disjoint_parts_of_sdiff {α : Type*} [DecidableEq α] {s t : Finset α}
    (P_fix : Finpartition t) (P_der : Finpartition (s \ t)) :
    Disjoint P_fix.parts P_der.parts := by
  rw [Finset.disjoint_left]
  intro B hB₁ hB₂
  have hsub₁ : B ⊆ t := P_fix.le hB₁
  have hsub₂ : B ⊆ s \ t := P_der.le hB₂
  rcases P_fix.nonempty_of_mem_parts hB₁ with ⟨x, hx⟩
  exact (Finset.mem_sdiff.1 (hsub₂ hx)).2 (hsub₁ hx)

private def disjointUnionFinpartition {α : Type*} [DecidableEq α] {s t : Finset α} (ht : t ⊆ s)
    (P_fix : Finpartition t) (P_der : Finpartition (s \ t)) : Finpartition s where
  parts := P_fix.parts ∪ P_der.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_union.1 hA with hA₁ | hA₂ <;> rcases Finset.mem_union.1 hB with hB₁ | hB₂
    · exact P_fix.disjoint hA₁ hB₁ hAB
    · exact Disjoint.mono (P_fix.le hA₁) (P_der.le hB₂) disjoint_sdiff_self_right
    · exact Disjoint.mono (P_der.le hA₂) (P_fix.le hB₁) disjoint_sdiff_self_left
    · exact P_der.disjoint hA₂ hB₂ hAB
  sup_parts := by
    rw [Finset.sup_union, P_fix.sup_parts, P_der.sup_parts]
    exact Finset.union_sdiff_of_subset ht
  bot_notMem := by
    rw [Finset.mem_union, not_or]
    exact ⟨P_fix.bot_notMem, P_der.bot_notMem⟩

private def combineBlockPerm {α : Type*} [DecidableEq α] {s t : Finset α} (ht : t ⊆ s)
    (P_fix : Finpartition t) (π_der : OrderedBlockPartition (s \ t)) :
    Equiv.Perm (disjointUnionFinpartition ht P_fix π_der.1).parts where
  toFun B :=
    if hB : B.1 ∈ P_fix.parts then B
    else
      ⟨(π_der.2 ⟨B.1, (Finset.mem_union.1 B.2).resolve_left hB⟩).1,
        Finset.mem_union_right _ (π_der.2 ⟨B.1, (Finset.mem_union.1 B.2).resolve_left hB⟩).2⟩
  invFun B :=
    if hB : B.1 ∈ P_fix.parts then B
    else
      ⟨(π_der.2.symm ⟨B.1, (Finset.mem_union.1 B.2).resolve_left hB⟩).1,
        Finset.mem_union_right _
          (π_der.2.symm ⟨B.1, (Finset.mem_union.1 B.2).resolve_left hB⟩).2⟩
  left_inv B := by
    have hdisj := Finset.disjoint_left.1 (disjoint_parts_of_sdiff P_fix π_der.1)
    by_cases hB : B.1 ∈ P_fix.parts
    · simp [hB]
    · have hnot : (π_der.2 ⟨B.1, (Finset.mem_union.1 B.2).resolve_left hB⟩).1 ∉ P_fix.parts :=
        fun hm ↦ hdisj hm (π_der.2 _).2
      apply Subtype.ext
      simp [hB, hnot]
  right_inv B := by
    have hdisj := Finset.disjoint_left.1 (disjoint_parts_of_sdiff P_fix π_der.1)
    by_cases hB : B.1 ∈ P_fix.parts
    · simp [hB]
    · have hnot :
          (π_der.2.symm ⟨B.1, (Finset.mem_union.1 B.2).resolve_left hB⟩).1 ∉ P_fix.parts :=
        fun hm ↦ hdisj hm (π_der.2.symm _).2
      apply Subtype.ext
      simp [hB, hnot]

private lemma mem_fixedPointFinset_combineBlockPerm {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t ⊆ s) (P_fix : Finpartition t) (π_der : OrderedBlockPartition (s \ t))
    (hder : π_der.2 ∈ derangements π_der.1.parts)
    (B : (disjointUnionFinpartition ht P_fix π_der.1).parts) :
    B ∈ Equiv.Perm.fixedPointFinset (combineBlockPerm ht P_fix π_der) ↔ B.1 ∈ P_fix.parts := by
  rw [Equiv.Perm.mem_fixedPointFinset_iff]
  dsimp only [combineBlockPerm, Equiv.coe_fn_mk]
  split_ifs with hB
  · simp [hB]
  · simp only [Subtype.ext_iff, hB, iff_false]
    intro hEq
    exact Equiv.Perm.mem_derangements.1 hder
      ⟨B.1, (Finset.mem_union.1 B.2).resolve_left hB⟩ (Subtype.ext hEq)

private lemma map_fixedPointFinset_combineBlockPerm {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t ⊆ s) (P_fix : Finpartition t) (π_der : OrderedBlockPartition (s \ t))
    (hder : π_der.2 ∈ derangements π_der.1.parts) :
    (Equiv.Perm.fixedPointFinset (combineBlockPerm ht P_fix π_der)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = P_fix.parts := by
  ext A
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact (mem_fixedPointFinset_combineBlockPerm ht P_fix π_der hder B).1 hB
  · intro hA
    exact ⟨⟨A, Finset.mem_union_left _ hA⟩,
      (mem_fixedPointFinset_combineBlockPerm ht P_fix π_der hder _).2 hA, rfl⟩

private lemma fixedPointCount_combineBlockPerm {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t ⊆ s) (P_fix : Finpartition t) (π_der : OrderedBlockPartition (s \ t))
    (hder : π_der.2 ∈ derangements π_der.1.parts) :
    Equiv.Perm.fixedPointCount (combineBlockPerm ht P_fix π_der) = #P_fix.parts := by
  rw [Equiv.Perm.fixedPointCount_def,
    ← map_fixedPointFinset_combineBlockPerm ht P_fix π_der hder, Finset.card_map]

/-- Explicit combinatorial bijection decomposing every $r$-partial deranged partition of `s` into:
1. a subset `t ∈ s.powerset` (the union of its fixed blocks),
2. a partition `P_fix : Finpartition t` into `r` blocks (the fixed blocks), and
3. a deranged block partition `π_der ∈ derangedPartitions (s \ t)` of the remaining elements. -/
def partialDerangedPartitionsEquiv {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    partialDerangedPartitions s r ≃
      Σ t : s.powerset,
        {P_fix : Finpartition t.1 // #P_fix.parts = r} × derangedPartitions (s \ t.1) where
  toFun π :=
    ⟨⟨fixedBlockUnion π.1, Finset.mem_powerset.2 (fixedBlockUnion_subset π.1)⟩,
      ⟨⟨fixedSubpartition π.1, by
          change #((Equiv.Perm.fixedPointFinset π.1.2).map _) = r
          rw [Finset.card_map, ← Equiv.Perm.fixedPointCount_def]
          exact mem_partialDerangedPartitions.1 π.2⟩,
        ⟨⟨derangedSubpartition π.1, derangedSubperm π.1⟩,
          mem_derangedPartitions.2 (derangedSubperm_mem_derangements π.1)⟩⟩⟩
  invFun x :=
    ⟨⟨disjointUnionFinpartition (Finset.mem_powerset.1 x.1.2) x.2.1.1 x.2.2.1.1,
        combineBlockPerm (Finset.mem_powerset.1 x.1.2) x.2.1.1 x.2.2.1⟩,
      mem_partialDerangedPartitions.2 <|
        (fixedPointCount_combineBlockPerm (Finset.mem_powerset.1 x.1.2) x.2.1.1 x.2.2.1
          (mem_derangedPartitions.1 x.2.2.2)).trans x.2.1.2⟩
  left_inv π := by
    rcases π with ⟨π, hπ⟩
    apply Subtype.ext
    refine orderedBlockPartition_ext ?_ ?_
    · ext A
      simp only [disjointUnionFinpartition, fixedSubpartition, derangedSubpartition,
        Finpartition.ofSubset, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨B, -, rfl⟩ | ⟨B, -, rfl⟩) <;> exact B.2
      · intro hA
        by_cases hfix : (⟨A, hA⟩ : π.1.parts) ∈ Equiv.Perm.fixedPointFinset π.2
        · exact Or.inl ⟨⟨A, hA⟩, hfix, rfl⟩
        · exact Or.inr ⟨⟨A, hA⟩, Finset.mem_compl.2 hfix, rfl⟩
    · intro B₁ B₂ hB
      have hfix_iff : B₁.1 ∈ (fixedSubpartition π).parts ↔
          B₂ ∈ Equiv.Perm.fixedPointFinset π.2 := by
        simp only [fixedSubpartition, Finpartition.ofSubset, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨C, hC, hEq⟩
          exact Subtype.ext (hEq.trans hB) ▸ hC
        · exact fun hC ↦ ⟨B₂, hC, hB.symm⟩
      dsimp only [combineBlockPerm, Equiv.coe_fn_mk]
      split_ifs with h₁
      · rw [Equiv.Perm.mem_fixedPointFinset_iff.1 (hfix_iff.1 h₁), hB]
      · dsimp only [derangedSubperm, Equiv.coe_fn_mk]
        exact congrArg (fun x : π.1.parts ↦ (π.2 x).1) (Subtype.ext hB)
  right_inv x := by
    rcases x with ⟨⟨t, ht⟩, ⟨⟨P_fix, hP_fix⟩, ⟨π_der, hπ_der⟩⟩⟩
    have ht_sub : t ⊆ s := Finset.mem_powerset.1 ht
    have hder : π_der.2 ∈ derangements π_der.1.parts := mem_derangedPartitions.1 hπ_der
    set π₀ : OrderedBlockPartition s :=
      ⟨disjointUnionFinpartition ht_sub P_fix π_der.1, combineBlockPerm ht_sub P_fix π_der⟩
    have hF_map := map_fixedPointFinset_combineBlockPerm ht_sub P_fix π_der hder
    have ht_eq : fixedBlockUnion π₀ = t := by
      calc
        fixedBlockUnion π₀ = ((Equiv.Perm.fixedPointFinset π₀.2).map
            ⟨Subtype.val, Subtype.val_injective⟩).sup id := by
          simp [fixedBlockUnion_def, Finset.sup_map]
        _ = P_fix.parts.sup id := by rw [hF_map]
        _ = t := P_fix.sup_parts
    have hFc_map : (Equiv.Perm.fixedPointFinset π₀.2)ᶜ.map ⟨Subtype.val, Subtype.val_injective⟩ =
        π_der.1.parts := by
      have hdisj := Finset.disjoint_left.1 (disjoint_parts_of_sdiff P_fix π_der.1)
      ext A
      simp only [Finset.mem_map, Finset.mem_compl, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨B, hB, rfl⟩
        have hnot : B.1 ∉ P_fix.parts := fun hm ↦
          hB ((mem_fixedPointFinset_combineBlockPerm ht_sub P_fix π_der hder B).2 hm)
        exact (Finset.mem_union.1 B.2).resolve_left hnot
      · intro hA
        refine ⟨⟨A, Finset.mem_union_right _ hA⟩, ?_, rfl⟩
        rw [mem_fixedPointFinset_combineBlockPerm ht_sub P_fix π_der hder]
        exact fun hm ↦ hdisj hm hA
    refine decomp_ext ht_eq hF_map hFc_map fun B₁ B₂ hB ↦ ?_
    have hdisj := Finset.disjoint_left.1 (disjoint_parts_of_sdiff P_fix π_der.1)
    have hnot : B₁.1 ∉ P_fix.parts := fun hm ↦ hdisj hm (hB ▸ B₂.2)
    change (combineBlockPerm ht_sub P_fix π_der
      ⟨B₁.1, mem_parts_of_mem_derangedSubpartition π₀ B₁.2⟩).1 = (π_der.2 B₂).1
    dsimp only [combineBlockPerm, Equiv.coe_fn_mk]
    split_ifs with h₁
    · exact absurd h₁ hnot
    · exact congrArg (fun x : π_der.1.parts ↦ (π_der.2 x).1) (Subtype.ext hB)

/-- Combinatorial powerset expansion of `#(partialDerangedPartitions s r)` obtained directly by
taking cardinalities across `partialDerangedPartitionsEquiv s r`. -/
theorem card_partialDerangedPartitions_eq_sum_powerset {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    #(partialDerangedPartitions s r) =
      ∑ t ∈ s.powerset, (#t).stirlingSecond r * derangedBell (#(s \ t)) := by
  have hcard := Fintype.card_congr (partialDerangedPartitionsEquiv s r)
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard
  have hterm : ∀ i : s.powerset,
      Fintype.card ({P_fix : Finpartition i.1 // #P_fix.parts = r} ×
        derangedPartitions (s \ i.1)) =
      (#i.1).stirlingSecond r * derangedBell (#(s \ i.1)) := fun i ↦ by
    rw [Fintype.card_prod, Fintype.card_coe, card_derangedPartitions_eq_derangedBell,
      Fintype.card_subtype, Finpartition.card_filter_card_parts_eq]
  simp_rw [hterm] at hcard
  rw [hcard]
  exact Finset.sum_coe_sort s.powerset (fun t ↦ (#t).stirlingSecond r * derangedBell (#(s \ t)))

/-- Combinatorial sum formula for `#(partialDerangedPartitions s r)` over subset sizes
`0 ≤ k ≤ #s`. -/
theorem card_partialDerangedPartitions_eq_sum_range_choose {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    #(partialDerangedPartitions s r) =
      ∑ k ∈ Finset.range (#s + 1),
        (#s).choose k * k.stirlingSecond r * derangedBell (#s - k) := by
  rw [card_partialDerangedPartitions_eq_sum_powerset]
  have hmaps : ∀ t ∈ s.powerset, #t ∈ Finset.range (#s + 1) := fun t ht ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 ht)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : s.powerset.filter (fun t ↦ #t = k) = s.powersetCard k := by
    ext t
    simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hpow]
  have hconst : ∀ t ∈ s.powersetCard k,
      (#t).stirlingSecond r * derangedBell (#(s \ t)) =
        k.stirlingSecond r * derangedBell (#s - k) := by
    intro t ht
    rcases Finset.mem_powersetCard.1 ht with ⟨hts, htk⟩
    rw [htk, Finset.card_sdiff_of_subset hts, htk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
    mul_assoc]

/-- Combinatorial convolution identity for the $r$-partial deranged Bell numbers over the full
range `0 ≤ k ≤ n`:
$$\tilde{w}_{n, r} = \sum_{k=0}^n \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{r} \tilde{w}_{n-k}.$$ -/
theorem partialDerangedBell_eq_sum_range_choose_stirlingSecond_derangedBell (n r : ℕ) :
    partialDerangedBell n r =
      ∑ k ∈ Finset.range (n + 1), n.choose k * k.stirlingSecond r * derangedBell (n - k) := by
  simpa [partialDerangedBell_def] using
    card_partialDerangedPartitions_eq_sum_range_choose (Finset.Icc 1 n) r

/-- Combinatorial convolution identity for the $r$-partial deranged Bell numbers over `r ≤ k ≤ n`:
$$\tilde{w}_{n, r} = \sum_{k=r}^n \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{r} \tilde{w}_{n-k}.$$ -/
theorem partialDerangedBell_eq_sum_Icc_choose_stirlingSecond_derangedBell (n r : ℕ) :
    partialDerangedBell n r =
      ∑ k ∈ Finset.Icc r n, n.choose k * k.stirlingSecond r * derangedBell (n - k) := by
  rw [partialDerangedBell_eq_sum_range_choose_stirlingSecond_derangedBell]
  symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2))
    fun k hk hnot ↦ ?_
  have hlt : k < r := by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Finset.mem_Icc] at hnot
    omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero, zero_mul]

/-! ### Inclusion–exclusion formula via truncated ordered Bell numbers -/

/-- For a finite partition `P : Finpartition s` and any subset `F : Finset P.parts` of blocks, the
number of block permutations `σ : Equiv.Perm P.parts` fixing every block in `F` equals
`(#P.parts - #F).factorial`. -/
theorem card_perm_fixing_subset {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s)
    (F : Finset P.parts) :
    #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B) =
      (#P.parts - #F).factorial := by
  have heq : Fintype.card {σ : Equiv.Perm P.parts // ∀ B ∈ F, σ B = B} =
      Fintype.card (Equiv.Perm {B : P.parts // B ∉ F}) := by
    symm
    refine Fintype.card_congr <|
      (Equiv.Perm.subtypeEquivSubtypePerm (p := (· ∉ F))).trans
        (Equiv.subtypeEquivRight fun σ ↦ ?_)
    simp
  have hcompl : Fintype.card {B : P.parts // B ∉ F} = #P.parts - #F := by
    calc
      Fintype.card {B : P.parts // B ∉ F}
        = Fintype.card ↥(Fᶜ) :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun B ↦ Finset.mem_compl.symm)
      _ = #(Fᶜ) := Fintype.card_coe _
      _ = Fintype.card P.parts - #F := Finset.card_compl F
      _ = #P.parts - #F := by rw [Fintype.card_coe]
  calc
    #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B)
      = Fintype.card {σ : Equiv.Perm P.parts // ∀ B ∈ F, σ B = B} :=
        (Fintype.card_subtype _).symm
    _ = Fintype.card (Equiv.Perm {B : P.parts // B ∉ F}) := heq
    _ = (Fintype.card {B : P.parts // B ∉ F}).factorial := Fintype.card_perm
    _ = (#P.parts - #F).factorial := by rw [hcompl]

/-- Block-finset form of `card_perm_fixing_subset`: for `F ⊆ P.parts`, the number of permutations
of `P.parts` fixing every block in `F` equals `(#P.parts - #F).factorial`. -/
theorem card_perm_fixing_blocks_of_subset {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) {F : Finset (Finset α)} (hF : F ⊆ P.parts) :
    #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B : P.parts, B.1 ∈ F → σ B = B) =
      (#P.parts - #F).factorial := by
  let emb : {x // x ∈ F} ↪ P.parts :=
    ⟨fun B ↦ ⟨B.1, hF B.2⟩,
      fun B₁ B₂ h ↦ Subtype.ext (congrArg (Subtype.val : P.parts → Finset α) h)⟩
  let F' : Finset P.parts := F.attach.map emb
  have hcard : #F' = #F := by rw [Finset.card_map, Finset.card_attach]
  have hfilt :
      (Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B : P.parts, B.1 ∈ F → σ B = B) =
        Finset.univ.filter (fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F', σ B = B) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F', emb, Finset.mem_map,
      Finset.mem_attach]
    constructor
    · intro h B ⟨A, hEq⟩
      subst hEq
      exact h _ A.2
    · intro h B hB
      exact h B ⟨⟨B, hB⟩, rfl⟩
  rw [hfilt, card_perm_fixing_subset, hcard]

/-- Summing the counts of permutations of `P.parts` fixing all blocks in `F` over all `r`-subsets
`F` of `P.parts` gives `(#P.parts).choose r * (#P.parts - r).factorial`. -/
theorem sum_powersetCard_card_perm_fixing_subset {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (r : ℕ) :
    ∑ F ∈ (Finset.univ : Finset P.parts).powersetCard r,
        #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B) =
      (#P.parts).choose r * (#P.parts - r).factorial := by
  have hconst : ∀ F ∈ (Finset.univ : Finset P.parts).powersetCard r,
      #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B) =
        (#P.parts - r).factorial := by
    intro F hF
    rw [card_perm_fixing_subset, (Finset.mem_powersetCard.1 hF).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul]

/-- Over all `k`-block partitions of `s` and all `r`-element subsets of blocks, the total count of
pairs `(P, F, σ)` where `σ` fixes every block in `F` equals
`(#s).stirlingSecond k * (k.choose r * (k - r).factorial)`. -/
theorem sum_finpartition_card_parts_eq_sum_fixing_subset {α : Type*} [DecidableEq α]
    (s : Finset α) (k r : ℕ) :
    ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = k),
        ∑ F ∈ (Finset.univ : Finset P.parts).powersetCard r,
          #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B) =
      (#s).stirlingSecond k * (k.choose r * (k - r).factorial) := by
  have hconst : ∀ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = k),
      ∑ F ∈ (Finset.univ : Finset P.parts).powersetCard r,
        #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B) =
        k.choose r * (k - r).factorial := by
    intro P hP
    rw [sum_powersetCard_card_perm_fixing_subset, (Finset.mem_filter.1 hP).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finpartition.card_filter_card_parts_eq,
    smul_eq_mul]

private lemma choose_mul_sub_factorial_eq_div {K : Type*} [Field K] [CharZero K]
    {k r : ℕ} (hrk : r ≤ k) :
    (k.choose r : K) * ((k - r).factorial : K) = (k.factorial : K) / (r.factorial : K) := by
  rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r))]
  have hcast := congrArg (Nat.cast : ℕ → K) (Nat.choose_mul_factorial_mul_factorial hrk)
  push_cast at hcast
  rw [← hcast]
  ring

/-- Over any characteristic-zero field, when `r ≤ k`, the total count of `k`-block partitions of
`s` with a specified `r`-subset of fixed blocks equals
`((#s).stirlingSecond k : K) * ((k.factorial : K) / (r.factorial : K))`. -/
theorem sum_finpartition_card_parts_eq_sum_fixing_subset_of_charZero {α K : Type*}
    [DecidableEq α] [Field K] [CharZero K] (s : Finset α) {k r : ℕ} (hrk : r ≤ k) :
    ((∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = k),
        ∑ F ∈ (Finset.univ : Finset P.parts).powersetCard r,
          #(Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B) : ℕ) : K) =
      ((#s).stirlingSecond k : K) * ((k.factorial : K) / (r.factorial : K)) := by
  rw [sum_finpartition_card_parts_eq_sum_fixing_subset, Nat.cast_mul, Nat.cast_mul,
    choose_mul_sub_factorial_eq_div hrk]

/-- Inclusion–exclusion expansion of the number of derangements of `P.parts` obtained directly
from `Finset.inclusion_exclusion_card_inf_compl` applied to the family of block-fixing permutation
finsets `A_B = {σ | σ B = B}`. -/
theorem card_rencontres_zero_eq_inclusion_exclusion {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) :
    (#(Equiv.Perm.rencontres P.parts 0) : ℤ) =
      ∑ r ∈ Finset.range (#P.parts + 1),
        (-1 : ℤ) ^ r * (((#P.parts).choose r * (#P.parts - r).factorial : ℕ) : ℤ) := by
  let A : P.parts → Finset (Equiv.Perm P.parts) :=
    fun B ↦ Finset.univ.filter fun σ : Equiv.Perm P.parts ↦ σ B = B
  have hder : Equiv.Perm.rencontres P.parts 0 =
      (Finset.univ : Finset P.parts).inf fun B ↦ (A B)ᶜ := by
    ext σ
    simp [A, Equiv.Perm.mem_rencontres_iff,
      ← Equiv.Perm.mem_derangements_iff_fixedPointCount_eq_zero,
      Equiv.Perm.mem_derangements, Finset.mem_inf]
  have hinf : ∀ F : Finset P.parts,
      F.inf A = Finset.univ.filter (fun σ : Equiv.Perm P.parts ↦ ∀ B ∈ F, σ B = B) := fun F ↦ by
    ext σ
    simp [A, Finset.mem_inf]
  have hie := Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset P.parts) A
  rw [← hder] at hie
  rw [hie]
  have hmaps : ∀ F ∈ (Finset.univ : Finset P.parts).powerset,
      #F ∈ Finset.range (#P.parts + 1) := fun F hF ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_card (Finset.mem_powerset.1 hF)).trans (by simp)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow : (Finset.univ : Finset P.parts).powerset.filter (fun F ↦ #F = r) =
      (Finset.univ : Finset P.parts).powersetCard r := by
    ext F
    simp [Finset.mem_powersetCard]
  rw [hpow]
  have hterm : ∀ F ∈ (Finset.univ : Finset P.parts).powersetCard r,
      (-1 : ℤ) ^ #F * #(F.inf A) = (-1 : ℤ) ^ r * ((#P.parts - r).factorial : ℤ) := fun F hF ↦ by
    rw [hinf F, card_perm_fixing_subset, (Finset.mem_powersetCard.1 hF).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_coe]
  push_cast
  ring

/-- Inclusion–exclusion identity expressing `#(derangedPartitions s)` over any characteristic-zero
field in terms of the truncated ordered Bell numbers `truncatedOrderedBell r (#s)`. -/
theorem card_derangedPartitions_eq_sum_truncatedOrderedBell_of_charZero {α K : Type*}
    [DecidableEq α] [Field K] [CharZero K] (s : Finset α) :
    (#(derangedPartitions s) : K) =
      ∑ r ∈ Finset.range (#s + 1),
        (-1 : K) ^ r / (r.factorial : K) * (truncatedOrderedBell r (#s) : K) := by
  have hpart : ∀ P : Finpartition s,
      (#(Equiv.Perm.rencontres P.parts 0) : K) =
        ∑ r ∈ Finset.range (#P.parts + 1),
          (-1 : K) ^ r / (r.factorial : K) * ((#P.parts).factorial : K) := fun P ↦ by
    have hz := congrArg (Int.cast : ℤ → K) (card_rencontres_zero_eq_inclusion_exclusion P)
    push_cast at hz
    rw [hz]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [choose_mul_sub_factorial_eq_div (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))]
    ring
  have htot : (#(derangedPartitions s) : K) =
      ∑ k ∈ Finset.range (#s + 1), ∑ r ∈ Finset.range (k + 1),
        (-1 : K) ^ r / (r.factorial : K) * (((#s).stirlingSecond k * k.factorial : ℕ) : K) := by
    rw [← partialDerangedPartitions_zero, partialDerangedPartitions_eq_sigma_rencontres,
      Finset.card_sigma, Nat.cast_sum]
    simp_rw [hpart]
    have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)),
        #P.parts ∈ Finset.range (#s + 1) :=
      fun P _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = k),
        (∑ r ∈ Finset.range (#P.parts + 1),
            (-1 : K) ^ r / (r.factorial : K) * ((#P.parts).factorial : K)) =
          ∑ r ∈ Finset.range (k + 1),
            (-1 : K) ^ r / (r.factorial : K) * (k.factorial : K) := by
      intro P hP
      rw [(Finset.mem_filter.1 hP).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finpartition.card_filter_card_parts_eq,
      nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast
    ring
  rw [htot]
  -- Exchange the triangular double sum `0 ≤ r ≤ k ≤ #s` into `0 ≤ r ≤ #s` and `r ≤ k ≤ #s`.
  trans ∑ k ∈ Finset.range (#s + 1), ∑ r ∈ Finset.range (#s + 1),
      if r ≤ k then
        (-1 : K) ^ r / (r.factorial : K) * (((#s).stirlingSecond k * k.factorial : ℕ) : K)
      else 0
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hks : k ≤ #s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun r _ ↦ rfl
    ext r
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (#s + 1)).filter (fun k ↦ r ≤ k) = Finset.Icc r (#s) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt, ← Finset.mul_sum, truncatedOrderedBell_def, Nat.cast_sum]

/-- Inclusion–exclusion identity expressing the deranged Bell number $\tilde{w}_n$ over any
characteristic-zero field in terms of the truncated ordered Bell numbers ${}_r w_n$:
$$\tilde{w}_n = \sum_{r=0}^n \frac{(-1)^r}{r!} \, {}_r w_n.$$ -/
theorem derangedBell_eq_sum_truncatedOrderedBell_of_charZero {K : Type*} [Field K] [CharZero K]
    (n : ℕ) :
    (derangedBell n : K) =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : K) ^ r / (r.factorial : K) * (truncatedOrderedBell r n : K) := by
  simpa [derangedBell_def] using
    card_derangedPartitions_eq_sum_truncatedOrderedBell_of_charZero (K := K) (Finset.Icc 1 n)

/-- Rational specialization of `derangedBell_eq_sum_truncatedOrderedBell_of_charZero`:
$$\tilde{w}_n = \sum_{r=0}^n \frac{(-1)^r}{r!} \, {}_r w_n \quad \text{in } \mathbb{Q}.$$ -/
theorem derangedBell_eq_sum_truncatedOrderedBell (n : ℕ) :
    (derangedBell n : ℚ) =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ r / (r.factorial : ℚ) * (truncatedOrderedBell r n : ℚ) :=
  derangedBell_eq_sum_truncatedOrderedBell_of_charZero n

/-- Real specialization of `derangedBell_eq_sum_truncatedOrderedBell_of_charZero`:
$$\tilde{w}_n = \sum_{r=0}^n \frac{(-1)^r}{r!} \, {}_r w_n \quad \text{in } \mathbb{R}.$$ -/
theorem derangedBell_eq_sum_truncatedOrderedBell_real (n : ℕ) :
    (derangedBell n : ℝ) =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ r / (r.factorial : ℝ) * (truncatedOrderedBell r n : ℝ) :=
  derangedBell_eq_sum_truncatedOrderedBell_of_charZero n

end Papers.arxiv_2507_21643
