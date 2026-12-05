module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pintu Debnath, Sayan Goswami, Chunlin Liu, "The Interplay between Additive and Multiplicative
Central Sets Theorems", arXiv:2506.00369, https://arxiv.org/abs/2506.00369. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.CentralSet.PartialSemigroup
public import PaperLib.Combinatorics.CentralSet.StrongerTheorem

import Mathlib.Data.Finset.Max

/-!
# Paper Block Sequences and Lemma 3.1 (`arXiv:2506.00369`)

This module formalizes the block-sequence partial semigroup $\mathcal{I}$, ordered block
evaluations $x(m, a, H, f)$, and Lemma 3.1 from Section 3 (`lines 314–348`)
of Pintu Debnath, Sayan Goswami, and Chunlin Liu, *The Interplay between Additive and
Multiplicative Central Sets Theorems* (`arXiv:2506.00369`):

1. **Literal paper block-sequence partial semigroup $\mathcal{I}$ (`lines 314–338`)**:
   - `Papers.arxiv_2506_00369.PaperBlockSeq` models
     $\mathcal{I} = \bigcup_{m \ge 1} \mathcal{I}_m$ using the paper's stated separation
     condition $\max H_j < \max H_{j+1}$ for $j \in \{1, \dots, m-1\}$, with partial
     concatenation $H * K$ defined when $\max H_m < \min K_1$, `PartialSemigroup` /
     `PartialSemigroup.IsAdequate` instances, and the characterization
     `PaperBlockSeq.mem_deltaSet_iff_forall_minElem_gt`.
   - `Papers.arxiv_2506_00369.PaperBlockSeq.ofBlockSeq` embeds `Hindman.BlockSeq` canonically
     into `PaperBlockSeq`.
2. **Block evaluations and Lemma 3.1 (`\label{lem:key}`, `lines 324–348`)**:
   - `Papers.arxiv_2506_00369.paperBlockSeqEval` and
     `Papers.arxiv_2506_00369.paperBlockSeqAddEval` formalize $x(m, a, H, f)$ in arbitrary
     semigroups.
   - `Papers.arxiv_2506_00369.paperBlockEvalSet` and
     `Papers.arxiv_2506_00369.paperBlockAddEvalSet` formalize $\mathcal{B}(A, F, \cdot)$ and
     $\mathcal{B}(A, F, +)$, and
     `Papers.arxiv_2506_00369.paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet` /
     `Papers.arxiv_2506_00369.paperBlockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet` prove
     Lemma 3.1 for every idempotent $p \in E(\delta \mathcal{I})$ on `PaperBlockSeq` in
     arbitrary semigroups.

## Main declarations

- `Papers.arxiv_2506_00369.PaperBlockSeq`
- `Papers.arxiv_2506_00369.PaperBlockSeq.instPartialSemigroup`,
  `Papers.arxiv_2506_00369.PaperBlockSeq.instIsAdequatePartialSemigroup`,
  `Papers.arxiv_2506_00369.PaperBlockSeq.mem_deltaSet_iff_forall_minElem_gt`
- `Papers.arxiv_2506_00369.paperBlockSeqEval`, `Papers.arxiv_2506_00369.paperBlockSeqAddEval`
- `Papers.arxiv_2506_00369.paperBlockEvalSet`, `Papers.arxiv_2506_00369.paperBlockAddEvalSet`
- `Papers.arxiv_2506_00369.paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet`
- `Papers.arxiv_2506_00369.paperBlockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet`

## Source correspondence

- `CST_Add_Mul.tex`:
  - Section 3 definitions (`lines 314–338`): `Papers.arxiv_2506_00369.PaperBlockSeq`,
    `Papers.arxiv_2506_00369.PaperBlockSeq.instPartialSemigroup`,
    `Papers.arxiv_2506_00369.PaperBlockSeq.instIsAdequatePartialSemigroup`,
    `Papers.arxiv_2506_00369.PaperBlockSeq.mem_deltaSet_iff_forall_minElem_gt`,
    `Papers.arxiv_2506_00369.paperBlockSeqEval`, `Papers.arxiv_2506_00369.paperBlockSeqAddEval`,
    `Papers.arxiv_2506_00369.paperBlockSeqEval_append`,
    `Papers.arxiv_2506_00369.paperBlockSeqAddEval_append`.
  - Section 3, Lemma (`\label{lem:key}`, `lines 342–348`):
    `Papers.arxiv_2506_00369.paperBlockEvalSet`, `Papers.arxiv_2506_00369.paperBlockAddEvalSet`,
    `Papers.arxiv_2506_00369.paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet`,
    `Papers.arxiv_2506_00369.paperBlockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet`.

## Formalization Notes

None (see `README.md#formalization-notes` for paper-level errata).
-/

@[expose] public section

namespace Papers.arxiv_2506_00369

open Filter Hindman Set Topology
open PaperLib (PartialSemigroup)
open scoped PaperLib.UltrafilterSemigroup Hindman.UltrafilterPartialSemigroup

/-! ### 1. Literal Paper Block Sequences $\mathcal{I}$ -/

section PaperBlockSequences

/-- A finite nonempty sequence `(H₁, …, Hₘ)` of nonempty finite subsets of `ℕ+` satisfying the
paper's literal separation condition `max Hⱼ < max Hⱼ₊₁` for `j ∈ {1, …, m - 1}`. -/
@[ext]
structure PaperBlockSeq : Type where
  /-- Underlying nonempty list of blocks. -/
  blocks : List (Finset ℕ+)
  /-- The block list is nonempty. -/
  blocks_ne_nil : blocks ≠ []
  /-- Every block in `blocks` is nonempty. -/
  mem_nonempty : ∀ K ∈ blocks, K.Nonempty
  /-- Adjacent blocks satisfy `max Hⱼ < max Hⱼ₊₁`. -/
  chain_max_lt : ∀ i (hi : i + 1 < blocks.length),
    blocks[i].max' (mem_nonempty _ (List.getElem_mem (Nat.lt_of_succ_lt hi))) <
      blocks[i + 1].max' (mem_nonempty _ (List.getElem_mem hi))

namespace PaperBlockSeq

/-- Length of a `PaperBlockSeq`. -/
def length (bs : PaperBlockSeq) : ℕ := bs.blocks.length

/-- First block of a `PaperBlockSeq`. -/
def head (bs : PaperBlockSeq) : Finset ℕ+ := bs.blocks.head bs.blocks_ne_nil

/-- Last block of a `PaperBlockSeq`. -/
def last (bs : PaperBlockSeq) : Finset ℕ+ := bs.blocks.getLast bs.blocks_ne_nil

theorem length_pos (bs : PaperBlockSeq) : 0 < bs.length :=
  List.length_pos_of_ne_nil bs.blocks_ne_nil

theorem head_nonempty (bs : PaperBlockSeq) : bs.head.Nonempty :=
  bs.mem_nonempty _ (List.head_mem bs.blocks_ne_nil)

theorem last_nonempty (bs : PaperBlockSeq) : bs.last.Nonempty :=
  bs.mem_nonempty _ (List.getLast_mem bs.blocks_ne_nil)

/-- Minimum element of the first block `H₁`. -/
def minElem (bs : PaperBlockSeq) : ℕ+ := bs.head.min' bs.head_nonempty

/-- Maximum element of the last block `Hₘ`. -/
def maxElem (bs : PaperBlockSeq) : ℕ+ := bs.last.max' bs.last_nonempty

theorem minElem_le_of_mem_head {bs : PaperBlockSeq} {a : ℕ+} (ha : a ∈ bs.head) :
    bs.minElem ≤ a :=
  Finset.min'_le bs.head a ha

theorem le_maxElem_of_mem_last {bs : PaperBlockSeq} {a : ℕ+} (ha : a ∈ bs.last) :
    a ≤ bs.maxElem :=
  Finset.le_max' bs.last a ha

/-- Singleton sequence `[K]` in `PaperBlockSeq`. -/
def single (K : Finset ℕ+) (hK : K.Nonempty) : PaperBlockSeq where
  blocks := [K]
  blocks_ne_nil := List.cons_ne_nil K []
  mem_nonempty L hL := by simp only [List.mem_singleton] at hL; subst hL; exact hK
  chain_max_lt i hi := by simp at hi

@[simp]
theorem blocks_single (K : Finset ℕ+) (hK : K.Nonempty) : (single K hK).blocks = [K] := rfl

@[simp]
theorem minElem_single (K : Finset ℕ+) (hK : K.Nonempty) :
    (single K hK).minElem = K.min' hK := rfl

@[simp]
theorem maxElem_single (K : Finset ℕ+) (hK : K.Nonempty) :
    (single K hK).maxElem = K.max' hK := rfl

/-- Concatenation `bs₁ * bs₂` in `PaperBlockSeq` when `bs₁.maxElem < bs₂.minElem`. -/
def append (bs₁ bs₂ : PaperBlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) : PaperBlockSeq where
  blocks := bs₁.blocks ++ bs₂.blocks
  blocks_ne_nil := List.append_ne_nil_of_left_ne_nil bs₁.blocks_ne_nil bs₂.blocks
  mem_nonempty L hL := (List.mem_append.mp hL).elim (bs₁.mem_nonempty L) (bs₂.mem_nonempty L)
  chain_max_lt i hi := by
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < bs₁.blocks.length
    · have hi0 : i < bs₁.blocks.length := Nat.lt_of_succ_lt h1
      have hm1 := bs₁.chain_max_lt i h1
      simpa [List.getElem_append_left hi0, List.getElem_append_left h1] using hm1
    · by_cases h1eq : i + 1 = bs₁.blocks.length
      · have hi1 : i < bs₁.blocks.length := by omega
        have hi0 : i = bs₁.blocks.length - 1 := by omega
        have hlast_eq : (bs₁.blocks ++ bs₂.blocks)[i] = bs₁.last := by
          rw [List.getElem_append_left hi1, last, List.getLast_eq_getElem]
          simp [hi0]
        have hhead_eq : (bs₁.blocks ++ bs₂.blocks)[i + 1] = bs₂.head := by
          rw [List.getElem_append_right (by omega), head, List.head_eq_getElem_zero]
          simp [h1eq]
        have hlt_aux : ∀ {K L : Finset ℕ+} (hK : K.Nonempty) (hL : L.Nonempty),
            K = bs₁.last → L = bs₂.head → K.max' hK < L.max' hL := by
          rintro _ _ _ _ rfl rfl
          exact lt_of_lt_of_le hlt (Finset.min'_le _ _ (Finset.max'_mem _ _))
        exact hlt_aux _ _ hlast_eq hhead_eq
      · have hi_ge : bs₁.blocks.length ≤ i := by omega
        have hi2 : i - bs₁.blocks.length + 1 < bs₂.blocks.length := by omega
        have hm2 := bs₂.chain_max_lt (i - bs₁.blocks.length) hi2
        have hl : (bs₁.blocks ++ bs₂.blocks)[i] = bs₂.blocks[i - bs₁.blocks.length] :=
          List.getElem_append_right hi_ge
        have hr : (bs₁.blocks ++ bs₂.blocks)[i + 1] =
            bs₂.blocks[i - bs₁.blocks.length + 1] := by
          rw [List.getElem_append_right (by omega)]
          have hidx : i + 1 - bs₁.blocks.length = i - bs₁.blocks.length + 1 := by omega
          congr 1
        have hcong : ∀ {K₁ K₂ L₁ L₂ : Finset ℕ+} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
            (hL₁ : L₁.Nonempty) (hL₂ : L₂.Nonempty),
            K₁ = K₂ → L₁ = L₂ → K₂.max' hK₂ < L₂.max' hL₂ → K₁.max' hK₁ < L₁.max' hL₁ := by
          rintro _ _ _ _ _ _ _ _ rfl rfl h; exact h
        exact hcong _ _ _ _ hl hr hm2

@[simp]
theorem blocks_append (bs₁ bs₂ : PaperBlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) :
    (bs₁.append bs₂ hlt).blocks = bs₁.blocks ++ bs₂.blocks := rfl

@[simp]
theorem minElem_append (bs₁ bs₂ : PaperBlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) :
    (bs₁.append bs₂ hlt).minElem = bs₁.minElem := by
  simp only [minElem, head, List.head_eq_getElem_zero, blocks_append]
  congr 1
  simp only [List.getElem_append_left bs₁.length_pos]
  rfl

@[simp]
theorem maxElem_append (bs₁ bs₂ : PaperBlockSeq) (hlt : bs₁.maxElem < bs₂.minElem) :
    (bs₁.append bs₂ hlt).maxElem = bs₂.maxElem := by
  simp only [maxElem, last]
  congr 1
  exact List.getLast_append_of_ne_nil _ bs₂.blocks_ne_nil

/-- Partial concatenation gives `PaperBlockSeq` a `PartialSemigroup` structure. -/
instance instPartialSemigroup : PartialSemigroup PaperBlockSeq where
  pmul bs₁ bs₂ := by
    classical
    exact if hlt : bs₁.maxElem < bs₂.minElem then some (bs₁.append bs₂ hlt) else none
  pmul_assoc bs₁ bs₂ bs₃ := by
    classical
    by_cases h12 : bs₁.maxElem < bs₂.minElem <;> by_cases h23 : bs₂.maxElem < bs₃.minElem
    · have h12_3 : (bs₁.append bs₂ h12).maxElem < bs₃.minElem := by simpa using h23
      have h1_23 : bs₁.maxElem < (bs₂.append bs₃ h23).minElem := by simpa using h12
      rw [dite_eq_left h12, dite_eq_left h23, Option.bind_some, Option.bind_some,
        dite_eq_left h12_3, dite_eq_left h1_23]
      congr 1; ext1; simp [List.append_assoc]
    · have hnot : ¬ (bs₁.append bs₂ h12).maxElem < bs₃.minElem := by simpa using h23
      rw [dite_eq_left h12, dite_eq_right h23, Option.bind_some, Option.bind_none,
        dite_eq_right hnot]
    · have hnot : ¬ bs₁.maxElem < (bs₂.append bs₃ h23).minElem := by simpa using h12
      rw [dite_eq_right h12, dite_eq_left h23, Option.bind_none, Option.bind_some,
        dite_eq_right hnot]
    · rw [dite_eq_right h12, dite_eq_right h23, Option.bind_none, Option.bind_none]

@[simp]
theorem partialMul_eq_some_iff {bs₁ bs₂ r : PaperBlockSeq} :
    PartialSemigroup.pmul bs₁ bs₂ = some r ↔
      ∃ hlt : bs₁.maxElem < bs₂.minElem, bs₁.append bs₂ hlt = r := by
  classical
  change (if hlt : bs₁.maxElem < bs₂.minElem then some (bs₁.append bs₂ hlt) else none) = some r ↔ _
  split_ifs with hlt <;> simp [hlt]

theorem domainSet_iff {bs₁ bs₂ : PaperBlockSeq} :
    bs₂ ∈ PartialSemigroup.phi bs₁ ↔ bs₁.maxElem < bs₂.minElem := by
  classical
  change (if hlt : bs₁.maxElem < bs₂.minElem then
      some (bs₁.append bs₂ hlt) else none).isSome ↔ _
  split_ifs with h <;> simp [h]

/-- `PaperBlockSeq` is an adequate partial semigroup. -/
instance instIsAdequatePartialSemigroup : PartialSemigroup.IsAdequate PaperBlockSeq where
  sigma_nonempty H := by
    classical
    let m : ℕ+ := H.sup maxElem
    refine ⟨single {m + 1} (Finset.singleton_nonempty _),
      PartialSemigroup.mem_sigma_iff.mpr fun bs hbs ↦ ?_⟩
    rw [domainSet_iff, minElem_single, Finset.min'_singleton]
    exact lt_of_le_of_lt (Finset.le_sup (f := maxElem) hbs) (PNat.lt_add_right m 1)

/-- Exact characterization of $\delta \mathcal{I}$ (`line 337`): $q \in \delta \mathcal{I}$ iff
$\{ H \in \mathcal{I} \mid n < \min H_1 \} \in q$ for all $n \in \mathbb{N}_+$. -/
theorem mem_deltaSet_iff_forall_minElem_gt {q : Ultrafilter PaperBlockSeq} :
    q ∈ Hindman.deltaSet PaperBlockSeq ↔
      ∀ n : ℕ+, {bs : PaperBlockSeq | n < bs.minElem} ∈ q := by
  rw [Hindman.mem_deltaSet_iff]
  refine ⟨fun h n ↦ ?_, fun h bs ↦ ?_⟩
  · have heq : PartialSemigroup.phi (single {n} (Finset.singleton_nonempty n)) =
        {bs : PaperBlockSeq | n < bs.minElem} := by
      ext bs
      exact domainSet_iff.trans (by simp)
    exact heq ▸ h (single {n} (Finset.singleton_nonempty n))
  · have heq : PartialSemigroup.phi bs =
        {bs' : PaperBlockSeq | bs.maxElem < bs'.minElem} := by
      ext bs'; exact domainSet_iff
    exact heq ▸ h bs.maxElem

/-- Canonical embedding of `Hindman.BlockSeq` into `PaperBlockSeq` (since $\max H_j < \min H_{j+1}
\le \max H_{j+1}$). -/
def ofBlockSeq (bs : Hindman.BlockSeq) : PaperBlockSeq where
  blocks := bs.blocks
  blocks_ne_nil := bs.blocks_ne_nil
  mem_nonempty := bs.mem_nonempty
  chain_max_lt i hi := by
    have h0 := List.getElem_mem (Nat.lt_of_succ_lt hi)
    have h1 := List.getElem_mem hi
    have hmax1 := Finset.max'_mem _ (bs.mem_nonempty _ h0)
    have hmax2 := Finset.max'_mem _ (bs.mem_nonempty _ h1)
    exact bs.chain_lt i hi _ hmax1 _ hmax2

@[simp]
theorem blocks_ofBlockSeq (bs : Hindman.BlockSeq) : (ofBlockSeq bs).blocks = bs.blocks := rfl

end PaperBlockSeq

/-! ### 2. Ordered Block Evaluations and Lemma 3.1 -/

/-- Ordered block evaluation $x(m, a, H, f)$ on `PaperBlockSeq` (`lines 325–327`). -/
@[to_additive paperBlockSeqAddEval
  /-- Additive ordered block evaluation $x_+(m, a, H, f)$ on `PaperBlockSeq`. -/]
def paperBlockSeqEval {S : Type*} [Mul S] (bs : PaperBlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) : S :=
  Hindman.blockListEval bs.blocks bs.mem_nonempty a f

@[to_additive paperBlockSeqAddEval_def]
theorem paperBlockSeqEval_def {S : Type*} [Mul S] (bs : PaperBlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    paperBlockSeqEval bs a f = Hindman.blockListEval bs.blocks bs.mem_nonempty a f := rfl

@[to_additive paperBlockSeqAddEval_ofBlockSeq]
theorem paperBlockSeqEval_ofBlockSeq {S : Type*} [Mul S] (bs : Hindman.BlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    paperBlockSeqEval (PaperBlockSeq.ofBlockSeq bs) a f = Hindman.blockSeqEval bs a f := rfl

@[to_additive add_paperBlockSeqAddEval]
private lemma mul_paperBlockSeqEval {S : Type*} [Semigroup S] (s : S) (bs : PaperBlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    s * paperBlockSeqEval bs a f =
      paperBlockSeqEval bs (fun i ↦ if i = 0 then s * a 0 else a i) f := by
  rcases bs with ⟨blocks, hne, hmem, hchain⟩
  rcases blocks with _ | ⟨K, Ks⟩
  · exact absurd rfl hne
  · change s * Hindman.blockListEval (K :: Ks) hmem a f =
      Hindman.blockListEval (K :: Ks) hmem (fun i ↦ if i = 0 then s * a 0 else a i) f
    rw [Hindman.blockListEval_cons, Hindman.blockListEval_cons, ← mul_assoc, ← mul_assoc]
    rfl

@[to_additive paperBlockSeqAddEval_add]
private lemma paperBlockSeqEval_mul {S : Type*} [Semigroup S] (bs : PaperBlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) (s : S) :
    paperBlockSeqEval bs a f * s =
      paperBlockSeqEval bs (fun i ↦ if i.1 = bs.blocks.length then a i * s else a i) f := by
  have hrec : ∀ (l : List (Finset ℕ+)) (hmem : ∀ K ∈ l, K.Nonempty)
      (a : Fin (l.length + 1) → S),
      Hindman.blockListEval l hmem a f * s =
        Hindman.blockListEval l hmem (fun i ↦ if i.1 = l.length then a i * s else a i) f := by
    intro l
    induction l with
    | nil => intro hmem a; simp [Hindman.blockListEval_nil]
    | cons K Ks ih =>
      intro hmem a
      rw [Hindman.blockListEval_cons, Hindman.blockListEval_cons, mul_assoc]
      have h0 : ¬ ((0 : Fin ((K :: Ks).length + 1)).1 = (K :: Ks).length) := by simp
      rw [ite_eq_right h0]
      congr 1
      have hsucc : (fun i : Fin (Ks.length + 1) ↦
          if i.1 = Ks.length then a i.succ * s else a i.succ) =
        (fun i : Fin (Ks.length + 1) ↦
          if i.succ.1 = (K :: Ks).length then a i.succ * s else a i.succ) := by
        ext i; simp only [List.length_cons, Fin.val_succ, Nat.add_right_cancel_iff]
      rw [← hsucc]
      exact ih (fun L hL ↦ hmem L (by simp [hL])) (fun i ↦ a i.succ)
  exact hrec bs.blocks bs.mem_nonempty a

@[to_additive paperAddInterleave]
private def paperInterleave {S : Type*} [Mul S] (m n : ℕ)
    (a : Fin (m + 1) → S) (b : Fin (n + 1) → S) : Fin ((m + n) + 1) → S := fun i ↦
  if hlt : i.1 < m then a ⟨i.1, Nat.lt_succ_of_lt hlt⟩
  else if _ : i.1 = m then a ⟨m, Nat.lt_succ_self m⟩ * b 0
  else b ⟨i.1 - m, by omega⟩

@[to_additive paperBlockListAddEval_append]
private lemma paperBlockListEval_append {S : Type*} [Semigroup S]
    (bs₁ bs₂ : List (Finset ℕ+)) (h₁ : ∀ K ∈ bs₁, K.Nonempty) (h₂ : ∀ K ∈ bs₂, K.Nonempty)
    (h₁₂ : ∀ K ∈ bs₁ ++ bs₂, K.Nonempty)
    (a : Fin (bs₁.length + 1) → S) (b : Fin (bs₂.length + 1) → S) (f : ℕ+ → S) :
    Hindman.blockListEval bs₁ h₁ a f * Hindman.blockListEval bs₂ h₂ b f =
      Hindman.blockListEval (bs₁ ++ bs₂) h₁₂
        (fun i ↦ paperInterleave bs₁.length bs₂.length a b
          ⟨i.1, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ (List.length_append ▸ i.isLt))⟩)
        f := by
  induction bs₁ with
  | nil =>
    have hc : (fun i : Fin (([] ++ bs₂).length + 1) ↦
        paperInterleave [].length bs₂.length a b
          ⟨i.1, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ (List.length_append ▸ i.isLt))⟩) =
        (fun i ↦ if i = 0 then a 0 * b 0 else b i) := by
      ext i
      simp only [paperInterleave, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
        Fin.val_eq_zero_iff, Nat.sub_zero]
      split_ifs with h0
      · subst h0; rfl
      · rfl
    have hnil : Hindman.blockListEval [] h₁ a f = a 0 := rfl
    rw [hnil, hc]
    cases bs₂ with
    | nil => simp [Hindman.blockListEval_nil]
    | cons K Ks =>
      change a 0 * Hindman.blockListEval (K :: Ks) h₂ b f =
        Hindman.blockListEval (K :: Ks) h₁₂ (fun i ↦ if i = 0 then a 0 * b 0 else b i) f
      rw [Hindman.blockListEval_cons, Hindman.blockListEval_cons, ← mul_assoc, ← mul_assoc]
      rfl
  | cons K Ks ih =>
    change Hindman.blockListEval (K :: Ks) h₁ a f * Hindman.blockListEval bs₂ h₂ b f =
      Hindman.blockListEval (K :: (Ks ++ bs₂)) h₁₂
        (fun i ↦ paperInterleave (K :: Ks).length bs₂.length a b
          ⟨i.1, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ (List.length_append ▸ i.isLt))⟩)
        f
    have h0 : (paperInterleave (K :: Ks).length bs₂.length a b
        ⟨(0 : Fin ((K :: (Ks ++ bs₂)).length + 1)).1,
          Nat.lt_succ_iff.mpr (Nat.zero_le _)⟩) = a 0 := by
      simp [paperInterleave]
    rw [Hindman.blockListEval_cons, Hindman.blockListEval_cons, h0, mul_assoc]
    congr 1
    have ih' := ih (fun L hL ↦ h₁ L (by simp [hL]))
      (fun L hL ↦ h₁₂ L (by simp only [List.cons_append, List.mem_cons] at hL ⊢; exact Or.inr hL))
      (fun i ↦ a i.succ)
    refine ih'.trans ?_
    congr 1
    ext i
    simp only [paperInterleave, List.length_cons, Fin.val_succ, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]
    split_ifs with hlt heq
    · rfl
    · rfl
    · congr 1; apply Fin.ext; simp only [Nat.add_sub_add_right]

/-- Concatenation compatibility of `paperBlockSeqEval` in any semigroup, uniform in `f`. -/
@[to_additive paperBlockSeqAddEval_append
  /-- Concatenation compatibility of `paperBlockSeqAddEval` in any additive semigroup. -/]
theorem paperBlockSeqEval_append {S : Type*} [Semigroup S] (bs₁ bs₂ : PaperBlockSeq)
    (hlt : bs₁.maxElem < bs₂.minElem)
    (a : Fin (bs₁.blocks.length + 1) → S) (b : Fin (bs₂.blocks.length + 1) → S) :
    ∃ c : Fin ((bs₁.append bs₂ hlt).blocks.length + 1) → S,
      ∀ f : ℕ+ → S,
        paperBlockSeqEval bs₁ a f * paperBlockSeqEval bs₂ b f =
          paperBlockSeqEval (bs₁.append bs₂ hlt) c f :=
  ⟨fun i ↦ paperInterleave bs₁.blocks.length bs₂.blocks.length a b
      ⟨i.1, Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ
        (by simpa [PaperBlockSeq.blocks_append, List.length_append] using i.isLt))⟩,
    fun f ↦ paperBlockListEval_append bs₁.blocks bs₂.blocks bs₁.mem_nonempty bs₂.mem_nonempty
      (bs₁.append bs₂ hlt).mem_nonempty a b f⟩

/-- The set $\mathcal{B}(A, F, \cdot)$ (`line 345`): block sequences $H \in \mathcal{I}$ admitting a
coefficient tuple $a \in S^{|H|+1}$ such that $x(m, a, H, f) \in A$ for all $f \in F$. -/
@[to_additive paperBlockAddEvalSet
  /-- Additive block evaluation set $\mathcal{B}(A, F, +)$ on `PaperBlockSeq`. -/]
def paperBlockEvalSet {S : Type*} [Mul S] (A : Set S) (F : Finset (ℕ+ → S)) :
    Set PaperBlockSeq :=
  {bs : PaperBlockSeq |
    ∃ a : Fin (bs.blocks.length + 1) → S, ∀ f ∈ F, paperBlockSeqEval bs a f ∈ A}

@[to_additive mem_paperBlockAddEvalSet_iff]
theorem mem_paperBlockEvalSet_iff {S : Type*} [Mul S] {A : Set S} {F : Finset (ℕ+ → S)}
    {bs : PaperBlockSeq} :
    bs ∈ paperBlockEvalSet A F ↔
      ∃ a : Fin (bs.blocks.length + 1) → S, ∀ f ∈ F, paperBlockSeqEval bs a f ∈ A := Iff.rfl

private instance instPiIsRightTopologicalSemigroupPaper {ι : Type*} {Y : ι → Type*}
    [∀ i, Semigroup (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, IsRightTopologicalSemigroup (Y i)] :
    IsRightTopologicalSemigroup (∀ i, Y i) where
  continuous_mul_right y :=
    continuous_pi fun i ↦ (IsRightTopologicalSemigroup.continuous_mul_right (y i)).comp
      (continuous_apply i)

private lemma mem_topologicalCentre_pi_paper {ι S : Type*} [Semigroup S] (s : ι → S) :
    (fun i ↦ (pure (s i) : Ultrafilter S)) ∈ topologicalCentre (ι → Ultrafilter S) := by
  rw [mem_topologicalCentre_iff]
  exact continuous_pi fun i ↦
    (Ultrafilter.continuous_pure_mul (s i)).comp (continuous_apply i)

private lemma paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet_nonempty {S : Type*} [Semigroup S]
    {A : Set S} (hA : Set.IsPiecewiseSyndeticSet A) {F : Finset (ℕ+ → S)} (hF : F.Nonempty)
    {p : Ultrafilter PaperBlockSeq}
    (hp_idem : PartialSemigroup.pmul p p = some p) :
    paperBlockEvalSet A F ∈ p := by
  classical
  have hS_ne : Nonempty S :=
    let ⟨s, _⟩ := (Set.isPiecewiseSyndeticSet_iff.mp hA).choose_spec.2 ∅
    ⟨s⟩
  have hF_ne : Nonempty ↥F := hF.to_subtype
  let Y := ↥F → Ultrafilter S
  let D : Set Y := Set.range fun s : S ↦ fun _ : ↥F ↦ (pure s : Ultrafilter S)
  let J : Set PaperBlockSeq → Set Y := fun U ↦
    {y : Y | ∃ bs ∈ U, ∃ a : Fin (bs.blocks.length + 1) → S,
      ∀ f : ↥F, y f = pure (paperBlockSeqEval bs a f.1)}
  let Ip : Set Y := ⋂ U : {U : Set PaperBlockSeq // U ∈ p}, closure (J U.1)
  let Ep : Set Y := closure D ∪ Ip
  have hIp_closed : IsClosed Ip := isClosed_iInter fun _ ↦ isClosed_closure
  have hEp_closed : IsClosed Ep := isClosed_closure.union hIp_closed
  have hU_ne : Nonempty {U : Set PaperBlockSeq // U ∈ p} := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
  have hIp_ne : Ip.Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun U : {U : Set PaperBlockSeq // U ∈ p} ↦ closure (J U.1)) ?_ ?_
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
    · intro U₁ U₂
      refine ⟨⟨U₁.1 ∩ U₂.1, Filter.inter_mem U₁.2 U₂.2⟩,
        closure_mono fun y ⟨bs, hbs, a, hy⟩ ↦ ⟨bs, hbs.1, a, hy⟩,
        closure_mono fun y ⟨bs, hbs, a, hy⟩ ↦ ⟨bs, hbs.2, a, hy⟩⟩
    · intro U
      obtain ⟨bs, hbs⟩ := Ultrafilter.nonempty_of_mem U.2
      let s₀ : S := Classical.arbitrary S
      exact ⟨fun f ↦ pure (paperBlockSeqEval bs (fun _ ↦ s₀) f.1),
        subset_closure ⟨bs, hbs, fun _ ↦ s₀, fun _ ↦ rfl⟩⟩
  have hD_mul_D : ∀ x ∈ closure D, ∀ y ∈ closure D, x * y ∈ closure D := by
    have hD_left : ∀ s : S, ∀ y ∈ closure D,
        (fun _ : ↥F ↦ (pure s : Ultrafilter S)) * y ∈ closure D := fun s y hy ↦
      ((isClosed_closure.preimage (mem_topologicalCentre_iff.mp
          (mem_topologicalCentre_pi_paper fun _ ↦ s))).closure_subset_iff.mpr <| by
        rintro _ ⟨t, rfl⟩
        exact subset_closure ⟨s * t, funext fun _ ↦ (Ultrafilter.pure_mul_pure s t).symm⟩) hy
    intro x hx y hy
    exact ((isClosed_closure.preimage
        (IsRightTopologicalSemigroup.continuous_mul_right y)).closure_subset_iff.mpr <| by
      rintro _ ⟨s, rfl⟩; exact hD_left s y hy) hx
  have hD_mul_Ip : ∀ x ∈ closure D, ∀ y ∈ Ip, x * y ∈ Ip := by
    have hD_left : ∀ s : S, ∀ y ∈ Ip,
        (fun _ : ↥F ↦ (pure s : Ultrafilter S)) * y ∈ Ip := fun s y hy ↦
      Set.mem_iInter.mpr fun U ↦
        ((isClosed_closure.preimage (mem_topologicalCentre_iff.mp
            (mem_topologicalCentre_pi_paper fun _ ↦ s))).closure_subset_iff.mpr <| by
          rintro u ⟨bs, hbs, a, hu⟩
          refine subset_closure ⟨bs, hbs, fun i ↦ if i = 0 then s * a 0 else a i, fun f ↦ ?_⟩
          change (pure s : Ultrafilter S) * u f = _
          rw [hu f, Ultrafilter.pure_mul_pure, mul_paperBlockSeqEval]) (Set.mem_iInter.mp hy U)
    intro x hx y hy
    exact ((hIp_closed.preimage
        (IsRightTopologicalSemigroup.continuous_mul_right y)).closure_subset_iff.mpr <| by
      rintro _ ⟨s, rfl⟩; exact hD_left s y hy) hx
  have hIp_mul_D : ∀ y ∈ Ip, ∀ x ∈ closure D, y * x ∈ Ip := by
    intro y hy x hx
    refine Set.mem_iInter.mpr fun U ↦ mem_closure_iff.mpr fun O hOo hOyx ↦ ?_
    obtain ⟨O₁, hO₁sub, hO₁o, hO₁y⟩ := mem_nhds_iff.mp
      ((hOo.preimage (IsRightTopologicalSemigroup.continuous_mul_right x)).mem_nhds hOyx)
    obtain ⟨u, huO₁, bs, hbsU, a, hu⟩ :=
      mem_closure_iff.mp (Set.mem_iInter.mp hy U) O₁ hO₁o hO₁y
    have hu_eq : u = fun f : ↥F ↦ (pure (paperBlockSeqEval bs a f.1) : Ultrafilter S) :=
      funext hu
    have hcont_u : Continuous (u * ·) := by
      have hc := mem_topologicalCentre_iff.mp
        (mem_topologicalCentre_pi_paper fun f : ↥F ↦ paperBlockSeqEval bs a f.1)
      simpa [← hu_eq] using hc
    obtain ⟨O₂, hO₂sub, hO₂o, hO₂x⟩ :=
      mem_nhds_iff.mp ((hOo.preimage hcont_u).mem_nhds (hO₁sub huO₁))
    obtain ⟨d, hdO₂, s, rfl⟩ := mem_closure_iff.mp hx O₂ hO₂o hO₂x
    refine ⟨u * (fun _ ↦ pure s), hO₂sub hdO₂, bs, hbsU,
      fun i ↦ if i.1 = bs.blocks.length then a i * s else a i, fun f ↦ ?_⟩
    change u f * pure s = _
    rw [hu f, Ultrafilter.pure_mul_pure, paperBlockSeqEval_mul]
  have hIp_mul_Ip : ∀ y ∈ Ip, ∀ z ∈ Ip, y * z ∈ Ip := by
    intro y hy z hz
    refine Set.mem_iInter.mpr fun U ↦ mem_closure_iff.mpr fun O hOo hOyz ↦ ?_
    let Ustar : Set PaperBlockSeq := {bs ∈ U.1 | PartialSemigroup.leftPreimage bs U.1 ∈ p}
    have hUstar_mem : Ustar ∈ p := Filter.inter_mem U.2
      ((UltrafilterPartialSemigroup.mem_of_pmul_eq_some hp_idem).mp U.2)
    obtain ⟨O₁, hO₁sub, hO₁o, hO₁y⟩ := mem_nhds_iff.mp
      ((hOo.preimage (IsRightTopologicalSemigroup.continuous_mul_right z)).mem_nhds hOyz)
    obtain ⟨u, huO₁, bs₁, hbs₁, a, hu⟩ :=
      mem_closure_iff.mp (Set.mem_iInter.mp hy ⟨Ustar, hUstar_mem⟩) O₁ hO₁o hO₁y
    have hu_eq : u = fun f : ↥F ↦ (pure (paperBlockSeqEval bs₁ a f.1) : Ultrafilter S) :=
      funext hu
    have hcont_u : Continuous (u * ·) := by
      have hc := mem_topologicalCentre_iff.mp
        (mem_topologicalCentre_pi_paper fun f : ↥F ↦ paperBlockSeqEval bs₁ a f.1)
      simpa [← hu_eq] using hc
    obtain ⟨v, hvO₂, bs₂, hbs₂, b, hv⟩ := mem_closure_iff.mp
      (Set.mem_iInter.mp hz ⟨_, hbs₁.2⟩) _ (hOo.preimage hcont_u) (hO₁sub huO₁)
    obtain ⟨r, hrU, hmul⟩ := PartialSemigroup.mem_leftPreimage_iff_exists.mp hbs₂
    obtain ⟨hlt, rfl⟩ := PaperBlockSeq.partialMul_eq_some_iff.mp hmul
    obtain ⟨c, hc⟩ := paperBlockSeqEval_append bs₁ bs₂ hlt a b
    refine ⟨u * v, hvO₂, bs₁.append bs₂ hlt, hrU, c, fun f ↦ ?_⟩
    change u f * v f = _
    rw [hu f, hv f, Ultrafilter.pure_mul_pure, hc f.1]
  have hEp_mul : ∀ x ∈ Ep, ∀ y ∈ Ep, x * y ∈ Ep := by
    rintro x (hx | hx) y (hy | hy)
    · exact Or.inl (hD_mul_D x hx y hy)
    · exact Or.inr (hD_mul_Ip x hx y hy)
    · exact Or.inr (hIp_mul_D x hx y hy)
    · exact Or.inr (hIp_mul_Ip x hx y hy)
  let Esub : Subsemigroup Y := ⟨Ep, fun hx hy ↦ hEp_mul _ hx _ hy⟩
  have _ : CompactSpace Esub := isCompact_iff_compactSpace.mp hEp_closed.isCompact
  have _ : IsRightTopologicalSemigroup Esub :=
    ⟨fun y ↦ Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((IsRightTopologicalSemigroup.continuous_mul_right y.1).comp continuous_subtype_val)⟩
  let Isub : Set Esub := Subtype.val ⁻¹' Ip
  have hIsub_ne : Isub.Nonempty := let ⟨y, hy⟩ := hIp_ne; ⟨⟨y, Or.inr hy⟩, hy⟩
  have hIsub_ideal : Semigroup.IsTwoSidedIdeal Isub :=
    ⟨fun x y hy ↦ x.2.elim (fun hx ↦ hD_mul_Ip x.1 hx y.1 hy) (fun hx ↦ hIp_mul_Ip x.1 hx y.1 hy),
     fun y x hy ↦ x.2.elim (fun hx ↦ hIp_mul_D y.1 hy x.1 hx) (fun hx ↦ hIp_mul_Ip y.1 hy x.1 hx)⟩
  obtain ⟨q, hqK, hqA⟩ := Set.isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hA
  obtain ⟨L, hL, hqL⟩ := Semigroup.mem_minimalIdeal_iff.mp hqK
  obtain ⟨e, heL, he_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hL
  have he_min : Semigroup.IsMinimalIdempotentElem e :=
    Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hL heL he_idem
  obtain ⟨t, htq⟩ := Semigroup.mem_principalLeftIdeal_iff.mp
    ((Semigroup.principalLeftIdeal_eq_of_isMinimalLeftIdeal hL heL).symm ▸ hqL)
  let diag : Ultrafilter S → Y := fun r _ ↦ r
  have hdiag_mem : ∀ r : Ultrafilter S, diag r ∈ closure D := fun r ↦
    ((isClosed_closure.preimage (continuous_pi fun _ ↦ continuous_id)).closure_subset_iff.mpr <| by
      rintro _ ⟨s, rfl⟩; exact subset_closure ⟨s, rfl⟩)
      (denseRange_pure.closure_eq ▸ Set.mem_univ r)
  have he_idem_E : IsIdempotentElem (⟨diag e, Or.inl (hdiag_mem e)⟩ : Esub) :=
    Subtype.ext (funext fun _ ↦ he_idem.eq)
  obtain ⟨m, hm_min, hm_le⟩ := Semigroup.exists_isMinimalIdempotentElem_idempotentLE he_idem_E
  have hm_I : m ∈ Isub := Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal hIsub_ideal hIsub_ne
    (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hm_min).1
  have hm_eq : m = ⟨diag e, Or.inl (hdiag_mem e)⟩ := Subtype.ext <| funext fun f ↦
    he_min.eq_of_idempotentLE (congrFun (congrArg Subtype.val hm_min.isIdempotentElem.eq) f)
      ⟨congrFun (congrArg Subtype.val hm_le.mul_right) f,
        congrFun (congrArg Subtype.val hm_le.mul_left) f⟩
  have hdiag_q_Ip : diag q ∈ Ip := by
    have hmul : diag t * diag e = diag q := funext fun _ ↦ htq
    rw [← hmul]
    exact hD_mul_Ip (diag t) (hdiag_mem t) (diag e) (by
      have hm_eq' : m.1 = diag e := congrArg Subtype.val hm_eq
      exact hm_eq' ▸ hm_I)
  let O : Set Y := {y : Y | ∀ f : ↥F, A ∈ y f}
  have hOo : IsOpen O := by
    have hOeq : O = ⋂ f : ↥F, (fun y : Y ↦ y f) ⁻¹' {r : Ultrafilter S | A ∈ r} := by
      ext y; simp [O]
    rw [hOeq]
    exact isOpen_iInter_of_finite fun f ↦ (ultrafilter_isOpen_basic A).preimage (continuous_apply f)
  by_contra hnot
  obtain ⟨u, huO, bs, hbs, a, hu⟩ := mem_closure_iff.mp
    (Set.mem_iInter.mp hdiag_q_Ip ⟨_, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩) O hOo fun _ ↦ hqA
  exact hbs ⟨a, fun f hf ↦ by have h := huO ⟨f, hf⟩; rwa [hu ⟨f, hf⟩, Ultrafilter.mem_pure] at h⟩

/-- **Lemma 3.1 (`\label{lem:key}`, multiplicative)**: for any piecewise syndetic subset `A ⊆ S`
of a semigroup `S`, any finite set `F ⊆ (ℕ+ → S)`, and any idempotent
`p : Ultrafilter PaperBlockSeq` with `PartialSemigroup.pmul p p = some p` (in particular any
idempotent in `δ(PaperBlockSeq)`), we have `paperBlockEvalSet A F ∈ p`. -/
theorem paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet {S : Type*} [Semigroup S]
    {A : Set S} (hA : Set.IsPiecewiseSyndeticSet A) (F : Finset (ℕ+ → S))
    {p : Ultrafilter PaperBlockSeq} (hp_idem : PartialSemigroup.pmul p p = some p) :
    paperBlockEvalSet A F ∈ p := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · obtain ⟨s, _⟩ := (Set.isPiecewiseSyndeticSet_iff.mp hA).choose_spec.2 ∅
    have huniv : paperBlockEvalSet A (∅ : Finset (ℕ+ → S)) = Set.univ := by
      ext bs
      simp only [mem_paperBlockEvalSet_iff, Set.mem_univ, iff_true]
      exact ⟨fun _ ↦ s, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    rw [huniv]
    exact Filter.univ_mem
  · exact paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet_nonempty hA hF hp_idem

private lemma isPiecewiseSyndeticSet_mul_of_add {S : Type*} [AddSemigroup S] {A : Set S}
    (hA : Set.IsAddPiecewiseSyndeticSet A) :
    Set.IsPiecewiseSyndeticSet (Multiplicative.toAdd ⁻¹' A) := by
  classical
  rw [Set.isPiecewiseSyndeticSet_iff]
  obtain ⟨G, hGne, hT⟩ := Set.isAddPiecewiseSyndeticSet_iff.mp hA
  refine ⟨G.image Multiplicative.ofAdd, hGne.image _, ?_⟩
  rw [Set.isThickSet_iff]
  intro H
  obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hT (H.image Multiplicative.toAdd)
  refine ⟨Multiplicative.ofAdd s, fun t htH ↦ ?_⟩
  obtain ⟨g, hgG, hgs⟩ := Set.mem_iUnion₂.mp (hs t.toAdd (Finset.mem_image_of_mem _ htH))
  rw [Set.mem_leftAddPreimageSet_iff] at hgs
  exact Set.mem_iUnion₂.mpr ⟨Multiplicative.ofAdd g, Finset.mem_image_of_mem _ hgG,
    Set.mem_leftPreimageSet_iff.mpr hgs⟩

private lemma sortedAddSemigroupSum_eq_toAdd_sortedSemigroupProd {S ι : Type*} [AddSemigroup S]
    [LinearOrder ι] (K : Finset ι) (hK : K.Nonempty) (f : ι → S) :
    Finset.sortedAddSemigroupSum K hK f =
      Multiplicative.toAdd (Finset.sortedSemigroupProd K hK (Multiplicative.ofAdd ∘ f)) := by
  classical
  have hrec : ∀ n : ℕ, ∀ K : Finset ι, K.card = n → (hK : K.Nonempty) →
      Finset.sortedAddSemigroupSum K hK f =
        Multiplicative.toAdd (Finset.sortedSemigroupProd K hK (Multiplicative.ofAdd ∘ f)) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hK
      rcases eq_or_ne K.card 1 with h1 | hne1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.sortedAddSemigroupSum_singleton, Finset.sortedSemigroupProd_singleton]; rfl
      · let x := K.min' hK; let K' := K.erase x
        have hx : x ∈ K := Finset.min'_mem K hK
        have hK'_ne : K'.Nonempty := by
          by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
          exact hne1 (by rw [← Finset.insert_erase hx]; change (insert x K').card = 1; simp [hmt])
        have hlt : ∀ a ∈ ({x} : Finset ι), ∀ b ∈ K', a < b := fun a ha b hb ↦ by
          rw [Finset.mem_singleton] at ha; subst ha
          exact lt_of_le_of_ne (Finset.min'_le K b (Finset.erase_subset _ _ hb))
            (Finset.ne_of_mem_erase hb).symm
        have hU : ({x} : Finset ι) ∪ K' = K := by
          ext y; simp only [K', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hx) (fun h ↦ h.2), fun hy ↦ ?_⟩
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hyx, hy⟩
        have hsum := Finset.sortedAddSemigroupSum_union_of_lt (Finset.singleton_nonempty x)
          hK'_ne hlt f
        have hprod := Finset.sortedSemigroupProd_union_of_lt (Finset.singleton_nonempty x)
          hK'_ne hlt (Multiplicative.ofAdd ∘ f)
        simp only [hU, Finset.sortedAddSemigroupSum_singleton,
          Finset.sortedSemigroupProd_singleton] at hsum hprod
        rw [hsum, hprod, toAdd_mul, ih _ (hcard ▸ Finset.card_erase_lt_of_mem hx) _ rfl hK'_ne]
        rfl
  exact hrec K.card K rfl hK

private lemma paperBlockSeqAddEval_eq_toAdd {S : Type*} [AddSemigroup S] (bs : PaperBlockSeq)
    (a : Fin (bs.blocks.length + 1) → S) (f : ℕ+ → S) :
    paperBlockSeqAddEval bs a f =
      Multiplicative.toAdd
        (paperBlockSeqEval bs (Multiplicative.ofAdd ∘ a) (Multiplicative.ofAdd ∘ f)) := by
  have hlist : ∀ (l : List (Finset ℕ+)) (hmem : ∀ K ∈ l, K.Nonempty)
      (a : Fin (l.length + 1) → S),
      Hindman.blockListAddEval l hmem a f =
        Multiplicative.toAdd (Hindman.blockListEval l hmem (Multiplicative.ofAdd ∘ a)
          (Multiplicative.ofAdd ∘ f)) := by
    intro l
    induction l with
    | nil => intro hmem a; rfl
    | cons K Ks ih =>
      intro hmem a
      rw [Hindman.blockListAddEval_cons, Hindman.blockListEval_cons, toAdd_mul, toAdd_mul,
        sortedAddSemigroupSum_eq_toAdd_sortedSemigroupProd]
      congr 1
  exact hlist bs.blocks bs.mem_nonempty a

/-- **Lemma 3.1 (`\label{lem:key}`, additive)**: for any additively piecewise syndetic subset
`A ⊆ S` of an additive semigroup `S`, any finite set `F ⊆ (ℕ+ → S)`, and any idempotent
`p : Ultrafilter PaperBlockSeq` with `PartialSemigroup.pmul p p = some p` (in particular
any idempotent in `δ(PaperBlockSeq)`), we have `paperBlockAddEvalSet A F ∈ p`. -/
theorem paperBlockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet {S : Type*} [AddSemigroup S]
    {A : Set S} (hA : Set.IsAddPiecewiseSyndeticSet A) (F : Finset (ℕ+ → S))
    {p : Ultrafilter PaperBlockSeq} (hp_idem : PartialSemigroup.pmul p p = some p) :
    paperBlockAddEvalSet A F ∈ p := by
  classical
  have hAm := isPiecewiseSyndeticSet_mul_of_add hA
  have hmem := paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet hAm
    (F.image fun f ↦ Multiplicative.ofAdd ∘ f) hp_idem
  refine Filter.mem_of_superset hmem fun bs ⟨a, ha⟩ ↦ ⟨Multiplicative.toAdd ∘ a, fun f hf ↦ ?_⟩
  have hfa := ha (Multiplicative.ofAdd ∘ f) (Finset.mem_image_of_mem _ hf)
  have ha' : Multiplicative.ofAdd ∘ (Multiplicative.toAdd ∘ a) = a := rfl
  rw [paperBlockSeqAddEval_eq_toAdd, ha']
  exact hfa

end PaperBlockSequences

end Papers.arxiv_2506_00369
