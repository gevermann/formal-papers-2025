module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.SetPartitionsGF
public import PaperLib.Combinatorics.Enumerative.RestrictedGrowthSections
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Combinatorial Proof of Corollary 4.2 for Set Partitions

This module formalizes the combinatorial proof of Corollary 4.2 from Section 6
of `main.tex` (`arXiv:2504.03013`, lines 676–681): enumerating
occurrences of $a(a+s)$ across $k$-block set partitions of $[n]$ by splitting marked occurrences
$\mathcal{P}_{n,k}^*$ into initial and non-initial occurrences and establishing explicit
block-section bijections for each part.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open Combinatorics.RestrictedGrowthSeq

/-! ## Helper lemmas on `BlockSections` -/

private noncomputable local instance instFintypeBlockSections (n k : ℕ) :
    Fintype (BlockSections n k) :=
  Fintype.ofEquiv _ (blockSectionsEquiv n k)

private theorem sum_update_add_one {k : ℕ} (len : Fin k → ℕ) (j₀ : Fin k) (v : ℕ) :
    ∑ j : Fin k, (Function.update len j₀ v j + 1) + len j₀ =
      (∑ j : Fin k, (len j + 1)) + v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ (fun j ↦ len j + 1) (Finset.mem_univ j₀)]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, (Function.update len j₀ v j + 1) =
      ∑ j ∈ Finset.univ.erase j₀, (len j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  omega

private theorem len_le_sub_of_blockSections {n k : ℕ} (B : BlockSections n k) (j₀ : Fin k) :
    B.1.1 j₀ + k ≤ n := by
  have hsum := B.1.2
  have hle : ∑ j : Fin k, (if j = j₀ then B.1.1 j₀ + 1 else 1) ≤ ∑ j : Fin k, (B.1.1 j + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with h
    · subst h; exact le_rfl
    · omega
  have hval : ∑ j : Fin k, (if j = j₀ then B.1.1 j₀ + 1 else 1) = B.1.1 j₀ + k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, (if j = j₀ then B.1.1 j₀ + 1 else 1) =
        ∑ _j ∈ Finset.univ.erase j₀, 1 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, smul_eq_mul, mul_one]
    have hk : 0 < k := Fin.pos j₀
    omega
  omega

private def updateTail {k : ℕ} {len : Fin k → ℕ}
    (tail : ∀ j : Fin k, Fin (len j) → Fin (j.1 + 1))
    (j₀ : Fin k) (v : ℕ) (f : Fin v → Fin (j₀.1 + 1)) :
    ∀ j : Fin k, Fin (Function.update len j₀ v j) → Fin (j.1 + 1) :=
  fun j t ↦
    if h : j = j₀ then
      h ▸ f (Fin.cast (by rw [h, Function.update_self]) t)
    else
      tail j (Fin.cast (by rw [Function.update_of_ne h]) t)

private def setSection {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) : BlockSections m k :=
  ⟨⟨Function.update B.1.1 j₀ v, by
      have h := sum_update_add_one B.1.1 j₀ v
      have hB := B.1.2
      omega⟩,
    updateTail B.2 j₀ v f⟩

private theorem setSection_len_self {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) :
    (setSection B j₀ v f hm).1.1 j₀ = v := by
  simp [setSection]

private theorem setSection_len_ne {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) {j : Fin k} (hj : j ≠ j₀) :
    (setSection B j₀ v f hm).1.1 j = B.1.1 j := by
  simp [setSection, hj]

private theorem setSection_tail_self {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀)
    (t : Fin ((setSection B j₀ v f hm).1.1 j₀)) :
    (setSection B j₀ v f hm).2 j₀ t =
      f ⟨t.1, lt_of_lt_of_eq t.2 (setSection_len_self B j₀ v f hm)⟩ := by
  change updateTail B.2 j₀ v f j₀ t = _
  simp [updateTail]
  rfl

private theorem setSection_tail_ne {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) {j : Fin k} (hj : j ≠ j₀)
    (t : Fin ((setSection B j₀ v f hm).1.1 j)) :
    (setSection B j₀ v f hm).2 j t =
      B.2 j ⟨t.1, lt_of_lt_of_eq t.2 (setSection_len_ne B j₀ v f hm hj)⟩ := by
  change updateTail B.2 j₀ v f j t = _
  simp [updateTail, hj]
  rfl

private theorem blockSections_ext {n k : ℕ}
    {B₁ B₂ : BlockSections n k}
    (hlen : ∀ j : Fin k, B₁.1.1 j = B₂.1.1 j)
    (htail : ∀ (j : Fin k) (t : Fin (B₁.1.1 j)),
      B₁.2 j t = B₂.2 j ⟨t.1, lt_of_lt_of_eq t.2 (hlen j)⟩) : B₁ = B₂ := by
  rcases B₁ with ⟨⟨len₁, hsum₁⟩, tail₁⟩
  rcases B₂ with ⟨⟨len₂, hsum₂⟩, tail₂⟩
  have hlen_eq : len₁ = len₂ := funext hlen
  subst hlen_eq
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j t
  exact htail j t

private theorem setSection_setSection_eq {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k)
    (v : ℕ) (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀)
    (v' : ℕ) (g : Fin v' → Fin (j₀.1 + 1))
    (hm' : m + v' = n + (setSection B j₀ v f hm).1.1 j₀)
    (hv : v' = B.1.1 j₀)
    (hg : ∀ t : Fin (B.1.1 j₀), g ⟨t.1, lt_of_lt_of_eq t.2 hv.symm⟩ = B.2 j₀ t) :
    setSection (setSection B j₀ v f hm) j₀ v' g hm' = B := by
  refine blockSections_ext ?_ ?_
  · intro j
    by_cases hj : j = j₀
    · subst hj; rw [setSection_len_self, hv]
    · rw [setSection_len_ne _ _ _ _ _ hj, setSection_len_ne _ _ _ _ _ hj]
  · intro j t
    by_cases hj : j = j₀
    · subst hj
      rw [setSection_tail_self]
      have ht : t.1 < B.1.1 j :=
        lt_of_lt_of_eq t.2 ((setSection_len_self _ _ _ _ _).trans hv)
      exact hg ⟨t.1, ht⟩
    · rw [setSection_tail_ne _ _ _ _ _ hj, setSection_tail_ne _ _ _ _ _ hj]

/-! ## Marked occurrences $\mathcal{P}_{n,k}^*$ and initial/non-initial decomposition -/

/-- The set $\mathcal{P}_{n,k}^*$ of $k$-block restricted growth sequences of length `n` with a
single marked occurrence of $a(a+s)$ at positions `(i, i + 1)`. -/
abbrev MarkedPartitionAsc (n k s : ℕ) :=
  { p : Combinatorics.RestrictedGrowthSeq n × Fin (n - 1) //
    p.1.numBlocks = k ∧
      p.1 ⟨p.2.1 + 1, by omega⟩ = p.1 ⟨p.2.1, by omega⟩ + s }

/-- Predicate stating that position `i` is the first occurrence (initial letter) of its block in
a restricted growth sequence `r`. -/
def IsInitialPos {n : ℕ} (r : Combinatorics.RestrictedGrowthSeq n) (i : Fin n) : Prop :=
  ∃ j : Fin r.numBlocks, r.firstPos j = i

theorem isInitialPos_def {n : ℕ} (r : Combinatorics.RestrictedGrowthSeq n) (i : Fin n) :
    IsInitialPos r i ↔ ∃ j : Fin r.numBlocks, r.firstPos j = i :=
  Iff.rfl

instance instDecidableIsInitialPos {n : ℕ} (r : Combinatorics.RestrictedGrowthSeq n) (i : Fin n) :
    Decidable (IsInitialPos r i) :=
  decidable_of_iff (∃ j : Fin r.numBlocks, r.firstPos j = i) (isInitialPos_def r i).symm

/-- Marked occurrences in $\mathcal{P}_{n,k}^*$ whose second letter is initial. -/
abbrev MarkedPartitionAscInit (n k s : ℕ) :=
  { p : MarkedPartitionAsc n k s // IsInitialPos p.1.1 ⟨p.1.2.1 + 1, by omega⟩ }

/-- Marked occurrences in $\mathcal{P}_{n,k}^*$ whose second letter is non-initial. -/
abbrev MarkedPartitionAscNonInit (n k s : ℕ) :=
  { p : MarkedPartitionAsc n k s // ¬ IsInitialPos p.1.1 ⟨p.1.2.1 + 1, by omega⟩ }

/-- Total number of $a(a+s)$ occurrences in $\mathcal{P}_{n,k}$ equals $|\mathcal{P}_{n,k}^*|$. -/
theorem totalPartitionAscDiff_eq_card_marked (n k s : ℕ) :
    totalPartitionAscDiff n k s = Fintype.card (MarkedPartitionAsc n k s) := by
  rw [totalPartitionAscDiff_def]
  have hrgf :
      (∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k),
        partitionAscDiffCount s P) =
      ∑ r ∈ Finset.univ.filter (fun r : Combinatorics.RestrictedGrowthSeq n ↦ r.numBlocks = k),
        rgfAscDiffCount s r := by
    refine Finset.sum_bij (fun P _ ↦ Finpartition.equivRestrictedGrowthSeq n P)
      (fun P hP ↦ ?_)
      (fun _ _ _ _ h ↦ (Finpartition.equivRestrictedGrowthSeq n).injective h)
      (fun r hr ↦ ⟨(Finpartition.equivRestrictedGrowthSeq n).symm r, ?_,
        (Finpartition.equivRestrictedGrowthSeq n).apply_symm_apply r⟩)
      (fun P _ ↦ partitionAscDiffCount_def s P)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finpartition.numBlocks_equivRestrictedGrowthSeq] at hP ⊢
      exact hP
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [← Finpartition.numBlocks_equivRestrictedGrowthSeq,
        (Finpartition.equivRestrictedGrowthSeq n).apply_symm_apply]
      exact hr
  rw [hrgf, Fintype.card_subtype]
  have hcard :
      (Finset.univ.filter fun p : Combinatorics.RestrictedGrowthSeq n × Fin (n - 1) ↦
        p.1.numBlocks = k ∧
          p.1 ⟨p.2.1 + 1, by omega⟩ = p.1 ⟨p.2.1, by omega⟩ + s).card =
      ∑ r ∈ Finset.univ.filter (fun r : Combinatorics.RestrictedGrowthSeq n ↦ r.numBlocks = k),
        (Finset.univ.filter fun i : Fin (n - 1) ↦
          r ⟨i.1 + 1, by omega⟩ = r ⟨i.1, by omega⟩ + s).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hr]
    · simp [hr]
  rw [hcard]
  refine Finset.sum_congr rfl fun r _ ↦ rgfAscDiffCount_def s r

/-- Splitting $\mathcal{P}_{n,k}^*$ into initial and non-initial marked occurrences. -/
theorem card_markedPartitionAsc_eq_add (n k s : ℕ) :
    Fintype.card (MarkedPartitionAsc n k s) =
      Fintype.card (MarkedPartitionAscInit n k s) +
        Fintype.card (MarkedPartitionAscNonInit n k s) := by
  conv_rhs =>
    rw [Fintype.card_subtype, Fintype.card_subtype,
      Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-! ## Section-level models of initial and non-initial marked occurrences -/

private abbrev BSInit (n k s : ℕ) :=
  { p : BlockSections n k × Fin (k - s) //
    ∃ hlen : 0 < p.1.1.1 ⟨p.2.1 + s - 1, by have := p.2.isLt; omega⟩,
      (p.1.2 ⟨p.2.1 + s - 1, by have := p.2.isLt; omega⟩
        ⟨p.1.1.1 ⟨p.2.1 + s - 1, by have := p.2.isLt; omega⟩ - 1, by omega⟩).1 = p.2.1 }

/-- Section-level representation of non-initial marked occurrences of $a(a+s)$ in
`BlockSections`: a section decomposition `B`, section index `j`, and tail index `u` with
`tail j (u + 1) = tail j u + s`. -/
abbrev BlockSectionNonInitAsc (n k s : ℕ) :=
  { p : Σ (B : BlockSections n k) (j : Fin k), Fin (B.1.1 j) //
    ∃ hu : p.2.2.1 + 1 < p.1.1.1 p.2.1,
      (p.1.2 p.2.1 ⟨p.2.2.1 + 1, hu⟩).1 = (p.1.2 p.2.1 p.2.2).1 + s }

private theorem bs_tail_val_congr {n k : ℕ} {B₁ B₂ : BlockSections n k} (hB : B₁ = B₂)
    (j : Fin k) {u₁ : Fin (B₁.1.1 j)} {u₂ : Fin (B₂.1.1 j)} (hu : u₁.1 = u₂.1) :
    (B₁.2 j u₁).1 = (B₂.2 j u₂).1 := by
  subst hB
  exact congrArg Fin.val (congrArg (B₁.2 j) (Fin.ext hu))

private noncomputable def markedInitToBS {n k s : ℕ} (hs : 2 ≤ s)
    (p : MarkedPartitionAscInit n k s) : BSInit n k s :=
  let r : { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k } := ⟨p.1.1.1, p.1.2.1⟩
  let hi : p.1.1.2.1 + 1 < n := by have := p.1.1.2.isLt; omega
  let i : Fin n := ⟨p.1.1.2.1, Nat.lt_of_succ_lt hi⟩
  let q := r.1.sectionPosEquiv.symm i
  have hq_pos : r.1.sectionPosEquiv q = i := r.1.sectionPosEquiv.apply_symm_apply i
  have hfirst : ∃ j : Fin r.1.numBlocks, r.1.firstPos j = ⟨i.1 + 1, hi⟩ := p.2
  have hq_end : q.2.1 = r.1.sectionLen q.1 := (r.1.isFirstPos_succ_iff hi).1 hfirst
  have hq_next := r.1.eq_firstPos_succ_of_isFirstPos (i := i) hi hfirst
  have hq_lt : q.1.1 + 1 < k := by
    have hnb : r.1.numBlocks = k := r.2
    have h : q.1.1 + 1 < r.1.numBlocks := hq_next.choose
    omega
  have hseq_succ : r.1 ⟨i.1 + 1, hi⟩ = q.1.1 + 1 := hq_next.choose_spec.2.2
  have hseq_eq : r.1 i + s = q.1.1 + 1 := by
    have h := p.1.2.2
    change p.1.1.1 ⟨i.1 + 1, hi⟩ = p.1.1.1 i + s at h
    dsimp only [r] at h hseq_succ ⊢
    omega
  have hlen_pos : 0 < r.1.sectionLen q.1 := by
    by_contra h0
    have h0' : r.1.sectionLen q.1 = 0 := by omega
    have hq2 : q.2 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hseq_i : r.1 i = q.1.1 := by
      rw [← hq_pos, show q = ⟨q.1, 0⟩ from Sigma.ext rfl (heq_of_eq hq2),
        r.1.apply_sectionPosEquiv_zero]
    omega
  have hs_le : s ≤ q.1.1 + 1 := by omega
  let x : Fin (k - s) := ⟨q.1.1 + 1 - s, by omega⟩
  have hx_val : x.1 = q.1.1 + 1 - s := rfl
  let B := blockSectionsEquiv n k r
  ⟨(B, x), by
    have hx_lt : x.1 + s - 1 < k := by rw [hx_val]; omega
    have hj_val : x.1 + s - 1 = q.1.1 := by rw [hx_val]; omega
    have hj_eq : (⟨x.1 + s - 1, hx_lt⟩ : Fin k) = Fin.cast r.2 q.1 :=
      Fin.ext (by simp [hj_val])
    have hlen_B : B.1.1 ⟨x.1 + s - 1, hx_lt⟩ = r.1.sectionLen q.1 := by
      rw [hj_eq, blockSectionsEquiv_apply_len]
      rfl
    have hlen_pos' : 0 < B.1.1 ⟨x.1 + s - 1, hx_lt⟩ := by omega
    refine ⟨hlen_pos', ?_⟩
    rw [blockSectionsEquiv_apply_tail]
    have hpos_eq :
        r.1.sectionPosEquiv
          ⟨Fin.cast r.2.symm ⟨x.1 + s - 1, hx_lt⟩,
            (Fin.cast (blockSectionsEquiv_apply_len n k r ⟨x.1 + s - 1, hx_lt⟩)
              ⟨B.1.1 ⟨x.1 + s - 1, hx_lt⟩ - 1, Nat.sub_lt hlen_pos' Nat.one_pos⟩).succ⟩ = i := by
      rw [← hq_pos]
      congr 1
      have hcast : Fin.cast r.2.symm (⟨x.1 + s - 1, hx_lt⟩ : Fin k) = q.1 :=
        Fin.ext (by simp [hj_val])
      refine Sigma.ext hcast ?_
      have hheq : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (a : Fin m₁) (b : Fin m₂), a.1 = b.1 → HEq a b := by
        rintro _ _ rfl a b h; exact heq_of_eq (Fin.ext h)
      refine hheq _ _ (congrArg (fun j ↦ r.1.sectionLen j + 1) hcast) _ _ ?_
      change (B.1.1 ⟨x.1 + s - 1, hx_lt⟩ - 1) + 1 = q.2.1
      omega
    rw [hpos_eq]
    change r.1 i = x.1
    rw [hx_val]
    omega⟩

private theorem markedInitToBS_fst {n k s : ℕ} (hs : 2 ≤ s)
    (p : MarkedPartitionAscInit n k s) :
    (markedInitToBS hs p).1.1 = blockSectionsEquiv n k ⟨p.1.1.1, p.1.2.1⟩ :=
  rfl

private theorem markedInitToBS_snd_val {n k s : ℕ} (hs : 2 ≤ s)
    (p : MarkedPartitionAscInit n k s) :
    (markedInitToBS hs p).1.2.1 =
      (p.1.1.1.sectionPosEquiv.symm ⟨p.1.1.2.1, by have := p.1.1.2.isLt; omega⟩).1.1 + 1 - s :=
  rfl

private noncomputable def bsInitToMarked {n k s : ℕ} (hs : 2 ≤ s)
    (p : BSInit n k s) : MarkedPartitionAscInit n k s :=
  let B := p.1.1
  let x := p.1.2
  let r := (blockSectionsEquiv n k).symm B
  let jprev : Fin k := ⟨x.1 + s - 1, by have := x.isLt; omega⟩
  have hB_eq : blockSectionsEquiv n k r = B := (blockSectionsEquiv n k).apply_symm_apply B
  have hlen_prev : r.1.sectionLen (Fin.cast r.2.symm jprev) = B.1.1 jprev := by
    have h := blockSectionsEquiv_apply_len n k r jprev
    rw [hB_eq] at h; exact h.symm
  let pos : Fin n :=
    r.1.sectionPosEquiv ⟨Fin.cast r.2.symm jprev,
      ⟨r.1.sectionLen (Fin.cast r.2.symm jprev), Nat.lt_succ_self _⟩⟩
  have hpos_lt : pos.1 + 1 < n := by
    have hval : pos.1 = (r.1.firstPos (Fin.cast r.2.symm jprev)).1 +
        r.1.sectionLen (Fin.cast r.2.symm jprev) := r.1.sectionPosEquiv_apply_val _
    have hlen_add := r.1.sectionLen_add_one (Fin.cast r.2.symm jprev)
    have hlt_end := r.1.firstPos_lt_sectionEnd (Fin.cast r.2.symm jprev)
    have hnext_lt : (Fin.cast r.2.symm jprev).1 + 1 < r.1.numBlocks := by
      simp only [Fin.val_cast, jprev, r.2]; have := x.isLt; omega
    have hend_def : r.1.sectionEnd (Fin.cast r.2.symm jprev) =
        (r.1.firstPos ⟨(Fin.cast r.2.symm jprev).1 + 1, hnext_lt⟩).1 := by
      simp only [r.1.sectionEnd_def, hnext_lt, ↓reduceDIte]
    have hfp_lt := (r.1.firstPos ⟨(Fin.cast r.2.symm jprev).1 + 1, hnext_lt⟩).isLt
    omega
  have hfirst_pos : IsInitialPos r.1 ⟨pos.1 + 1, hpos_lt⟩ := by
    rw [isInitialPos_def, r.1.isFirstPos_succ_iff hpos_lt]
    dsimp only [pos]
    rw [r.1.sectionPosEquiv.symm_apply_apply]
  have hseq_succ : r.1 ⟨pos.1 + 1, hpos_lt⟩ = x.1 + s := by
    rcases r.1.eq_firstPos_succ_of_isFirstPos hpos_lt hfirst_pos with ⟨_, _, _, hseq⟩
    change r.1 ⟨pos.1 + 1, hpos_lt⟩ =
      (r.1.sectionPosEquiv.symm pos).1.1 + 1 at hseq
    dsimp only [pos] at hseq
    rw [r.1.sectionPosEquiv.symm_apply_apply] at hseq
    have h1 : (Fin.cast r.2.symm jprev).1 + 1 = x.1 + s := by
      simp only [Fin.val_cast, jprev]; omega
    exact hseq.trans h1
  have hseq_pos : r.1 pos = x.1 := by
    have hlen_eq : (blockSectionsEquiv n k r).1.1 jprev = B.1.1 jprev := by rw [hB_eq]
    have hlen_pos_r : 0 < (blockSectionsEquiv n k r).1.1 jprev := by rw [hlen_eq]; exact p.2.1
    have htail := blockSectionsEquiv_apply_tail r jprev
      ⟨(blockSectionsEquiv n k r).1.1 jprev - 1, Nat.sub_lt hlen_pos_r Nat.one_pos⟩
    have hval_B : ((blockSectionsEquiv n k r).2 jprev
        ⟨(blockSectionsEquiv n k r).1.1 jprev - 1, Nat.sub_lt hlen_pos_r Nat.one_pos⟩).1 = x.1 :=
      (bs_tail_val_congr hB_eq jprev (by dsimp only; rw [hlen_eq])).trans p.2.2
    rw [hval_B] at htail
    have hcast_succ : ((Fin.cast (blockSectionsEquiv_apply_len n k r jprev)
        ⟨(blockSectionsEquiv n k r).1.1 jprev - 1, Nat.sub_lt hlen_pos_r Nat.one_pos⟩).succ : ℕ) =
        (blockSectionsEquiv n k r).1.1 jprev := by
      simp only [Fin.val_succ, Fin.val_cast]
      omega
    have hpos_eq' : r.1.sectionPosEquiv
        ⟨Fin.cast r.2.symm jprev,
          (Fin.cast (blockSectionsEquiv_apply_len n k r jprev)
            ⟨(blockSectionsEquiv n k r).1.1 jprev - 1, Nat.sub_lt hlen_pos_r Nat.one_pos⟩).succ⟩ =
        pos := by
      dsimp only [pos]
      refine congrArg r.1.sectionPosEquiv (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
      rw [hcast_succ, Fin.val_mk, hlen_eq, hlen_prev]
    rw [hpos_eq'] at htail
    exact htail.symm
  ⟨⟨(r.1, ⟨pos.1, by omega⟩), r.2, by
    have hpos' : (⟨pos.1, by omega⟩ : Fin n) = pos := Fin.ext rfl
    rw [hpos', hseq_pos, hseq_succ]⟩, hfirst_pos⟩

private theorem bsInitToMarked_rgf {n k s : ℕ} (hs : 2 ≤ s) (p : BSInit n k s) :
    (bsInitToMarked hs p).1.1.1 = ((blockSectionsEquiv n k).symm p.1.1).1 :=
  rfl

private theorem bsInitToMarked_pos_val {n k s : ℕ} (hs : 2 ≤ s) (p : BSInit n k s) :
    (bsInitToMarked hs p).1.1.2.1 =
      let r := (blockSectionsEquiv n k).symm p.1.1
      let jprev : Fin k := ⟨p.1.2.1 + s - 1, by have := p.1.2.isLt; omega⟩
      (r.1.sectionPosEquiv ⟨Fin.cast r.2.symm jprev,
        ⟨r.1.sectionLen (Fin.cast r.2.symm jprev), Nat.lt_succ_self _⟩⟩).1 :=
  rfl

private noncomputable def markedInitEquivBSInit {n k s : ℕ} (hs : 2 ≤ s) :
    MarkedPartitionAscInit n k s ≃ BSInit n k s where
  toFun := markedInitToBS hs
  invFun := bsInitToMarked hs
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rw [bsInitToMarked_rgf, markedInitToBS_fst]
      exact congrArg Subtype.val ((blockSectionsEquiv n k).symm_apply_apply ⟨p.1.1.1, p.1.2.1⟩)
    · apply Fin.ext
      rw [bsInitToMarked_pos_val]
      dsimp only
      set r : { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k } := ⟨p.1.1.1, p.1.2.1⟩
      set r' := (blockSectionsEquiv n k).symm (markedInitToBS hs p).1.1
      have hr' : r' = r := by
        dsimp only [r']; rw [markedInitToBS_fst]
        exact (blockSectionsEquiv n k).symm_apply_apply r
      have hi : p.1.1.2.1 + 1 < n := by have := p.1.1.2.isLt; omega
      set i : Fin n := ⟨p.1.1.2.1, Nat.lt_of_succ_lt hi⟩
      have hq_end : (r.1.sectionPosEquiv.symm i).2.1 =
          r.1.sectionLen (r.1.sectionPosEquiv.symm i).1 :=
        (r.1.isFirstPos_succ_iff hi).1 p.2
      have hq_pos : r.1.sectionPosEquiv (r.1.sectionPosEquiv.symm i) = i :=
        r.1.sectionPosEquiv.apply_symm_apply i
      have hval_i : i.1 = (r.1.firstPos (r.1.sectionPosEquiv.symm i).1).1 +
          r.1.sectionLen (r.1.sectionPosEquiv.symm i).1 := by
        have h := congrArg Fin.val hq_pos
        rw [r.1.sectionPosEquiv_apply_val, hq_end] at h
        exact h.symm
      rw [r'.1.sectionPosEquiv_apply_val]
      dsimp only
      have hq_next := r.1.eq_firstPos_succ_of_isFirstPos (i := i) hi p.2
      have hseq_eq : r.1 i + s = (r.1.sectionPosEquiv.symm i).1.1 + 1 := by
        have h1 := p.1.2.2
        have h2 := hq_next.choose_spec.2.2
        change p.1.1.1 ⟨i.1 + 1, hi⟩ = p.1.1.1 i + s at h1
        dsimp only [r] at h1 h2 ⊢
        omega
      have hcast_eq : ∀ (r₁ r₂ : { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k })
          (h : r₁ = r₂) (j : Fin k),
          (r₁.1.firstPos (Fin.cast r₁.2.symm j)).1 + r₁.1.sectionLen (Fin.cast r₁.2.symm j) =
          (r₂.1.firstPos (Fin.cast r₂.2.symm j)).1 + r₂.1.sectionLen (Fin.cast r₂.2.symm j) := by
        rintro _ _ rfl _; rfl
      rw [hcast_eq r' r hr']
      have hs_le : s ≤ (r.1.sectionPosEquiv.symm i).1.1 + 1 := by omega
      have hidx : Fin.cast r.2.symm
          (⟨(markedInitToBS hs p).1.2.1 + s - 1, by have := (markedInitToBS hs p).1.2.isLt; omega⟩ :
            Fin k) = (r.1.sectionPosEquiv.symm i).1 := by
        apply Fin.ext
        rw [Fin.val_cast]
        change (markedInitToBS hs p).1.2.1 + s - 1 = (r.1.sectionPosEquiv.symm i).1.1
        rw [markedInitToBS_snd_val]
        have heq_symm : (p.1.1.1.sectionPosEquiv.symm
            ⟨p.1.1.2.1, by have := p.1.1.2.isLt; omega⟩).1.1 =
            (r.1.sectionPosEquiv.symm i).1.1 := rfl
        rw [heq_symm]
        omega
      rw [hidx, ← hval_i]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rw [markedInitToBS_fst]
      have hr : (⟨(bsInitToMarked hs p).1.1.1, (bsInitToMarked hs p).1.2.1⟩ :
          { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k }) =
          (blockSectionsEquiv n k).symm p.1.1 := Subtype.ext (bsInitToMarked_rgf hs p)
      rw [hr]
      exact (blockSectionsEquiv n k).apply_symm_apply p.1.1
    · apply Fin.ext
      rw [markedInitToBS_snd_val]
      set r := (blockSectionsEquiv n k).symm p.1.1
      set jprev : Fin k := ⟨p.1.2.1 + s - 1, by have := p.1.2.isLt; omega⟩
      have hpos : (⟨(bsInitToMarked hs p).1.1.2.1,
          by have := (bsInitToMarked hs p).1.1.2.isLt; omega⟩ : Fin n) =
          r.1.sectionPosEquiv ⟨Fin.cast r.2.symm jprev,
            ⟨r.1.sectionLen (Fin.cast r.2.symm jprev), Nat.lt_succ_self _⟩⟩ :=
        Fin.ext (bsInitToMarked_pos_val hs p)
      have h1 : ((bsInitToMarked hs p).1.1.1.sectionPosEquiv.symm
          ⟨(bsInitToMarked hs p).1.1.2.1,
            by have := (bsInitToMarked hs p).1.1.2.isLt; omega⟩).1.1 = jprev.1 := by
        change (r.1.sectionPosEquiv.symm
          ⟨(bsInitToMarked hs p).1.1.2.1,
            by have := (bsInitToMarked hs p).1.1.2.isLt; omega⟩).1.1 = jprev.1
        rw [hpos, r.1.sectionPosEquiv.symm_apply_apply]
        rfl
      rw [h1]
      dsimp only [jprev]
      omega

private noncomputable def markedNonInitToBS {n k s : ℕ} (hs : 1 ≤ s)
    (p : MarkedPartitionAscNonInit n k s) : BlockSectionNonInitAsc n k s :=
  let r : { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k } := ⟨p.1.1.1, p.1.2.1⟩
  let hi : p.1.1.2.1 + 1 < n := by have := p.1.1.2.isLt; omega
  let i : Fin n := ⟨p.1.1.2.1, Nat.lt_of_succ_lt hi⟩
  let q := r.1.sectionPosEquiv.symm i
  have hq_pos : r.1.sectionPosEquiv q = i := r.1.sectionPosEquiv.apply_symm_apply i
  have hnot : ¬ ∃ j : Fin r.1.numBlocks, r.1.firstPos j = ⟨i.1 + 1, hi⟩ := p.2
  have hsucc := r.1.sectionPosEquiv_symm_succ_of_not_isFirstPos hi hnot
  have hq2_lt : q.2.1 < r.1.sectionLen q.1 := by
    have hne : q.2.1 ≠ r.1.sectionLen q.1 := (r.1.isFirstPos_succ_iff hi).not.1 hnot
    have hle := Nat.lt_succ_iff.1 q.2.2
    omega
  have hq2_pos : 0 < q.2.1 := by
    by_contra h0
    have h0' : q.2 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hseq_i : r.1 i = q.1.1 := by
      rw [← hq_pos, show q = ⟨q.1, 0⟩ from Sigma.ext rfl (heq_of_eq h0'),
        r.1.apply_sectionPosEquiv_zero]
    have hseq_succ_le : r.1 ⟨i.1 + 1, hi⟩ ≤ q.1.1 := hsucc.2
    have hseq_eq := p.1.2.2
    change p.1.1.1 ⟨i.1 + 1, hi⟩ = p.1.1.1 i + s at hseq_eq
    dsimp only [r] at hseq_eq hseq_i hseq_succ_le
    omega
  let B := blockSectionsEquiv n k r
  let j : Fin k := Fin.cast r.2 q.1
  have hlen_B : B.1.1 j = r.1.sectionLen q.1 := by
    rw [blockSectionsEquiv_apply_len]
    rfl
  let u : Fin (B.1.1 j) := ⟨q.2.1 - 1, by omega⟩
  have hu_val : u.1 = q.2.1 - 1 := rfl
  ⟨⟨B, j, u⟩, by
    have hu_lt : u.1 + 1 < B.1.1 j := by rw [hu_val, hlen_B]; omega
    refine ⟨hu_lt, ?_⟩
    rw [blockSectionsEquiv_apply_tail, blockSectionsEquiv_apply_tail]
    have hpos1 :
        r.1.sectionPosEquiv
          ⟨Fin.cast r.2.symm j,
            (Fin.cast (blockSectionsEquiv_apply_len n k r j) u).succ⟩ = i := by
      rw [← hq_pos]
      congr 1
      have hcast : Fin.cast r.2.symm j = q.1 := Fin.ext rfl
      refine Sigma.ext hcast ?_
      have hheq : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (a : Fin m₁) (b : Fin m₂), a.1 = b.1 → HEq a b := by
        rintro _ _ rfl a b h; exact heq_of_eq (Fin.ext h)
      refine hheq _ _ (congrArg (fun j ↦ r.1.sectionLen j + 1) hcast) _ _ ?_
      change u.1 + 1 = q.2.1
      rw [hu_val]
      omega
    have hpos2 :
        r.1.sectionPosEquiv
          ⟨Fin.cast r.2.symm j,
            (Fin.cast (blockSectionsEquiv_apply_len n k r j) ⟨u.1 + 1, hu_lt⟩).succ⟩ =
          ⟨i.1 + 1, hi⟩ := by
      apply Fin.ext
      rw [r.1.sectionPosEquiv_apply_val]
      have h1 := congrArg Fin.val hq_pos
      rw [r.1.sectionPosEquiv_apply_val] at h1
      have hfp_eq : (r.1.firstPos (Fin.cast r.2.symm j)).1 = (r.1.firstPos q.1).1 :=
        congrArg (fun x ↦ (r.1.firstPos x).1) (Fin.ext rfl)
      dsimp only
      rw [hfp_eq]
      change (r.1.firstPos q.1).1 + (u.1 + 1 + 1) = i.1 + 1
      rw [hu_val]
      omega
    rw [hpos1, hpos2]
    exact p.1.2.2⟩

private theorem markedNonInitToBS_B {n k s : ℕ} (hs : 1 ≤ s)
    (p : MarkedPartitionAscNonInit n k s) :
    (markedNonInitToBS hs p).1.1 = blockSectionsEquiv n k ⟨p.1.1.1, p.1.2.1⟩ :=
  rfl

private theorem markedNonInitToBS_j {n k s : ℕ} (hs : 1 ≤ s)
    (p : MarkedPartitionAscNonInit n k s) :
    (markedNonInitToBS hs p).1.2.1 =
      Fin.cast p.1.2.1
        (p.1.1.1.sectionPosEquiv.symm ⟨p.1.1.2.1, by have := p.1.1.2.isLt; omega⟩).1 :=
  rfl

private theorem markedNonInitToBS_u_val {n k s : ℕ} (_hs : 1 ≤ s)
    (p : MarkedPartitionAscNonInit n k s) :
    (markedNonInitToBS _hs p).1.2.2.1 =
      (p.1.1.1.sectionPosEquiv.symm ⟨p.1.1.2.1, by have := p.1.1.2.isLt; omega⟩).2.1 - 1 :=
  rfl

private noncomputable def bsNonInitToMarked {n k s : ℕ} (_hs : 1 ≤ s)
    (p : BlockSectionNonInitAsc n k s) : MarkedPartitionAscNonInit n k s :=
  let B := p.1.1
  let j := p.1.2.1
  let u := p.1.2.2
  let r := (blockSectionsEquiv n k).symm B
  have hB_eq : blockSectionsEquiv n k r = B := (blockSectionsEquiv n k).apply_symm_apply B
  have hlen_j : r.1.sectionLen (Fin.cast r.2.symm j) = B.1.1 j := by
    have h := blockSectionsEquiv_apply_len n k r j
    rw [hB_eq] at h; exact h.symm
  have hu1 : u.1 + 1 < r.1.sectionLen (Fin.cast r.2.symm j) := by
    rw [hlen_j]; exact p.2.1
  let pos : Fin n := r.1.sectionPosEquiv ⟨Fin.cast r.2.symm j, ⟨u.1 + 1, by omega⟩⟩
  let pos1 : Fin n := r.1.sectionPosEquiv ⟨Fin.cast r.2.symm j, ⟨u.1 + 2, by omega⟩⟩
  have hpos1_val : pos1.1 = pos.1 + 1 := by
    simp only [pos, pos1, r.1.sectionPosEquiv_apply_val]; omega
  have hpos_lt : pos.1 + 1 < n := by rw [← hpos1_val]; exact pos1.isLt
  have hpos1_eq : (⟨pos.1 + 1, hpos_lt⟩ : Fin n) = pos1 := Fin.ext hpos1_val.symm
  have hnot_first : ¬ IsInitialPos r.1 ⟨pos.1 + 1, hpos_lt⟩ := by
    rw [isInitialPos_def, r.1.isFirstPos_succ_iff hpos_lt]
    dsimp only [pos]
    rw [r.1.sectionPosEquiv.symm_apply_apply]
    change u.1 + 1 ≠ r.1.sectionLen (Fin.cast r.2.symm j)
    omega
  have hseq_eq : r.1 ⟨pos.1 + 1, hpos_lt⟩ = r.1 pos + s := by
    rw [hpos1_eq]
    have hlen_eq : (blockSectionsEquiv n k r).1.1 j = B.1.1 j := by rw [hB_eq]
    have htail0 := blockSectionsEquiv_apply_tail r j ⟨u.1, by have := u.isLt; omega⟩
    have htail1 := blockSectionsEquiv_apply_tail r j ⟨u.1 + 1, by have := p.2.1; omega⟩
    have hrel : ((blockSectionsEquiv n k r).2 j ⟨u.1 + 1, by have := p.2.1; omega⟩).1 =
        ((blockSectionsEquiv n k r).2 j ⟨u.1, by have := u.isLt; omega⟩).1 + s := by
      have hA : ((blockSectionsEquiv n k r).2 j ⟨u.1 + 1, by have := p.2.1; omega⟩).1 =
          (B.2 j ⟨u.1 + 1, p.2.1⟩).1 := bs_tail_val_congr hB_eq j rfl
      have hB : ((blockSectionsEquiv n k r).2 j ⟨u.1, by have := u.isLt; omega⟩).1 =
          (B.2 j u).1 := bs_tail_val_congr hB_eq j rfl
      rw [hA, hB]
      exact p.2.2
    rw [htail0, htail1] at hrel
    have hp0 : r.1.sectionPosEquiv
        ⟨Fin.cast r.2.symm j,
          (Fin.cast (blockSectionsEquiv_apply_len n k r j)
            ⟨u.1, by have := u.isLt; omega⟩).succ⟩ = pos := by
      apply Fin.ext; rw [r.1.sectionPosEquiv_apply_val, r.1.sectionPosEquiv_apply_val]; rfl
    have hp1 : r.1.sectionPosEquiv
        ⟨Fin.cast r.2.symm j,
          (Fin.cast (blockSectionsEquiv_apply_len n k r j)
            ⟨u.1 + 1, by have := p.2.1; omega⟩).succ⟩ = pos1 := by
      apply Fin.ext; rw [r.1.sectionPosEquiv_apply_val, r.1.sectionPosEquiv_apply_val]; rfl
    rw [hp0, hp1] at hrel
    exact hrel
  ⟨⟨(r.1, ⟨pos.1, by omega⟩), r.2, by
    have hpos' : (⟨pos.1, by omega⟩ : Fin n) = pos := Fin.ext rfl
    rw [hpos']
    exact hseq_eq⟩, hnot_first⟩

private theorem bsNonInitToMarked_rgf {n k s : ℕ} (hs : 1 ≤ s)
    (p : BlockSectionNonInitAsc n k s) :
    (bsNonInitToMarked hs p).1.1.1 = ((blockSectionsEquiv n k).symm p.1.1).1 :=
  rfl

private theorem bsNonInitToMarked_pos_val {n k s : ℕ} (hs : 1 ≤ s)
    (p : BlockSectionNonInitAsc n k s) :
    (bsNonInitToMarked hs p).1.1.2.1 =
      let r := (blockSectionsEquiv n k).symm p.1.1
      (r.1.firstPos (Fin.cast r.2.symm p.1.2.1)).1 + (p.1.2.2.1 + 1) := by
  change (let r := (blockSectionsEquiv n k).symm p.1.1
    (r.1.sectionPosEquiv ⟨Fin.cast r.2.symm p.1.2.1, ⟨p.1.2.2.1 + 1, _⟩⟩).1) = _
  dsimp only
  rw [Combinatorics.RestrictedGrowthSeq.sectionPosEquiv_apply_val]

/-- Equivalence transferring non-initial marked occurrences of $a(a+s)$ on restricted growth
sequences to intra-section tail occurrences in `BlockSections`. -/
noncomputable def markedNonInitEquivBlockSection {n k s : ℕ} (hs : 1 ≤ s) :
    MarkedPartitionAscNonInit n k s ≃ BlockSectionNonInitAsc n k s where
  toFun := markedNonInitToBS hs
  invFun := bsNonInitToMarked hs
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rw [bsNonInitToMarked_rgf, markedNonInitToBS_B]
      exact congrArg Subtype.val ((blockSectionsEquiv n k).symm_apply_apply ⟨p.1.1.1, p.1.2.1⟩)
    · apply Fin.ext
      rw [bsNonInitToMarked_pos_val]
      dsimp only
      set r : { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k } := ⟨p.1.1.1, p.1.2.1⟩
      set r' := (blockSectionsEquiv n k).symm (markedNonInitToBS hs p).1.1
      have hr' : r' = r := by
        dsimp only [r']; rw [markedNonInitToBS_B]
        exact (blockSectionsEquiv n k).symm_apply_apply r
      have hi : p.1.1.2.1 + 1 < n := by have := p.1.1.2.isLt; omega
      set i : Fin n := ⟨p.1.1.2.1, Nat.lt_of_succ_lt hi⟩
      have hq_pos : r.1.sectionPosEquiv (r.1.sectionPosEquiv.symm i) = i :=
        r.1.sectionPosEquiv.apply_symm_apply i
      have hq2_pos : 0 < (r.1.sectionPosEquiv.symm i).2.1 := by
        by_contra h0
        have h0' : (r.1.sectionPosEquiv.symm i).2 = 0 :=
          Fin.ext (by simp only [Fin.val_zero]; omega)
        have hseq_i : r.1 i = (r.1.sectionPosEquiv.symm i).1.1 := by
          have hq_snd : r.1.sectionPosEquiv.symm i = ⟨(r.1.sectionPosEquiv.symm i).1, 0⟩ :=
            Sigma.ext rfl (heq_of_eq h0')
          calc r.1 i
            _ = r.1 (r.1.sectionPosEquiv (r.1.sectionPosEquiv.symm i)) := by rw [hq_pos]
            _ = r.1 (r.1.sectionPosEquiv ⟨(r.1.sectionPosEquiv.symm i).1, 0⟩) := by rw [hq_snd]
            _ = (r.1.sectionPosEquiv.symm i).1.1 := r.1.apply_sectionPosEquiv_zero _
        have hle := (r.1.sectionPosEquiv_symm_succ_of_not_isFirstPos (i := i) hi p.2).2
        have hseq_eq := p.1.2.2
        change p.1.1.1 ⟨i.1 + 1, hi⟩ = p.1.1.1 i + s at hseq_eq
        dsimp only [r] at hseq_eq hseq_i hle
        omega
      have hcast_r : ∀ (r₁ r₂ : { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k })
          (h : r₁ = r₂) (j : Fin k) (v : ℕ),
          (r₁.1.firstPos (Fin.cast r₁.2.symm j)).1 + v =
          (r₂.1.firstPos (Fin.cast r₂.2.symm j)).1 + v := by
        rintro _ _ rfl _ _; rfl
      rw [hcast_r r' r hr']
      have hj_eq : (markedNonInitToBS hs p).1.2.1 =
          Fin.cast r.2 (r.1.sectionPosEquiv.symm i).1 := by
        rw [markedNonInitToBS_j]
      have hu_eq : (markedNonInitToBS hs p).1.2.2.1 = (r.1.sectionPosEquiv.symm i).2.1 - 1 := by
        rw [markedNonInitToBS_u_val]
      have hcast_j : Fin.cast r.2.symm (markedNonInitToBS hs p).1.2.1 =
          (r.1.sectionPosEquiv.symm i).1 := by
        apply Fin.ext
        rw [Fin.val_cast, hj_eq, Fin.val_cast]
      rw [hcast_j, hu_eq]
      have hval := congrArg Fin.val hq_pos
      rw [r.1.sectionPosEquiv_apply_val] at hval
      change (r.1.firstPos (r.1.sectionPosEquiv.symm i).1).1 +
        ((r.1.sectionPosEquiv.symm i).2.1 - 1 + 1) = i.1
      omega
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨B, j, u⟩, hp⟩
    set r := (blockSectionsEquiv n k).symm B
    have hB : (markedNonInitToBS hs (bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩)).1.1 = B := by
      rw [markedNonInitToBS_B]
      have hr : (⟨(bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.1.1,
          (bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.2.1⟩ :
          { r : Combinatorics.RestrictedGrowthSeq n // r.numBlocks = k }) = r :=
        Subtype.ext (bsNonInitToMarked_rgf hs _)
      rw [hr]
      exact (blockSectionsEquiv n k).apply_symm_apply B
    have hlen_j : r.1.sectionLen (Fin.cast r.2.symm j) = B.1.1 j := by
      have h := blockSectionsEquiv_apply_len n k r j
      rw [(blockSectionsEquiv n k).apply_symm_apply B] at h
      exact h.symm
    have hpos : (⟨(bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.1.2.1,
        by have := (bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.1.2.isLt; omega⟩ : Fin n) =
        r.1.sectionPosEquiv ⟨Fin.cast r.2.symm j, ⟨u.1 + 1, by omega⟩⟩ := by
      apply Fin.ext
      rw [bsNonInitToMarked_pos_val, r.1.sectionPosEquiv_apply_val]
    have hj_eq : (markedNonInitToBS hs (bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩)).1.2.1 = j := by
      rw [markedNonInitToBS_j]
      apply Fin.ext
      change (r.1.sectionPosEquiv.symm
        ⟨(bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.1.2.1,
          by have := (bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.1.2.isLt; omega⟩).1.1 = j.1
      rw [hpos, r.1.sectionPosEquiv.symm_apply_apply]
      rfl
    have hu_val : (markedNonInitToBS hs (bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩)).1.2.2.1 = u.1 := by
      rw [markedNonInitToBS_u_val]
      change (r.1.sectionPosEquiv.symm
        ⟨(bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.1.2.1,
          by have := (bsNonInitToMarked hs ⟨⟨B, j, u⟩, hp⟩).1.1.2.isLt; omega⟩).2.1 - 1 = u.1
      rw [hpos, r.1.sectionPosEquiv.symm_apply_apply]
      simp
    have hsigma : ∀ (B₁ B₂ : BlockSections n k) (hB : B₁ = B₂) (j₁ j₂ : Fin k) (hj : j₁ = j₂)
        (u₁ : Fin (B₁.1.1 j₁)) (u₂ : Fin (B₂.1.1 j₂)),
        u₁.1 = u₂.1 →
        (⟨B₁, j₁, u₁⟩ : Σ (B : BlockSections n k) (j : Fin k), Fin (B.1.1 j)) = ⟨B₂, j₂, u₂⟩ := by
      rintro _ _ rfl _ _ rfl u₁ u₂ hu
      cases Fin.ext hu
      rfl
    exact hsigma _ B hB _ _ hj_eq _ _ hu_val

/-! ## Proof 4: Combinatorial proof of Corollary 4.2 (`\label{totPnk}`, lines 676–681) -/

private def bsInitEquivProd {n k s : ℕ} (hs : 2 ≤ s) :
    BSInit n k s ≃ Fin (k - s) × BlockSections (n - 1) k where
  toFun p :=
    let jprev : Fin k := ⟨p.1.2.1 + s - 1, by have := p.1.2.isLt; omega⟩
    have hpos : 0 < p.1.1.1.1 jprev := p.2.1
    have hle := len_le_sub_of_blockSections p.1.1 jprev
    (p.1.2, setSection p.1.1 jprev (p.1.1.1.1 jprev - 1)
      (fun t ↦ p.1.1.2 jprev ⟨t.1, by omega⟩) (by omega))
  invFun q :=
    let jprev : Fin k := ⟨q.1.1 + s - 1, by have := q.1.isLt; omega⟩
    have hle := len_le_sub_of_blockSections q.2 jprev
    have hk : 0 < k := Fin.pos jprev
    let B := setSection q.2 jprev (q.2.1.1 jprev + 1)
      (fun t ↦ if h : t.1 < q.2.1.1 jprev then q.2.2 jprev ⟨t.1, h⟩
               else ⟨q.1.1, by dsimp only [jprev]; omega⟩) (by omega)
    ⟨(B, q.1), by
      have hlen : B.1.1 jprev = q.2.1.1 jprev + 1 := setSection_len_self _ _ _ _ _
      have hpos : 0 < B.1.1 jprev := by omega
      refine ⟨hpos, ?_⟩
      change (B.2 jprev ⟨B.1.1 jprev - 1, Nat.sub_lt hpos Nat.one_pos⟩).1 = q.1.1
      rw [setSection_tail_self]
      have hnot : ¬ (B.1.1 jprev - 1 < q.2.1.1 jprev) := by omega
      simp [hnot]⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp only
    let jprev : Fin k := ⟨p.1.2.1 + s - 1, by have := p.1.2.isLt; omega⟩
    have hpos : 0 < p.1.1.1.1 jprev := p.2.1
    have hle := len_le_sub_of_blockSections p.1.1 jprev
    have hk : 0 < k := Fin.pos jprev
    have hm1 : n + (p.1.1.1.1 jprev - 1) = (n - 1) + p.1.1.1.1 jprev := by omega
    let B_mid := setSection p.1.1 jprev (p.1.1.1.1 jprev - 1)
      (fun t ↦ p.1.1.2 jprev ⟨t.1, by omega⟩) hm1
    have hlen_mid : B_mid.1.1 jprev = p.1.1.1.1 jprev - 1 :=
      setSection_len_self _ _ _ _ _
    have hm2 : (n - 1) + p.1.1.1.1 jprev = n + B_mid.1.1 jprev := by rw [hlen_mid]; omega
    change setSection B_mid jprev (B_mid.1.1 jprev + 1)
      (fun t ↦ if h : t.1 < B_mid.1.1 jprev then B_mid.2 jprev ⟨t.1, h⟩
               else ⟨p.1.2.1, by dsimp only [jprev]; omega⟩) _ = p.1.1
    have hlen_outer : B_mid.1.1 jprev + 1 = p.1.1.1.1 jprev := by rw [hlen_mid]; omega
    refine setSection_setSection_eq p.1.1 jprev
      (p.1.1.1.1 jprev - 1) (fun t ↦ p.1.1.2 jprev ⟨t.1, by omega⟩) hm1
      (B_mid.1.1 jprev + 1)
      (fun t ↦ if h : t.1 < B_mid.1.1 jprev then B_mid.2 jprev ⟨t.1, h⟩
               else ⟨p.1.2.1, by dsimp only [jprev]; omega⟩)
      _ hlen_outer fun t ↦ ?_
    · have ht_lt := t.isLt
      dsimp only
      by_cases ht : t.1 < p.1.1.1.1 jprev - 1
      · have ht' : t.1 < B_mid.1.1 jprev := by rw [hlen_mid]; exact ht
        rw [dite_eq_left_of_eq_true (eq_true ht')]
        exact setSection_tail_self p.1.1 jprev (p.1.1.1.1 jprev - 1)
          (fun t ↦ p.1.1.2 jprev ⟨t.1, by omega⟩) hm1 ⟨t.1, ht'⟩
      · have ht' : ¬ (t.1 < B_mid.1.1 jprev) := by rw [hlen_mid]; exact ht
        rw [dite_eq_right_of_eq_false (eq_false ht')]
        apply Fin.ext
        have ht_eq : t.1 = p.1.1.1.1 jprev - 1 := by omega
        have hidx : t = ⟨p.1.1.1.1 jprev - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext ht_eq
        rw [hidx]
        exact p.2.2.symm
  right_inv q := by
    rcases q with ⟨x, B'⟩
    refine Prod.ext rfl ?_
    dsimp only
    let jprev : Fin k := ⟨x.1 + s - 1, by have := x.isLt; omega⟩
    have hle := len_le_sub_of_blockSections B' jprev
    have hk : 0 < k := Fin.pos jprev
    have hm1 : (n - 1) + (B'.1.1 jprev + 1) = n + B'.1.1 jprev := by omega
    let B_mid := setSection B' jprev (B'.1.1 jprev + 1)
      (fun t ↦ if h : t.1 < B'.1.1 jprev then B'.2 jprev ⟨t.1, h⟩
               else ⟨x.1, by dsimp only [jprev]; omega⟩) hm1
    have hlen_mid : B_mid.1.1 jprev = B'.1.1 jprev + 1 :=
      setSection_len_self _ _ _ _ _
    change setSection B_mid jprev (B_mid.1.1 jprev - 1)
      (fun t ↦ B_mid.2 jprev ⟨t.1, by omega⟩) _ = B'
    have hlen_outer : B_mid.1.1 jprev - 1 = B'.1.1 jprev := by rw [hlen_mid]; omega
    exact setSection_setSection_eq B' jprev
      (B'.1.1 jprev + 1)
      (fun t ↦ if h : t.1 < B'.1.1 jprev then B'.2 jprev ⟨t.1, h⟩
               else ⟨x.1, by dsimp only [jprev]; omega⟩)
      hm1 (B_mid.1.1 jprev - 1) (fun t ↦ B_mid.2 jprev ⟨t.1, by omega⟩) _ hlen_outer fun t ↦ by
        have ht_lt : t.1 < B'.1.1 jprev := t.isLt
        have ht' : t.1 < B_mid.1.1 jprev := by rw [hlen_mid]; omega
        dsimp only
        rw [setSection_tail_self B' jprev (B'.1.1 jprev + 1)
          (fun t ↦ if h : t.1 < B'.1.1 jprev then B'.2 jprev ⟨t.1, h⟩
                   else ⟨x.1, by dsimp only [jprev]; omega⟩) hm1 ⟨t.1, ht'⟩]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ht_lt)]

/-- Explicit bijection enumerating initial marked occurrences in $\mathcal{P}_{n,k}^*$:
inserting $x - s$ directly before the first occurrence of $x \in [s + 1, k]$. -/
noncomputable def markedPartitionAscInitEquiv {n k s : ℕ} (hs : 2 ≤ s) :
    MarkedPartitionAscInit n k s ≃
      Fin (k - s) × { r : Combinatorics.RestrictedGrowthSeq (n - 1) // r.numBlocks = k } :=
  (markedInitEquivBSInit hs).trans
    ((bsInitEquivProd hs).trans
      (Equiv.prodCongr (Equiv.refl _) (blockSectionsEquiv (n - 1) k).symm))

/-- There are $(k - s) S(n - 1, k)$ initial marked occurrences of $a(a+s)$ in
$\mathcal{P}_{n,k}^*$. -/
theorem card_markedPartitionAscInit {n k s : ℕ} (hs : 2 ≤ s) :
    Fintype.card (MarkedPartitionAscInit n k s) = (k - s) * (n - 1).stirlingSecond k := by
  rw [Fintype.card_congr (markedPartitionAscInitEquiv hs), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype, card_filter_numBlocks_eq_stirlingSecond]

private abbrev NonInitTarget (n k s : ℕ) :=
  Σ j : { j : Fin k // s ≤ j.1 },
  Σ t : Fin (n - k - 1),
    BlockSections (n - t.1 - 2) k × (Fin t.1 → Fin (j.1.1 + 1)) × Fin (j.1.1 + 1 - s)

private def bsNonInitInsTail {j_val s u_val t_val : ℕ}
    (f : Fin u_val → Fin (j_val + 1))
    (β : Fin t_val → Fin (j_val + 1))
    (a : Fin (j_val + 1 - s))
    (r : Fin (u_val + 2 + t_val)) : Fin (j_val + 1) :=
  if h1 : r.1 < u_val then f ⟨r.1, h1⟩
  else if h2 : r.1 = u_val then ⟨a.1, by have := a.isLt; omega⟩
  else if h3 : r.1 = u_val + 1 then ⟨a.1 + s, by have := a.isLt; omega⟩
  else β ⟨r.1 - (u_val + 2), by omega⟩

private def bsNonInitEquivSigma {n k s : ℕ} (_hs : 1 ≤ s) :
    BlockSectionNonInitAsc n k s ≃ NonInitTarget n k s where
  toFun p :=
    let B := p.1.1
    let j := p.1.2.1
    let u := p.1.2.2
    have hu1 : u.1 + 1 < B.1.1 j := p.2.1
    have hdiff : (B.2 j ⟨u.1 + 1, hu1⟩).1 = (B.2 j u).1 + s := p.2.2
    have hj_ge : s ≤ j.1 := by have := (B.2 j ⟨u.1 + 1, hu1⟩).isLt; omega
    let t_val := B.1.1 j - (u.1 + 2)
    have hlen_le := len_le_sub_of_blockSections B j
    have ht_lt : t_val < n - k - 1 := by dsimp only [t_val]; omega
    let B' := setSection B j u.1 (fun r ↦ B.2 j ⟨r.1, by omega⟩) (by dsimp only [t_val]; omega)
    let β : Fin t_val → Fin (j.1 + 1) := fun r ↦ B.2 j ⟨u.1 + 2 + r.1, by dsimp only [t_val]; omega⟩
    let a : Fin (j.1 + 1 - s) := ⟨(B.2 j u).1, by have := (B.2 j ⟨u.1 + 1, hu1⟩).isLt; omega⟩
    ⟨⟨j, hj_ge⟩, ⟨t_val, ht_lt⟩, B', β, a⟩
  invFun q :=
    let j := q.1.1
    let t := q.2.1
    let B' := q.2.2.1
    let β := q.2.2.2.1
    let a := q.2.2.2.2
    have ht_lt := t.isLt
    have hk : 0 < k := Fin.pos j
    let B := setSection B' j (B'.1.1 j + 2 + t.1)
      (bsNonInitInsTail (s := s) (B'.2 j) β a) (by omega)
    have hlen : B.1.1 j = B'.1.1 j + 2 + t.1 := setSection_len_self _ _ _ _ _
    ⟨⟨B, j, ⟨B'.1.1 j, by omega⟩⟩, by
      have hu1 : B'.1.1 j + 1 < B.1.1 j := by omega
      refine ⟨hu1, ?_⟩
      change (B.2 j ⟨B'.1.1 j + 1, hu1⟩).1 = (B.2 j ⟨B'.1.1 j, by omega⟩).1 + s
      rw [setSection_tail_self, setSection_tail_self]
      dsimp only [bsNonInitInsTail]
      have h1 : ¬ (B'.1.1 j + 1 < B'.1.1 j) := by omega
      have h2 : ¬ (B'.1.1 j + 1 = B'.1.1 j) := by omega
      have h3 : B'.1.1 j + 1 = B'.1.1 j + 1 := rfl
      have h4 : ¬ (B'.1.1 j < B'.1.1 j) := lt_irrefl _
      have h5 : B'.1.1 j = B'.1.1 j := rfl
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
        dite_eq_left_of_eq_true (eq_true h3), dite_eq_right_of_eq_false (eq_false h4),
        dite_eq_left_of_eq_true (eq_true h5)]⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨B, j, u⟩, hu1, hdiff⟩
    dsimp only at hu1 hdiff ⊢
    have hlen_le := len_le_sub_of_blockSections B j
    have hu_lt := u.isLt
    let t_val := B.1.1 j - (u.1 + 2)
    have ht_val : t_val = B.1.1 j - (u.1 + 2) := rfl
    have hB2_lt : (B.2 j ⟨u.1 + 1, hu1⟩).1 < j.1 + 1 := (B.2 j ⟨u.1 + 1, hu1⟩).isLt
    have ha_lt : (B.2 j u).1 < j.1 + 1 - s := by omega
    have hm1 : n + u.1 = (n - t_val - 2) + B.1.1 j := by dsimp only [t_val]; omega
    let B_mid := setSection B j u.1 (fun r ↦ B.2 j ⟨r.1, by omega⟩) hm1
    have hlen_u : B_mid.1.1 j = u.1 := setSection_len_self _ _ _ _ _
    let tail_ins := bsNonInitInsTail (s := s) (B_mid.2 j)
      (fun r : Fin t_val ↦ B.2 j ⟨u.1 + 2 + r.1, by dsimp only [t_val]; omega⟩)
      ⟨(B.2 j u).1, ha_lt⟩
    have hm2 : (n - t_val - 2) + (B_mid.1.1 j + 2 + t_val) = n + B_mid.1.1 j := by
      rw [hlen_u, ht_val]; omega
    have hu_mid_lt : B_mid.1.1 j <
        (setSection B_mid j (B_mid.1.1 j + 2 + t_val) tail_ins hm2).1.1 j := by
      have h := setSection_len_self B_mid j (B_mid.1.1 j + 2 + t_val) tail_ins hm2
      omega
    change (⟨setSection B_mid j (B_mid.1.1 j + 2 + t_val) tail_ins hm2,
      j, ⟨B_mid.1.1 j, hu_mid_lt⟩⟩ :
        Σ (B : BlockSections n k) (j : Fin k), Fin (B.1.1 j)) = ⟨B, j, u⟩
    have hlen_outer : B_mid.1.1 j + 2 + t_val = B.1.1 j := by rw [hlen_u, ht_val]; omega
    have hB_eq : setSection B_mid j (B_mid.1.1 j + 2 + t_val) tail_ins hm2 = B := by
      refine setSection_setSection_eq B j u.1
        (fun r ↦ B.2 j ⟨r.1, by omega⟩) hm1 (B_mid.1.1 j + 2 + t_val) tail_ins hm2
        hlen_outer fun r ↦ ?_
      dsimp only [tail_ins, bsNonInitInsTail]
      by_cases hr1 : r.1 < u.1
      · have hr1' : r.1 < B_mid.1.1 j := by rw [hlen_u]; exact hr1
        rw [dite_eq_left_of_eq_true (eq_true hr1')]
        exact setSection_tail_self B j u.1 (fun r ↦ B.2 j ⟨r.1, by omega⟩) hm1 ⟨r.1, hr1'⟩
      · have hr1' : ¬ (r.1 < B_mid.1.1 j) := by rw [hlen_u]; exact hr1
        rw [dite_eq_right_of_eq_false (eq_false hr1')]
        by_cases hr2 : r.1 = u.1
        · have hr2' : r.1 = B_mid.1.1 j := by rw [hlen_u]; exact hr2
          rw [dite_eq_left_of_eq_true (eq_true hr2')]
          apply Fin.ext
          exact congrArg Fin.val (congrArg (B.2 j) (Fin.ext hr2.symm))
        · have hr2' : ¬ (r.1 = B_mid.1.1 j) := by rw [hlen_u]; exact hr2
          rw [dite_eq_right_of_eq_false (eq_false hr2')]
          by_cases hr3 : r.1 = u.1 + 1
          · have hr3' : r.1 = B_mid.1.1 j + 1 := by rw [hlen_u]; exact hr3
            rw [dite_eq_left_of_eq_true (eq_true hr3')]
            apply Fin.ext
            have hidx : r = ⟨u.1 + 1, hu1⟩ := Fin.ext hr3
            rw [hidx]
            exact hdiff.symm
          · have hr3' : ¬ (r.1 = B_mid.1.1 j + 1) := by rw [hlen_u]; exact hr3
            rw [dite_eq_right_of_eq_false (eq_false hr3')]
            apply Fin.ext
            exact congrArg Fin.val (congrArg (B.2 j) (Fin.ext (by dsimp only; rw [hlen_u]; omega)))
    have hsigma : ∀ (B₁ B₂ : BlockSections n k) (hB : B₁ = B₂) (j₀ : Fin k)
        (u₁ : Fin (B₁.1.1 j₀)) (u₂ : Fin (B₂.1.1 j₀)), u₁.1 = u₂.1 →
        (⟨B₁, j₀, u₁⟩ : Σ (B : BlockSections n k) (j : Fin k), Fin (B.1.1 j)) = ⟨B₂, j₀, u₂⟩ := by
      rintro _ _ rfl j₀ u₁ u₂ hu
      cases Fin.ext hu
      rfl
    exact hsigma _ B hB_eq j _ u hlen_u
  right_inv q := by
    rcases q with ⟨⟨j, hj_ge⟩, t, B', β, a⟩
    dsimp only
    have ht_lt := t.isLt
    have hk : 0 < k := Fin.pos j
    have hle := len_le_sub_of_blockSections B' j
    have hm1 : (n - t.1 - 2) + (B'.1.1 j + 2 + t.1) = n + B'.1.1 j := by omega
    let B := setSection B' j (B'.1.1 j + 2 + t.1)
      (bsNonInitInsTail (s := s) (B'.2 j) β a) hm1
    have hB_len : B.1.1 j = B'.1.1 j + 2 + t.1 := setSection_len_self _ _ _ _ _
    have ht_eq : (⟨B.1.1 j - (B'.1.1 j + 2), by omega⟩ : Fin (n - k - 1)) = t :=
      Fin.ext (by dsimp only; omega)
    have hval_t : B.1.1 j - (B'.1.1 j + 2) = t.1 := by omega
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext ht_eq ?_))
    have hB'_heq : HEq (setSection B j (B'.1.1 j) (fun r ↦ B.2 j ⟨r.1, by omega⟩)
        (m := n - (B.1.1 j - (B'.1.1 j + 2)) - 2) (by omega)) B' := by
      have hB'' : setSection B j (B'.1.1 j) (fun r ↦ B.2 j ⟨r.1, by omega⟩)
          (m := n - t.1 - 2) (by omega) = B' := by
        refine setSection_setSection_eq B' j (B'.1.1 j + 2 + t.1)
          (bsNonInitInsTail (s := s) (B'.2 j) β a) hm1
          (B'.1.1 j) (fun r ↦ B.2 j ⟨r.1, by omega⟩) _ rfl fun r ↦ ?_
        · rw [setSection_tail_self]
          dsimp only [bsNonInitInsTail]
          have hr_lt : r.1 < B'.1.1 j := r.isLt
          change (if h : r.1 < B'.1.1 j then B'.2 j ⟨r.1, h⟩ else _) = B'.2 j r
          rw [dite_eq_left_of_eq_true (eq_true hr_lt)]
      have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (h1 : n + B'.1.1 j = m₁ + B.1.1 j)
          (h2 : n + B'.1.1 j = m₂ + B.1.1 j),
          HEq (setSection B j (B'.1.1 j) (fun r ↦ B.2 j ⟨r.1, by omega⟩) h1)
              (setSection B j (B'.1.1 j) (fun r ↦ B.2 j ⟨r.1, by omega⟩) h2) := by
        rintro _ _ rfl _ _; rfl
      exact (hcast _ _ (by omega) _ _).trans (heq_of_eq hB'')
    have hβ_heq : HEq (fun r : Fin (B.1.1 j - (B'.1.1 j + 2)) ↦
        B.2 j ⟨B'.1.1 j + 2 + r.1, by omega⟩) β := by
      have hfun : ∀ (m : ℕ) (hm : m = t.1) (f : Fin m → Fin (j.1 + 1)),
          (∀ r : Fin m, f r = β ⟨r.1, hm ▸ r.2⟩) → HEq f β := by
        rintro _ rfl f hf; exact heq_of_eq (funext hf)
      refine hfun _ hval_t _ fun r ↦ ?_
      rw [setSection_tail_self]
      dsimp only [bsNonInitInsTail]
      have h1 : ¬ (B'.1.1 j + 2 + r.1 < B'.1.1 j) := by omega
      have h2 : ¬ (B'.1.1 j + 2 + r.1 = B'.1.1 j) := by omega
      have h3 : ¬ (B'.1.1 j + 2 + r.1 = B'.1.1 j + 1) := by omega
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
        dite_eq_right_of_eq_false (eq_false h3)]
      congr 1; apply Fin.ext; dsimp only; omega
    have hlt_B : B'.1.1 j < B.1.1 j := by rw [hB_len]; omega
    have ha_eq : (⟨(B.2 j ⟨B'.1.1 j, hlt_B⟩).1,
        by
          have h := setSection_tail_self B' j (B'.1.1 j + 2 + t.1)
            (bsNonInitInsTail (s := s) (B'.2 j) β a) hm1 ⟨B'.1.1 j, hlt_B⟩
          change (B.2 j ⟨B'.1.1 j, hlt_B⟩).1 < j.1 + 1 - s
          have h' : B.2 j ⟨B'.1.1 j, hlt_B⟩ =
              bsNonInitInsTail (s := s) (B'.2 j) β a ⟨B'.1.1 j, by omega⟩ := h
          rw [h']
          dsimp only [bsNonInitInsTail]
          have h1 : ¬ (B'.1.1 j < B'.1.1 j) := lt_irrefl _
          have h2 : B'.1.1 j = B'.1.1 j := rfl
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
          exact a.isLt⟩ : Fin (j.1 + 1 - s)) = a := by
      apply Fin.ext
      dsimp only
      rw [setSection_tail_self]
      dsimp only [bsNonInitInsTail]
      have h1 : ¬ (B'.1.1 j < B'.1.1 j) := lt_irrefl _
      have h2 : B'.1.1 j = B'.1.1 j := rfl
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
    have hprod : ∀ {t₁ t₂ : Fin (n - k - 1)} (ht : t₁ = t₂)
        (x₁ : BlockSections (n - t₁.1 - 2) k) (x₂ : BlockSections (n - t₂.1 - 2) k)
        (y₁ : Fin t₁.1 → Fin (j.1 + 1)) (y₂ : Fin t₂.1 → Fin (j.1 + 1))
        (z₁ z₂ : Fin (j.1 + 1 - s)),
        HEq x₁ x₂ → HEq y₁ y₂ → z₁ = z₂ → HEq (x₁, y₁, z₁) (x₂, y₂, z₂) := by
      rintro _ _ rfl x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz
      rw [eq_of_heq hx, eq_of_heq hy, hz]
    exact hprod ht_eq _ _ _ _ _ _ hB'_heq hβ_heq ha_eq

/-- Explicit bijection enumerating non-initial marked occurrences in $\mathcal{P}_{n,k}^*$:
deleting the marked pair $a(a+s)$ and the trailing $t$-letter $j$-ary word $\beta$ from
section $\pi^{(j)}$. -/
noncomputable def markedPartitionAscNonInitEquiv {n k s : ℕ} (hs : 1 ≤ s) :
    MarkedPartitionAscNonInit n k s ≃
      Σ j : { j : Fin k // s ≤ j.1 },
      Σ t : Fin (n - k - 1),
        { r : Combinatorics.RestrictedGrowthSeq (n - t.1 - 2) // r.numBlocks = k } ×
          (Fin t.1 → Fin (j.1.1 + 1)) × Fin (j.1.1 + 1 - s) :=
  (markedNonInitEquivBlockSection hs).trans
    ((bsNonInitEquivSigma hs).trans
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.sigmaCongrRight fun t ↦
        Equiv.prodCongr (blockSectionsEquiv (n - t.1 - 2) k).symm (Equiv.refl _)))

/-- Counting formula for non-initial marked occurrences in $\mathcal{P}_{n,k}^*$. -/
theorem card_markedPartitionAscNonInit {n k s : ℕ} (hs : 1 ≤ s) :
    Fintype.card (MarkedPartitionAscNonInit n k s) =
      ∑ j ∈ Finset.Icc (s + 1) k,
        ∑ t ∈ Finset.range (n - k - 1),
          (n - t - 2).stirlingSecond k * j ^ t * (j - s) := by
  rw [Fintype.card_congr (markedPartitionAscNonInitEquiv hs), Fintype.card_sigma]
  have hterm : ∀ j : { j : Fin k // s ≤ j.1 },
      Fintype.card (Σ t : Fin (n - k - 1),
        { r : Combinatorics.RestrictedGrowthSeq (n - t.1 - 2) // r.numBlocks = k } ×
          (Fin t.1 → Fin (j.1.1 + 1)) × Fin (j.1.1 + 1 - s)) =
      ∑ t ∈ Finset.range (n - k - 1),
        (n - t - 2).stirlingSecond k * (j.1.1 + 1) ^ t * ((j.1.1 + 1) - s) := by
    intro j
    rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range fun t ↦
      Fintype.card ({ r : Combinatorics.RestrictedGrowthSeq (n - t - 2) // r.numBlocks = k } ×
        (Fin t → Fin (j.1.1 + 1)) × Fin (j.1.1 + 1 - s))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype,
      card_filter_numBlocks_eq_stirlingSecond, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    ring
  simp_rw [hterm]
  refine Finset.sum_bij (fun (j : { j : Fin k // s ≤ j.1 }) _ ↦ j.1.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by have := j.2; omega, j.1.isLt⟩)
    (fun a _ b _ h ↦ Subtype.ext (Fin.ext (by omega)))
    (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      have h1 : s + 1 ≤ m := hm.1
      have h2 : m ≤ k := hm.2
      have hm_lt : m - 1 < k := by omega
      have hm_ge : s ≤ (⟨m - 1, hm_lt⟩ : Fin k).1 := by dsimp only; omega
      exact ⟨⟨⟨m - 1, hm_lt⟩, hm_ge⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

/-- Combinatorial proof of Corollary 4.2: for $s \ge 2$, the total number of
occurrences of $a(a+s)$ in $\mathcal{P}_{n,k}$ equals
$(k - s) S(n - 1, k) + \sum_{j=s+1}^k \sum_{t=0}^{n-k-2} S(n - t - 2, k) j^t (j - s)$. -/
theorem totalPartitionAscDiff_eq_comb {n k s : ℕ} (hs : 2 ≤ s) :
    totalPartitionAscDiff n k s =
      (k - s) * (n - 1).stirlingSecond k +
        ∑ j ∈ Finset.Icc (s + 1) k,
          ∑ t ∈ Finset.range (n - k - 1),
            (n - t - 2).stirlingSecond k * j ^ t * (j - s) := by
  rw [totalPartitionAscDiff_eq_card_marked, card_markedPartitionAsc_eq_add,
    card_markedPartitionAscInit hs, card_markedPartitionAscNonInit (by omega)]

end Papers.arxiv_2504_03013
