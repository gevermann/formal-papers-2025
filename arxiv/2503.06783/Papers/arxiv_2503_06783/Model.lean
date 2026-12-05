module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Order.Partition.Finpartition

/-!
# Ewens--Pitman Model and Chinese Restaurant Process

Projective Chinese restaurant process construction of the two-parameter Ewens--Pitman random
partition model on finite partitions of $\{1, \ldots, n\}$ for $\alpha \in (0, 1)$ and
$\theta > -\alpha$, together with finite-sample block counts $K_n$ and $K_{r,n}$, basic
partition identities, and exact finite-partition probabilities.

## Main declarations

- `Papers.arxiv_2503_06783.PartitionN`, `Papers.arxiv_2503_06783.EPΩ`: finite partitions of
  $\{1, \ldots, n + 1\}$ and infinite Chinese restaurant trajectories.
- `Papers.arxiv_2503_06783.crpKernel`, `Papers.arxiv_2503_06783.epMeasure`: Chinese
  restaurant transition kernel and projective trajectory law $\mathbb{P}_{\alpha,\theta}$.
- `Papers.arxiv_2503_06783.partitionAt`, `Papers.arxiv_2503_06783.numBlocks`,
  `Papers.arxiv_2503_06783.blockSizeCount`: partition at sample size $n$, block count $K_n$,
  and block-size counts $K_{r,n}$.
- `Papers.arxiv_2503_06783.icc_subset_succ`,
  `Papers.arxiv_2503_06783.sum_mul_blockSizeCount`,
  `Papers.arxiv_2503_06783.sum_blockSizeCount`, `Papers.arxiv_2503_06783.one_le_numBlocks`,
  `Papers.arxiv_2503_06783.numBlocks_le`, `Papers.arxiv_2503_06783.numBlocks_one`: basic
  partition identities.
- `Papers.arxiv_2503_06783.measureReal_partitionAt_eq`: exact probability mass of a single
  partition under $\mathbb{P}_{\alpha,\theta}$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783):
- Section 1 (lines 262–273): `partitionAt`, `numBlocks`, `blockSizeCount`,
  `sum_mul_blockSizeCount`, `sum_blockSizeCount`, `measureReal_partitionAt_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_06783

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Nat Topology

/-! ### Sample Space and Chinese Restaurant Process -/

/-- Finite partitions of $\{1, \ldots, n + 1\}$. -/
abbrev PartitionN (n : ℕ) := Finpartition (Finset.Icc 1 (n + 1))

/-- Infinite trajectory space of sequential partitions in the Chinese restaurant process. -/
abbrev EPΩ := (n : ℕ) → PartitionN n

/-- Discrete measurable space on finite partitions of any finite set of natural numbers. -/
scoped instance instMeasurableSpaceFinpartition {s : Finset ℕ} :
    MeasurableSpace (Finpartition s) := ⊤

/-- Canonical initial partition (all singletons) as default inhabitant of `PartitionN n`. -/
scoped instance instInhabitedPartitionN (n : ℕ) : Inhabited (PartitionN n) := ⟨⊥⟩

/-- Inclusion $\{1, \ldots, n + 1\} \subseteq \{1, \ldots, n + 2\}$. -/
lemma icc_subset_succ (n : ℕ) : Finset.Icc 1 (n + 1) ⊆ Finset.Icc 1 (n + 2) :=
  Finset.Icc_subset_Icc_right (Nat.le_succ _)

/-- Element `n + 2` cannot belong to any block of a partition of $\{1, \ldots, n + 1\}$. -/
lemma notMem_of_mem_parts {n : ℕ} {P : PartitionN n} {C : Finset ℕ} (hC : C ∈ P.parts) :
    n + 2 ∉ C := by
  intro hmem
  have hle := Finset.mem_Icc.1 (P.le hC hmem)
  omega

/-- Every block of a partition of $\{1, \ldots, n + 1\}$ has cardinality at least `1`. -/
lemma card_part_pos {n : ℕ} {P : PartitionN n} {C : Finset ℕ} (hC : C ∈ P.parts) :
    1 ≤ C.card :=
  Finset.card_pos.2 (P.nonempty_of_mem_parts hC)

/-- Every partition of $\{1, \ldots, n + 1\}$ has at least `1` block. -/
lemma card_parts_pos {n : ℕ} (P : PartitionN n) : 1 ≤ P.parts.card := by
  refine Finset.card_pos.2 (P.parts_nonempty ?_)
  exact Finset.Nonempty.ne_empty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos n⟩⟩

/-- Extend a partition `P` of $\{1, \ldots, n + 1\}$ by seating `n + 2` at a new singleton
table. -/
def newBlockPartition (n : ℕ) (P : PartitionN n) : PartitionN (n + 1) :=
  P.extend (Finset.singleton_ne_empty (n + 2))
    (Finset.disjoint_singleton_right.2 (by simp))
    (by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      omega)

@[simp]
lemma newBlockPartition_parts (n : ℕ) (P : PartitionN n) :
    (newBlockPartition n P).parts = insert {n + 2} P.parts := rfl

lemma card_newBlockPartition (n : ℕ) (P : PartitionN n) :
    (newBlockPartition n P).parts.card = P.parts.card + 1 :=
  Finpartition.card_extend P _ _

lemma restrict_newBlockPartition (n : ℕ) (P : PartitionN n) :
    (newBlockPartition n P).restrict (icc_subset_succ n) = P :=
  Finpartition.restrict_extend P _ _ _ (icc_subset_succ n)

/-- Extend a partition `P` of $\{1, \ldots, n + 1\}$ by seating `n + 2` at an existing block
`C ∈ P.parts`. -/
def joinBlockPartition (n : ℕ) (P : PartitionN n) (C : Finset ℕ) (hC : C ∈ P.parts) :
    PartitionN (n + 1) :=
  Finpartition.ofExistsUnique (insert (insert (n + 2) C) (P.parts.erase C))
    (by
      intro B hB
      rcases Finset.mem_insert.1 hB with rfl | hB'
      · exact Finset.insert_subset (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
          ((P.le hC).trans (icc_subset_succ n))
      · exact (P.le (Finset.mem_of_mem_erase hB')).trans (icc_subset_succ n))
    (by
      intro x hx
      by_cases hxn : x = n + 2
      · subst hxn
        refine ⟨insert (n + 2) C, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
        rintro B ⟨hB, hxB⟩
        rcases Finset.mem_insert.1 hB with rfl | hB'
        · rfl
        · exact False.elim (notMem_of_mem_parts (Finset.mem_of_mem_erase hB') hxB)
      · have hx1 : x ∈ Finset.Icc 1 (n + 1) := by
          simp only [Finset.mem_Icc] at hx ⊢; omega
        obtain ⟨B₀, hB₀, hxB₀⟩ := P.exists_mem hx1
        by_cases hBC : B₀ = C
        · subst hBC
          refine ⟨insert (n + 2) B₀,
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hxB₀⟩, ?_⟩
          rintro B ⟨hB, hxB⟩
          rcases Finset.mem_insert.1 hB with rfl | hB'
          · rfl
          · have hmem := Finset.mem_erase.1 hB'
            exact False.elim (hmem.1 (P.eq_of_mem_parts hmem.2 hB₀ hxB hxB₀))
        · refine ⟨B₀, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hBC, hB₀⟩), hxB₀⟩, ?_⟩
          rintro B ⟨hB, hxB⟩
          rcases Finset.mem_insert.1 hB with rfl | hB'
          · rcases Finset.mem_insert.1 hxB with rfl | hxC
            · exact False.elim (hxn rfl)
            · exact False.elim (hBC (P.eq_of_mem_parts hB₀ hC hxB₀ hxC))
          · exact P.eq_of_mem_parts (Finset.mem_of_mem_erase hB') hB₀ hxB hxB₀)
    (by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨Ne.symm (Finset.insert_ne_empty (n + 2) C), fun _ h ↦ P.bot_notMem h⟩)

@[simp]
lemma joinBlockPartition_parts (n : ℕ) (P : PartitionN n) (C : Finset ℕ)
    (hC : C ∈ P.parts) :
    (joinBlockPartition n P C hC).parts = insert (insert (n + 2) C) (P.parts.erase C) := rfl

lemma insert_notMem_erase (n : ℕ) (P : PartitionN n) (C : Finset ℕ) :
    insert (n + 2) C ∉ P.parts.erase C := fun hmem ↦
  notMem_of_mem_parts (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self _ _)

lemma card_joinBlockPartition (n : ℕ) (P : PartitionN n) (C : Finset ℕ) (hC : C ∈ P.parts) :
    (joinBlockPartition n P C hC).parts.card = P.parts.card := by
  rw [joinBlockPartition_parts, Finset.card_insert_of_notMem (insert_notMem_erase n P C),
    Finset.card_erase_of_mem hC, Nat.sub_add_cancel (card_parts_pos P)]

private lemma inter_icc_eq_self {n : ℕ} {P : PartitionN n} {B : Finset ℕ} (hB : B ∈ P.parts) :
    B ∩ Finset.Icc 1 (n + 1) = B :=
  Finset.inter_eq_left.2 (P.le hB)

lemma restrict_joinBlockPartition (n : ℕ) (P : PartitionN n) (C : Finset ℕ)
    (hC : C ∈ P.parts) :
    (joinBlockPartition n P C hC).restrict (icc_subset_succ n) = P := by
  ext B
  simp only [Finpartition.parts_restrict, joinBlockPartition_parts, Finset.mem_erase,
    Finset.mem_image, Finset.mem_insert]
  have hinter : insert (n + 2) C ∩ Finset.Icc 1 (n + 1) = C := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
    refine ⟨?_, fun hx ↦ ⟨Or.inr hx, Finset.mem_Icc.1 (P.le hC hx)⟩⟩
    rintro ⟨rfl | hx, h1, h2⟩ <;> [omega; exact hx]
  constructor
  · rintro ⟨_, D, rfl | ⟨hDC, hDP⟩, rfl⟩
    · rwa [hinter]
    · rwa [inter_icc_eq_self hDP]
  · intro hB
    refine ⟨P.ne_empty hB, ?_⟩
    by_cases hBC : B = C
    · subst hBC; exact ⟨insert (n + 2) B, Or.inl rfl, hinter⟩
    · exact ⟨B, Or.inr ⟨hBC, hB⟩, inter_icc_eq_self hB⟩

lemma newBlockPartition_ne_joinBlockPartition (n : ℕ) (P : PartitionN n) (C : Finset ℕ)
    (hC : C ∈ P.parts) :
    newBlockPartition n P ≠ joinBlockPartition n P C hC := by
  intro heq
  have hmem : ({n + 2} : Finset ℕ) ∈ (joinBlockPartition n P C hC).parts := by
    rw [← heq]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hmem with h1 | h2
  · obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hC
    have hy' : y ∈ ({n + 2} : Finset ℕ) := by rw [h1]; exact Finset.mem_insert_of_mem hy
    exact notMem_of_mem_parts hC (Finset.mem_singleton.1 hy' ▸ hy)
  · exact notMem_of_mem_parts (Finset.mem_of_mem_erase h2) (Finset.mem_singleton_self _)

lemma joinBlockPartition_inj (n : ℕ) (P : PartitionN n) {C₁ C₂ : Finset ℕ}
    (hC₁ : C₁ ∈ P.parts) (hC₂ : C₂ ∈ P.parts)
    (heq : joinBlockPartition n P C₁ hC₁ = joinBlockPartition n P C₂ hC₂) :
    C₁ = C₂ := by
  have hmem : insert (n + 2) C₁ ∈ (joinBlockPartition n P C₂ hC₂).parts := by
    rw [← heq]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hmem with h1 | h2
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases Finset.mem_insert.1 (h1 ▸ Finset.mem_insert_of_mem hx) with rfl | hx2
      · exact False.elim (notMem_of_mem_parts hC₁ hx)
      · exact hx2
    · rcases Finset.mem_insert.1 (h1.symm ▸ Finset.mem_insert_of_mem hx) with rfl | hx1
      · exact False.elim (notMem_of_mem_parts hC₂ hx)
      · exact hx1
  · exact False.elim (notMem_of_mem_parts (Finset.mem_of_mem_erase h2)
      (Finset.mem_insert_self _ _))

lemma exists_eq_new_or_join (n : ℕ) (Q : PartitionN (n + 1)) :
    let P := Q.restrict (icc_subset_succ n)
    Q = newBlockPartition n P ∨ ∃ (C : Finset ℕ) (hC : C ∈ P.parts),
      Q = joinBlockPartition n P C hC := by
  intro P
  have hn2 : n + 2 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  set B := Q.part (n + 2)
  have hB : B ∈ Q.parts := Q.part_mem.2 hn2
  have hn2B : n + 2 ∈ B := Q.mem_part hn2
  set C := B ∩ Finset.Icc 1 (n + 1)
  have hBC_ins : insert (n + 2) C = B := by
    ext x
    simp only [C, Finset.mem_insert, Finset.mem_inter, Finset.mem_Icc]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (rfl | ⟨hxB, _⟩) <;> assumption
    · by_cases hxn : x = n + 2
      · exact Or.inl hxn
      · have hxle := Finset.mem_Icc.1 (Q.le hB hx)
        exact Or.inr ⟨hx, by omega⟩
  have hD_sub : ∀ {D : Finset ℕ}, D ∈ Q.parts → D ≠ B → D ⊆ Finset.Icc 1 (n + 1) := by
    intro D hD hDB x hxD
    have hxle := Finset.mem_Icc.1 (Q.le hD hxD)
    have hne : x ≠ n + 2 := fun h ↦ hDB (Q.eq_of_mem_parts hD hB (h ▸ hxD) hn2B)
    exact Finset.mem_Icc.2 ⟨hxle.1, by omega⟩
  by_cases hC_empty : C = ∅
  · left
    have hB_sing : B = {n + 2} := by rw [← hBC_ins, hC_empty, Finset.insert_empty]
    ext D
    rw [newBlockPartition_parts, Finset.mem_insert, ← hB_sing]
    refine ⟨fun hD ↦ ?_, ?_⟩
    · by_cases hDB : D = B
      · exact Or.inl hDB
      · right
        rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
        exact ⟨Q.ne_empty hD, D, hD, Finset.inter_eq_left.2 (hD_sub hD hDB)⟩
    · rintro (rfl | hDP)
      · exact hB
      · rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hDP
        obtain ⟨hDne, E, hEQ, rfl⟩ := hDP
        rwa [Finset.inter_eq_left.2 (hD_sub hEQ (fun h ↦ hDne (h ▸ hC_empty)))]
  · right
    have hCP : C ∈ P.parts := by
      rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
      exact ⟨hC_empty, B, hB, rfl⟩
    refine ⟨C, hCP, ?_⟩
    ext D
    rw [joinBlockPartition_parts, Finset.mem_insert, Finset.mem_erase, hBC_ins]
    refine ⟨fun hD ↦ ?_, ?_⟩
    · by_cases hDB : D = B
      · exact Or.inl hDB
      · right
        refine ⟨fun hDC ↦ ?_, ?_⟩
        · obtain ⟨y, hyC⟩ := Finset.nonempty_iff_ne_empty.2 hC_empty
          exact hDB (Q.eq_of_mem_parts hD hB (hDC ▸ hyC) (Finset.mem_inter.1 hyC).1)
        · rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
          exact ⟨Q.ne_empty hD, D, hD, Finset.inter_eq_left.2 (hD_sub hD hDB)⟩
    · rintro (rfl | ⟨hDC, hDP⟩)
      · exact hB
      · rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hDP
        obtain ⟨hDne, E, hEQ, rfl⟩ := hDP
        rwa [Finset.inter_eq_left.2 (hD_sub hEQ (fun h ↦ hDC (h ▸ rfl)))]

/-- Chinese restaurant process seating transition map extending `P` to `{1, ..., n + 2}`:
`none` opens a new singleton table `{n + 2}`, while `some c` seats `n + 2` at existing block
`c.1 ∈ P.parts`. -/
def crpStepFun (n : ℕ) (P : PartitionN n) : Option P.parts → PartitionN (n + 1)
  | none => newBlockPartition n P
  | some c => joinBlockPartition n P c.1 c.2

lemma crpStepFun_injective (n : ℕ) (P : PartitionN n) :
    Function.Injective (crpStepFun n P) := by
  rintro (_ | ⟨C₁, hC₁⟩) (_ | ⟨C₂, hC₂⟩) heq
  · rfl
  · exact False.elim (newBlockPartition_ne_joinBlockPartition n P C₂ hC₂ heq)
  · exact False.elim (newBlockPartition_ne_joinBlockPartition n P C₁ hC₁ heq.symm)
  · obtain rfl := joinBlockPartition_inj n P hC₁ hC₂ heq
    rfl

lemma restrict_crpStepFun (n : ℕ) (P : PartitionN n) (x : Option P.parts) :
    (crpStepFun n P x).restrict (icc_subset_succ n) = P := by
  cases x with
  | none => exact restrict_newBlockPartition n P
  | some c => exact restrict_joinBlockPartition n P c.1 c.2

/-- Chinese restaurant probability weight of opening a new singleton table. -/
noncomputable def crpNewWeight (α θ : ℝ) (n : ℕ) (P : PartitionN n) : ℝ :=
  (θ + α * (P.parts.card : ℝ)) / ((n + 1 : ℝ) + θ)

/-- Definitional expansion of `crpNewWeight`. -/
theorem crpNewWeight_def (α θ : ℝ) (n : ℕ) (P : PartitionN n) :
    crpNewWeight α θ n P = (θ + α * (P.parts.card : ℝ)) / ((n + 1 : ℝ) + θ) := rfl

/-- Chinese restaurant probability weight of joining an existing table of size `s`. -/
noncomputable def crpJoinWeight (α θ : ℝ) (n s : ℕ) : ℝ :=
  ((s : ℝ) - α) / ((n + 1 : ℝ) + θ)

/-- Definitional expansion of `crpJoinWeight`. -/
theorem crpJoinWeight_def (α θ : ℝ) (n s : ℕ) :
    crpJoinWeight α θ n s = ((s : ℝ) - α) / ((n + 1 : ℝ) + θ) := rfl

lemma crp_denom_pos {α θ : ℝ} (hα1 : α < 1) (hθ : -α < θ) (n : ℕ) :
    0 < (n + 1 : ℝ) + θ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma crpNewWeight_nonneg {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) (P : PartitionN n) :
    0 ≤ crpNewWeight α θ n P := by
  have hk : (1 : ℝ) ≤ P.parts.card := by exact_mod_cast card_parts_pos P
  exact div_nonneg (by nlinarith) (crp_denom_pos hα1 hθ n).le

lemma crpJoinWeight_nonneg {α θ : ℝ} (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    0 ≤ crpJoinWeight α θ n s := by
  have hc : (1 : ℝ) ≤ s := by exact_mod_cast hs
  exact div_nonneg (by linarith) (crp_denom_pos hα1 hθ n).le

/-- Chinese restaurant option probability mass function (`none` = new table,
`some C` = join `C`). -/
noncomputable def crpOptionPMF (α θ : ℝ) (n : ℕ) (P : PartitionN n)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) : PMF (Option P.parts) :=
  ⟨fun x ↦ match x with
    | none => ENNReal.ofReal (crpNewWeight α θ n P)
    | some c => ENNReal.ofReal (crpJoinWeight α θ n c.1.card),
   by
    have h1 : (∑ x : Option P.parts, match x with
        | none => ENNReal.ofReal (crpNewWeight α θ n P)
        | some c => ENNReal.ofReal (crpJoinWeight α θ n c.1.card)) = 1 := by
      rw [Fintype.sum_option]
      have hnn : ∀ c : P.parts, 0 ≤ crpJoinWeight α θ n c.1.card :=
        fun c ↦ crpJoinWeight_nonneg hα1 hθ n (card_part_pos c.2)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hnn c),
        ← ENNReal.ofReal_add (crpNewWeight_nonneg hα0 hα1 hθ n P)
          (Finset.sum_nonneg (fun c _ ↦ hnn c))]
      have hsum : crpNewWeight α θ n P + ∑ c : P.parts, crpJoinWeight α θ n c.1.card = 1 := by
        simp only [crpNewWeight, crpJoinWeight]
        rw [← Finset.sum_div, ← add_div]
        have hcard_sum : ∑ c : P.parts, ((c.1.card : ℝ) - α) =
            (n + 1 : ℝ) - α * (P.parts.card : ℝ) := by
          rw [Finset.sum_coe_sort P.parts (fun C ↦ (C.card : ℝ) - α), Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hp : ∑ C ∈ P.parts, C.card = n + 1 := by simpa using P.sum_card_parts
          have hpR : ∑ C ∈ P.parts, (C.card : ℝ) = (n + 1 : ℝ) := by exact_mod_cast hp
          rw [hpR]
        rw [hcard_sum]
        have hden : (n + 1 : ℝ) + θ ≠ 0 := (crp_denom_pos hα1 hθ n).ne'
        field_simp [hden]
        ring
      rw [hsum, ENNReal.ofReal_one]
    rw [← h1]
    exact hasSum_fintype _⟩

/-- One-step Chinese restaurant transition probability mass function on `PartitionN (n + 1)`. -/
noncomputable def crpStepPMF (α θ : ℝ) (n : ℕ) (P : PartitionN n) :
    PMF (PartitionN (n + 1)) :=
  if h : 0 < α ∧ α < 1 ∧ -α < θ then
    (crpOptionPMF α θ n P h.1 h.2.1 h.2.2).map (crpStepFun n P)
  else
    PMF.pure ⊥

lemma crpStepPMF_newBlock {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) (P : PartitionN n) :
    (crpStepPMF α θ n P (newBlockPartition n P)).toReal = crpNewWeight α θ n P := by
  simp only [crpStepPMF, hα0, hα1, hθ, and_self, ↓reduceDIte]
  change ((crpOptionPMF α θ n P hα0 hα1 hθ).map (crpStepFun n P) (crpStepFun n P none)).toReal = _
  rw [PMF.map_apply, tsum_eq_single none]
  · simp only [↓reduceIte]
    change (ENNReal.ofReal (crpNewWeight α θ n P)).toReal = _
    exact ENNReal.toReal_ofReal (crpNewWeight_nonneg hα0 hα1 hθ n P)
  · intro b hb
    have hne : crpStepFun n P none ≠ crpStepFun n P b :=
      fun heq ↦ hb ((crpStepFun_injective n P heq).symm)
    simp [hne]

lemma crpStepPMF_joinBlock {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) (P : PartitionN n) (C : Finset ℕ) (hC : C ∈ P.parts) :
    (crpStepPMF α θ n P (joinBlockPartition n P C hC)).toReal = crpJoinWeight α θ n C.card := by
  simp only [crpStepPMF, hα0, hα1, hθ, and_self, ↓reduceDIte]
  change ((crpOptionPMF α θ n P hα0 hα1 hθ).map (crpStepFun n P)
    (crpStepFun n P (some ⟨C, hC⟩))).toReal = _
  rw [PMF.map_apply, tsum_eq_single (some ⟨C, hC⟩)]
  · simp only [↓reduceIte]
    change (ENNReal.ofReal (crpJoinWeight α θ n C.card)).toReal = _
    exact ENNReal.toReal_ofReal (crpJoinWeight_nonneg hα1 hθ n (card_part_pos hC))
  · intro b hb
    have hne : crpStepFun n P (some ⟨C, hC⟩) ≠ crpStepFun n P b :=
      fun heq ↦ hb ((crpStepFun_injective n P heq).symm)
    simp [hne]

lemma crpStepPMF_eq_zero_of_restrict_ne {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (n : ℕ) (P : PartitionN n) (Q : PartitionN (n + 1))
    (hQ : Q.restrict (icc_subset_succ n) ≠ P) :
    crpStepPMF α θ n P Q = 0 := by
  simp only [crpStepPMF, hα0, hα1, hθ, and_self, ↓reduceDIte, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : Q ≠ crpStepFun n P x := fun heq ↦ hQ (heq ▸ restrict_crpStepFun n P x)
  simp [hne]

lemma integral_crpStepPMF {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) (P : PartitionN n) (f : PartitionN (n + 1) → ℝ) :
    ∫ Q, f Q ∂(crpStepPMF α θ n P).toMeasure =
      crpNewWeight α θ n P * f (newBlockPartition n P) +
        ∑ C ∈ P.parts.attach,
          crpJoinWeight α θ n C.1.card * f (joinBlockPartition n P C.1 C.2) := by
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  have hzero : ∀ Q : PartitionN (n + 1),
      Q ∉ Finset.univ.image (crpStepFun n P) → (crpStepPMF α θ n P Q).toReal * f Q = 0 := by
    intro Q hQ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hQ
    simp only [crpStepPMF, hα0, hα1, hθ, and_self, ↓reduceDIte, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_zero (fun x _ ↦ by simp [Ne.symm (hQ x)]), ENNReal.toReal_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun Q _ hQ ↦ hzero Q hQ),
    Finset.sum_image (fun x _ y _ h ↦ crpStepFun_injective n P h), Fintype.sum_option]
  simp only [crpStepFun, crpStepPMF_newBlock hα0 hα1 hθ n P,
    crpStepPMF_joinBlock hα0 hα1 hθ n P _ _]
  congr 1

/-- Chinese restaurant process Markov transition kernel at step `n` with parameters `α` and `θ`.
Outside the parameter regime `0 < α ∧ α < 1 ∧ -α < θ`, it defaults to the point mass at `⊥`. -/
noncomputable def crpKernel (α θ : ℝ) (n : ℕ) :
    ProbabilityTheory.Kernel (Π i : Finset.Iic n, PartitionN i) (PartitionN (n + 1)) :=
  ProbabilityTheory.Kernel.ofPMF fun x ↦ crpStepPMF α θ n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩)

/-- `crpKernel α θ n` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelCrpKernel (α θ : ℝ) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (crpKernel α θ n) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofPMF _))

/-- Projective trajectory probability measure $\mathbb{P}_{\alpha,\theta}$ of the Chinese
restaurant process on `EPΩ`. -/
noncomputable def epMeasure (α θ : ℝ) : MeasureTheory.Measure EPΩ :=
  ProbabilityTheory.Kernel.trajMeasure (MeasureTheory.Measure.dirac default) (crpKernel α θ)

/-- `epMeasure α θ` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureEpMeasure (α θ : ℝ) :
    MeasureTheory.IsProbabilityMeasure (epMeasure α θ) :=
  inferInstanceAs (MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.Kernel.trajMeasure _ _))

/-! ### Finite-Sample Partitions, Block Counts, and Trajectory Expectations -/

/-- Partition of $\{1, \ldots, n\}$ at sample size `n` along a trajectory `ω : EPΩ`
(`⊥` for `n = 0`, `ω (n - 1)` for `n ≥ 1`). -/
def partitionAt : (n : ℕ) → EPΩ → Finpartition (Finset.Icc 1 n)
  | 0, _ => ⊥
  | n + 1, ω => ω n

@[simp]
theorem partitionAt_zero (ω : EPΩ) : partitionAt 0 ω = ⊥ := rfl

@[simp]
theorem partitionAt_succ (n : ℕ) (ω : EPΩ) : partitionAt (n + 1) ω = ω n := rfl

/-- Number of blocks $K_n(\omega)$ in the partition of $\{1, \ldots, n\}$. -/
def numBlocks (n : ℕ) (ω : EPΩ) : ℕ := (partitionAt n ω).parts.card

/-- Definitional expansion of `numBlocks`. -/
theorem numBlocks_def (n : ℕ) (ω : EPΩ) : numBlocks n ω = (partitionAt n ω).parts.card := rfl

@[simp]
theorem numBlocks_zero (ω : EPΩ) : numBlocks 0 ω = 0 := rfl

/-- Number of blocks $K_{r,n}(\omega)$ of size `r` in the partition of $\{1, \ldots, n\}$. -/
def blockSizeCount (r n : ℕ) (ω : EPΩ) : ℕ :=
  #{C ∈ (partitionAt n ω).parts | C.card = r}

/-- Definitional expansion of `blockSizeCount`. -/
theorem blockSizeCount_def (r n : ℕ) (ω : EPΩ) :
    blockSizeCount r n ω = #{C ∈ (partitionAt n ω).parts | C.card = r} := rfl

@[simp]
theorem blockSizeCount_zero_right (r : ℕ) (ω : EPΩ) : blockSizeCount r 0 ω = 0 := rfl

lemma mem_icc_of_mem_parts {n : ℕ} {Q : Finpartition (Finset.Icc 1 n)} {C : Finset ℕ}
    (hC : C ∈ Q.parts) : C.card ∈ Finset.Icc 1 n := by
  refine Finset.mem_Icc.2 ⟨Finset.card_pos.2 (Q.nonempty_of_mem_parts hC), ?_⟩
  exact (Finset.card_le_card (Q.le hC)).trans_eq (by simp)

/-- Sample-size identity $n = \sum_{r=1}^n r K_{r,n}$. -/
theorem sum_mul_blockSizeCount (n : ℕ) (ω : EPΩ) :
    ∑ r ∈ Finset.Icc 1 n, r * blockSizeCount r n ω = n := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (partitionAt n ω).parts) (t := Finset.Icc 1 n) (g := Finset.card) (f := Finset.card)
    (fun _ hC ↦ mem_icc_of_mem_parts hC)
  have hsum : ∑ C ∈ (partitionAt n ω).parts, C.card = n := by
    simpa using (partitionAt n ω).sum_card_parts
  have heq : ∑ r ∈ Finset.Icc 1 n, r * blockSizeCount r n ω =
      ∑ r ∈ Finset.Icc 1 n, ∑ C ∈ (partitionAt n ω).parts with C.card = r, C.card := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_const_nat (fun C hC ↦ (Finset.mem_filter.1 hC).2), mul_comm]
    rfl
  exact heq.trans (hfib.trans hsum)

/-- Total-block identity $K_n = \sum_{r=1}^n K_{r,n}$. -/
theorem sum_blockSizeCount (n : ℕ) (ω : EPΩ) :
    ∑ r ∈ Finset.Icc 1 n, blockSizeCount r n ω = numBlocks n ω :=
  (Finset.card_eq_sum_card_fiberwise
    (s := (partitionAt n ω).parts) (t := Finset.Icc 1 n) (f := Finset.card)
    (fun _ hC ↦ mem_icc_of_mem_parts hC)).symm

/-- For $1 \le n$, there is at least one block ($1 \le K_n$). -/
theorem one_le_numBlocks {n : ℕ} (hn : 1 ≤ n) (ω : EPΩ) : 1 ≤ numBlocks n ω := by
  refine Finset.card_pos.2 ((partitionAt n ω).parts_nonempty ?_)
  exact Finset.Nonempty.ne_empty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩

/-- The number of blocks never exceeds the sample size ($K_n \le n$). -/
theorem numBlocks_le (n : ℕ) (ω : EPΩ) : numBlocks n ω ≤ n :=
  (partitionAt n ω).card_parts_le_card.trans_eq (by simp)

/-- At sample size $n = 1$, there is always a single block ($K_1 = 1$). -/
theorem numBlocks_one (ω : EPΩ) : numBlocks 1 ω = 1 :=
  le_antisymm (numBlocks_le 1 ω) (one_le_numBlocks le_rfl ω)

lemma integrable_comp_eval (μ : Measure EPΩ) [IsFiniteMeasure μ]
    (n : ℕ) (g : PartitionN n → ℝ) :
    Integrable (fun ω : EPΩ ↦ g (ω n)) μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun P : PartitionN n ↦ |g P|)
  refine Integrable.of_bound
    ((Measurable.of_discrete (f := g)).comp (measurable_pi_apply n)).aestronglyMeasurable C
    (ae_of_all μ fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using hC (ω n)

lemma integral_comp_eval_eq_sum (α θ : ℝ) (n : ℕ) (g : PartitionN n → ℝ) :
    ∫ ω, g (ω n) ∂epMeasure α θ =
      ∑ P : PartitionN n, (epMeasure α θ).real {ω | ω n = P} * g P := by
  have hmap : ∫ ω, g (ω n) ∂epMeasure α θ = ∫ P, g P ∂((epMeasure α θ).map (fun ω ↦ ω n)) :=
    (integral_map (measurable_pi_apply n).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable).symm
  rw [hmap, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply (measurable_pi_apply n)
    (measurableSet_singleton P)]
  rfl

lemma integral_eval_succ_of_le (α θ : ℝ) (n : ℕ)
    (g : (Π i : Finset.Iic n, PartitionN i) → ℝ) (hg : Measurable g)
    (f : PartitionN (n + 1) → ℝ) :
    ∫ ω, g (frestrictLe n ω) * f (ω (n + 1)) ∂epMeasure α θ =
      ∫ ω, g (frestrictLe n ω) * (∫ Q, f Q ∂(crpStepPMF α θ n (ω n)).toMeasure)
        ∂epMeasure α θ := by
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := Measure.dirac (default : PartitionN 0)) (κ := crpKernel α θ) (a := n)
  have hmeas_pair : Measurable (fun ω : EPΩ ↦ (frestrictLe n ω, ω (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hf_meas : Measurable f := Measurable.of_discrete
  have h_int_pair : Integrable (fun p : (Π i : Finset.Iic n, PartitionN i) × PartitionN (n + 1) ↦
      g p.1 * f p.2) ((epMeasure α θ).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))) := by
    obtain ⟨Cg, hCg⟩ := Finite.exists_le (fun x ↦ |g x|)
    obtain ⟨Cf, hCf⟩ := Finite.exists_le (fun Q ↦ |f Q|)
    exact Integrable.of_bound
      ((hg.comp measurable_fst).mul (hf_meas.comp measurable_snd)).aestronglyMeasurable
      (Cg * Cf) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCg p.1) (hCf p.2) (abs_nonneg _) (le_trans (abs_nonneg _) (hCg p.1)))
  have hrhs : ∫ p, g p.1 * f p.2 ∂((epMeasure α θ).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))) =
      ∫ ω, g (frestrictLe n ω) * f (ω (n + 1)) ∂epMeasure α θ :=
    integral_map hmeas_pair.aemeasurable
      ((hg.comp measurable_fst).mul (hf_meas.comp measurable_snd)).aestronglyMeasurable
  unfold epMeasure at hrhs ⊢
  rw [← hrhs, ← hcomp, Measure.integral_compProd (hcomp.symm ▸ h_int_pair)]
  simp_rw [integral_const_mul]
  let hfn : (Π i : Finset.Iic n, PartitionN i) → ℝ :=
    fun x ↦ g x * ∫ Q, f Q ∂(crpKernel α θ n) x
  change ∫ x, hfn x ∂Measure.map (frestrictLe n)
    (Kernel.trajMeasure (Measure.dirac default) (crpKernel α θ)) = _
  rw [integral_map (measurable_frestrictLe n).aemeasurable
    (Measurable.of_discrete (f := hfn)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [hfn]
  congr 1
  rw [crpKernel, ProbabilityTheory.Kernel.ofPMF_apply]
  rfl

lemma integral_eval_succ (α θ : ℝ) (n : ℕ) (f : PartitionN (n + 1) → ℝ) :
    ∫ ω, f (ω (n + 1)) ∂epMeasure α θ =
      ∫ ω, (∫ Q, f Q ∂(crpStepPMF α θ n (ω n)).toMeasure) ∂epMeasure α θ := by
  simpa using integral_eval_succ_of_le α θ n (fun _ ↦ 1) measurable_const f

private lemma measureReal_eval_succ_eq {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) (Q : PartitionN (n + 1)) :
    (epMeasure α θ).real {ω | ω (n + 1) = Q} =
      (epMeasure α θ).real {ω | ω n = Q.restrict (icc_subset_succ n)} *
        (crpStepPMF α θ n (Q.restrict (icc_subset_succ n)) Q).toReal := by
  have h1 : ∫ ω, Set.indicator {Q} (fun _ : PartitionN (n + 1) ↦ (1 : ℝ)) (ω (n + 1))
      ∂epMeasure α θ = (epMeasure α θ).real {ω | ω (n + 1) = Q} := by
    have hind : (fun ω : EPΩ ↦ Set.indicator {Q} (fun _ : PartitionN (n + 1) ↦ (1 : ℝ))
        (ω (n + 1))) = Set.indicator {ω : EPΩ | ω (n + 1) = Q} (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator]
    have hmeas : MeasurableSet {ω : EPΩ | ω (n + 1) = Q} :=
      (measurable_pi_apply (n + 1)) (measurableSet_singleton Q)
    rw [hind, integral_indicator_const 1 hmeas, smul_eq_mul, mul_one]
  have hinner : ∀ P : PartitionN n,
      (∫ Q_1, Set.indicator {Q} (fun _ : PartitionN (n + 1) ↦ (1 : ℝ)) Q_1
        ∂(crpStepPMF α θ n P).toMeasure) = (crpStepPMF α θ n P Q).toReal := by
    intro P
    rw [integral_indicator_const 1 (measurableSet_singleton Q), smul_eq_mul, mul_one,
      measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton Q)]
  rw [← h1, integral_eval_succ,
    integral_comp_eval_eq_sum α θ n (fun P ↦
      ∫ Q_1, Set.indicator {Q} (fun _ : PartitionN (n + 1) ↦ (1 : ℝ)) Q_1
        ∂(crpStepPMF α θ n P).toMeasure)]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Q.restrict (icc_subset_succ n))]
  · intro P _ hne
    rw [crpStepPMF_eq_zero_of_restrict_ne hα0 hα1 hθ n P Q hne.symm, ENNReal.toReal_zero, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma parts_partitionN_zero (Q : PartitionN 0) : Q.parts = {{1}} := by
  have hsub : Q.parts ⊆ {{1}} := by
    intro C hC
    rw [Finset.mem_singleton]
    have hle : C ⊆ {1} := by simpa using Q.le hC
    rcases Finset.subset_singleton_iff.1 hle with rfl | rfl
    · exact False.elim (Q.ne_empty hC rfl)
    · rfl
  obtain ⟨C, hC⟩ := Q.parts_nonempty (by decide)
  exact hsub.antisymm (Finset.singleton_subset_iff.2 (Finset.mem_singleton.1 (hsub hC) ▸ hC))

lemma partitionN_zero_eq (P Q : PartitionN 0) : P = Q := by
  ext C; rw [parts_partitionN_zero P, parts_partitionN_zero Q]

lemma measureReal_eval_eq {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    ∀ (m : ℕ) (Q : PartitionN m),
      (epMeasure α θ).real {ω | ω m = Q} =
        α ^ (Q.parts.card - 1) *
          (ascPochhammer ℝ (Q.parts.card - 1)).eval (θ / α + 1) /
          (ascPochhammer ℝ m).eval (θ + 1) *
          ∏ C ∈ Q.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α)
  | 0, Q => by
    have huniv : {ω : EPΩ | ω 0 = Q} = Set.univ := by
      ext ω; simp [partitionN_zero_eq (ω 0) Q]
    have hcard : Q.parts.card = 1 := by rw [parts_partitionN_zero Q, Finset.card_singleton]
    have huniv_real : (epMeasure α θ).real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, huniv_real, hcard, parts_partitionN_zero Q]
    simp
  | m + 1, Q => by
    rw [measureReal_eval_succ_eq hα0 hα1 hθ m Q]
    set P := Q.restrict (icc_subset_succ m)
    rw [measureReal_eval_eq hα0 hα1 hθ m P]
    have hden_pos : 0 < (ascPochhammer ℝ m).eval (θ + 1) :=
      ascPochhammer_pos m (θ + 1) (by linarith)
    have hden_succ : (ascPochhammer ℝ (m + 1)).eval (θ + 1) =
        (ascPochhammer ℝ m).eval (θ + 1) * ((m + 1 : ℝ) + θ) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
      ring
    rcases exists_eq_new_or_join m Q with hnew | ⟨C, hCP, hjoin⟩
    · rw [hnew, crpStepPMF_newBlock hα0 hα1 hθ m P, crpNewWeight, card_newBlockPartition,
        newBlockPartition_parts, Finset.prod_insert (fun hmem ↦ notMem_of_mem_parts hmem
          (Finset.mem_singleton_self _))]
      have hcardP : 1 ≤ P.parts.card := card_parts_pos P
      have hsub1 : P.parts.card + 1 - 1 = (P.parts.card - 1) + 1 := by omega
      have hsub2 : ((P.parts.card - 1 : ℕ) : ℝ) = (P.parts.card : ℝ) - 1 := by
        rw [Nat.cast_sub hcardP, Nat.cast_one]
      rw [hsub1, pow_succ, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, hsub2, hden_succ]
      simp only [Finset.card_singleton, Nat.sub_self, ascPochhammer_zero, Polynomial.eval_one,
        one_mul]
      have hα_ne : α ≠ 0 := hα0.ne'
      have hden_ne : (ascPochhammer ℝ m).eval (θ + 1) ≠ 0 := hden_pos.ne'
      have hm_ne : (m + 1 : ℝ) + θ ≠ 0 := (crp_denom_pos hα1 hθ m).ne'
      field_simp [hα_ne, hden_ne, hm_ne]
      ring
    · rw [hjoin, crpStepPMF_joinBlock hα0 hα1 hθ m P C hCP, crpJoinWeight,
        card_joinBlockPartition, joinBlockPartition_parts,
        Finset.prod_insert (insert_notMem_erase m P C),
        ← Finset.prod_erase_mul P.parts _ hCP, hden_succ]
      have hC_pos : 1 ≤ C.card := card_part_pos hCP
      have hins_card : (insert (m + 2) C).card = C.card + 1 :=
        Finset.card_insert_of_notMem (notMem_of_mem_parts hCP)
      have hsub1 : C.card + 1 - 1 = (C.card - 1) + 1 := by omega
      have hsub2 : ((C.card - 1 : ℕ) : ℝ) = (C.card : ℝ) - 1 := by
        rw [Nat.cast_sub hC_pos, Nat.cast_one]
      rw [hins_card, hsub1, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, hsub2]
      have hden_ne : (ascPochhammer ℝ m).eval (θ + 1) ≠ 0 := hden_pos.ne'
      have hm_ne : (m + 1 : ℝ) + θ ≠ 0 := (crp_denom_pos hα1 hθ m).ne'
      field_simp [hden_ne, hm_ne]
      ring

/-- Exact probability mass of a single finite partition `Q` of $\{1, \ldots, n\}$ under
$\mathbb{P}_{\alpha,\theta}$ for $1 \le n$, $\alpha \in (0, 1)$, and $\theta > -\alpha$. -/
theorem measureReal_partitionAt_eq {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) (Q : Finpartition (Finset.Icc 1 n)) :
    (epMeasure α θ).real {ω | partitionAt n ω = Q} =
      α ^ (Q.parts.card - 1) *
        (ascPochhammer ℝ (Q.parts.card - 1)).eval (θ / α + 1) /
        (ascPochhammer ℝ (n - 1)).eval (θ + 1) *
        ∏ C ∈ Q.parts, (ascPochhammer ℝ (C.card - 1)).eval (1 - α) := by
  cases n with
  | zero => omega
  | succ m => exact measureReal_eval_eq hα0 hα1 hθ m Q

end Papers.arxiv_2503_06783
