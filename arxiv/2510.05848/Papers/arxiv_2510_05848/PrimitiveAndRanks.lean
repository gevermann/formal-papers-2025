module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05848.BilinearRepresentation

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FinCases

/-!
# Ascendant Rank-Sequence Criterion and $\Lambda_4$ Incompleteness Counterexample

This module develops the ascendant matrix rank-sequence non-isomorphism criterion over
$\mathbb{F}_2 = \mathrm{ZMod}\,2$ together with the $\Lambda_4$ incompleteness counterexample:

1. **Ascendant rank-sequence criterion (`ascendantRankSeq`,
   `isEmpty_ringEquiv_of_ascendantRankSeq_ne`)**: The sorted sequence of matrix ranks of the
   $2^k - 1$ nonzero matrices in $\mathcal{B} \le \Lambda_m$ is invariant under
   $\mathrm{GL}(m, \mathbb{F}_2)$-congruence, providing a non-isomorphism criterion for binary
   alternating algebras.
2. **Incompleteness counterexample in $\Lambda_4$ (`exampleSeqB`, `exampleSeqC`,
   `not_areCongruentAltSubspaces_example`)**: The $3$-dimensional subspaces
   $\mathcal{B} = \langle E_{14}, E_{23}, E_{13} + E_{24} \rangle$ and
   $\mathcal{C} = \langle E_{12}, E_{23}, E_{13} + E_{24} \rangle$ in $\Lambda_4$ share the
   exact ascendant rank sequence $(2, 2, 2, 4, 4, 4, 4)$ yet are not congruent (hence induce
   non-isomorphic binary alternating algebras on $\mathbb{F}_2^4 \oplus \mathbb{F}_2^3$), since
   $\mathcal{B}$ contains a $2$-dimensional plane of rank sequence $(2, 2, 4)$ whereas every
   $2$-dimensional plane in $\mathcal{C}$ has rank sequence $(2, 2, 2)$ or $(2, 4, 4)$.

## Main declarations

* `ascendantRankSeq`, `ascendantRankSeq_pairwise_le`, `ascendantRankSeq_length`,
  `rank_altMatrixCongrEquiv`, `ascendantRankSeq_map_altMatrixCongrEquiv`,
  `isEmpty_ringEquiv_of_ascendantRankSeq_ne`: ascendant rank sequence and non-isomorphism theorem.
* `exampleSeqB`, `exampleSeqC`, `exampleSubspaceB`, `exampleSubspaceC`,
  `example_nondegenerate`, `ascendantRankSeq_example_eq`,
  `not_areCongruentAltSubspaces_example`, `isEmpty_ringEquiv_example`: $\Lambda_4$
  counterexample showing rank sequences do not completely classify binary alternating algebras.

## Source correspondence

Corresponds to `SmallBibracesClassification.tex` (`arXiv:2510.05848`
v1):
* Section 3.2 (Ranks criterion, lines 347–409, Theorem `\label{ranks}`,
  Example `\label{example}`, Table `\label{tab:ranks}`): `ascendantRankSeq`,
  `ascendantRankSeq_pairwise_le`, `ascendantRankSeq_length`, `rank_altMatrixCongrEquiv`,
  `ascendantRankSeq_map_altMatrixCongrEquiv`, `isEmpty_ringEquiv_of_ascendantRankSeq_ne`,
  `exampleSeqB`, `exampleSeqC`, `exampleSubspaceB`, `exampleSubspaceC`,
  `example_nondegenerate`, `ascendantRankSeq_example_eq`,
  `not_areCongruentAltSubspaces_example`, `isEmpty_ringEquiv_example`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### Ascendant Rank-Sequence Criterion and $\Lambda_4$ Incompleteness Counterexample -/

section AscendantRankSequence

/-- The **ascendant sequence of matrix ranks** of a subspace $\mathcal{B} \le \Lambda_m$, defined
as the nondecreasing sorted list of `B.1.rank` over all nonzero $0 \ne B \in \mathcal{B}$. -/
@[expose] noncomputable def ascendantRankSeq {m : ℕ}
    (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) : List ℕ :=
  by
    classical
    exact (Multiset.map (fun B : ℬ ↦ B.1.1.rank)
      (Finset.univ.filter (fun B : ℬ ↦ B ≠ 0)).val).sort (· ≤ ·)

/-- Characterization of `ascendantRankSeq ℬ` as the sorted list of matrix ranks pushed along an
equivalence `e : α ≃ ℬ` preserving nonzero elements. -/
theorem ascendantRankSeq_eq_sort_of_equiv {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [Zero α] {ℬ : Submodule (ZMod 2) (AltMatrixF2 m)} (e : α ≃ ℬ)
    (he0 : ∀ a : α, e a ≠ 0 ↔ a ≠ 0) :
    ascendantRankSeq ℬ =
      (Multiset.map (fun a : α ↦ (e a).1.1.rank)
        (Finset.univ.filter (fun a : α ↦ a ≠ 0)).val).sort (· ≤ ·) := by
  classical
  have hfin :
      Finset.univ.filter (fun B : ℬ ↦ B ≠ 0) =
        (Finset.univ.filter (fun a : α ↦ a ≠ 0)).map e.toEmbedding := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hB
      refine ⟨e.symm B, ?_, e.apply_symm_apply B⟩
      rw [← he0, e.apply_symm_apply]
      exact hB
    · rintro ⟨a, ha, rfl⟩
      exact (he0 a).mpr ha
  have hmult :
      Multiset.map (fun B : ℬ ↦ B.1.1.rank)
          (Finset.univ.filter (fun B : ℬ ↦ B ≠ 0)).val =
        Multiset.map (fun a : α ↦ (e a).1.1.rank)
          (Finset.univ.filter (fun a : α ↦ a ≠ 0)).val := by
    rw [hfin, Finset.map_val, Multiset.map_map]
    rfl
  simp only [ascendantRankSeq, hmult]

/-- The ascendant rank sequence of any subspace $\mathcal{B} \le \Lambda_m$ is sorted in
nondecreasing order ($r_1 \le r_2 \le \dots \le r_{2^k - 1}$). -/
theorem ascendantRankSeq_pairwise_le {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    (ascendantRankSeq ℬ).Pairwise (· ≤ ·) := by
  classical
  simp [ascendantRankSeq]

/-- The length of the ascendant rank sequence of a $k$-dimensional subspace $\mathcal{B} \le
\Lambda_m$ is $2^k - 1$. -/
theorem ascendantRankSeq_length {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    (ascendantRankSeq ℬ).length = 2 ^ Module.finrank (ZMod 2) ℬ - 1 := by
  classical
  simp only [ascendantRankSeq, Multiset.length_sort, Multiset.card_map, Finset.card_val]
  have hsub : Finset.univ.filter (fun B : ℬ ↦ B ≠ 0) = Finset.univ \ ({0} : Finset ℬ) := by
    ext B; simp
  have hcard_B : Fintype.card ℬ = 2 ^ Module.finrank (ZMod 2) ℬ := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) ℬ).equivFun.toEquiv,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton, hcard_B]

/-- Congruence $B \mapsto A B A^{\mathsf{T}}$ preserves the matrix rank of every $B \in \Lambda_m$.
-/
theorem rank_altMatrixCongrEquiv {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (B : AltMatrixF2 m) :
    (altMatrixCongrEquiv A B).1.rank = B.1.rank := by
  rw [coe_altMatrixCongrEquiv_apply]
  have h1 : (A.val * B.1 * A.valᵀ).rank = (B.1 * A.valᵀ).rank := by
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_invertible A.val)
  have hAT : IsUnit A.valᵀ.det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_det_of_invertible A.val
  rw [h1]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ hAT

/-- Congruence preserves the ascendant sequence of matrix ranks of a subspace
$\mathcal{B} \le \Lambda_m$. -/
theorem ascendantRankSeq_map_altMatrixCongrEquiv {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    ascendantRankSeq (ℬ.map (altMatrixCongrEquiv A).toLinearMap) = ascendantRankSeq ℬ := by
  classical
  let eSub : ℬ ≃ₗ[ZMod 2] ℬ.map (altMatrixCongrEquiv A).toLinearMap :=
    (altMatrixCongrEquiv A).submoduleMap ℬ
  have hmult :
      Multiset.map (fun C : ℬ.map (altMatrixCongrEquiv A).toLinearMap ↦ C.1.1.rank)
          (Finset.univ.filter
            (fun C : ℬ.map (altMatrixCongrEquiv A).toLinearMap ↦ C ≠ 0)).val =
        Multiset.map (fun B : ℬ ↦ B.1.1.rank)
          (Finset.univ.filter (fun B : ℬ ↦ B ≠ 0)).val := by
    have hmap_filter :
        (Finset.univ.filter (fun C : ℬ.map (altMatrixCongrEquiv A).toLinearMap ↦ C ≠ 0)).val =
          Multiset.map eSub.toEquiv (Finset.univ.filter (fun B : ℬ ↦ B ≠ 0)).val := by
      have hfin :
          Finset.univ.filter (fun C : ℬ.map (altMatrixCongrEquiv A).toLinearMap ↦ C ≠ 0) =
            (Finset.univ.filter (fun B : ℬ ↦ B ≠ 0)).map eSub.toEquiv.toEmbedding := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        refine ⟨fun hC ↦ ⟨eSub.symm C,
          fun h0 ↦ hC (by rw [← eSub.apply_symm_apply C, h0, map_zero]),
          eSub.apply_symm_apply C⟩, ?_⟩
        rintro ⟨B, hB, rfl⟩ h0
        exact hB (eSub.injective (by simpa using h0))
      rw [hfin, Finset.map_val]
      rfl
    rw [hmap_filter, Multiset.map_map]
    refine Multiset.map_congr rfl fun B _ ↦ ?_
    change (altMatrixCongrEquiv A B.1).1.rank = B.1.1.rank
    exact rank_altMatrixCongrEquiv A B.1
  simp only [ascendantRankSeq, hmult]

/-- **Ascendant Rank-Sequence Non-Isomorphism Theorem**: if the subspaces
$\langle B_1, \dots, B_d \rangle$ and $\langle C_1, \dots, C_d \rangle$ in $\Lambda_m$ have
different ascendant sequences of matrix ranks, then the corresponding binary alternating algebras
are not isomorphic. -/
theorem isEmpty_ringEquiv_of_ascendantRankSeq_ne {m d : ℕ}
    {B C : Fin d → AltMatrixF2 m}
    (hB : (altHorizConcat B).rank = m) (hC : (altHorizConcat C).rank = m)
    (hranks : ascendantRankSeq (Submodule.span (ZMod 2) (Set.range B)) ≠
      ascendantRankSeq (Submodule.span (ZMod 2) (Set.range C))) :
    IsEmpty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices C).AlgSpace) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨A, hA⟩ := (nonempty_ringEquiv_iff_areCongruentAltSubspaces hB hC).mp ⟨f⟩
  have heq := ascendantRankSeq_map_altMatrixCongrEquiv A (Submodule.span (ZMod 2) (Set.range C))
  rw [hA] at heq
  exact hranks heq

/-- First $3$-tuple of binary skew-symmetric matrices in $\Lambda_4$ from Example `\label{example}`:
$(E_{14}, E_{23}, E_{13} + E_{24})$ in $0$-based indexing `(0,3), (1,2), (0,2)+(1,3)`. -/
@[expose] def exampleSeqB : Fin 3 → AltMatrixF2 4 :=
  ![stdAltBasisF2 0 3, stdAltBasisF2 1 2, stdAltBasisF2 0 2 + stdAltBasisF2 1 3]

/-- Second $3$-tuple of binary skew-symmetric matrices in $\Lambda_4$ from Example
`\label{example}`: $(E_{12}, E_{23}, E_{13} + E_{24})$ in $0$-based indexing
`(0,1), (1,2), (0,2)+(1,3)`. -/
@[expose] def exampleSeqC : Fin 3 → AltMatrixF2 4 :=
  ![stdAltBasisF2 0 1, stdAltBasisF2 1 2, stdAltBasisF2 0 2 + stdAltBasisF2 1 3]

/-- The $3$-dimensional subspace $\mathcal{B} = \langle E_{14}, E_{23}, E_{13} + E_{24} \rangle \le
\Lambda_4$. -/
@[expose] def exampleSubspaceB : Submodule (ZMod 2) (AltMatrixF2 4) :=
  Submodule.span (ZMod 2) (Set.range exampleSeqB)

/-- The $3$-dimensional subspace $\mathcal{C} = \langle E_{12}, E_{23}, E_{13} + E_{24} \rangle \le
\Lambda_4$. -/
@[expose] def exampleSubspaceC : Submodule (ZMod 2) (AltMatrixF2 4) :=
  Submodule.span (ZMod 2) (Set.range exampleSeqC)

private lemma rank_eq_two_of_cols {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (j₁ j₂ : Fin 4)
    (hc₁ : (fun i ↦ M i j₁) ≠ 0) (hc₂ : (fun i ↦ M i j₂) ≠ 0)
    (hne : (fun i ↦ M i j₁) ≠ (fun i ↦ M i j₂))
    (hcols : ∀ j : Fin 4, ∃ a b : ZMod 2,
      (fun i ↦ M i j) = a • (fun i ↦ M i j₁) + b • (fun i ↦ M i j₂)) :
    M.rank = 2 := by
  let c₁ : Fin 4 → ZMod 2 := fun i ↦ M i j₁
  let c₂ : Fin 4 → ZMod 2 := fun i ↦ M i j₂
  have hrng : LinearMap.range (Matrix.mulVecLin M) =
      Submodule.span (ZMod 2) (Set.range ![c₁, c₂]) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change M *ᵥ v ∈ Submodule.span (ZMod 2) (Set.range ![c₁, c₂])
      have hv : M *ᵥ v = ∑ j : Fin 4, v j • (fun i ↦ M i j) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hv]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      obtain ⟨a, b, hj⟩ := hcols j
      rw [hj]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · refine ⟨Pi.single j₁ 1, ?_⟩
        ext i
        change (M *ᵥ Pi.single j₁ 1) i = c₁ i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₁
          (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ absurd (Finset.mem_univ j₁) h)]
        simp [c₁]
      · refine ⟨Pi.single j₂ 1, ?_⟩
        ext i
        change (M *ᵥ Pi.single j₂ 1) i = c₂ i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₂
          (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ absurd (Finset.mem_univ j₂) h)]
        simp [c₂]
  have hli : LinearIndependent (ZMod 2) ![c₁, c₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hg0 : g 0 = 0 ∨ g 0 = 1 := by generalize g 0 = x; revert x; decide
    have hg1 : g 1 = 0 ∨ g 1 = 1 := by generalize g 1 = x; revert x; decide
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> rw [h0, h1] at hg
    · intro k; fin_cases k <;> simp [h0, h1]
    · rw [zero_smul, one_smul, zero_add] at hg
      change c₂ = 0 at hg
      exact absurd hg hc₂
    · rw [one_smul, zero_smul, add_zero] at hg
      change c₁ = 0 at hg
      exact absurd hg hc₁
    · rw [one_smul, one_smul] at hg
      change c₁ + c₂ = 0 at hg
      exact absurd (BinaryBibrace.eq_of_add_eq_zero_of_zmod_two hg) hne
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M)) = 2
  rw [hrng, finrank_span_eq_card hli, Fintype.card_fin]

private lemma rank_eq_four_of_mul_eq_one (M N : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hMN : M * N = 1) : M.rank = 4 := by
  have hsurj : LinearMap.range (Matrix.mulVecLin M) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    exact ⟨N *ᵥ y, by change M *ᵥ (N *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]⟩
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M)) = 4
  rw [hsurj, finrank_top, Module.finrank_fin_fun]

private noncomputable def linearEquivSpanOfLI {n m : ℕ} (seq : Fin n → AltMatrixF2 m)
    (hli : LinearIndependent (ZMod 2) seq) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Submodule.span (ZMod 2) (Set.range seq) :=
  LinearEquiv.ofBijective
    ((Fintype.linearCombination (ZMod 2) seq).codRestrict _ fun c ↦ by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    ⟨fun c₁ c₂ h ↦ by
        have h0 : Fintype.linearCombination (ZMod 2) seq (c₁ - c₂) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val h
        ext i
        rw [← sub_eq_zero]
        exact Fintype.linearIndependent_iff.mp hli (c₁ - c₂) h0 i,
      fun ⟨x, hx⟩ ↦ by
        rw [← Fintype.range_linearCombination] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨c, rfl⟩⟩

private lemma linearEquivSpanOfLI_coe {n m : ℕ} (seq : Fin n → AltMatrixF2 m)
    (hli : LinearIndependent (ZMod 2) seq) (c : Fin n → ZMod 2) :
    (linearEquivSpanOfLI seq hli c).1 = Fintype.linearCombination (ZMod 2) seq c :=
  rfl

private lemma multiset_map_filter_ne_zero {α β : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid α] [Module (ZMod 2) α] [Fintype β] [DecidableEq β] [AddCommMonoid β]
    [Module (ZMod 2) β] (e : α ≃ₗ[ZMod 2] β) :
    (Finset.univ.filter (fun y : β ↦ y ≠ 0)).val =
      Multiset.map e.toEquiv (Finset.univ.filter (fun x : α ↦ x ≠ 0)).val := by
  have hfin :
      Finset.univ.filter (fun y : β ↦ y ≠ 0) =
        (Finset.univ.filter (fun x : α ↦ x ≠ 0)).map e.toEquiv.toEmbedding := by
    refine Finset.ext fun y ↦ ?_
    rw [Finset.mem_filter, Finset.mem_map]
    refine ⟨fun ⟨_, hy⟩ ↦
      ⟨e.symm y, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h0 ↦ hy (by rw [← e.apply_symm_apply y, h0, map_zero])⟩,
        e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    refine ⟨Finset.mem_univ _, fun h0 ↦
      (Finset.mem_filter.mp hx).2 (e.injective (h0.trans (map_zero e).symm))⟩
  rw [hfin, Finset.map_val]
  rfl

private lemma multiset_sort_le_eq {M : Multiset ℕ} {L : List ℕ}
    (hperm : M = (L : Multiset ℕ)) (hsorted : L.Pairwise (· ≤ ·)) :
    M.sort (· ≤ ·) = L :=
  List.Perm.eq_of_pairwise'
    (Multiset.pairwise_sort M (· ≤ ·)) hsorted
    (Multiset.coe_eq_coe.mp ((Multiset.sort_eq M (· ≤ ·)).trans hperm))

/-- Both $\mathcal{B}$ and $\mathcal{C}$ in Example `\label{example}` are nondegenerate
subspaces of $\Lambda_4$. -/
theorem example_nondegenerate :
    (altHorizConcat exampleSeqB).rank = 4 ∧ (altHorizConcat exampleSeqC).rank = 4 := by
  rw [rank_altHorizConcat_eq_iff_radical_eq_bot, rank_altHorizConcat_eq_iff_radical_eq_bot,
    Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    · rw [mem_altSeqRadical_iff] at hx
      fin_cases x
      · ext i; fin_cases i <;> rfl
      all_goals (exfalso; revert hx; decide)

private lemma rank_exampleSeqB (c : Fin 3 → ZMod 2) (hc : c ≠ 0) :
    (Fintype.linearCombination (ZMod 2) exampleSeqB c).1.rank =
      if c ∈ ({![1, 0, 0], ![0, 1, 0], ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)) then 2 else 4 := by
  have hc0 : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = x; revert x; decide
  have hc1 : c 1 = 0 ∨ c 1 = 1 := by generalize c 1 = x; revert x; decide
  have hc2 : c 2 = 0 ∨ c 2 = 1 := by generalize c 2 = x; revert x; decide
  have hc_eq : c = ![c 0, c 1, c 2] := by ext i; fin_cases i <;> rfl
  rw [hc_eq] at hc ⊢
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
    simp only [h0, h1, h2] at hc ⊢
  · exact absurd (by simp) hc
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · rw [ite_eq_left (by decide)]
    refine rank_eq_two_of_cols 1 2 (by decide) (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · rw [ite_eq_left (by decide)]
    refine rank_eq_two_of_cols 0 3 (by decide) (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · rw [ite_eq_left (by decide)]
    refine rank_eq_two_of_cols 0 2 (by decide) (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩

private lemma rank_exampleSeqC (c : Fin 3 → ZMod 2) (hc : c ≠ 0) :
    (Fintype.linearCombination (ZMod 2) exampleSeqC c).1.rank =
      if c ∈ ({![1, 0, 0], ![0, 1, 0], ![1, 1, 0]} : Finset (Fin 3 → ZMod 2)) then 2 else 4 := by
  have hc0 : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = x; revert x; decide
  have hc1 : c 1 = 0 ∨ c 1 = 1 := by generalize c 1 = x; revert x; decide
  have hc2 : c 2 = 0 ∨ c 2 = 1 := by generalize c 2 = x; revert x; decide
  have hc_eq : c = ![c 0, c 1, c 2] := by ext i; fin_cases i <;> rfl
  rw [hc_eq] at hc ⊢
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
    simp only [h0, h1, h2] at hc ⊢
  · exact absurd (by simp) hc
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · rw [ite_eq_left (by decide)]
    refine rank_eq_two_of_cols 1 2 (by decide) (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · rw [ite_eq_left (by decide)]
    refine rank_eq_two_of_cols 0 1 (by decide) (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  · rw [ite_eq_left (by decide)]
    refine rank_eq_two_of_cols 0 1 (by decide) (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
    · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
    · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
  · rw [ite_eq_right (by decide)]
    exact rank_eq_four_of_mul_eq_one _ !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 1; 1, 1, 1, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Both $\mathcal{B}$ and $\mathcal{C}$ in Example `\label{example}` have the same ascendant
rank sequence $(2, 2, 2, 4, 4, 4, 4)$. -/
theorem ascendantRankSeq_example_eq :
    ascendantRankSeq exampleSubspaceB = [2, 2, 2, 4, 4, 4, 4] ∧
      ascendantRankSeq exampleSubspaceC = [2, 2, 2, 4, 4, 4, 4] := by
  have hliB : LinearIndependent (ZMod 2) exampleSeqB := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h03 := congrFun (congrFun (congrArg Subtype.val hg) 0) 3
    have h12 := congrFun (congrFun (congrArg Subtype.val hg) 1) 2
    have h02 := congrFun (congrFun (congrArg Subtype.val hg) 0) 2
    simp [exampleSeqB, Fin.sum_univ_three] at h03 h12 h02
    intro i; fin_cases i <;> simp [h03, h12, h02]
  have hliC : LinearIndependent (ZMod 2) exampleSeqC := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 := congrFun (congrFun (congrArg Subtype.val hg) 0) 1
    have h12 := congrFun (congrFun (congrArg Subtype.val hg) 1) 2
    have h02 := congrFun (congrFun (congrArg Subtype.val hg) 0) 2
    simp [exampleSeqC, Fin.sum_univ_three] at h01 h12 h02
    intro i; fin_cases i <;> simp [h01, h12, h02]
  let eB : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] exampleSubspaceB :=
    linearEquivSpanOfLI exampleSeqB hliB
  let eC : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] exampleSubspaceC :=
    linearEquivSpanOfLI exampleSeqC hliC
  have hseqB :
      ascendantRankSeq exampleSubspaceB =
        (Multiset.map (fun c : Fin 3 → ZMod 2 ↦
            if c ∈ ({![1, 0, 0], ![0, 1, 0], ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)) then 2 else 4)
          (Finset.univ.filter (fun c : Fin 3 → ZMod 2 ↦ c ≠ 0)).val).sort (· ≤ ·) := by
    classical
    simp only [ascendantRankSeq]
    congr 1
    rw [multiset_map_filter_ne_zero eB, Multiset.map_map]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hc)).2
    have heB_c : (eB c).1 = Fintype.linearCombination (ZMod 2) exampleSeqB c := rfl
    change (eB c).1.1.rank = _
    rw [heB_c]
    exact rank_exampleSeqB c hc0
  have hseqC :
      ascendantRankSeq exampleSubspaceC =
        (Multiset.map (fun c : Fin 3 → ZMod 2 ↦
            if c ∈ ({![1, 0, 0], ![0, 1, 0], ![1, 1, 0]} : Finset (Fin 3 → ZMod 2)) then 2 else 4)
          (Finset.univ.filter (fun c : Fin 3 → ZMod 2 ↦ c ≠ 0)).val).sort (· ≤ ·) := by
    classical
    simp only [ascendantRankSeq]
    congr 1
    rw [multiset_map_filter_ne_zero eC, Multiset.map_map]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hc)).2
    have heC_c : (eC c).1 = Fintype.linearCombination (ZMod 2) exampleSeqC c := rfl
    change (eC c).1.1.rank = _
    rw [heC_c]
    exact rank_exampleSeqC c hc0
  rw [hseqB, hseqC]
  refine ⟨multiset_sort_le_eq (by decide) (by decide), multiset_sort_le_eq (by decide) (by decide)⟩

/-- **Incompleteness Counterexample**: $\mathcal{B}$ and $\mathcal{C}$ in
$\Lambda_4$ are not congruent under $\mathrm{GL}(4, \mathbb{F}_2)$ (and hence their induced
binary alternating algebras on $\mathbb{F}_2^4 \oplus \mathbb{F}_2^3$ are not isomorphic), even
though both share the ascendant rank sequence $(2, 2, 2, 4, 4, 4, 4)$. -/
theorem not_areCongruentAltSubspaces_example :
    ¬ AreCongruentAltSubspaces exampleSubspaceB exampleSubspaceC := by
  classical
  rintro ⟨A, hA⟩
  let P0 : Submodule (ZMod 2) (AltMatrixF2 4) :=
    Submodule.span (ZMod 2) {stdAltBasisF2 0 3, stdAltBasisF2 1 2}
  have hP0_le : P0 ≤ exampleSubspaceB := by
    rw [Submodule.span_le]
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  let Q : Submodule (ZMod 2) (AltMatrixF2 4) :=
    P0.map (altMatrixCongrEquiv A⁻¹).toLinearMap
  have hQ_le : Q ≤ exampleSubspaceC := by
    rw [← hA] at hP0_le
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hX
    obtain ⟨Z, hZ, hZY⟩ := Submodule.mem_map.mp (hP0_le hY)
    convert hZ using 1
    rw [← hZY]
    simp only [LinearEquiv.coe_coe]
    apply Subtype.ext
    have h1 : A⁻¹.val * A.val = 1 := Units.inv_mul A
    have h2 : A.valᵀ * A⁻¹.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc
      A⁻¹.val * (A.val * Z.1 * A.valᵀ) * A⁻¹.valᵀ =
          (A⁻¹.val * A.val) * Z.1 * (A.valᵀ * A⁻¹.valᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = Z.1 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hQ_seq : ascendantRankSeq Q = ascendantRankSeq P0 :=
    ascendantRankSeq_map_altMatrixCongrEquiv A⁻¹ P0
  have hP0_seq : ascendantRankSeq P0 = [2, 2, 4] := by
    have hli : LinearIndependent (ZMod 2) ![stdAltBasisF2 (0 : Fin 4) 3, stdAltBasisF2 1 2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h03 := congrFun (congrFun (congrArg Subtype.val hg) (0 : Fin 4)) (3 : Fin 4)
      have h12 := congrFun (congrFun (congrArg Subtype.val hg) (1 : Fin 4)) (2 : Fin 4)
      simp [Fin.sum_univ_two] at h03 h12
      intro i; fin_cases i <;> simp [h03, h12]
    have hP0_eq : P0 = Submodule.span (ZMod 2)
        (Set.range ![stdAltBasisF2 (0 : Fin 4) 3, stdAltBasisF2 1 2]) := by
      simp [P0, Matrix.range_cons, Set.pair_comm]
    let eP : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] P0 :=
      (linearEquivSpanOfLI ![stdAltBasisF2 (0 : Fin 4) 3, stdAltBasisF2 1 2] hli).trans
        (LinearEquiv.ofEq _ _ hP0_eq.symm)
    have hrankP : ∀ c : Fin 2 → ZMod 2, c ≠ 0 →
        (Fintype.linearCombination (ZMod 2)
          ![stdAltBasisF2 (0 : Fin 4) 3, stdAltBasisF2 1 2] c).1.rank =
          if c = ![1, 1] then 4 else 2 := by
      intro c hc
      have hc0 : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = x; revert x; decide
      have hc1 : c 1 = 0 ∨ c 1 = 1 := by generalize c 1 = x; revert x; decide
      have hc_eq : c = ![c 0, c 1] := by ext i; fin_cases i <;> rfl
      rw [hc_eq] at hc ⊢
      rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;>
        simp only [h0, h1] at hc ⊢
      · exact absurd (by simp) hc
      · rw [ite_eq_right (by decide)]
        refine rank_eq_two_of_cols 1 2 (by decide) (by decide) (by decide) fun j ↦ ?_
        fin_cases j
        · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
        · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
        · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
        · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
      · rw [ite_eq_right (by decide)]
        refine rank_eq_two_of_cols 0 3 (by decide) (by decide) (by decide) fun j ↦ ?_
        fin_cases j
        · exact ⟨1, 0, by ext i; fin_cases i <;> decide⟩
        · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
        · exact ⟨0, 0, by ext i; fin_cases i <;> decide⟩
        · exact ⟨0, 1, by ext i; fin_cases i <;> decide⟩
      · rw [ite_eq_left (by decide)]
        exact rank_eq_four_of_mul_eq_one _ !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
          (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    have hseq :
        ascendantRankSeq P0 =
          (Multiset.map (fun c : Fin 2 → ZMod 2 ↦ if c = ![1, 1] then 4 else 2)
            (Finset.univ.filter (fun c : Fin 2 → ZMod 2 ↦ c ≠ 0)).val).sort (· ≤ ·) := by
      simp only [ascendantRankSeq]
      congr 1
      rw [multiset_map_filter_ne_zero eP, Multiset.map_map]
      refine Multiset.map_congr rfl fun c hc ↦ ?_
      have hc0 : c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hc)).2
      have heP_c :
          (eP c).1 =
            Fintype.linearCombination (ZMod 2)
              ![stdAltBasisF2 (0 : Fin 4) 3, stdAltBasisF2 1 2] c := rfl
      change (eP c).1.1.rank = _
      rw [heP_c]
      exact hrankP c hc0
    rw [hseq]
    exact multiset_sort_le_eq (by decide) (by decide)
  have hQ_dim : Module.finrank (ZMod 2) Q = 2 := by
    have hlen := ascendantRankSeq_length Q
    rw [hQ_seq, hP0_seq] at hlen
    change 3 = 2 ^ Module.finrank (ZMod 2) Q - 1 at hlen
    have hpow : 2 ^ Module.finrank (ZMod 2) Q = 2 ^ 2 := by omega
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  -- Every 2-dimensional subspace of `exampleSubspaceC` has 1 or 3 matrices of rank 2, never 2.
  have hQ_rank2_count :
      ((Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2)).card) = 2 := by
    have hmem2 : ∀ M : Multiset ℕ, M.sort (· ≤ ·) = [2, 2, 4] → Multiset.count 2 M = 2 := by
      intro M hM
      have hperm : M = ([2, 2, 4] : Multiset ℕ) :=
        (Multiset.sort_eq M (· ≤ ·)).symm.trans (congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) hM)
      rw [hperm]
      decide
    have hc2 :
        Multiset.count 2
          (Multiset.map (fun X : Q ↦ X.1.1.rank)
            (Finset.univ.filter (fun X : Q ↦ X ≠ 0)).val) = 2 :=
      hmem2 _ (hQ_seq.trans hP0_seq)
    rw [Multiset.count_map, ← Finset.filter_val] at hc2
    have hfin_eq :
        Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2) =
          (Finset.univ.filter (fun X : Q ↦ X ≠ 0)).filter (fun a : Q ↦ 2 = a.1.1.rank) := by
      refine Finset.ext fun X ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3.symm⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3.symm⟩⟩
    exact (congrArg Finset.card hfin_eq).trans ((Finset.card_def _).trans hc2)
  -- Yet in `exampleSubspaceC`, the 3 rank-2 nonzero elements span a 2-dimensional plane, so any
  -- 2-dimensional subspace of `exampleSubspaceC` contains either all 3 or exactly 1 of them.
  let R2 : Finset (AltMatrixF2 4) :=
    {exampleSeqC 0, exampleSeqC 1, exampleSeqC 0 + exampleSeqC 1}
  have hC_rank2 : ∀ X ∈ exampleSubspaceC, X ≠ 0 → X.1.rank = 2 → X ∈ R2 := by
    intro X hX hX0 hrk
    rw [exampleSubspaceC, ← Fintype.range_linearCombination] at hX
    obtain ⟨c, rfl⟩ := hX
    have hc0 : c ≠ 0 := by rintro rfl; exact hX0 (map_zero _)
    have hrk_c := rank_exampleSeqC c hc0
    rw [hrk] at hrk_c
    split_ifs at hrk_c with hcR
    · have hceq : ∀ d ∈ ({![1, 0, 0], ![0, 1, 0], ![1, 1, 0]} : Finset (Fin 3 → ZMod 2)),
          Fintype.linearCombination (ZMod 2) exampleSeqC d ∈ R2 := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl <;>
          simp [R2, Fintype.linearCombination_apply, Fin.sum_univ_three, exampleSeqC]
      exact hceq c hcR
    · omega
  have hsub_R2 :
      (Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2)).image Subtype.val ⊆ R2 := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hY0, hrk⟩ := (Finset.mem_filter.mp hY).2
    exact hC_rank2 Y.1 (hQ_le Y.2) (fun h0 ↦ hY0 (Subtype.ext h0)) hrk
  have hcard_le3 : (Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2)).card ≤ 3 := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact (Finset.card_le_card hsub_R2).trans (by decide : R2.card ≤ 3)
  have hnot_three : (Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2)).card ≠ 3 := by
    omega
  -- If two distinct elements of `R2` belong to `Q`, their sum (the third element of `R2`) also
  -- belongs to `Q`, forcing at least 3 elements!
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hne12⟩ :=
    Finset.one_lt_card.mp
      (by omega : 1 < (Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2)).card)
  have hY₁_mem := hsub_R2 (Finset.mem_image_of_mem _ hY₁)
  have hY₂_mem := hsub_R2 (Finset.mem_image_of_mem _ hY₂)
  have hsum_mem : Y₁ + Y₂ ∈ Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h0
      exact hne12 (BinaryBibrace.eq_of_add_eq_zero_of_zmod_two h0)
    · have h12_R2 : (Y₁ + Y₂).1 ∈ R2 := by
        simp only [R2, Finset.mem_insert, Finset.mem_singleton] at hY₁_mem hY₂_mem ⊢
        rcases hY₁_mem with h1 | h1 | h1 <;> rcases hY₂_mem with h2 | h2 | h2
        · exact absurd (Subtype.ext (h1.trans h2.symm)) hne12
        · exact Or.inr (Or.inr (by simp [h1, h2]))
        · refine Or.inr (Or.inl (Subtype.ext ?_))
          simp [h1, h2, ← add_assoc, BinaryBibrace.add_self_eq_zero_of_zmod_two]
        · exact Or.inr (Or.inr (by simp [h1, h2, add_comm]))
        · exact absurd (Subtype.ext (h1.trans h2.symm)) hne12
        · refine Or.inl (Subtype.ext ?_)
          simp [h1, h2, add_left_comm, BinaryBibrace.add_self_eq_zero_of_zmod_two]
        · refine Or.inr (Or.inl (Subtype.ext ?_))
          simp [h1, h2, add_comm, ← add_assoc, BinaryBibrace.add_self_eq_zero_of_zmod_two]
        · refine Or.inl (Subtype.ext ?_)
          simp [h1, h2, add_comm, add_left_comm, BinaryBibrace.add_self_eq_zero_of_zmod_two]
        · exact absurd (Subtype.ext (h1.trans h2.symm)) hne12
      simp only [R2, Finset.mem_insert, Finset.mem_singleton] at h12_R2
      rcases h12_R2 with h | h | h <;> rw [h]
      · have h0 : exampleSeqC 0 = Fintype.linearCombination (ZMod 2) exampleSeqC ![1, 0, 0] := by
          simp [Fintype.linearCombination_apply, Fin.sum_univ_three]
        rw [h0, rank_exampleSeqC _ (by decide)]
        decide
      · have h1 : exampleSeqC 1 = Fintype.linearCombination (ZMod 2) exampleSeqC ![0, 1, 0] := by
          simp [Fintype.linearCombination_apply, Fin.sum_univ_three]
        rw [h1, rank_exampleSeqC _ (by decide)]
        decide
      · have h2 : exampleSeqC 0 + exampleSeqC 1 =
            Fintype.linearCombination (ZMod 2) exampleSeqC ![1, 1, 0] := by
          simp [Fintype.linearCombination_apply, Fin.sum_univ_three]
        rw [h2, rank_exampleSeqC _ (by decide)]
        decide
  have hthree :
      ({Y₁, Y₂, Y₁ + Y₂} : Finset Q) ⊆
        Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2) := by
    intro Z hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl
    · exact hY₁
    · exact hY₂
    · exact hsum_mem
  have hcard_ge3 : 3 ≤ (Finset.univ.filter (fun X : Q ↦ X ≠ 0 ∧ X.1.1.rank = 2)).card := by
    have h3 : ({Y₁, Y₂, Y₁ + Y₂} : Finset Q).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h
        have hY₁0 : 0 = Y₁ := by
          have hadd := congrArg (· + Y₂) h
          simpa [add_assoc, BinaryBibrace.add_self_eq_zero_of_zmod_two] using hadd
        exact (Finset.mem_filter.mp hY₁).2.1 hY₁0.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne12, fun h ↦ ?_⟩
        have hY₂0 : 0 = Y₂ := by
          have hadd := congrArg (Y₁ + ·) h
          simpa [← add_assoc, BinaryBibrace.add_self_eq_zero_of_zmod_two] using hadd
        exact (Finset.mem_filter.mp hY₂).2.1 hY₂0.symm
    exact h3 ▸ Finset.card_le_card hthree
  omega

/-- The binary alternating algebras on $\mathbb{F}_2^4 \oplus \mathbb{F}_2^3$ defined by
`exampleSeqB` and `exampleSeqC` are not isomorphic as rings. -/
theorem isEmpty_ringEquiv_example :
    IsEmpty ((alternatingAlgebraOpOfMatrices exampleSeqB).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices exampleSeqC).AlgSpace) := by
  refine ⟨fun f ↦ not_areCongruentAltSubspaces_example ?_⟩
  exact (nonempty_ringEquiv_iff_areCongruentAltSubspaces
    example_nondegenerate.1 example_nondegenerate.2).mp ⟨f⟩

end AscendantRankSequence

end Papers.arxiv_2510_05848
