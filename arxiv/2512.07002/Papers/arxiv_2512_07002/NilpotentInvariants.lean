module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.UpperAnnihilating
public import Papers.arxiv_2512_07002.DegenerationDefs

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Table 1 Invariants and Classification of Low-Dimensional Nilpotent Evolution Algebras

Computations of the nilpotency property (`IsNilpotentEvoAlg`), upper annihilating types
(`annihilatingType`), square dimensions (`NonAssocAlgebra.squareSubmodule`), derivation Lie algebra
dimensions (`TauCeti.derivationLieAlgebra`), and pairwise non-isomorphism across all 19 canonical
complex nilpotent evolution algebras of dimension `n ≤ 4` from Table 1 of Makhlouf and
Pérez-Rodríguez (`arXiv:2512.07002`), formalized under standard Lean axioms.

## Main declarations

- **Nilpotency**: `isNilpotentEvoAlg_of_strictlyUpper`, `isNilpotentEvoAlg_mu1_1`,
  `isNilpotentEvoAlg_mu2_1`, `isNilpotentEvoAlg_mu2_2`, `isNilpotentEvoAlg_mu3`,
  `isNilpotentEvoAlg_mu4`
- **Upper annihilating types**: `annBool`, `mem_upperAnnihilatingSeries_stdBasis_iff_annBool`,
  `annihilatingType_take`, `annihilatingType_mu1_1`, `annihilatingType_mu2_1_one`,
  `annihilatingType_mu2_1`, `annihilatingType_mu2_2`, `annihilatingType_mu3`,
  `annihilatingType_mu3_table1`, `annihilatingType_mu4`, `annihilatingType_mu4_table1`
- **Square dimensions**: `finrank_squareSubmodule_eq_finrank_span`, `finrank_squareSubmodule_mu1_1`,
  `finrank_squareSubmodule_mu2_1`, `finrank_squareSubmodule_mu2_2`, `finrank_squareSubmodule_mu3`,
  `finrank_squareSubmodule_mu4`
- **Derivation Lie algebras for `mu4` pairs**: `derivationEquiv_mu4_6`–`derivationEquiv_mu4_11`,
  `finrank_derivation_mu4_6`–`finrank_derivation_mu4_11`
- **Pairwise non-isomorphism**: `not_nonempty_algEquiv_mu2_1_mu2_2`,
  `pairwise_not_algEquiv_mu3`, `pairwise_not_algEquiv_mu4`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002`):
  - Table 1 (`\label{table:clas_nilp}`, lines 226–260): all invariants and pairwise separation
    for $\mu_{1,1}$, $\mu_{2,1}$–$\mu_{2,2}$, $\mu_{3,1}$–$\mu_{3,4}$, and
    $\mu_{4,1}$–$\mu_{4,12}$.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Support patterns and nilpotency of Table 1 algebras -/

section Nilpotency

private def supp3 (k : Fin 4) (i j : Fin 3) : Bool :=
  match k.val with
  | 0 => false
  | 1 => i.val == 0 && j.val == 1
  | 2 => (i.val == 0 || i.val == 1) && j.val == 2
  | _ => (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 2)

private theorem mu3_ne_zero_iff (k : Fin 4) (i j : Fin 3) :
    mu3 ℂ k i j ≠ 0 ↔ supp3 k i j = true := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [supp3]

private def supp4 (k : Fin 12) (i j : Fin 4) : Bool :=
  match k.val with
  | 0 => false
  | 1 => i.val == 0 && j.val == 1
  | 2 => (i.val == 0 || i.val == 1) && j.val == 2
  | 3 => (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 3)
  | 4 => (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 3)
  | 5 => (i.val == 0 || i.val == 1 || i.val == 2) && j.val == 3
  | 6 => (i.val == 0 && j.val == 1) || ((i.val == 1 || i.val == 2) && j.val == 3)
  | 7 => (i.val == 0 && (j.val == 1 || j.val == 2)) ||
      ((i.val == 1 || i.val == 2) && j.val == 3)
  | 8 => ((i.val == 0 || i.val == 1) && j.val == 2) || (i.val == 2 && j.val == 3)
  | 9 => (i.val == 0 && j.val == 2) || (i.val == 1 && (j.val == 2 || j.val == 3)) ||
      (i.val == 2 && j.val == 3)
  | 10 => (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 3)
  | _ => (i.val == 0 && (j.val == 1 || j.val == 2)) || (i.val == 1 && j.val == 2) ||
      (i.val == 2 && j.val == 3)

private theorem mu4_ne_zero_iff (k : Fin 12) (i j : Fin 4) :
    mu4 k i j ≠ 0 ↔ supp4 k i j = true := by
  fin_cases k
  · simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4, Complex.I_ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]
  · fin_cases i <;> fin_cases j <;> simp [supp4]

/-- Any evolution algebra `OfMatrix M` with strictly upper-triangular structure matrix `M`
(`M i j ≠ 0 → i < j`) belongs to $\mathcal{N}_n(K)$. -/
theorem isNilpotentEvoAlg_of_strictlyUpper {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j : Fin n, M i j ≠ 0 → i < j) :
    IsNilpotentEvoAlg K n (OfMatrix M) := by
  rw [isNilpotentEvoAlg_ofMatrix_iff]
  refine (isNilpotent_iff_exists_strictlyUpperTriangular (stdBasis M)
    (isNaturalBasis_stdBasis M)).mpr ⟨finCongr (Fintype.card_fin n).symm, fun i j hij ↦ ?_⟩
  rw [structureMatrix_stdBasis] at hij
  exact Fin.lt_def.mpr (h i j hij)

/-- $\mu_{1,1} \in \mathcal{N}_1(\mathbb{C})$ (Table 1). -/
theorem isNilpotentEvoAlg_mu1_1 : IsNilpotentEvoAlg ℂ 1 (OfMatrix (mu1_1 ℂ)) :=
  isNilpotentEvoAlg_of_strictlyUpper _ fun i j h ↦ by simp at h

/-- $\mu_{2,1} \in \mathcal{N}_2(\mathbb{C})$ (Table 1). -/
theorem isNilpotentEvoAlg_mu2_1 : IsNilpotentEvoAlg ℂ 2 (OfMatrix (mu2_1 ℂ)) :=
  isNilpotentEvoAlg_of_strictlyUpper _ fun i j h ↦ by simp at h

/-- $\mu_{2,2} \in \mathcal{N}_2(\mathbb{C})$ (Table 1). -/
theorem isNilpotentEvoAlg_mu2_2 : IsNilpotentEvoAlg ℂ 2 (OfMatrix (mu2_2 ℂ)) :=
  isNilpotentEvoAlg_of_strictlyUpper _ fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Every $\mu_{3,k}$ ($k \in \mathrm{Fin}\,4$) belongs to $\mathcal{N}_3(\mathbb{C})$ (Table 1).
-/
theorem isNilpotentEvoAlg_mu3 (k : Fin 4) : IsNilpotentEvoAlg ℂ 3 (OfMatrix (mu3 ℂ k)) :=
  isNilpotentEvoAlg_of_strictlyUpper _ fun i j h ↦ by
    rw [mu3_ne_zero_iff] at h
    revert k i j h; decide

/-- Every $\mu_{4,k}$ ($k \in \mathrm{Fin}\,12$) belongs to $\mathcal{N}_4(\mathbb{C})$ (Table 1).
-/
theorem isNilpotentEvoAlg_mu4 (k : Fin 12) : IsNilpotentEvoAlg ℂ 4 (OfMatrix (mu4 k)) :=
  isNilpotentEvoAlg_of_strictlyUpper _ fun i j h ↦ by
    rw [mu4_ne_zero_iff] at h
    revert k i j h; decide

end Nilpotency

/-! ### 2. Upper annihilating types of Table 1 algebras -/

section AnnihilatingTypes

/-- Recursive `Bool` predicate characterizing `stdBasis M i ∈ upperAnnihilatingSeries K (OfMatrix M)
k` from the nonzero-entry support matrix `supp`. -/
@[expose] def annBool {n : ℕ} (supp : Fin n → Fin n → Bool) : ℕ → Fin n → Bool
  | 0, _ => false
  | k + 1, i => (List.finRange n).all fun j ↦ !supp i j || annBool supp k j

@[simp] theorem annBool_zero {n : ℕ} (supp : Fin n → Fin n → Bool) (i : Fin n) :
    annBool supp 0 i = false := rfl

@[simp] theorem annBool_succ {n : ℕ} (supp : Fin n → Fin n → Bool) (k : ℕ) (i : Fin n) :
    annBool supp (k + 1) i = (List.finRange n).all fun j ↦ !supp i j || annBool supp k j := rfl

/-- Coordinate membership in `upperAnnihilatingSeries K (OfMatrix M) k` agrees with `annBool`
whenever `supp` tracks the nonzero entries of `M`. -/
theorem mem_upperAnnihilatingSeries_stdBasis_iff_annBool {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (supp : Fin n → Fin n → Bool)
    (hsupp : ∀ i j : Fin n, M i j ≠ 0 ↔ supp i j = true) (k : ℕ) (i : Fin n) :
    stdBasis M i ∈ NonAssocAlgebra.upperAnnihilatingSeries K (OfMatrix M) k ↔
      annBool supp k i = true := by
  induction k generalizing i with
  | zero =>
    simp only [NonAssocAlgebra.upperAnnihilatingSeries_zero, Submodule.mem_bot,
      (stdBasis M).ne_zero i, annBool_zero, Bool.false_eq_true]
  | succ k ih =>
    rw [mem_upperAnnihilatingSeries_succ_basis_iff (isNaturalBasis_stdBasis M),
      upperAnnihilatingSeries_eq_span (stdBasis M) (isNaturalBasis_stdBasis M) k,
      mem_span_image_iff_support_subset]
    simp only [Set.subset_def, Finset.mem_coe, mem_support_iff, ← structureMatrix_apply,
      structureMatrix_stdBasis, Set.mem_ofPred_eq, annBool_succ, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
    · by_cases hs : supp i j = true
      · exact Or.inr ((ih j).mp (h j ((hsupp i j).mpr hs)))
      · exact Or.inl (Bool.eq_false_iff.mpr hs)
    · rcases h j with hfalse | hann
      · exact absurd ((hsupp i j).mp hj) (by simp [hfalse])
      · exact (ih j).mpr hann

/-- Truncating `annihilatingType K A n` to length `r ≤ n` recovers `annihilatingType K A r`. -/
theorem annihilatingType_take {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {r n : ℕ} (hrn : r ≤ n) :
    (annihilatingType K A n).take r = annihilatingType K A r := by
  simp only [annihilatingType_def, ← List.map_take, List.take_range, Nat.min_eq_left hrn]

private def annCount {n : ℕ} (supp : Fin n → Fin n → Bool) (k : ℕ) : ℕ :=
  ((List.finRange n).filter (annBool supp k)).length

private def annTypeList {n : ℕ} (supp : Fin n → Fin n → Bool) (r : ℕ) : List ℕ :=
  (List.range r).map fun i ↦ annCount supp (i + 1) - annCount supp i

private theorem finrank_upperAnnihilatingSeries_eq_annCount {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (supp : Fin n → Fin n → Bool)
    (hsupp : ∀ i j : Fin n, M i j ≠ 0 ↔ supp i j = true) (k : ℕ) :
    Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K (OfMatrix M) k) =
      annCount supp k := by
  classical
  rw [finrank_upperAnnihilatingSeries (stdBasis M) (isNaturalBasis_stdBasis M) k,
    Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦
      mem_upperAnnihilatingSeries_stdBasis_iff_annBool M supp hsupp k i)]
  have hmem : ∀ i : Fin n, i ∈ ((List.finRange n).filter (annBool supp k)).toFinset ↔
      annBool supp k i = true := fun i ↦ by simp
  rw [Fintype.card_of_subtype ((List.finRange n).filter (annBool supp k)).toFinset hmem,
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  rfl

private theorem annihilatingType_eq_annTypeList {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (supp : Fin n → Fin n → Bool)
    (hsupp : ∀ i j : Fin n, M i j ≠ 0 ↔ supp i j = true) (r : ℕ) :
    annihilatingType K (OfMatrix M) r = annTypeList supp r := by
  simp only [annihilatingType_def, annihilatingStep_def, annTypeList, List.map_inj_left]
  intro i _
  rw [finrank_upperAnnihilatingSeries_eq_annCount M supp hsupp (i + 1),
    finrank_upperAnnihilatingSeries_eq_annCount M supp hsupp i]

/-- Annihilating type of $\mu_{1,1}$ (Table 1). -/
theorem annihilatingType_mu1_1 : annihilatingType ℂ (OfMatrix (mu1_1 ℂ)) 1 = [1] := by
  rw [annihilatingType_eq_annTypeList (mu1_1 ℂ) (fun _ _ ↦ false) (fun i j ↦ by simp)]
  rfl

/-- Truncated annihilating type `[2]` of $\mu_{2,1}$ at length `1` (Table 1). -/
theorem annihilatingType_mu2_1_one : annihilatingType ℂ (OfMatrix (mu2_1 ℂ)) 1 = [2] := by
  rw [annihilatingType_eq_annTypeList (mu2_1 ℂ) (fun _ _ ↦ false) (fun i j ↦ by simp)]
  rfl

/-- Annihilating type of $\mu_{2,1}$ at length `2` (Table 1). -/
theorem annihilatingType_mu2_1 : annihilatingType ℂ (OfMatrix (mu2_1 ℂ)) 2 = [2, 0] := by
  rw [annihilatingType_eq_annTypeList (mu2_1 ℂ) (fun _ _ ↦ false) (fun i j ↦ by simp)]
  rfl

/-- Annihilating type of $\mu_{2,2}$ (Table 1). -/
theorem annihilatingType_mu2_2 : annihilatingType ℂ (OfMatrix (mu2_2 ℂ)) 2 = [1, 1] := by
  rw [annihilatingType_eq_annTypeList (mu2_2 ℂ) (fun i j ↦ i.val == 0 && j.val == 1)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp]
  rfl

/-- Annihilating types of $\mu_{3,1}, \dots, \mu_{3,4}$ at length `3` (Table 1). -/
theorem annihilatingType_mu3 (k : Fin 4) :
    annihilatingType ℂ (OfMatrix (mu3 ℂ k)) 3 =
      ![[3, 0, 0], [2, 1, 0], [1, 2, 0], [1, 1, 1]] k := by
  rw [annihilatingType_eq_annTypeList (mu3 ℂ k) (supp3 k) (mu3_ne_zero_iff k)]
  fin_cases k <;> rfl

/-- Annihilating types of $\mu_{4,1}, \dots, \mu_{4,12}$ at length `4` (Table 1). -/
theorem annihilatingType_mu4 (k : Fin 12) :
    annihilatingType ℂ (OfMatrix (mu4 k)) 4 =
      ![[4, 0, 0, 0], [3, 1, 0, 0], [2, 2, 0, 0], [2, 2, 0, 0],
        [2, 1, 1, 0], [1, 3, 0, 0], [1, 2, 1, 0], [1, 2, 1, 0],
        [1, 1, 2, 0], [1, 1, 2, 0], [1, 1, 1, 1], [1, 1, 1, 1]] k := by
  rw [annihilatingType_eq_annTypeList (mu4 k) (supp4 k) (mu4_ne_zero_iff k)]
  fin_cases k <;> rfl

/-- Stabilized Table 1 annihilating types of $\mu_{3,1}, \dots, \mu_{3,4}$ matching the exact
lengths displayed in Table 1. -/
theorem annihilatingType_mu3_table1 (k : Fin 4) :
    annihilatingType ℂ (OfMatrix (mu3 ℂ k)) (![1, 2, 2, 3] k) =
      ![[3], [2, 1], [1, 2], [1, 1, 1]] k := by
  have hle : ![1, 2, 2, 3] k ≤ (3 : ℕ) := by fin_cases k <;> decide
  rw [← annihilatingType_take hle, annihilatingType_mu3]
  fin_cases k <;> rfl

/-- Stabilized Table 1 annihilating types of $\mu_{4,1}, \dots, \mu_{4,12}$ matching the exact
lengths displayed in Table 1. -/
theorem annihilatingType_mu4_table1 (k : Fin 12) :
    annihilatingType ℂ (OfMatrix (mu4 k))
        (![1, 2, 2, 2, 3, 2, 3, 3, 3, 3, 4, 4] k) =
      ![[4], [3, 1], [2, 2], [2, 2], [2, 1, 1], [1, 3], [1, 2, 1], [1, 2, 1],
        [1, 1, 2], [1, 1, 2], [1, 1, 1, 1], [1, 1, 1, 1]] k := by
  have hle : ![1, 2, 2, 2, 3, 2, 3, 3, 3, 3, 4, 4] k ≤ (4 : ℕ) := by
    fin_cases k <;> decide
  rw [← annihilatingType_take hle, annihilatingType_mu4]
  fin_cases k <;> rfl

end AnnihilatingTypes

/-! ### 3. Square dimensions of Table 1 algebras -/

section SquareDimensions

/-- Dimension of the square submodule `OfMatrix M` as the rank of the row span of `M`. -/
theorem finrank_squareSubmodule_eq_finrank_span {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K (OfMatrix M)) =
      Module.finrank K (Submodule.span K (Set.range fun i j : Fin n ↦ M i j)) := by
  rw [squareSubmodule_eq_span_mul_self (stdBasis M) (isNaturalBasis_stdBasis M),
    ← LinearEquiv.finrank_map_eq (ofMatrixEquiv M), Submodule.map_span]
  refine congrArg (fun S : Set (Fin n → K) ↦ Module.finrank K (Submodule.span K S)) ?_
  ext v
  simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hv⟩ ↦ ⟨i, hv ▸ funext fun j ↦ (stdBasis_mul_self M i j).symm⟩,
    fun ⟨i, hv⟩ ↦ ⟨stdBasis M i * stdBasis M i, ⟨i, rfl⟩,
      hv ▸ funext fun j ↦ stdBasis_mul_self M i j⟩⟩

private theorem finrank_squareSubmodule_zero {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M = 0) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K (OfMatrix M)) = 0 := by
  rw [finrank_squareSubmodule_eq_finrank_span, hM]
  have hbot : Submodule.span K (Set.range fun i j : Fin n ↦ (0 : Matrix (Fin n) (Fin n) K) i j) =
      ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    rfl
  rw [hbot, finrank_bot]

private theorem finrank_squareSubmodule_of_pivots {n d : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (v : Fin d → (Fin n → K)) (p : Fin d → Fin n)
    (hp : ∀ r s : Fin d, v r (p s) = if r = s then 1 else 0)
    (hrows : ∀ i j : Fin n, M i j = ∑ r : Fin d, M i (p r) * v r j)
    (hgen : ∀ r : Fin d, v r ∈ Submodule.span K (Set.range fun i j : Fin n ↦ M i j)) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K (OfMatrix M)) = d := by
  rw [finrank_squareSubmodule_eq_finrank_span]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have h := congrFun hc (p s)
    simpa [hp] using h
  have heq : Submodule.span K (Set.range fun i j : Fin n ↦ M i j) =
      Submodule.span K (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hgen))
    have hvec : (fun j : Fin n ↦ M i j) = ∑ r : Fin d, M i (p r) • v r := by
      ext j
      simpa using hrows i j
    rw [hvec]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

private theorem finrank_squareSubmodule_of_row_pivots {n d : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (idx : Fin d → Fin n) (p : Fin d → Fin n)
    (hp : ∀ r s : Fin d, M (idx r) (p s) = if r = s then 1 else 0)
    (hrows : ∀ i j : Fin n, M i j = ∑ r : Fin d, M i (p r) * M (idx r) j) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K (OfMatrix M)) = d :=
  finrank_squareSubmodule_of_pivots M (fun r j ↦ M (idx r) j) p hp hrows
    fun r ↦ Submodule.subset_span ⟨idx r, rfl⟩

/-- $\dim_{\mathbb{C}}(\mu_{1,1}^2) = 0$ (Table 1). -/
theorem finrank_squareSubmodule_mu1_1 :
    Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ (OfMatrix (mu1_1 ℂ))) = 0 :=
  finrank_squareSubmodule_zero _ rfl

/-- $\dim_{\mathbb{C}}(\mu_{2,1}^2) = 0$ (Table 1). -/
theorem finrank_squareSubmodule_mu2_1 :
    Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ (OfMatrix (mu2_1 ℂ))) = 0 :=
  finrank_squareSubmodule_zero _ rfl

/-- $\dim_{\mathbb{C}}(\mu_{2,2}^2) = 1$ (Table 1). -/
theorem finrank_squareSubmodule_mu2_2 :
    Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ (OfMatrix (mu2_2 ℂ))) = 1 :=
  finrank_squareSubmodule_of_row_pivots (mu2_2 ℂ) ![0] ![1]
    (fun r s ↦ by fin_cases r; fin_cases s; simp)
    (fun i j ↦ by simp only [Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp)

/-- $\dim_{\mathbb{C}}(\mu_{3,k}^2)$ for `k : Fin 4` (Table 1). -/
theorem finrank_squareSubmodule_mu3 (k : Fin 4) :
    Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ (OfMatrix (mu3 ℂ k))) =
      ![0, 1, 1, 2] k := by
  fin_cases k
  · change _ = 0
    exact finrank_squareSubmodule_zero _ rfl
  · change _ = 1
    exact finrank_squareSubmodule_of_row_pivots (mu3 ℂ 1) ![0] ![1]
      (fun r s ↦ by fin_cases r; fin_cases s; simp)
      (fun i j ↦ by simp only [Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 1
    exact finrank_squareSubmodule_of_row_pivots (mu3 ℂ 2) ![0] ![2]
      (fun r s ↦ by fin_cases r; fin_cases s; simp)
      (fun i j ↦ by simp only [Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 2
    exact finrank_squareSubmodule_of_row_pivots (mu3 ℂ 3) ![0, 1] ![1, 2]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp)

/-- $\dim_{\mathbb{C}}(\mu_{4,k}^2)$ for `k : Fin 12` (Table 1). -/
theorem finrank_squareSubmodule_mu4 (k : Fin 12) :
    Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ (OfMatrix (mu4 k))) =
      ![0, 1, 1, 2, 2, 1, 2, 2, 2, 2, 3, 3] k := by
  fin_cases k
  · change _ = 0
    exact finrank_squareSubmodule_zero _ rfl
  · change _ = 1
    exact finrank_squareSubmodule_of_row_pivots (mu4 1) ![0] ![1]
      (fun r s ↦ by fin_cases r; fin_cases s; simp)
      (fun i j ↦ by simp only [Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 1
    exact finrank_squareSubmodule_of_row_pivots (mu4 2) ![0] ![2]
      (fun r s ↦ by fin_cases r; fin_cases s; simp)
      (fun i j ↦ by simp only [Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 2
    exact finrank_squareSubmodule_of_row_pivots (mu4 3) ![0, 1] ![2, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 2
    exact finrank_squareSubmodule_of_row_pivots (mu4 4) ![0, 1] ![1, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 1
    exact finrank_squareSubmodule_of_row_pivots (mu4 5) ![0] ![3]
      (fun r s ↦ by fin_cases r; fin_cases s; simp)
      (fun i j ↦ by simp only [Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 2
    exact finrank_squareSubmodule_of_row_pivots (mu4 6) ![0, 1] ![1, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 2
    exact finrank_squareSubmodule_of_row_pivots (mu4 7) ![0, 1] ![1, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 2
    exact finrank_squareSubmodule_of_row_pivots (mu4 8) ![0, 2] ![2, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 2
    exact finrank_squareSubmodule_of_row_pivots (mu4 9) ![0, 2] ![2, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 3
    exact finrank_squareSubmodule_of_row_pivots (mu4 10) ![0, 1, 2] ![1, 2, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp)
      (fun i j ↦ by simp only [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp)
  · change _ = 3
    let v11 : Fin 3 → (Fin 4 → ℂ) := ![Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]
    refine finrank_squareSubmodule_of_pivots (mu4 11) v11 ![1, 2, 3]
      (fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [v11])
      (fun i j ↦ by simp only [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [v11])
      (fun r ↦ ?_)
    have h0 : (fun j : Fin 4 ↦ mu4 11 0 j) ∈
        Submodule.span ℂ (Set.range fun i j : Fin 4 ↦ mu4 11 i j) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : (fun j : Fin 4 ↦ mu4 11 1 j) ∈
        Submodule.span ℂ (Set.range fun i j : Fin 4 ↦ mu4 11 i j) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h2 : (fun j : Fin 4 ↦ mu4 11 2 j) ∈
        Submodule.span ℂ (Set.range fun i j : Fin 4 ↦ mu4 11 i j) :=
      Submodule.subset_span ⟨2, rfl⟩
    fin_cases r
    · convert Submodule.sub_mem _ h0 h1 using 1
      ext j; fin_cases j <;> simp [v11]
    · convert h1 using 1
      ext j; fin_cases j <;> simp [v11]
    · convert h2 using 1
      ext j; fin_cases j <;> simp [v11]

end SquareDimensions

/-! ### 4. Derivation Lie algebra dimensions for equal-invariant `mu4` pairs -/

section Derivations

private def IsDerMatrix {n : ℕ} {K : Type*} [CommRing K]
    (M A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j k : Fin n, i ≠ j → A i j * M i k + A j i * M j k = 0) ∧
  (∀ i k : Fin n, ∑ p : Fin n, M i p * A k p = 2 * A i i * M i k)

private theorem mem_derivationLieAlgebra_iff_toMatrix {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (D : Module.End K (OfMatrix M)) :
    D ∈ TauCeti.derivationLieAlgebra K (OfMatrix M) ↔
      IsDerMatrix M (LinearMap.toMatrix (stdBasis M) (stdBasis M) D) := by
  rw [mem_derivationLieAlgebra_iff_repr (stdBasis M) (isNaturalBasis_stdBasis M)]
  simp only [IsDerMatrix, structureMatrix_stdBasis, LinearMap.toMatrix_apply, stdBasis_repr_apply]

private noncomputable def derivationEquivOfLinear {n d : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K)
    (L : (Fin d → K) →ₗ[K] Matrix (Fin n) (Fin n) K)
    (P : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin d → K))
    (hPL : ∀ v, P (L v) = v)
    (hL : ∀ v, IsDerMatrix M (L v))
    (hLP : ∀ A, IsDerMatrix M A → L (P A) = A) :
    TauCeti.derivationLieAlgebra K (OfMatrix M) ≃ₗ[K] (Fin d → K) :=
  let toMat := LinearMap.toMatrix (stdBasis M) (stdBasis M)
  { toFun := fun D ↦ P (toMat D.1)
    invFun := fun v ↦ ⟨toMat.symm (L v),
      (mem_derivationLieAlgebra_iff_toMatrix M _).mpr (by simpa [toMat] using hL v)⟩
    left_inv := fun D ↦ Subtype.ext <| toMat.injective <| by
      simpa [toMat] using hLP (toMat D.1) ((mem_derivationLieAlgebra_iff_toMatrix M _).mp D.2)
    right_inv := fun v ↦ by simpa [toMat] using hPL v
    map_add' := fun D₁ D₂ ↦ by simp
    map_smul' := fun c D ↦ by simp }

private def mkMat4Linear {d : ℕ} (f : (Fin d → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hadd : ∀ u v i j, f (u + v) i j = f u i j + f v i j)
    (hsmul : ∀ c v i j, f (c • v) i j = c * f v i j) :
    (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := f
  map_add' u v := Matrix.ext fun i j ↦ hadd u v i j
  map_smul' c v := Matrix.ext fun i j ↦ hsmul c v i j

@[simp] private theorem mkMat4Linear_apply {d : ℕ}
    (f : (Fin d → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hadd : ∀ u v i j, f (u + v) i j = f u i j + f v i j)
    (hsmul : ∀ c v i j, f (c • v) i j = c * f v i j)
    (v : Fin d → ℂ) (i j : Fin 4) :
    mkMat4Linear f hadd hsmul v i j = f v i j := rfl

private def mkProj4Linear {d : ℕ} (p : Matrix (Fin 4) (Fin 4) ℂ → Fin d → ℂ)
    (hadd : ∀ A B k, p (A + B) k = p A k + p B k)
    (hsmul : ∀ c A k, p (c • A) k = c * p A k) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] (Fin d → ℂ) where
  toFun := p
  map_add' A B := funext fun k ↦ hadd A B k
  map_smul' c A := funext fun k ↦ hsmul c A k

@[simp] private theorem mkProj4Linear_apply {d : ℕ}
    (p : Matrix (Fin 4) (Fin 4) ℂ → Fin d → ℂ)
    (hadd : ∀ A B k, p (A + B) k = p A k + p B k)
    (hsmul : ∀ c A k, p (c • A) k = c * p A k)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin d) :
    mkProj4Linear p hadd hsmul A k = p A k := rfl

/-- Explicit coordinate isomorphism $\mathrm{Der}_{\mathbb{C}}(\mu_{4,7}) \simeq \mathbb{C}^3$
parameterized by $(\xi_{00}, \xi_{30}, \xi_{32})$. -/
noncomputable def derivationEquiv_mu4_6 :
    TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 6)) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  let L := mkMat4Linear
    (fun v : Fin 3 → ℂ ↦ Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with
      | 0, 0 => v 0
      | 1, 1 => 2 * v 0
      | 2, 2 => 2 * v 0
      | 3, 0 => v 1
      | 3, 2 => v 2
      | 3, 3 => 4 * v 0
      | _, _ => 0)
    (fun u v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
    (fun c v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
  let P := mkProj4Linear (fun A ↦ ![A 0 0, A 3 0, A 3 2])
    (fun A B k ↦ by fin_cases k <;> rfl)
    (fun c A k ↦ by fin_cases k <;> rfl)
  derivationEquivOfLinear (mu4 6) L P
    (fun v ↦ funext fun k ↦ by fin_cases k <;> rfl)
    (fun v ↦ ⟨fun i j k hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | (fin_cases k <;> simp [L]),
      fun i k ↦ by
        simp only [Fin.sum_univ_four]
        fin_cases i <;> fin_cases k <;> simp [L] <;> ring⟩)
    (fun A ⟨hoff, hdiag⟩ ↦ Matrix.ext fun i j ↦ by
      have h01 := hoff 0 1 1 (by decide)
      have h10 := hoff 0 1 3 (by decide)
      have h02 := hoff 0 2 1 (by decide)
      have h20 := hoff 0 2 3 (by decide)
      have h03 := hoff 0 3 1 (by decide)
      have h12 := hoff 1 2 3 (by decide)
      have h13 := hoff 1 3 3 (by decide)
      have h23 := hoff 2 3 3 (by decide)
      have d01 := hdiag 0 1; have d02 := hdiag 0 2; have d03 := hdiag 0 3
      have d13 := hdiag 1 3; have d23 := hdiag 2 3
      simp only [Fin.sum_univ_four, mu4_apply_6, Fin.isValue, zero_ne_one, one_ne_zero,
        Fin.reduceEq, and_self, and_true, true_and, and_false, false_and, or_self, or_true,
        or_false, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
        at h01 h10 h02 h20 h03 h12 h13 h23 d01 d02 d03 d13 d23
      have h12' : A 1 2 = 0 := by linear_combination h12 - d02
      have h22 : A 2 2 = 2 * A 0 0 := by linear_combination (d13 - d23) / 2 + d01
      have h33 : A 3 3 = 4 * A 0 0 := by linear_combination d13 + 2 * d01
      fin_cases i <;> fin_cases j <;>
        simp [L, P, h01, h10, h02, h20, h03, h12', h13, h23, d01, d02, d03, h22, h33])

/-- $\dim_{\mathbb{C}} \mathrm{Der}_{\mathbb{C}}(\mu_{4,7}) = 3$. -/
theorem finrank_derivation_mu4_6 :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 6))) = 3 := by
  rw [derivationEquiv_mu4_6.finrank_eq, Module.finrank_fin_fun]

private def derMat7 (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 then (if j = 0 then v 0 else 0)
    else if i = 1 then
      (if j = 1 then 2 * v 0 - Complex.I * v 1 else if j = 2 then v 1 else 0)
    else if i = 2 then
      (if j = 1 then -v 1 else if j = 2 then 2 * v 0 - Complex.I * v 1 else 0)
    else
      (if j = 0 then v 2 else if j = 1 then -Complex.I * v 3
       else if j = 2 then v 3 else 4 * v 0 - 2 * Complex.I * v 1)

@[simp] private theorem derMat7_apply (v : Fin 4 → ℂ) (i j : Fin 4) :
    derMat7 v i j =
      if i = 0 then (if j = 0 then v 0 else 0)
      else if i = 1 then
        (if j = 1 then 2 * v 0 - Complex.I * v 1 else if j = 2 then v 1 else 0)
      else if i = 2 then
        (if j = 1 then -v 1 else if j = 2 then 2 * v 0 - Complex.I * v 1 else 0)
      else
        (if j = 0 then v 2 else if j = 1 then -Complex.I * v 3
         else if j = 2 then v 3 else 4 * v 0 - 2 * Complex.I * v 1) := rfl

/-- Explicit coordinate isomorphism $\mathrm{Der}_{\mathbb{C}}(\mu_{4,8}) \simeq \mathbb{C}^4$
parameterized by $(\xi_{00}, \xi_{12}, \xi_{30}, \xi_{32})$. -/
noncomputable def derivationEquiv_mu4_7 :
    TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 7)) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  let L := mkMat4Linear derMat7
    (fun u v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
    (fun c v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
  let Pf : Matrix (Fin 4) (Fin 4) ℂ → Fin 4 → ℂ := fun A ↦ ![A 0 0, A 1 2, A 3 0, A 3 2]
  let P := mkProj4Linear Pf
    (fun A B k ↦ by fin_cases k <;> rfl)
    (fun c A k ↦ by fin_cases k <;> rfl)
  have hL : ∀ v i j, L v i j = derMat7 v i j := fun _ _ _ ↦ rfl
  have hP : ∀ A k, P A k = Pf A k := fun _ _ ↦ rfl
  derivationEquivOfLinear (mu4 7) L P
    (fun v ↦ funext fun k ↦ by fin_cases k <;> rfl)
    (fun v ↦ ⟨fun i j k hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | (fin_cases k <;> simp [hL]),
      fun i k ↦ by
        simp only [Fin.sum_univ_four]
        fin_cases i <;> fin_cases k <;> simp [hL]
        · linear_combination -v 1 * Complex.I_sq
        · ring
        · ring⟩)
    (fun A ⟨hoff, hdiag⟩ ↦ Matrix.ext fun i j ↦ by
      have h01 := hoff 0 1 1 (by decide)
      have h10 := hoff 0 1 3 (by decide)
      have h02 := hoff 0 2 1 (by decide)
      have h20 := hoff 0 2 3 (by decide)
      have h03 := hoff 0 3 1 (by decide)
      have h12 := hoff 1 2 3 (by decide)
      have h13 := hoff 1 3 3 (by decide)
      have h23 := hoff 2 3 3 (by decide)
      have d01 := hdiag 0 1; have d02 := hdiag 0 2; have d03 := hdiag 0 3
      have d13 := hdiag 1 3
      simp only [Fin.sum_univ_four, mu4_apply_7, Fin.isValue, zero_ne_one, one_ne_zero,
        Fin.reduceEq, and_self, and_true, true_and, and_false, false_and, or_self, or_true,
        or_false, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
        at h01 h10 h02 h20 h03 h12 h13 h23 d01 d02 d03 d13
      have h21 : A 2 1 = -A 1 2 := eq_neg_of_add_eq_zero_right h12
      have h11 : A 1 1 = 2 * A 0 0 - Complex.I * A 1 2 := eq_sub_of_add_eq d01
      have h22 : A 2 2 = 2 * A 0 0 - Complex.I * A 1 2 := by
        have hmul := congrArg (-Complex.I * ·) d02
        linear_combination hmul + Complex.I * h21 + (A 2 2 - 2 * A 0 0) * Complex.I_sq
      have h31 : A 3 1 = -Complex.I * A 3 2 := by linear_combination d03
      have h33 : A 3 3 = 4 * A 0 0 - 2 * Complex.I * A 1 2 := by
        rw [d13, h11]; ring
      rw [hL]
      fin_cases i <;> fin_cases j <;>
        simp [hP, Pf, h01, h10, h02, h20, h03, h13, h23, h21, h11, h22, h31, h33])

/-- $\dim_{\mathbb{C}} \mathrm{Der}_{\mathbb{C}}(\mu_{4,8}) = 4$. -/
theorem finrank_derivation_mu4_7 :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 7))) = 4 := by
  rw [derivationEquiv_mu4_7.finrank_eq, Module.finrank_fin_fun]

/-- Explicit coordinate isomorphism $\mathrm{Der}_{\mathbb{C}}(\mu_{4,9}) \simeq \mathbb{C}^4$
parameterized by $(\xi_{00}, \xi_{01}, \xi_{30}, \xi_{31})$. -/
noncomputable def derivationEquiv_mu4_8 :
    TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 8)) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  let L := mkMat4Linear
    (fun v : Fin 4 → ℂ ↦ Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with
      | 0, 0 => v 0
      | 0, 1 => v 1
      | 1, 0 => -v 1
      | 1, 1 => v 0
      | 2, 2 => 2 * v 0
      | 3, 0 => v 2
      | 3, 1 => v 3
      | 3, 3 => 4 * v 0
      | _, _ => 0)
    (fun u v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
    (fun c v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
  let P := mkProj4Linear (fun A ↦ ![A 0 0, A 0 1, A 3 0, A 3 1])
    (fun A B k ↦ by fin_cases k <;> rfl)
    (fun c A k ↦ by fin_cases k <;> rfl)
  derivationEquivOfLinear (mu4 8) L P
    (fun v ↦ funext fun k ↦ by fin_cases k <;> rfl)
    (fun v ↦ ⟨fun i j k hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | (fin_cases k <;> simp [L]),
      fun i k ↦ by
        simp only [Fin.sum_univ_four]
        (fin_cases i <;> fin_cases k <;> simp [L]); ring⟩)
    (fun A ⟨hoff, hdiag⟩ ↦ Matrix.ext fun i j ↦ by
      have h01 := hoff 0 1 2 (by decide)
      have h02 := hoff 0 2 2 (by decide); have h20 := hoff 0 2 3 (by decide)
      have h03 := hoff 0 3 2 (by decide)
      have h12 := hoff 1 2 2 (by decide); have h21 := hoff 1 2 3 (by decide)
      have h13 := hoff 1 3 2 (by decide); have h23 := hoff 2 3 3 (by decide)
      have d02 := hdiag 0 2; have d03 := hdiag 0 3
      have d12 := hdiag 1 2; have d23 := hdiag 2 3
      simp only [Fin.sum_univ_four, mu4_apply_8, Fin.isValue, zero_ne_one, one_ne_zero,
        Fin.reduceEq, and_self, and_true, true_and, and_false, false_and, or_self, or_true,
        or_false, false_or, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, add_zero,
        zero_add] at h01 h02 h20 h03 h12 h21 h13 h23 d02 d03 d12 d23
      have h10 : A 1 0 = -A 0 1 := eq_neg_of_add_eq_zero_right h01
      have h11 : A 1 1 = A 0 0 := by linear_combination (d02 - d12) / 2
      have h33 : A 3 3 = 4 * A 0 0 := by rw [d23, d02]; ring
      fin_cases i <;> fin_cases j <;>
        simp [L, P, h10, h02, h20, h03, h12, h21, h13, h23, d02, d03, h11, h33])

/-- $\dim_{\mathbb{C}} \mathrm{Der}_{\mathbb{C}}(\mu_{4,9}) = 4$. -/
theorem finrank_derivation_mu4_8 :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 8))) = 4 := by
  rw [derivationEquiv_mu4_8.finrank_eq, Module.finrank_fin_fun]

/-- Explicit coordinate isomorphism $\mathrm{Der}_{\mathbb{C}}(\mu_{4,10}) \simeq \mathbb{C}^2$
parameterized by $(\xi_{30}, \xi_{31})$. -/
noncomputable def derivationEquiv_mu4_9 :
    TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 9)) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  let L := mkMat4Linear
    (fun v : Fin 2 → ℂ ↦ Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with
      | 3, 0 => v 0
      | 3, 1 => v 1
      | _, _ => 0)
    (fun u v i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun c v i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  let P := mkProj4Linear (fun A ↦ ![A 3 0, A 3 1])
    (fun A B k ↦ by fin_cases k <;> rfl)
    (fun c A k ↦ by fin_cases k <;> rfl)
  derivationEquivOfLinear (mu4 9) L P
    (fun v ↦ funext fun k ↦ by fin_cases k <;> rfl)
    (fun v ↦ ⟨fun i j k hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | (fin_cases k <;> simp [L]),
      fun i k ↦ by
        simp only [Fin.sum_univ_four]
        fin_cases i <;> fin_cases k <;> simp [L]⟩)
    (fun A ⟨hoff, hdiag⟩ ↦ Matrix.ext fun i j ↦ by
      have h01a := hoff 0 1 2 (by decide); have h01b := hoff 0 1 3 (by decide)
      have h02 := hoff 0 2 2 (by decide); have h20 := hoff 0 2 3 (by decide)
      have h03 := hoff 0 3 2 (by decide)
      have h12a := hoff 1 2 2 (by decide); have h12b := hoff 1 2 3 (by decide)
      have h13 := hoff 1 3 2 (by decide); have h23 := hoff 2 3 3 (by decide)
      have d02 := hdiag 0 2; have d03 := hdiag 0 3
      have d12 := hdiag 1 2; have d13 := hdiag 1 3; have d23 := hdiag 2 3
      simp only [Fin.sum_univ_four, mu4_apply_9, Fin.isValue, zero_ne_one, one_ne_zero,
        Fin.reduceEq, and_self, and_true, true_and, and_false, false_and, or_self, or_true,
        or_false, false_or, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, add_zero,
        zero_add] at h01a h01b h02 h20 h03 h12a h12b h13 h23 d02 d03 d12 d13 d23
      have h01 : A 0 1 = 0 := by linear_combination h01a - h01b
      have h21 : A 2 1 = 0 := by linear_combination h12b - h12a
      have h00 : A 0 0 = 0 := by linear_combination (-d23 + d13 - d12 - d02 - d03 + h23) / 2
      have h11 : A 1 1 = 0 := by linear_combination (d12 - h23 - d02) / (-2) + h00
      have h22 : A 2 2 = 0 := by linear_combination d02 + 2 * h00
      have h33 : A 3 3 = 0 := by linear_combination d23 + 2 * h22
      fin_cases i <;> fin_cases j <;>
        simp [L, P, h01, h01b, h02, h20, h03, h12a, h21, h13, h23, d03, h00, h11, h22, h33])

/-- $\dim_{\mathbb{C}} \mathrm{Der}_{\mathbb{C}}(\mu_{4,10}) = 2$. -/
theorem finrank_derivation_mu4_9 :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 9))) = 2 := by
  rw [derivationEquiv_mu4_9.finrank_eq, Module.finrank_fin_fun]

/-- Explicit coordinate isomorphism $\mathrm{Der}_{\mathbb{C}}(\mu_{4,11}) \simeq \mathbb{C}^2$
parameterized by $(\xi_{00}, \xi_{30})$. -/
noncomputable def derivationEquiv_mu4_10 :
    TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 10)) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  let L := mkMat4Linear
    (fun v : Fin 2 → ℂ ↦ Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with
      | 0, 0 => v 0
      | 1, 1 => 2 * v 0
      | 2, 2 => 4 * v 0
      | 3, 0 => v 1
      | 3, 3 => 8 * v 0
      | _, _ => 0)
    (fun u v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
    (fun c v i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> ring)
  let P := mkProj4Linear (fun A ↦ ![A 0 0, A 3 0])
    (fun A B k ↦ by fin_cases k <;> rfl)
    (fun c A k ↦ by fin_cases k <;> rfl)
  derivationEquivOfLinear (mu4 10) L P
    (fun v ↦ funext fun k ↦ by fin_cases k <;> rfl)
    (fun v ↦ ⟨fun i j k hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | (fin_cases k <;> simp [L]),
      fun i k ↦ by
        simp only [Fin.sum_univ_four]
        fin_cases i <;> fin_cases k <;> simp [L] <;> ring⟩)
    (fun A ⟨hoff, hdiag⟩ ↦ Matrix.ext fun i j ↦ by
      have h01 := hoff 0 1 1 (by decide); have h10 := hoff 0 1 2 (by decide)
      have h02 := hoff 0 2 1 (by decide); have h20 := hoff 0 2 3 (by decide)
      have h03 := hoff 0 3 1 (by decide)
      have h12 := hoff 1 2 2 (by decide); have h21 := hoff 1 2 3 (by decide)
      have h13 := hoff 1 3 2 (by decide); have h23 := hoff 2 3 3 (by decide)
      have d01 := hdiag 0 1; have d03 := hdiag 0 3
      have d12 := hdiag 1 2; have d13 := hdiag 1 3; have d23 := hdiag 2 3
      simp only [Fin.sum_univ_four, mu4_apply_10, Fin.isValue, zero_ne_one, one_ne_zero,
        Fin.reduceEq, and_self, and_true, true_and, and_false, false_and, or_self, or_true,
        or_false, false_or, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, add_zero,
        zero_add] at h01 h10 h02 h20 h03 h12 h21 h13 h23 d01 d03 d12 d13 d23
      have h22 : A 2 2 = 4 * A 0 0 := by rw [d12, d01]; ring
      have h33 : A 3 3 = 8 * A 0 0 := by rw [d23, h22]; ring
      fin_cases i <;> fin_cases j <;>
        simp [L, P, h01, h10, h02, h20, h03, h12, h21, h13, h23, d01, d03, d13, h22, h33])

/-- $\dim_{\mathbb{C}} \mathrm{Der}_{\mathbb{C}}(\mu_{4,11}) = 2$. -/
theorem finrank_derivation_mu4_10 :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 10))) = 2 := by
  rw [derivationEquiv_mu4_10.finrank_eq, Module.finrank_fin_fun]

/-- Explicit coordinate isomorphism $\mathrm{Der}_{\mathbb{C}}(\mu_{4,12}) \simeq \mathbb{C}^1$
parameterized by $\xi_{30}$. -/
noncomputable def derivationEquiv_mu4_11 :
    TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 11)) ≃ₗ[ℂ] (Fin 1 → ℂ) :=
  let L := mkMat4Linear
    (fun v : Fin 1 → ℂ ↦ Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with
      | 3, 0 => v 0
      | _, _ => 0)
    (fun u v i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun c v i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  let P := mkProj4Linear (fun A ↦ ![A 3 0])
    (fun A B k ↦ by fin_cases k; rfl)
    (fun c A k ↦ by fin_cases k; rfl)
  derivationEquivOfLinear (mu4 11) L P
    (fun v ↦ funext fun k ↦ by fin_cases k; rfl)
    (fun v ↦ ⟨fun i j k hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | (fin_cases k <;> simp [L]),
      fun i k ↦ by
        simp only [Fin.sum_univ_four]
        fin_cases i <;> fin_cases k <;> simp [L]⟩)
    (fun A ⟨hoff, hdiag⟩ ↦ Matrix.ext fun i j ↦ by
      have h01 := hoff 0 1 1 (by decide); have h10 := hoff 0 1 2 (by decide)
      have h02 := hoff 0 2 1 (by decide); have h20 := hoff 0 2 3 (by decide)
      have h03 := hoff 0 3 1 (by decide)
      have h12 := hoff 1 2 2 (by decide); have h21 := hoff 1 2 3 (by decide)
      have h13 := hoff 1 3 2 (by decide); have h23 := hoff 2 3 3 (by decide)
      have d01 := hdiag 0 1; have d02 := hdiag 0 2; have d03 := hdiag 0 3
      have d12 := hdiag 1 2; have d13 := hdiag 1 3; have d23 := hdiag 2 3
      simp only [Fin.sum_univ_four, mu4_apply_11, Fin.isValue, zero_ne_one, one_ne_zero,
        Fin.reduceEq, and_self, and_true, true_and, and_false, false_and, or_self, or_true,
        or_false, false_or, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul, add_zero,
        zero_add] at h01 h10 h02 h20 h03 h12 h21 h13 h23 d01 d02 d03 d12 d13 d23
      have h10' : A 1 0 = 0 := by linear_combination h10 - h01
      have h00 : A 0 0 = 0 := by linear_combination (-2 * d01 + 2 * h12 - d12 + d02 - h21) / 2
      have h11 : A 1 1 = 0 := by linear_combination d01 - h12 + 2 * h00
      have h22 : A 2 2 = 0 := by linear_combination d02 - h21 + 2 * h00
      have h31 : A 3 1 = 0 := by linear_combination d03 - d13
      have h33 : A 3 3 = 0 := by linear_combination d23 + 2 * h22
      fin_cases i <;> fin_cases j <;>
        simp [L, P, h01, h10', h02, h20, h03, h12, h21, h13, h23, d13, h00, h11, h22, h31, h33])

/-- $\dim_{\mathbb{C}} \mathrm{Der}_{\mathbb{C}}(\mu_{4,12}) = 1$. -/
theorem finrank_derivation_mu4_11 :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (OfMatrix (mu4 11))) = 1 := by
  rw [derivationEquiv_mu4_11.finrank_eq, Module.finrank_fin_fun]

end Derivations

/-! ### 5. Pairwise non-isomorphism of Table 1 algebras -/

section PairwiseNonIso

/-- $\mu_{2,1}$ and $\mu_{2,2}$ are non-isomorphic over $\mathbb{C}$ (Table 1). -/
theorem not_nonempty_algEquiv_mu2_1_mu2_2 :
    IsEmpty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix (mu2_2 ℂ)) :=
  ⟨fun e ↦ by
    have hann := annihilatingType_congr e 2
    rw [annihilatingType_mu2_1, annihilatingType_mu2_2] at hann
    simp at hann⟩

/-- The four 3-dimensional complex nilpotent evolution algebras $\mu_{3,1}, \dots, \mu_{3,4}$
are pairwise non-isomorphic (Table 1). -/
theorem pairwise_not_algEquiv_mu3 :
    ∀ i j : Fin 4, i ≠ j → IsEmpty (OfMatrix (mu3 ℂ i) ≃ₙₐ[ℂ] OfMatrix (mu3 ℂ j)) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  have hann := annihilatingType_congr e 3
  rw [annihilatingType_mu3 i, annihilatingType_mu3 j] at hann
  clear e
  revert i j hij hann; decide

private def ann4Bool (i j : Fin 12) : Bool :=
  let t : Fin 12 → List ℕ :=
    ![[4, 0, 0, 0], [3, 1, 0, 0], [2, 2, 0, 0], [2, 2, 0, 0],
      [2, 1, 1, 0], [1, 3, 0, 0], [1, 2, 1, 0], [1, 2, 1, 0],
      [1, 1, 2, 0], [1, 1, 2, 0], [1, 1, 1, 1], [1, 1, 1, 1]]
  t i == t j

private def sq4Bool (i j : Fin 12) : Bool :=
  let s : Fin 12 → ℕ := ![0, 1, 1, 2, 2, 1, 2, 2, 2, 2, 3, 3]
  s i == s j

private theorem mu4_eq_invariants_cases (i j : Fin 12) (hij : i ≠ j)
    (hann : ![[4, 0, 0, 0], [3, 1, 0, 0], [2, 2, 0, 0], [2, 2, 0, 0],
      [2, 1, 1, 0], [1, 3, 0, 0], [1, 2, 1, 0], [1, 2, 1, 0],
      [1, 1, 2, 0], [1, 1, 2, 0], [1, 1, 1, 1], [1, 1, 1, 1]] i =
      ![[4, 0, 0, 0], [3, 1, 0, 0], [2, 2, 0, 0], [2, 2, 0, 0],
      [2, 1, 1, 0], [1, 3, 0, 0], [1, 2, 1, 0], [1, 2, 1, 0],
      [1, 1, 2, 0], [1, 1, 2, 0], [1, 1, 1, 1], [1, 1, 1, 1]] j)
    (hsq : ![0, 1, 1, 2, 2, 1, 2, 2, 2, 2, 3, 3] i =
      ![0, 1, 1, 2, 2, 1, 2, 2, 2, 2, 3, 3] j) :
    (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) ∨ (i = 8 ∧ j = 9) ∨
      (i = 9 ∧ j = 8) ∨ (i = 10 ∧ j = 11) ∨ (i = 11 ∧ j = 10) := by
  have hb1 : ann4Bool i j = true := beq_iff_eq.mpr hann
  have hb2 : sq4Bool i j = true := beq_iff_eq.mpr hsq
  clear hann hsq
  revert i j hij hb1 hb2; decide

/-- The twelve 4-dimensional complex nilpotent evolution algebras $\mu_{4,1}, \dots, \mu_{4,12}$
are pairwise non-isomorphic (Table 1). -/
theorem pairwise_not_algEquiv_mu4 :
    ∀ i j : Fin 12, i ≠ j → IsEmpty (OfMatrix (mu4 i) ≃ₙₐ[ℂ] OfMatrix (mu4 j)) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  have hann := annihilatingType_congr e 4
  have hsq := finrank_squareSubmodule_congr e
  have hder := finrank_derivation_congr e
  rw [annihilatingType_mu4 i, annihilatingType_mu4 j] at hann
  rw [finrank_squareSubmodule_mu4 i, finrank_squareSubmodule_mu4 j] at hsq
  rcases mu4_eq_invariants_cases i j hij hann hsq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [finrank_derivation_mu4_6, finrank_derivation_mu4_7] at hder; norm_num at hder
  · rw [finrank_derivation_mu4_7, finrank_derivation_mu4_6] at hder; norm_num at hder
  · rw [finrank_derivation_mu4_8, finrank_derivation_mu4_9] at hder; norm_num at hder
  · rw [finrank_derivation_mu4_9, finrank_derivation_mu4_8] at hder; norm_num at hder
  · rw [finrank_derivation_mu4_10, finrank_derivation_mu4_11] at hder; norm_num at hder
  · rw [finrank_derivation_mu4_11, finrank_derivation_mu4_10] at hder; norm_num at hder

end PairwiseNonIso

end Papers.arxiv_2512_07002
