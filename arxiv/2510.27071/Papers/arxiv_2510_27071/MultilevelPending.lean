module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Data.Finset.Sort
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2510_27071.FerrersRankMetric
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
/-!
# Lifted MRD Codes, Multilevel Construction, Quasi-Pending Blocks, and Graph Factorizations
Formalizes Theorem 2.1 and Section 2.2 (Definitions 2.10, 2.13, Example 2.2,
Lemmas 2.11–2.12, 2.14–2.15, and the multilevel construction) of Xu and Li (`arXiv:2510.27071v1`).
-/
@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2510_27071
section
variable {F S R : Type*} [Field F] [Semiring S] [Zero R] [One R] {n m k δ : ℕ}
/-! ### 1. Lifted MRD Codes and Theorem 2.1 -/
private lemma single_vecMul_apply (M : Matrix (Fin k) (Fin m) S) (i : Fin k) (j : Fin m) :
    (Pi.single i (1 : S) ᵥ* M) j = M i j := by
  change ∑ r : Fin k, (Pi.single i (1 : S) : Fin k → S) r * M r j = M i j; rw [Fintype.sum_eq_single
    i fun r hne ↦ by simp [Pi.single_eq_of_ne hne]]; simp
private lemma rank_eq_finrank_range_vecMulLinear (M : Matrix (Fin m) (Fin n) F) : M.rank =
    Module.finrank F (LinearMap.range M.vecMulLinear) := by
  rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _; rw
    [Matrix.mulVecLin_transpose]
private lemma rankDist_eq_of_vecMul_eq {n₁ n₂ : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin n₁) F) (A B :
    Matrix (Fin k) (Fin n₂) F) (h : ∀ u, u ᵥ* M₁ = u ᵥ* M₂ ↔ u ᵥ* A = u ᵥ* B) :
    rankDist M₁ M₂ = rankDist A B := by
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker (M₁ - M₂).vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker (A - B).vecMulLinear
  have hr₁ := rank_eq_finrank_range_vecMulLinear (M₁ - M₂)
  have hr₂ := rank_eq_finrank_range_vecMulLinear (A - B); have hker : LinearMap.ker (M₁ -
    M₂).vecMulLinear = LinearMap.ker (A - B).vecMulLinear := (by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* (M₁ - M₂) = 0 ↔ u ᵥ* (A - B) = 0
    simp [Matrix.vecMul_sub, sub_eq_zero, h u]); rw [rankDist_def, rankDist_def] at *; rw [hker]
    at hrn₁; omega
private lemma vecMul_pivot_of_apply_pivot {M : Matrix (Fin k) (Fin n) S} {p : Fin k → Fin n} (hM : ∀
    r i : Fin k, M r (p i) = if r = i then 1 else 0) (u : Fin k → S) (i : Fin k) : (u ᵥ* M) (p i) =
    u i := by change ∑ r : Fin k, u r * M r (p i) = u i; rw [Fintype.sum_eq_single i fun r hne ↦ by
                simp [hM r i, hne]]; simp [hM i i]
private lemma mem_range_vecMulLinear_iff_of_apply_pivot {M : Matrix (Fin k) (Fin n) S} {p : Fin k →
    Fin n} (hM : ∀ r i : Fin k, M r (p i) = if r = i then 1 else 0) (w : Fin n → S) : w ∈
    LinearMap.range M.vecMulLinear ↔ (fun i : Fin k ↦ w (p i)) ᵥ* M = w := by
  rw [LinearMap.mem_range]; refine ⟨?_, fun hw ↦ ⟨_, hw⟩⟩; rintro ⟨u, rfl⟩; congr 1; ext i; exact
    vecMul_pivot_of_apply_pivot hM u i
private lemma eq_of_range_vecMulLinear_eq_of_apply_pivot {M₁ M₂ : Matrix (Fin k) (Fin n) S} {p : Fin
    k → Fin n} (h₁ : ∀ r i, M₁ r (p i) = if r = i then 1 else 0) (h₂ : ∀ r i, M₂ r (p i) = if r = i
    then 1 else 0) (hrow : LinearMap.range M₁.vecMulLinear = LinearMap.range M₂.vecMulLinear) :
    M₁ = M₂ := by
  ext i j; have hmem : (Pi.single i (1 : S) ᵥ* M₁) ∈ LinearMap.range M₂.vecMulLinear := (by
    rw [← hrow]; exact ⟨Pi.single i 1, rfl⟩); have heq := (mem_range_vecMulLinear_iff_of_apply_pivot
                                                h₂ _).mp hmem; rw [show (fun r ↦ (Pi.single i (1 :
    S) ᵥ* M₁) (p r)) = Pi.single i 1 from funext (vecMul_pivot_of_apply_pivot h₁ (Pi.single i 1))]
    at heq; have hval := congr_fun heq j; rw [single_vecMul_apply, single_vecMul_apply] at hval
  exact hval.symm
private lemma finrank_range_vecMulLinear_of_apply_pivot {M : Matrix (Fin k) (Fin n) F} {p : Fin k →
    Fin n} (hM : ∀ r i, M r (p i) = if r = i then 1 else 0) :
    Module.finrank F (LinearMap.range M.vecMulLinear) = k := by
  have hinj : Function.Injective M.vecMulLinear := fun u v huv ↦ (by
    ext i; have hval := congr_fun huv (p i); change (u ᵥ* M) (p i) = (v ᵥ* M) (p i) at hval
    rwa [vecMul_pivot_of_apply_pivot hM u i, vecMul_pivot_of_apply_pivot hM v i] at hval); rw
    [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
private lemma subspaceDist_range_vecMulLinear_of_apply_pivot {M₁ M₂ : Matrix (Fin k) (Fin n) F} {p :
    Fin k → Fin n} (h₁ : ∀ r i : Fin k, M₁ r (p i) = if r = i then 1 else 0) (h₂ : ∀ r i : Fin k, M₂
    r (p i) = if r = i then 1 else 0) : SubspaceCode.subspaceDist (LinearMap.range M₁.vecMulLinear)
    (LinearMap.range M₂.vecMulLinear) = 2 * rankDist M₁ M₂ := by
  rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
    (finrank_range_vecMulLinear_of_apply_pivot h₁) (finrank_range_vecMulLinear_of_apply_pivot h₂)]
  congr 1; let f : (Fin k → F) →ₗ[F] (Fin n → F) := (M₁ - M₂).vecMulLinear
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrank := rank_eq_finrank_range_vecMulLinear (M₁ - M₂); have hmem₂ : ∀ u : LinearMap.ker f,
    u.1 ᵥ* M₁ ∈ LinearMap.range M₂.vecMulLinear := fun u ↦ (by
    have hu : u.1 ᵥ* (M₁ - M₂) = 0 := LinearMap.mem_ker.mp u.2; exact ⟨u.1, (sub_eq_zero.mp (by
      rwa [Matrix.vecMul_sub] at hu)).symm⟩); have hmem_ker : ∀ w : ↥(LinearMap.range
    M₁.vecMulLinear ⊓ LinearMap.range M₂.vecMulLinear), (fun i ↦ w.1 (p i)) ∈ LinearMap.ker f :=
    fun w ↦ (by
    rw [LinearMap.mem_ker]; have hw₁ := (mem_range_vecMulLinear_iff_of_apply_pivot h₁ w.1).mp w.2.1
    have hw₂ := (mem_range_vecMulLinear_iff_of_apply_pivot h₂ w.1).mp w.2.2; change (fun i ↦
      w.1 (p i)) ᵥ* (M₁ - M₂) = 0; rw [Matrix.vecMul_sub, hw₁, hw₂, sub_self]); let e :
    LinearMap.ker f ≃ₗ[F] _ := ⟨⟨⟨fun u ↦ ⟨u.1 ᵥ* M₁, ⟨⟨u.1, rfl⟩, hmem₂ u⟩⟩, fun _ _ ↦ (by
    ext; simp [Matrix.add_vecMul])⟩, fun _ _ ↦ (by ext; simp [Matrix.smul_vecMul])⟩, fun w ↦
    ⟨fun i ↦ w.1 (p i), hmem_ker w⟩, fun u ↦ (by
    ext i; exact vecMul_pivot_of_apply_pivot h₁ u.1 i), fun w ↦ (by
    ext j; exact congr_fun ((mem_range_vecMulLinear_iff_of_apply_pivot h₁ w.1).mp w.2.1) j)⟩
  have hker := e.finrank_eq; rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  dsimp only [f] at hrn hker; rw [rankDist_def]; omega
/-- The $k \times n$ generator matrix $(I_k \mid A)$ prefixing $A$ with $I_k$. -/
def liftMatrix (A : Matrix (Fin k) (Fin (n - k)) R) : Matrix (Fin k) (Fin n) R := fun i j ↦ if _ :
    j.val < k then (if i.val = j.val then 1 else 0) else A i ⟨j.val - k, by omega⟩
lemma liftMatrix_apply (A : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j : Fin n) :
    liftMatrix A i j = if _ : j.val < k then (if i.val = j.val then 1 else 0)
      else A i ⟨j.val - k, by omega⟩ := rfl
@[simp] lemma liftMatrix_left (hk : k ≤ n) (A : Matrix (Fin k) (Fin (n - k)) R) (i j : Fin k) :
    liftMatrix A i (Fin.castLE hk j) = (1 : Matrix (Fin k) (Fin k) R) i j := by
  simp [liftMatrix, j.isLt, Matrix.one_apply, Fin.ext_iff]
@[simp] lemma liftMatrix_right (hk : k ≤ n) (A : Matrix (Fin k) (Fin (n - k)) R) (i : Fin k) (j :
    Fin (n - k)) : liftMatrix A i ⟨k + j.val, by omega⟩ = A i j := by
  simp [liftMatrix, show ¬ k + j.val < k by omega]
private lemma liftMatrix_pivot (hk : k ≤ n) (A : Matrix (Fin k) (Fin (n - k)) R) (r i : Fin k) :
    liftMatrix A r (Fin.castLE hk i) = if r = i then 1 else 0 := by
  simp [liftMatrix, i.isLt, Fin.ext_iff]
private lemma vecMul_liftMatrix_right (hk : k ≤ n) (A : Matrix (Fin k) (Fin (n - k)) S) (u : Fin k →
    S) (j : Fin (n - k)) : (u ᵥ* liftMatrix A) ⟨k + j.val, by omega⟩ = (u ᵥ* A) j := by
  change ∑ r : Fin k, u r * liftMatrix A r ⟨k + j.val, by omega⟩ = ∑ r : Fin k, u r * A r j
  exact Finset.sum_congr rfl fun _ _ ↦ (by rw [liftMatrix_right hk])
/-- The $k$-dimensional lifted subspace $\mathrm{rowspace}(I_k \mid A) \le F^n$. -/
def liftSubspace (A : Matrix (Fin k) (Fin (n - k)) F) : Submodule F (Fin n → F) := LinearMap.range
    (liftMatrix A).vecMulLinear
lemma liftSubspace_def (A : Matrix (Fin k) (Fin (n - k)) F) :
    liftSubspace A = LinearMap.range (liftMatrix A).vecMulLinear := rfl
lemma mem_liftSubspace_iff (hk : k ≤ n) (A : Matrix (Fin k) (Fin (n - k)) F) (v : Fin n → F) : v ∈
    liftSubspace A ↔ (fun i : Fin k ↦ v (Fin.castLE hk i)) ᵥ* liftMatrix A = v :=
    mem_range_vecMulLinear_iff_of_apply_pivot (liftMatrix_pivot hk A) v
theorem liftSubspace_injective (hk : k ≤ n) : Function.Injective (liftSubspace (F := F) (n := n) (k
    := k)) := fun A B hAB ↦ (by have hM := eq_of_range_vecMulLinear_eq_of_apply_pivot
                                  (liftMatrix_pivot hk A) (liftMatrix_pivot hk B) hAB; ext i j
                                simpa [liftMatrix_right hk] using congr_fun (congr_fun hM i) ⟨k +
                                  j.val, by omega⟩)
theorem finrank_liftSubspace (hk : k ≤ n) (A : Matrix (Fin k) (Fin (n - k)) F) : Module.finrank F
    (liftSubspace A) = k := finrank_range_vecMulLinear_of_apply_pivot (liftMatrix_pivot hk A)
theorem subspaceDist_liftSubspace_eq_two_mul_rankDist (hk : k ≤ n) (A B : Matrix (Fin k) (Fin (n -
    k)) F) : SubspaceCode.subspaceDist (liftSubspace A) (liftSubspace B) = 2 * rankDist A B := by
  rw [liftSubspace, liftSubspace, subspaceDist_range_vecMulLinear_of_apply_pivot (liftMatrix_pivot
    hk A) (liftMatrix_pivot hk B)]; refine congrArg (2 * ·) (rankDist_eq_of_vecMul_eq _ _ _ _ fun u
    ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · ext j; have hval := congr_fun h ⟨k + j.val, by omega⟩
    rw [vecMul_liftMatrix_right hk A u j, vecMul_liftMatrix_right hk B u j] at hval; exact hval
  · ext j; by_cases hj : j.val < k
    · rw [show j = Fin.castLE hk ⟨j.val, hj⟩ from Fin.ext rfl, vecMul_pivot_of_apply_pivot
        (liftMatrix_pivot hk A), vecMul_pivot_of_apply_pivot (liftMatrix_pivot hk B)]
    · rw [show j = ⟨k + (j.val - k), by omega⟩ from Fin.ext (by dsimp; omega),
        vecMul_liftMatrix_right hk A u ⟨j.val - k, by omega⟩, vecMul_liftMatrix_right hk B u ⟨j.val
        - k, by omega⟩, h]
/-- The lifted subspace code $\mathscr{C} = \{\mathrm{rowspace}(I_k \mid A) \mid A \in D\}$. -/
def liftedCode (D : Set (Matrix (Fin k) (Fin (n - k)) F)) : Set (Submodule F (Fin n → F)) :=
    liftSubspace '' D
lemma liftedCode_def (D : Set (Matrix (Fin k) (Fin (n - k)) F)) :
    liftedCode D = liftSubspace '' D := rfl
@[simp] lemma mem_liftedCode_iff (D : Set (Matrix (Fin k) (Fin (n - k)) F))
    (U : Submodule F (Fin n → F)) : U ∈ liftedCode D ↔ ∃ A ∈ D, liftSubspace A = U :=
  Iff.rfl
theorem isConstantDimCode_liftedCode (hk : k ≤ n) (D : Set (Matrix (Fin k) (Fin (n - k)) F)) :
    SubspaceCode.IsConstantDimCode k (liftedCode D) := by
  rintro _ ⟨A, _, rfl⟩; exact finrank_liftSubspace hk A
theorem isMinDistCode_liftedCode (hk : k ≤ n) {D : Set (Matrix (Fin k) (Fin (n - k)) F)} (hD : ∀ A ∈
    D, ∀ B ∈ D, A ≠ B → δ ≤ rankDist A B) : SubspaceCode.IsMinDistCode (2 * δ) (liftedCode D) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne; rw [subspaceDist_liftSubspace_eq_two_mul_rankDist hk A
    B]; exact Nat.mul_le_mul_left 2 (hD A hA B hB (fun h ↦ hne (congrArg liftSubspace h)))
/-- **Theorem 2.1**: parameters of a lifted linear MRD code for $n \ge 2k$. -/
theorem liftedCode_of_isLinearMRDCode [Fintype F] (hn : 2 * k ≤ n) (hδ : 1 ≤ δ) {D : Submodule F
    (Matrix (Fin k) (Fin (n - k)) F)} (hD : IsLinearMRDCode F δ D) : SubspaceCode.IsConstantDimCode
    k (liftedCode (D : Set (Matrix (Fin k) (Fin (n - k)) F))) ∧ SubspaceCode.IsMinDistCode (2 * δ)
    (liftedCode (D : Set (Matrix (Fin k) (Fin (n - k)) F))) ∧ (liftedCode (D : Set (Matrix (Fin k)
    (Fin (n - k)) F))).ncard = Fintype.card F ^ ((n - k) * (k + 1 - δ)) := by
  have hk : k ≤ n := (by omega); have hkn : k ≤ n - k := (by omega); rcases hD.isRankMetricCode with
    ⟨hcard, hdist⟩; rw [mrdBound_of_le hkn hδ] at hcard; refine ⟨isConstantDimCode_liftedCode hk _,
    isMinDistCode_liftedCode hk hdist, ?_⟩; rw [liftedCode, Set.ncard_image_of_injective _
    (liftSubspace_injective hk), hcard]
end
/-- Predicate asserting that a subspace code `C` contains a lifted $(n, 2\delta, k)_q$ linear MRD
subcode. -/
def ContainsLiftedMRDCode {n : ℕ} (F : Type*) [Field F] (k δ : ℕ)
    (C : Set (Submodule F (Fin n → F))) : Prop :=
  ∃ D : Submodule F (Matrix (Fin k) (Fin (n - k)) F),
    IsLinearMRDCode F δ D ∧ liftedCode (D : Set (Matrix (Fin k) (Fin (n - k)) F)) ⊆ C
/-- Extremal size $\overline{A}_q(n, d, k)$ of an $(n, d, k)_q$ code with a lifted MRD subcode. -/
noncomputable def maxLMRDCodeCard (F : Type*) [Field F] (n d k : ℕ) : ℕ := sSup {M : ℕ | ∃ C : Set
    (Submodule F (Fin n → F)), SubspaceCode.IsConstantDimCode k C ∧ SubspaceCode.IsMinDistCode d C ∧
    ContainsLiftedMRDCode F k (d / 2) C ∧ C.ncard = M}
theorem le_maxLMRDCodeCard {F : Type*} [Field F] [Finite F] {n d k : ℕ}
    {C : Set (Submodule F (Fin n → F))} (hdim : SubspaceCode.IsConstantDimCode k C)
    (hdist : SubspaceCode.IsMinDistCode d C) (hlmrd : ContainsLiftedMRDCode F k (d / 2) C) :
    C.ncard ≤ maxLMRDCodeCard F n d k := by
  refine le_csSup ⟨SubspaceCode.maxCodeCard F (Fin n → F) k d, ?_⟩ ⟨C, hdim, hdist, hlmrd, rfl⟩
  rintro M ⟨C', hdim', hdist', _, rfl⟩; exact hdim'.ncard_le_maxCodeCard hdist'
theorem maxLMRDCodeCard_le_maxCodeCard (F : Type*) [Field F] [Finite F] (n d k : ℕ) :
    maxLMRDCodeCard F n d k ≤ SubspaceCode.maxCodeCard F (Fin n → F) k d := by
  unfold maxLMRDCodeCard; by_cases hne : ({M : ℕ | ∃ C : Set (Submodule F (Fin n → F)),
    SubspaceCode.IsConstantDimCode k C ∧ SubspaceCode.IsMinDistCode d C ∧ ContainsLiftedMRDCode F k
    (d / 2) C ∧ C.ncard = M}).Nonempty
  · exact csSup_le hne fun M ⟨C, hdim, hdist, _, hM⟩ ↦ hM ▸ hdim.ncard_le_maxCodeCard hdist
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _
section
variable {F S R : Type*} [Field F] [Semiring S] [Zero R] [One R] {n m k δ m₁ n₁ : ℕ}
/-! ### 2. RREF $EF(U)$, Identifying Vector $\nu(U)$, Ferrers Tableaux, and Example 2.2 -/
/-- Finset of pivot coordinate indices where a binary vector `v` equals `1`. -/
def pivotFinset (v : Fin n → Fin 2) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ v j = 1)
lemma pivotFinset_def (v : Fin n → Fin 2) :
    pivotFinset v = Finset.univ.filter (fun j : Fin n ↦ v j = 1) := rfl
/-- Finset of non-pivot coordinate indices where a binary vector `v` differs from `1`. -/
def nonPivotFinset (v : Fin n → Fin 2) : Finset (Fin n) := (pivotFinset v)ᶜ
lemma nonPivotFinset_def (v : Fin n → Fin 2) : nonPivotFinset v = (pivotFinset v)ᶜ := rfl
@[simp, grind =] lemma mem_pivotFinset_iff (v : Fin n → Fin 2) (j : Fin n) : j ∈ pivotFinset v ↔ v j
    = 1 := by simp [pivotFinset]
@[simp, grind =] lemma mem_nonPivotFinset_iff (v : Fin n → Fin 2) (j : Fin n) : j ∈ nonPivotFinset v
    ↔ v j ≠ 1 := by simp [nonPivotFinset]
lemma fin2_eq_zero_iff_ne_one (x : Fin 2) : x = 0 ↔ x ≠ 1 := by fin_cases x <;> decide
lemma fin2_eq_one_iff_ne_zero (x : Fin 2) : x = 1 ↔ x ≠ 0 := by fin_cases x <;> decide
/-- Hamming weight of a binary vector `v`, i.e., `(pivotFinset v).card`. -/
def binWeight (v : Fin n → Fin 2) : ℕ := (pivotFinset v).card
lemma binWeight_def (v : Fin n → Fin 2) : binWeight v = (pivotFinset v).card := rfl
lemma binWeight_eq_hammingNorm (v : Fin n → Fin 2) : binWeight v = hammingNorm v := by
  simp only [binWeight, pivotFinset, hammingNorm, fin2_eq_one_iff_ne_zero]
lemma binWeight_le (n : ℕ) (v : Fin n → Fin 2) : binWeight v ≤ n := (Finset.card_le_univ
    (pivotFinset v)).trans_eq (Fintype.card_fin n)
@[simp] lemma card_nonPivotFinset (v : Fin n → Fin 2) : (nonPivotFinset v).card = n - binWeight v :=
    by rw [nonPivotFinset, Finset.card_compl, Fintype.card_fin, binWeight]
lemma binVec_ext_of_pivotFinset {u v : Fin n → Fin 2} (h : pivotFinset u = pivotFinset v) : u = v :=
    by funext j; have hj := Finset.ext_iff.mp h j; rw [mem_pivotFinset_iff, mem_pivotFinset_iff]
         at hj; generalize u j = x, v j = y at hj ⊢; fin_cases x <;> fin_cases y <;> revert hj <;>
         decide
/-- Order isomorphism from `Fin (binWeight v)` to `pivotFinset v`. -/
def pivotOrderIso (v : Fin n → Fin 2) : Fin (binWeight v) ≃o ↥(pivotFinset v) := (pivotFinset
    v).orderIsoOfFin (rfl : (pivotFinset v).card = binWeight v)
/-- Order isomorphism from `Fin (n - binWeight v)` to `nonPivotFinset v`. -/
def nonPivotOrderIso (v : Fin n → Fin 2) : Fin (n - binWeight v) ≃o ↥(nonPivotFinset v) :=
    (nonPivotFinset v).orderIsoOfFin (card_nonPivotFinset v)
/-- Strictly monotone embedding of `Fin (binWeight v)` onto `pivotFinset v`. -/
def pivotOrderEmb (v : Fin n → Fin 2) : Fin (binWeight v) ↪o Fin n := (pivotFinset v).orderEmbOfFin
    (rfl : (pivotFinset v).card = binWeight v)
/-- Strictly monotone embedding of `Fin (n - binWeight v)` onto `nonPivotFinset v`. -/
def nonPivotOrderEmb (v : Fin n → Fin 2) : Fin (n - binWeight v) ↪o Fin n := (nonPivotFinset
    v).orderEmbOfFin (card_nonPivotFinset v)
lemma apply_pivotOrderEmb (v : Fin n → Fin 2) (i : Fin (binWeight v)) : v (pivotOrderEmb v i) = 1 :=
    (mem_pivotFinset_iff v _).mp ((pivotFinset v).orderEmbOfFin_mem rfl i)
lemma apply_nonPivotOrderEmb (v : Fin n → Fin 2) (c : Fin (n - binWeight v)) : v (nonPivotOrderEmb v
    c) = 0 := (fin2_eq_zero_iff_ne_one _).mpr ((mem_nonPivotFinset_iff v _).mp ((nonPivotFinset
    v).orderEmbOfFin_mem _ c))
lemma eq_pivotOrderEmb_or_nonPivotOrderEmb (v : Fin n → Fin 2) (j : Fin n) : (∃ r : Fin (binWeight
    v), pivotOrderEmb v r = j) ∨ (∃ c : Fin (n - binWeight v), nonPivotOrderEmb v c = j) := if hv :
    v j = 1 then Or.inl ⟨(pivotOrderIso v).symm ⟨j, (mem_pivotFinset_iff v j).mpr hv⟩, congrArg
    Subtype.val ((pivotOrderIso v).apply_symm_apply _)⟩ else Or.inr ⟨(nonPivotOrderIso v).symm ⟨j,
    (mem_nonPivotFinset_iff v j).mpr hv⟩, congrArg Subtype.val ((nonPivotOrderIso
    v).apply_symm_apply _)⟩
private lemma orderEmb_eq_of_range_eq {p₁ p₂ : Fin k ↪o Fin n} (h : Set.range p₁ = Set.range p₂) :
    p₁ = p₂ := by let s : Finset (Fin n) := Finset.image p₂ Finset.univ; have hs : s.card = k := (by
                    rw [Finset.card_image_of_injective _ p₂.injective, Finset.card_univ,
                      Fintype.card_fin]); refine (Finset.orderEmbOfFin_unique' hs fun x ↦ ?_).trans
                    (Finset.orderEmbOfFin_unique' hs fun x ↦ by simp [s]).symm; simp only [s,
                    Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range, ← h]; exact
                    Set.mem_range_self x
/-- Reduced row echelon form (RREF) of $M$ with pivot column embedding $p$. -/
structure IsRREF (M : Matrix (Fin k) (Fin n) S) (p : Fin k ↪o Fin n) : Prop where
  pivot_eq_one : ∀ i : Fin k, M i (p i) = 1
  eq_zero_of_lt : ∀ (i : Fin k) (j : Fin n), j < p i → M i j = 0
  pivot_col_eq_zero : ∀ (r i : Fin k), r ≠ i → M r (p i) = 0
lemma IsRREF.apply_pivot {M : Matrix (Fin k) (Fin n) S} {p : Fin k ↪o Fin n} (hM : IsRREF M p) (r i
    : Fin k) : M r (p i) = if r = i then 1 else 0 := by
  split_ifs with h <;> [exact h ▸ hM.pivot_eq_one i; exact hM.pivot_col_eq_zero r i h]
lemma IsRREF.vecMul_pivot {M : Matrix (Fin k) (Fin n) S} {p : Fin k ↪o Fin n} (hM : IsRREF M p) (u :
    Fin k → S) (i : Fin k) : (u ᵥ* M) (p i) = u i := vecMul_pivot_of_apply_pivot hM.apply_pivot u i
lemma IsRREF.finrank_range_vecMulLinear {M : Matrix (Fin k) (Fin n) F} {p : Fin k ↪o Fin n} (hM :
    IsRREF M p) : Module.finrank F (LinearMap.range M.vecMulLinear) = k :=
    finrank_range_vecMulLinear_of_apply_pivot hM.apply_pivot
private lemma range_vecMulLinear_submatrix {k₁ k₂ : ℕ} (M : Matrix (Fin k₂) (Fin n) S) (e : Fin k₁ ≃
    Fin k₂) : LinearMap.range (M.submatrix e id).vecMulLinear = LinearMap.range M.vecMulLinear := by
  ext w; simp only [LinearMap.mem_range]; refine ⟨fun ⟨u, hu⟩ ↦ ⟨u ∘ e.symm, ?_⟩, fun ⟨u, hu⟩ ↦
    ⟨u ∘ e, ?_⟩⟩
  · ext j; rw [← hu]; change ∑ r, u (e.symm r) * M r j = ∑ i, u i * M (e i) j
    simpa using e.symm.sum_comp (fun i ↦ u i * M (e i) j)
  · ext j; rw [← hu]; exact e.sum_comp (fun r ↦ u r * M r j)
/-- Set of pivot column indices of a linear subspace `U ≤ F^n`. -/
def pivotCols (U : Submodule S (Fin n → S)) : Set (Fin n) := {c : Fin n | ∃ v ∈ U, (∀ j < c, v j =
    0) ∧ v c ≠ 0}
lemma pivotCols_mono {U V : Submodule S (Fin n → S)} (h : U ≤ V) : pivotCols U ⊆ pivotCols V := fun
    _ ⟨v, hv, hlt, hne⟩ ↦ ⟨v, h hv, hlt, hne⟩
theorem IsRREF.pivotCols_range_vecMulLinear {M : Matrix (Fin k) (Fin n) F} {p : Fin k ↪o Fin n} (hM
    : IsRREF M p) : pivotCols (LinearMap.range M.vecMulLinear) = Set.range p := by classical
  ext c; simp only [pivotCols, Set.mem_ofPred_eq, LinearMap.mem_range, Set.mem_range]; constructor
  · rintro ⟨_, ⟨u, rfl⟩, hlt, hne⟩; let S : Finset (Fin k) := Finset.univ.filter (fun r ↦ u r ≠ 0)
    have hS : S.Nonempty := (by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; apply hne; change ∑ r, u r * M r c
        = 0; refine Finset.sum_eq_zero fun r _ ↦ ?_; have hr : u r = 0 := (by
        by_contra hne'; exact Finset.notMem_empty r (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          hne'⟩)); simp [hr]); let i := S.min' hS; have hpi_ne : (u ᵥ* M) (p i) ≠ 0 := (by
      rw [hM.vecMul_pivot]; exact (Finset.mem_filter.mp (S.min'_mem hS)).2)
    have hc_le : c ≤ p i := not_lt.mp fun hlt' ↦ hpi_ne (hlt (p i) hlt')
    have hsum_ne : ∑ r, u r * M r c ≠ 0 := hne; obtain ⟨r, _, hrc_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hir : i ≤ r := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, left_ne_zero_of_mul
      hrc_ne⟩); have hpr_le : p r ≤ c := not_lt.mp fun hlt' ↦ right_ne_zero_of_mul hrc_ne
                  (hM.eq_zero_of_lt r c hlt'); exact ⟨i, le_antisymm ((p.monotone hir).trans hpr_le)
      hc_le⟩
  · rintro ⟨i, rfl⟩; exact ⟨Pi.single i 1 ᵥ* M, ⟨Pi.single i 1, rfl⟩, fun j hj ↦
      (single_vecMul_apply M i j).trans (hM.eq_zero_of_lt i j hj), by rw [hM.vecMul_pivot]; simp⟩
theorem IsRREF.unique {M₁ M₂ : Matrix (Fin k) (Fin n) F} {p₁ p₂ : Fin k ↪o Fin n} (h₁ : IsRREF M₁
    p₁) (h₂ : IsRREF M₂ p₂) (hrow : LinearMap.range M₁.vecMulLinear = LinearMap.range
    M₂.vecMulLinear) : p₁ = p₂ ∧ M₁ = M₂ := by
  have hp : p₁ = p₂ := orderEmb_eq_of_range_eq (by
    rw [← h₁.pivotCols_range_vecMulLinear, hrow, h₂.pivotCols_range_vecMulLinear]); exact ⟨hp,
    eq_of_range_vecMulLinear_eq_of_apply_pivot h₁.apply_pivot (hp ▸ h₂.apply_pivot) hrow⟩
theorem exists_isRREF (U : Submodule F (Fin n → F)) : ∃ (M : Matrix (Fin (Module.finrank F U)) (Fin
    n) F) (p : Fin (Module.finrank F U) ↪o Fin n), IsRREF M p ∧ LinearMap.range M.vecMulLinear = U
    := by classical
  let b := Module.finBasis F U; let L := List.ofFn fun i ↦ (b i : Fin n → F)
  let M₀ := TauCeti.rowReduceMatrix L; let p₀ : Fin (TauCeti.rowReduce L).length ↪o Fin n :=
                                         OrderEmbedding.ofStrictMono (fun i ↦ ((TauCeti.rowReduce
                                         L).get i).1) (TauCeti.strictMono_fst_get_rowReduce L)
  have hM₀ : IsRREF M₀ p₀ := ⟨fun _ ↦ (by dsimp [M₀]; rw [TauCeti.rowReduceMatrix_apply]; exact
                                            TauCeti.rowReduce_self L (List.get_mem _ _)), fun _ _ hj
    ↦ (by dsimp [M₀]; rw [TauCeti.rowReduceMatrix_apply]; exact TauCeti.rowReduce_eq_zero_of_lt L
            (List.get_mem _ _) hj), fun _ _ hne ↦ (by
    dsimp [M₀]; rw [TauCeti.rowReduceMatrix_apply]; exact TauCeti.rowReduce_eq_zero_of_ne L
      (List.get_mem _ _) (List.get_mem _ _) (p₀.injective.ne hne.symm))⟩; have hrow₀ :
    LinearMap.range M₀.vecMulLinear = U := (by
    have hspan : LinearMap.range M₀.vecMulLinear = Submodule.span F (Set.range M₀.row) := (by
      ext w; rw [LinearMap.mem_range, Finsupp.mem_span_range_iff_exists_finsupp]; refine ⟨fun ⟨u,
        hu⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm u, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩ <;> (ext j; simp [← ‹_ =
        w›, Finsupp.sum_fintype, Matrix.vecMul, dotProduct])); rw [hspan,
      TauCeti.range_row_rowReduceMatrix, TauCeti.span_rowReduce]; have hL : {v : Fin n → F | v ∈ L}
      = U.subtype '' Set.range (b : Fin (Module.finrank F U) → U) := (by ext v; simp [L]); rw [hL, ←
      Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]); have hlen :
    (TauCeti.rowReduce L).length = Module.finrank F U := (by
    rw [← hM₀.finrank_range_vecMulLinear, hrow₀]); let e := Fin.castOrderIso hlen.symm; refine
    ⟨M₀.submatrix e id, e.toOrderEmbedding.trans p₀, ⟨fun i ↦ hM₀.pivot_eq_one (e i), fun i j hj ↦
    hM₀.eq_zero_of_lt (e i) j hj, fun r i hne ↦ hM₀.pivot_col_eq_zero (e r) (e i) (e.injective.ne
    hne)⟩, (range_vecMulLinear_submatrix M₀ e.toEquiv).trans hrow₀⟩
/-- Unique reduced row echelon form matrix $EF(U)$ representing a subspace `U`. -/
noncomputable def rrefMatrix (U : Submodule F (Fin n → F)) : Matrix (Fin (Module.finrank F U)) (Fin
    n) F := (exists_isRREF U).choose
/-- Strictly increasing pivot-column embedding associated to `rrefMatrix U`. -/
noncomputable def rrefPivotEmb (U : Submodule F (Fin n → F)) : Fin (Module.finrank F U) ↪o Fin n :=
    (exists_isRREF U).choose_spec.choose
theorem isRREF_rrefMatrix (U : Submodule F (Fin n → F)) : IsRREF (rrefMatrix U) (rrefPivotEmb U) :=
    (exists_isRREF U).choose_spec.choose_spec.1
@[simp] theorem range_vecMulLinear_rrefMatrix (U : Submodule F (Fin n → F)) : LinearMap.range
    (rrefMatrix U).vecMulLinear = U := (exists_isRREF U).choose_spec.choose_spec.2
/-- Definition 2.10: the identifying vector $\nu(U) \in \mathbb{F}_2^n$. -/
noncomputable def identifyingVec (U : Submodule F (Fin n → F)) : Fin n → Fin 2 := open scoped
    Classical in fun j ↦ if j ∈ pivotCols U then 1 else 0
@[simp] lemma identifyingVec_eq_one_iff (U : Submodule F (Fin n → F)) (j : Fin n) : identifyingVec U
    j = 1 ↔ j ∈ pivotCols U := by classical simp [identifyingVec]
lemma IsRREF.pivotFinset_identifyingVec_eq {M : Matrix (Fin k) (Fin n) F} {p : Fin k ↪o Fin n} (hM :
    IsRREF M p) : pivotFinset (identifyingVec (LinearMap.range M.vecMulLinear)) = Finset.image p
    Finset.univ := by ext j; simp [identifyingVec_eq_one_iff, hM.pivotCols_range_vecMulLinear]
lemma pivotFinset_identifyingVec (U : Submodule F (Fin n → F)) : pivotFinset (identifyingVec U) =
    Finset.image (rrefPivotEmb U) Finset.univ := by simpa only [range_vecMulLinear_rrefMatrix] using
    (isRREF_rrefMatrix U).pivotFinset_identifyingVec_eq
@[simp] theorem binWeight_identifyingVec (U : Submodule F (Fin n → F)) : binWeight (identifyingVec
    U) = Module.finrank F U := by rw [binWeight, pivotFinset_identifyingVec,
    Finset.card_image_of_injective _ (rrefPivotEmb U).injective, Finset.card_univ, Fintype.card_fin]
theorem finrank_eq_of_identifyingVec_eq {U V : Submodule F (Fin n → F)} (h : identifyingVec U =
    identifyingVec V) : Module.finrank F U = Module.finrank F V := by
  rw [← binWeight_identifyingVec U, ← binWeight_identifyingVec V, h]
lemma pivotOrderEmb_identifyingVec (U : Submodule F (Fin n → F)) (i : Fin (binWeight (identifyingVec
    U))) : pivotOrderEmb (identifyingVec U) i = rrefPivotEmb U (Fin.cast (binWeight_identifyingVec
    U) i) := by have h : pivotOrderEmb (identifyingVec U) = (Fin.castOrderIso
                  (binWeight_identifyingVec U)).toOrderEmbedding.trans (rrefPivotEmb U) := (by
                  apply orderEmb_eq_of_range_eq; ext j; simp only [pivotOrderEmb,
                    Finset.range_orderEmbOfFin, pivotFinset_identifyingVec, Finset.coe_image,
                    Finset.coe_univ, Set.image_univ, Set.mem_range, RelEmbedding.coe_trans,
                    OrderIso.coe_toOrderEmbedding, Function.comp_apply, Fin.castOrderIso_apply]
                  exact ⟨fun ⟨a, ha⟩ ↦ ⟨Fin.cast (binWeight_identifyingVec U).symm a, by
                    simpa using ha⟩, fun ⟨a, ha⟩ ↦ ⟨Fin.cast (binWeight_identifyingVec U) a, ha⟩⟩)
                exact congr_fun (congrArg DFunLike.coe h) i
/-- The Ferrers diagram $\mathcal{F}_v$ of size $\mathrm{wt}(v) \times (n - \mathrm{wt}(v))$. -/
def ferrersDiagramOfVec (v : Fin n → Fin 2) : RectFerrersDiagram (binWeight v) (n - binWeight v) :=
    ⟨fun c ↦ (Finset.univ.filter (fun i : Fin (binWeight v) ↦ pivotOrderEmb v i < nonPivotOrderEmb v
    c)).card, fun _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin _), fun _ _ hc ↦
    Finset.card_le_card fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le
    (Finset.mem_filter.mp hi).2 ((nonPivotOrderEmb v).monotone hc)⟩⟩
theorem lt_colHeight_ferrersDiagramOfVec_iff (v : Fin n → Fin 2) (i : Fin (binWeight v)) (c : Fin (n
    - binWeight v)) : i.val < (ferrersDiagramOfVec v).colHeight c ↔ pivotOrderEmb v i <
    nonPivotOrderEmb v c := by
  let S := Finset.univ.filter (fun r ↦ pivotOrderEmb v r < nonPivotOrderEmb v c)
  change i.val < S.card ↔ _; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot; have hsub : S ⊆ Finset.Iio i := fun r hr ↦ (by
      rw [Finset.mem_Iio]; by_contra hge; exact hnot (lt_of_le_of_lt ((pivotOrderEmb v).monotone
        (not_lt.mp hge)) (Finset.mem_filter.mp hr).2)); have hcard := (Finset.card_le_card
                                                          hsub).trans_eq (Fin.card_Iio i); omega
  · have hsub : Finset.Iic i ⊆ S := fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt ((pivotOrderEmb v).monotone (Finset.mem_Iic.mp hr)) hlt⟩
    have hcard := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub); omega
/-- Block echelon-form matrix obtained by placing `A` into the non-pivot columns of `v`. -/
def echelonMatrix (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n - binWeight v)) R) :
    Matrix (Fin (binWeight v)) (Fin n) R := fun i j ↦ if hv : v j = 1 then if i = (pivotOrderIso
    v).symm ⟨j, (mem_pivotFinset_iff v j).mpr hv⟩ then 1 else 0 else A i ((nonPivotOrderIso v).symm
    ⟨j, (mem_nonPivotFinset_iff v j).mpr hv⟩)
@[simp] lemma echelonMatrix_pivot (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n -
    binWeight v)) R) (i r : Fin (binWeight v)) : echelonMatrix v A i (pivotOrderEmb v r) = if i = r
    then 1 else 0 := by have hv : v (pivotOrderEmb v r) = 1 := apply_pivotOrderEmb v r; have hsymm :
                          (pivotOrderIso v).symm ⟨pivotOrderEmb v r, (mem_pivotFinset_iff v _).mpr
                          hv⟩ = r := (pivotOrderIso v).symm_apply_apply r; dsimp only
                          [echelonMatrix]; rw [dite_eq_left hv, hsymm]
@[simp] lemma echelonMatrix_nonPivot (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n -
    binWeight v)) R) (i : Fin (binWeight v)) (c : Fin (n - binWeight v)) :
    echelonMatrix v A i (nonPivotOrderEmb v c) = A i c := by
  have hv : v (nonPivotOrderEmb v c) ≠ 1 := (fin2_eq_zero_iff_ne_one _).mp (apply_nonPivotOrderEmb v
    c); have hsymm : (nonPivotOrderIso v).symm ⟨nonPivotOrderEmb v c, (mem_nonPivotFinset_iff v
          _).mpr hv⟩ = c := (nonPivotOrderIso v).symm_apply_apply c; dsimp only [echelonMatrix]
  rw [dite_eq_right hv, hsymm]
lemma vecMul_echelonMatrix_pivot (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n -
    binWeight v)) S) (u : Fin (binWeight v) → S) (i : Fin (binWeight v)) : (u ᵥ* echelonMatrix v A)
    (pivotOrderEmb v i) = u i := vecMul_pivot_of_apply_pivot (echelonMatrix_pivot v A) u i
lemma vecMul_echelonMatrix_nonPivot (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n -
    binWeight v)) S) (u : Fin (binWeight v) → S) (c : Fin (n - binWeight v)) :
    (u ᵥ* echelonMatrix v A) (nonPivotOrderEmb v c) = (u ᵥ* A) c := by
  change ∑ r, u r * echelonMatrix v A r (nonPivotOrderEmb v c) = ∑ r, u r * A r c; exact
    Finset.sum_congr rfl fun _ _ ↦ (by rw [echelonMatrix_nonPivot])
theorem isRREF_echelonMatrix (v : Fin n → Fin 2) {A : Matrix (Fin (binWeight v)) (Fin (n - binWeight
    v)) S} (hA : A ∈ (ferrersDiagramOfVec v).matrixSpace S) : IsRREF (echelonMatrix v A)
    (pivotOrderEmb v) := by refine ⟨fun i ↦ by simp, fun i j hj ↦ ?_, fun r i hne ↦ by simp [hne]⟩
                            rcases eq_pivotOrderEmb_or_nonPivotOrderEmb v j with ⟨r, rfl⟩ | ⟨c, rfl⟩
                            · rw [echelonMatrix_pivot, ite_eq_right (fun h ↦ hj.ne (congrArg
                                (pivotOrderEmb v) h.symm))]
                            · rw [echelonMatrix_nonPivot]; exact hA i c (not_lt.mp
                                ((lt_colHeight_ferrersDiagramOfVec_iff v i c).not.mpr (not_lt_of_gt
                                hj)))
/-- The echelon-lifted subspace $\mathrm{rowspace}(\mathrm{echelonMatrix}\,v\,A) \le F^n$. -/
def echelonLift (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n - binWeight v)) F) :
    Submodule F (Fin n → F) := LinearMap.range (echelonMatrix v A).vecMulLinear
lemma mem_echelonLift_iff (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n - binWeight
    v)) F) (w : Fin n → F) : w ∈ echelonLift v A ↔ (fun i : Fin (binWeight v) ↦ w (pivotOrderEmb v
    i)) ᵥ* echelonMatrix v A = w := mem_range_vecMulLinear_iff_of_apply_pivot (echelonMatrix_pivot v
    A) w
theorem echelonLift_injective (v : Fin n → Fin 2) : Function.Injective (echelonLift v : Matrix (Fin
    (binWeight v)) (Fin (n - binWeight v)) F → Submodule F (Fin n → F)) := by
  intro A B hAB; have hM := eq_of_range_vecMulLinear_eq_of_apply_pivot (echelonMatrix_pivot v A)
                   (echelonMatrix_pivot v B) hAB; ext i c; simpa [echelonMatrix_nonPivot] using
    congr_fun (congr_fun hM i) (nonPivotOrderEmb v c)
@[simp] theorem finrank_echelonLift (v : Fin n → Fin 2) (A : Matrix (Fin (binWeight v)) (Fin (n -
    binWeight v)) F) : Module.finrank F (echelonLift v A) = binWeight v :=
    finrank_range_vecMulLinear_of_apply_pivot (echelonMatrix_pivot v A)
@[simp] theorem identifyingVec_echelonLift (v : Fin n → Fin 2) {A : Matrix (Fin (binWeight v)) (Fin
    (n - binWeight v)) F} (hA : A ∈ (ferrersDiagramOfVec v).matrixSpace F) : identifyingVec
    (echelonLift v A) = v := by apply binVec_ext_of_pivotFinset; rw [echelonLift,
    (isRREF_echelonMatrix v hA).pivotFinset_identifyingVec_eq]; exact
    Finset.image_orderEmbOfFin_univ (pivotFinset v) rfl
/-- Ferrers diagram `ferrersDiagramOfVec (identifyingVec U)` associated to a subspace `U`. -/
noncomputable def ferrersDiagramOfSubspace (U : Submodule F (Fin n → F)) : RectFerrersDiagram
    (binWeight (identifyingVec U)) (n - binWeight (identifyingVec U)) := ferrersDiagramOfVec
    (identifyingVec U)
/-- Matrix of non-pivot entries in the reduced row echelon form $EF(U)$ of `U`. -/
noncomputable def ferrersTableaux (U : Submodule F (Fin n → F)) : Matrix (Fin (binWeight
    (identifyingVec U))) (Fin (n - binWeight (identifyingVec U))) F := fun i c ↦ rrefMatrix U
    (Fin.cast (binWeight_identifyingVec U) i) (nonPivotOrderEmb (identifyingVec U) c)
/-- Explicit $3 \times 5$ RREF matrix over $\mathbb{F}_2$ from Example 2.2 (`limm1111.tex:324`). -/
def example2_2_matrix : Matrix (Fin 3) (Fin 5) (ZMod 2) := !![1, 1, 0, 0, 0; 0, 0, 1, 0, 1; 0, 0, 0,
    1, 0]
/-- Pivot-column embedding $\{0, 2, 3\} \hookrightarrow \mathrm{Fin}\,5$ for `example2_2_matrix`. -/
def example2_2_pivots : Fin 3 ↪o Fin 5 := OrderEmbedding.ofStrictMono ![0, 2, 3] (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide)
theorem isRREF_example2_2_matrix : IsRREF example2_2_matrix example2_2_pivots := ⟨fun i ↦ by
    fin_cases i <;> decide, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    fun r i hne ↦ by fin_cases r <;> fin_cases i <;> revert hne <;> decide⟩
theorem identifyingVec_example2_2 : identifyingVec (LinearMap.range example2_2_matrix.vecMulLinear)
    = ![1, 0, 1, 1, 0] := by have hp := isRREF_example2_2_matrix.pivotFinset_identifyingVec_eq
                             funext j; have hj := (mem_pivotFinset_iff _ j).symm.trans
                               (Finset.ext_iff.mp hp j); fin_cases j <;> first
                             | exact hj.mpr (by decide)
                             | exact (fin2_eq_zero_iff_ne_one _).mpr fun h ↦ absurd (hj.mp h) (by
                                 decide)
/-! ### 3. Lemmas 2.11, 2.12, and the Multilevel Construction Theorem -/
theorem hammingDist_add_two_mul_card_inter_pivotFinset (u v : Fin n → Fin 2) : hammingDist u v + 2 *
    (pivotFinset u ∩ pivotFinset v).card = binWeight u + binWeight v := by
  have hd : hammingDist u v = (pivotFinset u \ pivotFinset v).card + (pivotFinset v \ pivotFinset
    u).card := (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; refine congrArg
                     Finset.card ?_; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                     Finset.mem_union, Finset.mem_sdiff, mem_pivotFinset_iff]; generalize u j = x, v
                     j = y; fin_cases x <;> fin_cases y <;> decide)
  have hu_card := Finset.card_sdiff_add_card_inter (pivotFinset u) (pivotFinset v)
  have hv_card := Finset.card_sdiff_add_card_inter (pivotFinset v) (pivotFinset u); rw
    [Finset.inter_comm (pivotFinset v) (pivotFinset u)] at hv_card; rw [binWeight, binWeight, hd]
  omega
/-- **Lemma 2.11**: $d_H(\nu(U), \nu(V)) \le d_S(U, V)$. -/
theorem hammingDist_identifyingVec_le_subspaceDist (U V : Submodule F (Fin n → F)) : hammingDist
    (identifyingVec U) (identifyingVec V) ≤ SubspaceCode.subspaceDist U V := by
  have hinf_sub : pivotFinset (identifyingVec (U ⊓ V)) ⊆ pivotFinset (identifyingVec U) ∩
    pivotFinset (identifyingVec V) := fun j hj ↦ (by
    rw [Finset.mem_inter, mem_pivotFinset_iff, mem_pivotFinset_iff, identifyingVec_eq_one_iff,
      identifyingVec_eq_one_iff]; rw [mem_pivotFinset_iff, identifyingVec_eq_one_iff] at hj
    exact ⟨pivotCols_mono inf_le_left hj, pivotCols_mono inf_le_right hj⟩)
  have hinf_card := Finset.card_le_card hinf_sub; rw [← binWeight, binWeight_identifyingVec]
    at hinf_card; have hd_S := SubspaceCode.subspaceDist_add_two_mul_finrank_inf U V
  have hd_H := hammingDist_add_two_mul_card_inter_pivotFinset (identifyingVec U) (identifyingVec V)
  rw [binWeight_identifyingVec U, binWeight_identifyingVec V] at hd_H; omega
theorem IsRREF.subspaceDist_eq_two_mul_rankDist {M₁ M₂ : Matrix (Fin k) (Fin n) F} {p : Fin k ↪o Fin
    n} (h₁ : IsRREF M₁ p) (h₂ : IsRREF M₂ p) : SubspaceCode.subspaceDist (LinearMap.range
    M₁.vecMulLinear) (LinearMap.range M₂.vecMulLinear) = 2 * rankDist M₁ M₂ :=
    subspaceDist_range_vecMulLinear_of_apply_pivot h₁.apply_pivot h₂.apply_pivot
/-- **Lemma 2.12**: $d_S(U, V) = 2 d_R(EF(U), EF(V))$ if $\nu(U) = \nu(V)$. -/
theorem subspaceDist_eq_two_mul_rankDist_rrefMatrix {U V : Submodule F (Fin n → F)} (hUV :
    identifyingVec U = identifyingVec V) : SubspaceCode.subspaceDist U V = 2 * rankDist (rrefMatrix
    U) ((rrefMatrix V).submatrix (Fin.cast (finrank_eq_of_identifyingVec_eq hUV)) id) := by
  have hdim := finrank_eq_of_identifyingVec_eq hUV; let e := Fin.castOrderIso hdim; have hp :
    rrefPivotEmb U = e.toOrderEmbedding.trans (rrefPivotEmb V) := (by
    apply orderEmb_eq_of_range_eq; have himg : Finset.image (rrefPivotEmb U) Finset.univ =
      Finset.image (rrefPivotEmb V) Finset.univ := (by
      rw [← pivotFinset_identifyingVec U, ← pivotFinset_identifyingVec V, hUV]); simpa
      [Finset.coe_image] using congrArg (↑· : Finset (Fin n) → Set (Fin n)) himg); have h₂ : ∀ r i :
    Fin (Module.finrank F U), ((rrefMatrix V).submatrix (Fin.cast hdim) id) r (rrefPivotEmb U i) =
    if r = i then 1 else 0 := fun r i ↦ (by
    rw [hp]; change rrefMatrix V (e r) (rrefPivotEmb V (e i)) = if r = i then 1 else 0; rw
      [(isRREF_rrefMatrix V).apply_pivot (e r) (e i)]; simp [e.injective.eq_iff])
  have hrangeV : LinearMap.range ((rrefMatrix V).submatrix (Fin.cast hdim) id).vecMulLinear = V :=
    (range_vecMulLinear_submatrix (rrefMatrix V) e.toEquiv).trans (range_vecMulLinear_rrefMatrix V)
  conv_lhs => rw [← range_vecMulLinear_rrefMatrix U, ← hrangeV]
  exact subspaceDist_range_vecMulLinear_of_apply_pivot (isRREF_rrefMatrix U).apply_pivot h₂
@[simp] theorem rankDist_echelonMatrix (v : Fin n → Fin 2) (A B : Matrix (Fin (binWeight v)) (Fin (n
    - binWeight v)) F) : rankDist (echelonMatrix v A) (echelonMatrix v B) = rankDist A B := by
  refine rankDist_eq_of_vecMul_eq _ _ _ _ fun u ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext c; have hval := congr_fun h (nonPivotOrderEmb v c)
    rw [vecMul_echelonMatrix_nonPivot, vecMul_echelonMatrix_nonPivot] at hval; exact hval
  · ext j; rcases eq_pivotOrderEmb_or_nonPivotOrderEmb v j with ⟨r, rfl⟩ | ⟨c, rfl⟩
    · rw [vecMul_echelonMatrix_pivot, vecMul_echelonMatrix_pivot]
    · rw [vecMul_echelonMatrix_nonPivot, vecMul_echelonMatrix_nonPivot, h]
theorem subspaceDist_echelonLift_eq_two_mul_rankDist (v : Fin n → Fin 2) (A B : Matrix (Fin
    (binWeight v)) (Fin (n - binWeight v)) F) : SubspaceCode.subspaceDist (echelonLift v A)
    (echelonLift v B) = 2 * rankDist A B := by rw [echelonLift, echelonLift,
    subspaceDist_range_vecMulLinear_of_apply_pivot (echelonMatrix_pivot v A) (echelonMatrix_pivot v
    B), rankDist_echelonMatrix]
theorem ferrersTableaux_mem_matrixSpace (U : Submodule F (Fin n → F)) : ferrersTableaux U ∈
    (ferrersDiagramOfSubspace U).matrixSpace F := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro i c hic
  have hnot : ¬ i.val < (ferrersDiagramOfVec (identifyingVec U)).colHeight c := not_lt.mpr hic
  rw [lt_colHeight_ferrersDiagramOfVec_iff, pivotOrderEmb_identifyingVec] at hnot; have hlt :
    nonPivotOrderEmb (identifyingVec U) c < rrefPivotEmb U (Fin.cast (binWeight_identifyingVec U) i)
    := (by refine lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ ?_; have h0 := apply_nonPivotOrderEmb
                                                                  (identifyingVec U) c; have h1 :
             identifyingVec U (rrefPivotEmb U (Fin.cast (binWeight_identifyingVec U) i)) = 1 := (by
             rw [← mem_pivotFinset_iff, pivotFinset_identifyingVec]; simp); rw [heq] at h0; exact
             absurd (h0.symm.trans h1) (by decide)); exact (isRREF_rrefMatrix U).eq_zero_of_lt _ _
    hlt
@[simp] theorem echelonLift_ferrersTableaux (U : Submodule F (Fin n → F)) : echelonLift
    (identifyingVec U) (ferrersTableaux U) = U := by
  have hmat : echelonMatrix (identifyingVec U) (ferrersTableaux U) = (rrefMatrix U).submatrix
    (Fin.cast (binWeight_identifyingVec U)) id := by
    ext i j; rcases eq_pivotOrderEmb_or_nonPivotOrderEmb (identifyingVec U) j with ⟨r, rfl⟩ | ⟨c,
      rfl⟩
    · rw [echelonMatrix_pivot, pivotOrderEmb_identifyingVec, Matrix.submatrix_apply, id_eq,
        (isRREF_rrefMatrix U).apply_pivot]; simp [Fin.ext_iff]
    · rw [echelonMatrix_nonPivot]; rfl
  rw [echelonLift, hmat]; exact (range_vecMulLinear_submatrix (rrefMatrix U) (Fin.castOrderIso
    (binWeight_identifyingVec U)).toEquiv).trans (range_vecMulLinear_rrefMatrix U)
/-- Subspace code obtained by echelon-lifting a set of matrices `S` along vector `v`. -/
def echelonLiftedCode (v : Fin n → Fin 2) (S : Set (Matrix (Fin (binWeight v)) (Fin (n - binWeight
    v)) F)) : Set (Submodule F (Fin n → F)) := echelonLift v '' S
lemma echelonLiftedCode_def (v : Fin n → Fin 2)
    (S : Set (Matrix (Fin (binWeight v)) (Fin (n - binWeight v)) F)) :
    echelonLiftedCode v S = echelonLift v '' S := rfl
@[simp] lemma mem_echelonLiftedCode_iff (v : Fin n → Fin 2)
    (S : Set (Matrix (Fin (binWeight v)) (Fin (n - binWeight v)) F))
    (U : Submodule F (Fin n → F)) :
    U ∈ echelonLiftedCode v S ↔ ∃ A ∈ S, echelonLift v A = U :=
  Iff.rfl
/-- Multilevel subspace code formed as the union of `echelonLiftedCode c (D c)` over `c ∈ C`. -/
def multilevelCode (C : Finset (Fin n → Fin 2)) (D : ∀ c : Fin n → Fin 2, Set (Matrix (Fin
    (binWeight c)) (Fin (n - binWeight c)) F)) : Set (Submodule F (Fin n → F)) := ⋃ c ∈ C,
    echelonLiftedCode c (D c)
/-- **Multilevel construction theorem**: lifting FDRMCs over a constant-weight skeleton code $C$. -/
theorem multilevelCode_of_isFDRMC [Fintype F] (C : Finset (Fin n → Fin 2)) (ρ : (Fin n → Fin 2) → ℕ)
    (D : ∀ c : Fin n → Fin 2, Submodule F (Matrix (Fin (binWeight c)) (Fin (n - binWeight c)) F))
    (hwt : ∀ c ∈ C, binWeight c = k) (hH : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * δ ≤ hammingDist c₁ c₂)
    (hD : ∀ c ∈ C, IsFDRMC F (ferrersDiagramOfVec c) (ρ c) δ (D c)) : SubspaceCode.IsConstantDimCode
    k (multilevelCode C (fun c ↦ (D c : Set (Matrix _ _ F)))) ∧ SubspaceCode.IsMinDistCode (2 * δ)
    (multilevelCode C (fun c ↦ (D c : Set (Matrix _ _ F)))) ∧ (multilevelCode C (fun c ↦ (D c : Set
    (Matrix _ _ F)))).ncard = ∑ c ∈ C, Fintype.card F ^ ρ c := by classical
  refine ⟨?_, ?_, ?_⟩
  · intro U hU; simp only [multilevelCode, Set.mem_iUnion, echelonLiftedCode, Set.mem_image] at hU
    rcases hU with ⟨c, hc, A, _, rfl⟩; rw [finrank_echelonLift, hwt c hc]
  · intro U hU V hV hne; simp only [multilevelCode, Set.mem_iUnion, echelonLiftedCode,
      Set.mem_image] at hU hV; rcases hU with ⟨c₁, hc₁, A, hA, rfl⟩; rcases hV with ⟨c₂, hc₂, B, hB,
      rfl⟩; by_cases hc : c₁ = c₂
    · subst hc; rw [subspaceDist_echelonLift_eq_two_mul_rankDist]; exact Nat.mul_le_mul_left 2 ((hD
        c₁ hc₁).2.isRankMetricCode.2 A hA B hB fun h ↦ hne (congrArg (echelonLift c₁) h))
    · have h := (hH c₁ hc₁ c₂ hc₂ hc).trans_eq (by
        rw [← identifyingVec_echelonLift c₁ ((hD c₁ hc₁).1 hA),
          ← identifyingVec_echelonLift c₂ ((hD c₂ hc₂).1 hB)])
      exact h.trans (hammingDist_identifyingVec_le_subspaceDist _ _)
  · let S (c : Fin n → Fin 2) := echelonLiftedCode c (D c : Set (Matrix _ _ F)); have hdisj : ∀ c₁ ∈
      C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (S c₁) (S c₂) := (by
      intro c₁ hc₁ c₂ hc₂ hne; rw [Set.disjoint_left]; rintro U ⟨A, hA, rfl⟩ ⟨B, hB, heq⟩; exact hne
        ((identifyingVec_echelonLift c₁ ((hD c₁ hc₁).1 hA)).symm.trans ((congrArg identifyingVec
        heq).symm.trans (identifyingVec_echelonLift c₂ ((hD c₂ hc₂).1 hB)))))
    have hcard_union : ∀ T : Finset (Fin n → Fin 2), T ⊆ C → (⋃ c ∈ T, S c).ncard = ∑ c ∈ T, (S
      c).ncard := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a T ha ih =>
        intro hTC; have hT' : T ⊆ C := fun x hx ↦ hTC (Finset.mem_insert_of_mem hx)
        have hdisj_a : Disjoint (S a) (⋃ c ∈ T, S c) := Set.disjoint_iUnion₂_right.mpr fun c hc ↦
          hdisj a (hTC (Finset.mem_insert_self a T)) c (hT' hc) (fun h ↦ ha (h ▸ hc)); rw
          [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_a (Set.toFinite _)
          (T.finite_toSet.biUnion fun _ _ ↦ Set.toFinite _), Finset.sum_insert ha, ih hT']
    change (⋃ c ∈ C, S c).ncard = _; rw [hcard_union C Finset.Subset.rfl]; refine Finset.sum_congr
      rfl fun c hc ↦ ?_; dsimp only [S]; rw [echelonLiftedCode, Set.ncard_image_of_injective _
      (echelonLift_injective c)]; exact (hD c hc).2.isRankMetricCode.1
/-! ### 4. Quasi-Pending Blocks (Definition 2.13) and Lemma 2.14 -/
/-- Definition 2.13: $m_1 \times n_1$ quasi-pending block of a diagram. -/
def RectFerrersDiagram.HasQuasiPendingBlock (D : RectFerrersDiagram m n) (m₁ n₁ : ℕ) : Prop := ∃
    (hm₁ : m₁ < m) (_ : n₁ < n), (∀ _ : 0 < m₁, D.rowWidth ⟨m₁, hm₁⟩ < D.rowWidth ⟨m₁ - 1, by
    omega⟩) ∧ D.rowWidth ⟨m₁, hm₁⟩ ≤ n - n₁
lemma RectFerrersDiagram.HasQuasiPendingBlock.colHeight_le {D : RectFerrersDiagram m n} (h :
    D.HasQuasiPendingBlock m₁ n₁) (j : Fin n) (hj : j.val < n₁) : D.colHeight j ≤ m₁ := by
  rcases h with ⟨hm₁, _, _, hwidth⟩; by_contra hlt
  have hsub : Finset.Ici j ⊆ Finset.univ.filter (fun k : Fin n ↦ m₁ < D.colHeight k) := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (not_le.mp hlt) (D.colHeight_mono
    (Finset.mem_Ici.mp hk))⟩; have hcard := (Fin.card_Ici j).symm.trans_le (Finset.card_le_card
                                hsub); change (Finset.univ.filter (fun k : Fin n ↦ m₁ < D.colHeight
    k)).card ≤ n - n₁ at hwidth; omega
end
/-- Top-left $m_1 \times n_1$ submatrix (zero-padded if out of bounds) of `A`. -/
def quasiPendingSubmatrix {R : Type*} [Zero R] {m n : ℕ} (m₁ n₁ : ℕ)
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin m₁) (Fin n₁) R :=
  fun i j ↦ if h : i.val < m ∧ j.val < n then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0
@[simp] lemma quasiPendingSubmatrix_apply {R : Type*} [Zero R] {m n m₁ n₁ : ℕ} (hm₁ : m₁ ≤ m)
    (hn₁ : n₁ ≤ n) (A : Matrix (Fin m) (Fin n) R) (i : Fin m₁) (j : Fin n₁) :
    quasiPendingSubmatrix m₁ n₁ A i j = A (Fin.castLE hm₁ i) (Fin.castLE hn₁ j) := by
  have h : i.val < m ∧ j.val < n := ⟨lt_of_lt_of_le i.isLt hm₁, lt_of_lt_of_le j.isLt hn₁⟩
  simp [quasiPendingSubmatrix, h, Fin.castLE]
@[simp] lemma quasiPendingSubmatrix_sub {R : Type*} [AddGroup R] {m n : ℕ} (m₁ n₁ : ℕ)
    (A B : Matrix (Fin m) (Fin n) R) :
    quasiPendingSubmatrix m₁ n₁ (A - B) =
      quasiPendingSubmatrix m₁ n₁ A - quasiPendingSubmatrix m₁ n₁ B := by
  ext i j; dsimp only [quasiPendingSubmatrix, Matrix.sub_apply]; split_ifs <;> simp
section
variable {F S : Type*} [Field F] [Semiring S] {n m δ m₁ n₁ s c : ℕ}
private lemma vecMul_quasiPendingSubmatrix_eq {D : RectFerrersDiagram m n} {A : Matrix (Fin m) (Fin
    n) S} (hA : A ∈ D.matrixSpace S) (hm₁ : m₁ ≤ m) (hn₁ : n₁ ≤ n) (hcol : ∀ c : Fin n₁, D.colHeight
    (Fin.castLE hn₁ c) ≤ m₁) (a : Fin m → S) (c : Fin n₁) : (a ᵥ* A) (Fin.castLE hn₁ c) = ((fun i :
    Fin m₁ ↦ a (Fin.castLE hm₁ i)) ᵥ* quasiPendingSubmatrix m₁ n₁ A) c := by
  set c' : Fin n := Fin.castLE hn₁ c; change ∑ r : Fin m, a r * A r c' = ∑ i : Fin m₁, a (Fin.castLE
    hm₁ i) * quasiPendingSubmatrix m₁ n₁ A i c; rw [← Finset.sum_subset (Finset.filter_subset (fun r
    : Fin m ↦ r.val < m₁) Finset.univ)]
  · refine Finset.sum_bij (fun r hr ↦ (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin m₁)) (fun _ _ ↦
      Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i _ ↦ ⟨Fin.castLE hm₁ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩) (fun _ _ ↦ (by
      rw [quasiPendingSubmatrix_apply hm₁ hn₁]; rfl))
  · intro r _ hnot; have hge : m₁ ≤ r.val := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, hlt⟩); rw [hA r c' ((hcol c).trans hge), mul_zero]
/-- **Lemma 2.14**: quasi-pending block lower bound on $d_S(U, V)$. -/
theorem hammingDist_add_two_mul_rank_quasiPendingSubmatrix_le_subspaceDist {u v : Fin n → Fin 2} {A
    : Matrix (Fin (binWeight u)) (Fin (n - binWeight u)) F} {B : Matrix (Fin (binWeight v)) (Fin (n
    - binWeight v)) F} (hA : A ∈ (ferrersDiagramOfVec u).matrixSpace F) (hB : B ∈
    (ferrersDiagramOfVec v).matrixSpace F) (hm₁_u : m₁ ≤ binWeight u) (hm₁_v : m₁ ≤ binWeight v)
    (hn₁_u : n₁ ≤ n - binWeight u) (hn₁_v : n₁ ≤ n - binWeight v) (hpiv : ∀ i : Fin m₁,
    pivotOrderEmb u (Fin.castLE hm₁_u i) = pivotOrderEmb v (Fin.castLE hm₁_v i)) (hnon : ∀ c : Fin
    n₁, nonPivotOrderEmb u (Fin.castLE hn₁_u c) = nonPivotOrderEmb v (Fin.castLE hn₁_v c)) (hcol_u :
    ∀ c : Fin n₁, (ferrersDiagramOfVec u).colHeight (Fin.castLE hn₁_u c) ≤ m₁) (hcol_v : ∀ c : Fin
    n₁, (ferrersDiagramOfVec v).colHeight (Fin.castLE hn₁_v c) ≤ m₁) : hammingDist u v + 2 *
    (quasiPendingSubmatrix m₁ n₁ A - quasiPendingSubmatrix m₁ n₁ B).rank ≤ SubspaceCode.subspaceDist
    (echelonLift u A) (echelonLift v B) := by classical
  set U := echelonLift u A; set V := echelonLift v B; set B_A := quasiPendingSubmatrix m₁ n₁ A
  set B_B := quasiPendingSubmatrix m₁ n₁ B
  let π : ↥(U ⊓ V) →ₗ[F] (Fin m₁ → F) := ⟨⟨fun w i ↦ w.1 (pivotOrderEmb u (Fin.castLE hm₁_u i)), fun
    _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩; have hrange_le : LinearMap.range π ≤ LinearMap.ker (B_A -
    B_B).vecMulLinear := (by
    rintro _ ⟨w, rfl⟩; rw [LinearMap.mem_ker]; ext c
    have hval_u := congr_fun ((mem_echelonLift_iff u A w.1).mp w.2.1) (nonPivotOrderEmb u
      (Fin.castLE hn₁_u c)); rw [vecMul_echelonMatrix_nonPivot, vecMul_quasiPendingSubmatrix_eq hA
      hm₁_u hn₁_u hcol_u _ c] at hval_u; have hval_v := congr_fun ((mem_echelonLift_iff v B w.1).mp
                                           w.2.2) (nonPivotOrderEmb v (Fin.castLE hn₁_v c))
    rw [vecMul_echelonMatrix_nonPivot, vecMul_quasiPendingSubmatrix_eq hB hm₁_v hn₁_v hcol_v _ c]
      at hval_v; rw [show (fun i : Fin m₁ ↦ w.1 (pivotOrderEmb v (Fin.castLE hm₁_v i))) = π w from
      funext fun i ↦ congrArg w.1 (hpiv i).symm, ← hnon c] at hval_v; change (π w ᵥ* (B_A - B_B)) c
      = 0; rw [Matrix.vecMul_sub, Pi.sub_apply]; exact sub_eq_zero.mpr (hval_u.trans hval_v.symm))
  have hrn_B := LinearMap.finrank_range_add_finrank_ker (B_A - B_B).vecMulLinear
  have hrank_B := rank_eq_finrank_range_vecMulLinear (B_A - B_B); have hle := Submodule.finrank_mono
                                                                    hrange_le; rw
    [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn_B
  let W := (LinearMap.ker π).map (U ⊓ V).subtype
  have hW_dim := (Submodule.equivMapOfInjective (U ⊓ V).subtype Subtype.val_injective (LinearMap.ker
    π)).symm.finrank_eq; let P₀ := Finset.univ.image fun i : Fin m₁ ↦ pivotOrderEmb u (Fin.castLE
                           hm₁_u i); have hP₀_card : P₀.card = m₁ := (by
    dsimp only [P₀]; rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castLE_injective hm₁_u
      ((pivotOrderEmb u).injective h)), Finset.card_univ, Fintype.card_fin]); have hP₀_sub : P₀ ⊆
    pivotFinset u ∩ pivotFinset v := fun j hj ↦ (by
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩; rw [Finset.mem_inter, mem_pivotFinset_iff,
      mem_pivotFinset_iff]; exact ⟨apply_pivotOrderEmb u _, hpiv i ▸ apply_pivotOrderEmb v _⟩)
  have hW_sub : pivotFinset (identifyingVec W) ⊆ (pivotFinset u ∩ pivotFinset v) \ P₀ :=
    fun j hj ↦ (by
    rw [mem_pivotFinset_iff, identifyingVec_eq_one_iff] at hj; have hju : j ∈ pivotFinset u := (by
      rw [← identifyingVec_echelonLift u hA, mem_pivotFinset_iff, identifyingVec_eq_one_iff]
      exact pivotCols_mono (by rintro _ ⟨w, _, rfl⟩; exact w.2.1) hj)
    have hjv : j ∈ pivotFinset v := (by
      rw [← identifyingVec_echelonLift v hB, mem_pivotFinset_iff, identifyingVec_eq_one_iff]
      exact pivotCols_mono (by rintro _ ⟨w, _, rfl⟩; exact w.2.2) hj); refine Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨hju, hjv⟩, fun hjP₀ ↦ ?_⟩; rcases Finset.mem_image.mp hjP₀ with ⟨i, _,
      rfl⟩; rcases hj with ⟨_, ⟨w, hw_ker, rfl⟩, _, hne⟩; exact hne (congr_fun (LinearMap.mem_ker.mp
      hw_ker) i)); have h1 := Finset.card_le_card hW_sub; rw [← binWeight, binWeight_identifyingVec
    W, hW_dim] at h1; have h2 := Finset.card_sdiff_add_card_eq_card hP₀_sub
  have hrn_π := LinearMap.finrank_range_add_finrank_ker π
  have hd_S := SubspaceCode.subspaceDist_add_two_mul_finrank_inf U V; rw [finrank_echelonLift u A,
    finrank_echelonLift v B] at hd_S; have hd_H := hammingDist_add_two_mul_card_inter_pivotFinset u
                                        v; omega
theorem two_mul_add_two_mul_rank_quasiPendingSubmatrix_le_subspaceDist {u v : Fin n → Fin 2} {A :
    Matrix (Fin (binWeight u)) (Fin (n - binWeight u)) F} {B : Matrix (Fin (binWeight v)) (Fin (n -
    binWeight v)) F} (hd : hammingDist u v = 2 * δ) (hA : A ∈ (ferrersDiagramOfVec u).matrixSpace F)
    (hB : B ∈ (ferrersDiagramOfVec v).matrixSpace F) (hm₁_u : m₁ ≤ binWeight u) (hm₁_v : m₁ ≤
    binWeight v) (hn₁_u : n₁ ≤ n - binWeight u) (hn₁_v : n₁ ≤ n - binWeight v) (hpiv : ∀ i : Fin m₁,
    pivotOrderEmb u (Fin.castLE hm₁_u i) = pivotOrderEmb v (Fin.castLE hm₁_v i)) (hnon : ∀ c : Fin
    n₁, nonPivotOrderEmb u (Fin.castLE hn₁_u c) = nonPivotOrderEmb v (Fin.castLE hn₁_v c)) (hqp_u :
    (ferrersDiagramOfVec u).HasQuasiPendingBlock m₁ n₁) (hqp_v : (ferrersDiagramOfVec
    v).HasQuasiPendingBlock m₁ n₁) : 2 * δ + 2 * (quasiPendingSubmatrix m₁ n₁ A -
    quasiPendingSubmatrix m₁ n₁ B).rank ≤ SubspaceCode.subspaceDist (echelonLift u A) (echelonLift v
    B) := by rw [← hd]; exact hammingDist_add_two_mul_rank_quasiPendingSubmatrix_le_subspaceDist hA
               hB hm₁_u hm₁_v hn₁_u hn₁_v hpiv hnon (fun c ↦ hqp_u.colHeight_le _ c.isLt) (fun c ↦
               hqp_v.colHeight_le _ c.isLt)
/-! ### 5. Partition of Weight-2 Binary Vectors via One-Factorizations (Lemma 2.15) -/
/-- Finset of binary vectors in `Fin m → Fin 2` of Hamming weight `2`. -/
def weightTwoVectors (m : ℕ) : Finset (Fin m → Fin 2) := Finset.univ.filter (fun v : Fin m → Fin 2 ↦
    binWeight v = 2)
@[simp, grind =] lemma mem_weightTwoVectors_iff {v : Fin m → Fin 2} : v ∈ weightTwoVectors m ↔
    binWeight v = 2 := by simp [weightTwoVectors]
/-- Binary vector in `Fin m → Fin 2` supported on `{x, y}`. -/
def pairVec (x y : Fin m) : Fin m → Fin 2 := fun j ↦ if j = x ∨ j = y then 1 else 0
lemma pairVec_apply (x y j : Fin m) : pairVec x y j = if j = x ∨ j = y then 1 else 0 := rfl
@[simp] lemma pivotFinset_pairVec (x y : Fin m) : pivotFinset (pairVec x y) = {x, y} := by
  ext j; by_cases h : j = x ∨ j = y <;> simp [pairVec, h]
lemma pairVec_comm (x y : Fin m) : pairVec x y = pairVec y x := by
  apply binVec_ext_of_pivotFinset; simp [Finset.pair_comm]
lemma pairVec_mem_weightTwoVectors {x y : Fin m} (hxy : x ≠ y) : pairVec x y ∈ weightTwoVectors m :=
    by rw [mem_weightTwoVectors_iff, binWeight, pivotFinset_pairVec, Finset.card_pair hxy]
lemma hammingDist_eq_four_of_disjoint_weightTwoVectors {u v : Fin m → Fin 2} (hu : u ∈
    weightTwoVectors m) (hv : v ∈ weightTwoVectors m) (hdisj : Disjoint (pivotFinset u) (pivotFinset
    v)) : hammingDist u v = 4 := by have hd := hammingDist_add_two_mul_card_inter_pivotFinset u v
                                    rw [mem_weightTwoVectors_iff.mp hu, mem_weightTwoVectors_iff.mp
                                      hv, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
                                      Finset.card_empty] at hd; omega
/-- Partition of `weightTwoVectors m` into $s$ classes of size $c$ with disjoint supports. -/
structure IsWeightTwoPartition (m s c : ℕ) (P : Fin s → Finset (Fin m → Fin 2)) : Prop where
  subset : ∀ i : Fin s, P i ⊆ weightTwoVectors m
  biUnion_eq : Finset.univ.biUnion P = weightTwoVectors m
  pairwise_disjoint : Pairwise (fun i j : Fin s ↦ Disjoint (P i) (P j))
  card_eq : ∀ i : Fin s, (P i).card = c
  disjoint_pivots : ∀ i : Fin s, ∀ u ∈ P i, ∀ v ∈ P i, u ≠ v →
    Disjoint (pivotFinset u) (pivotFinset v)
  hammingDist_eq_four : ∀ i : Fin s, ∀ u ∈ P i, ∀ v ∈ P i, u ≠ v → hammingDist u v = 4
private def factorWeightTwoClass {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (ι : Fin m ↪ V) : Finset (Fin m → Fin 2) := (weightTwoVectors m).filter (fun v ↦ ∃ x y :
    Fin m, H.Adj (ι x) (ι y) ∧ pivotFinset v = {x, y})
private lemma pair_eq_pair_adj {V : Type*} (H : SimpleGraph V) (ι : Fin m ↪ V) {x y x' y' : Fin m}
    (hpair : ({x, y} : Finset (Fin m)) = {x', y'}) (hadj : H.Adj (ι x') (ι y')) : H.Adj (ι x) (ι y)
    := by have hmem (z : Fin m) : z = x ∨ z = y ↔ z = x' ∨ z = y' := (by
            simpa using Finset.ext_iff.mp hpair z); have hx := (hmem x).mp (Or.inl rfl)
          have hy := (hmem y).mp (Or.inr rfl); have hx' := (hmem x').mpr (Or.inl rfl)
          have hy' := (hmem y').mpr (Or.inr rfl)
          rcases hx with hx | hx <;> rcases hy with hy | hy <;>
            [exact (hadj.ne (congrArg ι (by grind))).elim; exact hx ▸ hy ▸ hadj;
             exact hx ▸ hy ▸ hadj.symm; exact (hadj.ne (congrArg ι (by grind))).elim]
private lemma factorWeightTwoClass_disjoint_pivots {V : Type*} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : (⊤ : SimpleGraph V).IsKFactor H 1) (ι : Fin m ↪ V) {u v : Fin m → Fin
    2} (hu : u ∈ factorWeightTwoClass H ι) (hv : v ∈ factorWeightTwoClass H ι) (hne : u ≠ v) :
    Disjoint (pivotFinset u) (pivotFinset v) := by
  classical
  obtain ⟨μ, hμ, rfl⟩ := SimpleGraph.isKFactor_one_iff_exists_isOneFactor.mp hH; rw
    [Finset.disjoint_left]; intro z hzu hzv; rcases (Finset.mem_filter.mp hu).2 with ⟨x, y, hxy,
    hpu⟩; rcases (Finset.mem_filter.mp hv).2 with ⟨x', y', hx'y', hpv⟩; rw
    [SimpleGraph.IsOneFactor.toSimpleGraph_adj] at hxy hx'y'
  have himg {a b : Fin m} (hab : μ (ι a) = ι b) (hz : z ∈ ({a, b} : Finset (Fin m))) : ({ι a, ι b} :
    Finset V) = {ι z, μ (ι z)} := by rcases Finset.mem_insert.mp hz with rfl | hzb
                                     · rw [hab]
                                     · rw [Finset.mem_singleton.mp hzb, ← hab, hμ.apply_apply,
                                         Finset.pair_comm]
  have hmap : ({x, y} : Finset (Fin m)).map ι = ({x', y'} : Finset (Fin m)).map ι := (by
    simpa using (himg hxy (hpu ▸ hzu)).trans (himg hx'y' (hpv ▸ hzv)).symm); exact hne
    (binVec_ext_of_pivotFinset (hpu.trans ((Finset.map_inj.mp hmap).trans hpv.symm)))
private lemma exists_isWeightTwoPartition_of_even_card {V : Type*} [Fintype V]
    (hcard : Even (Fintype.card V)) (hs : s = Fintype.card V - 1) (ι : Fin m ↪ V) (hcov_card : ∀ (H
    : SimpleGraph V) [DecidableRel H.Adj], (⊤ : SimpleGraph V).IsKFactor H 1 →
    ((factorWeightTwoClass H ι).biUnion pivotFinset).card = 2 * c) : ∃ P : Fin s → Finset (Fin m →
    Fin 2), IsWeightTwoPartition m s c P := by classical
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card (V := V) hcard
  let H' : Fin s → SimpleGraph V := H ∘ Fin.cast hs
  have hH' : (⊤ : SimpleGraph V).IsKFactorization 1 H' := hH.comp_equiv (Fin.castOrderIso
    hs).toEquiv; have hdisj_piv : ∀ i : Fin s, ∀ u ∈ factorWeightTwoClass (H' i) ι, ∀ v ∈
                   factorWeightTwoClass (H' i) ι, u ≠ v → Disjoint (pivotFinset u) (pivotFinset v)
                   := fun i _ hu _ hv hne ↦ factorWeightTwoClass_disjoint_pivots (hH'.isKFactor i) ι
                   hu hv hne; refine ⟨fun i ↦ factorWeightTwoClass (H' i) ι, fun _ ↦
    Finset.filter_subset _ _, ?_, ?_, ?_, hdisj_piv, fun i u hu v hv hne ↦
    hammingDist_eq_four_of_disjoint_weightTwoVectors (Finset.filter_subset _ _ hu)
    (Finset.filter_subset _ _ hv) (hdisj_piv i u hu v hv hne)⟩
  · refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _) fun
      v hv ↦ ?_; obtain ⟨x, y, hxy, hpv⟩ := Finset.card_eq_two.mp (mem_weightTwoVectors_iff.mp hv)
    have hadj : (⨆ i, H' i).Adj (ι x) (ι y) := (by rw [hH'.iSup_eq]; exact ι.injective.ne hxy)
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hadj; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ
      i, Finset.mem_filter.mpr ⟨hv, x, y, hi, hpv⟩⟩
  · intro i j hij; rw [Finset.disjoint_left]; intro v hvi hvj; rcases (Finset.mem_filter.mp hvi).2
      with ⟨x, y, hi, hpu⟩; rcases (Finset.mem_filter.mp hvj).2 with ⟨x', y', hj, hpv⟩; exact
      SimpleGraph.disjoint_left.mp (hH'.pairwise_disjoint hij) _ _ hi (pair_eq_pair_adj (H' j) ι
      (hpu.symm.trans hpv) hj)
  · intro i; have hcov := hcov_card (H' i) (hH'.isKFactor i); rw [Finset.card_biUnion (fun u hu v hv
      hne ↦ hdisj_piv i u hu v hv hne)] at hcov
    have hsum : ∑ u ∈ factorWeightTwoClass (H' i) ι, (pivotFinset u).card = _ :=
      Finset.sum_const_nat fun u hu ↦ mem_weightTwoVectors_iff.mp (Finset.filter_subset _ _ hu)
    omega
/-- **Lemma 2.15(1) (`\label{lempar}`, even length $m$)**. -/
theorem exists_isWeightTwoPartition_of_even (hm : 2 ≤ m) (heven : Even m) : ∃ P : Fin (m - 1) →
    Finset (Fin m → Fin 2), IsWeightTwoPartition m (m - 1) (m / 2) P := by
  refine exists_isWeightTwoPartition_of_even_card (V := Fin m) (by simpa using heven) (by simp)
    (Function.Embedding.refl (Fin m)) fun H _ hH ↦ ?_; obtain ⟨μ, hμ, hμH⟩ :=
    SimpleGraph.isKFactor_one_iff_exists_isOneFactor.mp hH; have hcov : (factorWeightTwoClass H
    (Function.Embedding.refl _)).biUnion pivotFinset = Finset.univ := (by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]; refine ⟨pairVec z (μ z),
      Finset.mem_filter.mpr ⟨pairVec_mem_weightTwoVectors (hμ.ne z).symm, z, μ z, (by
      rw [← hμH]; rfl), pivotFinset_pairVec z (μ z)⟩, (by simp)⟩); rcases heven with ⟨k, rfl⟩
  rw [hcov, Finset.card_univ, Fintype.card_fin]; omega
/-- **Lemma 2.15(2) (`\label{lempar}`, odd length $m$)**. -/
theorem exists_isWeightTwoPartition_of_odd (hm : 1 ≤ m) (hodd : Odd m) : ∃ P : Fin m → Finset (Fin m
    → Fin 2), IsWeightTwoPartition m m ((m - 1) / 2) P := by
  let ι : Fin m ↪ Option (Fin m) := ⟨some, Option.some_injective (Fin m)⟩; refine
    exists_isWeightTwoPartition_of_even_card (V := Option (Fin m)) (by
    rw [Fintype.card_option, Fintype.card_fin]; exact hodd.add_odd odd_one) (by simp) ι fun H _ hH ↦
    ?_; obtain ⟨μ, hμ, hμH⟩ := SimpleGraph.isKFactor_one_iff_exists_isOneFactor.mp hH; obtain ⟨z₀,
    hz₀⟩ : ∃ z₀ : Fin m, μ none = some z₀ := Option.ne_none_iff_exists'.mp (hμ.ne none)
  have hcov : (factorWeightTwoClass H ι).biUnion pivotFinset = Finset.univ.erase z₀ := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]; constructor
    · rintro ⟨u, hu, hzu⟩; rcases (Finset.mem_filter.mp hu).2 with ⟨x, y, hxy, hpu⟩; rw [← hμH,
        SimpleGraph.IsOneFactor.toSimpleGraph_adj] at hxy; have hz_xy : z ∈ ({x, y} : Finset (Fin
                                                             m)) := hpu ▸ hzu; simp only
        [Finset.mem_insert, Finset.mem_singleton] at hz_xy; rintro rfl; rcases hz_xy with rfl | rfl
      · dsimp [ι] at hxy; exact Option.some_ne_none _ (hxy.symm.trans (by
          rw [← hz₀, hμ.apply_apply]))
      · exact absurd (hμ.involutive.injective (hxy.trans hz₀.symm)) (by simp [ι])
    · intro hne₀; have hμz_ne : μ (some z) ≠ none := fun h ↦ hne₀ (Option.some_injective _
                    ((hμ.apply_apply (some z)).symm.trans (h.symm ▸ hz₀))); obtain ⟨w, hw⟩ :=
        Option.ne_none_iff_exists'.mp hμz_ne; have hzw : z ≠ w := fun h ↦ hμ.ne (some z) (hw.trans
                                                (congrArg some h.symm)); refine ⟨pairVec z w,
        Finset.mem_filter.mpr ⟨pairVec_mem_weightTwoVectors hzw, z, w, (by
        rw [← hμH, SimpleGraph.IsOneFactor.toSimpleGraph_adj]; exact hw), pivotFinset_pairVec z w⟩,
        (by simp)⟩
  rcases hodd with ⟨k, rfl⟩; rw [hcov, Finset.card_erase_of_mem (Finset.mem_univ z₀),
    Finset.card_univ, Fintype.card_fin]; omega
end
end Papers.arxiv_2510_27071
