module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Augmented Delay Matrices and Block Vector Operations

Core augmented-state matrix and block-vector primitives for heterogeneous bounded communication
delays over directed multi-agent networks:

1. **Augmented delay blocks and matrices**: `delayBlock`, `augMatrix`, `augConsensusMatrix`, and
   column-stochasticity (`augConsensusMatrix_mem_colStochastic`).
2. **Block vector operations**: `augMulVec`, `injBlock0`, `projBlock0` (and scalar counterparts),
   `augSumAvg`, and `augEuclidNorm`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2510_02889

/-! ### 1. Augmented delay blocks and matrices -/

section AugmentedMatrices

/-- Delay-`r` block matrix extracted from `C : Matrix (Fin n) (Fin n) ℝ` under link delays `τ`.
Entry `(i, j)` equals `C i j` when `τ i j = r`, and `0` otherwise. -/
def delayBlock {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ) (r : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if τ i j = r then C i j else 0

/-- Definitional unfolding of `delayBlock`. -/
theorem delayBlock_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ) (r : ℕ) :
    delayBlock C τ r = Matrix.of fun i j ↦ if τ i j = r then C i j else 0 := rfl

/-- Entry evaluation for `delayBlock`. -/
@[simp, grind =]
theorem delayBlock_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (r : ℕ) (i j : Fin n) :
    delayBlock C τ r i j = if τ i j = r then C i j else 0 := rfl

/-- Nonnegativity of `C` is inherited by each `delayBlock C τ r`. -/
theorem delayBlock_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (τ : Fin n → Fin n → ℕ) (r : ℕ) (i j : Fin n) : 0 ≤ delayBlock C τ r i j := by
  simp only [delayBlock_apply]
  split_ifs
  · exact hC i j
  · exact le_rfl

/-- Every entry of `delayBlock C τ r` is bounded above by the corresponding entry of `C` when
`C` is nonnegative. -/
theorem delayBlock_le_of_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (τ : Fin n → Fin n → ℕ) (r : ℕ) (i j : Fin n) : delayBlock C τ r i j ≤ C i j := by
  simp only [delayBlock_apply]
  split_ifs
  · exact le_rfl
  · exact hC i j

/-- Summing `delayBlock C τ r.1` over `r : Fin (τbar + 1)` recovers `C` entrywise whenever every
delay is at most `τbar`. -/
theorem sum_delayBlock_apply {n τbar : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) (i j : Fin n) :
    ∑ r : Fin (τbar + 1), delayBlock C τ r.1 i j = C i j := by
  let r₀ : Fin (τbar + 1) := ⟨τ i j, Nat.lt_succ_of_le (hτ i j)⟩
  rw [Finset.sum_eq_single r₀]
  · simp [r₀]
  · intro r _ hr
    have hne : τ i j ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ r₀) hmem

/-- Summing `delayBlock C τ r.1` over `r : Fin (τbar + 1)` recovers `C` whenever every delay is at
most `τbar`. -/
theorem sum_delayBlock_eq {n τbar : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    ∑ r : Fin (τbar + 1), delayBlock C τ r.1 = C := by
  ext i j
  simpa only [Matrix.sum_apply] using sum_delayBlock_apply C hτ i j

/-- Block companion augmented matrix associated with
`A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ`: block column `0` holds `A r₁`, the first block
superdiagonal `r₂ = r₁ + 1` holds the `n × n` identity matrix, and remaining blocks are zero. -/
def augMatrix {n τbar : ℕ} (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ :=
  Matrix.of fun a b ↦
    if b.1.1 = 0 then A a.1 a.2 b.2
    else if b.1.1 = a.1.1 + 1 then (1 : Matrix (Fin n) (Fin n) ℝ) a.2 b.2
    else 0

/-- Definitional unfolding of `augMatrix`. -/
theorem augMatrix_def {n τbar : ℕ} (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ) :
    augMatrix A = Matrix.of fun a b ↦
      if b.1.1 = 0 then A a.1 a.2 b.2
      else if b.1.1 = a.1.1 + 1 then (1 : Matrix (Fin n) (Fin n) ℝ) a.2 b.2
      else 0 := rfl

/-- Entry evaluation for `augMatrix`. -/
@[simp, grind =]
theorem augMatrix_apply {n τbar : ℕ} (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin (τbar + 1) × Fin n) :
    augMatrix A a b =
      if b.1.1 = 0 then A a.1 a.2 b.2
      else if b.1.1 = a.1.1 + 1 then (1 : Matrix (Fin n) (Fin n) ℝ) a.2 b.2
      else 0 := rfl

/-- Entries of `augMatrix A` in block column `0`. -/
theorem augMatrix_apply_zero {n τbar : ℕ} (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ)
    (r₁ : Fin (τbar + 1)) (i j : Fin n) :
    augMatrix A (r₁, i) (0, j) = A r₁ i j := by
  simp [augMatrix_apply]

/-- Entries of `augMatrix A` on the first block superdiagonal `r₂.1 = r₁.1 + 1`. -/
theorem augMatrix_apply_succ {n τbar : ℕ} (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ)
    {r₁ r₂ : Fin (τbar + 1)} (h : r₂.1 = r₁.1 + 1) (i j : Fin n) :
    augMatrix A (r₁, i) (r₂, j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp [augMatrix_apply, h]

/-- Entries of `augMatrix A` outside block column `0` and the first block superdiagonal vanish. -/
theorem augMatrix_apply_eq_zero {n τbar : ℕ} (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ)
    {a b : Fin (τbar + 1) × Fin n} (h0 : b.1.1 ≠ 0) (h1 : b.1.1 ≠ a.1.1 + 1) :
    augMatrix A a b = 0 := by
  simp [augMatrix_apply, h0, h1]

/-- Entrywise nonnegativity of `augMatrix A` when each block `A r` is entrywise nonnegative. -/
theorem augMatrix_nonneg {n τbar : ℕ} {A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r i j, 0 ≤ A r i j) (a b : Fin (τbar + 1) × Fin n) :
    0 ≤ augMatrix A a b := by
  simp only [augMatrix_apply]
  split_ifs with h0 h1
  · exact hA a.1 a.2 b.2
  · by_cases hij : a.2 = b.2 <;> simp [Matrix.one_apply, hij]
  · exact le_rfl

/-- Action of `augMatrix A` on the last block row `Fin.last τbar`. -/
theorem augMatrix_mulVec_apply_last {n τbar : ℕ}
    (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ) (x : Fin (τbar + 1) × Fin n → ℝ)
    (i : Fin n) :
    (augMatrix A *ᵥ x) (Fin.last τbar, i) = (A (Fin.last τbar) *ᵥ fun j ↦ x (0, j)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (τbar + 1))]
  · simp [Matrix.mulVec, dotProduct]
  · intro r _ hr0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hr0' : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
    have hr1 : r.1 ≠ (Fin.last τbar).1 + 1 := by
      have := r.2
      simp only [Fin.val_last]
      omega
    rw [augMatrix_apply_eq_zero A hr0' hr1, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Action of `augMatrix A` on any non-terminal block row `r.castSucc`. -/
theorem augMatrix_mulVec_apply_castSucc {n τbar : ℕ}
    (A : Fin (τbar + 1) → Matrix (Fin n) (Fin n) ℝ) (x : Fin (τbar + 1) × Fin n → ℝ)
    (r : Fin τbar) (i : Fin n) :
    (augMatrix A *ᵥ x) (r.castSucc, i) =
      (A r.castSucc *ᵥ fun j ↦ x (0, j)) i + x (r.succ, i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hne : (0 : Fin (τbar + 1)) ≠ r.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsplit : ∑ s : Fin (τbar + 1), ∑ j : Fin n,
      augMatrix A (r.castSucc, i) (s, j) * x (s, j) =
      (∑ j : Fin n, augMatrix A (r.castSucc, i) (0, j) * x (0, j)) +
        ∑ j : Fin n, augMatrix A (r.castSucc, i) (r.succ, j) * x (r.succ, j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (τbar + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    have hrest : ∑ s ∈ (Finset.univ.erase (0 : Fin (τbar + 1))).erase r.succ,
        ∑ j : Fin n, augMatrix A (r.castSucc, i) (s, j) * x (s, j) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hs
      have hs0 : s.1 ≠ 0 := fun h ↦ hs.2.1 (Fin.ext h)
      have hs1 : s.1 ≠ r.castSucc.1 + 1 := fun h ↦ hs.1 (Fin.ext (by simpa using h))
      rw [augMatrix_apply_eq_zero A hs0 hs1, zero_mul]
    rw [hrest, add_zero]
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Augmented consensus matrix associated with weights `C` and heterogeneous delays `τ`, formed as
`augMatrix` of the delay blocks `delayBlock C τ r.1`. -/
def augConsensusMatrix {n τbar : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ) :
    Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ :=
  augMatrix (fun r : Fin (τbar + 1) ↦ delayBlock C τ r.1)

/-- Definitional unfolding of `augConsensusMatrix`. -/
theorem augConsensusMatrix_def {n τbar : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) :
    augConsensusMatrix (τbar := τbar) C τ =
      augMatrix (fun r : Fin (τbar + 1) ↦ delayBlock C τ r.1) := rfl

/-- Entry evaluation for `augConsensusMatrix`. -/
@[simp, grind =]
theorem augConsensusMatrix_apply {n τbar : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (a b : Fin (τbar + 1) × Fin n) :
    augConsensusMatrix (τbar := τbar) C τ a b =
      if b.1.1 = 0 then delayBlock C τ a.1.1 a.2 b.2
      else if b.1.1 = a.1.1 + 1 then (1 : Matrix (Fin n) (Fin n) ℝ) a.2 b.2
      else 0 := rfl

/-- Nonnegativity of `C` passes to `augConsensusMatrix C τ`. -/
theorem augConsensusMatrix_nonneg {n τbar : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (τ : Fin n → Fin n → ℕ)
    (a b : Fin (τbar + 1) × Fin n) :
    0 ≤ augConsensusMatrix (τbar := τbar) C τ a b :=
  augMatrix_nonneg (fun r i j ↦ delayBlock_nonneg hC τ r.1 i j) a b

/-- If `C` is column-stochastic and all delays are bounded by `τbar`, then `augConsensusMatrix C τ`
is column-stochastic on `Fin (τbar + 1) × Fin n`. -/
theorem augConsensusMatrix_mem_colStochastic {n τbar : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) :
    augConsensusMatrix (τbar := τbar) C τ ∈
      Matrix.colStochastic ℝ (Fin (τbar + 1) × Fin n) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨augConsensusMatrix_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC) τ, ?_⟩
  rintro ⟨r₂, j⟩
  rw [Fintype.sum_prod_type]
  by_cases hr0 : r₂.1 = 0
  · have hr₂ : r₂ = 0 := Fin.ext hr0
    subst hr₂
    simp only [augConsensusMatrix_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte]
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ r₁ : Fin (τbar + 1), delayBlock C τ r₁.1 i j
        = ∑ i : Fin n, C i j := Finset.sum_congr rfl fun i _ ↦ sum_delayBlock_apply C hτ i j
      _ = 1 := Matrix.sum_col_of_mem_colStochastic hC j
  · let r₀ : Fin (τbar + 1) := ⟨r₂.1 - 1, by omega⟩
    rw [Finset.sum_eq_single r₀]
    · have hsucc : r₂.1 = r₀.1 + 1 := by dsimp [r₀]; omega
      simp only [augConsensusMatrix_apply, ↓reduceIte, hsucc]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · intro r₁ _ hr₁
      have hne : r₂.1 ≠ r₁.1 + 1 := fun h ↦ hr₁ (Fin.ext (by dsimp [r₀]; omega))
      simp [augConsensusMatrix_apply, hr0, hne]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem

end AugmentedMatrices

/-! ### 2. Block vector operations -/

section BlockVectors

/-- Coordinatewise sum projection on `EuclideanSpace ℝ (Fin m)`. -/
lemma euclideanSpace_sum_apply {α : Type*} {m : ℕ} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    (∑ b ∈ s, f b) k = ∑ b ∈ s, f b k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Matrix-vector action of a real matrix `M : Matrix ι ι ℝ` on block vectors
`x : ι → EuclideanSpace ℝ (Fin m)`. -/
def augMulVec {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) (a : ι) : EuclideanSpace ℝ (Fin m) :=
  ∑ b, M a b • x b

/-- Definitional unfolding of `augMulVec`. -/
theorem augMulVec_def {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec M x = fun a ↦ ∑ b, M a b • x b := rfl

/-- Evaluation of `augMulVec M x` at block `a`. -/
@[simp, grind =]
theorem augMulVec_apply {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) (a : ι) :
    augMulVec M x a = ∑ b, M a b • x b := rfl

/-- Coordinatewise reduction of `augMulVec` to standard `Matrix.mulVec`. -/
theorem augMulVec_apply_coord {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) (a : ι) (k : Fin m) :
    augMulVec M x a k = (M *ᵥ fun b ↦ x b k) a := by
  rw [augMulVec_apply, euclideanSpace_sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [smul_eq_mul]

/-- Zero matrix acts as zero under `augMulVec`. -/
@[simp]
theorem augMulVec_zero_matrix {ι : Type*} [Fintype ι] {m : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec (0 : Matrix ι ι ℝ) x = 0 := by
  ext a k; rw [augMulVec_apply_coord, Matrix.zero_mulVec]; rfl

/-- Zero vector is fixed by `augMulVec`. -/
@[simp]
theorem augMulVec_zero {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ) :
    augMulVec M (0 : ι → EuclideanSpace ℝ (Fin m)) = 0 := by
  ext a k; rw [augMulVec_apply_coord]; simp [Matrix.mulVec, dotProduct]

/-- Additivity of `augMulVec` in the vector argument. -/
theorem augMulVec_add {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (x y : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec M (x + y) = augMulVec M x + augMulVec M y := by
  ext a k
  simp [augMulVec_apply, euclideanSpace_sum_apply, Finset.sum_add_distrib]

/-- Distributivity of `augMulVec` over vector subtraction. -/
theorem augMulVec_sub {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (x y : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec M (x - y) = augMulVec M x - augMulVec M y := by
  ext a k
  simp [augMulVec_apply, euclideanSpace_sum_apply, Finset.sum_sub_distrib, mul_sub]

/-- Compatibility of `augMulVec` with negation. -/
theorem augMulVec_neg {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec M (-x) = -augMulVec M x := by
  ext a k
  simp [augMulVec_apply, euclideanSpace_sum_apply, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `augMulVec` in the vector argument. -/
theorem augMulVec_smul {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ) (c : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec M (c • x) = c • augMulVec M x := by
  ext a k
  simp only [augMulVec_apply_coord, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  change (M *ᵥ (c • fun b ↦ x b k)) a = c * (M *ᵥ fun b ↦ x b k) a
  rw [Matrix.mulVec_smul]; rfl

/-- Additivity of `augMulVec` in the matrix argument. -/
theorem augMulVec_add_matrix {ι : Type*} [Fintype ι] {m : ℕ} (M N : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec (M + N) x = augMulVec M x + augMulVec N x := by
  ext a k
  change augMulVec (M + N) x a k = augMulVec M x a k + augMulVec N x a k
  rw [augMulVec_apply_coord, augMulVec_apply_coord, augMulVec_apply_coord, Matrix.add_mulVec]
  rfl

/-- Subtraction of matrices under `augMulVec`. -/
theorem augMulVec_sub_matrix {ι : Type*} [Fintype ι] {m : ℕ} (M N : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec (M - N) x = augMulVec M x - augMulVec N x := by
  ext a k
  change augMulVec (M - N) x a k = augMulVec M x a k - augMulVec N x a k
  rw [augMulVec_apply_coord, augMulVec_apply_coord, augMulVec_apply_coord, Matrix.sub_mulVec]
  rfl

/-- Scalar homogeneity of `augMulVec` in the matrix argument. -/
theorem augMulVec_smul_matrix {ι : Type*} [Fintype ι] {m : ℕ} (c : ℝ) (M : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec (c • M) x = c • augMulVec M x := by
  ext a k
  change augMulVec (c • M) x a k = c * augMulVec M x a k
  rw [augMulVec_apply_coord, augMulVec_apply_coord, Matrix.smul_mulVec]
  rfl

/-- Associativity of `augMulVec` with matrix multiplication. -/
theorem augMulVec_mul {ι : Type*} [Fintype ι] {m : ℕ} (M N : Matrix ι ι ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec (M * N) x = augMulVec M (augMulVec N x) := by
  ext a k
  change augMulVec (M * N) x a k = augMulVec M (augMulVec N x) a k
  rw [augMulVec_apply_coord, augMulVec_apply_coord, ← Matrix.mulVec_mulVec]
  congr 2; ext b; exact (augMulVec_apply_coord N x b k).symm

/-- Identity matrix acts as the identity under `augMulVec`. -/
@[simp]
theorem augMulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec (1 : Matrix ι ι ℝ) x = x := by
  ext a k
  change augMulVec (1 : Matrix ι ι ℝ) x a k = x a k
  rw [augMulVec_apply_coord, Matrix.one_mulVec]

/-- Rank-one matrix action under `augMulVec`. -/
theorem augMulVec_vecMulVec {ι : Type*} [Fintype ι] {m : ℕ} (u v : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin m)) :
    augMulVec (Matrix.vecMulVec u v) x = fun a ↦ u a • ∑ b, v b • x b := by
  ext a k
  change augMulVec (Matrix.vecMulVec u v) x a k = u a * (∑ b, v b • x b) k
  rw [augMulVec_apply_coord, Matrix.vecMulVec_mulVec]
  simp [dotProduct, euclideanSpace_sum_apply, mul_comm]

/-- Action of `augMulVec M` on a scalarly modulated constant vector `fun b ↦ u b • z`. -/
theorem augMulVec_const_smul {ι : Type*} [Fintype ι] {m : ℕ} (M : Matrix ι ι ℝ)
    (u : ι → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    augMulVec M (fun b ↦ u b • z) = fun a ↦ (M *ᵥ u) a • z := by
  ext a k
  simp only [augMulVec_apply_coord, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Applying `augMulVec` with a column-stochastic matrix preserves the block vector sum. -/
theorem sum_augMulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (x : ι → EuclideanSpace ℝ (Fin m)) :
    ∑ a, augMulVec M x a = ∑ a, x a := by
  ext k
  simp only [euclideanSpace_sum_apply, augMulVec_apply_coord]
  exact Matrix.sum_mulVec_of_mem_colStochastic hM

/-- Embed a node-indexed block vector `v : Fin n → EuclideanSpace ℝ (Fin m)` into block `0` of
`Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)` (padded by `0` on blocks `r ≥ 1`). -/
def injBlock0 {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m) :=
  fun a ↦ if a.1.1 = 0 then v a.2 else 0

/-- Definitional unfolding of `injBlock0`. -/
theorem injBlock0_def {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    injBlock0 (τbar := τbar) v = fun a ↦ if a.1.1 = 0 then v a.2 else 0 := rfl

/-- Evaluation of `injBlock0`. -/
@[simp, grind =]
theorem injBlock0_apply {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m))
    (a : Fin (τbar + 1) × Fin n) :
    injBlock0 (τbar := τbar) v a = if a.1.1 = 0 then v a.2 else 0 := rfl

/-- `injBlock0` recovers `v` on block `0`. -/
theorem injBlock0_zero_left {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    injBlock0 (τbar := τbar) v (0, i) = v i := by
  simp [injBlock0_apply]

/-- `injBlock0` vanishes on blocks `r.1 ≠ 0`. -/
theorem injBlock0_ne_zero {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m))
    {r : Fin (τbar + 1)} (hr : r.1 ≠ 0) (i : Fin n) :
    injBlock0 (τbar := τbar) v (r, i) = 0 := by
  simp [injBlock0_apply, hr]

/-- Sum of `injBlock0 v` over `Fin (τbar + 1) × Fin n` equals `∑ i, v i`. -/
theorem sum_injBlock0 {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ a : Fin (τbar + 1) × Fin n, injBlock0 (τbar := τbar) v a = ∑ i : Fin n, v i := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (τbar + 1))]
  · simp
  · intro r _ hr
    have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
    simp [hr0]
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Additivity of `injBlock0`. -/
theorem injBlock0_add {n τbar m : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin m)) :
    injBlock0 (τbar := τbar) (u + v) = injBlock0 u + injBlock0 v := by
  ext a k; simp [injBlock0_apply]; split_ifs <;> simp

/-- Subtraction compatibility for `injBlock0`. -/
theorem injBlock0_sub {n τbar m : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin m)) :
    injBlock0 (τbar := τbar) (u - v) = injBlock0 u - injBlock0 v := by
  ext a k; simp [injBlock0_apply]; split_ifs <;> simp

/-- Scalar compatibility for `injBlock0`. -/
theorem injBlock0_smul {n τbar m : ℕ} (c : ℝ) (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    injBlock0 (τbar := τbar) (c • v) = c • injBlock0 v := by
  ext a k; simp

/-- Project an augmented block vector `w` onto its non-delayed (`r = 0`) block. -/
def projBlock0 {n τbar m : ℕ} (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m))
    (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  w (0, i)

/-- Definitional unfolding of `projBlock0`. -/
theorem projBlock0_def {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    projBlock0 w = fun i ↦ w (0, i) := rfl

/-- Evaluation of `projBlock0`. -/
@[simp, grind =]
theorem projBlock0_apply {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    projBlock0 w i = w (0, i) := rfl

/-- Left inverse property `projBlock0 (injBlock0 v) = v`. -/
@[simp]
theorem projBlock0_injBlock0 {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    projBlock0 (injBlock0 (τbar := τbar) v) = v := by
  ext i k; simp [projBlock0_apply]

/-- Additivity of `projBlock0`. -/
theorem projBlock0_add {n τbar m : ℕ}
    (u v : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    projBlock0 (u + v) = projBlock0 u + projBlock0 v := rfl

/-- Subtraction compatibility for `projBlock0`. -/
theorem projBlock0_sub {n τbar m : ℕ}
    (u v : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    projBlock0 (u - v) = projBlock0 u - projBlock0 v := rfl

/-- Scalar compatibility for `projBlock0`. -/
theorem projBlock0_smul {n τbar m : ℕ} (c : ℝ)
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    projBlock0 (c • w) = c • projBlock0 w := rfl

/-- Scalar embedding of `v : Fin n → ℝ` into block `0` of `Fin (τbar + 1) × Fin n → ℝ`. -/
def injBlock0Scalar {n τbar : ℕ} (v : Fin n → ℝ) : Fin (τbar + 1) × Fin n → ℝ :=
  fun a ↦ if a.1.1 = 0 then v a.2 else 0

/-- Definitional unfolding of `injBlock0Scalar`. -/
theorem injBlock0Scalar_def {n τbar : ℕ} (v : Fin n → ℝ) :
    injBlock0Scalar (τbar := τbar) v = fun a ↦ if a.1.1 = 0 then v a.2 else 0 := rfl

/-- Evaluation of `injBlock0Scalar`. -/
@[simp, grind =]
theorem injBlock0Scalar_apply {n τbar : ℕ} (v : Fin n → ℝ) (a : Fin (τbar + 1) × Fin n) :
    injBlock0Scalar (τbar := τbar) v a = if a.1.1 = 0 then v a.2 else 0 := rfl

/-- Sum of `injBlock0Scalar v` equals `∑ i, v i`. -/
theorem sum_injBlock0Scalar {n τbar : ℕ} (v : Fin n → ℝ) :
    ∑ a : Fin (τbar + 1) × Fin n, injBlock0Scalar (τbar := τbar) v a = ∑ i : Fin n, v i := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (τbar + 1))]
  · simp
  · intro r _ hr
    have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
    simp [hr0]
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Scalar projection onto block `0`. -/
def projBlock0Scalar {n τbar : ℕ} (w : Fin (τbar + 1) × Fin n → ℝ) (i : Fin n) : ℝ :=
  w (0, i)

/-- Definitional unfolding of `projBlock0Scalar`. -/
theorem projBlock0Scalar_def {n τbar : ℕ} (w : Fin (τbar + 1) × Fin n → ℝ) :
    projBlock0Scalar w = fun i ↦ w (0, i) := rfl

/-- Evaluation of `projBlock0Scalar`. -/
@[simp, grind =]
theorem projBlock0Scalar_apply {n τbar : ℕ} (w : Fin (τbar + 1) × Fin n → ℝ) (i : Fin n) :
    projBlock0Scalar w i = w (0, i) := rfl

/-- Left inverse property for scalar block-0 projection and injection. -/
@[simp]
theorem projBlock0Scalar_injBlock0Scalar {n τbar : ℕ} (v : Fin n → ℝ) :
    projBlock0Scalar (injBlock0Scalar (τbar := τbar) v) = v := by
  ext i; simp [projBlock0Scalar_apply]

/-- Sum-normalized consensus average `(n : ℝ)⁻¹ • ∑ a, w a` matching `injBlock0` mass `n`. -/
noncomputable def augSumAvg {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (n : ℝ)⁻¹ • ∑ a, w a

/-- Definitional unfolding of `augSumAvg`. -/
theorem augSumAvg_def {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    augSumAvg w = (n : ℝ)⁻¹ • ∑ a, w a := rfl

/-- Coordinatewise evaluation of `augSumAvg`. -/
@[simp, grind =]
theorem augSumAvg_apply {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    augSumAvg w k = (n : ℝ)⁻¹ * ∑ a, w a k := by
  simp [augSumAvg_def, euclideanSpace_sum_apply]

/-- Additivity of `augSumAvg`. -/
theorem augSumAvg_add {n τbar m : ℕ}
    (u v : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    augSumAvg (u + v) = augSumAvg u + augSumAvg v := by
  ext k; simp [Finset.sum_add_distrib, mul_add]

/-- Subtraction compatibility of `augSumAvg`. -/
theorem augSumAvg_sub {n τbar m : ℕ}
    (u v : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    augSumAvg (u - v) = augSumAvg u - augSumAvg v := by
  ext k; simp [Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `augSumAvg`. -/
theorem augSumAvg_smul {n τbar m : ℕ} (c : ℝ)
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    augSumAvg (c • w) = c • augSumAvg w := by
  ext k; simp [← Finset.mul_sum]; ring

/-- Block Euclidean `L²` norm `√(∑ a, ‖w a‖ ^ 2)` on `ι → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def augEuclidNorm {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) : ℝ :=
  √(∑ a, ‖w a‖ ^ 2)

/-- Definitional unfolding of `augEuclidNorm`. -/
theorem augEuclidNorm_def {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm w = √(∑ a, ‖w a‖ ^ 2) := rfl

private lemma augEuclidNorm_eq_piLp_norm {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm w = ‖WithLp.toLp 2 w‖ := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 := by
    simpa using PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 w)
  rw [augEuclidNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Square of `augEuclidNorm w` equals `∑ a, ‖w a‖ ^ 2`. -/
theorem augEuclidNorm_sq {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm w ^ 2 = ∑ a, ‖w a‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `augEuclidNorm`. -/
theorem augEuclidNorm_nonneg {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) : 0 ≤ augEuclidNorm w :=
  Real.sqrt_nonneg _

/-- `augEuclidNorm` of `0` is `0`. -/
@[simp, grind =]
theorem augEuclidNorm_zero {ι : Type*} [Fintype ι] {m : ℕ} :
    augEuclidNorm (0 : ι → EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [augEuclidNorm_def]

/-- `augEuclidNorm` is invariant under negation. -/
@[simp, grind =]
theorem augEuclidNorm_neg {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm (-w) = augEuclidNorm w := by
  simp [augEuclidNorm_def]

/-- Definiteness of `augEuclidNorm`. -/
theorem augEuclidNorm_eq_zero_iff {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm w = 0 ↔ w = 0 := by
  rw [augEuclidNorm_eq_piLp_norm, norm_eq_zero]
  exact ⟨fun h ↦ funext fun a ↦ congrArg (fun z : PiLp 2 _ ↦ z a) h,
    fun h ↦ by subst h; rfl⟩

/-- Homogeneity of `augEuclidNorm` under scalar multiplication. -/
@[simp, grind =]
theorem augEuclidNorm_smul {ι : Type*} [Fintype ι] {m : ℕ} (c : ℝ)
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm (c • w) = |c| * augEuclidNorm w := by
  rw [augEuclidNorm_eq_piLp_norm, augEuclidNorm_eq_piLp_norm, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs]

/-- Triangle inequality for `augEuclidNorm`. -/
theorem augEuclidNorm_add_le {ι : Type*} [Fintype ι] {m : ℕ}
    (u v : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm (u + v) ≤ augEuclidNorm u + augEuclidNorm v := by
  simpa only [augEuclidNorm_eq_piLp_norm, WithLp.toLp_add] using
    norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Triangle inequality for differences under `augEuclidNorm`. -/
theorem augEuclidNorm_sub_le {ι : Type*} [Fintype ι] {m : ℕ}
    (u v : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm (u - v) ≤ augEuclidNorm u + augEuclidNorm v := by
  simpa [sub_eq_add_neg] using augEuclidNorm_add_le u (-v)

/-- Each block norm `‖w a‖` is bounded above by `augEuclidNorm w`. -/
theorem norm_apply_le_augEuclidNorm {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) (a : ι) :
    ‖w a‖ ≤ augEuclidNorm w := by
  have hsq : ‖w a‖ ^ 2 ≤ augEuclidNorm w ^ 2 := by
    rw [augEuclidNorm_sq]
    exact Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖w b‖) (Finset.mem_univ a)
  exact le_of_sq_le_sq hsq (augEuclidNorm_nonneg w)

/-- `augEuclidNorm w` is bounded above by the `ℓ¹` sum `∑ a, ‖w a‖`. -/
theorem augEuclidNorm_le_sum {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm w ≤ ∑ a, ‖w a‖ := by
  have hsum : 0 ≤ ∑ a, ‖w a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [augEuclidNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨hsum,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩

/-- `augEuclidNorm` is preserved by `injBlock0`. -/
theorem augEuclidNorm_injBlock0 {n τbar m : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm (injBlock0 (τbar := τbar) v) = augEuclidNorm v := by
  simp only [augEuclidNorm_def, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (τbar + 1))]
  · simp
  · intro r _ hr
    have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
    simp [hr0]
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Block-0 coordinate norm bound by `augEuclidNorm`. -/
theorem norm_projBlock0_le_augEuclidNorm {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    ‖projBlock0 w i‖ ≤ augEuclidNorm w :=
  norm_apply_le_augEuclidNorm w (0, i)

end BlockVectors

end Papers.arxiv_2510_02889
