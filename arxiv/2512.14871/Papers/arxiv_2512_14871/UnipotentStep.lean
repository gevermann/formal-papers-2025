module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14871.UnipotentSubgroups

/-!
# Block/Toeplitz Extraction and Left-Elimination Steps (Lemma 3.3 Helpers)

Block and Toeplitz coefficient extraction, rectangular Toeplitz multiplication rules,
block-diagonal unitriangular reduction, and single-cell left-elimination steps supporting the
unipotent factorization in Lemma 3.3 of `arXiv:2512.14871v1`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

variable {N : ℕ} {α μ : Fin N → ℕ}

/-! ### 1. Block and Toeplitz coefficient extraction and rectangular multiplication helpers -/

/-- Extraction of the `(r, s)` block submatrix from a `(∑_r α_r μ_r) × (∑_r α_r μ_r)` matrix. -/
def extractBlock {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r s : Fin N) : Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ :=
  Matrix.of fun a b =>
    M (blockFinEquiv (fun u => α u * μ u) ⟨r, a⟩) (blockFinEquiv (fun u => α u * μ u) ⟨s, b⟩)

/-- Unfolding characterization of `extractBlock`. -/
theorem extractBlock_def {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r s : Fin N) :
    extractBlock α μ M r s = Matrix.of fun a b =>
      M (blockFinEquiv (fun u => α u * μ u) ⟨r, a⟩)
        (blockFinEquiv (fun u => α u * μ u) ⟨s, b⟩) := by rfl

/-- Entry evaluation of `extractBlock`. -/
@[simp]
theorem extractBlock_apply {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r s : Fin N) (a : Fin (α r * μ r)) (b : Fin (α s * μ s)) :
    extractBlock α μ M r s a b =
      M (blockFinEquiv (fun u => α u * μ u) ⟨r, a⟩)
        (blockFinEquiv (fun u => α u * μ u) ⟨s, b⟩) := by rfl

/-- Extracting the `(r, s)` block from a `blockMatrixFin` returns `B r s`. -/
@[simp]
theorem extractBlock_blockMatrixFin {N : ℕ} (α μ : Fin N → ℕ)
    (B : ∀ r s : Fin N, Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ) (r s : Fin N) :
    extractBlock α μ (blockMatrixFin B) r s = B r s := by
  ext a b; simp [extractBlock]

/-- Extracting the diagonal block `(r, r)` from a `blockDiagFin` returns `D r`. -/
@[simp]
theorem extractBlock_blockDiagFin_self {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ) (r : Fin N) :
    extractBlock α μ (blockDiagFin D) r r = D r := by
  ext a b; simp [extractBlock]

/-- Extracting an off-diagonal block `(r, s)` (`r ≠ s`) from a `blockDiagFin` returns `0`. -/
@[simp]
theorem extractBlock_blockDiagFin_ne {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ)
    {r s : Fin N} (hrs : r ≠ s) :
    extractBlock α μ (blockDiagFin D) r s = 0 := by
  ext a b; simp [extractBlock, hrs]

/-- Extraction of the `j`-th rectangular Toeplitz subblock from the `(r, s)` block of `M`. -/
def extractCoeff {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r s : Fin N) (j : ℕ) : Matrix (Fin (μ r)) (Fin (μ s)) ℂ :=
  if hj : j < min (α r) (α s) then
    Matrix.of fun x y =>
      extractBlock α μ M r s
        (mulFinEquiv (α r) (μ r) (⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le hj (min_le_left _ _))⟩, x))
        (mulFinEquiv (α s) (μ s) (⟨(α s - α r) + j, by
          have hlt := lt_of_lt_of_le hj (min_le_right _ _)
          have hlt2 := lt_of_lt_of_le hj (min_le_left _ _)
          omega⟩, y))
  else 0

/-- Evaluation of `extractCoeff` for `j < min (α r) (α s)`. -/
theorem extractCoeff_of_lt {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    {r s : Fin N} {j : ℕ} (hj : j < min (α r) (α s)) :
    extractCoeff α μ M r s j = Matrix.of fun x y =>
      extractBlock α μ M r s
        (mulFinEquiv (α r) (μ r) (⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le hj (min_le_left _ _))⟩, x))
        (mulFinEquiv (α s) (μ s) (⟨(α s - α r) + j, by
          have hlt := lt_of_lt_of_le hj (min_le_right _ _)
          have hlt2 := lt_of_lt_of_le hj (min_le_left _ _)
          omega⟩, y)) := by
  simp only [extractCoeff, hj, ↓reduceDIte]

/-- Evaluation of `extractCoeff` for `min (α r) (α s) ≤ j`. -/
theorem extractCoeff_of_ge {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    {r s : Fin N} {j : ℕ} (hj : min (α r) (α s) ≤ j) :
    extractCoeff α μ M r s j = 0 := by
  simp only [extractCoeff, not_lt_of_ge hj, ↓reduceDIte]

theorem extractCoeff_blockMatrixFin {N : ℕ} (α μ : Fin N → ℕ)
    (A : ∀ r s : Fin N, Fin (min (α r) (α s)) → Matrix (Fin (μ r)) (Fin (μ s)) ℂ)
    {r s : Fin N} {j : ℕ} (hj : j < min (α r) (α s)) :
    extractCoeff α μ
      (blockMatrixFin fun u v => rectUpperToeplitz (α u) (α v) (μ u) (μ v) (A u v)) r s j =
      A r s ⟨j, hj⟩ := by
  ext x y
  simp only [extractCoeff, hj, ↓reduceDIte, Matrix.of_apply, extractBlock,
    blockMatrixFin_apply, rectUpperToeplitz_block_apply_eq]
  have hle : (0 : ℕ) + (α s - α r) ≤ (α s - α r) + j := by omega
  simp only [hle, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

theorem extractBlock_eq_rectUpperToeplitz {N : ℕ} {α μ : Fin N → ℕ}
    {M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hM : IsBlockUpperToeplitz α μ M) (r s : Fin N) :
    extractBlock α μ M r s =
      rectUpperToeplitz (α r) (α s) (μ r) (μ s) (fun j => extractCoeff α μ M r s j) := by
  rcases (isBlockUpperToeplitz_def α μ M).mp hM with ⟨A, rfl⟩
  have hblk : extractBlock α μ
      (blockMatrixFin fun u v => rectUpperToeplitz (α u) (α v) (μ u) (μ v) (A u v)) r s =
      rectUpperToeplitz (α r) (α s) (μ r) (μ s) (A r s) := by
    ext a b; simp [extractBlock]
  rw [hblk]; congr 1; funext ⟨j, hj⟩; exact (extractCoeff_blockMatrixFin α μ A hj).symm

theorem extractBlock_mul {N : ℕ} (α μ : Fin N → ℕ)
    (X Y : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r s : Fin N) :
    extractBlock α μ (X * Y) r s =
      ∑ u : Fin N, extractBlock α μ X r u * extractBlock α μ Y u s := by
  have hX : X = blockMatrixFin (extractBlock α μ X) := eq_blockMatrixFin_extract X
  have hY : Y = blockMatrixFin (extractBlock α μ Y) := eq_blockMatrixFin_extract Y
  conv_lhs => rw [hX, hY, blockMatrixFin_mul]
  ext a b; simp [extractBlock]

theorem extractCoeff_zero_eq_toeplitzDiagZero {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r : Fin N) (h0 : 0 < α r) :
    extractCoeff α μ M r r 0 = toeplitzDiagZero α μ M r h0 := by
  ext x y; have hmin : 0 < min (α r) (α r) := lt_min h0 h0
  rw [extractCoeff_of_lt α μ M hmin]
  simp only [Matrix.of_apply, extractBlock, Nat.sub_self, Nat.zero_add, toeplitzDiagZero_def]

theorem extractCoeff_eq_zero_of_extractBlock_eq_zero {N : ℕ} (α μ : Fin N → ℕ)
    (M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    {r s : Fin N} (h : extractBlock α μ M r s = 0) (j : ℕ) :
    extractCoeff α μ M r s j = 0 := by
  by_cases hj : j < min (α r) (α s)
  · ext x y; simp only [extractCoeff, hj, ↓reduceDIte, Matrix.of_apply, Matrix.zero_apply]
    rw [h, Matrix.zero_apply]
  · simp [extractCoeff, hj]

theorem extractBlock_eq_zero_of_extractCoeff_eq_zero {N : ℕ} {α μ : Fin N → ℕ}
    {M : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hM : IsBlockUpperToeplitz α μ M) {r s : Fin N}
    (hzero : ∀ j < min (α r) (α s), extractCoeff α μ M r s j = 0) :
    extractBlock α μ M r s = 0 := by
  rw [extractBlock_eq_rectUpperToeplitz hM r s]
  have hz : rectUpperToeplitz (α r) (α s) (μ r) (μ s)
      (0 : Fin (min (α r) (α s)) → Matrix (Fin (μ r)) (Fin (μ s)) ℂ) = 0 := by
    ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective p
    obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv (α s) (μ s)).surjective q
    rw [rectUpperToeplitz_block_apply_eq]; split_ifs <;> rfl
  rw [← hz]; congr 1; funext ⟨j, hj⟩; exact hzero j hj

theorem rectUpperToeplitz_add_helper {αr αs mr ms : ℕ}
    (A B : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) ℂ) :
    rectUpperToeplitz αr αs mr ms A + rectUpperToeplitz αr αs mr ms B =
      rectUpperToeplitz αr αs mr ms (fun d => A d + B d) := by
  ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv αr mr).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv αs ms).surjective q
  simp only [Matrix.add_apply, rectUpperToeplitz_block_apply_eq]; split_ifs <;> simp

private lemma rectUpperToeplitz_eq_hBlockMatrix_helper {β₁ β₂ m₁ m₂ : ℕ}
    (c : Fin (min β₁ β₂) → Matrix (Fin m₁) (Fin m₂) ℂ) :
    rectUpperToeplitz β₁ β₂ m₁ m₂ c = hBlockMatrix fun j k =>
      if h : (j : ℕ) + (β₂ - β₁) ≤ (k : ℕ) then
        c ⟨(k : ℕ) - (j : ℕ) - (β₂ - β₁), by omega⟩ else 0 := by
  ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv β₁ m₁).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv β₂ m₂).surjective q
  rw [rectUpperToeplitz_block_apply_eq, hBlockMatrix_apply]; split_ifs <;> rfl

private lemma unitriangular_mul_single_cell_rectUpperToeplitz {αt αp mt mp k : ℕ} (hα : αt < αp)
    (_hk : k < αt) (F : Matrix (Fin mt) (Fin mp) ℂ)
    (U : Fin αp → Matrix (Fin mp) (Fin mp) ℂ) (hU0 : U ⟨0, by omega⟩ = 1) :
    rectUpperToeplitz αt αp mt mp (fun j => if (j : ℕ) = k then F else 0) * upperToeplitz U =
      rectUpperToeplitz αt αp mt mp fun j =>
        if (j : ℕ) < k then 0 else if (j : ℕ) = k then F else F * U ⟨(j : ℕ) - k, by omega⟩ := by
  rw [rectUpperToeplitz_eq_hBlockMatrix_helper, upperToeplitz_def,
    rectUpperToeplitz_eq_hBlockMatrix_helper, hBlockMatrix_mul]
  congr 1; funext a c; by_cases hc : (a : ℕ) + (αp - αt) ≤ (c : ℕ)
  · by_cases hkc : (a : ℕ) + (αp - αt) + k ≤ (c : ℕ)
    · rw [Finset.sum_eq_single (⟨(a : ℕ) + (αp - αt) + k, by have := c.2; omega⟩ : Fin αp)]
      · by_cases heq : (c : ℕ) - a - (αp - αt) = k
        · simp only [hc, ↓reduceDIte, Nat.lt_irrefl, ↓reduceIte,
            heq, hkc, show (a : ℕ) + (αp - αt) ≤ (a : ℕ) + (αp - αt) + k by omega,
            show (a : ℕ) + (αp - αt) + k - (a : ℕ) - (αp - αt) = k by omega,
            show (c : ℕ) - ((a : ℕ) + (αp - αt) + k) = 0 by omega, hU0, Matrix.mul_one]
        · simp only [hc, ↓reduceDIte, show ¬ ((c : ℕ) - a - (αp - αt) < k) by omega, ↓reduceIte,
            heq, hkc, show (a : ℕ) + (αp - αt) ≤ (a : ℕ) + (αp - αt) + k by omega,
            show (a : ℕ) + (αp - αt) + k - (a : ℕ) - (αp - αt) = k by omega]
          congr 2; ext; dsimp only; omega
      · intro b _ hb
        have hne : (b : ℕ) ≠ (a : ℕ) + (αp - αt) + k := fun h => hb (Fin.ext h)
        by_cases h1 : (a : ℕ) + (αp - αt) ≤ (b : ℕ) <;> by_cases h2 : (b : ℕ) ≤ (c : ℕ)
        · simp only [h1, h2, ↓reduceDIte, show (b : ℕ) - (a : ℕ) - (αp - αt) ≠ k by omega,
            ↓reduceIte, Matrix.zero_mul]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · simp
    · simp only [hc, ↓reduceDIte, show (c : ℕ) - a - (αp - αt) < k by omega, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : (a : ℕ) + (αp - αt) ≤ (b : ℕ) <;> by_cases h2 : (b : ℕ) ≤ (c : ℕ)
      · simp only [h1, h2, ↓reduceDIte, show (b : ℕ) - (a : ℕ) - (αp - αt) ≠ k by omega,
          ↓reduceIte, Matrix.zero_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  · simp only [hc, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : (a : ℕ) + (αp - αt) ≤ (b : ℕ) <;> by_cases h2 : (b : ℕ) ≤ (c : ℕ)
    · exfalso; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

theorem upperToeplitz_mul_vanishing_below {αt αp mt mp k : ℕ} (hα : αt < αp)
    (hk : k < αt) (U : Fin αt → Matrix (Fin mt) (Fin mt) ℂ) (hU0 : U ⟨0, by omega⟩ = 1)
    (W : Fin (min αt αp) → Matrix (Fin mt) (Fin mp) ℂ)
    (hW : ∀ (j : ℕ) (hj : j < k), W ⟨j, lt_min (hj.trans hk) (hj.trans (hk.trans hα))⟩ = 0) :
    upperToeplitz U * rectUpperToeplitz αt αp mt mp W =
      rectUpperToeplitz αt αp mt mp fun j =>
        if (j : ℕ) < k then 0 else if (j : ℕ) = k then W ⟨k, lt_min hk (by omega)⟩ else
          ∑ b : Fin ((j : ℕ) - k + 1),
            U ⟨(b : ℕ), by have := lt_of_lt_of_le j.2 (min_le_left _ _); have := b.2; omega⟩ *
              W ⟨(j : ℕ) - (b : ℕ), lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ := by
  rw [upperToeplitz_def, rectUpperToeplitz_eq_hBlockMatrix_helper,
    rectUpperToeplitz_eq_hBlockMatrix_helper, hBlockMatrix_mul]
  congr 1; funext a c; by_cases hc : (a : ℕ) + (αp - αt) ≤ (c : ℕ)
  · by_cases hlt : (c : ℕ) - a - (αp - αt) < k
    · simp only [hc, ↓reduceDIte, hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : (a : ℕ) ≤ b <;> by_cases hbc : (b : ℕ) + (αp - αt) ≤ c
      · simp only [hab, hbc, ↓reduceDIte]; rw [hW _ (by omega), Matrix.mul_zero]
      · simp [hab, hbc]
      · simp [hab]
      · simp [hab]
    · by_cases heq : (c : ℕ) - a - (αp - αt) = k
      · simp only [hc, ↓reduceDIte, heq, Nat.lt_irrefl, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp only [le_refl, Nat.sub_self, hU0, Matrix.one_mul, hc, ↓reduceDIte]
          congr 2
        · intro b _ hba
          by_cases hab : (a : ℕ) ≤ b <;> by_cases hbc : (b : ℕ) + (αp - αt) ≤ c
          · simp only [hab, hbc, ↓reduceDIte]
            have hlt' : (c : ℕ) - (b : ℕ) - (αp - αt) < k := by
              have : (a : ℕ) < b := lt_of_le_of_ne hab (fun h => hba (Fin.ext h.symm)); omega
            rw [hW _ hlt', Matrix.mul_zero]
          · simp [hab, hbc]
          · simp [hab]
          · simp [hab]
        · simp
      · simp only [hc, ↓reduceDIte, hlt, heq, ↓reduceIte]
        set jj := (c : ℕ) - a - (αp - αt)
        have hsum_eq : (∑ b : Fin αt,
            (if h1 : (a : ℕ) ≤ b then U ⟨(b : ℕ) - a, by omega⟩ else 0) *
            (if h2 : (b : ℕ) + (αp - αt) ≤ c then W ⟨(c : ℕ) - b - (αp - αt), by omega⟩ else 0)) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin αt => (a : ℕ) ≤ b ∧ (b : ℕ) ≤ (a : ℕ) + (jj - k)),
              U ⟨(b : ℕ) - a, by omega⟩ * W ⟨(c : ℕ) - (b : ℕ) - (αp - αt), by omega⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun b hb => ?_
            have hba := (Finset.mem_filter.mp hb).2
            simp only [hba.1, show (b : ℕ) + (αp - αt) ≤ c by omega, ↓reduceDIte]
          · intro b _ hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hb
            by_cases h1 : (a : ℕ) ≤ b <;> by_cases h2 : (b : ℕ) + (αp - αt) ≤ c
            · have : (a : ℕ) + (jj - k) < b := lt_of_not_ge (hb h1)
              simp only [h1, h2, ↓reduceDIte]; rw [hW _ (by omega), Matrix.mul_zero]
            · simp [h1, h2]
            · simp [h1]
            · simp [h1]
        rw [hsum_eq]; symm
        refine Finset.sum_bij
          (fun (idx : Fin (jj - k + 1)) _ =>
            (⟨(a : ℕ) + idx, by have := c.2; have := idx.2; dsimp only [jj] at *; omega⟩ : Fin αt))
          (fun idx _ => by
            have := idx.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [jj] at *; omega)
          (fun _ _ _ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
          (fun b hb => by
            have hba := (Finset.mem_filter.mp hb).2
            dsimp only [jj] at hba ⊢
            exact ⟨⟨(b : ℕ) - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          fun idx _ => by congr 1 <;> [congr 1; congr 1] <;> ext <;> dsimp <;> omega
  · simp only [hc, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : (a : ℕ) ≤ b <;> by_cases h2 : (b : ℕ) + (αp - αt) ≤ c
    · exfalso; omega
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]

/-! ### 2. Block-diagonal unitriangular reduction and unit elimination steps -/

/-- Any `W ∈ 𝕍` whose strictly lower-triangular blocks vanish is block-diagonal upper
unitriangular Toeplitz. -/
theorem blockDiag_isUnitriangular_of_vanishing_lower {N : ℕ} {α μ : Fin N → ℕ}
    (hα : StrictAnti α) {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (W : altFormSubgroup α μ hα B) (hW : W ∈ altFormUnipotentSubgroup α μ hα B)
    (hlow : ∀ r s : Fin N, s < r → extractBlock α μ W.1.1.val r s = 0) :
    ∃ U : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ,
      (∀ r (h0 : 0 < α r), U r ⟨0, h0⟩ = 1) ∧
      W.1.1.val = blockDiagFin fun r => upperToeplitz (U r) := by
  have h0 : ∀ r, 0 < α r := ((altFormCoeffs_def α μ B).mp hB).1
  have hWT : IsBlockUpperToeplitz α μ W.1.1.val :=
    (mem_toeplitzBlockGroup_iff α μ hα W.1.1).mp W.1.2
  have hW_sol := (mem_altFormSubgroup_iff α μ hα B W.1).mp W.2
  obtain ⟨A₀, Alow, Z, _, _, _, hW_eq⟩ := (lemma_eqT_iff hα hB hB W.1.1.val).mp ⟨hWT, hW_sol⟩
  have hA0_id : A₀ = fun _ => 1 := funext fun r => by
    have hdiag := (mem_altFormUnipotentSubgroup_iff α μ hα B W).mp hW r (h0 r)
    rw [hW_eq, solveAltFormMatrix_def, blockToeplitzSeq_def, toeplitzDiagZero_blockMatrixFin,
      solveAltFormBlocks_diag_zero hα B B A₀ Alow Z r (h0 r)] at hdiag
    exact hdiag
  let zeroLow : LowerBlockFamily α μ := fun _ _ _ _ => 0
  have hAlow_zero : Alow = zeroLow := by
    ext r s hsr ⟨j, hj⟩ x y
    have hcoeff := extractCoeff_eq_zero_of_extractBlock_eq_zero α μ W.1.1.val (hlow r s hsr) j
    have hj_min : j < min (α r) (α s) := lt_min hj (lt_trans hj (hα hsr))
    rw [hW_eq, solveAltFormMatrix_def, blockToeplitzSeq_def,
      extractCoeff_blockMatrixFin α μ _ hj_min, solveAltFormBlocks_low hα B B A₀ Alow Z hsr hj]
      at hcoeff
    exact congr_fun (congr_fun hcoeff x) y
  let Ablk := solveAltFormBlocks α B B (fun _ => 1) zeroLow Z
  have hW_blk : W.1.1.val = blockToeplitzSeq α μ Ablk := by
    rw [hW_eq, solveAltFormMatrix_def, hA0_id, hAlow_zero]
  have hlow_blk : ∀ r s : Fin N, s < r → ∀ j : ℕ, Ablk r s j = 0 := fun r s hsr j => by
    by_cases hj : j < α r
    · simp [Ablk, solveAltFormBlocks_low hα B B (fun _ => 1) zeroLow Z hsr hj, zeroLow]
    · exact solveAltFormBlocks_of_ge hα _ _ _ _ _ r s (by have := hα hsr; simp; omega)
  have hupper_zero : ∀ r s : Fin N, r < s → ∀ j : ℕ, Ablk r s j = 0 := by
    suffices hst : ∀ st : ℕ, ∀ r s : Fin N, ∀ j : ℕ,
        j * (N + 1) + ((s : ℕ) - (r : ℕ)) = st → r < s → Ablk r s j = 0 from
      fun r s hrs j => hst _ r s j rfl hrs
    intro st; induction st using Nat.strong_induction_on with
    | ind st ih =>
      intro r s j hst hrs
      by_cases hj : j < α s
      · rw [show Ablk r s j = solveAltFormBlocks α B B (fun _ => 1) zeroLow Z r s j from rfl,
          solveAltFormBlocks_upper hα B B (fun _ => 1) zeroLow Z hrs hj]
        have hsub_lt : (s : ℕ) - (r : ℕ) < N + 1 :=
          lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_lt s.2)
        have hXi0 : altEqXi B Ablk r s j = 0 := by
          rw [altEqXi_def]
          rw [Finset.sum_eq_zero (fun l hl => Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_Ico] at hl; rw [Finset.mem_range] at hi
              have hi_lt : i < j := by omega
              rw [ih _ (by rw [← hst]; nlinarith) r s i rfl hrs, Matrix.mul_zero, smul_zero]),
            Finset.sum_eq_zero (fun i hi => by
              rw [Finset.mem_range] at hi
              rw [ih _ (by rw [← hst]; nlinarith) r s i rfl hrs, Matrix.mul_zero]), zero_add]
          split_ifs with hc
          · rw [ih _ (by rw [← hst]; have := hc.2; nlinarith) r s 0 rfl hrs,
              Matrix.mul_zero, smul_zero, add_zero]
          · rw [add_zero]
        have hPsi0 : ∀ (k : Fin N) (n : ℤ),
            (k < r ∧ n ≤ (j : ℤ) - α k + α r) ∨ (r < k ∧ k ≤ s) ∨ s < k →
            altEqPsi B Ablk k r s n = 0 := by
          intro k n hcase; rw [altEqPsi_def]; split_ifs with hn
          · rfl
          · refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hl hi
            rcases hcase with ⟨hkr, hn_le⟩ | ⟨hrk, _⟩ | hsk
            · have := hα hkr; have hl_lt : l < j := by omega
              have hsub_kr : (r : ℕ) - (k : ℕ) < N + 1 :=
                lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_lt r.2)
              rw [ih _ (by rw [← hst]; nlinarith) k r l rfl hkr, Matrix.transpose_zero,
                Matrix.zero_mul, Matrix.zero_mul, smul_zero]
            · rw [hlow_blk k r hrk l, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul,
                smul_zero]
            · rw [hlow_blk k s hsk i, Matrix.mul_zero, smul_zero]
        have hD0 : altEqD α B Ablk r s j = 0 := by
          rw [altEqD_def, hXi0, zero_add]
          rw [Finset.sum_eq_zero (fun k hk => by
              rw [hPsi0 k _ (Or.inl ⟨(Finset.mem_filter.mp hk).2, le_rfl⟩), smul_zero]),
            Finset.sum_eq_zero (fun k hk =>
              hPsi0 k _ (Or.inr (Or.inl (Finset.mem_filter.mp hk).2))),
            Finset.sum_eq_zero (fun k hk =>
              hPsi0 k _ (Or.inr (Or.inr (Finset.mem_filter.mp hk).2)))]
          simp
        rw [hD0, Matrix.mul_zero, neg_zero]
      · exact solveAltFormBlocks_of_ge hα _ _ _ _ _ r s (by have := hα hrs; simp; omega)
  refine ⟨fun r j => Ablk r r (j : ℕ), fun r h0r =>
    solveAltFormBlocks_diag_zero hα B B (fun _ => 1) zeroLow Z r h0r, ?_⟩
  rw [hW_blk, blockToeplitzSeq_def, blockDiagFin_eq_blockMatrixFin]
  congr 1; funext r s; by_cases hrs : r = s
  · subst hrs; simp only [↓reduceDIte, ← rectUpperToeplitz_self]
  · simp only [hrs, ↓reduceDIte]
    rw [show (0 : Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ) =
      rectUpperToeplitz (α r) (α s) (μ r) (μ s) 0 from by
        ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective p
        obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv (α s) (μ s)).surjective q
        rw [rectUpperToeplitz_block_apply_eq]; split_ifs <;> rfl]
    congr 1; funext ⟨j, _⟩; rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact hupper_zero r s hlt j
    · exact hlow_blk r s hgt j

/-- Single-cell lower-triangular parameter family with `F` at `(t, p, k)` and `0` elsewhere. -/
noncomputable def stepLow {N : ℕ} (α μ : Fin N → ℕ) (p t : Fin N) (k : ℕ)
    (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) : LowerBlockFamily α μ := fun r s _ j =>
  if hr : r = t then if hs : s = p then
    if (j : ℕ) = k then
      F.submatrix (finCongr (congrArg μ hr)) (finCongr (congrArg μ hs))
    else 0
  else 0 else 0

/-- Unfolding characterization of `stepLow`. -/
theorem stepLow_def {N : ℕ} (α μ : Fin N → ℕ) (p t : Fin N) (k : ℕ)
    (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) (r s : Fin N) (hsr : s < r) (j : Fin (α r)) :
    stepLow α μ p t k F r s hsr j =
      if hr : r = t then if hs : s = p then
        if (j : ℕ) = k then
          F.submatrix (finCongr (congrArg μ hr)) (finCongr (congrArg μ hs))
        else 0
      else 0 else 0 := by rfl

private lemma unitStep_offDiag_vanish {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) (p t : Fin N)
    (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    let Ablk := solveAltFormBlocks α B B (fun _ => 1) (stepLow α μ p t k F) 0
    (∀ r s : Fin N, r ≠ s → ¬ (r ∈ ({p, t} : Set (Fin N)) ∧ s ∈ ({p, t} : Set (Fin N))) →
      ∀ j : ℕ, Ablk r s j = 0) ∧
    (∀ r : Fin N, r ∉ ({p, t} : Set (Fin N)) → ∀ j : ℕ, 1 ≤ j → Ablk r r j = 0) := by
  intro Ablk
  have h0 : ∀ r, 0 < α r := ((altFormCoeffs_def α μ B).mp hB).1
  have hdiag0 : ∀ r, Ablk r r 0 = 1 := fun r =>
    solveAltFormBlocks_diag_zero hα B B (fun _ => 1) (stepLow α μ p t k F) 0 r (h0 r)
  have hlow_outside : ∀ r s : Fin N, s < r →
      ¬ (r ∈ ({p, t} : Set (Fin N)) ∧ s ∈ ({p, t} : Set (Fin N))) →
      ∀ j : ℕ, Ablk r s j = 0 := fun r s hsr hnot j => by
    by_cases hj : j < α r
    · rw [show Ablk r s j = _ from
        solveAltFormBlocks_low hα B B (fun _ => 1) (stepLow α μ p t k F) 0 hsr hj]
      dsimp only [stepLow]; split_ifs with h1 h2 h3
      · exfalso; exact hnot ⟨Or.inr h1, Or.inl h2⟩
      · rfl
      · rfl
      · rfl
    · exact solveAltFormBlocks_of_ge hα _ _ _ _ _ r s (by have := hα hsr; simp; omega)
  suffices hst : ∀ st : ℕ, ∀ r s : Fin N, ∀ j : ℕ,
      j * (N + 1) + ((s : ℕ) - (r : ℕ)) = st →
      ((r < s → ¬ (r ∈ ({p, t} : Set (Fin N)) ∧ s ∈ ({p, t} : Set (Fin N))) → Ablk r s j = 0) ∧
       (r = s → r ∉ ({p, t} : Set (Fin N)) → 1 ≤ j → Ablk r r j = 0)) by
    refine ⟨fun r s hrs hnot j => ?_, fun r hr j hj1 => (hst _ r r j rfl).2 rfl hr hj1⟩
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact (hst _ r s j rfl).1 hlt hnot
    · exact hlow_outside r s hgt hnot j
  intro st; induction st using Nat.strong_induction_on with
  | ind st ih =>
    intro r s j hst
    have hA_early : ∀ (u v : Fin N) (idx : ℕ),
        (v < u ∨ idx < j ∨ (idx = j ∧ (v : ℕ) - (u : ℕ) < (s : ℕ) - r)) →
        u ≠ v → ¬ (u ∈ ({p, t} : Set (Fin N)) ∧ v ∈ ({p, t} : Set (Fin N))) →
        Ablk u v idx = 0 := fun u v idx hcond huv hnot_uv => by
      rcases lt_or_gt_of_ne huv with hlt_uv | hgt_uv
      · rcases hcond with hvu | hidx | ⟨rfl, _⟩
        · exact absurd hlt_uv (not_lt_of_gt hvu)
        · have hsub_lt : (v : ℕ) - (u : ℕ) < N + 1 :=
            lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_lt v.2)
          exact (ih _ (by rw [← hst]; nlinarith) u v idx rfl).1 hlt_uv hnot_uv
        · exact (ih _ (by rw [← hst]; omega) u v idx rfl).1 hlt_uv hnot_uv
      · exact hlow_outside u v hgt_uv hnot_uv idx
    constructor
    · intro hrs hnot
      by_cases hj : j < α s
      · have hpair : ∀ u : Fin N,
            (u ≠ r ∧ ¬ (u ∈ ({p, t} : Set (Fin N)) ∧ r ∈ ({p, t} : Set (Fin N)))) ∨
            (u ≠ s ∧ ¬ (u ∈ ({p, t} : Set (Fin N)) ∧ s ∈ ({p, t} : Set (Fin N)))) := fun u => by
          by_cases hur : u = r
          · subst hur; right; exact ⟨hrs.ne, hnot⟩
          · by_cases hus : u = s
            · subst hus; left; exact ⟨hrs.ne', fun h => hnot ⟨h.2, h.1⟩⟩
            · by_cases hrpt : r ∈ ({p, t} : Set (Fin N))
              · right; exact ⟨hus, fun h => hnot ⟨hrpt, h.2⟩⟩
              · left; exact ⟨hur, fun h => hrpt h.2⟩
        have hXi0 : altEqXi B Ablk r s j = 0 := by
          rw [altEqXi_def]
          rw [Finset.sum_eq_zero (fun l hl => Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_Ico] at hl; rw [Finset.mem_range] at hi
              rw [hA_early r s i (Or.inr (Or.inl (by omega))) hrs.ne hnot, Matrix.mul_zero,
                smul_zero]),
            Finset.sum_eq_zero (fun i hi => by
              rw [Finset.mem_range] at hi
              rw [hA_early r s i (Or.inr (Or.inl hi)) hrs.ne hnot, Matrix.mul_zero]), zero_add]
          split_ifs with hc
          · rw [hA_early r s 0 (Or.inr (Or.inl hc.2)) hrs.ne hnot, Matrix.mul_zero, smul_zero,
              add_zero]
          · rw [add_zero]
        have hPsi0 : ∀ u : Fin N, ∀ n : ℤ, u ≠ r →
            (u < r → n ≤ (j : ℤ) - α u + α r) → (r < u ∧ u ≤ s → n ≤ j) →
            altEqPsi B Ablk u r s n = 0 := by
          intro u n hur hu_lt hu_mid; rw [altEqPsi_def]; split_ifs with hn
          · rfl
          · refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hl hi
            rcases hpair u with ⟨hur', hnot_ur⟩ | ⟨hus, hnot_us⟩
            · have hcond : r < u ∨ l < j ∨ (l = j ∧ (r : ℕ) - (u : ℕ) < (s : ℕ) - r) := by
                rcases lt_or_gt_of_ne hur' with hlt_u | hgt_u
                · have := hα hlt_u; right; left; have := hu_lt hlt_u; omega
                · left; exact hgt_u
              rw [hA_early u r l hcond hur' hnot_ur, Matrix.transpose_zero, Matrix.zero_mul,
                Matrix.zero_mul, smul_zero]
            · have hcond : s < u ∨ i < j ∨ (i = j ∧ (s : ℕ) - (u : ℕ) < (s : ℕ) - r) := by
                rcases lt_or_gt_of_ne hus with hlt_u | hgt_u
                · by_cases hu_r : u < r
                  · have := hα hu_r; right; left; have := hu_lt hu_r; omega
                  · have hru : r < u := lt_of_le_of_ne (le_of_not_gt hu_r) hur.symm
                    have := hu_mid ⟨hru, hlt_u.le⟩
                    by_cases hij : i < j
                    · right; left; exact hij
                    · right; right; exact ⟨by omega, by omega⟩
                · left; exact hgt_u
              rw [hA_early u s i hcond hus hnot_us, Matrix.mul_zero, smul_zero]
        have hD0 : altEqD α B Ablk r s j = 0 := by
          rw [altEqD_def, hXi0, zero_add]
          rw [Finset.sum_eq_zero (fun u hu => by
              have hur := (Finset.mem_filter.mp hu).2
              rw [hPsi0 u _ hur.ne (fun _ => le_rfl) (fun h => absurd hur (not_lt_of_gt h.1)),
                smul_zero]),
            Finset.sum_eq_zero (fun u hu => by
              have hmid := (Finset.mem_filter.mp hu).2
              exact hPsi0 u _ hmid.1.ne' (fun h => absurd h (not_lt_of_gt hmid.1))
                (fun _ => le_rfl)),
            Finset.sum_eq_zero (fun u hu => by
              have hsu := (Finset.mem_filter.mp hu).2
              exact hPsi0 u _ (lt_trans hrs hsu).ne'
                (fun h => absurd h (not_lt_of_gt (lt_trans hrs hsu)))
                (fun h => absurd h.2 (not_le_of_gt hsu)))]
          simp
        rw [show Ablk r s j = _ from
          solveAltFormBlocks_upper hα B B (fun _ => 1) (stepLow α μ p t k F) 0 hrs hj,
          hD0, Matrix.mul_zero, neg_zero]
      · exact solveAltFormBlocks_of_ge hα _ _ _ _ _ r s (by have := hα hrs; simp; omega)
    · rintro rfl hr hj1
      by_cases hj : j < α r
      · have hdiag_early : ∀ idx, 1 ≤ idx → idx < j → Ablk r r idx = 0 := fun idx h1 hlt =>
          (ih _ (by rw [← hst]; nlinarith) r r idx rfl).2 rfl hr h1
        have hXi_eq : altEqXi B Ablk r r j = B r ⟨j, hj⟩ := by
          rw [altEqXi_def]
          rw [ite_eq_right_iff.mpr fun h => (lt_irrefl r h.1).elim, add_zero,
            Finset.sum_eq_zero (fun l hl => Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_Ico] at hl
              rw [hdiag_early l hl.1 hl.2, Matrix.transpose_zero, Matrix.zero_mul,
                Matrix.zero_mul, smul_zero]), zero_add]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
          rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun i hi => by
              rw [Finset.mem_range] at hi
              rw [hdiag_early (i + 1) (Nat.succ_pos i) (by omega), Matrix.mul_zero]),
            zero_add, Nat.sub_zero, hdiag0 r, Matrix.transpose_one, Matrix.one_mul,
            altCoeffAt_of_lt _ hj, Matrix.mul_one]
        have hPsi0 : ∀ u : Fin N, ∀ n : ℤ, (u < r → n ≤ (j : ℤ) - α u + α r) →
            u ≠ r → altEqPsi B Ablk u r r n = 0 := fun u n hu_lt hur => by
          rw [altEqPsi_def]; split_ifs with hn
          · rfl
          · refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hl hi
            have hcond : r < u ∨ l < j ∨ (l = j ∧ (r : ℕ) - (u : ℕ) < (r : ℕ) - r) := by
              rcases lt_or_gt_of_ne hur with hlt | hgt
              · have := hα hlt; right; left; have := hu_lt hlt; omega
              · left; exact hgt
            rw [hA_early u r l hcond hur (fun h => hr h.2), Matrix.transpose_zero, Matrix.zero_mul,
              Matrix.zero_mul, smul_zero]
        have hD_eq : altEqD α B Ablk r r j = B r ⟨j, hj⟩ := by
          rw [altEqD_diag, hXi_eq,
            Finset.sum_eq_zero (fun u hu => by
              have hur := (Finset.mem_filter.mp hu).2
              rw [hPsi0 u _ (fun _ => le_rfl) hur.ne, smul_zero]),
            Finset.sum_eq_zero (fun u hu =>
              hPsi0 u _ (fun h => absurd h (not_lt_of_gt (Finset.mem_filter.mp hu).2))
                (Finset.mem_filter.mp hu).2.ne'),
            add_zero, add_zero]
        rw [show Ablk r r j = _ from
          solveAltFormBlocks_diag_pos hα B B (fun _ => 1) (stepLow α μ p t k F) 0 r hj1 hj,
          hD_eq, sub_self, smul_zero, add_zero]
        simp
      · exact solveAltFormBlocks_of_ge hα _ _ _ _ _ r r (by simp; omega)

/-- Elementary unipotent step factor solving `ℱ Xᵀ ℱ ℬ X = ℬ` with `A_0 = 1`,
`Alow = stepLow α μ p t k F`, and `Z = 0`. -/
noncomputable def mkUnitriangularStep {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) (p t : Fin N)
    (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) : altFormSubgroup α μ hα B :=
  let H := solveAltFormMatrix α B B (fun _ => 1) (stepLow α μ p t k F) 0
  have hsol : IsBlockUpperToeplitz α μ H ∧
      altFlipMatrix α μ * Hᵀ * altFlipMatrix α μ * altFormMatrix B * H = altFormMatrix B :=
    solveAltFormMatrix_solves hα hB hB (fun _ => 1) (stepLow α μ p t k F) 0
      (fun r => by simp) (fun _ _ _ => by simp)
  have hdiag : ∀ r (h0r : 0 < α r), toeplitzDiagZero α μ H r h0r = 1 := fun r h0r => by
    rw [show H = _ from solveAltFormMatrix_def _ _ _ _ _ _, blockToeplitzSeq_def,
      toeplitzDiagZero_blockMatrixFin,
      solveAltFormBlocks_diag_zero hα B B (fun _ => 1) (stepLow α μ p t k F) 0 r h0r]
  have hnil : IsNilpotent (H - 1) := ⟨_, pow_sub_one_eq_zero_of_diag_eq_one hα hsol.1 hdiag⟩
  have hunit : IsUnit H := (show 1 + (H - 1) = H by abel) ▸ hnil.isUnit_one_add
  ⟨⟨hunit.unit, (mem_toeplitzBlockGroup_iff α μ hα hunit.unit).mpr hsol.1⟩,
    (mem_altFormSubgroup_iff α μ hα B _).mpr hsol.2⟩

/-- Unfolding characterization of the underlying matrix of `mkUnitriangularStep`. -/
theorem mkUnitriangularStep_val_eq {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) (p t : Fin N)
    (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    ((mkUnitriangularStep hα hB p t k F).1.1.val :
      Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ) =
      solveAltFormMatrix α B B (fun _ => 1) (stepLow α μ p t k F) 0 := by rfl

theorem mkUnitriangularStep_mem_unipotent {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) (p t : Fin N)
    (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    mkUnitriangularStep hα hB p t k F ∈ altFormUnipotentSubgroup α μ hα B := by
  rw [mem_altFormUnipotentSubgroup_iff]; intro r h0r
  change toeplitzDiagZero α μ (solveAltFormMatrix α B B _ _ 0) r h0r = 1
  rw [solveAltFormMatrix_def, blockToeplitzSeq_def, toeplitzDiagZero_blockMatrixFin,
    solveAltFormBlocks_diag_zero hα B B _ _ 0 r h0r]

/-- Predicate characterizing an elementary unipotent step factor `mkUnitriangularStep`. -/
def IsUnitriangularStep {N : ℕ} {α μ : Fin N → ℕ} {hα : StrictAnti α}
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) (U : altFormSubgroup α μ hα B) : Prop :=
  ∃ (p t : Fin N) (_hpt : p < t) (k : ℕ) (_hk : k < α t)
    (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ),
    U = mkUnitriangularStep hα hB p t k F

/-- Unfolding characterization of `IsUnitriangularStep`. -/
theorem isUnitriangularStep_iff {N : ℕ} {α μ : Fin N → ℕ} {hα : StrictAnti α}
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) (U : altFormSubgroup α μ hα B) :
    IsUnitriangularStep hB U ↔
      ∃ (p t : Fin N) (_hpt : p < t) (k : ℕ) (_hk : k < α t)
        (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ),
        U = mkUnitriangularStep hα hB p t k F := by rfl

theorem mkUnitriangularStep_props {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) (p t : Fin N) (hpt : p < t)
    (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    let H := (mkUnitriangularStep hα hB p t k F).1.1.val
    (∀ r s : Fin N, r ≠ s → ¬ (r ∈ ({p, t} : Set (Fin N)) ∧ s ∈ ({p, t} : Set (Fin N))) →
      extractBlock α μ H r s = 0) ∧
    (∀ r : Fin N, r ∉ ({p, t} : Set (Fin N)) → extractBlock α μ H r r = 1) ∧
    (extractBlock α μ H t p =
      rectUpperToeplitz (α t) (α p) (μ t) (μ p) fun j => if (j : ℕ) = k then F else 0) := by
  intro H
  have hvan := unitStep_offDiag_vanish hα hB p t k F
  have hT : IsBlockUpperToeplitz α μ H :=
    (mem_toeplitzBlockGroup_iff α μ hα (mkUnitriangularStep hα hB p t k F).1.1).mp
      (mkUnitriangularStep hα hB p t k F).1.2
  have hH_def : H = solveAltFormMatrix α B B (fun _ => 1) (stepLow α μ p t k F) 0 := rfl
  refine ⟨fun r s hrs hnot => extractBlock_eq_zero_of_extractCoeff_eq_zero hT fun j hj => by
      rw [hH_def, solveAltFormMatrix_def, blockToeplitzSeq_def,
        extractCoeff_blockMatrixFin α μ _ hj]
      exact hvan.1 r s hrs hnot j,
    fun r hr => ?_, ?_⟩
  · rw [extractBlock_eq_rectUpperToeplitz hT r r,
      rectUpperToeplitz_self (fun j : Fin (α r) => extractCoeff α μ H r r j),
      upperToeplitz_def, ← hBlockMatrix_one]
    congr 1; funext j l; by_cases hjl : j = l
    · subst hjl; simp only [le_refl, ↓reduceDIte, Nat.sub_self, ↓reduceIte]
      rw [extractCoeff_zero_eq_toeplitzDiagZero]
      exact (mem_altFormUnipotentSubgroup_iff α μ hα B _).mp
        (mkUnitriangularStep_mem_unipotent hα hB p t k F) r (Nat.zero_lt_of_lt j.2)
    · have hj_ne : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
      by_cases hle : (j : ℕ) ≤ l
      · simp only [hle, hjl, ↓reduceDIte, ↓reduceIte]
        have hlt_l : (l : ℕ) - (j : ℕ) < min (α r) (α r) := by
          rw [min_self]; have := l.2; omega
        have h1_le : 1 ≤ (l : ℕ) - (j : ℕ) := by
          have : (j : ℕ) < (l : ℕ) := lt_of_le_of_ne hle hj_ne
          omega
        rw [hH_def, solveAltFormMatrix_def, blockToeplitzSeq_def,
          extractCoeff_blockMatrixFin α μ _ hlt_l]
        exact hvan.2 r hr _ h1_le
      · simp [hle, hjl]
  · rw [extractBlock_eq_rectUpperToeplitz hT t p]
    congr 1; funext ⟨j, hj⟩
    rw [hH_def, solveAltFormMatrix_def, blockToeplitzSeq_def, extractCoeff_blockMatrixFin α μ _ hj,
      solveAltFormBlocks_low hα B B _ _ 0 hpt (lt_of_lt_of_le hj (min_le_left _ _))]
    simp [stepLow]

theorem left_mul_step_preserves_and_clears {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (W : altFormSubgroup α μ hα B) (hW : W ∈ altFormUnipotentSubgroup α μ hα B)
    (p t : Fin N) (hpt : p < t) (k : ℕ) (hk : k < α t)
    (hrows : ∀ r s : Fin N, r < t → s < r → extractBlock α μ W.1.1.val r s = 0)
    (hcols : ∀ s : Fin N, s < p → extractBlock α μ W.1.1.val t s = 0)
    (hcell : ∀ j < k, extractCoeff α μ W.1.1.val t p j = 0) :
    let F := -extractCoeff α μ W.1.1.val t p k
    let H := mkUnitriangularStep hα hB p t k F
    let W' := H * W
    (∀ r s : Fin N, r < t → s < r → extractBlock α μ W'.1.1.val r s = 0) ∧
    (∀ s : Fin N, s < p → extractBlock α μ W'.1.1.val t s = 0) ∧
    (∀ j < k + 1, extractCoeff α μ W'.1.1.val t p j = 0) := by
  intro F H W'
  have hprops := mkUnitriangularStep_props hα hB p t hpt k F
  have hWT := (mem_toeplitzBlockGroup_iff α μ hα W.1.1).mp W.1.2
  have hHT := (mem_toeplitzBlockGroup_iff α μ hα H.1.1).mp H.1.2
  have hW'T := (mem_toeplitzBlockGroup_iff α μ hα W'.1.1).mp W'.1.2
  have hmul : ∀ r s : Fin N, extractBlock α μ W'.1.1.val r s =
      ∑ u : Fin N, extractBlock α μ H.1.1.val r u * extractBlock α μ W.1.1.val u s :=
    fun r s => extractBlock_mul α μ H.1.1.val W.1.1.val r s
  have hsum_pt : ∀ (r s : Fin N),
      (∀ u : Fin N, u ≠ p → u ≠ t → extractBlock α μ H.1.1.val r u = 0) →
      extractBlock α μ W'.1.1.val r s =
        extractBlock α μ H.1.1.val r p * extractBlock α μ W.1.1.val p s +
        extractBlock α μ H.1.1.val r t * extractBlock α μ W.1.1.val t s := fun r s hu0 => by
    rw [hmul, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpt.ne', Finset.mem_univ t⟩), ← add_assoc]
    have hz : ∑ u ∈ (Finset.univ.erase p).erase t,
        extractBlock α μ H.1.1.val r u * extractBlock α μ W.1.1.val u s = 0 :=
      Finset.sum_eq_zero fun u hu => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
        rw [hu0 u hu.2 hu.1, Matrix.zero_mul]
    rw [hz, add_zero]
  refine ⟨fun r s hrt hsr => ?_, fun s hsp => ?_, ?_⟩
  · by_cases hrp : r = p
    · rw [hrp] at hsr ⊢
      rw [hsum_pt p s fun u hup hut => hprops.1 p u hup.symm (by rintro ⟨_, h2 | h2⟩ <;> tauto),
        hrows p s hpt hsr, hcols s hsr, Matrix.mul_zero, Matrix.mul_zero, add_zero]
    · have hr : r ∉ ({p, t} : Set (Fin N)) := by simp [hrp, hrt.ne]
      rw [hmul, Finset.sum_eq_single r]
      · rw [hprops.2.1 r hr, Matrix.one_mul, hrows r s hrt hsr]
      · intro u _ hur; rw [hprops.1 r u hur.symm (fun h => hr h.1), Matrix.zero_mul]
      · simp
  · rw [hsum_pt t s fun u hup hut => hprops.1 t u hut.symm (by rintro ⟨_, h2 | h2⟩ <;> tauto),
      hrows p s hpt hsp, hcols s hsp, Matrix.mul_zero, Matrix.mul_zero, add_zero]
  · have hblk_tp := hsum_pt t p fun u hup hut =>
      hprops.1 t u hut.symm (by rintro ⟨_, h2 | h2⟩ <;> tauto)
    have hαtp : α t < α p := hα hpt
    have hWpp0 : extractCoeff α μ W.1.1.val p p 0 = 1 := by
      rw [extractCoeff_zero_eq_toeplitzDiagZero]
      exact (mem_altFormUnipotentSubgroup_iff α μ hα B W).mp hW p
        ((Nat.zero_lt_of_lt hk).trans hαtp)
    have hHtt0 : extractCoeff α μ H.1.1.val t t 0 = 1 := by
      rw [extractCoeff_zero_eq_toeplitzDiagZero]
      exact (mem_altFormUnipotentSubgroup_iff α μ hα B H).mp
        (mkUnitriangularStep_mem_unipotent hα hB p t k F) t (Nat.zero_lt_of_lt hk)
    rw [hprops.2.2, extractBlock_eq_rectUpperToeplitz hWT p p,
      rectUpperToeplitz_self (fun j : Fin (α p) => extractCoeff α μ W.1.1.val p p j),
      extractBlock_eq_rectUpperToeplitz hHT t t,
      rectUpperToeplitz_self (fun j : Fin (α t) => extractCoeff α μ H.1.1.val t t j),
      extractBlock_eq_rectUpperToeplitz hWT t p,
      unitriangular_mul_single_cell_rectUpperToeplitz hαtp hk F _ hWpp0,
      upperToeplitz_mul_vanishing_below hαtp hk _ hHtt0 _ fun j hj => hcell j hj,
      rectUpperToeplitz_add_helper] at hblk_tp
    intro j hj
    have hj_min : j < min (α t) (α p) := by rw [min_eq_left hαtp.le]; omega
    have hLHS := congr_fun (rectUpperToeplitz_injective
      ((extractBlock_eq_rectUpperToeplitz hW'T t p).symm.trans hblk_tp)) ⟨j, hj_min⟩
    dsimp only at hLHS; rw [hLHS]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
    · simp [hjk]
    · simp [F]

end Papers.arxiv_2512_14871
