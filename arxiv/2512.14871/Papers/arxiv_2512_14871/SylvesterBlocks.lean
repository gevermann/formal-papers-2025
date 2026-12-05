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

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Nilpotent.Basic
public import Papers.arxiv_2512_14871.Blocks
public import Papers.arxiv_2512_14871.ToeplitzDefs

/-!
# Homogeneous Sylvester Equations, Permutation Conjugation, and Block Toeplitz Group

Classical Sylvester intertwining equations (Proposition 4.1, Lemma 4.2), block-permutation
conjugation to rectangular block upper-triangular Toeplitz form (Lemma 4.3), and the group and
semidirect-product structure of `𝕋^{α,μ}` (Proposition 2.2) for `arXiv:2512.14871v1`.

## Main declarations

- `Papers.arxiv_2512_14871.HasTriangularSpectrumWithin`,
  `Papers.arxiv_2512_14871.intertwine_eq_zero_of_disjoint_triangular_spectrum`,
  `Papers.arxiv_2512_14871.sylvester_blockDiag_iff`: disjoint-spectrum vanishing and Prop 4.1(1).
- `Papers.arxiv_2512_14871.jordanBlock_comm_iff_rectUpperToeplitz`,
  `Papers.arxiv_2512_14871.sylvester_jordan_singleEigenvalue_iff`: Proposition 4.1(2).
- `Papers.arxiv_2512_14871.exp_jordanBlock_eq`,
  `Papers.arxiv_2512_14871.exp_jordanBlock_comm_iff`,
  `Papers.arxiv_2512_14871.sylvester_exp_jordan_singleEigenvalue_iff`: Lemma 4.2.
- `Papers.arxiv_2512_14871.permOmegaDirectSum_conj_sylvester`,
  `Papers.arxiv_2512_14871.sylvester_jordan_conj_iff_isBlockUpperToeplitz`,
  `Papers.arxiv_2512_14871.sylvester_exp_jordan_conj_iff_isBlockUpperToeplitz`: Lemma 4.3.
- `Papers.arxiv_2512_14871.toeplitzBlockGroup`, `Papers.arxiv_2512_14871.toeplitzDiagSubgroup`,
  `Papers.arxiv_2512_14871.toeplitzUnipotentSubgroup`,
  `Papers.arxiv_2512_14871.toeplitzSemidirectProductEquiv`,
  `Papers.arxiv_2512_14871.finrank_blockUpperToeplitzSubmodule`: Proposition 2.2 and dimension.

## Source correspondence

- Proposition 2.2, Proposition 4.1, Lemma 4.2, and Lemma 4.3 (`\label{lemaP}`, `(4.6)
  \label{0T02}`).

## Source notes

- None in this module.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

/-! ### 1. Disjoint-spectrum Sylvester vanishing and Proposition 4.1(1) -/

/-- Upper-triangular matrices with pointwise distinct diagonals have only the zero intertwiner. -/
theorem upperTriangular_intertwine_eq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} {Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : ∀ i j : Fin m, j < i → A i j = 0) (hB : ∀ i j : Fin n, j < i → B i j = 0)
    (hdiag : ∀ (i : Fin m) (j : Fin n), A i i ≠ B j j) (hY : A * Y = Y * B) : Y = 0 := by
  suffices h : ∀ d : ℕ, ∀ (i : Fin m) (j : Fin n),
      (m - 1 - (i : ℕ)) + (j : ℕ) = d → Y i j = 0 by ext i j; exact h _ i j rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd
    have hij := congr_fun (congr_fun hY i) j; rw [Matrix.mul_apply, Matrix.mul_apply] at hij
    have hlhs : ∑ k : Fin m, A i k * Y k j = A i i * Y i j := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hA i k hlt, zero_mul]
        · rw [ih _ (by omega) k j rfl, mul_zero]
      · simp
    have hrhs : ∑ l : Fin n, Y i l * B l j = Y i j * B j j := by
      rw [Finset.sum_eq_single j]
      · intro l _ hlj; rcases lt_or_gt_of_ne hlj with hlt | hgt
        · rw [ih _ (by omega) i l rfl, zero_mul]
        · rw [hB l j hgt, mul_zero]
      · simp
    rw [hlhs, hrhs] at hij
    exact (mul_eq_zero.mp (by linear_combination hij : (A i i - B j j) * Y i j = 0)).resolve_left
      (sub_ne_zero.mpr (hdiag i j))

/-- Upper-triangular matrices with distinct constant diagonals have only the zero intertwiner. -/
theorem upperTriangular_constDiag_intertwine_eq_zero {m n : ℕ} {lam₁ lam₂ : ℂ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} {Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : ∀ i j : Fin m, j < i → A i j = 0) (hAd : ∀ i : Fin m, A i i = lam₁)
    (hB : ∀ i j : Fin n, j < i → B i j = 0) (hBd : ∀ j : Fin n, B j j = lam₂)
    (hne : lam₁ ≠ lam₂) (hY : A * Y = Y * B) : Y = 0 :=
  upperTriangular_intertwine_eq_zero hA hB (fun i j => by rw [hAd i, hBd j]; exact hne) hY

/-- `M` is similar over `ℂ` to an upper-triangular matrix whose diagonal entries lie in `S`. -/
def HasTriangularSpectrumWithin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (S : Set ℂ) : Prop :=
  ∃ (U T : Matrix (Fin m) (Fin m) ℂ),
    IsUnit U.det ∧ U⁻¹ * T * U = M ∧ (∀ i j : Fin m, j < i → T i j = 0) ∧ ∀ i : Fin m, T i i ∈ S

/-- Unfolding characterization of `HasTriangularSpectrumWithin`. -/
theorem hasTriangularSpectrumWithin_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (S : Set ℂ) :
    HasTriangularSpectrumWithin M S ↔ ∃ (U T : Matrix (Fin m) (Fin m) ℂ),
      IsUnit U.det ∧ U⁻¹ * T * U = M ∧ (∀ i j : Fin m, j < i → T i j = 0) ∧
        ∀ i : Fin m, T i i ∈ S := by rfl

/-- Upper-triangular matrices with diagonal in `S` satisfy `HasTriangularSpectrumWithin`. -/
theorem hasTriangularSpectrumWithin_of_upperTriangular {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℂ} {S : Set ℂ}
    (hT : ∀ i j : Fin m, j < i → T i j = 0) (hdiag : ∀ i : Fin m, T i i ∈ S) :
    HasTriangularSpectrumWithin T S := ⟨1, T, by simp, by simp, hT, hdiag⟩

/-- Similarity-invariant disjoint-spectrum intertwining vanishing (`M₁ * Y = Y * M₂ → Y = 0`). -/
theorem intertwine_eq_zero_of_disjoint_triangular_spectrum {m n : ℕ}
    {M₁ : Matrix (Fin m) (Fin m) ℂ} {M₂ : Matrix (Fin n) (Fin n) ℂ}
    {S₁ S₂ : Set ℂ} {Y : Matrix (Fin m) (Fin n) ℂ}
    (h₁ : HasTriangularSpectrumWithin M₁ S₁) (h₂ : HasTriangularSpectrumWithin M₂ S₂)
    (hdisj : Disjoint S₁ S₂) (hY : M₁ * Y = Y * M₂) : Y = 0 := by
  rcases h₁ with ⟨U₁, T₁, hU₁, rfl, hT₁, hd₁⟩; rcases h₂ with ⟨U₂, T₂, hU₂, rfl, hT₂, hd₂⟩
  have hU₁_mul := Matrix.mul_nonsing_inv U₁ hU₁; have hU₁_inv := Matrix.nonsing_inv_mul U₁ hU₁
  have hU₂_mul := Matrix.mul_nonsing_inv U₂ hU₂; have hU₂_inv := Matrix.nonsing_inv_mul U₂ hU₂
  have hZ : T₁ * (U₁ * Y * U₂⁻¹) = (U₁ * Y * U₂⁻¹) * T₂ := by
    calc T₁ * (U₁ * Y * U₂⁻¹) = U₁ * ((U₁⁻¹ * T₁ * U₁) * Y) * U₂⁻¹ := by
          simp only [← Matrix.mul_assoc, hU₁_mul, Matrix.one_mul]
      _ = U₁ * (Y * (U₂⁻¹ * T₂ * U₂)) * U₂⁻¹ := by rw [hY]
      _ = (U₁ * Y * U₂⁻¹) * T₂ := by simp only [Matrix.mul_assoc, hU₂_mul, Matrix.mul_one]
  have hZ0 := upperTriangular_intertwine_eq_zero hT₁ hT₂
    (fun i j h => Set.disjoint_left.mp hdisj (hd₁ i) (h ▸ hd₂ j)) hZ
  calc Y = (U₁⁻¹ * U₁) * Y * (U₂⁻¹ * U₂) := by rw [hU₁_inv, hU₂_inv, Matrix.one_mul, Matrix.mul_one]
    _ = U₁⁻¹ * (U₁ * Y * U₂⁻¹) * U₂ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hZ0, Matrix.mul_zero, Matrix.zero_mul]

/-- Proposition 4.1(1): block-diagonal decoupling for distinct eigenvalues. -/
theorem sylvester_blockDiag_iff {n : ℕ} {dims : Fin n → ℕ}
    (Jpart : ∀ k : Fin n, Matrix (Fin (dims k)) (Fin (dims k)) ℂ) (lam : Fin n → ℂ)
    (htri : ∀ k (i j : Fin (dims k)), j < i → Jpart k i j = 0)
    (hdiag : ∀ k (i : Fin (dims k)), Jpart k i i = lam k) (hinj : Function.Injective lam)
    (X : Matrix (Fin (sumDims dims)) (Fin (sumDims dims)) ℂ) :
    blockDiagFin Jpart * X = X * blockDiagFin Jpart ↔
      ∃ Xpart : ∀ k : Fin n, Matrix (Fin (dims k)) (Fin (dims k)) ℂ,
        X = blockDiagFin Xpart ∧ ∀ k : Fin n, Jpart k * Xpart k = Xpart k * Jpart k := by
  constructor
  · intro hcomm
    let Xblk := fun r s : Fin n =>
      Matrix.of fun a b => X (blockFinEquiv dims ⟨r, a⟩) (blockFinEquiv dims ⟨s, b⟩)
    have hX : X = blockMatrixFin Xblk := eq_blockMatrixFin_extract X
    rw [hX, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin] at hcomm
    refine ⟨fun k => Xblk k k, ?_, fun k => blockMatrixFin_ext hcomm k k⟩
    rw [hX, blockDiagFin_eq_blockMatrixFin]; congr 1; funext r s
    by_cases hrs : r = s
    · subst hrs; simp
    · simp only [hrs, ↓reduceDIte]
      exact upperTriangular_constDiag_intertwine_eq_zero (htri r) (hdiag r) (htri s) (hdiag s)
        (fun h => hrs (hinj h)) (blockMatrixFin_ext hcomm r s)
  · rintro ⟨Xpart, rfl, hXpart⟩
    rw [blockDiagFin_mul, blockDiagFin_mul]; congr 1; funext k; exact hXpart k

/-! ### 2. Unified rectangular Toeplitz indexing and Proposition 4.1(2) -/

/-- Unified subblock formula for `rectUpperToeplitz` using truncated subtraction `αs - αr`. -/
theorem rectUpperToeplitz_block_apply_eq {αr αs mr ms : ℕ} {R : Type*} [Zero R]
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R)
    (j : Fin αr) (x : Fin mr) (k : Fin αs) (y : Fin ms) :
    rectUpperToeplitz αr αs mr ms A (mulFinEquiv αr mr (j, x)) (mulFinEquiv αs ms (k, y)) =
      if h : (j : ℕ) + (αs - αr) ≤ (k : ℕ) then
        A ⟨(k : ℕ) - (j : ℕ) - (αs - αr), by omega⟩ x y else 0 := by
  rw [rectUpperToeplitz_block_apply]
  by_cases hle : αr ≤ αs <;> simp [hle, show ¬αr ≤ αs → αs - αr = 0 by omega]

private theorem finCongr_mul_one_symm_eq (α : ℕ) (i : Fin α) :
    finCongr (Nat.mul_one α).symm i = mulFinEquiv α 1 (i, ⟨0, Nat.zero_lt_one⟩) := by
  ext; change (i : ℕ) = (finProdFinEquiv (i, (⟨0, Nat.zero_lt_one⟩ : Fin 1)) : ℕ)
  simp [finProdFinEquiv]

private theorem superdiagonalShift_pow_mul_apply {αr αs : ℕ}
    (Y : Matrix (Fin αr) (Fin αs) ℂ) (d : ℕ) (i : Fin αr) (j : Fin αs) :
    (((TauCeti.superdiagonalShift αr : Matrix (Fin αr) (Fin αr) ℂ) ^ d) * Y) i j =
      if h : (i : ℕ) + d < αr then Y ⟨(i : ℕ) + d, h⟩ j else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + d, h⟩]
    · simp [PaperLib.Matrix.superdiagonalShift_pow_apply]
    · intro k _ hk; simp [PaperLib.Matrix.superdiagonalShift_pow_apply,
        show (i : ℕ) + d ≠ k from fun e => hk (Fin.ext e.symm)]
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      simp [PaperLib.Matrix.superdiagonalShift_pow_apply, show (i : ℕ) + d ≠ k by omega]

private theorem mul_superdiagonalShift_pow_apply {αr αs : ℕ}
    (Y : Matrix (Fin αr) (Fin αs) ℂ) (d : ℕ) (i : Fin αr) (j : Fin αs) :
    (Y * ((TauCeti.superdiagonalShift αs : Matrix (Fin αs) (Fin αs) ℂ) ^ d)) i j =
      if _ : d ≤ (j : ℕ) then Y i ⟨(j : ℕ) - d, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - d, by omega⟩]
    · rw [PaperLib.Matrix.superdiagonalShift_pow_apply]
      simp only [show ((⟨(j : ℕ) - d, by omega⟩ : Fin αs) : ℕ) + d = (j : ℕ) by dsimp; omega,
        ↓reduceIte, mul_one]
    · intro l _ hl; simp [PaperLib.Matrix.superdiagonalShift_pow_apply,
        show (l : ℕ) + d ≠ j from fun e => hl (Fin.ext (by dsimp; omega))]
    · simp
  · exact Finset.sum_eq_zero fun l _ => by
      simp [PaperLib.Matrix.superdiagonalShift_pow_apply, show (l : ℕ) + d ≠ j by omega]

/-- Scalar `1 × 1` rectangular upper-triangular Toeplitz intertwining for single Jordan blocks. -/
theorem jordanBlock_comm_iff_rectUpperToeplitz (αr αs : ℕ) (lam : ℂ)
    (Y : Matrix (Fin αr) (Fin αs) ℂ) :
    jordanBlock αr lam * Y = Y * jordanBlock αs lam ↔
      ∃ c : Fin (min αr αs) → Matrix (Fin 1) (Fin 1) ℂ,
        Y = (rectUpperToeplitz αr αs 1 1 c).submatrix
          (finCongr (Nat.mul_one αr).symm) (finCongr (Nat.mul_one αs).symm) := by
  have hshift_iff : jordanBlock αr lam * Y = Y * jordanBlock αs lam ↔
      ((TauCeti.superdiagonalShift αr : Matrix (Fin αr) (Fin αr) ℂ) ^ 1) * Y =
        Y * ((TauCeti.superdiagonalShift αs : Matrix (Fin αs) (Fin αs) ℂ) ^ 1) := by
    simp only [pow_one, jordanBlock_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_right_inj]
  rw [hshift_iff]; constructor
  · intro hY
    let y : ℕ → ℕ → ℂ := fun a b => if h : a < αr ∧ b < αs then Y ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
    have hstep : ∀ a < αr, ∀ b < αs, y (a + 1) b = if 1 ≤ b then y a (b - 1) else 0 := by
      intro a ha b hb
      have h := congr_fun (congr_fun hY ⟨a, ha⟩) ⟨b, hb⟩
      rw [superdiagonalShift_pow_mul_apply, mul_superdiagonalShift_pow_apply] at h
      dsimp only [y] at h ⊢
      by_cases ha1 : a + 1 < αr <;> by_cases hb1 : 1 ≤ b
      · simpa [ha1, hb, hb1, ha, show b - 1 < αs by omega] using h
      · simpa [ha1, hb, hb1] using h
      · simpa [ha1, hb1, ha, show b - 1 < αs by omega] using h
      · simp [ha1, hb1]
    refine ⟨fun d => Matrix.of fun _ _ => y 0 ((d : ℕ) + (αs - αr)), ?_⟩; ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [Matrix.submatrix_apply, finCongr_mul_one_symm_eq, finCongr_mul_one_symm_eq,
      rectUpperToeplitz_block_apply_eq, show Y ⟨a, ha⟩ ⟨b, hb⟩ = y a b by simp [y, ha, hb]]
    have hup : ∀ t ≤ min a b, y a b = y (a - t) (b - t) := fun t => by
      induction t with
      | zero => intro _; simp
      | succ t iht =>
        intro ht; rw [iht (by omega), show a - t = (a - (t + 1)) + 1 by omega,
          hstep _ (by omega) _ (by omega)]
        simp only [show 1 ≤ b - t by omega, ↓reduceIte, show b - t - 1 = b - (t + 1) by omega]
    dsimp only; split_ifs with hle
    · rw [hup a (by omega), Nat.sub_self]; dsimp only [Matrix.of_apply]; congr 1; omega
    · by_cases hba : b < a
      · rw [hup b (by omega), Nat.sub_self, show a - b = (a - b - 1) + 1 by omega,
          hstep _ (by omega) 0 (Nat.zero_lt_of_lt hb)]; simp
      · have hdn : ∀ t, a + t ≤ αr → y a b = y (a + t) (b + t) := fun t => by
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro ht; rw [iht (by omega), show a + (t + 1) = (a + t) + 1 by omega,
              show b + (t + 1) = b + t + 1 by omega, hstep _ (by omega) (b + t + 1) (by omega)]
            simp
        rw [hdn (αr - a) (by omega)]; dsimp only [y]
        simp only [show ¬ (a + (αr - a) < αr ∧ b + (αr - a) < αs) by omega, ↓reduceDIte]
  · rintro ⟨c, rfl⟩; ext i j
    rw [superdiagonalShift_pow_mul_apply, mul_superdiagonalShift_pow_apply]
    by_cases hi : (i : ℕ) + 1 < αr <;> by_cases hj : 1 ≤ (j : ℕ) <;>
      simp only [hi, hj, ↓reduceDIte, Matrix.submatrix_apply, finCongr_mul_one_symm_eq,
        rectUpperToeplitz_block_apply_eq]
    · by_cases h1 : (i : ℕ) + 1 + (αs - αr) ≤ (j : ℕ)
      · simp only [h1, show (i : ℕ) + (αs - αr) ≤ (j : ℕ) - 1 by omega, ↓reduceDIte]
        exact congr_arg (fun x => c x 0 0) (Fin.ext (by dsimp; omega))
      · simp only [h1, show ¬ ((i : ℕ) + (αs - αr) ≤ (j : ℕ) - 1) by omega, ↓reduceDIte]
    · simp only [show ¬ ((i : ℕ) + 1 + (αs - αr) ≤ (j : ℕ)) by omega, ↓reduceDIte]
    · simp only [show ¬ ((i : ℕ) + (αs - αr) ≤ ((⟨(j : ℕ) - 1, by omega⟩ : Fin αs) : ℕ)) by
        dsimp; omega, ↓reduceDIte]

private theorem hBlockMatrix_diag_mul {mr ms αr αs : ℕ}
    (E : Matrix (Fin αr) (Fin αr) ℂ) (W : Fin mr → Fin ms → Matrix (Fin αr) (Fin αs) ℂ) :
    (hBlockMatrix fun (j b : Fin mr) => if j = b then E else 0) * hBlockMatrix W =
      hBlockMatrix fun j k => E * W j k := by
  rw [hBlockMatrix_mul]; congr 1; funext j k; rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

private theorem hBlockMatrix_mul_diag {mr ms αr αs : ℕ}
    (W : Fin mr → Fin ms → Matrix (Fin αr) (Fin αs) ℂ) (E : Matrix (Fin αs) (Fin αs) ℂ) :
    hBlockMatrix W * (hBlockMatrix fun (b k : Fin ms) => if b = k then E else 0) =
      hBlockMatrix fun j k => W j k * E := by
  rw [hBlockMatrix_mul]; congr 1; funext j k; rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Proposition 4.1(2): general solution of `J * X = X * J` for a
single-eigenvalue Jordan matrix `J = ⨁ r, ⨁_{j=1}^{μ r} J_{α r}(lam)`. -/
theorem sylvester_jordan_singleEigenvalue_iff {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ)
    (X : Matrix (Fin (sumDims fun r => μ r * α r)) (Fin (sumDims fun r => μ r * α r)) ℂ) :
    (blockDiagFin fun r : Fin N =>
        hBlockMatrix fun (j k : Fin (μ r)) => if j = k then jordanBlock (α r) lam else 0) * X =
      X * (blockDiagFin fun r : Fin N =>
        hBlockMatrix fun (j k : Fin (μ r)) => if j = k then jordanBlock (α r) lam else 0) ↔
      ∃ c : ∀ (r s : Fin N), Fin (μ r) → Fin (μ s) →
          Fin (min (α r) (α s)) → Matrix (Fin 1) (Fin 1) ℂ,
        X = blockMatrixFin fun r s => hBlockMatrix fun j k =>
          (rectUpperToeplitz (α r) (α s) 1 1 (c r s j k)).submatrix
            (finCongr (Nat.mul_one (α r)).symm) (finCongr (Nat.mul_one (α s)).symm) := by
  constructor
  · intro hcomm
    let Xsub := fun (r s : Fin N) (j : Fin (μ r)) (k : Fin (μ s)) => Matrix.of fun x y =>
      X (blockFinEquiv (fun u => μ u * α u) ⟨r, mulFinEquiv (μ r) (α r) (j, x)⟩)
        (blockFinEquiv (fun u => μ u * α u) ⟨s, mulFinEquiv (μ s) (α s) (k, y)⟩)
    have hX : X = blockMatrixFin fun r s => hBlockMatrix (Xsub r s) := by
      rw [eq_blockMatrixFin_extract X]; congr 1; funext r s; exact eq_hBlockMatrix_extract _
    rw [hX, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin] at hcomm
    have hblk : ∀ (r s : Fin N) (j : Fin (μ r)) (k : Fin (μ s)),
        ∃ c : Fin (min (α r) (α s)) → Matrix (Fin 1) (Fin 1) ℂ,
          Xsub r s j k = (rectUpperToeplitz (α r) (α s) 1 1 c).submatrix
            (finCongr (Nat.mul_one (α r)).symm) (finCongr (Nat.mul_one (α s)).symm) := by
      intro r s j k; rw [← jordanBlock_comm_iff_rectUpperToeplitz (α r) (α s) lam]
      have hrs := blockMatrixFin_ext hcomm r s
      rw [hBlockMatrix_diag_mul, hBlockMatrix_mul_diag] at hrs; exact hBlockMatrix_ext hrs j k
    choose c hc using hblk
    exact ⟨c, by rw [hX]; congr 1; funext r s; congr 1; funext j k; exact hc r s j k⟩
  · rintro ⟨c, rfl⟩
    rw [blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin]
    congr 1; funext r s; rw [hBlockMatrix_diag_mul, hBlockMatrix_mul_diag]; congr 1; funext j k
    exact (jordanBlock_comm_iff_rectUpperToeplitz (α r) (α s) lam _).mpr ⟨c r s j k, rfl⟩

/-! ### 3. Exponential of Jordan blocks and Lemma 4.2 -/

/-- Matrix exponential of `J_α(lam)` factors as `exp(lam) • exp(J_α(0))`. -/
theorem exp_jordanBlock_eq (α : ℕ) (lam : ℂ) :
    NormedSpace.exp (jordanBlock α lam) = Complex.exp lam • NormedSpace.exp (jordanBlock α 0) := by
  have hj0 : jordanBlock α 0 = (TauCeti.superdiagonalShift α : Matrix (Fin α) (Fin α) ℂ) := by
    simp [jordanBlock_def]
  have hd : Matrix.diagonal (fun _ : Fin α => lam) = lam • (1 : Matrix (Fin α) (Fin α) ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [show jordanBlock α lam = Matrix.diagonal (fun _ => lam) + jordanBlock α 0 by
    rw [jordanBlock_def, hj0, hd],
    Matrix.exp_add_of_commute _ _ (hd ▸ (Commute.one_left _).smul_left lam), Matrix.exp_diagonal]
  have hdiag_exp : Matrix.diagonal (NormedSpace.exp (fun _ : Fin α => lam)) =
      Complex.exp lam • (1 : Matrix (Fin α) (Fin α) ℂ) := by
    ext i j; rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.exp_def,
      ← Complex.exp_eq_exp_ℂ]; split_ifs <;> simp
  rw [hdiag_exp, Matrix.smul_mul, Matrix.one_mul]

private theorem exp_jordanBlock_zero_eq_sum (α M : ℕ) (hα : α ≤ M) :
    NormedSpace.exp (jordanBlock α 0) = ∑ n ∈ Finset.range M, (n.factorial : ℂ)⁻¹ •
      (TauCeti.superdiagonalShift α : Matrix (Fin α) (Fin α) ℂ) ^ n := by
  rw [show jordanBlock α 0 = (TauCeti.superdiagonalShift α : Matrix (Fin α) (Fin α) ℂ) by
    simp [jordanBlock_def], NormedSpace.exp_eq_tsum_rat]; dsimp only
  rw [tsum_eq_sum (s := Finset.range M)]
  · refine Finset.sum_congr rfl fun n _ => ?_; rw [← Rat.cast_smul_eq_qsmul ℂ]; push_cast; rfl
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    rw [PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le (le_trans hα hn), smul_zero]

/-- Explicit upper-unitriangular Toeplitz entry formula for `NormedSpace.exp (jordanBlock α 0)`. -/
theorem exp_jordanBlock_zero_apply (α : ℕ) (i j : Fin α) :
    NormedSpace.exp (jordanBlock α 0) i j =
      if (i : ℕ) ≤ (j : ℕ) then ((Nat.factorial ((j : ℕ) - (i : ℕ)) : ℂ))⁻¹ else 0 := by
  rw [exp_jordanBlock_zero_eq_sum α α le_rfl,
    PaperLib.Matrix.sum_range_smul_superdiagonalShift_pow_apply]
  by_cases hle : (i : ℕ) ≤ (j : ℕ) <;> simp [hle, show (i : ℕ) ≤ j → (j : ℕ) - i < α by omega]

/-- Lemma 4.2 at single-block level: `exp(J_{αr}(lam))` and `J_{αr}(lam)` have the same
intertwiners. -/
theorem exp_jordanBlock_comm_iff (αr αs : ℕ) (lam : ℂ) (Y : Matrix (Fin αr) (Fin αs) ℂ) :
    NormedSpace.exp (jordanBlock αr lam) * Y = Y * NormedSpace.exp (jordanBlock αs lam) ↔
      jordanBlock αr lam * Y = Y * jordanBlock αs lam := by
  rw [exp_jordanBlock_eq αr lam, exp_jordanBlock_eq αs lam, Matrix.smul_mul, Matrix.mul_smul,
    smul_right_inj (Complex.exp_ne_zero lam)]
  let K : ℕ := max αr αs
  let Nr : Matrix (Fin αr) (Fin αr) ℂ := TauCeti.superdiagonalShift αr
  let Ns : Matrix (Fin αs) (Fin αs) ℂ := TauCeti.superdiagonalShift αs
  rw [show (jordanBlock αr lam * Y = Y * jordanBlock αs lam) ↔ Nr * Y = Y * Ns by
    simp only [jordanBlock_def, Nr, Ns, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_right_inj]]
  let y : ℕ → ℕ → ℂ := fun a b => if h : a < αr ∧ b < αs then Y ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
  have hNr_y : ∀ d (i : Fin αr) (j : Fin αs), (Nr ^ d * Y) i j = y ((i : ℕ) + d) (j : ℕ) := by
    intro d i j; rw [superdiagonalShift_pow_mul_apply]; dsimp only [y]
    by_cases h : (i : ℕ) + d < αr <;> simp [h, j.2]
  have hNs_y : ∀ d (i : Fin αr) (j : Fin αs),
      (Y * Ns ^ d) i j = if d ≤ (j : ℕ) then y (i : ℕ) ((j : ℕ) - d) else 0 := by
    intro d i j; rw [mul_superdiagonalShift_pow_apply]; dsimp only [y]
    by_cases h : d ≤ (j : ℕ) <;> simp [h, i.2, show d ≤ (j : ℕ) → (j : ℕ) - d < αs by omega]
  constructor
  · intro hexp
    suffices hstep : ∀ w : ℕ, ∀ (i : Fin αr) (j : Fin αs), (αr - 1 - (i : ℕ)) + (j : ℕ) = w →
        y ((i : ℕ) + 1) (j : ℕ) = if 1 ≤ (j : ℕ) then y (i : ℕ) ((j : ℕ) - 1) else 0 by
      ext i j; rw [← pow_one Nr, ← pow_one Ns, hNr_y 1, hNs_y 1]; exact hstep _ i j rfl
    intro w; induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro i j hw
      have hij := congr_fun (congr_fun hexp i) j
      rw [exp_jordanBlock_zero_eq_sum αr (K + 2) (by dsimp [K]; omega),
        exp_jordanBlock_zero_eq_sum αs (K + 2) (by dsimp [K]; omega)] at hij
      have hlhs : ((∑ n ∈ Finset.range (K + 2), (n.factorial : ℂ)⁻¹ • Nr ^ n) * Y) i j =
          y (i : ℕ) (j : ℕ) + y ((i : ℕ) + 1) (j : ℕ) +
            ∑ d ∈ Finset.range K, (((d + 2).factorial : ℂ)⁻¹) * y ((i : ℕ) + (d + 2)) (j : ℕ) := by
        rw [Matrix.sum_mul, Matrix.sum_apply, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Nat.factorial_zero,
          Nat.cast_one, inv_one, one_mul, hNr_y, Nat.add_zero]; ring
      have hrhs : (Y * (∑ n ∈ Finset.range (K + 2), (n.factorial : ℂ)⁻¹ • Ns ^ n)) i j =
          y (i : ℕ) (j : ℕ) + (if 1 ≤ (j : ℕ) then y (i : ℕ) ((j : ℕ) - 1) else 0) +
            ∑ d ∈ Finset.range K, (((d + 2).factorial : ℂ)⁻¹) *
              (if d + 2 ≤ (j : ℕ) then y (i : ℕ) ((j : ℕ) - (d + 2)) else 0) := by
        rw [Matrix.mul_sum, Matrix.sum_apply, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Nat.factorial_zero,
          Nat.cast_one, inv_one, one_mul, hNs_y, Nat.zero_le, ↓reduceIte, Nat.sub_zero]; ring
      rw [hlhs, hrhs] at hij
      have htail : ∀ d : ℕ, y ((i : ℕ) + (d + 2)) (j : ℕ) =
          if d + 2 ≤ (j : ℕ) then y (i : ℕ) ((j : ℕ) - (d + 2)) else 0 := fun d => by
        let val : ℕ → ℂ := fun t =>
          if t ≤ (j : ℕ) then y ((i : ℕ) + (d + 2) - t) ((j : ℕ) - t) else 0
        suffices hval : ∀ t ≤ d + 2, val 0 = val t by
          simpa only [val, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
            Nat.add_sub_cancel] using hval (d + 2) le_rfl
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht; rw [iht (by omega)]; dsimp only [val]
          by_cases htj : t ≤ (j : ℕ)
          · set u := (i : ℕ) + (d + 2) - 1 - t
            simp only [htj, ↓reduceIte, show (i : ℕ) + (d + 2) - t = u + 1 by omega,
              show (i : ℕ) + (d + 2) - (t + 1) = u by omega,
              show (j : ℕ) - (t + 1) = (j : ℕ) - t - 1 by omega]
            by_cases hu : u < αr
            · have hstep_u := ih ((αr - 1 - u) + ((j : ℕ) - t)) (by have := i.2; omega)
                ⟨u, hu⟩ ⟨(j : ℕ) - t, by omega⟩ rfl
              dsimp only at hstep_u; rw [hstep_u]; split_ifs <;> first | rfl | omega
            · simp only [y, show ¬ (u + 1 < αr ∧ (j : ℕ) - t < αs) by omega,
                show ¬ (u < αr ∧ (j : ℕ) - t - 1 < αs) by omega, ↓reduceDIte, ite_self]
          · simp only [htj, show ¬ (t + 1 ≤ (j : ℕ)) by omega, ↓reduceIte]
      have hsum_eq :
          (∑ d ∈ Finset.range K, (((d + 2).factorial : ℂ)⁻¹) * y ((i : ℕ) + (d + 2)) (j : ℕ)) =
          ∑ d ∈ Finset.range K, (((d + 2).factorial : ℂ)⁻¹) *
            (if d + 2 ≤ (j : ℕ) then y (i : ℕ) ((j : ℕ) - (d + 2)) else 0) :=
        Finset.sum_congr rfl fun d _ => by rw [htail d]
      rw [hsum_eq] at hij; linear_combination hij
  · intro hN
    have hpow : ∀ n : ℕ, (Nr ^ n) * Y = Y * (Ns ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Matrix.mul_assoc, hN, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
    rw [exp_jordanBlock_zero_eq_sum αr K (by dsimp [K]; omega),
      exp_jordanBlock_zero_eq_sum αs K (by dsimp [K]; omega), Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow n]

/-- Lemma 4.2: commuting with `⨁ r, ⨁_{j=1}^{μ r} exp(J_{α r}(lam))` is
equivalent to commuting with `⨁ r, ⨁_{j=1}^{μ r} J_{α r}(lam)`. -/
theorem sylvester_exp_jordan_singleEigenvalue_iff {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ)
    (X : Matrix (Fin (sumDims fun r => μ r * α r)) (Fin (sumDims fun r => μ r * α r)) ℂ) :
    (blockDiagFin fun r : Fin N => hBlockMatrix fun (j k : Fin (μ r)) =>
        if j = k then NormedSpace.exp (jordanBlock (α r) lam) else 0) * X =
      X * (blockDiagFin fun r : Fin N => hBlockMatrix fun (j k : Fin (μ r)) =>
        if j = k then NormedSpace.exp (jordanBlock (α r) lam) else 0) ↔
    (blockDiagFin fun r : Fin N => hBlockMatrix fun (j k : Fin (μ r)) =>
        if j = k then jordanBlock (α r) lam else 0) * X =
      X * (blockDiagFin fun r : Fin N => hBlockMatrix fun (j k : Fin (μ r)) =>
        if j = k then jordanBlock (α r) lam else 0) := by
  rw [eq_blockMatrixFin_extract X]
  simp only [blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin]
  constructor <;> intro h <;> congr 1 <;> funext r s <;>
    (have hrs := blockMatrixFin_ext h r s
     rw [eq_hBlockMatrix_extract (Matrix.of fun a b => _)] at hrs ⊢
     rw [hBlockMatrix_diag_mul, hBlockMatrix_mul_diag] at hrs ⊢; congr 1; funext j k)
  · exact (exp_jordanBlock_comm_iff (α r) (α s) lam _).mp (hBlockMatrix_ext hrs j k)
  · exact (exp_jordanBlock_comm_iff (α r) (α s) lam _).mpr (hBlockMatrix_ext hrs j k)

/-! ### 4. Permutation transformation (Lemma 4.3) -/

/-- Lemma 4.3 (`\label{lemaP}`, `(4.6) \label{0T02}`): conjugating a block matrix of `1 × 1`
rectangular Toeplitz subblocks by `permOmegaDirectSum α μ ℂ` yields block Toeplitz form. -/
theorem permOmegaDirectSum_conj_sylvester {N : ℕ} (α μ : Fin N → ℕ)
    (a : ∀ r s : Fin N, Fin (μ r) → Fin (μ s) → Fin (min (α r) (α s)) → ℂ) :
    (permOmegaDirectSum α μ ℂ)ᵀ *
      (blockMatrixFin fun r s => hBlockMatrix fun (j : Fin (μ r)) (k : Fin (μ s)) =>
        (rectUpperToeplitz (α r) (α s) 1 1
          (fun d => Matrix.of fun _ _ => a r s j k d)).submatrix
            (finCongr (Nat.mul_one (α r)).symm) (finCongr (Nat.mul_one (α s)).symm)) *
      permOmegaDirectSum α μ ℂ =
      blockMatrixFin fun r s =>
        rectUpperToeplitz (α r) (α s) (μ r) (μ s) (fun d => Matrix.of fun j k => a r s j k d) := by
  rw [perm_transpose_mul_mul (permOmegaDirectSumEquiv α μ) (permOmegaDirectSumEquiv α μ)
    (permOmegaDirectSum α μ ℂ) (permOmegaDirectSum α μ ℂ)
    (permOmegaDirectSum_apply α μ ℂ) (permOmegaDirectSum_apply α μ ℂ)]
  have hsymm : ∀ (r : Fin N) (ia : Fin (α r)) (j : Fin (μ r)),
      (permOmegaDirectSumEquiv α μ).symm
        (blockFinEquiv (fun u => α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (ia, j)⟩) =
        blockFinEquiv (fun u => μ u * α u) ⟨r, mulFinEquiv (μ r) (α r) (j, ia)⟩ :=
    fun r ia j => (Equiv.symm_apply_eq (permOmegaDirectSumEquiv α μ)).mpr <| by
      change _ = blockFinEquiv (fun u => α u * μ u)
        (Equiv.sigmaCongrRight (fun u => (mulFinEquiv (μ u) (α u)).symm.trans
          ((Equiv.prodComm _ _).trans (mulFinEquiv (α u) (μ u))))
          ((blockFinEquiv (fun u => μ u * α u)).symm
            (blockFinEquiv (fun u => μ u * α u) ⟨r, mulFinEquiv (μ r) (α r) (j, ia)⟩)))
      simp only [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply, Equiv.trans_apply,
        Equiv.prodComm_apply]; rfl
  ext u v
  obtain ⟨⟨r, p⟩, rfl⟩ := (blockFinEquiv fun r => α r * μ r).surjective u
  obtain ⟨⟨s, q⟩, rfl⟩ := (blockFinEquiv fun r => α r * μ r).surjective v
  obtain ⟨⟨ia, j⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective p
  obtain ⟨⟨ib, k⟩, rfl⟩ := (mulFinEquiv (α s) (μ s)).surjective q
  rw [Matrix.submatrix_apply, hsymm, hsymm, blockMatrixFin_apply, blockMatrixFin_apply,
    hBlockMatrix_apply, Matrix.submatrix_apply, finCongr_mul_one_symm_eq, finCongr_mul_one_symm_eq,
    rectUpperToeplitz_block_apply_eq, rectUpperToeplitz_block_apply_eq]
  split_ifs <;> rfl

/-- Combining Proposition 4.1(2) and Lemma 4.3: `X` commutes with the single-eigenvalue Jordan
matrix `J` iff `Ωᵀ * X * Ω` satisfies `IsBlockUpperToeplitz α μ`. -/
theorem sylvester_jordan_conj_iff_isBlockUpperToeplitz {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ)
    (X : Matrix (Fin (sumDims fun r => μ r * α r)) (Fin (sumDims fun r => μ r * α r)) ℂ) :
    (blockDiagFin fun r : Fin N =>
        hBlockMatrix fun (j k : Fin (μ r)) => if j = k then jordanBlock (α r) lam else 0) * X =
      X * (blockDiagFin fun r : Fin N =>
        hBlockMatrix fun (j k : Fin (μ r)) => if j = k then jordanBlock (α r) lam else 0) ↔
      IsBlockUpperToeplitz α μ
        ((permOmegaDirectSum α μ ℂ)ᵀ * X * permOmegaDirectSum α μ ℂ) := by
  set Ω := permOmegaDirectSum α μ ℂ
  rw [sylvester_jordan_singleEigenvalue_iff, isBlockUpperToeplitz_def]; constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun r s d => Matrix.of fun j k => c r s j k d 0 0, ?_⟩
    refine (congr_arg (fun M => Ωᵀ * M * Ω) ?_).trans
      (permOmegaDirectSum_conj_sylvester α μ (fun r s j k d => c r s j k d 0 0))
    congr 1; funext r s; congr 1; funext j k; congr 1; congr 1; funext d; ext u v
    fin_cases u; fin_cases v; rfl
  · rintro ⟨A, hA⟩
    let a := fun (r s : Fin N) (j : Fin (μ r)) (k : Fin (μ s)) d => A r s d j k
    let X' := blockMatrixFin fun r s => hBlockMatrix fun (j : Fin (μ r)) (k : Fin (μ s)) =>
      (rectUpperToeplitz (α r) (α s) 1 1 (fun d => Matrix.of fun _ _ => a r s j k d)).submatrix
        (finCongr (Nat.mul_one (α r)).symm) (finCongr (Nat.mul_one (α s)).symm)
    refine ⟨fun r s j k d => Matrix.of fun _ _ => a r s j k d, ?_⟩
    have hconj : Ωᵀ * X' * Ω = Ωᵀ * X * Ω := (permOmegaDirectSum_conj_sylvester α μ a).trans hA.symm
    calc X = (Ω * Ωᵀ) * X * (Ω * Ωᵀ) := by simp [Ω, permOmegaDirectSum_mul_transpose_self]
      _ = Ω * (Ωᵀ * X * Ω) * Ωᵀ := by simp only [Matrix.mul_assoc]
      _ = Ω * (Ωᵀ * X' * Ω) * Ωᵀ := by rw [hconj]
      _ = X' := by
        simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.one_mul]
        simp only [Matrix.mul_assoc, permOmegaDirectSum_mul_transpose_self, Matrix.mul_one]

/-- Exponential version of Lemma 4.3 + Lemma 4.2. -/
theorem sylvester_exp_jordan_conj_iff_isBlockUpperToeplitz {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ)
    (X : Matrix (Fin (sumDims fun r => μ r * α r)) (Fin (sumDims fun r => μ r * α r)) ℂ) :
    (blockDiagFin fun r : Fin N => hBlockMatrix fun (j k : Fin (μ r)) =>
        if j = k then NormedSpace.exp (jordanBlock (α r) lam) else 0) * X =
      X * (blockDiagFin fun r : Fin N => hBlockMatrix fun (j k : Fin (μ r)) =>
        if j = k then NormedSpace.exp (jordanBlock (α r) lam) else 0) ↔
      IsBlockUpperToeplitz α μ
        ((permOmegaDirectSum α μ ℂ)ᵀ * X * permOmegaDirectSum α μ ℂ) := by
  rw [sylvester_exp_jordan_singleEigenvalue_iff, sylvester_jordan_conj_iff_isBlockUpperToeplitz]

/-! ### 5. Algebra, dimension, invertibility, and Proposition 2.2 (`𝕋^{α,μ} = 𝔻 ⋉ 𝕌`) -/

private def canonicalToeplitzGenerator {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  (permOmegaDirectSum α μ ℂ)ᵀ *
    (blockDiagFin fun r : Fin N =>
      hBlockMatrix fun (j k : Fin (μ r)) => if j = k then jordanBlock (α r) 0 else 0) *
    permOmegaDirectSum α μ ℂ

private theorem isBlockUpperToeplitz_iff_comm_generator {N : ℕ} (α μ : Fin N → ℕ)
    (Y : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ) :
    IsBlockUpperToeplitz α μ Y ↔
      canonicalToeplitzGenerator α μ * Y = Y * canonicalToeplitzGenerator α μ := by
  set Ω := permOmegaDirectSum α μ ℂ
  set J₀ := blockDiagFin fun r : Fin N =>
    hBlockMatrix fun (j k : Fin (μ r)) => if j = k then jordanBlock (α r) 0 else 0
  have hY : Ωᵀ * (Ω * Y * Ωᵀ) * Ω = Y := by
    calc Ωᵀ * (Ω * Y * Ωᵀ) * Ω = (Ωᵀ * Ω) * Y * (Ωᵀ * Ω) := by simp only [Matrix.mul_assoc]
      _ = Y := by simp [Ω, permOmegaDirectSum_transpose_mul_self]
  rw [← hY, ← sylvester_jordan_conj_iff_isBlockUpperToeplitz α μ 0 (Ω * Y * Ωᵀ), hY]
  dsimp only [canonicalToeplitzGenerator]; constructor <;> intro h
  · calc (Ωᵀ * J₀ * Ω) * Y = Ωᵀ * (J₀ * (Ω * Y * Ωᵀ) * Ω) := by
          simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self, Matrix.mul_one]
      _ = Ωᵀ * ((Ω * Y * Ωᵀ) * J₀ * Ω) := by rw [h]
      _ = Y * (Ωᵀ * J₀ * Ω) := by
          simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self, Matrix.one_mul]
  · calc J₀ * (Ω * Y * Ωᵀ) = Ω * ((Ωᵀ * J₀ * Ω) * Y * Ωᵀ) := by
          simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.one_mul]
      _ = Ω * (Y * (Ωᵀ * J₀ * Ω) * Ωᵀ) := by rw [h]
      _ = (Ω * Y * Ωᵀ) * J₀ := by
          simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.mul_one]

private theorem rectUpperToeplitz_add {αr αs mr ms : ℕ}
    (A B : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) ℂ) :
    rectUpperToeplitz αr αs mr ms A + rectUpperToeplitz αr αs mr ms B =
      rectUpperToeplitz αr αs mr ms (fun d => A d + B d) := by
  ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv αr mr).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv αs ms).surjective q
  simp only [Matrix.add_apply, rectUpperToeplitz_block_apply_eq]; split_ifs <;> simp

private theorem rectUpperToeplitz_smul {αr αs mr ms : ℕ} (c : ℂ)
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) ℂ) :
    c • rectUpperToeplitz αr αs mr ms A = rectUpperToeplitz αr αs mr ms (fun d => c • A d) := by
  ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv αr mr).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv αs ms).surjective q
  simp only [Matrix.smul_apply, rectUpperToeplitz_block_apply_eq]; split_ifs <;> simp

@[simp]
private theorem rectUpperToeplitz_zero {αr αs mr ms : ℕ} :
    rectUpperToeplitz αr αs mr ms (fun _ => (0 : Matrix (Fin mr) (Fin ms) ℂ)) = 0 := by
  ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv αr mr).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv αs ms).surjective q
  rw [rectUpperToeplitz_block_apply_eq]; split_ifs <;> rfl

/-- Block-diagonal Toeplitz matrix `⨁ r, T(D r, 0, ..., 0)` with constant diagonal subblocks. -/
def toeplitzDiagMatrix {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  blockDiagFin fun r => upperToeplitz fun j : Fin (α r) => if (j : ℕ) = 0 then D r else 0

/-- Unfolding characterization of `toeplitzDiagMatrix`. -/
theorem toeplitzDiagMatrix_def {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    toeplitzDiagMatrix α μ D =
      blockDiagFin fun r => upperToeplitz fun j : Fin (α r) => if (j : ℕ) = 0 then D r else 0 :=
  by rfl

private theorem upperToeplitz_diag_eq {α m : ℕ} (D : Matrix (Fin m) (Fin m) ℂ) :
    upperToeplitz (fun j : Fin α => if (j : ℕ) = 0 then D else 0) =
      hBlockMatrix fun (j k : Fin α) => if j = k then D else 0 := by
  ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv α m).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv α m).surjective q
  rw [upperToeplitz_block_apply, hBlockMatrix_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hle : (j : ℕ) ≤ (k : ℕ)
    · simp [hle, hjk, show (k : ℕ) - (j : ℕ) ≠ 0 from fun h => hjk (Fin.ext (by omega))]
    · simp [hle, hjk]

/-- `toeplitzDiagMatrix` of ones is the identity matrix. -/
@[simp]
theorem toeplitzDiagMatrix_one {N : ℕ} (α μ : Fin N → ℕ) :
    toeplitzDiagMatrix α μ (fun _ => 1) = 1 := by simp [toeplitzDiagMatrix, upperToeplitz_diag_eq]

/-- `toeplitzDiagMatrix` multiplies blockwise. -/
theorem toeplitzDiagMatrix_mul {N : ℕ} (α μ : Fin N → ℕ)
    (D₁ D₂ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    toeplitzDiagMatrix α μ D₁ * toeplitzDiagMatrix α μ D₂ =
      toeplitzDiagMatrix α μ (fun r => D₁ r * D₂ r) := by
  simp only [toeplitzDiagMatrix, upperToeplitz_diag_eq, blockDiagFin_mul]; congr 1; funext r
  exact (hBlockMatrix_diag_mul (D₁ r) fun b k => if b = k then D₂ r else 0).trans
    (by congr 1; funext j k; split_ifs <;> simp)

/-- Every `toeplitzDiagMatrix` satisfies `IsBlockUpperToeplitz α μ`. -/
theorem isBlockUpperToeplitz_toeplitzDiagMatrix {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    IsBlockUpperToeplitz α μ (toeplitzDiagMatrix α μ D) := by
  rw [isBlockUpperToeplitz_def]
  refine ⟨fun r s d => if h : r = s then if (d : ℕ) = 0 then h ▸ D r else 0 else 0, ?_⟩
  rw [toeplitzDiagMatrix, blockDiagFin_eq_blockMatrixFin]; congr 1; funext r s
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceDIte, ← rectUpperToeplitz_self]
  · simp [hrs]

/-- Complex subalgebra of all matrices satisfying `IsBlockUpperToeplitz α μ`. -/
def blockUpperToeplitzSubalgebra {N : ℕ} (α μ : Fin N → ℕ) :
    Subalgebra ℂ (Matrix (Fin (sumDims fun r => α r * μ r))
      (Fin (sumDims fun r => α r * μ r)) ℂ) where
  carrier := {X | IsBlockUpperToeplitz α μ X}
  mul_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, isBlockUpperToeplitz_iff_comm_generator] at hX hY ⊢
    rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]
  one_mem' := by
    rw [Set.mem_ofPred_eq, isBlockUpperToeplitz_iff_comm_generator, Matrix.mul_one, Matrix.one_mul]
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, isBlockUpperToeplitz_iff_comm_generator] at hX hY ⊢
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isBlockUpperToeplitz_iff_comm_generator, Matrix.mul_zero,
      Matrix.zero_mul]
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, isBlockUpperToeplitz_iff_comm_generator, Algebra.algebraMap_eq_smul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- Complex submodule `{X | IsBlockUpperToeplitz α μ X}`. -/
def blockUpperToeplitzSubmodule {N : ℕ} (α μ : Fin N → ℕ) :
    Submodule ℂ (Matrix (Fin (sumDims fun r => α r * μ r))
      (Fin (sumDims fun r => α r * μ r)) ℂ) := (blockUpperToeplitzSubalgebra α μ).toSubmodule

/-- Membership in `blockUpperToeplitzSubmodule α μ` is `IsBlockUpperToeplitz α μ`. -/
@[simp]
theorem mem_blockUpperToeplitzSubmodule_iff {N : ℕ} (α μ : Fin N → ℕ)
    (X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ) :
    X ∈ blockUpperToeplitzSubmodule α μ ↔ IsBlockUpperToeplitz α μ X := by rfl

/-- Complex dimension of `blockUpperToeplitzSubmodule α μ` under `StrictAnti α`. -/
theorem finrank_blockUpperToeplitzSubmodule {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    Module.finrank ℂ (blockUpperToeplitzSubmodule α μ) =
      ∑ r : Fin N, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α r * μ s) := by
  let P := ∀ (r s : Fin N) (_ : Fin (min (α r) (α s))), Matrix (Fin (μ r)) (Fin (μ s)) ℂ
  let f : P →ₗ[ℂ] blockUpperToeplitzSubmodule α μ :=
    { toFun := fun A => ⟨blockMatrixFin fun r s =>
        rectUpperToeplitz (α r) (α s) (μ r) (μ s) (A r s),
          (mem_blockUpperToeplitzSubmodule_iff α μ _).mpr
            ((isBlockUpperToeplitz_def α μ _).mpr ⟨A, rfl⟩)⟩
      map_add' := fun A B => Subtype.ext <| by
        rw [Submodule.coe_add]; dsimp only; rw [blockMatrixFin_add]; congr 1; funext r s
        exact (rectUpperToeplitz_add _ _).symm
      map_smul' := fun c A => Subtype.ext <| by
        rw [Submodule.coe_smul_of_tower]; ext i j
        obtain ⟨⟨r, p⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective i
        obtain ⟨⟨s, q⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective j
        simp only [RingHom.id_apply, Matrix.smul_apply, blockMatrixFin_apply]
        exact congr_fun (congr_fun (rectUpperToeplitz_smul c (A r s)).symm p) q }
  have hf_bij : Function.Bijective f := ⟨fun A B hAB => by
    ext r s d x y
    have hrs := rectUpperToeplitz_injective (blockMatrixFin_ext (congrArg Subtype.val hAB) r s)
    exact congr_fun (congr_fun (congr_fun hrs d) x) y, fun ⟨X, hX⟩ => by
    rcases (isBlockUpperToeplitz_def α μ X).mp hX with ⟨A, rfl⟩; exact ⟨A, rfl⟩⟩
  rw [← (LinearEquiv.ofBijective f hf_bij).finrank_eq]; dsimp only [P]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htri : ∀ r s : Fin N, min (α r) (α s) * (μ r * μ s) =
      (if r = s then α r * (μ r * μ r) else 0) + (if s < r then μ r * (α r * μ s) else 0) +
        (if r < s then μ s * (α s * μ r) else 0) := fun r s => by
    rcases lt_trichotomy s r with h | rfl | h
    · simp [h, ne_of_gt h, not_lt_of_gt h, min_eq_left (le_of_lt (hα h))]; ring
    · simp
    · simp [h, ne_of_lt h, not_lt_of_gt h, min_eq_right (le_of_lt (hα h))]; ring
  simp_rw [htri, Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [Finset.sum_comm (f := fun r s => if r < s then μ s * (α s * μ r) else 0),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, ← Finset.mul_sum]; ring

/-- Extraction of the `0`-th diagonal `(r, r)` subblock `A_0^{rr}` from a block matrix. -/
def toeplitzDiagZero {N : ℕ} (α μ : Fin N → ℕ)
    (X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r : Fin N) (h0 : 0 < α r) : Matrix (Fin (μ r)) (Fin (μ r)) ℂ :=
  Matrix.of fun x y =>
    X (blockFinEquiv (fun u => α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (⟨0, h0⟩, x)⟩)
      (blockFinEquiv (fun u => α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (⟨0, h0⟩, y)⟩)

/-- Unfolding characterization of `toeplitzDiagZero`. -/
theorem toeplitzDiagZero_def {N : ℕ} (α μ : Fin N → ℕ)
    (X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ)
    (r : Fin N) (h0 : 0 < α r) :
    toeplitzDiagZero α μ X r h0 = Matrix.of fun x y =>
      X (blockFinEquiv (fun u => α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (⟨0, h0⟩, x)⟩)
        (blockFinEquiv (fun u => α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (⟨0, h0⟩, y)⟩) := by rfl

/-- `toeplitzDiagZero` of a `blockMatrixFin` of `rectUpperToeplitz` blocks extracts `A r r 0`. -/
@[simp]
theorem toeplitzDiagZero_blockMatrixFin {N : ℕ} (α μ : Fin N → ℕ)
    (A : ∀ r s : Fin N, Fin (min (α r) (α s)) → Matrix (Fin (μ r)) (Fin (μ s)) ℂ)
    (r : Fin N) (h0 : 0 < α r) :
    toeplitzDiagZero α μ
      (blockMatrixFin fun u v => rectUpperToeplitz (α u) (α v) (μ u) (μ v) (A u v)) r h0 =
      A r r ⟨0, by omega⟩ := by ext x y; simp [toeplitzDiagZero]

/-- `toeplitzDiagZero` of `toeplitzDiagMatrix α μ D` extracts `D r`. -/
@[simp]
theorem toeplitzDiagZero_toeplitzDiagMatrix {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (r : Fin N) (h0 : 0 < α r) :
    toeplitzDiagZero α μ (toeplitzDiagMatrix α μ D) r h0 = D r := by
  ext x y; simp [toeplitzDiagZero, toeplitzDiagMatrix, upperToeplitz_diag_eq]

/-- `toeplitzDiagZero` of `1` is `1`. -/
@[simp]
theorem toeplitzDiagZero_one {N : ℕ} (α μ : Fin N → ℕ) (r : Fin N) (h0 : 0 < α r) :
    toeplitzDiagZero α μ 1 r h0 = 1 := by
  rw [← toeplitzDiagMatrix_one α μ, toeplitzDiagZero_toeplitzDiagMatrix]

private theorem rectUpperToeplitz_eq_hBlockMatrix {β₁ β₂ m₁ m₂ : ℕ}
    (c : Fin (min β₁ β₂) → Matrix (Fin m₁) (Fin m₂) ℂ) :
    rectUpperToeplitz β₁ β₂ m₁ m₂ c = hBlockMatrix fun j k =>
      if h : (j : ℕ) + (β₂ - β₁) ≤ (k : ℕ) then
        c ⟨(k : ℕ) - (j : ℕ) - (β₂ - β₁), by omega⟩ else 0 := by
  ext p q; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv β₁ m₁).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv β₂ m₂).surjective q
  rw [rectUpperToeplitz_block_apply_eq, hBlockMatrix_apply]; split_ifs <;> rfl

/-- Under `StrictAnti α`, `toeplitzDiagZero` is multiplicative on `IsBlockUpperToeplitz α μ`. -/
theorem toeplitzDiagZero_mul {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {X Y : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hX : IsBlockUpperToeplitz α μ X) (hY : IsBlockUpperToeplitz α μ Y)
    (r : Fin N) (h0 : 0 < α r) :
    toeplitzDiagZero α μ (X * Y) r h0 =
      toeplitzDiagZero α μ X r h0 * toeplitzDiagZero α μ Y r h0 := by
  rcases (isBlockUpperToeplitz_def α μ X).mp hX with ⟨A, rfl⟩
  rcases (isBlockUpperToeplitz_def α μ Y).mp hY with ⟨B, rfl⟩
  simp only [toeplitzDiagZero_blockMatrixFin]; rw [blockMatrixFin_mul]
  ext x y; simp only [toeplitzDiagZero, Matrix.of_apply, blockMatrixFin_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_single r]
  · rw [rectUpperToeplitz_eq_hBlockMatrix (A r r), rectUpperToeplitz_eq_hBlockMatrix (B r r),
      hBlockMatrix_mul, hBlockMatrix_apply, Finset.sum_eq_single ⟨0, h0⟩]
    · simp
    · intro k _ hk0
      have hk : ¬ ((k : ℕ) + (α r - α r) ≤ 0) := by
        have : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h); omega
      dsimp only; simp only [hk, ↓reduceDIte, Matrix.mul_zero]
    · simp
  · intro s _ hsr
    rw [rectUpperToeplitz_eq_hBlockMatrix (A r s), rectUpperToeplitz_eq_hBlockMatrix (B s r),
      hBlockMatrix_mul, hBlockMatrix_apply]
    rw [show (∑ k : Fin (α s), _) = (0 : Matrix (Fin (μ r)) (Fin (μ r)) ℂ) from
      Finset.sum_eq_zero fun k _ => by
        have hne : α s ≠ α r := hα.injective.ne hsr
        dsimp only; split_ifs <;> first | omega | exact Matrix.mul_zero _ | exact Matrix.zero_mul _]
    rfl
  · simp

private def blockToeplitzLevel {N : ℕ} (α μ : Fin N → ℕ) (hN : 0 < N)
    (i : Fin (sumDims fun r => α r * μ r)) : ℕ :=
  let rp := (blockFinEquiv fun u => α u * μ u).symm i
  2 * (((mulFinEquiv (α rp.1) (μ rp.1)).symm rp.2).1 : ℕ) + (α ⟨0, hN⟩ - α rp.1)

/-- Under `StrictAnti α`, if `X` satisfies `IsBlockUpperToeplitz α μ` with `A_0^{rr} = 1` for all
`r`, then `(X - 1) ^ max 1 (2 * α 0 - 1) = 0` (for `0 < N`). -/
theorem pow_sub_one_eq_zero_of_diag_eq_one {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hX : IsBlockUpperToeplitz α μ X)
    (hdiag : ∀ r (h0 : 0 < α r), toeplitzDiagZero α μ X r h0 = 1) :
    (X - 1) ^ (if hN : 0 < N then max 1 (2 * α ⟨0, hN⟩ - 1) else 1) = 0 := by
  split_ifs with hN
  · rcases (isBlockUpperToeplitz_def α μ X).mp hX with ⟨A, rfl⟩
    set U := blockMatrixFin (fun u v => rectUpperToeplitz (α u) (α v) (μ u) (μ v) (A u v)) - 1
    have hα0 : ∀ u : Fin N, α u ≤ α ⟨0, hN⟩ := fun u => by
      rcases eq_or_lt_of_le (Nat.zero_le (u : ℕ)) with hu | hu
      · rw [show u = ⟨0, hN⟩ from Fin.ext hu.symm]
      · exact le_of_lt (hα (show (⟨0, hN⟩ : Fin N) < u from hu))
    have hlevel_eq : ∀ (r : Fin N) (j : Fin (α r)) (x : Fin (μ r)),
        blockToeplitzLevel α μ hN
          (blockFinEquiv (fun u => α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (j, x)⟩) =
          2 * (j : ℕ) + (α ⟨0, hN⟩ - α r) := fun r j x => by
      dsimp only [blockToeplitzLevel]; rw [Equiv.symm_apply_apply]; dsimp only
      rw [Equiv.symm_apply_apply]
    have hU_step : ∀ i l : Fin (sumDims fun r => α r * μ r), U i l ≠ 0 →
        blockToeplitzLevel α μ hN i < blockToeplitzLevel α μ hN l := by
      intro i l hUil
      obtain ⟨⟨r, p⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective i
      obtain ⟨⟨s, q⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective l
      obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective p
      obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv (α s) (μ s)).surjective q
      rw [hlevel_eq, hlevel_eq]
      by_cases hsig : (⟨r, j⟩ : Σ u : Fin N, Fin (α u)) = ⟨s, k⟩
      · exfalso; apply hUil; cases hsig
        have hd := hdiag r (Nat.zero_lt_of_lt j.2); rw [toeplitzDiagZero_blockMatrixFin] at hd
        simp only [U, Matrix.sub_apply, blockMatrixFin_apply, rectUpperToeplitz_block_apply_eq,
          Matrix.one_apply, (blockFinEquiv _).injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq,
          true_and, (mulFinEquiv _ _).injective.eq_iff, Prod.mk.injEq, Nat.sub_self, add_zero,
          le_refl, ↓reduceDIte, hd, sub_self]
      · have hne_idx : blockFinEquiv (fun u => α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (j, x)⟩ ≠
            blockFinEquiv (fun u => α u * μ u) ⟨s, mulFinEquiv (α s) (μ s) (k, y)⟩ := fun h => by
          rcases Sigma.mk.inj_iff.mp ((blockFinEquiv _).injective h) with ⟨rfl, hpq⟩
          exact hsig (congrArg (Sigma.mk r)
            (congrArg Prod.fst ((mulFinEquiv _ _).injective (eq_of_heq hpq))))
        simp only [U, Matrix.sub_apply, Matrix.one_apply, hne_idx, ↓reduceIte, sub_zero,
          blockMatrixFin_apply, rectUpperToeplitz_block_apply_eq] at hUil
        have hle : (j : ℕ) + (α s - α r) ≤ (k : ℕ) := by by_contra hc; simp [hc] at hUil
        have := hα0 r; have := hα0 s
        rcases lt_trichotomy r s with hlt | rfl | hgt
        · have := hα hlt; omega
        · have : (j : ℕ) ≠ (k : ℕ) := fun h => hsig (congrArg (Sigma.mk r) (Fin.ext h)); omega
        · have := hα hgt; omega
    have hpow_level : ∀ (m : ℕ) (i l : Fin (sumDims fun r => α r * μ r)),
        (U ^ m) i l ≠ 0 → blockToeplitzLevel α μ hN i + m ≤ blockToeplitzLevel α μ hN l := by
      intro m; induction m with
      | zero =>
        intro i l hne; obtain rfl : i = l := by
          by_contra h; rw [pow_zero, Matrix.one_apply] at hne; simp [h] at hne
        omega
      | succ m ih =>
        intro i l hne; rw [pow_succ, Matrix.mul_apply] at hne
        obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have := ih i mid (left_ne_zero_of_mul hmid)
        have := hU_step mid l (right_ne_zero_of_mul hmid); omega
    ext i l; rw [Matrix.zero_apply]; by_contra hne
    have hbound := hpow_level (max 1 (2 * α ⟨0, hN⟩ - 1)) i l hne
    obtain ⟨⟨s, q⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective l
    obtain ⟨⟨k, _⟩, rfl⟩ := (mulFinEquiv (α s) (μ s)).surjective q
    rw [hlevel_eq] at hbound; have := hα0 s; have := k.2; omega
  · rw [pow_one]
    have : IsEmpty (Fin N) := ⟨fun r => hN (Nat.zero_lt_of_lt r.2)⟩
    ext i; exact Fin.elim0 (finCongr (by rw [sumDims_def]; simp) i)

private theorem toeplitzDiagMatrix_if_pos {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    toeplitzDiagMatrix α μ (fun r => if 0 < α r then D r else 1) = toeplitzDiagMatrix α μ D := by
  ext i j
  obtain ⟨⟨r, p⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective i
  obtain ⟨⟨s, _⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective j
  obtain ⟨⟨ja, _⟩, _⟩ := (mulFinEquiv (α r) (μ r)).surjective p
  have h0 : 0 < α r := Nat.zero_lt_of_lt ja.2
  simp only [toeplitzDiagMatrix, blockDiagFin_apply]
  split_ifs with hrs
  · subst hrs; refine congr_fun (congr_fun (congr_arg upperToeplitz ?_) _) _; funext k; rfl
  · rfl

private noncomputable def mkToeplitzDiagGL {N : ℕ} (α μ : Fin N → ℕ)
    (D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (hD : ∀ r, 0 < α r → IsUnit (D r).det) :
    GL (Fin (sumDims fun r => α r * μ r)) ℂ where
  val := toeplitzDiagMatrix α μ D
  inv := toeplitzDiagMatrix α μ (fun r => if 0 < α r then (D r)⁻¹ else 1)
  val_inv := by
    rw [← toeplitzDiagMatrix_if_pos α μ D, toeplitzDiagMatrix_mul]
    convert toeplitzDiagMatrix_one α μ with r
    split_ifs with h0 <;> [exact Matrix.mul_nonsing_inv _ (hD r h0); exact Matrix.mul_one 1]
  inv_val := by
    rw [← toeplitzDiagMatrix_if_pos α μ D, toeplitzDiagMatrix_mul]
    convert toeplitzDiagMatrix_one α μ with r
    split_ifs with h0 <;> [exact Matrix.nonsing_inv_mul _ (hD r h0); exact Matrix.mul_one 1]

/-- Under `StrictAnti α`, `X` satisfying `IsBlockUpperToeplitz α μ` is invertible iff all `0`-th
diagonal subblocks have unit determinant, and `X⁻¹` also satisfies `IsBlockUpperToeplitz α μ`. -/
theorem isUnit_det_and_inv_mem_of_isBlockUpperToeplitz {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hX : IsBlockUpperToeplitz α μ X) :
    (IsUnit X.det ↔ ∀ r (h0 : 0 < α r), IsUnit (toeplitzDiagZero α μ X r h0).det) ∧
      (IsUnit X.det → IsBlockUpperToeplitz α μ X⁻¹) := by
  have hinv_mem : IsUnit X.det → IsBlockUpperToeplitz α μ X⁻¹ := fun hdet => by
    have hcomm := (isBlockUpperToeplitz_iff_comm_generator α μ X).mp hX
    rw [isBlockUpperToeplitz_iff_comm_generator]
    calc canonicalToeplitzGenerator α μ * X⁻¹
        = (X⁻¹ * X) * (canonicalToeplitzGenerator α μ * X⁻¹) := by
            rw [Matrix.nonsing_inv_mul X hdet, Matrix.one_mul]
      _ = X⁻¹ * (X * canonicalToeplitzGenerator α μ) * X⁻¹ := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ * (canonicalToeplitzGenerator α μ * X) * X⁻¹ := by rw [hcomm]
      _ = X⁻¹ * canonicalToeplitzGenerator α μ := by
            simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hdet, Matrix.mul_one]
  refine ⟨⟨fun hdet r h0 => ?_, fun hD => ?_⟩, hinv_mem⟩
  · have hmul := toeplitzDiagZero_mul hα hX (hinv_mem hdet) r h0
    rw [Matrix.mul_nonsing_inv X hdet, toeplitzDiagZero_one] at hmul
    exact isUnit_iff_exists_inv.mpr ⟨(toeplitzDiagZero α μ X⁻¹ r h0).det, by
      rw [← Matrix.det_mul, ← hmul, Matrix.det_one]⟩
  · let D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ := fun r =>
      if h0 : 0 < α r then toeplitzDiagZero α μ X r h0 else 1
    let gD := mkToeplitzDiagGL α μ D fun r h0 => by simp only [D, h0, ↓reduceDIte]; exact hD r h0
    let U := gD.inv * X
    have hU_mem : IsBlockUpperToeplitz α μ U := (blockUpperToeplitzSubalgebra α μ).mul_mem
      (isBlockUpperToeplitz_toeplitzDiagMatrix α μ _) hX
    have hU_diag : ∀ r (h0 : 0 < α r), toeplitzDiagZero α μ U r h0 = 1 := fun r h0 => by
      dsimp only [U, gD, mkToeplitzDiagGL, D]
      rw [toeplitzDiagZero_mul hα (isBlockUpperToeplitz_toeplitzDiagMatrix α μ _) hX,
        toeplitzDiagZero_toeplitzDiagMatrix]
      simp only [h0, ↓reduceIte, ↓reduceDIte]; exact Matrix.nonsing_inv_mul _ (hD r h0)
    have hU_nil : IsNilpotent (U - 1) := ⟨_, pow_sub_one_eq_zero_of_diag_eq_one hα hU_mem hU_diag⟩
    have hU_unit : IsUnit U := (show 1 + (U - 1) = U by abel) ▸ hU_nil.isUnit_one_add
    rw [show X = gD.val * U by dsimp only [U]; rw [← Matrix.mul_assoc, gD.val_inv, Matrix.one_mul]]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (gD.isUnit.mul hU_unit)

private theorem isUnit_det_of_gl {d : ℕ} (g : GL (Fin d) ℂ) : IsUnit g.val.det :=
  isUnit_iff_exists_inv.mpr ⟨g⁻¹.val.det, by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩

/-- The block upper-triangular Toeplitz group `𝕋^{α,μ}` inside `GL_n(ℂ)` for `StrictAnti α`. -/
def toeplitzBlockGroup {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    Subgroup (GL (Fin (sumDims fun r => α r * μ r)) ℂ) where
  carrier := {g | IsBlockUpperToeplitz α μ g.val}
  mul_mem' {g₁ g₂} h₁ h₂ := (blockUpperToeplitzSubalgebra α μ).mul_mem h₁ h₂
  one_mem' := show IsBlockUpperToeplitz α μ 1 from (blockUpperToeplitzSubalgebra α μ).one_mem
  inv_mem' {g} hg := by
    change IsBlockUpperToeplitz α μ g⁻¹.val; rw [← Matrix.inv_eq_right_inv (Units.mul_inv g)]
    exact (isUnit_det_and_inv_mem_of_isBlockUpperToeplitz hα hg).2 (isUnit_det_of_gl g)

/-- Membership in `toeplitzBlockGroup α μ hα` is `IsBlockUpperToeplitz α μ g.val`. -/
@[simp]
theorem mem_toeplitzBlockGroup_iff {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (g : GL (Fin (sumDims fun r => α r * μ r)) ℂ) :
    g ∈ toeplitzBlockGroup α μ hα ↔ IsBlockUpperToeplitz α μ g.val := by rfl

/-- Nonsingular block-diagonal subgroup `𝔻 ⊂ 𝕋^{α,μ}`. -/
def toeplitzDiagSubgroup {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    Subgroup (GL (Fin (sumDims fun r => α r * μ r)) ℂ) where
  carrier := {g | ∃ D, g.val = toeplitzDiagMatrix α μ D}
  mul_mem' := by
    rintro g₁ g₂ ⟨D₁, h₁⟩ ⟨D₂, h₂⟩
    exact ⟨fun r => D₁ r * D₂ r, by rw [Units.val_mul, h₁, h₂, toeplitzDiagMatrix_mul]⟩
  one_mem' := ⟨fun _ => 1, by simp⟩
  inv_mem' := by
    rintro g ⟨D, hD⟩
    have hD_unit : ∀ r, 0 < α r → IsUnit (D r).det := fun r h0 => by
      have hz := (isUnit_det_and_inv_mem_of_isBlockUpperToeplitz hα
        (hD ▸ isBlockUpperToeplitz_toeplitzDiagMatrix α μ D)).1.mp (isUnit_det_of_gl g) r h0
      rwa [hD, toeplitzDiagZero_toeplitzDiagMatrix] at hz
    exact ⟨fun r => if 0 < α r then (D r)⁻¹ else 1, by
      rw [show g = mkToeplitzDiagGL α μ D hD_unit from Units.ext hD]; rfl⟩

/-- Membership in `toeplitzDiagSubgroup α μ hα`. -/
@[simp]
theorem mem_toeplitzDiagSubgroup_iff {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (g : GL (Fin (sumDims fun r => α r * μ r)) ℂ) :
    g ∈ toeplitzDiagSubgroup α μ hα ↔ ∃ D, g.val = toeplitzDiagMatrix α μ D := by rfl

/-- Unipotent subgroup `𝕌 ⊂ 𝕋^{α,μ}` of matrices with `A_0^{rr} = 1`. -/
def toeplitzUnipotentSubgroup {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    Subgroup (GL (Fin (sumDims fun r => α r * μ r)) ℂ) where
  carrier := {g | IsBlockUpperToeplitz α μ g.val ∧
    ∀ r (h0 : 0 < α r), toeplitzDiagZero α μ g.val r h0 = 1}
  mul_mem' {g₁ g₂} h₁ h₂ :=
    ⟨(blockUpperToeplitzSubalgebra α μ).mul_mem h₁.1 h₂.1, fun r h0 => by
      rw [Units.val_mul, toeplitzDiagZero_mul hα h₁.1 h₂.1, h₁.2 r h0, h₂.2 r h0, mul_one]⟩
  one_mem' := ⟨show IsBlockUpperToeplitz α μ 1 from (blockUpperToeplitzSubalgebra α μ).one_mem,
    fun r h0 => toeplitzDiagZero_one α μ r h0⟩
  inv_mem' {g} hg := by
    have hinv_mem : g⁻¹ ∈ toeplitzBlockGroup α μ hα := (toeplitzBlockGroup α μ hα).inv_mem hg.1
    refine ⟨hinv_mem, fun r h0 => ?_⟩
    have hmul := toeplitzDiagZero_mul hα hg.1 hinv_mem r h0
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, toeplitzDiagZero_one,
      hg.2 r h0, Matrix.one_mul] at hmul; exact hmul.symm

/-- Membership in `toeplitzUnipotentSubgroup α μ hα`. -/
@[simp]
theorem mem_toeplitzUnipotentSubgroup_iff {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (g : GL (Fin (sumDims fun r => α r * μ r)) ℂ) :
    g ∈ toeplitzUnipotentSubgroup α μ hα ↔
      IsBlockUpperToeplitz α μ g.val ∧
        ∀ r (h0 : 0 < α r), toeplitzDiagZero α μ g.val r h0 = 1 := by rfl

/-- `𝔻` is contained in `𝕋^{α,μ}`. -/
theorem toeplitzDiagSubgroup_le {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    toeplitzDiagSubgroup α μ hα ≤ toeplitzBlockGroup α μ hα := by
  rintro g ⟨D, hD⟩; rw [mem_toeplitzBlockGroup_iff, hD]
  exact isBlockUpperToeplitz_toeplitzDiagMatrix α μ D

/-- `𝕌` is contained in `𝕋^{α,μ}`. -/
theorem toeplitzUnipotentSubgroup_le {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    toeplitzUnipotentSubgroup α μ hα ≤ toeplitzBlockGroup α μ hα := fun _ hg => hg.1

/-- Every element of `𝕌` is unipotent (`(u - 1)` is nilpotent). -/
theorem isNilpotent_sub_one_of_mem_toeplitzUnipotentSubgroup {N : ℕ} {α μ : Fin N → ℕ}
    (hα : StrictAnti α) {u : GL (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hu : u ∈ toeplitzUnipotentSubgroup α μ hα) : IsNilpotent (u.val - 1) :=
  ⟨_, pow_sub_one_eq_zero_of_diag_eq_one hα hu.1 hu.2⟩

/-- Conjugation by any element of `𝕋^{α,μ}` preserves `𝕌`. -/
theorem conj_mem_toeplitzUnipotentSubgroup {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {x u : GL (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hx : x ∈ toeplitzBlockGroup α μ hα) (hu : u ∈ toeplitzUnipotentSubgroup α μ hα) :
    x * u * x⁻¹ ∈ toeplitzUnipotentSubgroup α μ hα := by
  have hxinv := (toeplitzBlockGroup α μ hα).inv_mem hx
  have hxu := (toeplitzBlockGroup α μ hα).mul_mem hx hu.1
  refine ⟨(toeplitzBlockGroup α μ hα).mul_mem hxu hxinv, fun r h0 => ?_⟩
  rw [Units.val_mul, toeplitzDiagZero_mul hα hxu hxinv, Units.val_mul,
    toeplitzDiagZero_mul hα hx hu.1, hu.2 r h0, Matrix.mul_one, ← toeplitzDiagZero_mul hα hx hxinv,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, toeplitzDiagZero_one]

/-- `𝕌` viewed as a subgroup of `𝕋^{α,μ}` is normal. -/
theorem toeplitzUnipotentSubgroup_normal {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    ((toeplitzUnipotentSubgroup α μ hα).subgroupOf (toeplitzBlockGroup α μ hα)).Normal :=
  ⟨fun _ hu x => conj_mem_toeplitzUnipotentSubgroup hα x.2 hu⟩

/-- Conjugation action of `𝔻` on `𝕌` (`d ↦ (u ↦ d * u * d⁻¹)`). -/
def toeplitzConjAction {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    toeplitzDiagSubgroup α μ hα →* MulAut (toeplitzUnipotentSubgroup α μ hα) where
  toFun d :=
    { toFun := fun u => ⟨d.1 * u.1 * d.1⁻¹,
        conj_mem_toeplitzUnipotentSubgroup hα (toeplitzDiagSubgroup_le α μ hα d.2) u.2⟩
      invFun := fun u => ⟨d.1⁻¹ * u.1 * d.1, by
        simpa using conj_mem_toeplitzUnipotentSubgroup hα
          (toeplitzDiagSubgroup_le α μ hα ((toeplitzDiagSubgroup α μ hα).inv_mem d.2)) u.2⟩
      left_inv := fun _ => Subtype.ext (by group)
      right_inv := fun _ => Subtype.ext (by group)
      map_mul' := fun _ _ => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := MulEquiv.ext fun _ => Subtype.ext (by simp)
  map_mul' d₁ d₂ := MulEquiv.ext fun u => Subtype.ext (by
    change (d₁.1 * d₂.1) * u.1 * (d₁.1 * d₂.1)⁻¹ = d₁.1 * (d₂.1 * u.1 * d₂.1⁻¹) * d₁.1⁻¹; group)

/-- Diagonal-projection group homomorphism `𝕋^{α,μ} →* 𝔻`. -/
noncomputable def toeplitzDiagProj {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    toeplitzBlockGroup α μ hα →* toeplitzDiagSubgroup α μ hα where
  toFun x :=
    let D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ := fun r =>
      if h0 : 0 < α r then toeplitzDiagZero α μ x.1.val r h0 else 1
    have hD : ∀ r, 0 < α r → IsUnit (D r).det := fun r h0 => by
      dsimp only [D]; simp only [h0, ↓reduceDIte]
      exact (isUnit_det_and_inv_mem_of_isBlockUpperToeplitz hα x.2).1.mp (isUnit_det_of_gl x.1) r h0
    ⟨mkToeplitzDiagGL α μ D hD, ⟨D, rfl⟩⟩
  map_one' := Subtype.ext <| Units.ext <| by
    simp only [Subgroup.coe_one, Units.val_one]; dsimp only [mkToeplitzDiagGL]
    convert toeplitzDiagMatrix_one α μ with r
    split_ifs with h0 <;> [exact toeplitzDiagZero_one α μ r h0; rfl]
  map_mul' x y := Subtype.ext <| Units.ext <| by
    simp only [Subgroup.coe_mul, Units.val_mul]; dsimp only [mkToeplitzDiagGL]
    rw [toeplitzDiagMatrix_mul]; congr 1; funext r; split_ifs with h0
    · exact toeplitzDiagZero_mul hα x.2 y.2 r h0
    · exact (Matrix.mul_one 1).symm

private theorem val_toeplitzDiagProj {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (x : toeplitzBlockGroup α μ hα) :
    (toeplitzDiagProj α μ hα x).1.val = toeplitzDiagMatrix α μ (fun r =>
      if h0 : 0 < α r then toeplitzDiagZero α μ x.1.val r h0 else 1) := by rfl

/-- Proposition 2.2: `𝕋^{α,μ} ≃* 𝕌 ⋊ 𝔻` under `StrictAnti α`. -/
noncomputable def toeplitzSemidirectProductEquiv {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    toeplitzUnipotentSubgroup α μ hα ⋊[toeplitzConjAction α μ hα]
      toeplitzDiagSubgroup α μ hα ≃* toeplitzBlockGroup α μ hα where
  toFun p := ⟨p.left.1 * p.right.1, (toeplitzBlockGroup α μ hα).mul_mem
    (toeplitzUnipotentSubgroup_le α μ hα p.left.2) (toeplitzDiagSubgroup_le α μ hα p.right.2)⟩
  invFun x :=
    let d := toeplitzDiagProj α μ hα x
    ⟨⟨x.1 * d.1⁻¹, by
      have hd_mem := toeplitzDiagSubgroup_le α μ hα ((toeplitzDiagSubgroup α μ hα).inv_mem d.2)
      refine ⟨(toeplitzBlockGroup α μ hα).mul_mem x.2 hd_mem, fun r h0 => ?_⟩
      have hmul_d := toeplitzDiagZero_mul hα (toeplitzDiagSubgroup_le α μ hα d.2) hd_mem r h0
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, toeplitzDiagZero_one,
        show toeplitzDiagZero α μ d.1.val r h0 = toeplitzDiagZero α μ x.1.val r h0 by
          dsimp only [d]; rw [val_toeplitzDiagProj, toeplitzDiagZero_toeplitzDiagMatrix]
          simp only [h0, ↓reduceDIte]] at hmul_d
      rw [Units.val_mul, toeplitzDiagZero_mul hα x.2 hd_mem]; exact hmul_d.symm⟩, d⟩
  left_inv p := by
    have hproj_u : toeplitzDiagProj α μ hα
        ⟨p.left.1, toeplitzUnipotentSubgroup_le α μ hα p.left.2⟩ = 1 :=
      Subtype.ext <| Units.ext <| by
        rw [val_toeplitzDiagProj, Subgroup.coe_one, Units.val_one, ← toeplitzDiagMatrix_one α μ]
        congr 1; funext r; split_ifs with h0 <;> [exact p.left.2.2 r h0; rfl]
    have hproj_d : toeplitzDiagProj α μ hα
        ⟨p.right.1, toeplitzDiagSubgroup_le α μ hα p.right.2⟩ = p.right := by
      rcases p.right with ⟨g, D, hD⟩; apply Subtype.ext; apply Units.ext
      rw [val_toeplitzDiagProj, hD, ← toeplitzDiagMatrix_if_pos α μ D]
      congr 1; funext r; by_cases h0 : 0 < α r <;> simp [h0]
    have hm : toeplitzDiagProj α μ hα
        ⟨p.left.1 * p.right.1, (toeplitzBlockGroup α μ hα).mul_mem
          (toeplitzUnipotentSubgroup_le α μ hα p.left.2)
          (toeplitzDiagSubgroup_le α μ hα p.right.2)⟩ = p.right := by
      simpa [hproj_u, hproj_d] using (toeplitzDiagProj α μ hα).map_mul
        ⟨p.left.1, toeplitzUnipotentSubgroup_le α μ hα p.left.2⟩
        ⟨p.right.1, toeplitzDiagSubgroup_le α μ hα p.right.2⟩
    refine SemidirectProduct.ext (Subtype.ext ?_) hm
    dsimp only; rw [congrArg Subtype.val hm]; group
  right_inv x := Subtype.ext (by simp)
  map_mul' p₁ p₂ := Subtype.ext (by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul]
    change p₁.left.1 * (p₁.right.1 * p₂.left.1 * p₁.right.1⁻¹) * (p₁.right.1 * p₂.right.1) = _
    group)

end Papers.arxiv_2512_14871
