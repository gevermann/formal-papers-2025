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

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2512_14871.ToeplitzDefs

/-!
# Unipotent Block-Toeplitz Generators and Catalan Identities (Examples 2.3 and 2.4)

Proves that `𝒲` (`(2.8)`, Example 2.3) and `H_{p,t,k}(F)` (`(2.9)`, Example 2.4) lie in
`IsBlockUpperToeplitz α μ` and solve `ℱ Xᵀ ℱ ℬ X = ℬ` (`(3.2)`), proves the converse block-diagonal
unitriangular characterization (Lemma 3.3), proves the Catalan convolution identity, and verifies
`(2.10)` for `arXiv:2512.14871v1` (see `README.md` `## Formalization Notes` for repaired
signs/parities and `(2.10)`).
-/

public section
open Matrix
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

/-! ### 1. Constant-diagonal alternating forms and Toeplitz flip algebra -/

/-- Constant-diagonal alternating form coefficients `(B_0^r, 0, ..., 0)` for `ℬ`. -/
def constAltFormCoeffs {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (r : Fin N) (j : Fin (α r)) :
    Matrix (Fin (μ r)) (Fin (μ r)) ℂ := if (j : ℕ) = 0 then B₀ r else 0
/-- Definitional unfolding of `constAltFormCoeffs`. -/
theorem constAltFormCoeffs_def {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (r : Fin N) (j : Fin (α r)) :
    constAltFormCoeffs α μ B₀ r j = if (j : ℕ) = 0 then B₀ r else 0 := by rfl
/-- The `0`-th coefficient of `constAltFormCoeffs` is `B₀ r`. -/
@[simp] theorem constAltFormCoeffs_zero {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (r : Fin N) (h0 : 0 < α r) :
    constAltFormCoeffs α μ B₀ r ⟨0, h0⟩ = B₀ r := by simp [constAltFormCoeffs_def]
/-- Constant-diagonal form coefficients satisfy `AltFormCoeffs` when each `α r > 0`, `B₀ r` is
nonsingular, and `(B₀ r)ᵀ = (-1)^{α_r - 1} B₀ r`. -/
theorem altFormCoeffs_constAltFormCoeffs {N : ℕ} {α μ : Fin N → ℕ}
    {B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ} (hα : ∀ r, 0 < α r)
    (hdet : ∀ r, IsUnit (B₀ r).det) (hB₀ : ∀ r, (B₀ r)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B₀ r) :
    AltFormCoeffs α μ (constAltFormCoeffs α μ B₀) := by
  rw [altFormCoeffs_def]; refine ⟨hα, fun r _ => by simpa using hdet r, fun r j => ?_⟩
  rw [constAltFormCoeffs_def]; split_ifs with hj <;> [(rw [hj, Nat.sub_zero]; exact hB₀ r); simp]
private theorem hBlockMatrix_congr {α₁ α₂ m₁ m₂ : ℕ}
    {A B : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) ℂ} (h : ∀ a b, A a b = B a b) :
    hBlockMatrix A = hBlockMatrix B := congrArg hBlockMatrix (funext fun a => funext fun b => h a b)
private theorem blockMatrixFin_congr {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℕ} {d₂ : Fin N₂ → ℕ}
    {A B : ∀ r s, Matrix (Fin (d₁ r)) (Fin (d₂ s)) ℂ} (h : ∀ r s, A r s = B r s) :
    blockMatrixFin A = blockMatrixFin B :=
  congrArg blockMatrixFin (funext fun r => funext fun s => h r s)
private theorem neg_one_pow_mul_eq_one {a b : ℕ} (h : (a + b) % 2 = 0 := by omega) :
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = 1 := by
  rw [← pow_add, show a + b = 2 * ((a + b) / 2) by omega, pow_mul, neg_one_sq, one_pow]
private theorem neg_one_pow_eq {a b : ℕ} (h : (a + b) % 2 = 0 := by omega) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  calc (-1 : ℂ) ^ a = ((-1 : ℂ) ^ a * (-1 : ℂ) ^ b) * (-1 : ℂ) ^ b := by
        rw [mul_assoc, neg_one_pow_mul_eq_one, mul_one]
    _ = (-1 : ℂ) ^ b := by rw [neg_one_pow_mul_eq_one h, one_mul]
private theorem transpose_nonsing_inv_of_sign {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ} {s : ℕ}
    (hdet : IsUnit B.det) (hB : Bᵀ = ((-1 : ℂ) ^ s) • B) : (B⁻¹)ᵀ = ((-1 : ℂ) ^ s) • B⁻¹ := by
  have hBB : B * B⁻¹ = 1 := mul_nonsing_inv B hdet
  have h1 : (((-1 : ℂ) ^ s) • (B⁻¹)ᵀ) * B = 1 := by
    have ht := congrArg Matrix.transpose hBB
    rwa [transpose_mul, transpose_one, hB, mul_smul_comm, ← smul_mul_assoc] at ht
  have h2 : ((-1 : ℂ) ^ s) • (B⁻¹)ᵀ = B⁻¹ := by
    rw [← Matrix.mul_one (((-1 : ℂ) ^ s) • (B⁻¹)ᵀ), ← hBB, ← Matrix.mul_assoc, h1, one_mul]
  calc (B⁻¹)ᵀ = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) • (B⁻¹)ᵀ := by rw [neg_one_pow_mul_eq_one, one_smul]
    _ = ((-1 : ℂ) ^ s) • B⁻¹ := by rw [mul_smul, h2]
private def altDiagBlock (α m : ℕ) (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (α * m)) (Fin (α * m)) ℂ :=
  hBlockMatrix fun j k => if j = k then ((-1 : ℂ) ^ (j : ℕ)) • B else 0
private theorem altUpperToeplitz_constAltFormCoeffs {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (r : Fin N) :
    altUpperToeplitz (constAltFormCoeffs α μ B₀ r) = altDiagBlock (α r) (μ r) (B₀ r) := by
  rw [altUpperToeplitz_def, altDiagBlock]; refine hBlockMatrix_congr fun j k => ?_
  by_cases hjk : j = k <;> [(subst hjk; simp [constAltFormCoeffs_def]); skip]
  have : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h); simp only [hjk, ↓reduceIte]
  split_ifs with hle <;> [simp [constAltFormCoeffs_def, show (k : ℕ) - j ≠ 0 by omega]; rfl]
private theorem hBlockMatrix_mul_altDiagBlock {α₁ α₂ m₁ m₂ : ℕ}
    (A : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ) :
    hBlockMatrix A * altDiagBlock α₂ m₂ B =
      hBlockMatrix fun a b => ((-1 : ℂ) ^ (b : ℕ)) • (A a b * B) := by
  rw [altDiagBlock, hBlockMatrix_mul]; refine hBlockMatrix_congr fun a b => ?_
  rw [Finset.sum_eq_single b] <;> [simp; (intro u _ hub; simp [hub]); simp]
private theorem altUpperToeplitz_injective {α mr ms : ℕ} :
    Function.Injective (altUpperToeplitz (α := α) (mr := mr) (ms := ms) (R := ℂ)) := by
  intro Q₁ Q₂ h; rw [altUpperToeplitz_def, altUpperToeplitz_def] at h; ext d x y
  simpa using congr_fun (congr_fun (hBlockMatrix_ext h ⟨0, Nat.zero_lt_of_lt d.2⟩ d) x) y
private theorem blockAntiDiagId_mul_hBlockMatrix_transpose_mul {α₁ α₂ m₁ m₂ : ℕ}
    (A : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) ℂ) :
    blockAntiDiagId α₂ m₂ * (hBlockMatrix A)ᵀ * blockAntiDiagId α₁ m₁ =
      hBlockMatrix fun j k => (A k.rev j.rev)ᵀ := by
  rw [blockAntiDiagId_def, blockAntiDiagId_def, hBlockMatrix_transpose, hBlockMatrix_mul,
    hBlockMatrix_mul]; refine hBlockMatrix_congr fun j k => ?_
  rw [Finset.sum_eq_single k.rev] <;> [skip; (intro b _ hb; simp [show b.rev ≠ k from
    fun h => hb (by rw [← h, Fin.rev_rev])]); simp]
  simp only [Fin.rev_rev, ↓reduceIte, Matrix.mul_one]
  rw [Finset.sum_eq_single j.rev] <;> [simp; (intro b _ hb; simp [hb.symm]); simp]
private theorem blockAntiDiagId_mul_self (α m : ℕ) :
    blockAntiDiagId α m (R := ℂ) * blockAntiDiagId α m (R := ℂ) = 1 := by
  rw [blockAntiDiagId_def, hBlockMatrix_mul, ← hBlockMatrix_one]
  refine hBlockMatrix_congr fun j _ => ?_
  rw [Finset.sum_eq_single j.rev] <;> [simp [Fin.rev_rev]; (intro b _ hb; simp [hb.symm]); simp]
private theorem blockAntiDiagId_mul_cancel_left (α m n : ℕ) (X : Matrix (Fin (α * m)) (Fin n) ℂ) :
    blockAntiDiagId α m (R := ℂ) * (blockAntiDiagId α m (R := ℂ) * X) = X := by
  rw [← Matrix.mul_assoc, blockAntiDiagId_mul_self, Matrix.one_mul]
private theorem blockAntiDiagId_transpose (α m : ℕ) :
    (blockAntiDiagId α m (R := ℂ))ᵀ = blockAntiDiagId α m (R := ℂ) := by
  rw [blockAntiDiagId_def, hBlockMatrix_transpose]; refine hBlockMatrix_congr fun j l => ?_
  by_cases h : l.rev = j <;> [simp [h, show j.rev = l by rw [← h, Fin.rev_rev]];
    simp [h, show j.rev ≠ l from fun h2 => h (by rw [← h2, Fin.rev_rev])]]
private theorem blockAntiDiagId_mul_upperToeplitz_transpose_mul {α mr ms : ℕ}
    (V : Fin α → Matrix (Fin mr) (Fin ms) ℂ) :
    blockAntiDiagId α ms * (upperToeplitz V)ᵀ * blockAntiDiagId α mr =
      upperToeplitz fun d => (V d)ᵀ := by
  rw [upperToeplitz_def, blockAntiDiagId_mul_hBlockMatrix_transpose_mul, upperToeplitz_def]
  refine hBlockMatrix_congr fun j k => ?_; have := Fin.val_rev j; have := Fin.val_rev k
  by_cases hjk : (j : ℕ) ≤ k
  · simp only [hjk, show (k.rev : ℕ) ≤ j.rev by omega, ↓reduceDIte]
    exact congrArg Matrix.transpose (congrArg V (Fin.ext (by dsimp; omega)))
  · simp only [hjk, show ¬ ((k.rev : ℕ) ≤ j.rev) by omega, ↓reduceDIte, transpose_zero]
private theorem upperToeplitz_cong_altDiag {α m : ℕ} (B₀r : Matrix (Fin m) (Fin m) ℂ)
    (V : Fin α → Matrix (Fin m) (Fin m) ℂ) :
    blockAntiDiagId α m * (upperToeplitz V)ᵀ * blockAntiDiagId α m * altDiagBlock α m B₀r *
      upperToeplitz V = altUpperToeplitz fun d : Fin α => ∑ k : Fin ((d : ℕ) + 1),
        ((-1 : ℂ) ^ (k : ℕ)) • ((V ⟨k, by omega⟩)ᵀ * B₀r * V ⟨d - k, by omega⟩) := by
  rw [blockAntiDiagId_mul_upperToeplitz_transpose_mul, upperToeplitz_def,
    hBlockMatrix_mul_altDiagBlock, upperToeplitz_def, hBlockMatrix_mul, altUpperToeplitz_def]
  refine hBlockMatrix_congr fun a c => ?_; split_ifs with hac
  · dsimp only; rw [Finset.smul_sum]
    let S := Finset.univ.filter fun b : Fin α => (a : ℕ) ≤ b ∧ (b : ℕ) ≤ c
    rw [← Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by
      rw [Finset.mem_filter] at hb; by_cases hab : (a : ℕ) ≤ b <;>
        [simp [hab, show ¬ ((b : ℕ) ≤ c) from fun h => hb ⟨Finset.mem_univ _, hab, h⟩]; simp [hab]]]
    symm; refine Finset.sum_bij (fun (k : Fin ((c : ℕ) - a + 1)) _ => (⟨a + k, by omega⟩ : Fin α))
      (fun _ _ => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ hk => by ext; have := Fin.mk.inj hk; omega) (fun b hb => by
        rcases (Finset.mem_filter.mp hb).2 with ⟨hab, hbc⟩
        exact ⟨⟨b - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩) fun k _ => ?_
    dsimp only; simp only [show (a : ℕ) ≤ a + k by omega, show (a : ℕ) + k ≤ c by omega,
      ↓reduceDIte, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, ← pow_add]
    rw [show (⟨(a : ℕ) + k - a, by omega⟩ : Fin α) = ⟨k, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨(c : ℕ) - (a + k), by omega⟩ : Fin α) = ⟨c - a - k, by omega⟩ from
        Fin.ext (by dsimp; omega)]
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : (a : ℕ) ≤ b <;> [simp [hab, show ¬ ((b : ℕ) ≤ c) by omega]; simp [hab]]

/-! ### 2. Example 2.3: Diagonal unitriangular Toeplitz solutions -/

/-- Any block-diagonal matrix of square upper-triangular Toeplitz matrices lies in
`IsBlockUpperToeplitz α μ`. -/
theorem isBlockUpperToeplitz_blockDiagFin_upperToeplitz {N : ℕ} (α μ : Fin N → ℕ)
    (V : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    IsBlockUpperToeplitz α μ (blockDiagFin fun r => upperToeplitz (V r)) := by
  rw [isBlockUpperToeplitz_def]
  refine ⟨fun r s i => if h : r = s then h ▸ V r ⟨i, by omega⟩ else 0, ?_⟩
  rw [blockDiagFin_eq_blockMatrixFin]; refine blockMatrixFin_congr fun r s => ?_; split_ifs with h
  · subst h; simp only [↓reduceDIte]; exact (rectUpperToeplitz_self (V r)).symm
  · rw [rectUpperToeplitz_def, ← hBlockMatrix_zero]
    refine hBlockMatrix_congr fun _ _ => ?_; simp only [h, ↓reduceDIte]; split_ifs <;> rfl
/-- The diagonal unitriangular Toeplitz generator `𝒲` (`(2.8)`) lies in `IsBlockUpperToeplitz`. -/
theorem isBlockUpperToeplitz_toeplitzUnipotentAsZ {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    IsBlockUpperToeplitz α μ (toeplitzUnipotentAsZ α μ B₀ Z) := by
  rw [toeplitzUnipotentAsZ_def]; exact isBlockUpperToeplitz_blockDiagFin_upperToeplitz α μ _
/-- Each diagonal Toeplitz block `(r, r)` of `toeplitzUnipotentAsZ` has identity `0`-th block. -/
theorem toeplitzUnipotentAsZ_diag_zero {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (r : Fin N) (j : Fin (α r)) (x y : Fin (μ r)) :
    toeplitzUnipotentAsZ α μ B₀ Z
      (blockFinEquiv (fun s => α s * μ s) ⟨r, mulFinEquiv (α r) (μ r) (j, x)⟩)
      (blockFinEquiv (fun s => α s * μ s) ⟨r, mulFinEquiv (α r) (μ r) (j, y)⟩) =
      (1 : Matrix (Fin (μ r)) (Fin (μ r)) ℂ) x y := by simp [toeplitzUnipotentAsZ_def]
private def extendZero {α m : ℕ} (V : Fin α → Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℂ := if hk : k < α then V ⟨k, hk⟩ else 0
private theorem sum_fin_succ_first_last {M : Type*} [AddCommMonoid M] (j : ℕ) (g : ℕ → M) :
    (∑ k : Fin (j + 2), g k) = g 0 + (∑ k ∈ Finset.Icc 1 j, g k) + g (j + 1) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_last, Fin.val_zero, Fin.val_castSucc, Fin.val_succ]; congr 2
  refine Finset.sum_bij (fun (k : Fin j) _ => (k : ℕ) + 1)
    (fun _ _ => by rw [Finset.mem_Icc]; omega) (fun _ _ _ _ h => Fin.ext (by omega))
    (fun k hk => ?_) (fun _ _ => rfl)
  rw [Finset.mem_Icc] at hk; exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
private theorem midSum_transpose {m αr : ℕ} (hαr : 0 < αr) (B₀r : Matrix (Fin m) (Fin m) ℂ)
    (hB₀r : B₀rᵀ = ((-1 : ℂ) ^ (αr - 1)) • B₀r) (W : ℕ → Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    (∑ k ∈ Finset.Icc 1 j, ((-1 : ℂ) ^ k) • (W k)ᵀ * B₀r * W (j + 1 - k))ᵀ =
      ((-1 : ℂ) ^ (αr + j)) •
        ∑ k ∈ Finset.Icc 1 j, ((-1 : ℂ) ^ k) • (W k)ᵀ * B₀r * W (j + 1 - k) := by
  rw [transpose_sum, Finset.smul_sum]; symm
  refine Finset.sum_bij (fun k _ => j + 1 - k) (fun _ hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ hk₁ _ hk₂ _ => by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact ⟨j + 1 - k, Finset.mem_Icc.mpr (by omega),
      by omega⟩) fun k hk => ?_
  rw [Finset.mem_Icc] at hk; simp only [transpose_mul, transpose_smul, transpose_transpose, hB₀r,
    show j + 1 - (j + 1 - k) = k by omega, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc,
    smul_smul]; congr 1; rw [← pow_add, ← pow_add]; exact neg_one_pow_eq (by omega)
private theorem blockDiag_upperToeplitz_solves_iff {N : ℕ} {α μ : Fin N → ℕ}
    {B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ}
    {V : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ}
    (hV0 : ∀ r (h0 : 0 < α r), V r ⟨0, h0⟩ = 1) :
    altFlipMatrix α μ * (blockDiagFin fun r => upperToeplitz (V r))ᵀ * altFlipMatrix α μ *
      altFormMatrix (constAltFormCoeffs α μ B₀) * (blockDiagFin fun r => upperToeplitz (V r)) =
      altFormMatrix (constAltFormCoeffs α μ B₀) ↔ ∀ (r : Fin N) (j : ℕ) (hd : j + 1 < α r),
        B₀ r * V r ⟨j + 1, hd⟩ + (∑ k ∈ Finset.Icc 1 j,
          ((-1 : ℂ) ^ k) • (extendZero (V r) k)ᵀ * B₀ r * extendZero (V r) (j + 1 - k)) +
          ((-1 : ℂ) ^ (j + 1)) • (V r ⟨j + 1, hd⟩)ᵀ * B₀ r = 0 := by
  rw [altFormMatrix_def, altFlipMatrix_def, blockDiagFin_transpose, blockDiagFin_mul,
    blockDiagFin_mul, blockDiagFin_mul, blockDiagFin_mul,
    show (blockDiagFin _ = blockDiagFin _) ↔ ∀ r, _ = _ from ⟨fun h r => by
      rw [blockDiagFin_eq_blockMatrixFin, blockDiagFin_eq_blockMatrixFin] at h
      simpa using blockMatrixFin_ext h r r, fun h => congrArg blockDiagFin (funext h)⟩]
  refine forall_congr' fun r => ?_
  conv_lhs => arg 1; arg 1; arg 2; rw [altUpperToeplitz_constAltFormCoeffs]
  rw [upperToeplitz_cong_altDiag (B₀ r) (V r), altUpperToeplitz_injective.eq_iff, funext_iff]
  have hstep : ∀ (j : ℕ) (hd : j + 1 < α r), (∑ k : Fin (j + 2), ((-1 : ℂ) ^ (k : ℕ)) •
        ((V r ⟨k, by omega⟩)ᵀ * B₀ r * V r ⟨j + 1 - k, by omega⟩)) =
      B₀ r * V r ⟨j + 1, hd⟩ + (∑ k ∈ Finset.Icc 1 j,
        ((-1 : ℂ) ^ k) • (extendZero (V r) k)ᵀ * B₀ r * extendZero (V r) (j + 1 - k)) +
        ((-1 : ℂ) ^ (j + 1)) • (V r ⟨j + 1, hd⟩)ᵀ * B₀ r := fun j hd => by
    have h0 : 0 < α r := by omega
    trans (∑ k : Fin (j + 2),
      ((-1 : ℂ) ^ (k : ℕ)) • (extendZero (V r) k)ᵀ * B₀ r * extendZero (V r) (j + 1 - k))
    · exact Finset.sum_congr rfl fun k _ => by
        simp only [extendZero, show (k : ℕ) < α r by omega, show j + 1 - (k : ℕ) < α r by omega,
          ↓reduceDIte, smul_mul_assoc, Matrix.mul_assoc]
    · rw [sum_fin_succ_first_last j
        (fun k => ((-1 : ℂ) ^ k) • (extendZero (V r) k)ᵀ * B₀ r * extendZero (V r) (j + 1 - k))]
      simp [extendZero, h0, hd, hV0 r h0]
  refine ⟨fun h j hd => ?_, fun h ⟨d, hd⟩ => ?_⟩
  · simpa [hstep j hd, constAltFormCoeffs_def] using h ⟨j + 1, hd⟩
  · cases d with
    | zero => simp [constAltFormCoeffs_def, hV0 r hd]
    | succ j => simp only [constAltFormCoeffs_def, Nat.succ_ne_zero, ↓reduceIte]
                exact (hstep j hd).trans (h j hd)
/-- Example 2.3 (`\label{asZ}`, `(2.8)`): for nonsingular `B₀ r` with
`(B₀ r)ᵀ = (-1)^{α_r - 1} B₀ r` and `(Z r j)ᵀ = (-1)^{α_r + j} Z r j` (`j ≥ 1`), the diagonal
unitriangular Toeplitz matrix `𝒲 = toeplitzUnipotentAsZ α μ B₀ Z` solves `ℱ 𝒲ᵀ ℱ ℬ 𝒲 = ℬ`. -/
theorem toeplitzUnipotentAsZ_solves_altForm {N : ℕ} {α μ : Fin N → ℕ}
    {B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ}
    {Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ} (hα : ∀ r, 0 < α r)
    (hdet : ∀ r, IsUnit (B₀ r).det) (hB₀ : ∀ r, (B₀ r)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B₀ r)
    (hZ : ∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) → (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) :
    altFlipMatrix α μ * (toeplitzUnipotentAsZ α μ B₀ Z)ᵀ * altFlipMatrix α μ *
      altFormMatrix (constAltFormCoeffs α μ B₀) * toeplitzUnipotentAsZ α μ B₀ Z =
      altFormMatrix (constAltFormCoeffs α μ B₀) := by
  rw [toeplitzUnipotentAsZ_def]
  refine (blockDiag_upperToeplitz_solves_iff fun r _ => toeplitzUnipotentWSeq_zero _ _ _ _).mpr ?_
  intro r j hd; let W := toeplitzUnipotentWSeq (α r) (μ r) (B₀ r) (extendZero (Z r))
  let Smid := ∑ k ∈ Finset.Icc 1 j, ((-1 : ℂ) ^ k) • (W k)ᵀ * B₀ r * W (j + 1 - k)
  have hV'W : (∑ k ∈ Finset.Icc 1 j, ((-1 : ℂ) ^ k) •
      (extendZero (fun i : Fin (α r) => W i) k)ᵀ * B₀ r *
        extendZero (fun i : Fin (α r) => W i) (j + 1 - k)) = Smid :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_Icc] at hk
      simp only [extendZero, show k < α r by omega, show j + 1 - k < α r by omega, ↓reduceDIte]
  dsimp only
  rw [show (fun k => if hk : k < α r then Z r ⟨k, hk⟩ else 0) = extendZero (Z r) from rfl, hV'W]
  have hBW : B₀ r * W (j + 1) = Z r ⟨j + 1, hd⟩ - (1 / 2 : ℂ) • Smid := by
    have hsucc := toeplitzUnipotentWSeq_succ (α r) (μ r) (B₀ r) (extendZero (Z r)) j
    simp only [hd, ↓reduceIte, ↓reduceDIte, extendZero] at hsucc; dsimp only [W, Smid]
    rw [hsucc, ← Matrix.mul_assoc, mul_nonsing_inv _ (hdet r), Matrix.one_mul]
  have ht := congrArg (fun M => ((-1 : ℂ) ^ (α r + j)) • Mᵀ) hBW
  rw [transpose_mul, hB₀ r, Matrix.mul_smul, smul_smul, ← pow_add,
    neg_one_pow_eq (b := j + 1) (by have := hα r; omega), transpose_sub, transpose_smul,
    hZ r ⟨j + 1, hd⟩ (Nat.le_add_left 1 j), midSum_transpose (hα r) (B₀ r) (hB₀ r) W j, smul_sub,
    smul_smul, smul_comm ((-1 : ℂ) ^ (α r + j)) (1 / 2 : ℂ), smul_smul, smul_smul,
    show (-1 : ℂ) ^ (α r + j) * (-1 : ℂ) ^ (α r + (j + 1)) = -1 by
      rw [← pow_add, neg_one_pow_eq (b := 1) (by omega), pow_one],
    neg_one_smul, mul_assoc (1 / 2 : ℂ), neg_one_pow_mul_eq_one, mul_one, ← smul_mul_assoc] at ht
  change B₀ r * W (j + 1) + Smid + ((-1 : ℂ) ^ (j + 1)) • (W (j + 1))ᵀ * B₀ r = 0
  rw [hBW, ht]; module
/-- Converse to Example 2.3 (used in Lemma 3.3): every block-diagonal unitriangular Toeplitz
solution `W` equals `toeplitzUnipotentAsZ α μ B₀ Z` for
`Z r j = 1/2 (B₀ r * V r j - (-1)^j (V r j)ᵀ * B₀ r)` with `(Z r j)ᵀ = (-1)^{α_r + j} Z r j`. -/
theorem eq_toeplitzUnipotentAsZ_of_blockDiag_unitriangular {N : ℕ} {α μ : Fin N → ℕ}
    {B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ}
    {V : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ}
    {W : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hα : ∀ r, 0 < α r) (hdet : ∀ r, IsUnit (B₀ r).det)
    (hB₀ : ∀ r, (B₀ r)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B₀ r)
    (hW : W = blockDiagFin fun r => upperToeplitz (V r))
    (hV0 : ∀ r (h0 : 0 < α r), V r ⟨0, h0⟩ = 1)
    (hsol : altFlipMatrix α μ * Wᵀ * altFlipMatrix α μ *
      altFormMatrix (constAltFormCoeffs α μ B₀) * W = altFormMatrix (constAltFormCoeffs α μ B₀)) :
    let Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ := fun r j =>
      (1 / 2 : ℂ) • (B₀ r * V r j - ((-1 : ℂ) ^ (j : ℕ)) • (V r j)ᵀ * B₀ r)
    (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) → (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) ∧
      W = toeplitzUnipotentAsZ α μ B₀ Z := by
  intro Z; refine ⟨fun r j _ => ?_, ?_⟩
  · have := hα r; dsimp only [Z]
    rw [transpose_smul, transpose_sub, transpose_mul, transpose_mul, transpose_smul,
      transpose_transpose, hB₀ r, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_comm ((-1 : ℂ) ^ (α r + (j : ℕ))) (1 / 2 : ℂ)]; congr 1
    rw [smul_sub, smul_mul_assoc, smul_smul,
      show (-1 : ℂ) ^ (α r - 1) * (-1 : ℂ) ^ (j : ℕ) = -((-1 : ℂ) ^ (α r + (j : ℕ))) by
        rw [← pow_add, neg_one_pow_eq (b := (α r + j) + 1) (by omega), pow_succ]; ring,
      show (-1 : ℂ) ^ (α r + (j : ℕ)) * (-1 : ℂ) ^ (j : ℕ) = -((-1 : ℂ) ^ (α r - 1)) by
        rw [← pow_add, neg_one_pow_eq (b := (α r - 1) + 1) (by omega), pow_succ]; ring,
      neg_smul, neg_smul]; abel
  · rw [hW] at hsol; have hrec := (blockDiag_upperToeplitz_solves_iff hV0).mp hsol
    rw [hW, toeplitzUnipotentAsZ_def]; refine congrArg blockDiagFin (funext fun r => ?_)
    let Wseq := toeplitzUnipotentWSeq (α r) (μ r) (B₀ r) (extendZero (Z r))
    suffices hseq : ∀ (n : ℕ) (hn : n < α r), V r ⟨n, hn⟩ = Wseq n from
      congrArg upperToeplitz (funext fun ⟨n, hn⟩ => hseq n hn)
    intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro hn; cases n with
    | zero => rw [show Wseq 0 = 1 from toeplitzUnipotentWSeq_zero _ _ _ _, hV0 r (hα r)]
    | succ j =>
      have hQj := hrec r j hn
      have hsucc : Wseq (j + 1) = (B₀ r)⁻¹ * (Z r ⟨j + 1, hn⟩ - (1 / 2 : ℂ) •
          ∑ k ∈ Finset.Icc 1 j, ((-1 : ℂ) ^ k) • (Wseq k)ᵀ * B₀ r * Wseq (j + 1 - k)) := by
        simpa [Wseq, hn, extendZero] using
          toeplitzUnipotentWSeq_succ (α r) (μ r) (B₀ r) (extendZero (Z r)) j
      let Smid := ∑ k ∈ Finset.Icc 1 j,
        ((-1 : ℂ) ^ k) • (extendZero (V r) k)ᵀ * B₀ r * extendZero (V r) (j + 1 - k)
      have hmid : (∑ k ∈ Finset.Icc 1 j, ((-1 : ℂ) ^ k) • (Wseq k)ᵀ * B₀ r * Wseq (j + 1 - k)) =
          Smid := Finset.sum_congr rfl fun k hk => by
        rw [Finset.mem_Icc] at hk; have hk1 : k < α r := by omega
        have hk2 : j + 1 - k < α r := by omega
        simp only [extendZero, hk1, hk2, ↓reduceDIte]; rw [ih k (by omega) hk1, ih _ (by omega) hk2]
      have hS_eq : Smid =
          -(B₀ r * V r ⟨j + 1, hn⟩) - ((-1 : ℂ) ^ (j + 1)) • (V r ⟨j + 1, hn⟩)ᵀ * B₀ r := by
        rw [← sub_eq_zero]; convert hQj using 1; abel
      have hinner : Z r ⟨j + 1, hn⟩ - (1 / 2 : ℂ) • Smid = B₀ r * V r ⟨j + 1, hn⟩ := by
        rw [hS_eq]; dsimp only [Z]; module
      rw [hsucc, hmid, hinner, ← Matrix.mul_assoc, nonsing_inv_mul _ (hdet r), Matrix.one_mul]

/-! ### 3. Example 2.4: Catalan convolution and `toeplitzUnipotentH` -/

/-- Expression of `catalanUnipotentCoeff n` in terms of `catalan n`: `a_n = - C_n / 2^{2n + 1}`. -/
theorem catalanUnipotentCoeff_eq_catalan (n : ℕ) :
    catalanUnipotentCoeff n = -(catalan n : ℂ) / (2 : ℂ) ^ (2 * n + 1) := by
  rw [catalanUnipotentCoeff_def, neg_div]; congr 1
  have h := succ_mul_catalan_eq_centralBinom n; rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hcb : ((2 * n).choose n : ℂ) = (n + 1 : ℂ) * (catalan n : ℂ) := by exact_mod_cast h.symm
  rw [hcb, mul_comm (n + 1 : ℂ), mul_div_mul_right _ _ (by positivity)]
/-- Base value `a_0 = -1/2` of `catalanUnipotentCoeff`. -/
@[simp] theorem catalanUnipotentCoeff_zero : catalanUnipotentCoeff 0 = -(1 / 2 : ℂ) := by
  rw [catalanUnipotentCoeff_eq_catalan, catalan_zero]; norm_num
/-- Catalan convolution identity: `2 a_{d+1} + ∑_{i=0}^d a_i a_{d - i} = 0`. -/
theorem catalanUnipotentCoeff_convolution (d : ℕ) :
    2 * catalanUnipotentCoeff (d + 1) +
      ∑ i : Fin (d + 1), catalanUnipotentCoeff i * catalanUnipotentCoeff (d - i) = 0 := by
  have hsum : (∑ i : Fin (d + 1), catalanUnipotentCoeff i * catalanUnipotentCoeff (d - i)) =
      (catalan (d + 1) : ℂ) / (2 : ℂ) ^ (2 * d + 2) := by
    rw [show (∑ i : Fin (d + 1), catalanUnipotentCoeff i * catalanUnipotentCoeff (d - i)) =
        ∑ i : Fin (d + 1), ((catalan i : ℂ) * (catalan (d - i) : ℂ)) / (2 : ℂ) ^ (2 * d + 2) from
      Finset.sum_congr rfl fun i _ => by
        rw [catalanUnipotentCoeff_eq_catalan, catalanUnipotentCoeff_eq_catalan, div_mul_div_comm,
          neg_mul_neg, ← pow_add]; congr 2; omega, ← Finset.sum_div]
    congr 1; exact_mod_cast (catalan_succ d).symm
  rw [hsum, catalanUnipotentCoeff_eq_catalan, show 2 * (d + 1) + 1 = 2 * d + 2 + 1 by omega,
    pow_succ']; field_simp; ring
private noncomputable def hBlk {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (p t : Fin N) (hpt : p < t) (k : ℕ)
    (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) (r s : Fin N) :=
  Matrix.of fun (a : Fin (α r * μ r)) (b : Fin (α s * μ s)) => toeplitzUnipotentH α μ B₀ p t hpt k F
    (blockFinEquiv (fun u => α u * μ u) ⟨r, a⟩) (blockFinEquiv (fun u => α u * μ u) ⟨s, b⟩)
section UnipotentHBlocks
variable {N : ℕ} (α μ : Fin N → ℕ) (B₀ : ∀ r, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
  (p t : Fin N) (hpt : p < t) (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ)
private theorem unipotentH_block_pp : hBlk α μ B₀ p t hpt k F p p =
    toeplitzUnipotentHDiagBlock (α p) (μ p) (2 * k + (α p - α t)) k (B₀ p)
      (Fᵀ * B₀ t * F * (B₀ p)⁻¹) := by ext; simp [hBlk, toeplitzUnipotentH_def]
private theorem unipotentH_block_pt : hBlk α μ B₀ p t hpt k F p t =
    rectUpperToeplitz (α p) (α t) (μ p) (μ t) fun j =>
      if (j : ℕ) = k then ((-1 : ℂ) ^ (k + 1)) • ((B₀ p)⁻¹ * Fᵀ * B₀ t) else 0 := by
  ext; simp [hBlk, toeplitzUnipotentH_def, hpt.ne']
private theorem unipotentH_block_tp : hBlk α μ B₀ p t hpt k F t p =
    rectUpperToeplitz (α t) (α p) (μ t) (μ p) fun j => if (j : ℕ) = k then F else 0 := by
  ext; simp [hBlk, toeplitzUnipotentH_def, hpt.ne']
private theorem unipotentH_block_tt : hBlk α μ B₀ p t hpt k F t t =
    toeplitzUnipotentHDiagBlock (α t) (μ t) (2 * k + (α p - α t)) k (B₀ t)
      (B₀ t * F * (B₀ p)⁻¹ * Fᵀ) := by ext; simp [hBlk, toeplitzUnipotentH_def, hpt.ne']
private theorem unipotentH_block_diag_outside {r : Fin N} (hr : r ≠ p ∧ r ≠ t) :
    hBlk α μ B₀ p t hpt k F r r = 1 := by ext; simp [hBlk, toeplitzUnipotentH_def, hr.1, hr.2]; rfl
private theorem unipotentH_block_offDiag_outside {r s : Fin N} (hrs : r ≠ s)
    (h : (r ≠ p ∧ r ≠ t) ∨ (s ≠ p ∧ s ≠ t)) : hBlk α μ B₀ p t hpt k F r s = 0 := by
  ext; simp only [hBlk, toeplitzUnipotentH_def, of_apply, blockMatrixFin_apply]
  split_ifs <;> first | rfl | (exfalso; tauto)
end UnipotentHBlocks
/-- The off-diagonal unipotent generator `H_{p,t,k}(F)` (`(2.9)`) lies in `IsBlockUpperToeplitz`. -/
theorem isBlockUpperToeplitz_toeplitzUnipotentH {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (p t : Fin N) (hpt : p < t) (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    IsBlockUpperToeplitz α μ (toeplitzUnipotentH α μ B₀ p t hpt k F) := by
  rw [isBlockUpperToeplitz_def, eq_blockMatrixFin_extract (toeplitzUnipotentH α μ B₀ p t hpt k F)]
  have hex : ∀ r s : Fin N, ∃ Ars, hBlk α μ B₀ p t hpt k F r s =
      rectUpperToeplitz (α r) (α s) (μ r) (μ s) Ars := fun r s => by
    by_cases hout : (r ≠ p ∧ r ≠ t) ∨ (s ≠ p ∧ s ≠ t)
    · by_cases hrs : r = s
      · subst s; have hr : r ≠ p ∧ r ≠ t := by rcases hout with h | h <;> exact h
        rw [unipotentH_block_diag_outside α μ B₀ p t hpt k F hr]
        refine ⟨fun i => if (i : ℕ) = 0 then 1 else 0, ?_⟩
        rw [rectUpperToeplitz_self (fun j : Fin (α r) => if (j : ℕ) = 0 then 1 else 0),
          upperToeplitz_def, ← hBlockMatrix_one]; refine hBlockMatrix_congr fun j l => ?_
        by_cases hjl : j = l <;> [(subst hjl; simp); skip]
        have : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
        simp only [hjl, ↓reduceIte]; split_ifs <;> [omega; rfl; rfl]
      · rw [unipotentH_block_offDiag_outside α μ B₀ p t hpt k F hrs hout]; refine ⟨0, ?_⟩
        rw [rectUpperToeplitz_def, ← hBlockMatrix_zero]
        exact hBlockMatrix_congr fun _ _ => by split_ifs <;> rfl
    · have hr : r = p ∨ r = t := by tauto
      have hs : s = p ∨ s = t := by tauto
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · rw [unipotentH_block_pp, toeplitzUnipotentHDiagBlock_def]
        exact ⟨_, (rectUpperToeplitz_self _).symm⟩
      · rw [unipotentH_block_pt]; exact ⟨_, rfl⟩
      · rw [unipotentH_block_tp]; exact ⟨_, rfl⟩
      · rw [unipotentH_block_tt, toeplitzUnipotentHDiagBlock_def]
        exact ⟨_, (rectUpperToeplitz_self _).symm⟩
  exact ⟨fun r s => (hex r s).choose, blockMatrixFin_congr fun r s => (hex r s).choose_spec⟩
/-- Each diagonal Toeplitz block `toeplitzUnipotentHDiagBlock` has identity `0`-th block (`I_m`). -/
theorem toeplitzUnipotentHDiagBlock_diag_zero (αr mr step k : ℕ)
    (B₀r K : Matrix (Fin mr) (Fin mr) ℂ) (j : Fin αr) (x y : Fin mr) :
    toeplitzUnipotentHDiagBlock αr mr step k B₀r K
      (mulFinEquiv αr mr (j, x)) (mulFinEquiv αr mr (j, y)) =
      (1 : Matrix (Fin mr) (Fin mr) ℂ) x y := by simp [toeplitzUnipotentHDiagBlock_def]
/-- When `0 < step < αr`, the `step`-th superdiagonal block of `toeplitzUnipotentHDiagBlock`
equals `-(1/2) (-1)^k B₀r⁻¹ K B₀r`. -/
theorem toeplitzUnipotentHDiagBlock_step {αr mr step k : ℕ} (hstep0 : 0 < step) (hstep : step < αr)
    (B₀r K : Matrix (Fin mr) (Fin mr) ℂ) (x y : Fin mr) :
    toeplitzUnipotentHDiagBlock αr mr step k B₀r K
      (mulFinEquiv αr mr (⟨0, by omega⟩, x)) (mulFinEquiv αr mr (⟨step, hstep⟩, y)) =
      ((-(1 / 2 : ℂ) * (-1 : ℂ) ^ k) • (B₀r⁻¹ * K * B₀r)) x y := by
  simp [toeplitzUnipotentHDiagBlock_def, show step ≠ 0 by omega, hstep0, Nat.div_self hstep0]
/-- Blocks `(r, s)` outside `{p, t}` equal `1` (`r = s`) or `0` (`r ≠ s`). -/
theorem toeplitzUnipotentH_block_outside {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (p t : Fin N) (hpt : p < t) (k : ℕ)
    (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) {r s : Fin N} (h : (r ≠ p ∧ r ≠ t) ∨ (s ≠ p ∧ s ≠ t))
    (a : Fin (α r * μ r)) (b : Fin (α s * μ s)) :
    toeplitzUnipotentH α μ B₀ p t hpt k F
      (blockFinEquiv (fun u => α u * μ u) ⟨r, a⟩) (blockFinEquiv (fun u => α u * μ u) ⟨s, b⟩) =
      if hrs : r = s then (1 : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ) a (hrs ▸ b)
      else 0 := by
  change hBlk α μ B₀ p t hpt k F r s a b = _; split_ifs with hrs
  · subst s; have hr : r ≠ p ∧ r ≠ t := by rcases h with h | h <;> exact h
    rw [unipotentH_block_diag_outside α μ B₀ p t hpt k F hr]
  · rw [unipotentH_block_offDiag_outside α μ B₀ p t hpt k F hrs h, Matrix.zero_apply]
private noncomputable def unipotentHCoeffSeq (k : ℕ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => catalanUnipotentCoeff n * (-1 : ℂ) ^ ((n + 1) * k)
private theorem toeplitzUnipotentHDiagBlock_eq_upperToeplitz {αr mr step k : ℕ} (hstep : 0 < step)
    {B₀r K : Matrix (Fin mr) (Fin mr) ℂ} (hdet : IsUnit B₀r.det) :
    toeplitzUnipotentHDiagBlock αr mr step k B₀r K = upperToeplitz fun j : Fin αr =>
      if step ∣ (j : ℕ) then
        unipotentHCoeffSeq k (j / step) • (B₀r⁻¹ * K ^ ((j : ℕ) / step) * B₀r) else 0 := by
  rw [toeplitzUnipotentHDiagBlock_def]; refine congrArg upperToeplitz (funext fun j => ?_)
  by_cases hj0 : (j : ℕ) = 0
  · simp [hj0, unipotentHCoeffSeq, nonsing_inv_mul _ hdet]
  · simp only [hj0, ↓reduceIte, hstep, and_true]; split_ifs with hdvd
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (n := (j : ℕ) / step)
        (fun h0 => hj0 (by rw [← Nat.div_mul_cancel hdvd, h0, zero_mul]))
      rw [hd]; simp [unipotentHCoeffSeq]
    · rfl
private theorem conj_pow_transpose {mr αr step : ℕ} {B₀r K : Matrix (Fin mr) (Fin mr) ℂ}
    (hdet : IsUnit B₀r.det) (hB₀r : B₀rᵀ = ((-1 : ℂ) ^ (αr - 1)) • B₀r)
    (hKB : (K * B₀r)ᵀ = ((-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ step) • (K * B₀r)) (n : ℕ) :
    (B₀r⁻¹ * K ^ n * B₀r)ᵀ = ((-1 : ℂ) ^ (n * step)) • (K ^ n) := by
  have hKnB : (K ^ n * B₀r)ᵀ = ((-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ (n * step)) • (K ^ n * B₀r) := by
    induction n with
    | zero => simp [hB₀r]
    | succ n ih =>
      have hsplit : K ^ (n + 1) * B₀r = ((K * B₀r) * B₀r⁻¹) * (K ^ n * B₀r) := by
        rw [pow_succ', Matrix.mul_assoc K B₀r B₀r⁻¹, mul_nonsing_inv _ hdet,
          Matrix.mul_one, Matrix.mul_assoc]
      rw [hsplit, transpose_mul, ih, transpose_mul,
        transpose_nonsing_inv_of_sign hdet hB₀r, hKB, ← hsplit]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [show K ^ n * B₀r * (B₀r⁻¹ * (K * B₀r)) = K ^ (n + 1) * B₀r by
        rw [← Matrix.mul_assoc (K ^ n * B₀r), Matrix.mul_assoc (K ^ n) B₀r,
          mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc, ← pow_succ]]
      congr 1; rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, Nat.succ_mul]
      refine neg_one_pow_eq ?_; omega
  rw [Matrix.mul_assoc, transpose_mul, hKnB, transpose_nonsing_inv_of_sign hdet hB₀r,
    smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc, mul_nonsing_inv _ hdet,
    Matrix.mul_one]; congr 1; rw [← pow_add, ← pow_add]; refine neg_one_pow_eq ?_; omega
private theorem unipotentHCoeffSeq_conv (k m : ℕ) :
    ∑ a : Fin (m + 1), unipotentHCoeffSeq k a * unipotentHCoeffSeq k (m - a) =
      if m = 0 then 1 else if m = 1 then -((-1 : ℂ) ^ k) else 0 := by
  rcases m with _ | _ | d
  · simp [unipotentHCoeffSeq]
  · rw [Fin.sum_univ_two]; simp [unipotentHCoeffSeq]; ring
  · simp only [Nat.succ_ne_zero, Nat.add_eq_right, ↓reduceIte]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_last, Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Nat.sub_zero,
      Nat.sub_self]
    rw [show unipotentHCoeffSeq k 0 = 1 from rfl, show unipotentHCoeffSeq k (d + 1 + 1) =
        catalanUnipotentCoeff (d + 1) * (-1 : ℂ) ^ ((d + 1 + 1) * k) from rfl, one_mul, mul_one,
      show (∑ idx : Fin (d + 1), unipotentHCoeffSeq k (idx + 1) *
          unipotentHCoeffSeq k (d + 1 + 1 - (idx + 1))) =
        (∑ idx : Fin (d + 1), catalanUnipotentCoeff idx * catalanUnipotentCoeff (d - idx)) *
          (-1 : ℂ) ^ ((d + 2) * k) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun idx _ => ?_
        rw [show d + 1 + 1 - ((idx : ℕ) + 1) = (d - idx) + 1 by omega,
          unipotentHCoeffSeq, unipotentHCoeffSeq]
        have hpow : (-1 : ℂ) ^ (((idx : ℕ) + 1) * k) * (-1 : ℂ) ^ ((d - idx + 1) * k) =
            (-1 : ℂ) ^ ((d + 2) * k) := by rw [← pow_add, ← add_mul]; congr 2; omega
        linear_combination catalanUnipotentCoeff idx * catalanUnipotentCoeff (d - idx) * hpow]
    linear_combination (-1 : ℂ) ^ ((d + 2) * k) * catalanUnipotentCoeff_convolution d
private theorem toeplitzUnipotentHDiagBlock_cong {αr mr step k : ℕ} (hstep : 0 < step)
    {B₀r K : Matrix (Fin mr) (Fin mr) ℂ} (hdet : IsUnit B₀r.det)
    (hB₀r : B₀rᵀ = ((-1 : ℂ) ^ (αr - 1)) • B₀r)
    (hKB : (K * B₀r)ᵀ = ((-1 : ℂ) ^ (αr - 1) * (-1 : ℂ) ^ step) • (K * B₀r)) :
    blockAntiDiagId αr mr * (toeplitzUnipotentHDiagBlock αr mr step k B₀r K)ᵀ *
      blockAntiDiagId αr mr * altDiagBlock αr mr B₀r *
      toeplitzUnipotentHDiagBlock αr mr step k B₀r K = altUpperToeplitz fun d : Fin αr =>
        if (d : ℕ) = 0 then B₀r
        else if (d : ℕ) = step then -(((-1 : ℂ) ^ k) • (K * B₀r)) else 0 := by
  rw [toeplitzUnipotentHDiagBlock_eq_upperToeplitz hstep hdet, upperToeplitz_cong_altDiag B₀r]
  refine congrArg altUpperToeplitz (funext fun d => ?_); dsimp only; by_cases hdvd : step ∣ (d : ℕ)
  · obtain ⟨m, hm⟩ := hdvd; have hm' : (d : ℕ) = m * step := by rw [hm, mul_comm]
    let S := Finset.univ.filter fun i : Fin ((d : ℕ) + 1) => step ∣ (i : ℕ)
    trans ((∑ a : Fin (m + 1), unipotentHCoeffSeq k a * unipotentHCoeffSeq k (m - a)) •
      (K ^ m * B₀r))
    · rw [Finset.sum_smul, ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        have hnd : ¬ (step ∣ (i : ℕ)) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hnd]]; symm; refine Finset.sum_bij
        (fun (a : Fin (m + 1)) _ => (⟨a * step, by have := a.2; nlinarith⟩ : Fin (d + 1)))
        (fun _ _ => by simp [S])
        (fun _ _ _ _ ha => by ext; exact Nat.eq_of_mul_eq_mul_right hstep (Fin.mk.inj ha))
        (fun i hi => by
          have hidvd : step ∣ (i : ℕ) := (Finset.mem_filter.mp hi).2
          have hdiv : (i : ℕ) / step ≤ m := by
            simpa [Nat.mul_div_cancel _ hstep] using
              Nat.div_le_div_right (c := step) (show (i : ℕ) ≤ m * step by omega)
          exact ⟨⟨i / step, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.div_mul_cancel hidvd)⟩)
        fun a _ => ?_
      dsimp only; simp only [show (d : ℕ) - a * step = (m - a) * step by rw [hm', Nat.sub_mul],
        dvd_mul_left step (a : ℕ), dvd_mul_left step (m - (a : ℕ)), ↓reduceIte,
        Nat.mul_div_cancel _ hstep, transpose_smul, conj_pow_transpose hdet hB₀r hKB a,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      have hmat : K ^ (a : ℕ) * B₀r * (B₀r⁻¹ * (K ^ (m - (a : ℕ)) * B₀r)) = K ^ m * B₀r := by
        rw [← Matrix.mul_assoc (K ^ (a : ℕ) * B₀r), Matrix.mul_assoc (K ^ (a : ℕ)) B₀r,
          mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc, ← pow_add,
          Nat.add_sub_of_le (Nat.le_of_lt_succ a.2)]
      rw [Matrix.mul_assoc (B₀r⁻¹ : Matrix _ _ ℂ), hmat]; congr 1
      have h1 : (-1 : ℂ) ^ ((a : ℕ) * step) * (-1 : ℂ) ^ ((a : ℕ) * step) = 1 :=
        neg_one_pow_mul_eq_one
      linear_combination -unipotentHCoeffSeq k a * unipotentHCoeffSeq k (m - a) * h1
    · rw [unipotentHCoeffSeq_conv k m]; rcases m with _ | _ | m'
      · simp [hm']
      · simp [show (d : ℕ) = step by simpa using hm', show step ≠ 0 by omega, neg_smul]
      · have : step < d := by rw [hm']; exact lt_mul_of_one_lt_left hstep (by omega)
        simp [show (d : ℕ) ≠ 0 by omega, show (d : ℕ) ≠ step by omega]
  · simp only [show (d : ℕ) ≠ 0 from fun h0 => hdvd (by rw [h0]; exact dvd_zero step),
      show (d : ℕ) ≠ step from fun hs => hdvd (by rw [hs]), ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_; by_cases hi : step ∣ (i : ℕ) <;>
      [simp [hi, show ¬ (step ∣ ((d : ℕ) - i)) from fun hsub =>
        hdvd (by rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]; exact dvd_add hi hsub)];
       simp [hi]]
private def bandBlock (α₁ α₂ m₁ m₂ off : ℕ) (X : Matrix (Fin m₁) (Fin m₂) ℂ) :
    Matrix (Fin (α₁ * m₁)) (Fin (α₂ * m₂)) ℂ :=
  hBlockMatrix fun a b => if (b : ℕ) = a + off then X else 0
private theorem rectUpperToeplitz_ite_eq_bandBlock (α₁ α₂ m₁ m₂ k : ℕ)
    (X : Matrix (Fin m₁) (Fin m₂) ℂ) :
    rectUpperToeplitz α₁ α₂ m₁ m₂ (fun j => if (j : ℕ) = k then X else 0) =
      bandBlock α₁ α₂ m₁ m₂ (α₂ - α₁ + k) X := by
  rw [rectUpperToeplitz_def, bandBlock]
  refine hBlockMatrix_congr fun a b => ?_; dsimp only; split_ifs <;> first | rfl | omega
private theorem bandBlock_flip {α₁ α₂ m₁ m₂ off₁ off₂ : ℕ} (hoff : α₁ + off₁ = α₂ + off₂)
    (X : Matrix (Fin m₁) (Fin m₂) ℂ) :
    blockAntiDiagId α₂ m₂ * (bandBlock α₁ α₂ m₁ m₂ off₁ X)ᵀ * blockAntiDiagId α₁ m₁ =
      bandBlock α₂ α₁ m₂ m₁ off₂ Xᵀ := by
  rw [bandBlock, bandBlock, blockAntiDiagId_mul_hBlockMatrix_transpose_mul]
  refine hBlockMatrix_congr fun a b => ?_; rw [Fin.val_rev, Fin.val_rev]
  split_ifs <;> [rfl; omega; omega; exact transpose_zero]
private theorem bandBlock_mul_altDiagBlock_mul_bandBlock {α₁ α₂ α₃ m₁ m₂ off₁ off₂ : ℕ}
    (hbound : ∀ a c : ℕ, c < α₃ → c = a + off₁ + off₂ → a + off₁ < α₂)
    (X : Matrix (Fin m₁) (Fin m₂) ℂ) (B : Matrix (Fin m₂) (Fin m₂) ℂ)
    (Y : Matrix (Fin m₂) (Fin m₁) ℂ) :
    bandBlock α₁ α₂ m₁ m₂ off₁ X * altDiagBlock α₂ m₂ B * bandBlock α₂ α₃ m₂ m₁ off₂ Y =
      hBlockMatrix fun a c =>
        if (c : ℕ) = a + (off₁ + off₂) then ((-1 : ℂ) ^ ((a : ℕ) + off₁)) • (X * B * Y) else 0 := by
  rw [bandBlock, bandBlock, hBlockMatrix_mul_altDiagBlock, hBlockMatrix_mul]
  refine hBlockMatrix_congr fun a c => ?_; by_cases hcs : (c : ℕ) = a + (off₁ + off₂)
  · rw [Finset.sum_eq_single (⟨a + off₁, hbound a c c.2 (by omega)⟩ : Fin α₂)] <;>
      [simp [hcs, show (a : ℕ) + (off₁ + off₂) = a + off₁ + off₂ by omega, Matrix.mul_assoc];
       (intro u _ hu; simp [show (u : ℕ) ≠ a + off₁ from fun h => hu (Fin.ext h)]); simp]
  · simp only [hcs, ↓reduceIte]; refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hua : (u : ℕ) = a + off₁ <;> [simp [show (c : ℕ) ≠ u + off₂ by omega]; simp [hua]]
/-- Example 2.4 (`\label{Hptk}`, `(2.9)`): for `p < t` with `α t < α p`,
`0 < α r`, nonsingular `B₀ r` satisfying `(B₀ r)ᵀ = (-1)^{α_r - 1} B₀ r`, and any `k : ℕ` and
`F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ`, the generator `H = toeplitzUnipotentH α μ B₀ p t hpt k F`
solves `ℱ Hᵀ ℱ ℬ H = ℬ` for `ℬ = altFormMatrix (constAltFormCoeffs α μ B₀)`. -/
theorem toeplitzUnipotentH_solves_altForm {N : ℕ} {α μ : Fin N → ℕ}
    {B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ} {p t : Fin N} (hpt : p < t)
    (hαt : α t < α p) (hα : ∀ r, 0 < α r) (hdet : ∀ r, IsUnit (B₀ r).det)
    (hB₀ : ∀ r, (B₀ r)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B₀ r)
    (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    altFlipMatrix α μ * (toeplitzUnipotentH α μ B₀ p t hpt k F)ᵀ * altFlipMatrix α μ *
      altFormMatrix (constAltFormCoeffs α μ B₀) * toeplitzUnipotentH α μ B₀ p t hpt k F =
      altFormMatrix (constAltFormCoeffs α μ B₀) := by
  let Hblk := hBlk α μ B₀ p t hpt k F; let E (u : Fin N) := blockAntiDiagId (α u) (μ u) (R := ℂ)
  let Bdiag (u : Fin N) := altUpperToeplitz (constAltFormCoeffs α μ B₀ u)
  let step := 2 * k + (α p - α t); have hstep : 0 < step := by omega
  let Kp := Fᵀ * B₀ t * F * (B₀ p)⁻¹; let Kt := B₀ t * F * (B₀ p)⁻¹ * Fᵀ
  let G := ((-1 : ℂ) ^ (k + 1)) • ((B₀ p)⁻¹ * Fᵀ * B₀ t)
  let cell (r s u : Fin N) := E r * (Hblk u r)ᵀ * E u * Bdiag u * Hblk u s
  have hαp := hα p; have hαt_pos := hα t
  have hKpB : (Kp * B₀ p)ᵀ = ((-1 : ℂ) ^ (α p - 1) * (-1 : ℂ) ^ step) • (Kp * B₀ p) := by
    have hmul : Kp * B₀ p = Fᵀ * B₀ t * F := by dsimp [Kp]; rw [Matrix.mul_assoc (Fᵀ * B₀ t * F),
      nonsing_inv_mul _ (hdet p), Matrix.mul_one]
    rw [hmul, transpose_mul, transpose_mul, transpose_transpose, hB₀ t,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_add]
    congr 1; exact neg_one_pow_eq (by omega)
  have hKtB : (Kt * B₀ t)ᵀ = ((-1 : ℂ) ^ (α t - 1) * (-1 : ℂ) ^ step) • (Kt * B₀ t) := by
    simp only [Kt, transpose_mul, transpose_transpose, hB₀ t,
      transpose_nonsing_inv_of_sign (hdet p) (hB₀ p), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]; congr 1; rw [← pow_add, ← pow_add, ← pow_add]
    exact neg_one_pow_eq (by omega)
  have hTtp_eq : Hblk t p = bandBlock (α t) (α p) (μ t) (μ p) ((α p - α t) + k) F := by
    dsimp only [Hblk]; rw [unipotentH_block_tp, rectUpperToeplitz_ite_eq_bandBlock]
  have hTtp_flip : E p * (Hblk t p)ᵀ * E t = bandBlock (α p) (α t) (μ p) (μ t) k Fᵀ := by
    dsimp only [E]; rw [hTtp_eq]; exact bandBlock_flip (by omega) F
  have hTpt_eq : Hblk p t = bandBlock (α p) (α t) (μ p) (μ t) k G := by
    dsimp only [Hblk]; rw [unipotentH_block_pt, rectUpperToeplitz_ite_eq_bandBlock,
      show α t - α p + k = k by omega]
  have hadd_diag : ∀ (u : Fin N) (KrB : Matrix (Fin (μ u)) (Fin (μ u)) ℂ),
      altUpperToeplitz (fun d : Fin (α u) => if (d : ℕ) = 0 then B₀ u
        else if (d : ℕ) = step then -(((-1 : ℂ) ^ k) • KrB) else 0) +
      hBlockMatrix (fun (a c : Fin (α u)) =>
        if (c : ℕ) = a + step then ((-1 : ℂ) ^ ((a : ℕ) + k)) • KrB else 0) =
      altDiagBlock (α u) (μ u) (B₀ u) := fun u KrB => by
    rw [← altUpperToeplitz_constAltFormCoeffs, altUpperToeplitz_def, altUpperToeplitz_def,
      hBlockMatrix_add]; refine hBlockMatrix_congr fun a c => ?_
    dsimp only [constAltFormCoeffs]; split_ifs <;> try omega
    all_goals simp only [pow_add, smul_smul, smul_neg, neg_add_cancel, smul_zero, add_zero]
  have hpp_sol : cell p p p + cell p p t = Bdiag p := by
    dsimp only [cell, Bdiag]; rw [hTtp_flip, hTtp_eq]; dsimp only [Hblk, E]
    rw [unipotentH_block_pp, altUpperToeplitz_constAltFormCoeffs α μ B₀ p,
      altUpperToeplitz_constAltFormCoeffs α μ B₀ t,
      toeplitzUnipotentHDiagBlock_cong hstep (hdet p) (hB₀ p) hKpB,
      bandBlock_mul_altDiagBlock_mul_bandBlock (fun _ _ _ _ => by omega)]
    have hFtBF : Fᵀ * (B₀ t * F) = Kp * B₀ p := by dsimp only [Kp]; rw [Matrix.mul_assoc
      (Fᵀ * B₀ t * F), nonsing_inv_mul _ (hdet p), Matrix.mul_one, Matrix.mul_assoc]
    simp only [show k + ((α p - α t) + k) = step by omega, Matrix.mul_assoc, hFtBF]
    exact hadd_diag p (Kp * B₀ p)
  have hpt_sol : cell p t p + cell p t t = 0 := by
    have hKpKt : ∀ n : ℕ, Kp ^ n * Fᵀ = Fᵀ * Kt ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, show Kp ^ n * Kp * Fᵀ = (Kp ^ n * Fᵀ) * Kt by
          dsimp only [Kp, Kt]; simp only [Matrix.mul_assoc], ih, Matrix.mul_assoc, ← pow_succ]
    dsimp only [cell, Bdiag]; rw [hTpt_eq, hTtp_flip, altUpperToeplitz_constAltFormCoeffs,
      altUpperToeplitz_constAltFormCoeffs]; dsimp only [Hblk, E]
    rw [unipotentH_block_pp, unipotentH_block_tt]
    change E p * (toeplitzUnipotentHDiagBlock (α p) (μ p) step k (B₀ p) Kp)ᵀ * E p *
        altDiagBlock (α p) (μ p) (B₀ p) * bandBlock (α p) (α t) (μ p) (μ t) k G +
      bandBlock (α p) (α t) (μ p) (μ t) k Fᵀ * altDiagBlock (α t) (μ t) (B₀ t) *
        toeplitzUnipotentHDiagBlock (α t) (μ t) step k (B₀ t) Kt = 0
    dsimp only [E]; rw [toeplitzUnipotentHDiagBlock_eq_upperToeplitz hstep (hdet p),
      toeplitzUnipotentHDiagBlock_eq_upperToeplitz hstep (hdet t),
      blockAntiDiagId_mul_upperToeplitz_transpose_mul, upperToeplitz_def, upperToeplitz_def,
      bandBlock, bandBlock, hBlockMatrix_mul_altDiagBlock, hBlockMatrix_mul_altDiagBlock,
      hBlockMatrix_mul, hBlockMatrix_mul, hBlockMatrix_add, ← hBlockMatrix_zero]
    refine hBlockMatrix_congr fun a c => ?_; by_cases hakc : (a : ℕ) + k ≤ c
    · rw [Finset.sum_eq_single (⟨c - k, by omega⟩ : Fin (α p)),
        Finset.sum_eq_single (⟨a + k, by omega⟩ : Fin (α t))]
      · dsimp only [G]; simp only [show (a : ℕ) ≤ c - k by omega, hakc, ↓reduceDIte, ↓reduceIte,
          show (c : ℕ) - k + k = c by omega, show ((c : ℕ) - k) - a = c - a - k by omega,
          show (c : ℕ) - (a + k) = c - a - k by omega]; split_ifs with hdvd
        · let n := ((c : ℕ) - a - k) / step
          have hn_mul : n * step = (c : ℕ) - a - k := Nat.div_mul_cancel hdvd
          rw [transpose_smul, conj_pow_transpose (hdet p) (hB₀ p) hKpB n]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have hm1 : Kp ^ n * B₀ p * ((B₀ p)⁻¹ * Fᵀ * B₀ t) = Kp ^ n * Fᵀ * B₀ t := by
            rw [Matrix.mul_assoc (B₀ p)⁻¹, ← Matrix.mul_assoc (Kp ^ n * B₀ p),
              Matrix.mul_assoc (Kp ^ n) (B₀ p), mul_nonsing_inv _ (hdet p), Matrix.mul_one,
              Matrix.mul_assoc]
          have hm2 : Fᵀ * B₀ t * ((B₀ t)⁻¹ * Kt ^ n * B₀ t) = Kp ^ n * Fᵀ * B₀ t := by
            rw [Matrix.mul_assoc (B₀ t)⁻¹, ← Matrix.mul_assoc (Fᵀ * B₀ t),
              Matrix.mul_assoc Fᵀ (B₀ t), mul_nonsing_inv _ (hdet t), Matrix.mul_one,
              ← Matrix.mul_assoc, ← hKpKt n]
          rw [hm1, hm2, ← add_smul]; convert zero_smul ℂ (Kp ^ n * Fᵀ * B₀ t)
          change (-1 : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ ((c : ℕ) - k) *
            (unipotentHCoeffSeq k n * (-1 : ℂ) ^ (n * step))) +
            unipotentHCoeffSeq k n * (-1 : ℂ) ^ ((a : ℕ) + k) = 0
          have hp : (-1 : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ ((c : ℕ) - k) * (-1 : ℂ) ^ (n * step)) =
              -((-1 : ℂ) ^ ((a : ℕ) + k)) := by
            rw [← pow_add, ← pow_add,
              show k + 1 + ((c : ℕ) - k + n * step) = (k + (c - k) + n * step) + 1 by omega,
              pow_succ, mul_neg, mul_one]; congr 1; exact neg_one_pow_eq (by omega)
          linear_combination unipotentHCoeffSeq k n * hp
        · simp
      · intro u _ hu; simp [show (u : ℕ) ≠ a + k from fun h => hu (Fin.ext h)]
      · simp
      · intro b _ hb; simp [show (c : ℕ) ≠ b + k from fun h => hb (Fin.ext (by dsimp; omega))]
      · simp
    · rw [Finset.sum_eq_zero fun b _ => ?_, Finset.sum_eq_zero fun u _ => ?_, add_zero] <;>
        [(by_cases hua : (u : ℕ) = a + k <;> [simp [show ¬ ((u : ℕ) ≤ c) by omega]; simp [hua]]);
         (by_cases hcb : (c : ℕ) = b + k <;> [simp [show ¬ ((a : ℕ) ≤ b) by omega]; simp [hcb]])]
  have htp_sol : cell t p p + cell t p t = 0 := by
    have hflip : ∀ u : Fin N, E t * (cell p t u)ᵀ * E p = cell t p u := fun u => by
      have hBu : E u * (Bdiag u)ᵀ * E u = Bdiag u := by
        have := hα u; dsimp only [E, Bdiag]; rw [altUpperToeplitz_constAltFormCoeffs, altDiagBlock,
          blockAntiDiagId_mul_hBlockMatrix_transpose_mul]; refine hBlockMatrix_congr fun j l => ?_
        by_cases hjl : j = l
        · subst hjl; simp only [↓reduceIte, transpose_smul, hB₀ u, smul_smul]
          congr 1; rw [← pow_add, Fin.val_rev]; exact neg_one_pow_eq (by omega)
        · simp [hjl, show l.rev ≠ j.rev from fun h => hjl (Fin.rev_inj.mp h.symm)]
      dsimp [cell, E]; simp only [transpose_mul, transpose_transpose, blockAntiDiagId_transpose]
      calc _ = (E t * (Hblk u t)ᵀ * E u) * (E u * (Bdiag u)ᵀ * E u) * (Hblk u p * (E p * E p)) := by
            dsimp only [E]; simp only [Matrix.mul_assoc, blockAntiDiagId_mul_self,
              blockAntiDiagId_mul_cancel_left, Matrix.mul_one]
        _ = _ := by rw [hBu]; dsimp only [E]; rw [blockAntiDiagId_mul_self, Matrix.mul_one]
    have hf := congrArg (fun M => E t * Mᵀ * E p) hpt_sol
    rwa [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, transpose_add,
      Matrix.mul_add, Matrix.add_mul, hflip p, hflip t] at hf
  have htt_sol : cell t t p + cell t t t = Bdiag t := by
    dsimp only [cell, Bdiag, E]; rw [hTpt_eq, bandBlock_flip (off₂ := (α p - α t) + k) (by omega) G,
      altUpperToeplitz_constAltFormCoeffs α μ B₀ p, altUpperToeplitz_constAltFormCoeffs α μ B₀ t]
    dsimp only [Hblk]; rw [unipotentH_block_tt,
      toeplitzUnipotentHDiagBlock_cong hstep (hdet t) (hB₀ t) hKtB,
      bandBlock_mul_altDiagBlock_mul_bandBlock (fun _ _ _ _ => by omega)]
    have hGBG : Gᵀ * B₀ p * G = ((-1 : ℂ) ^ (α t - 1) * (-1 : ℂ) ^ (α p - 1)) • (Kt * B₀ t) := by
      simp only [G, Kt, transpose_smul, transpose_mul, transpose_transpose, hB₀ t,
        transpose_nonsing_inv_of_sign (hdet p) (hB₀ p), Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmat : B₀ t * F * ((B₀ p)⁻¹ * (B₀ p * ((B₀ p)⁻¹ * (Fᵀ * B₀ t)))) =
          B₀ t * F * (B₀ p)⁻¹ * Fᵀ * B₀ t := by
        rw [← Matrix.mul_assoc (B₀ p)⁻¹ (B₀ p), nonsing_inv_mul _ (hdet p), Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      simp only [Matrix.mul_assoc] at hmat ⊢; rw [hmat]; congr 1
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; exact neg_one_pow_eq (by omega)
    rw [add_comm, show hBlockMatrix (fun (a c : Fin (α t)) =>
        if (c : ℕ) = a + (((α p - α t) + k) + k) then
          ((-1 : ℂ) ^ ((a : ℕ) + ((α p - α t) + k))) • (Gᵀ * B₀ p * G) else 0) =
        hBlockMatrix (fun (a c : Fin (α t)) =>
          if (c : ℕ) = a + step then ((-1 : ℂ) ^ ((a : ℕ) + k)) • (Kt * B₀ t) else 0) from
      hBlockMatrix_congr fun a c => by
        rw [show ((α p - α t) + k) + k = step by omega, hGBG, smul_smul]; split_ifs <;>
          [(congr 1; rw [← pow_add, ← pow_add]; exact neg_one_pow_eq (by omega)); rfl]]
    exact hadd_diag t (Kt * B₀ t)
  rw [eq_blockMatrixFin_extract (toeplitzUnipotentH α μ B₀ p t hpt k F), altFormMatrix_def,
    altFlipMatrix_def, blockMatrixFin_transpose, blockDiagFin_mul_blockMatrixFin,
    blockMatrixFin_mul_blockDiagFin, blockMatrixFin_mul_blockDiagFin, blockMatrixFin_mul,
    blockDiagFin_eq_blockMatrixFin]; refine blockMatrixFin_congr fun r s => ?_
  change (∑ u : Fin N, cell r s u) = _; by_cases hr_out : r ≠ p ∧ r ≠ t
  · rw [Finset.sum_eq_single r] <;> [skip; (intro u _ hur; dsimp only [cell, Hblk]; rw [
      unipotentH_block_offDiag_outside α μ B₀ p t hpt k F hur (Or.inr hr_out)]; simp); simp]
    dsimp only [cell, Hblk, E, Bdiag]
    rw [unipotentH_block_diag_outside α μ B₀ p t hpt k F hr_out, transpose_one,
      Matrix.mul_one, blockAntiDiagId_mul_self, Matrix.one_mul]; split_ifs with hrs
    · subst s; rw [unipotentH_block_diag_outside α μ B₀ p t hpt k F hr_out, Matrix.mul_one]
    · rw [unipotentH_block_offDiag_outside α μ B₀ p t hpt k F hrs (Or.inl hr_out), Matrix.mul_zero]
  by_cases hs_out : s ≠ p ∧ s ≠ t
  · have hrs : r ≠ s := fun h => hr_out (h ▸ hs_out)
    simp only [hrs, ↓reduceDIte]; refine Finset.sum_eq_zero fun u _ => ?_; dsimp only [cell, Hblk]
    rcases eq_or_ne u s with rfl | hus <;>
      [rw [unipotentH_block_offDiag_outside α μ B₀ p t hpt k F hrs.symm (Or.inl hs_out)];
       rw [unipotentH_block_offDiag_outside α μ B₀ p t hpt k F hus (Or.inr hs_out)]] <;> simp
  have hr_in : r = p ∨ r = t := by tauto
  have hs_in : s = p ∨ s = t := by tauto
  rw [show (∑ u : Fin N, cell r s u) = cell r s p + cell r s t by
    rw [← Finset.sum_pair hpt.ne]
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have hne : u ≠ s := by rcases hs_in with rfl | rfl <;> tauto
    dsimp only [cell, Hblk]
    rw [unipotentH_block_offDiag_outside α μ B₀ p t hpt k F hne (Or.inl hu), Matrix.mul_zero]]
  rcases hr_in with rfl | rfl <;> rcases hs_in with rfl | rfl <;>
    [simpa using hpp_sol; simpa [hpt.ne] using hpt_sol; simpa [hpt.ne'] using htp_sol;
     simpa using htt_sol]
/-- Explicit block verification of the `6 × 6` specialization `(2.10)` for
`N = 2`, `α = ![4, 2]`, `k = 1`, `B₀ = fun _ => 1` (`step = 4 > 3`). -/
theorem example_2_4_exXC (μ : Fin 2 → ℕ) (F : Matrix (Fin (μ 1)) (Fin (μ 0)) ℂ) :
    toeplitzUnipotentH ![4, 2] μ (fun _ => 1) 0 1 (by decide) 1 F =
      blockMatrixFin fun (r s : Fin 2) => match r, s with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => rectUpperToeplitz 4 2 (μ 0) (μ 1) fun j => if (j : ℕ) = 1 then Fᵀ else 0
        | ⟨1, _⟩, ⟨0, _⟩ => rectUpperToeplitz 2 4 (μ 1) (μ 0) fun j => if (j : ℕ) = 1 then F else 0
        | ⟨1, _⟩, ⟨1, _⟩ => 1 := by
  rw [eq_blockMatrixFin_extract (toeplitzUnipotentH ![4, 2] μ (fun _ => 1) 0 1 (by decide) 1 F)]
  refine blockMatrixFin_congr fun r s => ?_
  change hBlk ![4, 2] μ (fun _ => 1) 0 1 (by decide) 1 F r s = _
  rcases r with ⟨_ | _ | r, hr⟩ <;> rcases s with ⟨_ | _ | s, hs⟩ <;> try omega
  · change hBlk ![4, 2] μ _ 0 1 (by decide) 1 F 0 0 = 1; rw [unipotentH_block_pp]; dsimp
    rw [toeplitzUnipotentHDiagBlock_def, upperToeplitz_def, ← hBlockMatrix_one]
    refine hBlockMatrix_congr fun j l => ?_; fin_cases j <;> fin_cases l <;> simp
  · change hBlk ![4, 2] μ _ 0 1 (by decide) 1 F 0 1 = _; rw [unipotentH_block_pt]; simp
  · change hBlk ![4, 2] μ _ 0 1 (by decide) 1 F 1 0 = _; rw [unipotentH_block_tp]; simp
  · change hBlk ![4, 2] μ _ 0 1 (by decide) 1 F 1 1 = 1; rw [unipotentH_block_tt]; dsimp
    rw [toeplitzUnipotentHDiagBlock_def, upperToeplitz_def, ← hBlockMatrix_one]
    refine hBlockMatrix_congr fun j l => ?_; fin_cases j <;> fin_cases l <;> simp

end Papers.arxiv_2512_14871
