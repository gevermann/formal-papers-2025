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

public import Papers.arxiv_2512_14871.ToeplitzDefs

/-!
# Alternating-Toeplitz Flip Symmetry and Fundamental Block-Row Equations

Alternating-Toeplitz flip symmetry `(3.4) \label{ETTE}`, repaired convolution operators `\Psi`,
`\xi`, and `D` `(3.6)–(3.14)`, first block-row reduction `(3.5) \label{f1}`, fundamental block-row
system `(3.15) \label{eqATB}` for `𝒞 = ℱ 𝒳ᵀ ℱ ℬ 𝒳`, parity decomposition
(`neg_one_pow_eq_of_mod_eq`, `skew_symm_decomp_iff`), finite-stage fixed point uniqueness
(`stage_fixedPt_unique`), and tangent submodule equations `(3.3) \label{cdim}` from Section 3 of
`arXiv:2512.14871v1`, formalized under standard Lean axioms.

## Source notes
- In `\xi_n^{rs}`, the printed superscript `B^k` is `B^r`, and `\xi_0^{rs} = 0` (`r < s ∧ 0 < n`).
- In `(3.12)` and `(3.14)`, summands with `k < r` carry the sign `(-1)^{\alpha_k - \alpha_r}`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix
variable {N : ℕ} {α μ : Fin N → ℕ}

/-- Family of alternating-form block coefficients `B r : Fin (α r) → Matrix`. -/
abbrev AltFormFamily {N : ℕ} (α μ : Fin N → ℕ) : Type :=
  ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ

/-- Family of natural-indexed rectangular block sequences `A r s : ℕ → Matrix`. -/
abbrev BlockSeqFamily {N : ℕ} (μ : Fin N → ℕ) : Type :=
  ∀ r s : Fin N, ℕ → Matrix (Fin (μ r)) (Fin (μ s)) ℂ

/-- Family of strictly lower-triangular Toeplitz block parameters (`s < r`). -/
abbrev LowerBlockFamily {N : ℕ} (α μ : Fin N → ℕ) : Type :=
  ∀ r s : Fin N, s < r → Fin (α r) → Matrix (Fin (μ r)) (Fin (μ s)) ℂ

/-- Family of main-diagonal `j = 0` block parameters `A₀ r : Matrix (Fin (μ r)) (Fin (μ r)) ℂ`. -/
abbrev DiagBlockFamily {N : ℕ} (μ : Fin N → ℕ) : Type :=
  ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ

/-- Equality of `(-1 : ℂ)` powers of equal parity. -/
theorem neg_one_pow_eq_of_mod_eq {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]; norm_num

/-- Unique fixed point of a finite-stage strictly-triangular operator `F`. -/
theorem stage_fixedPt_unique {J : Fin N → Fin N → Type*} {Y : ∀ r s, J r s → Type*}
    (F : (∀ r s j, Y r s j) → ∀ r s j, Y r s j) (st : ∀ r s, J r s → ℕ) (B : ℕ)
    (hB : ∀ r s j, st r s j ≤ B) (hstep : ∀ r s j (x y : ∀ r s j, Y r s j),
      (∀ u v k, st u v k < st r s j → x u v k = y u v k) → F x r s j = F y r s j)
    (x₀ : ∀ r s j, Y r s j) :
    F (F^[B + 1] x₀) = F^[B + 1] x₀ ∧ ∀ x, F x = x → x = F^[B + 1] x₀ := by
  have hstab : ∀ n r s j, st r s j = n → ∀ {m₁ m₂}, n + 1 ≤ m₁ → n + 1 ≤ m₂ →
      ∀ x y, (F^[m₁] x) r s j = (F^[m₂] y) r s j := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r s j hj m₁ m₂ hm₁ hm₂ x y
      obtain ⟨k₁, rfl⟩ : ∃ k, m₁ = k + 1 := ⟨m₁ - 1, by omega⟩
      obtain ⟨k₂, rfl⟩ : ∃ k, m₂ = k + 1 := ⟨m₂ - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep r s j _ _ fun u v k hk ↦ ih _ (hj ▸ hk) u v k rfl (by omega) (by omega) x y
  exact ⟨funext fun r ↦ funext fun s ↦ funext fun j ↦ by
      have := hB r s j; simpa only [Function.iterate_succ_apply'] using
        hstab _ r s j rfl (m₁ := B + 1 + 1) (m₂ := B + 1) (by omega) (by omega) x₀ x₀,
    fun x hx ↦ funext fun r ↦ funext fun s ↦ funext fun j ↦ by
      have := hB r s j; have h := hstab _ r s j rfl (m₁ := B + 1) (m₂ := B + 1)
        (by omega) (by omega) x x₀
      rwa [Function.IsFixedPt.iterate hx (B + 1)] at h⟩

/-! ### 1. Flip involutions and alternating-Toeplitz transpose symmetry -/

private lemma blockAntiDiagId_mul_hBlockMatrix_mul {α₁ α₂ m₁ m₂ : ℕ} {R : Type*} [Semiring R]
    (M : Fin α₁ → Fin α₂ → Matrix (Fin m₁) (Fin m₂) R) :
    blockAntiDiagId α₁ m₁ * hBlockMatrix M * blockAntiDiagId α₂ m₂ =
      hBlockMatrix fun a b ↦ M a.rev b.rev := by
  rw [blockAntiDiagId_def, blockAntiDiagId_def, hBlockMatrix_mul, hBlockMatrix_mul]
  congr 1; ext a b : 2; rw [Finset.sum_eq_single b.rev]
  · simp only [Fin.rev_rev, ↓reduceIte, Matrix.mul_one]; rw [Finset.sum_eq_single a.rev] <;>
      [simp; (intro j _ hj; simp [hj.symm]); simp]
  · intro k _ hk; simp [show k.rev ≠ b from fun h ↦ hk (by rw [← h, Fin.rev_rev])]
  · simp

/-- The block anti-diagonal identity `E_α(I_m)` is symmetric. -/
@[simp] theorem blockAntiDiagId_transpose (α m : ℕ) {R : Type*} [Zero R] [One R] :
    (blockAntiDiagId α m : Matrix (Fin (α * m)) (Fin (α * m)) R)ᵀ = blockAntiDiagId α m := by
  rw [blockAntiDiagId_def, hBlockMatrix_transpose]; congr 1; ext j k : 2
  have hrev : k.rev = j ↔ j.rev = k :=
    ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
  split_ifs with h1 h2 h2 <;> [exact Matrix.transpose_one; exact absurd (hrev.mp h1) h2;
    exact absurd (hrev.mpr h2) h1; exact Matrix.transpose_zero]

/-- The block anti-diagonal identity `E_α(I_m)` is an involution: `E_α(I_m)² = 1`. -/
@[simp] theorem blockAntiDiagId_mul_self (α m : ℕ) {R : Type*} [Semiring R] :
    (blockAntiDiagId α m : Matrix (Fin (α * m)) (Fin (α * m)) R) * blockAntiDiagId α m = 1 := by
  rw [blockAntiDiagId_def, hBlockMatrix_mul]
  convert hBlockMatrix_one (α := α) (m := m) (R := R) using 1; congr 1; ext j l : 2
  rw [Finset.sum_eq_single j.rev] <;> [simp [Fin.rev_rev]; (intro k _ hk; simp [hk.symm]); simp]

/-- The block flip matrix `ℱ = ⊕_r E_{α_r}(I_{m_r})` is symmetric. -/
@[simp] theorem altFlipMatrix_transpose (α μ : Fin N → ℕ) :
    (altFlipMatrix α μ)ᵀ = altFlipMatrix α μ := by
  rw [altFlipMatrix_def, blockDiagFin_transpose]; congr 1; funext r
  exact blockAntiDiagId_transpose (α r) (μ r)

/-- The block flip matrix `ℱ = ⊕_r E_{α_r}(I_{m_r})` is an involution: `ℱ * ℱ = 1`. -/
@[simp] theorem altFlipMatrix_mul_self (α μ : Fin N → ℕ) :
    altFlipMatrix α μ * altFlipMatrix α μ = 1 := by
  rw [altFlipMatrix_def, blockDiagFin_mul, show (fun r ↦ (blockAntiDiagId (α r) (μ r) :
      Matrix _ _ ℂ) * blockAntiDiagId (α r) (μ r)) = fun _ ↦ 1 from funext fun r ↦
    blockAntiDiagId_mul_self (α r) (μ r), blockDiagFin_one]

/-- Anti-diagonal conjugation of `(altUpperToeplitz A)ᵀ` yields `(-1)^{α-1-j} (A j)ᵀ` blocks. -/
theorem blockAntiDiagId_mul_altUpperToeplitz_transpose_mul {α m : ℕ} {R : Type*} [Ring R]
    (A : Fin α → Matrix (Fin m) (Fin m) R) :
    blockAntiDiagId α m * (altUpperToeplitz A)ᵀ * blockAntiDiagId α m =
      altUpperToeplitz fun j ↦ ((-1 : R) ^ (α - 1 - (j : ℕ))) • (A j)ᵀ := by
  rw [altUpperToeplitz_def, altUpperToeplitz_def, hBlockMatrix_transpose,
    blockAntiDiagId_mul_hBlockMatrix_mul]; congr 1; ext a b : 2
  have := Fin.val_rev a; have := Fin.val_rev b; split_ifs with hba hab hab
  · rw [show (⟨(a.rev : ℕ) - (b.rev : ℕ), by omega⟩ : Fin α) = ⟨(b : ℕ) - (a : ℕ), by omega⟩
      from Fin.ext (by dsimp only; omega)]; ext x y
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; congr 1
    rw [← pow_add, show (a : ℕ) + (α - 1 - ((b : ℕ) - (a : ℕ))) = (b.rev : ℕ) + 2 * (a : ℕ)
      by omega, pow_add, pow_mul]; simp
  · omega
  · omega
  · exact Matrix.transpose_zero

/-- Under `AltFormCoeffs α μ B`, `E_{α_r}(I_{m_r}) (T_a(B r))ᵀ E_{α_r}(I_{m_r}) = T_a(B r)`. -/
theorem blockAntiDiagId_altUpperToeplitz_transpose_mul {B : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (r : Fin N) :
    blockAntiDiagId (α r) (μ r) * (altUpperToeplitz (B r))ᵀ * blockAntiDiagId (α r) (μ r) =
      altUpperToeplitz (B r) := by
  rw [blockAntiDiagId_mul_altUpperToeplitz_transpose_mul]; congr 1; funext j
  rw [((altFormCoeffs_def α μ B).mp hB).2.2 r j, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Under `AltFormCoeffs α μ B`, the block form matrix `ℬ` satisfies `ℱ ℬᵀ ℱ = ℬ`. -/
theorem altFlipMatrix_mul_altFormMatrix_transpose_mul {B : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) :
    altFlipMatrix α μ * (altFormMatrix B)ᵀ * altFlipMatrix α μ = altFormMatrix B := by
  rw [altFlipMatrix_def, altFormMatrix_def, blockDiagFin_transpose, blockDiagFin_mul,
    blockDiagFin_mul]; congr 1; funext r; exact blockAntiDiagId_altUpperToeplitz_transpose_mul hB r

private lemma altFormMatrix_transpose_eq {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B) :
    (altFormMatrix B)ᵀ = altFlipMatrix α μ * altFormMatrix B * altFlipMatrix α μ := by
  nth_rw 2 [← altFlipMatrix_mul_altFormMatrix_transpose_mul hB]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, altFlipMatrix_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, altFlipMatrix_mul_self, Matrix.mul_one]

/-- Under `AltFormCoeffs α μ B`, `(ℱ Xᵀ ℱ ℬ X)ᵀ = ℱ (ℱ Xᵀ ℱ ℬ X) ℱ`. -/
theorem altFlipMatrix_conj_quadForm_transpose {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (X : Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ) :
    (altFlipMatrix α μ * Xᵀ * altFlipMatrix α μ * altFormMatrix B * X)ᵀ =
      altFlipMatrix α μ * (altFlipMatrix α μ * Xᵀ * altFlipMatrix α μ * altFormMatrix B * X) *
        altFlipMatrix α μ := by
  have hF (M : Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ) :
      altFlipMatrix α μ * (altFlipMatrix α μ * M) = M := by
    rw [← Matrix.mul_assoc, altFlipMatrix_mul_self, Matrix.one_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, altFlipMatrix_transpose,
    altFormMatrix_transpose_eq hB, Matrix.mul_assoc, hF]

/-- A block matrix satisfying `Mᵀ = ε • (ℱ M ℱ)` vanishes iff its upper blocks `r ≤ s` vanish. -/
theorem eq_zero_iff_upperBlocks_of_altFlip_transpose_smul {ε : ℂ}
    (M : ∀ r s : Fin N, Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ)
    (hM : (blockMatrixFin M)ᵀ = ε • (altFlipMatrix α μ * blockMatrixFin M * altFlipMatrix α μ)) :
    blockMatrixFin M = 0 ↔ ∀ r s : Fin N, r ≤ s → M r s = 0 := by
  refine ⟨fun h0 r s _ ↦ blockMatrixFin_ext (h0.trans blockMatrixFin_zero.symm) r s, fun hup ↦ ?_⟩
  rw [← blockMatrixFin_zero]; congr 1; ext r s : 2; by_cases hrs : r ≤ s
  · exact hup r s hrs
  · ext a b; have h := congr_fun (congr_fun hM (blockFinEquiv _ ⟨s, b⟩)) (blockFinEquiv _ ⟨r, a⟩)
    rw [blockMatrixFin_transpose, altFlipMatrix_def, blockDiagFin_mul_blockMatrixFin,
      blockMatrixFin_mul_blockDiagFin, blockMatrixFin_apply, Matrix.smul_apply,
      blockMatrixFin_apply, hup s r (le_of_not_ge hrs), Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_apply, smul_zero, Matrix.transpose_apply] at h; exact h

/-- An `ℱ`-transpose-symmetric block matrix (`Mᵀ = ℱ M ℱ`) vanishes iff upper blocks vanish. -/
theorem eq_zero_iff_upperBlocks_of_altFlip_transpose
    (M : ∀ r s : Fin N, Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ)
    (hM : (blockMatrixFin M)ᵀ = altFlipMatrix α μ * blockMatrixFin M * altFlipMatrix α μ) :
    blockMatrixFin M = 0 ↔ ∀ r s : Fin N, r ≤ s → M r s = 0 :=
  eq_zero_iff_upperBlocks_of_altFlip_transpose_smul (ε := 1) M (by rwa [one_smul])

/-! ### 2. Alternating rectangular Toeplitz blocks and convolution operators -/

private lemma rectUpperToeplitz_eq_single (αr αs mr ms : ℕ) {R : Type*} [Zero R]
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R) :
    rectUpperToeplitz αr αs mr ms A = hBlockMatrix fun j k ↦
      if h : (j : ℕ) + (αs - αr) ≤ (k : ℕ) then A ⟨(k : ℕ) - (j : ℕ) - (αs - αr), by omega⟩
      else 0 := by
  rw [rectUpperToeplitz_def]; congr 1; ext j k : 2
  by_cases hle : αr ≤ αs <;> [simp [hle]; simp [hle, Nat.sub_eq_zero_of_le (le_of_not_ge hle)]]

private lemma sum_fin_Icc_eq {α : ℕ} {M : Type*} [AddCommMonoid M] (p q : ℕ) (hq : q < α)
    (hpq : p ≤ q) (f : Fin α → M) (g : ℕ → M)
    (hfg : ∀ b : Fin α, f b = if p ≤ (b : ℕ) ∧ (b : ℕ) ≤ q then g ((b : ℕ) - p) else 0) :
    ∑ b : Fin α, f b = ∑ l ∈ Finset.range (q - p + 1), g l := by
  simp_rw [hfg, ← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun l hl ↦ (⟨p + l, by rw [Finset.mem_range] at hl; omega⟩ : Fin α))
    (fun l hl ↦ by rw [Finset.mem_range] at hl; simp only [Finset.mem_filter]; exact ⟨by simp,
      by omega⟩) (fun _ _ _ _ h ↦ by simp only [Fin.mk.injEq] at h; omega)
    (fun b hb ↦ ⟨(b : ℕ) - p, by rw [Finset.mem_filter] at hb; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_filter] at hb; exact Fin.ext (by dsimp only; omega)⟩)
    (fun _ _ ↦ congrArg g (by dsimp only; omega))

private lemma sum_fin_Icc_rev_eq {α : ℕ} {M : Type*} [AddCommMonoid M] (p q : ℕ) (hq : q < α)
    (hpq : p ≤ q) (f : Fin α → M) (g : ℕ → M)
    (hfg : ∀ b : Fin α, f b = if p ≤ (b : ℕ) ∧ (b : ℕ) ≤ q then g (q - (b : ℕ)) else 0) :
    ∑ b : Fin α, f b = ∑ i ∈ Finset.range (q - p + 1), g i := by
  rw [sum_fin_Icc_eq p q hq hpq f (fun l ↦ g (q - p - l))]
  · rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; congr 1; omega
  · intro b; rw [hfg b]; split_ifs with hb <;> [congr 1; rfl]; omega

/-- Block upper-triangular Toeplitz matrix built from a sequence family `A r s : ℕ → Matrix`. -/
def blockToeplitzSeq (α μ : Fin N → ℕ) (A : BlockSeqFamily μ) :
    Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ :=
  blockMatrixFin fun r s ↦ rectUpperToeplitz (α r) (α s) (μ r) (μ s) fun i ↦ A r s i

/-- Explicit block-matrix unfolding of `blockToeplitzSeq`. -/
theorem blockToeplitzSeq_def (α μ : Fin N → ℕ) (A : BlockSeqFamily μ) :
    blockToeplitzSeq α μ A =
      blockMatrixFin fun r s ↦ rectUpperToeplitz (α r) (α s) (μ r) (μ s) fun i ↦ A r s i := by rfl

/-- Alternating rectangular upper-triangular Toeplitz block with row sign `(-1)^j`. -/
def altRectUpperToeplitz (αr αs mr ms : ℕ) {R : Type*} [Ring R]
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R) : Matrix (Fin (αr * mr)) (Fin (αs * ms)) R :=
  hBlockMatrix fun j k ↦ if h : (j : ℕ) + (αs - αr) ≤ (k : ℕ) then
    ((-1 : R) ^ (j : ℕ)) • A ⟨(k : ℕ) - (j : ℕ) - (αs - αr), by omega⟩ else 0

/-- Block-entry evaluation of `altRectUpperToeplitz`. -/
@[simp] theorem altRectUpperToeplitz_block_apply {αr αs mr ms : ℕ} {R : Type*} [Ring R]
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R)
    (j : Fin αr) (x : Fin mr) (k : Fin αs) (y : Fin ms) :
    altRectUpperToeplitz αr αs mr ms A (mulFinEquiv αr mr (j, x)) (mulFinEquiv αs ms (k, y)) =
      if h : (j : ℕ) + (αs - αr) ≤ (k : ℕ) then
        ((-1 : R) ^ (j : ℕ)) * A ⟨(k : ℕ) - (j : ℕ) - (αs - αr), by omega⟩ x y else 0 := by
  simp only [altRectUpperToeplitz, hBlockMatrix_apply]; split_ifs <;> simp [smul_eq_mul]

/-- Square `altRectUpperToeplitz` coincides with `altUpperToeplitz`. -/
theorem altRectUpperToeplitz_self {α mr ms : ℕ} {R : Type*} [Ring R]
    (A : Fin α → Matrix (Fin mr) (Fin ms) R) :
    altRectUpperToeplitz α α mr ms (fun i ↦ A ⟨i, by omega⟩) = altUpperToeplitz A := by
  rw [altRectUpperToeplitz, altUpperToeplitz_def]; congr 1; ext j k : 2
  simp only [Nat.sub_self, Nat.add_zero, Nat.sub_zero]

/-- `altRectUpperToeplitz` maps the zero coefficient family to `0`. -/
@[simp] theorem altRectUpperToeplitz_zero (αr αs mr ms : ℕ) {R : Type*} [Ring R] :
    altRectUpperToeplitz αr αs mr ms (0 : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R) = 0 := by
  rw [altRectUpperToeplitz, ← hBlockMatrix_zero]; congr 1; ext j k : 2; split_ifs <;> simp

private lemma altRectUpperToeplitz_add {αr αs mr ms : ℕ} {R : Type*} [Ring R]
    (A B : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R) :
    altRectUpperToeplitz αr αs mr ms (A + B) =
      altRectUpperToeplitz αr αs mr ms A + altRectUpperToeplitz αr αs mr ms B := by
  simp only [altRectUpperToeplitz, hBlockMatrix_add]; congr 1; ext j k : 2
  split_ifs <;> simp [Pi.add_apply, smul_add]

private lemma altRectUpperToeplitz_sum {ι : Type*} {αr αs mr ms : ℕ} {R : Type*} [Ring R]
    (s : Finset ι) (f : ι → Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R) :
    altRectUpperToeplitz αr αs mr ms (∑ x ∈ s, f x) =
      ∑ x ∈ s, altRectUpperToeplitz αr αs mr ms (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, altRectUpperToeplitz_add, ih, Finset.sum_insert ha]

/-- Alternating rectangular Toeplitz matrices are uniquely determined by their first block-row. -/
theorem altRectUpperToeplitz_injective {αr αs mr ms : ℕ} {R : Type*} [Ring R] :
    Function.Injective (altRectUpperToeplitz αr αs mr ms (R := R)) := by
  intro A B hAB; ext ⟨n, hn⟩ x y; simpa [Nat.zero_add] using
    congr_fun (congr_fun (hBlockMatrix_ext hAB ⟨0, by omega⟩ ⟨n + (αs - αr), by omega⟩) x) y

/-- Anti-diagonal conjugation of `(rectUpperToeplitz αk αr mk mr A)ᵀ` transposes blocks. -/
theorem blockAntiDiagId_mul_rectUpperToeplitz_transpose_mul {αr αk mr mk : ℕ}
    {R : Type*} [Semiring R] (A : Fin (min αk αr) → Matrix (Fin mk) (Fin mr) R) :
    blockAntiDiagId αr mr * (rectUpperToeplitz αk αr mk mr A)ᵀ * blockAntiDiagId αk mk =
      rectUpperToeplitz αr αk mr mk fun i ↦ (A ⟨i, by omega⟩)ᵀ := by
  rw [rectUpperToeplitz_eq_single, rectUpperToeplitz_eq_single, hBlockMatrix_transpose,
    blockAntiDiagId_mul_hBlockMatrix_mul]; congr 1; ext a b : 2
  have := Fin.val_rev a; have := Fin.val_rev b
  split_ifs with h1 h2 h2 <;> [(congr 2; exact Fin.ext (by dsimp only; omega)); omega; omega;
    exact Matrix.transpose_zero]

/-- Zero-extended lookup of a finite matrix family `B : Fin α → Matrix` at `idx : ℕ`. -/
def altCoeffAt {α mr ms : ℕ} {R : Type*} [Zero R]
    (B : Fin α → Matrix (Fin mr) (Fin ms) R) (idx : ℕ) : Matrix (Fin mr) (Fin ms) R :=
  if h : idx < α then B ⟨idx, h⟩ else 0

/-- Evaluation of `altCoeffAt B idx` inside `idx < α`. -/
@[simp] theorem altCoeffAt_of_lt {α mr ms : ℕ} {R : Type*} [Zero R]
    (B : Fin α → Matrix (Fin mr) (Fin ms) R) {idx : ℕ} (h : idx < α) :
    altCoeffAt B idx = B ⟨idx, h⟩ := by simp [altCoeffAt, h]

/-- Vanishing of `altCoeffAt B idx` for `α ≤ idx`. -/
@[simp] theorem altCoeffAt_of_ge {α mr ms : ℕ} {R : Type*} [Zero R]
    (B : Fin α → Matrix (Fin mr) (Fin ms) R) {idx : ℕ} (h : α ≤ idx) :
    altCoeffAt B idx = 0 := by simp [altCoeffAt, show ¬ idx < α by omega]

/-- Left-multiplying `rectUpperToeplitz` by `altUpperToeplitz` gives Cauchy-product blocks. -/
theorem altUpperToeplitz_mul_rectUpperToeplitz {αk αs mk ms : ℕ} {R : Type*} [Ring R]
    (B : Fin αk → Matrix (Fin mk) (Fin mk) R) (A : Fin (min αk αs) → Matrix (Fin mk) (Fin ms) R) :
    altUpperToeplitz B * rectUpperToeplitz αk αs mk ms A = altRectUpperToeplitz αk αs mk ms fun n ↦
      ∑ i ∈ Finset.range ((n : ℕ) + 1), altCoeffAt B ((n : ℕ) - i) * altCoeffAt A i := by
  rw [altUpperToeplitz_def, rectUpperToeplitz_eq_single, altRectUpperToeplitz, hBlockMatrix_mul]
  congr 1; ext a c : 2; split_ifs with hac
  · dsimp only; rw [Finset.smul_sum]; set q := (c : ℕ) - (αs - αk)
    conv_rhs => rw [show (c : ℕ) - (a : ℕ) - (αs - αk) = q - (a : ℕ) by omega]
    refine sum_fin_Icc_rev_eq (a : ℕ) q (by omega) (by omega) _ _ fun b ↦ ?_
    by_cases hb : (a : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) ≤ q
    · simp only [hb.1, show (b : ℕ) + (αs - αk) ≤ (c : ℕ) by omega, hb, and_self, ↓reduceDIte,
        ↓reduceIte, Matrix.smul_mul, altCoeffAt_of_lt _ (by omega : q - (a : ℕ) - (q - (b : ℕ)) <
          αk), altCoeffAt_of_lt _ (by omega : q - (b : ℕ) < min αk αs)]
      congr 1; congr 1 <;> exact congrArg _ (Fin.ext (by dsimp only; omega))
    · simp only [hb, ↓reduceIte]; split_ifs <;> [omega; simp; simp; simp]
  · refine Finset.sum_eq_zero fun b _ ↦ ?_; split_ifs <;> [omega; simp; simp; simp]

private lemma rectUpperToeplitz_mul_altUpperToeplitz_of_ge {αr αs mr ms : ℕ} (hle : αs ≤ αr)
    (F : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) ℂ) (Bs : Fin αs → Matrix (Fin ms) (Fin ms) ℂ) :
    rectUpperToeplitz αr αs mr ms F * altUpperToeplitz Bs = altRectUpperToeplitz αr αs mr ms fun n ↦
      ∑ l ∈ Finset.range ((n : ℕ) + 1),
        ((-1 : ℂ) ^ l) • (altCoeffAt F l * altCoeffAt Bs (n - l)) := by
  have hsub : αs - αr = 0 := Nat.sub_eq_zero_of_le hle
  rw [rectUpperToeplitz_eq_single, altUpperToeplitz_def, altRectUpperToeplitz, hBlockMatrix_mul]
  congr 1; ext a c : 2; simp only [hsub, Nat.add_zero, Nat.sub_zero]; split_ifs with hac
  · rw [Finset.smul_sum]; refine sum_fin_Icc_eq (a : ℕ) (c : ℕ) c.2 hac _ _ fun b ↦ ?_
    by_cases hb : (a : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) ≤ (c : ℕ)
    · simp only [hb.1, hb.2, and_self, ↓reduceDIte, ↓reduceIte, Matrix.mul_smul,
        altCoeffAt_of_lt _ (by omega : (b : ℕ) - (a : ℕ) < min αr αs),
        altCoeffAt_of_lt _ (by omega : (c : ℕ) - (a : ℕ) - ((b : ℕ) - (a : ℕ)) < αs),
        smul_smul, ← pow_add, show (a : ℕ) + ((b : ℕ) - (a : ℕ)) = (b : ℕ) by omega]
      congr 1; congr 1; exact congrArg _ (Fin.ext (by dsimp only; omega))
    · simp only [hb, ↓reduceIte]; split_ifs <;> [omega; simp; simp; simp]
  · refine Finset.sum_eq_zero fun b _ ↦ ?_; split_ifs <;> [omega; simp; simp; simp]

/-- Auxiliary triple-product convolution `\Psi_n^{krs}` for integer index `n : ℤ`. -/
def altEqPsi (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (k r s : Fin N) (n : ℤ) :
    Matrix (Fin (μ r)) (Fin (μ s)) ℂ :=
  if n < 0 then 0 else ∑ l ∈ Finset.range (n.toNat + 1), ∑ i ∈ Finset.range (n.toNat - l + 1),
    ((-1 : ℂ) ^ l) • ((A k r l)ᵀ * altCoeffAt (B k) (n.toNat - l - i) * A k s i)

/-- Unfolding characterization of `altEqPsi`. -/
theorem altEqPsi_def (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (k r s : Fin N) (n : ℤ) :
    altEqPsi B A k r s n = if n < 0 then 0 else
      ∑ l ∈ Finset.range (n.toNat + 1), ∑ i ∈ Finset.range (n.toNat - l + 1),
        ((-1 : ℂ) ^ l) • ((A k r l)ᵀ * altCoeffAt (B k) (n.toNat - l - i) * A k s i) := by rfl

/-- `altEqPsi` vanishes at negative integer indices. -/
@[simp] theorem altEqPsi_of_neg (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (k r s : Fin N)
    {n : ℤ} (hn : n < 0) : altEqPsi B A k r s n = 0 := by simp [altEqPsi, hn]

/-- Evaluation of `altEqPsi` at a natural-number index `(m : ℤ)`. -/
@[simp] theorem altEqPsi_natCast (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (k r s : Fin N)
    (m : ℕ) : altEqPsi B A k r s (m : ℤ) = ∑ l ∈ Finset.range (m + 1),
      ∑ i ∈ Finset.range (m - l + 1),
        ((-1 : ℂ) ^ l) • ((A k r l)ᵀ * altCoeffAt (B k) (m - l - i) * A k s i) := by simp [altEqPsi]

private lemma sum_range_triangle_swap {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → ℕ → M) :
    (∑ l ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - l + 1), F l i) =
      ∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - i + 1), F l i := by
  have h (a : ℕ) (ha : a ∈ Finset.range (m + 1)) (G : ℕ → M) :
      ∑ b ∈ Finset.range (m - a + 1), G b =
        ∑ b ∈ Finset.range (m + 1), if a + b ≤ m then G b else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext b; simp at ha ⊢; omega
  rw [Finset.sum_congr rfl fun l hl ↦ h l hl _, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi ↦
    (Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]).trans (h i hi _).symm

/-- Under `AltFormCoeffs α μ B`, `(altEqPsi B A k r s m)ᵀ = (-1)^{α_k+m+1} altEqPsi B A k s r m`. -/
theorem altEqPsi_transpose {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (A : BlockSeqFamily μ) (k r s : Fin N) (m : ℕ) :
    (altEqPsi B A k r s (m : ℤ))ᵀ = ((-1 : ℂ) ^ (α k + m + 1)) • altEqPsi B A k s r (m : ℤ) := by
  have hBT (idx : ℕ) :
      (altCoeffAt (B k) idx)ᵀ = ((-1 : ℂ) ^ (α k + idx + 1)) • altCoeffAt (B k) idx := by
    by_cases hlt : idx < α k
    · rw [altCoeffAt_of_lt _ hlt, ((altFormCoeffs_def α μ B).mp hB).2.2 k ⟨idx, hlt⟩]
      exact congrArg (· • _) (neg_one_pow_eq_of_mod_eq (by dsimp only; omega))
    · rw [altCoeffAt_of_ge _ (le_of_not_gt hlt), Matrix.transpose_zero, smul_zero]
  rw [altEqPsi_natCast, altEqPsi_natCast, Matrix.transpose_sum]
  simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hBT]
  rw [sum_range_triangle_swap, Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl; rw [show m - l - i = m - i - l by omega, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.mul_assoc, smul_smul, smul_smul, ← pow_add, ← pow_add]
  exact congrArg (· • _) (neg_one_pow_eq_of_mod_eq (by omega))

/-- Flipped-transposed rectangular Toeplitz times `ℬ_k 𝒳_{ks}` (`r ≤ s`) via `altEqPsi`. -/
theorem flipRectToeplitz_mul_altBlock_eq (hα : StrictAnti α) (B : AltFormFamily α μ)
    (A : BlockSeqFamily μ) (k r s : Fin N) (hrs : r ≤ s) :
    (blockAntiDiagId (α r) (μ r) *
        (rectUpperToeplitz (α k) (α r) (μ k) (μ r) (fun i ↦ A k r i))ᵀ *
        blockAntiDiagId (α k) (μ k)) *
      (altUpperToeplitz (B k) * rectUpperToeplitz (α k) (α s) (μ k) (μ s) (fun i ↦ A k s i)) =
      altRectUpperToeplitz (α r) (α s) (μ r) (μ s) fun j ↦ ((-1 : ℂ) ^ (α k - α r)) •
        altEqPsi B A k r s (((j : ℕ) : ℤ) - (α k - α r : ℕ) - (α s - α k : ℕ)) := by
  have hsr0 : α s - α r = 0 := Nat.sub_eq_zero_of_le (hα.antitone hrs)
  rw [blockAntiDiagId_mul_rectUpperToeplitz_transpose_mul, altUpperToeplitz_mul_rectUpperToeplitz,
    rectUpperToeplitz_eq_single, altRectUpperToeplitz, altRectUpperToeplitz, hBlockMatrix_mul]
  congr 1; ext a c : 2; simp only [hsr0, Nat.add_zero, Nat.sub_zero]; split_ifs with hac
  · by_cases hge : (α k - α r) + (α s - α k) ≤ (c : ℕ) - (a : ℕ)
    · set m := (c : ℕ) - (a : ℕ) - (α k - α r) - (α s - α k)
      rw [show (((c : ℕ) - (a : ℕ) : ℕ) : ℤ) - (α k - α r : ℕ) - (α s - α k : ℕ) = (m : ℤ)
        by omega, altEqPsi_natCast, Finset.smul_sum, Finset.smul_sum]
      set p := (a : ℕ) + (α k - α r); set q := (c : ℕ) - (α s - α k)
      conv_rhs => rw [show m = q - p by omega]
      refine sum_fin_Icc_eq p q (by omega) (by omega) _ _ fun b ↦ ?_
      by_cases hb : p ≤ (b : ℕ) ∧ (b : ℕ) ≤ q
      · simp only [hb.1, show (b : ℕ) + (α s - α k) ≤ (c : ℕ) by omega, hb, and_self, ↓reduceDIte,
          ↓reduceIte, Matrix.mul_smul, Matrix.mul_sum, Finset.smul_sum,
          show (c : ℕ) - (b : ℕ) - (α s - α k) = q - p - ((b : ℕ) - p) by omega,
          show (b : ℕ) - (a : ℕ) - (α k - α r) = (b : ℕ) - p by omega]
        refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
        rw [altCoeffAt_of_lt _ (by omega : i < min (α k) (α s)), ← Matrix.mul_assoc,
          smul_smul, smul_smul, ← pow_add, ← pow_add]
        exact congrArg (· • _) (neg_one_pow_eq_of_mod_eq (by omega))
      · simp only [hb, ↓reduceIte]; split_ifs <;> [omega; simp; simp; simp]
    · rw [altEqPsi_of_neg _ _ _ _ _ (by omega), smul_zero, smul_zero]
      refine Finset.sum_eq_zero fun b _ ↦ ?_; split_ifs <;> [omega; simp; simp; simp]
  · refine Finset.sum_eq_zero fun b _ ↦ ?_; split_ifs <;> [omega; simp; simp; simp]

/-- Auxiliary diagonal-peeled operator `\xi_n^{rs}` isolating lower-index terms of `altEqPsi`. -/
def altEqXi (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (r s : Fin N) (n : ℕ) :
    Matrix (Fin (μ r)) (Fin (μ s)) ℂ :=
  (∑ l ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (n - l + 1),
      ((-1 : ℂ) ^ l) • ((A r r l)ᵀ * altCoeffAt (B r) (n - l - i) * A r s i)) +
    (∑ i ∈ Finset.range n, (A r r 0)ᵀ * altCoeffAt (B r) (n - i) * A r s i) +
    if r < s ∧ 0 < n then ((-1 : ℂ) ^ n) • ((A r r n)ᵀ * altCoeffAt (B r) 0 * A r s 0) else 0

/-- Unfolding characterization of `altEqXi`. -/
theorem altEqXi_def (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (r s : Fin N) (n : ℕ) :
    altEqXi B A r s n =
      (∑ l ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (n - l + 1),
          ((-1 : ℂ) ^ l) • ((A r r l)ᵀ * altCoeffAt (B r) (n - l - i) * A r s i)) +
        (∑ i ∈ Finset.range n, (A r r 0)ᵀ * altCoeffAt (B r) (n - i) * A r s i) +
        if r < s ∧ 0 < n then
          ((-1 : ℂ) ^ n) • ((A r r n)ᵀ * altCoeffAt (B r) 0 * A r s 0)
        else 0 := by rfl

/-- `altEqXi` vanishes at index `0`. -/
@[simp] theorem altEqXi_zero (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (r s : Fin N) :
    altEqXi B A r s 0 = 0 := by simp [altEqXi]

/-- Combined remainder operator `D_j^{rs}` (`r ≤ s`) in row `0`, column `j` of block `(r, s)`. -/
def altEqD (α : Fin N → ℕ) (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (r s : Fin N) (j : ℕ) :
    Matrix (Fin (μ r)) (Fin (μ s)) ℂ :=
  altEqXi B A r s j +
    (∑ k ∈ Finset.univ.filter (· < r),
      ((-1 : ℂ) ^ (α k - α r)) • altEqPsi B A k r s ((j : ℤ) - α k + α r)) +
    (∑ k ∈ Finset.univ.filter (fun k ↦ r < k ∧ k ≤ s), altEqPsi B A k r s (j : ℕ)) +
    (∑ k ∈ Finset.univ.filter (s < ·), altEqPsi B A k r s ((j : ℤ) - α s + α k))

/-- Unfolding characterization of `altEqD`. -/
theorem altEqD_def (α : Fin N → ℕ) (B : AltFormFamily α μ) (A : BlockSeqFamily μ)
    (r s : Fin N) (j : ℕ) : altEqD α B A r s j = altEqXi B A r s j +
      (∑ k ∈ Finset.univ.filter (· < r),
        ((-1 : ℂ) ^ (α k - α r)) • altEqPsi B A k r s ((j : ℤ) - α k + α r)) +
      (∑ k ∈ Finset.univ.filter (fun k ↦ r < k ∧ k ≤ s), altEqPsi B A k r s (j : ℕ)) +
      (∑ k ∈ Finset.univ.filter (s < ·), altEqPsi B A k r s ((j : ℤ) - α s + α k)) := by rfl

/-- On the diagonal `s = r`, the middle sum `r < k ≤ r` in `altEqD` vanishes. -/
theorem altEqD_diag (α : Fin N → ℕ) (B : AltFormFamily α μ) (A : BlockSeqFamily μ)
    (r : Fin N) (j : ℕ) : altEqD α B A r r j = altEqXi B A r r j +
      (∑ k ∈ Finset.univ.filter (· < r),
        ((-1 : ℂ) ^ (α k - α r)) • altEqPsi B A k r r ((j : ℤ) - α k + α r)) +
      (∑ k ∈ Finset.univ.filter (r < ·), altEqPsi B A k r r ((j : ℤ) - α r + α k)) := by
  rw [altEqD, Finset.sum_eq_zero (s := Finset.univ.filter (fun k ↦ r < k ∧ k ≤ r)) fun k hk ↦
    absurd (lt_of_lt_of_le (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
      (lt_irrefl r), add_zero]

private lemma sum_range_peel_zero_succ {M : Type*} [AddCommGroup M] {j : ℕ} (hj1 : 1 ≤ j)
    (g : ℕ → M) : ∑ l ∈ Finset.range (j + 1), g l = g 0 + (∑ l ∈ Finset.Ico 1 j, g l) + g j := by
  rw [Finset.sum_range_succ, show Finset.range j = insert 0 (Finset.Ico 1 j) from by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]

/-- Decomposition of `altEqPsi B A r r r j` (`j ≥ 1`) into `altEqXi` and `A r r j` terms. -/
theorem altEqPsi_diag_eq_altEqXi_add (B : AltFormFamily α μ) (A : BlockSeqFamily μ) (r : Fin N)
    {j : ℕ} (hj0 : 0 < α r) (hj1 : 1 ≤ j) : altEqPsi B A r r r (j : ℤ) = altEqXi B A r r j +
      ((A r r 0)ᵀ * B r ⟨0, hj0⟩ * A r r j +
        ((-1 : ℂ) ^ j) • ((A r r j)ᵀ * B r ⟨0, hj0⟩ * A r r 0)) := by
  rw [altEqPsi_natCast, sum_range_peel_zero_succ hj1, altEqXi,
    ite_eq_right_iff.mpr fun h ↦ (lt_irrefl r h.1).elim, add_zero]
  simp only [Nat.sub_zero, pow_zero, one_smul, Nat.sub_self]
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    altCoeffAt_of_lt _ hj0]; abel

/-- Decomposition of `altEqPsi B A r r s j` (`r < s`) into `altEqXi` and `(A r r 0)ᵀ B₀ A r s j`. -/
theorem altEqPsi_upper_eq_altEqXi_add (B : AltFormFamily α μ) (A : BlockSeqFamily μ)
    {r s : Fin N} (hrs : r < s) (hj0 : 0 < α r) (j : ℕ) :
    altEqPsi B A r r s (j : ℕ) = altEqXi B A r s j + (A r r 0)ᵀ * B r ⟨0, hj0⟩ * A r s j := by
  by_cases hj : j = 0
  · subst hj; simp [altEqPsi, altCoeffAt_of_lt _ hj0]
  · rw [altEqPsi_natCast, sum_range_peel_zero_succ (Nat.one_le_iff_ne_zero.mpr hj), altEqXi,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hrs, Nat.pos_of_ne_zero hj⟩).elim]
    simp only [Nat.sub_zero, pow_zero, one_smul, Nat.sub_self]
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      altCoeffAt_of_lt _ hj0]; abel

/-- Under `AltFormCoeffs α μ B`, `(altEqD α B A r r j)ᵀ = (-1)^{α_r+j+1} altEqD α B A r r j`. -/
theorem altEqD_diag_transpose {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (A : BlockSeqFamily μ) (r : Fin N) {j : ℕ} (hj1 : 1 ≤ j) :
    (altEqD α B A r r j)ᵀ = ((-1 : ℂ) ^ (α r + j + 1)) • altEqD α B A r r j := by
  have hj0 : 0 < α r := ((altFormCoeffs_def α μ B).mp hB).1 r
  have hB0T : (B r ⟨0, hj0⟩)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B r ⟨0, hj0⟩ := by
    simpa using ((altFormCoeffs_def α μ B).mp hB).2.2 r ⟨0, hj0⟩
  have hXiT : (altEqXi B A r r j)ᵀ = ((-1 : ℂ) ^ (α r + j + 1)) • altEqXi B A r r j := by
    have hPsi := altEqPsi_diag_eq_altEqXi_add B A r hj0 hj1
    set P := (A r r 0)ᵀ * B r ⟨0, hj0⟩ * A r r j +
      ((-1 : ℂ) ^ j) • ((A r r j)ᵀ * B r ⟨0, hj0⟩ * A r r 0)
    have hPT : Pᵀ = ((-1 : ℂ) ^ (α r + j + 1)) • P := by
      dsimp only [P]; rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, hB0T, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        smul_smul, ← pow_add, smul_add, smul_smul, ← pow_add,
        neg_one_pow_eq_of_mod_eq (a := α r - 1) (b := α r + j + 1 + j) (by omega),
        neg_one_pow_eq_of_mod_eq (a := j + (α r - 1)) (b := α r + j + 1) (by omega)]; abel
    rw [eq_sub_of_add_eq hPsi.symm, Matrix.transpose_sub, altEqPsi_transpose hB, hPT, ← smul_sub]
  rw [altEqD_diag, Matrix.transpose_add, Matrix.transpose_add, hXiT, smul_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · rw [Matrix.transpose_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hneg : ((j : ℤ) - α k + α r) < 0
    · rw [altEqPsi_of_neg _ _ _ _ _ hneg, smul_zero, Matrix.transpose_zero, smul_zero]
    · set m := (j + α r) - α k; rw [show ((j : ℤ) - α k + α r) = (m : ℤ) by omega,
        Matrix.transpose_smul, altEqPsi_transpose hB, smul_smul, smul_smul,
        neg_one_pow_eq_of_mod_eq (a := α k + m + 1) (b := α r + j + 1) (by omega), mul_comm]
  · rw [Matrix.transpose_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hneg : ((j : ℤ) - α r + α k) < 0
    · rw [altEqPsi_of_neg _ _ _ _ _ hneg, Matrix.transpose_zero, smul_zero]
    · set m := (j + α k) - α r; rw [show ((j : ℤ) - α r + α k) = (m : ℤ) by omega,
        altEqPsi_transpose hB]; exact congrArg (· • _) (neg_one_pow_eq_of_mod_eq (by omega))

/-- Congruence of `altEqD α B A r s j` (`r ≤ s`) under agreement on predecessor cells. -/
theorem altEqD_congr_pred (hα : StrictAnti α) (B : AltFormFamily α μ)
    {A₁ A₂ : BlockSeqFamily μ} {r s : Fin N} {j : ℕ} (hrs : r ≤ s)
    (hag : ∀ u v idx,
      (v < u ∨ (u ≤ v ∧ v ≤ s ∧ (idx < j ∨ (idx = j ∧ (v : ℕ) - (u : ℕ) < (s : ℕ) - (r : ℕ))))) →
        A₁ u v idx = A₂ u v idx) : altEqD α B A₁ r s j = altEqD α B A₂ r s j := by
  have hPsi {k u v : Fin N} {n : ℤ} (hl : ∀ l : ℕ, (l : ℤ) ≤ n → A₁ k u l = A₂ k u l)
      (hi : ∀ i : ℕ, (i : ℤ) ≤ n → A₁ k v i = A₂ k v i) :
      altEqPsi B A₁ k u v n = altEqPsi B A₂ k u v n := by
    simp only [altEqPsi]; split_ifs with hn
    · rfl
    · refine Finset.sum_congr rfl fun l hlm ↦ Finset.sum_congr rfl fun i him ↦ ?_
      rw [Finset.mem_range] at hlm him; rw [hl l (by omega), hi i (by omega)]
  have hXi : altEqXi B A₁ r s j = altEqXi B A₂ r s j := by
    simp only [altEqXi]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hl; rw [Finset.mem_range] at hi
      rw [hag r r l (Or.inr ⟨le_rfl, hrs, Or.inl hl.2⟩),
        hag r s i (Or.inr ⟨hrs, le_rfl, Or.inl (by omega)⟩)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [hag r r 0 (Or.inr ⟨le_rfl, hrs, Or.inl (by omega)⟩),
        hag r s i (Or.inr ⟨hrs, le_rfl, Or.inl hi⟩)]
    · split_ifs with hc <;> [skip; rfl]; have hrlt : (r : ℕ) < (s : ℕ) := hc.1
      rw [hag r r j (Or.inr ⟨le_rfl, hrs, Or.inr ⟨rfl, by omega⟩⟩),
        hag r s 0 (Or.inr ⟨hrs, le_rfl, Or.inl hc.2⟩)]
  simp only [altEqD, hXi]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun k hk ↦ congrArg _ ?_
    have hkr := (Finset.mem_filter.mp hk).2; have := hα hkr
    exact hPsi (fun l _ ↦ hag k r l (Or.inr ⟨hkr.le, hrs, Or.inl (by omega)⟩))
      (fun i _ ↦ hag k s i (Or.inr ⟨hkr.le.trans hrs, le_rfl, Or.inl (by omega)⟩))
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk' := (Finset.mem_filter.mp hk).2
    refine hPsi (fun l _ ↦ hag k r l (Or.inl hk'.1)) fun i hi ↦ ?_
    rcases lt_or_eq_of_le (Int.ofNat_le.mp hi) with hilt | rfl
    · exact hag k s i (Or.inr ⟨hk'.2, le_rfl, Or.inl hilt⟩)
    · have hrk : (r : ℕ) < (k : ℕ) := hk'.1; have hks : (k : ℕ) ≤ (s : ℕ) := hk'.2
      exact hag k s i (Or.inr ⟨hk'.2, le_rfl, Or.inr ⟨rfl, by omega⟩⟩)
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; have hsk := (Finset.mem_filter.mp hk).2
    exact hPsi (fun l _ ↦ hag k r l (Or.inl (lt_of_le_of_lt hrs hsk)))
      (fun i _ ↦ hag k s i (Or.inl hsk))

/-! ### 3. First block-row reduction and fundamental block-row equations -/

/-- Full `(0, j)` subblock sum in block `(r, s)` (`r ≤ s`) of `ℱ 𝒳ᵀ ℱ ℬ 𝒳`. -/
def altEqRowSum (α : Fin N → ℕ) (B : AltFormFamily α μ) (A : BlockSeqFamily μ)
    (r s : Fin N) (j : ℕ) : Matrix (Fin (μ r)) (Fin (μ s)) ℂ :=
  altEqPsi B A r r s (j : ℕ) +
    (∑ k ∈ Finset.univ.filter (· < r),
      ((-1 : ℂ) ^ (α k - α r)) • altEqPsi B A k r s ((j : ℤ) - α k + α r)) +
    (∑ k ∈ Finset.univ.filter (fun k ↦ r < k ∧ k ≤ s), altEqPsi B A k r s (j : ℕ)) +
    (∑ k ∈ Finset.univ.filter (s < ·), altEqPsi B A k r s ((j : ℤ) - α s + α k))

/-- Explicit four-part block sum unfolding of `altEqRowSum`. -/
theorem altEqRowSum_def (α : Fin N → ℕ) (B : AltFormFamily α μ) (A : BlockSeqFamily μ)
    (r s : Fin N) (j : ℕ) : altEqRowSum α B A r s j = altEqPsi B A r r s (j : ℕ) +
      (∑ k ∈ Finset.univ.filter (· < r),
        ((-1 : ℂ) ^ (α k - α r)) • altEqPsi B A k r s ((j : ℤ) - α k + α r)) +
      (∑ k ∈ Finset.univ.filter (fun k ↦ r < k ∧ k ≤ s), altEqPsi B A k r s (j : ℕ)) +
      (∑ k ∈ Finset.univ.filter (s < ·), altEqPsi B A k r s ((j : ℤ) - α s + α k)) := by rfl

private lemma finset_univ_split_four {M : Type*} [AddCommGroup M] {r s : Fin N}
    (hrs : r ≤ s) (f : Fin N → M) :
    ∑ k : Fin N, f k = f r + (∑ k ∈ Finset.univ.filter (· < r), f k) +
      (∑ k ∈ Finset.univ.filter (fun k ↦ r < k ∧ k ≤ s), f k) +
      (∑ k ∈ Finset.univ.filter (s < ·), f k) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ r) f,
    show Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r)) by
      ext k; simp [le_iff_lt_or_eq, or_comm], Finset.sum_insert (by simp),
    show Finset.univ.filter (fun k ↦ ¬ k ≤ r) = Finset.univ.filter (r < ·) by ext k; simp,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (r < ·)) (· ≤ s) f,
    Finset.filter_filter, show Finset.filter (fun k ↦ ¬ k ≤ s) (Finset.univ.filter (r < ·)) =
      Finset.univ.filter (s < ·) by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact ⟨And.right, fun h ↦ ⟨lt_of_le_of_lt hrs h, h⟩⟩]; abel

/-- Upper blocks `r ≤ s` of `ℱ 𝒳ᵀ ℱ ℬ 𝒳` (`StrictAnti α`) have `altEqRowSum` Toeplitz rows. -/
theorem quadForm_upperBlock_eq (hα : StrictAnti α) (B : AltFormFamily α μ) (A : BlockSeqFamily μ) :
    ∃ Q : ∀ r s : Fin N, Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ,
      altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
          altFormMatrix B * blockToeplitzSeq α μ A = blockMatrixFin Q ∧
      ∀ r s : Fin N, r ≤ s → Q r s = altRectUpperToeplitz (α r) (α s) (μ r) (μ s) fun j ↦
        altEqRowSum α B A r s (j : ℕ) := by
  refine ⟨fun r s ↦ ∑ k : Fin N, (blockAntiDiagId (α r) (μ r) *
      (rectUpperToeplitz (α k) (α r) (μ k) (μ r) (fun i ↦ A k r i))ᵀ *
      blockAntiDiagId (α k) (μ k)) * (altUpperToeplitz (B k) *
      rectUpperToeplitz (α k) (α s) (μ k) (μ s) (fun i ↦ A k s i)), ?_, fun r s hrs ↦ ?_⟩
  · rw [blockToeplitzSeq_def, blockMatrixFin_transpose, altFlipMatrix_def, altFormMatrix_def,
      blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin,
      Matrix.mul_assoc _ (blockDiagFin _) _, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul]
  · simp_rw [flipRectToeplitz_mul_altBlock_eq hα B A _ r s hrs]
    rw [← altRectUpperToeplitz_sum]; congr 1; funext j
    simp only [Finset.sum_apply, altEqRowSum]; rw [finset_univ_split_four hrs]
    have hαsr : α s ≤ α r := hα.antitone hrs
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (by simp [Nat.sub_eq_zero_of_le hαsr]) ?_) ?_) ?_
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := hα (Finset.mem_filter.mp hk).2; congr 2; omega
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := hα (Finset.mem_filter.mp hk).2.1; have := hα.antitone (Finset.mem_filter.mp hk).2.2
      simp [show α k - α r = 0 by omega, show α s - α k = 0 by omega]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; have := hα (Finset.mem_filter.mp hk).2
      rw [show α k - α r = 0 by omega, pow_zero, one_smul]; congr 1; omega

/-- Block-matrix representation of the block-diagonal alternating form matrix `altFormMatrix C`. -/
theorem altFormMatrix_eq_blockMatrixFin (C : AltFormFamily α μ) :
    altFormMatrix C = blockMatrixFin fun r s ↦ if hrs : r = s then
      (altUpperToeplitz (C r)).submatrix id (finCongr (congrArg (fun u ↦ α u * μ u) hrs.symm))
      else 0 := by
  ext i j; obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv (fun u ↦ α u * μ u)).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv (fun u ↦ α u * μ u)).surjective j
  rw [altFormMatrix_def, blockDiagFin_apply, blockMatrixFin_apply]
  split_ifs with hrs <;> [subst hrs; skip] <;> rfl

/-- Extraction of the `(0, j)` `μ r × μ s` subblock from block `(r, s)` of `M`. -/
def blockFirstRowSubblock
    (M : Matrix (Fin (sumDims fun u ↦ α u * μ u)) (Fin (sumDims fun u ↦ α u * μ u)) ℂ)
    (r s : Fin N) (h0r : 0 < α r) (j : Fin (α s)) : Matrix (Fin (μ r)) (Fin (μ s)) ℂ :=
  Matrix.of fun x y ↦
    M (blockFinEquiv (fun u ↦ α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (⟨0, h0r⟩, x)⟩)
      (blockFinEquiv (fun u ↦ α u * μ u) ⟨s, mulFinEquiv (α s) (μ s) (j, y)⟩)

/-- Entrywise evaluation of `blockFirstRowSubblock`. -/
@[simp] theorem blockFirstRowSubblock_apply
    (M : Matrix (Fin (sumDims fun u ↦ α u * μ u)) (Fin (sumDims fun u ↦ α u * μ u)) ℂ)
    (r s : Fin N) (h0r : 0 < α r) (j : Fin (α s)) (x : Fin (μ r)) (y : Fin (μ s)) :
    blockFirstRowSubblock M r s h0r j x y =
      M (blockFinEquiv (fun u ↦ α u * μ u) ⟨r, mulFinEquiv (α r) (μ r) (⟨0, h0r⟩, x)⟩)
        (blockFinEquiv (fun u ↦ α u * μ u) ⟨s, mulFinEquiv (α s) (μ s) (j, y)⟩) := by rfl

private lemma firstBlockRow_quadForm_eq_iff (hα : StrictAnti α) (B C : AltFormFamily α μ)
    (A : BlockSeqFamily μ) {r s : Fin N} (hrs : r ≤ s) (h0r : 0 < α r) (j : Fin (α s)) :
    blockFirstRowSubblock (altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
        altFormMatrix B * blockToeplitzSeq α μ A) r s h0r j =
      blockFirstRowSubblock (altFormMatrix C) r s h0r j ↔ altEqRowSum α B A r s (j : ℕ) =
      if h : r = s then (C r ⟨(j : ℕ), h ▸ j.2⟩).submatrix id (finCongr (congrArg μ h.symm))
      else 0 := by
  obtain ⟨Q, hQ_eq, hQ_upper⟩ := quadForm_upperBlock_eq hα B A
  rw [hQ_eq, altFormMatrix_eq_blockMatrixFin C]
  simp only [← Matrix.ext_iff, blockFirstRowSubblock_apply, blockMatrixFin_apply,
    hQ_upper r s hrs, altRectUpperToeplitz_block_apply, Nat.sub_eq_zero_of_le (hα.antitone hrs),
    Nat.zero_add, zero_le, ↓reduceDIte, Nat.sub_zero, pow_zero, one_mul]
  exact forall₂_congr fun x y ↦ by
    by_cases heq : r = s <;> [subst heq; skip] <;> simp [altUpperToeplitz_block_apply, *]

/-- First block-row reduction: `ℱ 𝒳ᵀ ℱ ℬ 𝒳 = 𝒞` iff upper `(0, j)` subblocks match `𝒞`. -/
theorem altFormEq_iff_firstBlockRow (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C) (A : BlockSeqFamily μ) :
    altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
        altFormMatrix B * blockToeplitzSeq α μ A = altFormMatrix C ↔
      ∀ r s : Fin N, r ≤ s → ∀ (j : Fin (α s)),
        blockFirstRowSubblock (altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
          altFormMatrix B * blockToeplitzSeq α μ A) r s (((altFormCoeffs_def α μ B).mp hB).1 r) j =
        blockFirstRowSubblock (altFormMatrix C) r s (((altFormCoeffs_def α μ B).mp hB).1 r) j := by
  set LHS := altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
    altFormMatrix B * blockToeplitzSeq α μ A
  refine ⟨fun h r s _ j ↦ by rw [h], fun hrow ↦ ?_⟩
  obtain ⟨Q, hQ_eq, hQ_upper⟩ := quadForm_upperBlock_eq hα B A; change LHS = _ at hQ_eq
  set Cblk : ∀ r s : Fin N, Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ := fun r s ↦
    if hrs : r = s then
      (altUpperToeplitz (C r)).submatrix id (finCongr (congrArg (fun u ↦ α u * μ u) hrs.symm))
    else 0
  have hdiff : LHS - altFormMatrix C = blockMatrixFin fun r s ↦ Q r s - Cblk r s := by
    rw [hQ_eq, altFormMatrix_eq_blockMatrixFin C]; ext i j
    obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv _).surjective i
    obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv _).surjective j; simp [Cblk]
  have hsymm : (blockMatrixFin fun r s ↦ Q r s - Cblk r s)ᵀ =
      altFlipMatrix α μ * (blockMatrixFin fun r s ↦ Q r s - Cblk r s) * altFlipMatrix α μ := by
    rw [← hdiff, Matrix.transpose_sub, altFlipMatrix_conj_quadForm_transpose hB,
      altFormMatrix_transpose_eq hC, Matrix.mul_sub, Matrix.sub_mul]
  rw [← sub_eq_zero, hdiff, eq_zero_iff_upperBlocks_of_altFlip_transpose _ hsymm]
  intro r s hrs; rw [sub_eq_zero, hQ_upper r s hrs]
  have htarget : Cblk r s = altRectUpperToeplitz (α r) (α s) (μ r) (μ s) fun j ↦
      if hrs' : r = s then (C r ⟨(j : ℕ), lt_of_lt_of_le j.2 (min_le_left _ _)⟩).submatrix id
        (finCongr (congrArg μ hrs'.symm)) else 0 := by
    dsimp only [Cblk]; by_cases heq : r = s <;> [subst heq; skip]
    · simp only [↓reduceDIte]; exact (altRectUpperToeplitz_self (C r)).symm
    · simp only [heq, ↓reduceDIte]; exact (altRectUpperToeplitz_zero (α r) (α s) (μ r) (μ s)).symm
  rw [htarget]; congr 1; funext ⟨n, hn⟩
  exact (firstBlockRow_quadForm_eq_iff hα B C A hrs _ ⟨n, lt_of_lt_of_le hn (min_le_right _ _)⟩).mp
    (hrow r s hrs _)

/-- Fundamental block-row characterization of `ℱ 𝒳ᵀ ℱ ℬ 𝒳 = 𝒞` for `𝒳 ∈ 𝕋^{α,μ}`. -/
theorem altFormEq_iff_blockRowEqs (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C) (A : BlockSeqFamily μ) :
    altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
        altFormMatrix B * blockToeplitzSeq α μ A = altFormMatrix C ↔
      (∀ r : Fin N, (A r r 0)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A r r 0 =
        C r ⟨0, ((altFormCoeffs_def α μ C).mp hC).1 r⟩) ∧
      (∀ (r : Fin N) (j : ℕ) (hj : j < α r), 1 ≤ j →
        (A r r 0)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A r r j +
          ((-1 : ℂ) ^ j) • ((A r r j)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A r r 0) =
          C r ⟨j, hj⟩ - altEqD α B A r r j) ∧
      (∀ (r s : Fin N), r < s → ∀ (j : ℕ), j < α s →
        (A r r 0)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A r s j =
          -altEqD α B A r s j) := by
  set h0 := ((altFormCoeffs_def α μ B).mp hB).1; rw [altFormEq_iff_firstBlockRow hα hB hC A]
  have hdiag0 (r : Fin N) : altEqRowSum α B A r r 0 = (A r r 0)ᵀ * B r ⟨0, h0 r⟩ * A r r 0 := by
    simp only [altEqRowSum, Nat.cast_zero]
    rw [Finset.sum_eq_zero (fun k hk ↦ by
        have := hα (Finset.mem_filter.mp hk).2
        rw [altEqPsi_of_neg _ _ _ _ _ (by omega), smul_zero]),
      Finset.sum_eq_zero (fun k hk ↦ absurd
        (lt_of_lt_of_le (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2) (lt_irrefl r)),
      Finset.sum_eq_zero (fun k hk ↦ by
        have := hα (Finset.mem_filter.mp hk).2; rw [altEqPsi_of_neg _ _ _ _ _ (by omega)]),
      add_zero, add_zero, add_zero]; simp [altEqPsi, altCoeffAt_of_lt _ (h0 r)]
  have hsub_D (r s : Fin N) (j : ℕ) : altEqRowSum α B A r s j =
      (altEqPsi B A r r s (j : ℕ) - altEqXi B A r s j) + altEqD α B A r s j := by
    simp only [altEqRowSum, altEqD]; abel
  constructor
  · intro hall; refine ⟨fun r ↦ ?_, fun r j hj hj1 ↦ ?_, fun r s hrs j hj ↦ ?_⟩
    · simpa [hdiag0 r] using (firstBlockRow_quadForm_eq_iff hα B C A le_rfl _ ⟨0, h0 r⟩).mp
        (hall r r le_rfl ⟨0, h0 r⟩)
    · have h := (firstBlockRow_quadForm_eq_iff hα B C A le_rfl _ ⟨j, hj⟩).mp
        (hall r r le_rfl ⟨j, hj⟩)
      simp only [↓reduceDIte, finCongr_refl, hsub_D, altEqPsi_diag_eq_altEqXi_add B A r (h0 r) hj1,
        add_sub_cancel_left] at h; exact eq_sub_of_add_eq h
    · have h := (firstBlockRow_quadForm_eq_iff hα B C A hrs.le _ ⟨j, hj⟩).mp
        (hall r s hrs.le ⟨j, hj⟩)
      simp only [ne_of_lt hrs, ↓reduceDIte, hsub_D, altEqPsi_upper_eq_altEqXi_add B A hrs (h0 r) j,
        add_sub_cancel_left] at h; exact eq_neg_of_add_eq_zero_left h
  · rintro ⟨ha, hb1, hb2⟩ r s hrs ⟨j, hj⟩; rw [firstBlockRow_quadForm_eq_iff hα B C A hrs]
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · simp only [↓reduceDIte, finCongr_refl]; by_cases hjz : j = 0
      · subst hjz; rw [hdiag0 r]; exact ha r
      · rw [hsub_D, altEqPsi_diag_eq_altEqXi_add B A r (h0 r) (Nat.one_le_iff_ne_zero.mpr hjz),
          add_sub_cancel_left, hb1 r j hj (Nat.one_le_iff_ne_zero.mpr hjz), sub_add_cancel]; rfl
    · simp only [ne_of_lt hlt, ↓reduceDIte, hsub_D, altEqPsi_upper_eq_altEqXi_add B A hlt (h0 r) j,
        add_sub_cancel_left, hb2 r s hlt j hj, neg_add_cancel]

/-! ### 4. Parity decomposition and infinitesimal tangent block equations -/

/-- Invertibility and two-sided inverse identities for `A₀ᵀ * B₀ * A₀ = C₀` (`IsUnit C₀.det`). -/
theorem pseudoOrth_det_and_inv {m : ℕ} {A₀ B₀ C₀ : Matrix (Fin m) (Fin m) ℂ}
    (hdetC : IsUnit C₀.det) (hA₀ : A₀ᵀ * B₀ * A₀ = C₀) :
    IsUnit A₀.det ∧ (A₀ᵀ * B₀) * (A₀ * C₀⁻¹) = 1 ∧ (A₀ * C₀⁻¹) * (A₀ᵀ * B₀) = 1 := by
  have hmul : (A₀ᵀ * B₀) * (A₀ * C₀⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, hA₀, Matrix.mul_nonsing_inv _ hdetC]
  have hdetA : IsUnit A₀.det := by
    rw [isUnit_iff_ne_zero] at hdetC ⊢; intro h0; apply hdetC
    rw [← hA₀, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul]
  refine ⟨hdetA, hmul, ?_⟩
  rw [← Matrix.mul_one ((A₀ * C₀⁻¹) * (A₀ᵀ * B₀)), ← Matrix.mul_nonsing_inv A₀ hdetA]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B₀ A₀ A₀⁻¹,
    ← Matrix.mul_assoc A₀ᵀ (B₀ * A₀) A₀⁻¹, ← Matrix.mul_assoc A₀ᵀ B₀ A₀, hA₀,
    ← Matrix.mul_assoc C₀⁻¹, Matrix.nonsing_inv_mul _ hdetC, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hdetA]

/-- Exact `ε`-transpose decomposition `U = (1 / 2) • R + W` for `U - ε • Uᵀ = R` (`ε² = 1`). -/
theorem skew_symm_decomp_iff {m : ℕ} {U R W : Matrix (Fin m) (Fin m) ℂ} {ε : ℂ}
    (hε : ε * ε = 1) (hR : Rᵀ = (-ε) • R) :
    (U - ε • Uᵀ = R ∧ W = (1 / 2 : ℂ) • (U + ε • Uᵀ)) ↔
      (Wᵀ = ε • W ∧ U = (1 / 2 : ℂ) • R + W) := by
  constructor
  · rintro ⟨hUR, rfl⟩; refine ⟨?_, ?_⟩
    · ext x y; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(1 / 2 * U y x) * hε
    · rw [← hUR]; ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rintro ⟨hWT, rfl⟩; refine ⟨?_, ?_⟩ <;>
      (rw [Matrix.transpose_add, Matrix.transpose_smul, hR, hWT]; ext x y
       simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul])
    · linear_combination (1 / 2 * R x y - W x y) * hε
    · linear_combination (1 / 4 * R x y - 1 / 2 * W x y) * hε

/-- Existential parameterization of `U - ε • Uᵀ = R` (`ε² = 1`, `Rᵀ = (-ε) • R`). -/
theorem skew_symm_param_iff {m : ℕ} {U R : Matrix (Fin m) (Fin m) ℂ} {ε : ℂ}
    (hε : ε * ε = 1) (hR : Rᵀ = (-ε) • R) :
    U - ε • Uᵀ = R ↔ ∃ Z : Matrix (Fin m) (Fin m) ℂ, Zᵀ = ε • Z ∧ U = (1 / 2 : ℂ) • R + Z :=
  ⟨fun h ↦ ⟨_, (skew_symm_decomp_iff hε hR).mp ⟨h, rfl⟩⟩,
   fun ⟨_, hZ⟩ ↦ ((skew_symm_decomp_iff hε hR).mpr hZ).1⟩

/-- Transpose conjugation identity `(-1)^j (Mᵀ B₀ A₀) = -((-1)^{α_r+j} (A₀ᵀ B₀ M)ᵀ)`. -/
theorem diag_conj_term {m αr j : ℕ} {A₀ B₀ M : Matrix (Fin m) (Fin m) ℂ}
    (hB0T : B₀ᵀ = ((-1 : ℂ) ^ (αr - 1)) • B₀) (hj0 : 0 < αr) :
    ((-1 : ℂ) ^ j) • (Mᵀ * B₀ * A₀) = -(((-1 : ℂ) ^ (αr + j)) • (A₀ᵀ * B₀ * M)ᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB0T,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, smul_smul, ← pow_add]
  ext x y; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    neg_one_pow_eq_of_mod_eq (a := αr + j + (αr - 1)) (b := j + 1) (by omega), pow_succ]; ring

/-- Transpose symmetry of the lower-index Cauchy remainder in the tangent diagonal equation. -/
theorem diagLowerSum_transpose {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (r : Fin N) (D : ℕ → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) {j : ℕ} (hj : j < α r) :
    ((∑ l ∈ Finset.range j, ((-1 : ℂ) ^ l) • ((D l)ᵀ * altCoeffAt (B r) (j - l))) +
      (∑ i ∈ Finset.range j, altCoeffAt (B r) (j - i) * D i))ᵀ =
      ((-1 : ℂ) ^ (α r + j + 1)) •
        ((∑ l ∈ Finset.range j, ((-1 : ℂ) ^ l) • ((D l)ᵀ * altCoeffAt (B r) (j - l))) +
          (∑ i ∈ Finset.range j, altCoeffAt (B r) (j - i) * D i)) := by
  have hBT := ((altFormCoeffs_def α μ B).mp hB).2.2 r
  rw [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_sum, smul_add, add_comm]
  refine congrArg₂ (· + ·) (by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; have hlt : j - i < α r := by omega
      rw [altCoeffAt_of_lt _ hlt, Matrix.transpose_mul, hBT ⟨j - i, hlt⟩, Matrix.mul_smul,
        smul_smul, neg_one_pow_eq_of_mod_eq (a := α r - 1 - (j - i)) (b := (α r + j + 1) + i)
          (by omega), pow_add])
    (by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl; have hlt : j - l < α r := by omega
      rw [altCoeffAt_of_lt _ hlt, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hBT ⟨j - l, hlt⟩, Matrix.smul_mul, smul_smul, ← pow_add,
        neg_one_pow_eq_of_mod_eq (a := l + (α r - 1 - (j - l))) (b := α r + j + 1) (by omega)])

/-- Space of finite block-Toeplitz coefficient families on `(α, μ)`. -/
abbrev ToeplitzCoeffSpace (α μ : Fin N → ℕ) : Type :=
  ∀ r s : Fin N, Fin (min (α r) (α s)) → Matrix (Fin (μ r)) (Fin (μ s)) ℂ

/-- Linear assembly map sending `ToeplitzCoeffSpace α μ` into `𝕋^{α,μ}`. -/
def toeplitzLinearMap (α μ : Fin N → ℕ) :
    ToeplitzCoeffSpace α μ →ₗ[ℂ]
      Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ where
  toFun A := blockMatrixFin fun r s ↦ rectUpperToeplitz (α r) (α s) (μ r) (μ s) (A r s)
  map_add' A₁ A₂ := by
    rw [blockMatrixFin_add]; congr 1; ext r s : 2
    simp only [rectUpperToeplitz_eq_single, hBlockMatrix_add]
    congr 1; ext j k : 2; split_ifs <;> simp [Pi.add_apply]
  map_smul' c A := by
    ext i j; obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv _).surjective i
    obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv _).surjective j
    obtain ⟨⟨_, _⟩, rfl⟩ := (mulFinEquiv (α r) (μ r)).surjective a
    obtain ⟨⟨_, _⟩, rfl⟩ := (mulFinEquiv (α s) (μ s)).surjective b
    simp only [Matrix.smul_apply, blockMatrixFin_apply, rectUpperToeplitz_block_apply,
      Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Action of `toeplitzLinearMap` as `blockMatrixFin` of `rectUpperToeplitz` blocks. -/
@[simp] theorem toeplitzLinearMap_apply (α μ : Fin N → ℕ) (A : ToeplitzCoeffSpace α μ) :
    toeplitzLinearMap α μ A =
      blockMatrixFin fun r s ↦ rectUpperToeplitz (α r) (α s) (μ r) (μ s) (A r s) := by rfl

/-- Infinitesimal tangent submodule in `𝕋^{α,μ}` satisfying `ℱ Yᵀ ℱ ℬ + ℬ Y = 0`. -/
def altFormTangentSubmodule (α μ : Fin N → ℕ) (B : AltFormFamily α μ) :
    Submodule ℂ (Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ)
    where
  carrier := { Y | IsBlockUpperToeplitz α μ Y ∧
    altFlipMatrix α μ * Yᵀ * altFlipMatrix α μ * altFormMatrix B + altFormMatrix B * Y = 0 }
  zero_mem' := ⟨(isBlockUpperToeplitz_def α μ 0).mpr ⟨0, (map_zero (toeplitzLinearMap α μ)).symm⟩,
    by simp⟩
  add_mem' := by
    rintro Y₁ Y₂ ⟨hT₁, h₁⟩ ⟨hT₂, h₂⟩
    obtain ⟨A₁, hY₁⟩ := (isBlockUpperToeplitz_def α μ Y₁).mp hT₁
    obtain ⟨A₂, hY₂⟩ := (isBlockUpperToeplitz_def α μ Y₂).mp hT₂
    refine ⟨(isBlockUpperToeplitz_def α μ _).mpr ⟨A₁ + A₂, by
      rw [hY₁, hY₂, ← toeplitzLinearMap_apply, ← toeplitzLinearMap_apply, ← map_add,
        toeplitzLinearMap_apply]⟩, ?_⟩
    rw [show altFlipMatrix α μ * (Y₁ + Y₂)ᵀ * altFlipMatrix α μ * altFormMatrix B +
        altFormMatrix B * (Y₁ + Y₂) =
      (altFlipMatrix α μ * Y₁ᵀ * altFlipMatrix α μ * altFormMatrix B + altFormMatrix B * Y₁) +
      (altFlipMatrix α μ * Y₂ᵀ * altFlipMatrix α μ * altFormMatrix B + altFormMatrix B * Y₂) by
        simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; abel, h₁, h₂, add_zero]
  smul_mem' := by
    rintro c Y ⟨hT, hY⟩; obtain ⟨A, hYA⟩ := (isBlockUpperToeplitz_def α μ Y).mp hT
    refine ⟨(isBlockUpperToeplitz_def α μ _).mpr ⟨c • A, by
      rw [hYA, ← toeplitzLinearMap_apply, ← map_smul, toeplitzLinearMap_apply]⟩, ?_⟩
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, hY, smul_zero]

/-- Membership predicate for `altFormTangentSubmodule`. -/
@[simp, grind =] theorem mem_altFormTangentSubmodule_iff (α μ : Fin N → ℕ) (B : AltFormFamily α μ)
    (Y : Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ) :
    Y ∈ altFormTangentSubmodule α μ B ↔ IsBlockUpperToeplitz α μ Y ∧
      altFlipMatrix α μ * Yᵀ * altFlipMatrix α μ * altFormMatrix B + altFormMatrix B * Y = 0 := by
  rfl

/-- Characterization of `toeplitzLinearMap α μ A ∈ altFormTangentSubmodule α μ B` by Cauchy sums. -/
theorem tangentCoeff_iff_blockEqs (hα : StrictAnti α) {B : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (A : ToeplitzCoeffSpace α μ) :
    toeplitzLinearMap α μ A ∈ altFormTangentSubmodule α μ B ↔
      ∀ (r s : Fin N), r ≤ s → ∀ (j : ℕ), j < α s →
        (∑ l ∈ Finset.range (j + 1),
            ((-1 : ℂ) ^ l) • ((altCoeffAt (A s r) l)ᵀ * altCoeffAt (B s) (j - l))) +
          (∑ i ∈ Finset.range (j + 1), altCoeffAt (B r) (j - i) * altCoeffAt (A r s) i) = 0 := by
  rw [mem_altFormTangentSubmodule_iff,
    and_iff_right ((isBlockUpperToeplitz_def α μ _).mpr ⟨A, toeplitzLinearMap_apply α μ A⟩)]
  set Y := toeplitzLinearMap α μ A
  set Q : ∀ r s : Fin N, Matrix (Fin (α r * μ r)) (Fin (α s * μ s)) ℂ := fun r s ↦
    ((blockAntiDiagId (α r) (μ r) : Matrix _ _ ℂ) *
      (rectUpperToeplitz (α s) (α r) (μ s) (μ r) (A s r))ᵀ *
      (blockAntiDiagId (α s) (μ s) : Matrix _ _ ℂ)) * altUpperToeplitz (B s) +
      altUpperToeplitz (B r) * rectUpperToeplitz (α r) (α s) (μ r) (μ s) (A r s)
  have hM_eq : altFlipMatrix α μ * Yᵀ * altFlipMatrix α μ * altFormMatrix B +
      altFormMatrix B * Y = blockMatrixFin Q := by
    rw [show Y = _ from toeplitzLinearMap_apply α μ A, altFlipMatrix_def, altFormMatrix_def,
      blockMatrixFin_transpose, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin,
      blockMatrixFin_mul_blockDiagFin, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_add]
  have hsymm : (blockMatrixFin Q)ᵀ = altFlipMatrix α μ * blockMatrixFin Q * altFlipMatrix α μ := by
    have hF (X : Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ) :
        altFlipMatrix α μ * (altFlipMatrix α μ * X) = X := by
      rw [← Matrix.mul_assoc, altFlipMatrix_mul_self, Matrix.one_mul]
    rw [← hM_eq, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, altFlipMatrix_transpose,
      altFormMatrix_transpose_eq hB, Matrix.mul_assoc, hF]; exact add_comm _ _
  have hQ_alt (r s : Fin N) (hrs : r ≤ s) : Q r s = altRectUpperToeplitz (α r) (α s) (μ r) (μ s)
      fun n ↦ (∑ l ∈ Finset.range ((n : ℕ) + 1),
          ((-1 : ℂ) ^ l) • ((altCoeffAt (A s r) l)ᵀ * altCoeffAt (B s) ((n : ℕ) - l))) +
        (∑ i ∈ Finset.range ((n : ℕ) + 1), altCoeffAt (B r) ((n : ℕ) - i) * altCoeffAt (A r s) i) :=
    by dsimp only [Q]; rw [blockAntiDiagId_mul_rectUpperToeplitz_transpose_mul (A s r),
        rectUpperToeplitz_mul_altUpperToeplitz_of_ge (hα.antitone hrs),
        altUpperToeplitz_mul_rectUpperToeplitz, ← altRectUpperToeplitz_add]; congr 1; funext ⟨n, hn⟩
       simp only [Pi.add_apply]; refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l hl ↦ ?_) rfl
       rw [Finset.mem_range] at hl; rw [altCoeffAt_of_lt _ (by omega : l < min (α r) (α s)),
         altCoeffAt_of_lt _ (by omega : l < min (α s) (α r))]
  rw [hM_eq, eq_zero_iff_upperBlocks_of_altFlip_transpose Q hsymm]
  refine ⟨fun hQ r s hrs j hj ↦ ?_, fun heq r s hrs ↦ ?_⟩
  · have := hα.antitone hrs; have h := (hQ_alt r s hrs).symm.trans (hQ r s hrs)
    rw [← altRectUpperToeplitz_zero (α r) (α s) (μ r) (μ s)] at h
    exact congr_fun (altRectUpperToeplitz_injective h) ⟨j, lt_min (by omega) hj⟩
  · rw [hQ_alt r s hrs, ← altRectUpperToeplitz_zero (α r) (α s) (μ r) (μ s)]
    congr 1; funext ⟨j, hj⟩; exact heq r s hrs j (lt_of_lt_of_le hj (min_le_right _ _))

end Papers.arxiv_2512_14871
