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

public import Papers.arxiv_2512_14871.Defs

/-!
# Block Toeplitz, Alternating-Form, Unipotent-Generator, and Permutation Definitions

Block upper-triangular Toeplitz, alternating upper-triangular Toeplitz, and rectangular Toeplitz
matrix builders, alternating-form matrices `ℬ, ℱ`, unipotent generators `(2.8)–(2.9)`, and
block-permutation matrices `Ω_{α,m}`, `Ω`, `Ω_{2,m}(I_α)`, `Ω̃₂` for `arXiv:2512.14871v1`.

## Main declarations

- `Papers.arxiv_2512_14871.upperToeplitz`, `Papers.arxiv_2512_14871.altUpperToeplitz`,
  `Papers.arxiv_2512_14871.rectUpperToeplitz`, `Papers.arxiv_2512_14871.IsBlockUpperToeplitz`:
  block Toeplitz matrices `(2.7)`, alternating Toeplitz matrices `(3.1)`, rectangular Toeplitz
  blocks `(2.6)`, and the carrier predicate of `𝕋^{α,μ}`.
- `Papers.arxiv_2512_14871.AltFormCoeffs`, `Papers.arxiv_2512_14871.altFormMatrix`,
  `Papers.arxiv_2512_14871.altFlipMatrix`, `Papers.arxiv_2512_14871.toeplitzUnipotentWSeq`,
  `Papers.arxiv_2512_14871.toeplitzUnipotentAsZ`,
  `Papers.arxiv_2512_14871.catalanUnipotentCoeff`,
  `Papers.arxiv_2512_14871.toeplitzUnipotentH`: alternating forms `(3.1)` and unipotent
  generators `(2.8)–(2.9)`.
- `Papers.arxiv_2512_14871.permOmega`, `Papers.arxiv_2512_14871.permOmegaDirectSum`,
  `Papers.arxiv_2512_14871.permEvenOdd`, `Papers.arxiv_2512_14871.permBlockEvenOdd`:
  permutation matrices `(4.5)`, `(4.17)`, and `(4.19)`.

## Source correspondence

- Equations `(2.6)–(2.9)`: `rectUpperToeplitz`, `IsBlockUpperToeplitz`, `upperToeplitz`,
  `toeplitzUnipotentAsZ`, `toeplitzUnipotentH`.
- Equations `(3.1)–(3.2)`: `AltFormCoeffs`, `altFormMatrix`,
  `altFlipMatrix`.
- Equations `(4.5)`, `(4.17)–(4.20)`:
  `permOmega`, `permOmegaDirectSum`, `permEvenOdd`, `permBlockEvenOdd`.

## Source notes

- In `toeplitzUnipotentH` (Example 2.4, eqs. `(2.9)–(2.10)`), `F` has size `m_t × m_p`, the
  `(p, t)` block carries `(-1)^{k+1} B_p⁻¹ Fᵀ B_t` rather than `-B_p⁻¹ Fᵀ B_p`, and the diagonal
  blocks carry the alternating sign `(-1)^{nk}` at `j = n(2k + α_p - α_t)`. See `README.md`
  (`## Formalization Notes`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

/-! ### 1. Upper-triangular, alternating, and rectangular Toeplitz matrices -/

section Toeplitz

/-- Square block upper-triangular Toeplitz matrix `T(A₀, ..., A_{n-1})`, where the `(j, k)`
block is `A_{k - j}` for `j ≤ k` and `0` for `j > k`. -/
def upperToeplitz {n mr ms : ℕ} {R : Type*} [Zero R]
    (A : Fin n → Matrix (Fin mr) (Fin ms) R) :
    Matrix (Fin (n * mr)) (Fin (n * ms)) R :=
  hBlockMatrix fun j k =>
    if h : (j : ℕ) ≤ (k : ℕ) then A ⟨(k : ℕ) - (j : ℕ), by omega⟩ else 0

theorem upperToeplitz_def {n mr ms : ℕ} {R : Type*} [Zero R]
    (A : Fin n → Matrix (Fin mr) (Fin ms) R) :
    upperToeplitz A = hBlockMatrix fun j k =>
      if h : (j : ℕ) ≤ (k : ℕ) then A ⟨(k : ℕ) - (j : ℕ), by omega⟩ else 0 :=
  by rfl

@[simp]
theorem upperToeplitz_block_apply {n mr ms : ℕ} {R : Type*} [Zero R]
    (A : Fin n → Matrix (Fin mr) (Fin ms) R) (j : Fin n) (x : Fin mr) (k : Fin n) (y : Fin ms) :
    upperToeplitz A (mulFinEquiv n mr (j, x)) (mulFinEquiv n ms (k, y)) =
      if h : (j : ℕ) ≤ (k : ℕ) then A ⟨(k : ℕ) - (j : ℕ), by omega⟩ x y else 0 := by
  simp only [upperToeplitz, hBlockMatrix_apply]
  split_ifs <;> rfl

/-- Alternating block upper-triangular Toeplitz matrix `T_a(A₀, ..., A_{α-1})`, where the
`(j, k)` block is `(-1)^j A_{k - j}` for `j ≤ k` and `0` for `j > k`. -/
def altUpperToeplitz {α mr ms : ℕ} {R : Type*} [Ring R]
    (A : Fin α → Matrix (Fin mr) (Fin ms) R) :
    Matrix (Fin (α * mr)) (Fin (α * ms)) R :=
  hBlockMatrix fun j k =>
    if h : (j : ℕ) ≤ (k : ℕ) then
      ((-1 : R) ^ (j : ℕ)) • A ⟨(k : ℕ) - (j : ℕ), by omega⟩
    else 0

theorem altUpperToeplitz_def {α mr ms : ℕ} {R : Type*} [Ring R]
    (A : Fin α → Matrix (Fin mr) (Fin ms) R) :
    altUpperToeplitz A = hBlockMatrix fun j k =>
      if h : (j : ℕ) ≤ (k : ℕ) then
        ((-1 : R) ^ (j : ℕ)) • A ⟨(k : ℕ) - (j : ℕ), by omega⟩
      else 0 :=
  by rfl

@[simp]
theorem altUpperToeplitz_block_apply {α mr ms : ℕ} {R : Type*} [Ring R]
    (A : Fin α → Matrix (Fin mr) (Fin ms) R) (j : Fin α) (x : Fin mr) (k : Fin α) (y : Fin ms) :
    altUpperToeplitz A (mulFinEquiv α mr (j, x)) (mulFinEquiv α ms (k, y)) =
      if h : (j : ℕ) ≤ (k : ℕ) then
        ((-1 : R) ^ (j : ℕ)) * A ⟨(k : ℕ) - (j : ℕ), by omega⟩ x y
      else 0 := by
  simp only [altUpperToeplitz, hBlockMatrix_apply]
  split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]

/-- Rectangular upper-triangular Toeplitz block of size `α_r × α_s` with `m_r × m_s` subblocks
`A₀, ..., A_{min(α_r, α_s) - 1}`: `[0, T]` when `α_r < α_s`, `[T; 0]` when `α_r > α_s`, and
`T` when `α_r = α_s`. -/
def rectUpperToeplitz (αr αs mr ms : ℕ) {R : Type*} [Zero R]
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R) :
    Matrix (Fin (αr * mr)) (Fin (αs * ms)) R :=
  hBlockMatrix fun j k =>
    if _hle : αr ≤ αs then
      let off := αs - αr
      if h : (j : ℕ) + off ≤ (k : ℕ) then
        A ⟨(k : ℕ) - (j : ℕ) - off, by omega⟩
      else 0
    else
      if h : (j : ℕ) ≤ (k : ℕ) then
        A ⟨(k : ℕ) - (j : ℕ), by omega⟩
      else 0

theorem rectUpperToeplitz_def (αr αs mr ms : ℕ) {R : Type*} [Zero R]
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R) :
    rectUpperToeplitz αr αs mr ms A = hBlockMatrix fun j k =>
      if _hle : αr ≤ αs then
        if h : (j : ℕ) + (αs - αr) ≤ (k : ℕ) then
          A ⟨(k : ℕ) - (j : ℕ) - (αs - αr), by omega⟩
        else 0
      else
        if h : (j : ℕ) ≤ (k : ℕ) then
          A ⟨(k : ℕ) - (j : ℕ), by omega⟩
        else 0 :=
  by rfl

/-- `rectUpperToeplitz` on `αr = αs` coincides with `upperToeplitz`. -/
theorem rectUpperToeplitz_self {α mr ms : ℕ} {R : Type*} [Zero R]
    (A : Fin α → Matrix (Fin mr) (Fin ms) R) :
    rectUpperToeplitz α α mr ms (fun i => A ⟨i, by omega⟩) = upperToeplitz A := by
  ext p q
  obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv α mr).surjective p
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv α ms).surjective q
  simp only [rectUpperToeplitz, upperToeplitz, hBlockMatrix_apply, le_refl, ↓reduceDIte,
    Nat.sub_self, Nat.add_zero, Nat.sub_zero]

@[simp]
theorem rectUpperToeplitz_block_apply {αr αs mr ms : ℕ} {R : Type*} [Zero R]
    (A : Fin (min αr αs) → Matrix (Fin mr) (Fin ms) R)
    (j : Fin αr) (x : Fin mr) (k : Fin αs) (y : Fin ms) :
    rectUpperToeplitz αr αs mr ms A
      (mulFinEquiv αr mr (j, x)) (mulFinEquiv αs ms (k, y)) =
      if _hle : αr ≤ αs then
        if h : (j : ℕ) + (αs - αr) ≤ (k : ℕ) then
          A ⟨(k : ℕ) - (j : ℕ) - (αs - αr), by omega⟩ x y
        else 0
      else
        if h : (j : ℕ) ≤ (k : ℕ) then
          A ⟨(k : ℕ) - (j : ℕ), by omega⟩ x y
        else 0 := by
  simp only [rectUpperToeplitz, hBlockMatrix_apply]
  split_ifs <;> rfl

theorem rectUpperToeplitz_injective {αr αs mr ms : ℕ} {R : Type*} [Zero R] :
    Function.Injective (rectUpperToeplitz αr αs mr ms (R := R)) := by
  intro A B hAB
  ext ⟨n, hn⟩ x y
  by_cases hle : αr ≤ αs
  · have hn' : n < αr := lt_of_lt_of_le hn (min_le_left _ _)
    have hk : n + (αs - αr) < αs := by omega
    have h0 : 0 < αr := by omega
    have h := hBlockMatrix_ext hAB ⟨0, h0⟩ ⟨n + (αs - αr), hk⟩
    have hxy := congr_fun (congr_fun h x) y
    simpa [hle, Nat.zero_add] using hxy
  · have hn' : n < αs := lt_of_lt_of_le hn (min_le_right _ _)
    have h0 : 0 < αr := by omega
    have h := hBlockMatrix_ext hAB ⟨0, h0⟩ ⟨n, hn'⟩
    have hxy := congr_fun (congr_fun h x) y
    simpa [hle] using hxy

/-- Predicate for `X` having the block upper-triangular Toeplitz structure `(2.6)`. -/
def IsBlockUpperToeplitz {N : ℕ} (α μ : Fin N → ℕ)
    (X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ) : Prop :=
  ∃ (A : ∀ r s : Fin N, Fin (min (α r) (α s)) → Matrix (Fin (μ r)) (Fin (μ s)) ℂ),
    X = blockMatrixFin fun r s => rectUpperToeplitz (α r) (α s) (μ r) (μ s) (A r s)

theorem isBlockUpperToeplitz_def {N : ℕ} (α μ : Fin N → ℕ)
    (X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ) :
    IsBlockUpperToeplitz α μ X ↔
      ∃ (A : ∀ r s : Fin N, Fin (min (α r) (α s)) → Matrix (Fin (μ r)) (Fin (μ s)) ℂ),
        X = blockMatrixFin fun r s => rectUpperToeplitz (α r) (α s) (μ r) (μ s) (A r s) :=
  by rfl

/-- Block anti-diagonal identity matrix `E_α(I_m)` on `Fin (α * m)`. -/
def blockAntiDiagId (α m : ℕ) {R : Type*} [Zero R] [One R] :
    Matrix (Fin (α * m)) (Fin (α * m)) R :=
  hBlockMatrix fun j k => if j.rev = k then (1 : Matrix (Fin m) (Fin m) R) else 0

theorem blockAntiDiagId_def (α m : ℕ) {R : Type*} [Zero R] [One R] :
    (blockAntiDiagId α m : Matrix (Fin (α * m)) (Fin (α * m)) R) =
      hBlockMatrix fun j k => if j.rev = k then (1 : Matrix (Fin m) (Fin m) R) else 0 :=
  by rfl

@[simp]
theorem blockAntiDiagId_block_apply (α m : ℕ) {R : Type*} [Zero R] [One R]
    (j : Fin α) (x : Fin m) (k : Fin α) (y : Fin m) :
    (blockAntiDiagId α m : Matrix (Fin (α * m)) (Fin (α * m)) R)
        (mulFinEquiv α m (j, x)) (mulFinEquiv α m (k, y)) =
      if j.rev = k then (1 : Matrix (Fin m) (Fin m) R) x y else 0 := by
  simp only [blockAntiDiagId, hBlockMatrix_apply]
  split_ifs <;> rfl

/-- Block alternating sign diagonal matrix `F_α(I_m) = ⊕_{j=0}^{α-1} (-1)^j I_m` on
`Fin (α * m)`. -/
def blockAltSignId (α m : ℕ) {R : Type*} [Ring R] :
    Matrix (Fin (α * m)) (Fin (α * m)) R :=
  hBlockMatrix fun j k =>
    if j = k then ((-1 : R) ^ (j : ℕ)) • (1 : Matrix (Fin m) (Fin m) R) else 0

theorem blockAltSignId_def (α m : ℕ) {R : Type*} [Ring R] :
    (blockAltSignId α m : Matrix (Fin (α * m)) (Fin (α * m)) R) =
      hBlockMatrix fun j k =>
        if j = k then ((-1 : R) ^ (j : ℕ)) • (1 : Matrix (Fin m) (Fin m) R) else 0 :=
  by rfl

@[simp]
theorem blockAltSignId_block_apply (α m : ℕ) {R : Type*} [Ring R]
    (j : Fin α) (x : Fin m) (k : Fin α) (y : Fin m) :
    (blockAltSignId α m : Matrix (Fin (α * m)) (Fin (α * m)) R)
        (mulFinEquiv α m (j, x)) (mulFinEquiv α m (k, y)) =
      if j = k then ((-1 : R) ^ (j : ℕ)) * (1 : Matrix (Fin m) (Fin m) R) x y else 0 := by
  simp only [blockAltSignId, hBlockMatrix_apply]
  split_ifs <;> simp [Matrix.smul_apply, smul_eq_mul]

/-- `k`-th block-superdiagonal matrix `N_α^k(X)` having `X` on the `k`-th superdiagonal and zero
elsewhere, on `Fin (α * mr) × Fin (α * ms)`. -/
def blockSuperdiagPow (α mr ms : ℕ) (k : ℕ) {R : Type*} [Zero R]
    (X : Matrix (Fin mr) (Fin ms) R) :
    Matrix (Fin (α * mr)) (Fin (α * ms)) R :=
  hBlockMatrix fun j l => if (l : ℕ) = (j : ℕ) + k then X else 0

theorem blockSuperdiagPow_def (α mr ms : ℕ) (k : ℕ) {R : Type*} [Zero R]
    (X : Matrix (Fin mr) (Fin ms) R) :
    blockSuperdiagPow α mr ms k X =
      hBlockMatrix fun j l => if (l : ℕ) = (j : ℕ) + k then X else 0 :=
  by rfl

@[simp]
theorem blockSuperdiagPow_block_apply (α mr ms : ℕ) (k : ℕ) {R : Type*} [Zero R]
    (X : Matrix (Fin mr) (Fin ms) R) (j : Fin α) (x : Fin mr) (l : Fin α) (y : Fin ms) :
    blockSuperdiagPow α mr ms k X (mulFinEquiv α mr (j, x)) (mulFinEquiv α ms (l, y)) =
      if (l : ℕ) = (j : ℕ) + k then X x y else 0 := by
  simp only [blockSuperdiagPow, hBlockMatrix_apply]
  split_ifs <;> rfl

/-- Compatibility of alternating-Toeplitz form coefficients `(B_j^r)` in `(3.1)`: `α_r ≥ 1`,
`B_0^r` invertible, and `(B_j^r)ᵀ = (-1)^{α_r - 1 - j} B_j^r` (symmetric for `α_r - j` odd,
skew-symmetric for `α_r - j` even). -/
def AltFormCoeffs {N : ℕ} (α μ : Fin N → ℕ)
    (B : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) : Prop :=
  (∀ r, 0 < α r) ∧
    (∀ r (h0 : 0 < α r), IsUnit (B r ⟨0, h0⟩).det) ∧
    ∀ r (j : Fin (α r)),
      (B r j)ᵀ = ((-1 : ℂ) ^ (α r - 1 - (j : ℕ))) • B r j

theorem altFormCoeffs_def {N : ℕ} (α μ : Fin N → ℕ)
    (B : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    AltFormCoeffs α μ B ↔
      (∀ r, 0 < α r) ∧
        (∀ r (h0 : 0 < α r), IsUnit (B r ⟨0, h0⟩).det) ∧
        ∀ r (j : Fin (α r)),
          (B r j)ᵀ = ((-1 : ℂ) ^ (α r - 1 - (j : ℕ))) • B r j :=
  by rfl

/-- Alternating block-diagonal matrix `ℬ = ⊕_r T_a(B_0^r, ..., B_{α_r - 1}^r)`. -/
def altFormMatrix {N : ℕ} {α μ : Fin N → ℕ}
    (B : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  blockDiagFin fun r => altUpperToeplitz (B r)

theorem altFormMatrix_def {N : ℕ} {α μ : Fin N → ℕ}
    (B : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    altFormMatrix B = blockDiagFin fun r => altUpperToeplitz (B r) :=
  by rfl

/-- Block anti-diagonal flip matrix `ℱ = ⊕_r E_{α_r}(I_{m_r})`. -/
def altFlipMatrix {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  blockDiagFin fun r => blockAntiDiagId (α r) (μ r)

theorem altFlipMatrix_def {N : ℕ} (α μ : Fin N → ℕ) :
    altFlipMatrix α μ = blockDiagFin fun r => blockAntiDiagId (α r) (μ r) :=
  by rfl

/-- Recursive `W_j^r` sequence for `Z_j^r`-generated diagonal upper unitriangular Toeplitz matrix
`𝒲` in `(2.8)`: `W_0 = 1` and
`W_{j+1} = B₀⁻¹ (Z_{j+1} - 1/2 ∑_{k=1}^j (-1)^k W_kᵀ B₀ W_{j+1-k})`. -/
noncomputable def toeplitzUnipotentWSeq (αr mr : ℕ)
    (B₀ : Matrix (Fin mr) (Fin mr) ℂ) (Z : ℕ → Matrix (Fin mr) (Fin mr) ℂ) :
    ℕ → Matrix (Fin mr) (Fin mr) ℂ
  | 0 => 1
  | j + 1 =>
    if j + 1 < αr then
      B₀⁻¹ * (Z (j + 1) -
        (1 / 2 : ℂ) • ∑ k ∈ (Finset.Icc 1 j).attach,
          ((-1 : ℂ) ^ (k : ℕ)) • (toeplitzUnipotentWSeq αr mr B₀ Z (k : ℕ))ᵀ * B₀ *
            toeplitzUnipotentWSeq αr mr B₀ Z (j + 1 - (k : ℕ)))
    else 0
termination_by j => j
decreasing_by
  all_goals
    have hk := Finset.mem_Icc.mp k.2
    omega

@[simp]
theorem toeplitzUnipotentWSeq_zero (αr mr : ℕ)
    (B₀ : Matrix (Fin mr) (Fin mr) ℂ) (Z : ℕ → Matrix (Fin mr) (Fin mr) ℂ) :
    toeplitzUnipotentWSeq αr mr B₀ Z 0 = 1 := by
  rw [toeplitzUnipotentWSeq]

theorem toeplitzUnipotentWSeq_succ (αr mr : ℕ)
    (B₀ : Matrix (Fin mr) (Fin mr) ℂ) (Z : ℕ → Matrix (Fin mr) (Fin mr) ℂ) (j : ℕ) :
    toeplitzUnipotentWSeq αr mr B₀ Z (j + 1) =
      if j + 1 < αr then
        B₀⁻¹ * (Z (j + 1) -
          (1 / 2 : ℂ) • ∑ k ∈ Finset.Icc 1 j,
            ((-1 : ℂ) ^ k) • (toeplitzUnipotentWSeq αr mr B₀ Z k)ᵀ * B₀ *
              toeplitzUnipotentWSeq αr mr B₀ Z (j + 1 - k))
      else 0 := by
  conv_lhs => rw [toeplitzUnipotentWSeq]
  split_ifs with h
  · congr 3
    exact Finset.sum_attach (Finset.Icc 1 j) fun k =>
      ((-1 : ℂ) ^ k) • (toeplitzUnipotentWSeq αr mr B₀ Z k)ᵀ * B₀ *
        toeplitzUnipotentWSeq αr mr B₀ Z (j + 1 - k)
  · rfl

/-- Diagonal upper unitriangular Toeplitz matrix `𝒲` generated by `(Z_j^r)` in Example 2.3
(`(2.8)`). -/
noncomputable def toeplitzUnipotentAsZ {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  blockDiagFin fun r => upperToeplitz fun j : Fin (α r) =>
    toeplitzUnipotentWSeq (α r) (μ r) (B₀ r)
      (fun k => if hk : k < α r then Z r ⟨k, hk⟩ else 0) (j : ℕ)

theorem toeplitzUnipotentAsZ_def {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (Z : ∀ r : Fin N, Fin (α r) → Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
    toeplitzUnipotentAsZ α μ B₀ Z =
      blockDiagFin fun r => upperToeplitz fun j : Fin (α r) =>
        toeplitzUnipotentWSeq (α r) (μ r) (B₀ r)
          (fun k => if hk : k < α r then Z r ⟨k, hk⟩ else 0) (j : ℕ) :=
  by rfl

/-- Catalan coefficient `a_n = - (1 / (2^(2n+1) * (n + 1))) * choose (2n) n` from `(2.9)`. -/
noncomputable def catalanUnipotentCoeff (n : ℕ) : ℂ :=
  -((Nat.choose (2 * n) n : ℂ) / ((2 : ℂ) ^ (2 * n + 1) * (n + 1 : ℂ)))

theorem catalanUnipotentCoeff_def (n : ℕ) :
    catalanUnipotentCoeff n =
      -((Nat.choose (2 * n) n : ℂ) / ((2 : ℂ) ^ (2 * n + 1) * (n + 1 : ℂ))) :=
  by rfl

/-- Diagonal block `T_{rr}` (`r ∈ {p, t}`) of the unipotent generator `H_{p,t,k}(F)` in `(2.9)`. -/
noncomputable def toeplitzUnipotentHDiagBlock (αr mr : ℕ) (step k : ℕ)
    (B₀r K : Matrix (Fin mr) (Fin mr) ℂ) :
    Matrix (Fin (αr * mr)) (Fin (αr * mr)) ℂ :=
  upperToeplitz fun j : Fin αr =>
    if (j : ℕ) = 0 then 1
    else if step ∣ (j : ℕ) ∧ 0 < step then
      let n := (j : ℕ) / step
      (catalanUnipotentCoeff (n - 1) * (-1 : ℂ) ^ (n * k)) • (B₀r⁻¹ * K ^ n * B₀r)
    else 0

theorem toeplitzUnipotentHDiagBlock_def (αr mr : ℕ) (step k : ℕ)
    (B₀r K : Matrix (Fin mr) (Fin mr) ℂ) :
    toeplitzUnipotentHDiagBlock αr mr step k B₀r K =
      upperToeplitz fun j : Fin αr =>
        if (j : ℕ) = 0 then 1
        else if step ∣ (j : ℕ) ∧ 0 < step then
          let n := (j : ℕ) / step
          (catalanUnipotentCoeff (n - 1) * (-1 : ℂ) ^ (n * k)) • (B₀r⁻¹ * K ^ n * B₀r)
        else 0 :=
  by rfl

/-- Repaired off-diagonal unipotent generator `H_{p,t,k}(F)` of Example 2.4 (`(2.9)`) for
`p < t` in `Fin N` (`α_t < α_p`), `0 ≤ k < α_t`, and `F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ`. -/
noncomputable def toeplitzUnipotentH {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (p t : Fin N) (_hpt : p < t) (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  let step := 2 * k + (α p - α t)
  let Kp := Fᵀ * B₀ t * F * (B₀ p)⁻¹
  let Kt := B₀ t * F * (B₀ p)⁻¹ * Fᵀ
  let Tpp := toeplitzUnipotentHDiagBlock (α p) (μ p) step k (B₀ p) Kp
  let Ttt := toeplitzUnipotentHDiagBlock (α t) (μ t) step k (B₀ t) Kt
  let Tpt : Matrix (Fin (α p * μ p)) (Fin (α t * μ t)) ℂ :=
    rectUpperToeplitz (α p) (α t) (μ p) (μ t) fun j =>
      if (j : ℕ) = k then ((-1 : ℂ) ^ (k + 1)) • ((B₀ p)⁻¹ * Fᵀ * B₀ t) else 0
  let Ttp : Matrix (Fin (α t * μ t)) (Fin (α p * μ p)) ℂ :=
    rectUpperToeplitz (α t) (α p) (μ t) (μ p) fun j =>
      if (j : ℕ) = k then F else 0
  blockMatrixFin fun r s =>
    if hrp : r = p then
      if hsp : s = p then
        Tpp.submatrix (finCongr (congrArg (fun u => α u * μ u) hrp))
          (finCongr (congrArg (fun u => α u * μ u) hsp))
      else if hst : s = t then
        Tpt.submatrix (finCongr (congrArg (fun u => α u * μ u) hrp))
          (finCongr (congrArg (fun u => α u * μ u) hst))
      else 0
    else if hrt : r = t then
      if hsp : s = p then
        Ttp.submatrix (finCongr (congrArg (fun u => α u * μ u) hrt))
          (finCongr (congrArg (fun u => α u * μ u) hsp))
      else if hst : s = t then
        Ttt.submatrix (finCongr (congrArg (fun u => α u * μ u) hrt))
          (finCongr (congrArg (fun u => α u * μ u) hst))
      else 0
    else if hrs : r = s then
      (1 : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ).submatrix id
        (finCongr (congrArg (fun u => α u * μ u) hrs.symm))
    else 0

theorem toeplitzUnipotentH_def {N : ℕ} (α μ : Fin N → ℕ)
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (p t : Fin N) (hpt : p < t) (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ) :
    toeplitzUnipotentH α μ B₀ p t hpt k F =
      let step := 2 * k + (α p - α t)
      let Kp := Fᵀ * B₀ t * F * (B₀ p)⁻¹
      let Kt := B₀ t * F * (B₀ p)⁻¹ * Fᵀ
      let Tpp := toeplitzUnipotentHDiagBlock (α p) (μ p) step k (B₀ p) Kp
      let Ttt := toeplitzUnipotentHDiagBlock (α t) (μ t) step k (B₀ t) Kt
      let Tpt : Matrix (Fin (α p * μ p)) (Fin (α t * μ t)) ℂ :=
        rectUpperToeplitz (α p) (α t) (μ p) (μ t) fun j =>
          if (j : ℕ) = k then ((-1 : ℂ) ^ (k + 1)) • ((B₀ p)⁻¹ * Fᵀ * B₀ t) else 0
      let Ttp : Matrix (Fin (α t * μ t)) (Fin (α p * μ p)) ℂ :=
        rectUpperToeplitz (α t) (α p) (μ t) (μ p) fun j =>
          if (j : ℕ) = k then F else 0
      blockMatrixFin fun r s =>
        if hrp : r = p then
          if hsp : s = p then
            Tpp.submatrix (finCongr (congrArg (fun u => α u * μ u) hrp))
              (finCongr (congrArg (fun u => α u * μ u) hsp))
          else if hst : s = t then
            Tpt.submatrix (finCongr (congrArg (fun u => α u * μ u) hrp))
              (finCongr (congrArg (fun u => α u * μ u) hst))
          else 0
        else if hrt : r = t then
          if hsp : s = p then
            Ttp.submatrix (finCongr (congrArg (fun u => α u * μ u) hrt))
              (finCongr (congrArg (fun u => α u * μ u) hsp))
          else if hst : s = t then
            Ttt.submatrix (finCongr (congrArg (fun u => α u * μ u) hrt))
              (finCongr (congrArg (fun u => α u * μ u) hst))
          else 0
        else if hrs : r = s then
          (1 : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ).submatrix id
            (finCongr (congrArg (fun u => α u * μ u) hrs.symm))
        else 0 :=
  by rfl

end Toeplitz

/-! ### 2. Permutation matrices `Ω_{α,m}`, `Ω`, `Ω_{2,m}(I_α)`, `Ω̃₂` -/

section Permutations

/-- Equivalence realizing `Ω_{α,m}`: maps `(j, k) : Fin m × Fin α` to `(k, j) : Fin α × Fin m`, so
`Ω_{α,m}ᵀ X Ω_{α,m}` turns `m × m` blocks of `α × α` subblocks into `α × α` blocks of
`m × m` subblocks (Lemma 4.3). -/
@[expose]
def permOmegaEquiv (α m : ℕ) : Fin (m * α) ≃ Fin (α * m) :=
  (mulFinEquiv m α).symm.trans ((Equiv.prodComm (Fin m) (Fin α)).trans (mulFinEquiv α m))

/-- Permutation matrix `Ω_{α,m}` over a semiring `R`. -/
def permOmega (α m : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (m * α)) (Fin (α * m)) R :=
  Matrix.of fun p q => if permOmegaEquiv α m p = q then 1 else 0

@[simp]
theorem permOmega_apply (α m : ℕ) (R : Type*) [Zero R] [One R]
    (p : Fin (m * α)) (q : Fin (α * m)) :
    permOmega α m R p q = if permOmegaEquiv α m p = q then 1 else 0 :=
  by rfl

@[simp]
theorem permOmega_transpose_mul_self (α m : ℕ) (R : Type*) [Semiring R] :
    (permOmega α m R)ᵀ * permOmega α m R = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permOmega_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((permOmegaEquiv α m).symm q₁)]
  · simp
  · intro p _ hp
    have hne : permOmegaEquiv α m p ≠ q₁ := fun h =>
      hp (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

@[simp]
theorem permOmega_mul_transpose_self (α m : ℕ) (R : Type*) [Semiring R] :
    permOmega α m R * (permOmega α m R)ᵀ = 1 := by
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permOmega_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (permOmegaEquiv α m p₁)]
  · simp [EmbeddingLike.apply_eq_iff_eq, eq_comm]
  · intro q _ hq
    simp [hq.symm]
  · simp

/-- Equivalence realizing `Ω = ⊕_r Ω_{α_r, m_r}`. -/
@[expose]
def permOmegaDirectSumEquiv {N : ℕ} (α μ : Fin N → ℕ) :
    Fin (sumDims fun r => μ r * α r) ≃ Fin (sumDims fun r => α r * μ r) :=
  (blockFinEquiv fun r => μ r * α r).symm.trans <|
    (Equiv.sigmaCongrRight fun r => permOmegaEquiv (α r) (μ r)).trans <|
      (blockFinEquiv fun r => α r * μ r)

/-- Direct sum `Ω = ⊕_r Ω_{α_r, m_r}` between `Fin (sumDims (m_r * α_r))` and
`Fin (sumDims (α_r * m_r))`. -/
def permOmegaDirectSum {N : ℕ} (α μ : Fin N → ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (sumDims fun r => μ r * α r)) (Fin (sumDims fun r => α r * μ r)) R :=
  Matrix.of fun i j => if permOmegaDirectSumEquiv α μ i = j then 1 else 0

@[simp]
theorem permOmegaDirectSum_apply {N : ℕ} (α μ : Fin N → ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin (sumDims fun r => μ r * α r)) (j : Fin (sumDims fun r => α r * μ r)) :
    permOmegaDirectSum α μ R i j =
      if permOmegaDirectSumEquiv α μ i = j then 1 else 0 :=
  by rfl

@[simp]
theorem permOmegaDirectSum_transpose_mul_self {N : ℕ} (α μ : Fin N → ℕ) (R : Type*)
    [Semiring R] :
    (permOmegaDirectSum α μ R)ᵀ * permOmegaDirectSum α μ R = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permOmegaDirectSum_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((permOmegaDirectSumEquiv α μ).symm j₁)]
  · simp
  · intro i _ hi
    have hne : permOmegaDirectSumEquiv α μ i ≠ j₁ := fun h =>
      hi (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

@[simp]
theorem permOmegaDirectSum_mul_transpose_self {N : ℕ} (α μ : Fin N → ℕ) (R : Type*)
    [Semiring R] :
    permOmegaDirectSum α μ R * (permOmegaDirectSum α μ R)ᵀ = 1 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permOmegaDirectSum_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (permOmegaDirectSumEquiv α μ i₁)]
  · simp [EmbeddingLike.apply_eq_iff_eq, eq_comm]
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- Equivalence realizing `Ω_{2,m}(I_α)`: maps `Fin (m * (2 * α))` to `Fin (m * α + m * α)` by
grouping all first (`0`) `α`-blocks across `m` copies before all second (`1`) `α`-blocks. -/
@[expose]
def permEvenOddEquiv (m α : ℕ) : Fin (m * (2 * α)) ≃ Fin (m * α + m * α) :=
  (mulFinEquiv m (2 * α)).symm.trans <|
    (Equiv.prodCongr (Equiv.refl (Fin m)) (twoMulFinEquiv α).symm).trans <|
      (Equiv.prodSumDistrib (Fin m) (Fin α) (Fin α)).trans <|
        (Equiv.sumCongr (mulFinEquiv m α) (mulFinEquiv m α)).trans <|
          finSumFinEquiv

/-- Permutation matrix `Ω_{2,m}(I_α)` separating the `+λ` and `-λ` Jordan blocks inside a
single multiplicity group `(α_r, m_r)`. -/
def permEvenOdd (m α : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (m * (2 * α))) (Fin (m * α + m * α)) R :=
  Matrix.of fun i j => if permEvenOddEquiv m α i = j then 1 else 0

@[simp]
theorem permEvenOdd_apply (m α : ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin (m * (2 * α))) (j : Fin (m * α + m * α)) :
    permEvenOdd m α R i j = if permEvenOddEquiv m α i = j then 1 else 0 :=
  by rfl

@[simp]
theorem permEvenOdd_transpose_mul_self (m α : ℕ) (R : Type*) [Semiring R] :
    (permEvenOdd m α R)ᵀ * permEvenOdd m α R = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permEvenOdd_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((permEvenOddEquiv m α).symm j₁)]
  · simp
  · intro i _ hi
    have hne : permEvenOddEquiv m α i ≠ j₁ := fun h =>
      hi (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

@[simp]
theorem permEvenOdd_mul_transpose_self (m α : ℕ) (R : Type*) [Semiring R] :
    permEvenOdd m α R * (permEvenOdd m α R)ᵀ = 1 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permEvenOdd_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (permEvenOddEquiv m α i₁)]
  · simp [EmbeddingLike.apply_eq_iff_eq, eq_comm]
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- Equivalence realizing `Ω̃₂`: maps `Σ r : Fin N, Fin (μ r * α r + μ r * α r)` to
`(Σ r : Fin N, Fin (μ r * α r)) ⊕ (Σ r : Fin N, Fin (μ r * α r))`. -/
@[expose]
def permBlockEvenOddEquiv {N : ℕ} (α μ : Fin N → ℕ) :
    Fin (sumDims fun r => μ r * α r + μ r * α r) ≃
      Fin (sumDims (fun r => μ r * α r) + sumDims (fun r => μ r * α r)) :=
  (blockFinEquiv fun r => μ r * α r + μ r * α r).symm.trans <|
    (Equiv.sigmaCongrRight fun r =>
      (finSumFinEquiv (m := μ r * α r) (n := μ r * α r)).symm).trans <|
      (Equiv.sigmaSumDistrib (fun r => Fin (μ r * α r)) (fun r => Fin (μ r * α r))).trans <|
        (Equiv.sumCongr (blockFinEquiv fun r => μ r * α r)
          (blockFinEquiv fun r => μ r * α r)).trans <|
          finSumFinEquiv

/-- Permutation matrix `Ω̃₂` collecting all `+λ` blocks before all `-λ` blocks. -/
def permBlockEvenOdd {N : ℕ} (α μ : Fin N → ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (sumDims fun r => μ r * α r + μ r * α r))
      (Fin (sumDims (fun r => μ r * α r) + sumDims (fun r => μ r * α r))) R :=
  Matrix.of fun i j => if permBlockEvenOddEquiv α μ i = j then 1 else 0

@[simp]
theorem permBlockEvenOdd_apply {N : ℕ} (α μ : Fin N → ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin (sumDims fun r => μ r * α r + μ r * α r))
    (j : Fin (sumDims (fun r => μ r * α r) + sumDims (fun r => μ r * α r))) :
    permBlockEvenOdd α μ R i j =
      if permBlockEvenOddEquiv α μ i = j then 1 else 0 :=
  by rfl

@[simp]
theorem permBlockEvenOdd_transpose_mul_self {N : ℕ} (α μ : Fin N → ℕ) (R : Type*) [Semiring R] :
    (permBlockEvenOdd α μ R)ᵀ * permBlockEvenOdd α μ R = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permBlockEvenOdd_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((permBlockEvenOddEquiv α μ).symm j₁)]
  · simp
  · intro i _ hi
    have hne : permBlockEvenOddEquiv α μ i ≠ j₁ := fun h =>
      hi (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

@[simp]
theorem permBlockEvenOdd_mul_transpose_self {N : ℕ} (α μ : Fin N → ℕ) (R : Type*) [Semiring R] :
    permBlockEvenOdd α μ R * (permBlockEvenOdd α μ R)ᵀ = 1 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permBlockEvenOdd_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (permBlockEvenOddEquiv α μ i₁)]
  · simp [EmbeddingLike.apply_eq_iff_eq, eq_comm]
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- Conjugating a matrix by a rectangular permutation matrix `P_ij = δ(e i = j)` coincides with
reindexing along `e`. -/
theorem perm_transpose_mul_mul {n₁ n₂ m₁ m₂ : ℕ} {R : Type*} [Semiring R]
    (e₁ : Fin n₁ ≃ Fin m₁) (e₂ : Fin n₂ ≃ Fin m₂)
    (P₁ : Matrix (Fin n₁) (Fin m₁) R) (P₂ : Matrix (Fin n₂) (Fin m₂) R)
    (hP₁ : ∀ i j, P₁ i j = if e₁ i = j then 1 else 0)
    (hP₂ : ∀ i j, P₂ i j = if e₂ i = j then 1 else 0)
    (X : Matrix (Fin n₁) (Fin n₂) R) :
    P₁ᵀ * X * P₂ = X.submatrix e₁.symm e₂.symm := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hP₁, hP₂, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e₂.symm b)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (e₁.symm a)]
    · simp
    · intro i _ hi
      have hne : e₁ i ≠ a := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · simp
  · intro j _ hj
    have hne : e₂ j ≠ b := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

end Permutations

end Papers.arxiv_2512_14871
