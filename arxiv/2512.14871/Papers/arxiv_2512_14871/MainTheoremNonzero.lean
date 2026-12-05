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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2512_14871.HopfDimension
public import Papers.arxiv_2512_14871.TransitionAndGeneric

/-!
# Main Theorem Part 1 (Nonzero Eigenvalue Pairs) and Orbit Codimension

Proves Theorem 2.5(1) (`\label{stabw1}`, `(4.14)–(4.26)`) and Remark 2.6(ii) of
`arXiv:2512.14871v1`: for `α₁ > ⋯ > α_N`, `Σ_{𝒦_λ}` (`λ ≠ 0`) and `Σ_{𝒪_λ}` (`e^λ ≠ ±1`)
coincide, conjugate via `stabw1Psi` onto `𝕏 = {𝒳 ⊕ (𝒳⁻¹)ᵀ | 𝒳 ∈ 𝕋^{α,μ}} ≃* 𝕋^{α,μ}`, and have
Lie/Krull dimension `∑_r m_r (α_r m_r + 2 ∑_{s < r} α_r m_s)`.
-/

public section
open scoped Matrix ComplexOrder
namespace Papers.arxiv_2512_14871
open Matrix

private abbrev DMat {N : ℕ} (μ d : Fin N → ℕ) :=
  Matrix (Fin (sumDims fun r => μ r * d r)) (Fin (sumDims fun r => μ r * d r)) ℂ
private abbrev SMat {N : ℕ} (α μ : Fin N → ℕ) :=
  Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ
private def dd {N : ℕ} (μ d : Fin N → ℕ) (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) : DMat μ d :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) => if j = k then F r else 0
private theorem dd_mul {N : ℕ} {μ d : Fin N → ℕ} (F G : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    dd μ d F * dd μ d G = dd μ d (fun r => F r * G r) := by
  simp only [dd, blockDiagFin_mul]; congr 1; funext r; rw [hBlockMatrix_mul]
  congr 1; funext j k; rw [Finset.sum_eq_single j] <;>
    [(by_cases h : j = k <;> simp [h]); (intro _ _ h; simp [h.symm]); simp]
private theorem dd_T {N : ℕ} {μ d : Fin N → ℕ} (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    (dd μ d F)ᵀ = dd μ d (fun r => (F r)ᵀ) := by
  simp only [dd, blockDiagFin_transpose]; congr 1; funext r; rw [hBlockMatrix_transpose]
  ext p q; obtain ⟨⟨j, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective p
  obtain ⟨⟨k, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective q
  by_cases h : j = k <;> [subst h; skip] <;> simp [*, Ne.symm]
private theorem dd_one {N : ℕ} (μ d : Fin N → ℕ) : dd μ d (fun _ => 1) = 1 := by
  simp only [dd, hBlockMatrix_one, blockDiagFin_one]
private theorem dd_zero {N : ℕ} (μ d : Fin N → ℕ) : dd μ d (fun _ => 0) = 0 := by
  ext i j; obtain ⟨⟨r, p⟩, rfl⟩ := (blockFinEquiv _).surjective i
  obtain ⟨⟨s, q⟩, rfl⟩ := (blockFinEquiv _).surjective j
  obtain ⟨⟨a, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective p
  obtain ⟨⟨b, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective q
  by_cases h : r = s <;> [subst h; skip] <;> (try by_cases h' : a = b) <;> simp [dd, *]
private theorem dd_smul {N : ℕ} (μ d : Fin N → ℕ) (c : ℂ)
    (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) : dd μ d (fun r => c • F r) = c • dd μ d F := by
  rw [dd, dd, blockDiagFin_smul]; congr 1; funext r; ext p q
  obtain ⟨⟨j, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective p
  obtain ⟨⟨k, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective q; by_cases h : j = k <;> simp [h]
private theorem dd_neg {N : ℕ} (μ d : Fin N → ℕ) (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    -dd μ d F = dd μ d (fun r => -F r) := by
  rw [← neg_one_smul ℂ, ← dd_smul]; exact congrArg (dd μ d) (funext fun _ => neg_one_smul _ _)

/-! ### 1. Canonical normal forms `𝒦_λ` and `𝒪_λ` -/

/-- Ambient dimension identity `∑ r, μ r * (2 * α r) = (∑ r, α r * μ r) + (∑ r, α r * μ r)`. -/
theorem nonzeroFormDim_eq {N : ℕ} (α μ : Fin N → ℕ) :
    sumDims (fun r => μ r * (2 * α r)) =
      sumDims (fun r => α r * μ r) + sumDims (fun r => α r * μ r) := by
  simp only [sumDims_def, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Canonical skew-symmetric normal form `𝒦_λ = ⨁_r (⨁_{j=1}^{m_r} K_{α_r}(λ))` (`(4.14)`). -/
noncomputable def skewNonzeroForm {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    Matrix (Fin (sumDims fun r => μ r * (2 * α r)))
      (Fin (sumDims fun r => μ r * (2 * α r))) ℂ :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
    if j = k then skewCanonicalPair (α r) lam else 0

/-- Unfolding characterization of `skewNonzeroForm`. -/
theorem skewNonzeroForm_def {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    skewNonzeroForm α μ lam = blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
      if j = k then skewCanonicalPair (α r) lam else 0 := by rfl

/-- Canonical orthogonal normal form `𝒪_λ = exp(𝒦_λ)` for nonzero paired eigenvalues. -/
noncomputable def orthNonzeroForm {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    Matrix (Fin (sumDims fun r => μ r * (2 * α r)))
      (Fin (sumDims fun r => μ r * (2 * α r))) ℂ :=
  NormedSpace.exp (skewNonzeroForm α μ lam)

/-- Unfolding characterization of `orthNonzeroForm`. -/
theorem orthNonzeroForm_def {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    orthNonzeroForm α μ lam = NormedSpace.exp (skewNonzeroForm α μ lam) := by rfl

private theorem exp_sub_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix n n ℂ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  have hpow : ∀ k : ℕ, (A.submatrix e e) ^ k = (A ^ k).submatrix e e := fun k => by
    induction k with | zero => simp [Matrix.submatrix_one_equiv] | succ k ih =>
      rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]
  have hts : ∀ f : ℕ → Matrix n n ℂ, (∑' k, f k).submatrix e e = ∑' k, (f k).submatrix e e :=
    fun f => Function.LeftInverse.map_tsum f (g := Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm)
      (continuous_id.matrix_reindex e.symm e.symm) (g' := Matrix.reindexLinearEquiv ℂ ℂ e e)
      (continuous_id.matrix_reindex e e) (fun _ => by ext; simp)
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]; dsimp only; rw [hts]
  exact tsum_congr fun k => by ext; simp [hpow]
private theorem exp_bd {N : ℕ} {dims : Fin N → ℕ}
    (M : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) ℂ) :
    NormedSpace.exp (blockDiagFin M) = blockDiagFin (fun r => NormedSpace.exp (M r)) := by
  have hbd : ∀ B : ∀ r, Matrix (Fin (dims r)) (Fin (dims r)) ℂ, blockDiagFin B =
      (Matrix.blockDiagonal' B).submatrix (blockFinEquiv dims).symm (blockFinEquiv dims).symm :=
    fun B => by
      ext u v; obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv dims).surjective u
      obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv dims).surjective v
      simp only [blockDiagFin_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.blockDiagonal'_apply]; split_ifs with h <;> [subst h; skip] <;> rfl
  rw [hbd M, hbd, exp_sub_eq, Matrix.exp_blockDiagonal']
  refine congrArg (fun f => (Matrix.blockDiagonal' f).submatrix _ _) (funext fun r => ?_)
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  let _ := fun s => Matrix.linftyOpNormedRing (n := Fin (dims s)) (α := ℂ)
  let _ := fun s => Matrix.linftyOpNormedAlgebra (n := Fin (dims s)) (R := ℚ) (α := ℂ)
  let _ := fun s => Matrix.linftyOpCompleteSpace (R := ℂ) (p := Fin (dims s)) (q := Fin (dims s))
  have hs : Summable (fun (k : ℕ) (s : Fin N) => (k.factorial : ℚ)⁻¹ • M s ^ k) :=
    Pi.summable.mpr fun s => by
      have h := @NormedSpace.expSeries_summable ℚ (Matrix (Fin (dims s)) (Fin (dims s)) ℂ) _ _ _
        Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra Matrix.linftyOpCompleteSpace (M s)
      simp only [NormedSpace.expSeries_apply_eq] at h; exact h
  exact ((Pi.hasSum.mp hs.hasSum) r).tsum_eq.symm
private theorem exp_dd {N : ℕ} {μ d : Fin N → ℕ} (F : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    NormedSpace.exp (dd μ d F) = dd μ d (fun r => NormedSpace.exp (F r)) := by
  rw [dd, exp_bd]; congr 1; funext r
  let e : Fin (μ r * d r) ≃ Fin (sumDims fun _ : Fin (μ r) => d r) := (mulFinEquiv _ _).symm.trans
    ((Equiv.sigmaEquivProd (Fin (μ r)) (Fin (d r))).symm.trans (blockFinEquiv _))
  have hb : ∀ B : Matrix (Fin (d r)) (Fin (d r)) ℂ,
      (hBlockMatrix fun (j k : Fin (μ r)) => if j = k then B else 0) =
        (blockDiagFin (dims := fun _ : Fin (μ r) => d r) (fun _ => B)).submatrix e e := fun B => by
    ext p q; obtain ⟨⟨j, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective p
    obtain ⟨⟨k, _⟩, rfl⟩ := (mulFinEquiv _ _).surjective q
    simp only [hBlockMatrix_apply, Matrix.submatrix_apply, e, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply, blockDiagFin_apply]
    by_cases h : j = k <;> [subst h; skip] <;> simp [*]
  rw [hb, exp_sub_eq, exp_bd, ← hb]

/-- Block-diagonal decomposition `𝒪_λ = ⨁_r (⨁_{j=1}^{m_r} exp(K_{α_r}(λ)))`. -/
theorem orthNonzeroForm_eq_blockDiag {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    orthNonzeroForm α μ lam = blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
      if j = k then NormedSpace.exp (skewCanonicalPair (α r) lam) else 0 := exp_dd _

/-- `skewNonzeroForm α μ lam` is complex skew-symmetric. -/
theorem isSkewSymm_skewNonzeroForm {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    IsSkewSymm (skewNonzeroForm α μ lam) := by
  rw [isSkewSymm_iff]; change (dd μ (fun r => 2 * α r) _)ᵀ = -dd μ (fun r => 2 * α r) _
  rw [dd_T, dd_neg]; exact congrArg (dd μ _)
    (funext fun r => (isSkewSymm_iff _).mp (isSkewSymm_skewCanonicalPair _ _))

/-- `orthNonzeroForm α μ lam` lies in `O_n(ℂ)`. -/
theorem orthNonzeroForm_mem_orthogonalGroup {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    orthNonzeroForm α μ lam ∈
      Matrix.orthogonalGroup (Fin (sumDims fun r => μ r * (2 * α r))) ℂ :=
  exp_mem_orthogonalGroup_of_isSkewSymm (isSkewSymm_skewNonzeroForm α μ lam)

/-- Equivalence `exp(λ) ≠ ±1 ↔ ∀ k : ℤ, λ ≠ k π i` for Theorem 2.5(1). -/
theorem exp_ne_one_and_neg_one_iff {lam : ℂ} :
    (Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) ↔
      ∀ k : ℤ, lam ≠ (k : ℂ) * Real.pi * Complex.I := by
  have h : Complex.exp (2 * lam) = Complex.exp lam ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  rw [← not_or, ← sq_eq_one_iff, ← h, Complex.exp_eq_one_iff, not_exists]
  exact forall_congr' fun k => not_congr
    ⟨fun e => mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination e), fun e => by rw [e]; ring⟩
private theorem exp_ne_neg {lam : ℂ} (h : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    Complex.exp lam ≠ Complex.exp (-lam) :=
  fun e => (sq_eq_one_iff.mp <| by
    rw [sq]; nth_rw 2 [e]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]).elim h.1 h.2

/-! ### 2. Theorem 2.5(1): transition matrix `Ψ`, group & dimension formulas -/

/-- Block-diagonal transition matrix `S = ⨁_r ⨁_{j=1}^{m_r} S_{2α_r}` in `(4.16)`. -/
noncomputable def stabw1S {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => μ r * (2 * α r)))
      (Fin (sumDims fun r => μ r * (2 * α r))) ℂ :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
    if j = k then sylvesterS (2 * α r) else 0

/-- Block-permutation matrix `Ω̃₁ = ⨁_r Ω_{2, m_r}(I_{α_r})` in `(4.18)`. -/
def stabw1Omega1 {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => μ r * (2 * α r)))
      (Fin (sumDims fun r => μ r * α r + μ r * α r)) ℂ :=
  blockMatrixFin fun r s => if h : r = s then h ▸ permEvenOdd (μ r) (α r) ℂ else 0

/-- Paired block-permutation matrix `Ω ⊕ Ω` (`Ω = ⨁_r Ω_{α_r, m_r}`) in `(4.26)`. -/
def stabw1OmegaPair {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims (fun r => μ r * α r) + sumDims (fun r => μ r * α r)))
      (Fin (sumDims (fun r => α r * μ r) + sumDims (fun r => α r * μ r))) ℂ :=
  (Matrix.fromBlocks (permOmegaDirectSum α μ ℂ) 0 0 (permOmegaDirectSum α μ ℂ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Pre-permuted Gram block `B₁ = ⨁_r ⨁_{j=1}^{m_r} E_{α_r} F_{α_r}` in `(4.24)`. -/
def stabw1B1 {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => μ r * α r)) (Fin (sumDims fun r => μ r * α r)) ℂ :=
  blockDiagFin fun r => hBlockMatrix fun (j k : Fin (μ r)) =>
    if j = k then (antiDiagBlock (α r) : Matrix _ _ ℂ) * altSignDiag (α r) else 0

/-- Conjugated Gram block `ℬ₁ = Ωᵀ B₁ Ω` in `(4.25)–(4.26)`. -/
def stabw1CalB1 {N : ℕ} (α μ : Fin N → ℕ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  (permOmegaDirectSum α μ ℂ)ᵀ * stabw1B1 α μ * permOmegaDirectSum α μ ℂ

private noncomputable def swSInv {N : ℕ} (α μ : Fin N → ℕ) :=
  dd μ (fun r => 2 * α r) fun r => (sylvesterS (2 * α r))⁻¹
private def swO1E {N : ℕ} (α μ : Fin N → ℕ) :
    Fin (sumDims fun r => μ r * (2 * α r)) ≃ Fin (sumDims fun r => μ r * α r + μ r * α r) :=
  (blockFinEquiv _).symm.trans <|
    (Equiv.sigmaCongrRight fun r => permEvenOddEquiv (μ r) (α r)).trans (blockFinEquiv _)
private theorem swO1_apply {N : ℕ} (α μ : Fin N → ℕ) (i j) :
    stabw1Omega1 α μ i j = if swO1E α μ i = j then 1 else 0 := by
  obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv _).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv _).surjective j
  have hL : swO1E α μ (blockFinEquiv _ ⟨r, a⟩) =
      blockFinEquiv _ ⟨r, permEvenOddEquiv (μ r) (α r) a⟩ := by simp [swO1E]
  simp only [hL, stabw1Omega1, blockMatrixFin_apply, (blockFinEquiv _).injective.eq_iff,
    Sigma.mk.inj_iff]; by_cases h : r = s <;> [subst h; skip] <;> simp [*, permEvenOdd_apply]
private theorem om_conj_mul {N : ℕ} (α μ : Fin N → ℕ) (X Y : DMat μ α) :
    ((permOmegaDirectSum α μ ℂ)ᵀ * X * permOmegaDirectSum α μ ℂ) *
      ((permOmegaDirectSum α μ ℂ)ᵀ * Y * permOmegaDirectSum α μ ℂ) =
      (permOmegaDirectSum α μ ℂ)ᵀ * (X * Y) * permOmegaDirectSum α μ ℂ := by
  set Ω := permOmegaDirectSum α μ ℂ
  calc Ωᵀ * X * Ω * (Ωᵀ * Y * Ω) = Ωᵀ * (X * (Ω * Ωᵀ) * Y) * Ω := by simp only [Matrix.mul_assoc]
    _ = Ωᵀ * (X * Y) * Ω := by rw [permOmegaDirectSum_mul_transpose_self, Matrix.mul_one]
private theorem om_conj_T {N : ℕ} (α μ : Fin N → ℕ) (X : DMat μ α) :
    ((permOmegaDirectSum α μ ℂ)ᵀ * X * permOmegaDirectSum α μ ℂ)ᵀ =
      (permOmegaDirectSum α μ ℂ)ᵀ * Xᵀ * permOmegaDirectSum α μ ℂ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `stabw1CalB1 α μ` is complex orthogonal (`ℬ₁ᵀ ℬ₁ = 1`). -/
theorem stabw1CalB1_transpose_mul_self {N : ℕ} (α μ : Fin N → ℕ) :
    (stabw1CalB1 α μ)ᵀ * stabw1CalB1 α μ = 1 := by
  have hB : (stabw1B1 α μ)ᵀ * stabw1B1 α μ = 1 := by
    change (dd μ α _)ᵀ * dd μ α _ = 1; rw [dd_T, dd_mul, ← dd_one μ α]; congr 1; funext r
    rw [Matrix.transpose_mul, altSignDiag_transpose, antiDiagBlock_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (antiDiagBlock (α r) : Matrix _ _ ℂ), antiDiagBlock_mul_self,
      Matrix.one_mul, altSignDiag_mul_self]
  rw [stabw1CalB1, om_conj_T, om_conj_mul, hB, Matrix.mul_one,
    permOmegaDirectSum_transpose_mul_self]

/-- `stabw1CalB1 α μ` satisfies `ℬ₁ ℬ₁ᵀ = 1`. -/
theorem stabw1CalB1_mul_transpose_self {N : ℕ} (α μ : Fin N → ℕ) :
    stabw1CalB1 α μ * (stabw1CalB1 α μ)ᵀ = 1 :=
  mul_eq_one_comm.mp (stabw1CalB1_transpose_mul_self α μ)

private def swMB {N : ℕ} (α μ : Fin N → ℕ) :=
  (Matrix.fromBlocks (1 : SMat α μ) 0 0 (stabw1CalB1 α μ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
private noncomputable def swPsiRaw {N : ℕ} (α μ : Fin N → ℕ) :=
  swMB α μ * (stabw1OmegaPair α μ)ᵀ * (permBlockEvenOdd α μ ℂ)ᵀ * (stabw1Omega1 α μ)ᵀ *
    stabw1S α μ
private noncomputable def swPsiRawInv {N : ℕ} (α μ : Fin N → ℕ) :=
  swSInv α μ * stabw1Omega1 α μ * permBlockEvenOdd α μ ℂ * stabw1OmegaPair α μ * (swMB α μ)ᵀ

/-- Composite invertible transition matrix `Ψ = (I ⊕ ℬ₁)((Ωᵀ ⊕ Ωᵀ) Ω̃₂ᵀ Ω̃₁ᵀ S)` of `(4.26)`,
reindexed on rows via `nonzeroFormDim_eq` onto the ambient dimension. -/
noncomputable def stabw1Psi {N : ℕ} (α μ : Fin N → ℕ) :
    GL (Fin (sumDims fun r => μ r * (2 * α r))) ℂ :=
  let e := finCongr (nonzeroFormDim_eq α μ)
  have hS : stabw1S α μ * swSInv α μ = 1 := by
    change dd μ (fun r => 2 * α r) _ * dd μ (fun r => 2 * α r) _ = 1; rw [dd_mul, ← dd_one μ _]
    exact congrArg (dd μ _) (funext fun r => Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _))
  have hO1 : (stabw1Omega1 α μ)ᵀ * stabw1Omega1 α μ = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, swO1_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((swO1E α μ).symm i)] <;>
      [simp; (intro x _ hx; simp [show swO1E α μ x ≠ i from
        fun h => hx (by rw [← h, Equiv.symm_apply_apply])]); simp]
  have hc : ∀ {a b c d : ℕ} (L : Matrix (Fin a) (Fin b) ℂ) (P : Matrix (Fin b) (Fin c) ℂ)
      (Q : Matrix (Fin c) (Fin b) ℂ) (R : Matrix (Fin b) (Fin d) ℂ),
      P * Q = 1 → L * P * (Q * R) = L * R := fun L P Q R h => by
    rw [Matrix.mul_assoc L P, ← Matrix.mul_assoc P Q R, h, Matrix.one_mul]
  have hr : swPsiRaw α μ * swPsiRawInv α μ = 1 := by
    dsimp only [swPsiRaw, swPsiRawInv]; simp only [Matrix.mul_assoc (swSInv α μ),
      Matrix.mul_assoc (stabw1Omega1 α μ), Matrix.mul_assoc (permBlockEvenOdd α μ ℂ)]
    rw [hc _ _ _ _ hS, hc _ _ _ _ hO1, hc _ _ _ _ (permBlockEvenOdd_transpose_mul_self _ _ _),
      hc _ _ _ _ (by simp [stabw1OmegaPair, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.submatrix_one_equiv])]
    simp [swMB, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, stabw1CalB1_mul_transpose_self, Matrix.submatrix_one_equiv]
  have hvi : (swPsiRaw α μ).submatrix e id * (swPsiRawInv α μ).submatrix id e = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have h := congr_fun (congr_fun hr (e i)) (e j)
    rw [Matrix.mul_apply] at h; rw [h, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, e.injective.eq_iff]
  ⟨(swPsiRaw α μ).submatrix e id, (swPsiRawInv α μ).submatrix id e, hvi, mul_eq_one_comm.mp hvi⟩

/-- Explicit matrix formula `(4.26)` for `(stabw1Psi α μ : Matrix _ _ ℂ)`. -/
theorem coe_stabw1Psi {N : ℕ} (α μ : Fin N → ℕ) :
    (stabw1Psi α μ : Matrix (Fin (sumDims fun r => μ r * (2 * α r)))
        (Fin (sumDims fun r => μ r * (2 * α r))) ℂ) =
      (((Matrix.fromBlocks (1 : Matrix (Fin (sumDims fun r => α r * μ r))
          (Fin (sumDims fun r => α r * μ r)) ℂ) 0 0 (stabw1CalB1 α μ)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm *
        (stabw1OmegaPair α μ)ᵀ * (permBlockEvenOdd α μ ℂ)ᵀ *
        (stabw1Omega1 α μ)ᵀ * stabw1S α μ)).submatrix
          (finCongr (nonzeroFormDim_eq α μ)) id := by rfl

private def swPE {N : ℕ} (α μ : Fin N → ℕ) :
    Fin (sumDims fun r => α r * μ r) ⊕ Fin (sumDims fun r => α r * μ r) ≃
      Fin (sumDims fun r => μ r * (2 * α r)) :=
  finSumFinEquiv.trans (finCongr (nonzeroFormDim_eq α μ)).symm
private theorem psi_conj_bd {N : ℕ} (α μ : Fin N → ℕ)
    (A₁₁ A₁₂ A₂₁ A₂₂ : ∀ r, Matrix (Fin (α r)) (Fin (α r)) ℂ) :
    swMB α μ * ((stabw1OmegaPair α μ)ᵀ * ((permBlockEvenOdd α μ ℂ)ᵀ * ((stabw1Omega1 α μ)ᵀ *
      (dd μ (fun r => 2 * α r) fun r => (Matrix.fromBlocks (A₁₁ r) (A₁₂ r) (A₂₁ r)
        (A₂₂ r)).submatrix (twoMulFinEquiv (α r)).symm (twoMulFinEquiv (α r)).symm) *
      stabw1Omega1 α μ) * permBlockEvenOdd α μ ℂ) * stabw1OmegaPair α μ) * (swMB α μ)ᵀ =
      (let Ω := permOmegaDirectSum α μ ℂ; let B := stabw1CalB1 α μ
       Matrix.fromBlocks (Ωᵀ * dd μ α A₁₁ * Ω) (Ωᵀ * dd μ α A₁₂ * Ω * Bᵀ)
         (B * (Ωᵀ * dd μ α A₂₁ * Ω)) (B * (Ωᵀ * dd μ α A₂₂ * Ω) * Bᵀ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  set M := dd μ (fun r => 2 * α r) fun r => (Matrix.fromBlocks (A₁₁ r) (A₁₂ r) (A₂₁ r)
    (A₂₂ r)).submatrix (twoMulFinEquiv (α r)).symm (twoMulFinEquiv (α r)).symm
  set eT := (swO1E α μ).trans (permBlockEvenOddEquiv α μ)
  have hP : ∀ i j, (stabw1Omega1 α μ * permBlockEvenOdd α μ ℂ) i j = if eT i = j then 1 else 0 :=
    fun i j => by
      simp only [Matrix.mul_apply, swO1_apply, permBlockEvenOdd_apply, eT]
      rw [Finset.sum_eq_single (swO1E α μ i)] <;> [(simp; rfl); (intro _ _ h; simp [h.symm]); simp]
  have hi : ∀ r (j : Fin (μ r)) (p : Fin (α r) ⊕ Fin (α r)),
      eT.symm (finSumFinEquiv (Sum.map
        (fun x => blockFinEquiv (fun u => μ u * α u) ⟨r, mulFinEquiv _ _ (j, x)⟩)
        (fun x => blockFinEquiv (fun u => μ u * α u) ⟨r, mulFinEquiv _ _ (j, x)⟩) p)) =
        blockFinEquiv (fun u => μ u * (2 * α u)) ⟨r, mulFinEquiv _ _ (j, twoMulFinEquiv _ p)⟩ :=
    fun r j p => (Equiv.symm_apply_eq eT).mpr <| by
      have hp : permEvenOddEquiv (μ r) (α r) (mulFinEquiv _ _ (j, twoMulFinEquiv _ p)) =
          finSumFinEquiv (Sum.map (fun x => mulFinEquiv (μ r) (α r) (j, x))
            (fun x => mulFinEquiv (μ r) (α r) (j, x)) p) := by
        change Equiv.trans _ _ _ = _; rw [Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          Equiv.symm_apply_apply, Equiv.trans_apply]
        cases p <;> [rw [Equiv.prodSumDistrib_apply_left]; rw [Equiv.prodSumDistrib_apply_right]]
          <;> rw [Equiv.trans_apply, Equiv.sumCongr_apply] <;> simp
      dsimp only [eT, swO1E, Equiv.trans_apply]; rw [Equiv.symm_apply_apply,
        Equiv.sigmaCongrRight_apply, hp]; change _ = Equiv.trans _ _ _; rw [Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
        Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.sigmaSumDistrib_apply, Equiv.trans_apply,
        Equiv.sumCongr_apply]; cases p <;> rfl
  rw [show swMB α μ * ((stabw1OmegaPair α μ)ᵀ * ((permBlockEvenOdd α μ ℂ)ᵀ *
        ((stabw1Omega1 α μ)ᵀ * M * stabw1Omega1 α μ) * permBlockEvenOdd α μ ℂ) *
        stabw1OmegaPair α μ) * (swMB α μ)ᵀ = swMB α μ * ((stabw1OmegaPair α μ)ᵀ *
        ((stabw1Omega1 α μ * permBlockEvenOdd α μ ℂ)ᵀ * M * (stabw1Omega1 α μ *
          permBlockEvenOdd α μ ℂ)) * stabw1OmegaPair α μ) * (swMB α μ)ᵀ from by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc],
    perm_transpose_mul_mul eT eT _ _ hP hP, show M.submatrix eT.symm eT.symm =
      (Matrix.fromBlocks (dd μ α A₁₁) (dd μ α A₁₂) (dd μ α A₂₁) (dd μ α A₂₂)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm from by
      ext u v; obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective v
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      rcases p with u | u <;> rcases q with v | v <;> {
        obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv fun w => μ w * α w).surjective u
        obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv _ _).surjective a
        obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv fun w => μ w * α w).surjective v
        obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv _ _).surjective b
        have h1 := hi r j (Sum.inl x); have h2 := hi r j (Sum.inr x)
        have h3 := hi s k (Sum.inl y); have h4 := hi s k (Sum.inr y)
        dsimp only [Sum.map_inl, Sum.map_inr] at h1 h2 h3 h4
        simp only [h1, h2, h3, h4, M, dd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, blockDiagFin_apply]
        by_cases hrs : r = s <;> [subst hrs; skip] <;> (try by_cases hjk : j = k) <;> simp [*] }]
  simp only [swMB, stabw1OmegaPair, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
private theorem ef_entry (m : ℕ) (i k : Fin m) :
    ((antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) *
        (altSignDiag m : Matrix (Fin m) (Fin m) ℂ)) i k =
      if i.rev = k then (-1 : ℂ) ^ ((k : ℕ) + 1) else 0 := by
  rw [altSignDiag_def, Matrix.mul_diagonal, antiDiagBlock_apply]; split_ifs <;> simp
private theorem psi_inv_gram {N : ℕ} (α μ : Fin N → ℕ) :
    (stabw1Psi α μ)⁻¹.valᵀ * (stabw1Psi α μ)⁻¹.val = -Complex.I • (Matrix.fromBlocks (0 : SMat α μ)
      1 1 0).submatrix (swPE α μ).symm (swPE α μ).symm := by
  have hefT : ∀ m : ℕ, ((antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) * altSignDiag m)ᵀ =
      (antiDiagBlock m : Matrix _ _ ℂ) * (((-1 : ℂ) ^ (m - 1)) • altSignDiag m) := fun m => by
    ext a b; rw [Matrix.transpose_apply, ef_entry, Matrix.mul_smul, Matrix.smul_apply, ef_entry,
      smul_eq_mul]
    by_cases hab : a.rev = b
    · have hba : b.rev = a := by rw [← hab, Fin.rev_rev]
      subst hab; simp only [hba, ↓reduceIte]
      have hexp : (m - 1) + ((a.rev : ℕ) + 1) = 2 * (m - 1 - (a : ℕ)) + ((a : ℕ) + 1) := by
        rw [Fin.val_rev]; have := a.2; omega
      rw [← pow_add, hexp, pow_add (-1 : ℂ) (2 * _), pow_mul, neg_one_sq, one_pow, one_mul]
    · simp [hab, show b.rev ≠ a from fun h => hab (by rw [← h, Fin.rev_rev])]
  have hS : (swSInv α μ)ᵀ * swSInv α μ = dd μ (fun r => 2 * α r) fun r =>
      (Matrix.fromBlocks (0 : Matrix (Fin (α r)) (Fin (α r)) ℂ)
        (-Complex.I • ((antiDiagBlock (α r) : Matrix _ _ ℂ) * altSignDiag (α r)))
        (-Complex.I • (((antiDiagBlock (α r) : Matrix _ _ ℂ) * altSignDiag (α r))ᵀ)) 0).submatrix
        (twoMulFinEquiv (α r)).symm (twoMulFinEquiv (α r)).symm := by
    rw [swSInv, dd_T, dd_mul]; congr 1; funext r
    rw [sylvesterS_even_gram, Matrix.fromBlocks_multiply, hefT]
    ext u v; obtain ⟨p, rfl⟩ := (twoMulFinEquiv (α r)).surjective u
    obtain ⟨q, rfl⟩ := (twoMulFinEquiv (α r)).surjective v
    rcases p with _ | _ <;> rcases q with _ | _ <;> simp [Matrix.submatrix_apply]
  let e := finCongr (nonzeroFormDim_eq α μ)
  rw [show (stabw1Psi α μ)⁻¹.valᵀ * (stabw1Psi α μ)⁻¹.val =
      ((swPsiRawInv α μ)ᵀ * swPsiRawInv α μ).submatrix e e from by ext; rfl,
    show (swPsiRawInv α μ)ᵀ * swPsiRawInv α μ = swMB α μ * ((stabw1OmegaPair α μ)ᵀ *
      ((permBlockEvenOdd α μ ℂ)ᵀ * ((stabw1Omega1 α μ)ᵀ * ((swSInv α μ)ᵀ * swSInv α μ) *
      stabw1Omega1 α μ) * permBlockEvenOdd α μ ℂ) * stabw1OmegaPair α μ) * (swMB α μ)ᵀ from by
      simp only [swPsiRawInv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
    hS, psi_conj_bd]; dsimp only; rw [dd_zero, dd_smul, dd_smul, ← dd_T]
  change (((Matrix.fromBlocks _ _ _ _).submatrix _ _).submatrix e e) = _
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul]
  change ((Matrix.fromBlocks 0 (-Complex.I • (stabw1CalB1 α μ * (stabw1CalB1 α μ)ᵀ))
    (-Complex.I • (stabw1CalB1 α μ *
      ((permOmegaDirectSum α μ ℂ)ᵀ * (stabw1B1 α μ)ᵀ * permOmegaDirectSum α μ ℂ))) 0).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).submatrix e e = _
  rw [← om_conj_T, ← stabw1CalB1, stabw1CalB1_mul_transpose_self]
  ext i j; simp only [Matrix.submatrix_apply, Matrix.smul_apply, swPE, Equiv.symm_trans_apply,
    Equiv.symm_symm]
  rcases finSumFinEquiv.symm (e i) with _ | _ <;> rcases finSumFinEquiv.symm (e j) with _ | _ <;>
    simp
private def jSingle {N : ℕ} (α μ : Fin N → ℕ) (z : ℂ) := dd μ α fun r => jordanBlock (α r) z
private def swGen {N : ℕ} (α μ : Fin N → ℕ) (z : ℂ) :=
  (permOmegaDirectSum α μ ℂ)ᵀ * jSingle α μ z * permOmegaDirectSum α μ ℂ
private theorem b1_conj_neg {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    stabw1CalB1 α μ * swGen α μ (-lam) * (stabw1CalB1 α μ)ᵀ = -(swGen α μ lam)ᵀ := by
  have hefc : ∀ m : ℕ, ((antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) * altSignDiag m) *
      jordanBlock m (-lam) * ((antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) * altSignDiag m)ᵀ =
      -(jordanBlock m lam)ᵀ := fun m => by
    have hFJF : (altSignDiag m : Matrix (Fin m) (Fin m) ℂ) * jordanBlock m (-lam) *
        altSignDiag m = -jordanBlock m lam := by
      rw [altSignDiag_def]; ext j k; rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.neg_apply, jordanBlock_apply, jordanBlock_apply]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, show ¬ ((j : ℕ) = (j : ℕ) + 1) by omega, add_zero]
        calc (-1 : ℂ) ^ ((j : ℕ) + 1) * -lam * (-1) ^ ((j : ℕ) + 1) =
              ((-1 : ℂ) ^ 2) ^ ((j : ℕ) + 1) * (-lam) := by
                rw [← pow_mul, mul_comm 2, pow_mul]; ring
          _ = -lam := by norm_num
      · by_cases hs : (k : ℕ) = (j : ℕ) + 1
        · simp only [hjk, hs, ↓reduceIte, zero_add]
          calc (-1 : ℂ) ^ ((j : ℕ) + 1) * 1 * (-1) ^ ((j : ℕ) + 1 + 1) =
                -(((-1 : ℂ) ^ 2) ^ ((j : ℕ) + 1)) := by
                  rw [← pow_mul, mul_comm 2, pow_mul, pow_succ]; ring
            _ = -1 := by norm_num
        · simp [hjk, hs]
    rw [Matrix.transpose_mul, altSignDiag_transpose, antiDiagBlock_transpose,
      show (antiDiagBlock m : Matrix _ _ ℂ) * altSignDiag m * jordanBlock m (-lam) *
        (altSignDiag m * antiDiagBlock m) = (antiDiagBlock m : Matrix _ _ ℂ) *
        (altSignDiag m * jordanBlock m (-lam) * altSignDiag m) * antiDiagBlock m by
        simp only [Matrix.mul_assoc], hFJF, Matrix.mul_neg, Matrix.neg_mul,
      show (antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) * jordanBlock m lam * antiDiagBlock m =
        (jordanBlock m lam).submatrix Fin.rev Fin.rev from by
        ext a b; simp only [Matrix.mul_apply, antiDiagBlock_apply, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single b.rev]
        · simp only [Fin.rev_rev, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single a.rev] <;> [simp; (intro k _ hk; simp [hk.symm]); simp]
        · intro k _ hk; simp [show k.rev ≠ b from fun h => hk (by rw [← h, Fin.rev_rev])]
        · simp]
    ext i j; simp only [Matrix.neg_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      jordanBlock_apply, Fin.ext_iff, Fin.val_rev]; have := i.2; have := j.2
    split_ifs <;> first | omega | ring
  have hB1 : stabw1B1 α μ * jSingle α μ (-lam) * (stabw1B1 α μ)ᵀ = -(jSingle α μ lam)ᵀ := by
    change dd μ α _ * dd μ α _ * (dd μ α _)ᵀ = -(dd μ α _)ᵀ
    rw [dd_T, dd_T, dd_mul, dd_mul, dd_neg]; exact congrArg (dd μ α) (funext fun r => hefc _)
  rw [stabw1CalB1, om_conj_T, swGen, om_conj_mul, om_conj_mul, hB1, Matrix.mul_neg,
    Matrix.neg_mul, ← om_conj_T]; rfl
private noncomputable def uReindex {n d : ℕ} (Ψ : GL (Fin n) ℂ) (e : Fin d ⊕ Fin d ≃ Fin n) :
    Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  let U := Ψ.val; let V := (Ψ⁻¹).val
  have hUV : U * V = 1 := congrArg Units.val (mul_inv_cancel Ψ)
  have hVU : V * U = 1 := congrArg Units.val (inv_mul_cancel Ψ)
  (AlgEquiv.ofLinearEquiv
    { toFun := fun A => U * A * V, invFun := fun B => V * B * U
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul], map_smul' := fun _ _ => by
        simp
      left_inv := fun A => by
        simp only [← Matrix.mul_assoc, hVU, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hVU, Matrix.mul_one]
      right_inv := fun B => by
        simp only [← Matrix.mul_assoc, hUV, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hUV, Matrix.mul_one] }
    (by simp [hUV])
    (fun A B => by
      calc U * (A * B) * V = U * A * (V * U) * B * V := by
              rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * A * V) * (U * B * V) := by simp only [Matrix.mul_assoc])).trans
    (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
private theorem psi_skew {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    uReindex (stabw1Psi α μ) (swPE α μ) (skewNonzeroForm α μ lam) =
      Matrix.fromBlocks (swGen α μ lam) 0 0 (-(swGen α μ lam)ᵀ) := by
  let e := finCongr (nonzeroFormDim_eq α μ)
  have hS : stabw1S α μ * skewNonzeroForm α μ lam * swSInv α μ =
      dd μ (fun r => 2 * α r) fun r =>
        (Matrix.fromBlocks (jordanBlock (α r) lam) 0 0 (jordanBlock (α r) (-lam))).submatrix
          (twoMulFinEquiv (α r)).symm (twoMulFinEquiv (α r)).symm := by
    change dd μ _ _ * dd μ _ _ * dd μ _ _ = _; rw [dd_mul, dd_mul]
    congr 1; funext r; rw [← sylvesterS_even_conj_jordanPair (α r) lam]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _),
      Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterS _), Matrix.mul_one]
  change ((stabw1Psi α μ).val * skewNonzeroForm α μ lam * (stabw1Psi α μ)⁻¹.val).submatrix
      (swPE α μ) (swPE α μ) = _
  rw [show (stabw1Psi α μ).val * skewNonzeroForm α μ lam * (stabw1Psi α μ)⁻¹.val =
      (swMB α μ * ((stabw1OmegaPair α μ)ᵀ * ((permBlockEvenOdd α μ ℂ)ᵀ * ((stabw1Omega1 α μ)ᵀ *
        (stabw1S α μ * skewNonzeroForm α μ lam * swSInv α μ) * stabw1Omega1 α μ) *
        permBlockEvenOdd α μ ℂ) * stabw1OmegaPair α μ) * (swMB α μ)ᵀ).submatrix e e from by
      have h1 : (stabw1Psi α μ).val * skewNonzeroForm α μ lam * (stabw1Psi α μ)⁻¹.val =
          (swPsiRaw α μ * skewNonzeroForm α μ lam * swPsiRawInv α μ).submatrix e e := by ext; rfl
      rw [h1]; congr 1; simp only [swPsiRaw, swPsiRawInv, Matrix.mul_assoc], hS, psi_conj_bd]
  dsimp only; rw [dd_zero]; simp only [Matrix.mul_zero, Matrix.zero_mul]
  change (((Matrix.fromBlocks (swGen α μ lam) 0 0
    (stabw1CalB1 α μ * swGen α μ (-lam) * (stabw1CalB1 α μ)ᵀ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).submatrix e e).submatrix (swPE α μ) (swPE α μ) = _
  rw [b1_conj_neg]; ext p q; simp [swPE, e]
private theorem psi_orth {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    uReindex (stabw1Psi α μ) (swPE α μ) (orthNonzeroForm α μ lam) =
      Matrix.fromBlocks (NormedSpace.exp (swGen α μ lam)) 0 0
        ((NormedSpace.exp (-swGen α μ lam))ᵀ) := by
  let U := (stabw1Psi α μ).val; let V := (stabw1Psi α μ)⁻¹.val
  have hUi : U⁻¹ = V :=
    Matrix.inv_eq_right_inv (congrArg Units.val (mul_inv_cancel (stabw1Psi α μ)))
  change (U * orthNonzeroForm α μ lam * V).submatrix (swPE α μ) (swPE α μ) = _
  rw [orthNonzeroForm_def, ← hUi, ← Matrix.exp_conj U _ (stabw1Psi α μ).isUnit, hUi, ← exp_sub_eq,
    show (U * skewNonzeroForm α μ lam * V).submatrix (swPE α μ) (swPE α μ) =
      uReindex (stabw1Psi α μ) (swPE α μ) (skewNonzeroForm α μ lam) from rfl,
    psi_skew, Matrix.exp_fromBlocks_diagonal, ← Matrix.transpose_neg, Matrix.exp_transpose]
private theorem exp_swGen {N : ℕ} (α μ : Fin N → ℕ) (z : ℂ) :
    NormedSpace.exp (swGen α μ z) = (permOmegaDirectSum α μ ℂ)ᵀ *
      (dd μ α fun r => NormedSpace.exp (jordanBlock (α r) z)) * permOmegaDirectSum α μ ℂ := by
  rw [swGen, perm_transpose_mul_mul (permOmegaDirectSumEquiv α μ) (permOmegaDirectSumEquiv α μ) _ _
    (permOmegaDirectSum_apply α μ ℂ) (permOmegaDirectSum_apply α μ ℂ), exp_sub_eq,
    ← perm_transpose_mul_mul (permOmegaDirectSumEquiv α μ) (permOmegaDirectSumEquiv α μ) _ _
    (permOmegaDirectSum_apply α μ ℂ) (permOmegaDirectSum_apply α μ ℂ), jSingle, exp_dd]
private theorem exp_neg_swGen_T {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) :
    (NormedSpace.exp (-swGen α μ lam))ᵀ = stabw1CalB1 α μ * ((permOmegaDirectSum α μ ℂ)ᵀ *
      (dd μ α fun r => NormedSpace.exp (jordanBlock (α r) (-lam))) *
      permOmegaDirectSum α μ ℂ) * (stabw1CalB1 α μ)ᵀ := by
  let B := stabw1CalB1 α μ
  have hBu : IsUnit B := isUnit_iff_exists.mpr
    ⟨Bᵀ, stabw1CalB1_mul_transpose_self α μ, stabw1CalB1_transpose_mul_self α μ⟩
  have hBi : B⁻¹ = Bᵀ := Matrix.inv_eq_right_inv (stabw1CalB1_mul_transpose_self α μ)
  rw [← Matrix.exp_transpose, Matrix.transpose_neg, ← b1_conj_neg α μ lam]
  change NormedSpace.exp (B * swGen α μ (-lam) * Bᵀ) = _
  rw [← hBi, Matrix.exp_conj B _ hBu, hBi, exp_swGen]
private theorem om_comm_iff {N : ℕ} (α μ : Fin N → ℕ) (J : DMat μ α) (Z : SMat α μ) :
    ((permOmegaDirectSum α μ ℂ)ᵀ * J * permOmegaDirectSum α μ ℂ) * Z =
      Z * ((permOmegaDirectSum α μ ℂ)ᵀ * J * permOmegaDirectSum α μ ℂ) ↔
      J * (permOmegaDirectSum α μ ℂ * Z * (permOmegaDirectSum α μ ℂ)ᵀ) =
        (permOmegaDirectSum α μ ℂ * Z * (permOmegaDirectSum α μ ℂ)ᵀ) * J := by
  set Ω := permOmegaDirectSum α μ ℂ; constructor <;> intro h
  · calc J * (Ω * Z * Ωᵀ) = Ω * ((Ωᵀ * J * Ω) * Z) * Ωᵀ := by
            simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.one_mul]
      _ = (Ω * Z * Ωᵀ) * J := by
            rw [h]; simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self,
              Matrix.mul_one]
  · calc (Ωᵀ * J * Ω) * Z = Ωᵀ * (J * (Ω * Z * Ωᵀ)) * Ω := by
            simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self, Matrix.mul_one]
      _ = Z * (Ωᵀ * J * Ω) := by
            rw [h]; simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_transpose_mul_self,
              Matrix.one_mul]
private theorem swGen_comm {N : ℕ} (α μ : Fin N → ℕ) (z : ℂ) (Z : SMat α μ) :
    swGen α μ z * Z = Z * swGen α μ z ↔ IsBlockUpperToeplitz α μ Z := by
  set Ω := permOmegaDirectSum α μ ℂ
  have hZ : Ωᵀ * (Ω * Z * Ωᵀ) * Ω = Z := by
    calc Ωᵀ * (Ω * Z * Ωᵀ) * Ω = (Ωᵀ * Ω) * Z * (Ωᵀ * Ω) := by simp only [Matrix.mul_assoc]
      _ = Z := by simp [Ω, permOmegaDirectSum_transpose_mul_self]
  rw [swGen, om_comm_iff, jSingle, dd, sylvester_jordan_conj_iff_isBlockUpperToeplitz, hZ]
private theorem exp_swGen_comm {N : ℕ} (α μ : Fin N → ℕ) (z : ℂ) (Z : SMat α μ) :
    NormedSpace.exp (swGen α μ z) * Z = Z * NormedSpace.exp (swGen α μ z) ↔
      IsBlockUpperToeplitz α μ Z := by
  set Ω := permOmegaDirectSum α μ ℂ
  have hZ : Ωᵀ * (Ω * Z * Ωᵀ) * Ω = Z := by
    calc Ωᵀ * (Ω * Z * Ωᵀ) * Ω = (Ωᵀ * Ω) * Z * (Ωᵀ * Ω) := by simp only [Matrix.mul_assoc]
      _ = Z := by simp [Ω, permOmegaDirectSum_transpose_mul_self]
  rw [exp_swGen, om_comm_iff, dd, sylvester_exp_jordan_conj_iff_isBlockUpperToeplitz, hZ]
private theorem pair_comm_iff {N : ℕ} {α μ : Fin N → ℕ} {c₁ c₂ : ℂ} (hne : c₁ ≠ c₂)
    (A₁ A₂ : ∀ r, Matrix (Fin (α r)) (Fin (α r)) ℂ)
    (ht₁ : ∀ r (a b : Fin (α r)), b < a → A₁ r a b = 0) (hd₁ : ∀ r (a : Fin (α r)), A₁ r a a = c₁)
    (ht₂ : ∀ r (a b : Fin (α r)), b < a → A₂ r a b = 0) (hd₂ : ∀ r (a : Fin (α r)), A₂ r a a = c₂)
    {G₁ G₂ : SMat α μ}
    (hG₁ : G₁ = (permOmegaDirectSum α μ ℂ)ᵀ * dd μ α A₁ * permOmegaDirectSum α μ ℂ)
    (hG₂ : G₂ = stabw1CalB1 α μ * ((permOmegaDirectSum α μ ℂ)ᵀ * dd μ α A₂ *
      permOmegaDirectSum α μ ℂ) * (stabw1CalB1 α μ)ᵀ)
    (hc₁ : ∀ Z, G₁ * Z = Z * G₁ ↔ IsBlockUpperToeplitz α μ Z) (Z₁₁ Z₁₂ Z₂₁ Z₂₂ : SMat α μ) :
    Matrix.fromBlocks G₁ 0 0 G₂ * Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ =
      Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ * Matrix.fromBlocks G₁ 0 0 G₂ ↔
      Z₁₂ = 0 ∧ Z₂₁ = 0 ∧ IsBlockUpperToeplitz α μ Z₁₁ ∧ G₂ * Z₂₂ = Z₂₂ * G₂ := by
  set Ω := permOmegaDirectSum α μ ℂ; set B := stabw1CalB1 α μ
  set J₁ := dd μ α A₁; set J₂ := dd μ α A₂
  have hvan : ∀ {x y : ℂ} (X Y : ∀ r, Matrix (Fin (α r)) (Fin (α r)) ℂ),
      (∀ r (a b : Fin (α r)), b < a → X r a b = 0) → (∀ r (a : Fin (α r)), X r a a = x) →
      (∀ r (a b : Fin (α r)), b < a → Y r a b = 0) → (∀ r (a : Fin (α r)), Y r a a = y) →
      x ≠ y → ∀ W : DMat μ α, dd μ α X * W = W * dd μ α Y → W = 0 :=
    fun X Y hX hdX hY hdY hxy W hW => by
      let Wsub := fun (r s : Fin N) (j : Fin (μ r)) (k : Fin (μ s)) => Matrix.of fun a b =>
        W (blockFinEquiv (fun u => μ u * α u) ⟨r, mulFinEquiv (μ r) (α r) (j, a)⟩)
          (blockFinEquiv (fun u => μ u * α u) ⟨s, mulFinEquiv (μ s) (α s) (k, b)⟩)
      have hWeq : W = blockMatrixFin fun r s => hBlockMatrix (Wsub r s) := by
        rw [eq_blockMatrixFin_extract W]; congr 1; funext r s; exact eq_hBlockMatrix_extract _
      rw [hWeq] at hW; change blockDiagFin _ * _ = _ * blockDiagFin _ at hW
      rw [blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin] at hW
      have hz : ∀ r s j k, Wsub r s j k = 0 := fun r s j k => by
        have hrs := blockMatrixFin_ext hW r s; rw [hBlockMatrix_mul, hBlockMatrix_mul] at hrs
        have hjk := hBlockMatrix_ext hrs j k
        rw [Finset.sum_eq_single j, Finset.sum_eq_single k] at hjk
        · exact upperTriangular_constDiag_intertwine_eq_zero (hX r) (hdX r) (hY s) (hdY s) hxy
            (by simpa using hjk)
        · intro b _ hb; simp [hb]
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      rw [hWeq, show (fun r s => hBlockMatrix (Wsub r s)) = fun _ _ => 0 from by
        funext r s; simp [show Wsub r s = fun _ _ => 0 from by funext j k; exact hz r s j k],
        blockMatrixFin_zero]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromBlocks_inj]
  refine ⟨fun ⟨h11, h12, h21, h22⟩ => ?_, fun ⟨h12, h21, h11, h22⟩ => by
    subst h12; subst h21; exact ⟨(hc₁ Z₁₁).mpr h11, by simp, by simp, h22⟩⟩
  rw [hG₁, hG₂] at h12 h21
  have hOBO : Ω * (Bᵀ * B) * Ωᵀ = 1 := by
    rw [stabw1CalB1_transpose_mul_self, Matrix.mul_one, permOmegaDirectSum_mul_transpose_self]
  have h012 : Ω * Z₁₂ * B * Ωᵀ = 0 := hvan A₁ A₂ ht₁ hd₁ ht₂ hd₂ hne _ <| by
    calc J₁ * (Ω * Z₁₂ * B * Ωᵀ) = Ω * ((Ωᵀ * J₁ * Ω) * Z₁₂) * B * Ωᵀ := by
            simp only [← Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self, Matrix.one_mul]
      _ = Ω * (Z₁₂ * (B * (Ωᵀ * J₂ * Ω) * Bᵀ)) * B * Ωᵀ := by rw [h12]
      _ = Ω * Z₁₂ * B * Ωᵀ * J₂ * (Ω * (Bᵀ * B) * Ωᵀ) := by simp only [Matrix.mul_assoc]
      _ = (Ω * Z₁₂ * B * Ωᵀ) * J₂ := by rw [hOBO, Matrix.mul_one]
  have h021 : Ω * Bᵀ * Z₂₁ * Ωᵀ = 0 := hvan A₂ A₁ ht₂ hd₂ ht₁ hd₁ hne.symm _ <| by
    calc J₂ * (Ω * Bᵀ * Z₂₁ * Ωᵀ) = (Ω * (Bᵀ * B) * Ωᵀ) * J₂ * (Ω * Bᵀ * Z₂₁ * Ωᵀ) := by
            rw [hOBO, Matrix.one_mul]
      _ = Ω * Bᵀ * ((B * (Ωᵀ * J₂ * Ω) * Bᵀ) * Z₂₁) * Ωᵀ := by simp only [Matrix.mul_assoc]
      _ = (Ω * Bᵀ * Z₂₁ * Ωᵀ) * J₁ := by
            rw [h21]; simp only [Matrix.mul_assoc, Ω, permOmegaDirectSum_mul_transpose_self,
              Matrix.mul_one]
  have h12z : Z₁₂ = 0 := by
    have h := congrArg (fun M => Ωᵀ * M * Ω * Bᵀ) h012
    rw [show Ωᵀ * (Ω * Z₁₂ * B * Ωᵀ) * Ω * Bᵀ = (Ωᵀ * Ω) * Z₁₂ * (B * (Ωᵀ * Ω) * Bᵀ) from by
        simp only [Matrix.mul_assoc], permOmegaDirectSum_transpose_mul_self, Matrix.one_mul,
      Matrix.mul_one, stabw1CalB1_mul_transpose_self, Matrix.mul_one] at h; simpa using h
  have h21z : Z₂₁ = 0 := by
    have h := congrArg (fun M => B * Ωᵀ * M * Ω) h021
    rw [show B * Ωᵀ * (Ω * Bᵀ * Z₂₁ * Ωᵀ) * Ω = (B * (Ωᵀ * Ω) * Bᵀ) * Z₂₁ * (Ωᵀ * Ω) from by
        simp only [Matrix.mul_assoc], permOmegaDirectSum_transpose_mul_self, Matrix.mul_one,
      Matrix.mul_one, stabw1CalB1_mul_transpose_self, Matrix.one_mul] at h; simpa using h
  exact ⟨h12z, h21z, (hc₁ Z₁₁).mp h11, h22⟩
private theorem skew_comm_blk {N : ℕ} {α μ : Fin N → ℕ} {lam : ℂ} (hlam : lam ≠ 0) :
    ∀ Z₁₁ Z₁₂ Z₂₁ Z₂₂ : SMat α μ,
      Matrix.fromBlocks (swGen α μ lam) 0 0 (-(swGen α μ lam)ᵀ) *
          Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ = Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ *
          Matrix.fromBlocks (swGen α μ lam) 0 0 (-(swGen α μ lam)ᵀ) ↔
        Z₁₂ = 0 ∧ Z₂₁ = 0 ∧ IsBlockUpperToeplitz α μ Z₁₁ ∧
          (-(swGen α μ lam)ᵀ) * Z₂₂ = Z₂₂ * (-(swGen α μ lam)ᵀ) :=
  have ht : ∀ z r (a b : Fin (α r)), b < a → jordanBlock (α r) z a b = 0 := fun _ _ a b hab => by
    simp [jordanBlock_apply, ne_of_gt hab, show ¬ ((b : ℕ) = (a : ℕ) + 1) by omega]
  have hd : ∀ z r (a : Fin (α r)), jordanBlock (α r) z a a = z := fun _ _ _ => by
    simp [jordanBlock_apply]
  pair_comm_iff (fun h => hlam (by linear_combination h / 2)) _ _ (ht lam) (hd lam) (ht (-lam))
    (hd (-lam)) rfl (b1_conj_neg α μ lam).symm (swGen_comm α μ lam)
private theorem orth_comm_blk {N : ℕ} {α μ : Fin N → ℕ} {lam : ℂ}
    (hexp : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    ∀ Z₁₁ Z₁₂ Z₂₁ Z₂₂ : SMat α μ,
      Matrix.fromBlocks (NormedSpace.exp (swGen α μ lam)) 0 0
          ((NormedSpace.exp (-swGen α μ lam))ᵀ) * Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ =
        Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ * Matrix.fromBlocks (NormedSpace.exp (swGen α μ lam))
          0 0 ((NormedSpace.exp (-swGen α μ lam))ᵀ) ↔
        Z₁₂ = 0 ∧ Z₂₁ = 0 ∧ IsBlockUpperToeplitz α μ Z₁₁ ∧
          (NormedSpace.exp (-swGen α μ lam))ᵀ * Z₂₂ =
            Z₂₂ * (NormedSpace.exp (-swGen α μ lam))ᵀ :=
  have ht : ∀ z r (a b : Fin (α r)), b < a → NormedSpace.exp (jordanBlock (α r) z) a b = 0 :=
    fun _ _ _ _ hab => by
      rw [exp_jordanBlock_eq, Matrix.smul_apply, exp_jordanBlock_zero_apply]
      simp [not_le_of_gt hab]
  have hd : ∀ z r (a : Fin (α r)), NormedSpace.exp (jordanBlock (α r) z) a a = Complex.exp z :=
    fun _ _ _ => by rw [exp_jordanBlock_eq, Matrix.smul_apply, exp_jordanBlock_zero_apply]; simp
  pair_comm_iff (exp_ne_neg hexp) _ _ (ht lam) (hd lam) (ht (-lam)) (hd (-lam))
    (exp_swGen α μ lam) (exp_neg_swGen_T α μ lam) (exp_swGen_comm α μ lam)

/-- Block-diagonal pairing homomorphism `X ↦ X ⊕ (X⁻¹)ᵀ` from `GL_d(ℂ)` into `GL_{d + d}(ℂ)`. -/
def pairedBlockGLHom (d : ℕ) : GL (Fin d) ℂ →* GL (Fin (d + d)) ℂ where
  toFun g :=
    let U := (Matrix.fromBlocks g.val 0 0 (g⁻¹).valᵀ).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    let V := (Matrix.fromBlocks (g⁻¹).val 0 0 g.valᵀ).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    have hvi : U * V = 1 := by
      have h1 : g.val * (g⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel g)
      simp only [U, V, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, h1]
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.fromBlocks_one,
        Matrix.submatrix_one_equiv]
    ⟨U, V, hvi, mul_eq_one_comm.mp hvi⟩
  map_one' := Units.ext <| by simp [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' _ _ := Units.ext <| by
    simp only [Units.val_mul, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, _root_.mul_inv_rev,
      Matrix.transpose_mul]
private theorem pb_inj (d : ℕ) : Function.Injective (pairedBlockGLHom d) := by
  intro g₁ g₂ h; apply Units.ext; ext i j
  have hv : (pairedBlockGLHom d g₁).val = (pairedBlockGLHom d g₂).val := by rw [h]
  simpa [pairedBlockGLHom] using
    congr_fun (congr_fun hv (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))

/-- Target subgroup `𝕏 = {𝒳 ⊕ (𝒳⁻¹)ᵀ | 𝒳 ∈ 𝕋^{α,μ}}` of Theorem 2.5(1) in `GL_{n₁ + n₁}(ℂ)`. -/
def pairedToeplitzSubgroup {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    Subgroup (GL (Fin (sumDims (fun r => α r * μ r) + sumDims (fun r => α r * μ r))) ℂ) :=
  (toeplitzBlockGroup α μ hα).map (pairedBlockGLHom (sumDims fun r => α r * μ r))

/-- Unfolding characterization of `pairedToeplitzSubgroup`. -/
theorem pairedToeplitzSubgroup_def {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α) :
    pairedToeplitzSubgroup α μ hα =
      (toeplitzBlockGroup α μ hα).map (pairedBlockGLHom (sumDims fun r => α r * μ r)) := by rfl

/-- Membership in `pairedToeplitzSubgroup α μ hα` (`𝕏 = {𝒳 ⊕ (𝒳⁻¹)ᵀ | 𝒳 ∈ 𝕋^{α,μ}}`). -/
@[simp]
theorem mem_pairedToeplitzSubgroup_iff {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (Y : GL (Fin (sumDims (fun r => α r * μ r) + sumDims (fun r => α r * μ r))) ℂ) :
    Y ∈ pairedToeplitzSubgroup α μ hα ↔
      ∃ X ∈ toeplitzBlockGroup α μ hα,
        Y.val = (Matrix.fromBlocks X.val 0 0 (X⁻¹).valᵀ).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [pairedToeplitzSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨X, hX, hY⟩ => ⟨X, hX, by rw [← hY]; rfl⟩,
    fun ⟨X, hX, hY⟩ => ⟨X, hX, Units.ext hY.symm⟩⟩

private theorem uReindex_conj_form {n d : ℕ} (Ψ : GL (Fin n) ℂ) (e : Fin d ⊕ Fin d ≃ Fin n)
    (hgram : (Ψ⁻¹).valᵀ * (Ψ⁻¹).val =
      -Complex.I • (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) 1 1 0).submatrix e.symm e.symm)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    let J := Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) 1 1 0; let Z := uReindex Ψ e A
    (A ∈ Matrix.orthogonalGroup (Fin n) ℂ ↔ Zᵀ * J * Z = J) ∧ (A + Aᵀ = 0 ↔ J * Z + Zᵀ * J = 0) :=
  by
  let U := Ψ.val; let V := (Ψ⁻¹).val; let Z₀ := U * A * V
  have hVU : V * U = 1 := congrArg Units.val (inv_mul_cancel Ψ)
  have hUVT : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hA : A = V * Z₀ * U := by
    calc A = (V * U) * A * (V * U) := by rw [hVU, Matrix.one_mul, Matrix.mul_one]
      _ = V * Z₀ * U := by simp only [Z₀, Matrix.mul_assoc]
  have h1 : Aᵀ * A = 1 ↔ Z₀ᵀ * (Vᵀ * V) * Z₀ = Vᵀ * V := ⟨fun h => by
      dsimp only [Z₀]; rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc Vᵀ * (Aᵀ * Uᵀ) * (Vᵀ * V) * (U * A * V)
          = Vᵀ * Aᵀ * (Uᵀ * Vᵀ) * (V * U) * A * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * V := by
            rw [hUVT, hVU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc Vᵀ, h, Matrix.mul_one],
    fun h => by
      rw [hA, Matrix.transpose_mul, Matrix.transpose_mul]
      calc Uᵀ * (Z₀ᵀ * Vᵀ) * (V * Z₀ * U) = Uᵀ * (Z₀ᵀ * (Vᵀ * V) * Z₀) * U := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h]; simp only [← Matrix.mul_assoc Uᵀ, hUVT, Matrix.one_mul, hVU]⟩
  have h2 : A + Aᵀ = 0 ↔ (Vᵀ * V) * Z₀ + Z₀ᵀ * (Vᵀ * V) = 0 := ⟨fun h => by
      dsimp only [Z₀]; rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc (Vᵀ * V) * (U * A * V) + Vᵀ * (Aᵀ * Uᵀ) * (Vᵀ * V)
          = Vᵀ * (V * U) * A * V + Vᵀ * Aᵀ * (Uᵀ * Vᵀ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (A + Aᵀ) * V := by
            rw [hVU, hUVT, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
        _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul],
    fun h => by
      rw [hA, Matrix.transpose_mul, Matrix.transpose_mul]
      calc V * Z₀ * U + Uᵀ * (Z₀ᵀ * Vᵀ)
          = (Uᵀ * Vᵀ) * V * Z₀ * U + Uᵀ * Z₀ᵀ * Vᵀ * (V * U) := by
            rw [hUVT, hVU, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * ((Vᵀ * V) * Z₀ + Z₀ᵀ * (Vᵀ * V)) * U := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]⟩
  rw [Matrix.mem_orthogonalGroup_iff', h1, h2, hgram,
    show Z₀ = (uReindex Ψ e A).submatrix e.symm e.symm from by ext; simp [Z₀, U, V, uReindex]]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero),
    smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero),
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  refine ⟨⟨fun h => by ext p q; simpa using congr_fun (congr_fun h (e p)) (e q),
    fun h => by rw [h]⟩, ⟨fun h => by
      ext p q; simpa [Matrix.add_apply] using congr_fun (congr_fun h (e p)) (e q), fun h => by
        ext i j; simpa [Matrix.add_apply] using congr_fun (congr_fun h (e.symm i)) (e.symm j)⟩⟩
private theorem psi_conj_iso_eq {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {n : ℕ} (Ψ : GL (Fin n) ℂ)
    (hn : n = sumDims (fun r => α r * μ r) + sumDims (fun r => α r * μ r))
    (hgram : (Ψ⁻¹).valᵀ * (Ψ⁻¹).val = -Complex.I •
      (Matrix.fromBlocks (0 : SMat α μ) 1 1 0).submatrix
        (finSumFinEquiv.trans (finCongr hn).symm).symm
        (finSumFinEquiv.trans (finCongr hn).symm).symm)
    {M : Matrix (Fin n) (Fin n) ℂ} {G₁ G₂ : SMat α μ}
    (hM : uReindex Ψ (finSumFinEquiv.trans (finCongr hn).symm) M = Matrix.fromBlocks G₁ 0 0 G₂)
    (hblk : ∀ Z₁₁ Z₁₂ Z₂₁ Z₂₂, Matrix.fromBlocks G₁ 0 0 G₂ * Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ =
      Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ * Matrix.fromBlocks G₁ 0 0 G₂ ↔
        Z₁₂ = 0 ∧ Z₂₁ = 0 ∧ IsBlockUpperToeplitz α μ Z₁₁ ∧ G₂ * Z₂₂ = Z₂₂ * G₂)
    (hG₂ : ∀ X : GL (Fin (sumDims fun r => α r * μ r)) ℂ,
      IsBlockUpperToeplitz α μ X.val → G₂ * (X⁻¹).valᵀ = (X⁻¹).valᵀ * G₂) :
    (isotropySubgroup M).map (conjToGLHom Ψ) = (pairedToeplitzSubgroup α μ hα).map
      (Matrix.GeneralLinearGroup.reindex ℂ (finCongr hn).symm).toMonoidHom := by
  let e := finSumFinEquiv.trans (finCongr hn).symm; let Φ := uReindex Ψ e
  ext g
  simp only [Subgroup.mem_map, mem_isotropySubgroup_iff_commute, mem_pairedToeplitzSubgroup_iff]
  constructor
  · rintro ⟨Q, hQc, rfl⟩
    let B := Φ (Q : Matrix (Fin n) (Fin n) ℂ); have hB := (Matrix.fromBlocks_toBlocks B).symm
    have hcm : Φ M * B = B * Φ M := by simpa [Φ, map_mul] using congrArg Φ hQc
    rw [hM, hB] at hcm
    rcases (hblk B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂).mp hcm with ⟨h12, h21, h11, _⟩
    have hgr := (uReindex_conj_form Ψ e hgram (Q : Matrix (Fin n) (Fin n) ℂ)).1.mp Q.2
    rw [show uReindex Ψ e (Q : Matrix (Fin n) (Fin n) ℂ) = B from rfl, hB, h12, h21] at hgr
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
      Matrix.fromBlocks_inj] at hgr
    let X : GL (Fin (sumDims fun r => α r * μ r)) ℂ := ⟨B.toBlocks₁₁, (B.toBlocks₂₂)ᵀ,
      by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (mul_eq_one_comm.mp hgr.2.1),
      hgr.2.2.1⟩
    refine ⟨pairedBlockGLHom _ X, ⟨X, (mem_toeplitzBlockGroup_iff α μ hα X).mpr h11, rfl⟩,
      Units.ext ?_⟩
    rw [coe_conjToGLHom]
    have hQB : Ψ.val * (Q : Matrix (Fin n) (Fin n) ℂ) * (Ψ⁻¹).val = B.submatrix e.symm e.symm := by
      ext; simp [B, Φ, uReindex]
    change Matrix.reindex (finCongr hn).symm (finCongr hn).symm
        ((Matrix.fromBlocks X.val 0 0 (X⁻¹).valᵀ).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) =
      Ψ.val * (Q : Matrix (Fin n) (Fin n) ℂ) * (Ψ⁻¹).val
    rw [show (X⁻¹).valᵀ = B.toBlocks₂₂ from Matrix.transpose_transpose _, hQB, hB, h12, h21]
    ext i j; simp [X, e]
  · rintro ⟨Y, ⟨X, hX, hY⟩, rfl⟩
    let B := Matrix.fromBlocks X.val 0 0 (X⁻¹).valᵀ; let Qm := Φ.symm B
    have hXi : (X⁻¹).val * X.val = 1 := congrArg Units.val (inv_mul_cancel X)
    have hQo : Qm ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
      rw [(uReindex_conj_form Ψ e hgram Qm).1, show uReindex Ψ e Qm = B from Φ.apply_symm_apply B]
      simp only [B, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero,
        zero_add, hXi]
      rw [← Matrix.transpose_mul, hXi, Matrix.transpose_one]
    have hXt := (mem_toeplitzBlockGroup_iff α μ hα X).mp hX
    have hQc : M * Qm = Qm * M := Φ.injective <| by
      rw [map_mul, map_mul, show Φ M = _ from hM, show Φ Qm = B from Φ.apply_symm_apply B]
      exact (hblk _ _ _ _).mpr ⟨rfl, rfl, hXt, hG₂ X hXt⟩
    refine ⟨⟨Qm, hQo⟩, hQc, Units.ext ?_⟩; rw [coe_conjToGLHom]
    have hUQ : Ψ.val * Qm * (Ψ⁻¹).val = B.submatrix e.symm e.symm := by
      have hc : Φ Qm = B := Φ.apply_symm_apply B; rw [← hc]; ext; simp [Φ, uReindex]
    change Ψ.val * Qm * (Ψ⁻¹).val = Matrix.reindex (finCongr hn).symm (finCongr hn).symm Y.val
    rw [hUQ, hY]; ext i j; simp [B, e]
private noncomputable def psi_lieEquiv {N : ℕ} (α μ : Fin N → ℕ) {n : ℕ}
    (Ψ : GL (Fin n) ℂ) (e : Fin (sumDims fun r => α r * μ r) ⊕ Fin (sumDims fun r => α r * μ r) ≃
      Fin n)
    (hgram : (Ψ⁻¹).valᵀ * (Ψ⁻¹).val =
      -Complex.I • (Matrix.fromBlocks (0 : SMat α μ) 1 1 0).submatrix e.symm e.symm)
    {M : Matrix (Fin n) (Fin n) ℂ} {G₁ G₂ : SMat α μ}
    (hM : uReindex Ψ e M = Matrix.fromBlocks G₁ 0 0 G₂)
    (hblk : ∀ Z₁₁ Z₁₂ Z₂₁ Z₂₂, Matrix.fromBlocks G₁ 0 0 G₂ * Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ =
      Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ * Matrix.fromBlocks G₁ 0 0 G₂ ↔
        Z₁₂ = 0 ∧ Z₂₁ = 0 ∧ IsBlockUpperToeplitz α μ Z₁₁ ∧ G₂ * Z₂₂ = Z₂₂ * G₂)
    (hG₂ : ∀ X : SMat α μ, IsBlockUpperToeplitz α μ X → G₂ * (-Xᵀ) = (-Xᵀ) * G₂) :
    isotropyLieSubmodule M ≃ₗ[ℂ] blockUpperToeplitzSubmodule α μ :=
  let Φ := uReindex Ψ e
  { toFun := fun Y => ⟨(Φ Y.1).toBlocks₁₁, by
      rw [mem_blockUpperToeplitzSubmodule_iff]
      have hc : Φ M * Φ Y.1 = Φ Y.1 * Φ M := by
        simpa [Φ, map_mul] using congrArg Φ ((mem_isotropyLieSubmodule_iff _ Y.1).mp Y.2).2.symm
      rw [show Φ M = _ from hM, (Matrix.fromBlocks_toBlocks (Φ Y.1)).symm] at hc
      exact ((hblk _ _ _ _).mp hc).2.2.1⟩
    invFun := fun X => let B := Matrix.fromBlocks X.1 0 0 (-X.1ᵀ); ⟨Φ.symm B, by
      have hX := (mem_blockUpperToeplitzSubmodule_iff α μ X.1).mp X.2
      rw [mem_isotropyLieSubmodule_iff, (uReindex_conj_form Ψ e hgram _).2,
        show uReindex Ψ e (Φ.symm B) = B from Φ.apply_symm_apply B]
      refine ⟨by simp [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_add, Matrix.fromBlocks_zero], Φ.injective ?_⟩
      rw [map_mul, map_mul, show Φ M = _ from hM, Φ.apply_symm_apply]
      exact ((hblk _ _ _ _).mpr ⟨rfl, rfl, hX, hG₂ X.1 hX⟩).symm⟩
    map_add' := fun _ _ => Subtype.ext <| by ext; simp [map_add, Matrix.toBlocks₁₁]
    map_smul' := fun _ _ => Subtype.ext <| by ext; simp [map_smul, Matrix.toBlocks₁₁]
    left_inv := fun Y => Subtype.ext <| by
      let B := Φ Y.1; have hB := (Matrix.fromBlocks_toBlocks B).symm
      rcases (mem_isotropyLieSubmodule_iff _ Y.1).mp Y.2 with ⟨hs, hc⟩
      have hcb : Φ M * B = B * Φ M := by simpa [Φ, B, map_mul] using congrArg Φ hc.symm
      rw [show Φ M = _ from hM, hB] at hcb
      rcases (hblk B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂).mp hcb with ⟨h12, h21, _, _⟩
      have hgr := (uReindex_conj_form Ψ e hgram Y.1).2.mp hs
      rw [show uReindex Ψ e Y.1 = B from rfl, hB, h12, h21, ← Matrix.fromBlocks_zero] at hgr
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
        Matrix.fromBlocks_add, Matrix.fromBlocks_inj] at hgr
      have hBs : B = Matrix.fromBlocks B.toBlocks₁₁ 0 0 (-B.toBlocks₁₁ᵀ) := by
        nth_rw 1 [hB]; rw [h12, h21, eq_neg_of_add_eq_zero_left hgr.2.1]
      exact (congrArg Φ.symm hBs).symm.trans (Φ.symm_apply_apply Y.1)
    right_inv := fun X => Subtype.ext <| by
      change (Φ (Φ.symm (Matrix.fromBlocks X.1 0 0 (-X.1ᵀ)))).toBlocks₁₁ = X.1
      rw [Φ.apply_symm_apply]; rfl }
private theorem exp_neg_swGen_comm {N : ℕ} (α μ : Fin N → ℕ) (lam : ℂ) {X : SMat α μ}
    (hX : IsBlockUpperToeplitz α μ X) :
    NormedSpace.exp (-swGen α μ lam) * X = X * NormedSpace.exp (-swGen α μ lam) := by
  have h1 := (exp_swGen_comm α μ lam X).mpr hX
  set E := NormedSpace.exp (swGen α μ lam); set E' := NormedSpace.exp (-swGen α μ lam)
  have hu : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  have hEE' : E * E' = 1 := by rw [show E' = E⁻¹ from Matrix.exp_neg _, Matrix.mul_nonsing_inv _ hu]
  have hE'E : E' * E = 1 := by rw [show E' = E⁻¹ from Matrix.exp_neg _, Matrix.nonsing_inv_mul _ hu]
  calc E' * X = E' * (X * E) * E' := by simp only [Matrix.mul_assoc, hEE', Matrix.mul_one]
    _ = E' * (E * X) * E' := by rw [h1]
    _ = X * E' := by rw [← Matrix.mul_assoc E' E, hE'E, Matrix.one_mul]
private theorem u_inv_comm {d : ℕ} {G : Matrix (Fin d) (Fin d) ℂ} {X : GL (Fin d) ℂ}
    (h : G * X.val = X.val * G) : (X⁻¹).val * G = G * (X⁻¹).val := by
  have h1 : X.val * (X⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel X)
  have h2 : (X⁻¹).val * X.val = 1 := congrArg Units.val (inv_mul_cancel X)
  calc (X⁻¹).val * G = (X⁻¹).val * (G * X.val) * (X⁻¹).val := by
          simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = G * (X⁻¹).val := by rw [h, ← Matrix.mul_assoc _ X.val, h2, Matrix.one_mul]

/-- Theorem 2.5(1) (`\label{stabw1}`, `(4.26)`): for `StrictAnti α` and `lam ≠ 0`, conjugation by
`stabw1Psi α μ` maps `isotropySubgroup (skewNonzeroForm α μ lam)` onto `pairedToeplitzSubgroup`
reindexed to the ambient dimension. -/
theorem thm_stabw1_skew_conj {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hlam : lam ≠ 0) :
    (isotropySubgroup (skewNonzeroForm α μ lam)).map (conjToGLHom (stabw1Psi α μ)) =
      (pairedToeplitzSubgroup α μ hα).map
        (Matrix.GeneralLinearGroup.reindex ℂ
          (finCongr (nonzeroFormDim_eq α μ)).symm).toMonoidHom :=
  psi_conj_iso_eq hα (stabw1Psi α μ) (nonzeroFormDim_eq α μ)
    (psi_inv_gram α μ) (psi_skew α μ lam) (skew_comm_blk hlam)
    fun X hX => by
      have htr := congrArg Matrix.transpose (u_inv_comm ((swGen_comm α μ lam X.val).mpr hX))
      rw [Matrix.transpose_mul, Matrix.transpose_mul] at htr
      rw [Matrix.neg_mul, Matrix.mul_neg, htr]

/-- Theorem 2.5(1): for `StrictAnti α` and `exp(lam) ≠ ±1`, conjugation by
`stabw1Psi α μ` maps `isotropySubgroup (orthNonzeroForm α μ lam)` onto `pairedToeplitzSubgroup`
reindexed to the ambient dimension. -/
theorem thm_stabw1_orth_conj {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hexp : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    (isotropySubgroup (orthNonzeroForm α μ lam)).map (conjToGLHom (stabw1Psi α μ)) =
      (pairedToeplitzSubgroup α μ hα).map
        (Matrix.GeneralLinearGroup.reindex ℂ
          (finCongr (nonzeroFormDim_eq α μ)).symm).toMonoidHom :=
  psi_conj_iso_eq hα (stabw1Psi α μ) (nonzeroFormDim_eq α μ)
    (psi_inv_gram α μ) (psi_orth α μ lam) (orth_comm_blk hexp)
    fun X hX => by
      simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose
        (u_inv_comm (exp_neg_swGen_comm α μ lam hX))

/-- Theorem 2.5(1): for `StrictAnti α` and `exp(lam) ≠ ±1`, the isotropy
subgroups of `skewNonzeroForm` and `orthNonzeroForm` coincide. -/
theorem thm_stabw1_isotropy_eq {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hexp : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    isotropySubgroup (skewNonzeroForm α μ lam) = isotropySubgroup (orthNonzeroForm α μ lam) := by
  apply Subgroup.map_injective (conjToGLHom_injective (stabw1Psi α μ))
  rw [thm_stabw1_skew_conj hα (fun h => hexp.1 (by simp [h])), thm_stabw1_orth_conj hα hexp]

private noncomputable def mulEquivOfConjEq {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {M : DMat μ (fun r => 2 * α r)}
    (hconj : (isotropySubgroup M).map (conjToGLHom (stabw1Psi α μ)) =
      (pairedToeplitzSubgroup α μ hα).map
        (Matrix.GeneralLinearGroup.reindex ℂ
          (finCongr (nonzeroFormDim_eq α μ)).symm).toMonoidHom) :
    isotropySubgroup M ≃* toeplitzBlockGroup α μ hα :=
  ((isotropySubgroup M).equivMapOfInjective
    (conjToGLHom (stabw1Psi α μ)) (conjToGLHom_injective (stabw1Psi α μ))).trans <|
    (MulEquiv.subgroupCongr hconj).trans <|
      ((pairedToeplitzSubgroup α μ hα).equivMapOfInjective
        (Matrix.GeneralLinearGroup.reindex ℂ (finCongr (nonzeroFormDim_eq α μ)).symm).toMonoidHom
        (Matrix.GeneralLinearGroup.reindex ℂ (finCongr (nonzeroFormDim_eq α μ)).symm).injective
      ).symm.trans <| ((toeplitzBlockGroup α μ hα).equivMapOfInjective _ (pb_inj _)).symm

/-- Theorem 2.5(1): group isomorphism `Σ_{𝒦_λ} ≃* 𝕋^{α,μ}` for `StrictAnti α`
and `lam ≠ 0`. -/
noncomputable def thm_stabw1_skew_mulEquiv {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hlam : lam ≠ 0) :
    isotropySubgroup (skewNonzeroForm α μ lam) ≃* toeplitzBlockGroup α μ hα :=
  mulEquivOfConjEq hα (thm_stabw1_skew_conj hα hlam)

/-- Theorem 2.5(1): group isomorphism `Σ_{𝒪_λ} ≃* 𝕋^{α,μ}` for `StrictAnti α`
and `exp(lam) ≠ ±1`. -/
noncomputable def thm_stabw1_orth_mulEquiv {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hexp : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    isotropySubgroup (orthNonzeroForm α μ lam) ≃* toeplitzBlockGroup α μ hα :=
  mulEquivOfConjEq hα (thm_stabw1_orth_conj hα hexp)

/-- `ℂ`-linear equivalence between `isotropyLieSubmodule (skewNonzeroForm α μ lam)` and
`blockUpperToeplitzSubmodule α μ` for `lam ≠ 0` via `stabw1Psi` conjugation. -/
noncomputable def thm_stabw1_skew_lieEquiv {N : ℕ} (α μ : Fin N → ℕ) {lam : ℂ} (hlam : lam ≠ 0) :
    isotropyLieSubmodule (skewNonzeroForm α μ lam) ≃ₗ[ℂ] blockUpperToeplitzSubmodule α μ :=
  psi_lieEquiv α μ (stabw1Psi α μ) (swPE α μ) (psi_inv_gram α μ)
    (psi_skew α μ lam) (skew_comm_blk hlam) fun X hX => by
      have htr := congrArg Matrix.transpose ((swGen_comm α μ lam X).mpr hX)
      rw [Matrix.transpose_mul, Matrix.transpose_mul] at htr
      rw [neg_mul_neg, neg_mul_neg, htr]

/-- `ℂ`-linear equivalence between `isotropyLieSubmodule (orthNonzeroForm α μ lam)` and
`blockUpperToeplitzSubmodule α μ` for `exp(lam) ≠ ±1` via `stabw1Psi` conjugation. -/
noncomputable def thm_stabw1_orth_lieEquiv {N : ℕ} (α μ : Fin N → ℕ)
    {lam : ℂ} (hexp : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    isotropyLieSubmodule (orthNonzeroForm α μ lam) ≃ₗ[ℂ] blockUpperToeplitzSubmodule α μ :=
  psi_lieEquiv α μ (stabw1Psi α μ) (swPE α μ) (psi_inv_gram α μ)
    (psi_orth α μ lam) (orth_comm_blk hexp) fun X hX => by
      have htr := congrArg Matrix.transpose (exp_neg_swGen_comm α μ lam hX)
      rw [Matrix.transpose_mul, Matrix.transpose_mul] at htr
      rw [Matrix.mul_neg, Matrix.neg_mul, htr]

/-- Theorem 2.5(1): complex Lie-algebra dimension of `Σ_{𝒦_λ}` (`lam ≠ 0`). -/
theorem thm_stabw1_skew_dim {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hlam : lam ≠ 0) :
    Module.finrank ℂ (isotropyLieSubmodule (skewNonzeroForm α μ lam)) =
      ∑ r : Fin N, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α r * μ s) := by
  rw [(thm_stabw1_skew_lieEquiv α μ hlam).finrank_eq, finrank_blockUpperToeplitzSubmodule α μ hα]

/-- Theorem 2.5(1): complex Lie-algebra dimension of `Σ_{𝒪_λ}` (`e^λ ≠ ±1`). -/
theorem thm_stabw1_orth_dim {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hexp : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    Module.finrank ℂ (isotropyLieSubmodule (orthNonzeroForm α μ lam)) =
      ∑ r : Fin N, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α r * μ s) := by
  rw [(thm_stabw1_orth_lieEquiv α μ hexp).finrank_eq, finrank_blockUpperToeplitzSubmodule α μ hα]

/-- Theorem 2.5(1): affine coordinate-ring Krull dimension of `Σ_{𝒦_λ}` and
`Σ_{𝒪_λ}` over `ℂ` via `isotropyHopfIdeal`. -/
theorem thm_stabw1_krullDim {N : ℕ} {α μ : Fin N → ℕ} (hα : StrictAnti α)
    {lam : ℂ} (hexp : Complex.exp lam ≠ 1 ∧ Complex.exp lam ≠ -1) :
    ringKrullDim (↑(TauCeti.GeneralLinear.coordinateHopfAlgebra ℂ
        (sumDims fun r => μ r * (2 * α r))) ⧸
          (isotropyHopfIdeal (skewNonzeroForm α μ lam)).toIdeal) =
      ((∑ r : Fin N, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α r * μ s) : ℕ) :
        WithBot ℕ∞) ∧
    ringKrullDim (↑(TauCeti.GeneralLinear.coordinateHopfAlgebra ℂ
        (sumDims fun r => μ r * (2 * α r))) ⧸
          (isotropyHopfIdeal (orthNonzeroForm α μ lam)).toIdeal) =
      ((∑ r : Fin N, μ r * (α r * μ r + 2 * ∑ s ∈ Finset.univ.filter (· < r), α r * μ s) : ℕ) :
        WithBot ℕ∞) := by
  rw [ringKrullDim_isotropyHopfIdeal_eq, ringKrullDim_isotropyHopfIdeal_eq,
    thm_stabw1_skew_dim hα (fun h => hexp.1 (by simp [h])), thm_stabw1_orth_dim hα hexp]
  exact ⟨rfl, rfl⟩

/-! ### 3. Remark 2.6(ii): orthogonal-similarity orbit dimension & codimension -/

/-- Complex Lie algebra `𝔰𝔬_n(ℂ) = {X | X + Xᵀ = 0}` of `O_n(ℂ)`. -/
def skewSymmSubmodule (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | X + Xᵀ = 0}
  add_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq, Matrix.transpose_add]
    calc A + B + (Aᵀ + Bᵀ) = (A + Aᵀ) + (B + Bᵀ) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  zero_mem' := by simp
  smul_mem' c A hA := by rw [Set.mem_ofPred_eq, Matrix.transpose_smul, ← smul_add, hA, smul_zero]

/-- Membership in `skewSymmSubmodule n` is `X + Xᵀ = 0`. -/
@[simp]
theorem mem_skewSymmSubmodule_iff (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ skewSymmSubmodule n ↔ X + Xᵀ = 0 := by rfl

/-- Complex dimension `dim_ℂ 𝔰𝔬_n(ℂ) = n(n - 1)/2`. -/
theorem finrank_skewSymmSubmodule (n : ℕ) :
    Module.finrank ℂ (skewSymmSubmodule n) = n * (n - 1) / 2 := by
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let e : skewSymmSubmodule n ≃ₗ[ℂ] (P → ℂ) :=
    { toFun := fun X p => X.1 p.1.1 p.1.2
      invFun := fun f => ⟨Matrix.of fun i j =>
        if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0,
        (mem_skewSymmSubmodule_iff n _).mpr <| by
          ext i j; simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.zero_apply]
          by_cases hij : i < j
          · simp [hij, not_lt_of_gt hij]
          · by_cases hji : j < i <;> simp [hij, hji]⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun X => Subtype.ext <| by
        ext i j; have hX := congr_fun (congr_fun ((mem_skewSymmSubmodule_iff n X.1).mp X.2) i) j
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hX
        change (if h : i < j then X.1 i j else if h' : j < i then -X.1 j i else 0) = X.1 i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij]
        · simp only [lt_irrefl, ↓reduceDIte]
          exact (mul_eq_zero.mp (by rw [two_mul]; exact hX : (2 : ℂ) * X.1 i i = 0)).resolve_left
            (two_ne_zero' ℂ) |>.symm
        · simp only [not_lt_of_gt hji, hji, ↓reduceDIte]; exact (eq_neg_of_add_eq_zero_left hX).symm
      right_inv := fun f => by ext ⟨⟨i, j⟩, h⟩; simp [h] }
  let ec : P ≃ Σ j : Fin n, Fin j.1 :=
    ⟨fun ⟨⟨i, j⟩, h⟩ => ⟨j, ⟨i.1, h⟩⟩, fun ⟨j, i⟩ => ⟨(⟨i.1, i.2.trans j.2⟩, j), i.2⟩,
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_congr ec, Fintype.card_sigma]
  simp only [Fintype.card_fin]; rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id]

/-- Infinitesimal orthogonal-similarity orbit map `X ↦ Xᵀ M + M X` (`= M X - X M`) at `M` from
`skewSymmSubmodule n = Lie(O_n(ℂ))` into `Matrix (Fin n) (Fin n) ℂ`. -/
def orthSimTangentMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    skewSymmSubmodule n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := X.1ᵀ * M + M * X.1
  map_add' _ _ := by
    simp only [Submodule.coe_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' _ _ := by simp [Matrix.transpose_smul, smul_add]

/-- Evaluation formula for `orthSimTangentMap`. -/
@[simp]
theorem orthSimTangentMap_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (X : skewSymmSubmodule n) :
    orthSimTangentMap M X = X.1ᵀ * M + M * X.1 := by rfl

/-- Remark 2.6(ii): for any `n × n` matrix `M`, the complex dimension of the
orthogonal-similarity orbit tangent space at `M` equals `n(n - 1)/2 - dim_ℂ Σ_M`. -/
theorem remark_OpI_orbit_codim {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.range (orthSimTangentMap M)) +
        Module.finrank ℂ (isotropyLieSubmodule M) = n * (n - 1) / 2 ∧
      Module.finrank ℂ (LinearMap.range (orthSimTangentMap M)) =
        n * (n - 1) / 2 - Module.finrank ℂ (isotropyLieSubmodule M) := by
  let ke : LinearMap.ker (orthSimTangentMap M) ≃ₗ[ℂ] isotropyLieSubmodule M :=
    { toFun := fun X => ⟨X.1.1, by
        have hs := (mem_skewSymmSubmodule_iff n X.1.1).mp X.1.2
        have hk : X.1.1ᵀ * M + M * X.1.1 = 0 := LinearMap.mem_ker.mp X.2
        rw [eq_neg_of_add_eq_zero_right hs, Matrix.neg_mul, neg_add_eq_zero] at hk
        exact (mem_isotropyLieSubmodule_iff M X.1.1).mpr ⟨hs, hk⟩⟩
      invFun := fun Y => ⟨⟨Y.1, (mem_skewSymmSubmodule_iff n Y.1).mpr
          ((mem_isotropyLieSubmodule_iff M Y.1).mp Y.2).1⟩, by
        rcases (mem_isotropyLieSubmodule_iff M Y.1).mp Y.2 with ⟨hs, hc⟩
        rw [LinearMap.mem_ker, orthSimTangentMap_apply]; change Y.1ᵀ * M + M * Y.1 = 0
        rw [eq_neg_of_add_eq_zero_right hs, Matrix.neg_mul, hc, neg_add_cancel]⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have hsum : Module.finrank ℂ (LinearMap.range (orthSimTangentMap M)) +
      Module.finrank ℂ (isotropyLieSubmodule M) = n * (n - 1) / 2 := by
    rw [← ke.finrank_eq, LinearMap.finrank_range_add_finrank_ker, finrank_skewSymmSubmodule]
  exact ⟨hsum, Nat.eq_sub_of_add_eq hsum⟩

end Papers.arxiv_2512_14871
