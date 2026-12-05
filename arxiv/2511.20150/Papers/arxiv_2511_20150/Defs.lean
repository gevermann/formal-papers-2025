module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Michael Günther, Daniel
   Ševčovič, "Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems",
   arXiv:2511.20150v1, https://arxiv.org/abs/2511.20150. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.SpectralPseudoinverse

/-!
# General and Special Port-Hamiltonian ODE Systems (Section 2)

Formalizes Section 2 (`\label{sec:pHODE}`) of Ehrhardt, Günther, and Ševčovič,
"Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems" (`arXiv:2511.20150v1`),
under standard Lean axioms.

## Main declarations

- **Block structure and dissipation matrices**: `Papers.«arxiv-2511.20150».gammaMatrix`,
  `Papers.«arxiv-2511.20150».wMatrix`, `Papers.«arxiv-2511.20150».gammaMatrix_transpose_eq_neg_iff`,
  `Papers.«arxiv-2511.20150».wMatrix_isSymm_iff`.
- **General pHODE systems and dissipation balance**: `Papers.«arxiv-2511.20150».IsGeneralPHSystem`,
  `Papers.«arxiv-2511.20150».IsGeneralPHTrajectoryOn`,
  `Papers.«arxiv-2511.20150».hasDerivAt_H_comp_generalPH`,
  `Papers.«arxiv-2511.20150».hasDerivAt_H_comp_generalPH_le`,
  `Papers.«arxiv-2511.20150».H_sub_H_le_integral_generalPH`,
  `Papers.«arxiv-2511.20150».generalPH_nonvacuity_witness`.
- **Remark on vanishing feed-through (`S = 0`, `N = 0`)**:
  `Papers.«arxiv-2511.20150».wMatrix_zero_posSemidef_iff`,
  `Papers.«arxiv-2511.20150».wMatrix_zero_indefinite_of_ne_zero`.
- **Special pHODE systems and upstream `PaperLib` bridge**:
  `Papers.«arxiv-2511.20150».IsSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».IsSpecialPHTrajectoryOn`,
  `Papers.«arxiv-2511.20150».isGeneralPHSystem_zero_iff`,
  `Papers.«arxiv-2511.20150».isGeneralPHTrajectoryOn_zero_iff`,
  `Papers.«arxiv-2511.20150».hasDerivAt_H_comp_specialPH`,
  `Papers.«arxiv-2511.20150».hasDerivAt_H_comp_specialPH_le`,
  `Papers.«arxiv-2511.20150».H_sub_H_le_integral_specialPH`,
  `Papers.«arxiv-2511.20150».IsSpecialPHSystem.toIsPortHamiltonian`,
  `Papers.«arxiv-2511.20150».specialPH_nonvacuity_witness`.

## Source correspondence

From `arXiv_preprint.tex` (Section `\label{sec:pHODE}`):
- `\eqref{pHODE}` (lines 169–193): `gammaMatrix`, `wMatrix`, `IsGeneralPHSystem`,
  `IsGeneralPHTrajectoryOn`.
- `\eqref{eq:dissineq}` (lines 194–201): `hasDerivAt_H_comp_generalPH`,
  `hasDerivAt_H_comp_generalPH_le`, `H_sub_H_le_integral_generalPH`.
- Remark `\label{pHODE.special}` (lines 203–220): `wMatrix_zero_posSemidef_iff`,
  `wMatrix_zero_indefinite_of_ne_zero`, `IsSpecialPHSystem`, `IsSpecialPHTrajectoryOn`,
  `isGeneralPHSystem_zero_iff`, `isGeneralPHTrajectoryOn_zero_iff`.

## Formalization notes

- At `arXiv_preprint.tex:178-182`, the input/output vector dimension is written `m` (`u, y ∈ ℝ^m`)
  while the matrix dimensions of `B, P` and `S, N` are written `p`; these denote the same port
  index type `m`. At `arXiv_preprint.tex:179,181`, `\mathcal{X}(\mathcal{S}, ...)` denotes
  `\mathcal{C}(\mathcal{X}, ...)`.
- No mathematical discrepancies in Section 2; see `Papers/arxiv-2511.20150/README.md`.
-/

public section

namespace Papers.arxiv_2511_20150

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

/-! ### 1. Structure and dissipation block matrices -/

section BlockMatrices

variable {n m : Type*}

/-- Extended interconnection matrix `Γ = [J, B; -Bᵀ, N]` on `n ⊕ m` for a general pHODE. -/
@[expose] def gammaMatrix (J : Matrix n n ℝ) (B : Matrix n m ℝ) (N : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks J B (-Bᵀ) N

/-- Definitional expansion of `gammaMatrix`. -/
theorem gammaMatrix_def (J : Matrix n n ℝ) (B : Matrix n m ℝ) (N : Matrix m m ℝ) :
    gammaMatrix J B N = Matrix.fromBlocks J B (-Bᵀ) N := rfl

@[simp, grind =]
theorem gammaMatrix_inl_inl (J : Matrix n n ℝ) (B : Matrix n m ℝ) (N : Matrix m m ℝ) (i j : n) :
    gammaMatrix J B N (Sum.inl i) (Sum.inl j) = J i j := rfl

@[simp, grind =]
theorem gammaMatrix_inl_inr (J : Matrix n n ℝ) (B : Matrix n m ℝ) (N : Matrix m m ℝ)
    (i : n) (k : m) :
    gammaMatrix J B N (Sum.inl i) (Sum.inr k) = B i k := rfl

@[simp, grind =]
theorem gammaMatrix_inr_inl (J : Matrix n n ℝ) (B : Matrix n m ℝ) (N : Matrix m m ℝ)
    (k : m) (j : n) :
    gammaMatrix J B N (Sum.inr k) (Sum.inl j) = -B j k := rfl

@[simp, grind =]
theorem gammaMatrix_inr_inr (J : Matrix n n ℝ) (B : Matrix n m ℝ) (N : Matrix m m ℝ) (k l : m) :
    gammaMatrix J B N (Sum.inr k) (Sum.inr l) = N k l := rfl

/-- Skew-symmetry of `gammaMatrix J B N` holds if and only if both `J` and `N` are skew-symmetric.
-/
theorem gammaMatrix_transpose_eq_neg_iff (J : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : Matrix m m ℝ) :
    (gammaMatrix J B N)ᵀ = -gammaMatrix J B N ↔ Jᵀ = -J ∧ Nᵀ = -N := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrArg (fun M : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦ M (Sum.inl i) (Sum.inl j)) h
      simpa [gammaMatrix_inl_inl] using hij
    · ext k l
      have hkl := congrArg (fun M : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦ M (Sum.inr k) (Sum.inr l)) h
      simpa [gammaMatrix_inr_inr] using hkl
  · rintro ⟨hJ, hN⟩
    rw [gammaMatrix_def, fromBlocks_transpose, fromBlocks_neg, hJ, hN, transpose_neg,
      transpose_transpose, neg_neg]

/-- Extended dissipation matrix `W = [R, P; Pᵀ, S]` on `n ⊕ m` for a general pHODE. -/
@[expose] def wMatrix (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks R P Pᵀ S

/-- Definitional expansion of `wMatrix`. -/
theorem wMatrix_def (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) :
    wMatrix R P S = Matrix.fromBlocks R P Pᵀ S := rfl

@[simp, grind =]
theorem wMatrix_inl_inl (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) (i j : n) :
    wMatrix R P S (Sum.inl i) (Sum.inl j) = R i j := rfl

@[simp, grind =]
theorem wMatrix_inl_inr (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ)
    (i : n) (k : m) :
    wMatrix R P S (Sum.inl i) (Sum.inr k) = P i k := rfl

@[simp, grind =]
theorem wMatrix_inr_inl (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ)
    (k : m) (j : n) :
    wMatrix R P S (Sum.inr k) (Sum.inl j) = P j k := rfl

@[simp, grind =]
theorem wMatrix_inr_inr (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) (k l : m) :
    wMatrix R P S (Sum.inr k) (Sum.inr l) = S k l := rfl

/-- Symmetry of `wMatrix R P S` holds if and only if both `R` and `S` are symmetric. -/
theorem wMatrix_isSymm_iff (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) :
    (wMatrix R P S).IsSymm ↔ Rᵀ = R ∧ Sᵀ = S := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrArg (fun M : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦ M (Sum.inl i) (Sum.inl j)) h.eq
      simpa [wMatrix_inl_inl] using hij
    · ext k l
      have hkl := congrArg (fun M : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦ M (Sum.inr k) (Sum.inr l)) h.eq
      simpa [wMatrix_inr_inr] using hkl
  · rintro ⟨hR, hS⟩
    rw [Matrix.IsSymm, wMatrix_def, fromBlocks_transpose, transpose_transpose, hR, hS]

private lemma sum_elim_dotProduct_wMatrix [Fintype n] [Fintype m]
    (R : Matrix n n ℝ) (P : Matrix n m ℝ) (S : Matrix m m ℝ) (z : n → ℝ) (u : m → ℝ) :
    Sum.elim z u ⬝ᵥ (wMatrix R P S) *ᵥ Sum.elim z u =
      z ⬝ᵥ R *ᵥ z + z ⬝ᵥ P *ᵥ u + u ⬝ᵥ Pᵀ *ᵥ z + u ⬝ᵥ S *ᵥ u := by
  rw [wMatrix_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma dotProduct_single_mulVec_single {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (M : Matrix a b ℝ) (i : a) (j : b) (r s : ℝ) :
    Pi.single i r ⬝ᵥ M *ᵥ Pi.single j s = r * s * M i j := by
  simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Remark on vanishing feed-through `S = 0`: `[R, P; Pᵀ, 0]` is positive semidefinite if and
only if `R` is positive semidefinite and `P = 0`. -/
theorem wMatrix_zero_posSemidef_iff [Finite n] [Finite m]
    (R : Matrix n n ℝ) (P : Matrix n m ℝ) :
    (wMatrix R P (0 : Matrix m m ℝ)).PosSemidef ↔ R.PosSemidef ∧ P = 0 := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  constructor
  · intro hW
    have hR : R.PosSemidef := by
      have hsub := hW.submatrix Sum.inl
      have heq : (wMatrix R P (0 : Matrix m m ℝ)).submatrix Sum.inl Sum.inl = R := by
        ext i j; simp [wMatrix_inl_inl]
      rwa [heq] at hsub
    refine ⟨hR, ?_⟩
    classical
    ext i j
    by_contra hPij
    change P i j ≠ 0 at hPij
    let t : ℝ := (R i i + 1) / (2 * P i j)
    let v : n ⊕ m → ℝ := Sum.elim (Pi.single i (1 : ℝ)) (Pi.single j (-t))
    have hv : 0 ≤ v ⬝ᵥ (wMatrix R P (0 : Matrix m m ℝ)) *ᵥ v := by
      simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg v
    have hcomm : Pi.single j (-t) ⬝ᵥ Pᵀ *ᵥ Pi.single i (1 : ℝ) =
        Pi.single i (1 : ℝ) ⬝ᵥ P *ᵥ Pi.single j (-t) := by
      calc Pi.single j (-t) ⬝ᵥ Pᵀ *ᵥ Pi.single i (1 : ℝ)
          = (Pi.single j (-t) ᵥ* Pᵀ) ⬝ᵥ Pi.single i (1 : ℝ) := dotProduct_mulVec _ _ _
        _ = (P *ᵥ Pi.single j (-t)) ⬝ᵥ Pi.single i (1 : ℝ) := by rw [vecMul_transpose]
        _ = Pi.single i (1 : ℝ) ⬝ᵥ P *ᵥ Pi.single j (-t) := dotProduct_comm _ _
    have hval : v ⬝ᵥ (wMatrix R P (0 : Matrix m m ℝ)) *ᵥ v = R i i - 2 * t * P i j := by
      dsimp only [v]
      rw [sum_elim_dotProduct_wMatrix, hcomm, zero_mulVec, dotProduct_zero, add_zero]
      rw [dotProduct_single_mulVec_single, dotProduct_single_mulVec_single]
      ring
    have hneg : R i i - 2 * t * P i j = -1 := by
      dsimp only [t]
      have h2 : 2 * P i j ≠ 0 := mul_ne_zero two_ne_zero hPij
      field_simp [h2]
      ring
    linarith
  · rintro ⟨hR, rfl⟩
    rw [wMatrix_def]
    exact Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hR, Matrix.PosSemidef.zero⟩

/-- When `P ≠ 0`, `wMatrix R P 0` is strictly indefinite: its quadratic form attains both strictly
positive and strictly negative values. -/
theorem wMatrix_zero_indefinite_of_ne_zero [Fintype n] [Fintype m]
    {R : Matrix n n ℝ} {P : Matrix n m ℝ} (hP : P ≠ 0) :
    (∃ v₁ : n ⊕ m → ℝ, 0 < v₁ ⬝ᵥ (wMatrix R P (0 : Matrix m m ℝ)) *ᵥ v₁) ∧
      (∃ v₂ : n ⊕ m → ℝ, v₂ ⬝ᵥ (wMatrix R P (0 : Matrix m m ℝ)) *ᵥ v₂ < 0) := by
  classical
  have hex : ∃ i j, P i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i, j, hPij⟩ := hex
  have h2 : 2 * P i j ≠ 0 := mul_ne_zero two_ne_zero hPij
  let eval : ℝ → ℝ := fun t ↦
    Sum.elim (Pi.single i (1 : ℝ)) (Pi.single j t) ⬝ᵥ
      (wMatrix R P (0 : Matrix m m ℝ)) *ᵥ Sum.elim (Pi.single i (1 : ℝ)) (Pi.single j t)
  have heval : ∀ t : ℝ, eval t = R i i + 2 * t * P i j := fun t ↦ by
    dsimp only [eval]
    have hcomm : Pi.single j t ⬝ᵥ Pᵀ *ᵥ Pi.single i (1 : ℝ) =
        Pi.single i (1 : ℝ) ⬝ᵥ P *ᵥ Pi.single j t := by
      calc Pi.single j t ⬝ᵥ Pᵀ *ᵥ Pi.single i (1 : ℝ)
          = (Pi.single j t ᵥ* Pᵀ) ⬝ᵥ Pi.single i (1 : ℝ) := dotProduct_mulVec _ _ _
        _ = (P *ᵥ Pi.single j t) ⬝ᵥ Pi.single i (1 : ℝ) := by rw [vecMul_transpose]
        _ = Pi.single i (1 : ℝ) ⬝ᵥ P *ᵥ Pi.single j t := dotProduct_comm _ _
    rw [sum_elim_dotProduct_wMatrix, hcomm, zero_mulVec, dotProduct_zero, add_zero]
    rw [dotProduct_single_mulVec_single, dotProduct_single_mulVec_single]
    ring
  refine ⟨⟨Sum.elim (Pi.single i 1) (Pi.single j ((1 - R i i) / (2 * P i j))), ?_⟩,
    ⟨Sum.elim (Pi.single i 1) (Pi.single j ((-1 - R i i) / (2 * P i j))), ?_⟩⟩
  · change 0 < eval ((1 - R i i) / (2 * P i j))
    rw [heval]
    have hcalc : R i i + 2 * ((1 - R i i) / (2 * P i j)) * P i j = 1 := by
      field_simp [h2]; ring
    linarith
  · change eval ((-1 - R i i) / (2 * P i j)) < 0
    rw [heval]
    have hcalc : R i i + 2 * ((-1 - R i i) / (2 * P i j)) * P i j = -1 := by
      field_simp [h2]; ring
    linarith

end BlockMatrices

/-! ### 2. General and special pHODE systems and dissipation inequality -/

section PHSystems

variable {n m : Type*} [Fintype n]

/-- General port-Hamiltonian ODE (pHODE) structural predicate on state domain `X ⊆ (n → ℝ)`:
skew-symmetric `Γ(x) = [J(x), B(x); -B(x)ᵀ, N(x)]`, positive semidefinite
`W(x) = [R(x), P(x); P(x)ᵀ, S(x)]`, Fréchet differentiability of `H` with gradient `gradH`, and
compatibility `E(x)ᵀ *ᵥ z(x) = gradH(x)` on `X`. -/
def IsGeneralPHSystem
    (X : Set (n → ℝ))
    (E J R : (n → ℝ) → Matrix n n ℝ)
    (B P : (n → ℝ) → Matrix n m ℝ)
    (S N : (n → ℝ) → Matrix m m ℝ)
    (H : (n → ℝ) → ℝ)
    (z gradH : (n → ℝ) → (n → ℝ)) : Prop :=
  (∀ x ∈ X, (gammaMatrix (J x) (B x) (N x))ᵀ = -gammaMatrix (J x) (B x) (N x)) ∧
  (∀ x ∈ X, (wMatrix (R x) (P x) (S x)).PosSemidef) ∧
  (∀ x ∈ X, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
  (∀ x ∈ X, (E x)ᵀ *ᵥ z x = gradH x)

@[simp, grind =]
theorem isGeneralPHSystem_iff
    {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B P : (n → ℝ) → Matrix n m ℝ}
    {S N : (n → ℝ) → Matrix m m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)} :
    IsGeneralPHSystem X E J R B P S N H z gradH ↔
      (∀ x ∈ X, (gammaMatrix (J x) (B x) (N x))ᵀ = -gammaMatrix (J x) (B x) (N x)) ∧
      (∀ x ∈ X, (wMatrix (R x) (P x) (S x)).PosSemidef) ∧
      (∀ x ∈ X, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      (∀ x ∈ X, (E x)ᵀ *ᵥ z x = gradH x) := Iff.rfl

/-- Solution trajectory predicate on time set `I` for a general pHODE system:
`x(t) ∈ X`, `x` differentiable on `I`, `E(x) ẋ = (J(x) - R(x)) z(x) + (B(x) - P(x)) u`, and
`y = (B(x) + P(x))ᵀ z(x) + (S(x) - N(x)) u`. -/
def IsGeneralPHTrajectoryOn [Fintype m]
    (I : Set ℝ) (X : Set (n → ℝ))
    (E J R : (n → ℝ) → Matrix n n ℝ)
    (B P : (n → ℝ) → Matrix n m ℝ)
    (S N : (n → ℝ) → Matrix m m ℝ)
    (z : (n → ℝ) → (n → ℝ))
    (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) : Prop :=
  (∀ t ∈ I, x t ∈ X) ∧
  (∀ t ∈ I, DifferentiableAt ℝ x t) ∧
  (∀ t ∈ I, E (x t) *ᵥ deriv x t =
    (J (x t) - R (x t)) *ᵥ z (x t) + (B (x t) - P (x t)) *ᵥ u t) ∧
  (∀ t ∈ I, y t =
    (B (x t) + P (x t))ᵀ *ᵥ z (x t) + (S (x t) - N (x t)) *ᵥ u t)

@[simp, grind =]
theorem isGeneralPHTrajectoryOn_iff [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B P : (n → ℝ) → Matrix n m ℝ}
    {S N : (n → ℝ) → Matrix m m ℝ}
    {z : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} :
    IsGeneralPHTrajectoryOn I X E J R B P S N z x u y ↔
      (∀ t ∈ I, x t ∈ X) ∧
      (∀ t ∈ I, DifferentiableAt ℝ x t) ∧
      (∀ t ∈ I, E (x t) *ᵥ deriv x t =
        (J (x t) - R (x t)) *ᵥ z (x t) + (B (x t) - P (x t)) *ᵥ u t) ∧
      (∀ t ∈ I, y t =
        (B (x t) + P (x t))ᵀ *ᵥ z (x t) + (S (x t) - N (x t)) *ᵥ u t) := Iff.rfl

private lemma dotProduct_mulVec_skewSymm {k : Type*} [Fintype k]
    {A : Matrix k k ℝ} (hA : Aᵀ = -A) (v : k → ℝ) :
    v ⬝ᵥ A *ᵥ v = 0 := by
  have h1 : v ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ v) := by
    calc v ⬝ᵥ A *ᵥ v = (v ᵥ* A) ⬝ᵥ v := dotProduct_mulVec v A v
      _ = (Aᵀ *ᵥ v) ⬝ᵥ v := by rw [← mulVec_transpose]
      _ = ((-A) *ᵥ v) ⬝ᵥ v := by rw [hA]
      _ = -(v ⬝ᵥ A *ᵥ v) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Exact differential dissipation identity for general pHODEs: along any trajectory on `I`,
`(d/dt) H(x(t)) = - [z(x(t)); u(t)]ᵀ W(x(t)) [z(x(t)); u(t)] + u(t)ᵀ y(t)`. -/
theorem hasDerivAt_H_comp_generalPH [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B P : (n → ℝ) → Matrix n m ℝ}
    {S N : (n → ℝ) → Matrix m m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}
    (hSys : IsGeneralPHSystem X E J R B P S N H z gradH)
    (hTraj : IsGeneralPHTrajectoryOn I X E J R B P S N z x u y)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ H (x τ))
      (-(Sum.elim (z (x t)) (u t) ⬝ᵥ
          wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t)) +
        u t ⬝ᵥ y t) t := by
  have hxX : x t ∈ X := hTraj.1 t ht
  have hG := (gammaMatrix_transpose_eq_neg_iff (J (x t)) (B (x t)) (N (x t))).mp (hSys.1 (x t) hxX)
  have hJskew : (J (x t))ᵀ = -J (x t) := hG.1
  have hNskew : (N (x t))ᵀ = -N (x t) := hG.2
  have hderivH : HasDerivAt (fun τ ↦ H (x τ)) (gradH (x t) ⬝ᵥ deriv x t) t :=
    Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM
      (hTraj.2.1 t ht).hasDerivAt (hSys.2.2.1 (x t) hxX)
  have hcompat : gradH (x t) ⬝ᵥ deriv x t = z (x t) ⬝ᵥ E (x t) *ᵥ deriv x t := by
    calc gradH (x t) ⬝ᵥ deriv x t
        = ((E (x t))ᵀ *ᵥ z (x t)) ⬝ᵥ deriv x t := by rw [hSys.2.2.2 (x t) hxX]
      _ = (z (x t) ᵥ* E (x t)) ⬝ᵥ deriv x t := by rw [mulVec_transpose]
      _ = z (x t) ⬝ᵥ E (x t) *ᵥ deriv x t := (dotProduct_mulVec _ _ _).symm
  have hode := hTraj.2.2.1 t ht
  have hout := hTraj.2.2.2 t ht
  have hJ0 : z (x t) ⬝ᵥ J (x t) *ᵥ z (x t) = 0 := dotProduct_mulVec_skewSymm hJskew (z (x t))
  have hN0 : u t ⬝ᵥ N (x t) *ᵥ u t = 0 := dotProduct_mulVec_skewSymm hNskew (u t)
  have hPcomm : u t ⬝ᵥ (P (x t))ᵀ *ᵥ z (x t) = z (x t) ⬝ᵥ P (x t) *ᵥ u t := by
    calc u t ⬝ᵥ (P (x t))ᵀ *ᵥ z (x t)
        = (u t ᵥ* (P (x t))ᵀ) ⬝ᵥ z (x t) := dotProduct_mulVec _ _ _
      _ = (P (x t) *ᵥ u t) ⬝ᵥ z (x t) := by rw [vecMul_transpose]
      _ = z (x t) ⬝ᵥ P (x t) *ᵥ u t := dotProduct_comm _ _
  have hBcomm : u t ⬝ᵥ (B (x t))ᵀ *ᵥ z (x t) = z (x t) ⬝ᵥ B (x t) *ᵥ u t := by
    calc u t ⬝ᵥ (B (x t))ᵀ *ᵥ z (x t)
        = (u t ᵥ* (B (x t))ᵀ) ⬝ᵥ z (x t) := dotProduct_mulVec _ _ _
      _ = (B (x t) *ᵥ u t) ⬝ᵥ z (x t) := by rw [vecMul_transpose]
      _ = z (x t) ⬝ᵥ B (x t) *ᵥ u t := dotProduct_comm _ _
  have hrhs : gradH (x t) ⬝ᵥ deriv x t =
      -(Sum.elim (z (x t)) (u t) ⬝ᵥ
          wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t)) +
        u t ⬝ᵥ y t := by
    rw [hcompat, hode, hout, sub_mulVec, sub_mulVec, transpose_add, add_mulVec, sub_mulVec]
    rw [dotProduct_add, dotProduct_sub, dotProduct_sub, sum_elim_dotProduct_wMatrix]
    rw [dotProduct_add, dotProduct_add, dotProduct_sub]
    rw [hJ0, hN0, hPcomm, hBcomm]
    ring
  rwa [hrhs] at hderivH

/-- Pointwise differential dissipation inequality: along any general pHODE trajectory,
`deriv (fun τ ↦ H (x τ)) t ≤ u t ⬝ᵥ y t`. -/
theorem hasDerivAt_H_comp_generalPH_le [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B P : (n → ℝ) → Matrix n m ℝ}
    {S N : (n → ℝ) → Matrix m m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}
    (hSys : IsGeneralPHSystem X E J R B P S N H z gradH)
    (hTraj : IsGeneralPHTrajectoryOn I X E J R B P S N z x u y)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ ↦ H (x τ)) t ≤ u t ⬝ᵥ y t := by
  have hd := hasDerivAt_H_comp_generalPH hSys hTraj ht
  rw [hd.deriv]
  have hW : 0 ≤ Sum.elim (z (x t)) (u t) ⬝ᵥ
      wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t) := by
    simpa only [star_trivial] using
      (hSys.2.1 (x t) (hTraj.1 t ht)).dotProduct_mulVec_nonneg (Sum.elim (z (x t)) (u t))
  linarith

/-- Integral dissipation inequality on `[t₀, t₁] ⊆ I` for general pHODE trajectories. -/
theorem H_sub_H_le_integral_generalPH [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B P : (n → ℝ) → Matrix n m ℝ}
    {S N : (n → ℝ) → Matrix m m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hsub : Set.Icc t₀ t₁ ⊆ I)
    (hSys : IsGeneralPHSystem X E J R B P S N H z gradH)
    (hTraj : IsGeneralPHTrajectoryOn I X E J R B P S N z x u y)
    (hsup : IntervalIntegrable (fun t ↦ u t ⬝ᵥ y t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ Sum.elim (z (x t)) (u t) ⬝ᵥ
      wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t)) volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, u t ⬝ᵥ y t := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun τ ↦ H (x τ))
        (-(Sum.elim (z (x t)) (u t) ⬝ᵥ
            wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t)) +
          u t ⬝ᵥ y t) t := fun t ht' ↦ by
    rw [Set.uIcc_of_le ht] at ht'
    exact hasDerivAt_H_comp_generalPH hSys hTraj (hsub ht')
  have hbal : H (x t₁) - H (x t₀) =
      (∫ t in t₀..t₁, u t ⬝ᵥ y t) -
        ∫ t in t₀..t₁, Sum.elim (z (x t)) (u t) ⬝ᵥ
          wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t) := by
    have heq := integral_eq_sub_of_hasDerivAt hderiv (hdiss.neg.add hsup)
    have hadd : (∫ t in t₀..t₁, -(Sum.elim (z (x t)) (u t) ⬝ᵥ
          wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t)) +
          u t ⬝ᵥ y t) =
        (∫ t in t₀..t₁, -(Sum.elim (z (x t)) (u t) ⬝ᵥ
            wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t))) +
          ∫ t in t₀..t₁, u t ⬝ᵥ y t :=
      integral_add hdiss.neg hsup
    rw [intervalIntegral.integral_neg] at hadd
    linarith
  have hnonneg : 0 ≤ ∫ t in t₀..t₁, Sum.elim (z (x t)) (u t) ⬝ᵥ
      wMatrix (R (x t)) (P (x t)) (S (x t)) *ᵥ Sum.elim (z (x t)) (u t) :=
    integral_nonneg ht fun t ht' ↦ by
      simpa only [star_trivial] using
        (hSys.2.1 (x t) (hTraj.1 t (hsub ht'))).dotProduct_mulVec_nonneg
          (Sum.elim (z (x t)) (u t))
  linarith

/-! ### 3. Special pHODE systems (`P = 0`, `S = 0`, `N = 0`) and `PaperLib` bridge -/

/-- Special port-Hamiltonian ODE (pHODE) structural predicate on `X ⊆ (n → ℝ)` with vanishing
feed-through matrices (`P = 0`, `S = 0`, `N = 0`): skew-symmetric `J(x)`, positive semidefinite
`R(x)`, differentiable `H` with gradient `gradH`, and `E(x)ᵀ *ᵥ z(x) = gradH(x)`. -/
def IsSpecialPHSystem
    (X : Set (n → ℝ))
    (E J R : (n → ℝ) → Matrix n n ℝ)
    (H : (n → ℝ) → ℝ)
    (z gradH : (n → ℝ) → (n → ℝ)) : Prop :=
  (∀ x ∈ X, (J x)ᵀ = -J x) ∧
  (∀ x ∈ X, (R x).PosSemidef) ∧
  (∀ x ∈ X, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
  (∀ x ∈ X, (E x)ᵀ *ᵥ z x = gradH x)

@[simp, grind =]
theorem isSpecialPHSystem_iff
    {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)} :
    IsSpecialPHSystem X E J R H z gradH ↔
      (∀ x ∈ X, (J x)ᵀ = -J x) ∧
      (∀ x ∈ X, (R x).PosSemidef) ∧
      (∀ x ∈ X, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x) ∧
      (∀ x ∈ X, (E x)ᵀ *ᵥ z x = gradH x) := Iff.rfl

/-- Trajectory predicate on time set `I` for the special pHODE system:
`E(x) ẋ = (J(x) - R(x)) z(x) + B(x) u` and `y = B(x)ᵀ z(x)`. -/
def IsSpecialPHTrajectoryOn [Fintype m]
    (I : Set ℝ) (X : Set (n → ℝ))
    (E J R : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ)
    (z : (n → ℝ) → (n → ℝ))
    (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) : Prop :=
  (∀ t ∈ I, x t ∈ X) ∧
  (∀ t ∈ I, DifferentiableAt ℝ x t) ∧
  (∀ t ∈ I, E (x t) *ᵥ deriv x t = (J (x t) - R (x t)) *ᵥ z (x t) + B (x t) *ᵥ u t) ∧
  (∀ t ∈ I, y t = (B (x t))ᵀ *ᵥ z (x t))

@[simp, grind =]
theorem isSpecialPHTrajectoryOn_iff [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ}
    {z : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} :
    IsSpecialPHTrajectoryOn I X E J R B z x u y ↔
      (∀ t ∈ I, x t ∈ X) ∧
      (∀ t ∈ I, DifferentiableAt ℝ x t) ∧
      (∀ t ∈ I, E (x t) *ᵥ deriv x t = (J (x t) - R (x t)) *ᵥ z (x t) + B (x t) *ᵥ u t) ∧
      (∀ t ∈ I, y t = (B (x t))ᵀ *ᵥ z (x t)) := Iff.rfl

/-- Setting `P = 0, S = 0, N = 0` reduces `IsGeneralPHSystem` identically to `IsSpecialPHSystem`.
-/
theorem isGeneralPHSystem_zero_iff [Finite m]
    {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)} :
    IsGeneralPHSystem X E J R B 0 0 0 H z gradH ↔
      IsSpecialPHSystem X E J R H z gradH := by
  simp only [isGeneralPHSystem_iff, isSpecialPHSystem_iff, Pi.zero_apply,
    gammaMatrix_transpose_eq_neg_iff, wMatrix_zero_posSemidef_iff, transpose_zero, neg_zero,
    and_true]

/-- Setting `P = 0, S = 0, N = 0` reduces `IsGeneralPHTrajectoryOn` identically to
`IsSpecialPHTrajectoryOn`. -/
theorem isGeneralPHTrajectoryOn_zero_iff [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ}
    {z : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} :
    IsGeneralPHTrajectoryOn I X E J R B 0 0 0 z x u y ↔
      IsSpecialPHTrajectoryOn I X E J R B z x u y := by
  simp only [isGeneralPHTrajectoryOn_iff, isSpecialPHTrajectoryOn_iff, Pi.zero_apply, sub_zero,
    add_zero, zero_mulVec]

/-- Exact differential energy balance for special pHODE trajectories:
`(d/dt) H(x(t)) = - z(x(t))ᵀ R(x(t)) z(x(t)) + u(t)ᵀ y(t)`. -/
theorem hasDerivAt_H_comp_specialPH [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}
    (hSys : IsSpecialPHSystem X E J R H z gradH)
    (hTraj : IsSpecialPHTrajectoryOn I X E J R B z x u y)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ H (x τ))
      (-(z (x t) ⬝ᵥ R (x t) *ᵥ z (x t)) + u t ⬝ᵥ y t) t := by
  have hd := hasDerivAt_H_comp_generalPH
    (B := B) (isGeneralPHSystem_zero_iff.mpr hSys)
    (isGeneralPHTrajectoryOn_zero_iff.mpr hTraj) ht
  have hw : Sum.elim (z (x t)) (u t) ⬝ᵥ
      wMatrix (R (x t)) (0 : Matrix n m ℝ) (0 : Matrix m m ℝ) *ᵥ Sum.elim (z (x t)) (u t) =
      z (x t) ⬝ᵥ R (x t) *ᵥ z (x t) := by
    rw [sum_elim_dotProduct_wMatrix]
    simp only [zero_mulVec, dotProduct_zero, transpose_zero, add_zero]
  simpa only [Pi.zero_apply, hw] using hd

/-- Differential dissipation inequality for special pHODE trajectories:
`deriv (fun τ ↦ H (x τ)) t ≤ u t ⬝ᵥ y t`. -/
theorem hasDerivAt_H_comp_specialPH_le [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}
    (hSys : IsSpecialPHSystem X E J R H z gradH)
    (hTraj : IsSpecialPHTrajectoryOn I X E J R B z x u y)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ ↦ H (x τ)) t ≤ u t ⬝ᵥ y t := by
  rw [(hasDerivAt_H_comp_specialPH hSys hTraj ht).deriv]
  have hR : 0 ≤ z (x t) ⬝ᵥ R (x t) *ᵥ z (x t) := by
    simpa only [star_trivial] using (hSys.2.1 (x t) (hTraj.1 t ht)).dotProduct_mulVec_nonneg _
  linarith

/-- Integral dissipation inequality on `[t₀, t₁] ⊆ I` for special pHODE trajectories. -/
theorem H_sub_H_le_integral_specialPH [Fintype m]
    {I : Set ℝ} {X : Set (n → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → ℝ}
    {z gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hsub : Set.Icc t₀ t₁ ⊆ I)
    (hSys : IsSpecialPHSystem X E J R H z gradH)
    (hTraj : IsSpecialPHTrajectoryOn I X E J R B z x u y)
    (hsup : IntervalIntegrable (fun t ↦ u t ⬝ᵥ y t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ z (x t) ⬝ᵥ R (x t) *ᵥ z (x t)) volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, u t ⬝ᵥ y t := by
  have hw : ∀ t, Sum.elim (z (x t)) (u t) ⬝ᵥ
      wMatrix (R (x t)) ((0 : (n → ℝ) → Matrix n m ℝ) (x t))
        ((0 : (n → ℝ) → Matrix m m ℝ) (x t)) *ᵥ Sum.elim (z (x t)) (u t) =
      z (x t) ⬝ᵥ R (x t) *ᵥ z (x t) := fun t ↦ by
    rw [Pi.zero_apply, Pi.zero_apply, sum_elim_dotProduct_wMatrix]
    simp only [zero_mulVec, dotProduct_zero, transpose_zero, add_zero]
  have hdiss' : IntervalIntegrable (fun t ↦ Sum.elim (z (x t)) (u t) ⬝ᵥ
      wMatrix (R (x t)) ((0 : (n → ℝ) → Matrix n m ℝ) (x t))
        ((0 : (n → ℝ) → Matrix m m ℝ) (x t)) *ᵥ Sum.elim (z (x t)) (u t)) volume t₀ t₁ := by
    simpa only [hw] using hdiss
  exact H_sub_H_le_integral_generalPH ht hsub
    (isGeneralPHSystem_zero_iff.mpr hSys)
    (isGeneralPHTrajectoryOn_zero_iff.mpr hTraj) hsup hdiss'

/-- Bridge to canonical `Dynamics.IsPortHamiltonian` when `E = 1`, `J` and `R` are constant,
`X = Set.univ`, `z = gradH`, and `0 ≤ H`. -/
theorem IsSpecialPHSystem.toIsPortHamiltonian [DecidableEq n]
    {J R : Matrix n n ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    (hSys : IsSpecialPHSystem Set.univ (fun _ ↦ 1) (fun _ ↦ J) (fun _ ↦ R) H gradH gradH)
    (hH_nonneg : ∀ x, 0 ≤ H x) :
    Dynamics.IsPortHamiltonian J R H gradH :=
  Dynamics.isPortHamiltonian_iff.mpr
    ⟨hSys.1 0 (Set.mem_univ 0), hSys.2.1 0 (Set.mem_univ 0),
      fun x ↦ hSys.2.2.1 x (Set.mem_univ x), hH_nonneg⟩

/-- Trajectory bridge to canonical `Dynamics.IsPortHamiltonianTrajectoryOn` and `Dynamics.phOutput`
for constant `E = 1, J, R, B` and `z = gradH`. -/
theorem IsSpecialPHTrajectoryOn.toIsPortHamiltonianTrajectoryOn [DecidableEq n] [Fintype m]
    {I : Set ℝ} {J R : Matrix n n ℝ} {B : Matrix n m ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}
    (hTraj : IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ 1) (fun _ ↦ J) (fun _ ↦ R)
      (fun _ ↦ B) gradH x u y) :
    Dynamics.IsPortHamiltonianTrajectoryOn J R B gradH x u I ∧
      (∀ t ∈ I, y t = Dynamics.phOutput B gradH (x t)) := by
  refine ⟨Dynamics.isPortHamiltonianTrajectoryOn_iff.mpr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hode := hTraj.2.2.1 t ht
    rw [one_mulVec] at hode
    rw [Dynamics.phVectorField_def, ← hode]
    exact (hTraj.2.1 t ht).hasDerivAt
  · rw [Dynamics.phOutput_def]
    exact hTraj.2.2.2 t ht

/-- Non-vacuity witness on `Fin 2`: a non-trivial damped harmonic oscillator with non-identity
flow matrix `E = diag(2, 1)` satisfies `IsSpecialPHSystem` and `IsGeneralPHSystem`. -/
theorem specialPH_nonvacuity_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let H : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (2 * x 0 ^ 2 + x 1 ^ 2)
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ E *ᵥ x
    IsSpecialPHSystem Set.univ (fun _ ↦ E) (fun _ ↦ J) (fun _ ↦ R) H id gradH ∧
      IsGeneralPHSystem Set.univ (fun _ ↦ E) (fun _ ↦ J) (fun _ ↦ R) (fun _ ↦ B) 0 0 0
        H id gradH := by
  dsimp only
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let H : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (2 * x 0 ^ 2 + x 1 ^ 2)
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ E *ᵥ x
  have hEsym : Eᵀ = E := diagonal_transpose ![2, 1]
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hR : R.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x := fun x ↦ by
    have heq : H = fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ E *ᵥ y) := by
      ext y
      simp only [H, E, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [heq]
    exact Dynamics.hasFDerivAt_quadraticForm hEsym x
  have hcompat : ∀ x, Eᵀ *ᵥ id x = gradH x := fun x ↦ by simp only [hEsym, id_eq, gradH]
  have hspec : IsSpecialPHSystem Set.univ (fun _ ↦ E) (fun _ ↦ J) (fun _ ↦ R) H id gradH :=
    ⟨fun _ _ ↦ hJ, fun _ _ ↦ hR, fun x _ ↦ hH x, fun x _ ↦ hcompat x⟩
  exact ⟨hspec, isGeneralPHSystem_zero_iff.mpr hspec⟩

/-- Non-vacuity witness on `Fin 2` state and `Fin 2` port: a general pHODE system and non-zero
constant trajectory on `Set.univ` with strictly non-zero feed-through matrices `P ≠ 0`, `S ≠ 0`,
and `N ≠ 0`. -/
theorem generalPH_nonvacuity_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let H : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (2 * x 0 ^ 2 + x 1 ^ 2)
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ E *ᵥ x
    let x : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let u : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let y : ℝ → Fin 2 → ℝ := fun _ ↦ (B + P)ᵀ *ᵥ ![1, 0] + (S - N) *ᵥ ![1, 0]
    P ≠ 0 ∧ S ≠ 0 ∧ N ≠ 0 ∧ x ≠ 0 ∧ u ≠ 0 ∧
      IsGeneralPHSystem Set.univ (fun _ ↦ E) (fun _ ↦ J) (fun _ ↦ R)
        (fun _ ↦ B) (fun _ ↦ P) (fun _ ↦ S) (fun _ ↦ N) H id gradH ∧
      IsGeneralPHTrajectoryOn Set.univ Set.univ (fun _ ↦ E) (fun _ ↦ J) (fun _ ↦ R)
        (fun _ ↦ B) (fun _ ↦ P) (fun _ ↦ S) (fun _ ↦ N) id x u y := by
  dsimp only
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let H : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (2 * x 0 ^ 2 + x 1 ^ 2)
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ E *ᵥ x
  let x : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let u : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let y : ℝ → Fin 2 → ℝ := fun _ ↦ (B + P)ᵀ *ᵥ ![1, 0] + (S - N) *ᵥ ![1, 0]
  have hP0 : P ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [P] at h00
  have hS0 : S ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [S] at h00
  have hN0 : N ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [N] at h01
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [x] at h0
  have hu0 : u ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [u] at h0
  have hG : (gammaMatrix J B N)ᵀ = -gammaMatrix J B N := by
    refine (gammaMatrix_transpose_eq_neg_iff J B N).mpr ⟨?_, ?_⟩
    · simp only [J, transpose_zero, neg_zero]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hWsym : (wMatrix R P S).IsSymm :=
    (wMatrix_isSymm_iff R P S).mpr ⟨diagonal_transpose ![1, 1], diagonal_transpose ![2, 1]⟩
  have hWherm : (wMatrix R P S).IsHermitian := by
    ext a b
    exact congrFun (congrFun hWsym.eq a) b
  have hW : (wMatrix R P S).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hWherm fun v ↦ by
      have hquad : v ⬝ᵥ (wMatrix R P S) *ᵥ v =
          (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 + v (Sum.inr 0) ^ 2 +
            v (Sum.inl 1) ^ 2 + v (Sum.inr 1) ^ 2 := by
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
          wMatrix_inl_inl, wMatrix_inl_inr, wMatrix_inr_inl, wMatrix_inr_inr,
          R, P, S, diagonal_apply_eq, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      simpa only [star_trivial, hquad] using
        (by positivity : 0 ≤ (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 + v (Sum.inr 0) ^ 2 +
          v (Sum.inl 1) ^ 2 + v (Sum.inr 1) ^ 2)
  have hEsym : Eᵀ = E := diagonal_transpose ![2, 1]
  have hH : ∀ z₀, HasFDerivAt H (Dynamics.dotProductCLM (gradH z₀)) z₀ := fun z₀ ↦ by
    have heq : H = fun z₁ : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (z₁ ⬝ᵥ E *ᵥ z₁) := by
      ext z₁
      simp only [H, E, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [heq]
    exact Dynamics.hasFDerivAt_quadraticForm hEsym z₀
  have hcompat : ∀ z₀, Eᵀ *ᵥ id z₀ = gradH z₀ := fun z₀ ↦ by simp only [hEsym, id_eq, gradH]
  have hSys : IsGeneralPHSystem Set.univ (fun _ ↦ E) (fun _ ↦ J) (fun _ ↦ R)
      (fun _ ↦ B) (fun _ ↦ P) (fun _ ↦ S) (fun _ ↦ N) H id gradH :=
    ⟨fun _ _ ↦ hG, fun _ _ ↦ hW, fun z₀ _ ↦ hH z₀, fun z₀ _ ↦ hcompat z₀⟩
  have hTraj : IsGeneralPHTrajectoryOn Set.univ Set.univ (fun _ ↦ E) (fun _ ↦ J) (fun _ ↦ R)
      (fun _ ↦ B) (fun _ ↦ P) (fun _ ↦ S) (fun _ ↦ N) id x u y := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ differentiableAt_const _, fun t _ ↦ ?_,
      fun _ _ ↦ rfl⟩
    have hderiv0 : deriv x t = 0 := deriv_const t (![1, 0] : Fin 2 → ℝ)
    rw [hderiv0, mulVec_zero]
    ext i
    fin_cases i
    · simp [J, R, B, P, x, u, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · simp [J, R, B, P, x, u, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hP0, hS0, hN0, hx0, hu0, hSys, hTraj⟩

end PHSystems

end Papers.arxiv_2511_20150
