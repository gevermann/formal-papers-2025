module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2510_25948.AlternantMVOP
public import Papers.arxiv_2510_25948.BlockPowerMVOP
public import Papers.arxiv_2510_25948.Soq3Eigenbasis

import Mathlib.LinearAlgebra.Vandermonde

/-!
# $n \times n$ Discrete Chebyshev and $q$-Ultraspherical MVOPs

General block-$n$ construction ($d + 1 = n(m + 1)$) for Section 5.1 (*A $2\times 2$ discrete
Chebyshev type*, `MVOP_algebrav4.tex`, `lines 919–1003`, and the $n \times n$ extension mentioned
on `line 920`) of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix
valued orthogonal polynomials* (`arXiv:2510.25948v2`).

## Main declarations
- Block-$n$ $\mathfrak{so}_q(3)$ frames and actions: `soq3E`, `soq3PhiE`, `soq3Pn`, `soq3Hn`,
  `soq3A`, `soq3B`, `soq3HA`, `soq3HB`, `soq3LambdaBlock`, `soq3MuBlock`, `soq3P_pow_action`,
  `soq3H_pow_action`.
- Alternant invertibility and factorizations: `soq3AlternantS`, `soq3AlternantL`,
  `soq3AlternantR`, `det_soq3AlternantL`, `isUnit_soq3AlternantL`,
  `matInner_soq3E_zero_phiE`, `isUnit_matInner_soq3E_zero_phiE`,
  `soq3WeightMat_eq_alternant`, `soq3Theta_eq_alternantL_conj`.
- Matrix orthogonal polynomials: `soq3Poly`, `soq3Theta`, `soq3WeightMat`,
  `soq3Poly_recurrence`, `soq3Poly_natDegree_and_leadingCoeff`, `soq3Poly_unique`,
  `soq3Poly_eval_eq_matInner_mul_inv`, `soq3Poly_eval_eq_alternantR_mul_inv`,
  `soq3AlternantR_orthogonality`, `soq3Poly_orthogonality`, and repaired `soq3Poly_diff_eq`.

## Source correspondence
- `lines 920–933`: `soq3P_pow_action`, `soq3H_pow_action`.
- `lines 958–1003`: `soq3AlternantL`, `det_soq3AlternantL`, `isUnit_soq3AlternantL`,
  `soq3WeightMat_eq_alternant`, `soq3Poly_recurrence`, `soq3Poly_orthogonality`,
  `soq3Poly_diff_eq`, `soq3Poly_eval_eq_alternantR_mul_inv`.

## Formalization Notes
- `lines 929, 932, 934–947, 991, 994–996`: corrected index ranges ($k \le m$ vs $N$), `Λ_k`
  subscript (`2k, 2k+1`), dual `H^2` tridiagonal coefficients (`b = 0` vs `b`), summation cap `m`
  instead of `N`, and missing `(e_0, Φ_j)⁻¹` in the difference equation (with explicit $2 \times 2$
  formulas and counterexamples in `DiscreteChebyshev2x2`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Block-$n$ $\mathfrak{so}_q(3)$ Frames and Power Actions -/

section Soq3BlockAction

private lemma orthonorm_reindex {α β V : Type*} [Fintype α] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (b : OrthonormalBasis α ℂ V) (e : α ≃ β) :
    Orthonormal ℂ (b.toBasis.reindex e) :=
  ⟨fun i ↦ by simp [b.orthonormal.1 (e.symm i)],
   fun i j hij ↦ by simpa using b.orthonormal.2 (e.symm.injective.ne hij)⟩

private lemma orthonorm_basis_reindex {α β V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {b : Module.Basis α ℂ V} (hb : Orthonormal ℂ b) (e : α ≃ β) :
    Orthonormal ℂ (b.reindex e) :=
  ⟨fun i ↦ by simpa using hb.1 (e.symm i),
   fun i j hij ↦ by simpa using hb.2 (e.symm.injective.ne hij)⟩

/-- Block-$n$ computational $M_n(\mathbb{C})$-basis `e_k = (|nk⟩, …, |nk+n-1⟩)` (`line 923`). -/
noncomputable def soq3E (n m d : ℕ) (hd : n * (m + 1) = d + 1) :
    Module.Basis (Fin (m + 1)) (Matrix (Fin n) (Fin n) ℂ) (Fin n → Soq3Space d) :=
  complexBasisToModuleBasis
    (((soq3Ket d).toBasis.reindex (finCongr hd.symm)).reindex
      (finProdFinEquiv.trans (finCongr (mul_comm (m + 1) n))).symm)

/-- Block-$n$ spectral $M_n(\mathbb{C})$-basis `Φ_j = (|φ_{nj}⟩, …, |φ_{nj+n-1}⟩)` (`line 923`). -/
noncomputable def soq3PhiE (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) :
    Module.Basis (Fin (m + 1)) (Matrix (Fin n) (Fin n) ℂ) (Fin n → Soq3Space d) :=
  complexBasisToModuleBasis
    (((soq3PhiBasis hN hdN).toBasis.reindex (finCongr hd.symm)).reindex
      (finProdFinEquiv.trans (finCongr (mul_comm (m + 1) n))).symm)

/-- Component evaluation of `soq3E`. -/
@[simp] theorem soq3E_apply (n m d : ℕ) (hd : n * (m + 1) = d + 1)
    (k : Fin (m + 1)) (i : Fin n) :
    soq3E n m d hd k i = soq3Ket d ⟨n * k.1 + i.1, by nlinarith [k.2, i.2, hd]⟩ := by
  simp only [soq3E, complexBasisToModuleBasis_apply, Module.Basis.coe_reindex, Function.comp_apply,
    Equiv.symm_symm, Equiv.trans_apply, finCongr_apply, OrthonormalBasis.coe_toBasis]
  exact congrArg (soq3Ket d) (Fin.ext (by simp [finProdFinEquiv, add_comm]))

/-- Component evaluation of `soq3PhiE`. -/
@[simp] theorem soq3PhiE_apply (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) (ℓ : Fin n) :
    soq3PhiE n m d hN hdN hd j ℓ =
      soq3Phi N d ⟨n * j.1 + ℓ.1, by nlinarith [j.2, ℓ.2, hd]⟩ := by
  simp only [soq3PhiE, complexBasisToModuleBasis_apply, Module.Basis.coe_reindex,
    Function.comp_apply, Equiv.symm_symm, Equiv.trans_apply, finCongr_apply,
    OrthonormalBasis.coe_toBasis, soq3PhiBasis_apply]
  exact congrArg (soq3Phi N d) (Fin.ext (by simp [finProdFinEquiv, add_comm]))

/-- Matrix-module operator `G(P^n)` acting on `Fin n → Soq3Space d`. -/
noncomputable def soq3Pn (n N d : ℕ) (b : ℝ) :
    (Fin n → Soq3Space d) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → Soq3Space d) :=
  (soq3P N d b ^ n).mapMatrixModule (Fin n)

/-- Matrix-module operator `G(H^n) = G(K_0^n)` acting on `Fin n → Soq3Space d`. -/
noncomputable def soq3Hn (n N d : ℕ) :
    (Fin n → Soq3Space d) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → Soq3Space d) :=
  (soq3K0 N d ^ n).mapMatrixModule (Fin n)

/-- Off-diagonal block recurrence matrices `A_k = (P^n e_k, e_{k-1})` for `P^n` (`line 931`). -/
noncomputable def soq3A (n m d : ℕ) (N : ℕ) (b : ℝ) (hd : n * (m + 1) = d + 1)
    (k : Fin (m + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  if hk : 0 < k.1 then
    matInner (n := n) (soq3Pn n N d b (soq3E n m d hd k))
      (soq3E n m d hd ⟨k.1 - 1, by omega⟩)
  else 0

/-- Diagonal block recurrence matrices `B_k = (P^n e_k, e_k)` for `P^n` (`line 931`). -/
noncomputable def soq3B (n m d : ℕ) (N : ℕ) (b : ℝ) (hd : n * (m + 1) = d + 1)
    (k : Fin (m + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  matInner (n := n) (soq3Pn n N d b (soq3E n m d hd k)) (soq3E n m d hd k)

/-- Off-diagonal block matrices `A^{(H)}_j = (H^n Φ_j, Φ_{j-1})` for `H^n` (`line 932`). -/
noncomputable def soq3HA (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  if hj : 0 < j.1 then
    matInner (n := n) (soq3Hn n N d (soq3PhiE n m d hN hdN hd j))
      (soq3PhiE n m d hN hdN hd ⟨j.1 - 1, by omega⟩)
  else 0

/-- Diagonal block matrices `B^{(H)}_j = (H^n Φ_j, Φ_j)` for `H^n` (`line 932`). -/
noncomputable def soq3HB (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  matInner (n := n) (soq3Hn n N d (soq3PhiE n m d hN hdN hd j)) (soq3PhiE n m d hN hdN hd j)

/-- Block eigenvalue matrix `Λ_k = diag(λ_{nk}^n, …, λ_{nk+n-1}^n)` of `H^n` (`line 929`). -/
noncomputable def soq3LambdaBlock (n N d : ℕ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦ ((soq3Lambda N d (n * k + i.1) ^ n : ℝ) : ℂ)

/-- Block eigenvalue matrix `α_j = diag(μ_{nj}^n, …, μ_{nj+n-1}^n)` of `P^n` (`line 927`). -/
noncomputable def soq3MuBlock (n N d : ℕ) (b : ℝ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦ (((soq3Lambda N d (n * j + i.1) + b) ^ n : ℝ) : ℂ)

/-- Equational definition of `soq3Pn`. -/
theorem soq3Pn_def (n N d : ℕ) (b : ℝ) :
    soq3Pn n N d b = (soq3P N d b ^ n).mapMatrixModule (Fin n) := rfl

/-- Equational definition of `soq3Hn`. -/
theorem soq3Hn_def (n N d : ℕ) :
    soq3Hn n N d = (soq3K0 N d ^ n).mapMatrixModule (Fin n) := rfl

/-- Formula for `soq3A` when `0 < k.1`. -/
theorem soq3A_apply_pos (n m d : ℕ) (N : ℕ) (b : ℝ) (hd : n * (m + 1) = d + 1)
    {k : Fin (m + 1)} (hk : 0 < k.1) :
    soq3A n m d N b hd k =
      matInner (n := n) (soq3Pn n N d b (soq3E n m d hd k))
        (soq3E n m d hd ⟨k.1 - 1, by omega⟩) :=
  dite_eq_left hk

/-- Equational definition of `soq3B`. -/
theorem soq3B_def (n m d : ℕ) (N : ℕ) (b : ℝ) (hd : n * (m + 1) = d + 1)
    (k : Fin (m + 1)) :
    soq3B n m d N b hd k =
      matInner (n := n) (soq3Pn n N d b (soq3E n m d hd k)) (soq3E n m d hd k) := rfl

/-- Formula for `soq3HA` when `0 < j.1`. -/
theorem soq3HA_apply_pos (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) {j : Fin (m + 1)} (hj : 0 < j.1) :
    soq3HA n m d hN hdN hd j =
      matInner (n := n) (soq3Hn n N d (soq3PhiE n m d hN hdN hd j))
        (soq3PhiE n m d hN hdN hd ⟨j.1 - 1, by omega⟩) :=
  dite_eq_left hj

/-- Equational definition of `soq3HB`. -/
theorem soq3HB_def (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) :
    soq3HB n m d hN hdN hd j =
      matInner (n := n) (soq3Hn n N d (soq3PhiE n m d hN hdN hd j))
        (soq3PhiE n m d hN hdN hd j) := rfl

/-- Entry evaluation of `soq3LambdaBlock`. -/
@[simp] theorem soq3LambdaBlock_apply (n N d k : ℕ) (r c : Fin n) :
    soq3LambdaBlock n N d k r c =
      if r = c then ((soq3Lambda N d (n * k + r.1) ^ n : ℝ) : ℂ) else 0 := by
  rw [soq3LambdaBlock, Matrix.diagonal_apply]

/-- Equational definition of `soq3LambdaBlock`. -/
theorem soq3LambdaBlock_def (n N d k : ℕ) :
    soq3LambdaBlock n N d k =
      Matrix.diagonal fun i : Fin n ↦ ((soq3Lambda N d (n * k + i.1) ^ n : ℝ) : ℂ) := rfl

private lemma soq3E_isMatOrthonormal (n m d : ℕ) (hd : n * (m + 1) = d + 1) :
    IsMatOrthonormal (n := n) (soq3E n m d hd) :=
  (isMatOrthonormal_complexBasisToModuleBasis_iff _).mpr
    (orthonorm_basis_reindex (orthonorm_reindex (soq3Ket d) (finCongr hd.symm))
      (finProdFinEquiv.trans (finCongr (mul_comm (m + 1) n))).symm)

private lemma soq3PhiE_isMatOrthonormal (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (hd : n * (m + 1) = d + 1) :
    IsMatOrthonormal (n := n) (soq3PhiE n m d hN hdN hd) :=
  (isMatOrthonormal_complexBasisToModuleBasis_iff _).mpr
    (orthonorm_basis_reindex (orthonorm_reindex (soq3PhiBasis hN hdN) (finCongr hd.symm))
      (finProdFinEquiv.trans (finCongr (mul_comm (m + 1) n))).symm)

/-- Self-adjointness, spectral diagonalization on `Φ_j`, finite tridiagonality on `e_k`,
Hermitian `B_k`, and upper triangular invertibility of `A_k` (`1 ≤ k`) for `G(P^n)`
(`lines 925–931`). -/
theorem soq3P_pow_action (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (b : ℝ) (hd : n * (m + 1) = d + 1) :
    IsMatSelfAdjoint (n := n) (soq3Pn n N d b) ∧
    (∀ j : Fin (m + 1), soq3Pn n N d b (soq3PhiE n m d hN hdN hd j) =
      soq3MuBlock n N d b j.1 • soq3PhiE n m d hN hdN hd j) ∧
    IsMatTridiagonalFin (soq3Pn n N d b) (soq3E n m d hd)
      (soq3A n m d N b hd) (soq3B n m d N b hd) ∧
    (∀ k : Fin (m + 1), soq3B n m d N b hd k = (soq3B n m d N b hd k)ᴴ) ∧
    (∀ k : Fin (m + 1), 1 ≤ k.1 →
      (∀ r c : Fin n, c.1 < r.1 → soq3A n m d N b hd k r c = 0) ∧
      (∀ r : Fin n, soq3A n m d N b hd k r r =
        ∏ i ∈ Finset.range n, (soq3Rho N d (n * k.1 + r.1 - i) : ℂ)) ∧
      IsUnit (soq3A n m d N b hd k)) := by
  let ket' := (soq3Ket d).toBasis.reindex (finCongr hd.symm)
  let phi' := (soq3PhiBasis hN hdN).toBasis.reindex (finCongr hd.symm)
  have hket' : Orthonormal ℂ ket' := orthonorm_reindex (soq3Ket d) (finCongr hd.symm)
  have hket_eq : ∀ s : Fin (n * (m + 1)), ket' s = soq3Ket d ⟨s.1, by omega⟩ := fun s ↦ by
    simp only [ket', Module.Basis.coe_reindex, Function.comp_apply, finCongr_symm,
      finCongr_apply, OrthonormalBasis.coe_toBasis]
    exact congrArg (soq3Ket d) (Fin.ext rfl)
  have hphi_eq : ∀ j : Fin (n * (m + 1)), phi' j = soq3Phi N d ⟨j.1, by omega⟩ := fun j ↦ by
    simp only [phi', Module.Basis.coe_reindex, Function.comp_apply, finCongr_symm,
      finCongr_apply, OrthonormalBasis.coe_toBasis, soq3PhiBasis_apply]
    exact congrArg (soq3Phi N d) (Fin.ext rfl)
  have ha_pos : ∀ k, 1 ≤ k → k < n * (m + 1) → (soq3Rho N d k : ℂ) ≠ 0 := fun k hk1 hk2 ↦
    Complex.ofReal_ne_zero.mpr (soq3Rho_pos hN hdN hk1 (by omega)).ne'
  have hP : ∀ s : Fin (n * (m + 1)), soq3P N d b (ket' s) =
      (if hs1 : s.1 + 1 < n * (m + 1) then
        star (soq3Rho N d (s.1 + 1) : ℂ) • ket' ⟨s.1 + 1, hs1⟩ else 0) +
      (b : ℂ) • ket' s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • ket' ⟨s.1 - 1, by omega⟩ else 0) := by
    intro s
    rw [hket_eq s, soq3P_apply_ket]
    have h1 : (if hk : s.1 + 1 ≤ d then (soq3Rho N d (s.1 + 1) : ℂ) •
          soq3Ket d ⟨s.1 + 1, by omega⟩ else 0) =
        if hs1 : s.1 + 1 < n * (m + 1) then
          star (soq3Rho N d (s.1 + 1) : ℂ) • ket' ⟨s.1 + 1, hs1⟩ else 0 := by
      by_cases hs1 : s.1 + 1 < n * (m + 1)
      · have hk : s.1 + 1 ≤ d := by omega
        simp [hs1, hk, Complex.conj_ofReal, hket_eq ⟨s.1 + 1, hs1⟩]
      · have hk : ¬(s.1 + 1 ≤ d) := by omega
        simp [hs1, hk]
    have h2 : (if hk0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) •
          soq3Ket d ⟨s.1 - 1, by omega⟩ else 0) =
        if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • ket' ⟨s.1 - 1, by omega⟩ else 0 := by
      by_cases hs0 : 0 < s.1
      · simp [hs0, hket_eq ⟨s.1 - 1, by omega⟩]
      · simp [hs0]
    rw [h1, h2]
  have hφ : ∀ j : Fin (n * (m + 1)), soq3P N d b (phi' j) =
      ((soq3Lambda N d j.1 + b : ℝ) : ℂ) • phi' j := by
    intro j
    rw [hphi_eq j, soq3P_apply_phi hN hdN b]
  have hact := action_pow_on_block_bases_fin (n := n) (N := m) ket' hket' (soq3P N d b)
    (soq3P_isSymmetric N d b) (fun k ↦ (soq3Rho N d k : ℂ)) (fun _ ↦ b) ha_pos hP phi'
    (fun j ↦ ((soq3Lambda N d j.1 + b : ℝ) : ℂ)) hφ
  refine ⟨hact.1, fun j ↦ ?_, hact.2.2.1, hact.2.2.2.1, hact.2.2.2.2⟩
  have hj := hact.2.1 j
  change soq3Pn n N d b (soq3PhiE n m d hN hdN hd j) =
    (Matrix.diagonal fun i : Fin n ↦
      ((soq3Lambda N d ((finProdFinEquiv.trans (finCongr (mul_comm (m + 1) n))) (j, i)).1 +
        b : ℝ) : ℂ) ^ n) • soq3PhiE n m d hN hdN hd j at hj
  rw [hj]
  refine congrArg (· • soq3PhiE n m d hN hdN hd j) ?_
  ext r c; by_cases hrc : r = c
  · subst hrc; simp [soq3MuBlock, finProdFinEquiv, add_comm]
  · simp [soq3MuBlock, hrc]

/-- Self-adjointness, diagonal action on `e_k`, dual finite tridiagonality on `Φ_j`,
Hermitian `B^{(H)}_j`, and upper triangular invertibility of `A^{(H)}_j` (`1 ≤ j`) for
`G(H^n) = G(K_0^n)` (`lines 927–933`). -/
theorem soq3H_pow_action (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) :
    IsMatSelfAdjoint (n := n) (soq3Hn n N d) ∧
    (∀ k : Fin (m + 1), soq3Hn n N d (soq3E n m d hd k) =
      soq3LambdaBlock n N d k.1 • soq3E n m d hd k) ∧
    IsMatTridiagonalFin (soq3Hn n N d) (soq3PhiE n m d hN hdN hd)
      (soq3HA n m d hN hdN hd) (soq3HB n m d hN hdN hd) ∧
    (∀ j : Fin (m + 1), soq3HB n m d hN hdN hd j = (soq3HB n m d hN hdN hd j)ᴴ) ∧
    (∀ j : Fin (m + 1), 1 ≤ j.1 →
      (∀ r c : Fin n, c.1 < r.1 → soq3HA n m d hN hdN hd j r c = 0) ∧
      (∀ r : Fin n, soq3HA n m d hN hdN hd j r r =
        ∏ i ∈ Finset.range n, (soq3Rho N d (n * j.1 + r.1 - i) : ℂ)) ∧
      IsUnit (soq3HA n m d hN hdN hd j)) := by
  let phi' := (soq3PhiBasis hN hdN).toBasis.reindex (finCongr hd.symm)
  let ket' := (soq3Ket d).toBasis.reindex (finCongr hd.symm)
  have hphi' : Orthonormal ℂ phi' := orthonorm_reindex (soq3PhiBasis hN hdN) (finCongr hd.symm)
  have hphi_eq : ∀ s : Fin (n * (m + 1)), phi' s = soq3Phi N d ⟨s.1, by omega⟩ := fun s ↦ by
    simp only [phi', Module.Basis.coe_reindex, Function.comp_apply, finCongr_symm,
      finCongr_apply, OrthonormalBasis.coe_toBasis, soq3PhiBasis_apply]
    exact congrArg (soq3Phi N d) (Fin.ext rfl)
  have hket_eq : ∀ k : Fin (n * (m + 1)), ket' k = soq3Ket d ⟨k.1, by omega⟩ := fun k ↦ by
    simp only [ket', Module.Basis.coe_reindex, Function.comp_apply, finCongr_symm,
      finCongr_apply, OrthonormalBasis.coe_toBasis]
    exact congrArg (soq3Ket d) (Fin.ext rfl)
  have ha_pos : ∀ k, 1 ≤ k → k < n * (m + 1) → (soq3Rho N d k : ℂ) ≠ 0 := fun k hk1 hk2 ↦
    Complex.ofReal_ne_zero.mpr (soq3Rho_pos hN hdN hk1 (by omega)).ne'
  have hH : ∀ s : Fin (n * (m + 1)), soq3K0 N d (phi' s) =
      (if hs1 : s.1 + 1 < n * (m + 1) then
        star (soq3Rho N d (s.1 + 1) : ℂ) • phi' ⟨s.1 + 1, hs1⟩ else 0) +
      ((0 : ℝ) : ℂ) • phi' s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • phi' ⟨s.1 - 1, by omega⟩ else 0) := by
    intro s
    rw [hphi_eq s, soq3K0_apply_phi hN hdN]
    have h1 : (if hj : s.1 + 1 ≤ d then (soq3Rho N d (s.1 + 1) : ℂ) •
          soq3Phi N d ⟨s.1 + 1, by omega⟩ else 0) =
        if hs1 : s.1 + 1 < n * (m + 1) then
          star (soq3Rho N d (s.1 + 1) : ℂ) • phi' ⟨s.1 + 1, hs1⟩ else 0 := by
      by_cases hs1 : s.1 + 1 < n * (m + 1)
      · have hk : s.1 + 1 ≤ d := by omega
        simp [hs1, hk, Complex.conj_ofReal, hphi_eq ⟨s.1 + 1, hs1⟩]
      · have hk : ¬(s.1 + 1 ≤ d) := by omega
        simp [hs1, hk]
    have h2 : (if hj0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) •
          soq3Phi N d ⟨s.1 - 1, by omega⟩ else 0) =
        if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • phi' ⟨s.1 - 1, by omega⟩ else 0 := by
      by_cases hs0 : 0 < s.1
      · simp [hs0, hphi_eq ⟨s.1 - 1, by omega⟩]
      · simp [hs0]
    rw [h1, h2, Complex.ofReal_zero, zero_smul, add_zero]
  have hket_eig : ∀ k : Fin (n * (m + 1)), soq3K0 N d (ket' k) =
      (soq3Lambda N d k.1 : ℂ) • ket' k := fun k ↦ by
    rw [hket_eq k, soq3K0_apply_ket]
  have hact := action_pow_on_block_bases_fin (n := n) (N := m) phi' hphi' (soq3K0 N d)
    (soq3K0_isSymmetric N d) (fun k ↦ (soq3Rho N d k : ℂ)) (fun _ ↦ 0) ha_pos hH ket'
    (fun k ↦ (soq3Lambda N d k.1 : ℂ)) hket_eig
  refine ⟨hact.1, fun k ↦ ?_, hact.2.2.1, hact.2.2.2.1, hact.2.2.2.2⟩
  have hk := hact.2.1 k
  change soq3Hn n N d (soq3E n m d hd k) =
    (Matrix.diagonal fun i : Fin n ↦
      (soq3Lambda N d ((finProdFinEquiv.trans (finCongr (mul_comm (m + 1) n))) (k, i)).1 : ℂ) ^
        n) • soq3E n m d hd k at hk
  rw [hk]
  refine congrArg (· • soq3E n m d hd k) ?_
  ext r c; by_cases hrc : r = c
  · subst hrc; simp [soq3LambdaBlock, finProdFinEquiv, add_comm]
  · simp [soq3LambdaBlock, hrc]

end Soq3BlockAction

/-! ### 2. Alternant Invertibility, Matrix Orthogonality, and Difference Equation -/

section Soq3AlternantAndMVOP

/-- Normalized scalar $q$-ultraspherical kernel `S_{r, s} = P_r(x_s) h_r^{-1/2}` (`line 960`). -/
noncomputable def soq3AlternantS (N d r s : ℕ) : ℂ :=
  (((qUltrasphericalPoly N d r).eval (soq3Point N d s) *
    (soq3Norm N d r) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- Equational definition of `soq3AlternantS`. -/
theorem soq3AlternantS_def (N d r s : ℕ) :
    soq3AlternantS N d r s =
      (((qUltrasphericalPoly N d r).eval (soq3Point N d s) *
        (soq3Norm N d r) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := rfl

/-- Alternant matrix `L(j)_{i,ℓ} = P_i(x_{nj+ℓ}) h_i^{-1/2}`. -/
noncomputable def soq3AlternantL (n N d j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  alternantL n (soq3AlternantS N d) j

/-- Block polynomial matrix `R_k(j)_{i,ℓ} = P_{nk+i}(x_{nj+ℓ}) h_{nk+i}^{-1/2}`
(`lines 997–1002`). -/
noncomputable def soq3AlternantR (n N d k j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  alternantR n (soq3AlternantS N d) k j

/-- Entry evaluation of `soq3AlternantL`. -/
@[simp] theorem soq3AlternantL_apply (n N d j : ℕ) (i ℓ : Fin n) :
    soq3AlternantL n N d j i ℓ = soq3AlternantS N d i.1 (n * j + ℓ.1) := rfl

/-- Entry evaluation of `soq3AlternantR`. -/
@[simp] theorem soq3AlternantR_apply (n N d k j : ℕ) (i ℓ : Fin n) :
    soq3AlternantR n N d k j i ℓ = soq3AlternantS N d (n * k + i.1) (n * j + ℓ.1) := rfl

/-- Matrix-valued discrete Chebyshev / $q$-ultraspherical orthogonal polynomials `Π_k`
(`lines 984–989`). -/
noncomputable def soq3Poly (n m d : ℕ) (N : ℕ) (b : ℝ) (hd : n * (m + 1) = d + 1)
    (k : ℕ) : Polynomial (Matrix (Fin n) (Fin n) ℂ) :=
  let ANat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun r ↦ if hr : r ≤ m then soq3A n m d N b hd ⟨r, by omega⟩ else 1
  let BNat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun r ↦ if hr : r ≤ m then soq3B n m d N b hd ⟨r, by omega⟩ else 0
  mvopPoly ANat BNat k

/-- Zero-degree polynomial `Π_0 = 1`. -/
@[simp] theorem soq3Poly_zero (n m d : ℕ) (N : ℕ) (b : ℝ)
    (hd : n * (m + 1) = d + 1) : soq3Poly n m d N b hd 0 = 1 := by
  dsimp only [soq3Poly]
  exact mvopPoly_zero _ _

/-- Spectral argument `θ_j = (e_0, Φ_j) α_j^ᴴ (e_0, Φ_j)⁻¹` (`lines 984–989`). -/
noncomputable def soq3Theta (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (b : ℝ) (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  spectralTheta (n := n) (soq3E n m d hd 0)
    (soq3PhiE n m d hN hdN hd j) (soq3MuBlock n N d b j.1)

/-- Matrix orthogonality weight `W(j) = (e_0, Φ_j)(e_0, Φ_j)^ᴴ` (`line 991`). -/
noncomputable def soq3WeightMat (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  mvopWeight (n := n) (soq3E n m d hd 0) (soq3PhiE n m d hN hdN hd j)

private noncomputable def soq3RowPoly (N d i : ℕ) : Polynomial ℂ :=
  Polynomial.C ((soq3Norm N d i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (qUltrasphericalPoly N d i).map Complex.ofRealHom

private lemma soq3RowPoly_eval (N d i s : ℕ) :
    (soq3RowPoly N d i).eval (soq3Point N d s : ℂ) = soq3AlternantS N d i s := by
  rw [soq3RowPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
  change _ * (qUltrasphericalPoly N d i).eval₂ Complex.ofRealHom
    (Complex.ofRealHom (soq3Point N d s)) = _
  rw [Polynomial.eval₂_hom, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul, mul_comm,
    soq3AlternantS_def]

private lemma soq3RowPoly_natDegree_le (N d i : ℕ) : (soq3RowPoly N d i).natDegree ≤ i := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  calc ((qUltrasphericalPoly N d i).map Complex.ofRealHom).natDegree
      ≤ (qUltrasphericalPoly N d i).natDegree := Polynomial.natDegree_map_le
    _ = i := qUltraspherical_natDegree _ _ i

private lemma soq3RowPoly_coeff_self (N d i : ℕ) :
    (soq3RowPoly N d i).coeff i = ((soq3Norm N d i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hmon : (qUltrasphericalPoly N d i).Monic := qUltraspherical_monic _ _ i
  have hdeg : (qUltrasphericalPoly N d i).natDegree = i := qUltraspherical_natDegree _ _ i
  have hlead : (qUltrasphericalPoly N d i).coeff i = 1 := by
    nth_rw 2 [← hdeg]; exact hmon.leadingCoeff
  rw [soq3RowPoly, Polynomial.coeff_C_mul, Polynomial.coeff_map, hlead]
  simp

/-- Exact Vandermonde factorization of `det (soq3AlternantL n N d j)`. -/
theorem det_soq3AlternantL (n N d j : ℕ) :
    (soq3AlternantL n N d j).det =
      (∏ i : Fin n, ∏ ℓ ∈ Finset.Ioi i,
        ((soq3Point N d (n * j + ℓ.1) : ℂ) - (soq3Point N d (n * j + i.1) : ℂ))) *
        ∏ i : Fin n, ((soq3Norm N d i.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  let v : Fin n → ℂ := fun ℓ ↦ (soq3Point N d (n * j + ℓ.1) : ℂ)
  let p : Fin n → Polynomial ℂ := fun i ↦ soq3RowPoly N d i.1
  have hT : (soq3AlternantL n N d j)ᵀ = Matrix.of fun ℓ i ↦ (p i).eval (v ℓ) := by
    ext ℓ i; rw [Matrix.transpose_apply, Matrix.of_apply, soq3AlternantL_apply, soq3RowPoly_eval]
  rw [← Matrix.det_transpose, hT,
    Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p
      (fun i ↦ soq3RowPoly_natDegree_le N d i.1), Matrix.det_mul, Matrix.det_vandermonde,
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular p
      (fun i ↦ soq3RowPoly_natDegree_le N d i.1))]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ soq3RowPoly_coeff_self N d i.1

/-- Invertibility of `soq3AlternantL n N d j` whenever `n * (m + 1) = d + 1` and `j ≤ m`
(`line 975`). -/
theorem isUnit_soq3AlternantL (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) : IsUnit (soq3AlternantL n N d j.1) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_soq3AlternantL]
  refine isUnit_iff_ne_zero.mpr (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne ?_))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr ?_))
  · have hlt : i.1 < ℓ.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hℓ)
    exact (soq3Point_strictAnti hN hdN
      (show n * j.1 + i.1 ≤ d by nlinarith [j.2, i.2, hd])
      (show n * j.1 + ℓ.1 ≤ d by nlinarith [j.2, ℓ.2, hd]) (by omega)).ne
  · have hi : i.1 ≤ d := by nlinarith [i.2, hd, show 1 ≤ m + 1 by omega]
    exact (Real.rpow_pos_of_pos (soq3Norm_pos hN hdN hi) _).ne'

private noncomputable def soq3TruncWeight (N d s : ℕ) : ℝ :=
  if s ≤ d then soq3Weight N d s else 0

private lemma soq3TruncWeight_nonneg {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (s : ℕ) :
    0 ≤ soq3TruncWeight N d s := by
  dsimp only [soq3TruncWeight]
  split_ifs with hs
  · exact (soq3Weight_pos hN hdN hs).le
  · exact le_rfl

private lemma soq3TruncWeight_eq {N d s : ℕ} (hs : s ≤ d) :
    soq3TruncWeight N d s = soq3Weight N d s := by
  simp only [soq3TruncWeight, hs, ↓reduceIte]

private lemma inner_soq3PhiE_soq3E (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (k j : Fin (m + 1)) (i ℓ : Fin n) :
    ⟪soq3PhiE n m d hN hdN hd j ℓ, soq3E n m d hd k i⟫_ℂ =
      soq3AlternantS N d (n * k.1 + i.1) (n * j.1 + ℓ.1) *
        (Real.sqrt (soq3TruncWeight N d (n * j.1 + ℓ.1)) : ℂ) := by
  have hle : n * j.1 + ℓ.1 ≤ d := by nlinarith [j.2, ℓ.2, hd]
  rw [soq3TruncWeight_eq hle, soq3PhiE_apply, soq3E_apply, ← inner_conj_symm (soq3Phi N d _),
    soq3_ket_inner_phi hN hdN, Complex.conj_ofReal, soq3AlternantS_def, Real.sqrt_eq_rpow,
    ← Complex.ofReal_mul]

private lemma diagW_soq3_trunc (n m d : ℕ) (N : ℕ) (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) :
    diagW n (soq3TruncWeight N d) j.1 = diagW n (soq3Weight N d) j.1 := by
  ext r c
  by_cases hrc : r = c
  · subst hrc
    have hle : n * j.1 + r.1 ≤ d := by nlinarith [j.2, r.2, hd]
    change (if r = r then (soq3TruncWeight N d (n * j.1 + r.1) : ℂ) else 0) =
      (if r = r then (soq3Weight N d (n * j.1 + r.1) : ℂ) else 0)
    rw [soq3TruncWeight_eq hle]
  · change (if r = c then (soq3TruncWeight N d (n * j.1 + r.1) : ℂ) else 0) =
      (if r = c then (soq3Weight N d (n * j.1 + r.1) : ℂ) else 0)
    simp [hrc]

/-- Alternant factorization `(e_0, Φ_j) = L(j) diag(w_{nj}^{1/2}, …, w_{nj+n-1}^{1/2})`
(`line 964`). -/
theorem matInner_soq3E_zero_phiE (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) :
    matInner (n := n) (soq3E n m d hd 0) (soq3PhiE n m d hN hdN hd j) =
      soq3AlternantL n N d j.1 * Matrix.diagonal fun ℓ : Fin n ↦
        (Real.sqrt (soq3Weight N d (n * j.1 + ℓ.1)) : ℂ) := by
  have hfac := (alternant_factorization_fin (soq3E n m d hd) (soq3PhiE n m d hN hdN hd)
    (soq3AlternantS N d) (soq3TruncWeight N d) (soq3TruncWeight_nonneg hN hdN)
    (inner_soq3PhiE_soq3E n m d hN hdN hd)).1 j
  change matInner (n := n) (soq3E n m d hd 0) (soq3PhiE n m d hN hdN hd j) = _ at hfac
  rw [hfac]; congr 2; ext ℓ
  rw [soq3TruncWeight_eq (show n * j.1 + ℓ.1 ≤ d by nlinarith [j.2, ℓ.2, hd])]

/-- Invertibility of `(e_0, Φ_j)` (`line 975`). -/
theorem isUnit_matInner_soq3E_zero_phiE (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) :
    IsUnit (matInner (n := n) (soq3E n m d hd 0) (soq3PhiE n m d hN hdN hd j)) := by
  rw [matInner_soq3E_zero_phiE]
  refine (isUnit_soq3AlternantL n m d hN hdN hd j).mul ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (soq3Weight_pos hN hdN (by nlinarith [j.2, ℓ.2, hd]))).ne')

/-- Weight factorization `W(j) = L(j) D(j) L(j)^ᴴ` (`line 991`). -/
theorem soq3WeightMat_eq_alternant (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) :
    soq3WeightMat n m d hN hdN hd j =
      soq3AlternantL n N d j.1 * diagW n (soq3Weight N d) j.1 *
        (soq3AlternantL n N d j.1)ᴴ := by
  have hfac := (alternant_factorization_fin (soq3E n m d hd) (soq3PhiE n m d hN hdN hd)
    (soq3AlternantS N d) (soq3TruncWeight N d) (soq3TruncWeight_nonneg hN hdN)
    (inner_soq3PhiE_soq3E n m d hN hdN hd)).2.1 j
  change mvopWeight (n := n) (soq3E n m d hd 0) (soq3PhiE n m d hN hdN hd j) = _ at hfac
  rw [soq3WeightMat, hfac, diagW_soq3_trunc n m d N hd j]
  rfl

/-- Spectral simplification `θ_j = L(j) α_j L(j)⁻¹` (`lines 984–989`). -/
theorem soq3Theta_eq_alternantL_conj (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (b : ℝ) (hd : n * (m + 1) = d + 1) (j : Fin (m + 1)) :
    soq3Theta n m d hN hdN b hd j =
      soq3AlternantL n N d j.1 * soq3MuBlock n N d b j.1 *
        (soq3AlternantL n N d j.1)⁻¹ := by
  let L := soq3AlternantL n N d j.1
  let Dsq : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun ℓ : Fin n ↦
    (Real.sqrt (soq3Weight N d (n * j.1 + ℓ.1)) : ℂ)
  have hDsq : IsUnit Dsq := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (soq3Weight_pos hN hdN (by nlinarith [j.2, ℓ.2, hd]))).ne'
  rw [soq3Theta, spectralTheta_def, matInner_soq3E_zero_phiE,
    show (soq3MuBlock n N d b j.1)ᴴ = soq3MuBlock n N d b j.1 by
      ext r c; by_cases hrc : r = c <;> simp [soq3MuBlock, hrc, Ne.symm],
    Ring.inverse_mul (Or.inl (isUnit_soq3AlternantL n m d hN hdN hd j)),
    Matrix.nonsing_inv_eq_ringInverse]
  have hcomm : Dsq * soq3MuBlock n N d b j.1 = soq3MuBlock n N d b j.1 * Dsq := by
    ext r c; by_cases hrc : r = c <;> simp [Dsq, soq3MuBlock, hrc, mul_comm]
  change L * Dsq * soq3MuBlock n N d b j.1 * (Ring.inverse Dsq * Ring.inverse L) = _
  calc L * Dsq * soq3MuBlock n N d b j.1 * (Ring.inverse Dsq * Ring.inverse L)
      = L * (Dsq * soq3MuBlock n N d b j.1) * Ring.inverse Dsq * Ring.inverse L := by noncomm_ring
    _ = L * (soq3MuBlock n N d b j.1 * Dsq) * Ring.inverse Dsq * Ring.inverse L := by rw [hcomm]
    _ = L * soq3MuBlock n N d b j.1 * (Dsq * Ring.inverse Dsq) * Ring.inverse L := by noncomm_ring
    _ = L * soq3MuBlock n N d b j.1 * Ring.inverse L := by
      rw [Ring.mul_inverse_cancel _ hDsq, mul_one]

/-- Three-term recurrence for `soq3Poly` (`lines 985–988`). -/
theorem soq3Poly_recurrence (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (b : ℝ) (hd : n * (m + 1) = d + 1) (k : Fin m) :
    Polynomial.C (soq3A n m d N b hd ⟨k.1 + 1, by omega⟩)ᴴ * soq3Poly n m d N b hd (k.1 + 1) +
      Polynomial.C (soq3B n m d N b hd ⟨k.1, by omega⟩) * soq3Poly n m d N b hd k.1 +
      (if 0 < k.1 then Polynomial.C (soq3A n m d N b hd ⟨k.1, by omega⟩) *
        soq3Poly n m d N b hd (k.1 - 1) else 0) =
      soq3Poly n m d N b hd k.1 * Polynomial.X := by
  have hk1 : k.1 + 1 ≤ m := by omega
  have hkm : k.1 ≤ m := by omega
  have hunit := (soq3P_pow_action n m d hN hdN b hd).2.2.2.2
    ⟨k.1 + 1, Nat.lt_succ_of_le hk1⟩ (Nat.succ_pos _)
  have hrec := mvopPoly_recurrence
    (fun r ↦ if hr : r ≤ m then soq3A n m d N b hd ⟨r, by omega⟩ else 1)
    (fun r ↦ if hr : r ≤ m then soq3B n m d N b hd ⟨r, by omega⟩ else 0)
    k.1 (by simp only [hk1, ↓reduceDIte]; exact hunit.2.2)
  simpa only [soq3Poly, hk1, hkm, ↓reduceDIte] using hrec

/-- Exact degree `k` and invertible leading coefficient of `soq3Poly n m d N b hd k` (`k ≤ m`). -/
theorem soq3Poly_natDegree_and_leadingCoeff (n m d : ℕ) [NeZero n] {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (b : ℝ) (hd : n * (m + 1) = d + 1) (k : Fin (m + 1)) :
    (soq3Poly n m d N b hd k.1).natDegree = k.1 ∧
      IsUnit (soq3Poly n m d N b hd k.1).leadingCoeff := by
  refine mvopPoly_natDegree_and_leadingCoeff _ _ k.1 fun r hr1 hr2 ↦ ?_
  have hrm : r ≤ m := by omega
  simp only [hrm, ↓reduceDIte]
  exact ((soq3P_pow_action n m d hN hdN b hd).2.2.2.2 ⟨r, by omega⟩ hr1).2.2

/-- Uniqueness of `soq3Poly` as the solution to the block three-term recurrence
(`lines 984–989`). -/
theorem soq3Poly_unique (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (b : ℝ) (hd : n * (m + 1) = d + 1)
    (Q : ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ)) (hQ0 : Q 0 = 1)
    (hrec : ∀ k : Fin m,
      Polynomial.C (soq3A n m d N b hd ⟨k.1 + 1, by omega⟩)ᴴ * Q (k.1 + 1) +
        Polynomial.C (soq3B n m d N b hd ⟨k.1, by omega⟩) * Q k.1 +
        (if 0 < k.1 then Polynomial.C (soq3A n m d N b hd ⟨k.1, by omega⟩) * Q (k.1 - 1) else 0) =
        Q k.1 * Polynomial.X) :
    ∀ k : Fin (m + 1), Q k.1 = soq3Poly n m d N b hd k.1 := by
  intro k
  refine mvopPoly_unique _ _ Q m (fun r hr1 hr2 ↦ ?_) hQ0 (fun r hr ↦ ?_) k.1 (by omega)
  · simp only [hr2, ↓reduceDIte]
    exact ((soq3P_pow_action n m d hN hdN b hd).2.2.2.2 ⟨r, by omega⟩ hr1).2.2
  · have hrm : r ≤ m := by omega
    have hr1m : r + 1 ≤ m := by omega
    simpa only [hr1m, hrm, ↓reduceDIte] using hrec ⟨r, hr⟩

/-- Evaluation formula `Π_k(θ_j) = (e_k, Φ_j)(e_0, Φ_j)⁻¹` (`lines 984–989`). -/
theorem soq3Poly_eval_eq_matInner_mul_inv (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (b : ℝ) (hd : n * (m + 1) = d + 1) (k j : Fin (m + 1)) :
    (soq3Poly n m d N b hd k.1).eval (soq3Theta n m d hN hdN b hd j) =
      matInner (n := n) (soq3E n m d hd k) (soq3PhiE n m d hN hdN hd j) *
        (matInner (n := n) (soq3E n m d hd 0) (soq3PhiE n m d hN hdN hd j))⁻¹ := by
  have hact := soq3P_pow_action n m d hN hdN b hd
  have htr := matInner_eq_mvopPoly_eval_fin hact.1 hact.2.2.1
    (fun r hr1 ↦ (hact.2.2.2.2 r hr1).2.2) (hact.2.1 j)
    (isUnit_matInner_soq3E_zero_phiE n m d hN hdN hd j) k
  change _ = (soq3Poly n m d N b hd k.1).eval (soq3Theta n m d hN hdN b hd j) * _ at htr
  rw [htr, mul_assoc, Matrix.nonsing_inv_eq_ringInverse,
    Ring.mul_inverse_cancel _ (isUnit_matInner_soq3E_zero_phiE n m d hN hdN hd j), mul_one]

/-- Alternant evaluation formula `Π_k(θ_j) = R_k(j) L(j)⁻¹` (`line 997`). -/
theorem soq3Poly_eval_eq_alternantR_mul_inv (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (b : ℝ) (hd : n * (m + 1) = d + 1) (k j : Fin (m + 1)) :
    (soq3Poly n m d N b hd k.1).eval (soq3Theta n m d hN hdN b hd j) =
      soq3AlternantR n N d k.1 j.1 * (soq3AlternantL n N d j.1)⁻¹ := by
  rw [soq3Poly_eval_eq_matInner_mul_inv, Matrix.nonsing_inv_eq_ringInverse,
    Matrix.nonsing_inv_eq_ringInverse]
  exact (alternant_factorization_fin (soq3E n m d hd) (soq3PhiE n m d hN hdN hd)
    (soq3AlternantS N d) (soq3TruncWeight N d) (soq3TruncWeight_nonneg hN hdN)
    (inner_soq3PhiE_soq3E n m d hN hdN hd)).2.2 k j
    (isUnit_soq3AlternantL n m d hN hdN hd j)
    (fun ℓ ↦ by
      rw [soq3TruncWeight_eq (show n * j.1 + ℓ.1 ≤ d by nlinarith [j.2, ℓ.2, hd])]
      exact soq3Weight_pos hN hdN (by nlinarith [j.2, ℓ.2, hd]))

/-- Finite block-polynomial orthogonality `∑_{j=0}^m R_k(j) D(j) R_l(j)^ᴴ = δ_{k,l} I_n`. -/
theorem soq3AlternantR_orthogonality (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (hd : n * (m + 1) = d + 1) (k l : Fin (m + 1)) :
    (∑ j : Fin (m + 1), soq3AlternantR n N d k.1 j.1 * diagW n (soq3Weight N d) j.1 *
        (soq3AlternantR n N d l.1 j.1)ᴴ) =
      if k = l then 1 else 0 := by
  have horth : ∀ a b : ℕ, a < n * (m + 1) → b < n * (m + 1) →
      (∑ s : Fin (n * (m + 1)), soq3AlternantS N d a s.1 * star (soq3AlternantS N d b s.1) *
        (soq3TruncWeight N d s.1 : ℂ)) = if a = b then 1 else 0 := by
    intro a b ha hb
    let ka : Fin (d + 1) := ⟨a, by omega⟩
    let kb : Fin (d + 1) := ⟨b, by omega⟩
    have hp := (soq3PhiBasis hN hdN).sum_inner_mul_inner (soq3Ket d kb) (soq3Ket d ka)
    have hket_in : ⟪soq3Ket d kb, soq3Ket d ka⟫_ℂ = if a = b then 1 else 0 := by
      rw [orthonormal_iff_ite.mp (soq3Ket d).orthonormal kb ka]
      simp [kb, ka, Fin.ext_iff, eq_comm]
    rw [hket_in] at hp
    rw [← hp]
    refine Fintype.sum_equiv (finCongr hd) _ _ fun s ↦ ?_
    have hs : s.1 ≤ d := by omega
    rw [soq3TruncWeight_eq hs, soq3PhiBasis_apply, ← inner_conj_symm (soq3Phi N d _),
      soq3_ket_inner_phi hN hdN, soq3_ket_inner_phi hN hdN, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    simp only [soq3AlternantS_def, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    change _ = (qUltrasphericalPoly N d b).eval (soq3Point N d s.1) *
      (soq3Norm N d b) ^ (-(1 / 2 : ℝ)) * (soq3Weight N d s.1) ^ (1 / 2 : ℝ) *
      ((qUltrasphericalPoly N d a).eval (soq3Point N d s.1) *
        (soq3Norm N d a) ^ (-(1 / 2 : ℝ)) * (soq3Weight N d s.1) ^ (1 / 2 : ℝ))
    have hws : soq3Weight N d s.1 =
        (soq3Weight N d s.1) ^ (1 / 2 : ℝ) * (soq3Weight N d s.1) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (soq3Weight_pos hN hdN hs),
        show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    linear_combination (qUltrasphericalPoly N d a).eval (soq3Point N d s.1) *
      (soq3Norm N d a) ^ (-(1 / 2 : ℝ)) *
      ((qUltrasphericalPoly N d b).eval (soq3Point N d s.1) *
        (soq3Norm N d b) ^ (-(1 / 2 : ℝ))) * hws
  have hres := alternantR_orthogonality_fin (soq3AlternantS N d) (soq3TruncWeight N d) horth k l
  rw [← hres]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagW_soq3_trunc n m d N hd j]
  rfl

/-- Repaired finite MVOP orthogonality `∑_{j=0}^m Π_k(θ_j) W(j) Π_l(θ_j)^ᴴ = δ_{k,l} I_n`
(`line 991`, repairing upper limit `N` to `m`). -/
theorem soq3Poly_orthogonality (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (b : ℝ) (hd : n * (m + 1) = d + 1) (k l : Fin (m + 1)) :
    (∑ j : Fin (m + 1), (soq3Poly n m d N b hd k.1).eval (soq3Theta n m d hN hdN b hd j) *
        soq3WeightMat n m d hN hdN hd j *
        ((soq3Poly n m d N b hd l.1).eval (soq3Theta n m d hN hdN b hd j))ᴴ) =
      if k = l then 1 else 0 := by
  have hact := soq3P_pow_action n m d hN hdN b hd
  exact mvopPoly_orthogonality_fin (soq3E n m d hd) (soq3PhiE n m d hN hdN hd)
    (soq3E_isMatOrthonormal n m d hd) (soq3PhiE_isMatOrthonormal n m d hN hdN hd)
    hact.1 hact.2.2.1 (fun r hr1 ↦ (hact.2.2.2.2 r hr1).2.2) hact.2.1
    (fun j ↦ isUnit_matInner_soq3E_zero_phiE n m d hN hdN hd j) k l

/-- Repaired difference equation (`lines 994–996`): using the `H^2` tridiagonal matrices
`soq3HA, soq3HB` (`b = 0` vs `P^2`'s `A, B`) and inserting `(e_0, Φ_j)⁻¹` on the right of each
RHS term. -/
theorem soq3Poly_diff_eq (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (b : ℝ) (hd : n * (m + 1) = d + 1) (k j : Fin (m + 1)) :
    let M0 : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ :=
      fun r ↦ matInner (n := n) (soq3E n m d hd 0) (soq3PhiE n m d hN hdN hd r)
    let Pk : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ :=
      fun r ↦ (soq3Poly n m d N b hd k.1).eval (soq3Theta n m d hN hdN b hd r)
    soq3LambdaBlock n N d k.1 * Pk j =
      (if hj : j.1 + 1 ≤ m then
        Pk ⟨j.1 + 1, by omega⟩ *
          (M0 ⟨j.1 + 1, by omega⟩ * soq3HA n m d hN hdN hd ⟨j.1 + 1, by omega⟩ * (M0 j)⁻¹)
      else 0) +
      Pk j * (M0 j * soq3HB n m d hN hdN hd j * (M0 j)⁻¹) +
      (if hj0 : 0 < j.1 then
        Pk ⟨j.1 - 1, by omega⟩ *
          (M0 ⟨j.1 - 1, by omega⟩ * (soq3HA n m d hN hdN hd j)ᴴ * (M0 j)⁻¹)
      else 0) := by
  intro M0 Pk
  have hactH := soq3H_pow_action n m d hN hdN hd
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  refine mvopPoly_diff_eq_fin hactH.1 (soq3E n m d hd) (soq3PhiE n m d hN hdN hd)
    (soq3PhiE_isMatOrthonormal n m d hN hdN hd) hactH.2.1 hactH.2.2.1
    (fun r s ↦ (soq3Poly n m d N b hd r.1).eval (soq3Theta n m d hN hdN b hd s))
    (fun r s ↦ ?_) k j (isUnit_matInner_soq3E_zero_phiE n m d hN hdN hd j)
  rw [soq3Poly_eval_eq_matInner_mul_inv n m d hN hdN b hd r s, Matrix.nonsing_inv_eq_ringInverse,
    mul_assoc, Ring.inverse_mul_cancel _ (isUnit_matInner_soq3E_zero_phiE n m d hN hdN hd s),
    mul_one]

end Soq3AlternantAndMVOP

end Papers.arxiv_2510_25948
