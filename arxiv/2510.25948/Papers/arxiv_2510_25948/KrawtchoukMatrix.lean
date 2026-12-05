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

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2510_25948.AlternantMVOP
public import Papers.arxiv_2510_25948.BlockPowerMVOP
public import Papers.arxiv_2510_25948.BlockVandermonde
public import Papers.arxiv_2510_25948.KrawtchoukScalar

/-!
# $n \times n$ Krawtchouk Matrix-Valued Orthogonal Polynomials

Formalization of the general $n \times n$ Krawtchouk MVOP construction in Section 4.1
(`MVOP_algebrav4.tex`, `lines 703–746`) of Labriet–Morey–Vinet, *Algebraic interpretation of
discrete families of matrix valued orthogonal polynomials* (`arXiv:2510.25948v2`).

- **Main declarations**: `krawtchoukBlockIndexEquiv`, `krawtchoukBlockE`, `krawtchoukBlockPhi`,
  `krawtchoukKNormalized`, `krawtchoukAlternantL`, `krawtchoukDiagW`, `krawtchoukAlternantR`,
  `krawtchoukA`, `krawtchoukB`, `krawtchoukAlpha`, `krawtchoukLambdaMat`, `krawtchoukTheta`,
  `krawtchoukWeightMat`, `krawtchoukMVOP`, `krawtchoukPn_action`, `krawtchoukHn_action`,
  `krawtchoukAlternantL_det` (Proposition `\ref{prop:L-R}`, `lines 569–571, 714–719`),
  `krawtchoukAlternantL_isUnit`, `krawtchoukAlternant_factorization`,
  `krawtchoukMVOP_natDegree_and_leadingCoeff`, `krawtchoukMVOP_orthogonality`,
  `krawtchoukMVOP_diff_eq`.
- **Source correspondence**: Proposition `\ref{prop:L-R}` (`lines 569–571`) and
  `\label{eq:e0-phij-alternant}`–`\label{eq:orth-krawtchouk-nxn}` (`lines 710–742`; `lines
  714–719` for `krawtchoukAlternantL_det` and `krawtchoukAlternantL_isUnit`).
- **Statement notes**:
  1. `line 745`: the printed difference equation writes un-inverted `(e_0, Φ_j)` on the right
     instead of `(e_0, Φ_j)⁻¹` (`krawtchoukDiffEq_paper_uninverted_counterexample`, witnessed at
     `n = 2, N = 1, a = π/2, k = 0, j = 0`), and omits the `(-1)^n` factor on `(A_{j+1}, B_j,
     A_j^ᴴ)` arising from `H |φ_j⟩` (`krawtchoukDiffEq_paper_sign_counterexample`, witnessed at
     `n = 1, N = 1, a = π/2, k = 0, j = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Block Bases, Operator Actions, and Alternant Factorization (`lines 703–732`) -/

section KrawtchoukNxN

/-- Dimension identity `(n * N + n - 1) + 1 = n * (N + 1)` for `n ≥ 1`. -/
theorem krawtchoukDim_succ (n N : ℕ) [NeZero n] : n * N + n - 1 + 1 = n * (N + 1) := by
  have h1 : 1 ≤ n * N + n := le_trans (NeZero.pos n) (Nat.le_add_left n (n * N))
  rw [Nat.sub_add_cancel h1, mul_add, mul_one]

/-- Block index equivalence `(Fin (N + 1) × Fin n) ≃ Fin ((n * N + n - 1) + 1)` sending
`(k, i)` to `n * k + i`. -/
def krawtchoukBlockIndexEquiv (n N : ℕ) [NeZero n] :
    Fin (N + 1) × Fin n ≃ Fin (n * N + n - 1 + 1) :=
  (finProdFinEquiv.trans (finCongr (mul_comm (N + 1) n))).trans
    (finCongr (krawtchoukDim_succ n N).symm)

@[simp]
theorem krawtchoukBlockIndexEquiv_val (n N : ℕ) [NeZero n] (k : Fin (N + 1)) (i : Fin n) :
    (krawtchoukBlockIndexEquiv n N (k, i)).1 = n * k.1 + i.1 := by
  simp [krawtchoukBlockIndexEquiv, finProdFinEquiv, mul_comm n k.1, add_comm]

/-- Canonical $M_n(\mathbb{C})$-basis `e_k = (|nk⟩, …, |nk + n - 1⟩)` of
`Fin n → KrawtchoukSpace (n * N + n - 1)`. -/
noncomputable def krawtchoukBlockE (n N : ℕ) [NeZero n] :
    Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ)
      (Fin n → KrawtchoukSpace (n * N + n - 1)) :=
  complexBasisToModuleBasis
    ((krawtchoukKet (n * N + n - 1)).toBasis.reindex (krawtchoukBlockIndexEquiv n N).symm)

/-- Canonical $M_n(\mathbb{C})$-eigenbasis `Φ_j = (|φ_{nj}⟩, …, |φ_{nj + n - 1}⟩)` of
`Fin n → KrawtchoukSpace (n * N + n - 1)` for `0 < a < π`. -/
noncomputable def krawtchoukBlockPhi (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) :
    Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ)
      (Fin n → KrawtchoukSpace (n * N + n - 1)) :=
  complexBasisToModuleBasis
    ((krawtchoukPhiBasis (n * N + n - 1) a ha0 haπ).reindex (krawtchoukBlockIndexEquiv n N).symm)

@[simp] theorem krawtchoukBlockE_apply (n N : ℕ) [NeZero n] (k : Fin (N + 1)) (i : Fin n) :
    krawtchoukBlockE n N k i =
      krawtchoukKet (n * N + n - 1) (krawtchoukBlockIndexEquiv n N (k, i)) := by
  simp [krawtchoukBlockE]

@[simp] theorem krawtchoukBlockPhi_apply (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) (j : Fin (N + 1)) (ℓ : Fin n) :
    krawtchoukBlockPhi n N a ha0 haπ j ℓ =
      krawtchoukPhi (n * N + n - 1) a (krawtchoukBlockIndexEquiv n N (j, ℓ)) := by
  simp [krawtchoukBlockPhi]

/-- Orthonormality of `krawtchoukBlockE n N`. -/
theorem krawtchoukBlockE_orthonormal (n N : ℕ) [NeZero n] :
    IsMatOrthonormal (n := n) (krawtchoukBlockE n N) := by
  rw [krawtchoukBlockE, isMatOrthonormal_complexBasisToModuleBasis_iff, orthonormal_iff_ite]
  intro p q
  simp only [Module.Basis.coe_reindex, OrthonormalBasis.coe_toBasis, Function.comp_apply,
    Equiv.symm_symm, krawtchoukKet_inner_ket, (krawtchoukBlockIndexEquiv n N).injective.eq_iff]

/-- Orthonormality of `krawtchoukBlockPhi n N a ha0 haπ`. -/
theorem krawtchoukBlockPhi_orthonormal (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) : IsMatOrthonormal (n := n) (krawtchoukBlockPhi n N a ha0 haπ) := by
  rw [krawtchoukBlockPhi, isMatOrthonormal_complexBasisToModuleBasis_iff, orthonormal_iff_ite]
  intro p q
  simp only [Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_symm,
    krawtchoukPhiBasis_apply]
  simpa [(krawtchoukBlockIndexEquiv n N).injective.eq_iff] using
    orthonormal_iff_ite.mp (krawtchoukPhi_orthonormal (n * N + n - 1) a ha0 haπ)
      (krawtchoukBlockIndexEquiv n N p) (krawtchoukBlockIndexEquiv n N q)

/-- Normalized Krawtchouk polynomial `h_k^{-1/2} K_k(j; p, m)`. -/
noncomputable def krawtchoukKNormalized (m : ℕ) (a : ℝ) (k j : ℕ) : ℝ :=
  (Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) k))⁻¹ *
    scalarKrawtchoukPoly k j (krawtchoukPParam a) m

/-- Alternant matrix `L(j)_{i, ℓ} = h_i^{-1/2} K_i(nj + ℓ; p, nN + n - 1)`
(`\eqref{eq:alternant-krawtchouk}`). -/
noncomputable def krawtchoukAlternantL (n N : ℕ) (a : ℝ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  alternantL n (fun r s ↦ (krawtchoukKNormalized (n * N + n - 1) a r s : ℂ)) j

/-- Diagonal Krawtchouk weight matrix `D(j) = diag(w_{nj}, …, w_{nj + n - 1})`. -/
noncomputable def krawtchoukDiagW (n N : ℕ) (a : ℝ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagW n (fun s ↦ krawtchoukWeight (n * N + n - 1) (krawtchoukPParam a) s) j

/-- Block polynomial matrix `R_k(j)_{i, ℓ} = h_{nk+i}^{-1/2} K_{nk+i}(nj + ℓ; p, nN + n - 1)`. -/
noncomputable def krawtchoukAlternantR (n N : ℕ) (a : ℝ) (k j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  alternantR n (fun r s ↦ (krawtchoukKNormalized (n * N + n - 1) a r s : ℂ)) k j

/-- Tridiagonal sub-diagonal block `A_k = (P^n e_k, e_{k-1})` for `1 ≤ k`, `0` at `k = 0`. -/
noncomputable def krawtchoukA (n N : ℕ) [NeZero n] (a : ℝ) (k : Fin (N + 1)) :
    Matrix (Fin n) (Fin n) ℂ :=
  if hk : 0 < k.1 then
    matInner (n := n)
      (((krawtchoukP (n * N + n - 1) a ^ n).mapMatrixModule (Fin n)) (krawtchoukBlockE n N k))
      (krawtchoukBlockE n N ⟨k.1 - 1, by omega⟩)
  else 0

/-- Tridiagonal diagonal block `B_k = (P^n e_k, e_k)`. -/
noncomputable def krawtchoukB (n N : ℕ) [NeZero n] (a : ℝ) (k : Fin (N + 1)) :
    Matrix (Fin n) (Fin n) ℂ :=
  matInner (n := n)
    (((krawtchoukP (n * N + n - 1) a ^ n).mapMatrixModule (Fin n)) (krawtchoukBlockE n N k))
    (krawtchoukBlockE n N k)

/-- Eigenvalue matrix `α_j = diag((m - 2(nj))^n, …, (m - 2(nj + n - 1))^n)` of `P^n` on `Φ_j`. -/
noncomputable def krawtchoukAlpha (n N : ℕ) (j : Fin (N + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦
    (((n * N + n - 1 : ℕ) : ℂ) - 2 * ((n * j.1 + i.1 : ℕ) : ℂ)) ^ n

/-- Eigenvalue matrix `Λ_k = diag(λ_{nk}^n, …, λ_{nk + n - 1}^n)` of `H^n` on `e_k`. -/
noncomputable def krawtchoukLambdaMat (n N : ℕ) (k : Fin (N + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦
    (krawtchoukLambda (n * N + n - 1) (n * k.1 + i.1) : ℂ) ^ n

/-- Spectral argument `θ_j = (e_0, Φ_j) α_j^ᴴ (e_0, Φ_j)⁻¹` (`line 737`). -/
noncomputable def krawtchoukTheta (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  spectralTheta (krawtchoukBlockE n N 0) (krawtchoukBlockPhi n N a ha0 haπ j)
    (krawtchoukAlpha n N j)

/-- Matrix weight `W(j) = (e_0, Φ_j)(e_0, Φ_j)^ᴴ` (`\eqref{eq:orth-krawtchouk-nxn}`). -/
noncomputable def krawtchoukWeightMat (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) (j : Fin (N + 1)) : Matrix (Fin n) (Fin n) ℂ :=
  mvopWeight (krawtchoukBlockE n N 0) (krawtchoukBlockPhi n N a ha0 haπ j)

/-- $n \times n$ Krawtchouk MVOP sequence `Π_k` built from `(krawtchoukA, krawtchoukB)`. -/
noncomputable def krawtchoukMVOP (n N : ℕ) [NeZero n] (a : ℝ) :
    ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ) :=
  mvopPoly
    (fun k ↦ if hk : k ≤ N then krawtchoukA n N a ⟨k, Nat.lt_succ_of_le hk⟩ else 1)
    (fun k ↦ if hk : k ≤ N then krawtchoukB n N a ⟨k, Nat.lt_succ_of_le hk⟩ else 0)

/-- Equational definition of `krawtchoukKNormalized`. -/
theorem krawtchoukKNormalized_def (m : ℕ) (a : ℝ) (k j : ℕ) :
    krawtchoukKNormalized m a k j =
      (Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) k))⁻¹ *
        scalarKrawtchoukPoly k j (krawtchoukPParam a) m := rfl

/-- Entry evaluation of `krawtchoukAlternantL`. -/
@[simp] theorem krawtchoukAlternantL_apply (n N : ℕ) (a : ℝ) (j : ℕ) (i ℓ : Fin n) :
    krawtchoukAlternantL n N a j i ℓ =
      (krawtchoukKNormalized (n * N + n - 1) a i.1 (n * j + ℓ.1) : ℂ) := rfl

/-- Equational definition of `krawtchoukDiagW`. -/
theorem krawtchoukDiagW_def (n N : ℕ) (a : ℝ) (j : ℕ) :
    krawtchoukDiagW n N a j =
      diagW n (fun s ↦ krawtchoukWeight (n * N + n - 1) (krawtchoukPParam a) s) j := rfl

/-- Entry evaluation of `krawtchoukAlternantR`. -/
@[simp] theorem krawtchoukAlternantR_apply (n N : ℕ) (a : ℝ) (k j : ℕ) (i ℓ : Fin n) :
    krawtchoukAlternantR n N a k j i ℓ =
      (krawtchoukKNormalized (n * N + n - 1) a (n * k + i.1) (n * j + ℓ.1) : ℂ) := rfl

/-- Formula for `krawtchoukA` when `0 < k.1`. -/
theorem krawtchoukA_apply_pos (n N : ℕ) [NeZero n] (a : ℝ) {k : Fin (N + 1)} (hk : 0 < k.1) :
    krawtchoukA n N a k =
      matInner (n := n)
        (((krawtchoukP (n * N + n - 1) a ^ n).mapMatrixModule (Fin n)) (krawtchoukBlockE n N k))
        (krawtchoukBlockE n N ⟨k.1 - 1, by omega⟩) :=
  dite_eq_left hk

/-- Equational definition of `krawtchoukB`. -/
theorem krawtchoukB_def (n N : ℕ) [NeZero n] (a : ℝ) (k : Fin (N + 1)) :
    krawtchoukB n N a k =
      matInner (n := n)
        (((krawtchoukP (n * N + n - 1) a ^ n).mapMatrixModule (Fin n)) (krawtchoukBlockE n N k))
        (krawtchoukBlockE n N k) := rfl

/-- Equational definition of `krawtchoukAlpha`. -/
theorem krawtchoukAlpha_def (n N : ℕ) (j : Fin (N + 1)) :
    krawtchoukAlpha n N j = Matrix.diagonal fun i : Fin n ↦
      (((n * N + n - 1 : ℕ) : ℂ) - 2 * ((n * j.1 + i.1 : ℕ) : ℂ)) ^ n := rfl

/-- Equational definition of `krawtchoukWeightMat`. -/
theorem krawtchoukWeightMat_def (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : Fin (N + 1)) :
    krawtchoukWeightMat n N a ha0 haπ j =
      mvopWeight (krawtchoukBlockE n N 0) (krawtchoukBlockPhi n N a ha0 haπ j) := rfl

/-- Zero-degree polynomial `Π_0 = 1`. -/
@[simp] theorem krawtchoukMVOP_zero (n N : ℕ) [NeZero n] (a : ℝ) :
    krawtchoukMVOP n N a 0 = 1 :=
  mvopPoly_zero _ _

/-- Action of `P^n` on `(e_k)` and `(Φ_j)` via `action_pow_on_block_bases_fin` (`line 709`):
self-adjointness, diagonal eigenvalues on `(Φ_j)`, tridiagonal action on `(e_k)`, Hermitian `B_k`,
upper-triangular invertible `A_k` (`1 ≤ k`), and explicit diagonal entries of `A_k`. -/
theorem krawtchoukPn_action (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    let m := n * N + n - 1
    let Pn := ((krawtchoukP m a) ^ n).mapMatrixModule (Fin n)
    let e := krawtchoukBlockE n N
    let Φ := krawtchoukBlockPhi n N a ha0 haπ
    let A := krawtchoukA n N a
    let B := krawtchoukB n N a
    IsMatSelfAdjoint (n := n) Pn ∧
    (∀ j : Fin (N + 1), Pn (Φ j) = krawtchoukAlpha n N j • Φ j) ∧
    IsMatTridiagonalFin Pn e A B ∧
    (∀ k : Fin (N + 1), B k = (B k)ᴴ) ∧
    (∀ k : Fin (N + 1), 1 ≤ k.1 →
      (∀ r c : Fin n, c.1 < r.1 → A k r c = 0) ∧
      (∀ r : Fin n, A k r r = ∏ i ∈ Finset.range n,
        (Real.sin a * krawtchoukRhoMinus m (n * k.1 + r.1 - i) : ℂ)) ∧
      IsUnit (A k)) := by
  intro m Pn e Φ A B
  let hcast := krawtchoukDim_succ n N
  let ketFin : Module.Basis (Fin (n * (N + 1))) ℂ (KrawtchoukSpace (n * N + n - 1)) :=
    (krawtchoukKet (n * N + n - 1)).toBasis.reindex (finCongr hcast)
  let phiFin : Module.Basis (Fin (n * (N + 1))) ℂ (KrawtchoukSpace (n * N + n - 1)) :=
    (krawtchoukPhiBasis (n * N + n - 1) a ha0 haπ).reindex (finCongr hcast)
  have hket_orth : Orthonormal ℂ ketFin := by
    rw [orthonormal_iff_ite]; intro i j
    simp only [ketFin, Module.Basis.coe_reindex, OrthonormalBasis.coe_toBasis, Function.comp_apply,
      krawtchoukKet_inner_ket, (finCongr hcast).symm.injective.eq_iff]
  let aCoeff : ℕ → ℂ := fun s ↦ ((Real.sin a * krawtchoukRhoMinus (n * N + n - 1) s : ℝ) : ℂ)
  let bCoeff : ℕ → ℝ := fun s ↦ Real.cos a * krawtchoukLambda (n * N + n - 1) s
  have ha_pos : ∀ k, 1 ≤ k → k < n * (N + 1) → aCoeff k ≠ 0 := fun k hk1 hkn ↦ by
    have hk_le : k ≤ n * N + n - 1 := by have := krawtchoukDim_succ n N; omega
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi ha0 haπ).ne'
      (krawtchoukRhoMinus_pos hk1 hk_le).ne')
  have hP : ∀ s : Fin (n * (N + 1)),
      krawtchoukP (n * N + n - 1) a (ketFin s) =
        (if hs1 : s.1 + 1 < n * (N + 1) then
          star (aCoeff (s.1 + 1)) • ketFin ⟨s.1 + 1, hs1⟩ else 0) +
        (bCoeff s.1 : ℂ) • ketFin s +
        (if hs0 : 0 < s.1 then aCoeff s.1 • ketFin ⟨s.1 - 1, by omega⟩ else 0) := fun s ↦ by
    have hket : ∀ (r : ℕ) (hr : r < n * (N + 1)),
        ketFin ⟨r, hr⟩ = krawtchoukKet (n * N + n - 1) ⟨r, by have := hcast; omega⟩ :=
      fun r hr ↦ by
        simp only [ketFin, Module.Basis.coe_reindex, OrthonormalBasis.coe_toBasis,
          Function.comp_apply]
        rfl
    have hs_eq : ketFin s = krawtchoukKet (n * N + n - 1) ⟨s.1, by have := hcast; omega⟩ :=
      hket s.1 s.2
    rw [hs_eq, krawtchoukP_ket]
    dsimp only
    congr 1
    · congr 1
      · split_ifs with hs1 hs1'
        · rw [hket (s.1 + 1) hs1']
          simp only [aCoeff, RCLike.star_def, ← Complex.ofReal_mul, Complex.conj_ofReal,
            krawtchoukRhoPlus_eq_rhoMinus_succ]
        · exfalso; omega
        · exfalso; omega
        · rfl
      · simp only [bCoeff, Complex.ofReal_mul]
    · split_ifs with hs0
      · rw [hket (s.1 - 1) (by omega)]; simp only [aCoeff, Complex.ofReal_mul]
      · rfl
  let μ : Fin (n * (N + 1)) → ℂ := fun j ↦ (((n * N + n - 1 : ℕ) : ℂ) - 2 * (j.1 : ℂ))
  have hφ : ∀ j, krawtchoukP (n * N + n - 1) a (phiFin j) = μ j • phiFin j := fun j ↦ by
    simpa [phiFin, μ] using krawtchoukP_phi (n * N + n - 1) a ha0 haπ ((finCongr hcast).symm j)
  obtain ⟨h1, h2, h3, h4, h5⟩ := action_pow_on_block_bases_fin ketFin hket_orth
    (krawtchoukP (n * N + n - 1) a) (krawtchoukP_isSymmetric (n * N + n - 1) a)
    aCoeff bCoeff ha_pos hP phiFin μ hφ
  have he_eq : complexBasisToModuleBasis (ketFin.reindex
      (finProdFinEquiv.trans (finCongr (mul_comm (N + 1) n))).symm) = e := by
    ext k i; simp [ketFin, e, krawtchoukBlockE, krawtchoukBlockIndexEquiv, Equiv.trans_assoc]
  have hΦ_eq : complexBasisToModuleBasis (phiFin.reindex
      (finProdFinEquiv.trans (finCongr (mul_comm (N + 1) n))).symm) = Φ := by
    ext j i; simp [phiFin, Φ, krawtchoukBlockPhi, krawtchoukBlockIndexEquiv, Equiv.trans_assoc]
  rw [he_eq] at h3 h4 h5; rw [hΦ_eq] at h2
  have hα : ∀ j : Fin (N + 1),
      Matrix.diagonal (fun i ↦
        μ ((finProdFinEquiv.trans (finCongr (mul_comm (N + 1) n))) (j, i)) ^ n) =
        krawtchoukAlpha n N j := fun j ↦ by
    ext r c; by_cases hrc : r = c
    · subst hrc
      have hidx : ((finProdFinEquiv.trans (finCongr (mul_comm (N + 1) n))) (j, r)).1 =
          n * j.1 + r.1 := by simp [finProdFinEquiv, mul_comm n j.1, add_comm]
      simp only [Matrix.diagonal_apply, ↓reduceIte, krawtchoukAlpha, μ]
      rw [hidx]
    · simp [krawtchoukAlpha, hrc]
  refine ⟨h1, fun j ↦ ?_, h3, h4, fun k hk ↦ ?_⟩
  · simpa only [hα] using h2 j
  · dsimp only [A, m]
    simpa only [krawtchoukA, e, aCoeff, Complex.ofReal_mul] using h5 k hk

private lemma orthonormal_basis_repr_inner {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u : Module.Basis (Fin d) ℂ V) (hu : Orthonormal ℂ u) (x : V) :
    x = ∑ t : Fin d, ⟪u t, x⟫_ℂ • u t := by
  have hx := u.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hx
  have hc : ∀ t, u.repr x t = ⟪u t, x⟫_ℂ := fun t ↦ by
    symm; rw [← hx, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp hu, mul_ite, mul_one, mul_zero]; simp
  conv_lhs => rw [← hx]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hc t]

private lemma inner_pow_eq_of_basis_eq {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : Module.Basis (Fin d) ℂ V) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (S T : V →ₗ[ℂ] V) (hST : ∀ r s, ⟪v r, T (v s)⟫_ℂ = ⟪u r, S (u s)⟫_ℂ) (m : ℕ) :
    ∀ r s, ⟪v r, (T ^ m) (v s)⟫_ℂ = ⟪u r, (S ^ m) (u s)⟫_ℂ := by
  induction m with
  | zero => intro r s; simp [orthonormal_iff_ite.mp hv r s, orthonormal_iff_ite.mp hu r s]
  | succ m ih =>
    intro r s
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    conv_lhs => rw [orthonormal_basis_repr_inner v hv ((T ^ m) (v s)), map_sum]
    conv_rhs => rw [orthonormal_basis_repr_inner u hu ((S ^ m) (u s)), map_sum]
    simp only [LinearMap.map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [ih t s, hST r t]

/-- Action of `H^n` on `(e_k)` and `(Φ_j)` (`line 709`, `lines 744–746`):
`H^n` is self-adjoint, acts diagonally on `(e_k)` with `Λ_k = diag(λ_{nk}^n, …, λ_{nk+n-1}^n)`,
and acts tridiagonally on `(Φ_j)` with coefficients `(-1)^n • A_j` and `(-1)^n • B_j`. -/
theorem krawtchoukHn_action (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    let m := n * N + n - 1
    let Hn := ((krawtchoukH m) ^ n).mapMatrixModule (Fin n)
    let e := krawtchoukBlockE n N
    let Φ := krawtchoukBlockPhi n N a ha0 haπ
    let C : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (-1 : ℂ) ^ n • krawtchoukA n N a k
    let D : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (-1 : ℂ) ^ n • krawtchoukB n N a k
    IsMatSelfAdjoint (n := n) Hn ∧
    (∀ k : Fin (N + 1), Hn (e k) = krawtchoukLambdaMat n N k • e k) ∧
    IsMatTridiagonalFin Hn Φ C D := by
  intro m Hn e Φ C D
  have hHnsym : ((krawtchoukH m) ^ n).IsSymmetric := by
    have hpow : ∀ r : ℕ, ((krawtchoukH m) ^ r).IsSymmetric := fun r ↦ by
      induction r with | zero => intro _ _; simp | succ r ih =>
        intro x y
        conv_lhs => rw [pow_succ, mul_apply_eq_comp]
        conv_rhs => rw [pow_succ', mul_apply_eq_comp]
        rw [ih, krawtchoukH_isSymmetric m]
    exact hpow n
  have hHnSelf := (isMatSelfAdjoint_mapMatrixModule_iff (n := n) ((krawtchoukH m) ^ n)).mpr hHnsym
  have hHe : ∀ k : Fin (N + 1), Hn (e k) = krawtchoukLambdaMat n N k • e k := fun k ↦ by
    have hpow : ∀ r : ℕ, ∀ s : Fin (n * N + n - 1 + 1),
        ((krawtchoukH (n * N + n - 1)) ^ r) (krawtchoukKet (n * N + n - 1) s) =
          (krawtchoukLambda (n * N + n - 1) s.1 : ℂ) ^ r • krawtchoukKet (n * N + n - 1) s :=
      fun r s ↦ by
        induction r with | zero => simp | succ r ih =>
          rw [pow_succ, mul_apply_eq_comp, krawtchoukH_ket, map_smul, ih, smul_smul, pow_succ']
    funext i
    simp only [Hn, m, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
      Function.comp_apply, e, krawtchoukBlockE_apply, Matrix.Module.smul_apply,
      krawtchoukLambdaMat, Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [← krawtchoukBlockIndexEquiv_val n N k i]
    exact hpow n (krawtchoukBlockIndexEquiv n N (k, i))
  have hST : ∀ r s : Fin (m + 1),
      ⟪krawtchoukPhiBasis m a ha0 haπ r, (-krawtchoukH m) (krawtchoukPhiBasis m a ha0 haπ s)⟫_ℂ =
        ⟪krawtchoukKet m r, krawtchoukP m a (krawtchoukKet m s)⟫_ℂ := fun r s ↦ by
    have hφo := orthonormal_iff_ite.mp (krawtchoukPhi_orthonormal m a ha0 haπ)
    have hko := krawtchoukKet_inner_ket m
    have hterm (P : Prop) [Decidable P] (c₁ c₂ : ℝ) (u : P → Fin (m + 1)) :
        ⟪krawtchoukPhi m a r,
            if h : P then ((c₁ : ℂ) * (c₂ : ℂ)) • krawtchoukPhi m a (u h) else 0⟫_ℂ =
          ⟪krawtchoukKet m r,
            if h : P then ((c₁ : ℂ) * (c₂ : ℂ)) • krawtchoukKet m (u h) else 0⟫_ℂ := by
      split_ifs with h <;> [rw [inner_smul_right, inner_smul_right, hφo, hko]; simp]
    simp only [krawtchoukPhiBasis_apply, LinearMap.neg_apply, krawtchoukH_phi m a ha0 haπ s,
      krawtchoukP_ket m a s, sub_eq_add_neg, neg_add, inner_add_right, neg_neg, inner_smul_right,
      hφo, hko]
    rw [hterm (s.1 + 1 ≤ m) (Real.sin a) (krawtchoukRhoPlus m s.1) (fun _ ↦ ⟨s.1 + 1, by omega⟩),
      hterm (0 < s.1) (Real.sin a) (krawtchoukRhoMinus m s.1) (fun _ ↦ ⟨s.1 - 1, by omega⟩)]
  have hpow_inner := inner_pow_eq_of_basis_eq (krawtchoukKet m).toBasis
    (krawtchoukPhiBasis m a ha0 haπ) (krawtchoukKet_orthonormal m)
    (by rw [orthonormal_iff_ite]; intro i j; simpa using
      orthonormal_iff_ite.mp (krawtchoukPhi_orthonormal m a ha0 haπ) i j)
    (krawtchoukP m a) (-krawtchoukH m) hST n
  have hpow_neg : (-krawtchoukH m) ^ n = (-1 : ℂ) ^ n • (krawtchoukH m) ^ n := by
    rw [show (-krawtchoukH m : KrawtchoukSpace m →ₗ[ℂ] KrawtchoukSpace m) =
      (-1 : ℂ) • krawtchoukH m from by ext x; simp, smul_pow]
  have hmat_eq : ∀ k l : Fin (N + 1), matInner (n := n) (Hn (Φ k)) (Φ l) =
      (-1 : ℂ) ^ n • matInner (n := n)
        (((krawtchoukP m a ^ n).mapMatrixModule (Fin n)) (e k)) (e l) := fun k l ↦ by
    ext r c; rw [matInner_fun_apply, Matrix.smul_apply, matInner_fun_apply, smul_eq_mul]
    have hL := hpow_inner (krawtchoukBlockIndexEquiv n N (l, c))
      (krawtchoukBlockIndexEquiv n N (k, r))
    rw [hpow_neg, LinearMap.smul_apply, inner_smul_right] at hL
    have hL' := congrArg ((-1 : ℂ) ^ n * ·) hL.symm
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hL'
    dsimp only [m] at hL'
    simpa [Hn, Φ, e, m, LinearMap.mapMatrixModule_apply, mul_comm] using hL'.symm
  have hΦ_orth := krawtchoukBlockPhi_orthonormal n N a ha0 haπ
  have he_orth := krawtchoukBlockE_orthonormal n N
  have hP_trid := (krawtchoukPn_action n N a ha0 haπ).2.2.1
  have hΦ_repr (x : Fin n → KrawtchoukSpace m) :
      x = ∑ l : Fin (N + 1), matInner (n := n) x (Φ l) • Φ l := by
    have hx := Φ.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hx
    have hc : ∀ l, Φ.repr x l = matInner (n := n) x (Φ l) := fun l ↦ by
      symm; rw [← hx, matInner_sum_left]
      simp_rw [smul_matInner, (isMatOrthonormal_iff (n := n) Φ).mp hΦ_orth, mul_ite, mul_one,
        mul_zero]; simp
    conv_lhs => rw [← hx]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hc l]
  refine ⟨hHnSelf, hHe, fun k ↦ ?_⟩
  let rhs : Fin n → KrawtchoukSpace m :=
    (if hk : k.1 + 1 ≤ N then (C ⟨k.1 + 1, by omega⟩)ᴴ • Φ ⟨k.1 + 1, by omega⟩ else 0) +
      D k • Φ k + (if hk0 : 0 < k.1 then C k • Φ ⟨k.1 - 1, by omega⟩ else 0)
  change Hn (Φ k) = rhs
  rw [hΦ_repr (Hn (Φ k)), hΦ_repr rhs]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (· • Φ l) ?_
  rw [hmat_eq k l, hP_trid k]; dsimp only [e]
  have heΦ (u v : Fin (N + 1)) : matInner (n := n) (Φ u) (Φ v) =
      matInner (n := n) (krawtchoukBlockE n N u) (krawtchoukBlockE n N v) := by
    rw [(isMatOrthonormal_iff (n := n) Φ).mp hΦ_orth u v,
      (isMatOrthonormal_iff (n := n) (krawtchoukBlockE n N)).mp he_orth u v]
  have hCh (r : Fin (N + 1)) : (C r)ᴴ = (-1 : ℂ) ^ n • (krawtchoukA n N a r)ᴴ := by
    simp [C, conjTranspose_smul]
  simp only [rhs, add_matInner, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · split_ifs with hk <;> [simp only [smul_matInner, hCh, heΦ, smul_mul_assoc]; simp]
  · simp only [D, smul_matInner, heΦ, smul_mul_assoc]
  · split_ifs with hk0 <;> [simp only [C, smul_matInner, heΦ, smul_mul_assoc]; simp]

private noncomputable def krawtchoukRowPoly (m : ℕ) (a : ℝ) (i : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (i + 1),
    Polynomial.C (((Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) i))⁻¹ *
      ((-1 : ℝ) ^ r * (i.choose r : ℝ)) /
      ((m.choose r : ℝ) * (krawtchoukPParam a) ^ r * (Nat.factorial r : ℝ)) : ℝ) : ℂ) *
      descPochhammer ℂ r

private lemma krawtchoukRowPoly_eval_nat (m : ℕ) (a : ℝ) (i x : ℕ) (hi : i ≤ m) :
    (krawtchoukRowPoly m a i).eval (x : ℂ) = (krawtchoukKNormalized m a i x : ℂ) := by
  have hev : ∀ k : ℕ, (descPochhammer ℂ k).eval (x : ℂ) =
      Complex.ofReal ((descPochhammer ℝ k).eval (x : ℝ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast, ih,
        descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
      simp [Complex.ofReal_sub, Complex.ofReal_mul]
  rw [krawtchoukRowPoly, eval_finsetSum, krawtchoukKNormalized, scalarKrawtchoukPoly_eq_sum _ hi,
    Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div ℝ x r, hev]
  have hrf : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  push_cast; field_simp

private lemma krawtchoukRowPoly_natDegree_le (m : ℕ) (a : ℝ) (i : ℕ) :
    (krawtchoukRowPoly m a i).natDegree ≤ i := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [krawtchoukRowPoly, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun r hr ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Polynomial.natDegree_C_mul_le _ _).trans_lt ?_)
  simpa [descPochhammer_natDegree] using
    Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hN

private lemma krawtchoukRowPoly_coeff_self (m : ℕ) (a : ℝ) (i : ℕ) :
    (krawtchoukRowPoly m a i).coeff i =
      (((Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) i))⁻¹ * ((-1 : ℝ) ^ i) /
        ((m.choose i : ℝ) * (krawtchoukPParam a) ^ i * (Nat.factorial i : ℝ)) : ℝ) : ℂ) := by
  rw [krawtchoukRowPoly, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
  · have hdesc : (descPochhammer ℂ i).coeff i = 1 := by
      simpa [descPochhammer_natDegree] using (monic_descPochhammer ℂ i).coeff_natDegree
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hdesc, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one]
  · intro r hr hri
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt
      (by simpa [descPochhammer_natDegree] using
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hri))
  · intro hi; exact absurd (Finset.mem_range.mpr (lt_add_one i)) hi

private lemma vandermonde_range_det (n : ℕ) :
    (Matrix.vandermonde fun ℓ : Fin n ↦ (ℓ.1 : ℂ)).det =
      ∏ k ∈ Finset.range n, (Nat.factorial k : ℂ) := by
  cases n with
  | zero => simp
  | succ n =>
    simpa [← Nat.prod_range_succ_factorial] using
      Matrix.det_vandermonde_id_eq_superFactorial (R := ℂ) n

private lemma krawtchoukRowPoly_coeff_self_ne_zero {m i : ℕ} {a : ℝ} (ha0 : 0 < a)
    (haπ : a < Real.pi) (hi : i ≤ m) :
    (krawtchoukRowPoly m a i).coeff i ≠ 0 := by
  rw [krawtchoukRowPoly_coeff_self]
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr (krawtchoukNorm_pos hp0 hp1 hi)))
      (pow_ne_zero i (by norm_num)))
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')
      (pow_ne_zero i hp0.ne')) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))))

private lemma krawtchoukRowPoly_natDegree {m i : ℕ} {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (hi : i ≤ m) : (krawtchoukRowPoly m a i).natDegree = i :=
  le_antisymm (krawtchoukRowPoly_natDegree_le m a i)
    (Polynomial.le_natDegree_of_ne_zero (krawtchoukRowPoly_coeff_self_ne_zero ha0 haπ hi))

private lemma krawtchoukAlternantL_eq_alternantL_poly (n N : ℕ) (a : ℝ) (j : ℕ) :
    krawtchoukAlternantL n N a j =
      alternantL n (fun i s ↦ (krawtchoukRowPoly (n * N + n - 1) a i).eval (s : ℂ)) j := by
  ext i ℓ
  have him : i.1 ≤ n * N + n - 1 := by
    have hle : n ≤ n * N + n := Nat.le_add_left n (n * N)
    have := i.2
    omega
  rw [krawtchoukAlternantL_apply, alternantL_apply]
  exact (krawtchoukRowPoly_eval_nat _ a i.1 (n * j + ℓ.1) him).symm

/-- Determinant of the alternant matrix `krawtchoukAlternantL n N a j` for `0 < a < π`
(Proposition `\ref{prop:L-R}`, `lines 569–571, 714–719`): `det L(j) = p_n * ∏_{k < n} k!` where
`p_n` is the product of the leading coefficients of the normalized Krawtchouk row polynomials
(`h_i^{-1/2} K_i`). -/
theorem krawtchoukAlternantL_det (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : ℕ) :
    let m := n * N + n - 1
    let pn : ℂ := ∏ i : Fin n,
      (((Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) i.1))⁻¹ * ((-1 : ℝ) ^ i.1) /
        ((m.choose i.1 : ℝ) * (krawtchoukPParam a) ^ i.1 * (Nat.factorial i.1 : ℝ)) : ℝ) : ℂ)
    (krawtchoukAlternantL n N a j).det = pn * ∏ k ∈ Finset.range n, (Nat.factorial k : ℂ) := by
  intro m pn
  have hm : ∀ i < n, i ≤ m := fun i hi ↦ by
    have := krawtchoukDim_succ n N
    nlinarith
  have hdeg : ∀ i < n, (krawtchoukRowPoly m a i).natDegree = i :=
    fun i hi ↦ krawtchoukRowPoly_natDegree ha0 haπ (hm i hi)
  rw [krawtchoukAlternantL_eq_alternantL_poly,
    alternantL_det_of_poly (krawtchoukRowPoly m a) hdeg (fun s ↦ (s : ℂ)) j]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.leadingCoeff, hdeg i.1 i.2, krawtchoukRowPoly_coeff_self]
  · have hv : (fun ℓ : Fin n ↦ ((n * j + ℓ.1 : ℕ) : ℂ)) =
        fun ℓ : Fin n ↦ (ℓ.1 : ℂ) + ((n * j : ℕ) : ℂ) := by
      ext ℓ; push_cast; ring
    rw [hv, Matrix.det_vandermonde_add, vandermonde_range_det]

/-- Invertibility of `krawtchoukAlternantL n N a j` for all `j` when `0 < a < π`
(Proposition `\ref{prop:L-R}`, `lines 569–571, 714–719, 732`). -/
theorem krawtchoukAlternantL_isUnit (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (j : ℕ) : IsUnit (krawtchoukAlternantL n N a j) := by
  let m := n * N + n - 1
  have hm : ∀ i < n, i ≤ m := fun i hi ↦ by
    have := krawtchoukDim_succ n N
    nlinarith
  have hdeg : ∀ i < n, (krawtchoukRowPoly m a i).natDegree = i :=
    fun i hi ↦ krawtchoukRowPoly_natDegree ha0 haπ (hm i hi)
  have hlead : ∀ i < n, (krawtchoukRowPoly m a i).leadingCoeff ≠ 0 := fun i hi ↦ by
    rw [Polynomial.leadingCoeff, hdeg i hi]
    exact krawtchoukRowPoly_coeff_self_ne_zero ha0 haπ (hm i hi)
  rw [krawtchoukAlternantL_eq_alternantL_poly]
  exact alternantL_isUnit_of_poly (krawtchoukRowPoly m a) hdeg hlead (fun s ↦ (s : ℂ)) j
    fun r s hrs heq ↦ hrs (Fin.ext (Nat.add_left_cancel (Nat.cast_injective heq)))

/-- Alternant factorization `(e_0, Φ_j) = L(j) diag(√w_{nj}, …, √w_{nj + n - 1})`,
weight factorization `W(j) = L(j) D(j) L(j)^ᴴ`, `Π_k = R_k(j) L(j)⁻¹`, and invertibility of
`(e_0, Φ_j)` (`lines 710–732`). -/
theorem krawtchoukAlternant_factorization (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) :
    let m := n * N + n - 1
    let p := krawtchoukPParam a
    let e := krawtchoukBlockE n N
    let Φ := krawtchoukBlockPhi n N a ha0 haπ
    (∀ j : Fin (N + 1), matInner (n := n) (e 0) (Φ j) =
      krawtchoukAlternantL n N a j.1 *
        Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (krawtchoukWeight m p (n * j.1 + ℓ.1)) : ℂ)) ∧
    (∀ j : Fin (N + 1), IsUnit (matInner (n := n) (e 0) (Φ j))) ∧
    (∀ j : Fin (N + 1), krawtchoukWeightMat n N a ha0 haπ j =
      krawtchoukAlternantL n N a j.1 * krawtchoukDiagW n N a j.1 *
        (krawtchoukAlternantL n N a j.1)ᴴ) ∧
    (∀ k j : Fin (N + 1),
      matInner (n := n) (e k) (Φ j) * Ring.inverse (matInner (n := n) (e 0) (Φ j)) =
        krawtchoukAlternantR n N a k.1 j.1 * Ring.inverse (krawtchoukAlternantL n N a j.1)) := by
  intro m p e Φ
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hw : ∀ s, 0 ≤ krawtchoukWeight m p s := fun s ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le s))
      (pow_nonneg (sub_nonneg.mpr hp1.le) _)
  have hinner : ∀ k j : Fin (N + 1), ∀ i ℓ : Fin n,
      ⟪Φ j ℓ, e k i⟫_ℂ = (krawtchoukKNormalized m a (n * k.1 + i.1) (n * j.1 + ℓ.1) : ℂ) *
        (Real.sqrt (krawtchoukWeight m p (n * j.1 + ℓ.1)) : ℂ) := fun k j i ℓ ↦ by
    have hconj : ⟪Φ j ℓ, e k i⟫_ℂ = starRingEnd ℂ ⟪e k i, Φ j ℓ⟫_ℂ := (inner_conj_symm _ _).symm
    have hval := krawtchoukKet_inner_krawtchoukPhi_sqrt m a
      (krawtchoukBlockIndexEquiv n N (k, i)) (krawtchoukBlockIndexEquiv n N (j, ℓ))
    rw [hconj, krawtchoukBlockE_apply, krawtchoukBlockPhi_apply, hval, Complex.conj_ofReal]
    simp only [krawtchoukKNormalized, p, krawtchoukBlockIndexEquiv_val, ← Complex.ofReal_mul]
    congr 1; ring
  obtain ⟨hf1, hf2, hf3⟩ := alternant_factorization_fin e Φ
    (fun r s ↦ (krawtchoukKNormalized m a r s : ℂ)) (krawtchoukWeight m p) hw hinner
  have h0eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
  rw [h0eq] at hf1 hf2 hf3
  have hwpos (j : Fin (N + 1)) (ℓ : Fin n) : 0 < krawtchoukWeight m p (n * j.1 + ℓ.1) :=
    krawtchoukWeight_pos hp0 hp1 (by
      have hlt : n * j.1 + ℓ.1 < n * (N + 1) := by nlinarith [j.2, ℓ.2]
      have := krawtchoukDim_succ n N; omega)
  have hunit (j : Fin (N + 1)) : IsUnit (matInner (n := n) (e 0) (Φ j)) := by
    rw [hf1 j]
    refine (krawtchoukAlternantL_isUnit n N a ha0 haπ j.1).mul ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hwpos j ℓ)))
  exact ⟨hf1, hunit, hf2, fun k j ↦ hf3 k j (krawtchoukAlternantL_isUnit n N a ha0 haπ j.1)
    (hwpos j)⟩

end KrawtchoukNxN

/-! ### 2. $n \times n$ Krawtchouk MVOPs and Difference Equation (`lines 733–746`) -/

section KrawtchoukNxNMVOP

/-- Exact degree `k` and invertible leading coefficient of `krawtchoukMVOP n N a k` for `k ≤ N`
(`line 737`). -/
theorem krawtchoukMVOP_natDegree_and_leadingCoeff (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) {k : ℕ} (hk : k ≤ N) :
    (krawtchoukMVOP n N a k).natDegree = k ∧ IsUnit (krawtchoukMVOP n N a k).leadingCoeff := by
  refine mvopPoly_natDegree_and_leadingCoeff _ _ k fun m hm1 hmN ↦ ?_
  have hm : m ≤ N := hmN.trans hk
  simp only [hm, ↓reduceDIte]
  exact ((krawtchoukPn_action n N a ha0 haπ).2.2.2.2 ⟨m, Nat.lt_succ_of_le hm⟩ hm1).2.2

/-- Transition relation, polynomial uniqueness, and orthogonality `\eqref{eq:orth-krawtchouk-nxn}`
for `krawtchoukMVOP n N a`. -/
theorem krawtchoukMVOP_orthogonality (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) :
    let ANat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun k ↦ if hk : k ≤ N then krawtchoukA n N a ⟨k, Nat.lt_succ_of_le hk⟩ else 1
    let BNat : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun k ↦ if hk : k ≤ N then krawtchoukB n N a ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    (∀ k : Fin (N + 1), (hk : k.1 < N) →
      C (krawtchoukA n N a ⟨k.1 + 1, by omega⟩)ᴴ * krawtchoukMVOP n N a (k.1 + 1) +
        C (krawtchoukB n N a k) * krawtchoukMVOP n N a k.1 +
        (if 0 < k.1 then C (krawtchoukA n N a k) * krawtchoukMVOP n N a (k.1 - 1) else 0) =
        krawtchoukMVOP n N a k.1 * X) ∧
    (∀ Q : ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ), Q 0 = 1 →
      (∀ k, k < N → C (ANat (k + 1))ᴴ * Q (k + 1) + C (BNat k) * Q k +
        (if 0 < k then C (ANat k) * Q (k - 1) else 0) = Q k * X) →
      ∀ k ≤ N, Q k = krawtchoukMVOP n N a k) ∧
    (∀ k j : Fin (N + 1),
      (krawtchoukMVOP n N a k.1).eval (krawtchoukTheta n N a ha0 haπ j) =
        krawtchoukAlternantR n N a k.1 j.1 * Ring.inverse (krawtchoukAlternantL n N a j.1)) ∧
    (∀ k l : Fin (N + 1),
      (∑ j : Fin (N + 1),
        (krawtchoukMVOP n N a k.1).eval (krawtchoukTheta n N a ha0 haπ j) *
          krawtchoukWeightMat n N a ha0 haπ j *
          ((krawtchoukMVOP n N a l.1).eval (krawtchoukTheta n N a ha0 haπ j))ᴴ) =
        if k = l then 1 else 0) := by
  intro ANat BNat
  obtain ⟨hPnSelf, hHeig, htrid, _, hA⟩ := krawtchoukPn_action n N a ha0 haπ
  obtain ⟨_, h0unit, _, hR⟩ := krawtchoukAlternant_factorization n N a ha0 haπ
  let hAunit (k : Fin (N + 1)) (hk : 1 ≤ k.1) := (hA k hk).2.2
  have hA_Nat (m) (hm1 : 1 ≤ m) (hmN : m ≤ N) : IsUnit (ANat m) := by
    simp only [ANat, hmN, ↓reduceDIte]; exact hAunit ⟨m, by omega⟩ hm1
  refine ⟨fun k hk ↦ ?_, fun Q hQ0 hQrec k hk ↦ ?_, fun k j ↦ ?_, fun k l ↦ ?_⟩
  · simpa [ANat, BNat, show k.1 ≤ N by omega, show k.1 + 1 ≤ N by omega, krawtchoukMVOP] using
      mvopPoly_recurrence ANat BNat k.1 (hA_Nat (k.1 + 1) (by omega) hk)
  · exact mvopPoly_unique ANat BNat Q N hA_Nat hQ0 hQrec k hk
  · have hmul := congrArg (· * Ring.inverse (matInner (n := n)
      (krawtchoukBlockE n N 0) (krawtchoukBlockPhi n N a ha0 haπ j)))
      (matInner_eq_mvopPoly_eval_fin hPnSelf htrid hAunit (hHeig j) (h0unit j) k)
    rw [mul_assoc, Ring.mul_inverse_cancel _ (h0unit j), mul_one, hR k j] at hmul
    simpa [krawtchoukMVOP, krawtchoukTheta] using hmul.symm
  · exact mvopPoly_orthogonality_fin (krawtchoukBlockE n N) (krawtchoukBlockPhi n N a ha0 haπ)
      (krawtchoukBlockE_orthonormal n N) (krawtchoukBlockPhi_orthonormal n N a ha0 haπ)
      hPnSelf htrid hAunit hHeig h0unit k l

/-- Repaired difference equation (`lines 744–746`): dividing `(H^n e_k, Φ_j) = (e_k, H^n Φ_j)` on
the right by `(e_0, Φ_j)` conjugates `((-1)^n • A_{j+1}, (-1)^n • B_j, ((-1)^n • A_j)^ᴴ)` by
`(e_0, Φ_r)` and `(e_0, Φ_j)⁻¹`. -/
theorem krawtchoukMVOP_diff_eq (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (k j : Fin (N + 1)) :
    let e := krawtchoukBlockE n N
    let Φ := krawtchoukBlockPhi n N a ha0 haπ
    let P_k : Fin (N + 1) → Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ :=
      fun r s ↦ (krawtchoukMVOP n N a r.1).eval (krawtchoukTheta n N a ha0 haπ s)
    let C : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun r ↦ (-1 : ℂ) ^ n • krawtchoukA n N a r
    let D : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun r ↦ (-1 : ℂ) ^ n • krawtchoukB n N a r
    krawtchoukLambdaMat n N k * P_k k j =
      (if hj : j.1 + 1 ≤ N then
        P_k k ⟨j.1 + 1, by omega⟩ *
          (matInner (n := n) (e 0) (Φ ⟨j.1 + 1, by omega⟩) * C ⟨j.1 + 1, by omega⟩ *
            Ring.inverse (matInner (n := n) (e 0) (Φ j)))
      else 0) +
      P_k k j * (matInner (n := n) (e 0) (Φ j) * D j *
        Ring.inverse (matInner (n := n) (e 0) (Φ j))) +
      (if hj0 : 0 < j.1 then
        P_k k ⟨j.1 - 1, by omega⟩ *
          (matInner (n := n) (e 0) (Φ ⟨j.1 - 1, by omega⟩) * (C j)ᴴ *
            Ring.inverse (matInner (n := n) (e 0) (Φ j)))
      else 0) := by
  intro e Φ P_k C D
  obtain ⟨hHnSelf, hHeig, htrid⟩ := krawtchoukHn_action n N a ha0 haπ
  obtain ⟨hPnSelf, hPeig, hPtrid, _, hA⟩ := krawtchoukPn_action n N a ha0 haπ
  obtain ⟨_, h0unit, _, _⟩ := krawtchoukAlternant_factorization n N a ha0 haπ
  have hAunit : ∀ r : Fin (N + 1), 1 ≤ r.1 → IsUnit (krawtchoukA n N a r) :=
    fun r hr ↦ (hA r hr).2.2
  have hfactor : ∀ r s : Fin (N + 1),
      matInner (n := n) (e r) (Φ s) = P_k r s * matInner (n := n) (e 0) (Φ s) := fun r s ↦ by
    simpa [P_k, krawtchoukMVOP, krawtchoukTheta] using
      matInner_eq_mvopPoly_eval_fin hPnSelf hPtrid hAunit (hPeig s) (h0unit s) r
  exact mvopPoly_diff_eq_fin hHnSelf e Φ (krawtchoukBlockPhi_orthonormal n N a ha0 haπ)
    hHeig htrid P_k hfactor k j (h0unit j)

/-- Statement note (1a, `line 745`): the printed difference equation writes un-inverted
`(e_0, Φ_j)` on the right instead of `(e_0, Φ_j)⁻¹`, failing already at `n = 2, N = 1, a = π/2,
k = 0, j = 0`. -/
theorem krawtchoukDiffEq_paper_uninverted_counterexample :
    let a := Real.pi / 2
    let ha0 : 0 < a := Real.pi_div_two_pos
    let haπ : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
    let e := krawtchoukBlockE 2 1
    let Φ := krawtchoukBlockPhi 2 1 a ha0 haπ
    let M0 := fun j : Fin 2 ↦ matInner (n := 2) (e 0) (Φ j)
    let P_0 := fun j : Fin 2 ↦ (krawtchoukMVOP 2 1 a 0).eval (krawtchoukTheta 2 1 a ha0 haπ j)
    krawtchoukLambdaMat 2 1 0 * P_0 0 ≠
      P_0 1 * (M0 1 * krawtchoukA 2 1 a 1 * M0 0) +
        P_0 0 * (M0 0 * krawtchoukB 2 1 a 0 * M0 0) := by
  intro a ha0 haπ e Φ M0 P_0 heq
  have hp : ∀ j, P_0 j = 1 := fun j ↦ by simp [P_0, krawtchoukMVOP]
  have hdiff := krawtchoukMVOP_diff_eq 2 1 a ha0 haπ 0 0
  dsimp only at hdiff
  simp only [Fin.val_zero, zero_add, le_refl, ↓reduceDIte, lt_self_iff_false, add_zero,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_smul] at hdiff
  change krawtchoukLambdaMat 2 1 0 * P_0 0 =
    P_0 1 * (M0 1 * krawtchoukA 2 1 a 1 * Ring.inverse (M0 0)) +
      P_0 0 * (M0 0 * krawtchoukB 2 1 a 0 * Ring.inverse (M0 0)) at hdiff
  rw [hp 0, hp 1, mul_one, one_mul, one_mul] at hdiff heq
  have hUnit := (krawtchoukAlternant_factorization 2 1 a ha0 haπ).2.1 0
  have hfact := congrArg (· * M0 0) hdiff
  rw [add_mul, mul_assoc (M0 1 * _), mul_assoc (M0 0 * _),
    Ring.inverse_mul_cancel _ hUnit, mul_one, mul_one] at hfact
  have hsq : krawtchoukLambdaMat 2 1 0 * (M0 0 * M0 0) = krawtchoukLambdaMat 2 1 0 := by
    rw [← mul_assoc, hfact, add_mul, ← heq]
  have h00_lhs := congr_fun (congr_fun hsq 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two,
    show krawtchoukLambdaMat 2 1 0 0 0 = 9 by simp [krawtchoukLambdaMat]; norm_num,
    show krawtchoukLambdaMat 2 1 0 0 1 = 0 by simp [krawtchoukLambdaMat], zero_mul, add_zero]
    at h00_lhs
  have hMsq_one : (M0 0 * M0 0) 0 0 = 1 :=
    mul_left_cancel₀ (by norm_num : (9 : ℂ) ≠ 0) (by simpa using h00_lhs)
  have hp_half : krawtchoukPParam a = 1 / 2 := by
    simp [krawtchoukPParam_def, a, Real.cos_pi_div_two]
  have hm_entry (r s : Fin 2) : M0 0 r s = ((scalarKrawtchoukPoly r.1 s.1 (1 / 2) 3 *
      (Real.sqrt (krawtchoukNorm 3 (1 / 2) r.1))⁻¹ *
      Real.sqrt (krawtchoukWeight 3 (1 / 2) s.1) : ℝ) : ℂ) := by
    have hin := krawtchoukKet_inner_krawtchoukPhi_sqrt 3 a
      (krawtchoukBlockIndexEquiv 2 1 (0, r)) (krawtchoukBlockIndexEquiv 2 1 (0, s))
    dsimp only [M0]
    rw [matInner_fun_apply, krawtchoukBlockE_apply, krawtchoukBlockPhi_apply,
      ← inner_conj_symm, hin, Complex.conj_ofReal, hp_half]; simp
  have hm00 : M0 0 0 0 = (Real.sqrt (1 / 8) : ℂ) := by
    rw [hm_entry 0 0, Fin.val_zero, scalarKrawtchoukPoly_zero, krawtchoukNorm_def,
      krawtchoukWeight_def]; norm_num
  have hm01 : M0 0 0 1 = (Real.sqrt (3 / 8) : ℂ) := by
    rw [hm_entry 0 1, Fin.val_zero, Fin.val_one, scalarKrawtchoukPoly_zero, krawtchoukNorm_def,
      krawtchoukWeight_def]; norm_num
  have hm10 : M0 0 1 0 = (Real.sqrt 3 * Real.sqrt (1 / 8) : ℂ) := by
    rw [hm_entry 1 0, Fin.val_one, Fin.val_zero, scalarKrawtchoukPoly_one (by decide),
      krawtchoukNorm_def, krawtchoukWeight_def]; norm_num
  rw [Matrix.mul_apply, Fin.sum_univ_two, hm00, hm01, hm10] at hMsq_one
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add] at hMsq_one
  have hreal := Complex.ofReal_injective hMsq_one
  rw [show Real.sqrt (3 / 8) = Real.sqrt 3 * Real.sqrt (1 / 8) from by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), show (3 : ℝ) * (1 / 8) = 3 / 8 by norm_num]]
    at hreal
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8),
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Statement note (1b, `line 745`): even with `(e_0, Φ_j)⁻¹` restored, the printed difference
equation omits the `(-1)^n` factor on `(A_{j+1}, B_j, A_j^ᴴ)` arising from `H |φ_j⟩`, failing
for odd `n` (e.g. `n = 1, N = 1, a = π/2, k = 0, j = 0`). -/
theorem krawtchoukDiffEq_paper_sign_counterexample :
    let a := Real.pi / 2
    let ha0 : 0 < a := Real.pi_div_two_pos
    let haπ : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
    let e := krawtchoukBlockE 1 1
    let Φ := krawtchoukBlockPhi 1 1 a ha0 haπ
    let M0 := fun j : Fin 2 ↦ matInner (n := 1) (e 0) (Φ j)
    let P_0 := fun j : Fin 2 ↦ (krawtchoukMVOP 1 1 a 0).eval (krawtchoukTheta 1 1 a ha0 haπ j)
    krawtchoukLambdaMat 1 1 0 * P_0 0 ≠
      P_0 1 * (M0 1 * krawtchoukA 1 1 a 1 * Ring.inverse (M0 0)) +
        P_0 0 * (M0 0 * krawtchoukB 1 1 a 0 * Ring.inverse (M0 0)) := by
  intro a ha0 haπ e Φ M0 P_0 heq
  have hp : ∀ j, P_0 j = 1 := fun j ↦ by simp [P_0, krawtchoukMVOP]
  have hdiff := krawtchoukMVOP_diff_eq 1 1 a ha0 haπ 0 0
  dsimp only at hdiff
  simp only [Fin.val_zero, zero_add, le_refl, ↓reduceDIte, lt_self_iff_false, add_zero, pow_one,
    neg_one_smul] at hdiff
  change krawtchoukLambdaMat 1 1 0 * P_0 0 =
    P_0 1 * (M0 1 * -krawtchoukA 1 1 a 1 * Ring.inverse (M0 0)) +
      P_0 0 * (M0 0 * -krawtchoukB 1 1 a 0 * Ring.inverse (M0 0)) at hdiff
  rw [hp 0, hp 1, mul_one, one_mul, one_mul] at hdiff heq
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← heq] at hdiff
  have h00 := congr_fun (congr_fun hdiff 0) 0
  simp [krawtchoukLambdaMat] at h00; norm_num at h00

end KrawtchoukNxNMVOP

end Papers.arxiv_2510_25948
