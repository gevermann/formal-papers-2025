module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.CylinderAndSkinDepth
public import PaperLib.LinearAlgebra.Matrix.Hartley
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two-Dimensional Bloch–Fourier Unitary Equivalence on the Discrete Torus

This module formalizes the two-dimensional Discrete Fourier Transform (DFT) matrix `fourier2DMat`
as the Kronecker product `(Matrix.nodeDFTMatrix Lx ⊗ₖ Matrix.nodeDFTMatrix Ly) ⊗ₖ 1` and proves the
exact unitary equivalence between real-space tight-binding Hamiltonians under double periodic
boundary conditions (`chernRealSpacePBC`, `qshRealSpacePBC`, `stackedQshRealSpacePBC`) on an
$L_x \times L_y$ discrete torus and direct sums of momentum-space Bloch Hamiltonians
(`chernBlochHam`, `qshBlochHam`, `stackedQshBlochHam`) over the discrete Brillouin zone
$(k_x, k_y) = (2\pi n_x / L_x, 2\pi n_y / L_y)$ under standard Lean axioms.

## Main declarations

1. **Unitary 2D Discrete Fourier Transform**:
   - `fourier2DMat`, `fourier2DMat_def`, `fourier2DMat_apply`, `fourier2DMat_mem_unitaryGroup`,
     `fourier2DMat_mul_conjTranspose`, `fourier2DMat_conjTranspose_mul`.
2. **Bloch–Fourier block-diagonalization on `Fin Lx × Fin Ly`**:
   - `fourier2DMat_conjTranspose_mul_chernRealSpacePBC`.
   - `fourier2DMat_conjTranspose_mul_qshRealSpacePBC`.
   - `fourier2DMat_conjTranspose_mul_stackedQshRealSpacePBC`.
3. **Exact characteristic polynomial factorization and torus-to-Bloch spectral equivalence**:
   - `chernRealSpacePBC_charpoly`, `chernRealSpacePBC_charpoly_isRoot_iff`.
   - `qshRealSpacePBC_charpoly`, `qshRealSpacePBC_charpoly_isRoot_iff`.
   - `stackedQshRealSpacePBC_charpoly`, `stackedQshRealSpacePBC_charpoly_isRoot_iff`.
   - `stackedQshRealSpacePBC_eigenvalues_real_iff_bloch`,
     `stackedQshRealSpacePBC_eigenvalues_real_of_bloch`.

## Source correspondence

* `arxiv_v3.tex`:
  * Eqs. (1) & (3) (lines 169–176, 194–201) and Fig. 1(a2, b2, c2, c3): exact unitary equivalence
    between double-PBC lattice spectra on $L_x \times L_y$ tori and momentum-space Bloch spectra at
    discrete crystal momenta $\mathbf{k} = (2\pi n_x / L_x, 2\pi n_y / L_y)$.
  * Supplemental Material Section S1 (lines 977–1156): bridges the Bloch-sector reality analysis
    of `stackedQshBlochHam` to spectral reality of `stackedQshRealSpacePBC`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Kronecker Matrix

/-! ### Section 1: 2D Discrete Fourier Transform Matrix and Unitarity -/

section DiscreteFourierTransform

/-- Unitary 2D Discrete Fourier Transform matrix
$F = (F_{L_x} \otimes F_{L_y}) \otimes \mathbb{1}_d
\in \mathrm{U}\bigl((\mathrm{Fin}\,L_x \times \mathrm{Fin}\,L_y) \times \mathrm{Fin}\,d\bigr)$
with entries
$$F_{((x, y), a), ((n_x, n_y), b)} =
\frac{1}{\sqrt{L_x}\sqrt{L_y}}
\exp\!\left(\frac{2\pi i x n_x}{L_x}\right)
\exp\!\left(\frac{2\pi i y n_y}{L_y}\right) \delta_{a, b}.$$ -/
noncomputable def fourier2DMat (Lx Ly d : ℕ) :
    Matrix ((Fin Lx × Fin Ly) × Fin d) ((Fin Lx × Fin Ly) × Fin d) ℂ :=
  (Matrix.nodeDFTMatrix Lx ⊗ₖ Matrix.nodeDFTMatrix Ly) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Definitional Kronecker-product expansion of `fourier2DMat`. -/
theorem fourier2DMat_def (Lx Ly d : ℕ) :
    fourier2DMat Lx Ly d =
      (Matrix.nodeDFTMatrix Lx ⊗ₖ Matrix.nodeDFTMatrix Ly) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rfl

/-- Entrywise evaluation of `fourier2DMat`. -/
@[simp]
theorem fourier2DMat_apply (Lx Ly d : ℕ)
    (x nx : Fin Lx) (y ny : Fin Ly) (a b : Fin d) :
    fourier2DMat Lx Ly d ((x, y), a) ((nx, ny), b) =
      if a = b then
        ((1 / (Real.sqrt Lx * Real.sqrt Ly) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * (nx.val : ℂ)) / (Lx : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℂ) * (ny.val : ℂ)) / (Ly : ℂ)))
      else 0 := by
  rw [fourier2DMat, Matrix.kronecker_apply, Matrix.kronecker_apply,
    Matrix.nodeDFTMatrix_apply, Matrix.nodeDFTMatrix_apply, Matrix.one_apply]
  by_cases ha : a = b
  · simp only [ha, ↓reduceIte, mul_one, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
      mul_inv_rev]
    ring_nf
  · simp [ha]

/-- Right-orthogonality $F F^\dagger = 1$ of `fourier2DMat`. -/
@[simp]
theorem fourier2DMat_mul_conjTranspose (Lx Ly d : ℕ) :
    fourier2DMat Lx Ly d * (fourier2DMat Lx Ly d)ᴴ = 1 := by
  rw [fourier2DMat_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.nodeDFTMatrix_mul_conjTranspose_self, Matrix.nodeDFTMatrix_mul_conjTranspose_self,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- Left-orthogonality $F^\dagger F = 1$ of `fourier2DMat`. -/
@[simp]
theorem fourier2DMat_conjTranspose_mul (Lx Ly d : ℕ) :
    (fourier2DMat Lx Ly d)ᴴ * fourier2DMat Lx Ly d = 1 := by
  rw [fourier2DMat_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.nodeDFTMatrix_conjTranspose_mul_self, Matrix.nodeDFTMatrix_conjTranspose_mul_self,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- The 2D Discrete Fourier Transform matrix `fourier2DMat Lx Ly d` is unitary. -/
theorem fourier2DMat_mem_unitaryGroup (Lx Ly d : ℕ) :
    fourier2DMat Lx Ly d ∈ Matrix.unitaryGroup ((Fin Lx × Fin Ly) × Fin d) ℂ := by
  rw [fourier2DMat_def]
  exact Matrix.kronecker_mem_unitary
    (Matrix.kronecker_mem_unitary
      (Matrix.nodeDFTMatrix_mem_unitaryGroup Lx)
      (Matrix.nodeDFTMatrix_mem_unitaryGroup Ly))
    (one_mem _)

end DiscreteFourierTransform

/-! ### Section 2: Bloch–Fourier Block-Diagonalization of Torus Hamiltonians -/

section BlochDiagonalization

private lemma fourier2DMat_conj_apply {Lx Ly d : ℕ}
    (M : Matrix ((Fin Lx × Fin Ly) × Fin d) ((Fin Lx × Fin Ly) × Fin d) ℂ)
    (k k' : Fin Lx × Fin Ly) (a b : Fin d) :
    ((fourier2DMat Lx Ly d)ᴴ * M * fourier2DMat Lx Ly d) (k, a) (k', b) =
      ∑ r : Fin Lx × Fin Ly, ∑ r' : Fin Lx × Fin Ly,
        star (fourier2DMat Lx Ly 1 (r, 0) (k, 0)) * M (r, a) (r', b) *
          fourier2DMat Lx Ly 1 (r', 0) (k', 0) := by
  rcases k with ⟨kx, ky⟩; rcases k' with ⟨kx', ky'⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ⟨rx, ry⟩ _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.conjTranspose_apply, fourier2DMat_apply, ↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨rx', ry'⟩ _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp only [fourier2DMat_apply, ↓reduceIte, mul_assoc]
    · intro c' _ hc'
      have hcb : ¬ (c' = b) := fun h ↦ hc' h
      simp [fourier2DMat_apply, hcb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    have hca : ¬ (c = a) := fun h ↦ hc h
    simp [Matrix.conjTranspose_apply, fourier2DMat_apply, hca]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma fourier2D_onsite_sum {Lx Ly : ℕ}
    (k k' : Fin Lx × Fin Ly) (c : ℂ) :
    (∑ r : Fin Lx × Fin Ly, ∑ r' : Fin Lx × Fin Ly,
      star (fourier2DMat Lx Ly 1 (r, 0) (k, 0)) * (if r = r' then c else 0) *
        fourier2DMat Lx Ly 1 (r', 0) (k', 0)) =
      if k = k' then c else 0 := by
  have h1 : ∀ r : Fin Lx × Fin Ly,
      (∑ r' : Fin Lx × Fin Ly,
        star (fourier2DMat Lx Ly 1 (r, 0) (k, 0)) * (if r = r' then c else 0) *
          fourier2DMat Lx Ly 1 (r', 0) (k', 0)) =
      c * (star (fourier2DMat Lx Ly 1 (r, 0) (k, 0)) * fourier2DMat Lx Ly 1 (r, 0) (k', 0)) := by
    intro r
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]; ring
    · intro r' _ hr'
      have hne : ¬ (r = r') := fun h ↦ hr' h.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, ← Finset.mul_sum]
  have horth := congrFun (congrFun (fourier2DMat_conjTranspose_mul Lx Ly 1) (k, 0)) (k', 0)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at horth
  simp only [Fin.sum_univ_one, Matrix.conjTranspose_apply] at horth
  rw [horth]
  by_cases hk : k = k' <;> simp [hk, Matrix.one_apply]

private lemma nodeDFTMatrix_conjTranspose_mul_shift_mul {N : ℕ} [NeZero N] (s : Fin N) :
    (Matrix.nodeDFTMatrix N)ᴴ *
        (Matrix.of fun i j : Fin N ↦ if j = i + s then (1 : ℂ) else 0) *
        Matrix.nodeDFTMatrix N =
      Matrix.diagonal fun n : Fin N ↦
        Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * (s.val : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hunit : (Matrix.nodeDFTMatrix N)ᴴ * Matrix.nodeDFTMatrix N = 1 :=
    Matrix.nodeDFTMatrix_conjTranspose_mul_self N
  ext n m
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow : ∀ i : Fin N,
      ((Matrix.of fun i j : Fin N ↦ if j = i + s then (1 : ℂ) else 0) *
          Matrix.nodeDFTMatrix N) i m =
        Matrix.nodeDFTMatrix N i m *
          Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (s.val : ℂ) / (N : ℂ)) := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single (i + s)]
    · simp only [Matrix.of_apply, ↓reduceIte, one_mul, Matrix.nodeDFTMatrix_apply]
      have hdiv : ((i + s).val : ℂ) =
          (i.val : ℂ) + (s.val : ℂ) - ((i.val + s.val) / N : ℕ) * (N : ℂ) := by
        have hnat : (i + s).val + ((i.val + s.val) / N) * N = i.val + s.val := by
          simpa [Fin.val_add, mul_comm, add_comm] using Nat.div_add_mod (i.val + s.val) N
        have hcast : ((i + s).val : ℂ) + (((i.val + s.val) / N : ℕ) : ℂ) * (N : ℂ) =
            (i.val : ℂ) + (s.val : ℂ) := by exact_mod_cast hnat
        linear_combination hcast
      have hexp_per : Complex.exp
          (-(((i.val + s.val) / N * m.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
        have h1 : Complex.exp
            (((-((i.val + s.val) / N * m.val : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_int_mul_two_pi_mul_I _
        simpa only [Int.cast_neg, Int.cast_natCast] using h1
      have harg :
          2 * Real.pi * Complex.I * ((i + s).val : ℂ) * (m.val : ℂ) / (N : ℂ) =
            2 * Real.pi * Complex.I * (i.val : ℂ) * (m.val : ℂ) / (N : ℂ) +
              2 * Real.pi * Complex.I * (m.val : ℂ) * (s.val : ℂ) / (N : ℂ) +
              (-(((i.val + s.val) / N * m.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [hdiv, Nat.cast_mul]; field_simp [hN]; ring
      rw [harg, Complex.exp_add, Complex.exp_add, hexp_per, mul_one]
      ring
    · intro j _ hj
      simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow, ← mul_assoc, ← Finset.sum_mul]
  have hu := congrFun (congrFun hunit n) m
  rw [Matrix.mul_apply, Matrix.one_apply] at hu
  rw [hu]
  by_cases hnm : n = m <;> simp [hnm]

private lemma fourier2D_conj_hop {Lx Ly d : ℕ} [NeZero Lx] [NeZero Ly]
    (M : Matrix (Fin d) (Fin d) ℂ) (sx : Fin Lx) (sy : Fin Ly) :
    (fourier2DMat Lx Ly d)ᴴ *
        (Matrix.of fun (p p' : (Fin Lx × Fin Ly) × Fin d) ↦
          if p'.1 = (p.1.1 + sx, p.1.2 + sy) then M p.2 p'.2 else 0) *
        fourier2DMat Lx Ly d =
      (Matrix.diagonal fun k : Fin Lx × Fin Ly ↦
        Complex.exp (2 * Real.pi * Complex.I * (k.1.val : ℂ) * (sx.val : ℂ) / (Lx : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k.2.val : ℂ) * (sy.val : ℂ) / (Ly : ℂ))) ⊗ₖ
        M := by
  have hhop :
      (Matrix.of fun (p p' : (Fin Lx × Fin Ly) × Fin d) ↦
        if p'.1 = (p.1.1 + sx, p.1.2 + sy) then M p.2 p'.2 else 0) =
      ((Matrix.of fun i j : Fin Lx ↦ if j = i + sx then (1 : ℂ) else 0) ⊗ₖ
        (Matrix.of fun i j : Fin Ly ↦ if j = i + sy then (1 : ℂ) else 0)) ⊗ₖ M := by
    ext ⟨⟨x, y⟩, a⟩ ⟨⟨x', y'⟩, b⟩
    simp only [Matrix.of_apply, Matrix.kronecker_apply, Prod.ext_iff]
    by_cases hx : x' = x + sx <;> by_cases hy : y' = y + sy <;> simp [hx, hy]
  rw [hhop, fourier2DMat_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one,
    nodeDFTMatrix_conjTranspose_mul_shift_mul sx,
    nodeDFTMatrix_conjTranspose_mul_shift_mul sy,
    Matrix.diagonal_kronecker_diagonal]

private lemma exp_two_pi_I_one_div_eq_cos_add_sin {N : ℕ} [NeZero N] (n : Fin N) :
    Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * ((1 : Fin N).val : ℂ) / (N : ℂ)) =
      ((Real.cos (2 * Real.pi * n.val / N) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (2 * Real.pi * n.val / N) : ℝ) : ℂ) := by
  by_cases hN : N = 1
  · subst hN
    simp
  · have hN2 : 1 < N := by have := NeZero.pos N; omega
    have h1 : (1 : Fin N).val = 1 := by simp [Nat.mod_eq_of_lt hN2]
    have harg : 2 * Real.pi * Complex.I * (n.val : ℂ) * ((1 : Fin N).val : ℂ) / (N : ℂ) =
        ((2 * Real.pi * n.val / N : ℝ) : ℂ) * Complex.I := by
      rw [h1]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

private lemma exp_two_pi_I_neg_one_div_eq_cos_sub_sin {N : ℕ} [NeZero N] (n : Fin N) :
    Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * ((-1 : Fin N).val : ℂ) / (N : ℂ)) =
      ((Real.cos (2 * Real.pi * n.val / N) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (2 * Real.pi * n.val / N) : ℝ) : ℂ) := by
  by_cases hN : N = 1
  · subst hN
    simp
  · have hN2 : 1 < N := by have := NeZero.pos N; omega
    have h1 : (1 : Fin N).val = 1 := by simp [Nat.mod_eq_of_lt hN2]
    have hm1 : (-1 : Fin N).val = N - 1 := by
      rw [Fin.val_neg, h1]; simp [hN]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have harg : 2 * Real.pi * Complex.I * (n.val : ℂ) * ((-1 : Fin N).val : ℂ) / (N : ℂ) =
        (n.val : ℂ) * (2 * Real.pi * Complex.I) +
          ((-(2 * Real.pi * n.val / N) : ℝ) : ℂ) * Complex.I := by
      rw [hm1, Nat.cast_sub (NeZero.pos N)]
      push_cast
      field_simp [hN_ne]
      ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring

private lemma chernBloch_hop_combination (kx ky m γ : ℝ) :
    chernOnsiteBlock m γ +
      (((Real.cos kx : ℝ) : ℂ) + Complex.I * ((Real.sin kx : ℝ) : ℂ)) • chernHopPlusX +
      (((Real.cos kx : ℝ) : ℂ) - Complex.I * ((Real.sin kx : ℝ) : ℂ)) • chernHopMinusX +
      (((Real.cos ky : ℝ) : ℂ) + Complex.I * ((Real.sin ky : ℝ) : ℂ)) • chernHopPlusY +
      (((Real.cos ky : ℝ) : ℂ) - Complex.I * ((Real.sin ky : ℝ) : ℂ)) • chernHopMinusY =
    chernBlochHam kx ky m γ := by
  ext s s'
  fin_cases s <;> fin_cases s' <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring_nf <;>
    simp [Complex.I_sq]

/-- **2D Bloch–Fourier Unitary Equivalence for `chernRealSpacePBC`**:
Conjugating `chernRealSpacePBC Lx Ly m γ` by `fourier2DMat Lx Ly 2` block-diagonalizes it into
$\bigoplus_{(n_x, n_y)} H_{\mathrm{Ch}}\!\left(\frac{2\pi n_x}{L_x}, \frac{2\pi n_y}{L_y},
m, \gamma\right)$. -/
theorem fourier2DMat_conjTranspose_mul_chernRealSpacePBC (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m γ : ℝ) :
    (fourier2DMat Lx Ly 2)ᴴ * chernRealSpacePBC Lx Ly m γ * fourier2DMat Lx Ly 2 =
      Matrix.of fun ((nx, ny), a) ((nx', ny'), b) ↦
        if (nx, ny) = (nx', ny') then
          chernBlochHam (2 * Real.pi * nx.val / Lx) (2 * Real.pi * ny.val / Ly) m γ a b
        else 0 := by
  let hop := fun (sx : Fin Lx) (sy : Fin Ly) (M : Matrix (Fin 2) (Fin 2) ℂ) ↦
    Matrix.of fun (p p' : (Fin Lx × Fin Ly) × Fin 2) ↦
      if p'.1 = (p.1.1 + sx, p.1.2 + sy) then M p.2 p'.2 else 0
  have hsplit : chernRealSpacePBC Lx Ly m γ =
      hop 0 0 (chernOnsiteBlock m γ) + hop 1 0 chernHopPlusX + hop (-1) 0 chernHopMinusX +
        hop 0 1 chernHopPlusY + hop 0 (-1) chernHopMinusY := by
    ext ⟨⟨x, y⟩, s⟩ ⟨⟨x', y'⟩, s'⟩
    simp [chernRealSpacePBC_apply, hop, sub_eq_add_neg]
  rw [hsplit]
  simp only [Matrix.mul_add, Matrix.add_mul, hop]
  rw [fourier2D_conj_hop (chernOnsiteBlock m γ) 0 0,
    fourier2D_conj_hop chernHopPlusX 1 0,
    fourier2D_conj_hop chernHopMinusX (-1) 0,
    fourier2D_conj_hop chernHopPlusY 0 1,
    fourier2D_conj_hop chernHopMinusY 0 (-1)]
  ext ⟨⟨nx, ny⟩, a⟩ ⟨⟨nx', ny'⟩, b⟩
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, one_mul]
  by_cases hn : (nx, ny) = (nx', ny')
  · simp only [hn, ↓reduceIte, exp_two_pi_I_one_div_eq_cos_add_sin,
      exp_two_pi_I_neg_one_div_eq_cos_sub_sin]
    have hcomb := congrFun (congrFun (chernBloch_hop_combination
      (2 * Real.pi * nx.val / Lx) (2 * Real.pi * ny.val / Ly) m γ) a) b
    simpa using hcomb
  · simp [hn]

/-- **2D Bloch–Fourier Unitary Equivalence for `qshRealSpacePBC`**:
Conjugating `qshRealSpacePBC Lx Ly m₁ m₂ γ μ` by `fourier2DMat Lx Ly 4` block-diagonalizes it into
$\bigoplus_{(n_x, n_y)} H_{\mathrm{QSH}}\!\left(\frac{2\pi n_x}{L_x}, \frac{2\pi n_y}{L_y},
m_1, m_2, \gamma, \mu\right)$. -/
theorem fourier2DMat_conjTranspose_mul_qshRealSpacePBC (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ γ μ : ℝ) :
    (fourier2DMat Lx Ly 4)ᴴ * qshRealSpacePBC Lx Ly m₁ m₂ γ μ * fourier2DMat Lx Ly 4 =
      Matrix.of fun ((nx, ny), a) ((nx', ny'), b) ↦
        if (nx, ny) = (nx', ny') then
          qshBlochHam (2 * Real.pi * nx.val / Lx) (2 * Real.pi * ny.val / Ly) m₁ m₂ γ μ a b
        else 0 := by
  ext ⟨k, a⟩ ⟨k', b⟩
  rw [fourier2DMat_conj_apply]
  by_cases h0 : qshLayerIdx a = 0 ∧ qshLayerIdx b = 0
  · obtain ⟨ha, hb⟩ := h0
    have hblk := congrFun (congrFun
      (fourier2DMat_conjTranspose_mul_chernRealSpacePBC Lx Ly m₁ γ)
      (k, qshSpinIdx a)) (k', qshSpinIdx b)
    rw [fourier2DMat_conj_apply] at hblk
    simp only [qshRealSpacePBC_def, qshBilayerHam_apply, ha, hb, and_self, ↓reduceIte]
    rw [hblk]
    rcases k with ⟨nx, ny⟩; rcases k' with ⟨nx', ny'⟩
    by_cases hn : (nx, ny) = (nx', ny') <;> simp [hn, qshBlochHam_apply, ha, hb]
  · by_cases h1 : qshLayerIdx a = 1 ∧ qshLayerIdx b = 1
    · obtain ⟨ha, hb⟩ := h1
      have hblk := congrFun (congrFun
        (fourier2DMat_conjTranspose_mul_chernRealSpacePBC Lx Ly (-m₂) (-γ))
        (k, qshSpinIdx a)) (k', qshSpinIdx b)
      rw [fourier2DMat_conj_apply] at hblk
      simp only [qshRealSpacePBC_def, qshBilayerHam_apply, ha, hb, one_ne_zero, and_self,
        ↓reduceIte]
      rw [hblk]
      rcases k with ⟨nx, ny⟩; rcases k' with ⟨nx', ny'⟩
      by_cases hn : (nx, ny) = (nx', ny') <;> simp [hn, qshBlochHam_apply, ha, hb]
    · have hne : qshLayerIdx a ≠ qshLayerIdx b := by
        rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
          rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb <;> simp_all
      let c : ℂ := if qshSpinIdx a = qshSpinIdx b then (μ : ℂ) else 0
      have hentry : ∀ r r' : Fin Lx × Fin Ly,
          qshRealSpacePBC Lx Ly m₁ m₂ γ μ (r, a) (r', b) = if r = r' then c else 0 := by
        intro r r'
        by_cases hrr : r = r' <;> by_cases hss : qshSpinIdx a = qshSpinIdx b <;>
          simp [qshRealSpacePBC_def, qshBilayerHam_apply, h0, h1, hne, hrr, hss, c]
      simp_rw [hentry]
      rw [fourier2D_onsite_sum]
      rcases k with ⟨nx, ny⟩; rcases k' with ⟨nx', ny'⟩
      by_cases hn : (nx, ny) = (nx', ny') <;> simp [hn, qshBlochHam_apply, h0, h1, hne, c]

/-- **2D Bloch–Fourier Unitary Equivalence for `stackedQshRealSpacePBC`**:
Conjugating `stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν` by `fourier2DMat Lx Ly 8`
block-diagonalizes the full $8 L_x L_y \times 8 L_x L_y$ double-PBC lattice Hamiltonian into
$\bigoplus_{(n_x, n_y)} H_{\mathrm{stacked-QSH}}\!\left(\frac{2\pi n_x}{L_x},
\frac{2\pi n_y}{L_y}, m_1, m_2, m_3, m_4, \gamma_1, \gamma_2, \mu, \nu\right)$. -/
theorem fourier2DMat_conjTranspose_mul_stackedQshRealSpacePBC (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    (fourier2DMat Lx Ly 8)ᴴ * stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *
        fourier2DMat Lx Ly 8 =
      Matrix.of fun ((nx, ny), a) ((nx', ny'), b) ↦
        if (nx, ny) = (nx', ny') then
          stackedQshBlochHam (2 * Real.pi * nx.val / Lx) (2 * Real.pi * ny.val / Ly)
            m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν a b
        else 0 := by
  ext ⟨k, a⟩ ⟨k', b⟩
  rw [fourier2DMat_conj_apply]
  by_cases h0 : stackCopyIdx a = 0 ∧ stackCopyIdx b = 0
  · obtain ⟨ha, hb⟩ := h0
    have hblk := congrFun (congrFun
      (fourier2DMat_conjTranspose_mul_qshRealSpacePBC Lx Ly m₁ m₂ γ₁ μ)
      (k, stackQshIdx a)) (k', stackQshIdx b)
    rw [fourier2DMat_conj_apply] at hblk
    simp only [stackedQshRealSpacePBC_def, stackedQshHam_apply, ha, hb, and_self, ↓reduceIte]
    rw [hblk]
    rcases k with ⟨nx, ny⟩; rcases k' with ⟨nx', ny'⟩
    by_cases hn : (nx, ny) = (nx', ny') <;> simp [hn, stackedQshBlochHam_apply, ha, hb]
  · by_cases h1 : stackCopyIdx a = 1 ∧ stackCopyIdx b = 1
    · obtain ⟨ha, hb⟩ := h1
      have hblk := congrFun (congrFun
        (fourier2DMat_conjTranspose_mul_qshRealSpacePBC Lx Ly m₃ m₄ γ₂ μ)
        (k, stackQshIdx a)) (k', stackQshIdx b)
      rw [fourier2DMat_conj_apply] at hblk
      simp only [stackedQshRealSpacePBC_def, stackedQshHam_apply, ha, hb, one_ne_zero, and_self,
        ↓reduceIte]
      rw [hblk]
      rcases k with ⟨nx, ny⟩; rcases k' with ⟨nx', ny'⟩
      by_cases hn : (nx, ny) = (nx', ny') <;> simp [hn, stackedQshBlochHam_apply, ha, hb]
    · have hne : stackCopyIdx a ≠ stackCopyIdx b := by
        rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
          rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb <;> simp_all
      let c : ℂ :=
        if stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then (ν : ℂ) else 0
      have hentry : ∀ r r' : Fin Lx × Fin Ly,
          stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν (r, a) (r', b) =
            if r = r' then c else 0 := by
        intro r r'
        by_cases hrr : r = r' <;> by_cases hcc : stackChernIdx a = stackChernIdx b <;>
          by_cases hss : stackSpinIdx a = stackSpinIdx b <;>
          simp [stackedQshRealSpacePBC_def, stackedQshHam_apply, h0, h1, hne, hrr, hcc, hss, c]
      simp_rw [hentry]
      rw [fourier2D_onsite_sum]
      rcases k with ⟨nx, ny⟩; rcases k' with ⟨nx', ny'⟩
      by_cases hn : (nx, ny) = (nx', ny') <;> simp [hn, stackedQshBlochHam_apply, h0, h1, hne, c]

end BlochDiagonalization

/-! ### Section 3: Characteristic Polynomial Factorization and Spectral Equivalence -/

section SpectralFactorization

private lemma charpoly_blockDiagonal_fin {N d : ℕ} (B : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.of fun (p p' : Fin N × Fin d) ↦ if p.1 = p'.1 then B p.1 p.2 p'.2 else 0).charpoly =
      ∏ k : Fin N, (B k).charpoly := by
  let M : Matrix (Fin d × Fin N) (Fin d × Fin N) (Polynomial ℂ) :=
    Matrix.blockDiagonal (fun k ↦ (B k).charmatrix)
  have hreidx :
      (Matrix.of fun (p p' : Fin N × Fin d) ↦
        if p.1 = p'.1 then B p.1 p.2 p'.2 else (0 : ℂ)).charmatrix =
        Matrix.reindex (Equiv.prodComm (Fin d) (Fin N)) (Equiv.prodComm (Fin d) (Fin N)) M := by
    ext ⟨k, a⟩ ⟨k', b⟩
    by_cases hk : k = k'
    · subst hk
      by_cases ha : a = b <;> simp [M, Matrix.charmatrix, Matrix.blockDiagonal_apply, ha]
    · have hk' : ¬ ((k, a) = (k', b)) := fun h ↦ hk (Prod.ext_iff.mp h).1
      simp [M, Matrix.charmatrix, Matrix.blockDiagonal_apply, hk, hk']
  rw [Matrix.charpoly, hreidx, Matrix.det_reindex_self,
    (Matrix.blockTriangular_blockDiagonal _).det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : { i : Fin d × Fin N // Prod.snd i = k } ≃ Fin d :=
    { toFun := fun i ↦ i.1.1
      invFun := fun a ↦ ⟨(a, k), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hk'⟩ ↦ by subst hk'; rfl
      right_inv := fun _ ↦ rfl }
  have hsub : M.toSquareBlock Prod.snd k = Matrix.reindex e.symm e.symm (B k).charmatrix := by
    ext ⟨⟨a, k₁⟩, hk₁⟩ ⟨⟨b, k₂⟩, hk₂⟩
    dsimp at hk₁ hk₂; subst hk₁ hk₂
    simp [M, e, Matrix.toSquareBlock_def, Matrix.blockDiagonal_apply]
  rw [hsub, Matrix.det_reindex_self, Matrix.charpoly]

private lemma charpoly_blockDiagonal_swap {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} (B : α → Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.of fun (p p' : α × Fin d) ↦ if p.1 = p'.1 then B p.1 p.2 p'.2 else 0).charpoly =
      ∏ k : α, (B k).charpoly := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let ep : α × Fin d ≃ Fin (Fintype.card α) × Fin d := Equiv.prodCongr eα (Equiv.refl (Fin d))
  have hreidx :
      Matrix.reindex ep ep
        (Matrix.of fun (p p' : α × Fin d) ↦ if p.1 = p'.1 then B p.1 p.2 p'.2 else (0 : ℂ)) =
        Matrix.of fun (p p' : Fin (Fintype.card α) × Fin d) ↦
          if p.1 = p'.1 then B (eα.symm p.1) p.2 p'.2 else (0 : ℂ) := by
    ext ⟨i, a⟩ ⟨i', b⟩; simp [ep]
  rw [← Matrix.charpoly_reindex ep, hreidx, charpoly_blockDiagonal_fin (fun i ↦ B (eα.symm i))]
  exact Equiv.prod_comp eα.symm (fun k ↦ (B k).charpoly)

private lemma charpoly_eq_prod_of_fourier2D_conj {Lx Ly d : ℕ}
    (H : Matrix ((Fin Lx × Fin Ly) × Fin d) ((Fin Lx × Fin Ly) × Fin d) ℂ)
    (B : Fin Lx × Fin Ly → Matrix (Fin d) (Fin d) ℂ)
    (hconj : (fourier2DMat Lx Ly d)ᴴ * H * fourier2DMat Lx Ly d =
      Matrix.of fun ((nx, ny), a) ((nx', ny'), b) ↦
        if (nx, ny) = (nx', ny') then B (nx, ny) a b else 0) :
    H.charpoly = ∏ p : Fin Lx × Fin Ly, (B p).charpoly := by
  let u : (Matrix ((Fin Lx × Fin Ly) × Fin d) ((Fin Lx × Fin Ly) × Fin d) ℂ)ˣ :=
    ⟨fourier2DMat Lx Ly d, (fourier2DMat Lx Ly d)ᴴ,
      fourier2DMat_mul_conjTranspose Lx Ly d, fourier2DMat_conjTranspose_mul Lx Ly d⟩
  have hsim :
      (↑u⁻¹ : Matrix ((Fin Lx × Fin Ly) × Fin d) ((Fin Lx × Fin Ly) × Fin d) ℂ) * H *
        (↑u : Matrix ((Fin Lx × Fin Ly) × Fin d) ((Fin Lx × Fin Ly) × Fin d) ℂ) =
      Matrix.of fun (p p' : (Fin Lx × Fin Ly) × Fin d) ↦
        if p.1 = p'.1 then B p.1 p.2 p'.2 else 0 :=
    hconj.trans (by ext ⟨⟨nx, ny⟩, a⟩ ⟨⟨nx', ny'⟩, b⟩; rfl)
  rw [show H.charpoly = (Matrix.of fun (p p' : (Fin Lx × Fin Ly) × Fin d) ↦
      if p.1 = p'.1 then B p.1 p.2 p'.2 else (0 : ℂ)).charpoly by
    rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]]
  exact charpoly_blockDiagonal_swap B

private lemma exists_eigenvector_iff_isRoot_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (E : ℂ) :
    (∃ v ≠ 0, M *ᵥ v = E • v) ↔ M.charpoly.IsRoot E := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv, heig⟩ ↦ ⟨v, hv, by simp [Matrix.sub_mulVec, Matrix.scalar_apply, heig]⟩, ?_⟩
  rintro ⟨v, hv, hsub⟩
  have h0 : E • v - M *ᵥ v = 0 := by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hsub
  exact ⟨v, hv, (sub_eq_zero.mp h0).symm⟩

/-- Characteristic polynomial factorization of `chernRealSpacePBC` into discrete Bloch sectors. -/
theorem chernRealSpacePBC_charpoly (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (m γ : ℝ) :
    (chernRealSpacePBC Lx Ly m γ).charpoly =
      ∏ p : Fin Lx × Fin Ly,
        (chernBlochHam (2 * Real.pi * p.1.val / Lx) (2 * Real.pi * p.2.val / Ly) m γ).charpoly :=
  charpoly_eq_prod_of_fourier2D_conj _ _
    (fourier2DMat_conjTranspose_mul_chernRealSpacePBC Lx Ly m γ)

/-- Equivalence between characteristic roots of `chernRealSpacePBC` and roots of discrete
`chernBlochHam` sectors. -/
theorem chernRealSpacePBC_charpoly_isRoot_iff (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m γ : ℝ) (E : ℂ) :
    (chernRealSpacePBC Lx Ly m γ).charpoly.IsRoot E ↔
      ∃ p : Fin Lx × Fin Ly,
        (chernBlochHam (2 * Real.pi * p.1.val / Lx) (2 * Real.pi * p.2.val / Ly) m γ).charpoly
          |>.IsRoot E := by
  simp [Polynomial.IsRoot.def, chernRealSpacePBC_charpoly, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]

/-- Characteristic polynomial factorization of `qshRealSpacePBC` into discrete Bloch sectors. -/
theorem qshRealSpacePBC_charpoly (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (m₁ m₂ γ μ : ℝ) :
    (qshRealSpacePBC Lx Ly m₁ m₂ γ μ).charpoly =
      ∏ p : Fin Lx × Fin Ly,
        (qshBlochHam (2 * Real.pi * p.1.val / Lx) (2 * Real.pi * p.2.val / Ly)
          m₁ m₂ γ μ).charpoly :=
  charpoly_eq_prod_of_fourier2D_conj _ _
    (fourier2DMat_conjTranspose_mul_qshRealSpacePBC Lx Ly m₁ m₂ γ μ)

/-- Equivalence between characteristic roots of `qshRealSpacePBC` and roots of discrete
`qshBlochHam` sectors. -/
theorem qshRealSpacePBC_charpoly_isRoot_iff (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ γ μ : ℝ) (E : ℂ) :
    (qshRealSpacePBC Lx Ly m₁ m₂ γ μ).charpoly.IsRoot E ↔
      ∃ p : Fin Lx × Fin Ly,
        (qshBlochHam (2 * Real.pi * p.1.val / Lx) (2 * Real.pi * p.2.val / Ly)
          m₁ m₂ γ μ).charpoly.IsRoot E := by
  simp [Polynomial.IsRoot.def, qshRealSpacePBC_charpoly, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]

/-- **Exact Characteristic Polynomial Factorization on the Discrete Torus**:
The characteristic polynomial of `stackedQshRealSpacePBC` equals the product over all
$(n_x, n_y) \in \mathrm{Fin}\,L_x \times \mathrm{Fin}\,L_y$ of the $8 \times 8$ Bloch
characteristic polynomials `stackedQshBlochHam`. -/
theorem stackedQshRealSpacePBC_charpoly (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    (stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).charpoly =
      ∏ p : Fin Lx × Fin Ly,
        (stackedQshBlochHam (2 * Real.pi * p.1.val / Lx) (2 * Real.pi * p.2.val / Ly)
          m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).charpoly :=
  charpoly_eq_prod_of_fourier2D_conj _ _
    (fourier2DMat_conjTranspose_mul_stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)

/-- Exact equivalence between characteristic roots of `stackedQshRealSpacePBC` and the union of
characteristic roots of `stackedQshBlochHam` over `Fin Lx × Fin Ly`. -/
theorem stackedQshRealSpacePBC_charpoly_isRoot_iff (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (E : ℂ) :
    (stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).charpoly.IsRoot E ↔
      ∃ p : Fin Lx × Fin Ly,
        (stackedQshBlochHam (2 * Real.pi * p.1.val / Lx) (2 * Real.pi * p.2.val / Ly)
          m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).charpoly.IsRoot E := by
  simp [Polynomial.IsRoot.def, stackedQshRealSpacePBC_charpoly, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]

/-- **Torus-to-Bloch Spectral Reality Equivalence**:
Every eigenvalue of `stackedQshRealSpacePBC` is purely real if and only if every discrete Bloch
sector $(n_x, n_y) \in \mathrm{Fin}\,L_x \times \mathrm{Fin}\,L_y$ has purely real characteristic
roots. -/
theorem stackedQshRealSpacePBC_eigenvalues_real_iff_bloch (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    (∀ (v : (Fin Lx × Fin Ly) × Fin 8 → ℂ) (E : ℂ), v ≠ 0 →
      stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ v = E • v → E.im = 0) ↔
    (∀ (nx : Fin Lx) (ny : Fin Ly) (E : ℂ),
      (stackedQshBlochHam (2 * Real.pi * nx.val / Lx) (2 * Real.pi * ny.val / Ly)
        m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).charpoly.IsRoot E → E.im = 0) := by
  constructor
  · intro hTorus nx ny E hRoot
    obtain ⟨v, hv, heig⟩ := (exists_eigenvector_iff_isRoot_charpoly _ E).mpr
      ((stackedQshRealSpacePBC_charpoly_isRoot_iff Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν E).mpr
        ⟨(nx, ny), hRoot⟩)
    exact hTorus v E hv heig
  · intro hBloch v E hv heig
    obtain ⟨⟨nx, ny⟩, hRoot⟩ :=
      (stackedQshRealSpacePBC_charpoly_isRoot_iff Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν E).mp
        ((exists_eigenvector_iff_isRoot_charpoly _ E).mp ⟨v, hv, heig⟩)
    exact hBloch nx ny E hRoot

/-- **Torus-to-Bloch Spectral Reality Theorem**:
If every discrete Bloch momentum $(k_x, k_y) = (2\pi n_x / L_x, 2\pi n_y / L_y)$ has purely real
Bloch eigenvalues, then every eigenvalue of `stackedQshRealSpacePBC` is purely real. -/
theorem stackedQshRealSpacePBC_eigenvalues_real_of_bloch (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ)
    (hBloch : ∀ nx : Fin Lx, ∀ ny : Fin Ly, ∀ E : ℂ,
      (stackedQshBlochHam (2 * Real.pi * nx.val / Lx) (2 * Real.pi * ny.val / Ly)
        m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).charpoly.IsRoot E → E.im = 0)
    {v : (Fin Lx × Fin Ly) × Fin 8 → ℂ} {E : ℂ} (hv : v ≠ 0)
    (heig : stackedQshRealSpacePBC Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ v = E • v) :
    E.im = 0 :=
  (stackedQshRealSpacePBC_eigenvalues_real_iff_bloch Lx Ly m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).mpr hBloch
    v E hv heig

end SpectralFactorization

end Papers.arxiv_2507_17295
