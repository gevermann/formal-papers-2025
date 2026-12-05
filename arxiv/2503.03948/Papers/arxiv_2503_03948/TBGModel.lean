module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Analysis.Matrix.BlockPerturbation
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2503_03948.Defs

/-!
# Four-Band Twisted Bilayer Graphene Lattice Model and Symmetry Properties

This module formalizes the four-band tight-binding model of twisted bilayer graphene (TBG) in
both momentum space and position space from Lee, Wong, Vaidya, Loring, and Cerjan,
*Classification of Fragile Topology Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Primitive lattice vectors $\mathbf{a}_1, \mathbf{a}_2, \mathbf{a}_3$ and intra-layer and
  inter-layer orbital hopping matrices $\hat{t}_1, \hat{t}_2$ (`tbgA1`, `tbgA2`, `tbgA3`,
  `tbgT1Hat`, `tbgT2Hat`): End Matter and Section SII.
* Next-nearest-neighbor structure factor $n(\mathbf{k}, \phi)$ (`tbgStructureFactor`,
  `tbgStructureFactor_add_star`): Eq. (12) and Eq. (S28).
* Momentum-space four-band Bloch Hamiltonian $h(\mathbf{k})$ (`tbgMomentumHamiltonian`),
  Hermiticity, momentum-space $C_2\mathcal{T}$ invariance, exact chiral particle-hole symmetry
  $(\tau_z \otimes \sigma_z) h(\mathbf{k}) (\tau_z \otimes \sigma_z) = -h(\mathbf{k})$, and
  band-spectrum reflection symmetry (`tbgMomentumHamiltonian_isHermitian`,
  `tbgMomentumHamiltonian_c2t_symm`, `tbgMomentumHamiltonian_chiral_anticomm`,
  `tbgMomentumHamiltonian_eigenvalues₀_neg`): Eq. (11), Eq. (S27), End Matter, and Section SII.
* High-symmetry points $\Gamma, M, K, K'$ (`tbgGamma`, `tbgM`, `tbgK`, `tbgKPrime`), exact
  $0.4 t$ bulk spectral gap at $M$ for $\phi = 0$, and twofold Dirac-point degeneracies at $K$
  and $K'$ (`tbgMomentumHamiltonian_at_M_zero_phase`, `tbgMomentumHamiltonian_M_gap`,
  `tbgMomentumHamiltonian_at_K`, `tbgMomentumHamiltonian_K_dirac_degeneracy`,
  `tbgMomentumHamiltonian_KPrime_dirac_degeneracy`): Fig. 1(a), Fig. S1(a)–(b), End Matter, and
  Section SII.
* Finite-lattice position-space TBG Hamiltonian $H$ with bond-dependent next-nearest-neighbor
  hopping phases $\phi_{ij}$ and $C_2\mathcal{T}$-symmetry-preserving disorder
  (`tbgPosC2`, `tbgPosX`, `tbgPosY`, `tbgPosHamiltonian`,
  `tbgPosTriple_isC2TSymmetricTriple`, `tbgPosHamiltonian_bipartite_chiral`, and concrete
  six-site honeycomb plaquette instantiation): Eq. (13), Eq. (S29), Fig. 2(c)–(f), Fig. S4, and
  Fig. S5.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix

public section

/-! ### Primitive honeycomb lattice vectors and orbital hopping matrices -/

/-- First primitive lattice vector $\mathbf{a}_1 = (\sqrt{3}, 1)a / 2$. -/
noncomputable def tbgA1 (a : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt 3 * a / 2, a / 2]

/-- Second primitive lattice vector $\mathbf{a}_2 = (\sqrt{3}, -1)a / 2$. -/
noncomputable def tbgA2 (a : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt 3 * a / 2, -a / 2]

/-- Third primitive difference vector $\mathbf{a}_3 = \mathbf{a}_1 - \mathbf{a}_2$. -/
noncomputable def tbgA3 (a : ℝ) : Fin 2 → ℝ :=
  tbgA1 a - tbgA2 a

theorem tbgA1_def (a : ℝ) : tbgA1 a = ![Real.sqrt 3 * a / 2, a / 2] := by
  unfold tbgA1
  rfl

theorem tbgA2_def (a : ℝ) : tbgA2 a = ![Real.sqrt 3 * a / 2, -a / 2] := by
  unfold tbgA2
  rfl

theorem tbgA3_def (a : ℝ) : tbgA3 a = tbgA1 a - tbgA2 a := by
  unfold tbgA3
  rfl

@[simp]
theorem tbgA1_zero (a : ℝ) : tbgA1 a 0 = Real.sqrt 3 * a / 2 := by
  unfold tbgA1
  rfl

@[simp]
theorem tbgA1_one (a : ℝ) : tbgA1 a 1 = a / 2 := by
  unfold tbgA1
  rfl

@[simp]
theorem tbgA2_zero (a : ℝ) : tbgA2 a 0 = Real.sqrt 3 * a / 2 := by
  unfold tbgA2
  rfl

@[simp]
theorem tbgA2_one (a : ℝ) : tbgA2 a 1 = -a / 2 := by
  unfold tbgA2
  rfl

theorem tbgA3_eq (a : ℝ) : tbgA3 a = ![0, a] := by
  ext i
  fin_cases i
  · simp [tbgA3_def]
  · simp [tbgA3_def]
    ring

@[simp]
theorem tbgA3_zero (a : ℝ) : tbgA3 a 0 = 0 := by
  simp [tbgA3_eq]

@[simp]
theorem tbgA3_one (a : ℝ) : tbgA3 a 1 = a := by
  simp [tbgA3_eq]

/-- Intra-layer orbital hopping matrix $\hat{t}_1 = 0.4 t \mathbf{1} + 0.6 t \tau_z$. -/
noncomputable def tbgT1Hat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((2 / 5 : ℝ) * t : ℝ) : ℂ) • 1 + (((3 / 5 : ℝ) * t : ℝ) : ℂ) • sigmaZ

/-- Inter-layer orbital hopping matrix $\hat{t}_2 = 0.1 t \tau_x$. -/
noncomputable def tbgT2Hat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / 10 : ℝ) * t : ℝ) : ℂ) • sigmaX

theorem tbgT1Hat_def (t : ℝ) :
    tbgT1Hat t = (((2 / 5 : ℝ) * t : ℝ) : ℂ) • 1 + (((3 / 5 : ℝ) * t : ℝ) : ℂ) • sigmaZ := by
  unfold tbgT1Hat
  rfl

theorem tbgT2Hat_def (t : ℝ) :
    tbgT2Hat t = (((1 / 10 : ℝ) * t : ℝ) : ℂ) • sigmaX := by
  unfold tbgT2Hat
  rfl

theorem tbgT1Hat_eq (t : ℝ) :
    tbgT1Hat t = !![(t : ℂ), 0; 0, (((-1 / 5 : ℝ) * t : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tbgT1Hat_def, sigmaZ_eq] <;> ring

theorem tbgT2Hat_eq (t : ℝ) :
    tbgT2Hat t = !![(0 : ℂ), (((1 / 10 : ℝ) * t : ℝ) : ℂ);
      (((1 / 10 : ℝ) * t : ℝ) : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tbgT2Hat_def, sigmaX_eq]

theorem tbgT1Hat_isHermitian (t : ℝ) : (tbgT1Hat t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tbgT1Hat_eq]

theorem tbgT2Hat_isHermitian (t : ℝ) : (tbgT2Hat t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tbgT2Hat_eq]

@[simp]
theorem tbgT1Hat_transpose (t : ℝ) : (tbgT1Hat t)ᵀ = tbgT1Hat t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tbgT1Hat_eq]

@[simp]
theorem tbgT2Hat_transpose (t : ℝ) : (tbgT2Hat t)ᵀ = tbgT2Hat t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tbgT2Hat_eq]

theorem tbgT1Hat_map_star (t : ℝ) : (tbgT1Hat t).map star = tbgT1Hat t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, tbgT1Hat_eq, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, map_zero]

theorem tbgT2Hat_map_star (t : ℝ) : (tbgT2Hat t).map star = tbgT2Hat t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, tbgT2Hat_eq, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, map_zero]

@[simp]
theorem sigmaZ_mul_tbgT1Hat_mul_sigmaZ (t : ℝ) :
    sigmaZ * tbgT1Hat t * sigmaZ = tbgT1Hat t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_eq, tbgT1Hat_eq]

@[simp]
theorem sigmaZ_mul_tbgT2Hat_mul_sigmaZ (t : ℝ) :
    sigmaZ * tbgT2Hat t * sigmaZ = -tbgT2Hat t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_eq, tbgT2Hat_eq]

/-! ### Next-nearest-neighbor structure factor and momentum-space Hamiltonian -/

/-- Next-nearest-neighbor inter-layer structure factor
$n(\mathbf{k}, \phi) = i e^{i\phi}(e^{i\mathbf{k}\cdot\mathbf{a}_1} +
e^{-i\mathbf{k}\cdot\mathbf{a}_2} + e^{i\mathbf{k}\cdot\mathbf{a}_3})$. -/
noncomputable def tbgStructureFactor (a : ℝ) (k : Fin 2 → ℝ) (φ : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (φ : ℂ)) *
    (Complex.exp (Complex.I * ((k ⬝ᵥ tbgA1 a : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((k ⬝ᵥ tbgA2 a : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((k ⬝ᵥ tbgA3 a : ℝ) : ℂ)))

theorem tbgStructureFactor_def (a : ℝ) (k : Fin 2 → ℝ) (φ : ℝ) :
    tbgStructureFactor a k φ =
      Complex.I * Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * ((k ⬝ᵥ tbgA1 a : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((k ⬝ᵥ tbgA2 a : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((k ⬝ᵥ tbgA3 a : ℝ) : ℂ))) := by
  unfold tbgStructureFactor
  rfl

private lemma i_mul_exp_add_star (θ : ℝ) :
    Complex.I * Complex.exp (Complex.I * (θ : ℂ)) +
      star (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) =
      ((-2 * Real.sin θ : ℝ) : ℂ) := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    norm_cast
  rw [hexp]
  apply Complex.ext <;> simp; ring

/-- Real-valued trigonometric expansion of $n(\mathbf{k}, \phi) + n^*(\mathbf{k}, \phi)$. -/
theorem tbgStructureFactor_add_star (a : ℝ) (k : Fin 2 → ℝ) (φ : ℝ) :
    tbgStructureFactor a k φ + star (tbgStructureFactor a k φ) =
      ((-2 * (Real.sin (φ + k ⬝ᵥ tbgA1 a) + Real.sin (φ - k ⬝ᵥ tbgA2 a) +
        Real.sin (φ + k ⬝ᵥ tbgA3 a)) : ℝ) : ℂ) := by
  rw [tbgStructureFactor_def]
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (Complex.I * ((k ⬝ᵥ tbgA1 a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((φ + k ⬝ᵥ tbgA1 a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (-Complex.I * ((k ⬝ᵥ tbgA2 a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((φ - k ⬝ᵥ tbgA2 a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (Complex.I * ((k ⬝ᵥ tbgA3 a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((φ + k ⬝ᵥ tbgA3 a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsplit :
      Complex.I * Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * ((k ⬝ᵥ tbgA1 a : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((k ⬝ᵥ tbgA2 a : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((k ⬝ᵥ tbgA3 a : ℝ) : ℂ))) =
      Complex.I * Complex.exp (Complex.I * ((φ + k ⬝ᵥ tbgA1 a : ℝ) : ℂ)) +
        Complex.I * Complex.exp (Complex.I * ((φ - k ⬝ᵥ tbgA2 a : ℝ) : ℂ)) +
        Complex.I * Complex.exp (Complex.I * ((φ + k ⬝ᵥ tbgA3 a : ℝ) : ℂ)) := by
    calc
      Complex.I * Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * ((k ⬝ᵥ tbgA1 a : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((k ⬝ᵥ tbgA2 a : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((k ⬝ᵥ tbgA3 a : ℝ) : ℂ)))
          = Complex.I * (Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp (Complex.I * ((k ⬝ᵥ tbgA1 a : ℝ) : ℂ))) +
            Complex.I * (Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp (-Complex.I * ((k ⬝ᵥ tbgA2 a : ℝ) : ℂ))) +
            Complex.I * (Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp (Complex.I * ((k ⬝ᵥ tbgA3 a : ℝ) : ℂ))) := by ring
      _ = _ := by rw [h1, h2, h3]
  rw [hsplit, star_add, star_add]
  have hs1 := i_mul_exp_add_star (φ + k ⬝ᵥ tbgA1 a)
  have hs2 := i_mul_exp_add_star (φ - k ⬝ᵥ tbgA2 a)
  have hs3 := i_mul_exp_add_star (φ + k ⬝ᵥ tbgA3 a)
  calc
    (Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA1 a)) +
        Complex.I * Complex.exp (Complex.I * ↑(φ - k ⬝ᵥ tbgA2 a)) +
        Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA3 a))) +
      (star (Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA1 a))) +
        star (Complex.I * Complex.exp (Complex.I * ↑(φ - k ⬝ᵥ tbgA2 a))) +
        star (Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA3 a))))
      = (Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA1 a)) +
          star (Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA1 a)))) +
        (Complex.I * Complex.exp (Complex.I * ↑(φ - k ⬝ᵥ tbgA2 a)) +
          star (Complex.I * Complex.exp (Complex.I * ↑(φ - k ⬝ᵥ tbgA2 a)))) +
        (Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA3 a)) +
          star (Complex.I * Complex.exp (Complex.I * ↑(φ + k ⬝ᵥ tbgA3 a)))) := by ring
    _ = ↑(-2 * Real.sin (φ + k ⬝ᵥ tbgA1 a)) + ↑(-2 * Real.sin (φ - k ⬝ᵥ tbgA2 a)) +
        ↑(-2 * Real.sin (φ + k ⬝ᵥ tbgA3 a)) := by rw [hs1, hs2, hs3]
    _ = _ := by push_cast; ring

/-- Nearest-neighbor $\sigma_x$ sublattice form factor
$1 + 2 \cos(\sqrt{3} k_x a / 2) \cos(k_y a / 2)$. -/
noncomputable def tbgIntraSublatticeX (a : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  1 + 2 * Real.cos (Real.sqrt 3 * k 0 * a / 2) * Real.cos (k 1 * a / 2)

/-- Nearest-neighbor $\sigma_y$ sublattice form factor
$2 \sin(\sqrt{3} k_x a / 2) \cos(k_y a / 2)$. -/
noncomputable def tbgIntraSublatticeY (a : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  2 * Real.sin (Real.sqrt 3 * k 0 * a / 2) * Real.cos (k 1 * a / 2)

theorem tbgIntraSublatticeX_def (a : ℝ) (k : Fin 2 → ℝ) :
    tbgIntraSublatticeX a k =
      1 + 2 * Real.cos (Real.sqrt 3 * k 0 * a / 2) * Real.cos (k 1 * a / 2) := by
  unfold tbgIntraSublatticeX
  rfl

theorem tbgIntraSublatticeY_def (a : ℝ) (k : Fin 2 → ℝ) :
    tbgIntraSublatticeY a k =
      2 * Real.sin (Real.sqrt 3 * k 0 * a / 2) * Real.cos (k 1 * a / 2) := by
  unfold tbgIntraSublatticeY
  rfl

/-- Four-band momentum-space Bloch Hamiltonian $h(\mathbf{k})$ of the twisted bilayer graphene
model on orbital $\otimes$ sublattice space $\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
noncomputable def tbgMomentumHamiltonian (t a φ : ℝ) (k : Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  tbgT1Hat t ⊗ₖ ((tbgIntraSublatticeX a k : ℂ) • sigmaX +
    (tbgIntraSublatticeY a k : ℂ) • sigmaY) +
  tbgT2Hat t ⊗ₖ ((tbgStructureFactor a k φ + star (tbgStructureFactor a k φ)) •
    (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem tbgMomentumHamiltonian_def (t a φ : ℝ) (k : Fin 2 → ℝ) :
    tbgMomentumHamiltonian t a φ k =
      tbgT1Hat t ⊗ₖ ((tbgIntraSublatticeX a k : ℂ) • sigmaX +
        (tbgIntraSublatticeY a k : ℂ) • sigmaY) +
      tbgT2Hat t ⊗ₖ ((tbgStructureFactor a k φ + star (tbgStructureFactor a k φ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold tbgMomentumHamiltonian
  rfl

private lemma isHermitian_kronecker {n m : Type*} {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have ha := congrFun (congrFun hA.eq i₁) j₁
  have hb := congrFun (congrFun hB.eq i₂) j₂
  simp only [Matrix.conjTranspose_apply] at ha hb
  rw [ha, hb, mul_comm]

private lemma isHermitian_real_smul {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
  rw [Matrix.conjTranspose_smul, hA.eq]
  simp

/-- The four-band TBG momentum-space Hamiltonian $h(\mathbf{k})$ is Hermitian for all parameters
$(t, a, \phi)$ and all momenta $\mathbf{k} \in \mathbb{R}^2$. -/
theorem tbgMomentumHamiltonian_isHermitian (t a φ : ℝ) (k : Fin 2 → ℝ) :
    (tbgMomentumHamiltonian t a φ k).IsHermitian := by
  rw [tbgMomentumHamiltonian_def, tbgStructureFactor_add_star]
  refine Matrix.IsHermitian.add ?_ ?_
  · refine isHermitian_kronecker (tbgT1Hat_isHermitian t) ?_
    exact Matrix.IsHermitian.add
      (isHermitian_real_smul sigmaX_isHermitian _)
      (isHermitian_real_smul sigmaY_isHermitian _)
  · exact isHermitian_kronecker (tbgT2Hat_isHermitian t)
      (isHermitian_real_smul Matrix.isHermitian_one _)

private lemma map_star_kronecker {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

private lemma sigmaX_mul_sigmaY_mul_sigmaX : sigmaX * sigmaY * sigmaX = -sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_eq, sigmaY_eq]

private lemma sigmaZ_mul_sigmaY_mul_sigmaZ : sigmaZ * sigmaY * sigmaZ = -sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_eq, sigmaY_eq]

private lemma sigmaZ_mul_sigmaX_mul_sigmaZ : sigmaZ * sigmaX * sigmaZ = -sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_eq, sigmaX_eq]

/-- Momentum-space $C_2\mathcal{T}$ symmetry of the four-band TBG Hamiltonian:
$(\mathbf{1} \otimes \sigma_x) h(\mathbf{k})^* (\mathbf{1} \otimes \sigma_x) = h(\mathbf{k})$
for every $\mathbf{k} \in \mathbb{R}^2$ and every phase $\phi \in \mathbb{R}$. -/
theorem tbgMomentumHamiltonian_c2t_symm (t a φ : ℝ) (k : Fin 2 → ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigmaX) *
      (tbgMomentumHamiltonian t a φ k).map star *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigmaX) =
      tbgMomentumHamiltonian t a φ k := by
  rw [tbgMomentumHamiltonian_def, tbgStructureFactor_add_star]
  have hmap1 :
      (tbgT1Hat t ⊗ₖ ((tbgIntraSublatticeX a k : ℂ) • sigmaX +
        (tbgIntraSublatticeY a k : ℂ) • sigmaY)).map star =
      tbgT1Hat t ⊗ₖ ((tbgIntraSublatticeX a k : ℂ) • sigmaX -
        (tbgIntraSublatticeY a k : ℂ) • sigmaY) := by
    rw [map_star_kronecker, tbgT1Hat_map_star]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaX_eq, sigmaY_eq]; ring
  have hmap2 :
      (tbgT2Hat t ⊗ₖ (((-2 * (Real.sin (φ + k ⬝ᵥ tbgA1 a) + Real.sin (φ - k ⬝ᵥ tbgA2 a) +
        Real.sin (φ + k ⬝ᵥ tbgA3 a)) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).map star =
      tbgT2Hat t ⊗ₖ (((-2 * (Real.sin (φ + k ⬝ᵥ tbgA1 a) + Real.sin (φ - k ⬝ᵥ tbgA2 a) +
        Real.sin (φ + k ⬝ᵥ tbgA3 a)) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [map_star_kronecker, tbgT2Hat_map_star]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul]
    rw [Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hmap_add : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (A + B).map star = A.map star + B.map star := fun A B ↦ by
    ext p q; simp
  rw [hmap_add, hmap1, hmap2, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  congr 2
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, sigmaX_mul_self,
      Matrix.one_mul, sigmaX_mul_sigmaY_mul_sigmaX, smul_neg, sub_neg_eq_add]
  · simp
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sigmaX_mul_self]

/-- Exact chiral particle-hole symmetry of the four-band TBG Hamiltonian:
$(\tau_z \otimes \sigma_z) h(\mathbf{k}) (\tau_z \otimes \sigma_z) = -h(\mathbf{k})$. -/
theorem tbgMomentumHamiltonian_chiral_anticomm (t a φ : ℝ) (k : Fin 2 → ℝ) :
    (sigmaZ ⊗ₖ sigmaZ) * tbgMomentumHamiltonian t a φ k * (sigmaZ ⊗ₖ sigmaZ) =
      -tbgMomentumHamiltonian t a φ k := by
  rw [tbgMomentumHamiltonian_def, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    sigmaZ_mul_tbgT1Hat_mul_sigmaZ, sigmaZ_mul_tbgT2Hat_mul_sigmaZ, neg_add_rev, add_comm]
  have h1 : sigmaZ * ((tbgIntraSublatticeX a k : ℂ) • sigmaX +
      (tbgIntraSublatticeY a k : ℂ) • sigmaY) * sigmaZ =
      -((tbgIntraSublatticeX a k : ℂ) • sigmaX +
        (tbgIntraSublatticeY a k : ℂ) • sigmaY) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, sigmaZ_mul_sigmaX_mul_sigmaZ,
      sigmaZ_mul_sigmaY_mul_sigmaZ, smul_neg, smul_neg, ← neg_add]
  have h2 : sigmaZ * ((tbgStructureFactor a k φ + star (tbgStructureFactor a k φ)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) * sigmaZ =
      (tbgStructureFactor a k φ + star (tbgStructureFactor a k φ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sigmaZ_mul_self]
  rw [h1, h2]
  congr 1
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerMap_apply]
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerMap_apply]
    ring

/-- Symmetry of the four Bloch energy bands about zero energy:
$E_i(\mathbf{k}) = -E_{3 - i}(\mathbf{k})$ for all $i \in \{0, 1, 2, 3\}$. -/
theorem tbgMomentumHamiltonian_eigenvalues₀_neg (t a φ : ℝ) (k : Fin 2 → ℝ)
    (i : Fin (Fintype.card (Fin 2 × Fin 2))) :
    (tbgMomentumHamiltonian_isHermitian t a φ k).eigenvalues₀ i =
      -(tbgMomentumHamiltonian_isHermitian t a φ k).eigenvalues₀ i.rev := by
  let H := tbgMomentumHamiltonian t a φ k
  let hH := tbgMomentumHamiltonian_isHermitian t a φ k
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := sigmaZ ⊗ₖ sigmaZ
  have hU2 : U * U = 1 := by
    simp [U, ← Matrix.mul_kronecker_mul]
  have hconj : U * H * U = -H := tbgMomentumHamiltonian_chiral_anticomm t a φ k
  have hchar : (-H).charpoly = H.charpoly := by
    calc
      (-H).charpoly = (U * H * U).charpoly := by rw [hconj]
      _ = ((U * H) * U).charpoly := rfl
      _ = (U * (U * H)).charpoly := Matrix.charpoly_mul_comm (U * H) U
      _ = ((U * U) * H).charpoly := by rw [Matrix.mul_assoc]
      _ = H.charpoly := by rw [hU2, Matrix.one_mul]
  have hneg_eq : hH.neg.eigenvalues₀ = hH.eigenvalues₀ := by
    have hs1 := hH.neg.sort_roots_charpoly_eq_eigenvalues₀
    have hs2 := hH.sort_roots_charpoly_eq_eigenvalues₀
    change ((-H).charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn hH.neg.eigenvalues₀ at hs1
    rw [hchar, hs2] at hs1
    exact List.ofFn_injective hs1.symm
  have h1 := congrFun hneg_eq i
  rw [hH.eigenvalues₀_neg i] at h1
  exact h1.symm

/-! ### High-symmetry points $\Gamma, M, K, K'$, bulk gap at $M$, and Dirac points at $K, K'$ -/

/-- Brillouin-zone center $\Gamma = (0, 0)$. -/
def tbgGamma : Fin 2 → ℝ :=
  ![0, 0]

/-- Brillouin-zone edge midpoint $M = (2\pi / (\sqrt{3} a), 0)$. -/
noncomputable def tbgM (a : ℝ) : Fin 2 → ℝ :=
  ![2 * Real.pi / (Real.sqrt 3 * a), 0]

/-- Brillouin-zone corner $K = (2\pi / (\sqrt{3} a), 2\pi / (3 a))$. -/
noncomputable def tbgK (a : ℝ) : Fin 2 → ℝ :=
  ![2 * Real.pi / (Real.sqrt 3 * a), 2 * Real.pi / (3 * a)]

/-- Opposite Brillouin-zone corner $K' = -K$. -/
noncomputable def tbgKPrime (a : ℝ) : Fin 2 → ℝ :=
  -tbgK a

theorem tbgGamma_def : tbgGamma = ![0, 0] := by
  unfold tbgGamma
  rfl

theorem tbgM_def (a : ℝ) : tbgM a = ![2 * Real.pi / (Real.sqrt 3 * a), 0] := by
  unfold tbgM
  rfl

theorem tbgK_def (a : ℝ) :
    tbgK a = ![2 * Real.pi / (Real.sqrt 3 * a), 2 * Real.pi / (3 * a)] := by
  unfold tbgK
  rfl

theorem tbgKPrime_def (a : ℝ) : tbgKPrime a = -tbgK a := by
  unfold tbgKPrime
  rfl

/-- Exact evaluation of $h(\Gamma)$. -/
theorem tbgMomentumHamiltonian_at_gamma (t a φ : ℝ) :
    tbgMomentumHamiltonian t a φ tbgGamma =
      tbgT1Hat t ⊗ₖ ((3 : ℂ) • sigmaX) +
      tbgT2Hat t ⊗ₖ (((-6 * Real.sin φ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [tbgMomentumHamiltonian_def, tbgStructureFactor_add_star]
  have hx : (tbgIntraSublatticeX a tbgGamma : ℂ) = 3 := by
    simp [tbgIntraSublatticeX_def, tbgGamma_def]
    norm_num
  have hy : (tbgIntraSublatticeY a tbgGamma : ℂ) = 0 := by
    simp [tbgIntraSublatticeY_def, tbgGamma_def]
  have hn : ((-2 * (Real.sin (φ + tbgGamma ⬝ᵥ tbgA1 a) + Real.sin (φ - tbgGamma ⬝ᵥ tbgA2 a) +
      Real.sin (φ + tbgGamma ⬝ᵥ tbgA3 a)) : ℝ) : ℂ) = ((-6 * Real.sin φ : ℝ) : ℂ) := by
    have hd1 : tbgGamma ⬝ᵥ tbgA1 a = 0 := by simp [tbgGamma_def, dotProduct, Fin.sum_univ_two]
    have hd2 : tbgGamma ⬝ᵥ tbgA2 a = 0 := by simp [tbgGamma_def, dotProduct, Fin.sum_univ_two]
    have hd3 : tbgGamma ⬝ᵥ tbgA3 a = 0 := by simp [tbgGamma_def, dotProduct, Fin.sum_univ_two]
    rw [hd1, hd2, hd3]
    congr 1
    ring_nf
  rw [hx, hy, hn, zero_smul, add_zero]

private lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

private lemma m_dot_a1 {a : ℝ} (ha : a ≠ 0) : tbgM a ⬝ᵥ tbgA1 a = Real.pi := by
  have hs := sqrt_three_ne_zero
  simp only [tbgM_def, tbgA1_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring_nf

private lemma m_dot_a2 {a : ℝ} (ha : a ≠ 0) : tbgM a ⬝ᵥ tbgA2 a = Real.pi := by
  have hs := sqrt_three_ne_zero
  simp only [tbgM_def, tbgA2_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring_nf

private lemma m_dot_a3 (a : ℝ) : tbgM a ⬝ᵥ tbgA3 a = 0 := by
  simp [tbgM_def, tbgA3_eq, dotProduct, Fin.sum_univ_two]

/-- Exact evaluation of $h(M)$ for $a \neq 0$. -/
theorem tbgMomentumHamiltonian_at_M (t : ℝ) {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    tbgMomentumHamiltonian t a φ (tbgM a) =
      tbgT1Hat t ⊗ₖ ((-1 : ℂ) • sigmaX) +
      tbgT2Hat t ⊗ₖ (((2 * Real.sin φ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [tbgMomentumHamiltonian_def, tbgStructureFactor_add_star]
  have hs := sqrt_three_ne_zero
  have harg : Real.sqrt 3 * tbgM a 0 * a / 2 = Real.pi := by
    simp only [tbgM_def, Matrix.cons_val_zero]
    field_simp
  have hxR : tbgIntraSublatticeX a (tbgM a) = -1 := by
    rw [tbgIntraSublatticeX_def, harg]
    simp only [tbgM_def, Matrix.cons_val_one, Real.cos_pi]
    norm_num
  have hx : (tbgIntraSublatticeX a (tbgM a) : ℂ) = -1 := by
    rw [hxR]
    norm_num
  have hy : (tbgIntraSublatticeY a (tbgM a) : ℂ) = 0 := by
    simp [tbgIntraSublatticeY_def, harg]
  have hn : ((-2 * (Real.sin (φ + tbgM a ⬝ᵥ tbgA1 a) + Real.sin (φ - tbgM a ⬝ᵥ tbgA2 a) +
      Real.sin (φ + tbgM a ⬝ᵥ tbgA3 a)) : ℝ) : ℂ) = ((2 * Real.sin φ : ℝ) : ℂ) := by
    rw [m_dot_a1 ha, m_dot_a2 ha, m_dot_a3 a, add_zero, Real.sin_add_pi, Real.sin_sub_pi]
    congr 1
    ring
  rw [hx, hy, hn, zero_smul, add_zero]

/-- At $\phi = 0$ and $a \neq 0$, $h(M) = -\hat{t}_1 \otimes \sigma_x$. -/
theorem tbgMomentumHamiltonian_at_M_zero_phase (t : ℝ) {a : ℝ} (ha : a ≠ 0) :
    tbgMomentumHamiltonian t a 0 (tbgM a) = tbgT1Hat t ⊗ₖ ((-1 : ℂ) • sigmaX) := by
  rw [tbgMomentumHamiltonian_at_M t ha 0]
  simp

private lemma multiset_four_sort_eq {x₀ x₁ x₂ x₃ : ℝ}
    (h01 : x₁ ≤ x₀) (h12 : x₂ ≤ x₁) (h23 : x₃ ≤ x₂) :
    (({x₀, x₁, x₂, x₃} : Multiset ℝ)).sort (· ≥ ·) = [x₀, x₁, x₂, x₃] := by
  let l : List ℝ := [x₀, x₁, x₂, x₃]
  have hcoe : (↑((({x₀, x₁, x₂, x₃} : Multiset ℝ)).sort (· ≥ ·)) : Multiset ℝ) = ↑l := by
    rw [Multiset.sort_eq]
    rfl
  have hperm : List.Perm ((({x₀, x₁, x₂, x₃} : Multiset ℝ)).sort (· ≥ ·)) l :=
    Multiset.coe_eq_coe.mp hcoe
  have hp2 : l.Pairwise (· ≥ ·) := by
    simp only [l, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, ge_iff_le]
    exact ⟨⟨h01, h12.trans h01, h23.trans (h12.trans h01)⟩, ⟨h12, h23.trans h12⟩, h23, by simp⟩
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp2

private lemma ofFn_four_unpack {k : ℕ} (hk : k = 4) {f : Fin k → ℝ}
    {x₀ x₁ x₂ x₃ : ℝ} (hlist : List.ofFn f = [x₀, x₁, x₂, x₃]) :
    f ⟨0, by omega⟩ = x₀ ∧ f ⟨1, by omega⟩ = x₁ ∧
      f ⟨2, by omega⟩ = x₂ ∧ f ⟨3, by omega⟩ = x₃ := by
  subst hk
  have h0 : f 0 = x₀ := by
    have := congrArg (fun l : List ℝ ↦ l[0]?) hlist
    simpa using this
  have h1 : f 1 = x₁ := by
    have := congrArg (fun l : List ℝ ↦ l[1]?) hlist
    simpa using this
  have h2 : f 2 = x₂ := by
    have := congrArg (fun l : List ℝ ↦ l[2]?) hlist
    simpa using this
  have h3 : f 3 = x₃ := by
    have := congrArg (fun l : List ℝ ↦ l[3]?) hlist
    simpa using this
  exact ⟨h0, h1, h2, h3⟩

/-- Characteristic polynomial of $h(M)$ at $\phi = 0$:
$\det(X I - h(M)) = (X - t)(X - 0.2 t)(X + 0.2 t)(X + t)$. -/
theorem tbgMomentumHamiltonian_M_charpoly (t : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (tbgMomentumHamiltonian t a 0 (tbgM a)).charpoly =
      (Polynomial.X - Polynomial.C (t : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 / 5 : ℝ) * t : ℝ) : ℂ)) *
      (Polynomial.X + Polynomial.C (((1 / 5 : ℝ) * t : ℝ) : ℂ)) *
      (Polynomial.X + Polynomial.C (t : ℂ)) := by
  rw [tbgMomentumHamiltonian_at_M_zero_phase t ha, ← Matrix.charpoly_reindex finProdFinEquiv]
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  dsimp only [Fin.succAbove, Fin.lt_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp only [Matrix.charmatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    finProdFinEquiv_symm_apply]
  dsimp only [Fin.divNat, Fin.modNat, Fin.zero_eta, Fin.mk_one]
  simp only [Matrix.kroneckerMap_apply, tbgT1Hat_eq, sigmaX_eq, Matrix.smul_apply,
    Matrix.of_apply]
  norm_num
  ring

/-- Bulk spectral gap $E_{\mathrm{gap}} = 0.4 t$ at the $M$ point for $\phi = 0$ and $t \ge 0$. -/
theorem tbgMomentumHamiltonian_M_gap {t : ℝ} (ht : 0 ≤ t) {a : ℝ} (ha : a ≠ 0) :
    (tbgMomentumHamiltonian_isHermitian t a 0 (tbgM a)).eigenvalues₀ 1 -
      (tbgMomentumHamiltonian_isHermitian t a 0 (tbgM a)).eigenvalues₀ 2 =
      (2 / 5 : ℝ) * t := by
  let hH := tbgMomentumHamiltonian_isHermitian t a 0 (tbgM a)
  have hchar := tbgMomentumHamiltonian_M_charpoly t ha
  have hroots :
      ((tbgMomentumHamiltonian t a 0 (tbgM a)).charpoly.roots.map RCLike.re) =
        ({t, (1 / 5 : ℝ) * t, (-1 / 5 : ℝ) * t, -t} : Multiset ℝ) := by
    rw [hchar]
    have h1 : (Polynomial.X - Polynomial.C (t : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (Polynomial.X - Polynomial.C (((1 / 5 : ℝ) * t : ℝ) : ℂ)) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have h3 : (Polynomial.X + Polynomial.C (((1 / 5 : ℝ) * t : ℝ) : ℂ)) ≠ 0 := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg]
      exact Polynomial.X_sub_C_ne_zero _
    have h4 : (Polynomial.X + Polynomial.C (t : ℂ)) ≠ 0 := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg]
      exact Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    have hr3 : (Polynomial.X + Polynomial.C (((1 / 5 : ℝ) * t : ℝ) : ℂ)).roots =
        {-(((1 / 5 : ℝ) * t : ℝ) : ℂ)} := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.roots_X_sub_C]
    have hr4 : (Polynomial.X + Polynomial.C (t : ℂ)).roots = {-(t : ℂ)} := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.roots_X_sub_C]
    rw [hr3, hr4]
    simp [Multiset.insert_eq_cons]
    ring_nf
  have hsort :
      (({t, (1 / 5 : ℝ) * t, (-1 / 5 : ℝ) * t, -t} : Multiset ℝ)).sort (· ≥ ·) =
        [t, (1 / 5 : ℝ) * t, (-1 / 5 : ℝ) * t, -t] :=
    multiset_four_sort_eq (by linarith) (by linarith) (by linarith)
  have hlist : List.ofFn hH.eigenvalues₀ =
      [t, (1 / 5 : ℝ) * t, (-1 / 5 : ℝ) * t, -t] := by
    rw [← hH.sort_roots_charpoly_eq_eigenvalues₀, hroots, hsort]
  obtain ⟨_, he1, he2, _⟩ := ofFn_four_unpack (by decide) hlist
  have he1' : hH.eigenvalues₀ 1 = (1 / 5 : ℝ) * t := he1
  have he2' : hH.eigenvalues₀ 2 = (-1 / 5 : ℝ) * t := he2
  rw [he1', he2']
  ring

private lemma k_dot_a1 {a : ℝ} (ha : a ≠ 0) : tbgK a ⬝ᵥ tbgA1 a = 4 * Real.pi / 3 := by
  have hs := sqrt_three_ne_zero
  simp only [tbgK_def, tbgA1_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

private lemma k_dot_a2 {a : ℝ} (ha : a ≠ 0) : tbgK a ⬝ᵥ tbgA2 a = 2 * Real.pi / 3 := by
  have hs := sqrt_three_ne_zero
  simp only [tbgK_def, tbgA2_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

private lemma k_dot_a3 {a : ℝ} (ha : a ≠ 0) : tbgK a ⬝ᵥ tbgA3 a = 2 * Real.pi / 3 := by
  simp only [tbgK_def, tbgA3_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

/-- Vanishing of the nearest-neighbor $\sigma_x$ sublattice form factor at $K$ for $a \neq 0$. -/
theorem tbgIntraSublatticeX_at_K {a : ℝ} (ha : a ≠ 0) :
    tbgIntraSublatticeX a (tbgK a) = 0 := by
  have hs := sqrt_three_ne_zero
  have harg1 : Real.sqrt 3 * tbgK a 0 * a / 2 = Real.pi := by
    simp only [tbgK_def, Matrix.cons_val_zero]
    field_simp
  have harg2 : tbgK a 1 * a / 2 = Real.pi / 3 := by
    simp only [tbgK_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  simp only [tbgIntraSublatticeX_def, harg1, harg2, Real.cos_pi, Real.cos_pi_div_three]
  norm_num

/-- Vanishing of the nearest-neighbor $\sigma_y$ sublattice form factor at $K$ for $a \neq 0$. -/
theorem tbgIntraSublatticeY_at_K {a : ℝ} (ha : a ≠ 0) :
    tbgIntraSublatticeY a (tbgK a) = 0 := by
  have hs := sqrt_three_ne_zero
  have harg1 : Real.sqrt 3 * tbgK a 0 * a / 2 = Real.pi := by
    simp only [tbgK_def, Matrix.cons_val_zero]
    field_simp
  simp [tbgIntraSublatticeY_def, harg1]

/-- Vanishing of the nearest-neighbor $\sigma_x$ sublattice form factor at $K'$ for $a \neq 0$. -/
theorem tbgIntraSublatticeX_at_KPrime {a : ℝ} (ha : a ≠ 0) :
    tbgIntraSublatticeX a (tbgKPrime a) = 0 := by
  have hx : tbgKPrime a 0 = -tbgK a 0 := rfl
  have hy : tbgKPrime a 1 = -tbgK a 1 := rfl
  have heq : tbgIntraSublatticeX a (tbgKPrime a) = tbgIntraSublatticeX a (tbgK a) := by
    simp [tbgIntraSublatticeX_def, hx, hy, mul_neg, neg_div]
  rw [heq]
  exact tbgIntraSublatticeX_at_K ha

/-- Vanishing of the nearest-neighbor $\sigma_y$ sublattice form factor at $K'$ for $a \neq 0$. -/
theorem tbgIntraSublatticeY_at_KPrime {a : ℝ} (ha : a ≠ 0) :
    tbgIntraSublatticeY a (tbgKPrime a) = 0 := by
  have hx : tbgKPrime a 0 = -tbgK a 0 := rfl
  have hy : tbgKPrime a 1 = -tbgK a 1 := rfl
  have heq : tbgIntraSublatticeY a (tbgKPrime a) = -tbgIntraSublatticeY a (tbgK a) := by
    simp [tbgIntraSublatticeY_def, hx, hy, mul_neg, neg_div]
  rw [heq, tbgIntraSublatticeY_at_K ha, neg_zero]

private lemma sin_k_combination (φ : ℝ) :
    -2 * (Real.sin (φ + 4 * Real.pi / 3) + Real.sin (φ - 2 * Real.pi / 3) +
      Real.sin (φ + 2 * Real.pi / 3)) =
      2 * Real.sqrt 3 * Real.cos (φ - Real.pi / 3) := by
  have h43 : φ + 4 * Real.pi / 3 = (φ - 2 * Real.pi / 3) + 2 * Real.pi := by ring
  rw [h43, Real.sin_add_two_pi]
  have hs1 : Real.sin (φ - 2 * Real.pi / 3) =
      Real.sin φ * Real.cos (2 * Real.pi / 3) - Real.cos φ * Real.sin (2 * Real.pi / 3) :=
    Real.sin_sub _ _
  have hs2 : Real.sin (φ + 2 * Real.pi / 3) =
      Real.sin φ * Real.cos (2 * Real.pi / 3) + Real.cos φ * Real.sin (2 * Real.pi / 3) :=
    Real.sin_add _ _
  have hc : Real.cos (φ - Real.pi / 3) =
      Real.cos φ * Real.cos (Real.pi / 3) + Real.sin φ * Real.sin (Real.pi / 3) :=
    Real.cos_sub _ _
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hs1, hs2, hc, hc23, hs23, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    -2 * (Real.sin φ * (-1 / 2) - Real.cos φ * (Real.sqrt 3 / 2) +
        (Real.sin φ * (-1 / 2) - Real.cos φ * (Real.sqrt 3 / 2)) +
        (Real.sin φ * (-1 / 2) + Real.cos φ * (Real.sqrt 3 / 2)))
      = (Real.sqrt 3 * Real.sqrt 3) * Real.sin φ + Real.sqrt 3 * Real.cos φ := by
        rw [hsq]; ring
    _ = 2 * Real.sqrt 3 * (Real.cos φ * (1 / 2) + Real.sin φ * (Real.sqrt 3 / 2)) := by ring

private lemma sin_kprime_combination (φ : ℝ) :
    -2 * (Real.sin (φ - 4 * Real.pi / 3) + Real.sin (φ + 2 * Real.pi / 3) +
      Real.sin (φ - 2 * Real.pi / 3)) =
      -2 * Real.sqrt 3 * Real.cos (φ + Real.pi / 3) := by
  have h43 : φ - 4 * Real.pi / 3 = (φ + 2 * Real.pi / 3) - 2 * Real.pi := by ring
  rw [h43, Real.sin_sub_two_pi]
  have hs1 : Real.sin (φ - 2 * Real.pi / 3) =
      Real.sin φ * Real.cos (2 * Real.pi / 3) - Real.cos φ * Real.sin (2 * Real.pi / 3) :=
    Real.sin_sub _ _
  have hs2 : Real.sin (φ + 2 * Real.pi / 3) =
      Real.sin φ * Real.cos (2 * Real.pi / 3) + Real.cos φ * Real.sin (2 * Real.pi / 3) :=
    Real.sin_add _ _
  have hc : Real.cos (φ + Real.pi / 3) =
      Real.cos φ * Real.cos (Real.pi / 3) - Real.sin φ * Real.sin (Real.pi / 3) :=
    Real.cos_add _ _
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hs1, hs2, hc, hc23, hs23, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    -2 * (Real.sin φ * (-1 / 2) + Real.cos φ * (Real.sqrt 3 / 2) +
        (Real.sin φ * (-1 / 2) + Real.cos φ * (Real.sqrt 3 / 2)) +
        (Real.sin φ * (-1 / 2) - Real.cos φ * (Real.sqrt 3 / 2)))
      = (Real.sqrt 3 * Real.sqrt 3) * Real.sin φ - Real.sqrt 3 * Real.cos φ := by
        rw [hsq]; ring
    _ = -2 * Real.sqrt 3 * (Real.cos φ * (1 / 2) - Real.sin φ * (Real.sqrt 3 / 2)) := by ring

/-- Exact evaluation of $h(K)$ for $a \neq 0$, showing the intra-layer sublattice term vanishes
and $h(K)$ acts trivially on the two-dimensional sublattice factor. -/
theorem tbgMomentumHamiltonian_at_K (t : ℝ) {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    tbgMomentumHamiltonian t a φ (tbgK a) =
      tbgT2Hat t ⊗ₖ (((2 * Real.sqrt 3 * Real.cos (φ - Real.pi / 3) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [tbgMomentumHamiltonian_def, tbgIntraSublatticeX_at_K ha, tbgIntraSublatticeY_at_K ha,
    tbgStructureFactor_add_star, k_dot_a1 ha, k_dot_a2 ha, k_dot_a3 ha, sin_k_combination]
  simp

/-- Exact evaluation of $h(K')$ for $a \neq 0$. -/
theorem tbgMomentumHamiltonian_at_KPrime (t : ℝ) {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    tbgMomentumHamiltonian t a φ (tbgKPrime a) =
      tbgT2Hat t ⊗ₖ (((-2 * Real.sqrt 3 * Real.cos (φ + Real.pi / 3) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [tbgMomentumHamiltonian_def, tbgIntraSublatticeX_at_KPrime ha,
    tbgIntraSublatticeY_at_KPrime ha, tbgStructureFactor_add_star]
  have hd1 : tbgKPrime a ⬝ᵥ tbgA1 a = -(4 * Real.pi / 3) := by
    rw [tbgKPrime_def, neg_dotProduct, k_dot_a1 ha]
  have hd2 : tbgKPrime a ⬝ᵥ tbgA2 a = -(2 * Real.pi / 3) := by
    rw [tbgKPrime_def, neg_dotProduct, k_dot_a2 ha]
  have hd3 : tbgKPrime a ⬝ᵥ tbgA3 a = -(2 * Real.pi / 3) := by
    rw [tbgKPrime_def, neg_dotProduct, k_dot_a3 ha]
  rw [hd1, hd2, hd3]
  have hsub1 : φ + -(4 * Real.pi / 3) = φ - 4 * Real.pi / 3 := by ring
  have hsub2 : φ - -(2 * Real.pi / 3) = φ + 2 * Real.pi / 3 := by ring
  have hsub3 : φ + -(2 * Real.pi / 3) = φ - 2 * Real.pi / 3 := by ring
  rw [hsub1, hsub2, hsub3, sin_kprime_combination]
  simp

private lemma eigenvalues₀_double_degeneracy_of_kron_one (t c : ℝ)
    (hH : (tbgT2Hat t ⊗ₖ ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).IsHermitian) :
    hH.eigenvalues₀ 0 = hH.eigenvalues₀ 1 ∧ hH.eigenvalues₀ 2 = hH.eigenvalues₀ 3 := by
  let μ : ℝ := (1 / 10 : ℝ) * t * c
  have hchar :
      (tbgT2Hat t ⊗ₖ ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).charpoly =
        (Polynomial.X - Polynomial.C (μ : ℂ)) * (Polynomial.X - Polynomial.C (μ : ℂ)) *
        (Polynomial.X + Polynomial.C (μ : ℂ)) * (Polynomial.X + Polynomial.C (μ : ℂ)) := by
    rw [← Matrix.charpoly_reindex finProdFinEquiv]
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
    dsimp only [Fin.succAbove, Fin.lt_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp only [Matrix.charmatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      finProdFinEquiv_symm_apply]
    dsimp only [Fin.divNat, Fin.modNat, Fin.zero_eta, Fin.mk_one]
    simp only [μ, Matrix.kroneckerMap_apply, tbgT2Hat_eq, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply]
    norm_num
    ring
  have hroots :
      ((tbgT2Hat t ⊗ₖ ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).charpoly.roots.map
        RCLike.re) = ({μ, μ, -μ, -μ} : Multiset ℝ) := by
    rw [hchar]
    have hp : (Polynomial.X - Polynomial.C (μ : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hm : (Polynomial.X + Polynomial.C (μ : ℂ)) ≠ 0 := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg]
      exact Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hp) hm) hm),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp hp) hm),
      Polynomial.roots_mul (mul_ne_zero hp hp), Polynomial.roots_X_sub_C]
    have hrm : (Polynomial.X + Polynomial.C (μ : ℂ)).roots = {-(μ : ℂ)} := by
      rw [← sub_neg_eq_add, ← Polynomial.C_neg, Polynomial.roots_X_sub_C]
    rw [hrm]
    simp [Multiset.insert_eq_cons]
  have hsort :
      (({μ, μ, -μ, -μ} : Multiset ℝ)).sort (· ≥ ·) = [|μ|, |μ|, -|μ|, -|μ|] := by
    rcases le_total 0 μ with hμ | hμ
    · rw [abs_of_nonneg hμ]
      exact multiset_four_sort_eq le_rfl (by linarith) le_rfl
    · rw [abs_of_nonpos hμ]
      have hms : (({μ, μ, -μ, -μ} : Multiset ℝ)) = ({-μ, -μ, μ, μ} : Multiset ℝ) := by
        ext x
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        ring
      rw [hms]
      simpa [neg_neg] using multiset_four_sort_eq le_rfl (by linarith) le_rfl
  have hlist : List.ofFn hH.eigenvalues₀ = [|μ|, |μ|, -|μ|, -|μ|] := by
    rw [← hH.sort_roots_charpoly_eq_eigenvalues₀, hroots, hsort]
  obtain ⟨he0, he1, he2, he3⟩ := ofFn_four_unpack (by decide) hlist
  exact ⟨he0.trans he1.symm, he2.trans he3.symm⟩

private lemma eigenvalues₀_eq_of_matrix_eq {q : Type*} [Fintype q] [DecidableEq q]
    {A B : Matrix q q ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, hAB, hB.sort_roots_charpoly_eq_eigenvalues₀]
  exact List.ofFn_injective hlist

/-- Exact twofold Dirac-point degeneracies between bands 1–2 and bands 3–4 at $K$ ($a \neq 0$). -/
theorem tbgMomentumHamiltonian_K_dirac_degeneracy (t : ℝ) {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    (tbgMomentumHamiltonian_isHermitian t a φ (tbgK a)).eigenvalues₀ 0 =
      (tbgMomentumHamiltonian_isHermitian t a φ (tbgK a)).eigenvalues₀ 1 ∧
    (tbgMomentumHamiltonian_isHermitian t a φ (tbgK a)).eigenvalues₀ 2 =
      (tbgMomentumHamiltonian_isHermitian t a φ (tbgK a)).eigenvalues₀ 3 := by
  let hH := tbgMomentumHamiltonian_isHermitian t a φ (tbgK a)
  have hK := tbgMomentumHamiltonian_at_K t ha φ
  have hH' : (tbgT2Hat t ⊗ₖ (((2 * Real.sqrt 3 * Real.cos (φ - Real.pi / 3) : ℝ) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ))).IsHermitian := by
    rw [← hK]
    exact hH
  have hdeg := eigenvalues₀_double_degeneracy_of_kron_one t
    (2 * Real.sqrt 3 * Real.cos (φ - Real.pi / 3)) hH'
  have heq := eigenvalues₀_eq_of_matrix_eq hH hH' hK
  simpa [heq] using hdeg

/-- Exact twofold Dirac-point degeneracies between bands 1–2 and bands 3–4 at $K'$ ($a \neq 0$). -/
theorem tbgMomentumHamiltonian_KPrime_dirac_degeneracy (t : ℝ) {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    (tbgMomentumHamiltonian_isHermitian t a φ (tbgKPrime a)).eigenvalues₀ 0 =
      (tbgMomentumHamiltonian_isHermitian t a φ (tbgKPrime a)).eigenvalues₀ 1 ∧
    (tbgMomentumHamiltonian_isHermitian t a φ (tbgKPrime a)).eigenvalues₀ 2 =
      (tbgMomentumHamiltonian_isHermitian t a φ (tbgKPrime a)).eigenvalues₀ 3 := by
  let hH := tbgMomentumHamiltonian_isHermitian t a φ (tbgKPrime a)
  have hKP := tbgMomentumHamiltonian_at_KPrime t ha φ
  have hH' : (tbgT2Hat t ⊗ₖ (((-2 * Real.sqrt 3 * Real.cos (φ + Real.pi / 3) : ℝ) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ))).IsHermitian := by
    rw [← hKP]
    exact hH
  have hdeg := eigenvalues₀_double_degeneracy_of_kron_one t
    (-2 * Real.sqrt 3 * Real.cos (φ + Real.pi / 3)) hH'
  have heq := eigenvalues₀_eq_of_matrix_eq hH hH' hKP
  simpa [heq] using hdeg

/-! ### Finite-lattice position-space TBG model and $C_2\mathcal{T}$-preserving disorder -/

/-- Site permutation matrix representing a twofold spatial rotation $\pi_{\mathrm{rot}}$ on a
finite lattice $\iota$. -/
def sitePermMatrix {ι : Type*} [DecidableEq ι] (rot : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ if rot i = j then 1 else 0

theorem sitePermMatrix_def {ι : Type*} [DecidableEq ι] (rot : Equiv.Perm ι) :
    sitePermMatrix rot = Matrix.of fun i j ↦ if rot i = j then 1 else 0 := by
  unfold sitePermMatrix
  rfl

@[simp]
theorem sitePermMatrix_apply {ι : Type*} [DecidableEq ι] (rot : Equiv.Perm ι) (i j : ι) :
    sitePermMatrix rot i j = if rot i = j then 1 else 0 := by
  unfold sitePermMatrix
  rfl

/-- Twofold rotation operator $C_2$ on site $\times$ orbital space
$\iota \times \mathrm{Fin}\, 2$. -/
def tbgPosC2 {ι : Type*} [DecidableEq ι] (rot : Equiv.Perm ι) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  sitePermMatrix rot ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem tbgPosC2_def {ι : Type*} [DecidableEq ι] (rot : Equiv.Perm ι) :
    tbgPosC2 rot = sitePermMatrix rot ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold tbgPosC2
  rfl

private lemma sitePermMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot) :
    sitePermMatrix rot * sitePermMatrix rot = 1 := by
  ext i j
  simp only [Matrix.mul_apply, sitePermMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (rot i)]
  · simp [hrot i, Matrix.one_apply]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma sitePermMatrix_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot) :
    (sitePermMatrix rot)ᴴ * sitePermMatrix rot = 1 := by
  have hreal : (sitePermMatrix rot)ᴴ = sitePermMatrix rot := by
    ext i j
    simp only [Matrix.conjTranspose_apply, sitePermMatrix_apply]
    by_cases hij : rot j = i
    · have hji : rot i = j := by rw [← hij, hrot j]
      simp [hij, hji]
    · have hji : rot i ≠ j := fun h ↦ hij (by rw [← h, hrot i])
      simp [hij, hji]
  rw [hreal]
  exact sitePermMatrix_mul_self hrot

/-- When `rot` is an involution on lattice sites, `tbgPosC2 rot` is a real involutive unitary
matrix. -/
theorem tbgPosC2_isRealInvolutiveUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot) :
    IsRealInvolutiveUnitary (tbgPosC2 rot) := by
  rw [isRealInvolutiveUnitary_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [tbgPosC2_def, Matrix.kroneckerMap_apply, sitePermMatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  · have hstar : (tbgPosC2 rot)ᴴ =
        (sitePermMatrix rot)ᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [tbgPosC2_def, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      by_cases h : i₂ = j₂
      · subst h; simp
      · have hji : j₂ ≠ i₂ := Ne.symm h
        simp [h, hji]
    rw [hstar, tbgPosC2_def, ← Matrix.mul_kronecker_mul,
      sitePermMatrix_conjTranspose_mul_self hrot, Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [tbgPosC2_def, ← Matrix.mul_kronecker_mul, sitePermMatrix_mul_self hrot,
      Matrix.one_mul, Matrix.one_kronecker_one]

/-- Finite-lattice $X$-position operator on $\iota \times \mathrm{Fin}\, 2$. -/
def tbgPosX {ι : Type*} [DecidableEq ι] (pos : ι → ℝ × ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.diagonal fun p : ι × Fin 2 ↦ ((pos p.1).1 : ℂ)

/-- Finite-lattice $Y$-position operator on $\iota \times \mathrm{Fin}\, 2$. -/
def tbgPosY {ι : Type*} [DecidableEq ι] (pos : ι → ℝ × ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.diagonal fun p : ι × Fin 2 ↦ ((pos p.1).2 : ℂ)

theorem tbgPosX_def {ι : Type*} [DecidableEq ι] (pos : ι → ℝ × ℝ) :
    tbgPosX pos = Matrix.diagonal fun p : ι × Fin 2 ↦ ((pos p.1).1 : ℂ) := by
  unfold tbgPosX
  rfl

theorem tbgPosY_def {ι : Type*} [DecidableEq ι] (pos : ι → ℝ × ℝ) :
    tbgPosY pos = Matrix.diagonal fun p : ι × Fin 2 ↦ ((pos p.1).2 : ℂ) := by
  unfold tbgPosY
  rfl

theorem tbgPosX_isHermitian {ι : Type*} [DecidableEq ι] (pos : ι → ℝ × ℝ) :
    (tbgPosX pos).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [tbgPosX_def, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · cases h1; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem tbgPosY_isHermitian {ι : Type*} [DecidableEq ι] (pos : ι → ℝ × ℝ) :
    (tbgPosY pos).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [tbgPosY_def, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · cases h1; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem tbgPosX_commute_tbgPosY {ι : Type*} [Fintype ι] [DecidableEq ι] (pos : ι → ℝ × ℝ) :
    Commute (tbgPosX pos) (tbgPosY pos) := by
  rw [Commute, SemiconjBy, tbgPosX_def, tbgPosY_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext p
  ring

private lemma rhoInvolution_tbgPosC2_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot)
    (M : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (p q : ι × Fin 2) :
    rhoInvolution (tbgPosC2 rot) M p q = M (rot q.1, q.2) (rot p.1, p.2) := by
  rw [rhoInvolution_def, tbgPosC2_def]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, sitePermMatrix_apply,
    Matrix.transpose_apply]
  have h1 : ∀ x : ι × Fin 2,
      ((if rot p.1 = x.1 then (1 : ℂ) else 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 x.2) =
      if x = (rot p.1, p.2) then 1 else 0 := by
    intro ⟨x₁, x₂⟩
    simp only [Matrix.one_apply]
    by_cases hx₁ : rot p.1 = x₁
    · subst hx₁
      by_cases hx₂ : p.2 = x₂
      · subst hx₂; simp
      · have hne : x₂ ≠ p.2 := Ne.symm hx₂
        simp [hx₂, hne]
    · have hne : x₁ ≠ rot p.1 := Ne.symm hx₁
      simp [hx₁, hne]
  have h2 : ∀ y : ι × Fin 2,
      ((if rot y.1 = q.1 then (1 : ℂ) else 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) y.2 q.2) =
      if y = (rot q.1, q.2) then 1 else 0 := by
    intro ⟨y₁, y₂⟩
    simp only [Matrix.one_apply]
    by_cases hy₁ : y₁ = rot q.1
    · subst hy₁
      by_cases hy₂ : y₂ = q.2 <;> simp [hrot q.1, hy₂]
    · have hne : rot y₁ ≠ q.1 := fun h ↦ hy₁ (by rw [← h, hrot y₁])
      simp [hy₁, hne]
  simp only [h1, h2]
  rw [Finset.sum_eq_single (rot q.1, q.2)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    rw [Finset.sum_eq_single (rot p.1, p.2)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    · intro x _ hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro y _ hy
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

theorem rhoInvolution_tbgPosX {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot)
    {pos : ι → ℝ × ℝ} (hpos : ∀ i, pos (rot i) = -pos i) :
    rhoInvolution (tbgPosC2 rot) (tbgPosX pos) = -tbgPosX pos := by
  ext p q
  rw [rhoInvolution_tbgPosC2_apply hrot]
  simp only [tbgPosX_def, Matrix.neg_apply, Matrix.diagonal_apply]
  have hiff : (rot q.1, q.2) = (rot p.1, p.2) ↔ p = q := by
    simp only [Prod.mk.injEq, rot.injective.eq_iff, eq_comm, ← Prod.ext_iff]
  split_ifs with h1 h2 h2
  · subst h2
    simp [hpos p.1]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

theorem rhoInvolution_tbgPosY {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot)
    {pos : ι → ℝ × ℝ} (hpos : ∀ i, pos (rot i) = -pos i) :
    rhoInvolution (tbgPosC2 rot) (tbgPosY pos) = -tbgPosY pos := by
  ext p q
  rw [rhoInvolution_tbgPosC2_apply hrot]
  simp only [tbgPosY_def, Matrix.neg_apply, Matrix.diagonal_apply]
  have hiff : (rot q.1, q.2) = (rot p.1, p.2) ↔ p = q := by
    simp only [Prod.mk.injEq, rot.injective.eq_iff, eq_comm, ← Prod.ext_iff]
  split_ifs with h1 h2 h2
  · subst h2
    simp [hpos p.1]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

/-- Orbital $2 \times 2$ hopping block between lattice sites $i$ and $j$ for the finite-lattice
TBG tight-binding Hamiltonian with nearest-neighbor connectivity `nn`, next-nearest-neighbor
chiral orientation signs `nnnSign`, and bond-dependent hopping phases `nnnPhase`. -/
noncomputable def tbgPosBlock {ι : Type*} (t : ℝ) (nn : ι → ι → Prop) [DecidableRel nn]
    (nnnSign nnnPhase : ι → ι → ℝ) (i j : ι) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if nn i j then tbgT1Hat t else 0) +
    (((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) •
      tbgT2Hat t)

/-- Finite-lattice position-space four-band TBG Hamiltonian $H$ on $\iota \times \mathrm{Fin}\, 2$
supporting arbitrary bond-dependent next-nearest-neighbor hopping-phase disorder. -/
noncomputable def tbgPosHamiltonian {ι : Type*} (t : ℝ) (nn : ι → ι → Prop) [DecidableRel nn]
    (nnnSign nnnPhase : ι → ι → ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.of fun p q ↦ tbgPosBlock t nn nnnSign nnnPhase p.1 q.1 p.2 q.2

theorem tbgPosHamiltonian_def {ι : Type*} (t : ℝ) (nn : ι → ι → Prop) [DecidableRel nn]
    (nnnSign nnnPhase : ι → ι → ℝ) :
    tbgPosHamiltonian t nn nnnSign nnnPhase =
      Matrix.of fun p q ↦ tbgPosBlock t nn nnnSign nnnPhase p.1 q.1 p.2 q.2 := by
  unfold tbgPosHamiltonian
  rfl

@[simp]
theorem tbgPosHamiltonian_apply {ι : Type*} (t : ℝ) (nn : ι → ι → Prop) [DecidableRel nn]
    (nnnSign nnnPhase : ι → ι → ℝ) (p q : ι × Fin 2) :
    tbgPosHamiltonian t nn nnnSign nnnPhase p q =
      tbgPosBlock t nn nnnSign nnnPhase p.1 q.1 p.2 q.2 := by
  unfold tbgPosHamiltonian
  rfl

private lemma nnn_coeff_conj (s φ : ℝ) :
    star ((-s : ℂ) * Complex.I * Complex.exp (Complex.I * (-φ : ℂ))) =
      (s : ℂ) * Complex.I * Complex.exp (Complex.I * (φ : ℂ)) := by
  have hexp1 : Complex.exp (Complex.I * (-φ : ℂ)) =
      (Real.cos (-φ) : ℂ) + (Real.sin (-φ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    norm_cast
  have hexp2 : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    norm_cast
  rw [hexp1, hexp2, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;> simp

/-- Hermiticity of the finite-lattice TBG Hamiltonian under symmetric nearest-neighbor bonds,
antisymmetric next-nearest-neighbor orientation signs $s_{ji} = -s_{ij}$, and antisymmetric
directed bond phases $\phi_{ji} = -\phi_{ij}$. -/
theorem tbgPosHamiltonian_isHermitian {ι : Type*} (t : ℝ)
    (nn : ι → ι → Prop) [DecidableRel nn] (hnn_symm : ∀ i j, nn j i ↔ nn i j)
    (nnnSign nnnPhase : ι → ι → ℝ)
    (hnnn_skew : ∀ i j, nnnSign j i = -nnnSign i j)
    (hphase_skew : ∀ i j, nnnPhase j i = -nnnPhase i j) :
    (tbgPosHamiltonian t nn nnnSign nnnPhase).IsHermitian := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [Matrix.conjTranspose_apply, tbgPosHamiltonian_apply, tbgPosBlock,
    Matrix.add_apply, Matrix.smul_apply, star_add, smul_eq_mul]
  have h1 : star ((if nn j i then tbgT1Hat t else 0) β α) =
      (if nn i j then tbgT1Hat t else 0) α β := by
    by_cases h : nn i j
    · have hj : nn j i := (hnn_symm i j).mpr h
      have hherm := congrFun (congrFun (tbgT1Hat_isHermitian t).eq α) β
      simpa [h, hj] using hherm
    · have hj : ¬ nn j i := fun hji ↦ h ((hnn_symm i j).mp hji)
      simp [h, hj]
  have h2 : star (tbgT2Hat t β α) = tbgT2Hat t α β := by
    have hherm := congrFun (congrFun (tbgT2Hat_isHermitian t).eq α) β
    simpa using hherm
  rw [h1, star_mul', h2, hnnn_skew i j, hphase_skew i j]
  push_cast
  rw [nnn_coeff_conj (nnnSign i j) (nnnPhase i j), mul_comm]

/-- $C_2\mathcal{T}$ invariance of the finite-lattice TBG Hamiltonian under $C_2$-symmetric
nearest-neighbor bonds and $C_2\mathcal{T}$-paired next-nearest-neighbor disorder phases
$s_{\pi(i),\pi(j)} = -s_{ij}$ and $\phi_{\pi(i),\pi(j)} = -\phi_{ij}$. -/
theorem tbgPosHamiltonian_rhoInvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot) (t : ℝ)
    (nn : ι → ι → Prop) [DecidableRel nn]
    (hnn_symm : ∀ i j, nn j i ↔ nn i j)
    (hnn_c2 : ∀ i j, nn (rot i) (rot j) ↔ nn i j)
    (nnnSign nnnPhase : ι → ι → ℝ)
    (hnnn_skew : ∀ i j, nnnSign j i = -nnnSign i j)
    (hnnn_c2 : ∀ i j, nnnSign (rot i) (rot j) = -nnnSign i j)
    (hphase_skew : ∀ i j, nnnPhase j i = -nnnPhase i j)
    (hphase_c2 : ∀ i j, nnnPhase (rot i) (rot j) = -nnnPhase i j) :
    rhoInvolution (tbgPosC2 rot) (tbgPosHamiltonian t nn nnnSign nnnPhase) =
      tbgPosHamiltonian t nn nnnSign nnnPhase := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [rhoInvolution_tbgPosC2_apply hrot]
  simp only [tbgPosHamiltonian_apply, tbgPosBlock, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h1 : (if nn (rot j) (rot i) then tbgT1Hat t else 0) β α =
      (if nn i j then tbgT1Hat t else 0) α β := by
    have hiff : nn (rot j) (rot i) ↔ nn i j := (hnn_c2 j i).trans (hnn_symm i j)
    by_cases h : nn i j
    · have hj : nn (rot j) (rot i) := hiff.mpr h
      have ht := congrFun (congrFun (tbgT1Hat_transpose t) α) β
      simpa [h, hj] using ht
    · have hj : ¬ nn (rot j) (rot i) := fun hji ↦ h (hiff.mp hji)
      simp [h, hj]
  have h2 : tbgT2Hat t β α = tbgT2Hat t α β := by
    have ht := congrFun (congrFun (tbgT2Hat_transpose t) α) β
    simpa using ht
  have hs : nnnSign (rot j) (rot i) = nnnSign i j := by
    rw [hnnn_c2 j i, hnnn_skew i j, neg_neg]
  have hp : nnnPhase (rot j) (rot i) = nnnPhase i j := by
    rw [hphase_c2 j i, hphase_skew i j, neg_neg]
  rw [h1, h2, hs, hp]

/-- Complete $C_2\mathcal{T}$-symmetry theorem for the finite-lattice position-space TBG triple
$(X, Y, H)$ with general $C_2\mathcal{T}$-preserving next-nearest-neighbor hopping-phase
disorder. -/
theorem tbgPosTriple_isC2TSymmetricTriple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rot : Equiv.Perm ι} (hrot : Function.Involutive rot)
    {pos : ι → ℝ × ℝ} (hpos : ∀ i, pos (rot i) = -pos i) (t : ℝ)
    (nn : ι → ι → Prop) [DecidableRel nn]
    (hnn_symm : ∀ i j, nn j i ↔ nn i j)
    (hnn_c2 : ∀ i j, nn (rot i) (rot j) ↔ nn i j)
    (nnnSign nnnPhase : ι → ι → ℝ)
    (hnnn_skew : ∀ i j, nnnSign j i = -nnnSign i j)
    (hnnn_c2 : ∀ i j, nnnSign (rot i) (rot j) = -nnnSign i j)
    (hphase_skew : ∀ i j, nnnPhase j i = -nnnPhase i j)
    (hphase_c2 : ∀ i j, nnnPhase (rot i) (rot j) = -nnnPhase i j) :
    IsC2TSymmetricTriple (tbgPosC2 rot) (tbgPosX pos) (tbgPosY pos)
      (tbgPosHamiltonian t nn nnnSign nnnPhase) := by
  rw [isC2TSymmetricTriple_iff]
  exact ⟨tbgPosX_isHermitian pos, tbgPosY_isHermitian pos,
    tbgPosHamiltonian_isHermitian t nn hnn_symm nnnSign nnnPhase hnnn_skew hphase_skew,
    rhoInvolution_tbgPosX hrot hpos, rhoInvolution_tbgPosY hrot hpos,
    tbgPosHamiltonian_rhoInvolution hrot t nn hnn_symm hnn_c2 nnnSign nnnPhase
      hnnn_skew hnnn_c2 hphase_skew hphase_c2⟩

/-- Sublattice chiral operator $\Gamma_{\mathrm{pos}}$ on a bipartite finite lattice with
sublattice coloring $\chi : \iota \to \mathrm{Fin}\, 2$. -/
def tbgPosChiral {ι : Type*} [DecidableEq ι] (sublattice : ι → Fin 2) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.diagonal fun p : ι × Fin 2 ↦ ((-1 : ℂ) ^ (sublattice p.1 : ℕ)) * sigmaZ p.2 p.2

/-- Exact chiral anticommutation $\Gamma_{\mathrm{pos}} H \Gamma_{\mathrm{pos}} = -H$ for any
bipartite finite-lattice TBG Hamiltonian with nearest-neighbor bonds between opposite sublattices
and next-nearest-neighbor bonds within the same sublattice. -/
theorem tbgPosHamiltonian_bipartite_chiral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sublattice : ι → Fin 2) (t : ℝ)
    (nn : ι → ι → Prop) [DecidableRel nn]
    (hnn_bip : ∀ i j, nn i j → sublattice i ≠ sublattice j)
    (nnnSign nnnPhase : ι → ι → ℝ)
    (hnnn_same : ∀ i j, nnnSign i j ≠ 0 → sublattice i = sublattice j) :
    tbgPosChiral sublattice * tbgPosHamiltonian t nn nnnSign nnnPhase *
      tbgPosChiral sublattice =
      -tbgPosHamiltonian t nn nnnSign nnnPhase := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [tbgPosChiral, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    tbgPosHamiltonian_apply, tbgPosBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hsign1 : ((-1 : ℂ) ^ (sublattice i : ℕ) * sigmaZ α α) *
      ((if nn i j then tbgT1Hat t else 0) α β) *
      ((-1 : ℂ) ^ (sublattice j : ℕ) * sigmaZ β β) =
      -((if nn i j then tbgT1Hat t else 0) α β) := by
    by_cases h : nn i j
    · simp only [h, ↓reduceIte]
      have hne := hnn_bip i j h
      have hsub : ((-1 : ℂ) ^ (sublattice i : ℕ)) * ((-1 : ℂ) ^ (sublattice j : ℕ)) = -1 := by
        have h0 := (sublattice i).isLt
        have h1 := (sublattice j).isLt
        interval_cases hsi : (sublattice i : ℕ) <;> interval_cases hsj : (sublattice j : ℕ)
        · exact absurd (Fin.ext (hsi.trans hsj.symm)) hne
        · norm_num
        · norm_num
        · exact absurd (Fin.ext (hsi.trans hsj.symm)) hne
      have hz : sigmaZ α α * tbgT1Hat t α β * sigmaZ β β = tbgT1Hat t α β := by
        fin_cases α <;> fin_cases β <;> simp [sigmaZ_eq, tbgT1Hat_eq]
      calc
        ((-1 : ℂ) ^ (sublattice i : ℕ) * sigmaZ α α) * tbgT1Hat t α β *
            ((-1 : ℂ) ^ (sublattice j : ℕ) * sigmaZ β β)
            = (((-1 : ℂ) ^ (sublattice i : ℕ)) * ((-1 : ℂ) ^ (sublattice j : ℕ))) *
                (sigmaZ α α * tbgT1Hat t α β * sigmaZ β β) := by ring
        _ = (-1) * tbgT1Hat t α β := by rw [hsub, hz]
        _ = -tbgT1Hat t α β := by ring
    · simp [h]
  have hsign2 : ((-1 : ℂ) ^ (sublattice i : ℕ) * sigmaZ α α) *
      (((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
        tbgT2Hat t α β) *
      ((-1 : ℂ) ^ (sublattice j : ℕ) * sigmaZ β β) =
      -(((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
        tbgT2Hat t α β) := by
    by_cases hs : nnnSign i j = 0
    · simp [hs]
    · have heq := hnnn_same i j hs
      have hsub : ((-1 : ℂ) ^ (sublattice i : ℕ)) * ((-1 : ℂ) ^ (sublattice j : ℕ)) = 1 := by
        rw [heq, ← pow_add, ← two_mul, pow_mul]
        norm_num
      have hz : sigmaZ α α * tbgT2Hat t α β * sigmaZ β β = -tbgT2Hat t α β := by
        fin_cases α <;> fin_cases β <;> simp [sigmaZ_eq, tbgT2Hat_eq]
      calc
        ((-1 : ℂ) ^ (sublattice i : ℕ) * sigmaZ α α) *
            (((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
              tbgT2Hat t α β) *
            ((-1 : ℂ) ^ (sublattice j : ℕ) * sigmaZ β β)
            = (((-1 : ℂ) ^ (sublattice i : ℕ)) * ((-1 : ℂ) ^ (sublattice j : ℕ))) *
                (((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
                  (sigmaZ α α * tbgT2Hat t α β * sigmaZ β β)) := by ring
        _ = 1 * (((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
              (-tbgT2Hat t α β)) := by rw [hsub, hz]
        _ = -(((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
              tbgT2Hat t α β) := by ring
  calc
    ((-1 : ℂ) ^ (sublattice i : ℕ) * sigmaZ α α) *
        ((if nn i j then tbgT1Hat t else 0) α β +
          ((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
            tbgT2Hat t α β) *
        ((-1 : ℂ) ^ (sublattice j : ℕ) * sigmaZ β β)
        = ((-1 : ℂ) ^ (sublattice i : ℕ) * sigmaZ α α) *
            ((if nn i j then tbgT1Hat t else 0) α β) *
            ((-1 : ℂ) ^ (sublattice j : ℕ) * sigmaZ β β) +
          ((-1 : ℂ) ^ (sublattice i : ℕ) * sigmaZ α α) *
            (((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
              tbgT2Hat t α β) *
            ((-1 : ℂ) ^ (sublattice j : ℕ) * sigmaZ β β) := by ring
    _ = -((if nn i j then tbgT1Hat t else 0) α β +
          ((nnnSign i j : ℂ) * Complex.I * Complex.exp (Complex.I * (nnnPhase i j : ℂ))) *
            tbgT2Hat t α β) := by
        rw [hsign1, hsign2]
        ring

/-! ### Non-degenerate finite honeycomb plaquette instantiation -/

/-- Twofold site rotation $\pi_{\mathrm{rot}}(i) = (i + 3) \bmod 6$ on a six-site honeycomb
plaquette. -/
def hexPlaquetteRot : Equiv.Perm (Fin 6) where
  toFun i := ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by norm_num)⟩
  invFun i := ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by norm_num)⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

/-- $C_2$-symmetric site positions $\mathbf{r}_i = (\cos(\pi i / 3), \sin(\pi i / 3))$ of a
regular six-site honeycomb plaquette. -/
noncomputable def hexPlaquettePos (i : Fin 6) : ℝ × ℝ :=
  (Real.cos (Real.pi * (i.1 : ℝ) / 3), Real.sin (Real.pi * (i.1 : ℝ) / 3))

/-- Nearest-neighbor edge relation of the six-site honeycomb plaquette. -/
def hexPlaquetteNn (i j : Fin 6) : Bool :=
  (j.1 == (i.1 + 1) % 6) || (i.1 == (j.1 + 1) % 6)

/-- Next-nearest-neighbor chiral orientation signs $s_{ij} \in \{-1, 0, +1\}$ around the
two triangular sublattices $\{0, 2, 4\}$ (sublattice $A$) and $\{1, 3, 5\}$ (sublattice $B$)
of the six-site honeycomb plaquette, with opposite chirality on the two sublattices. -/
def hexPlaquetteNnnSign (i j : Fin 6) : ℝ :=
  if i.1 % 2 = 0 then
    if j.1 = (i.1 + 2) % 6 then 1
    else if i.1 = (j.1 + 2) % 6 then -1
    else 0
  else
    if j.1 = (i.1 + 2) % 6 then -1
    else if i.1 = (j.1 + 2) % 6 then 1
    else 0

/-- $C_2\mathcal{T}$-preserving next-nearest-neighbor disorder phases on the six-site honeycomb
plaquette parameterized by uniform phase $\phi$ and three independent bond perturbations
$\delta_0, \delta_1, \delta_2 \in \mathbb{R}$. -/
def hexPlaquetteDisorderPhase (φ δ₀ δ₁ δ₂ : ℝ) (i j : Fin 6) : ℝ :=
  let δ :=
    if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨
       (i.1 = 3 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 3) then δ₀
    else if (i.1 = 2 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 2) ∨
            (i.1 = 5 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 5) then δ₁
    else if (i.1 = 4 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 4) ∨
            (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 1) then δ₂
    else 0
  hexPlaquetteNnnSign i j * (φ + δ)

/-- Concrete non-degenerate instantiation: the disordered six-site honeycomb plaquette Hamiltonian
together with its position operators $(X, Y)$ forms a $C_2\mathcal{T}$-symmetric triple with
commuting position operators and nonzero hopping matrix for every $t \neq 0$ and all disorder
parameters $(\phi, \delta_0, \delta_1, \delta_2)$. -/
theorem hexPlaquette_disordered_isC2TSymmetricTriple {t : ℝ} (ht : t ≠ 0) (φ δ₀ δ₁ δ₂ : ℝ) :
    IsC2TSymmetricTriple (tbgPosC2 hexPlaquetteRot)
      (tbgPosX hexPlaquettePos) (tbgPosY hexPlaquettePos)
      (tbgPosHamiltonian t (fun i j ↦ hexPlaquetteNn i j = true)
        hexPlaquetteNnnSign (hexPlaquetteDisorderPhase φ δ₀ δ₁ δ₂)) ∧
    Commute (tbgPosX hexPlaquettePos) (tbgPosY hexPlaquettePos) ∧
    tbgPosHamiltonian t (fun i j ↦ hexPlaquetteNn i j = true)
      hexPlaquetteNnnSign (hexPlaquetteDisorderPhase φ δ₀ δ₁ δ₂) ≠ 0 := by
  have hrot : Function.Involutive hexPlaquetteRot := by
    intro i; ext; simp [hexPlaquetteRot]; omega
  have hpos : ∀ i, hexPlaquettePos (hexPlaquetteRot i) = -hexPlaquettePos i := by
    intro i
    fin_cases i
    · simp [hexPlaquettePos, hexPlaquetteRot]
    · simp only [hexPlaquettePos, hexPlaquetteRot, Equiv.coe_fn_mk, Prod.neg_mk, Prod.mk.injEq]
      norm_num
      have harg : Real.pi * 4 / 3 = Real.pi * 1 / 3 + Real.pi := by ring
      rw [harg, Real.cos_add_pi, Real.sin_add_pi]
      simp
    · simp only [hexPlaquettePos, hexPlaquetteRot, Equiv.coe_fn_mk, Prod.neg_mk, Prod.mk.injEq]
      norm_num
      have harg : Real.pi * 5 / 3 = Real.pi * 2 / 3 + Real.pi := by ring
      rw [harg, Real.cos_add_pi, Real.sin_add_pi]
      simp
    · simp [hexPlaquettePos, hexPlaquetteRot]
    · simp only [hexPlaquettePos, hexPlaquetteRot, Equiv.coe_fn_mk, Prod.neg_mk, Prod.mk.injEq]
      norm_num
      have harg : Real.pi * 4 / 3 = Real.pi * 1 / 3 + Real.pi := by ring
      rw [harg, Real.cos_add_pi, Real.sin_add_pi]
      simp
    · simp only [hexPlaquettePos, hexPlaquetteRot, Equiv.coe_fn_mk, Prod.neg_mk, Prod.mk.injEq]
      norm_num
      have harg : Real.pi * 5 / 3 = Real.pi * 2 / 3 + Real.pi := by ring
      rw [harg, Real.cos_add_pi, Real.sin_add_pi]
      simp
  have hnn_symm : ∀ i j, hexPlaquetteNn j i = true ↔ hexPlaquetteNn i j = true := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hnn_c2 : ∀ i j,
      hexPlaquetteNn (hexPlaquetteRot i) (hexPlaquetteRot j) = true ↔
        hexPlaquetteNn i j = true := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hnnn_skew : ∀ i j, hexPlaquetteNnnSign j i = -hexPlaquetteNnnSign i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hexPlaquetteNnnSign]
  have hnnn_c2 : ∀ i j,
      hexPlaquetteNnnSign (hexPlaquetteRot i) (hexPlaquetteRot j) =
        -hexPlaquetteNnnSign i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hexPlaquetteNnnSign, hexPlaquetteRot]
  have hphase_skew : ∀ i j,
      hexPlaquetteDisorderPhase φ δ₀ δ₁ δ₂ j i =
        -hexPlaquetteDisorderPhase φ δ₀ δ₁ δ₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hexPlaquetteDisorderPhase, hexPlaquetteNnnSign]
  have hphase_c2 : ∀ i j,
      hexPlaquetteDisorderPhase φ δ₀ δ₁ δ₂ (hexPlaquetteRot i) (hexPlaquetteRot j) =
        -hexPlaquetteDisorderPhase φ δ₀ δ₁ δ₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hexPlaquetteDisorderPhase, hexPlaquetteNnnSign, hexPlaquetteRot]
  refine ⟨tbgPosTriple_isC2TSymmetricTriple hrot hpos t
    (fun i j ↦ hexPlaquetteNn i j = true) hnn_symm hnn_c2
    hexPlaquetteNnnSign (hexPlaquetteDisorderPhase φ δ₀ δ₁ δ₂)
    hnnn_skew hnnn_c2 hphase_skew hphase_c2,
    tbgPosX_commute_tbgPosY hexPlaquettePos, ?_⟩
  intro hzero
  have hentry := congrFun (congrFun hzero ((0 : Fin 6), (0 : Fin 2))) ((1 : Fin 6), (0 : Fin 2))
  rw [tbgPosHamiltonian_apply] at hentry
  unfold tbgPosBlock at hentry
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply] at hentry
  norm_num [hexPlaquetteNn, hexPlaquetteNnnSign, tbgT1Hat_eq] at hentry
  exact ht hentry

end

end Papers.arxiv_2503_03948
