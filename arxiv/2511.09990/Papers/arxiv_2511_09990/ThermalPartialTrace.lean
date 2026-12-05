module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09990.DephasingKraus
public import Papers.arxiv_2511_09990.HeisenbergMagnus
public import Papers.arxiv_2511_09990.WignerThermal
public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import PaperLib.Analysis.SymmetricFock.OccupationBasis
public import PaperLib.Analysis.SymmetricFock.WeylKernel
public import PaperLib.Analysis.InnerProductSpace.HilbertTensorProduct

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 4 Composite Weyl Propagator and Thermal Partial Trace (Eqs. (14)–(16))

Formalizes the composite unitary propagator $\mathcal{U}_{SE}(t)$ (Eq. (14) of `NH_open.tex:172`)
and genuinely derives the reduced qubit density matrix $\rho_S(t)$ (Eq. (16) of `NH_open.tex:181`)
via `ContinuousLinearMap.partialTraceSnd` over the multi-mode thermal bosonic Gibbs state, under
standard Lean axioms:

* **Spectral Projectors & Displacement Vectors**: `sigmaXProjPlus`, `sigmaXProjMinus`, `plusKet`,
  `minusKet`, `displacementVec`, `heisenbergModeVec`, `magnusPhaseDeriv`.
* **Composite Weyl Propagator (Eq. (14))**: `compositePropagatorOp`,
  `compositePropagatorOp_unitary`, `hasDerivAt_compositePropagatorOp`.
* **Thermal Partial Trace Derivation (Eq. (16))**: `bathGibbsWeight`, `evolvedBasisPartialTrace`,
  `thermalReducedOp`, `reducedQubitState`, and the exact decomposition theorem
  `reducedQubitState_eq_sigmaX_decomp` factoring the bath expectation at doubled displacement
  $2\mu(t)$ into `multiModeThermalWigner`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open Complex Filter InnerProductSpace Matrix PaperLib.SymmetricFock SymmetricFock
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Spectral Projectors of $\sigma_x$ and Multi-Mode Weyl Displacement Vectors -/

/-- Spectral projector $P_+ = \frac{1}{2}(I + \sigma_x)$ onto the $+1$ eigenspace of $\sigma_x$. -/
def sigmaXProjPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + sigmaX)

/-- Unapplied definitional equality for `sigmaXProjPlus`. -/
theorem sigmaXProjPlus_def : sigmaXProjPlus = (1 / 2 : ℂ) • (1 + sigmaX) := by rfl

/-- Entrywise evaluation of `sigmaXProjPlus`. -/
@[simp] theorem sigmaXProjPlus_apply (i j : Fin 2) : sigmaXProjPlus i j = (1 / 2 : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [sigmaXProjPlus_def]

/-- Spectral projector $P_- = \frac{1}{2}(I - \sigma_x)$ onto the $-1$ eigenspace of $\sigma_x$. -/
def sigmaXProjMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - sigmaX)

/-- Unapplied definitional equality for `sigmaXProjMinus`. -/
theorem sigmaXProjMinus_def : sigmaXProjMinus = (1 / 2 : ℂ) • (1 - sigmaX) := by rfl

/-- Entrywise evaluation of `sigmaXProjMinus`. -/
@[simp] theorem sigmaXProjMinus_apply (i j : Fin 2) :
    sigmaXProjMinus i j = if i = j then (1 / 2 : ℂ) else (-1 / 2 : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [sigmaXProjMinus_def] <;> ring

/-- Resolution of the identity $P_+ + P_- = 1$. -/
@[simp] theorem sigmaXProjPlus_add_minus : sigmaXProjPlus + sigmaXProjMinus = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Spectral decomposition $\sigma_x = P_+ - P_-$. -/
theorem sigmaX_eq_projPlus_sub_minus : sigmaX = sigmaXProjPlus - sigmaXProjMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Idempotence $P_+^2 = P_+$. -/
@[simp] theorem sigmaXProjPlus_mul_self : sigmaXProjPlus * sigmaXProjPlus = sigmaXProjPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Idempotence $P_-^2 = P_-$. -/
@[simp] theorem sigmaXProjMinus_mul_self : sigmaXProjMinus * sigmaXProjMinus = sigmaXProjMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- Orthogonality $P_+ P_- = 0$. -/
@[simp] theorem sigmaXProjPlus_mul_minus : sigmaXProjPlus * sigmaXProjMinus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- Orthogonality $P_- P_+ = 0$. -/
@[simp] theorem sigmaXProjMinus_mul_plus : sigmaXProjMinus * sigmaXProjPlus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- Hermiticity $P_+^\dagger = P_+$. -/
@[simp] theorem sigmaXProjPlus_conjTranspose : sigmaXProjPlusᴴ = sigmaXProjPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Hermiticity $P_-^\dagger = P_-$. -/
@[simp] theorem sigmaXProjMinus_conjTranspose : sigmaXProjMinusᴴ = sigmaXProjMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Eigenvector $|+\rangle = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 \\ 1 \end{pmatrix}$ of
$\sigma_x$. -/
def plusKet : Fin 2 → ℂ := ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

/-- Eigenvector $|-\rangle = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 \\ -1 \end{pmatrix}$ of
$\sigma_x$. -/
def minusKet : Fin 2 → ℂ := ![1 / (Real.sqrt 2 : ℂ), -1 / (Real.sqrt 2 : ℂ)]

/-- Definitional unfolding of `plusKet`. -/
theorem plusKet_def : plusKet = ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)] := by rfl

/-- Definitional unfolding of `minusKet`. -/
theorem minusKet_def : minusKet = ![1 / (Real.sqrt 2 : ℂ), -1 / (Real.sqrt 2 : ℂ)] := by rfl

private lemma inv_sqrt_two_sq :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [one_div_mul_one_div, hsq]

/-- Orthonormality $\langle + | + \rangle = 1$. -/
theorem star_plusKet_dot_plusKet : star plusKet ⬝ᵥ plusKet = 1 := by
  simp only [plusKet_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_one]
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hsqrt, inv_sqrt_two_sq]
  norm_num

/-- Orthonormality $\langle - | - \rangle = 1$. -/
theorem star_minusKet_dot_minusKet : star minusKet ⬝ᵥ minusKet = 1 := by
  simp only [minusKet_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_neg, star_one]
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hsqrt]
  have h1 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := inv_sqrt_two_sq
  have h2 : (-1 / (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    have : (-1 / (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ)) =
        (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) := by ring
    rw [this, inv_sqrt_two_sq]
  rw [h1, h2]
  norm_num

/-- Orthogonality $\langle + | - \rangle = 0$. -/
theorem star_plusKet_dot_minusKet : star plusKet ⬝ᵥ minusKet = 0 := by
  simp only [plusKet_def, minusKet_def, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_one]
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hsqrt]
  have h1 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := inv_sqrt_two_sq
  have h2 : (1 / (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ)) = -(1 / 2 : ℂ) := by
    have : (1 / (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ)) =
        -((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
    rw [this, inv_sqrt_two_sq]
  rw [h1, h2]
  norm_num

/-- Orthogonality $\langle - | + \rangle = 0$. -/
theorem star_minusKet_dot_plusKet : star minusKet ⬝ᵥ plusKet = 0 := by
  simp only [plusKet_def, minusKet_def, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_div₀, star_neg,
    star_one]
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hsqrt]
  have h1 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := inv_sqrt_two_sq
  have h2 : (-1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = -(1 / 2 : ℂ) := by
    have : (-1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
        -((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
    rw [this, inv_sqrt_two_sq]
  rw [h1, h2]
  norm_num

/-- Action of $P_+$ on `plusKet` and `minusKet`. -/
@[simp] theorem sigmaXProjPlus_mulVec_plusKet : sigmaXProjPlus *ᵥ plusKet = plusKet := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, plusKet_def] <;> ring

@[simp] theorem sigmaXProjPlus_mulVec_minusKet : sigmaXProjPlus *ᵥ minusKet = 0 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minusKet_def] <;> ring

/-- Action of $P_-$ on `minusKet` and `plusKet`. -/
@[simp] theorem sigmaXProjMinus_mulVec_minusKet : sigmaXProjMinus *ᵥ minusKet = minusKet := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minusKet_def] <;> ring

@[simp] theorem sigmaXProjMinus_mulVec_plusKet : sigmaXProjMinus *ᵥ plusKet = 0 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, plusKet_def] <;> ring

/-- Quadratic form identities for $P_+$ and $P_-$ in the $\{|+\rangle, |-\rangle\}$ basis. -/
theorem plusKet_projPlus_plusKet : star plusKet ⬝ᵥ (sigmaXProjPlus *ᵥ plusKet) = 1 := by
  rw [sigmaXProjPlus_mulVec_plusKet, star_plusKet_dot_plusKet]

theorem plusKet_projMinus_plusKet : star plusKet ⬝ᵥ (sigmaXProjMinus *ᵥ plusKet) = 0 := by
  rw [sigmaXProjMinus_mulVec_plusKet, dotProduct_zero]

theorem minusKet_projPlus_minusKet : star minusKet ⬝ᵥ (sigmaXProjPlus *ᵥ minusKet) = 0 := by
  rw [sigmaXProjPlus_mulVec_minusKet, dotProduct_zero]

theorem minusKet_projMinus_minusKet :
    star minusKet ⬝ᵥ (sigmaXProjMinus *ᵥ minusKet) = 1 := by
  rw [sigmaXProjMinus_mulVec_minusKet, star_minusKet_dot_minusKet]

theorem plusKet_projPlus_minusKet : star plusKet ⬝ᵥ (sigmaXProjPlus *ᵥ minusKet) = 0 := by
  rw [sigmaXProjPlus_mulVec_minusKet, dotProduct_zero]

theorem plusKet_projMinus_minusKet : star plusKet ⬝ᵥ (sigmaXProjMinus *ᵥ minusKet) = 0 := by
  rw [sigmaXProjMinus_mulVec_minusKet, star_plusKet_dot_minusKet]

theorem minusKet_projPlus_plusKet : star minusKet ⬝ᵥ (sigmaXProjPlus *ᵥ plusKet) = 0 := by
  rw [sigmaXProjPlus_mulVec_plusKet, star_minusKet_dot_plusKet]

theorem minusKet_projMinus_plusKet : star minusKet ⬝ᵥ (sigmaXProjMinus *ᵥ plusKet) = 0 := by
  rw [sigmaXProjMinus_mulVec_plusKet, dotProduct_zero]

/-- Multi-mode displacement vector $\mu(t) \in \ell^2(\mathrm{Fin}\,M; \mathbb{C})$ from Eq. (15).
-/
def displacementVec {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    EuclideanSpace ℂ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℂ)).symm fun i ↦ displacementCoeff E1 ζ δ (ω i) (c i) t

/-- Coordinate evaluation of `displacementVec`. -/
@[simp] theorem displacementVec_apply {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) (i : Fin M) :
    displacementVec E1 ζ δ ω c t i = displacementCoeff E1 ζ δ (ω i) (c i) t := by
  dsimp [displacementVec]

/-- Multi-mode Heisenberg interaction coefficient vector
$u(t) \in \ell^2(\mathrm{Fin}\,M; \mathbb{C})$. -/
def heisenbergModeVec {M : ℕ} (ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    EuclideanSpace ℂ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℂ)).symm fun i ↦ heisenbergModeCoeff ζ δ (ω i) (c i) t

/-- Coordinate evaluation of `heisenbergModeVec`. -/
@[simp] theorem heisenbergModeVec_apply {M : ℕ} (ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) (i : Fin M) :
    heisenbergModeVec ζ δ ω c t i = heisenbergModeCoeff ζ δ (ω i) (c i) t := by
  dsimp [heisenbergModeVec]

/-- Time derivative of `displacementVec` in `EuclideanSpace ℂ (Fin M)`. -/
theorem hasDerivAt_displacementVec {M : ℕ} {E1 ζ δ : ℝ} {ω : Fin M → ℝ} (c : Fin M → ℂ) (t : ℝ)
    (hω : ∀ i, 0 < ω i) (hζ : 0 < ζ) (hδ : 0 < δ) :
    HasDerivAt (displacementVec E1 ζ δ ω c)
      ((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t) t := by
  have hpi : HasFDerivAt (fun s : ℝ ↦ fun i : Fin M ↦ displacementCoeff E1 ζ δ (ω i) (c i) s)
      (ContinuousLinearMap.pi fun i : Fin M ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          (-Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t)) t :=
    hasFDerivAt_pi (φ' := fun i : Fin M ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          (-Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t)).mpr fun i ↦
      (hasDerivAt_displacementCoeff (E1 := E1) (ωi := ω i) (ci := c i) t
        (hω i) hζ hδ).hasFDerivAt
  have hclm :=
    ((WithLp.linearEquiv 2 ℂ (Fin M →
      ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).hasFDerivAt.comp t hpi
  have hf_eq :
      (ContinuousLinearMap.restrictScalars ℝ
        (WithLp.linearEquiv 2 ℂ (Fin M →
          ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i : Fin M ↦
          ContinuousLinearMap.toSpanSingleton ℝ
            (-Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ (ω i) (c i) t)) =
      ContinuousLinearMap.toSpanSingleton ℝ
        ((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t) := by
    refine ContinuousLinearMap.ext_ring ?_
    apply (WithLp.equiv 2 (Fin M → ℂ)).injective
    ext i
    change ((WithLp.equiv 2 (Fin M → ℂ)).symm fun j : Fin M ↦
      (1 : ℝ) • (-Complex.I * (E1 : ℂ) * heisenbergModeCoeff ζ δ (ω j) (c j) t)) i =
      ((1 : ℝ) • ((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t)) i
    simp [heisenbergModeVec]
  rw [hasDerivAt_iff_hasFDerivAt]
  exact hclm.congr_fderiv hf_eq

/-- Imaginary inner product $\mathrm{Im}\langle \mu(t), \mu'(t) \rangle$ giving the Magnus scalar
phase derivative $\varphi'(t)$. -/
def magnusPhaseDeriv {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) : ℝ :=
  (⟪displacementVec E1 ζ δ ω c t,
    (-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t⟫_ℂ).im

/-- Strong derivative of the multi-mode Weyl propagator $t \mapsto \mathfrak{D}(\mu(t))$ on
`(numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain`. -/
theorem hasDerivAt_weylOp_displacementVec {M : ℕ} {E1 ζ δ : ℝ} {ω : Fin M → ℝ}
    (c : Fin M → ℂ) (t : ℝ) (hω : ∀ i, 0 < ω i) (hζ : 0 < ζ) (hδ : 0 < δ)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain) :
    HasDerivAt (fun s : ℝ ↦ weylOp (displacementVec E1 ζ δ ω c s) (Ψ : SymFock _))
      (weylOp (displacementVec E1 ζ δ ω c t)
          (antiFieldOp ((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t) Ψ) +
        (Complex.I * (magnusPhaseDeriv E1 ζ δ ω c t : ℂ)) •
          weylOp (displacementVec E1 ζ δ ω c t) (Ψ : SymFock _)) t :=
  hasDerivAt_weylOp_comp (hasDerivAt_displacementVec c t hω hζ hδ) Ψ

/-! ### 2. Composite Unitary Propagator $\mathcal{U}_{SE}(t)$ on
`HilbertTensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (SymFock (EuclideanSpace ℂ (Fin M)))`
(Eq. (14)) -/

/-- Lift a `2 × 2` complex matrix to a bounded operator on `EuclideanSpace ℂ (Fin 2)`. -/
def matCLM (A : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  A.toEuclideanLin.toContinuousLinearMap

@[simp] theorem matCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    matCLM A x = A.toEuclideanLin x := by
  rw [matCLM, LinearMap.coe_toContinuousLinearMap']

@[simp] theorem matCLM_one :
    matCLM (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext x i
  simp [matCLM_apply, Matrix.toEuclideanLin]

private lemma matCLM_zero :
    matCLM (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext x i
  simp [matCLM_apply, Matrix.toEuclideanLin]

@[simp] theorem matCLM_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matCLM (A + B) = matCLM A + matCLM B := by
  ext x i
  simp [matCLM_apply, map_add]

@[simp] theorem matCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matCLM (A * B) = matCLM A * matCLM B := by
  ext x i
  simp [matCLM_apply, Matrix.toEuclideanLin]

theorem matCLM_adjoint (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (matCLM A).adjoint = matCLM Aᴴ := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, matCLM_apply, matCLM_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Exact Magnus composite propagator (Eq. (14) of `NH_open.tex:172`) on the completed Hilbert
tensor product $\mathbb{C}^2 \hat{\otimes} \mathcal{F}_{\mathrm{sym}}(\ell^2(\mathrm{Fin}\,M;
\mathbb{C}))$:
$$\mathcal{U}_{SE}(t) = P_+ \otimes \mathfrak{D}(\mu(t)) + P_- \otimes \mathfrak{D}(-\mu(t)).$$ -/
def compositePropagatorOp {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ) :
    HilbertTensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (SymFock (EuclideanSpace ℂ (Fin M))) →L[ℂ]
      HilbertTensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (SymFock (EuclideanSpace ℂ (Fin M))) :=
  HilbertTensorProduct.map (matCLM sigmaXProjPlus)
      (weylOp (displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap +
    HilbertTensorProduct.map (matCLM sigmaXProjMinus)
      (weylOp (-displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Action of `compositePropagatorOp` on a pure Hilbert tensor `x ⊗ y`. -/
theorem compositePropagatorOp_tmulH {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) (y : SymFock (EuclideanSpace ℂ (Fin M))) :
    compositePropagatorOp E1 ζ δ ω c t (tmulH ℂ x y) =
      tmulH ℂ (matCLM sigmaXProjPlus x) (weylOp (displacementVec E1 ζ δ ω c t) y) +
        tmulH ℂ (matCLM sigmaXProjMinus x) (weylOp (-displacementVec E1 ζ δ ω c t) y) := by
  simp only [compositePropagatorOp, add_apply, HilbertTensorProduct.map_tmulH]
  rfl

/-- At $t = 0$, `displacementVec` vanishes. -/
@[simp] theorem displacementVec_zero {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) :
    displacementVec E1 ζ δ ω c 0 = 0 := by
  ext i; simp

/-- At $t = 0$, `compositePropagatorOp` reduces to the identity operator. -/
theorem compositePropagatorOp_zero {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) :
    compositePropagatorOp E1 ζ δ ω c 0 = ContinuousLinearMap.id ℂ _ := by
  refine HilbertTensorProduct.ext fun x y ↦ ?_
  rw [compositePropagatorOp_tmulH, displacementVec_zero, neg_zero, weylOp_zero]
  simp only [LinearIsometryEquiv.coe_refl, id_eq, ContinuousLinearMap.id_apply, ← tmulH_add_left,
    ← add_apply, ← matCLM_add, sigmaXProjPlus_add_minus, matCLM_one]

/-- Qubit $|+\rangle$ state in `EuclideanSpace ℂ (Fin 2)`. -/
def plusVec : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm plusKet

/-- Qubit $|-\rangle$ state in `EuclideanSpace ℂ (Fin 2)`. -/
def minusVec : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm minusKet

/-- Action of `compositePropagatorOp` on `plusVec ⊗ y`: it displaces the bath by `+μ(t)`. -/
@[simp] theorem compositePropagatorOp_plusVec {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t : ℝ) (y : SymFock (EuclideanSpace ℂ (Fin M))) :
    compositePropagatorOp E1 ζ δ ω c t (tmulH ℂ plusVec y) =
      tmulH ℂ plusVec (weylOp (displacementVec E1 ζ δ ω c t) y) := by
  rw [compositePropagatorOp_tmulH]
  have hp : matCLM sigmaXProjPlus plusVec = plusVec := by
    ext i; simp [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, plusVec]
  have hm : matCLM sigmaXProjMinus plusVec = 0 := by
    ext i; simp [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, plusVec]
  rw [hp, hm, tmulH_zero_left, add_zero]

/-- Action of `compositePropagatorOp` on `minusVec ⊗ y`: it displaces the bath by `-μ(t)`. -/
@[simp] theorem compositePropagatorOp_minusVec {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t : ℝ) (y : SymFock (EuclideanSpace ℂ (Fin M))) :
    compositePropagatorOp E1 ζ δ ω c t (tmulH ℂ minusVec y) =
      tmulH ℂ minusVec (weylOp (-displacementVec E1 ζ δ ω c t) y) := by
  rw [compositePropagatorOp_tmulH]
  have hp : matCLM sigmaXProjPlus minusVec = 0 := by
    ext i; simp [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, minusVec]
  have hm : matCLM sigmaXProjMinus minusVec = minusVec := by
    ext i; simp [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, minusVec]
  rw [hp, hm, tmulH_zero_left, zero_add]

/-- Adjoint of `compositePropagatorOp` equals `compositePropagatorOp` with negated displacement
(i.e. at time `-t`). -/
theorem compositePropagatorOp_adjoint {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) :
    (compositePropagatorOp E1 ζ δ ω c t).adjoint =
      HilbertTensorProduct.map (matCLM sigmaXProjPlus)
          (weylOp (-displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap +
        HilbertTensorProduct.map (matCLM sigmaXProjMinus)
          (weylOp
            (displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [compositePropagatorOp, map_add, HilbertTensorProduct.adjoint_map,
    HilbertTensorProduct.adjoint_map, matCLM_adjoint, matCLM_adjoint,
    sigmaXProjPlus_conjTranspose, sigmaXProjMinus_conjTranspose, weylOp_adjoint, weylOp_adjoint,
    neg_neg]

private lemma hilbertTensorProduct_proj_unitary_mul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {P Q : H₁ →L[ℂ] H₁} {U V : H₂ →L[ℂ] H₂}
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hsumPQ : P + Q = 1) (hUV : U * V = 1) (hVU : V * U = 1) :
    (HilbertTensorProduct.map P U + HilbertTensorProduct.map Q V) *
      (HilbertTensorProduct.map P V + HilbertTensorProduct.map Q U) = 1 := by
  have hmap0 : ∀ W : H₂ →L[ℂ] H₂, HilbertTensorProduct.map (0 : H₁ →L[ℂ] H₁) W = 0 := fun W ↦ by
    refine HilbertTensorProduct.ext fun x y ↦ ?_
    change HilbertTensorProduct.map (0 : H₁ →L[ℂ] H₁) W (tmulH ℂ x y) = 0
    rw [HilbertTensorProduct.map_tmulH, zero_apply, tmulH_zero_left]
  have hsum : HilbertTensorProduct.map P (1 : H₂ →L[ℂ] H₂) +
      HilbertTensorProduct.map Q (1 : H₂ →L[ℂ] H₂) = 1 := by
    refine HilbertTensorProduct.ext fun x y ↦ ?_
    change HilbertTensorProduct.map P (1 : H₂ →L[ℂ] H₂) (tmulH ℂ x y) +
      HilbertTensorProduct.map Q (1 : H₂ →L[ℂ] H₂) (tmulH ℂ x y) = tmulH ℂ x y
    rw [HilbertTensorProduct.map_tmulH, HilbertTensorProduct.map_tmulH,
      one_apply_eq_self, ← tmulH_add_left]
    change tmulH ℂ ((P + Q) x) y = tmulH ℂ x y
    rw [hsumPQ, one_apply_eq_self]
  rw [add_mul, mul_add, mul_add, ← HilbertTensorProduct.map_mul, ← HilbertTensorProduct.map_mul,
    ← HilbertTensorProduct.map_mul, ← HilbertTensorProduct.map_mul, hPP, hQQ, hPQ, hQP,
    hUV, hVU, hmap0, hmap0, add_zero, zero_add, hsum]

/-- Exact unitarity $\mathcal{U}_{SE}(t)^\dagger \mathcal{U}_{SE}(t) = I$ and
$\mathcal{U}_{SE}(t) \mathcal{U}_{SE}(t)^\dagger = I$ of `compositePropagatorOp` on
$\mathbb{C}^2 \hat{\otimes} \mathcal{F}_{\mathrm{sym}}(\ell^2(\mathrm{Fin}\,M; \mathbb{C}))$
(Eq. (14)). -/
theorem compositePropagatorOp_unitary {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) :
    (compositePropagatorOp E1 ζ δ ω c t).adjoint * compositePropagatorOp E1 ζ δ ω c t = 1 ∧
      compositePropagatorOp E1 ζ δ ω c t * (compositePropagatorOp E1 ζ δ ω c t).adjoint = 1 := by
  have hPP : matCLM sigmaXProjPlus * matCLM sigmaXProjPlus = matCLM sigmaXProjPlus := by
    rw [← matCLM_mul, sigmaXProjPlus_mul_self]
  have hQQ : matCLM sigmaXProjMinus * matCLM sigmaXProjMinus = matCLM sigmaXProjMinus := by
    rw [← matCLM_mul, sigmaXProjMinus_mul_self]
  have hPQ : matCLM sigmaXProjPlus * matCLM sigmaXProjMinus = 0 := by
    rw [← matCLM_mul, sigmaXProjPlus_mul_minus, matCLM_zero]
  have hQP : matCLM sigmaXProjMinus * matCLM sigmaXProjPlus = 0 := by
    rw [← matCLM_mul, sigmaXProjMinus_mul_plus, matCLM_zero]
  have hsumPQ : matCLM sigmaXProjPlus + matCLM sigmaXProjMinus = 1 := by
    rw [← matCLM_add, sigmaXProjPlus_add_minus, matCLM_one]; rfl
  have hWpWm :
      (weylOp (displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap *
        (weylOp (-displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap =
      1 := by
    refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    change weylOp (displacementVec E1 ζ δ ω c t)
      (weylOp (-displacementVec E1 ζ δ ω c t) Ψ) = Ψ
    rw [weylOp_comp_apply, add_neg_cancel, weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
      inner_neg_right, ← RCLike.im_to_complex, map_neg, inner_self_im, neg_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hWmWp :
      (weylOp (-displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap *
        (weylOp (displacementVec E1 ζ δ ω c t)).toContinuousLinearEquiv.toContinuousLinearMap =
      1 := by
    refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    change weylOp (-displacementVec E1 ζ δ ω c t)
      (weylOp (displacementVec E1 ζ δ ω c t) Ψ) = Ψ
    rw [weylOp_comp_apply, neg_add_cancel, weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
      inner_neg_left, ← RCLike.im_to_complex, map_neg, inner_self_im, neg_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  refine ⟨?_, ?_⟩
  · rw [compositePropagatorOp_adjoint, compositePropagatorOp]
    exact hilbertTensorProduct_proj_unitary_mul hPP hQQ hPQ hQP hsumPQ hWmWp hWpWm
  · rw [compositePropagatorOp_adjoint, compositePropagatorOp]
    exact hilbertTensorProduct_proj_unitary_mul hPP hQQ hPQ hQP hsumPQ hWpWm hWmWp

/-- Strong derivative of `compositePropagatorOp` on a product vector `x ⊗ Ψ` with
`Ψ ∈ numberOpSqrt.domain`, matching the Magnus Schrödinger generator `-i H_int(t) + i φ'(t)`. -/
theorem hasDerivAt_compositePropagatorOp {M : ℕ} {E1 ζ δ : ℝ} {ω : Fin M → ℝ}
    (c : Fin M → ℂ) (t : ℝ) (hω : ∀ i, 0 < ω i) (hζ : 0 < ζ) (hδ : 0 < δ)
    (x : EuclideanSpace ℂ (Fin 2))
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin M))).domain) :
    HasDerivAt (fun s : ℝ ↦ compositePropagatorOp E1 ζ δ ω c s (tmulH ℂ x (Ψ : SymFock _)))
      (tmulH ℂ (matCLM sigmaXProjPlus x)
          (weylOp (displacementVec E1 ζ δ ω c t)
              (antiFieldOp ((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t) Ψ) +
            (Complex.I * (magnusPhaseDeriv E1 ζ δ ω c t : ℂ)) •
              weylOp (displacementVec E1 ζ δ ω c t) (Ψ : SymFock _)) +
        tmulH ℂ (matCLM sigmaXProjMinus x)
          (weylOp (-displacementVec E1 ζ δ ω c t)
              (antiFieldOp (-((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t)) Ψ) +
            (Complex.I * (magnusPhaseDeriv E1 ζ δ ω c t : ℂ)) •
              weylOp (-displacementVec E1 ζ δ ω c t) (Ψ : SymFock _))) t := by
  have h1 := hasDerivAt_weylOp_displacementVec (E1 := E1) c t hω hζ hδ Ψ
  have h2_raw := hasDerivAt_weylOp_comp (hasDerivAt_displacementVec (E1 := E1) c t hω hζ hδ).neg Ψ
  have him_eq : (⟪(-displacementVec E1 ζ δ ω c) t,
      -((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t)⟫_ℂ).im =
      magnusPhaseDeriv E1 ζ δ ω c t := by
    change (⟪-displacementVec E1 ζ δ ω c t,
      -((-Complex.I * (E1 : ℂ)) • heisenbergModeVec ζ δ ω c t)⟫_ℂ).im =
      magnusPhaseDeriv E1 ζ δ ω c t
    rw [magnusPhaseDeriv, inner_neg_left, inner_neg_right, neg_neg]
  rw [him_eq] at h2_raw
  let L1 : SymFock (EuclideanSpace ℂ (Fin M)) →L[ℂ]
      HilbertTensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (SymFock (EuclideanSpace ℂ (Fin M))) :=
    { toLinearMap :=
        { toFun := fun y ↦ tmulH ℂ (matCLM sigmaXProjPlus x) y
          map_add' := fun y₁ y₂ ↦ tmulH_add_right _ _ _
          map_smul' := fun k y ↦ tmulH_smul_right _ _ _ }
      cont := continuous_tmulH.comp (continuous_const.prodMk continuous_id) }
  let L2 : SymFock (EuclideanSpace ℂ (Fin M)) →L[ℂ]
      HilbertTensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (SymFock (EuclideanSpace ℂ (Fin M))) :=
    { toLinearMap :=
        { toFun := fun y ↦ tmulH ℂ (matCLM sigmaXProjMinus x) y
          map_add' := fun y₁ y₂ ↦ tmulH_add_right _ _ _
          map_smul' := fun k y ↦ tmulH_smul_right _ _ _ }
      cont := continuous_tmulH.comp (continuous_const.prodMk continuous_id) }
  have hd1 := (L1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have hd2 := (L2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2_raw
  simp only [compositePropagatorOp_tmulH]
  exact hd1.add hd2

/-! ### 3. Thermal Partial Trace Derivation of the Reduced Qubit State (Eq. (16)) -/

/-- Multi-mode bosonic thermal Gibbs probability weight
$\prod_{j=0}^{M-1} (1 - e^{-\beta \omega_j}) e^{-n_j \beta \omega_j}$. -/
def bathGibbsWeight {M : ℕ} (β : ℝ) (ω : Fin M → ℝ) (n : Fin M → ℕ) : ℝ :=
  ∏ j : Fin M, (1 - Real.exp (-(β * ω j))) * Real.exp (-((n j : ℝ) * (β * ω j)))

/-- Definitional unfolding of `bathGibbsWeight`. -/
theorem bathGibbsWeight_def {M : ℕ} (β : ℝ) (ω : Fin M → ℝ) (n : Fin M → ℕ) :
    bathGibbsWeight β ω n =
      ∏ j : Fin M, (1 - Real.exp (-(β * ω j))) * Real.exp (-((n j : ℝ) * (β * ω j))) := by rfl

/-- Partial trace over the bosonic bath of the evolved basis operator
$\mathcal{U}_{SE}(t) (|e_a\rangle\langle e_b| \otimes |n\rangle\langle n|)
\mathcal{U}_{SE}^\dagger(t)$ via `ContinuousLinearMap.partialTraceSnd`. -/
def evolvedBasisPartialTrace {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) (n : Fin M → ℕ) (a b : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearMap.partialTraceSnd
    (compositePropagatorOp E1 ζ δ ω c t
      (InnerProductSpace.tmulH ℂ (EuclideanSpace.single a 1)
        (SymmetricFock.fockOccupationBasis M n)))
    (compositePropagatorOp E1 ζ δ ω c t
      (InnerProductSpace.tmulH ℂ (EuclideanSpace.single b 1)
        (SymmetricFock.fockOccupationBasis M n)))

/-- Definitional unfolding of `evolvedBasisPartialTrace`. -/
theorem evolvedBasisPartialTrace_def {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) (n : Fin M → ℕ) (a b : Fin 2) :
    evolvedBasisPartialTrace E1 ζ δ ω c t n a b =
      ContinuousLinearMap.partialTraceSnd
        (compositePropagatorOp E1 ζ δ ω c t
          (InnerProductSpace.tmulH ℂ (EuclideanSpace.single a 1)
            (SymmetricFock.fockOccupationBasis M n)))
        (compositePropagatorOp E1 ζ δ ω c t
          (InnerProductSpace.tmulH ℂ (EuclideanSpace.single b 1)
            (SymmetricFock.fockOccupationBasis M n))) := by rfl

/-- Exact reduced qubit operator
$\mathrm{Tr}_E\{\mathcal{U}_{SE}(t) (\rho_S(0) \otimes \rho_E(T))
\mathcal{U}_{SE}^\dagger(t)\}$ on `EuclideanSpace ℂ (Fin 2)`. -/
def thermalReducedOp {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ∑' n : Fin M → ℕ, (bathGibbsWeight β ω n : ℂ) •
    ∑ a : Fin 2, ∑ b : Fin 2, ρS a b • evolvedBasisPartialTrace E1 ζ δ ω c t n a b

/-- Definitional unfolding of `thermalReducedOp`. -/
theorem thermalReducedOp_def {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    thermalReducedOp E1 ζ δ β ω c t ρS =
      ∑' n : Fin M → ℕ, (bathGibbsWeight β ω n : ℂ) •
        ∑ a : Fin 2, ∑ b : Fin 2, ρS a b • evolvedBasisPartialTrace E1 ζ δ ω c t n a b := by
  rfl

/-- Exact thermal partial trace $\rho_S(t) = \mathrm{Tr}_E\{\mathcal{U}_{SE}(t)
(\rho_S(0) \otimes \rho_E(T)) \mathcal{U}_{SE}^\dagger(t)\}$ of Eq. (16) (`NH_open.tex:181`),
computed directly as the computational-basis matrix of `thermalReducedOp`. -/
def reducedQubitState {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    ⟪EuclideanSpace.single i 1,
      thermalReducedOp E1 ζ δ β ω c t ρS (EuclideanSpace.single j 1)⟫_ℂ)

/-- Definitional unfolding of `reducedQubitState`. -/
theorem reducedQubitState_def {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    reducedQubitState E1 ζ δ β ω c t ρS =
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        ⟪EuclideanSpace.single i 1,
          thermalReducedOp E1 ζ δ β ω c t ρS (EuclideanSpace.single j 1)⟫_ℂ) := by rfl

private lemma evolvedBasisPartialTrace_eq {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) (n : Fin M → ℕ) (a b : Fin 2) :
    let μ := displacementVec E1 ζ δ ω c t
    let ket := fockOccupationBasis M n
    let ea : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single a 1
    let eb : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single b 1
    let cn := ⟪ket, weylOp ((2 : ℂ) • μ) ket⟫_ℂ
    evolvedBasisPartialTrace E1 ζ δ ω c t n a b =
      rankOne ℂ (matCLM sigmaXProjPlus ea) (matCLM sigmaXProjPlus eb) +
        rankOne ℂ (matCLM sigmaXProjMinus ea) (matCLM sigmaXProjMinus eb) +
        cn • rankOne ℂ (matCLM sigmaXProjPlus ea) (matCLM sigmaXProjMinus eb) +
        star cn • rankOne ℂ (matCLM sigmaXProjMinus ea) (matCLM sigmaXProjPlus eb) := by
  intro μ ket ea eb cn
  rw [evolvedBasisPartialTrace_def, compositePropagatorOp_tmulH, compositePropagatorOp_tmulH]
  rw [ContinuousLinearMap.partialTraceSnd_add_left,
    ContinuousLinearMap.partialTraceSnd_add_right,
    ContinuousLinearMap.partialTraceSnd_add_right]
  simp only [tmulH_def, ContinuousLinearMap.partialTraceSnd_coe_tmul]
  have hdiag_pos : ⟪weylOp μ ket, weylOp μ ket⟫_ℂ = 1 := by
    rw [(weylOp μ).inner_map_map]
    exact (orthonormal_iff_ite.mp (fockOccupationBasis M).orthonormal n n).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have hdiag_neg : ⟪weylOp (-μ) ket, weylOp (-μ) ket⟫_ℂ = 1 := by
    rw [(weylOp (-μ)).inner_map_map]
    exact (orthonormal_iff_ite.mp (fockOccupationBasis M).orthonormal n n).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have hcross_pos : ⟪weylOp (-μ) ket, weylOp μ ket⟫_ℂ = cn := by
    dsimp [cn]
    rw [← (weylOp μ).inner_map_map]
    have hinv : weylOp μ (weylOp (-μ) ket) = ket := by
      rw [weylOp_comp_apply, add_neg_cancel, weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
        inner_neg_right, ← RCLike.im_to_complex, map_neg, inner_self_im, neg_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    rw [hinv, weylOp_two_smul]
  have hcross_neg : ⟪weylOp μ ket, weylOp (-μ) ket⟫_ℂ = star cn := by
    rw [← inner_conj_symm, hcross_pos]
    rfl
  rw [hdiag_pos, hdiag_neg, hcross_pos, hcross_neg, one_smul, one_smul]
  abel

private lemma inner_single_matCLM (A : Matrix (Fin 2) (Fin 2) ℂ) (i a : Fin 2) :
    ⟪EuclideanSpace.single i 1, matCLM A (EuclideanSpace.single a 1)⟫_ℂ = A i a := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, matCLM_apply]
  have hs : ∀ k : Fin 2, (EuclideanSpace.single a (1 : ℂ)).ofLp k = if k = a then 1 else 0 :=
    PiLp.single_apply 2 ℂ a 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, hs]
  fin_cases a <;> simp

private lemma inner_sum_rankOne_matCLM (A B : Matrix (Fin 2) (Fin 2) ℂ) (hB : Bᴴ = B)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ⟪EuclideanSpace.single i 1,
      (∑ a : Fin 2, ∑ b : Fin 2, ρS a b •
        rankOne ℂ (matCLM A (EuclideanSpace.single a 1))
          (matCLM B (EuclideanSpace.single b 1)))
        (EuclideanSpace.single j 1)⟫_ℂ =
      (A * CStarMatrix.ofMatrix.symm ρS * B) i j := by
  simp only [sum_apply, smul_apply, rankOne_apply, inner_sum, inner_smul_right]
  have hterm : ∀ a b : Fin 2,
      ρS a b * (⟪matCLM B (EuclideanSpace.single b 1), EuclideanSpace.single j 1⟫_ℂ *
          ⟪EuclideanSpace.single i 1, matCLM A (EuclideanSpace.single a 1)⟫_ℂ) =
        A i a * CStarMatrix.ofMatrix.symm ρS a b * B b j := fun a b ↦ by
    rw [inner_single_matCLM, ← inner_conj_symm, inner_single_matCLM]
    have hBbj : starRingEnd ℂ (B j b) = B b j := by
      change star (B j b) = B b j; rw [← Matrix.conjTranspose_apply, hB]
    rw [hBbj, CStarMatrix.ofMatrix_symm_apply]; ring
  calc ∑ a : Fin 2, ∑ b : Fin 2,
        ρS a b * (⟪matCLM B (EuclideanSpace.single b 1), EuclideanSpace.single j 1⟫_ℂ *
          ⟪EuclideanSpace.single i 1, matCLM A (EuclideanSpace.single a 1)⟫_ℂ)
      = ∑ a : Fin 2, ∑ b : Fin 2, A i a * CStarMatrix.ofMatrix.symm ρS a b * B b j :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hterm a b
    _ = ∑ b : Fin 2, (∑ a : Fin 2, A i a * CStarMatrix.ofMatrix.symm ρS a b) * B b j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]
    _ = (A * CStarMatrix.ofMatrix.symm ρS * B) i j := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.mul_apply]

private lemma singleContraction_one_eq_id (ha : ‖(1 : ℂ)‖ ≤ 1) :
    SymmetricFock.singleContraction 1 ha = ContinuousLinearMap.id ℂ _ :=
  SymmetricFock.clm_ext_fockBasis 1 fun n ↦ by
    rw [SymmetricFock.singleContraction_apply_basis, one_pow, one_smul,
      ContinuousLinearMap.id_apply]

private lemma inner_singleModeKet_weylOp_eq_inner_fockKet (m : ℕ) (w : ℂ) :
    ⟪SymmetricFock.singleModeKet m,
      weylOp (SymmetricFock.singleModeVec w) (SymmetricFock.singleModeKet m)⟫_ℂ =
      ⟪fockKet m, weylOp w (fockKet m)⟫_ℂ := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by norm_num
  have hker := SymmetricFock.inner_singleModeKet_kernel 1 1 h1 h1 w 0 m
  rw [singleContraction_one_eq_id h1] at hker
  have h0 : SymmetricFock.singleModeVec 0 = 0 := by
    rw [← zero_mul (0 : ℂ), ← SymmetricFock.singleModeVec_smul, zero_smul]
  simp only [ContinuousLinearMap.id_apply, h0, weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
    zero_div, sub_zero, star_zero, mul_zero, one_mul, one_pow] at hker
  rw [hker, inner_fockKet_weylOp_fockKet]
  refine congrArg₂ (· * ·) (by rw [neg_div]) ?_
  have hw : (0 + w) * -(0 + star w) = -((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [zero_add, zero_add, mul_neg, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [← Finset.sum_range_reflect (fun k ↦
    (m.choose k : ℂ) * ((-((‖w‖ ^ 2 : ℝ) : ℂ)) ^ (m - k) / ((m - k).factorial : ℂ))) (m + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hrle, Nat.choose_symm hrle, hw]; ring

private lemma inner_expVec_singleModeVec_eq (z₁ z₂ w : ℂ) :
    ⟪expVec (SymmetricFock.singleModeVec z₁),
        weylOp (SymmetricFock.singleModeVec w) (expVec (SymmetricFock.singleModeVec z₂))⟫_ℂ =
      ⟪expVec z₁, weylOp w (expVec z₂)⟫_ℂ := by
  simp only [weylOp_expVec, inner_smul_right, inner_expVec, SymmetricFock.singleModeVec_add,
    SymmetricFock.norm_sq_singleModeVec, SymmetricFock.inner_singleModeVec]
  simp [RCLike.inner_apply, mul_comm]

private lemma inner_fockOccupationBasis_weylOp_eq_prod {M : ℕ} (n : Fin M → ℕ)
    (ν : EuclideanSpace ℂ (Fin M)) :
    ⟪SymmetricFock.fockOccupationBasis M n,
        weylOp ν (SymmetricFock.fockOccupationBasis M n)⟫_ℂ =
      ∏ j : Fin M, ⟪fockKet (n j), weylOp (ν j) (fockKet (n j))⟫_ℂ := by
  let T : SymFock (EuclideanSpace ℂ (Fin M)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin M)) :=
    (weylOp ν).toContinuousLinearEquiv.toContinuousLinearMap
  let Tj : Fin M →
      (SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1))) :=
    fun j ↦
      (weylOp (SymmetricFock.singleModeVec (ν j))).toContinuousLinearEquiv.toContinuousLinearMap
  have hker : ∀ s t : Fin M → ℝ,
      ⟪expVec (SymmetricFock.realModeVec M s), T (expVec (SymmetricFock.realModeVec M t))⟫_ℂ =
        ∏ j : Fin M, ⟪expVec (SymmetricFock.singleModeVec (s j : ℂ)),
            Tj j (expVec (SymmetricFock.singleModeVec (t j : ℂ)))⟫_ℂ := fun s t ↦ by
    change ⟪expVec (SymmetricFock.realModeVec M s),
        weylOp ν (expVec (SymmetricFock.realModeVec M t))⟫_ℂ =
      ∏ j : Fin M, ⟪expVec (SymmetricFock.singleModeVec (s j : ℂ)),
          weylOp (SymmetricFock.singleModeVec (ν j))
            (expVec (SymmetricFock.singleModeVec (t j : ℂ)))⟫_ℂ
    rw [inner_expVec_weylOp_expVec_pi]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [SymmetricFock.realModeVec_ofLp]
      exact (inner_expVec_singleModeVec_eq (s j : ℂ) (t j : ℂ) (ν j)).symm
  have hfac := SymmetricFock.eq_prod_inner_fockOccupationBasis_of_expVec M T Tj hker n n
  change ⟪SymmetricFock.fockOccupationBasis M n,
      weylOp ν (SymmetricFock.fockOccupationBasis M n)⟫_ℂ = _ at hfac
  rw [hfac]
  exact Finset.prod_congr rfl fun j _ ↦ inner_singleModeKet_weylOp_eq_inner_fockKet (n j) (ν j)

private def finFunSuccEquiv' (k : ℕ) : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) where
  toFun n := (n 0, fun j ↦ n j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv n := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp

private lemma hasSum_prod_fintype_fin_c (k : ℕ) (f : Fin k → ℕ → ℂ) (S : Fin k → ℂ)
    (hnorm : ∀ j : Fin k, Summable (fun m : ℕ ↦ ‖f j m‖))
    (hhas : ∀ j : Fin k, HasSum (f j) (S j)) :
    Summable (fun n : Fin k → ℕ ↦ ‖∏ j : Fin k, f j (n j)‖) ∧
      HasSum (fun n : Fin k → ℕ ↦ ∏ j : Fin k, f j (n j)) (∏ j : Fin k, S j) := by
  induction k with
  | zero =>
    refine ⟨(hasSum_single (0 : Fin 0 → ℕ) fun n hn ↦
        False.elim (hn (funext fun i ↦ Fin.elim0 i))).summable, ?_⟩
    simpa only [Fin.prod_univ_zero] using
      hasSum_single (f := fun n : Fin 0 → ℕ ↦ ∏ j : Fin 0, f j (n j))
        (0 : Fin 0 → ℕ) fun n hn ↦ False.elim (hn (funext fun i ↦ Fin.elim0 i))
  | succ k ih =>
    rcases ih (fun j ↦ f j.succ) (fun j ↦ S j.succ) (fun j ↦ hnorm j.succ)
      (fun j ↦ hhas j.succ) with ⟨hnorm_tail, hhas_tail⟩
    have hprod_norm : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        ‖f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)‖) :=
      (summable_mul_of_summable_norm (hnorm 0) hnorm_tail).norm
    have hcongr_prod : ∀ p : ℕ × (Fin k → ℕ),
        (∏ j : Fin (k + 1), f j ((finFunSuccEquiv' k).symm p j)) =
          f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := fun ⟨m, n'⟩ ↦ by
      change (∏ j : Fin (k + 1), f j (Fin.cons (α := fun _ ↦ ℕ) m n' j)) = _
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    have hnorm_succ : Summable (fun n : Fin (k + 1) → ℕ ↦ ‖∏ j : Fin (k + 1), f j (n j)‖) :=
      (finFunSuccEquiv' k).symm.summable_iff.mp
        (hprod_norm.congr fun p ↦ by dsimp only [Function.comp_apply]; rw [hcongr_prod p])
    refine ⟨hnorm_succ, ?_⟩
    have htsum_eq : (∑' n : Fin (k + 1) → ℕ, ∏ j : Fin (k + 1), f j (n j)) =
        ∏ j : Fin (k + 1), S j := by
      rw [← (finFunSuccEquiv' k).symm.tsum_eq]
      simp_rw [hcongr_prod]
      rw [← tsum_mul_tsum_of_summable_norm (hnorm 0) hnorm_tail,
        (hhas 0).tsum_eq, hhas_tail.tsum_eq, Fin.prod_univ_succ]
    exact htsum_eq ▸ (Summable.of_norm hnorm_succ).hasSum

private lemma bathGibbsWeight_eq_prod {M : ℕ} (β : ℝ) (ω : Fin M → ℝ) (n : Fin M → ℕ) :
    (bathGibbsWeight β ω n : ℂ) =
      ∏ j : Fin M, ((1 - Real.exp (-β * ω j) : ℝ) : ℂ) *
        ((Real.exp (-β * ω j) : ℝ) : ℂ) ^ (n j) := by
  rw [bathGibbsWeight_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hexp : Real.exp (-((n j : ℝ) * (β * ω j))) = (Real.exp (-β * ω j)) ^ (n j) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [show -(β * ω j) = -β * ω j by ring, hexp, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma hasSum_bathGibbsWeight_mul_inner_weylOp {M : ℕ} {β : ℝ} {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (ν : EuclideanSpace ℂ (Fin M)) :
    Summable (fun n : Fin M → ℕ ↦ ‖(bathGibbsWeight β ω n : ℂ) *
        ⟪fockOccupationBasis M n, weylOp ν (fockOccupationBasis M n)⟫_ℂ‖) ∧
      HasSum (fun n : Fin M → ℕ ↦ (bathGibbsWeight β ω n : ℂ) *
          ⟪fockOccupationBasis M n, weylOp ν (fockOccupationBasis M n)⟫_ℂ)
        (multiModeThermalWigner β ω fun j ↦ ν j) := by
  let f : Fin M → ℕ → ℂ := fun j m ↦ ((1 - Real.exp (-β * ω j) : ℝ) : ℂ) *
    (((Real.exp (-β * ω j) : ℝ) : ℂ) ^ m * ⟪fockKet m, weylOp (ν j) (fockKet m)⟫_ℂ)
  let S : Fin M → ℂ := fun j ↦
    thermalExpectation β (ω j) (weylOp (ν j)).toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm : ∀ j : Fin M, Summable (fun m : ℕ ↦ ‖f j m‖) := fun j ↦ by
    have hr0 : 0 ≤ Real.exp (-β * ω j) := (Real.exp_pos _).le
    have hr1 : Real.exp (-β * ω j) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hω j])
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖((1 - Real.exp (-β * ω j) : ℝ) : ℂ)‖)
    dsimp [f]; simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hinner : ‖⟪fockKet m, weylOp (ν j) (fockKet m)⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪fockKet m, weylOp (ν j) (fockKet m)⟫_ℂ‖
          ≤ ‖fockKet m‖ * ‖weylOp (ν j) (fockKet m)‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [(weylOp (ν j)).norm_map, norm_fockKet, mul_one]
    calc ‖1 - Real.exp (-β * ω j)‖ *
          (Real.exp (-β * ω j) ^ m * ‖⟪fockKet m, weylOp (ν j) (fockKet m)⟫_ℂ‖)
        ≤ ‖1 - Real.exp (-β * ω j)‖ * (Real.exp (-β * ω j) ^ m * 1) := by gcongr
      _ = ‖1 - Real.exp (-β * ω j)‖ * Real.exp (-β * ω j) ^ m := by rw [mul_one]
  have hhas : ∀ j : Fin M, HasSum (f j) (S j) := fun j ↦ by
    dsimp [S]; rw [thermalExpectation_def]
    exact (summable_thermal_diag (mul_pos hβ (hω j)) _).hasSum.mul_left _
  rcases hasSum_prod_fintype_fin_c M f S hnorm hhas with ⟨hn, hh⟩
  have hcongr : ∀ n : Fin M → ℕ, (bathGibbsWeight β ω n : ℂ) *
        ⟪fockOccupationBasis M n, weylOp ν (fockOccupationBasis M n)⟫_ℂ = ∏ j : Fin M, f j (n j) :=
    fun n ↦ by
      rw [bathGibbsWeight_eq_prod, inner_fockOccupationBasis_weylOp_eq_prod,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by dsimp [f]; ring
  refine ⟨hn.congr fun n ↦ by rw [hcongr n], ?_⟩
  rw [multiModeThermalWigner_def]
  exact hh.congr_fun fun n ↦ hcongr n

private lemma hasSum_bathGibbsWeight_complex {M : ℕ} {β : ℝ} {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) :
    Summable (fun n : Fin M → ℕ ↦ ‖(bathGibbsWeight β ω n : ℂ)‖) ∧
      HasSum (fun n : Fin M → ℕ ↦ (bathGibbsWeight β ω n : ℂ)) 1 := by
  have h := hasSum_bathGibbsWeight_mul_inner_weylOp hβ hω (0 : EuclideanSpace ℂ (Fin M))
  have h1 : ∀ n : Fin M → ℕ,
      ⟪fockOccupationBasis M n,
        weylOp (0 : EuclideanSpace ℂ (Fin M)) (fockOccupationBasis M n)⟫_ℂ = 1 := fun n ↦ by
    simp only [weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq]
    exact (orthonormal_iff_ite.mp (fockOccupationBasis M).orthonormal n n).trans
      (ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne)
  have h0 : (fun j : Fin M ↦ (0 : EuclideanSpace ℂ (Fin M)) j) = 0 := by ext; simp
  simp_rw [h1, mul_one, h0, multiModeThermalWigner_zero hβ hω] at h; exact h

private lemma evolvedBasisPartialTrace_sum_split {M : ℕ} (E1 ζ δ : ℝ) (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t : ℝ) (n : Fin M → ℕ) (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    let cn := ⟪fockOccupationBasis M n,
      weylOp ((2 : ℂ) • displacementVec E1 ζ δ ω c t) (fockOccupationBasis M n)⟫_ℂ
    let rk (A B : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :=
      rankOne ℂ (matCLM A (EuclideanSpace.single a 1)) (matCLM B (EuclideanSpace.single b 1))
    (∑ a : Fin 2, ∑ b : Fin 2, ρS a b • evolvedBasisPartialTrace E1 ζ δ ω c t n a b) =
      (∑ a : Fin 2, ∑ b : Fin 2, ρS a b • rk sigmaXProjPlus sigmaXProjPlus a b) +
        (∑ a : Fin 2, ∑ b : Fin 2, ρS a b • rk sigmaXProjMinus sigmaXProjMinus a b) +
        cn • (∑ a : Fin 2, ∑ b : Fin 2, ρS a b • rk sigmaXProjPlus sigmaXProjMinus a b) +
        star cn • (∑ a : Fin 2, ∑ b : Fin 2, ρS a b • rk sigmaXProjMinus sigmaXProjPlus a b) := by
  intro cn rk
  have h1 : ∀ a b : Fin 2, ρS a b • evolvedBasisPartialTrace E1 ζ δ ω c t n a b =
      ρS a b • rk sigmaXProjPlus sigmaXProjPlus a b +
        ρS a b • rk sigmaXProjMinus sigmaXProjMinus a b +
        ρS a b • (cn • rk sigmaXProjPlus sigmaXProjMinus a b) +
        ρS a b • (star cn • rk sigmaXProjMinus sigmaXProjPlus a b) := fun a b ↦ by
    rw [evolvedBasisPartialTrace_eq, smul_add, smul_add, smul_add]
  simp_rw [h1, Finset.sum_add_distrib, Finset.smul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [smul_smul, smul_smul, mul_comm]

private lemma summable_thermalReducedOp_term {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    Summable fun n : Fin M → ℕ ↦ (bathGibbsWeight β ω n : ℂ) •
      ∑ a : Fin 2, ∑ b : Fin 2, ρS a b • evolvedBasisPartialTrace E1 ζ δ ω c t n a b := by
  let μ := displacementVec E1 ζ δ ω c t
  let cn : (Fin M → ℕ) → ℂ := fun n ↦
    ⟪fockOccupationBasis M n, weylOp ((2 : ℂ) • μ) (fockOccupationBasis M n)⟫_ℂ
  let rk (A B : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :=
    rankOne ℂ (matCLM A (EuclideanSpace.single a 1)) (matCLM B (EuclideanSpace.single b 1))
  let B : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, ‖ρS a b‖ *
    (‖rk sigmaXProjPlus sigmaXProjPlus a b‖ + ‖rk sigmaXProjMinus sigmaXProjMinus a b‖ +
      ‖rk sigmaXProjPlus sigmaXProjMinus a b‖ + ‖rk sigmaXProjMinus sigmaXProjPlus a b‖)
  have hcn_norm : ∀ n : Fin M → ℕ, ‖cn n‖ ≤ 1 := fun n ↦ by
    calc ‖cn n‖ ≤ ‖fockOccupationBasis M n‖ * ‖weylOp ((2 : ℂ) • μ) (fockOccupationBasis M n)‖ :=
          norm_inner_le_norm _ _
      _ = 1 := by rw [(weylOp ((2 : ℂ) • μ)).norm_map, (fockOccupationBasis M).orthonormal.1 n,
          mul_one]
  have hC : ∀ n : Fin M → ℕ,
      ‖∑ a : Fin 2, ∑ b : Fin 2, ρS a b • evolvedBasisPartialTrace E1 ζ δ ω c t n a b‖ ≤ B :=
    fun n ↦ (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b _ ↦ by
        rw [norm_smul, evolvedBasisPartialTrace_eq]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h1 : ‖rk sigmaXProjPlus sigmaXProjPlus a b + rk sigmaXProjMinus sigmaXProjMinus a b +
              cn n • rk sigmaXProjPlus sigmaXProjMinus a b‖ ≤
            ‖rk sigmaXProjPlus sigmaXProjPlus a b‖ + ‖rk sigmaXProjMinus sigmaXProjMinus a b‖ +
              ‖rk sigmaXProjPlus sigmaXProjMinus a b‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
          rw [norm_smul]; simpa using mul_le_mul_of_nonneg_right (hcn_norm n) (norm_nonneg _)
        have h2 : ‖star (cn n) • rk sigmaXProjMinus sigmaXProjPlus a b‖ ≤
            ‖rk sigmaXProjMinus sigmaXProjPlus a b‖ := by
          rw [norm_smul, norm_star]; simpa using mul_le_mul_of_nonneg_right (hcn_norm n)
            (norm_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
  refine Summable.of_norm_bounded ((hasSum_bathGibbsWeight_complex hβ hω).1.mul_right B) fun n ↦ ?_
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

/-- **Exact derivation of Eq. (16) (`NH_open.tex:181`) from `compositePropagatorOp`**:
tracing out the thermal bosonic bath via `ContinuousLinearMap.partialTraceSnd` reduces
$\mathcal{U}_{SE}(t)(\rho_S(0) \otimes \rho_E(T))\mathcal{U}_{SE}^\dagger(t)$ to the
$\sigma_x$-eigenbasis dephasing channel with off-diagonal coherence factor
$\gamma(t) = \prod_i \langle \mathfrak{D}(2\mu_i(t)) \rangle_{\rho_{E,i}(T)}$. -/
theorem reducedQubitState_eq_sigmaX_decomp {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    reducedQubitState E1 ζ δ β ω c t ρS =
      let γ : ℂ := multiModeThermalWigner β ω
        (fun i ↦ (2 : ℂ) * displacementCoeff E1 ζ δ (ω i) (c i) t)
      CStarMatrix.ofMatrix
        (sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus +
          sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus +
          γ • (sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus) +
          star γ • (sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus)) := by
  let μ := displacementVec E1 ζ δ ω c t
  let cn : (Fin M → ℕ) → ℂ := fun n ↦
    ⟪fockOccupationBasis M n, weylOp ((2 : ℂ) • μ) (fockOccupationBasis M n)⟫_ℂ
  let term : (Fin M → ℕ) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun n ↦ (bathGibbsWeight β ω n : ℂ) •
      ∑ a : Fin 2, ∑ b : Fin 2, ρS a b • evolvedBasisPartialTrace E1 ζ δ ω c t n a b
  have hw_complex := hasSum_bathGibbsWeight_complex hβ hω
  have hnu : (fun j : Fin M ↦ ((2 : ℂ) • μ) j) =
      fun j ↦ (2 : ℂ) * displacementCoeff E1 ζ δ (ω j) (c j) t := by ext j; simp [μ]
  have hwig := hasSum_bathGibbsWeight_mul_inner_weylOp hβ hω ((2 : ℂ) • μ)
  rw [hnu] at hwig
  have hw_sum := Summable.of_norm hw_complex.1
  have hcn_sum := Summable.of_norm hwig.1
  have hcn_star_sum :
      Summable (fun n : Fin M → ℕ ↦ (bathGibbsWeight β ω n : ℂ) * star (cn n)) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).summable hcn_sum).congr fun n ↦ by
      change starRingEnd ℂ ((bathGibbsWeight β ω n : ℂ) * cn n) = _
      rw [map_mul, Complex.conj_ofReal]; rfl
  have htsum_cn_star : (∑' n : Fin M → ℕ, (bathGibbsWeight β ω n : ℂ) * star (cn n)) =
      star (multiModeThermalWigner β ω
        (fun i ↦ (2 : ℂ) * displacementCoeff E1 ζ δ (ω i) (c i) t)) := by
    have hmap := (Complex.conjCLE : ℂ →L[ℝ] ℂ).map_tsum hcn_sum
    have hcongr : ∀ n : Fin M → ℕ, (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        ((bathGibbsWeight β ω n : ℂ) * cn n) = (bathGibbsWeight β ω n : ℂ) * star (cn n) :=
      fun n ↦ by
        change starRingEnd ℂ ((bathGibbsWeight β ω n : ℂ) * cn n) = _
        rw [map_mul, Complex.conj_ofReal]; rfl
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∑' n, (bathGibbsWeight β ω n : ℂ) * cn n) =
      ∑' n, (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((bathGibbsWeight β ω n : ℂ) * cn n) at hmap
    rw [tsum_congr hcongr] at hmap
    rw [← hmap, hwig.2.tsum_eq]
    rfl
  rw [reducedQubitState_def]; dsimp only; ext i j
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  let L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ] ℂ :=
    (innerSL ℂ (EuclideanSpace.single i 1)).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace.single j 1))
  change L (thermalReducedOp E1 ζ δ β ω c t ρS) = _
  rw [thermalReducedOp_def, L.map_tsum (summable_thermalReducedOp_term E1 ζ δ β hβ hω c t ρS)]
  let Mpp := (sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus) i j
  let Mmm := (sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus) i j
  let Mpm := (sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus) i j
  let Mmp := (sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus) i j
  have hL_term : ∀ n : Fin M → ℕ, L (term n) =
      (bathGibbsWeight β ω n : ℂ) * Mpp + (bathGibbsWeight β ω n : ℂ) * Mmm +
        ((bathGibbsWeight β ω n : ℂ) * cn n) * Mpm +
        ((bathGibbsWeight β ω n : ℂ) * star (cn n)) * Mmp := fun n ↦ by
    dsimp only [L, term, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply]
    rw [smul_apply, inner_smul_right, evolvedBasisPartialTrace_sum_split]
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
    rw [inner_sum_rankOne_matCLM sigmaXProjPlus sigmaXProjPlus sigmaXProjPlus_conjTranspose,
      inner_sum_rankOne_matCLM sigmaXProjMinus sigmaXProjMinus sigmaXProjMinus_conjTranspose,
      inner_sum_rankOne_matCLM sigmaXProjPlus sigmaXProjMinus sigmaXProjMinus_conjTranspose,
      inner_sum_rankOne_matCLM sigmaXProjMinus sigmaXProjPlus sigmaXProjPlus_conjTranspose]
    dsimp only [Mpp, Mmm, Mpm, Mmp]; ring
  rw [tsum_congr hL_term,
    Summable.tsum_add (((hw_sum.mul_right Mpp).add (hw_sum.mul_right Mmm)).add
      (hcn_sum.mul_right Mpm)) (hcn_star_sum.mul_right Mmp),
    Summable.tsum_add ((hw_sum.mul_right Mpp).add (hw_sum.mul_right Mmm)) (hcn_sum.mul_right Mpm),
    Summable.tsum_add (hw_sum.mul_right Mpp) (hw_sum.mul_right Mmm),
    tsum_mul_right, tsum_mul_right, tsum_mul_right, tsum_mul_right,
    hw_complex.2.tsum_eq, hwig.2.tsum_eq, htsum_cn_star, one_mul, one_mul]

end Papers.arxiv_2511_09990

end
