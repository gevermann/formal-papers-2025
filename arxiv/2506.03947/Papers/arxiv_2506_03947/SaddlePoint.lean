module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Selime Gürol, John W.
   Pearson, Anthony T. Weaver, "Block Alpha-Circulant Preconditioners for All-at-Once
   Diffusion-Based Covariance Operators", arXiv:2506.03947, https://arxiv.org/abs/2506.03947.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_03947.Defs
import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Real Saddle-Point Reformulation and MINRES Spectral Analysis

Formalizes Section 4 of `arXiv:2506.03947`: the equivalence between each complex shifted inner
problem $(A - \lambda_j I_n) x_j = b_j$ and the $2n \times 2n$ real generalized saddle-point
system $\mathcal{S} \begin{pmatrix} \Re x_j \\ -\Im x_j \end{pmatrix} =
\begin{pmatrix} -\Im b_j \\ \Re b_j \end{pmatrix}$ (Eq. `eq:saddlesystem`), together with a
sign-normalized reformulation handling lower-half-plane roots $\Im(\lambda_j) < 0$; positive
definiteness of the block-diagonal MINRES preconditioner $\mathcal{P}_D$ (Eq. `eq:minresprecond`)
and indefiniteness of $\mathcal{S}$; the eigenvalue localization theorem
$\sigma(\mathcal{P}_D^{-1}\mathcal{S}) \subset (-1, -1/\sqrt{2}] \cup [1/\sqrt{2}, 1)$
(Theorem 5 of Section 4, including reality of all complex eigenvalues, a self-contained proof of
the Pearson–Wathen spectral bound, and diagonalizability); specialization to shifted blocks
$B_j = A - \lambda_j I_n$; and sharpness of the lower endpoint $\pm 1/\sqrt{2}$ when $\Phi = \Psi$.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_03947.complex_shifted_mulVec_iff_saddleSystem`: equivalence between the
  complex shifted linear system $(A - \lambda I) x = b$ and the real saddle-point system.
- `Papers.arxiv_2506_03947.complex_shifted_mulVec_iff_saddleSystem_abs`: sign-normalized
  real saddle-point equivalence using $|\Im(\lambda)| I_n$.
- `Papers.arxiv_2506_03947.shiftedBlock_mulVec_iff_saddleSystem`,
  `Papers.arxiv_2506_03947.shiftedBlock_mulVec_iff_saddleSystem_abs`: specializations to
  `shiftedBlock ℓ α A j`.
- `Papers.arxiv_2506_03947.saddlePrecond_posDef`,
  `Papers.arxiv_2506_03947.isUnit_saddlePrecond`,
  `Papers.arxiv_2506_03947.saddlePrecond_inv`: positive definiteness and block inverse of
  $\mathcal{P}_D$.
- `Papers.arxiv_2506_03947.saddleSystem_isIndefinite`: indefiniteness of $\mathcal{S}$.
- `Papers.arxiv_2506_03947.saddlePrecond_inv_mul_saddleSystem_eigenvalue_real`: reality of all
  complex eigenvalues of $\mathcal{P}_D^{-1}\mathcal{S}$.
- `Papers.arxiv_2506_03947.saddle_genEigenvalue_sq_mem_Ico`: Schur-complement reduction and
  Rayleigh-quotient bound $\zeta^2 \in [1/2, 1)$.
- `Papers.arxiv_2506_03947.saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem`,
  `Papers.arxiv_2506_03947.saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem_Ioc_Ico`,
  `Papers.arxiv_2506_03947.saddlePrecond_inv_mul_saddleSystem_spectrum_mem_Ioc_Ico`,
  `Papers.arxiv_2506_03947.saddlePrecond_inv_mul_saddleSystem_complex_spectrum`,
  `Papers.arxiv_2506_03947.saddlePrecond_inv_mul_saddleSystem_isDiagonalizable`: spectral
  localization and diagonalizability of $\mathcal{P}_D^{-1}\mathcal{S}$.
- `Papers.arxiv_2506_03947.saddlePrecond_shiftedBlock_upperHalf_spectrum`,
  `Papers.arxiv_2506_03947.saddlePrecond_shiftedBlock_normalized_spectrum`: application to the
  shifted inner blocks $B_j = A - \lambda_j I_n$.
- `Papers.arxiv_2506_03947.saddlePrecond_sharp_lower_bound`,
  `Papers.arxiv_2506_03947.saddlePrecond_sharp_lower_bound_fin_one`: attainment of
  $\pm 1/\sqrt{2}$ when $\Phi = \Psi$.
-/

namespace Papers.arxiv_2506_03947

open Matrix
open scoped Matrix

public section

variable {n : Type*}

private lemma fromBlocks_mulVec_elim {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    (A B C D : Matrix n n R) (u v : n → R) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim u v =
      Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-! ### Equivalence between complex shifted system and real saddle-point system -/

section RealReformulation

variable [Fintype n]

private lemma map_ofReal_mulVec_re (A : Matrix n n ℝ) (x : n → ℂ) (i : n) :
    ((A.map Complex.ofReal *ᵥ x) i).re = (A *ᵥ fun k ↦ (x k).re) i := by
  simp [mulVec, dotProduct]

private lemma map_ofReal_mulVec_im (A : Matrix n n ℝ) (x : n → ℂ) (i : n) :
    ((A.map Complex.ofReal *ᵥ x) i).im = (A *ᵥ fun k ↦ (x k).im) i := by
  simp [mulVec, dotProduct]

variable [DecidableEq n]

private lemma complex_shifted_mulVec_re (A : Matrix n n ℝ) (lam : ℂ) (x : n → ℂ) (i : n) :
    (((A.map Complex.ofReal - lam • (1 : Matrix n n ℂ)) *ᵥ x) i).re =
      ((A - lam.re • (1 : Matrix n n ℝ)) *ᵥ fun k ↦ (x k).re) i + lam.im * (x i).im := by
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, map_ofReal_mulVec_re]
  ring

private lemma complex_shifted_mulVec_im (A : Matrix n n ℝ) (lam : ℂ) (x : n → ℂ) (i : n) :
    (((A.map Complex.ofReal - lam • (1 : Matrix n n ℂ)) *ᵥ x) i).im =
      ((A - lam.re • (1 : Matrix n n ℝ)) *ᵥ fun k ↦ (x k).im) i - lam.im * (x i).re := by
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.sub_im, Complex.mul_im, map_ofReal_mulVec_im]
  ring

/-- Equivalence between a complex shifted linear system `(A - lam • I) x = b` and the real
generalized saddle-point system with diagonal block `lam.im • I` and off-diagonal block
`A - lam.re • I`. -/
theorem complex_shifted_mulVec_iff_saddleSystem (A : Matrix n n ℝ) (lam : ℂ) (x b : n → ℂ) :
    (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ)) *ᵥ x = b ↔
      saddleSystem (lam.im • (1 : Matrix n n ℝ)) (A - lam.re • (1 : Matrix n n ℝ)) *ᵥ
          Sum.elim (fun i ↦ (x i).re) (fun i ↦ -(x i).im) =
        Sum.elim (fun i ↦ -(b i).im) (fun i ↦ (b i).re) := by
  rw [saddleSystem_def, fromBlocks_mulVec_elim]
  have hneg : (fun i ↦ -(x i).im) = -(fun i ↦ (x i).im) := rfl
  constructor
  · intro h
    ext (i | i)
    · have him := congr_arg (fun z : n → ℂ ↦ (z i).im) h
      rw [complex_shifted_mulVec_im] at him
      simp only [Sum.elim_inl, Pi.add_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        hneg, mulVec_neg, Pi.neg_apply]
      linarith
    · have hre := congr_arg (fun z : n → ℂ ↦ (z i).re) h
      rw [complex_shifted_mulVec_re] at hre
      simp only [Sum.elim_inr, Pi.add_apply, neg_mulVec, smul_mulVec, one_mulVec, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith
  · intro h
    ext i
    apply Complex.ext
    · have hre := congr_fun h (Sum.inr i)
      simp only [Sum.elim_inr, Pi.add_apply, neg_mulVec, smul_mulVec, one_mulVec, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at hre
      rw [complex_shifted_mulVec_re]
      linarith
    · have him := congr_fun h (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        hneg, mulVec_neg, Pi.neg_apply] at him
      rw [complex_shifted_mulVec_im]
      linarith

/-- Sign-normalized real saddle-point equivalence using the positive-semidefinite diagonal block
`|lam.im| • I`, valid uniformly for both upper-half-plane and lower-half-plane shifts. -/
theorem complex_shifted_mulVec_iff_saddleSystem_abs (A : Matrix n n ℝ) (lam : ℂ) (x b : n → ℂ) :
    let s : ℝ := if 0 < lam.im then 1 else -1
    (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ)) *ᵥ x = b ↔
      saddleSystem (|lam.im| • (1 : Matrix n n ℝ)) (A - lam.re • (1 : Matrix n n ℝ)) *ᵥ
          Sum.elim (fun i ↦ (x i).re) (fun i ↦ -(s * (x i).im)) =
        Sum.elim (fun i ↦ -(s * (b i).im)) (fun i ↦ (b i).re) := by
  intro s
  have hs_sq : s * s = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_mul : s * lam.im = |lam.im| := by
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (le_of_not_gt h)]
  have hscale : (fun i ↦ -(s * (x i).im)) = (-s) • (fun i ↦ (x i).im) := by
    ext i; simp [Pi.smul_apply, smul_eq_mul]
  have habs_mul : ∀ t : ℝ, |lam.im| * (s * t) = lam.im * t := fun t ↦ by
    rw [← hs_mul]
    calc (s * lam.im) * (s * t) = (s * s) * (lam.im * t) := by ring
      _ = lam.im * t := by rw [hs_sq, one_mul]
  rw [saddleSystem_def, fromBlocks_mulVec_elim]
  constructor
  · intro h
    ext (i | i)
    · have him := congr_arg (fun z : n → ℂ ↦ (z i).im) h
      rw [complex_shifted_mulVec_im] at him
      simp only [Sum.elim_inl, Pi.add_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        hscale, mulVec_smul]
      rw [← hs_mul, ← him]
      ring
    · have hre := congr_arg (fun z : n → ℂ ↦ (z i).re) h
      rw [complex_shifted_mulVec_re] at hre
      simp only [Sum.elim_inr, Pi.add_apply, neg_mulVec, smul_mulVec, one_mulVec, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith [habs_mul (x i).im]
  · intro h
    ext i
    apply Complex.ext
    · have hre := congr_fun h (Sum.inr i)
      simp only [Sum.elim_inr, Pi.add_apply, neg_mulVec, smul_mulVec, one_mulVec, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at hre
      rw [complex_shifted_mulVec_re]
      linarith [habs_mul (x i).im]
    · have him := congr_fun h (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        hscale, mulVec_smul] at him
      rw [← hs_mul] at him
      have hmul : s * (-(s * (b i).im)) =
          s * (s * lam.im * (x i).re + -s * ((A - lam.re • 1) *ᵥ fun k ↦ (x k).im) i) :=
        congr_arg (s * ·) him.symm
      have hlhs : s * (-(s * (b i).im)) = -(b i).im := by
        calc s * (-(s * (b i).im)) = -(s * s) * (b i).im := by ring
          _ = -(b i).im := by rw [hs_sq]; ring
      have hrhs :
          s * (s * lam.im * (x i).re + -s * ((A - lam.re • 1) *ᵥ fun k ↦ (x k).im) i) =
            lam.im * (x i).re - ((A - lam.re • 1) *ᵥ fun k ↦ (x k).im) i := by
        calc s * (s * lam.im * (x i).re + -s * ((A - lam.re • 1) *ᵥ fun k ↦ (x k).im) i)
            = (s * s) * (lam.im * (x i).re - ((A - lam.re • 1) *ᵥ fun k ↦ (x k).im) i) := by ring
          _ = lam.im * (x i).re - ((A - lam.re • 1) *ᵥ fun k ↦ (x k).im) i := by rw [hs_sq, one_mul]
      rw [complex_shifted_mulVec_im]
      linarith

/-- Specialization of the real saddle-point equivalence to the shifted block `B_j = A - λ_j I_n`. -/
theorem shiftedBlock_mulVec_iff_saddleSystem (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) (j : Fin ℓ)
    (x b : n → ℂ) :
    shiftedBlock ℓ α A j *ᵥ x = b ↔
      saddleSystem ((scaledRoot ℓ α j).im • (1 : Matrix n n ℝ))
          (A - (scaledRoot ℓ α j).re • (1 : Matrix n n ℝ)) *ᵥ
          Sum.elim (fun i ↦ (x i).re) (fun i ↦ -(x i).im) =
        Sum.elim (fun i ↦ -(b i).im) (fun i ↦ (b i).re) := by
  rw [shiftedBlock_def]
  exact complex_shifted_mulVec_iff_saddleSystem A (scaledRoot ℓ α j) x b

/-- Specialization of the sign-normalized real saddle-point equivalence to the shifted block
`B_j = A - λ_j I_n`. -/
theorem shiftedBlock_mulVec_iff_saddleSystem_abs (ℓ : ℕ) (α : ℝ) (A : Matrix n n ℝ) (j : Fin ℓ)
    (x b : n → ℂ) :
    let s : ℝ := if 0 < (scaledRoot ℓ α j).im then 1 else -1
    shiftedBlock ℓ α A j *ᵥ x = b ↔
      saddleSystem (|(scaledRoot ℓ α j).im| • (1 : Matrix n n ℝ))
          (A - (scaledRoot ℓ α j).re • (1 : Matrix n n ℝ)) *ᵥ
          Sum.elim (fun i ↦ (x i).re) (fun i ↦ -(s * (x i).im)) =
        Sum.elim (fun i ↦ -(s * (b i).im)) (fun i ↦ (b i).re) := by
  rw [shiftedBlock_def]
  exact complex_shifted_mulVec_iff_saddleSystem_abs A (scaledRoot ℓ α j) x b

end RealReformulation

/-! ### Properties of the block-diagonal preconditioner and saddle-point matrix -/

section PreconditionerAndIndefiniteness

/-- The block-diagonal preconditioner `P_D = diag(Φ + Ψ, Φ + Ψ)` is symmetric positive definite
whenever `Φ` and `Ψ` are symmetric positive definite. -/
theorem saddlePrecond_posDef [Finite n] {Φ Ψ : Matrix n n ℝ} (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) :
    (saddlePrecond Φ Ψ).PosDef := by
  let := Fintype.ofFinite n
  have hΦΨ : (Φ + Ψ).PosDef := hΦ.add hΨ
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_saddlePrecond hΦ.isHermitian.isSymm hΨ.isHermitian.isSymm))
    fun z hz ↦ ?_
  let u : n → ℝ := z ∘ Sum.inl
  let v : n → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim u v := by
    ext (i | i) <;> rfl
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    rw [hz_eq, h.1, h.2]
    ext (i | i) <;> rfl
  have hquad : star z ⬝ᵥ (saddlePrecond Φ Ψ *ᵥ z) =
      star u ⬝ᵥ ((Φ + Ψ) *ᵥ u) + star v ⬝ᵥ ((Φ + Ψ) *ᵥ v) := by
    rw [hz_eq, saddlePrecond_def, fromBlocks_mulVec_elim]
    simp [star_trivial, dotProduct, Fintype.sum_sum_type]
  rw [hquad]
  have hu_nn : 0 ≤ star u ⬝ᵥ ((Φ + Ψ) *ᵥ u) := hΦΨ.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ star v ⬝ᵥ ((Φ + Ψ) *ᵥ v) := hΦΨ.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (hΦΨ.dotProduct_mulVec_pos hu) hv_nn
  · exact add_pos_of_nonneg_of_pos hu_nn (hΦΨ.dotProduct_mulVec_pos hv)

/-- The block-diagonal preconditioner `P_D` is invertible whenever `Φ` and `Ψ` are symmetric
positive definite. -/
theorem isUnit_saddlePrecond [Fintype n] [DecidableEq n] {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) :
    IsUnit (saddlePrecond Φ Ψ) :=
  (saddlePrecond_posDef hΦ hΨ).isUnit

/-- Explicit block-diagonal inverse of `P_D`:
`P_D⁻¹ = diag((Φ + Ψ)⁻¹, (Φ + Ψ)⁻¹)`. -/
theorem saddlePrecond_inv [Fintype n] [DecidableEq n] {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) :
    (saddlePrecond Φ Ψ)⁻¹ = Matrix.fromBlocks (Φ + Ψ)⁻¹ 0 0 (Φ + Ψ)⁻¹ := by
  have hΦΨ : IsUnit (Φ + Ψ) := (hΦ.add hΨ).isUnit
  have hmul : (Φ + Ψ) * (Φ + Ψ)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hΦΨ)
  refine inv_eq_right_inv ?_
  rw [saddlePrecond_def, fromBlocks_multiply]
  simp [hmul, fromBlocks_one]

/-- On any nonempty index type, the saddle-point matrix `S` is strictly indefinite whenever `Φ` is
symmetric positive definite: neither `S` nor `-S` is positive semidefinite. -/
theorem saddleSystem_isIndefinite [Finite n] [Nonempty n] {Φ : Matrix n n ℝ} (hΦ : Φ.PosDef)
    (Ψ : Matrix n n ℝ) :
    ¬ (saddleSystem Φ Ψ).PosSemidef ∧ ¬ (-(saddleSystem Φ Ψ)).PosSemidef := by
  let := Fintype.ofFinite n
  let u : n → ℝ := fun _ ↦ 1
  have hu : u ≠ 0 := by
    intro h
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have := congr_fun h i₀
    simp [u] at this
  have hu_pos : 0 < star u ⬝ᵥ (Φ *ᵥ u) := hΦ.dotProduct_mulVec_pos hu
  constructor
  · intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg (Sum.elim (0 : n → ℝ) u)
    have hval : star (Sum.elim (0 : n → ℝ) u) ⬝ᵥ (saddleSystem Φ Ψ *ᵥ Sum.elim (0 : n → ℝ) u) =
        -(star u ⬝ᵥ (Φ *ᵥ u)) := by
      rw [saddleSystem_def, fromBlocks_mulVec_elim]
      simp [star_trivial, dotProduct, Fintype.sum_sum_type, neg_mulVec, Finset.sum_neg_distrib]
    linarith
  · intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg (Sum.elim u (0 : n → ℝ))
    have hval : star (Sum.elim u (0 : n → ℝ)) ⬝ᵥ ((-(saddleSystem Φ Ψ)) *ᵥ Sum.elim u (0 : n → ℝ)) =
        -(star u ⬝ᵥ (Φ *ᵥ u)) := by
      rw [neg_mulVec, dotProduct_neg, saddleSystem_def, fromBlocks_mulVec_elim]
      simp [star_trivial, dotProduct, Fintype.sum_sum_type]
    linarith

end PreconditionerAndIndefiniteness

/-! ### Spectral localization and diagonalizability of `P_D⁻¹ * S` -/

section SpectralAnalysis

variable [Fintype n]

private lemma map_ofReal_mul (A B : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma real_eigenvector_of_complex_ofReal_eigenvalue {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    {μ : ℝ} {w : n ⊕ n → ℂ} (hw : w ≠ 0)
    (heig : (M.map Complex.ofReal) *ᵥ w = (μ : ℂ) • w) :
    ∃ u : n ⊕ n → ℝ, u ≠ 0 ∧ M *ᵥ u = μ • u := by
  let u_re : n ⊕ n → ℝ := fun i ↦ (w i).re
  let u_im : n ⊕ n → ℝ := fun i ↦ (w i).im
  have hre : M *ᵥ u_re = μ • u_re := by
    ext i
    have hi := congr_arg (fun z : n ⊕ n → ℂ ↦ (z i).re) heig
    simpa [u_re, mulVec, dotProduct] using hi
  have him : M *ᵥ u_im = μ • u_im := by
    ext i
    have hi := congr_arg (fun z : n ⊕ n → ℂ ↦ (z i).im) heig
    simpa [u_im, mulVec, dotProduct] using hi
  by_cases h1 : u_re ≠ 0
  · exact ⟨u_re, h1, hre⟩
  · push Not at h1
    refine ⟨u_im, ?_, him⟩
    intro h2
    apply hw
    ext i
    apply Complex.ext
    · exact congr_fun h1 i
    · exact congr_fun h2 i

private lemma dotProduct_symm_mul_mul_mulVec {M B : Matrix n n ℝ} (hM : M.IsSymm) (v : n → ℝ) :
    v ⬝ᵥ ((M * B * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (B *ᵥ (M *ᵥ v)) := by
  rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hM.eq, ← mulVec_mulVec]

variable [DecidableEq n]

/-- Every complex eigenvalue of the preconditioned saddle-point matrix `P_D⁻¹ * S` is purely real
whenever `Φ` and `Ψ` are symmetric positive definite. -/
theorem saddlePrecond_inv_mul_saddleSystem_eigenvalue_real {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) {ζ : ℂ} {w : n ⊕ n → ℂ} (hw : w ≠ 0)
    (heig : (((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ).map Complex.ofReal) *ᵥ w = ζ • w) :
    ζ.im = 0 := by
  let P := saddlePrecond Φ Ψ
  let S := saddleSystem Φ Ψ
  change ((P⁻¹ * S).map Complex.ofReal) *ᵥ w = ζ • w at heig
  have hP : P.PosDef := saddlePrecond_posDef hΦ hΨ
  have hPsym : P.IsSymm := hP.isHermitian.isSymm
  have hSsym : S.IsSymm := isSymm_saddleSystem hΦ.isHermitian.isSymm hΨ.isHermitian.isSymm
  have hPmul : P * (P⁻¹ * S) = S := by
    rw [← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit), one_mul]
  have hgen : (S.map Complex.ofReal) *ᵥ w = ζ • ((P.map Complex.ofReal) *ᵥ w) := by
    have h1 := congr_arg (fun v ↦ (P.map Complex.ofReal) *ᵥ v) heig
    rw [mulVec_mulVec, ← map_ofReal_mul, hPmul, mulVec_smul] at h1
    exact h1
  have hdot : star w ⬝ᵥ ((S.map Complex.ofReal) *ᵥ w) =
      ζ * (star w ⬝ᵥ ((P.map Complex.ofReal) *ᵥ w)) := by
    rw [hgen, dotProduct_smul, smul_eq_mul]
  rw [hSsym.star_dotProduct_map_ofReal_mulVec_eq_ofReal w,
    hPsym.star_dotProduct_map_ofReal_mulVec_eq_ofReal w] at hdot
  have him := congr_arg Complex.im hdot
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
  have hpos : 0 < complexQuadForm P w := hP.complexQuadForm_pos hw
  exact (mul_eq_zero.mp him.symm).resolve_right hpos.ne'

/-- Generalized eigenproblem reduction for `S *ᵥ (v, y) = ζ • (P_D *ᵥ (v, y))`:
eliminating `y` yields `(Ψ + Φ Ψ⁻¹ Φ) v = ζ² (Φ + Ψ) Ψ⁻¹ (Φ + Ψ) v` with `v ≠ 0`, expresses
`ζ²` as a Rayleigh quotient, and proves `1 / 2 ≤ ζ² < 1` via exact congruence identities. -/
theorem saddle_genEigenvalue_sq_mem_Ico {Φ Ψ : Matrix n n ℝ} (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef)
    {ζ : ℝ} {v y : n → ℝ} (hne : v ≠ 0 ∨ y ≠ 0)
    (heig : saddleSystem Φ Ψ *ᵥ Sum.elim v y = ζ • (saddlePrecond Φ Ψ *ᵥ Sum.elim v y)) :
    v ≠ 0 ∧
      (Ψ + Φ * Ψ⁻¹ * Φ) *ᵥ v = (ζ ^ 2) • (((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) *ᵥ v) ∧
      ζ ^ 2 = (v ⬝ᵥ ((Ψ + Φ * Ψ⁻¹ * Φ) *ᵥ v)) /
        (v ⬝ᵥ (((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) *ᵥ v)) ∧
      (1 : ℝ) / 2 ≤ ζ ^ 2 ∧ ζ ^ 2 < 1 := by
  have hΨ_det : IsUnit Ψ.det := (isUnit_iff_isUnit_det _).mp hΨ.isUnit
  have hΨ_inv_mul : Ψ⁻¹ * Ψ = 1 := nonsing_inv_mul _ hΨ_det
  have hΨ_mul_inv : Ψ * Ψ⁻¹ = 1 := mul_nonsing_inv _ hΨ_det
  have hrow1 : Φ *ᵥ v + Ψ *ᵥ y = ζ • ((Φ + Ψ) *ᵥ v) := by
    rw [saddleSystem_def, saddlePrecond_def, fromBlocks_mulVec_elim, fromBlocks_mulVec_elim] at heig
    ext i
    simpa using congr_fun heig (Sum.inl i)
  have hrow2 : Ψ *ᵥ v - Φ *ᵥ y = ζ • ((Φ + Ψ) *ᵥ y) := by
    rw [saddleSystem_def, saddlePrecond_def, fromBlocks_mulVec_elim, fromBlocks_mulVec_elim] at heig
    ext i
    simpa [sub_eq_add_neg, neg_mulVec] using congr_fun heig (Sum.inr i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    subst hv0
    simp only [mulVec_zero, zero_add, smul_zero] at hrow1
    have hy0 : y = 0 := hΨ.mulVec_injective (by simpa using hrow1)
    rcases hne with h | h
    · exact h rfl
    · exact h hy0
  have hy_eq : y = (ζ • (Ψ⁻¹ * (Φ + Ψ)) - Ψ⁻¹ * Φ) *ᵥ v := by
    have h1 : Ψ *ᵥ y = (ζ • (Φ + Ψ) - Φ) *ᵥ v := by
      rw [sub_mulVec, smul_mulVec]
      exact eq_sub_of_add_eq' hrow1
    have h2 := congr_arg (fun u ↦ Ψ⁻¹ *ᵥ u) h1
    rw [mulVec_mulVec, hΨ_inv_mul, one_mulVec, mulVec_mulVec, mul_sub, mul_smul_comm] at h2
    exact h2
  have hcomm : Φ * Ψ⁻¹ * (Φ + Ψ) = (Φ + Ψ) * Ψ⁻¹ * Φ := by
    calc Φ * Ψ⁻¹ * (Φ + Ψ)
        = Φ * Ψ⁻¹ * Φ + Φ * (Ψ⁻¹ * Ψ) := by rw [mul_add, mul_assoc Φ Ψ⁻¹ Ψ]
      _ = Φ * Ψ⁻¹ * Φ + Φ := by rw [hΨ_inv_mul, mul_one]
      _ = Φ * Ψ⁻¹ * Φ + (Ψ * Ψ⁻¹) * Φ := by rw [hΨ_mul_inv, one_mul]
      _ = (Φ + Ψ) * Ψ⁻¹ * Φ := by rw [add_mul, add_mul]
  have hschur :
      (Ψ + Φ * Ψ⁻¹ * Φ) *ᵥ v = (ζ ^ 2) • (((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) *ᵥ v) := by
    have h2 : Ψ *ᵥ v = (Φ + ζ • (Φ + Ψ)) *ᵥ y := by
      rw [add_mulVec, smul_mulVec, add_comm]
      exact eq_add_of_sub_eq hrow2
    rw [hy_eq, mulVec_mulVec] at h2
    have hmat : (Φ + ζ • (Φ + Ψ)) * (ζ • (Ψ⁻¹ * (Φ + Ψ)) - Ψ⁻¹ * Φ) =
        (ζ ^ 2) • ((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) - Φ * Ψ⁻¹ * Φ := by
      calc (Φ + ζ • (Φ + Ψ)) * (ζ • (Ψ⁻¹ * (Φ + Ψ)) - Ψ⁻¹ * Φ)
          = Φ * (ζ • (Ψ⁻¹ * (Φ + Ψ))) - Φ * (Ψ⁻¹ * Φ) +
              (ζ • (Φ + Ψ)) * (ζ • (Ψ⁻¹ * (Φ + Ψ))) - (ζ • (Φ + Ψ)) * (Ψ⁻¹ * Φ) := by
                rw [add_mul, mul_sub, mul_sub]; abel
        _ = ζ • (Φ * Ψ⁻¹ * (Φ + Ψ)) - Φ * Ψ⁻¹ * Φ +
              (ζ ^ 2) • ((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) - ζ • ((Φ + Ψ) * Ψ⁻¹ * Φ) := by
                simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, sq]
        _ = (ζ ^ 2) • ((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) - Φ * Ψ⁻¹ * Φ := by
              rw [hcomm]; abel
    rw [hmat, sub_mulVec, smul_mulVec] at h2
    rw [add_mulVec]
    exact (eq_add_of_sub_eq h2.symm).symm
  have hΦΨ_pos : (Φ + Ψ).PosDef := hΦ.add hΨ
  have hΦΨ_sym : (Φ + Ψ).IsSymm := hΦ.isHermitian.isSymm.add hΨ.isHermitian.isSymm
  have hD_pos_val : 0 < v ⬝ᵥ (((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) *ᵥ v) := by
    have hv' : (Φ + Ψ) *ᵥ v ≠ 0 := by
      intro h0
      exact hv_ne (hΦΨ_pos.mulVec_injective (by simpa using h0))
    rw [dotProduct_symm_mul_mul_mulVec hΦΨ_sym]
    simpa [star_trivial] using hΨ.inv.dotProduct_mulVec_pos hv'
  have hrayleigh :
      ζ ^ 2 = (v ⬝ᵥ ((Ψ + Φ * Ψ⁻¹ * Φ) *ᵥ v)) /
        (v ⬝ᵥ (((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) *ᵥ v)) := by
    have hdot := congr_arg (fun u ↦ v ⬝ᵥ u) hschur
    rw [dotProduct_smul, smul_eq_mul] at hdot
    exact (eq_div_iff hD_pos_val.ne').mpr hdot.symm
  have hD_eq : (Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ) = (Ψ + Φ * Ψ⁻¹ * Φ) + (2 : ℝ) • Φ := by
    calc (Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)
        = Φ * Ψ⁻¹ * Φ + Φ * (Ψ⁻¹ * Ψ) + (Ψ * Ψ⁻¹) * Φ + (Ψ * Ψ⁻¹) * Ψ := by
            simp only [add_mul, mul_add, mul_assoc]
            abel
      _ = Φ * Ψ⁻¹ * Φ + Φ + Φ + Ψ := by rw [hΨ_inv_mul, hΨ_mul_inv, mul_one, one_mul, one_mul]
      _ = (Ψ + Φ * Ψ⁻¹ * Φ) + (2 : ℝ) • Φ := by
            rw [two_smul]
            abel
  have hdiff_eq : (2 : ℝ) • (Ψ + Φ * Ψ⁻¹ * Φ) - (Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ) =
      (Ψ - Φ) * Ψ⁻¹ * (Ψ - Φ) := by
    rw [hD_eq]
    calc (2 : ℝ) • (Ψ + Φ * Ψ⁻¹ * Φ) - ((Ψ + Φ * Ψ⁻¹ * Φ) + (2 : ℝ) • Φ)
        = Ψ - Φ - Φ + Φ * Ψ⁻¹ * Φ := by
            rw [two_smul, two_smul]
            abel
      _ = (Ψ * Ψ⁻¹) * Ψ - (Ψ * Ψ⁻¹) * Φ - Φ * (Ψ⁻¹ * Ψ) + Φ * Ψ⁻¹ * Φ := by
            rw [hΨ_mul_inv, hΨ_inv_mul, one_mul, one_mul, mul_one]
      _ = (Ψ - Φ) * Ψ⁻¹ * (Ψ - Φ) := by
            simp only [sub_mul, mul_sub, mul_assoc]
            abel
  have hupper : ζ ^ 2 < 1 := by
    rw [hrayleigh, div_lt_one hD_pos_val]
    have hD_val : v ⬝ᵥ (((Φ + Ψ) * Ψ⁻¹ * (Φ + Ψ)) *ᵥ v) =
        v ⬝ᵥ ((Ψ + Φ * Ψ⁻¹ * Φ) *ᵥ v) + 2 * (v ⬝ᵥ (Φ *ᵥ v)) := by
      rw [hD_eq, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hΦv : 0 < v ⬝ᵥ (Φ *ᵥ v) := by
      simpa [star_trivial] using hΦ.dotProduct_mulVec_pos hv_ne
    linarith
  have hlower : (1 : ℝ) / 2 ≤ ζ ^ 2 := by
    rw [hrayleigh, div_le_div_iff₀ two_pos hD_pos_val]
    have hsub_sym : (Ψ - Φ).IsSymm := hΨ.isHermitian.isSymm.sub hΦ.isHermitian.isSymm
    have hpsd : 0 ≤ v ⬝ᵥ (((Ψ - Φ) * Ψ⁻¹ * (Ψ - Φ)) *ᵥ v) := by
      rw [dotProduct_symm_mul_mul_mulVec hsub_sym]
      simpa [star_trivial] using hΨ.inv.posSemidef.dotProduct_mulVec_nonneg ((Ψ - Φ) *ᵥ v)
    rw [← hdiff_eq, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
    linarith
  exact ⟨hv_ne, hschur, hrayleigh, hlower, hupper⟩

private lemma mem_Ioc_union_Ico_of_sq_bounds {ζ : ℝ} (hlo : (1 : ℝ) / 2 ≤ ζ ^ 2)
    (hhi : ζ ^ 2 < 1) :
    ζ ∈ Set.Ioc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Ico (1 / Real.sqrt 2) 1 := by
  have habs_lt : |ζ| < 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (sq_nonneg ζ) hhi
  have hsqrt_half : 1 / Real.sqrt 2 ≤ |ζ| := by
    have h1 : Real.sqrt ((1 : ℝ) / 2) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [← h1, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hlo
  by_cases hζ : 0 ≤ ζ
  · right
    rw [abs_of_nonneg hζ] at habs_lt hsqrt_half
    exact ⟨hsqrt_half, habs_lt⟩
  · left
    push Not at hζ
    rw [abs_of_neg hζ] at habs_lt hsqrt_half
    exact ⟨by linarith, by linarith⟩

/-- Strict eigenvalue localization for any real eigenvector of `P_D⁻¹ * S`:
every real eigenvalue lies in `(-1, -1/√2] ∪ [1/√2, 1)`. -/
theorem saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem_Ioc_Ico {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) {ζ : ℝ} {w : n ⊕ n → ℝ} (hw : w ≠ 0)
    (heig : ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ) *ᵥ w = ζ • w) :
    ζ ∈ Set.Ioc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Ico (1 / Real.sqrt 2) 1 := by
  let P := saddlePrecond Φ Ψ
  have hP : P.PosDef := saddlePrecond_posDef hΦ hΨ
  have hgen : saddleSystem Φ Ψ *ᵥ w = ζ • (P *ᵥ w) := by
    have h1 := congr_arg (fun u ↦ P *ᵥ u) heig
    rw [mulVec_mulVec, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit),
      one_mul, mulVec_smul] at h1
    exact h1
  let v : n → ℝ := w ∘ Sum.inl
  let y : n → ℝ := w ∘ Sum.inr
  have hw_eq : w = Sum.elim v y := by
    ext (i | i) <;> rfl
  have hne : v ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    rw [hw_eq, h.1, h.2]
    ext (i | i) <;> rfl
  rw [hw_eq] at hgen
  have ⟨_, _, _, hlo, hhi⟩ := saddle_genEigenvalue_sq_mem_Ico hΦ hΨ hne hgen
  exact mem_Ioc_union_Ico_of_sq_bounds hlo hhi

/-- Strict real-spectrum localization for `P_D⁻¹ * S`:
every `ζ ∈ spectrum ℝ (P_D⁻¹ * S)` lies in `(-1, -1/√2] ∪ [1/√2, 1)`. -/
theorem saddlePrecond_inv_mul_saddleSystem_spectrum_mem_Ioc_Ico {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) {ζ : ℝ}
    (hζ : ζ ∈ spectrum ℝ ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ)) :
    ζ ∈ Set.Ioc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Ico (1 / Real.sqrt 2) 1 := by
  obtain ⟨w, hw, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hζ
  exact saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem_Ioc_Ico hΦ hΨ hw heig

/-- Eigenvalue localization for the preconditioned saddle-point matrix `P_D⁻¹ * S`:
every real eigenvalue lies in `[-1, -1/√2] ∪ [1/√2, 1]`. -/
theorem saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) {ζ : ℝ}
    (hζ : ζ ∈ spectrum ℝ ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ)) :
    ζ ∈ Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1 := by
  rcases saddlePrecond_inv_mul_saddleSystem_spectrum_mem_Ioc_Ico hΦ hΨ hζ with h | h
  · exact Or.inl ⟨le_of_lt h.1, h.2⟩
  · exact Or.inr ⟨h.1, le_of_lt h.2⟩

/-- Full complex-spectrum localization for `P_D⁻¹ * S`: every complex eigenvalue is real and
its real part lies in `[-1, -1/√2] ∪ [1/√2, 1]`. -/
theorem saddlePrecond_inv_mul_saddleSystem_complex_spectrum {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) {ζ : ℂ}
    (hζ : ζ ∈ spectrum ℂ (((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ).map Complex.ofReal)) :
    ζ.im = 0 ∧ ζ.re ∈ Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1 := by
  obtain ⟨w, hw, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hζ
  have him := saddlePrecond_inv_mul_saddleSystem_eigenvalue_real hΦ hΨ hw heig
  have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hζ_eq] at heig
  obtain ⟨u, hu, heig_re⟩ := real_eigenvector_of_complex_ofReal_eigenvalue hw heig
  refine ⟨him, ?_⟩
  rcases saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem_Ioc_Ico hΦ hΨ hu heig_re with h | h
  · exact Or.inl ⟨le_of_lt h.1, h.2⟩
  · exact Or.inr ⟨h.1, le_of_lt h.2⟩

private lemma exists_unit_conj_diagonal_of_isSymm {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsSymm) :
    ∃ (U : (Matrix I I ℝ)ˣ) (d : I → ℝ),
      (↑U⁻¹ : Matrix I I ℝ) * M * (U : Matrix I I ℝ) = Matrix.diagonal d := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let Q : Matrix I I ℝ := (hH.eigenvectorUnitary : Matrix I I ℝ)
  have hmul_left : star Q * Q = 1 := by
    simp [Q]
  have hmul_right : Q * star Q = 1 := by
    simp [Q]
  let U : (Matrix I I ℝ)ˣ := ⟨Q, star Q, hmul_right, hmul_left⟩
  refine ⟨U, hH.eigenvalues, ?_⟩
  have hM_eq : M = Q * Matrix.diagonal hH.eigenvalues * star Q := by
    simpa [Q, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have h1 := congr_arg (fun X ↦ star Q * X * Q) hM_eq
  change star Q * M * Q = Matrix.diagonal hH.eigenvalues
  rw [h1]
  calc star Q * (Q * Matrix.diagonal hH.eigenvalues * star Q) * Q
      = (star Q * Q) * Matrix.diagonal hH.eigenvalues * (star Q * Q) := by simp only [mul_assoc]
    _ = Matrix.diagonal hH.eigenvalues := by rw [hmul_left, one_mul, mul_one]

/-- The preconditioned saddle-point matrix `P_D⁻¹ * S` is diagonalizable over `ℝ` whenever
`Φ` and `Ψ` are symmetric positive definite, by similarity to the symmetric matrix
`P_D^{-1/2} S P_D^{-1/2}`. -/
theorem saddlePrecond_inv_mul_saddleSystem_isDiagonalizable {Φ Ψ : Matrix n n ℝ}
    (hΦ : Φ.PosDef) (hΨ : Ψ.PosDef) :
    ∃ (Q : (Matrix (n ⊕ n) (n ⊕ n) ℝ)ˣ) (d : n ⊕ n → ℝ),
      (↑Q⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ) *
        (Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) = Matrix.diagonal d := by
  let P := saddlePrecond Φ Ψ
  let S := saddleSystem Φ Ψ
  have hP : P.PosDef := saddlePrecond_posDef hΦ hΨ
  have hS : S.IsSymm := isSymm_saddleSystem hΦ.isHermitian.isSymm hΨ.isHermitian.isSymm
  let R_unit : (Matrix (n ⊕ n) (n ⊕ n) ℝ)ˣ := hP.isUnit_invSqrt.unit
  have hR_val : (R_unit : Matrix (n ⊕ n) (n ⊕ n) ℝ) = hP.invSqrt := rfl
  obtain ⟨U, d, hU⟩ := exists_unit_conj_diagonal_of_isSymm (hP.isSymm_invSqrt_mul_mul_invSqrt hS)
  refine ⟨R_unit * U, d, ?_⟩
  have hconj : (↑R_unit⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * (P⁻¹ * S) *
      (R_unit : Matrix (n ⊕ n) (n ⊕ n) ℝ) = hP.invSqrt * S * hP.invSqrt := by
    have hinv_left : (↑R_unit⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * hP.invSqrt = 1 := by
      rw [← hR_val]
      exact Units.inv_mul R_unit
    calc (↑R_unit⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * (P⁻¹ * S) *
          (R_unit : Matrix (n ⊕ n) (n ⊕ n) ℝ)
        = (↑R_unit⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * (hP.invSqrt * hP.invSqrt * S) *
            hP.invSqrt := by rw [hP.invSqrt_mul_invSqrt, hR_val]
      _ = ((↑R_unit⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * hP.invSqrt) * hP.invSqrt * S *
            hP.invSqrt := by simp only [mul_assoc]
      _ = hP.invSqrt * S * hP.invSqrt := by rw [hinv_left, one_mul]
  calc (↑(R_unit * U)⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * (P⁻¹ * S) *
        ((R_unit * U : (Matrix (n ⊕ n) (n ⊕ n) ℝ)ˣ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)
      = (↑U⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
          ((↑R_unit⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * (P⁻¹ * S) *
            (R_unit : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * (U : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
          simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]
    _ = (↑U⁻¹ : Matrix (n ⊕ n) (n ⊕ n) ℝ) * (hP.invSqrt * S * hP.invSqrt) *
          (U : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by rw [hconj]
    _ = Matrix.diagonal d := hU

end SpectralAnalysis

/-! ### Application to complex shifted blocks and sharpness -/

section ShiftedBlocksAndSharpness

private lemma posDef_smul_one [DecidableEq n] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix n n ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

variable [Fintype n]

private lemma scaledRoot_re_lt_minEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα0 : 0 < α)
    (hα : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ) (j : Fin ℓ) :
    (scaledRoot ℓ α j).re < hA.isHermitian.isSymm.minEigenvalue := by
  let μmin := hA.isHermitian.isSymm.minEigenvalue
  have hμ_pos : 0 < μmin := hA.isSymm_minEigenvalue_pos
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hinv_pos : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.mpr hℓ_pos
  have hrpow_lt : α ^ ((ℓ : ℝ)⁻¹) < μmin := by
    have h1 : α ^ ((ℓ : ℝ)⁻¹) < (μmin ^ (ℓ : ℝ)) ^ ((ℓ : ℝ)⁻¹) :=
      Real.rpow_lt_rpow hα0.le (by rwa [Real.rpow_natCast]) hinv_pos
    rwa [← Real.rpow_mul hμ_pos.le, mul_inv_cancel₀ hℓ_pos.ne', Real.rpow_one] at h1
  let θ : ℝ := 2 * Real.pi * (j.1 : ℝ) / (ℓ : ℝ)
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) / (ℓ : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have hre : (scaledRoot ℓ α j).re = α ^ ((ℓ : ℝ)⁻¹) * Real.cos θ := by
    rw [scaledRoot_def, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hle : (scaledRoot ℓ α j).re ≤ α ^ ((ℓ : ℝ)⁻¹) := by
    rw [hre]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hα0.le _) (Real.cos_le_one θ)
  exact lt_of_le_of_lt hle hrpow_lt

variable [DecidableEq n]

private lemma posDef_sub_smul_one_of_lt_minEigenvalue {A : Matrix n n ℝ} (hA : A.PosDef)
    {r : ℝ} (hr : r < hA.isHermitian.isSymm.minEigenvalue) :
    (A - r • (1 : Matrix n n ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (hA.isHermitian.isSymm.sub (isSymm_one.smul r))) fun x hx ↦ ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hx_pos : 0 < dotProduct x x := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx
  have hray : hA.isHermitian.isSymm.minEigenvalue * dotProduct x x ≤ dotProduct x (A *ᵥ x) :=
    hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x
  have hlt : r * dotProduct x x < hA.isHermitian.isSymm.minEigenvalue * dotProduct x x :=
    mul_lt_mul_of_pos_right hr hx_pos
  simp only [star_trivial]
  linarith

/-- Application of the saddle-point spectral bound to an upper-half-plane shifted block
`B_j = A - λ_j I_n` (`Im(λ_j) > 0`): both `Φ = Im(λ_j) I` and `Ψ = A - Re(λ_j) I` are SPD, and
every real eigenvalue of `P_D⁻¹ * S` lies in `[-1, -1/√2] ∪ [1/√2, 1]`. -/
theorem saddlePrecond_shiftedBlock_upperHalf_spectrum [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα0 : 0 < α)
    (hα : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ) (j : Fin ℓ)
    (him : 0 < (scaledRoot ℓ α j).im) :
    let Φ : Matrix n n ℝ := (scaledRoot ℓ α j).im • (1 : Matrix n n ℝ)
    let Ψ : Matrix n n ℝ := A - (scaledRoot ℓ α j).re • (1 : Matrix n n ℝ)
    Φ.PosDef ∧ Ψ.PosDef ∧
      ∀ ζ ∈ spectrum ℝ ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ),
        ζ ∈ Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1 := by
  intro Φ Ψ
  have hΦ : Φ.PosDef := posDef_smul_one him
  have hΨ : Ψ.PosDef :=
    posDef_sub_smul_one_of_lt_minEigenvalue hA (scaledRoot_re_lt_minEigenvalue hA hℓ hα0 hα j)
  exact ⟨hΦ, hΨ, fun _ hζ ↦ saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem hΦ hΨ hζ⟩

/-- Application of the saddle-point spectral bound to any non-real shifted block `B_j = A - λ_j I_n`
(`Im(λ_j) ≠ 0`) using the sign-normalized diagonal block `Φ = |Im(λ_j)| I`: both `Φ` and
`Ψ = A - Re(λ_j) I` are SPD, and every real eigenvalue of `P_D⁻¹ * S` lies in
`[-1, -1/√2] ∪ [1/√2, 1]`. -/
theorem saddlePrecond_shiftedBlock_normalized_spectrum [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα0 : 0 < α)
    (hα : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ) (j : Fin ℓ)
    (him : (scaledRoot ℓ α j).im ≠ 0) :
    let Φ : Matrix n n ℝ := |(scaledRoot ℓ α j).im| • (1 : Matrix n n ℝ)
    let Ψ : Matrix n n ℝ := A - (scaledRoot ℓ α j).re • (1 : Matrix n n ℝ)
    Φ.PosDef ∧ Ψ.PosDef ∧
      ∀ ζ ∈ spectrum ℝ ((saddlePrecond Φ Ψ)⁻¹ * saddleSystem Φ Ψ),
        ζ ∈ Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1 := by
  intro Φ Ψ
  have hΦ : Φ.PosDef := posDef_smul_one (abs_pos.mpr him)
  have hΨ : Ψ.PosDef :=
    posDef_sub_smul_one_of_lt_minEigenvalue hA (scaledRoot_re_lt_minEigenvalue hA hℓ hα0 hα j)
  exact ⟨hΦ, hΨ, fun _ hζ ↦ saddlePrecond_inv_mul_saddleSystem_eigenvalue_mem hΦ hΨ hζ⟩

/-- Sharpness of the inner spectral endpoints `± 1/√2`: whenever `Φ = Ψ` is symmetric positive
definite on a nonempty index type, both `1/√2` and `-(1/√2)` are exact eigenvalues of
`P_D⁻¹ * S`. -/
theorem saddlePrecond_sharp_lower_bound [Nonempty n] {Φ : Matrix n n ℝ} (hΦ : Φ.PosDef) :
    (1 / Real.sqrt 2) ∈ spectrum ℝ ((saddlePrecond Φ Φ)⁻¹ * saddleSystem Φ Φ) ∧
      (-(1 / Real.sqrt 2)) ∈ spectrum ℝ ((saddlePrecond Φ Φ)⁻¹ * saddleSystem Φ Φ) := by
  have hP : (saddlePrecond Φ Φ).PosDef := saddlePrecond_posDef hΦ hΦ
  have hP_inv_mul : (saddlePrecond Φ Φ)⁻¹ * saddlePrecond Φ Φ = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  let v : n → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := by
    intro h
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have := congr_fun h i₀
    simp [v] at this
  have hgen_to_eig : ∀ (ζ c : ℝ),
      1 + c = ζ * 2 → 1 - c = ζ * (2 * c) →
      ζ ∈ spectrum ℝ ((saddlePrecond Φ Φ)⁻¹ * saddleSystem Φ Φ) := by
    intro ζ c hc1 hc2
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Sum.elim v (c • v), ?_, ?_⟩
    · intro h0
      apply hv_ne
      ext i
      simpa using congr_fun h0 (Sum.inl i)
    · have hgen : saddleSystem Φ Φ *ᵥ Sum.elim v (c • v) =
          ζ • (saddlePrecond Φ Φ *ᵥ Sum.elim v (c • v)) := by
        rw [saddleSystem_def, saddlePrecond_def, fromBlocks_mulVec_elim, fromBlocks_mulVec_elim]
        ext (i | i)
        · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul,
            add_mulVec, zero_mulVec, Pi.zero_apply]
          linarith [congr_arg (· * (Φ *ᵥ v) i) hc1]
        · simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mulVec,
            mulVec_smul, add_mulVec, Pi.neg_apply, zero_mulVec, zero_add]
          linarith [congr_arg (· * (Φ *ᵥ v) i) hc2]
      have h1 := congr_arg (fun u ↦ (saddlePrecond Φ Φ)⁻¹ *ᵥ u) hgen
      rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, hP_inv_mul, one_mulVec] at h1
  constructor
  · refine hgen_to_eig (1 / Real.sqrt 2) (Real.sqrt 2 - 1) ?_ ?_
    · field_simp [hsq2_ne]
      linarith [hsq2]
    · field_simp [hsq2_ne]
      nlinarith [hsq2]
  · refine hgen_to_eig (-(1 / Real.sqrt 2)) (-Real.sqrt 2 - 1) ?_ ?_
    · field_simp [hsq2_ne]
      linarith [hsq2]
    · field_simp [hsq2_ne]
      nlinarith [hsq2]

/-- Concrete sharpness witness on `Fin 1` with `Φ = Ψ = I₁`: both `± 1/√2` belong to the
real spectrum of `P_D⁻¹ * S`. -/
theorem saddlePrecond_sharp_lower_bound_fin_one :
    let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    (1 / Real.sqrt 2) ∈ spectrum ℝ ((saddlePrecond I₁ I₁)⁻¹ * saddleSystem I₁ I₁) ∧
      (-(1 / Real.sqrt 2)) ∈ spectrum ℝ ((saddlePrecond I₁ I₁)⁻¹ * saddleSystem I₁ I₁) :=
  saddlePrecond_sharp_lower_bound (Matrix.PosDef.one (n := Fin 1) (R := ℝ))

end ShiftedBlocksAndSharpness

end

end Papers.arxiv_2506_03947
