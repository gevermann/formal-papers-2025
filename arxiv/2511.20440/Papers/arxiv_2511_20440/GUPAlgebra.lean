module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import Papers.arxiv_2511_20440.Defs
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# General $d$-Dimensional Classical GUP Algebra and Symplectic Structure

Formalization of Section 2 (`\label{Sec_II}`, lines 97–156) of Matteo Bruno and Sebastiano
Segreto, *"Generalized Uncertainty Principle theory with a single constraint"*
(`arXiv:2511.20440`).

## Main declarations

* `Papers.arxiv_2511_20440.gupPoissonMatrix_mul_gupSymplecticMatrix` and
  `Papers.arxiv_2511_20440.gupSymplecticMatrix_mul_gupPoissonMatrix`: mutual inverse identities
  between $\omega^{ab}$ and $\omega_{ab}$ for $f \neq 0$ (eqs. `\eqref{PoissonMat}`,
  `\eqref{Sp-form}`).
* `Papers.arxiv_2511_20440.gupPoissonBracket_p_p`,
  `Papers.arxiv_2511_20440.gupPoissonBracket_q_q`, and
  `Papers.arxiv_2511_20440.gupPoissonBracket_q_p`: fundamental Poisson bracket identities of
  Definition `\ref{class}` / eq. `\eqref{Poisson}`.
* `Papers.arxiv_2511_20440.gupHamiltonianVec`,
  `Papers.arxiv_2511_20440.gupSmoothTwoForm_isHamiltonianVectorField`, and
  `Papers.arxiv_2511_20440.gupPoissonBracket_eq_smoothTwoForm_poissonBracket`: explicit
  Hamiltonian vector field of `gupSmoothTwoForm` and compatibility between `gupPoissonBracket` and
  `TauCeti.SmoothTwoForm.poissonBracket`.
* `Papers.arxiv_2511_20440.gupSmoothTwoForm_isNondegenerate`,
  `Papers.arxiv_2511_20440.gupSmoothTwoForm_darboux`, and
  `Papers.arxiv_2511_20440.gupSmoothTwoForm_darboux_isSymplectic`: fiberwise nondegeneracy and
  canonical Darboux specialization when $f \equiv 1$ and $L \equiv 0$.
* `Papers.arxiv_2511_20440.IsNaturalReductionChart.isSymplectic_on_domain` and
  `Papers.arxiv_2511_20440.polarParam2D_pullback_darboux`: natural reduction chart symplecticity
  and polar Darboux pullback identity.

## Source correspondence

* Definition `\ref{class}` (`main.tex`, lines 108–120): `gupPoissonBracket_p_p`,
  `gupPoissonBracket_q_q`, `gupPoissonBracket_q_p`,
  `gupPoissonBracket_eq_smoothTwoForm_poissonBracket`.
* Eqs. `\eqref{PoissonMat}`–`\eqref{Sp-form}` (`main.tex`, lines 122–138):
  `gupPoissonMatrix_mul_gupSymplecticMatrix`, `gupSymplecticMatrix_mul_gupPoissonMatrix`.
* Definition in Section 2 (`main.tex`, lines 154–156):
  `IsNaturalReductionChart.isSymplectic_on_domain`, `polarParam2D_pullback_darboux`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Manifold

namespace Papers.arxiv_2511_20440

/-! ### Matrix skew-symmetry and inverse identities -/

/-- Skew-symmetry of the Poisson bivector matrix `gupPoissonMatrix` when $L^{\mathsf{T}} = -L$. -/
theorem gupPoissonMatrix_transpose (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hL : L.transpose = -L) :
    (gupPoissonMatrix d f L).transpose = -gupPoissonMatrix d f L := by
  rw [gupPoissonMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero,
    hL, neg_smul, neg_neg, neg_zero]

/-- Skew-symmetry of the symplectic form matrix `gupSymplecticMatrix` when $L^{\mathsf{T}} = -L$. -/
theorem gupSymplecticMatrix_transpose (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hL : L.transpose = -L) :
    (gupSymplecticMatrix d f L).transpose = -gupSymplecticMatrix d f L := by
  rw [gupSymplecticMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_zero, hL, smul_neg, neg_smul, neg_neg, neg_zero]

/-- Right inverse identity $\omega^{ac} \omega_{cb} = \delta^a_b$ between `gupPoissonMatrix` and
`gupSymplecticMatrix` whenever $f \neq 0$ (`main.tex`, eqs. `\eqref{PoissonMat}`–`\eqref{Sp-form}`).
-/
theorem gupPoissonMatrix_mul_gupSymplecticMatrix (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hf : f ≠ 0) :
    gupPoissonMatrix d f L * gupSymplecticMatrix d f L = 1 := by
  rw [gupPoissonMatrix_def, gupSymplecticMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul, neg_mul, mul_neg, smul_zero]
  have h1 : f⁻¹ * f = 1 := inv_mul_cancel₀ hf
  have h2 : (f ^ 2)⁻¹ * f = f⁻¹ := by
    rw [sq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hf, mul_one]
  rw [h1, h2]
  simp only [neg_smul, neg_add_cancel, one_smul, neg_neg, Matrix.fromBlocks_one]

/-- Left inverse identity $\omega_{ac} \omega^{cb} = \delta_a^b$ between `gupSymplecticMatrix` and
`gupPoissonMatrix` whenever $f \neq 0$ (`main.tex`, eqs. `\eqref{PoissonMat}`–`\eqref{Sp-form}`). -/
theorem gupSymplecticMatrix_mul_gupPoissonMatrix (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hf : f ≠ 0) :
    gupSymplecticMatrix d f L * gupPoissonMatrix d f L = 1 := by
  rw [gupSymplecticMatrix_def, gupPoissonMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul, neg_mul, mul_neg, smul_zero]
  have h1 : f * f⁻¹ = 1 := mul_inv_cancel₀ hf
  have h2 : f * (f ^ 2)⁻¹ = f⁻¹ := by
    rw [sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
  rw [h1, h2]
  simp only [neg_smul, add_neg_cancel, one_smul, neg_neg, Matrix.fromBlocks_one]

/-- `gupBilinForm` agrees with the matrix bilinear pairing of `gupSymplecticMatrix`. -/
theorem gupBilinForm_eq_matrix_sum (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (u w : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupBilinForm d f L u w =
      ∑ a : Fin d ⊕ Fin d, ∑ b : Fin d ⊕ Fin d,
        Sum.elim u.1 u.2 a * gupSymplecticMatrix d f L a b * Sum.elim w.1 w.2 b := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, gupSymplecticMatrix_inl_inl,
    gupSymplecticMatrix_inl_inr, gupSymplecticMatrix_inr_inl, gupSymplecticMatrix_inr_inr,
    mul_zero, zero_mul, Finset.sum_const_zero, zero_add, mul_ite, ite_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib, gupBilinForm_apply]
  have h1 : (∑ i, u.1 i * -f⁻¹ * w.2 i) = -f⁻¹ * ∑ i, u.1 i * w.2 i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : (∑ i, u.2 i * f⁻¹ * w.1 i) = f⁻¹ * ∑ i, u.2 i * w.1 i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h3 : (∑ i, ∑ j, u.2 i * ((f ^ 2)⁻¹ * L i j) * w.2 j) =
      (f ^ 2)⁻¹ * ∑ i, ∑ j, u.2 i * L i j * w.2 j := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2, h3]
  ring

/-- For $f = 1$ and $L = 0$, `gupLinearSymplecticForm` agrees with the negative of
`TauCeti.stdSymplecticForm` on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem gupLinearSymplecticForm_one_zero_eq_neg_stdSymplecticForm (d : ℕ)
    (u w : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupLinearSymplecticForm d 1 0 one_ne_zero (by simp) u w =
      -TauCeti.stdSymplecticForm
        (WithLp.toLp 2 u.1, WithLp.toLp 2 u.2)
        (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2) := by
  simp only [gupLinearSymplecticForm_apply, gupBilinForm_apply, inv_one, one_pow,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h1 : ∑ i, w.2 i * u.1 i = ∑ i, u.1 i * w.2 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : ∑ i, w.1 i * u.2 i = ∑ i, u.2 i * w.1 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2]
  ring

/-! ### Fundamental GUP Poisson brackets and Hamiltonian vector fields -/

private lemma fderiv_qCoord (d : ℕ) (i : Fin d) (x v : (Fin d → ℝ) × (Fin d → ℝ)) :
    fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ y.1 i) x v = v.1 i := by
  let clm : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))
  change fderiv ℝ clm x v = clm v
  rw [clm.fderiv]

private lemma fderiv_pCoord (d : ℕ) (i : Fin d) (x v : (Fin d → ℝ) × (Fin d → ℝ)) :
    fderiv ℝ (fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ y.2 i) x v = v.2 i := by
  let clm : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))
  change fderiv ℝ clm x v = clm v
  rw [clm.fderiv]

private lemma clm_decomp {d : ℕ} (α : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ℝ)
    (v : (Fin d → ℝ) × (Fin d → ℝ)) :
    α v = (∑ i : Fin d, v.1 i * α (gupCoordVec (Sum.inl i))) +
      ∑ i : Fin d, v.2 i * α (gupCoordVec (Sum.inr i)) := by
  have hv : v = (∑ i : Fin d, v.1 i • gupCoordVec (Sum.inl i)) +
      ∑ i : Fin d, v.2 i • gupCoordVec (Sum.inr i) := by
    refine Prod.ext ?_ ?_ <;>
    · ext i
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- Fundamental momentum-momentum Poisson bracket $\{p_i, p_j\} = 0$ of eq. `\eqref{Poisson}`. -/
theorem gupPoissonBracket_p_p {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupPoissonBracket f L (fun y ↦ y.2 i) (fun y ↦ y.2 j) x = 0 := by
  simp [gupPoissonBracket_def, Fintype.sum_sum_type, fderiv_pCoord]

/-- Fundamental position-position Poisson bracket $\{q_i, q_j\} = L_{ij}(q, p)$ of
eq. `\eqref{Poisson}`. -/
theorem gupPoissonBracket_q_q {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupPoissonBracket f L (fun y ↦ y.1 i) (fun y ↦ y.1 j) x = L x i j := by
  simp [gupPoissonBracket_def, Fintype.sum_sum_type, fderiv_qCoord, Pi.single_apply, eq_comm]

/-- Fundamental position-momentum Poisson bracket $\{q_i, p_j\} = f(q, p) \delta_{ij}$ of
eq. `\eqref{Poisson}`. -/
theorem gupPoissonBracket_q_p {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupPoissonBracket f L (fun y ↦ y.1 i) (fun y ↦ y.2 j) x =
      if i = j then f x else 0 := by
  simp [gupPoissonBracket_def, Fintype.sum_sum_type, fderiv_qCoord, fderiv_pCoord,
    Pi.single_apply, eq_comm]

/-- Skew-symmetry $\{F, G\}(x) = -\{G, F\}(x)$ of `gupPoissonBracket` when
$L(x)^{\mathsf{T}} = -L(x)$. -/
theorem gupPoissonBracket_skew {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (F G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ))
    (hL : (L x).transpose = -(L x)) :
    gupPoissonBracket f L F G x = -gupPoissonBracket f L G F x := by
  rw [gupPoissonBracket_def, gupPoissonBracket_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hω : gupPoissonMatrix d (f x) (L x) b a = -gupPoissonMatrix d (f x) (L x) a b := by
    simpa [Matrix.transpose_apply] using
      congr_fun (congr_fun (gupPoissonMatrix_transpose d (f x) (L x) hL) a) b
  rw [hω]
  ring

/-- Explicit coordinate formula for the Hamiltonian vector field $X_F$ satisfying
$(X_F \mathbin{\lrcorner} \omega) = dF$ with respect to `gupSmoothTwoForm`:
$(X_F)^q_i = -f \partial_{p_i} F - \sum_j L_{ij} \partial_{q_j} F$ and
$(X_F)^p_i = f \partial_{q_i} F$. -/
noncomputable def gupHamiltonianVec {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    TangentSpace 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) x :=
  (NormedSpace.fromTangentSpace x).symm
    (fun i ↦ -f x * fderiv ℝ F x (gupCoordVec (Sum.inr i)) -
        ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j)),
     fun i ↦ f x * fderiv ℝ F x (gupCoordVec (Sum.inl i)))

/-- `gupHamiltonianVec` is the `TauCeti.SmoothTwoForm.IsHamiltonianVectorField` of `F` for
`gupSmoothTwoForm`. -/
theorem gupSmoothTwoForm_isHamiltonianVectorField (d : ℕ)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (hL : ∀ i j, ContDiff ℝ ∞ (fun x ↦ L x i j))
    (hL_skew : ∀ x, (L x).transpose = -(L x))
    (F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) :
    (gupSmoothTwoForm d f L hf hf0 hL).IsHamiltonianVectorField F (gupHamiltonianVec f L F) := by
  rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]
  intro x v
  rw [gupSmoothTwoForm_eval₂ d f L hf hf0 hL hL_skew x (gupHamiltonianVec f L F x) v]
  set v₀ : (Fin d → ℝ) × (Fin d → ℝ) := NormedSpace.fromTangentSpace x v
  have hmv : mvfderiv 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) F x v = fderiv ℝ F x v₀ := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply, ← NormedSpace.fromTangentSpace_apply x v]
  rw [hmv, clm_decomp (fderiv ℝ F x) v₀]
  simp only [gupHamiltonianVec, ContinuousLinearEquiv.apply_symm_apply, gupBilinForm_apply]
  have hf_ne : f x ≠ 0 := hf0 x
  have hfinv : (f x)⁻¹ * f x = 1 := inv_mul_cancel₀ hf_ne
  have hq : -((f x)⁻¹ * ∑ i,
      (-f x * fderiv ℝ F x (gupCoordVec (Sum.inr i)) -
        ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j))) * v₀.2 i) =
      (∑ i, v₀.2 i * fderiv ℝ F x (gupCoordVec (Sum.inr i))) +
        (f x)⁻¹ * ∑ i, ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j)) * v₀.2 i := by
    have h1 : (∑ i, (-f x * fderiv ℝ F x (gupCoordVec (Sum.inr i)) -
        ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j))) * v₀.2 i) =
        -(f x * ∑ i, v₀.2 i * fderiv ℝ F x (gupCoordVec (Sum.inr i))) -
          ∑ i, ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j)) * v₀.2 i := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    rw [h1]
    calc
      -((f x)⁻¹ * (-(f x * ∑ i, v₀.2 i * fderiv ℝ F x (gupCoordVec (Sum.inr i))) -
          ∑ i, ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j)) * v₀.2 i))
        = ((f x)⁻¹ * f x) * (∑ i, v₀.2 i * fderiv ℝ F x (gupCoordVec (Sum.inr i))) +
            (f x)⁻¹ * ∑ i, ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j)) * v₀.2 i := by
          ring
      _ = _ := by rw [hfinv, one_mul]
  have hp : (f x)⁻¹ * ∑ i, (f x * fderiv ℝ F x (gupCoordVec (Sum.inl i))) * v₀.1 i =
      ∑ i, v₀.1 i * fderiv ℝ F x (gupCoordVec (Sum.inl i)) := by
    have h1 : (∑ i, (f x * fderiv ℝ F x (gupCoordVec (Sum.inl i))) * v₀.1 i) =
        f x * ∑ i, v₀.1 i * fderiv ℝ F x (gupCoordVec (Sum.inl i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, ← mul_assoc, hfinv, one_mul]
  have hLterm : (f x ^ 2)⁻¹ * (∑ i, ∑ j,
      (f x * fderiv ℝ F x (gupCoordVec (Sum.inl i))) * L x i j * v₀.2 j) =
      -((f x)⁻¹ * ∑ j, ∑ i, L x j i * fderiv ℝ F x (gupCoordVec (Sum.inl i)) * v₀.2 j) := by
    have hf2 : (f x ^ 2)⁻¹ * f x = (f x)⁻¹ := by
      rw [sq, mul_inv_rev, mul_assoc, hfinv, mul_one]
    have hswap : (∑ i, ∑ j,
        (f x * fderiv ℝ F x (gupCoordVec (Sum.inl i))) * L x i j * v₀.2 j) =
        f x * (-(∑ j, ∑ i, L x j i * fderiv ℝ F x (gupCoordVec (Sum.inl i)) * v₀.2 j)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hLji : L x i j = -L x j i := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hL_skew x) j) i
      rw [hLji]
      ring
    rw [hswap, ← mul_assoc, hf2, mul_neg]
  linarith

/-! ### Nondegeneracy, Darboux specialization, and Poisson bracket compatibility -/

/-- The fiberwise algebraic bilinear form of `gupSmoothTwoForm` at $x$ equals `gupBilinForm`. -/
theorem gupSmoothTwoForm_bilinFormAt (d : ℕ)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (hL : ∀ i j, ContDiff ℝ ∞ (fun x ↦ L x i j))
    (hL_skew : ∀ x, (L x).transpose = -(L x))
    (x : (Fin d → ℝ) × (Fin d → ℝ))
    (v w : TangentSpace 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) x) :
    (gupSmoothTwoForm d f L hf hf0 hL).bilinFormAt x v w =
      gupBilinForm d (f x) (L x)
        (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  rw [TauCeti.SmoothForm.bilinFormAt_apply]
  exact gupSmoothTwoForm_eval₂ d f L hf hf0 hL hL_skew x v w

/-- Fiberwise nondegeneracy (`TauCeti.SmoothTwoForm.IsNondegenerate`) of `gupSmoothTwoForm`
whenever $f$ is everywhere nonvanishing and $L(x)^{\mathsf{T}} = -L(x)$. -/
theorem gupSmoothTwoForm_isNondegenerate (d : ℕ)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (hL : ∀ i j, ContDiff ℝ ∞ (fun x ↦ L x i j))
    (hL_skew : ∀ x, (L x).transpose = -(L x)) :
    TauCeti.SmoothTwoForm.IsNondegenerate (gupSmoothTwoForm d f L hf hf0 hL) := by
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x v hv
  set v₀ : (Fin d → ℝ) × (Fin d → ℝ) := NormedSpace.fromTangentSpace x v
  have hv₀ : v₀ = 0 := by
    apply (gupBilinForm_nondegenerate d (f x) (L x) (hf0 x)).1 v₀
    intro w₀
    have hw := hv ((NormedSpace.fromTangentSpace x).symm w₀)
    rw [gupSmoothTwoForm_eval₂ d f L hf hf0 hL hL_skew x v
      ((NormedSpace.fromTangentSpace x).symm w₀), ContinuousLinearEquiv.apply_symm_apply] at hw
    exact hw
  exact (NormedSpace.fromTangentSpace x).injective (hv₀.trans (map_zero _).symm)

/-- The classical GUP Poisson bracket `gupPoissonBracket f L F G` agrees with
`(gupSmoothTwoForm ...).poissonBracket G F` (accounting for the physics vs. McDuff–Salamon sign
convention when $\iota_{X_F} \omega = dF$). -/
theorem gupPoissonBracket_eq_smoothTwoForm_poissonBracket (d : ℕ)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (hL : ∀ i j, ContDiff ℝ ∞ (fun x ↦ L x i j))
    (hL_skew : ∀ x, (L x).transpose = -(L x))
    (F G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupPoissonBracket f L F G x =
      (gupSmoothTwoForm d f L hf hf0 hL).poissonBracket G F x := by
  have hnondeg := gupSmoothTwoForm_isNondegenerate d f L hf hf0 hL hL_skew
  have hham := gupSmoothTwoForm_isHamiltonianVectorField d f L hf hf0 hL hL_skew F
  have hXeq : (gupSmoothTwoForm d f L hf hf0 hL).hamiltonianVectorField F =
      gupHamiltonianVec f L F :=
    (hnondeg.isHamiltonianVectorField_iff_eq.mp hham).symm
  rw [hnondeg.poissonBracket_eq_mvfderiv, hXeq]
  have hmv : mvfderiv 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) G x (gupHamiltonianVec f L F x) =
      fderiv ℝ G x (NormedSpace.fromTangentSpace x (gupHamiltonianVec f L F x)) := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    congr 1
  rw [hmv, clm_decomp (fderiv ℝ G x)]
  simp only [gupHamiltonianVec, ContinuousLinearEquiv.apply_symm_apply, gupPoissonBracket_def,
    Fintype.sum_sum_type, gupPoissonMatrix_inl_inl, gupPoissonMatrix_inl_inr,
    gupPoissonMatrix_inr_inl, gupPoissonMatrix_inr_inr, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_add_distrib]
  have h1 : (∑ i, (-f x * fderiv ℝ F x (gupCoordVec (Sum.inr i)) -
      ∑ j, L x i j * fderiv ℝ F x (gupCoordVec (Sum.inl j))) *
        fderiv ℝ G x (gupCoordVec (Sum.inl i))) =
      -(∑ i, fderiv ℝ F x (gupCoordVec (Sum.inr i)) * f x *
          fderiv ℝ G x (gupCoordVec (Sum.inl i))) +
        ∑ j, ∑ i, fderiv ℝ F x (gupCoordVec (Sum.inl j)) * L x j i *
          fderiv ℝ G x (gupCoordVec (Sum.inl i)) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [sub_eq_add_neg]
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hLji : L x i j = -L x j i := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hL_skew x) j) i
      rw [hLji]
      ring
  have h2 : (∑ i, f x * fderiv ℝ F x (gupCoordVec (Sum.inl i)) *
      fderiv ℝ G x (gupCoordVec (Sum.inr i))) =
      ∑ i, fderiv ℝ F x (gupCoordVec (Sum.inl i)) * f x *
        fderiv ℝ G x (gupCoordVec (Sum.inr i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h3 : (∑ i, fderiv ℝ F x (gupCoordVec (Sum.inr i)) * -f x *
      fderiv ℝ G x (gupCoordVec (Sum.inl i))) =
      -(∑ i, fderiv ℝ F x (gupCoordVec (Sum.inr i)) * f x *
        fderiv ℝ G x (gupCoordVec (Sum.inl i))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2, h3]
  ring

/-- Darboux specialization: when $f \equiv 1$ and $L \equiv 0$, `gupSmoothTwoForm` coincides with
the constant canonical Darboux form `(gupLinearSymplecticForm d 1 0 ...).constSmooth`. -/
theorem gupSmoothTwoForm_darboux (d : ℕ) :
    gupSmoothTwoForm d (fun _ ↦ 1) (fun _ ↦ 0)
        contDiff_const (fun _ ↦ one_ne_zero) (fun _ _ ↦ contDiff_const) =
      (gupLinearSymplecticForm d 1 0 one_ne_zero (by simp)).constSmooth := by
  apply TauCeti.SmoothBundleForm.ext_eval₂
  intro x v w
  rw [gupSmoothTwoForm_eval₂ d (fun _ ↦ 1) (fun _ ↦ 0) contDiff_const (fun _ ↦ one_ne_zero)
    (fun _ _ ↦ contDiff_const) (fun _ ↦ by simp) x v w,
    TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply, gupLinearSymplecticForm_apply]

/-- When $f \equiv 1$ and $L \equiv 0$, `gupSmoothTwoForm` is symplectic (closed and
nondegenerate). -/
theorem gupSmoothTwoForm_darboux_isSymplectic (d : ℕ) :
    TauCeti.SmoothTwoForm.IsSymplectic
      (gupSmoothTwoForm d (fun _ ↦ 1) (fun _ ↦ 0)
        contDiff_const (fun _ ↦ one_ne_zero) (fun _ _ ↦ contDiff_const)) := by
  rw [gupSmoothTwoForm_darboux]
  exact TauCeti.SymplecticForm.isSymplectic_constSmooth _

/-! ### Natural reduction charts and polar Darboux pullback -/

/-- If `chartX` is a natural reduction chart and the ambient coordinates form a Darboux frame
($f \equiv 1, L \equiv 0$), then `formRed` is symplectic on `U_Q`. -/
theorem IsNaturalReductionChart.isSymplectic_on_domain
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E_Q H_Q Q : Type*} [NormedAddCommGroup E_Q] [NormedSpace ℝ E_Q] [TopologicalSpace H_Q]
    {I_Q : ModelWithCorners ℝ E_Q H_Q} [TopologicalSpace Q] [ChartedSpace H_Q Q]
    [IsManifold I_Q ∞ Q]
    {E_Θ H_Θ Θ : Type*} [NormedAddCommGroup E_Θ] [NormedSpace ℝ E_Θ] [TopologicalSpace H_Θ]
    {I_Θ : ModelWithCorners ℝ E_Θ H_Θ} [TopologicalSpace Θ] [ChartedSpace H_Θ Θ]
    [IsManifold I_Θ ∞ Θ]
    {G_dual : Type*} [Zero G_dual] {d r : ℕ}
    {coord : M → (Fin d → ℝ) × (Fin d → ℝ)}
    {μ : M → G_dual} {π : (μ ⁻¹' {0}) → Q}
    {form : TauCeti.SmoothTwoForm I M} {formRed : TauCeti.SmoothTwoForm I_Q Q}
    {U_Q : TopologicalSpace.Opens Q} {chartX : U_Q → (Fin r → ℝ) × (Fin r → ℝ)}
    {param : Θ → M} {projX : Θ → (Fin r → ℝ) × (Fin r → ℝ)}
    (h : IsNaturalReductionChart I_Θ coord μ π form formRed U_Q chartX param projX)
    (hdarb : TauCeti.SmoothForm.mpullback coord h.coord_isLocalDiffeomorph.contMDiff
      (gupLinearSymplecticForm d 1 0 one_ne_zero (by simp)).constSmooth = form) :
    TauCeti.SmoothTwoForm.IsSymplectic
      (TauCeti.SmoothForm.mpullback (Subtype.val : U_Q → Q) contMDiff_subtype_val formRed) := by
  have hsymp0 :
      (gupLinearSymplecticForm r 1 0 one_ne_zero (by simp)).constSmooth.IsSymplectic :=
    TauCeti.SymplecticForm.isSymplectic_constSmooth _
  rw [← h.darboux_preserved hdarb]
  exact ⟨hsymp0.isClosed.mpullback chartX h.chartX_isLocalDiffeomorph.contMDiff,
    hsymp0.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph
      h.chartX_isLocalDiffeomorph⟩

/-- Polar parametrization $(r, \rho, \theta) \mapsto (r \cos \theta, r \sin \theta,
\rho \cos \theta, \rho \sin \theta)$ of the 2D zero angular-momentum constraint surface
$q_1 p_2 - q_2 p_1 = 0$ (Section 2.1, `main.tex` lines 233–241). -/
noncomputable def polarParam2D (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![t.1.1 0 * Real.cos t.2, t.1.1 0 * Real.sin t.2],
   ![t.1.2 0 * Real.cos t.2, t.1.2 0 * Real.sin t.2])

/-- Coordinate unfolding of `polarParam2D`. -/
lemma polarParam2D_def (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    polarParam2D t =
      (![t.1.1 0 * Real.cos t.2, t.1.1 0 * Real.sin t.2],
       ![t.1.2 0 * Real.cos t.2, t.1.2 0 * Real.sin t.2]) := by
  rfl

/-- Every point in the image of `polarParam2D` lies on the zero angular-momentum locus
$q_1 p_2 - q_2 p_1 = 0$. -/
theorem polarParam2D_mem_zero (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    (polarParam2D t).1 0 * (polarParam2D t).2 1 -
      (polarParam2D t).1 1 * (polarParam2D t).2 0 = 0 := by
  simp only [polarParam2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def polarFDerivCLM (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  let dr : (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).comp
      (ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ)
  let dρ : (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).comp
      (ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ)
  let dθ : (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ
  (ContinuousLinearMap.pi
      ![Real.cos t.2 • dr - (t.1.1 0 * Real.sin t.2) • dθ,
        Real.sin t.2 • dr + (t.1.1 0 * Real.cos t.2) • dθ]).prod
    (ContinuousLinearMap.pi
      ![Real.cos t.2 • dρ - (t.1.2 0 * Real.sin t.2) • dθ,
        Real.sin t.2 • dρ + (t.1.2 0 * Real.cos t.2) • dθ])

private lemma hasFDerivAt_polarParam2D (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    HasFDerivAt polarParam2D (polarFDerivCLM t) t := by
  let dr : (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).comp
      (ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ)
  let dρ : (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).comp
      (ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ)
  let dθ : (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ℝ
  have hcos : HasFDerivAt (fun s : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ Real.cos s.2)
      ((-Real.sin t.2) • dθ) t :=
    HasFDerivAt.congr_fderiv ((Real.hasDerivAt_cos t.2).comp_hasFDerivAt t dθ.hasFDerivAt)
      (ContinuousLinearMap.ext fun z ↦ by simp [dθ])
  have hsin : HasFDerivAt (fun s : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ Real.sin s.2)
      ((Real.cos t.2) • dθ) t :=
    (Real.hasDerivAt_sin t.2).comp_hasFDerivAt t dθ.hasFDerivAt
  refine HasFDerivAt.prodMk ?_ ?_
  · rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact HasFDerivAt.congr_fderiv (dr.hasFDerivAt.mul hcos)
        (ContinuousLinearMap.ext fun z ↦ by simp [dr, dθ]; ring)
    · exact HasFDerivAt.congr_fderiv (dr.hasFDerivAt.mul hsin)
        (ContinuousLinearMap.ext fun z ↦ by simp [dr, dθ]; ring)
  · rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact HasFDerivAt.congr_fderiv (dρ.hasFDerivAt.mul hcos)
        (ContinuousLinearMap.ext fun z ↦ by simp [dρ, dθ]; ring)
    · exact HasFDerivAt.congr_fderiv (dρ.hasFDerivAt.mul hsin)
        (ContinuousLinearMap.ext fun z ↦ by simp [dρ, dθ]; ring)

/-- Along `polarParam2D`, the tangent pullback of the 2D canonical Darboux bilinear form
`gupBilinForm 2 1 0` equals the 1D canonical Darboux bilinear form `gupBilinForm 1 1 0` in the
radial variables $(r, \rho)$ (cf. eq. `(2.14)` of `main.tex` at $f \equiv 1$). -/
theorem polarParam2D_pullback_darboux (t v w : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :
    gupBilinForm 2 1 0 (fderiv ℝ polarParam2D t v) (fderiv ℝ polarParam2D t w) =
      gupBilinForm 1 1 0 v.1 w.1 := by
  rw [(hasFDerivAt_polarParam2D t).fderiv]
  simp only [gupBilinForm_apply, polarFDerivCLM, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.pi_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.zero_apply, inv_one, one_pow, mul_zero, zero_mul, add_zero]
  have htrig : Real.cos t.2 ^ 2 + Real.sin t.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq t.2
  calc
    -1 * ((Real.cos t.2 * v.1.1 0 - t.1.1 0 * Real.sin t.2 * v.2) *
          (Real.cos t.2 * w.1.2 0 - t.1.2 0 * Real.sin t.2 * w.2) +
        (Real.sin t.2 * v.1.1 0 + t.1.1 0 * Real.cos t.2 * v.2) *
          (Real.sin t.2 * w.1.2 0 + t.1.2 0 * Real.cos t.2 * w.2)) +
      1 * ((Real.cos t.2 * v.1.2 0 - t.1.2 0 * Real.sin t.2 * v.2) *
          (Real.cos t.2 * w.1.1 0 - t.1.1 0 * Real.sin t.2 * w.2) +
        (Real.sin t.2 * v.1.2 0 + t.1.2 0 * Real.cos t.2 * v.2) *
          (Real.sin t.2 * w.1.1 0 + t.1.1 0 * Real.cos t.2 * w.2))
      = (-v.1.1 0 * w.1.2 0 + v.1.2 0 * w.1.1 0) * (Real.cos t.2 ^ 2 + Real.sin t.2 ^ 2) := by
          ring
    _ = -1 * (v.1.1 0 * w.1.2 0) + 1 * (v.1.2 0 * w.1.1 0) := by
          rw [htrig]
          ring

end Papers.arxiv_2511_20440

end
