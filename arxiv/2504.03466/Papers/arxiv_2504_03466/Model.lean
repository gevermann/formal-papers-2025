module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stationary VAR(1) Model, Covariance Parametrization, and Jacobian Structure

Foundational formalization of the stationary `VAR(1)` model associated with a directed graph
`G : Digraph V` on a finite vertex type `V`, following Bixuan Liu, *Identifiability of VAR(1)
model in a stationary setting* (`arXiv:2504.03466`):

1. **Parameter space `M_G` and spectral-radius contraction** (Section 2.1): `realSpectralRadius`,
   `SupportedOn`, `interactionSpace`, edge/parameter coordinates (`EdgeIdx`, `ParamIdx`,
   `matrixOfEdgeVec`, `edgeVecOfMatrix`, `paramVecOf`, `edgeSpaceOpen`, `paramSpaceOpen`),
   Kronecker spectral-radius contractivity via Gelfand's formula, Neumann-series invertibility,
   and openness of `edgeSpaceOpen` and `paramSpaceOpen`.
2. **Stationary covariance parametrization `φ_G` and discrete Lyapunov equation** (Section 1 &
   Appendix B): `sigmaOf`, Lyapunov uniqueness/symmetry, power-series expansion, nestedness
   (`var1Model`, `var1Model_mono`), and rational parametrization (`paramMatrixPoly`,
   `sigmaDenomPoly`, `sigmaNumPoly`, `sigmaDenomPoly_ne_zero`, `sigmaOf_eq_eval_div`,
   `sigmaNumPoly_symm`).
3. **Measure-zero non-invertibility** (Section 3): Lebesgue nullity of the locus where
   `1 - Λ(x) ⊗ₖ Λ(x)` fails to be invertible (`measure_setOf_not_isUnit_one_sub_kronecker_eq_zero`,
   `measure_nonInvertible_interactionSpace_eq_zero`).
4. **Jacobian matrix structure** (Section 3 & Appendix C–E): `commP`, `extBMatrix`, `psiProj`,
   directional-derivative Jacobian `extJacobian`, fixed-point and closed-form identities,
   algebraic-analytic derivative bridge `extJacobian_eq_ratDeriv`, and symmetric-coordinate
   `jacobianMatrix` over `Sym2 V` with rank invariance (`rank_jacobianMatrix_eq_rank_psiB`).

## Main declarations

* `Papers.arxiv_2504_03466.realSpectralRadius`, `Papers.arxiv_2504_03466.SupportedOn`,
  `Papers.arxiv_2504_03466.interactionSpace`, `Papers.arxiv_2504_03466.EdgeIdx`,
  `Papers.arxiv_2504_03466.ParamIdx`,
  `Papers.arxiv_2504_03466.matrixOfEdgeVec`, `Papers.arxiv_2504_03466.edgeVecOfMatrix`,
  `Papers.arxiv_2504_03466.paramVecOf`, `Papers.arxiv_2504_03466.edgeSpaceOpen`,
  `Papers.arxiv_2504_03466.paramSpaceOpen`,
  `Papers.arxiv_2504_03466.realSpectralRadius_kronecker_le`,
  `Papers.arxiv_2504_03466.realSpectralRadius_kronecker_lt_one`,
  `Papers.arxiv_2504_03466.isUnit_one_sub_of_realSpectralRadius_lt_one`,
  `Papers.arxiv_2504_03466.hasSum_pow_of_realSpectralRadius_lt_one`,
  `Papers.arxiv_2504_03466.isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one`,
  `Papers.arxiv_2504_03466.hasSum_pow_kronecker_of_realSpectralRadius_lt_one`,
  `Papers.arxiv_2504_03466.isOpen_realSpectralRadius_lt_one`,
  `Papers.arxiv_2504_03466.isOpen_edgeSpaceOpen`,
  `Papers.arxiv_2504_03466.isOpen_paramSpaceOpen`.
* `Papers.arxiv_2504_03466.sigmaOf`, `Papers.arxiv_2504_03466.vec_sigmaOf`,
  `Papers.arxiv_2504_03466.sigmaOf_eq_lyapunov`,
  `Papers.arxiv_2504_03466.sigmaOf_unique`, `Papers.arxiv_2504_03466.sigmaOf_isSymm`,
  `Papers.arxiv_2504_03466.sigmaOf_hasSum`, `Papers.arxiv_2504_03466.sigmaOf_apply_eq_tsum`,
  `Papers.arxiv_2504_03466.sigmaOf_mul_apply_eq_tsum`,
  `Papers.arxiv_2504_03466.sigmaOf_diag_pos`,
  `Papers.arxiv_2504_03466.var1Model`, `Papers.arxiv_2504_03466.var1Model_mono`,
  `Papers.arxiv_2504_03466.paramMatrixPoly`,
  `Papers.arxiv_2504_03466.sigmaDenomPoly`, `Papers.arxiv_2504_03466.sigmaNumPoly`,
  `Papers.arxiv_2504_03466.sigmaDenomPoly_ne_zero`,
  `Papers.arxiv_2504_03466.sigmaOf_eq_eval_div`,
  `Papers.arxiv_2504_03466.sigmaNumPoly_symm`.
* `Papers.arxiv_2504_03466.measure_setOf_not_isUnit_one_sub_kronecker_eq_zero`,
  `Papers.arxiv_2504_03466.measure_nonInvertible_interactionSpace_eq_zero`.
* `Papers.arxiv_2504_03466.commP`, `Papers.arxiv_2504_03466.extBMatrix`,
  `Papers.arxiv_2504_03466.psiProj`,
  `Papers.arxiv_2504_03466.extJacobian`, `Papers.arxiv_2504_03466.extJacobian_complete_eq`,
  `Papers.arxiv_2504_03466.psiProj_extJacobian_complete`,
  `Papers.arxiv_2504_03466.extJacobian_eq`,
  `Papers.arxiv_2504_03466.extJacobian_eq_psiProj_extBMatrix_mul_inv`,
  `Papers.arxiv_2504_03466.extJacobian_eq_ratDeriv`, `Papers.arxiv_2504_03466.jacobianMatrix`,
  `Papers.arxiv_2504_03466.sym2EquivOrderedPair`, `Papers.arxiv_2504_03466.card_sym2_eq`,
  `Papers.arxiv_2504_03466.rank_jacobianMatrix_eq_rank_extJacobian`,
  `Papers.arxiv_2504_03466.rank_jacobianMatrix_eq_rank_psiB`.

## Source correspondence

Corresponds to `main.tex` Section 2.1, Appendix B, and Section 3.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory MvPolynomial
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2504_03466

/-! ### 1. Parameter Space, Spectral Radius, and Edge Coordinates -/

section EdgeCoords

variable {V : Type*}

/-- A real matrix `Λ` is supported on a digraph `G` if entries outside edges of `G` vanish. -/
def SupportedOn (G : Digraph V) (Λ : Matrix V V ℝ) : Prop := ∀ i j, ¬ G.Adj i j → Λ i j = 0

/-- Definitional unfolding of `SupportedOn`. -/
theorem supportedOn_def (G : Digraph V) (Λ : Matrix V V ℝ) :
    SupportedOn G Λ ↔ ∀ i j, ¬ G.Adj i j → Λ i j = 0 := Iff.rfl

@[grind =] theorem supportedOn_iff {G : Digraph V} {Λ : Matrix V V ℝ} :
    SupportedOn G Λ ↔ ∀ i j, ¬ G.Adj i j → Λ i j = 0 := Iff.rfl

theorem SupportedOn.mono {G₁ G₂ : Digraph V} (hG : G₁ ≤ G₂) {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G₁ Λ) : SupportedOn G₂ Λ :=
  fun i j hnot ↦ hΛ i j (fun hadj ↦ hnot (hG hadj))

@[simp] theorem supportedOn_top (Λ : Matrix V V ℝ) : SupportedOn (⊤ : Digraph V) Λ :=
  fun _ _ h ↦ False.elim (h trivial)

@[simp] theorem supportedOn_zero (G : Digraph V) : SupportedOn G (0 : Matrix V V ℝ) :=
  fun _ _ _ ↦ rfl

theorem SupportedOn.add_single [DecidableEq V] {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) {a b : V} (hab : G.Adj a b) (t : ℝ) :
    SupportedOn G (Λ + Matrix.single a b t) := fun i j hnot ↦ by
  have hne : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact hnot hab
  simp [hne, hΛ i j hnot]

/-- Index type of directed edges `(i, j)` of a digraph `G`. -/
abbrev EdgeIdx (G : Digraph V) := {e : V × V // G.Adj e.1 e.2}

/-- Index type of VAR(1) parameters: directed edges of `G` together with noise variance `ω`. -/
abbrev ParamIdx (G : Digraph V) := EdgeIdx G ⊕ Unit

/-- Embed an edge-weight vector `x : EdgeIdx G → ℝ` as a `V × V` matrix supported on `G`. -/
noncomputable def matrixOfEdgeVec (G : Digraph V) (x : EdgeIdx G → ℝ) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦ if h : G.Adj i j then x ⟨(i, j), h⟩ else 0

/-- Definitional unfolding of `matrixOfEdgeVec`. -/
theorem matrixOfEdgeVec_def (G : Digraph V) (x : EdgeIdx G → ℝ) :
    matrixOfEdgeVec G x =
      by classical exact Matrix.of fun i j ↦ if h : G.Adj i j then x ⟨(i, j), h⟩ else 0 := rfl

@[simp, grind =] theorem matrixOfEdgeVec_apply_of_adj (G : Digraph V) (x : EdgeIdx G → ℝ)
    {i j : V} (h : G.Adj i j) : matrixOfEdgeVec G x i j = x ⟨(i, j), h⟩ := by
  classical simp [matrixOfEdgeVec, h]

@[simp, grind =] theorem matrixOfEdgeVec_apply_of_not_adj (G : Digraph V) (x : EdgeIdx G → ℝ)
    {i j : V} (h : ¬ G.Adj i j) : matrixOfEdgeVec G x i j = 0 := by
  classical simp [matrixOfEdgeVec, h]

theorem matrixOfEdgeVec_apply_ite (G : Digraph V) [DecidableRel G.Adj] (x : EdgeIdx G → ℝ)
    (i j : V) : matrixOfEdgeVec G x i j = if h : G.Adj i j then x ⟨(i, j), h⟩ else 0 := by
  split_ifs with h
  · exact matrixOfEdgeVec_apply_of_adj G x h
  · exact matrixOfEdgeVec_apply_of_not_adj G x h

@[simp] theorem supportedOn_matrixOfEdgeVec (G : Digraph V) (x : EdgeIdx G → ℝ) :
    SupportedOn G (matrixOfEdgeVec G x) := fun _ _ h ↦ matrixOfEdgeVec_apply_of_not_adj G x h

@[simp] theorem matrixOfEdgeVec_zero (G : Digraph V) : matrixOfEdgeVec G 0 = 0 := by
  ext i j; by_cases h : G.Adj i j <;> simp [h]

/-- Continuity of `matrixOfEdgeVec G`. -/
theorem continuous_matrixOfEdgeVec (G : Digraph V) : Continuous (matrixOfEdgeVec G) := by
  classical
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases h : G.Adj i j
  · simpa [matrixOfEdgeVec_apply_of_adj G _ h] using continuous_apply (⟨(i, j), h⟩ : EdgeIdx G)
  · simpa [matrixOfEdgeVec_apply_of_not_adj G _ h] using continuous_const

/-- Extract the edge-weight vector of a matrix `Λ` along edges of `G`. -/
def edgeVecOfMatrix (G : Digraph V) (Λ : Matrix V V ℝ) : EdgeIdx G → ℝ :=
  fun e ↦ Λ e.1.1 e.1.2

/-- Definitional unfolding of `edgeVecOfMatrix`. -/
theorem edgeVecOfMatrix_def (G : Digraph V) (Λ : Matrix V V ℝ) :
    edgeVecOfMatrix G Λ = fun e ↦ Λ e.1.1 e.1.2 := rfl

@[simp, grind =] theorem edgeVecOfMatrix_apply (G : Digraph V) (Λ : Matrix V V ℝ)
    (e : EdgeIdx G) : edgeVecOfMatrix G Λ e = Λ e.1.1 e.1.2 := rfl

@[simp] theorem edgeVecOfMatrix_matrixOfEdgeVec (G : Digraph V) (x : EdgeIdx G → ℝ) :
    edgeVecOfMatrix G (matrixOfEdgeVec G x) = x := by ext ⟨⟨i, j⟩, h⟩; simp [h]

theorem matrixOfEdgeVec_edgeVecOfMatrix (G : Digraph V) {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) : matrixOfEdgeVec G (edgeVecOfMatrix G Λ) = Λ := by
  ext i j; by_cases h : G.Adj i j <;> simp [h, hΛ i j]

/-- Combine `(Λ, ω)` into a parameter vector `ParamIdx G → ℝ`. -/
def paramVecOf (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) : ParamIdx G → ℝ :=
  Sum.elim (edgeVecOfMatrix G Λ) (fun _ ↦ ω)

/-- Definitional unfolding of `paramVecOf`. -/
theorem paramVecOf_def (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    paramVecOf G Λ ω = Sum.elim (edgeVecOfMatrix G Λ) (fun _ ↦ ω) := rfl

@[simp, grind =] theorem paramVecOf_inl (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ)
    (e : EdgeIdx G) : paramVecOf G Λ ω (Sum.inl e) = Λ e.1.1 e.1.2 := rfl

@[simp, grind =] theorem paramVecOf_inr (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ)
    (u : Unit) : paramVecOf G Λ ω (Sum.inr u) = ω := rfl

end EdgeCoords

section SpectralRadius

variable {V : Type*} [Fintype V]

/-- Complexified spectral radius `ρ(A) : ℝ≥0∞` of a real square matrix `A`. -/
noncomputable def realSpectralRadius (A : Matrix V V ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (A.map Complex.ofReal)

/-- Definitional unfolding of `realSpectralRadius`. -/
theorem realSpectralRadius_def (A : Matrix V V ℝ) :
    realSpectralRadius A = spectralRadius ℂ (A.map Complex.ofReal) := rfl

/-- The interaction parameter space `M_G` of matrices supported on `G` with `ρ(Λ) < 1`. -/
def interactionSpace (G : Digraph V) : Set (Matrix V V ℝ) :=
  {Λ | realSpectralRadius Λ < 1 ∧ SupportedOn G Λ}

/-- Definitional unfolding of `interactionSpace`. -/
theorem interactionSpace_def (G : Digraph V) :
    interactionSpace G = {Λ | realSpectralRadius Λ < 1 ∧ SupportedOn G Λ} := rfl

@[simp, grind =] theorem mem_interactionSpace_iff {G : Digraph V} {Λ : Matrix V V ℝ} :
    Λ ∈ interactionSpace G ↔ realSpectralRadius Λ < 1 ∧ SupportedOn G Λ := Iff.rfl

theorem interactionSpace_mono {G₁ G₂ : Digraph V} (hG : G₁ ≤ G₂) :
    interactionSpace G₁ ⊆ interactionSpace G₂ := fun _ ⟨hρ, hs⟩ ↦ ⟨hρ, hs.mono hG⟩

/-- Open edge-parameter domain `{x : EdgeIdx G → ℝ | ρ(matrixOfEdgeVec G x) < 1}`. -/
def edgeSpaceOpen (G : Digraph V) : Set (EdgeIdx G → ℝ) :=
  {x | realSpectralRadius (matrixOfEdgeVec G x) < 1}

/-- Definitional unfolding of `edgeSpaceOpen`. -/
theorem edgeSpaceOpen_def (G : Digraph V) :
    edgeSpaceOpen G = {x | realSpectralRadius (matrixOfEdgeVec G x) < 1} := rfl

@[simp, grind =] theorem mem_edgeSpaceOpen_iff {G : Digraph V} {x : EdgeIdx G → ℝ} :
    x ∈ edgeSpaceOpen G ↔ realSpectralRadius (matrixOfEdgeVec G x) < 1 := Iff.rfl

/-- Open full parameter domain `{θ : ParamIdx G → ℝ | ρ(Λ(θ)) < 1 ∧ 0 < ω(θ)}`. -/
def paramSpaceOpen (G : Digraph V) : Set (ParamIdx G → ℝ) :=
  {θ | realSpectralRadius (matrixOfEdgeVec G (θ ∘ Sum.inl)) < 1 ∧ 0 < θ (Sum.inr ())}

/-- Definitional unfolding of `paramSpaceOpen`. -/
theorem paramSpaceOpen_def (G : Digraph V) :
    paramSpaceOpen G =
      {θ | realSpectralRadius (matrixOfEdgeVec G (θ ∘ Sum.inl)) < 1 ∧ 0 < θ (Sum.inr ())} := rfl

@[simp, grind =] theorem mem_paramSpaceOpen_iff {G : Digraph V} {θ : ParamIdx G → ℝ} :
    θ ∈ paramSpaceOpen G ↔
      realSpectralRadius (matrixOfEdgeVec G (θ ∘ Sum.inl)) < 1 ∧ 0 < θ (Sum.inr ()) := Iff.rfl

/-- Transpose invariance of `realSpectralRadius`. -/
@[simp] theorem realSpectralRadius_transpose (A : Matrix V V ℝ) :
    realSpectralRadius Aᵀ = realSpectralRadius A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [realSpectralRadius_def, realSpectralRadius_def, hmap, Matrix.spectralRadius_transpose]

/-- The spectral radius of the zero matrix is `0`. -/
@[simp] theorem realSpectralRadius_zero : realSpectralRadius (0 : Matrix V V ℝ) = 0 := by
  have hmap : (0 : Matrix V V ℝ).map Complex.ofReal = 0 := by ext i j; simp
  rw [realSpectralRadius_def, hmap, spectrum.spectralRadius_zero]

section KroneckerSpectralRadius

open scoped Matrix.Norms.Operator

private lemma linfty_opNNNorm_kronecker_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : ‖A ⊗ₖ B‖₊ ≤ ‖A‖₊ * ‖B‖₊ := by
  rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun ⟨i₁, i₂⟩ _ ↦ ?_
  calc ∑ j : m × n, ‖(A ⊗ₖ B) (i₁, i₂) j‖₊
      = ∑ j₁ : m, ∑ j₂ : n, ‖A i₁ j₁‖₊ * ‖B i₂ j₂‖₊ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          simp [nnNorm_mul]
    _ = (∑ j₁ : m, ‖A i₁ j₁‖₊) * (∑ j₂ : n, ‖B i₂ j₂‖₊) := (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ (Finset.univ.sup fun r ↦ ∑ j₁, ‖A r j₁‖₊) *
          (Finset.univ.sup fun r ↦ ∑ j₂, ‖B r j₂‖₊) :=
        mul_le_mul' (Finset.le_sup (f := fun r ↦ ∑ j₁, ‖A r j₁‖₊) (Finset.mem_univ i₁))
          (Finset.le_sup (f := fun r ↦ ∑ j₂, ‖B r j₂‖₊) (Finset.mem_univ i₂))

private lemma kronecker_pow_eq [DecidableEq V] (A B : Matrix V V ℂ) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

private lemma gelfandRadius_kronecker_le [DecidableEq V] (A B : Matrix V V ℂ) :
    gelfandRadius (A ⊗ₖ B) ≤ gelfandRadius A * gelfandRadius B := by
  refine le_of_tendsto_of_tendsto' (tendsto_gelfandRadius' (A ⊗ₖ B))
    ((tendsto_gelfandRadius' A).mul (tendsto_gelfandRadius' B)) fun k ↦ ?_
  rw [kronecker_pow_eq]
  have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
  have hle : ‖(A ^ (k : ℕ)) ⊗ₖ (B ^ (k : ℕ))‖ ≤ ‖A ^ (k : ℕ)‖ * ‖B ^ (k : ℕ)‖ :=
    NNReal.coe_le_coe.mpr (linfty_opNNNorm_kronecker_le _ _)
  calc ‖(A ^ (k : ℕ)) ⊗ₖ (B ^ (k : ℕ))‖ ^ (k : ℝ)⁻¹
      ≤ (‖A ^ (k : ℕ)‖ * ‖B ^ (k : ℕ)‖) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (norm_nonneg _) hle hk_pos.le
    _ = ‖A ^ (k : ℕ)‖ ^ (k : ℝ)⁻¹ * ‖B ^ (k : ℕ)‖ ^ (k : ℝ)⁻¹ :=
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

private lemma spectralRadius_lt_one_iff_exists_linfty_sum_lt_one [DecidableEq V]
    (A : Matrix V V ℂ) :
    spectralRadius ℂ A < 1 ↔ ∃ k : ℕ, 0 < k ∧ ∀ i : V, ∑ j : V, ‖(A ^ k) i j‖ < 1 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  have hiff : ∀ k : ℕ, ‖A ^ k‖ < 1 ↔ ∀ i : V, ∑ j : V, ‖(A ^ k) i j‖ < 1 := fun k ↦ by
    rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe,
      Finset.sup_lt_iff zero_lt_one]
    simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_lt_coe, NNReal.coe_sum,
      coe_nnNorm, NNReal.coe_one]
  constructor
  · intro h
    have hgr : gelfandRadius A < 1 := ENNReal.ofReal_lt_one.mp (by simpa using h)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_gelfandRadius A).eventually_lt_const hgr)
    refine ⟨max N 1, by positivity, (hiff (max N 1)).mp ?_⟩
    have hk_pos : (0 : ℝ) < (max N 1 : ℕ) := by positivity
    have hlt := hN (max N 1) (le_max_left _ _)
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one hk_pos,
      ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
      Real.one_rpow] at hlt
    exact hlt
  · rintro ⟨k, hk, hsum⟩
    have hpow_lt : gelfandRadius A ^ k < 1 :=
      (gelfandRadius_pow_le_norm_pow A hk.ne').trans_lt ((hiff k).mpr hsum)
    have hgr_lt : gelfandRadius A < 1 := by
      by_contra! hge; exact hpow_lt.not_ge (one_le_pow₀ hge)
    exact ENNReal.ofReal_lt_one.mpr hgr_lt

/-- **Kronecker spectral-radius submultiplicativity**: `ρ(A ⊗ₖ B) ≤ ρ(A) * ρ(B)`. -/
theorem realSpectralRadius_kronecker_le (A B : Matrix V V ℝ) :
    realSpectralRadius (A ⊗ₖ B) ≤ realSpectralRadius A * realSpectralRadius B := by
  classical
  have hmap : (A ⊗ₖ B).map Complex.ofReal = A.map Complex.ofReal ⊗ₖ B.map Complex.ofReal := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp
  rw [realSpectralRadius_def, realSpectralRadius_def, realSpectralRadius_def, hmap,
    spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius,
    spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_mul (gelfandRadius_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (gelfandRadius_kronecker_le _ _)

end KroneckerSpectralRadius

/-- If `realSpectralRadius Λ < 1`, then `realSpectralRadius (Λ ⊗ₖ Λ) < 1`. -/
theorem realSpectralRadius_kronecker_lt_one {Λ : Matrix V V ℝ} (hΛ : realSpectralRadius Λ < 1) :
    realSpectralRadius (Λ ⊗ₖ Λ) < 1 := calc
  realSpectralRadius (Λ ⊗ₖ Λ)
      ≤ realSpectralRadius Λ * realSpectralRadius Λ := realSpectralRadius_kronecker_le Λ Λ
  _ ≤ 1 * realSpectralRadius Λ := mul_le_mul_of_nonneg_right hΛ.le bot_le
  _ < 1 := by rwa [one_mul]

/-- If `realSpectralRadius Λ < 1`, then `realSpectralRadius (Λᵀ ⊗ₖ Λᵀ) < 1`. -/
theorem realSpectralRadius_kronecker_transpose_lt_one {Λ : Matrix V V ℝ}
    (hΛ : realSpectralRadius Λ < 1) : realSpectralRadius (Λᵀ ⊗ₖ Λᵀ) < 1 := by
  rw [← Matrix.transpose_kronecker, realSpectralRadius_transpose]
  exact realSpectralRadius_kronecker_lt_one hΛ

/-- `{Λ : Matrix V V ℝ | realSpectralRadius Λ < 1}` is open in `Matrix V V ℝ`. -/
theorem isOpen_realSpectralRadius_lt_one :
    IsOpen {Λ : Matrix V V ℝ | realSpectralRadius Λ < 1} := by
  classical
  have hset : {Λ : Matrix V V ℝ | realSpectralRadius Λ < 1} =
      ⋃ (k : ℕ) (_ : 0 < k), ⋂ i : V,
        {Λ : Matrix V V ℝ | ∑ j : V, ‖((Λ.map Complex.ofReal) ^ k) i j‖ < 1} := by
    ext Λ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop,
      realSpectralRadius_def, spectralRadius_lt_one_iff_exists_linfty_sum_lt_one]
  rw [hset]
  refine isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_iInter_of_finite fun i ↦ ?_
  have hcont_pow : Continuous (fun Λ : Matrix V V ℝ ↦ (Λ.map Complex.ofReal) ^ k) :=
    (continuous_id.matrix_map Complex.continuous_ofReal).pow k
  exact isOpen_Iio.preimage (continuous_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp (continuous_apply i)).comp hcont_pow).norm)

/-- `edgeSpaceOpen G` is open in `EdgeIdx G → ℝ`. -/
theorem isOpen_edgeSpaceOpen (G : Digraph V) : IsOpen (edgeSpaceOpen G) :=
  isOpen_realSpectralRadius_lt_one.preimage (continuous_matrixOfEdgeVec G)

/-- `paramSpaceOpen G` is open in `ParamIdx G → ℝ`. -/
theorem isOpen_paramSpaceOpen (G : Digraph V) : IsOpen (paramSpaceOpen G) := by
  have h1 : Continuous (fun θ : ParamIdx G → ℝ ↦ θ ∘ Sum.inl) :=
    continuous_pi fun e ↦ continuous_apply (Sum.inl e)
  have h2 : Continuous (fun θ : ParamIdx G → ℝ ↦ θ (Sum.inr ())) :=
    continuous_apply (Sum.inr ())
  exact ((isOpen_edgeSpaceOpen G).preimage h1).inter (isOpen_Ioi.preimage h2)

/-- `0` lies in `edgeSpaceOpen G`. -/
theorem zero_mem_edgeSpaceOpen (G : Digraph V) : (0 : EdgeIdx G → ℝ) ∈ edgeSpaceOpen G := by
  simp [mem_edgeSpaceOpen_iff]

/-- `(0, 1)` lies in `paramSpaceOpen G`. -/
theorem zero_one_mem_paramSpaceOpen (G : Digraph V) :
    Sum.elim (0 : EdgeIdx G → ℝ) (fun _ : Unit ↦ (1 : ℝ)) ∈ paramSpaceOpen G := by
  refine ⟨?_, by simp⟩
  have hzero : (Sum.elim (0 : EdgeIdx G → ℝ) (fun _ : Unit ↦ (1 : ℝ)) ∘ Sum.inl) = 0 := by
    ext e; rfl
  rw [hzero]; exact zero_mem_edgeSpaceOpen G

end SpectralRadius

section NeumannAndUnits

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isSchurStable_of_realSpectralRadius_lt_one {A : Matrix V V ℝ}
    (hA : realSpectralRadius A < 1) : A.IsSchurStable := by
  by_cases hne : Nonempty V
  · exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mpr hA
  · have : IsEmpty V := not_nonempty_iff.mp hne; exact Matrix.isSchurStable_of_isEmpty A

/-- If `realSpectralRadius A < 1`, then `1 - A` is a unit. -/
theorem isUnit_one_sub_of_realSpectralRadius_lt_one {A : Matrix V V ℝ}
    (hA : realSpectralRadius A < 1) : IsUnit ((1 : Matrix V V ℝ) - A) :=
  (isSchurStable_of_realSpectralRadius_lt_one hA).isUnit_one_sub

/-- Neumann series: if `realSpectralRadius A < 1`, then `∑' k, A ^ k = (1 - A)⁻¹`. -/
theorem hasSum_pow_of_realSpectralRadius_lt_one {A : Matrix V V ℝ}
    (hA : realSpectralRadius A < 1) :
    HasSum (fun k : ℕ ↦ A ^ k) ((1 : Matrix V V ℝ) - A)⁻¹ :=
  (isSchurStable_of_realSpectralRadius_lt_one hA).hasSum_pow_inv_one_sub

/-- If `realSpectralRadius Λ < 1`, then `1 - Λ ⊗ₖ Λ` is a unit. -/
theorem isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one {Λ : Matrix V V ℝ}
    (hΛ : realSpectralRadius Λ < 1) : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ) :=
  isUnit_one_sub_of_realSpectralRadius_lt_one (realSpectralRadius_kronecker_lt_one hΛ)

/-- If `realSpectralRadius Λ < 1`, then `1 - Λᵀ ⊗ₖ Λᵀ` is a unit. -/
theorem isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one {Λ : Matrix V V ℝ}
    (hΛ : realSpectralRadius Λ < 1) : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ) :=
  isUnit_one_sub_of_realSpectralRadius_lt_one (realSpectralRadius_kronecker_transpose_lt_one hΛ)

private lemma kronecker_pow_real (A B : Matrix V V ℝ) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

/-- If `realSpectralRadius Λ < 1`, then `∑' k, (Λ ^ k) ⊗ₖ (Λ ^ k) = (1 - Λ ⊗ₖ Λ)⁻¹`. -/
theorem hasSum_pow_kronecker_of_realSpectralRadius_lt_one {Λ : Matrix V V ℝ}
    (hΛ : realSpectralRadius Λ < 1) :
    HasSum (fun k : ℕ ↦ (Λ ^ k) ⊗ₖ (Λ ^ k)) ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)⁻¹ := by
  simpa [kronecker_pow_real] using
    hasSum_pow_of_realSpectralRadius_lt_one (realSpectralRadius_kronecker_lt_one hΛ)

/-- If `realSpectralRadius Λ < 1`, then `∑' k, (Λ ^ k)ᵀ ⊗ₖ (Λ ^ k)ᵀ = (1 - Λᵀ ⊗ₖ Λᵀ)⁻¹`. -/
theorem hasSum_pow_kronecker_transpose_of_realSpectralRadius_lt_one {Λ : Matrix V V ℝ}
    (hΛ : realSpectralRadius Λ < 1) :
    HasSum (fun k : ℕ ↦ (Λ ^ k)ᵀ ⊗ₖ (Λ ^ k)ᵀ)
      ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)⁻¹ := by
  simpa [kronecker_pow_real, Matrix.transpose_pow] using
    hasSum_pow_of_realSpectralRadius_lt_one (realSpectralRadius_kronecker_transpose_lt_one hΛ)

end NeumannAndUnits

/-! ### 2. Stationary Covariance Parametrization, Lyapunov Equation, and Rationality -/

section CovarianceAndLyapunov

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Stationary covariance matrix `φ(Λ, ω) = vec⁻¹((I - Λᵀ ⊗ Λᵀ)⁻¹ vec(ω I))`. -/
noncomputable def sigmaOf (Λ : Matrix V V ℝ) (ω : ℝ) : Matrix V V ℝ :=
  (Matrix.vecLinearEquiv ℝ V V).symm
    (((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)⁻¹ *ᵥ (ω • (1 : Matrix V V ℝ)).vec)

/-- Definitional unfolding of `sigmaOf`. -/
theorem sigmaOf_def (Λ : Matrix V V ℝ) (ω : ℝ) :
    sigmaOf Λ ω = (Matrix.vecLinearEquiv ℝ V V).symm
      (((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)⁻¹ *ᵥ (ω • (1 : Matrix V V ℝ)).vec) := rfl

/-- Vectorization formula for `sigmaOf`. -/
theorem vec_sigmaOf (Λ : Matrix V V ℝ) (ω : ℝ) :
    (sigmaOf Λ ω).vec =
      ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)⁻¹ *ᵥ (ω • (1 : Matrix V V ℝ)).vec := by
  rw [sigmaOf_def, ← Matrix.coe_vecLinearEquiv]
  exact (Matrix.vecLinearEquiv ℝ V V).apply_symm_apply _

/-- `1 - Λᵀ ⊗ₖ Λᵀ` is a unit if and only if `1 - Λ ⊗ₖ Λ` is a unit. -/
theorem isUnit_one_sub_kronecker_transpose_iff (Λ : Matrix V V ℝ) :
    IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ) ↔
      IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ) := by
  have htr : (1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ =
      ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_kronecker]
  rw [htr, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]

/-- `sigmaOf Λ ω` solves the discrete Lyapunov equation `S = Λᵀ S Λ + ω I` whenever
`1 - Λᵀ ⊗ₖ Λᵀ` is invertible. -/
theorem sigmaOf_eq_lyapunov {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) :
    sigmaOf Λ ω = Λᵀ * sigmaOf Λ ω * Λ + ω • (1 : Matrix V V ℝ) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hvec : ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ) *ᵥ (sigmaOf Λ ω).vec =
      (ω • (1 : Matrix V V ℝ)).vec := by
    rw [vec_sigmaOf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose,
    ← Matrix.vec_sub] at hvec
  exact (eq_add_of_sub_eq (Matrix.vec_inj.mp hvec)).trans (add_comm _ _)

/-- Uniqueness of solutions to `S = Λᵀ S Λ + ω I` whenever `1 - Λᵀ ⊗ₖ Λᵀ` is invertible. -/
theorem sigmaOf_unique {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) {ω : ℝ} {S : Matrix V V ℝ} :
    S = Λᵀ * S * Λ + ω • (1 : Matrix V V ℝ) ↔ S = sigmaOf Λ ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sigmaOf_eq_lyapunov hu ω⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsub : ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ) *ᵥ S.vec =
      (ω • (1 : Matrix V V ℝ)).vec := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.kronecker_mulVec_vec,
      Matrix.transpose_transpose, ← Matrix.vec_sub, sub_eq_of_eq_add (h.trans (add_comm _ _))]
  have hinv := congrArg (((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)⁻¹ *ᵥ ·) hsub
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
  exact Matrix.vec_inj.mp (hinv.trans (vec_sigmaOf Λ ω).symm)

/-- Symmetry of `sigmaOf Λ ω` whenever `1 - Λᵀ ⊗ₖ Λᵀ` is invertible. -/
theorem sigmaOf_isSymm {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) :
    (sigmaOf Λ ω).IsSymm := by
  have htr : (sigmaOf Λ ω)ᵀ = Λᵀ * (sigmaOf Λ ω)ᵀ * Λ + ω • (1 : Matrix V V ℝ) := by
    conv_lhs => rw [sigmaOf_eq_lyapunov hu ω]
    simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.mul_assoc]
  exact (sigmaOf_unique hu).mp htr

/-- Unconditional symmetry of `sigmaOf Λ ω` for all `Λ` and `ω`. -/
theorem sigmaOf_isSymm_always (Λ : Matrix V V ℝ) (ω : ℝ) : (sigmaOf Λ ω).IsSymm := by
  by_cases hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)
  · exact sigmaOf_isSymm hu ω
  · have hinv : ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hu]
    have hzero : sigmaOf Λ ω = 0 := by rw [sigmaOf_def, hinv, Matrix.zero_mulVec]; ext i j; simp
    rw [hzero, Matrix.IsSymm, Matrix.transpose_zero]

/-- Scaling in the noise variance `ω`: `sigmaOf Λ ω = ω • sigmaOf Λ 1`. -/
theorem sigmaOf_smul_omega (Λ : Matrix V V ℝ) (ω : ℝ) : sigmaOf Λ ω = ω • sigmaOf Λ 1 := by
  apply Matrix.vec_inj.mp
  rw [Matrix.vec_smul, vec_sigmaOf, vec_sigmaOf, ← Matrix.mulVec_smul]
  simp [Matrix.vec_smul]

/-- At `Λ = 0`, `sigmaOf 0 ω = ω • 1`. -/
@[simp] theorem sigmaOf_zero_left (ω : ℝ) :
    sigmaOf (0 : Matrix V V ℝ) ω = ω • (1 : Matrix V V ℝ) := by
  rw [sigmaOf_eq_lyapunov (by simp)]; simp

/-- Power-series expansion `HasSum (fun k ↦ ω • ((Λ ^ k)ᵀ * Λ ^ k)) (sigmaOf Λ ω)` when
`realSpectralRadius Λ < 1`. -/
theorem sigmaOf_hasSum {Λ : Matrix V V ℝ} (hΛ : realSpectralRadius Λ < 1) (ω : ℝ) :
    HasSum (fun k : ℕ ↦ ω • ((Λ ^ k)ᵀ * Λ ^ k)) (sigmaOf Λ ω) := by
  have hsum := hasSum_pow_kronecker_transpose_of_realSpectralRadius_lt_one hΛ
  let φ : Matrix (V × V) (V × V) ℝ →+ Matrix V V ℝ :=
    { toFun := fun M ↦ (Matrix.vecLinearEquiv ℝ V V).symm (M *ᵥ (ω • (1 : Matrix V V ℝ)).vec)
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp [Matrix.add_mulVec] }
  have hcont : Continuous φ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.vecLinearEquiv_symm_apply,
      Matrix.mulVec, dotProduct]
    fun_prop
  have hlin : (fun k : ℕ ↦ φ ((Λ ^ k)ᵀ ⊗ₖ (Λ ^ k)ᵀ)) =
      fun k : ℕ ↦ ω • ((Λ ^ k)ᵀ * Λ ^ k) := by
    funext k
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.vecLinearEquiv_symm_vec]
  rw [← hlin, sigmaOf_def]
  exact hsum.map φ hcont

/-- Summability of the power-series entries of `sigmaOf Λ ω`. -/
theorem summable_sigmaOf_series {Λ : Matrix V V ℝ} (hΛ : realSpectralRadius Λ < 1) (i j : V) :
    Summable (fun k : ℕ ↦ ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l j) := by
  have hij := Pi.summable.mp (Pi.summable.mp (sigmaOf_hasSum hΛ 1).summable i) j
  simp only [one_smul, Matrix.mul_apply, Matrix.transpose_apply] at hij; exact hij

/-- Entrywise series formula for `sigmaOf Λ ω` when `realSpectralRadius Λ < 1`. -/
theorem sigmaOf_apply_eq_tsum {Λ : Matrix V V ℝ} (hΛ : realSpectralRadius Λ < 1) (ω : ℝ)
    (i j : V) :
    sigmaOf Λ ω i j = ω * ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l j := by
  have h := Pi.hasSum.mp (Pi.hasSum.mp (sigmaOf_hasSum hΛ ω) i) j
  rw [← h.tsum_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  exact tsum_mul_left

/-- Entrywise series formula for `sigmaOf Λ ω * Λ` when `realSpectralRadius Λ < 1`. -/
theorem sigmaOf_mul_apply_eq_tsum {Λ : Matrix V V ℝ} (hΛ : realSpectralRadius Λ < 1) (ω : ℝ)
    (i j : V) :
    (sigmaOf Λ ω * Λ) i j =
      ω * ∑ s : V, ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j := by
  rw [Matrix.mul_apply]
  calc ∑ s : V, sigmaOf Λ ω i s * Λ s j
      = ∑ s : V, ω * ((∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l s) * Λ s j) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [sigmaOf_apply_eq_tsum hΛ ω i s, mul_assoc]
    _ = ω * ∑ s : V, (∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l s) * Λ s j :=
        (Finset.mul_sum _ _ _).symm
    _ = ω * ∑ s : V, ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j := by
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← tsum_mul_right]; congr 1; funext k; exact Finset.sum_mul _ _ _

/-- Lower bound `ω ≤ sigmaOf Λ ω i i` when `realSpectralRadius Λ < 1` and `0 < ω`. -/
theorem sigmaOf_diag_pos {Λ : Matrix V V ℝ} (hΛ : realSpectralRadius Λ < 1) {ω : ℝ} (hω : 0 < ω)
    (i : V) : ω ≤ sigmaOf Λ ω i i := by
  rw [sigmaOf_apply_eq_tsum hΛ ω i i]
  have h0 : 1 ≤ ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l i := by
    have hle := (summable_sigmaOf_series hΛ i i).le_tsum 0
      (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _)
    simpa [Matrix.one_apply] using hle
  nlinarith

/-- Strict positivity of diagonal entries `0 < sigmaOf Λ ω i i` when `ρ(Λ) < 1` and `0 < ω`. -/
theorem sigmaOf_diag_pos' {Λ : Matrix V V ℝ} (hΛ : realSpectralRadius Λ < 1) {ω : ℝ}
    (hω : 0 < ω) (i : V) : 0 < sigmaOf Λ ω i i :=
  lt_of_lt_of_le hω (sigmaOf_diag_pos hΛ hω i)

/-- The stationary VAR(1) model `M_G` of covariance matrices generated by `(Λ, ω) ∈ M_G × ℝ⁺`. -/
def var1Model (G : Digraph V) : Set (Matrix V V ℝ) :=
  {S | ∃ Λ ∈ interactionSpace G, ∃ ω > 0, S = sigmaOf Λ ω}

/-- Definitional unfolding of `var1Model`. -/
theorem var1Model_def (G : Digraph V) :
    var1Model G = {S | ∃ Λ ∈ interactionSpace G, ∃ ω > 0, S = sigmaOf Λ ω} := rfl

@[simp, grind =] theorem mem_var1Model_iff {G : Digraph V} {S : Matrix V V ℝ} :
    S ∈ var1Model G ↔ ∃ Λ ∈ interactionSpace G, ∃ ω > 0, S = sigmaOf Λ ω := Iff.rfl

/-- Nestedness of stationary VAR(1) models (Remark 1): subgraphs yield sub-models. -/
theorem var1Model_mono {G₁ G₂ : Digraph V} (hG : G₁ ≤ G₂) : var1Model G₁ ⊆ var1Model G₂ :=
  fun _ ⟨Λ, hΛ, ω, hω, hS⟩ ↦ ⟨Λ, interactionSpace_mono hG hΛ, ω, hω, hS⟩

end CovarianceAndLyapunov

section Rationality

/-- Generic matrix of polynomial indeterminates associated to edges of `G`. -/
noncomputable def paramMatrixPoly {V : Type*} (G : Digraph V) :
    Matrix V V (MvPolynomial (ParamIdx G) ℝ) := by
  classical
  exact Matrix.of fun i j ↦ if h : G.Adj i j then MvPolynomial.X (Sum.inl ⟨(i, j), h⟩) else 0

/-- Definitional unfolding of `paramMatrixPoly`. -/
theorem paramMatrixPoly_def {V : Type*} (G : Digraph V) :
    paramMatrixPoly G = by
      classical
      exact Matrix.of fun i j ↦
        if h : G.Adj i j then MvPolynomial.X (Sum.inl ⟨(i, j), h⟩) else 0 := rfl

@[simp] theorem paramMatrixPoly_apply_of_adj {V : Type*} (G : Digraph V) {i j : V}
    (h : G.Adj i j) : paramMatrixPoly G i j = MvPolynomial.X (Sum.inl ⟨(i, j), h⟩) := by
  classical simp [paramMatrixPoly, h]

@[simp] theorem paramMatrixPoly_apply_of_not_adj {V : Type*} (G : Digraph V) {i j : V}
    (h : ¬ G.Adj i j) : paramMatrixPoly G i j = 0 := by
  classical simp [paramMatrixPoly, h]

/-- Evaluating `paramMatrixPoly G` at `θ` recovers `matrixOfEdgeVec G (θ ∘ Sum.inl)`. -/
theorem map_eval_paramMatrixPoly {V : Type*} (G : Digraph V) (θ : ParamIdx G → ℝ) :
    (paramMatrixPoly G).map (MvPolynomial.eval θ) = matrixOfEdgeVec G (θ ∘ Sum.inl) := by
  ext i j; by_cases h : G.Adj i j <;> simp [h]

/-- Evaluating `paramMatrixPoly G` at `paramVecOf G Λ ω` recovers `Λ` when `SupportedOn G Λ`. -/
theorem map_paramVecOf_paramMatrixPoly {V : Type*} (G : Digraph V) {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) (ω : ℝ) :
    (paramMatrixPoly G).map (MvPolynomial.eval (paramVecOf G Λ ω)) = Λ := by
  rw [map_eval_paramMatrixPoly]
  have hcomp : paramVecOf G Λ ω ∘ Sum.inl = edgeVecOfMatrix G Λ := by ext e; rfl
  rw [hcomp, matrixOfEdgeVec_edgeVecOfMatrix G hΛ]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Common denominator polynomial `det (1 - Λ_polyᵀ ⊗ₖ Λ_polyᵀ)` of `φ_G`. -/
noncomputable def sigmaDenomPoly (G : Digraph V) : MvPolynomial (ParamIdx G) ℝ :=
  ((1 : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ)) -
    (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ).det

/-- Definitional unfolding of `sigmaDenomPoly`. -/
theorem sigmaDenomPoly_def (G : Digraph V) :
    sigmaDenomPoly G = ((1 : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ)) -
      (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ).det := rfl

/-- Numerator polynomial of entry `(i, j)` of `φ_G`. -/
noncomputable def sigmaNumPoly (G : Digraph V) (i j : V) : MvPolynomial (ParamIdx G) ℝ :=
  MvPolynomial.X (Sum.inr ()) *
    ∑ l : V, ((1 : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ)) -
      (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ).adjugate (j, i) (l, l)

/-- Definitional unfolding of `sigmaNumPoly`. -/
theorem sigmaNumPoly_def (G : Digraph V) (i j : V) :
    sigmaNumPoly G i j = MvPolynomial.X (Sum.inr ()) *
      ∑ l : V, ((1 : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ)) -
        (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ).adjugate (j, i) (l, l) := rfl

private lemma map_one_sub_kronecker_paramMatrixPoly (G : Digraph V) (θ : ParamIdx G → ℝ) :
    (MvPolynomial.aeval (R := ℝ) θ).mapMatrix
        ((1 : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ)) -
          (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ) =
      1 - (matrixOfEdgeVec G (θ ∘ Sum.inl))ᵀ ⊗ₖ (matrixOfEdgeVec G (θ ∘ Sum.inl))ᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.kronecker_apply, Matrix.transpose_apply, MvPolynomial.aeval_eq_eval]
  rw [map_sub, apply_ite (MvPolynomial.eval θ), map_one, map_zero, map_mul]
  have hmap : ∀ u v : V,
      MvPolynomial.eval θ (paramMatrixPoly G u v) = matrixOfEdgeVec G (θ ∘ Sum.inl) u v :=
    fun u v ↦ by simpa using congr_fun₂ (map_eval_paramMatrixPoly G θ) u v
  rw [hmap, hmap]

private lemma map_one_sub_kronecker_paramVecOf {G : Digraph V} {Λ : Matrix V V ℝ}
    (hΛ : SupportedOn G Λ) (ω : ℝ) :
    (MvPolynomial.aeval (R := ℝ) (paramVecOf G Λ ω)).mapMatrix
        ((1 : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ)) -
          (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ) =
      1 - Λᵀ ⊗ₖ Λᵀ := by
  rw [map_one_sub_kronecker_paramMatrixPoly]
  have hcomp : paramVecOf G Λ ω ∘ Sum.inl = edgeVecOfMatrix G Λ := by ext e; rfl
  rw [hcomp, matrixOfEdgeVec_edgeVecOfMatrix G hΛ]

/-- Evaluation of `sigmaDenomPoly G` at arbitrary parameter vector `θ`. -/
theorem eval_sigmaDenomPoly_general (G : Digraph V) (θ : ParamIdx G → ℝ) :
    MvPolynomial.eval θ (sigmaDenomPoly G) =
      (1 - (matrixOfEdgeVec G (θ ∘ Sum.inl))ᵀ ⊗ₖ (matrixOfEdgeVec G (θ ∘ Sum.inl))ᵀ).det := by
  rw [sigmaDenomPoly_def, ← MvPolynomial.aeval_eq_eval, AlgHom.map_det,
    map_one_sub_kronecker_paramMatrixPoly]

/-- Evaluation of `sigmaDenomPoly G` at `paramVecOf G Λ ω` when `SupportedOn G Λ`. -/
theorem eval_sigmaDenomPoly {G : Digraph V} {Λ : Matrix V V ℝ} (hΛ : SupportedOn G Λ) (ω : ℝ) :
    MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G) =
      ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ).det := by
  rw [sigmaDenomPoly_def, ← MvPolynomial.aeval_eq_eval, AlgHom.map_det,
    map_one_sub_kronecker_paramVecOf hΛ ω]

/-- Evaluation of `sigmaNumPoly G i j` at `paramVecOf G Λ ω` when `SupportedOn G Λ`. -/
theorem eval_sigmaNumPoly {G : Digraph V} {Λ : Matrix V V ℝ} (hΛ : SupportedOn G Λ) (ω : ℝ)
    (i j : V) :
    MvPolynomial.eval (paramVecOf G Λ ω) (sigmaNumPoly G i j) =
      ω * ∑ l : V, ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ).adjugate (j, i) (l, l) := by
  rw [sigmaNumPoly_def, map_mul, MvPolynomial.eval_X, paramVecOf_inr, map_sum]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← MvPolynomial.aeval_eq_eval]
  change (MvPolynomial.aeval (R := ℝ) (paramVecOf G Λ ω)).mapMatrix
      ((1 : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ)) -
        (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ).adjugate (j, i) (l, l) = _
  rw [AlgHom.map_adjugate, map_one_sub_kronecker_paramVecOf hΛ ω]

/-- `sigmaDenomPoly G` is a nonzero polynomial for every digraph `G`. -/
theorem sigmaDenomPoly_ne_zero (G : Digraph V) : sigmaDenomPoly G ≠ 0 := by
  intro h0
  have heval := congrArg (MvPolynomial.eval (paramVecOf G 0 1)) h0
  rw [eval_sigmaDenomPoly (supportedOn_zero G) 1, map_zero] at heval; simp at heval

/-- Rational representation of `sigmaOf Λ ω i j` as
`eval θ (sigmaNumPoly) / eval θ (sigmaDenomPoly)` whenever `SupportedOn G Λ` and
`1 - Λᵀ ⊗ₖ Λᵀ` is invertible (Appendix B). -/
theorem sigmaOf_eq_eval_div {G : Digraph V} {Λ : Matrix V V ℝ} (hΛ : SupportedOn G Λ)
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) (i j : V) :
    sigmaOf Λ ω i j =
      MvPolynomial.eval (paramVecOf G Λ ω) (sigmaNumPoly G i j) /
        MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G) := by
  rw [eval_sigmaNumPoly hΛ ω i j, eval_sigmaDenomPoly hΛ ω]
  let M : Matrix (V × V) (V × V) ℝ := 1 - Λᵀ ⊗ₖ Λᵀ
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hu
  have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := by
    rw [Matrix.inv_def, ← hdet.unit_spec, Ring.inverse_unit, Units.val_inv_eq_inv_val]
  have hvec_one : ∀ p : V × V, (ω • (1 : Matrix V V ℝ)).vec p = if p.2 = p.1 then ω else 0 :=
    fun ⟨a, b⟩ ↦ by simp [Matrix.vec, Matrix.one_apply]
  calc sigmaOf Λ ω i j
      = (M⁻¹ *ᵥ (ω • (1 : Matrix V V ℝ)).vec) (j, i) := by
        rw [sigmaOf_def, Matrix.vecLinearEquiv_symm_apply]
    _ = ∑ p : V × V, (M.det⁻¹ * M.adjugate (j, i) p) * (ω • (1 : Matrix V V ℝ)).vec p := by
        simp [Matrix.mulVec, dotProduct, hinv]
    _ = M.det⁻¹ * ∑ p : V × V, M.adjugate (j, i) p * (if p.2 = p.1 then ω else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [hvec_one p]; ring
    _ = M.det⁻¹ * (ω * ∑ l : V, M.adjugate (j, i) (l, l)) := by
        congr 1; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm]) (by simp)]; simp [mul_comm]
    _ = (ω * ∑ l : V, M.adjugate (j, i) (l, l)) / M.det := by rw [div_eq_mul_inv, mul_comm]

/-- Symmetry of the numerator polynomials: `sigmaNumPoly G i j = sigmaNumPoly G j i`. -/
theorem sigmaNumPoly_symm (G : Digraph V) (i j : V) :
    sigmaNumPoly G i j = sigmaNumPoly G j i := by
  let M : Matrix (V × V) (V × V) (MvPolynomial (ParamIdx G) ℝ) :=
    1 - (paramMatrixPoly G)ᵀ ⊗ₖ (paramMatrixPoly G)ᵀ
  have hswap : M.submatrix Prod.swap Prod.swap = M := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [M, Matrix.one_apply, Prod.ext_iff, and_comm, mul_comm]
  have hadj : (M.adjugate).submatrix Prod.swap Prod.swap = M.adjugate := by
    have h := Matrix.adjugate_submatrix_equiv_self (Equiv.prodComm V V) M
    change (M.submatrix Prod.swap Prod.swap).adjugate = (M.adjugate).submatrix Prod.swap Prod.swap
      at h
    rw [hswap] at h; exact h.symm
  rw [sigmaNumPoly_def, sigmaNumPoly_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl := congr_fun₂ hadj (j, i) (l, l)
  simpa only [Matrix.submatrix_apply, Prod.swap_prod_mk] using hl.symm

end Rationality

/-! ### 3. Measure-Zero Non-Invertibility (`prop:I_lam_mea_0`) -/

section MeasureZero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every digraph `G`, the set of edge-weight vectors `x` for which `1 - Λ(x) ⊗ₖ Λ(x)` fails
to be invertible has Lebesgue measure zero. -/
theorem measure_setOf_not_isUnit_one_sub_kronecker_eq_zero (G : Digraph V)
    [Fintype (EdgeIdx G)] :
    (volume : Measure (EdgeIdx G → ℝ))
      {x | ¬ IsUnit ((1 : Matrix (V × V) (V × V) ℝ) -
        matrixOfEdgeVec G x ⊗ₖ matrixOfEdgeVec G x)} = 0 := by
  classical
  let f : (EdgeIdx G → ℝ) → ℝ := fun x ↦
    ((1 : Matrix (V × V) (V × V) ℝ) - matrixOfEdgeVec G x ⊗ₖ matrixOfEdgeVec G x).det
  have hset : {x | ¬ IsUnit ((1 : Matrix (V × V) (V × V) ℝ) -
        matrixOfEdgeVec G x ⊗ₖ matrixOfEdgeVec G x)} = {x ∈ Set.univ | f x = 0} := by
    ext x; simp [f, Matrix.isUnit_iff_isUnit_det]
  have hf_entry : ∀ a b : V × V, AnalyticOnNhd ℝ (fun x : EdgeIdx G → ℝ ↦
      ((1 : Matrix (V × V) (V × V) ℝ) - matrixOfEdgeVec G x ⊗ₖ matrixOfEdgeVec G x) a b)
      Set.univ := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ x _
    have hentry : ∀ u v : V, AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y u v) x :=
      fun u v ↦ by
        by_cases huv : G.Adj u v
        · have heq : (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y u v) =
              fun y ↦ y ⟨(u, v), huv⟩ := funext fun y ↦ matrixOfEdgeVec_apply_of_adj G y huv
          rw [heq]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx G ↦ ℝ)
            ⟨(u, v), huv⟩).analyticAt x
        · have heq : (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y u v) = fun _ ↦ 0 :=
            funext fun y ↦ matrixOfEdgeVec_apply_of_not_adj G y huv
          rw [heq]; exact analyticAt_const
    exact analyticAt_const.sub ((hentry a₁ b₁).mul (hentry a₂ b₂))
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    have hdet : f = fun y : EdgeIdx G → ℝ ↦
        ∑ σ : Equiv.Perm (V × V), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : V × V, ((1 : Matrix (V × V) (V × V) ℝ) -
            matrixOfEdgeVec G y ⊗ₖ matrixOfEdgeVec G y) (σ j) j := by
      funext y; simp only [f, Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    have hterm : ∀ σ : Equiv.Perm (V × V), AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : V × V, ((1 : Matrix (V × V) (V × V) ℝ) -
          matrixOfEdgeVec G y ⊗ₖ matrixOfEdgeVec G y) (σ j) j) x := fun σ ↦ by
      have hprod := Finset.analyticAt_prod (𝕜 := ℝ) Finset.univ
        (f := fun (j : V × V) (y : EdgeIdx G → ℝ) ↦ ((1 : Matrix (V × V) (V × V) ℝ) -
          matrixOfEdgeVec G y ⊗ₖ matrixOfEdgeVec G y) (σ j) j)
        fun j _ ↦ hf_entry (σ j) j x (Set.mem_univ x)
      have hconst : AnalyticAt ℝ (fun _ : EdgeIdx G → ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ)) x :=
        analyticAt_const
      convert hconst.mul hprod using 1; ext y; simp
    convert Finset.analyticAt_sum (𝕜 := ℝ) Finset.univ fun σ _ ↦ hterm σ using 1; ext y; simp
  rw [hset]
  exact hf.measure_setOf_eq_zero isPreconnected_univ ⟨0, Set.mem_univ _, by simp [f]⟩

/-- The set of parameters in `interactionSpace G` where `1 - Λ ⊗ₖ Λ` fails to be invertible is
empty. -/
theorem setOf_nonInvertible_interactionSpace_eq_empty (G : Digraph V) :
    {x : EdgeIdx G → ℝ | matrixOfEdgeVec G x ∈ interactionSpace G ∧
      ¬ IsUnit ((1 : Matrix (V × V) (V × V) ℝ) -
        matrixOfEdgeVec G x ⊗ₖ matrixOfEdgeVec G x)} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_interactionSpace_iff, Set.mem_empty_iff_false, iff_false,
    not_and, not_not]
  exact fun hx ↦ isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one hx.1

/-- Measure-zero statement for non-invertibility on `interactionSpace G`. -/
theorem measure_nonInvertible_interactionSpace_eq_zero (G : Digraph V) [Fintype (EdgeIdx G)] :
    (volume : Measure (EdgeIdx G → ℝ))
      {x | matrixOfEdgeVec G x ∈ interactionSpace G ∧
        ¬ IsUnit ((1 : Matrix (V × V) (V × V) ℝ) -
          matrixOfEdgeVec G x ⊗ₖ matrixOfEdgeVec G x)} = 0 := by
  rw [setOf_nonInvertible_interactionSpace_eq_empty G, measure_empty]

end MeasureZero

/-! ### 4. Jacobian Matrix Structure and Rank Invariance -/

section CommPAndProj

/-- Canonical Kronecker commutation permutation matrix `P : Matrix (V × V) (V × V) ℝ` swapping
pair coordinates. -/
def commP {V : Type*} [DecidableEq V] : Matrix (V × V) (V × V) ℝ := Matrix.kroneckerComm ℝ V V

/-- Definitional unfolding of `commP`. -/
theorem commP_def {V : Type*} [DecidableEq V] :
    (commP : Matrix (V × V) (V × V) ℝ) = Matrix.kroneckerComm ℝ V V := rfl

@[simp, grind =] theorem commP_apply {V : Type*} [DecidableEq V] (ij kl : V × V) :
    (commP : Matrix (V × V) (V × V) ℝ) ij kl = if ij.swap = kl then 1 else 0 :=
  Matrix.kroneckerComm_apply ij kl

@[simp] theorem commP_mul_self {V : Type*} [Fintype V] [DecidableEq V] :
    (commP : Matrix (V × V) (V × V) ℝ) * commP = 1 := Matrix.kroneckerComm_mul_self_swap

@[simp] theorem transpose_commP {V : Type*} [DecidableEq V] :
    (commP : Matrix (V × V) (V × V) ℝ)ᵀ = commP := Matrix.transpose_kroneckerComm

/-- Row projection `ψ_G` extracting the rows indexed by edges of `G` and `ω` from the complete-graph
matrix indexed by `ParamIdx ⊤`. -/
def psiProj {V : Type*} (G : Digraph V) (M : Matrix (ParamIdx (⊤ : Digraph V)) (V × V) ℝ) :
    Matrix (ParamIdx G) (V × V) ℝ :=
  M.submatrix (Sum.map (fun e ↦ ⟨e.1, trivial⟩) id) id

/-- Definitional unfolding of `psiProj`. -/
theorem psiProj_def {V : Type*} (G : Digraph V)
    (M : Matrix (ParamIdx (⊤ : Digraph V)) (V × V) ℝ) :
    psiProj G M = M.submatrix (Sum.map (fun e ↦ ⟨e.1, trivial⟩) id) id := rfl

@[simp, grind =] theorem psiProj_apply_inl {V : Type*} (G : Digraph V)
    (M : Matrix (ParamIdx (⊤ : Digraph V)) (V × V) ℝ) (e : EdgeIdx G) (p : V × V) :
    psiProj G M (Sum.inl e) p = M (Sum.inl ⟨e.1, trivial⟩) p := rfl

@[simp, grind =] theorem psiProj_apply_inr {V : Type*} (G : Digraph V)
    (M : Matrix (ParamIdx (⊤ : Digraph V)) (V × V) ℝ) (u : Unit) (p : V × V) :
    psiProj G M (Sum.inr u) p = M (Sum.inr u) p := rfl

@[simp] theorem psiProj_top {V : Type*} (M : Matrix (ParamIdx (⊤ : Digraph V)) (V × V) ℝ) :
    psiProj (⊤ : Digraph V) M = M := by ext r p; rcases r with ⟨⟨a, b⟩, h⟩ | ⟨⟩ <;> rfl

theorem psiProj_mul {V : Type*} [Fintype V] (G : Digraph V)
    (M : Matrix (ParamIdx (⊤ : Digraph V)) (V × V) ℝ) (N : Matrix (V × V) (V × V) ℝ) :
    psiProj G (M * N) = psiProj G M * N := by
  ext r p; rcases r with e | u <;> simp [Matrix.mul_apply]

end CommPAndProj

section JacobianStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The inhomogeneous matrix `B` in the extended Jacobian equation `J̅ = J̅ (Λ ⊗ₖ Λ) + B`. -/
noncomputable def extBMatrix (Λ : Matrix V V ℝ) (ω : ℝ) :
    Matrix (ParamIdx (⊤ : Digraph V)) (V × V) ℝ :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl ⟨(a, b), _⟩ =>
      (((sigmaOf Λ ω * Λ) ⊗ₖ (1 : Matrix V V ℝ)) * (1 + commP (V := V))) (a, b) p
    | Sum.inr () => (1 : Matrix V V ℝ).vec p

/-- Definitional unfolding of `extBMatrix`. -/
theorem extBMatrix_def (Λ : Matrix V V ℝ) (ω : ℝ) :
    extBMatrix Λ ω = Matrix.of fun r p ↦ match r with
      | Sum.inl ⟨(a, b), _⟩ =>
        (((sigmaOf Λ ω * Λ) ⊗ₖ (1 : Matrix V V ℝ)) * (1 + commP (V := V))) (a, b) p
      | Sum.inr () => (1 : Matrix V V ℝ).vec p := rfl

@[simp, grind =] theorem extBMatrix_inl_apply (Λ : Matrix V V ℝ) (ω : ℝ)
    (e : EdgeIdx (⊤ : Digraph V)) (i j : V) :
    extBMatrix Λ ω (Sum.inl e) (i, j) =
      (if e.1.2 = j then (sigmaOf Λ ω * Λ) e.1.1 i else 0) +
        (if e.1.2 = i then (sigmaOf Λ ω * Λ) e.1.1 j else 0) := by
  rcases e with ⟨⟨a, b⟩, _⟩
  change (((sigmaOf Λ ω * Λ) ⊗ₖ (1 : Matrix V V ℝ)) * (1 + commP (V := V))) (a, b) (i, j) = _
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, commP_def, Matrix.mul_kroneckerComm,
    Matrix.submatrix_apply, Equiv.prodComm_apply, id_eq, Prod.swap_prod_mk,
    Matrix.kronecker_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero]

@[simp, grind =] theorem extBMatrix_inr_apply (Λ : Matrix V V ℝ) (ω : ℝ) (i j : V) :
    extBMatrix Λ ω (Sum.inr ()) (i, j) = if i = j then 1 else 0 := by
  change (1 : Matrix V V ℝ).vec (i, j) = _; simp [Matrix.vec, Matrix.one_apply, eq_comm]

theorem extBMatrix_swap (Λ : Matrix V V ℝ) (ω : ℝ) (r : ParamIdx (⊤ : Digraph V)) (i j : V) :
    extBMatrix Λ ω r (i, j) = extBMatrix Λ ω r (j, i) := by
  rcases r with ⟨⟨a, b⟩, h⟩ | u
  · simp [add_comm]
  · cases u; simp [eq_comm]

/-- True analytic extended Jacobian matrix `J̅_G` defined via directional derivatives of `sigmaOf`
with respect to edge parameters `λ_{ab}` and variance `ω`. -/
noncomputable def extJacobian (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    Matrix (ParamIdx G) (V × V) ℝ :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl ⟨(a, b), _⟩ => deriv (fun t : ℝ ↦ sigmaOf (Λ + Matrix.single a b t) ω p.1 p.2) 0
    | Sum.inr () => deriv (fun t : ℝ ↦ sigmaOf Λ (ω + t) p.1 p.2) 0

/-- Definitional unfolding of `extJacobian`. -/
theorem extJacobian_def (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    extJacobian G Λ ω = Matrix.of fun r p ↦ match r with
      | Sum.inl ⟨(a, b), _⟩ => deriv (fun t : ℝ ↦ sigmaOf (Λ + Matrix.single a b t) ω p.1 p.2) 0
      | Sum.inr () => deriv (fun t : ℝ ↦ sigmaOf Λ (ω + t) p.1 p.2) 0 := rfl

@[simp] theorem extJacobian_inl_apply (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) (e : EdgeIdx G)
    (i j : V) :
    extJacobian G Λ ω (Sum.inl e) (i, j) =
      deriv (fun t : ℝ ↦ sigmaOf (Λ + Matrix.single e.1.1 e.1.2 t) ω i j) 0 := by
  rcases e with ⟨⟨a, b⟩, _⟩; rfl

@[simp] theorem extJacobian_inr_apply (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) (i j : V) :
    extJacobian G Λ ω (Sum.inr ()) (i, j) = deriv (fun t : ℝ ↦ sigmaOf Λ (ω + t) i j) 0 := rfl

/-- Unconditional column-pair symmetry of `extJacobian`. -/
theorem extJacobian_swap (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) (r : ParamIdx G)
    (i j : V) : extJacobian G Λ ω r (i, j) = extJacobian G Λ ω r (j, i) := by
  have hsymm : ∀ (M : Matrix V V ℝ) (s : ℝ), sigmaOf M s i j = sigmaOf M s j i :=
    fun M s ↦ (sigmaOf_isSymm_always M s).apply j i
  rcases r with ⟨⟨a, b⟩, _⟩ | u
  · simp only [extJacobian_inl_apply]; congr 1; funext t; exact hsymm _ _
  · cases u; simp only [extJacobian_inr_apply]; congr 1; funext t; exact hsymm _ _

/-- **Lemma `lem:psi`**: projecting the complete-graph extended Jacobian along `ψ_G` yields
`extJacobian G Λ ω`. -/
@[simp] theorem psiProj_extJacobian_complete (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    psiProj G (extJacobian (⊤ : Digraph V) Λ ω) = extJacobian G Λ ω := by
  ext r p; rcases r with ⟨⟨a, b⟩, h⟩ | ⟨⟩ <;> rfl

/-- The `ω`-row of `extJacobian G Λ ω` equals `sigmaOf Λ 1` everywhere. -/
theorem extJacobian_inr_apply_eq_sigmaOf_one (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ)
    (i j : V) : extJacobian G Λ ω (Sum.inr ()) (i, j) = sigmaOf Λ 1 i j := by
  rw [extJacobian_inr_apply]
  have hfun : (fun t : ℝ ↦ sigmaOf Λ (ω + t) i j) =
      fun t : ℝ ↦ ω * sigmaOf Λ 1 i j + sigmaOf Λ 1 i j * t := by
    funext t; rw [sigmaOf_smul_omega, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  have hderiv : HasDerivAt (fun t : ℝ ↦ ω * sigmaOf Λ 1 i j + sigmaOf Λ 1 i j * t)
      (0 + sigmaOf Λ 1 i j * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (ω * sigmaOf Λ 1 i j)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (sigmaOf Λ 1 i j))
  rw [zero_add, mul_one] at hderiv; exact hderiv.deriv

private lemma hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t + g t) (f' + g') x := by
  convert hf.add hg using 1

private lemma hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x := by
  convert hf.mul hg using 1

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  convert HasDerivAt.sum hf using 1; ext t; simp

private lemma hasDerivAt_mvPolynomial_eval_update {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (θ : σ → ℝ) (r : σ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (Function.update θ r (θ r + t)) p)
      (MvPolynomial.eval θ (MvPolynomial.pderiv r p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq => simp only [map_add]; exact hasDerivAt_fun_add hp hq
  | mul_X p s hp =>
    have hs : HasDerivAt
        (fun t : ℝ ↦ MvPolynomial.eval (Function.update θ r (θ r + t)) (MvPolynomial.X s))
        (MvPolynomial.eval θ (MvPolynomial.pderiv r (MvPolynomial.X s))) 0 := by
      by_cases hsr : s = r
      · subst hsr
        have hfun : (fun t : ℝ ↦
            MvPolynomial.eval (Function.update θ s (θ s + t)) (MvPolynomial.X s)) =
            fun t ↦ θ s + t := funext fun t ↦ by simp
        rw [hfun, MvPolynomial.pderiv_X_self, map_one]
        simpa using hasDerivAt_fun_add (hasDerivAt_const (0 : ℝ) (θ s)) (hasDerivAt_id (0 : ℝ))
      · have hfun : (fun t : ℝ ↦
            MvPolynomial.eval (Function.update θ r (θ r + t)) (MvPolynomial.X s)) =
            fun _ ↦ θ s := funext fun t ↦ by simp [Function.update_of_ne hsr]
        rw [hfun, MvPolynomial.pderiv_X_of_ne hsr, map_zero]
        exact hasDerivAt_const (0 : ℝ) (θ s)
    have hmul := hasDerivAt_fun_mul hp hs
    have hθ : Function.update θ r (θ r + 0) = θ := by simp
    simpa only [map_mul, MvPolynomial.pderiv_mul, map_add, hθ] using hmul

omit [Fintype V] in
private lemma paramVecOf_add_single {G : Digraph V} {Λ : Matrix V V ℝ} (ω : ℝ)
    {a b : V} (hab : G.Adj a b) (t : ℝ) [DecidableEq (ParamIdx G)] :
    paramVecOf G (Λ + Matrix.single a b t) ω =
      Function.update (paramVecOf G Λ ω) (Sum.inl ⟨(a, b), hab⟩)
        (paramVecOf G Λ ω (Sum.inl ⟨(a, b), hab⟩) + t) := by
  ext r
  rcases r with ⟨⟨c, d⟩, hcd⟩ | ⟨⟩
  · by_cases he : (⟨(c, d), hcd⟩ : EdgeIdx G) = ⟨(a, b), hab⟩
    · rcases Prod.ext_iff.mp (congrArg Subtype.val he) with ⟨rfl, rfl⟩
      simp [Matrix.single_apply_same]
    · have hne : ¬ (a = c ∧ b = d) := by rintro ⟨rfl, rfl⟩; exact he rfl
      rw [Function.update_of_ne (fun h ↦ he (Sum.inl.inj h))]; simp [hne]
  · simp

private lemma hasDerivAt_sigmaOf_rat {G : Digraph V} {Λ : Matrix V V ℝ} (hΛ : SupportedOn G Λ)
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ)
    (r : ParamIdx G) (i j : V) :
    HasDerivAt
      (fun t : ℝ ↦ match r with
        | Sum.inl ⟨(a, b), _⟩ => sigmaOf (Λ + Matrix.single a b t) ω i j
        | Sum.inr () => sigmaOf Λ (ω + t) i j)
      ((MvPolynomial.eval (paramVecOf G Λ ω) (MvPolynomial.pderiv r (sigmaNumPoly G i j)) *
          MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G) -
        MvPolynomial.eval (paramVecOf G Λ ω) (sigmaNumPoly G i j) *
          MvPolynomial.eval (paramVecOf G Λ ω) (MvPolynomial.pderiv r (sigmaDenomPoly G))) /
        (MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G)) ^ 2)
      0 := by
  classical
  let θ := paramVecOf G Λ ω
  have hQ0 : MvPolynomial.eval θ (sigmaDenomPoly G) ≠ 0 := by
    rw [eval_sigmaDenomPoly hΛ ω]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hP := hasDerivAt_mvPolynomial_eval_update (sigmaNumPoly G i j) θ r
  have hQ := hasDerivAt_mvPolynomial_eval_update (sigmaDenomPoly G) θ r
  have hdiv := hP.div hQ (by simpa [θ] using hQ0)
  have hθ0 : Function.update θ r (θ r + 0) = θ := by simp
  simp only [hθ0] at hdiv
  have hQ_ne : ∀ᶠ t : ℝ in 𝓝 0,
      MvPolynomial.eval (Function.update θ r (θ r + t)) (sigmaDenomPoly G) ≠ 0 :=
    hQ.continuousAt.eventually_ne (by simpa [θ] using hQ0)
  rcases r with ⟨⟨a, b⟩, hab⟩ | u
  · refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [hQ_ne] with t ht
    have hθ_t := paramVecOf_add_single (Λ := Λ) ω hab t
    have hdet_t : ((1 : Matrix (V × V) (V × V) ℝ) -
        (Λ + Matrix.single a b t)ᵀ ⊗ₖ (Λ + Matrix.single a b t)ᵀ).det ≠ 0 := by
      rw [← eval_sigmaDenomPoly (hΛ.add_single hab t) ω, hθ_t]; exact ht
    have hu_t : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) -
        (Λ + Matrix.single a b t)ᵀ ⊗ₖ (Λ + Matrix.single a b t)ᵀ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_t)
    rw [sigmaOf_eq_eval_div (hΛ.add_single hab t) hu_t ω i j, hθ_t]; rfl
  · cases u
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [hQ_ne] with t _
    have hθ_t : paramVecOf G Λ (ω + t) =
        Function.update θ (Sum.inr ()) (θ (Sum.inr ()) + t) := by
      ext x; rcases x with e | ⟨⟩ <;> simp [θ]
    rw [sigmaOf_eq_eval_div hΛ hu (ω + t) i j, hθ_t]; rfl

/-- **Algebraic–analytic Jacobian bridge**: when `SupportedOn G Λ` and `1 - Λᵀ ⊗ₖ Λᵀ` is a unit,
every entry of `extJacobian G Λ ω` equals the quotient-rule polynomial derivative of
`sigmaNumPoly G i j / sigmaDenomPoly G`. -/
theorem extJacobian_eq_ratDeriv {G : Digraph V} {Λ : Matrix V V ℝ} (hΛ : SupportedOn G Λ)
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ)
    (r : ParamIdx G) (i j : V) :
    extJacobian G Λ ω r (i, j) =
      (MvPolynomial.eval (paramVecOf G Λ ω) (MvPolynomial.pderiv r (sigmaNumPoly G i j)) *
          MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G) -
        MvPolynomial.eval (paramVecOf G Λ ω) (sigmaNumPoly G i j) *
          MvPolynomial.eval (paramVecOf G Λ ω) (MvPolynomial.pderiv r (sigmaDenomPoly G))) /
        (MvPolynomial.eval (paramVecOf G Λ ω) (sigmaDenomPoly G)) ^ 2 := by
  have hd := (hasDerivAt_sigmaOf_rat hΛ hu ω r i j).deriv
  rcases r with ⟨⟨a, b⟩, hab⟩ | u
  · simpa [extJacobian_inl_apply] using hd
  · cases u; simpa [extJacobian_inr_apply] using hd

/-- Differentiability of `t ↦ sigmaOf (Λ + Matrix.single a b t) ω i j` at `t = 0` whenever
`1 - Λᵀ ⊗ₖ Λᵀ` is a unit. -/
theorem differentiableAt_sigmaOf_add_single {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) (a b i j : V) :
    DifferentiableAt ℝ (fun t : ℝ ↦ sigmaOf (Λ + Matrix.single a b t) ω i j) 0 :=
  (hasDerivAt_sigmaOf_rat (supportedOn_top Λ) hu ω (Sum.inl ⟨(a, b), trivial⟩) i j).differentiableAt

private lemma eventually_isUnit_one_sub_kronecker_add_single {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (a b : V) :
    ∀ᶠ t : ℝ in 𝓝 0, IsUnit ((1 : Matrix (V × V) (V × V) ℝ) -
      (Λ + Matrix.single a b t)ᵀ ⊗ₖ (Λ + Matrix.single a b t)ᵀ) := by
  let q : ℝ → ℝ := fun t ↦
    ((1 : Matrix (V × V) (V × V) ℝ) -
      (Λ + Matrix.single a b t)ᵀ ⊗ₖ (Λ + Matrix.single a b t)ᵀ).det
  have hcont_entry : ∀ u v : V, Continuous (fun t : ℝ ↦ (Λ + Matrix.single a b t) u v) :=
    fun u v ↦ by
      by_cases huv : a = u ∧ b = v
      · rcases huv with ⟨rfl, rfl⟩
        simpa [Matrix.single_apply_same] using (by fun_prop : Continuous fun t : ℝ ↦ Λ a b + t)
      · simpa [huv] using continuous_const
  have hcont_q : Continuous q := by
    simp only [q, Matrix.det_apply]
    refine continuous_finsetSum Finset.univ fun σ _ ↦
      continuous_const.smul (continuous_finsetProd Finset.univ fun p _ ↦ ?_)
    exact continuous_const.sub ((hcont_entry _ _).mul (hcont_entry _ _))
  have hq0 : q 0 ≠ 0 := by
    have h0 : Λ + Matrix.single a b 0 = Λ := by simp
    simpa [q, h0] using isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  filter_upwards [hcont_q.continuousAt.eventually_ne hq0] with t ht
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)

/-- **Lemma `lem:J_G_ext`**: for any digraph `G` and any `Λ` with `IsUnit (1 - Λᵀ ⊗ₖ Λᵀ)`,
`extJacobian G Λ ω = extJacobian G Λ ω * (Λ ⊗ₖ Λ) + psiProj G (extBMatrix Λ ω)`. -/
theorem extJacobian_eq (G : Digraph V) {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) :
    extJacobian G Λ ω = extJacobian G Λ ω * (Λ ⊗ₖ Λ) + psiProj G (extBMatrix Λ ω) := by
  ext r ⟨i, j⟩
  rcases r with ⟨⟨a, b⟩, hab⟩ | u
  · have hdiff : ∀ k l : V,
        HasDerivAt (fun t : ℝ ↦ sigmaOf (Λ + Matrix.single a b t) ω k l)
          (extJacobian G Λ ω (Sum.inl ⟨(a, b), hab⟩) (k, l)) 0 := fun k l ↦ by
      rw [extJacobian_inl_apply]
      exact (differentiableAt_sigmaOf_add_single hu ω a b k l).hasDerivAt
    have hlyap : ∀ᶠ t : ℝ in 𝓝 0, sigmaOf (Λ + Matrix.single a b t) ω i j =
        ((Λ + Matrix.single a b t)ᵀ * sigmaOf (Λ + Matrix.single a b t) ω *
          (Λ + Matrix.single a b t) + ω • (1 : Matrix V V ℝ)) i j := by
      filter_upwards [eventually_isUnit_one_sub_kronecker_add_single hu a b] with t ht
      exact congr_fun₂ (sigmaOf_eq_lyapunov ht ω) i j
    have hmat : ∀ u v : V,
        HasDerivAt (fun t : ℝ ↦ (Λ + Matrix.single a b t) u v) (Matrix.single a b 1 u v) 0 := by
      intro u v; by_cases huv : a = u ∧ b = v
      · rcases huv with ⟨rfl, rfl⟩
        simpa [Matrix.single_apply_same] using
          hasDerivAt_fun_add (hasDerivAt_const (0 : ℝ) (Λ a b)) (hasDerivAt_id 0)
      · simpa [huv] using hasDerivAt_const (0 : ℝ) (Λ u v)
    have hderiv_rhs : HasDerivAt
        (fun t : ℝ ↦ ((Λ + Matrix.single a b t)ᵀ * sigmaOf (Λ + Matrix.single a b t) ω *
          (Λ + Matrix.single a b t) + ω • (1 : Matrix V V ℝ)) i j)
        ((∑ k : V, ∑ l : V,
            (Matrix.single a b (1 : ℝ) k i * sigmaOf Λ ω k l * Λ l j +
              Λ k i * extJacobian G Λ ω (Sum.inl ⟨(a, b), hab⟩) (k, l) * Λ l j +
              Λ k i * sigmaOf Λ ω k l * Matrix.single a b (1 : ℝ) l j)) + 0) 0 := by
      have hsum : ∀ t : ℝ,
          ((Λ + Matrix.single a b t)ᵀ * sigmaOf (Λ + Matrix.single a b t) ω *
            (Λ + Matrix.single a b t) + ω • (1 : Matrix V V ℝ)) i j =
            (∑ k : V, ∑ l : V, (Λ + Matrix.single a b t) k i *
              sigmaOf (Λ + Matrix.single a b t) ω k l * (Λ + Matrix.single a b t) l j) +
              (ω • (1 : Matrix V V ℝ)) i j := fun t ↦ by
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        congr 1; exact Finset.sum_comm
      simp_rw [hsum]
      refine hasDerivAt_fun_add ?_ (hasDerivAt_const (0 : ℝ) _)
      refine hasDerivAt_finset_sum Finset.univ fun k _ ↦
        hasDerivAt_finset_sum Finset.univ fun l _ ↦ ?_
      have hkl := hasDerivAt_fun_mul (hasDerivAt_fun_mul (hmat k i) (hdiff k l)) (hmat l j)
      simp only [Matrix.single_zero, add_zero] at hkl; convert hkl using 1; ring
    have heq := (hdiff i j).unique (hderiv_rhs.congr_of_eventuallyEq hlyap)
    rw [heq, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hmid : (∑ k : V, ∑ l : V,
          Λ k i * extJacobian G Λ ω (Sum.inl ⟨(a, b), hab⟩) (k, l) * Λ l j) =
        ∑ k : V, ∑ l : V, extJacobian G Λ ω (Sum.inl ⟨(a, b), hab⟩) (k, l) *
          (Λ ⊗ₖ Λ) (k, l) (i, j) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [Matrix.kronecker_apply]; ring
    have hterm1 : (∑ k : V, ∑ l : V, Matrix.single a b (1 : ℝ) k i * sigmaOf Λ ω k l * Λ l j) =
        if b = i then (sigmaOf Λ ω * Λ) a j else 0 := by
      by_cases hbi : b = i
      · subst hbi
        rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [hka.symm]) (by simp)]
        simp [Matrix.single_apply_same, Matrix.mul_apply]
      · simp [hbi]
    have hsymm := sigmaOf_isSymm hu ω
    have hterm3 : (∑ k : V, ∑ l : V, Λ k i * sigmaOf Λ ω k l * Matrix.single a b (1 : ℝ) l j) =
        if b = j then (sigmaOf Λ ω * Λ) a i else 0 := by
      rw [Finset.sum_comm]
      by_cases hbj : b = j
      · subst hbj
        rw [Finset.sum_eq_single a (fun l _ hla ↦ by simp [hla.symm]) (by simp)]
        simp only [Matrix.single_apply_same, mul_one, ite_true, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hsymm.apply k a]; ring
      · simp [hbj]
    simp_rw [Finset.sum_add_distrib, add_zero]
    rw [hmid, hterm1, hterm3, psiProj_apply_inl, extBMatrix_inl_apply]; ring
  · cases u
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, psiProj_apply_inr,
      extBMatrix_inr_apply, extJacobian_inr_apply_eq_sigmaOf_one]
    have hlyap1 := congr_fun₂ (sigmaOf_eq_lyapunov hu 1) i j
    simp_rw [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, one_smul,
      Matrix.one_apply] at hlyap1
    have hmul : (∑ x : V, ∑ y : V, extJacobian G Λ ω (Sum.inr ()) (x, y) *
          (Λ ⊗ₖ Λ) (x, y) (i, j)) =
        ∑ k : V, (∑ l : V, Λ l i * sigmaOf Λ 1 l k) * Λ k j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [extJacobian_inr_apply_eq_sigmaOf_one, Matrix.kronecker_apply]; ring
    rw [hmul]; exact hlyap1

/-- **Lemma `lem:J_G_ext_complete`**: the extended Jacobian equation for the complete digraph `⊤`.
-/
theorem extJacobian_complete_eq {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λᵀ ⊗ₖ Λᵀ)) (ω : ℝ) :
    extJacobian (⊤ : Digraph V) Λ ω =
      extJacobian (⊤ : Digraph V) Λ ω * (Λ ⊗ₖ Λ) + extBMatrix Λ ω := by
  simpa [psiProj_top] using extJacobian_eq (⊤ : Digraph V) hu ω

/-- **Theorem `thm:J_G_ext_cal`**: closed-form formula for the extended Jacobian whenever
`1 - Λ ⊗ₖ Λ` is invertible. -/
theorem extJacobian_eq_psiProj_extBMatrix_mul_inv (G : Digraph V) {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)) (ω : ℝ) :
    extJacobian G Λ ω =
      psiProj G (extBMatrix Λ ω) * ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)⁻¹ := by
  have huT := (isUnit_one_sub_kronecker_transpose_iff Λ).mpr hu
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsub : extJacobian G Λ ω * ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ) =
      psiProj G (extBMatrix Λ ω) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    exact sub_eq_of_eq_add ((extJacobian_eq G huT ω).trans (add_comm _ _))
  calc extJacobian G Λ ω
      = extJacobian G Λ ω * (((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ) *
          ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = psiProj G (extBMatrix Λ ω) * ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)⁻¹ := by
          rw [← Matrix.mul_assoc, hsub]

/-- Power-series formula for the `ω`-row of `extJacobian G Λ ω` when `realSpectralRadius Λ < 1`. -/
theorem extJacobian_inr_apply_eq_tsum (G : Digraph V) {Λ : Matrix V V ℝ}
    (hΛ : realSpectralRadius Λ < 1) (ω : ℝ) (i j : V) :
    extJacobian G Λ ω (Sum.inr ()) (i, j) =
      ∑' k : ℕ, ∑ l : V, (Λ ^ k) l i * (Λ ^ k) l j := by
  rw [extJacobian_inr_apply_eq_sigmaOf_one, sigmaOf_apply_eq_tsum hΛ 1 i j, one_mul]

/-- Power-series formula for an edge-row `Sum.inl e` of `extJacobian G Λ ω` when
`realSpectralRadius Λ < 1`. -/
theorem extJacobian_inl_apply_eq_tsum (G : Digraph V) {Λ : Matrix V V ℝ}
    (hΛ : realSpectralRadius Λ < 1) (ω : ℝ) (e : EdgeIdx G) (i j : V) :
    HasSum (fun k : ℕ ↦
      ∑ u : V, (sigmaOf Λ ω * Λ) e.1.1 u * (Λ ^ k) u i * (Λ ^ k) e.1.2 j +
        ∑ v : V, (sigmaOf Λ ω * Λ) e.1.1 v * (Λ ^ k) e.1.2 i * (Λ ^ k) v j)
      (extJacobian G Λ ω (Sum.inl e) (i, j)) := by
  have hu := isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one hΛ
  rw [extJacobian_eq_psiProj_extBMatrix_mul_inv G hu ω, Matrix.mul_apply, Fintype.sum_prod_type]
  have hentry : ∀ u v : V, HasSum (fun k : ℕ ↦ (Λ ^ k) u i * (Λ ^ k) v j)
      (((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)⁻¹ (u, v) (i, j)) := fun u v ↦ by
    simpa [Matrix.kronecker_apply] using Pi.hasSum.mp
      (Pi.hasSum.mp (hasSum_pow_kronecker_of_realSpectralRadius_lt_one hΛ) (u, v)) (i, j)
  have hsum : HasSum (fun k : ℕ ↦ ∑ u : V, ∑ v : V,
      psiProj G (extBMatrix Λ ω) (Sum.inl e) (u, v) * ((Λ ^ k) u i * (Λ ^ k) v j))
      (∑ u : V, ∑ v : V, psiProj G (extBMatrix Λ ω) (Sum.inl e) (u, v) *
        ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)⁻¹ (u, v) (i, j)) :=
    hasSum_sum fun u _ ↦ hasSum_sum fun v _ ↦ (hentry u v).mul_left _
  refine hsum.congr_fun fun k ↦ ?_
  rcases e with ⟨⟨s, t⟩, hst⟩
  simp only [psiProj_apply_inl, extBMatrix_inl_apply]
  have hsplit : (∑ u : V, ∑ v : V,
      ((if t = v then (sigmaOf Λ ω * Λ) s u else 0) +
        (if t = u then (sigmaOf Λ ω * Λ) s v else 0)) * ((Λ ^ k) u i * (Λ ^ k) v j)) =
      (∑ u : V, ∑ v : V, (if t = v then (sigmaOf Λ ω * Λ) s u * ((Λ ^ k) u i * (Λ ^ k) v j)
        else 0)) +
      (∑ u : V, ∑ v : V, (if t = u then (sigmaOf Λ ω * Λ) s v * ((Λ ^ k) u i * (Λ ^ k) v j)
        else 0)) := by
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_; simp [mul_assoc]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_; simp [mul_assoc]

/-- Symmetric-coordinate Jacobian matrix `J_G` with columns indexed by `Sym2 V`. -/
noncomputable def jacobianMatrix (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    Matrix (ParamIdx G) (Sym2 V) ℝ :=
  Matrix.of fun r c ↦
    Sym2.lift ⟨fun i j ↦ extJacobian G Λ ω r (i, j), extJacobian_swap G Λ ω r⟩ c

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    jacobianMatrix G Λ ω = Matrix.of fun r c ↦
      Sym2.lift ⟨fun i j ↦ extJacobian G Λ ω r (i, j), extJacobian_swap G Λ ω r⟩ c := rfl

@[simp, grind =] theorem jacobianMatrix_mk (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ)
    (r : ParamIdx G) (i j : V) : jacobianMatrix G Λ ω r s(i, j) = extJacobian G Λ ω r (i, j) := by
  rw [jacobianMatrix_def]
  exact Sym2.lift_mk ⟨fun i j ↦ extJacobian G Λ ω r (i, j), extJacobian_swap G Λ ω r⟩ i j

/-- **Rank invariance from symmetric to extended columns**: `(jacobianMatrix G Λ ω).rank =
(extJacobian G Λ ω).rank`. -/
theorem rank_jacobianMatrix_eq_rank_extJacobian (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    (jacobianMatrix G Λ ω).rank = (extJacobian G Λ ω).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (jacobianMatrix G Λ ω).col = Set.range (extJacobian G Λ ω).col := by
    ext v; constructor
    · rintro ⟨c, rfl⟩
      induction c using Sym2.ind with
      | _ i j => refine ⟨(i, j), ?_⟩; ext r; simp [Matrix.col_apply]
    · rintro ⟨⟨i, j⟩, rfl⟩; refine ⟨s(i, j), ?_⟩; ext r; simp [Matrix.col_apply]
  rw [hrange]

/-- **Lemma `lem:rank_J_G_psi`**: whenever `1 - Λ ⊗ₖ Λ` is invertible,
`(jacobianMatrix G Λ ω).rank = (psiProj G (extBMatrix Λ ω)).rank`. -/
theorem rank_jacobianMatrix_eq_rank_psiB (G : Digraph V) {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)) (ω : ℝ) :
    (jacobianMatrix G Λ ω).rank = (psiProj G (extBMatrix Λ ω)).rank := by
  rw [rank_jacobianMatrix_eq_rank_extJacobian, extJacobian_eq_psiProj_extBMatrix_mul_inv G hu ω]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _
    (Matrix.isUnit_nonsing_inv_det _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))

end JacobianStructure

section Sym2Equiv

/-- Equivalence between `Sym2 V` and ordered pairs `{p : V × V // p.1 ≤ p.2}` for any linear
order on `V`. -/
def sym2EquivOrderedPair {V : Type*} [LinearOrder V] : Sym2 V ≃ {p : V × V // p.1 ≤ p.2} where
  toFun := Sym2.lift ⟨fun a b ↦ ⟨(min a b, max a b), min_le_max⟩, fun a b ↦ by
    simp [min_comm, max_comm]⟩
  invFun p := s(p.1.1, p.1.2)
  left_inv := Sym2.ind fun a b ↦ by
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]
  right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by simp [min_eq_left hab, max_eq_right hab]

@[simp] theorem sym2EquivOrderedPair_apply_mk {V : Type*} [LinearOrder V] (a b : V) :
    (sym2EquivOrderedPair (V := V) s(a, b)).1 = (min a b, max a b) := rfl

@[simp] theorem sym2EquivOrderedPair_symm_apply {V : Type*} [LinearOrder V]
    (p : {p : V × V // p.1 ≤ p.2}) :
    (sym2EquivOrderedPair (V := V)).symm p = s(p.1.1, p.1.2) := rfl

/-- Cardinality of `Sym2 V` equals `Nat.choose (Fintype.card V + 1) 2`. -/
theorem card_sym2_eq {V : Type*} [Fintype V] :
    Fintype.card (Sym2 V) = Nat.choose (Fintype.card V + 1) 2 := by
  classical exact Sym2.card

end Sym2Equiv

end Papers.arxiv_2504_03466
