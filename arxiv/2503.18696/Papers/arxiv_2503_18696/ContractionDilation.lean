module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_18696.BlockEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermitian Functional Calculus, Powers–Størmer Bound & Contraction Dilation (`arXiv:2503.18696`)

Operator-norm invariance, functional calculus helpers, the Powers–Størmer square-root Lipschitz
inequality `‖√X - √Y‖ ≤ √‖X - Y‖`, and canonical unitary contraction dilation `D(X)` used in
the perturbation analysis of Lemma 1 (`lemma: theorem56`, `main.tex:143-154`).

## Main definitions

* `Papers.«arxiv-2503.18696».contractionDilation`: canonical 1-ancilla unitary dilation
  `[[X, √(I - X Xᴴ)], [√(I - Xᴴ X), -Xᴴ]]` of a contraction `X` (`matOpNorm X ≤ 1`).

## Main results

* `isHermitian_cfc_poly_eval`, `isHermitian_cfc_diagonal`: algebraic polynomial and diagonal
  evaluations of `Matrix.IsHermitian.cfc`.
* `matOpNorm_contractionDilation_sub_le`: `‖D(X) - D(Y)‖ ≤ 2 √2 √‖X - Y‖`.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Polynomial Complex Finset
open scoped ComplexOrder

/-! ### Hermitian Functional Calculus, Operator Norm & Powers–Størmer Square-Root Bound -/

theorem matOpNorm_unitary_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    matOpNorm ((U : Matrix ι ι ℂ) * A) = matOpNorm A := by
  refine le_antisymm ?_ ?_
  · calc
      matOpNorm ((U : Matrix ι ι ℂ) * A) ≤ matOpNorm (U : Matrix ι ι ℂ) * matOpNorm A :=
        matOpNorm_mul_le _ _
      _ ≤ 1 * matOpNorm A := mul_le_mul_of_nonneg_right (matOpNorm_unitary_le_one U)
          (matOpNorm_nonneg A)
      _ = matOpNorm A := one_mul _
  · have hUs : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    calc
      matOpNorm A = matOpNorm ((U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * A)) := by
          rw [← Matrix.mul_assoc, hUs, one_mul]
      _ ≤ matOpNorm (U : Matrix ι ι ℂ)ᴴ * matOpNorm ((U : Matrix ι ι ℂ) * A) :=
          matOpNorm_mul_le _ _
      _ ≤ 1 * matOpNorm ((U : Matrix ι ι ℂ) * A) :=
          mul_le_mul_of_nonneg_right
            (by rw [matOpNorm_conjTranspose]; exact matOpNorm_unitary_le_one U)
            (matOpNorm_nonneg _)
      _ = matOpNorm ((U : Matrix ι ι ℂ) * A) := one_mul _

theorem matOpNorm_mul_unitary_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    matOpNorm (A * (U : Matrix ι ι ℂ)) = matOpNorm A := by
  rw [← matOpNorm_conjTranspose, conjTranspose_mul,
    matOpNorm_unitary_mul_left ⟨(U : Matrix ι ι ℂ)ᴴ, Unitary.star_mem U.2⟩,
    matOpNorm_conjTranspose]

theorem isHermitian_cfc_mulVec_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (i : ι) :
    hA.cfc f *ᵥ (hA.eigenvectorBasis i).ofLp = ((f (hA.eigenvalues i) : ℝ) : ℂ) •
      (hA.eigenvectorBasis i).ofLp := by
  have hcol : (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ Pi.single i (1 : ℂ) =
      (hA.eigenvectorBasis i).ofLp := by
    ext j
    simp [Matrix.mulVec_single]
  have hUh : (star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ (hA.eigenvectorBasis i).ofLp =
      Pi.single i (1 : ℂ) := by
    rw [← hcol, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hUh]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ Pi.single i (1 : ℂ) =
      ((f (hA.eigenvalues i) : ℝ) : ℂ) • Pi.single i (1 : ℂ) := by
    ext j
    rw [Matrix.mulVec_diagonal]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hdiag, Matrix.mulVec_smul, hcol]

private theorem isHermitian_cfc_mulVec_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : ι → ℂ} {μ : ℝ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    hA.cfc f *ᵥ v = (f μ : ℂ) • v := by
  let b := hA.eigenvectorBasis
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hv_exp : v = ∑ i : ι, (@inner ℂ _ _ (b i) vE) • (b i).ofLp := by
    ext k
    have h1 := congr_arg (fun x : EuclideanSpace ℂ ι ↦ x.ofLp k) (b.sum_repr' vE).symm
    simpa [vE] using h1
  have hcoeff_eq : ∀ i : ι, @inner ℂ _ _ (b i) vE ≠ 0 → hA.eigenvalues i = μ := by
    intro i hi
    have hA_exp : A *ᵥ v =
        ∑ j : ι, (@inner ℂ _ _ (b j) vE * (hA.eigenvalues j : ℂ)) • (b j).ofLp := by
      conv_lhs => rw [hv_exp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, show A *ᵥ (b j).ofLp = (hA.eigenvalues j : ℂ) • (b j).ofLp from
        hA.mulVec_eigenvectorBasis j, smul_smul]
    have hμ_exp : (μ : ℂ) • v = ∑ j : ι, (@inner ℂ _ _ (b j) vE * (μ : ℂ)) • (b j).ofLp := by
      conv_lhs => rw [hv_exp]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm]
    have hlin : (∑ j : ι, (@inner ℂ _ _ (b j) vE * (hA.eigenvalues j : ℂ)) • b j) =
        ∑ j : ι, (@inner ℂ _ _ (b j) vE * (μ : ℂ)) • b j := by
      ext k
      have hk := congr_fun (hA_exp.symm.trans (hv.trans hμ_exp)) k
      simpa using hk
    have hin := congr_arg (fun x ↦ @inner ℂ _ _ (b i) x) hlin
    simp only [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hin
    have hmul : (hA.eigenvalues i : ℂ) = (μ : ℂ) := mul_left_cancel₀ hi hin
    exact_mod_cast hmul
  conv_lhs => rw [hv_exp]
  rw [Matrix.mulVec_sum]
  conv_rhs => rw [hv_exp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul,
    show hA.cfc f *ᵥ (b i).ofLp = ((f (hA.eigenvalues i) : ℝ) : ℂ) • (b i).ofLp from
      isHermitian_cfc_mulVec_eigenvectorBasis hA f i, smul_smul, smul_smul]
  by_cases hi : @inner ℂ _ _ (b i) vE = 0
  · simp [hi]
  · rw [hcoeff_eq i hi, mul_comm]

/-- For a Hermitian matrix `A` and any real polynomial `P`, `hA.cfc P.eval` equals the matrix
polynomial `Polynomial.aeval A (P.map (algebraMap ℝ ℂ))`. -/
theorem isHermitian_cfc_poly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (P : ℝ[X]) :
    hA.cfc P.eval = Polynomial.aeval A (P.map (algebraMap ℝ ℂ)) := by
  have h1 : Polynomial.aeval A (P.map (algebraMap ℝ ℂ)) =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Polynomial.aeval (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))
          (P.map (algebraMap ℝ ℂ))) := by
    have hspec := hA.spectral_theorem
    conv_lhs => rw [hspec]
    let hhom : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
      (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary).toAlgEquiv.toAlgHom
    simpa [hhom] using Polynomial.aeval_algHom_apply hhom
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) (P.map (algebraMap ℝ ℂ))
  rw [h1, Matrix.IsHermitian.cfc]
  congr 1
  clear h1
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, ← ihp, ← ihq]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Polynomial.eval_add]
    · simp [hij]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
      rfl
    · simp [hij]

/-- On a diagonal real matrix `diag(x)`, `hA.cfc f = diag(f(x))`. -/
theorem isHermitian_cfc_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (f : ℝ → ℝ)
    (hH : (Matrix.diagonal (fun i ↦ (x i : ℂ))).IsHermitian) :
    hH.cfc f = Matrix.diagonal (fun i ↦ (f (x i) : ℂ)) := by
  ext i j
  have hcol := isHermitian_cfc_mulVec_of_mulVec_eq hH f (v := Pi.single j (1 : ℂ)) (μ := x j)
    (by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hkj])
  have hi := congr_fun hcol i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.smul_apply, smul_eq_mul] at hi
  by_cases hij : i = j
  · subst hij; simpa using hi
  · simpa [Pi.single_eq_of_ne hij, hij] using hi

/-- The operator norm of a Hermitian matrix equals the maximum absolute eigenvalue (when `ι` is
nonempty), attained at an eigenvector `hD.eigenvectorBasis i₀`. -/
private theorem exists_unit_eigenvector_norm_eq_matOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    ∃ i₀ : ι, |hD.eigenvalues i₀| = matOpNorm D := by
  have hnorm : matOpNorm D =
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hD.eigenvalues i|) := by
    conv_lhs => rw [hD.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      matOpNorm_mul_unitary_right _ (star hD.eigenvectorUnitary),
      matOpNorm_unitary_mul_left hD.eigenvectorUnitary, matOpNorm_diagonal]
    refine le_antisymm ?_ ?_
    · have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hD.eigenvalues i|) := by
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact (abs_nonneg _).trans
          (Finset.le_sup' (f := fun i ↦ |hD.eigenvalues i|) (Finset.mem_univ i₀))
      refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_
      rw [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
        Real.norm_eq_abs]
      exact Finset.le_sup' (f := fun i ↦ |hD.eigenvalues i|) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h1 := norm_le_pi_norm (RCLike.ofReal (K := ℂ) ∘ hD.eigenvalues) i
      rw [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
        Real.norm_eq_abs] at h1
      exact h1
  rw [hnorm]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ |hD.eigenvalues i|)
  exact ⟨i₀, hi₀.symm⟩

/-- Positive semidefinite square root `√X := hX.isHermitian.cfc Real.sqrt`. -/
private noncomputable def matSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : Matrix ι ι ℂ :=
  hX.isHermitian.cfc Real.sqrt

private theorem matSqrt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : (matSqrt hX).IsHermitian := by
  rw [matSqrt, Matrix.IsHermitian, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    conjTranspose_mul, conjTranspose_mul, ← Matrix.star_eq_conjTranspose, star_star,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem matSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : matSqrt hX * matSqrt hX = X := by
  rw [matSqrt, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : (star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
      (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  calc
    (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hX.isHermitian.eigenvalues) *
        (star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
      ((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hX.isHermitian.eigenvalues) *
        (star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)))
        = (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            (diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hX.isHermitian.eigenvalues) *
              (((star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
                (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *
              diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hX.isHermitian.eigenvalues))) *
            (star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) := by
          simp only [Matrix.mul_assoc]
    _ = (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) *
          (star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) := by
          rw [hU, one_mul, Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Function.comp_apply,
              RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
          · simp [hij]
    _ = X := hX.isHermitian.spectral_theorem.symm

private theorem matSqrt_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : (matSqrt hX).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨matSqrt_isHermitian hX, fun v ↦ ?_⟩
  rw [matSqrt, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set w := (star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ v
  have h1 : star v ⬝ᵥ
      ((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hX.isHermitian.eigenvalues) *
        (star (hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ))) *ᵥ v =
      star w ⬝ᵥ diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hX.isHermitian.eigenvalues) *ᵥ w := by
    simp only [w, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [h1]
  have hsum : star w ⬝ᵥ diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hX.isHermitian.eigenvalues) *ᵥ w =
      ((∑ i : ι, Real.sqrt (hX.isHermitian.eigenvalues i) * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : star (w i) * w i = (‖w i‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
    calc
      star (w i) * (↑(Real.sqrt (hX.isHermitian.eigenvalues i)) * w i)
          = ↑(Real.sqrt (hX.isHermitian.eigenvalues i)) * (star (w i) * w i) := by ring
      _ = ↑(Real.sqrt (hX.isHermitian.eigenvalues i)) * ↑‖w i‖ ^ 2 := by rw [hconj]
  rw [hsum]
  exact Complex.zero_le_real.mpr
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

/-- **Powers–Størmer operator-norm square-root Lipschitz inequality**:
for positive semidefinite matrices `X, Y`, `‖√X - √Y‖ ≤ √‖X - Y‖`. -/
private theorem matOpNorm_matSqrt_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    matOpNorm (matSqrt hX - matSqrt hY) ≤ Real.sqrt (matOpNorm (X - Y)) := by
  by_cases hne : Nonempty ι
  · let A := matSqrt hX
    let B := matSqrt hY
    have hA_psd : A.PosSemidef := matSqrt_posSemidef hX
    have hB_psd : B.PosSemidef := matSqrt_posSemidef hY
    have hD_herm : (A - B).IsHermitian := hA_psd.isHermitian.sub hB_psd.isHermitian
    obtain ⟨i₀, hi₀⟩ := exists_unit_eigenvector_norm_eq_matOpNorm hD_herm
    let μ : ℝ := hD_herm.eigenvalues i₀
    let vE : EuclideanSpace ℂ ι := hD_herm.eigenvectorBasis i₀
    let v : ι → ℂ := vE.ofLp
    have hv_norm1 : ‖vE‖ = 1 := hD_herm.eigenvectorBasis.orthonormal.1 i₀
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have hsq : ∑ i : ι, ‖v i‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq vE
        rw [hv_norm1, one_pow] at h
        exact h.symm
      have hsum : star v ⬝ᵥ v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
      rw [hsum, hsq, Complex.ofReal_one]
    have hDv : (A - B) *ᵥ v = (μ : ℂ) • v := hD_herm.mulVec_eigenvectorBasis i₀
    -- Quadratic forms `a = ⟨v, A v⟩ ≥ 0`, `b = ⟨v, B v⟩ ≥ 0`, `a - b = μ`
    have ha_c : 0 ≤ star v ⬝ᵥ A *ᵥ v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_psd).2 v
    have hb_c : 0 ≤ star v ⬝ᵥ B *ᵥ v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB_psd).2 v
    let a : ℝ := (star v ⬝ᵥ A *ᵥ v).re
    let b : ℝ := (star v ⬝ᵥ B *ᵥ v).re
    have ha_nn : 0 ≤ a := (Complex.le_def.mp ha_c).1
    have hb_nn : 0 ≤ b := (Complex.le_def.mp hb_c).1
    have ha_eq : star v ⬝ᵥ A *ᵥ v = (a : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp ha_c).2.symm])
    have hb_eq : star v ⬝ᵥ B *ᵥ v = (b : ℂ) :=
      Complex.ext rfl (by simp [(Complex.le_def.mp hb_c).2.symm])
    have hab_sub : a - b = μ := by
      have hsub : star v ⬝ᵥ (A - B) *ᵥ v = (μ : ℂ) := by
        rw [hDv, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
      rw [Matrix.sub_mulVec, dotProduct_sub, ha_eq, hb_eq] at hsub
      exact_mod_cast hsub
    -- Compute `star v ⬝ᵥ (X - Y) *ᵥ v = μ * (a + b)`
    have hXY : X - Y = (A - B) * A + B * (A - B) := by
      rw [← matSqrt_mul_self hX, ← matSqrt_mul_self hY]
      simp only [A, B, sub_mul, mul_sub]; abel
    have hquad : star v ⬝ᵥ (X - Y) *ᵥ v = ((μ * (a + b) : ℝ) : ℂ) := by
      rw [hXY, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have ht1 : star v ⬝ᵥ (A - B) *ᵥ (A *ᵥ v) = (μ : ℂ) * (a : ℂ) := by
        rw [Matrix.dotProduct_mulVec, ← hD_herm.eq,
          ← Matrix.star_mulVec, hDv, star_smul, smul_dotProduct, ha_eq,
          Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      have ht2 : star v ⬝ᵥ B *ᵥ ((A - B) *ᵥ v) = (μ : ℂ) * (b : ℂ) := by
        rw [hDv, Matrix.mulVec_smul, dotProduct_smul, hb_eq, smul_eq_mul, mul_comm]
      rw [ht1, ht2]
      push_cast; ring
    -- Cauchy–Schwarz gives `|μ * (a + b)| ≤ matOpNorm (X - Y)`
    have hcs : |μ| * (a + b) ≤ matOpNorm (X - Y) := by
      have h1 : ‖star v ⬝ᵥ (X - Y) *ᵥ v‖ ≤ matOpNorm (X - Y) := by
        have hinner : ‖@inner ℂ (EuclideanSpace ℂ ι) _ vE
            (WithLp.toLp 2 ((X - Y) *ᵥ v))‖ ≤
            ‖vE‖ * ‖WithLp.toLp 2 ((X - Y) *ᵥ v)‖ := norm_inner_le_norm _ _
        have heq_in : @inner ℂ (EuclideanSpace ℂ ι) _ vE
            (WithLp.toLp 2 ((X - Y) *ᵥ v)) = star v ⬝ᵥ (X - Y) *ᵥ v := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, v]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [heq_in, hv_norm1, one_mul] at hinner
        exact hinner.trans (by simpa [hv_norm1] using matOpNorm_mulVec_le (X - Y) vE)
      rw [hquad, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (add_nonneg ha_nn hb_nn)] at h1
      exact h1
    have hsq : |μ| ^ 2 ≤ matOpNorm (X - Y) := by
      have hab_ge : |μ| ≤ a + b := by
        rw [abs_le]; constructor <;> linarith
      calc
        |μ| ^ 2 = |μ| * |μ| := sq |μ|
        _ ≤ |μ| * (a + b) := mul_le_mul_of_nonneg_left hab_ge (abs_nonneg μ)
        _ ≤ matOpNorm (X - Y) := hcs
    rw [← hi₀]
    exact Real.le_sqrt_of_sq_le hsq
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    have h0 : matOpNorm (matSqrt hX - matSqrt hY) = 0 := by
      have : matSqrt hX - matSqrt hY = 0 := by ext i; exact isEmptyElim i
      rw [this, matOpNorm_zero]
    rw [h0]
    exact Real.sqrt_nonneg _

/-! ### Canonical Unitary Contraction Dilation & QSVT Perturbation Bound -/

private theorem one_sub_conjTranspose_mul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : matOpNorm X ≤ 1) : (1 - Xᴴ * X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose], fun v ↦ ?_⟩
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have h1 : star v ⬝ᵥ (1 - Xᴴ * X) *ᵥ v =
      ((‖vE‖ ^ 2 - ‖WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hnorm : ∀ w : ι →
      ℂ, star w ⬝ᵥ w = ((‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) :=
      fun w ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
    rw [hnorm v, hnorm (X *ᵥ v)]
    push_cast; rfl
  rw [h1]
  refine Complex.zero_le_real.mpr ?_
  have hle := matOpNorm_mulVec_le X vE
  have hle1 : ‖WithLp.toLp 2 (X *ᵥ v)‖ ≤ ‖vE‖ := by
    calc
      ‖WithLp.toLp 2 (X *ᵥ v)‖ ≤ matOpNorm X * ‖vE‖ := hle
      _ ≤ 1 * ‖vE‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg _)
      _ = ‖vE‖ := one_mul _
  nlinarith [norm_nonneg vE, norm_nonneg (WithLp.toLp 2 (X *ᵥ v))]

private theorem one_sub_mul_conjTranspose_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : matOpNorm X ≤ 1) : (1 - X * Xᴴ).PosSemidef := by
  have hX' : matOpNorm Xᴴ ≤ 1 := by rwa [matOpNorm_conjTranspose]
  simpa [conjTranspose_conjTranspose] using one_sub_conjTranspose_mul_posSemidef hX'

private theorem mul_matSqrt_eq_matSqrt_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : matOpNorm X ≤ 1) :
    X * matSqrt (one_sub_conjTranspose_mul_posSemidef hX) =
      matSqrt (one_sub_mul_conjTranspose_posSemidef hX) * X := by
  set hR := one_sub_conjTranspose_mul_posSemidef hX
  set hL := one_sub_mul_conjTranspose_posSemidef hX
  set b := hR.isHermitian.eigenvectorBasis
  have hact : ∀ v : ι → ℂ, (X * matSqrt hR) *ᵥ v = (matSqrt hL * X) *ᵥ v := by
    intro v
    let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hv_exp : v = ∑ i : ι, (@inner ℂ _ _ (b i) vE) • (b i).ofLp := by
      ext k
      have h1 := congr_arg (fun x : EuclideanSpace ℂ ι ↦ x.ofLp k) (b.sum_repr' vE).symm
      simpa [vE] using h1
    rw [hv_exp, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hRv : (1 - Xᴴ * X) *ᵥ (b i).ofLp = (hR.isHermitian.eigenvalues i : ℂ) • (b i).ofLp :=
      hR.isHermitian.mulVec_eigenvectorBasis i
    have hLv : (1 - X * Xᴴ) *ᵥ (X *ᵥ (b i).ofLp) =
        (hR.isHermitian.eigenvalues i : ℂ) • (X *ᵥ (b i).ofLp) := by
      have hcomm : (1 - X * Xᴴ) * X = X * (1 - Xᴴ * X) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_smul]
    rw [matSqrt, isHermitian_cfc_mulVec_eigenvectorBasis hR.isHermitian Real.sqrt i,
      Matrix.mulVec_smul, matSqrt, isHermitian_cfc_mulVec_of_mulVec_eq hL.isHermitian Real.sqrt hLv]
  ext i j
  have hj := congr_fun (hact (Pi.single j (1 : ℂ))) i
  simpa [Matrix.mulVec_single] using hj

/-- Canonical 1-ancilla unitary dilation `[[X, √(I - X Xᴴ)], [√(I - Xᴴ X), -Xᴴ]]` of any
contraction `X` (`matOpNorm X ≤ 1`). -/
noncomputable def contractionDilation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : matOpNorm X ≤ 1) : Matrix.unitaryGroup (Bool × ι) ℂ :=
  let SR := matSqrt (one_sub_conjTranspose_mul_posSemidef hX)
  let SL := matSqrt (one_sub_mul_conjTranspose_posSemidef hX)
  ⟨Matrix.of fun p q : Bool × ι ↦
    match p.1, q.1 with
    | false, false => X p.2 q.2
    | false, true  => SL p.2 q.2
    | true,  false => SR p.2 q.2
    | true,  true  => -Xᴴ p.2 q.2, by
    have hSR_h : SRᴴ = SR := (matSqrt_isHermitian _).eq
    have hSL_h : SLᴴ = SL := (matSqrt_isHermitian _).eq
    have hSR_sq : SR * SR = 1 - Xᴴ * X := matSqrt_mul_self _
    have hSL_sq : SL * SL = 1 - X * Xᴴ := matSqrt_mul_self _
    have hcomm : X * SR = SL * X := mul_matSqrt_eq_matSqrt_mul hX
    have hcomm_h : SR * Xᴴ = Xᴴ * SL := by
      have h := congr_arg Matrix.conjTranspose hcomm
      simpa [conjTranspose_mul, hSR_h, hSL_h] using h
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨b, i⟩ ⟨c, j⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    cases b <;> cases c
    · -- (false, false): SRᴴ * SR + Xᴴ * X = I
      have h1 : (∑ k : ι, star (SR k i) * SR k j) + (∑ k : ι, star (X k i) * X k j) =
          (SRᴴ * SR + Xᴴ * X) i j := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [h1, hSR_h, hSR_sq, sub_add_cancel]
      simp [Matrix.one_apply]
    · -- (false, true): SRᴴ * (-Xᴴ) + Xᴴ * SL = 0
      have h1 : (∑ k : ι, star (SR k i) * -Xᴴ k j) + (∑ k : ι, star (X k i) * SL k j) =
          (-(SRᴴ * Xᴴ) + Xᴴ * SL) i j := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_neg_distrib]
      rw [h1, hSR_h, hcomm_h, neg_add_cancel]
      simp
    · -- (true, false): (-Xᴴ)ᴴ * SR + SLᴴ * X = 0
      have h1 : (∑ k : ι, star (-Xᴴ k i) * SR k j) + (∑ k : ι, star (SL k i) * X k j) =
          (-(X * SR) + SLᴴ * X) i j := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_neg_distrib]
      rw [h1, hSL_h, hcomm, neg_add_cancel]
      simp
    · -- (true, true): (-Xᴴ)ᴴ * (-Xᴴ) + SLᴴ * SL = I
      have h1 : (∑ k : ι, star (-Xᴴ k i) * -Xᴴ k j) + (∑ k : ι, star (SL k i) * SL k j) =
          (X * Xᴴ + SLᴴ * SL) i j := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [h1, hSL_h, hSL_sq, add_sub_cancel]
      simp [Matrix.one_apply]⟩

theorem blockTopLeft_contractionDilation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : matOpNorm X ≤ 1) :
    blockTopLeft false (contractionDilation hX : Matrix (Bool × ι) (Bool × ι) ℂ) = X := by
  ext i j
  simp [blockTopLeft_apply, contractionDilation]

/-- Operator-norm Lipschitz bound for `contractionDilation`:
`‖D(X) - D(Y)‖ ≤ 2 √2 √‖X - Y‖` for any two contractions `X, Y`. -/
theorem matOpNorm_contractionDilation_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : matOpNorm X ≤ 1) (hY : matOpNorm Y ≤ 1) :
    matOpNorm ((contractionDilation hX : Matrix (Bool × ι) (Bool × ι) ℂ) -
      (contractionDilation hY : Matrix (Bool × ι) (Bool × ι) ℂ)) ≤
      2 * Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) := by
  let SRX := matSqrt (one_sub_conjTranspose_mul_posSemidef hX)
  let SRY := matSqrt (one_sub_conjTranspose_mul_posSemidef hY)
  let SLX := matSqrt (one_sub_mul_conjTranspose_posSemidef hX)
  let SLY := matSqrt (one_sub_mul_conjTranspose_posSemidef hY)
  have hD_le : matOpNorm (X - Y) ≤ Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) := by
    have h2 : matOpNorm (X - Y) ≤ 2 := by
      calc
        matOpNorm (X - Y) ≤ matOpNorm X + matOpNorm (-Y) := by
          rw [sub_eq_add_neg]; exact matOpNorm_add_le _ _
        _ = matOpNorm X + matOpNorm Y := by
          rw [show -Y = (-1 : ℂ) • Y by simp, matOpNorm_smul]; simp
        _ ≤ 1 + 1 := add_le_add hX hY
        _ = 2 := by norm_num
    have hnn := matOpNorm_nonneg (X - Y)
    calc
      matOpNorm (X - Y) = Real.sqrt (matOpNorm (X - Y)) * Real.sqrt (matOpNorm (X - Y)) :=
        (Real.mul_self_sqrt hnn).symm
      _ ≤ Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
  have hSR_le : matOpNorm (SRX - SRY) ≤ Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) := by
    have hdiff : matOpNorm ((1 - Xᴴ * X) - (1 - Yᴴ * Y)) ≤ 2 * matOpNorm (X - Y) := by
      have heq : (1 - Xᴴ * X) - (1 - Yᴴ * Y) = (Y - X)ᴴ * Y + Xᴴ * (Y - X) := by
        simp only [conjTranspose_sub, sub_mul, mul_sub]; abel
      rw [heq]
      calc
        matOpNorm ((Y - X)ᴴ * Y + Xᴴ * (Y - X))
            ≤ matOpNorm ((Y - X)ᴴ * Y) + matOpNorm (Xᴴ * (Y - X)) := matOpNorm_add_le _ _
        _ ≤ matOpNorm (Y - X)ᴴ * matOpNorm Y + matOpNorm Xᴴ * matOpNorm (Y - X) :=
            add_le_add (matOpNorm_mul_le _ _) (matOpNorm_mul_le _ _)
        _ ≤ matOpNorm (X - Y) * 1 + 1 * matOpNorm (X - Y) := by
            rw [matOpNorm_conjTranspose, matOpNorm_conjTranspose, matOpNorm_sub_comm Y X]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hY (matOpNorm_nonneg _))
              (mul_le_mul_of_nonneg_right hX (matOpNorm_nonneg _))
        _ = 2 * matOpNorm (X - Y) := by ring
    calc
      matOpNorm (SRX - SRY) ≤ Real.sqrt (matOpNorm ((1 - Xᴴ * X) - (1 - Yᴴ * Y))) :=
        matOpNorm_matSqrt_sub_le _ _
      _ ≤ Real.sqrt (2 * matOpNorm (X - Y)) := Real.sqrt_le_sqrt hdiff
      _ = Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) := Real.sqrt_mul (by norm_num) _
  have hSL_le : matOpNorm (SLX - SLY) ≤ Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) := by
    have hdiff : matOpNorm ((1 - X * Xᴴ) - (1 - Y * Yᴴ)) ≤ 2 * matOpNorm (X - Y) := by
      have heq : (1 - X * Xᴴ) - (1 - Y * Yᴴ) = (Y - X) * Yᴴ + X * (Y - X)ᴴ := by
        simp only [conjTranspose_sub, sub_mul, mul_sub]; abel
      rw [heq]
      calc
        matOpNorm ((Y - X) * Yᴴ + X * (Y - X)ᴴ)
            ≤ matOpNorm ((Y - X) * Yᴴ) + matOpNorm (X * (Y - X)ᴴ) := matOpNorm_add_le _ _
        _ ≤ matOpNorm (Y - X) * matOpNorm Yᴴ + matOpNorm X * matOpNorm (Y - X)ᴴ :=
            add_le_add (matOpNorm_mul_le _ _) (matOpNorm_mul_le _ _)
        _ ≤ matOpNorm (X - Y) * 1 + 1 * matOpNorm (X - Y) := by
            rw [matOpNorm_conjTranspose, matOpNorm_conjTranspose, matOpNorm_sub_comm Y X]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hY (matOpNorm_nonneg _))
              (mul_le_mul_of_nonneg_right hX (matOpNorm_nonneg _))
        _ = 2 * matOpNorm (X - Y) := by ring
    calc
      matOpNorm (SLX - SLY) ≤ Real.sqrt (matOpNorm ((1 - X * Xᴴ) - (1 - Y * Yᴴ))) :=
        matOpNorm_matSqrt_sub_le _ _
      _ ≤ Real.sqrt (2 * matOpNorm (X - Y)) := Real.sqrt_le_sqrt hdiff
      _ = Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) := Real.sqrt_mul (by norm_num) _
  -- Bound `‖(D(X) - D(Y)) v‖ ≤ (2 √2 √‖X - Y‖) ‖v‖` directly by splitting diagonal & off-diagonal!
  refine matOpNorm_le_of_mulVec (by positivity) fun v ↦ ?_
  let v₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ v.ofLp (false, i)
  let v₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ v.ofLp (true, i)
  have hv_sq : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  let wD : EuclideanSpace ℂ (Bool × ι) := WithLp.toLp 2 fun p ↦
    if p.1 = false then ((X - Y) *ᵥ v₀.ofLp) p.2 else (-(X - Y)ᴴ *ᵥ v₁.ofLp) p.2
  let wO : EuclideanSpace ℂ (Bool × ι) := WithLp.toLp 2 fun p ↦
    if p.1 = false then ((SLX - SLY) *ᵥ v₁.ofLp) p.2 else ((SRX - SRY) *ᵥ v₀.ofLp) p.2
  have hsplit : WithLp.toLp 2 (((contractionDilation hX : Matrix (Bool × ι) (Bool × ι) ℂ) -
      (contractionDilation hY : Matrix (Bool × ι) (Bool × ι) ℂ)) *ᵥ v.ofLp) = wD + wO := by
    ext ⟨b, i⟩
    cases b <;>
      simp only [PiLp.add_apply, wD, wO, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fintype.sum_bool, Matrix.sub_apply, contractionDilation, Matrix.of_apply,
        Matrix.conjTranspose_apply, sub_eq_add_neg, ↓reduceIte, Bool.true_eq_false,
        v₀, v₁, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    · rw [add_comm]
      rfl
    · congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.neg_apply, star_add, star_neg]
      ring
  have hwD : ‖wD‖ ≤ Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) * ‖v‖ := by
    have h0 := matOpNorm_mulVec_le (X - Y) v₀
    have h1 : ‖WithLp.toLp 2 (-(X - Y)ᴴ *ᵥ v₁.ofLp)‖ ≤ matOpNorm (X - Y) * ‖v₁‖ := by
      have h := matOpNorm_mulVec_le (-(X - Y)ᴴ) v₁
      have hnorm : matOpNorm (-(X - Y)ᴴ) = matOpNorm (X - Y) := by
        rw [show -(X - Y)ᴴ = (-1 : ℂ) • (X - Y)ᴴ by simp, matOpNorm_smul, norm_neg, norm_one,
          one_mul, matOpNorm_conjTranspose]
      rwa [hnorm] at h
    have hsq : ‖wD‖ ^ 2 ≤ (matOpNorm (X - Y) * ‖v‖) ^ 2 := by
      have hsum : ‖wD‖ ^ 2 = ‖WithLp.toLp 2 ((X - Y) *ᵥ v₀.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 (-(X - Y)ᴴ *ᵥ v₁.ofLp)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        rfl
      rw [hsum, mul_pow, ← hv_sq, mul_add]
      exact add_le_add
        (by nlinarith [norm_nonneg (WithLp.toLp 2 ((X - Y) *ᵥ v₀.ofLp)), matOpNorm_nonneg (X - Y),
          norm_nonneg v₀])
        (by nlinarith [norm_nonneg (WithLp.toLp 2 (-(X - Y)ᴴ *ᵥ v₁.ofLp)), matOpNorm_nonneg (X - Y),
          norm_nonneg v₁])
    have hle : ‖wD‖ ≤ matOpNorm (X - Y) * ‖v‖ := by
      nlinarith [norm_nonneg wD, mul_nonneg (matOpNorm_nonneg (X - Y)) (norm_nonneg v)]
    exact hle.trans (mul_le_mul_of_nonneg_right hD_le (norm_nonneg v))
  have hwO : ‖wO‖ ≤ Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) * ‖v‖ := by
    set C := Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y))
    have hC : 0 ≤ C := by positivity
    have h0 : ‖WithLp.toLp 2 ((SLX - SLY) *ᵥ v₁.ofLp)‖ ≤ C * ‖v₁‖ :=
      (matOpNorm_mulVec_le (SLX - SLY) v₁).trans (mul_le_mul_of_nonneg_right hSL_le (norm_nonneg _))
    have h1 : ‖WithLp.toLp 2 ((SRX - SRY) *ᵥ v₀.ofLp)‖ ≤ C * ‖v₀‖ :=
      (matOpNorm_mulVec_le (SRX - SRY) v₀).trans (mul_le_mul_of_nonneg_right hSR_le (norm_nonneg _))
    have hsq : ‖wO‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      have hsum : ‖wO‖ ^ 2 = ‖WithLp.toLp 2 ((SLX - SLY) *ᵥ v₁.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 ((SRX - SRY) *ᵥ v₀.ofLp)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        rfl
      rw [hsum, mul_pow, ← hv_sq, mul_add, add_comm (C ^ 2 * ‖v₀‖ ^ 2)]
      exact add_le_add
        (by nlinarith [norm_nonneg (WithLp.toLp 2 ((SLX - SLY) *ᵥ v₁.ofLp)), norm_nonneg v₁])
        (by nlinarith [norm_nonneg (WithLp.toLp 2 ((SRX - SRY) *ᵥ v₀.ofLp)), norm_nonneg v₀])
    nlinarith [norm_nonneg wO, mul_nonneg hC (norm_nonneg v)]
  rw [hsplit]
  calc
    ‖wD + wO‖ ≤ ‖wD‖ + ‖wO‖ := norm_add_le _ _
    _ ≤ Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) * ‖v‖ +
          Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) * ‖v‖ := add_le_add hwD hwO
    _ = 2 * Real.sqrt 2 * Real.sqrt (matOpNorm (X - Y)) * ‖v‖ := by ring

end Papers.arxiv_2503_18696
