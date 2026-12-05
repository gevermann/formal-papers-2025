module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2504_00268.PolynomialTransform

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Analytic.Inverse

/-!
# Exact-Degree Counterexample and Local Inverse Power Series Expansion

Formalizes the exact-degree counterexample for Corollary `\ref{corommin}`
(`counterexample_corommin_exact_degree`), the quadratic and cubic inverse series coefficients
(`invCoeff2`, `invCoeff3`), the cubic composition remainder (`polyCoordMap_approxInv_isBigO`),
small-ball uniqueness of right inverses (`eqOn_of_polyCoordMap_rightInv_small`), and local
analytic invertibility with convergent power series and $\mathcal{O}(\|Y\|^4)$ expansion
(`localInverse_expansion_isBigO`, `theorem_psinvH`) from Section 1.1 of `arXiv:2504.00268`.

## Main declarations

* `Papers.arxiv_2504_00268.counterexample_corommin_exact_degree`: counterexample ($n = 4, m = 3$)
  showing rank deficiency in Corollary `\ref{corommin}` does not guarantee exact degree $m$.
* `Papers.arxiv_2504_00268.invCoeff2`, `Papers.arxiv_2504_00268.invCoeff3`: quadratic and cubic
  inverse series coefficients $\Xi_2, \Xi_3$ in \eqref{psinvH}.
* `Papers.arxiv_2504_00268.polyCoordMap_approxInv_isBigO`,
  `Papers.arxiv_2504_00268.localInverse_expansion_isBigO`,
  `Papers.arxiv_2504_00268.theorem_psinvH`: local analytic invertibility and
  $\mathcal{O}(\|Y\|^4)$ cubic inverse expansion \eqref{psinvH}.
* `Papers.arxiv_2504_00268.eqOn_of_polyCoordMap_rightInv_small`: uniqueness of small-norm right
  inverses of `polyCoordMap`.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 1.1 (`\label{corommin}`): `counterexample_corommin_exact_degree`.
  - Section 1.1 (`\label{psinvH}`): `invCoeff2`, `invCoeff3`, `polyCoordMap_approxInv_isBigO`,
    `localInverse_expansion_isBigO`, `theorem_psinvH`, `eqOn_of_polyCoordMap_rightInv_small`.
-/

public section

open Asymptotics Filter Matrix Topology

namespace Papers.arxiv_2504_00268

/-! ### 1. Exact-Degree Counterexample for Corollary `\ref{corommin}` -/

/-- Counterexample showing that rank deficiency in Corollary `\ref{corommin}` does not
guarantee a nontrivial solution of exact degree $m$: for $n = 4, m = 3$ with
$J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and $\Psi(U, V) = (U V^3, U^2 V^2)^T$,
the homogeneous system \eqref{mpn} has nontrivial kernel (spanned by
$\mathcal{H}(U, V) = (U^2 - V^2, 4 U V)^T$ of degree $2$), yet every kernel element has
$\Gamma = 0$ and $\Theta_3 = 0$. -/
theorem counterexample_corommin_exact_degree :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ :=
      fun k ↦ if h : k = 4 then
        (Matrix.of ![![(0 : ℝ), 0, 0, 1, 0], ![0, 0, 1, 0, 0]]).submatrix id
          (Fin.cast (by omega))
      else 0
    Module.finrank ℝ (LinearMap.range (reductionLinearMap J 4 φ 3)) < 3 ^ 2 + 3 * 3 - 2 ∧
      ∀ v ∈ LinearMap.ker (reductionLinearMap J 4 φ 3),
        v.1 = 0 ∧ v.2 ⟨3, by simp⟩ = 0 := by
  intro J φ
  have hIcc23 : (Finset.univ : Finset (Finset.Icc 2 3)) = {⟨2, by simp⟩, ⟨3, by simp⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    have := Finset.mem_Icc.mp hx; omega
  have hIcc14 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hshift0 : ∀ {j : ℕ} (i : Fin 2) (k : ℕ),
      shiftCompMat (0 : Matrix (Fin 2) (Fin (j + 1)) ℝ) i k = 0 := fun i k ↦ by
    ext r c; simp [shiftCompMat_apply]
  have hφ2 : φ 2 = 0 := by simp [φ]
  have hφ3 : φ 3 = 0 := by simp [φ]
  have hre0 : ∀ {a b : ℕ} (h : a = b), reindexVec h 0 = 0 := fun _ ↦ by ext; simp
  -- Explicit kernel vector v0 = (0, Θ₂ = (U² - V², 4 U V), 0).
  let v0 : PolyCoeffSpace 3 :=
    (0, fun l ↦
      if h : l.val = 2 then
        fun i r ↦
          if i = 0 then (![(1 : ℝ), 0, -1]) (Fin.cast (by omega) r)
          else (![(0 : ℝ), 4, 0]) (Fin.cast (by omega) r)
      else 0)
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have h2 : v0.2 ⟨2, by simp⟩ 0 0 = 0 := by rw [h0]; rfl
    norm_num [v0] at h2
  have hv0_ker : v0 ∈ LinearMap.ker (reductionLinearMap J 4 φ 3) := by
    rw [LinearMap.mem_ker]
    ext ⟨k, hk⟩ r
    have hk_mem : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      have := Finset.mem_Icc.mp hk; omega
    rw [reductionLinearMap_apply]
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, hIcc23, hIcc14]
    rcases hk_mem with rfl | rfl | rfl | rfl | rfl
    · fin_cases r <;>
        simp [v0, J, φ, hφ2, hshift0, shiftCompMat_apply, diffMatU_apply, diffMatV_apply,
          mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
    · fin_cases r <;>
        simp [v0, J, φ, hφ3, hshift0, shiftCompMat_apply, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases r <;>
        simp [v0, J, φ, hshift0, mulVec, dotProduct]
    · fin_cases r <;>
        simp [v0, J, φ, hshift0, shiftCompMat_apply, diffMatU_apply, diffMatV_apply,
          mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_five]
      ring
    · fin_cases r <;>
        simp [v0, J, φ, hshift0, shiftCompMat_apply, mulVec, dotProduct, Fin.sum_univ_five]
  refine ⟨?_, ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker (reductionLinearMap J 4 φ 3)
    rw [finrank_polyCoeffSpace (m := 3) (by decide)] at hrn
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (reductionLinearMap J 4 φ 3)) :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mpr
        ⟨⟨v0, hv0_ker⟩, fun h ↦ hv0_ne (congrArg Subtype.val h)⟩
    omega
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hk6_simp : ∀ r : Fin 7,
        ∑ c : Fin 3,
          (shiftCompMat (φ 4) 0 2 c r * ((diffMatU 3)ᵀ.mulVec (v.2 ⟨3, by simp⟩ 0)) c +
            shiftCompMat (φ 4) 1 2 c r * ((diffMatV 3)ᵀ.mulVec (v.2 ⟨3, by simp⟩ 0)) c) = 0 := by
      intro r
      have h : reductionLinearMap J 4 φ 3 v ⟨6, by simp⟩ r = 0 := by rw [hv]; rfl
      rw [reductionLinearMap_apply] at h
      simp [hIcc23, hIcc14, -mulVec_mulVec, mulVec, dotProduct] at h
      rw [Finset.sum_add_distrib]
      simpa [mulVec, dotProduct, Matrix.transpose_apply, shiftCompMat_apply, diffMatU_apply,
        diffMatV_apply] using h
    have hd1 : v.2 ⟨3, by simp⟩ 0 1 = 0 := by
      have h := hk6_simp 2
      simp [φ, shiftCompMat_apply, diffMatU_apply, diffMatV_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five] at h
      linarith
    have hd2 : v.2 ⟨3, by simp⟩ 0 2 = 0 := by
      have h := hk6_simp 5
      simp [φ, shiftCompMat_apply, diffMatU_apply, diffMatV_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five, -mul_eq_zero] at h
      linarith
    have hd0 : v.2 ⟨3, by simp⟩ 0 0 = 0 := by
      have h := hk6_simp 3
      simp [φ, shiftCompMat_apply, diffMatU_apply, diffMatV_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five] at h
      linarith
    have hd3 : v.2 ⟨3, by simp⟩ 0 3 = 0 := by
      have h := hk6_simp 4
      simp [φ, shiftCompMat_apply, diffMatU_apply, diffMatV_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five] at h
      linarith
    have hθ3_0 : v.2 ⟨3, by simp⟩ 0 = 0 := by
      ext r; fin_cases r <;> simp [hd0, hd1, hd2, hd3]
    have hθ3_1 : v.2 ⟨3, by simp⟩ 1 = 0 := by
      ext r
      have h : reductionLinearMap J 4 φ 3 v ⟨3, by simp⟩ r = 0 := by rw [hv]; rfl
      rw [reductionLinearMap_apply] at h
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, hIcc23, hIcc14] at h
      simpa [hφ2, hφ3, hshift0, hθ3_0, hre0] using h
    have hv1 : v.1 = 0 := by
      have hk4 : ∀ r : Fin 5, ((φ 4)ᵀ.mulVec v.1) r = 0 := by
        intro r
        have h : reductionLinearMap J 4 φ 3 v ⟨4, by simp⟩ r = 0 := by rw [hv]; rfl
        rw [reductionLinearMap_apply] at h
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, hIcc23, hIcc14] at h
        simpa [hφ2, hφ3, hshift0] using h
      have hb : v.1 1 = 0 := by
        simpa [φ, mulVec, dotProduct, Fin.sum_univ_two] using hk4 2
      have ha : v.1 0 = 0 := by
        simpa [φ, mulVec, dotProduct, Fin.sum_univ_two] using hk4 3
      ext i; fin_cases i <;> simp [ha, hb]
    refine ⟨hv1, ?_⟩
    ext i r
    fin_cases i
    · simpa using congrFun hθ3_0 r
    · simpa using congrFun hθ3_1 r

/-! ### 2. Inverse Series Coefficients and Algebraic Remainder Decomposition -/

/-- Quadratic inverse series coefficient
$\Xi_2 = -\Gamma^{-1} \Theta_2 \mathcal{P}_2(\Gamma^{-1})$ (`\label{psinvH}`). -/
noncomputable def invCoeff2 (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (Θ₂ : Matrix (Fin 2) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  -(Γ⁻¹ * Θ₂ * linMonomialMat 2 Γ⁻¹)

theorem invCoeff2_def (Γ : Matrix (Fin 2) (Fin 2) ℝ) (Θ₂ : Matrix (Fin 2) (Fin 3) ℝ) :
    invCoeff2 Γ Θ₂ = -(Γ⁻¹ * Θ₂ * linMonomialMat 2 Γ⁻¹) := by rfl

@[simp] theorem invCoeff2_apply (Γ : Matrix (Fin 2) (Fin 2) ℝ) (Θ₂ : Matrix (Fin 2) (Fin 3) ℝ)
    (i : Fin 2) (j : Fin 3) :
    invCoeff2 Γ Θ₂ i j = -((Γ⁻¹ * Θ₂ * linMonomialMat 2 Γ⁻¹) i j) := by rfl

/-- Cubic inverse series coefficient
$\Xi_3 = -\Gamma^{-1}(\Theta_2 \mathcal{R}_2(\Gamma^{-1}, \Xi_2) +
\Theta_3 \mathcal{P}_3(\Gamma^{-1}))$ (`\label{psinvH}`). -/
noncomputable def invCoeff3 (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (Θ₂ : Matrix (Fin 2) (Fin 3) ℝ) (Θ₃ : Matrix (Fin 2) (Fin 4) ℝ) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  -(Γ⁻¹ * (Θ₂ * quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂) + Θ₃ * linMonomialMat 3 Γ⁻¹))

theorem invCoeff3_def (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (Θ₂ : Matrix (Fin 2) (Fin 3) ℝ) (Θ₃ : Matrix (Fin 2) (Fin 4) ℝ) :
    invCoeff3 Γ Θ₂ Θ₃ =
      -(Γ⁻¹ * (Θ₂ * quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂) + Θ₃ * linMonomialMat 3 Γ⁻¹)) := by rfl

@[simp] theorem invCoeff3_apply (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (Θ₂ : Matrix (Fin 2) (Fin 3) ℝ) (Θ₃ : Matrix (Fin 2) (Fin 4) ℝ)
    (i : Fin 2) (j : Fin 4) :
    invCoeff3 Γ Θ₂ Θ₃ i j =
      -((Γ⁻¹ * (Θ₂ * quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂) + Θ₃ * linMonomialMat 3 Γ⁻¹)) i j) := by
  rfl

/-- Matrix multiplication `x ↦ M *ᵥ x` bundled as a continuous linear map. -/
noncomputable def mulVecCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (Fin q → ℝ) →L[ℝ] (Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

@[simp] theorem mulVecCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) :
    mulVecCLM M x = M.mulVec x := by rfl

/-- Smoothness of the homogeneous polynomial map `Y ↦ M *ᵥ Λ_k(Y)`. -/
theorem contDiff_mulVec_monomialVec {p : ℕ} (k : ℕ)
    (M : Matrix (Fin p) (Fin (k + 1)) ℝ) :
    ContDiff ℝ ⊤ (fun Y : Fin 2 → ℝ ↦ M.mulVec (monomialVec k (Y 0) (Y 1))) :=
  (mulVecCLM M).contDiff.comp (contDiff_monomialVec k)

private lemma polyNonlinearPart_split_deg23 (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
    let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
    polyNonlinearPart m Θ X =
      Θ₂.mulVec (monomialVec 2 (X 0) (X 1)) +
        Θ₃.mulVec (monomialVec 3 (X 0) (X 1)) +
        ∑ k ∈ Finset.Icc 4 m, (Θ k).mulVec (monomialVec k (X 0) (X 1)) := by
  intro Θ₂ Θ₃
  rw [polyNonlinearPart_apply]
  by_cases hm2 : 2 ≤ m
  · by_cases hm3 : 3 ≤ m
    · have hIcc : Finset.Icc 2 m = insert 2 (insert 3 (Finset.Icc 4 m)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Θ₂, Θ₃, hm2, hm3, ↓reduceIte, add_assoc]
    · have hm_eq : m = 2 := by omega
      subst hm_eq; simp [Θ₂, Θ₃]
  · have h2m : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
    have h4m : Finset.Icc 4 m = ∅ := Finset.Icc_eq_empty (by omega)
    have hm3 : ¬ 3 ≤ m := by omega
    simp [Θ₂, Θ₃, hm2, hm3, h2m, h4m]

/-- Exact algebraic decomposition of $\mathcal{H}(Q(Y)) - Y$ for the cubic approximate inverse
$Q(Y) = \Gamma^{-1} Y + \Xi_2 \Lambda_2(Y) + \Xi_3 \Lambda_3(Y)$. -/
theorem polyCoordMap_approxInv_decomp {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (m : ℕ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (Y : Fin 2 → ℝ) :
    let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
    let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
    let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
      Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
    polyCoordMap Γ m Θ (Q Y) - Y =
      Θ₂.mulVec (monomialVec 2 (Q Y 0) (Q Y 1) -
        ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂)).mulVec (monomialVec 3 (Y 0) (Y 1)))) +
      Θ₃.mulVec (monomialVec 3 (Q Y 0) (Q Y 1) -
        (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))) +
      ∑ k ∈ Finset.Icc 4 m, (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1)) := by
  intro Θ₂ Θ₃ Q
  have hΓ_inv : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΓ)
  have hΓΞ₂ : Γ * invCoeff2 Γ Θ₂ = -(Θ₂ * linMonomialMat 2 Γ⁻¹) := by
    rw [invCoeff2_def, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΓ_inv,
      Matrix.one_mul]
  have hΓΞ₃ :
      Γ * invCoeff3 Γ Θ₂ Θ₃ =
        -(Θ₂ * quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂) + Θ₃ * linMonomialMat 3 Γ⁻¹) := by
    rw [invCoeff3_def, Matrix.mul_neg, ← Matrix.mul_assoc, hΓ_inv, Matrix.one_mul]
  rw [polyCoordMap_apply, polyNonlinearPart_split_deg23 m Θ (Q Y)]
  have hlin : Γ.mulVec (Q Y) - Y =
      -(Θ₂.mulVec ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂)).mulVec (monomialVec 3 (Y 0) (Y 1)))) -
      Θ₃.mulVec ((linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))) := by
    dsimp only [Q]
    rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      hΓ_inv, one_mulVec, hΓΞ₂, hΓΞ₃]
    simp only [neg_mulVec, add_mulVec, mulVec_add, mulVec_mulVec]
    abel
  rw [mulVec_sub, mulVec_sub]
  calc Γ.mulVec (Q Y) +
        (Θ₂.mulVec (monomialVec 2 (Q Y 0) (Q Y 1)) +
          Θ₃.mulVec (monomialVec 3 (Q Y 0) (Q Y 1)) +
          ∑ k ∈ Finset.Icc 4 m, (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1))) - Y
      = (Γ.mulVec (Q Y) - Y) +
          Θ₂.mulVec (monomialVec 2 (Q Y 0) (Q Y 1)) +
          Θ₃.mulVec (monomialVec 3 (Q Y 0) (Q Y 1)) +
          ∑ k ∈ Finset.Icc 4 m, (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1)) := by abel
    _ = _ := by rw [hlin]; abel

private lemma mulVec_isBigO_of_isBigO {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {f : (Fin 2 → ℝ) → (Fin q → ℝ)} {g : (Fin 2 → ℝ) → ℝ} (hf : f =O[𝓝 0] g) :
    (fun Y ↦ M.mulVec (f Y)) =O[𝓝 0] g :=
  ((mulVecCLM M).isBigO_comp _ _).trans hf

private lemma monomialVec_isBigO_pow (k : ℕ) :
    (fun Y : Fin 2 → ℝ ↦ monomialVec k (Y 0) (Y 1)) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ k := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun Y ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) k)]
  exact norm_monomialVec_le k Y

private lemma norm_pow_isBigO_of_le {a b : ℕ} (hab : b ≤ a) :
    (fun Y : Fin 2 → ℝ ↦ ‖Y‖ ^ a) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ b := by
  refine IsBigO.of_bound 1 ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun Y hY ↦ ?_⟩
  rw [dist_zero_right] at hY
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) a),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) b)]
  exact pow_le_pow_of_le_one (norm_nonneg Y) hY.le hab

/-- Substituting the cubic approximation
$Q(Y) = \Gamma^{-1} Y + \Xi_2 \Lambda_2(Y) + \Xi_3 \Lambda_3(Y)$ into $\mathcal{H}$ yields
$\mathcal{H}(Q(Y)) - Y = \mathcal{O}(\|Y\|^4)$ as $Y \to 0$. -/
theorem polyCoordMap_approxInv_isBigO {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (m : ℕ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
    let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
    let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
      Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
    (fun Y ↦ polyCoordMap Γ m Θ (Q Y) - Y) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 4 := by
  intro Θ₂ Θ₃ Q
  have hdecomp : (fun Y ↦ polyCoordMap Γ m Θ (Q Y) - Y) =
      fun Y ↦
        Θ₂.mulVec (monomialVec 2 (Q Y 0) (Q Y 1) -
          ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
            (quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂)).mulVec (monomialVec 3 (Y 0) (Y 1)))) +
        Θ₃.mulVec (monomialVec 3 (Q Y 0) (Q Y 1) -
          (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))) +
        ∑ k ∈ Finset.Icc 4 m, (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1)) :=
    funext fun Y ↦ polyCoordMap_approxInv_decomp hΓ m Θ Y
  rw [hdecomp]
  have hW3 : (fun Y : Fin 2 → ℝ ↦
      (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 3 :=
    mulVec_isBigO_of_isBigO _ (monomialVec_isBigO_pow 3)
  have hT1 := mulVec_isBigO_of_isBigO Θ₂
    (monomialVec_two_add_quad_isBigO Γ⁻¹ (invCoeff2 Γ Θ₂) hW3)
  have hW2 : (fun Y : Fin 2 → ℝ ↦
      (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 2 :=
    (mulVec_isBigO_of_isBigO _ (monomialVec_isBigO_pow 2)).add
      (hW3.trans (norm_pow_isBigO_of_le (by decide)))
  have hT2 : (fun Y ↦ Θ₃.mulVec (monomialVec 3 (Q Y 0) (Q Y 1) -
      (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1)))) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 4 := by
    convert mulVec_isBigO_of_isBigO Θ₃ (monomialVec_three_add_isBigO Γ⁻¹ hW2) using 2 with Y
    dsimp only [Q]; rw [add_assoc]
  have hQ_lin : Q =O[𝓝 0] fun Y : Fin 2 → ℝ ↦ ‖Y‖ := by
    have h1 : (fun Y : Fin 2 → ℝ ↦ Γ⁻¹.mulVec Y) =O[𝓝 0] fun Y ↦ ‖Y‖ :=
      IsBigO.of_bound ‖mulVecCLM Γ⁻¹‖ (Eventually.of_forall fun Y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg Y)]
        exact (mulVecCLM Γ⁻¹).le_opNorm Y)
    have h2 : (fun Y : Fin 2 → ℝ ↦
        (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1))) =O[𝓝 0] fun Y ↦ ‖Y‖ :=
      (mulVec_isBigO_of_isBigO _ (monomialVec_isBigO_pow 2)).trans
        (by simpa using norm_pow_isBigO_of_le (a := 2) (b := 1) (by decide))
    have h3 : (fun Y : Fin 2 → ℝ ↦
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))) =O[𝓝 0] fun Y ↦ ‖Y‖ :=
      hW3.trans (by simpa using norm_pow_isBigO_of_le (a := 3) (b := 1) (by decide))
    exact (h1.add h2).add h3
  have hT3 : (fun Y ↦ ∑ k ∈ Finset.Icc 4 m,
      (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1))) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 4 := by
    have hsum_eq : (fun Y ↦ ∑ k ∈ Finset.Icc 4 m, (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1))) =
        ∑ k ∈ Finset.Icc 4 m, fun Y ↦ (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1)) := by
      ext Y i; simp
    rw [hsum_eq]
    refine IsBigO.sum fun k hk ↦ ?_
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    refine mulVec_isBigO_of_isBigO (Θ k) ?_
    obtain ⟨C, hC⟩ := hQ_lin.bound
    have hpow : (fun Y ↦ monomialVec k (Q Y 0) (Q Y 1)) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ k := by
      refine IsBigO.of_bound ((max 0 C) ^ k) ?_
      filter_upwards [hC] with Y hY
      rw [Real.norm_of_nonneg (norm_nonneg Y)] at hY
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) k)]
      calc ‖monomialVec k (Q Y 0) (Q Y 1)‖
          ≤ ‖Q Y‖ ^ k := norm_monomialVec_le k (Q Y)
        _ ≤ (max 0 C * ‖Y‖) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _)
              (hY.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (norm_nonneg Y))) k
        _ = (max 0 C) ^ k * ‖Y‖ ^ k := mul_pow _ _ _
    exact hpow.trans (norm_pow_isBigO_of_le hk4)
  exact (hT1.add hT2).add hT3

/-! ### 3. Quantitative Matrix and Derivative Bounds -/

/-- Entrywise sup-norm operator bound `‖M *ᵥ x‖ ≤ q * B * ‖x‖`. -/
theorem norm_mulVec_le_of_abs_le {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B) (x : Fin q → ℝ) :
    ‖M.mulVec x‖ ≤ (q : ℝ) * B * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin q, M i j * x j|
      ≤ ∑ j : Fin q, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin q, B * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hM i j) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
          (abs_nonneg _) hB
    _ = (q : ℝ) * B * ‖x‖ := by simp [mul_assoc]

/-- Entrywise product bound `|(M * N) i k| ≤ q * BM * BN`. -/
theorem abs_matrix_mul_le {p q r : ℕ} {M : Matrix (Fin p) (Fin q) ℝ}
    {N : Matrix (Fin q) (Fin r) ℝ} {BM BN : ℝ} (hBM : 0 ≤ BM)
    (hM : ∀ i j, |M i j| ≤ BM) (hN : ∀ j k, |N j k| ≤ BN) (i : Fin p) (k : Fin r) :
    |(M * N) i k| ≤ (q : ℝ) * BM * BN := by
  rw [Matrix.mul_apply]
  calc |∑ j : Fin q, M i j * N j k|
      ≤ ∑ j : Fin q, |M i j * N j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin q, BM * BN := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hM i j) (hN j k) (abs_nonneg _) hBM
    _ = (q : ℝ) * BM * BN := by simp [mul_assoc]

/-- Entrywise bound on the inverse of a $2 \times 2$ matrix via Cramer's adjugate formula. -/
theorem abs_inv_fin_two_le {Γ : Matrix (Fin 2) (Fin 2) ℝ} {c₀ M_Γ : ℝ}
    (hc₀ : 0 < c₀) (hdet : c₀ ≤ |Γ.det|) (hM : ∀ i j, |Γ i j| ≤ M_Γ) (i j : Fin 2) :
    |Γ⁻¹ i j| ≤ M_Γ / c₀ := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_fin_two, abs_mul, abs_inv, ← div_eq_inv_mul]
  have hadj : |(Matrix.of ![![Γ 1 1, -Γ 0 1], ![-Γ 1 0, Γ 0 0]]) i j| ≤ M_Γ := by
    fin_cases i <;> fin_cases j <;> simp [hM]
  exact div_le_div₀ (by linarith [abs_nonneg (Γ 0 0), hM 0 0]) hadj hc₀ hdet

/-- Entrywise bound `|diffMatU k r c| ≤ k`. -/
theorem abs_diffMatU_le (k : ℕ) (r : Fin (k + 1)) (c : Fin k) :
    |diffMatU k r c| ≤ (k : ℝ) := by
  rw [diffMatU_apply]
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.sub_le k c.val
  · rw [abs_zero]; exact Nat.cast_nonneg k

/-- Entrywise bound `|diffMatV k r c| ≤ k`. -/
theorem abs_diffMatV_le (k : ℕ) (r : Fin (k + 1)) (c : Fin k) :
    |diffMatV k r c| ≤ (k : ℝ) := by
  rw [diffMatV_apply]
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast c.isLt
  · rw [abs_zero]; exact Nat.cast_nonneg k

/-- Operator norm bound `‖diffMatU k *ᵥ v‖ ≤ k * ‖v‖`. -/
theorem norm_diffMatU_mulVec_le (k : ℕ) (v : Fin k → ℝ) :
    ‖(diffMatU k).mulVec v‖ ≤ (k : ℝ) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  by_cases hr : r.val < k
  · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
    · simp only [diffMatU_apply, ↓reduceIte, abs_mul]
      rw [abs_of_nonneg (Nat.cast_nonneg (k - r.val))]
      exact mul_le_mul (by exact_mod_cast Nat.sub_le k r.val)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v ⟨r.val, hr⟩)
        (abs_nonneg _) (Nat.cast_nonneg k)
    · intro c _ hc
      have hne : r.val ≠ c.val := fun h ↦ hc (Fin.ext h.symm)
      simp [diffMatU_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hzero : ∑ c : Fin k, diffMatU k r c * v c = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        have hne : r.val ≠ c.val := fun h ↦ hr (h ▸ c.isLt)
        simp [diffMatU_apply, hne]
    rw [hzero, abs_zero]; positivity

/-- Operator norm bound `‖diffMatV k *ᵥ v‖ ≤ k * ‖v‖`. -/
theorem norm_diffMatV_mulVec_le (k : ℕ) (v : Fin k → ℝ) :
    ‖(diffMatV k).mulVec v‖ ≤ (k : ℝ) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  by_cases hr : 0 < r.val
  · have hlt : r.val - 1 < k := by omega
    rw [Finset.sum_eq_single ⟨r.val - 1, hlt⟩]
    · have heq : r.val = r.val - 1 + 1 := by omega
      simp only [diffMatV_apply]
      split_ifs
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (r.val - 1 + 1))]
      exact mul_le_mul (by exact_mod_cast (by omega : r.val - 1 + 1 ≤ k))
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v ⟨r.val - 1, hlt⟩)
        (abs_nonneg _) (Nat.cast_nonneg k)
    · intro c _ hc
      have hne : r.val ≠ c.val + 1 := fun h ↦ hc (Fin.ext (by dsimp only; omega))
      simp [diffMatV_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hzero : ∑ c : Fin k, diffMatV k r c * v c = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        have hne : r.val ≠ c.val + 1 := by omega
        simp [diffMatV_apply, hne]
    rw [hzero, abs_zero]; positivity

private lemma abs_pow_sub_pow_le (k : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hsplit]
    have hxpow : |x ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
    calc |(x - y) * x ^ k + y * (x ^ k - y ^ k)|
        ≤ |(x - y) * x ^ k| + |y * (x ^ k - y ^ k)| := abs_add_le _ _
      _ = |x - y| * |x ^ k| + |y| * |x ^ k - y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ |x - y| * 1 + 1 * ((k : ℝ) * |x - y|) :=
          add_le_add (mul_le_mul_of_nonneg_left hxpow (abs_nonneg _))
            (mul_le_mul hy ih (abs_nonneg _) zero_le_one)
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

/-- Lipschitz bound for `monomialVec k` on the closed unit ball `‖X‖ ≤ 1`. -/
theorem norm_monomialVec_sub_le (k : ℕ) {X₁ X₂ : Fin 2 → ℝ}
    (h₁ : ‖X₁‖ ≤ 1) (h₂ : ‖X₂‖ ≤ 1) :
    ‖monomialVec k (X₁ 0) (X₁ 1) - monomialVec k (X₂ 0) (X₂ 1)‖ ≤ (k : ℝ) * ‖X₁ - X₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Pi.sub_apply, monomialVec_apply, monomialVec_apply, Real.norm_eq_abs]
  have hx0 : |X₁ 0| ≤ 1 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm X₁ 0) h₁
  have hx1 : |X₁ 1| ≤ 1 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm X₁ 1) h₁
  have hy0 : |X₂ 0| ≤ 1 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm X₂ 0) h₂
  have hy1 : |X₂ 1| ≤ 1 := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm X₂ 1) h₂
  have hd0 : |X₁ 0 - X₂ 0| ≤ ‖X₁ - X₂‖ := by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (X₁ - X₂) 0
  have hd1 : |X₁ 1 - X₂ 1| ≤ ‖X₁ - X₂‖ := by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (X₁ - X₂) 1
  have hsplit : X₁ 0 ^ (k - r.val) * X₁ 1 ^ r.val - X₂ 0 ^ (k - r.val) * X₂ 1 ^ r.val =
      (X₁ 0 ^ (k - r.val) - X₂ 0 ^ (k - r.val)) * X₁ 1 ^ r.val +
        X₂ 0 ^ (k - r.val) * (X₁ 1 ^ r.val - X₂ 1 ^ r.val) := by ring
  rw [hsplit]
  have h1p : |X₁ 1 ^ r.val| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx1
  have h2p : |X₂ 0 ^ (k - r.val)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy0
  have hsum : ((k - r.val : ℕ) : ℝ) + (r.val : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)
  calc |(X₁ 0 ^ (k - r.val) - X₂ 0 ^ (k - r.val)) * X₁ 1 ^ r.val +
          X₂ 0 ^ (k - r.val) * (X₁ 1 ^ r.val - X₂ 1 ^ r.val)|
      ≤ |(X₁ 0 ^ (k - r.val) - X₂ 0 ^ (k - r.val)) * X₁ 1 ^ r.val| +
          |X₂ 0 ^ (k - r.val) * (X₁ 1 ^ r.val - X₂ 1 ^ r.val)| := abs_add_le _ _
    _ = |X₁ 0 ^ (k - r.val) - X₂ 0 ^ (k - r.val)| * |X₁ 1 ^ r.val| +
          |X₂ 0 ^ (k - r.val)| * |X₁ 1 ^ r.val - X₂ 1 ^ r.val| := by rw [abs_mul, abs_mul]
    _ ≤ ((k - r.val : ℕ) : ℝ) * |X₁ 0 - X₂ 0| * 1 + 1 * ((r.val : ℝ) * |X₁ 1 - X₂ 1|) :=
        add_le_add
          (mul_le_mul (abs_pow_sub_pow_le _ hx0 hy0) h1p (abs_nonneg _) (by positivity))
          (mul_le_mul h2p (abs_pow_sub_pow_le _ hx1 hy1) (abs_nonneg _) zero_le_one)
    _ ≤ ((k - r.val : ℕ) : ℝ) * ‖X₁ - X₂‖ + (r.val : ℝ) * ‖X₁ - X₂‖ := by
        rw [mul_one, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hd0 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg _))
    _ = (k : ℝ) * ‖X₁ - X₂‖ := by rw [← add_mul, hsum]

/-- Uniform operator-norm bound on `fderiv ℝ (polyNonlinearPart m Θ) X` for `‖X‖ ≤ 1`. -/
theorem norm_fderiv_polyNonlinearPart_le {m : ℕ} {M_Θ : ℝ} (hMΘ : 0 ≤ M_Θ)
    {Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    (hΘ : ∀ k ∈ Finset.Icc 2 m, ∀ i r, |Θ k i r| ≤ M_Θ) {X : Fin 2 → ℝ} (hX : ‖X‖ ≤ 1) :
    ‖fderiv ℝ (polyNonlinearPart m Θ) X‖ ≤
      (∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ))) * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [fderiv_polyNonlinearPart_apply, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_ico := Finset.mem_Ico.mp hk
  have hk1_mem : k + 1 ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmv : ‖monomialVec k (X 0) (X 1)‖ ≤ ‖X‖ :=
    (norm_monomialVec_le k X).trans
      (by simpa using pow_le_pow_of_le_one (norm_nonneg X) hX hk_ico.1)
  have hw0 : ‖w 0‖ ≤ ‖w‖ := norm_le_pi_norm w 0
  have hw1 : ‖w 1‖ ≤ ‖w‖ := norm_le_pi_norm w 1
  have hu : ‖w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1))‖ ≤
      (k + 1 : ℝ) * ‖X‖ * ‖w‖ := by
    rw [norm_smul]
    calc ‖w 0‖ * ‖(diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1))‖
        ≤ ‖w‖ * (((k + 1 : ℕ) : ℝ) * ‖monomialVec k (X 0) (X 1)‖) :=
          mul_le_mul hw0 (norm_diffMatU_mulVec_le (k + 1) _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖w‖ * ((k + 1 : ℝ) * ‖X‖) := by
          push_cast; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmv (by positivity)) (norm_nonneg _)
      _ = (k + 1 : ℝ) * ‖X‖ * ‖w‖ := by ring
  have hv : ‖w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))‖ ≤
      (k + 1 : ℝ) * ‖X‖ * ‖w‖ := by
    rw [norm_smul]
    calc ‖w 1‖ * ‖(diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))‖
        ≤ ‖w‖ * (((k + 1 : ℕ) : ℝ) * ‖monomialVec k (X 0) (X 1)‖) :=
          mul_le_mul hw1 (norm_diffMatV_mulVec_le (k + 1) _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖w‖ * ((k + 1 : ℝ) * ‖X‖) := by
          push_cast; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmv (by positivity)) (norm_nonneg _)
      _ = (k + 1 : ℝ) * ‖X‖ * ‖w‖ := by ring
  have hadd : ‖w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
        w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))‖ ≤
      2 * (k + 1 : ℝ) * ‖X‖ * ‖w‖ :=
    (norm_add_le _ _).trans (by linarith)
  have hcast : ((k + 1 + 1 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; ring
  calc ‖(Θ (k + 1)).mulVec
          (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
            w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1)))‖
      ≤ ((k + 1 + 1 : ℕ) : ℝ) * M_Θ *
          ‖w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
            w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))‖ :=
        norm_mulVec_le_of_abs_le hMΘ (hΘ (k + 1) hk1_mem) _
    _ = (k + 2 : ℝ) * M_Θ *
          ‖w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
            w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))‖ := by rw [hcast]
    _ ≤ (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ) * ‖X‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hadd (by positivity)
    _ = (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ)) * ‖X‖ * ‖w‖ := by ring

/-- Uniform Lipschitz bound on `fderiv ℝ (polyNonlinearPart m Θ)` on the unit ball `‖X‖ ≤ 1`. -/
theorem norm_fderiv_polyNonlinearPart_sub_le {m : ℕ} {M_Θ : ℝ} (hMΘ : 0 ≤ M_Θ)
    {Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    (hΘ : ∀ k ∈ Finset.Icc 2 m, ∀ i r, |Θ k i r| ≤ M_Θ)
    {X₁ X₂ : Fin 2 → ℝ} (h₁ : ‖X₁‖ ≤ 1) (h₂ : ‖X₂‖ ≤ 1) :
    ‖fderiv ℝ (polyNonlinearPart m Θ) X₁ - fderiv ℝ (polyNonlinearPart m Θ) X₂‖ ≤
      (∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ) * (k : ℝ))) * ‖X₁ - X₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [sub_apply, fderiv_polyNonlinearPart_apply,
    fderiv_polyNonlinearPart_apply, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_ico := Finset.mem_Ico.mp hk
  have hk1_mem : k + 1 ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  set Δ := monomialVec k (X₁ 0) (X₁ 1) - monomialVec k (X₂ 0) (X₂ 1)
  have hΔ : ‖Δ‖ ≤ (k : ℝ) * ‖X₁ - X₂‖ := norm_monomialVec_sub_le k h₁ h₂
  have hrew :
      (Θ (k + 1)).mulVec
          (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X₁ 0) (X₁ 1)) +
            w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X₁ 0) (X₁ 1))) -
        (Θ (k + 1)).mulVec
          (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X₂ 0) (X₂ 1)) +
            w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X₂ 0) (X₂ 1))) =
      (Θ (k + 1)).mulVec (w 0 • (diffMatU (k + 1)).mulVec Δ +
        w 1 • (diffMatV (k + 1)).mulVec Δ) := by
    rw [← mulVec_sub]; congr 1
    simp only [Δ, mulVec_sub, smul_sub]
    abel
  rw [hrew]
  have hw0 : ‖w 0‖ ≤ ‖w‖ := norm_le_pi_norm w 0
  have hw1 : ‖w 1‖ ≤ ‖w‖ := norm_le_pi_norm w 1
  have hu : ‖w 0 • (diffMatU (k + 1)).mulVec Δ‖ ≤ (k + 1 : ℝ) * (k : ℝ) * ‖X₁ - X₂‖ * ‖w‖ := by
    rw [norm_smul]
    calc ‖w 0‖ * ‖(diffMatU (k + 1)).mulVec Δ‖
        ≤ ‖w‖ * (((k + 1 : ℕ) : ℝ) * ‖Δ‖) :=
          mul_le_mul hw0 (norm_diffMatU_mulVec_le (k + 1) _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖w‖ * ((k + 1 : ℝ) * ((k : ℝ) * ‖X₁ - X₂‖)) := by
          push_cast; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΔ (by positivity)) (norm_nonneg _)
      _ = (k + 1 : ℝ) * (k : ℝ) * ‖X₁ - X₂‖ * ‖w‖ := by ring
  have hv : ‖w 1 • (diffMatV (k + 1)).mulVec Δ‖ ≤ (k + 1 : ℝ) * (k : ℝ) * ‖X₁ - X₂‖ * ‖w‖ := by
    rw [norm_smul]
    calc ‖w 1‖ * ‖(diffMatV (k + 1)).mulVec Δ‖
        ≤ ‖w‖ * (((k + 1 : ℕ) : ℝ) * ‖Δ‖) :=
          mul_le_mul hw1 (norm_diffMatV_mulVec_le (k + 1) _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖w‖ * ((k + 1 : ℝ) * ((k : ℝ) * ‖X₁ - X₂‖)) := by
          push_cast; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΔ (by positivity)) (norm_nonneg _)
      _ = (k + 1 : ℝ) * (k : ℝ) * ‖X₁ - X₂‖ * ‖w‖ := by ring
  have hadd : ‖w 0 • (diffMatU (k + 1)).mulVec Δ + w 1 • (diffMatV (k + 1)).mulVec Δ‖ ≤
      2 * (k + 1 : ℝ) * (k : ℝ) * ‖X₁ - X₂‖ * ‖w‖ :=
    (norm_add_le _ _).trans (by linarith)
  have hcast : ((k + 1 + 1 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; ring
  calc ‖(Θ (k + 1)).mulVec (w 0 • (diffMatU (k + 1)).mulVec Δ +
          w 1 • (diffMatV (k + 1)).mulVec Δ)‖
      ≤ ((k + 1 + 1 : ℕ) : ℝ) * M_Θ *
          ‖w 0 • (diffMatU (k + 1)).mulVec Δ + w 1 • (diffMatV (k + 1)).mulVec Δ‖ :=
        norm_mulVec_le_of_abs_le hMΘ (hΘ (k + 1) hk1_mem) _
    _ = (k + 2 : ℝ) * M_Θ *
          ‖w 0 • (diffMatU (k + 1)).mulVec Δ + w 1 • (diffMatV (k + 1)).mulVec Δ‖ := by rw [hcast]
    _ ≤ (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ) * (k : ℝ) * ‖X₁ - X₂‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hadd (by positivity)
    _ = (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ) * (k : ℝ)) * ‖X₁ - X₂‖ * ‖w‖ := by ring

private lemma abs_shiftRow_le (k : ℕ) {B : ℝ} (hB : 0 ≤ B) {a b : ℝ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (r : Fin (k + 1)) (c : Fin (k + 2)) :
    |(a • shiftUp k 1 + b • shiftDown k 1) r c| ≤ 2 * B := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shiftUp_apply, shiftDown_apply]
  have h1 : |a * (if c.val = r.val then (1 : ℝ) else 0)| ≤ B := by
    split_ifs <;> simp [ha, hB]
  have h2 : |b * (if c.val = 1 + r.val then (1 : ℝ) else 0)| ≤ B := by
    split_ifs <;> simp [hb, hB]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_linMonomialMat_two_le {A : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (r c : Fin 3) :
    |linMonomialMat 2 A r c| ≤ 16 * B ^ 2 := by
  have hdef : linMonomialMat 2 A =
      ((2 : ℕ) : ℝ)⁻¹ •
        (diffMatU 2 * linMonomialMat 1 A * (A 0 0 • shiftUp 1 1 + A 0 1 • shiftDown 1 1) +
          diffMatV 2 * linMonomialMat 1 A * (A 1 0 • shiftUp 1 1 + A 1 1 • shiftDown 1 1)) := rfl
  rw [hdef, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, linMonomialMat_one]
  have hU1 : ∀ i j, |(diffMatU 2 * A) i j| ≤ 4 * B := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatU_le 2) hA i j).trans_eq (by ring)
  have hV1 : ∀ i j, |(diffMatV 2 * A) i j| ≤ 4 * B := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatV_le 2) hA i j).trans_eq (by ring)
  have hU2 := abs_matrix_mul_le (by positivity) hU1
    (abs_shiftRow_le 1 hB (hA 0 0) (hA 0 1)) r c
  have hV2 := abs_matrix_mul_le (by positivity) hV1
    (abs_shiftRow_le 1 hB (hA 1 0) (hA 1 1)) r c
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum := (abs_add_le _ _).trans (add_le_add hU2 hV2)
  calc (((2 : ℕ) : ℝ)⁻¹) * |_|
      ≤ ((2 : ℝ)⁻¹) * ((2 : ℝ) * (4 * B) * (2 * B) + (2 : ℝ) * (4 * B) * (2 * B)) := by
        push_cast; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 16 * B ^ 2 := by ring

private lemma abs_linMonomialMat_three_le {A : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (r c : Fin 4) :
    |linMonomialMat 3 A r c| ≤ 576 * B ^ 3 := by
  have hdef : linMonomialMat 3 A =
      ((3 : ℕ) : ℝ)⁻¹ •
        (diffMatU 3 * linMonomialMat 2 A * (A 0 0 • shiftUp 2 1 + A 0 1 • shiftDown 2 1) +
          diffMatV 3 * linMonomialMat 2 A * (A 1 0 • shiftUp 2 1 + A 1 1 • shiftDown 2 1)) := rfl
  rw [hdef, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hP2 := abs_linMonomialMat_two_le hB hA
  have hU1 : ∀ i j, |(diffMatU 3 * linMonomialMat 2 A) i j| ≤ 144 * B ^ 2 := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatU_le 3) hP2 i j).trans_eq (by ring)
  have hV1 : ∀ i j, |(diffMatV 3 * linMonomialMat 2 A) i j| ≤ 144 * B ^ 2 := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatV_le 3) hP2 i j).trans_eq (by ring)
  have hU2 := abs_matrix_mul_le (by positivity) hU1
    (abs_shiftRow_le 2 hB (hA 0 0) (hA 0 1)) r c
  have hV2 := abs_matrix_mul_le (by positivity) hV1
    (abs_shiftRow_le 2 hB (hA 1 0) (hA 1 1)) r c
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum := (abs_add_le _ _).trans (add_le_add hU2 hV2)
  calc (((3 : ℕ) : ℝ)⁻¹) * |_|
      ≤ ((3 : ℝ)⁻¹) *
          ((3 : ℝ) * (144 * B ^ 2) * (2 * B) + (3 : ℝ) * (144 * B ^ 2) * (2 * B)) := by
        push_cast; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 576 * B ^ 3 := by ring

private lemma abs_quadCrossMat_le {A : Matrix (Fin 2) (Fin 2) ℝ} {B_mat : Matrix (Fin 2) (Fin 3) ℝ}
    {BA BB : ℝ} (hBA : 0 ≤ BA) (hBB : 0 ≤ BB)
    (hA : ∀ i j, |A i j| ≤ BA) (hB : ∀ i j, |B_mat i j| ≤ BB) (r : Fin 3) (c : Fin 4) :
    |quadCrossMat A B_mat r c| ≤ 48 * BA * BB := by
  rw [quadCrossMat_def, Matrix.add_apply]
  have hU1 : ∀ i j, |(diffMatU 2 * B_mat) i j| ≤ 4 * BB := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatU_le 2) hB i j).trans_eq (by ring)
  have hV1 : ∀ i j, |(diffMatV 2 * B_mat) i j| ≤ 4 * BB := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatV_le 2) hB i j).trans_eq (by ring)
  have hU2 := abs_matrix_mul_le (by positivity) hU1
    (abs_shiftRow_le 2 hBA (hA 0 0) (hA 0 1)) r c
  have hV2 := abs_matrix_mul_le (by positivity) hV1
    (abs_shiftRow_le 2 hBA (hA 1 0) (hA 1 1)) r c
  exact (abs_add_le _ _).trans ((add_le_add hU2 hV2).trans_eq (by ring))

/-- Entrywise bound on the quadratic inverse series coefficient matrix `invCoeff2 Γ Θ₂`. -/
theorem abs_invCoeff2_le {Γ : Matrix (Fin 2) (Fin 2) ℝ} {Θ₂ : Matrix (Fin 2) (Fin 3) ℝ}
    {B_inv M_Θ : ℝ} (hBi : 0 ≤ B_inv) (hMΘ : 0 ≤ M_Θ)
    (hΓi : ∀ i j, |Γ⁻¹ i j| ≤ B_inv) (hΘ₂ : ∀ i j, |Θ₂ i j| ≤ M_Θ) (i : Fin 2) (j : Fin 3) :
    |invCoeff2 Γ Θ₂ i j| ≤ 96 * B_inv ^ 3 * M_Θ := by
  rw [invCoeff2_def, Matrix.neg_apply, abs_neg]
  have h1 : ∀ a b, |(Γ⁻¹ * Θ₂) a b| ≤ 2 * B_inv * M_Θ := fun a b ↦
    (abs_matrix_mul_le hBi hΓi hΘ₂ a b).trans_eq (by ring)
  exact (abs_matrix_mul_le (by positivity) h1
    (abs_linMonomialMat_two_le hBi hΓi) i j).trans_eq (by ring)

/-- Entrywise bound on the cubic inverse series coefficient matrix `invCoeff3 Γ Θ₂ Θ₃`. -/
theorem abs_invCoeff3_le {Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {Θ₂ : Matrix (Fin 2) (Fin 3) ℝ} {Θ₃ : Matrix (Fin 2) (Fin 4) ℝ}
    {B_inv M_Θ : ℝ} (hBi : 0 ≤ B_inv) (hMΘ : 0 ≤ M_Θ)
    (hΓi : ∀ i j, |Γ⁻¹ i j| ≤ B_inv) (hΘ₂ : ∀ i j, |Θ₂ i j| ≤ M_Θ)
    (hΘ₃ : ∀ i j, |Θ₃ i j| ≤ M_Θ) (i : Fin 2) (j : Fin 4) :
    |invCoeff3 Γ Θ₂ Θ₃ i j| ≤
      2 * B_inv * (13824 * B_inv ^ 4 * M_Θ ^ 2 + 2304 * B_inv ^ 3 * M_Θ) := by
  rw [invCoeff3_def, Matrix.neg_apply, abs_neg]
  have hΞ₂ := abs_invCoeff2_le hBi hMΘ hΓi hΘ₂
  have hQ := abs_quadCrossMat_le hBi (by positivity) hΓi hΞ₂
  have hP3 := abs_linMonomialMat_three_le hBi hΓi
  have hsum : ∀ a b,
      |(Θ₂ * quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂) + Θ₃ * linMonomialMat 3 Γ⁻¹) a b| ≤
        13824 * B_inv ^ 4 * M_Θ ^ 2 + 2304 * B_inv ^ 3 * M_Θ := fun a b ↦ by
    rw [Matrix.add_apply]
    have ht1 := abs_matrix_mul_le hMΘ hΘ₂ hQ a b
    have ht2 := abs_matrix_mul_le hMΘ hΘ₃ hP3 a b
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  exact (abs_matrix_mul_le hBi hΓi hsum i j).trans_eq (by ring)

/-! ### 4. Small-Ball Uniqueness and Local Analytic Invertibility (`\label{psinvH}`) -/

/-- Uniqueness of small-norm right inverses of `polyCoordMap Γ m Θ`: if the nonlinear part
satisfies the contraction bound `‖Γ⁻¹.mulVec (G X₁ - G X₂)‖ ≤ (1 / 2) * ‖X₁ - X₂‖` on
`Metric.closedBall 0 R`, then any two right inverses taking values in `Metric.closedBall 0 R`
agree pointwise on `S`. -/
theorem eqOn_of_polyCoordMap_rightInv_small {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    {m : ℕ} {Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ} {R : ℝ}
    (hlip : ∀ X₁ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R,
      ∀ X₂ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R,
        ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖ ≤
          (1 / 2 : ℝ) * ‖X₁ - X₂‖)
    {S : Set (Fin 2 → ℝ)} {Hinv₁ Hinv₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (h1 : ∀ Y ∈ S, polyCoordMap Γ m Θ (Hinv₁ Y) = Y ∧ ‖Hinv₁ Y‖ ≤ R)
    (h2 : ∀ Y ∈ S, polyCoordMap Γ m Θ (Hinv₂ Y) = Y ∧ ‖Hinv₂ Y‖ ≤ R) :
    Set.EqOn Hinv₁ Hinv₂ S := by
  intro Y hY
  obtain ⟨hH1, hR1⟩ := h1 Y hY
  obtain ⟨hH2, hR2⟩ := h2 Y hY
  have hinvΓ : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ)
  have hdiff : Hinv₁ Y - Hinv₂ Y =
      -(Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv₁ Y) - polyNonlinearPart m Θ (Hinv₂ Y))) := by
    have hΓdiff : Γ.mulVec (Hinv₁ Y - Hinv₂ Y) =
        -(polyNonlinearPart m Θ (Hinv₁ Y) - polyNonlinearPart m Θ (Hinv₂ Y)) := by
      have heq : polyCoordMap Γ m Θ (Hinv₁ Y) - polyCoordMap Γ m Θ (Hinv₂ Y) = 0 := by
        rw [hH1, hH2, sub_self]
      rw [polyCoordMap_apply, polyCoordMap_apply] at heq
      rw [mulVec_sub]
      exact eq_neg_of_add_eq_zero_left (by convert heq using 1; abel)
    calc Hinv₁ Y - Hinv₂ Y
        = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (Hinv₁ Y - Hinv₂ Y) := (one_mulVec _).symm
      _ = (Γ⁻¹ * Γ).mulVec (Hinv₁ Y - Hinv₂ Y) := by rw [hinvΓ]
      _ = Γ⁻¹.mulVec (Γ.mulVec (Hinv₁ Y - Hinv₂ Y)) := (mulVec_mulVec _ _ _).symm
      _ = Γ⁻¹.mulVec (-(polyNonlinearPart m Θ (Hinv₁ Y) - polyNonlinearPart m Θ (Hinv₂ Y))) := by
          rw [hΓdiff]
      _ = -(Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv₁ Y) - polyNonlinearPart m Θ (Hinv₂ Y))) :=
          mulVec_neg _ _
  have hle : ‖Hinv₁ Y - Hinv₂ Y‖ ≤ (1 / 2 : ℝ) * ‖Hinv₁ Y - Hinv₂ Y‖ :=
    calc ‖Hinv₁ Y - Hinv₂ Y‖
        = ‖-(Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv₁ Y) - polyNonlinearPart m Θ (Hinv₂ Y)))‖ := by
          rw [hdiff]
      _ = ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv₁ Y) - polyNonlinearPart m Θ (Hinv₂ Y))‖ :=
          norm_neg _
      _ ≤ (1 / 2 : ℝ) * ‖Hinv₁ Y - Hinv₂ Y‖ :=
          hlip (Hinv₁ Y) (by simpa [Metric.mem_closedBall, dist_zero_right] using hR1)
            (Hinv₂ Y) (by simpa [Metric.mem_closedBall, dist_zero_right] using hR2)
  have h0 : ‖Hinv₁ Y - Hinv₂ Y‖ = 0 := by linarith [norm_nonneg (Hinv₁ Y - Hinv₂ Y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- An invertible $2 \times 2$ real matrix bundled as a continuous linear equivalence. -/
noncomputable def matrixToCLE {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0) :
    (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (Matrix.toLin'OfInv
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ))
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΓ))).toContinuousLinearEquiv

/-- Underlying continuous linear map of `matrixToCLE`. -/
theorem matrixToCLE_toCLM {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0) :
    (matrixToCLE hΓ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' Γ) := by
  ext x i
  simp [matrixToCLE, Matrix.toLin'OfInv]

/-- Any continuous local right-inverse `Hinv` of `polyCoordMap Γ m Θ` at the origin satisfies
the cubic expansion
$\mathcal{H}^{-1}(Y) = \Gamma^{-1} Y + \Xi_2 \Lambda_2(Y) + \Xi_3 \Lambda_3(Y) +
\mathcal{O}(\|Y\|^4)$ as $Y \to 0$. -/
theorem localInverse_expansion_isBigO {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (m : ℕ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hinv : ∀ᶠ Y in 𝓝 0, polyCoordMap Γ m Θ (Hinv Y) = Y)
    (h0 : Hinv 0 = 0) (hcont : ContinuousAt Hinv 0) :
    let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
    let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
    (fun Y ↦ Hinv Y -
      (Γ⁻¹.mulVec Y +
        (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1)))) =O[𝓝 0]
      fun Y ↦ ‖Y‖ ^ 4 := by
  intro Θ₂ Θ₃
  let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
    Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
      (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
  let M_Γ : ℝ := max (max |Γ 0 0| |Γ 0 1|) (max |Γ 1 0| |Γ 1 1|)
  let M_Θ : ℝ := ∑ k ∈ Finset.Icc 2 m, ∑ i : Fin 2, ∑ r : Fin (k + 1), |Θ k i r|
  have hc₀ : 0 < |Γ.det| := abs_pos.mpr hΓ
  have hMΓ : ∀ i j, |Γ i j| ≤ M_Γ := fun i j ↦ by
    dsimp only [M_Γ]; fin_cases i <;> fin_cases j <;> simp [le_max_iff]
  have hMΘ0 : 0 ≤ M_Θ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMΘ : ∀ k ∈ Finset.Icc 2 m, ∀ i r, |Θ k i r| ≤ M_Θ := fun k hk i r ↦
    calc |Θ k i r|
        ≤ ∑ r' : Fin (k + 1), |Θ k i r'| :=
          Finset.single_le_sum (f := fun r' ↦ |Θ k i r'|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ r)
      _ ≤ ∑ i' : Fin 2, ∑ r' : Fin (k + 1), |Θ k i' r'| :=
          Finset.single_le_sum (f := fun i' ↦ ∑ r' : Fin (k + 1), |Θ k i' r'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      _ ≤ M_Θ :=
          Finset.single_le_sum
            (f := fun k' ↦ ∑ i' : Fin 2, ∑ r' : Fin (k' + 1), |Θ k' i' r'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hk
  let B_inv : ℝ := M_Γ / |Γ.det|
  let K_inv : ℝ := 2 * B_inv + 1
  let C_G1 : ℝ := ∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ))
  let R_x : ℝ := min (1 / 2) (1 / (4 * K_inv * (C_G1 + 1)))
  have hKinv_pos : 0 < K_inv := by
    have : 0 ≤ B_inv := div_nonneg (le_trans (abs_nonneg (Γ 0 0)) (hMΓ 0 0)) hc₀.le
    dsimp only [K_inv]; linarith
  have hCG1_nn : 0 ≤ C_G1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hRx_pos : 0 < R_x := lt_min (by norm_num) (by positivity)
  have hRx_le1 : R_x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hlip : ∀ X₁ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
      ∀ X₂ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
        ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖ ≤
          (1 / 2 : ℝ) * ‖X₁ - X₂‖ := by
    intro X₁ hX₁ X₂ hX₂
    have hbd : ∀ X ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
        ‖fderiv ℝ (polyNonlinearPart m Θ) X‖ ≤ C_G1 * R_x := fun X hX ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hX
      exact (norm_fderiv_polyNonlinearPart_le hMΘ0 hMΘ (hX.trans hRx_le1)).trans
        (mul_le_mul_of_nonneg_left hX hCG1_nn)
    have hmvt : ‖polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂‖ ≤
        (C_G1 * R_x) * ‖X₁ - X₂‖ :=
      (convex_closedBall (0 : Fin 2 → ℝ) R_x).norm_image_sub_le_of_norm_fderiv_le
        (fun X _ ↦ (contDiff_polyNonlinearPart m Θ).differentiable (by simp) X) hbd hX₂ hX₁
    have hmul : ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖ ≤
        K_inv * ‖polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂‖ :=
      (norm_mulVec_le_of_abs_le (div_nonneg (le_trans (abs_nonneg _) (hMΓ 0 0)) hc₀.le)
        (abs_inv_fin_two_le hc₀ le_rfl hMΓ) _).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [K_inv]; push_cast; linarith) (norm_nonneg _))
    have hsmall : K_inv * (C_G1 * R_x) ≤ 1 / 2 := by
      have hR : R_x ≤ 1 / (4 * K_inv * (C_G1 + 1)) := min_le_right _ _
      calc K_inv * (C_G1 * R_x)
          ≤ K_inv * (C_G1 * (1 / (4 * K_inv * (C_G1 + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hCG1_nn) hKinv_pos.le
        _ = C_G1 / (4 * (C_G1 + 1)) := by field_simp [hKinv_pos.ne']
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖
        ≤ K_inv * ((C_G1 * R_x) * ‖X₁ - X₂‖) :=
          hmul.trans (mul_le_mul_of_nonneg_left hmvt hKinv_pos.le)
      _ = (K_inv * (C_G1 * R_x)) * ‖X₁ - X₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖X₁ - X₂‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hQ_cont : ContinuousAt Q 0 :=
    ((mulVecCLM Γ⁻¹).continuous.continuousAt.add
      (contDiff_mulVec_monomialVec 2 (invCoeff2 Γ Θ₂)).continuous.continuousAt).add
      (contDiff_mulVec_monomialVec 3 (invCoeff3 Γ Θ₂ Θ₃)).continuous.continuousAt
  have hQ0 : Q 0 = 0 := by
    simp [Q, monomialVec_zero_zero (k := 2) (by decide), monomialVec_zero_zero (k := 3) (by decide)]
  have hHinv_small : ∀ᶠ Y in 𝓝 0, Hinv Y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x :=
    (show Tendsto Hinv (𝓝 0) (𝓝 0) by simpa [h0] using hcont.tendsto).eventually
      (Metric.closedBall_mem_nhds 0 hRx_pos)
  have hQ_small : ∀ᶠ Y in 𝓝 0, Q Y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x :=
    (show Tendsto Q (𝓝 0) (𝓝 0) by simpa [hQ0] using hQ_cont.tendsto).eventually
      (Metric.closedBall_mem_nhds 0 hRx_pos)
  have hcomp_bound : (fun Y ↦ Hinv Y - Q Y) =O[𝓝 0] fun Y ↦ polyCoordMap Γ m Θ (Q Y) - Y := by
    refine IsBigO.of_bound (2 * K_inv) ?_
    filter_upwards [hHinv_small, hQ_small, hinv] with Y hHY hQY hYinv
    have hinvΓ : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ)
    have hdiff : Hinv Y - Q Y =
        Γ⁻¹.mulVec (Y - polyCoordMap Γ m Θ (Q Y)) -
          Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv Y) - polyNonlinearPart m Θ (Q Y)) := by
      have hΓd : Γ.mulVec (Hinv Y - Q Y) =
          (Y - polyCoordMap Γ m Θ (Q Y)) -
            (polyNonlinearPart m Θ (Hinv Y) - polyNonlinearPart m Θ (Q Y)) := by
        have hH : Γ.mulVec (Hinv Y) = Y - polyNonlinearPart m Θ (Hinv Y) := by
          have := hYinv; rw [polyCoordMap_apply] at this; exact eq_sub_of_add_eq this
        have hQeq : Γ.mulVec (Q Y) = polyCoordMap Γ m Θ (Q Y) - polyNonlinearPart m Θ (Q Y) := by
          rw [polyCoordMap_apply]; abel
        rw [mulVec_sub, hH, hQeq]; abel
      calc Hinv Y - Q Y
          = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (Hinv Y - Q Y) := (one_mulVec _).symm
        _ = (Γ⁻¹ * Γ).mulVec (Hinv Y - Q Y) := by rw [hinvΓ]
        _ = Γ⁻¹.mulVec (Γ.mulVec (Hinv Y - Q Y)) := (mulVec_mulVec _ _ _).symm
        _ = _ := by rw [hΓd, mulVec_sub]
    have h1 : ‖Γ⁻¹.mulVec (Y - polyCoordMap Γ m Θ (Q Y))‖ ≤
        K_inv * ‖polyCoordMap Γ m Θ (Q Y) - Y‖ :=
      calc ‖Γ⁻¹.mulVec (Y - polyCoordMap Γ m Θ (Q Y))‖
          ≤ K_inv * ‖Y - polyCoordMap Γ m Θ (Q Y)‖ :=
            (norm_mulVec_le_of_abs_le (div_nonneg (le_trans (abs_nonneg _) (hMΓ 0 0)) hc₀.le)
              (abs_inv_fin_two_le hc₀ le_rfl hMΓ) _).trans
              (mul_le_mul_of_nonneg_right (by dsimp only [K_inv]; push_cast; linarith)
                (norm_nonneg _))
        _ = K_inv * ‖polyCoordMap Γ m Θ (Q Y) - Y‖ := by rw [norm_sub_rev]
    have h2 := hlip (Hinv Y) hHY (Q Y) hQY
    have htri : ‖Hinv Y - Q Y‖ ≤
        K_inv * ‖polyCoordMap Γ m Θ (Q Y) - Y‖ + (1 / 2 : ℝ) * ‖Hinv Y - Q Y‖ :=
      calc ‖Hinv Y - Q Y‖
          = ‖Γ⁻¹.mulVec (Y - polyCoordMap Γ m Θ (Q Y)) -
              Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv Y) - polyNonlinearPart m Θ (Q Y))‖ := by
            rw [hdiff]
        _ ≤ ‖Γ⁻¹.mulVec (Y - polyCoordMap Γ m Θ (Q Y))‖ +
              ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv Y) - polyNonlinearPart m Θ (Q Y))‖ :=
            norm_sub_le _ _
        _ ≤ K_inv * ‖polyCoordMap Γ m Θ (Q Y) - Y‖ + (1 / 2 : ℝ) * ‖Hinv Y - Q Y‖ :=
            add_le_add h1 h2
    linarith
  exact hcomp_bound.trans (polyCoordMap_approxInv_isBigO hΓ m Θ)

/-- Theorem `\ref{psinvH}`: if $\det \Gamma \neq 0$, then the polynomial coordinate
transformation $\mathcal{H}(X) = \Gamma X + \mathcal{G}(X)$ is locally invertible around the
origin, its local inverse admits a convergent power series representation on an open ball
$B(0, r)$ contained in the target, and its cubic expansion is
$\mathcal{H}^{-1}(Y) = \Gamma^{-1} Y + \Xi_2 \Lambda_2(Y) + \Xi_3 \Lambda_3(Y) +
\mathcal{O}(\|Y\|^4)$ as $Y \to 0$. -/
theorem theorem_psinvH {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (m : ℕ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    ∃ (e : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)) (r : ℝ)
      (p : FormalMultilinearSeries ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)),
      0 < r ∧
      0 ∈ e.source ∧ 0 ∈ e.target ∧ e 0 = 0 ∧ e.symm 0 = 0 ∧
      (∀ X ∈ e.source, e X = polyCoordMap Γ m Θ X) ∧
      Metric.ball 0 r ⊆ e.target ∧
      HasFPowerSeriesOnBall e.symm p 0 (ENNReal.ofReal r) ∧
      let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
      let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
      (fun Y ↦ e.symm Y -
        (Γ⁻¹.mulVec Y +
          (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1)))) =O[𝓝 0]
        fun Y ↦ ‖Y‖ ^ 4 := by
  have hL : fderiv ℝ (polyCoordMap Γ m Θ) 0 =
      (matrixToCLE hΓ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := by
    rw [matrixToCLE_toCLM hΓ, fderiv_polyCoordMap_zero]
  obtain ⟨e, he_coe, h0s, _, _, he_ana_symm⟩ :=
    (analyticAt_polyCoordMap Γ m Θ 0).exists_openPartialHomeomorph hL Filter.univ_mem
  have he0 : e 0 = 0 := by rw [he_coe]; exact polyCoordMap_zero Γ m Θ
  have h0t : 0 ∈ e.target := he0 ▸ e.map_source h0s
  have hsymm0 : e.symm 0 = 0 := by simpa [he0] using e.left_inv h0s
  obtain ⟨p, r₀, hr₀⟩ := he_ana_symm 0 h0t
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0t
  obtain ⟨r₁, _, hr₁_pos_enn, hr₁_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr₀.r_pos
  have hr₁_pos : 0 < r₁ := ENNReal.ofReal_pos.mp hr₁_pos_enn
  let r : ℝ := min δ r₁
  have hr_pos : 0 < r := lt_min hδ_pos hr₁_pos
  have hr_sub : Metric.ball 0 r ⊆ e.target :=
    (Metric.ball_subset_ball (min_le_left δ r₁)).trans hδ_sub
  have hr_ps : HasFPowerSeriesOnBall e.symm p 0 (ENNReal.ofReal r) :=
    hr₀.mono (ENNReal.ofReal_pos.mpr hr_pos)
      ((ENNReal.ofReal_le_ofReal (min_le_right δ r₁)).trans hr₁_lt.le)
  have hev_inv : ∀ᶠ Y in 𝓝 0, polyCoordMap Γ m Θ (e.symm Y) = Y := by
    filter_upwards [e.open_target.mem_nhds h0t] with Y hY
    rw [← he_coe]; exact e.right_inv hY
  have hexp := localInverse_expansion_isBigO hΓ m Θ hev_inv hsymm0 (he_ana_symm 0 h0t).continuousAt
  refine ⟨e, r, p, hr_pos, h0s, h0t, he0, hsymm0, fun X _ ↦ by rw [he_coe], hr_sub, hr_ps, hexp⟩

end Papers.arxiv_2504_00268
