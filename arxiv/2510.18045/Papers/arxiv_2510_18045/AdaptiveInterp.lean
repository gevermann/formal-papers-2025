module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Anahita Riahi, "Image
   reconstruction from structured subsampled 2D Fourier data", arXiv:2510.18045,
   https://arxiv.org/abs/2510.18045, DOI: https://doi.org/10.1007/s00041-025-10230-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18045.CenteredDFT
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# GRAPPA and SPIRiT Locally Adaptive Fourier Interpolation

Formalization of Section 2.5 (`\label{ssec:inter}`, lines 584–674 of
`IncompleteFourier_revision.tex`, `arXiv:2510.18045`): GRAPPA finite pattern sets and calibration
least-squares minimizer existence (`\ref{grappa1}`), SPIRiT Kronecker masking, vectorized
objective (`\ref{spiritopt}`), repaired normal equation (`L661` factor `2` counterexample), and
spectral fixed-point convergence (`L665–670`).
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius Kronecker

namespace Papers.arxiv_2510_18045

section GrappaAndSpirit

private lemma vec_apply {N M : ℕ} {α : Type*} (A : Matrix (Fin N) (Fin M) α)
    (ij : Fin M × Fin N) : A.vec ij = A ij.2 ij.1 := rfl

/-- Finiteness of the set of occurring GRAPPA local neighborhood patterns `P(ν)` (L617). -/
theorem finite_range_grappaPattern (S : Finset ℤ) (M p₁ p₂ : ℕ) :
    (Set.range fun ν : ℤ × ℤ ↦ grappaPattern S M p₁ p₂ ν).Finite := by
  refine ((grappaWindow p₁ p₂).powerset.finite_toSet).subset ?_
  rintro _ ⟨ν, rfl⟩; dsimp only; rw [Finset.mem_coe, Finset.mem_powerset, grappaPattern_def]
  exact Finset.filter_subset _ _

/-- Existence of a global minimizer for the GRAPPA calibration least-squares problem
(`\ref{grappa1}`). -/
theorem exists_min_grappaCalibError {N M : ℕ} [NeZero N] [NeZero M] (L : ℕ)
    (P : Finset (ℤ × ℤ)) (Ahat : Matrix (Fin N) (Fin M) ℂ) :
    ∃ g : ℤ × ℤ → ℂ, IsMinOn (grappaCalibError L P Ahat) Set.univ g := by
  let S_c : Finset (ℤ × ℤ) := (centeredIdx L ×ˢ centeredIdx M).filter fun ν ↦
    (∀ j ∈ P, ν.1 + j.1 ∈ centeredIdx L ∧ ν.2 + j.2 ∈ centeredIdx M) ∧
    ν.1 ∈ centeredIdx N ∧ ν.2 ∈ centeredIdx M
  let E := EuclideanSpace ℂ S_c
  let y : E := WithLp.toLp 2 fun ν : S_c ↦ Ahat (uncenterIdx N ν.1.1) (uncenterIdx M ν.1.2)
  let term : S_c → P → ℂ := fun ν j ↦
    if ν.1.1 + j.1.1 ∈ centeredIdx N ∧ ν.1.2 + j.1.2 ∈ centeredIdx M then
      Ahat (uncenterIdx N (ν.1.1 + j.1.1)) (uncenterIdx M (ν.1.2 + j.1.2))
    else 0
  let T₀ : (P → ℂ) →ₗ[ℂ] (S_c → ℂ) :=
    { toFun := fun c ν ↦ ∑ j ∈ P.attach, c j * term ν j
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  let T : (P → ℂ) →ₗ[ℂ] E := (WithLp.linearEquiv 2 ℂ (S_c → ℂ)).symm.toLinearMap.comp T₀
  let U : Submodule ℂ E := LinearMap.range T
  obtain ⟨c₀, hc₀⟩ := LinearMap.mem_range.mp (U.starProjection_apply_mem y)
  let g₀ : ℤ × ℤ → ℂ := fun j ↦ if hj : j ∈ P then c₀ ⟨j, hj⟩ else 0
  have hval (g : ℤ × ℤ → ℂ) : grappaCalibError L P Ahat g = ‖y - T (fun j : P ↦ g j.1)‖ ^ 2 := by
    rw [grappaCalibError_def, EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort S_c]
    refine Finset.sum_congr rfl fun ν _ ↦ congrArg (‖·‖ ^ 2) ?_
    rw [grappaInterp_def, ← Finset.sum_attach (s := P)]
    change Ahat (uncenterIdx N ν.1.1) (uncenterIdx M ν.1.2) - _ =
      y.ofLp ν - ∑ j ∈ P.attach, g j.1 * term ν j
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [term]; split_ifs <;> simp
  refine ⟨g₀, isMinOn_univ_iff.mpr fun g ↦ ?_⟩
  have hg₀T : T (fun j : P ↦ g₀ j.1) = U.starProjection y := by
    rw [← hc₀]; congr 1; ext ⟨j, hj⟩; simp [g₀, hj]
  rw [hval g₀, hval g, hg₀T, show y - T (fun j : P ↦ g j.1) =
      (y - U.starProjection y) + (U.starProjection y - T (fun j : P ↦ g j.1)) by abel,
    norm_add_sq (𝕜 := ℂ), Submodule.starProjection_inner_eq_zero y _
      (U.sub_mem (U.starProjection_apply_mem y) (LinearMap.mem_range_self T _))]
  simp

/-- Kronecker decomposition of the vectorized SPIRiT sampling projection `I_M ⊗ diag(p^(S))`. -/
theorem kronecker_diagonal_rowMaskVec_eq {N M : ℕ} (S : Finset ℤ) :
    (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Matrix.diagonal (fun i : Fin N ↦ (rowMaskVec S i : ℂ)) =
      Matrix.diagonal (ofRealMatrix (rowMaskMatrix S)).vec := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
    simp [Matrix.kroneckerMap_apply, hj, hi, ofRealMatrix_apply, rowMaskMatrix_apply]

/-- Vectorized form of `spiritObjective` (L656--657). -/
theorem spiritObjective_eq_vec {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (Ahat Xhat : Matrix (Fin N) (Fin M) ℂ) :
    spiritObjective lam P G Ahat Xhat =
      (∑ idx : Fin M × Fin N,
        ‖(Matrix.diagonal (ofRealMatrix P).vec *ᵥ (Xhat.vec - Ahat.vec)) idx‖ ^ 2) +
        lam * ∑ idx : Fin M × Fin N, ‖((G - 1) *ᵥ Xhat.vec) idx‖ ^ 2 := by
  rw [spiritObjective_def]; congr 1; symm; rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mulVec_diagonal, Pi.sub_apply]

private lemma inner_toEuclideanCLM_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A x) y =
      inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) Aᴴ y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.star_mulVec,
    dotProduct_comm y.ofLp, ← Matrix.dotProduct_mulVec, dotProduct_comm (star x.ofLp)]

private lemma inner_toEuclideanCLM_right_herm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x y : EuclideanSpace ℂ ι) :
    inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A y) =
      inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A x) y := by
  rw [inner_toEuclideanCLM_left, hA.eq]

private lemma spirit_binary_diag_herm_idem {N M : ℕ} {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : ∀ i j, P i j = 0 ∨ P i j = 1) :
    let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := Matrix.diagonal (ofRealMatrix P).vec
    D.IsHermitian ∧ D * D = D := by
  intro D; refine ⟨Matrix.isHermitian_diagonal_iff.mpr fun ⟨j, i⟩ ↦ by simp [IsSelfAdjoint], ?_⟩
  dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext ⟨j, i⟩
  rcases hP i j with h | h <;> simp [h]

private lemma spirit_quadratic_expand {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (a x h : Fin M × Fin N → ℂ) :
    let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := Matrix.diagonal (ofRealMatrix P).vec
    let H := D + (lam : ℂ) • ((G - 1)ᴴ * (G - 1))
    let q : (Fin M × Fin N → ℂ) → ℝ := fun v ↦
      (∑ idx, ‖(D *ᵥ (v - a)) idx‖ ^ 2) + lam * ∑ idx, ‖((G - 1) *ᵥ v) idx‖ ^ 2
    q (x + h) = q x + 2 * (inner ℂ (WithLp.toLp 2 (H *ᵥ x - D *ᵥ a)) (WithLp.toLp 2 h)).re +
      ((∑ idx, ‖(D *ᵥ h) idx‖ ^ 2) + lam * ∑ idx, ‖((G - 1) *ᵥ h) idx‖ ^ 2) := by
  intro D H q; obtain ⟨hDh, hD2⟩ := spirit_binary_diag_herm_idem hP
  have hid (A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (u v : Fin M × Fin N → ℂ) :
      (∑ idx, ‖(A *ᵥ (u + v)) idx‖ ^ 2) = (∑ idx, ‖(A *ᵥ u) idx‖ ^ 2) +
        2 * (inner ℂ (WithLp.toLp 2 ((Aᴴ * A) *ᵥ u)) (WithLp.toLp 2 v)).re +
        (∑ idx, ‖(A *ᵥ v) idx‖ ^ 2) := by
    have hsq (w : Fin M × Fin N → ℂ) : (∑ idx, ‖w idx‖ ^ 2) = ‖WithLp.toLp 2 w‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w)).symm
    rw [hsq, hsq, hsq, Matrix.mulVec_add, show WithLp.toLp 2 (A *ᵥ u + A *ᵥ v) =
      WithLp.toLp 2 (A *ᵥ u) + WithLp.toLp 2 (A *ᵥ v) by rfl, norm_add_sq (𝕜 := ℂ)]
    congr 2; congr 1
    have hh := (inner_toEuclideanCLM_left Aᴴ (WithLp.toLp 2 (A *ᵥ u)) (WithLp.toLp 2 v)).symm
    rw [Matrix.conjTranspose_conjTranspose] at hh
    rw [← show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N) A (WithLp.toLp 2 v) =
        WithLp.toLp 2 (A *ᵥ v) from rfl,
      ← show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N) Aᴴ (WithLp.toLp 2 (A *ᵥ u)) =
        WithLp.toLp 2 ((Aᴴ * A) *ᵥ u) from by ext; simp [Matrix.mulVec_mulVec], ← hh]; rfl
  dsimp only [q]
  rw [show x + h - a = (x - a) + h by abel, hid D (x - a) h, hid (G - 1) x h]
  have hin : (inner ℂ (WithLp.toLp 2 ((Dᴴ * D) *ᵥ (x - a))) (WithLp.toLp 2 h)).re +
      lam * (inner ℂ (WithLp.toLp 2 (((G - 1)ᴴ * (G - 1)) *ᵥ x)) (WithLp.toLp 2 h)).re =
      (inner ℂ (WithLp.toLp 2 (H *ᵥ x - D *ᵥ a)) (WithLp.toLp 2 h)).re := by
    rw [show Dᴴ * D = D by rw [hDh.eq, hD2], Matrix.mulVec_sub,
      show lam * (inner ℂ (WithLp.toLp 2 (((G - 1)ᴴ * (G - 1)) *ᵥ x)) (WithLp.toLp 2 h)).re =
        (inner ℂ ((lam : ℂ) • WithLp.toLp 2 (((G - 1)ᴴ * (G - 1)) *ᵥ x))
          (WithLp.toLp 2 h)).re by
            rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re]; simp,
      ← Complex.add_re, ← inner_add_left]
    congr 2; ext idx; simp [H, Matrix.add_mulVec, Matrix.smul_mulVec]; ring
  linarith [hin]

/-- Exact SPIRiT normal equation equivalence for binary mask `P` and `0 ≤ lam` (repairing L661's
spurious factor `2`). -/
theorem isMinOn_spiritObjective_iff_normalEq {N M : ℕ} {lam : ℝ} {P : Matrix (Fin N) (Fin M) ℝ}
    (hlam : 0 ≤ lam) (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (Ahat Xhat : Matrix (Fin N) (Fin M) ℂ) :
    IsMinOn (spiritObjective lam P G Ahat) Set.univ Xhat ↔
      (Matrix.diagonal (ofRealMatrix P).vec + (lam : ℂ) • ((G - 1)ᴴ * (G - 1))) *ᵥ Xhat.vec =
        Matrix.diagonal (ofRealMatrix P).vec *ᵥ Ahat.vec := by
  let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := Matrix.diagonal (ofRealMatrix P).vec
  let H := D + (lam : ℂ) • ((G - 1)ᴴ * (G - 1))
  let unvec : (Fin M × Fin N → ℂ) → Matrix (Fin N) (Fin M) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ v (j, i)
  have hunvec : ∀ v, (unvec v).vec = v := fun v ↦ by ext ⟨j, i⟩; rfl
  rw [isMinOn_univ_iff]; constructor
  · intro hmin; by_contra hne
    let r : Fin M × Fin N → ℂ := H *ᵥ Xhat.vec - D *ᵥ Ahat.vec
    have hr0 : 0 < ‖WithLp.toLp 2 r‖ ^ 2 :=
      sq_pos_iff.mpr <| norm_ne_zero_iff.mpr fun h ↦ hne (sub_eq_zero.mp (congrArg WithLp.ofLp h))
    let Q := (∑ idx, ‖(D *ᵥ r) idx‖ ^ 2) + lam * ∑ idx, ‖((G - 1) *ᵥ r) idx‖ ^ 2
    have hQnn : 0 ≤ Q := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    let t : ℝ := ‖WithLp.toLp 2 r‖ ^ 2 / (Q + 1); have htpos : 0 < t := div_pos hr0 (by linarith)
    have hstep := hmin (unvec (Xhat.vec - (t : ℂ) • r))
    rw [spiritObjective_eq_vec, spiritObjective_eq_vec, hunvec] at hstep
    have hexp := spirit_quadratic_expand lam P hP G Ahat.vec Xhat.vec (-(t : ℂ) • r)
    dsimp only at hexp
    rw [show Xhat.vec + -(t : ℂ) • r = Xhat.vec - (t : ℂ) • r by rw [neg_smul, ← sub_eq_add_neg],
      show (inner ℂ (WithLp.toLp 2 r) (WithLp.toLp 2 (-(t : ℂ) • r))).re =
          -t * ‖WithLp.toLp 2 r‖ ^ 2 by
        rw [show WithLp.toLp 2 (-(t : ℂ) • r) = -((t : ℂ) • WithLp.toLp 2 r) by ext; simp,
          inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [pow_two]] at hexp
    have hsc (M0 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
        (∑ idx, ‖(M0 *ᵥ (-(t : ℂ) • r)) idx‖ ^ 2) = t ^ 2 * ∑ idx, ‖(M0 *ᵥ r) idx‖ ^ 2 := by
      rw [Matrix.mulVec_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp [Pi.smul_apply, Complex.norm_real, Real.norm_of_nonneg htpos.le, mul_pow]
    rw [show (∑ idx, ‖(D *ᵥ (-(t : ℂ) • r)) idx‖ ^ 2) +
        lam * ∑ idx, ‖((G - 1) *ᵥ (-(t : ℂ) • r)) idx‖ ^ 2 = t ^ 2 * Q by
      rw [hsc D, hsc (G - 1)]; dsimp [Q]; ring] at hexp
    have h1 : t * Q < ‖WithLp.toLp 2 r‖ ^ 2 := by
      rw [show t = ‖WithLp.toLp 2 r‖ ^ 2 / (Q + 1) by rfl, div_mul_eq_mul_div,
        div_lt_iff₀ (by linarith)]; nlinarith [hr0]
    nlinarith [hstep, hexp, htpos]
  · intro heq Y
    have hexp := spirit_quadratic_expand lam P hP G Ahat.vec Xhat.vec (Y.vec - Xhat.vec)
    dsimp only at hexp
    rw [heq, sub_self, show (WithLp.toLp 2 (0 : Fin M × Fin N → ℂ)) = 0 by rfl, inner_zero_left,
      Complex.zero_re, mul_zero, add_zero] at hexp
    rw [spiritObjective_eq_vec, spiritObjective_eq_vec,
      show Y.vec = Xhat.vec + (Y.vec - Xhat.vec) by abel, hexp]
    exact le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Counterexample refuting L661's extra factor `2` on the RHS of the SPIRiT normal equation. -/
theorem spirit_normalEq_factor_two_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 0
    let Ahat : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := Matrix.diagonal (ofRealMatrix P).vec
    let H := D + (0 : ℂ) • ((G - 1)ᴴ * (G - 1))
    IsMinOn (spiritObjective 0 P G Ahat) Set.univ Ahat ∧
      H *ᵥ Ahat.vec = D *ᵥ Ahat.vec ∧ H *ᵥ Ahat.vec ≠ (2 : ℂ) • (D *ᵥ Ahat.vec) := by
  intro P G Ahat D H
  have hP : ∀ i j : Fin 1, P i j = 0 ∨ P i j = 1 := fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]; right; simp [P]
  have heq : H *ᵥ Ahat.vec = D *ᵥ Ahat.vec := by simp [H]
  refine ⟨(isMinOn_spiritObjective_iff_normalEq le_rfl hP G Ahat Ahat).mpr heq, heq, fun h2 ↦ ?_⟩
  have h0 := congrArg (fun v : Fin 1 × Fin 1 → ℂ ↦ v (0, 0)) (heq.symm.trans h2)
  simp [D, Matrix.mulVec_diagonal, P, Ahat] at h0

/-- Fixed-point iteration sequence for solving the SPIRiT normal equation (L665--669). -/
noncomputable def spiritFixedPointSeq {N M : ℕ} (μ lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (n : ℕ) : Matrix (Fin N) (Fin M) ℂ :=
  let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := Matrix.diagonal (ofRealMatrix P).vec
  let step : Matrix (Fin N) (Fin M) ℂ → Matrix (Fin N) (Fin M) ℂ := fun X ↦
    let v := X.vec - (μ : ℂ) •
      (D *ᵥ (X.vec - Ahat.vec) + (lam : ℂ) • (((G - 1)ᴴ * (G - 1)) *ᵥ X.vec))
    Matrix.of fun i j ↦ v (j, i)
  step^[n] X₀

/-- Definitional expansion of `spiritFixedPointSeq`. -/
theorem spiritFixedPointSeq_def {N M : ℕ} (μ lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (n : ℕ) :
    spiritFixedPointSeq μ lam P G Ahat X₀ n =
      let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := Matrix.diagonal (ofRealMatrix P).vec
      let step : Matrix (Fin N) (Fin M) ℂ → Matrix (Fin N) (Fin M) ℂ := fun X ↦
        let v := X.vec - (μ : ℂ) •
          (D *ᵥ (X.vec - Ahat.vec) + (lam : ℂ) • (((G - 1)ᴴ * (G - 1)) *ᵥ X.vec))
        Matrix.of fun i j ↦ v (j, i)
      step^[n] X₀ := (rfl)

/-- Spectral convergence of the SPIRiT fixed-point iteration to a global minimizer whenever
`0 < μ` and `μ * ‖H‖_op < 2` (using `Matrix.IsHermitian.eigenvectorBasis`). -/
theorem spiritFixedPointSeq_tendsto_minimizer_of_mul_lt_two {N M : ℕ} {μ lam : ℝ}
    {P : Matrix (Fin N) (Fin M) ℝ} (hlam : 0 ≤ lam) (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ)
    (hμ0 : 0 < μ)
    (hμ2 : μ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N)
      (Matrix.diagonal (ofRealMatrix P).vec + (lam : ℂ) • ((G - 1)ᴴ * (G - 1)))‖ < 2) :
    ∃ X_star : Matrix (Fin N) (Fin M) ℂ,
      IsMinOn (spiritObjective lam P G Ahat) Set.univ X_star ∧
      Filter.Tendsto (fun n ↦ spiritFixedPointSeq μ lam P G Ahat X₀ n)
        Filter.atTop (nhds X_star) ∧
      ∀ i j, Filter.Tendsto (fun n ↦ spiritFixedPointSeq μ lam P G Ahat X₀ n i j)
        Filter.atTop (nhds (X_star i j)) := by
  let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := Matrix.diagonal (ofRealMatrix P).vec
  let H : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := D + (lam : ℂ) • ((G - 1)ᴴ * (G - 1))
  obtain ⟨hDh, hD2⟩ := spirit_binary_diag_herm_idem hP
  have hHh : H.IsHermitian :=
    hDh.add ((Matrix.isHermitian_conjTranspose_mul_self (G - 1)).smul (by simp [IsSelfAdjoint]))
  let B := hHh.eigenvectorBasis; let E := EuclideanSpace ℂ (Fin M × Fin N)
  let toCLM : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ → (E →L[ℂ] E) :=
    fun M0 ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N) M0
  have hCLM_eig (k : Fin M × Fin N) : toCLM H (B k) = ((hHh.eigenvalues k : ℝ) : ℂ) • B k := by
    ext idx; dsimp only [toCLM, B]
    rw [Matrix.ofLp_toEuclideanCLM, hHh.mulVec_eigenvectorBasis k]; simp [Complex.real_smul]
  have hquad (A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (v : E) :
      ‖toCLM A v‖ ^ 2 = (inner ℂ v (toCLM (Aᴴ * A) v)).re := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toCLM A v)
    have h2 : inner ℂ (toCLM A v) (toCLM A v) = inner ℂ v (toCLM (Aᴴ * A) v) := by
      dsimp only [toCLM]; rw [inner_toEuclideanCLM_left A]; congr 1; ext idx
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec_mulVec]
    rw [h2] at h1; simpa [← Complex.ofReal_pow] using (congrArg Complex.re h1).symm
  have hH_psd (v : E) :
      (inner ℂ v (toCLM H v)).re = ‖toCLM D v‖ ^ 2 + lam * ‖toCLM (G - 1) v‖ ^ 2 := by
    have hsplit : toCLM H v = toCLM D v + (lam : ℂ) • toCLM ((G - 1)ᴴ * (G - 1)) v := by
      ext idx; dsimp only [toCLM, H]
      rw [PiLp.add_apply, PiLp.smul_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
        Matrix.ofLp_toEuclideanCLM, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply]
    rw [hsplit, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re]
    simp [hquad D v, show Dᴴ * D = D by rw [hDh.eq, hD2], hquad (G - 1) v]
  have heig_nonneg (k : Fin M × Fin N) : 0 ≤ hHh.eigenvalues k := by
    have hin : (inner ℂ (B k) (toCLM H (B k))).re = hHh.eigenvalues k := by
      rw [hCLM_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K, B.orthonormal.norm_eq_one k]
      simp
    rw [← hin, hH_psd (B k)]; exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))
  have heig_le (k : Fin M × Fin N) : hHh.eigenvalues k ≤ ‖toCLM H‖ := by
    have hle := (toCLM H).le_opNorm (B k)
    rwa [hCLM_eig k, norm_smul, Complex.norm_real, Real.norm_of_nonneg (heig_nonneg k),
      B.orthonormal.norm_eq_one k, mul_one, mul_one] at hle
  let x : ℕ → E := fun n ↦ WithLp.toLp 2 (spiritFixedPointSeq μ lam P G Ahat X₀ n).vec
  let a_E : E := WithLp.toLp 2 Ahat.vec; let d : E := toCLM D a_E
  have hx_step (n : ℕ) : x (n + 1) = x n - (μ : ℂ) • (toCLM H (x n) - d) := by
    ext idx
    have hseq : spiritFixedPointSeq μ lam P G Ahat X₀ (n + 1) =
        let X := spiritFixedPointSeq μ lam P G Ahat X₀ n
        let v := X.vec - (μ : ℂ) •
          (D *ᵥ (X.vec - Ahat.vec) + (lam : ℂ) • (((G - 1)ᴴ * (G - 1)) *ᵥ X.vec))
        Matrix.of fun i j ↦ v (j, i) := by
      rw [spiritFixedPointSeq_def, spiritFixedPointSeq_def, Function.iterate_succ_apply']
    have hvec : (spiritFixedPointSeq μ lam P G Ahat X₀ (n + 1)).vec idx =
        (spiritFixedPointSeq μ lam P G Ahat X₀ n).vec idx - (μ : ℂ) *
          (H *ᵥ (spiritFixedPointSeq μ lam P G Ahat X₀ n).vec - D *ᵥ Ahat.vec) idx := by
      rw [hseq, vec_apply, Matrix.of_apply]; dsimp only [H]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [x, d, a_E, toCLM]; exact hvec
  let c : ℕ → Fin M × Fin N → ℂ := fun n k ↦ inner ℂ (B k) (x n)
  let b : Fin M × Fin N → ℂ := fun k ↦ inner ℂ (B k) d
  have hc_step (n : ℕ) (k : Fin M × Fin N) :
      c (n + 1) k = (1 - ((μ * hHh.eigenvalues k : ℝ) : ℂ)) * c n k + (μ : ℂ) * b k := by
    have hadj : inner ℂ (B k) (toCLM H (x n)) = ((hHh.eigenvalues k : ℝ) : ℂ) * c n k := by
      dsimp only [toCLM]; rw [inner_toEuclideanCLM_right_herm hHh]
      change inner ℂ (toCLM H (B k)) (x n) = _
      rw [hCLM_eig k, inner_smul_left, Complex.conj_ofReal]
    dsimp [c, b]; rw [hx_step n, inner_sub_right, inner_smul_right, inner_sub_right, hadj]
    push_cast; ring
  have hb_zero {k : Fin M × Fin N} (hk : hHh.eigenvalues k = 0) : b k = 0 := by
    have hD_norm : ‖toCLM D (B k)‖ ^ 2 = 0 := by
      have hin : (inner ℂ (B k) (toCLM H (B k))).re = 0 := by rw [hCLM_eig k, hk]; simp
      rw [hH_psd (B k)] at hin
      nlinarith [sq_nonneg ‖toCLM D (B k)‖, mul_nonneg hlam (sq_nonneg ‖toCLM (G - 1) (B k)‖)]
    dsimp [b, d, toCLM]; rw [inner_toEuclideanCLM_right_herm hDh]
    change inner ℂ (toCLM D (B k)) a_E = 0
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hD_norm), inner_zero_left]
  let c_star : Fin M × Fin N → ℂ := fun k ↦
    if hHh.eigenvalues k = 0 then c 0 k else b k / ((hHh.eigenvalues k : ℝ) : ℂ)
  have hc_tend (k : Fin M × Fin N) :
      Filter.Tendsto (fun n ↦ ‖c n k - c_star k‖) Filter.atTop (nhds 0) := by
    by_cases hk : hHh.eigenvalues k = 0
    · have hconst (n : ℕ) : c n k = c 0 k := by
        induction n with | zero => rfl | succ n ih => rw [hc_step n k, hk, hb_zero hk]; simp [ih]
      exact tendsto_const_nhds.congr fun n ↦ by simp [c_star, hk, hconst n]
    · have hdiff (n : ℕ) : c n k - c_star k =
          (1 - ((μ * hHh.eigenvalues k : ℝ) : ℂ)) ^ n * (c 0 k - c_star k) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_assoc, ← ih, hc_step n k]
          simp only [c_star, hk, ↓reduceIte]; field_simp [Complex.ofReal_ne_zero.mpr hk]
          push_cast; ring
      have hnorm (n : ℕ) :
          ‖c n k - c_star k‖ = |1 - μ * hHh.eigenvalues k| ^ n * ‖c 0 k - c_star k‖ := by
        rw [hdiff n, norm_mul, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      have hmul_pos : 0 < μ * hHh.eigenvalues k :=
        mul_pos hμ0 (lt_of_le_of_ne (heig_nonneg k) (Ne.symm hk))
      have hmul_lt : μ * hHh.eigenvalues k < 2 :=
        (mul_le_mul_of_nonneg_left (heig_le k) hμ0.le).trans_lt hμ2
      have habs : |1 - μ * hHh.eigenvalues k| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs).mul_const
        ‖c 0 k - c_star k‖
      rw [zero_mul] at hlim; exact hlim.congr fun n ↦ (hnorm n).symm
  let x_star : E := B.repr.symm (WithLp.toLp 2 c_star)
  let X_star : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i j ↦ x_star.ofLp (j, i)
  have hmin : IsMinOn (spiritObjective lam P G Ahat) Set.univ X_star := by
    rw [isMinOn_spiritObjective_iff_normalEq hlam hP]
    have hCLM_eq : toCLM H x_star = d := by
      apply B.repr.injective; ext k
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
      dsimp only [toCLM]; rw [inner_toEuclideanCLM_right_herm hHh]
      change inner ℂ (toCLM H (B k)) x_star = _
      rw [hCLM_eig k, inner_smul_left, Complex.conj_ofReal, ← OrthonormalBasis.repr_apply_apply,
        LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
      by_cases hk : hHh.eigenvalues k = 0
      · simp [c_star, hk, hb_zero hk, b]
      · simp only [c_star, hk, ↓reduceIte, b]; field_simp [Complex.ofReal_ne_zero.mpr hk]
    ext idx; have h0 := congrArg (fun v : E ↦ v.ofLp idx) hCLM_eq
    dsimp only [toCLM, d, a_E] at h0
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp] at h0
    simpa only [show X_star.vec = x_star.ofLp by ext ⟨j, i⟩; rfl] using h0
  have hx_tend : Filter.Tendsto (fun n ↦ ‖x n - x_star‖) Filter.atTop (nhds 0) := by
    have hsq_sum (n : ℕ) : ‖x n - x_star‖ ^ 2 = ∑ k : Fin M × Fin N, ‖c n k - c_star k‖ ^ 2 := by
      rw [← B.repr.norm_map (x n - x_star), EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_sub, PiLp.sub_apply, OrthonormalBasis.repr_apply_apply,
          LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
    have hsum_tend : Filter.Tendsto (fun n ↦ ∑ k : Fin M × Fin N, ‖c n k - c_star k‖ ^ 2)
        Filter.atTop (nhds 0) := by
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin M × Fin N)))]
      exact tendsto_finsetSum Finset.univ fun k _ ↦ by simpa using (hc_tend k).pow 2
    simpa [← hsq_sum, Real.sqrt_sq (norm_nonneg _)] using hsum_tend.sqrt
  have hentry_tend (i : Fin N) (j : Fin M) : Filter.Tendsto
      (fun n ↦ spiritFixedPointSeq μ lam P G Ahat X₀ n i j) Filter.atTop (nhds (X_star i j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hx_tend
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    change ‖(x n - x_star).ofLp (j, i)‖ ^ 2 ≤ _
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(x n - x_star).ofLp k‖) (Finset.mem_univ _)
  exact ⟨X_star, hmin, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry_tend i j,
    hentry_tend⟩

/-- Corollary under the explicit upper bound `μ < 2 / (‖H‖_op + 1)` (L670). -/
theorem spiritFixedPointSeq_tendsto_minimizer {N M : ℕ} {μ lam : ℝ}
    {P : Matrix (Fin N) (Fin M) ℝ} (hlam : 0 ≤ lam) (hP : ∀ i j, P i j = 0 ∨ P i j = 1)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ)
    (hμ0 : 0 < μ)
    (hμ : μ < 2 / (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N)
      (Matrix.diagonal (ofRealMatrix P).vec + (lam : ℂ) • ((G - 1)ᴴ * (G - 1)))‖ + 1)) :
    ∃ X_star : Matrix (Fin N) (Fin M) ℂ,
      IsMinOn (spiritObjective lam P G Ahat) Set.univ X_star ∧
      Filter.Tendsto (fun n ↦ spiritFixedPointSeq μ lam P G Ahat X₀ n)
        Filter.atTop (nhds X_star) ∧
      ∀ i j, Filter.Tendsto (fun n ↦ spiritFixedPointSeq μ lam P G Ahat X₀ n i j)
        Filter.atTop (nhds (X_star i j)) := by
  have h1 := (lt_div_iff₀ (by linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
    (n := Fin M × Fin N)
    (Matrix.diagonal (ofRealMatrix P).vec + (lam : ℂ) • ((G - 1)ᴴ * (G - 1))))])).mp hμ
  exact spiritFixedPointSeq_tendsto_minimizer_of_mul_lt_two hlam hP G Ahat X₀ hμ0 (by linarith)

end GrappaAndSpirit

end Papers.arxiv_2510_18045
