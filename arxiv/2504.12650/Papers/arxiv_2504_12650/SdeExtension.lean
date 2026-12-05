module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.Scheme

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Globally Lipschitz Skew-Symmetric Extension of SDE Coefficients on $\mathrm{SO}(n)$

This module constructs a globally bounded, globally Lipschitz extension of the Itô SDE
coefficients $(R B_{o,I}(R), R B_j(R))$ from $\mathrm{SO}(n)$ to the ambient Euclidean space
$\mathbb{R}^{n \times n} \cong \mathbb{R}^{n^2}$ (`Section IV`, `lines 226–238` of Xi Wang and
Victor Solo, *Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*,
`arXiv:2504.12650v1`), preserving the skew-symmetric tangent structure everywhere:

1. **Frobenius isometric equivalence $\mathbb{R}^{n \times n} \simeq \mathbb{R}^{n^2}$**:
   `matToVec`, `vecToMat`, continuous linear equivalences `matToVecCLM` and `vecToMatCLM`, and
   Frobenius norm preservation `norm_matToVec` and `norm_vecToMat`.
2. **Clamped McShane–Whitney extension on $\mathrm{SO}(n)$**:
   `mcShaneClampEntry` and `mcShaneClampMatrix`, agreeing with $F$ on $\mathrm{SO}(n)$
   (`mcShaneClampMatrix_eq_on_SO`), uniformly bounded by $n K$ (`norm_mcShaneClampMatrix_le`),
   and globally $n M_{\mathrm{lip}}$-Lipschitz (`norm_mcShaneClampMatrix_sub_le`).
3. **Skew-symmetric projection and radial cutoff**:
   `skewPart` onto $\mathfrak{so}(n)$ (`skewPart_mem_skewSymmSubmodule`,
   `skewPart_eq_self_of_mem`, `norm_skewPart_le`) and radial cutoff `radCutoff` equal to $1$ on
   $\mathrm{SO}(n)$ (`radCutoff_eq_one_of_mem_SO`) with globally bounded and globally Lipschitz
   product $A \mapsto \mathrm{radCutoff}(n, A) A$ (`norm_radCutoff_smul_self_le`,
   `norm_radCutoff_smul_self_sub_le`).
4. **Globally Lipschitz skew-symmetric SDE coefficients**:
   `truncSkewDrift`, `truncSkewDiff`, `soDriftMat`, `soDiffMat`, and vectorized `soDriftVec`,
   `soDiffVec`, matching $(R B_{o,I}(R), R B_j(R))$ on $\mathrm{SO}(n)$ (`soDriftMat_eq_on_SO`,
   `soDiffMat_eq_on_SO`) and satisfying global Lipschitz bounds (`exists_lipschitz_soDriftVec`,
   `exists_lipschitz_soDiffVec`, `exists_lipschitzWith_soDrift_soDiff`).
-/

public section

noncomputable section

open Matrix Finset
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2504_12650

section MatrixEuclideanEquiv

/-- Flatten an $n \times n$ real matrix into `EuclideanSpace ℝ (Fin (n * n))` via
`finProdFinEquiv`. -/
@[expose] def matToVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin (n * n)) :=
  WithLp.toLp 2 fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Reshape a vector in `EuclideanSpace ℝ (Fin (n * n))` into an $n \times n$ real matrix via
`finProdFinEquiv`. -/
@[expose] def vecToMat {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Definitional expansion of `matToVec`. -/
theorem matToVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matToVec M =
      WithLp.toLp 2 fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Definitional expansion of `vecToMat`. -/
theorem vecToMat_def {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * n))) :
    vecToMat v = Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)) := rfl

/-- Coordinate evaluation of `matToVec`. -/
@[simp]
theorem matToVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin (n * n)) :
    matToVec M k = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Coordinate evaluation of `vecToMat`. -/
@[simp]
theorem vecToMat_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * n))) (i j : Fin n) :
    vecToMat v i j = v (finProdFinEquiv (i, j)) := rfl

/-- Left inverse identity `vecToMat (matToVec M) = M`. -/
@[simp]
theorem vecToMat_matToVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    vecToMat (matToVec M) = M := by
  ext i j; simp

/-- Right inverse identity `matToVec (vecToMat v) = v`. -/
@[simp]
theorem matToVec_vecToMat {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * n))) :
    matToVec (vecToMat v) = v := by
  ext k; rw [matToVec_apply, vecToMat_apply, finProdFinEquiv.apply_symm_apply]

private def matToVecLinearEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n * n)) where
  toFun := matToVec
  invFun := vecToMat
  left_inv := vecToMat_matToVec
  right_inv := matToVec_vecToMat
  map_add' A B := by ext k; simp
  map_smul' c A := by ext k; simp

/-- Continuous linear equivalence `Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin (n * n))`.
-/
def matToVecCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin (n * n)) where
  toLinearEquiv := matToVecLinearEquiv n
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n * n) ↦ ℝ)).comp <| continuous_pi fun k ↦
      (continuous_apply (finProdFinEquiv.symm k).2).comp
        (continuous_apply (finProdFinEquiv.symm k).1)
  continuous_invFun :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (finProdFinEquiv (i, j))).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin (n * n) ↦ ℝ))

/-- Continuous linear equivalence `EuclideanSpace ℝ (Fin (n * n)) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ`.
-/
def vecToMatCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n * n)) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (matToVecCLM n).symm

/-- Definitional expansion of `vecToMatCLM`. -/
theorem vecToMatCLM_def (n : ℕ) : vecToMatCLM n = (matToVecCLM n).symm := by
  unfold vecToMatCLM; rfl

/-- Evaluation of `matToVecCLM`. -/
@[simp]
theorem matToVecCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matToVecCLM n M = matToVec M := by
  unfold matToVecCLM matToVecLinearEquiv; rfl

/-- Evaluation of `vecToMatCLM`. -/
@[simp]
theorem vecToMatCLM_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * n))) :
    vecToMatCLM n v = vecToMat v := by
  unfold vecToMatCLM matToVecCLM matToVecLinearEquiv; rfl

section FrobeniusIsometry

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [RCLike.re_to_real, sq]

private lemma matrix_entry_abs_le_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  rw [← Real.norm_eq_abs]; exact Matrix.norm_apply_le_frobenius_norm M i j

/-- `matToVec` preserves the Frobenius norm. -/
theorem norm_matToVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ‖matToVec M‖ = ‖M‖ := by
  have hsq : ‖matToVec M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, matToVec_apply]
    have hsum : (∑ k : Fin (n * n),
        M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 ^ 2) =
        ∑ p : Fin n × Fin n, M p.1 p.2 ^ 2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_prod_type, frobenius_norm_sq_eq_sum]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `vecToMat` preserves the Frobenius norm. -/
theorem norm_vecToMat {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * n))) : ‖vecToMat v‖ = ‖v‖ := by
  calc
    ‖vecToMat v‖ = ‖matToVec (vecToMat v)‖ := (norm_matToVec (vecToMat v)).symm
    _ = ‖v‖ := by rw [matToVec_vecToMat]

private lemma norm_matToVec_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖matToVec A - matToVec B‖ = ‖A - B‖ := by
  have hsub : matToVec A - matToVec B = matToVec (A - B) := by ext k; simp
  rw [hsub, norm_matToVec]

private lemma norm_vecToMat_sub {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n * n))) :
    ‖vecToMat u - vecToMat v‖ = ‖u - v‖ := by
  have hsub : vecToMat u - vecToMat v = vecToMat (u - v) := by ext i j; simp
  rw [hsub, norm_vecToMat]

end FrobeniusIsometry

end MatrixEuclideanEquiv

open scoped Matrix.Norms.Frobenius

section McShaneExtension

/-- Clamped McShane–Whitney scalar extension of `g : SO(n) → ℝ` to `Matrix (Fin n) (Fin n) ℝ`. -/
def mcShaneClampEntry {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (K M_lip : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max (-K) (min K (⨅ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
    g R + M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖))

/-- Definitional expansion of `mcShaneClampEntry`. -/
theorem mcShaneClampEntry_def {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (K M_lip : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    mcShaneClampEntry g K M_lip A =
      max (-K) (min K (⨅ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        g R + M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖)) := by
  unfold mcShaneClampEntry; rfl

/-- Entrywise clamped McShane–Whitney extension of `F : SO(n) → Matrix (Fin n) (Fin n) ℝ`. -/
def mcShaneClampMatrix {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K M_lip : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ mcShaneClampEntry (fun R ↦ F R i j) K M_lip A

/-- Definitional expansion of `mcShaneClampMatrix`. -/
theorem mcShaneClampMatrix_def {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K M_lip : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    mcShaneClampMatrix F K M_lip A =
      Matrix.of fun i j ↦ mcShaneClampEntry (fun R ↦ F R i j) K M_lip A := by
  unfold mcShaneClampMatrix; rfl

/-- Entrywise evaluation of `mcShaneClampMatrix`. -/
@[simp]
theorem mcShaneClampMatrix_apply {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K M_lip : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    mcShaneClampMatrix F K M_lip A i j = mcShaneClampEntry (fun R ↦ F R i j) K M_lip A := by
  unfold mcShaneClampMatrix; rfl

private lemma iInf_le_iInf_add {α : Type*} [Nonempty α] {f g : α → ℝ} {c : ℝ}
    (hf : BddBelow (Set.range f)) (hfg : ∀ x, f x ≤ g x + c) :
    (⨅ x, f x) ≤ (⨅ x, g x) + c := by
  have hle : (⨅ x, f x) - c ≤ ⨅ x, g x := by
    refine le_ciInf fun x ↦ ?_
    have hx : (⨅ y, f y) ≤ f x := ciInf_le hf x
    linarith [hfg x]
  linarith

private lemma abs_min_sub_min_le (b x y : ℝ) : |min b x - min b y| ≤ |x - y| := by
  have h1 := le_abs_self (x - y); have h2 := neg_le_abs (x - y)
  rw [abs_sub_le_iff]
  rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
  · simp [min_eq_left hbx, min_eq_left hby, abs_nonneg]
  · simp only [min_eq_left hbx, min_eq_right hyb]; constructor <;> linarith
  · simp only [min_eq_right hxb, min_eq_left hby]; constructor <;> linarith
  · simp only [min_eq_right hxb, min_eq_right hyb]; constructor <;> linarith

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  have h1 := le_abs_self (x - y); have h2 := neg_le_abs (x - y)
  rw [abs_sub_le_iff]
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · simp only [max_eq_right hax, max_eq_right hay]; constructor <;> linarith
  · simp only [max_eq_right hax, max_eq_left hya]; constructor <;> linarith
  · simp only [max_eq_left hxa, max_eq_right hay]; constructor <;> linarith
  · simp [max_eq_left hxa, max_eq_left hya, abs_nonneg]

private lemma abs_mcShaneClampEntry_sub_SO_le {n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    {K M_lip : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M_lip)
    (hBound : ∀ R, |g R| ≤ K)
    (hLip : ∀ R₁ R₂, |g R₁ - g R₂| ≤ M_lip * ‖(R₁ : Matrix (Fin n) (Fin n) ℝ) - R₂‖)
    (A : Matrix (Fin n) (Fin n) ℝ) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    |mcShaneClampEntry g K M_lip A - g R| ≤ M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖ := by
  let I := ⨅ R' : Matrix.specialOrthogonalGroup (Fin n) ℝ,
    g R' + M_lip * ‖A - (R' : Matrix (Fin n) (Fin n) ℝ)‖
  have hlow : ∀ R' : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      g R - M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖ ≤
        g R' + M_lip * ‖A - (R' : Matrix (Fin n) (Fin n) ℝ)‖ := fun R' ↦ by
    have htri : ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖ ≤
        ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖ + ‖A - (R' : Matrix (Fin n) (Fin n) ℝ)‖ := by
      calc
        ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖
          ≤ ‖(R : Matrix (Fin n) (Fin n) ℝ) - A‖ + ‖A - (R' : Matrix (Fin n) (Fin n) ℝ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖ + ‖A - (R' : Matrix (Fin n) (Fin n) ℝ)‖ := by
            rw [norm_sub_rev]
    have hmul := mul_le_mul_of_nonneg_left htri hM
    linarith [(le_abs_self _).trans (hLip R R')]
  have hbdd : BddBelow (Set.range fun R' : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      g R' + M_lip * ‖A - (R' : Matrix (Fin n) (Fin n) ℝ)‖) := by
    refine ⟨g R - M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖, ?_⟩
    rintro _ ⟨R', rfl⟩
    exact hlow R'
  have hge : g R - M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖ ≤ I := le_ciInf hlow
  have hle : I ≤ g R + M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖ := ciInf_le hbdd R
  have hI : |I - g R| ≤ M_lip * ‖A - (R : Matrix (Fin n) (Fin n) ℝ)‖ :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hfix : max (-K) (min K (g R)) = g R :=
    (max_eq_right (le_min (neg_le_self hK) (abs_le.mp (hBound R)).1)).trans
      (min_eq_right (abs_le.mp (hBound R)).2)
  rw [mcShaneClampEntry_def, ← hfix]
  exact (abs_max_sub_max_le (-K) _ _).trans ((abs_min_sub_min_le K I (g R)).trans hI)

private lemma frobenius_norm_le_of_entry_abs_le {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j : Fin n, |M i j| ≤ B) : ‖M‖ ≤ (n : ℝ) * B := by
  have hsq : ‖M‖ ^ 2 ≤ ((n : ℝ) * B) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum]
    calc
      ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
      _ = ((n : ℝ) * B) ^ 2 := by simp [sq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) hB)).mp hsq

/-- `mcShaneClampMatrix` agrees with `F` on `SO(n)` when `F` is bounded by `K` and
`M_lip`-Lipschitz on `SO(n)`. -/
theorem mcShaneClampMatrix_eq_on_SO {n : ℕ}
    {F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {K M_lip : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M_lip)
    (hBound : ∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, ‖F R‖ ≤ K)
    (hLip : ∀ R R' : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ‖F R - F R'‖ ≤ M_lip * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    mcShaneClampMatrix F K M_lip (R : Matrix (Fin n) (Fin n) ℝ) = F R := by
  ext i j
  rw [mcShaneClampMatrix_apply, ← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm ?_ (abs_nonneg _)
  have h := abs_mcShaneClampEntry_sub_SO_le (fun R' ↦ F R' i j) hK hM
    (fun R' ↦ (matrix_entry_abs_le_norm (F R') i j).trans (hBound R'))
    (fun R₁ R₂ ↦ (matrix_entry_abs_le_norm (F R₁ - F R₂) i j).trans (hLip R₁ R₂))
    (R : Matrix (Fin n) (Fin n) ℝ) R
  simpa using h

/-- Uniform Frobenius norm bound `‖mcShaneClampMatrix F K M_lip A‖ ≤ n * K`. -/
theorem norm_mcShaneClampMatrix_le {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {K : ℝ} (hK : 0 ≤ K) (M_lip : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖mcShaneClampMatrix F K M_lip A‖ ≤ (n : ℝ) * K :=
  frobenius_norm_le_of_entry_abs_le _ hK fun i j ↦ by
    rw [mcShaneClampMatrix_apply, mcShaneClampEntry_def, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Global Frobenius Lipschitz bound for `mcShaneClampMatrix`. -/
theorem norm_mcShaneClampMatrix_sub_le {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ) {M_lip : ℝ} (hM : 0 ≤ M_lip) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    ‖mcShaneClampMatrix F K M_lip A₁ - mcShaneClampMatrix F K M_lip A₂‖ ≤
      (n : ℝ) * M_lip * ‖A₁ - A₂‖ := by
  rw [mul_assoc]
  refine frobenius_norm_le_of_entry_abs_le _ (mul_nonneg hM (norm_nonneg _)) fun i j ↦ ?_
  let g := fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ F R i j
  let I₁ := ⨅ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
    g R + M_lip * ‖A₁ - (R : Matrix (Fin n) (Fin n) ℝ)‖
  let I₂ := ⨅ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
    g R + M_lip * ‖A₂ - (R : Matrix (Fin n) (Fin n) ℝ)‖
  by_cases hbdd₁ : BddBelow (Set.range fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      g R + M_lip * ‖A₁ - (R : Matrix (Fin n) (Fin n) ℝ)‖)
  · have hbdd₂ : BddBelow (Set.range fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        g R + M_lip * ‖A₂ - (R : Matrix (Fin n) (Fin n) ℝ)‖) := by
      rcases hbdd₁ with ⟨m, hm⟩
      refine ⟨m - M_lip * ‖A₁ - A₂‖, ?_⟩
      rintro _ ⟨R, rfl⟩
      have h1 : m ≤ g R + M_lip * ‖A₁ - (R : Matrix (Fin n) (Fin n) ℝ)‖ := hm ⟨R, rfl⟩
      have htri := norm_sub_le_norm_sub_add_norm_sub A₁ A₂ (R : Matrix (Fin n) (Fin n) ℝ)
      have hmul := mul_le_mul_of_nonneg_left htri hM
      linarith
    have h12 : I₁ ≤ I₂ + M_lip * ‖A₁ - A₂‖ := iInf_le_iInf_add hbdd₁ fun R ↦ by
      have htri := norm_sub_le_norm_sub_add_norm_sub A₁ A₂ (R : Matrix (Fin n) (Fin n) ℝ)
      linarith [mul_le_mul_of_nonneg_left htri hM]
    have h21 : I₂ ≤ I₁ + M_lip * ‖A₁ - A₂‖ := iInf_le_iInf_add hbdd₂ fun R ↦ by
      have htri := norm_sub_le_norm_sub_add_norm_sub A₂ A₁ (R : Matrix (Fin n) (Fin n) ℝ)
      rw [norm_sub_rev A₂ A₁] at htri
      linarith [mul_le_mul_of_nonneg_left htri hM]
    have hI : |I₁ - I₂| ≤ M_lip * ‖A₁ - A₂‖ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [Matrix.sub_apply, mcShaneClampMatrix_apply, mcShaneClampMatrix_apply,
      mcShaneClampEntry_def, mcShaneClampEntry_def]
    exact (abs_max_sub_max_le (-K) _ _).trans ((abs_min_sub_min_le K I₁ I₂).trans hI)
  · have hbdd₂ : ¬ BddBelow (Set.range fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        g R + M_lip * ‖A₂ - (R : Matrix (Fin n) (Fin n) ℝ)‖) := by
      rintro ⟨m, hm⟩
      refine hbdd₁ ⟨m - M_lip * ‖A₁ - A₂‖, ?_⟩
      rintro _ ⟨R, rfl⟩
      have h2 : m ≤ g R + M_lip * ‖A₂ - (R : Matrix (Fin n) (Fin n) ℝ)‖ := hm ⟨R, rfl⟩
      have htri := norm_sub_le_norm_sub_add_norm_sub A₂ A₁ (R : Matrix (Fin n) (Fin n) ℝ)
      rw [norm_sub_rev A₂ A₁] at htri
      have hmul := mul_le_mul_of_nonneg_left htri hM
      linarith
    have hI₁ : I₁ = 0 := Real.iInf_of_not_bddBelow hbdd₁
    have hI₂ : I₂ = 0 := Real.iInf_of_not_bddBelow hbdd₂
    rw [Matrix.sub_apply, mcShaneClampMatrix_apply, mcShaneClampMatrix_apply,
      mcShaneClampEntry_def, mcShaneClampEntry_def]
    change |max (-K) (min K I₁) - max (-K) (min K I₂)| ≤ M_lip * ‖A₁ - A₂‖
    rw [hI₁, hI₂, sub_self, abs_zero]
    exact mul_nonneg hM (norm_nonneg _)

end McShaneExtension

section SkewAndRadialCutoff

/-- Skew-symmetric projection $\frac{1}{2}(A - A^T)$ on `Matrix (Fin n) (Fin n) ℝ`. -/
def skewPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A - Aᵀ)

/-- Definitional expansion of `skewPart`. -/
theorem skewPart_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    skewPart A = (1 / 2 : ℝ) • (A - Aᵀ) := by unfold skewPart; rfl

/-- Entrywise evaluation of `skewPart`. -/
@[simp]
theorem skewPart_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    skewPart A i j = (1 / 2 : ℝ) * (A i j - A j i) := by unfold skewPart; rfl

/-- `skewPart A` lies in `skewSymmSubmodule (Fin n)` for every `A`. -/
theorem skewPart_mem_skewSymmSubmodule {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    skewPart A ∈ skewSymmSubmodule (Fin n) := by
  rw [mem_skewSymmSubmodule_iff, skewPart_def, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_transpose, ← smul_neg]
  congr 1; abel

/-- `skewPart A = A` whenever `A ∈ skewSymmSubmodule (Fin n)`. -/
theorem skewPart_eq_self_of_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ skewSymmSubmodule (Fin n)) : skewPart A = A := by
  rw [skewPart_def, mem_skewSymmSubmodule_iff.mp hA, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- `skewPart` is non-expansive in the Frobenius norm. -/
theorem norm_skewPart_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ‖skewPart A‖ ≤ ‖A‖ := by
  rw [skewPart_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have htr : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.frobenius_norm_conjTranspose]
  linarith [norm_sub_le A Aᵀ]

private lemma skewPart_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    skewPart A - skewPart B = skewPart (A - B) := by
  ext i j; simp only [Matrix.sub_apply, skewPart_apply]; ring

/-- Radial cutoff `max 0 (min 1 (Real.sqrt n + 1 - ‖A‖))`, equal to `1` on `SO(n)` and `0`
outside the Frobenius ball of radius `Real.sqrt n + 1`. -/
def radCutoff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max 0 (min 1 (Real.sqrt n + 1 - ‖A‖))

/-- Definitional expansion of `radCutoff`. -/
theorem radCutoff_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    radCutoff n A = max 0 (min 1 (Real.sqrt n + 1 - ‖A‖)) := by unfold radCutoff; rfl

/-- Nonnegativity of `radCutoff`. -/
theorem radCutoff_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ radCutoff n A := by
  rw [radCutoff_def]; exact le_max_left _ _

/-- Upper bound `radCutoff n A ≤ 1`. -/
theorem radCutoff_le_one (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : radCutoff n A ≤ 1 := by
  rw [radCutoff_def]; exact max_le zero_le_one (min_le_left _ _)

/-- `radCutoff n R = 1` for every $R \in \mathrm{SO}(n)$. -/
theorem radCutoff_eq_one_of_mem_SO {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    radCutoff n (R : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [radCutoff_def, frobenius_norm_specialOrthogonalGroup R]; norm_num

private lemma abs_radCutoff_sub_le (n : ℕ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    |radCutoff n A₁ - radCutoff n A₂| ≤ ‖A₁ - A₂‖ := by
  rw [radCutoff_def, radCutoff_def]
  have h12 := (abs_max_sub_max_le 0 _ _).trans (abs_min_sub_min_le 1
    (Real.sqrt n + 1 - ‖A₁‖) (Real.sqrt n + 1 - ‖A₂‖))
  have h3 : |(Real.sqrt n + 1 - ‖A₁‖) - (Real.sqrt n + 1 - ‖A₂‖)| = |‖A₁‖ - ‖A₂‖| := by
    rw [abs_sub_comm]; ring_nf
  exact h12.trans (h3 ▸ abs_norm_sub_norm_le A₁ A₂)

/-- Global Frobenius norm bound `‖radCutoff n A • A‖ ≤ Real.sqrt n + 1`. -/
theorem norm_radCutoff_smul_self_le (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖radCutoff n A • A‖ ≤ Real.sqrt n + 1 := by
  rcases le_or_gt ‖A‖ (Real.sqrt n + 1) with hle | hgt
  · rw [norm_smul, Real.norm_of_nonneg (radCutoff_nonneg n A)]
    exact (mul_le_mul (radCutoff_le_one n A) hle (norm_nonneg A) zero_le_one).trans_eq (one_mul _)
  · have hcut : radCutoff n A = 0 := by
      rw [radCutoff_def, max_eq_left]; exact (min_le_right _ _).trans (by linarith)
    rw [hcut, zero_smul, norm_zero]; positivity

/-- Global Frobenius Lipschitz bound for `A ↦ radCutoff n A • A`. -/
theorem norm_radCutoff_smul_self_sub_le (n : ℕ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    ‖radCutoff n A₁ • A₁ - radCutoff n A₂ • A₂‖ ≤ (Real.sqrt n + 2) * ‖A₁ - A₂‖ := by
  have hle_of : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, ‖X‖ ≤ Real.sqrt n + 1 →
      ‖radCutoff n X • X - radCutoff n Y • Y‖ ≤ (Real.sqrt n + 2) * ‖X - Y‖ := by
    intro X Y hX
    have heq : radCutoff n X • X - radCutoff n Y • Y =
        (radCutoff n X - radCutoff n Y) • X + radCutoff n Y • (X - Y) := by
      rw [sub_smul, smul_sub]; abel
    rw [heq]
    have h1 : ‖(radCutoff n X - radCutoff n Y) • X‖ ≤ (Real.sqrt n + 1) * ‖X - Y‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul hX (abs_radCutoff_sub_le n X Y) (abs_nonneg _) (by positivity)
    have h2 : ‖radCutoff n Y • (X - Y)‖ ≤ 1 * ‖X - Y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (radCutoff_nonneg n Y)]
      exact mul_le_mul_of_nonneg_right (radCutoff_le_one n Y) (norm_nonneg _)
    linarith [norm_add_le ((radCutoff n X - radCutoff n Y) • X) (radCutoff n Y • (X - Y))]
  rcases le_or_gt ‖A₁‖ (Real.sqrt n + 1) with h1 | h1
  · exact hle_of A₁ A₂ h1
  · rcases le_or_gt ‖A₂‖ (Real.sqrt n + 1) with h2 | h2
    · rw [norm_sub_rev (radCutoff n A₁ • A₁), norm_sub_rev A₁ A₂]; exact hle_of A₂ A₁ h2
    · have hc : ∀ X : Matrix (Fin n) (Fin n) ℝ, Real.sqrt n + 1 < ‖X‖ →
          radCutoff n X = 0 := fun X hX ↦ by
        rw [radCutoff_def, max_eq_left]; exact (min_le_right _ _).trans (by linarith)
      rw [hc A₁ h1, hc A₂ h2, zero_smul, zero_smul, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)

end SkewAndRadialCutoff

section GloballyLipschitzExtension

/-- Truncated skew-symmetric extension of `effectiveTangentDrift BoI B` to
`Matrix (Fin n) (Fin n) ℝ`. -/
def truncSkewDrift {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  radCutoff n A • skewPart (mcShaneClampMatrix
    (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ effectiveTangentDrift BoI B R)
    (C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2) (L + (d : ℝ) * C * L) A)

/-- Definitional expansion of `truncSkewDrift`. -/
theorem truncSkewDrift_def {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    truncSkewDrift BoI B L C A =
      radCutoff n A • skewPart (mcShaneClampMatrix
        (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ effectiveTangentDrift BoI B R)
        (C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2) (L + (d : ℝ) * C * L) A) := by
  unfold truncSkewDrift; rfl

/-- Truncated skew-symmetric extension of `B j` to `Matrix (Fin n) (Fin n) ℝ`. -/
def truncSkewDiff {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  radCutoff n A • skewPart (mcShaneClampMatrix
    (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ B j R) C L A)

/-- Definitional expansion of `truncSkewDiff`. -/
theorem truncSkewDiff_def {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (A : Matrix (Fin n) (Fin n) ℝ) :
    truncSkewDiff B L C j A =
      radCutoff n A • skewPart (mcShaneClampMatrix
        (fun R : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ B j R) C L A) := by
  unfold truncSkewDiff; rfl

/-- Extended matrix Itô drift coefficient on `Matrix (Fin n) (Fin n) ℝ`. -/
def soDriftMat {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * truncSkewDrift BoI B L C A +
    (1 / 2 : ℝ) • ∑ j : Fin d, A * (truncSkewDiff B L C j A) ^ 2

/-- Definitional expansion of `soDriftMat`. -/
theorem soDriftMat_def {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    soDriftMat BoI B L C A =
      A * truncSkewDrift BoI B L C A +
        (1 / 2 : ℝ) • ∑ j : Fin d, A * (truncSkewDiff B L C j A) ^ 2 := by
  unfold soDriftMat; rfl

/-- Extended matrix diffusion coefficient on `Matrix (Fin n) (Fin n) ℝ`. -/
def soDiffMat {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * truncSkewDiff B L C j A

/-- Definitional expansion of `soDiffMat`. -/
theorem soDiffMat_def {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (A : Matrix (Fin n) (Fin n) ℝ) :
    soDiffMat B L C j A = A * truncSkewDiff B L C j A := by
  unfold soDiffMat; rfl

/-- Extended Euclidean Itô drift coefficient on `EuclideanSpace ℝ (Fin (n * n))`. -/
def soDriftVec {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (v : EuclideanSpace ℝ (Fin (n * n))) : EuclideanSpace ℝ (Fin (n * n)) :=
  matToVec (soDriftMat BoI B L C (vecToMat v))

/-- Definitional expansion of `soDriftVec`. -/
theorem soDriftVec_def {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (v : EuclideanSpace ℝ (Fin (n * n))) :
    soDriftVec BoI B L C v = matToVec (soDriftMat BoI B L C (vecToMat v)) := by
  unfold soDriftVec; rfl

/-- Extended Euclidean diffusion coefficient on `EuclideanSpace ℝ (Fin (n * n))`. -/
def soDiffVec {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (v : EuclideanSpace ℝ (Fin (n * n))) :
    EuclideanSpace ℝ (Fin (n * n)) :=
  matToVec (soDiffMat B L C j (vecToMat v))

/-- Definitional expansion of `soDiffVec`. -/
theorem soDiffVec_def {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (v : EuclideanSpace ℝ (Fin (n * n))) :
    soDiffVec B L C j v = matToVec (soDiffMat B L C j (vecToMat v)) := by
  unfold soDiffVec; rfl

/-- `truncSkewDrift BoI B L C A` lies in `skewSymmSubmodule (Fin n)` for all `A`. -/
theorem truncSkewDrift_mem_skewSymmSubmodule {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    truncSkewDrift BoI B L C A ∈ skewSymmSubmodule (Fin n) := by
  rw [truncSkewDrift_def]
  exact Submodule.smul_mem _ _ (skewPart_mem_skewSymmSubmodule _)

/-- `truncSkewDiff B L C j A` lies in `skewSymmSubmodule (Fin n)` for all `A`. -/
theorem truncSkewDiff_mem_skewSymmSubmodule {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (A : Matrix (Fin n) (Fin n) ℝ) :
    truncSkewDiff B L C j A ∈ skewSymmSubmodule (Fin n) := by
  rw [truncSkewDiff_def]
  exact Submodule.smul_mem _ _ (skewPart_mem_skewSymmSubmodule _)

private lemma effectiveTangentDrift_eq {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    effectiveTangentDrift BoI B R = BoI R - (1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2 := rfl

private lemma effectiveTangentDrift_lip_on_SO {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {L : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R R' : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ‖effectiveTangentDrift BoI B R - effectiveTangentDrift BoI B R'‖ ≤
      (L + (d : ℝ) * C * L) * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖ := by
  have hsum_sub : (1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2 -
      (1 / 2 : ℝ) • ∑ j : Fin d, (B j R') ^ 2 =
      (1 / 2 : ℝ) • ∑ j : Fin d, ((B j R) ^ 2 - (B j R') ^ 2) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hdiff : effectiveTangentDrift BoI B R - effectiveTangentDrift BoI B R' =
      (BoI R - BoI R') - (1 / 2 : ℝ) • ∑ j : Fin d, ((B j R) ^ 2 - (B j R') ^ 2) := by
    rw [effectiveTangentDrift_eq, effectiveTangentDrift_eq, ← hsum_sub]; abel
  rw [hdiff]
  have hterm : ∀ j : Fin d,
      ‖(B j R) ^ 2 - (B j R') ^ 2‖ ≤ 2 * C * L * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖ := by
    intro j
    have heq : (B j R) ^ 2 - (B j R') ^ 2 =
        (B j R - B j R') * B j R + B j R' * (B j R - B j R') := by
      rw [sq, sq, sub_mul, mul_sub]; abel
    rw [heq]
    have h1 := (Matrix.frobenius_norm_mul (B j R - B j R') (B j R)).trans
      (mul_le_mul (hLip.2.2 j R R') (hC.2.2 j R) (norm_nonneg _)
        (mul_nonneg hLip.1 (norm_nonneg _)))
    have h2 := (Matrix.frobenius_norm_mul (B j R') (B j R - B j R')).trans
      (mul_le_mul (hC.2.2 j R') (hLip.2.2 j R R') (norm_nonneg _) hC.1)
    linarith [norm_add_le ((B j R - B j R') * B j R) (B j R' * (B j R - B j R'))]
  have hsum : ‖(1 / 2 : ℝ) • ∑ j : Fin d, ((B j R) ^ 2 - (B j R') ^ 2)‖ ≤
      (d : ℝ) * C * L * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      (1 / 2 : ℝ) * ‖∑ j : Fin d, ((B j R) ^ 2 - (B j R') ^ 2)‖
        ≤ (1 / 2 : ℝ) * ∑ j : Fin d, ‖(B j R) ^ 2 - (B j R') ^ 2‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, 2 * C * L * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by norm_num)
      _ = (d : ℝ) * C * L * ‖(R : Matrix (Fin n) (Fin n) ℝ) - R'‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith [norm_sub_le (BoI R - BoI R')
    ((1 / 2 : ℝ) • ∑ j : Fin d, ((B j R) ^ 2 - (B j R') ^ 2)), hLip.2.1 R R']

private lemma truncSkewDrift_eq_on_SO {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    truncSkewDrift BoI B L C (R : Matrix (Fin n) (Fin n) ℝ) =
      effectiveTangentDrift BoI B R := by
  have hK : 0 ≤ C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2 := by have := hC.1; positivity
  have hM : 0 ≤ L + (d : ℝ) * C * L := by have := hLip.1; have := hC.1; positivity
  rw [truncSkewDrift_def, radCutoff_eq_one_of_mem_SO R, one_smul,
    mcShaneClampMatrix_eq_on_SO hK hM (fun R' ↦ frobenius_norm_effectiveTangentDrift_le hC R')
      (effectiveTangentDrift_lip_on_SO hLip hC) R]
  exact skewPart_eq_self_of_mem (hSkew R).1

private lemma truncSkewDiff_eq_on_SO {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (j : Fin d) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    truncSkewDiff B L C j (R : Matrix (Fin n) (Fin n) ℝ) = B j R := by
  rw [truncSkewDiff_def, radCutoff_eq_one_of_mem_SO R, one_smul,
    mcShaneClampMatrix_eq_on_SO hC.1 hLip.1 (hC.2.2 j) (hLip.2.2 j) R]
  exact skewPart_eq_self_of_mem ((hSkew R).2 j)

/-- On $\mathrm{SO}(n)$, `soDiffMat` equals $R B_j(R)$. -/
theorem soDiffMat_eq_on_SO {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (j : Fin d) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    soDiffMat B L C j (R : Matrix (Fin n) (Fin n) ℝ) =
      (R : Matrix (Fin n) (Fin n) ℝ) * B j R := by
  rw [soDiffMat_def, truncSkewDiff_eq_on_SO hSkew hLip hC j R]

/-- On $\mathrm{SO}(n)$, `soDriftMat` equals $R B_{o,I}(R)$. -/
theorem soDriftMat_eq_on_SO {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    soDriftMat BoI B L C (R : Matrix (Fin n) (Fin n) ℝ) =
      (R : Matrix (Fin n) (Fin n) ℝ) * BoI R := by
  have hdiff : ∀ j : Fin d,
      truncSkewDiff B L C j (R : Matrix (Fin n) (Fin n) ℝ) = B j R :=
    fun j ↦ truncSkewDiff_eq_on_SO hSkew hLip hC j R
  rw [soDriftMat_def, truncSkewDrift_eq_on_SO hSkew hLip hC R]
  simp_rw [hdiff]
  rw [effectiveTangentDrift_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum]
  abel

private lemma norm_mul_sub_mul_le {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {BU BV LU LV : ℝ} (hBU : 0 ≤ BU) (hLU : 0 ≤ LU)
    (hU_bdd : ∀ A, ‖U A‖ ≤ BU) (hV_bdd : ∀ A, ‖V A‖ ≤ BV)
    (hU_lip : ∀ A₁ A₂, ‖U A₁ - U A₂‖ ≤ LU * ‖A₁ - A₂‖)
    (hV_lip : ∀ A₁ A₂, ‖V A₁ - V A₂‖ ≤ LV * ‖A₁ - A₂‖)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    ‖U A₁ * V A₁ - U A₂ * V A₂‖ ≤ (LU * BV + BU * LV) * ‖A₁ - A₂‖ := by
  have heq : U A₁ * V A₁ - U A₂ * V A₂ =
      (U A₁ - U A₂) * V A₁ + U A₂ * (V A₁ - V A₂) := by rw [sub_mul, mul_sub]; abel
  rw [heq]
  have h1 := (Matrix.frobenius_norm_mul (U A₁ - U A₂) (V A₁)).trans
    (mul_le_mul (hU_lip A₁ A₂) (hV_bdd A₁) (norm_nonneg _) (mul_nonneg hLU (norm_nonneg _)))
  have h2 := (Matrix.frobenius_norm_mul (U A₂) (V A₁ - V A₂)).trans
    (mul_le_mul (hU_bdd A₂) (hV_lip A₁ A₂) (norm_nonneg _) hBU)
  linarith [norm_add_le ((U A₁ - U A₂) * V A₁) (U A₂ * (V A₁ - V A₂))]

private lemma norm_rad_skewClamp_le {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {K : ℝ} (hK : 0 ≤ K) (M_lip : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖radCutoff n A • skewPart (mcShaneClampMatrix F K M_lip A)‖ ≤ (n : ℝ) * K := by
  rw [norm_smul, Real.norm_of_nonneg (radCutoff_nonneg n A)]
  have hsk := (norm_skewPart_le _).trans (norm_mcShaneClampMatrix_le F hK M_lip A)
  exact (mul_le_mul (radCutoff_le_one n A) hsk (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma norm_rad_skewClamp_sub_le {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {K M_lip : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M_lip) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    ‖radCutoff n A₁ • skewPart (mcShaneClampMatrix F K M_lip A₁) -
        radCutoff n A₂ • skewPart (mcShaneClampMatrix F K M_lip A₂)‖ ≤
      ((n : ℝ) * K + (n : ℝ) * M_lip) * ‖A₁ - A₂‖ := by
  let Z := fun A ↦ skewPart (mcShaneClampMatrix F K M_lip A)
  have heq : radCutoff n A₁ • Z A₁ - radCutoff n A₂ • Z A₂ =
      (radCutoff n A₁ - radCutoff n A₂) • Z A₁ + radCutoff n A₂ • (Z A₁ - Z A₂) := by
    rw [sub_smul, smul_sub]; abel
  rw [heq]
  have hZ_bdd : ‖Z A₁‖ ≤ (n : ℝ) * K :=
    (norm_skewPart_le _).trans (norm_mcShaneClampMatrix_le F hK M_lip A₁)
  have hZ_lip : ‖Z A₁ - Z A₂‖ ≤ (n : ℝ) * M_lip * ‖A₁ - A₂‖ := by
    dsimp only [Z]; rw [skewPart_sub]
    exact (norm_skewPart_le _).trans (norm_mcShaneClampMatrix_sub_le F K hM A₁ A₂)
  have h1 : ‖(radCutoff n A₁ - radCutoff n A₂) • Z A₁‖ ≤ ((n : ℝ) * K) * ‖A₁ - A₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hZ_bdd (abs_radCutoff_sub_le n A₁ A₂) (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg n) hK)
  have h2 : ‖radCutoff n A₂ • (Z A₁ - Z A₂)‖ ≤ ((n : ℝ) * M_lip) * ‖A₁ - A₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (radCutoff_nonneg n A₂)]
    exact (mul_le_mul (radCutoff_le_one n A₂) hZ_lip (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  linarith [norm_add_le ((radCutoff n A₁ - radCutoff n A₂) • Z A₁)
    (radCutoff n A₂ • (Z A₁ - Z A₂))]

private lemma norm_self_mul_rad_skewClamp_sub_le {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {K M_lip : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M_lip) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    ‖A₁ * (radCutoff n A₁ • skewPart (mcShaneClampMatrix F K M_lip A₁)) -
        A₂ * (radCutoff n A₂ • skewPart (mcShaneClampMatrix F K M_lip A₂))‖ ≤
      ((Real.sqrt n + 2) * ((n : ℝ) * K) +
        (Real.sqrt n + 1) * ((n : ℝ) * M_lip)) * ‖A₁ - A₂‖ := by
  have heq : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A * (radCutoff n A • skewPart (mcShaneClampMatrix F K M_lip A)) =
        (radCutoff n A • A) * skewPart (mcShaneClampMatrix F K M_lip A) := fun A ↦ by
    rw [Matrix.mul_smul, ← Matrix.smul_mul]
  rw [heq A₁, heq A₂]
  refine norm_mul_sub_mul_le (fun A ↦ radCutoff n A • A)
    (fun A ↦ skewPart (mcShaneClampMatrix F K M_lip A))
    (by positivity) (by positivity)
    (norm_radCutoff_smul_self_le n)
    (fun A ↦ (norm_skewPart_le _).trans (norm_mcShaneClampMatrix_le F hK M_lip A))
    (norm_radCutoff_smul_self_sub_le n)
    (fun X Y ↦ ?_) A₁ A₂
  rw [skewPart_sub]
  exact (norm_skewPart_le _).trans (norm_mcShaneClampMatrix_sub_le F K hM X Y)

private lemma soDiffVec_lip_const {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ L_j : ℝ, 0 ≤ L_j ∧ ∀ (j : Fin d) (x y : EuclideanSpace ℝ (Fin (n * n))),
      ‖soDiffVec B L C j x - soDiffVec B L C j y‖ ≤ L_j * ‖x - y‖ := by
  refine ⟨(Real.sqrt n + 2) * ((n : ℝ) * C) + (Real.sqrt n + 1) * ((n : ℝ) * L),
    by positivity, fun j x y ↦ ?_⟩
  rw [soDiffVec_def, soDiffVec_def, norm_matToVec_sub, soDiffMat_def, soDiffMat_def,
    truncSkewDiff_def]
  exact (norm_self_mul_rad_skewClamp_sub_le (fun R ↦ B j R) hC hL
    (vecToMat x) (vecToMat y)).trans_eq (by rw [norm_vecToMat_sub])

/-- Global Euclidean Lipschitz bound for `soDriftVec`. -/
theorem exists_lipschitz_soDriftVec {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ L_b : ℝ, 0 ≤ L_b ∧
      ∀ x y : EuclideanSpace ℝ (Fin (n * n)),
        ‖soDriftVec BoI B L C x - soDriftVec BoI B L C y‖ ≤ L_b * ‖x - y‖ := by
  let K_d := C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2
  let M_d := L + (d : ℝ) * C * L
  have hKd : 0 ≤ K_d := by positivity
  have hMd : 0 ≤ M_d := by positivity
  let L₁ := (Real.sqrt n + 2) * ((n : ℝ) * K_d) + (Real.sqrt n + 1) * ((n : ℝ) * M_d)
  let BU := (Real.sqrt n + 1) * ((n : ℝ) * C)
  let BV := (n : ℝ) * C
  let LU := (Real.sqrt n + 2) * ((n : ℝ) * C) + (Real.sqrt n + 1) * ((n : ℝ) * L)
  let LV := (n : ℝ) * C + (n : ℝ) * L
  let L_quad := LU * BV + BU * LV
  have hL_quad : 0 ≤ L_quad := by positivity
  have hquad : ∀ (j : Fin d) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ),
      ‖A₁ * (truncSkewDiff B L C j A₁) ^ 2 - A₂ * (truncSkewDiff B L C j A₂) ^ 2‖ ≤
        L_quad * ‖A₁ - A₂‖ := fun j A₁ A₂ ↦ by
    have heq : ∀ A : Matrix (Fin n) (Fin n) ℝ,
        A * (truncSkewDiff B L C j A) ^ 2 = soDiffMat B L C j A * truncSkewDiff B L C j A :=
      fun A ↦ by rw [soDiffMat_def, sq, Matrix.mul_assoc]
    rw [heq A₁, heq A₂]
    refine norm_mul_sub_mul_le (soDiffMat B L C j) (truncSkewDiff B L C j)
      (by positivity) (by positivity)
      (fun A ↦ ?_)
      (fun A ↦ by rw [truncSkewDiff_def]; exact norm_rad_skewClamp_le (fun R ↦ B j R) hC L A)
      (fun X Y ↦ by rw [soDiffMat_def, soDiffMat_def, truncSkewDiff_def]
                    exact norm_self_mul_rad_skewClamp_sub_le (fun R ↦ B j R) hC hL X Y)
      (fun X Y ↦ by rw [truncSkewDiff_def]
                    exact norm_rad_skewClamp_sub_le (fun R ↦ B j R) hC hL X Y) A₁ A₂
    rw [soDiffMat_def, truncSkewDiff_def, Matrix.mul_smul, ← Matrix.smul_mul]
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (norm_radCutoff_smul_self_le n A)
      ((norm_skewPart_le _).trans (norm_mcShaneClampMatrix_le (fun R ↦ B j R) hC L A))
      (norm_nonneg _) (by positivity))
  refine ⟨L₁ + (1 / 2 : ℝ) * (d : ℝ) * L_quad, by positivity, fun x y ↦ ?_⟩
  rw [soDriftVec_def, soDriftVec_def, norm_matToVec_sub]
  let A₁ := vecToMat x; let A₂ := vecToMat y
  have hsum_sub : (1 / 2 : ℝ) • ∑ j : Fin d, A₁ * (truncSkewDiff B L C j A₁) ^ 2 -
      (1 / 2 : ℝ) • ∑ j : Fin d, A₂ * (truncSkewDiff B L C j A₂) ^ 2 =
      (1 / 2 : ℝ) • ∑ j : Fin d,
        (A₁ * (truncSkewDiff B L C j A₁) ^ 2 - A₂ * (truncSkewDiff B L C j A₂) ^ 2) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hdiff : soDriftMat BoI B L C A₁ - soDriftMat BoI B L C A₂ =
      (A₁ * truncSkewDrift BoI B L C A₁ - A₂ * truncSkewDrift BoI B L C A₂) +
        (1 / 2 : ℝ) • ∑ j : Fin d,
          (A₁ * (truncSkewDiff B L C j A₁) ^ 2 - A₂ * (truncSkewDiff B L C j A₂) ^ 2) := by
    rw [soDriftMat_def, soDriftMat_def, ← hsum_sub]; abel
  have h1 : ‖A₁ * truncSkewDrift BoI B L C A₁ - A₂ * truncSkewDrift BoI B L C A₂‖ ≤
      L₁ * ‖A₁ - A₂‖ := by
    rw [truncSkewDrift_def]
    exact norm_self_mul_rad_skewClamp_sub_le
      (fun R ↦ effectiveTangentDrift BoI B R) hKd hMd A₁ A₂
  have h2 : ‖(1 / 2 : ℝ) • ∑ j : Fin d,
      (A₁ * (truncSkewDiff B L C j A₁) ^ 2 - A₂ * (truncSkewDiff B L C j A₂) ^ 2)‖ ≤
      (1 / 2 : ℝ) * (d : ℝ) * L_quad * ‖A₁ - A₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      (1 / 2 : ℝ) * ‖∑ j : Fin d,
          (A₁ * (truncSkewDiff B L C j A₁) ^ 2 - A₂ * (truncSkewDiff B L C j A₂) ^ 2)‖
        ≤ (1 / 2 : ℝ) * ∑ j : Fin d,
            ‖A₁ * (truncSkewDiff B L C j A₁) ^ 2 - A₂ * (truncSkewDiff B L C j A₂) ^ 2‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, L_quad * ‖A₁ - A₂‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hquad j A₁ A₂) (by norm_num)
      _ = (1 / 2 : ℝ) * (d : ℝ) * L_quad * ‖A₁ - A₂‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hdiff, ← norm_vecToMat_sub x y]
  linarith [norm_add_le (A₁ * truncSkewDrift BoI B L C A₁ - A₂ * truncSkewDrift BoI B L C A₂)
    ((1 / 2 : ℝ) • ∑ j : Fin d,
      (A₁ * (truncSkewDiff B L C j A₁) ^ 2 - A₂ * (truncSkewDiff B L C j A₂) ^ 2))]

/-- Global Euclidean sum-of-squares Lipschitz bound for `soDiffVec`. -/
theorem exists_lipschitz_soDiffVec {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ L_σ : ℝ, 0 ≤ L_σ ∧
      ∀ x y : EuclideanSpace ℝ (Fin (n * n)),
        ∑ j : Fin d, ‖soDiffVec B L C j x - soDiffVec B L C j y‖ ^ 2 ≤
          L_σ ^ 2 * ‖x - y‖ ^ 2 := by
  obtain ⟨L_j, hL_j, hlip⟩ := soDiffVec_lip_const B hL hC
  refine ⟨Real.sqrt d * L_j, by positivity, fun x y ↦ ?_⟩
  calc
    ∑ j : Fin d, ‖soDiffVec B L C j x - soDiffVec B L C j y‖ ^ 2
      ≤ ∑ _j : Fin d, L_j ^ 2 * ‖x - y‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hlip j x y) 2).trans_eq (mul_pow _ _ 2)
    _ = (d : ℝ) * (L_j ^ 2 * ‖x - y‖ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (Real.sqrt d * L_j) ^ 2 * ‖x - y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Joint `LipschitzWith` bound for `soDriftVec` and all `soDiffVec j`. -/
theorem exists_lipschitzWith_soDrift_soDiff {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ K : ℝ≥0, LipschitzWith K (soDriftVec BoI B L C) ∧
      ∀ j : Fin d, LipschitzWith K (soDiffVec B L C j) := by
  obtain ⟨L_b, hL_b, hdrift⟩ := exists_lipschitz_soDriftVec BoI B hL hC
  obtain ⟨L_j, _, hdiff⟩ := soDiffVec_lip_const B hL hC
  let K : ℝ≥0 := ⟨max L_b L_j, le_max_of_le_left hL_b⟩
  refine ⟨K, lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_,
    fun j ↦ lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_⟩
  · exact (hdrift x y).trans (mul_le_mul_of_nonneg_right (le_max_left L_b L_j) (norm_nonneg _))
  · exact (hdiff j x y).trans (mul_le_mul_of_nonneg_right (le_max_right L_b L_j) (norm_nonneg _))

end GloballyLipschitzExtension

section CoefficientAgreementInvariance

/-- `mcShaneClampMatrix F K M_lip` is continuous on `Matrix (Fin n) (Fin n) ℝ` when
`0 ≤ M_lip`. -/
theorem continuous_mcShaneClampMatrix {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ) {M_lip : ℝ} (hM : 0 ≤ M_lip) :
    Continuous (mcShaneClampMatrix F K M_lip) := by
  let g : EuclideanSpace ℝ (Fin (n * n)) → EuclideanSpace ℝ (Fin (n * n)) :=
    fun v ↦ matToVec (mcShaneClampMatrix F K M_lip (vecToMat v))
  have hLip : LipschitzWith ⟨(n : ℝ) * M_lip, mul_nonneg (Nat.cast_nonneg n) hM⟩ g := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun u v ↦ ?_
    change ‖matToVec (mcShaneClampMatrix F K M_lip (vecToMat u)) -
        matToVec (mcShaneClampMatrix F K M_lip (vecToMat v))‖ ≤
      ((n : ℝ) * M_lip) * ‖u - v‖
    rw [norm_matToVec_sub]
    exact (norm_mcShaneClampMatrix_sub_le F K hM (vecToMat u) (vecToMat v)).trans_eq
      (by rw [norm_vecToMat_sub])
  have hcomp : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      (vecToMatCLM n) (g (matToVecCLM n A))) :=
    (vecToMatCLM n).continuous.comp (hLip.continuous.comp (matToVecCLM n).continuous)
  refine hcomp.congr fun A ↦ ?_
  simp only [g, matToVecCLM_apply, vecToMatCLM_apply, vecToMat_matToVec]

/-- `mcShaneClampMatrix F K M_lip` is measurable on `Matrix (Fin n) (Fin n) ℝ` when
`0 ≤ M_lip`. -/
theorem measurable_mcShaneClampMatrix {n : ℕ}
    (F : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ) {M_lip : ℝ} (hM : 0 ≤ M_lip) :
    Measurable (mcShaneClampMatrix F K M_lip) :=
  (continuous_mcShaneClampMatrix F K hM).measurable

/-- Effective tangent drift agrees on `SO(n)` when `(BoI', B')` agrees with `(BoI, B)` on
`SO(n)`. -/
theorem effectiveTangentDrift_eq_of_eq_on_SO {n d : ℕ}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    effectiveTangentDrift BoI' B' Q = effectiveTangentDrift BoI B Q := by
  rw [effectiveTangentDrift_eq, effectiveTangentDrift_eq, hBoI_eq Q]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB_eq j Q]

/-- Tangent increment agrees on `SO(n)` when `(BoI', B')` agrees with `(BoI, B)` on
`SO(n)`. -/
theorem taspTangentIncrement_eq_of_eq_on_SO {n d : ℕ}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) (δ : ℝ) (dW : Fin d → ℝ) :
    taspTangentIncrement BoI' B' (Q : Matrix (Fin n) (Fin n) ℝ) δ dW =
      taspTangentIncrement BoI B Q δ dW := by
  rw [taspTangentIncrement_def, taspTangentIncrement_def,
    effectiveTangentDrift_eq_of_eq_on_SO hBoI_eq hB_eq Q]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB_eq j Q]

/-- Discrete S-TaSP iterates agree when `(BoI', B')` agrees with `(BoI, B)` on `SO(n)`. -/
theorem taspIterate_eq_of_eq_on_SO {n d : ℕ} {Ω : Type*}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    taspIterate BoI' B' R₀ T M W m ω = taspIterate BoI B R₀ T M W m ω := by
  induction m with
  | zero => simp [taspIterate_zero]
  | succ m ih =>
    rw [taspIterate_succ, taspIterate_succ, ih,
      taspTangentIncrement_eq_of_eq_on_SO hBoI_eq hB_eq (taspIterate BoI B R₀ T M W m ω)]

/-- Continuous-time S-TaSP trajectory agrees when `(BoI', B')` agrees with `(BoI, B)` on
`SO(n)`. -/
theorem taspTraj_eq_of_eq_on_SO {n d : ℕ} {Ω : Type*}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    taspTraj BoI' B' R₀ T M W t ω = taspTraj BoI B R₀ T M W t ω := by
  rw [taspTraj_def, taspTraj_def, taspIterate_eq_of_eq_on_SO hBoI_eq hB_eq]

/-- Intermediate Euler–Itô grid process agrees when `(BoI', B')` agrees with `(BoI, B)` on
`SO(n)`. -/
theorem eulerItoGridProcess_eq_of_eq_on_SO {n d : ℕ} {Ω : Type*}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    eulerItoGridProcess BoI' B' R₀ T M W t ω = eulerItoGridProcess BoI B R₀ T M W t ω := by
  rw [eulerItoGridProcess_def, eulerItoGridProcess_def]
  dsimp only
  have hR : ∀ k : ℕ,
      (taspIterate BoI' B' R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) =
        (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) := fun k ↦ by
    rw [taspIterate_eq_of_eq_on_SO hBoI_eq hB_eq]
  simp_rw [hR, hBoI_eq, hB_eq]

/-- Skew-tangent condition is preserved when `(BoI', B')` agrees with `(BoI, B)` on
`SO(n)`. -/
theorem isSkewTangentCoeff_of_eq_on_SO {n d : ℕ}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    (hSkew : IsSkewTangentCoeff BoI B) :
    IsSkewTangentCoeff BoI' B' := by
  intro Q
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [effectiveTangentDrift_eq_of_eq_on_SO hBoI_eq hB_eq Q]
    exact (hSkew Q).1
  · rw [hB_eq j Q]
    exact (hSkew Q).2 j

/-- Frobenius Lipschitz condition is preserved when `(BoI', B')` agrees with `(BoI, B)` on
`SO(n)`. -/
theorem isFrobeniusLipschitzCoeff_of_eq_on_SO {n d : ℕ}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    {L : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L) :
    IsFrobeniusLipschitzCoeff BoI' B' L := by
  refine ⟨hLip.1, fun Q₁ Q₂ ↦ ?_, fun j Q₁ Q₂ ↦ ?_⟩
  · rw [hBoI_eq Q₁, hBoI_eq Q₂]
    exact hLip.2.1 Q₁ Q₂
  · rw [hB_eq j Q₁, hB_eq j Q₂]
    exact hLip.2.2 j Q₁ Q₂

/-- Frobenius boundedness condition is preserved when `(BoI', B')` agrees with `(BoI, B)` on
`SO(n)`. -/
theorem isFrobeniusBoundedCoeff_of_eq_on_SO {n d : ℕ}
    {BoI BoI' : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B B' : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q)
    (hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q)
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C) :
    IsFrobeniusBoundedCoeff BoI' B' C := by
  refine ⟨hC.1, fun Q ↦ ?_, fun j Q ↦ ?_⟩
  · rw [hBoI_eq Q]
    exact hC.2.1 Q
  · rw [hB_eq j Q]
    exact hC.2.2 j Q

end CoefficientAgreementInvariance

end Papers.arxiv_2504_12650
