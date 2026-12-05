module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming
   Hu, "Inverse Continuous-Time Linear Quadratic Regulator: From Control Cost Matrix to Entire
   Cost Reconstruction", arXiv:2510.04083, https://arxiv.org/abs/2510.04083. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04083.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trajectory-Based Reconstruction of the Control Cost Matrix (Method 1, Theorem 1)

Formalizes Section 3 (Method 1) of `arXiv:2510.04083v1`
(`jssc-module.tex`, lines 248–317), reconstructing the unknown
control cost matrix $R \in \mathbb{S}^{m}_{++}$ in Problem 1a from the full trajectory of the
optimal feedback gain $K(t)$ on $[t_0, t_f]$ given known state and terminal cost matrices $Q, F$:

1. **Symmetry of `P * B * K` (`\label{equ:matrix_DRE_without_R}`)**:
   `Papers.«arxiv-2510.04083».isSymm_mul_mul_of_feedbackEq`.
2. **Trajectory Gramian `L₁` and Cross Integral `L₂` (`\label{equ:integral_unique_R}`)**:
   `Papers.«arxiv-2510.04083».gramFeedback`
   ($L_1 = \int_{t_0}^{t_f} K(s) K(s)^{\mathsf{T}}\,\mathrm{d}s$),
   `Papers.«arxiv-2510.04083».crossFeedback`
   ($L_2 = \int_{t_0}^{t_f} -K(s) P(s) B\,\mathrm{d}s$),
   symmetry and positive semidefiniteness of $L_1$, kernel characterization, row-independence
   invertibility equivalence, and consistency $L_1 R = L_2$.
3. **Well-Posedness, Column-Rank Necessity, and Solution Space
   (`\label{theorem:GivenFQ_R_wellposedness}`)**:
   - Uniqueness criterion (`existsUnique_problem1aSolutions_iff_isUnit`,
     `existsUnique_problem1aSolutions_iff_forall_transpose_mulVec_eq_zero`) and closed-form
     recovery $R = L_1^{-1} L_2$ (`eq_inv_gramFeedback_mul_crossFeedback_of_isUnit`).
   - Necessity of full column rank of $B$
     (`injective_mulVec_of_existsUnique_problem1aSolutions`,
     `rank_eq_of_existsUnique_problem1aSolutions`).
   - Particular symmetric solution $\bar{R}$ (`\label{equ:particular_solution_full_R}`,
     `particularFullR`) and full symmetric / positive-definite solution parametrization
     $R = \bar{R} + V_1 Z V_1^{\mathsf{T}}$ (`isSymm_and_mul_eq_iff_exists_particularFullR`,
     `mem_problem1aSolutions_iff_exists_particularFullR`).
   - Schur complement positive-definiteness criterion (`\label{equ:condition_Z_R_pd}`,
     `posDef_add_mul_mul_transpose_iff_schurComplement`).
4. **Concrete `Fin 2` Witnesses**:
   - `Papers.«arxiv-2510.04083».trajectory_R_reconstruction_fin2_fullRank_witness` and
     `Papers.«arxiv-2510.04083».trajectory_R_reconstruction_fin2_rankDeficient_witness`.

## Source correspondence

Corresponds to `arXiv:2510.04083v1` (`jssc-module.tex`,
lines 248–317):
- `\label{equ:matrix_DRE_without_R}`: `isSymm_mul_mul_of_feedbackEq`.
- `\label{equ:integral_unique_R}`: `gramFeedback`, `crossFeedback`,
  `isSymm_gramFeedback`, `posSemidef_gramFeedback`, `gramFeedback_mulVec_eq_zero_iff`,
  `isUnit_gramFeedback_iff`, `gramFeedback_mul_eq_crossFeedback`,
  `isSymm_gramFeedback_mul_crossFeedback_transpose`.
- `\label{theorem:GivenFQ_R_wellposedness}`: `eq_inv_gramFeedback_mul_crossFeedback_of_isUnit`,
  `existsUnique_problem1aSolutions_iff_isUnit`,
  `existsUnique_problem1aSolutions_iff_forall_transpose_mulVec_eq_zero`,
  `injective_mulVec_of_existsUnique_problem1aSolutions`,
  `rank_eq_of_existsUnique_problem1aSolutions`, `particularFullR`,
  `isSymm_particularFullR`, `mul_particularFullR_eq`,
  `isSymm_and_mul_eq_iff_exists_particularFullR`,
  `mem_problem1aSolutions_iff_exists_particularFullR`,
  `posDef_add_mul_mul_transpose_iff_schurComplement`.
-/

@[expose] public section

open Matrix MeasureTheory Set

namespace Papers.arxiv_2510_04083

/-! ### Private Algebraic and Interval-Integral Helpers -/

section PrivateHelpers

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma continuousOn_matrix_mul {X l m n : Type*} [TopologicalSpace X] [Fintype m]
    {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun t ↦ A t * B t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

private lemma continuousOn_matrix_mulVec {X m n : Type*} [TopologicalSpace X] [Fintype n]
    {A : X → Matrix m n ℝ} {v : X → n → ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) : ContinuousOn (fun t ↦ A t *ᵥ v t) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hA.prodMk hv)

private lemma intervalIntegrable_gram_entry {m n : ℕ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) (i j : Fin m) :
    IntervalIntegrable (fun s ↦ (K s * (K s)ᵀ) i j) volume t₀ t_f :=
  ((continuous_apply_apply i j).comp_continuousOn
    (continuousOn_matrix_mul hK (continuous_id.matrix_transpose.comp_continuousOn hK))
  ).intervalIntegrable_of_Icc ht

private lemma intervalIntegral_sum_univ {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {t₀ t_f : ℝ}
    (hf : ∀ i : ι, IntervalIntegrable (f i) volume t₀ t_f) :
    (∫ s in t₀..t_f, ∑ i : ι, f i s) = ∑ i : ι, ∫ s in t₀..t_f, f i s := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume t₀ t_f := by
      convert IntervalIntegrable.sum s fun j _ ↦ hf j using 1
      ext x; simp
    rw [intervalIntegral.integral_add (hf a) hsum_int, ih]

private lemma isSymm_backwardSylvesterSol_of_mem_problem1a {n m : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {t₀ t_f : ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hR_sol : R ∈ problem1aSolutions A B Q F K t₀ t_f) :
    ∀ t ∈ Icc t₀ t_f, (backwardSylvesterSol A Q B K F t₀ t_f t).IsSymm := by
  classical
  rcases mem_problem1aSolutions_iff.mp hR_sol with ⟨hR, hEq⟩
  have hPsylv := isBackwardSylvesterOn_backwardSylvesterSol (A := A) (Q := Q) (B := B) (F := F)
    ht hK
  have hPdre := isMatrixDREOn_of_isBackwardSylvesterOn hR.isUnit hPsylv hEq
  exact isSymm_of_isTimeVaryingMatrixDREOn continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ hR.isUnit) (fun _ _ ↦ hQ)
    (fun _ _ ↦ hR.isHermitian.isSymm) hPdre (by simpa using hF)

private lemma posSemidef_vecMulVec_self {m : ℕ} (u : Fin m → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [isHermitian_iff_isSymm]; ext i j; simp [Matrix.vecMulVec, mul_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    have hrewrite :
        ∑ i : Fin m, x i * ∑ j : Fin m, u i * u j * x j = (∑ i : Fin m, u i * x i) ^ 2 := by
      calc ∑ i : Fin m, x i * ∑ j : Fin m, u i * u j * x j
          = ∑ i : Fin m, (u i * x i) * ∑ j : Fin m, u j * x j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin m, u i * x i) * (∑ j : Fin m, u j * x j) := (Finset.sum_mul _ _ _).symm
        _ = (∑ i : Fin m, u i * x i) ^ 2 := (sq _).symm
    rw [hrewrite]
    exact sq_nonneg _

end PrivateHelpers

/-! ### 1. Symmetry of `P * B * K` in the Backward Sylvester Reformulation -/

section FeedbackSymmetry

/-- **Symmetry of `P * B * K`** (`\label{equ:matrix_DRE_without_R}`): if `P` is symmetric, `R` is
positive definite, and `Bᵀ * P = -R * K`, then `P * B * K = -(P * B * R⁻¹ * Bᵀ * P)` is
symmetric. -/
theorem isSymm_mul_mul_of_feedbackEq {n m : Type*} [Fintype n] [Fintype m]
    {P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hP : P.IsSymm) (hR : R.PosDef) (hEq : Bᵀ * P = -R * K) :
    (P * B * K).IsSymm := by
  classical
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hK : K = -(R⁻¹ * (Bᵀ * P)) := by
    have hmul := congrArg (R⁻¹ * ·) hEq
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R⁻¹ R K,
      Matrix.nonsing_inv_mul _ hRunit, Matrix.one_mul] at hmul
    rw [hmul, neg_neg]
  have hPBK : P * B * K = -(P * B * R⁻¹ * Bᵀ * P) := by
    rw [hK, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
  rw [hPBK, IsSymm, transpose_neg, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, hP.eq, hR.inv.isHermitian.isSymm.eq, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

end FeedbackSymmetry

/-! ### 2. Trajectory Gramian `L₁` and Cross Integral `L₂` -/

section TrajectoryIntegrals

variable {n m : ℕ}

/-- Trajectory Gramian $L_1 = \int_{t_0}^{t_f} K(s) K(s)^{\mathsf{T}}\,\mathrm{d}s$
(`\label{equ:integral_unique_R}`). -/
noncomputable def gramFeedback (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ s in t₀..t_f, (K s * (K s)ᵀ) i j

/-- Definitional formula for `Papers.«arxiv-2510.04083».gramFeedback`. -/
theorem gramFeedback_def (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    gramFeedback K t₀ t_f = Matrix.of fun i j ↦ ∫ s in t₀..t_f, (K s * (K s)ᵀ) i j := rfl

@[simp, grind =]
theorem gramFeedback_apply (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) (i j : Fin m) :
    gramFeedback K t₀ t_f i j = ∫ s in t₀..t_f, (K s * (K s)ᵀ) i j := rfl

/-- Trajectory cross-integral $L_2 = \int_{t_0}^{t_f} -K(s) P(s) B\,\mathrm{d}s$
(`\label{equ:integral_unique_R}`), where $P$ is `backwardSylvesterSol A Q B K F t₀ t_f`. -/
noncomputable def crossFeedback (A Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (t₀ t_f : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ s in t₀..t_f, (-(K s * backwardSylvesterSol A Q B K F t₀ t_f s * B)) i j

/-- Definitional formula for `Papers.«arxiv-2510.04083».crossFeedback`. -/
theorem crossFeedback_def (A Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (t₀ t_f : ℝ) :
    crossFeedback A Q B K F t₀ t_f =
      Matrix.of fun i j ↦
        ∫ s in t₀..t_f, (-(K s * backwardSylvesterSol A Q B K F t₀ t_f s * B)) i j := rfl

@[simp, grind =]
theorem crossFeedback_apply (A Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (t₀ t_f : ℝ)
    (i j : Fin m) :
    crossFeedback A Q B K F t₀ t_f i j =
      ∫ s in t₀..t_f, (-(K s * backwardSylvesterSol A Q B K F t₀ t_f s * B)) i j := rfl

/-- The trajectory Gramian `gramFeedback K t₀ t_f` is symmetric. -/
theorem isSymm_gramFeedback (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    (gramFeedback K t₀ t_f).IsSymm := by
  ext i j
  simp only [transpose_apply, gramFeedback_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← transpose_apply (K s * (K s)ᵀ) i j, transpose_mul, transpose_transpose]

/-- Quadratic-form identity for `gramFeedback K t₀ t_f`:
`v ⬝ᵥ (gramFeedback K t₀ t_f *ᵥ v) = ∫ s in t₀..t_f, ∑ j, ((K s)ᵀ *ᵥ v) j ^ 2`. -/
theorem dotProduct_gramFeedback_mulVec {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) (v : Fin m → ℝ) :
    v ⬝ᵥ (gramFeedback K t₀ t_f *ᵥ v) = ∫ s in t₀..t_f, ∑ j : Fin n, ((K s)ᵀ *ᵥ v) j ^ 2 := by
  have hint_inner : ∀ i : Fin m,
      IntervalIntegrable (fun s ↦ ∑ j : Fin m, v i * ((K s * (K s)ᵀ) i j * v j)) volume t₀ t_f := by
    intro i
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦
      ((intervalIntegrable_gram_entry ht hK i j).mul_const (v j)).const_mul (v i) using 1
    ext s; simp
  calc v ⬝ᵥ (gramFeedback K t₀ t_f *ᵥ v)
      = ∑ i : Fin m, ∑ j : Fin m, ∫ s in t₀..t_f, v i * ((K s * (K s)ᵀ) i j * v j) := by
          simp only [dotProduct, mulVec, gramFeedback_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun s _ ↦ by ring
    _ = ∫ s in t₀..t_f, ∑ i : Fin m, ∑ j : Fin m, v i * ((K s * (K s)ᵀ) i j * v j) := by
          simp_rw [← intervalIntegral_sum_univ
            fun j ↦ ((intervalIntegrable_gram_entry ht hK _ j).mul_const (v j)).const_mul _]
          rw [← intervalIntegral_sum_univ hint_inner]
    _ = ∫ s in t₀..t_f, ∑ j : Fin n, ((K s)ᵀ *ᵥ v) j ^ 2 := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hpt : ∑ i : Fin m, ∑ j : Fin m, v i * ((K s * (K s)ᵀ) i j * v j) =
              v ⬝ᵥ ((K s * (K s)ᵀ) *ᵥ v) := by
            simp only [dotProduct, mulVec, Finset.mul_sum]
          rw [hpt, ← mulVec_mulVec, ← transpose_mulVec_dotProduct (K s) v ((K s)ᵀ *ᵥ v)]
          simp only [dotProduct, sq]

/-- The trajectory Gramian `gramFeedback K t₀ t_f` is positive semidefinite whenever `t₀ ≤ t_f` and
`K` is continuous on `[t₀, t_f]`. -/
theorem posSemidef_gramFeedback {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hK : ContinuousOn K (Icc t₀ t_f)) :
    (gramFeedback K t₀ t_f).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (isSymm_gramFeedback K t₀ t_f), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_gramFeedback_mulVec ht hK v]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- **Kernel characterization of `gramFeedback`** (`\label{equ:integral_unique_R}`): for
`t₀ < t_f` and continuous `K` on `[t₀, t_f]`, `gramFeedback K t₀ t_f *ᵥ v = 0` iff
`(K t)ᵀ *ᵥ v = 0` for all `t ∈ [t₀, t_f]`. -/
theorem gramFeedback_mulVec_eq_zero_iff {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Icc t₀ t_f)) (v : Fin m → ℝ) :
    gramFeedback K t₀ t_f *ᵥ v = 0 ↔ ∀ t ∈ Icc t₀ t_f, (K t)ᵀ *ᵥ v = 0 := by
  constructor
  · intro hv
    have hquad0 : v ⬝ᵥ (gramFeedback K t₀ t_f *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [dotProduct_gramFeedback_mulVec ht.le hK v] at hquad0
    let g : ℝ → ℝ := fun s ↦ ∑ j : Fin n, ((K s)ᵀ *ᵥ v) j ^ 2
    have hKv_cont : ContinuousOn (fun s ↦ (K s)ᵀ *ᵥ v) (Icc t₀ t_f) :=
      continuousOn_matrix_mulVec (continuous_id.matrix_transpose.comp_continuousOn hK)
        continuousOn_const
    have hg_cont : ContinuousOn g (Icc t₀ t_f) := by
      have hterm : ∀ j : Fin n, ContinuousOn (fun s ↦ ((K s)ᵀ *ᵥ v) j ^ 2) (Icc t₀ t_f) :=
        fun j ↦ ((continuous_apply j).comp_continuousOn hKv_cont).pow 2
      change ContinuousOn (fun s ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)),
        ((K s)ᵀ *ᵥ v) j ^ 2) (Icc t₀ t_f)
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) continuousOn_const ?_
      intro a s ha ih
      convert (hterm a).add ih using 1
      ext x; simp [Finset.sum_insert ha]
    have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    intro t ht_mem
    by_contra hne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    have hpos : 0 < g t := lt_of_lt_of_le (sq_pos_iff.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (((K t)ᵀ *ᵥ v) j)) (Finset.mem_univ j₀))
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      ht continuousOn_const hg_cont (fun s _ ↦ hg_nn s) ⟨t, ht_mem, hpos⟩
    rw [intervalIntegral.integral_zero] at hlt
    exact hlt.ne' hquad0
  · intro hzero
    ext i
    simp only [mulVec, dotProduct, gramFeedback_apply, Pi.zero_apply]
    have hpull : ∀ j : Fin m, (∫ s in t₀..t_f, (K s * (K s)ᵀ) i j) * v j =
        ∫ s in t₀..t_f, (K s * (K s)ᵀ) i j * v j := fun j ↦
      (intervalIntegral.integral_mul_const (v j) _).symm
    simp_rw [hpull]
    rw [← intervalIntegral_sum_univ
      fun j ↦ (intervalIntegrable_gram_entry ht.le hK i j).mul_const (v j)]
    have heq0 : EqOn (fun s ↦ ∑ j : Fin m, (K s * (K s)ᵀ) i j * v j) 0 (uIcc t₀ t_f) := by
      rw [uIcc_of_le ht.le]; intro s hs
      have hcol : (K s * (K s)ᵀ) *ᵥ v = 0 := by rw [← mulVec_mulVec, hzero s hs, mulVec_zero]
      simpa [mulVec, dotProduct] using congrFun hcol i
    rw [intervalIntegral.integral_congr heq0]
    simp

/-- **Row-independence invertibility equivalence** (`\label{equ:integral_unique_R}`): for
`t₀ < t_f` and continuous `K` on `[t₀, t_f]`, `gramFeedback K t₀ t_f` is invertible iff the row
vectors of `K(t)` are linearly independent over `[t₀, t_f]`. -/
theorem isUnit_gramFeedback_iff {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hK : ContinuousOn K (Icc t₀ t_f)) :
    IsUnit (gramFeedback K t₀ t_f) ↔
      ∀ v : Fin m → ℝ, (∀ t ∈ Icc t₀ t_f, (K t)ᵀ *ᵥ v = 0) → v = 0 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (gramFeedback K t₀ t_f).mulVecLin ↔ _
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun v ↦ ?_
  change gramFeedback K t₀ t_f *ᵥ v = 0 → v = 0 ↔ _
  rw [gramFeedback_mulVec_eq_zero_iff ht hK v]

/-- **Integral consistency identity** (`\label{equ:integral_unique_R}`): any
`R ∈ problem1aSolutions A B Q F K t₀ t_f` satisfies
`gramFeedback K t₀ t_f * R = crossFeedback A Q B K F t₀ t_f`. -/
theorem gramFeedback_mul_eq_crossFeedback {A Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hR : R ∈ problem1aSolutions A B Q F K t₀ t_f) :
    gramFeedback K t₀ t_f * R = crossFeedback A Q B K F t₀ t_f := by
  rcases mem_problem1aSolutions_iff.mp hR with ⟨hR_pd, hEq⟩
  have hPsymm := isSymm_backwardSylvesterSol_of_mem_problem1a ht hQ hF hK hR
  ext i j
  rw [Matrix.mul_apply]
  simp only [gramFeedback_apply, crossFeedback_apply]
  have hpull : ∀ k : Fin m, (∫ s in t₀..t_f, (K s * (K s)ᵀ) i k) * R k j =
      ∫ s in t₀..t_f, (K s * (K s)ᵀ) i k * R k j := fun k ↦
    (intervalIntegral.integral_mul_const (R k j) _).symm
  rw [Finset.sum_congr rfl fun k _ ↦ hpull k]
  rw [← intervalIntegral_sum_univ
    fun k ↦ (intervalIntegrable_gram_entry ht hK i k).mul_const (R k j)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hPB : backwardSylvesterSol A Q B K F t₀ t_f s * B = -((K s)ᵀ * R) := by
    have htr := congrArg Matrix.transpose (hEq s hs)
    rw [transpose_mul, transpose_transpose, (hPsymm s hs).eq, transpose_mul, transpose_neg,
      hR_pd.isHermitian.isSymm.eq, Matrix.mul_neg] at htr
    exact htr
  have hmat : (K s * (K s)ᵀ) * R = -(K s * backwardSylvesterSol A Q B K F t₀ t_f s * B) := by
    calc (K s * (K s)ᵀ) * R = -(K s * (-((K s)ᵀ * R))) := by
          simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(K s * (backwardSylvesterSol A Q B K F t₀ t_f s * B)) := by rw [← hPB]
      _ = -(K s * backwardSylvesterSol A Q B K F t₀ t_f s * B) := by simp only [Matrix.mul_assoc]
  have hmat_ij := congrFun₂ hmat i j
  rw [Matrix.mul_apply] at hmat_ij
  exact hmat_ij

/-- Symmetry of `L₁ * L₂ᵀ` (equivalently `L₁ * L₂ᵀ = L₂ * L₁`) whenever Problem 1a is consistent.
-/
theorem isSymm_gramFeedback_mul_crossFeedback_transpose {A Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hne : (problem1aSolutions A B Q F K t₀ t_f).Nonempty) :
    (gramFeedback K t₀ t_f * (crossFeedback A Q B K F t₀ t_f)ᵀ).IsSymm := by
  obtain ⟨R_star, hR_star⟩ := hne
  have hR_star_pd : R_star.PosDef := (mem_problem1aSolutions_iff.mp hR_star).1
  have hL₁_symm := isSymm_gramFeedback K t₀ t_f
  have hcons := gramFeedback_mul_eq_crossFeedback ht hQ hF hK hR_star
  rw [← hcons, transpose_mul, hR_star_pd.isHermitian.isSymm.eq, hL₁_symm.eq, IsSymm,
    transpose_mul, transpose_mul, hL₁_symm.eq, hR_star_pd.isHermitian.isSymm.eq, Matrix.mul_assoc]

end TrajectoryIntegrals

/-! ### 3. Theorem 1: Well-Posedness, Column-Rank Necessity, and Solution Space -/

section Theorem1

variable {n m : ℕ}

/-- **Closed-form reconstruction `R = L₁⁻¹ * L₂`** (`\label{theorem:GivenFQ_R_wellposedness}`)
whenever `L₁ = gramFeedback K t₀ t_f` is nonsingular and `R ∈ problem1aSolutions A B Q F K t₀ t_f`.
-/
theorem eq_inv_gramFeedback_mul_crossFeedback_of_isUnit {A Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (ht : t₀ ≤ t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hL₁ : IsUnit (gramFeedback K t₀ t_f))
    (hR : R ∈ problem1aSolutions A B Q F K t₀ t_f) :
    R = (gramFeedback K t₀ t_f)⁻¹ * crossFeedback A Q B K F t₀ t_f := by
  have hdet : IsUnit (gramFeedback K t₀ t_f).det := (isUnit_iff_isUnit_det _).mp hL₁
  have hcons := gramFeedback_mul_eq_crossFeedback ht hQ hF hK hR
  calc R = ((gramFeedback K t₀ t_f)⁻¹ * gramFeedback K t₀ t_f) * R := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (gramFeedback K t₀ t_f)⁻¹ * (gramFeedback K t₀ t_f * R) := by rw [Matrix.mul_assoc]
    _ = (gramFeedback K t₀ t_f)⁻¹ * crossFeedback A Q B K F t₀ t_f := by rw [hcons]

/-- **Theorem 1, Part 1 (invertibility form)** (`\label{theorem:GivenFQ_R_wellposedness}`):
assuming `t₀ < t_f`, symmetric `Q, F`, continuous `K`, and consistency of Problem 1a, the control
cost matrix `R ∈ problem1aSolutions A B Q F K t₀ t_f` is unique iff `gramFeedback K t₀ t_f` is
invertible. -/
theorem existsUnique_problem1aSolutions_iff_isUnit {A Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hne : (problem1aSolutions A B Q F K t₀ t_f).Nonempty) :
    (∃! R, R ∈ problem1aSolutions A B Q F K t₀ t_f) ↔ IsUnit (gramFeedback K t₀ t_f) := by
  constructor
  · intro huniq
    rw [isUnit_gramFeedback_iff ht hK]
    intro u hu
    by_contra hu_ne
    obtain ⟨R_star, hR_star⟩ := hne
    rcases mem_problem1aSolutions_iff.mp hR_star with ⟨hR_star_pd, hR_star_eq⟩
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec u u
    let R' : Matrix (Fin m) (Fin m) ℝ := R_star + M
    have hR'_pd : R'.PosDef := hR_star_pd.add_posSemidef (posSemidef_vecMulVec_self u)
    have hMK : ∀ t ∈ Icc t₀ t_f, M * K t = 0 := fun t ht_mem ↦ by
      ext i j
      simp only [M, Matrix.mul_apply, Matrix.vecMulVec_apply]
      have hj := congrFun (hu t ht_mem) j
      simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hj
      calc ∑ k : Fin m, u i * u k * K t k j
          = u i * ∑ k : Fin m, K t k j * u k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [hj, mul_zero]
    have hR'_sol : R' ∈ problem1aSolutions A B Q F K t₀ t_f := by
      refine mem_problem1aSolutions_iff.mpr ⟨hR'_pd, fun t ht_mem ↦ ?_⟩
      rw [hR_star_eq t ht_mem]
      simp only [R', Matrix.neg_mul, Matrix.add_mul, hMK t ht_mem, add_zero]
    have hM0 : M = 0 := by simpa [R'] using huniq.unique hR'_sol hR_star
    apply hu_ne
    ext i
    have hii := congrFun₂ hM0 i i
    simpa [M, Matrix.vecMulVec_apply] using hii
  · intro hL₁
    obtain ⟨R₀, hR₀⟩ := hne
    refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
    rw [eq_inv_gramFeedback_mul_crossFeedback_of_isUnit ht.le hQ hF hK hL₁ hR,
      eq_inv_gramFeedback_mul_crossFeedback_of_isUnit ht.le hQ hF hK hL₁ hR₀]

/-- **Theorem 1, Part 1 (row-independence form)** (`\label{theorem:GivenFQ_R_wellposedness}`):
the control cost matrix `R ∈ problem1aSolutions A B Q F K t₀ t_f` is unique iff the row vectors of
`K(t)` are linearly independent over `[t₀, t_f]`. -/
theorem existsUnique_problem1aSolutions_iff_forall_transpose_mulVec_eq_zero
    {A Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hne : (problem1aSolutions A B Q F K t₀ t_f).Nonempty) :
    (∃! R, R ∈ problem1aSolutions A B Q F K t₀ t_f) ↔
      ∀ v : Fin m → ℝ, (∀ t ∈ Icc t₀ t_f, (K t)ᵀ *ᵥ v = 0) → v = 0 :=
  (existsUnique_problem1aSolutions_iff_isUnit ht hQ hF hK hne).trans
    (isUnit_gramFeedback_iff ht hK)

/-- **Theorem 1, Part 2 (column-rank necessity)** (`\label{theorem:GivenFQ_R_wellposedness}`):
if Problem 1a has a unique solution on `[t₀, t_f]` (`t₀ < t_f`), then `B` has injective `mulVec`.
-/
theorem injective_mulVec_of_existsUnique_problem1aSolutions {A Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (huniq : ∃! R, R ∈ problem1aSolutions A B Q F K t₀ t_f) :
    Function.Injective B.mulVec := by
  classical
  obtain ⟨R_star, hR_star, huniq_R⟩ := huniq
  rcases mem_problem1aSolutions_iff.mp hR_star with ⟨hR_star_pd, hR_star_eq⟩
  have hPsymm := isSymm_backwardSylvesterSol_of_mem_problem1a ht.le hQ hF hK hR_star
  have hR_star_det : IsUnit R_star.det := (isUnit_iff_isUnit_det R_star).mp hR_star_pd.isUnit
  have hrow := (existsUnique_problem1aSolutions_iff_forall_transpose_mulVec_eq_zero
    ht hQ hF hK ⟨R_star, hR_star⟩).mp ⟨R_star, hR_star, huniq_R⟩
  change Function.Injective B.mulVecLin
  rw [injective_iff_map_eq_zero]
  intro w hw
  change B *ᵥ w = 0 at hw
  let v : Fin m → ℝ := R_star *ᵥ w
  have hv_ker : ∀ t ∈ Icc t₀ t_f, (K t)ᵀ *ᵥ v = 0 := fun t ht_mem ↦ by
    have hKt : K t = -(R_star⁻¹ * (Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t)) := by
      have hmul := congrArg (R_star⁻¹ * ·) (hR_star_eq t ht_mem)
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R_star⁻¹ R_star (K t),
        Matrix.nonsing_inv_mul _ hR_star_det, Matrix.one_mul] at hmul
      rw [hmul, neg_neg]
    have hKtT : (K t)ᵀ = -(backwardSylvesterSol A Q B K F t₀ t_f t * B * R_star⁻¹) := by
      rw [hKt, transpose_neg, transpose_mul, transpose_mul, transpose_transpose,
        (hPsymm t ht_mem).eq, hR_star_pd.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hRinv_v : R_star⁻¹ *ᵥ v = w := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hR_star_det, one_mulVec]
    rw [hKtT, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hRinv_v, hw, mulVec_zero, neg_zero]
  exact hR_star_pd.mulVec_injective (by simpa [v] using hrow v hv_ker)

/-- **Theorem 1, Part 2 (rank form)** (`\label{theorem:GivenFQ_R_wellposedness}`):
if Problem 1a has a unique solution on `[t₀, t_f]` (`t₀ < t_f`), then `B.rank = m`. -/
theorem rank_eq_of_existsUnique_problem1aSolutions {A Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (huniq : ∃! R, R ∈ problem1aSolutions A B Q F K t₀ t_f) :
    B.rank = m := by
  have hBinj : Function.Injective B.mulVecLin :=
    injective_mulVec_of_existsUnique_problem1aSolutions ht hQ hF hK huniq
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, LinearMap.ker_eq_bot.mpr hBinj, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hB
  exact hB

/-- Particular symmetric solution $\bar{R} = L_1^{\dagger} L_2 + L_2^{\mathsf{T}} L_1^{\dagger} -
L_1^{\dagger} L_1 L_2^{\mathsf{T}} L_1^{\dagger}$ (`\label{equ:particular_solution_full_R}`). -/
noncomputable def particularFullR (L₁ L₂ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  L₁.pinv * L₂ + L₂ᵀ * L₁.pinv - L₁.pinv * L₁ * L₂ᵀ * L₁.pinv

/-- Definitional formula for `Papers.«arxiv-2510.04083».particularFullR`. -/
theorem particularFullR_def (L₁ L₂ : Matrix (Fin m) (Fin m) ℝ) :
    particularFullR L₁ L₂ =
      L₁.pinv * L₂ + L₂ᵀ * L₁.pinv - L₁.pinv * L₁ * L₂ᵀ * L₁.pinv := rfl

/-- Symmetry of `particularFullR L₁ L₂` (`\label{equ:particular_solution_full_R}`) when `L₁` is
symmetric and `L₁ * R_star = L₂` admits a symmetric solution `R_star`. -/
theorem isSymm_particularFullR {L₁ L₂ : Matrix (Fin m) (Fin m) ℝ}
    (hL₁ : L₁.IsSymm)
    (hcons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.IsSymm ∧ L₁ * R_star = L₂) :
    (particularFullR L₁ L₂).IsSymm := by
  obtain ⟨R_star, hR_star_symm, hR_star_eq⟩ := hcons
  have hpinv : L₁.pinv.IsSymm := isSymm_pinv hL₁
  have hL₂T : L₂ᵀ = R_star * L₁ := by
    rw [← hR_star_eq, transpose_mul, hR_star_symm.eq, hL₁.eq]
  have hproj1 : (L₁.pinv * L₁)ᵀ = L₁ * L₁.pinv := by rw [transpose_mul, hL₁.eq, hpinv.eq]
  have hproj2 : (L₁ * L₁.pinv)ᵀ = L₁.pinv * L₁ := by rw [transpose_mul, hpinv.eq, hL₁.eq]
  have hterm3 : (L₁.pinv * L₁ * L₂ᵀ * L₁.pinv)ᵀ = L₁.pinv * L₁ * L₂ᵀ * L₁.pinv := by
    have hrew : L₁.pinv * L₁ * L₂ᵀ * L₁.pinv = (L₁.pinv * L₁) * R_star * (L₁ * L₁.pinv) := by
      simp only [hL₂T, Matrix.mul_assoc]
    rw [hrew, transpose_mul ((L₁.pinv * L₁) * R_star) (L₁ * L₁.pinv),
      transpose_mul (L₁.pinv * L₁) R_star, hproj2, hR_star_symm.eq, hproj1]
    simp only [Matrix.mul_assoc]
  rw [particularFullR_def, IsSymm, transpose_sub, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, hpinv.eq, add_comm (L₂ᵀ * L₁.pinv), hterm3]

/-- `particularFullR L₁ L₂` solves `L₁ * particularFullR L₁ L₂ = L₂`
(`\label{equ:particular_solution_full_R}`) when `L₁` is symmetric and `L₁ * R_star = L₂` admits a
symmetric solution `R_star`. -/
theorem mul_particularFullR_eq {L₁ L₂ : Matrix (Fin m) (Fin m) ℝ}
    (_hL₁ : L₁.IsSymm)
    (hcons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.IsSymm ∧ L₁ * R_star = L₂) :
    L₁ * particularFullR L₁ L₂ = L₂ := by
  obtain ⟨R_star, _, hR_star_eq⟩ := hcons
  have hL₁_pinv_L₂ : L₁ * L₁.pinv * L₂ = L₂ := by
    rw [← hR_star_eq, ← Matrix.mul_assoc (L₁ * L₁.pinv) L₁ R_star, Matrix.mul_pinv_mul_self]
  rw [particularFullR_def, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc L₁ L₁.pinv L₂,
    hL₁_pinv_L₂, ← Matrix.mul_assoc L₁ (L₁.pinv * L₁ * L₂ᵀ) L₁.pinv,
    ← Matrix.mul_assoc L₁ (L₁.pinv * L₁) L₂ᵀ, ← Matrix.mul_assoc L₁ L₁.pinv L₁,
    Matrix.mul_pinv_mul_self, Matrix.mul_assoc L₁ L₂ᵀ L₁.pinv, add_sub_cancel_right]

/-- **Theorem 1, Part 3 (general symmetric solution space)**
(`\label{theorem:GivenFQ_R_wellposedness}`, `\label{equ:particular_solution_full_R}`):
given a basis `V₁ : Matrix (Fin m) (Fin k) ℝ` of `LinearMap.ker L₁.mulVecLin`, a matrix `R`
satisfies `R.IsSymm ∧ L₁ * R = L₂` iff `R = particularFullR L₁ L₂ + V₁ * Z * V₁ᵀ` for some
symmetric `Z : Matrix (Fin k) (Fin k) ℝ`. -/
theorem isSymm_and_mul_eq_iff_exists_particularFullR {k : ℕ}
    {L₁ L₂ : Matrix (Fin m) (Fin m) ℝ} {V₁ : Matrix (Fin m) (Fin k) ℝ}
    (hL₁ : L₁.IsSymm)
    (hcons : ∃ R_star : Matrix (Fin m) (Fin m) ℝ, R_star.IsSymm ∧ L₁ * R_star = L₂)
    (hV₁_range : LinearMap.range V₁.mulVecLin = LinearMap.ker L₁.mulVecLin)
    (hV₁_inj : Function.Injective V₁.mulVec) (R : Matrix (Fin m) (Fin m) ℝ) :
    (R.IsSymm ∧ L₁ * R = L₂) ↔
      ∃ Z : Matrix (Fin k) (Fin k) ℝ, Z.IsSymm ∧ R = particularFullR L₁ L₂ + V₁ * Z * V₁ᵀ := by
  classical
  have hRbar_symm := isSymm_particularFullR hL₁ hcons
  have hRbar_eq := mul_particularFullR_eq hL₁ hcons
  have hL₁V₁ : L₁ * V₁ = 0 := by
    ext i j
    have hmem : V₁ *ᵥ Pi.single j 1 ∈ LinearMap.ker L₁.mulVecLin :=
      hV₁_range ▸ ⟨Pi.single j 1, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply] at hmem
    simpa [Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ] using congrFun hmem i
  constructor
  · rintro ⟨hR_symm, hR_eq⟩
    let M : Matrix (Fin m) (Fin m) ℝ := R - particularFullR L₁ L₂
    have hM_symm : M.IsSymm := hR_symm.sub hRbar_symm
    have hL₁M : L₁ * M = 0 := by rw [Matrix.mul_sub, hR_eq, hRbar_eq, sub_self]
    have hcol_mem : ∀ j : Fin m, M.col j ∈ LinearMap.range V₁.mulVecLin := fun j ↦ by
      rw [hV₁_range, LinearMap.mem_ker, mulVecLin_apply]; ext i
      simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using congrFun₂ hL₁M i j
    choose y hy using hcol_mem
    let Y : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun j r ↦ y j r
    have hV₁YT : V₁ * Yᵀ = M := by
      ext i j
      simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply, Y] using congrFun (hy j) i
    have hGram_unit : IsUnit (V₁ᵀ * V₁) := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V₁).mpr hV₁_inj
    let G : Matrix (Fin k) (Fin m) ℝ := (V₁ᵀ * V₁)⁻¹ * V₁ᵀ
    have hGV₁ : G * V₁ = 1 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hGram_unit)]
    let Z : Matrix (Fin k) (Fin k) ℝ := G * M * Gᵀ
    have hZ_symm : Z.IsSymm := by
      simp only [Z, IsSymm, transpose_mul, transpose_transpose, hM_symm.eq, Matrix.mul_assoc]
    have hV₁GM : V₁ * G * M = M := by
      calc V₁ * G * M = V₁ * (G * V₁) * Yᵀ := by rw [← hV₁YT]; simp only [Matrix.mul_assoc]
        _ = M := by rw [hGV₁, Matrix.mul_one, hV₁YT]
    have hMGT : M * Gᵀ * V₁ᵀ = M := by
      have htr := congrArg Matrix.transpose hV₁GM
      rw [transpose_mul (V₁ * G) M, transpose_mul V₁ G, hM_symm.eq] at htr
      exact (Matrix.mul_assoc M Gᵀ V₁ᵀ).trans htr
    refine ⟨Z, hZ_symm, ?_⟩
    have hV₁ZV₁T : V₁ * Z * V₁ᵀ = M := by
      calc V₁ * Z * V₁ᵀ = (V₁ * G * M) * Gᵀ * V₁ᵀ := by simp only [Z, Matrix.mul_assoc]
        _ = M := by rw [hV₁GM, hMGT]
    rw [hV₁ZV₁T]; simp [M]
  · rintro ⟨Z, hZ_symm, rfl⟩
    refine ⟨hRbar_symm.add ?_, ?_⟩
    · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hZ_symm.eq, Matrix.mul_assoc]
    · rw [Matrix.mul_add, hRbar_eq, ← Matrix.mul_assoc L₁ (V₁ * Z) V₁ᵀ,
        ← Matrix.mul_assoc L₁ V₁ Z, hL₁V₁, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- **Theorem 1, Part 3 (Problem 1a solution space $\mathcal{U}_R$)**
(`\label{theorem:GivenFQ_R_wellposedness}`): assuming `t₀ < t_f`, symmetric `Q, F`, continuous `K`,
consistency of Problem 1a, and a basis `V₁` of `LinearMap.ker (gramFeedback K t₀ t_f).mulVecLin`,
`R ∈ problem1aSolutions A B Q F K t₀ t_f` iff `R.PosDef` and
`R = particularFullR (gramFeedback K t₀ t_f) (crossFeedback A Q B K F t₀ t_f) + V₁ * Z * V₁ᵀ` for
some symmetric `Z`. -/
theorem mem_problem1aSolutions_iff_exists_particularFullR {k : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {V₁ : Matrix (Fin m) (Fin k) ℝ} {t₀ t_f : ℝ}
    (ht : t₀ < t_f) (hQ : Q.IsSymm) (hF : F.IsSymm) (hK : ContinuousOn K (Icc t₀ t_f))
    (hne : (problem1aSolutions A B Q F K t₀ t_f).Nonempty)
    (hV₁_range : LinearMap.range V₁.mulVecLin = LinearMap.ker (gramFeedback K t₀ t_f).mulVecLin)
    (hV₁_inj : Function.Injective V₁.mulVec) (R : Matrix (Fin m) (Fin m) ℝ) :
    R ∈ problem1aSolutions A B Q F K t₀ t_f ↔
      R.PosDef ∧ ∃ Z : Matrix (Fin k) (Fin k) ℝ, Z.IsSymm ∧
        R = particularFullR (gramFeedback K t₀ t_f) (crossFeedback A Q B K F t₀ t_f) +
          V₁ * Z * V₁ᵀ := by
  obtain ⟨R_star, hR_star⟩ := hne
  rcases mem_problem1aSolutions_iff.mp hR_star with ⟨hR_star_pd, hR_star_eq⟩
  have hcons : ∃ R₀ : Matrix (Fin m) (Fin m) ℝ, R₀.IsSymm ∧
      gramFeedback K t₀ t_f * R₀ = crossFeedback A Q B K F t₀ t_f :=
    ⟨R_star, hR_star_pd.isHermitian.isSymm,
      gramFeedback_mul_eq_crossFeedback ht.le hQ hF hK hR_star⟩
  have hL₁_symm := isSymm_gramFeedback K t₀ t_f
  constructor
  · intro hR
    have hR_pd : R.PosDef := (mem_problem1aSolutions_iff.mp hR).1
    exact ⟨hR_pd, (isSymm_and_mul_eq_iff_exists_particularFullR hL₁_symm hcons hV₁_range hV₁_inj
      R).mp ⟨hR_pd.isHermitian.isSymm, gramFeedback_mul_eq_crossFeedback ht.le hQ hF hK hR⟩⟩
  · rintro ⟨hR_pd, hZ_ex⟩
    obtain ⟨hR_symm, hL₁R⟩ := (isSymm_and_mul_eq_iff_exists_particularFullR hL₁_symm hcons
      hV₁_range hV₁_inj R).mpr hZ_ex
    have hL₁_diff : gramFeedback K t₀ t_f * (R - R_star) = 0 := by
      rw [Matrix.mul_sub, hL₁R, gramFeedback_mul_eq_crossFeedback ht.le hQ hF hK hR_star, sub_self]
    have hKT_diff : ∀ t ∈ Icc t₀ t_f, (K t)ᵀ * (R - R_star) = 0 := fun t ht_mem ↦ by
      ext i j
      have hcol : gramFeedback K t₀ t_f *ᵥ (R - R_star).col j = 0 := by
        ext r
        simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using congrFun₂ hL₁_diff r j
      have hKt_col := (gramFeedback_mulVec_eq_zero_iff ht hK ((R - R_star).col j)).mp hcol t ht_mem
      simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using congrFun hKt_col i
    refine mem_problem1aSolutions_iff.mpr ⟨hR_pd, fun t ht_mem ↦ ?_⟩
    have hdiff_K : (R - R_star) * K t = 0 := by
      have htr := congrArg Matrix.transpose (hKT_diff t ht_mem)
      rwa [transpose_mul, transpose_transpose, (hR_symm.sub hR_star_pd.isHermitian.isSymm).eq,
        transpose_zero] at htr
    have hRK : R * K t = R_star * K t := sub_eq_zero.mp (by rwa [Matrix.sub_mul] at hdiff_K)
    rw [hR_star_eq t ht_mem, Matrix.neg_mul, ← hRK, ← Matrix.neg_mul]

/-- **Theorem 1, Part 4 (Schur complement positive-definiteness criterion)**
(`\label{theorem:GivenFQ_R_wellposedness}`, `\label{equ:condition_Z_R_pd}`):
given `R_bar ≻ 0`, orthonormal matrices `V₁ : Matrix (Fin m) (Fin k) ℝ` and
`V₂ : Matrix (Fin m) (Fin l) ℝ` with `k + l = m`, `V₁ᵀ * V₁ = 1`, `V₂ᵀ * V₂ = 1`, `V₁ᵀ * V₂ = 0`,
and symmetric `Z`, `R_bar + V₁ * Z * V₁ᵀ` is positive definite iff
`Z + V₁ᵀ * R_bar * V₁ - (V₁ᵀ * R_bar * V₂) * (V₂ᵀ * R_bar * V₂)⁻¹ * (V₂ᵀ * R_bar * V₁)` is
positive definite. -/
theorem posDef_add_mul_mul_transpose_iff_schurComplement {k l : ℕ}
    {R_bar : Matrix (Fin m) (Fin m) ℝ} {V₁ : Matrix (Fin m) (Fin k) ℝ}
    {V₂ : Matrix (Fin m) (Fin l) ℝ} {Z : Matrix (Fin k) (Fin k) ℝ}
    (hkl : k + l = m) (hR_bar : R_bar.PosDef)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0) (_hZ : Z.IsSymm) :
    (R_bar + V₁ * Z * V₁ᵀ).PosDef ↔
      (Z + V₁ᵀ * R_bar * V₁ -
        (V₁ᵀ * R_bar * V₂) * (V₂ᵀ * R_bar * V₂)⁻¹ * (V₂ᵀ * R_bar * V₁)).PosDef := by
  have hV₂₁ : V₂ᵀ * V₁ = 0 := by
    have htr := congrArg Matrix.transpose hV₁₂
    rwa [transpose_mul, transpose_transpose, transpose_zero] at htr
  let U₁ : Matrix (Fin m) (Fin k ⊕ Fin l) ℝ :=
    Matrix.of fun i x ↦ match x with
      | Sum.inl a => V₁ i a
      | Sum.inr b => V₂ i b
  have hU₁TU₁ : U₁ᵀ * U₁ = 1 := by
    ext (a | b) (a' | b')
    · simpa [U₁, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hV₁ a a'
    · simpa [U₁, Matrix.mul_apply] using congrFun₂ hV₁₂ a b'
    · simpa [U₁, Matrix.mul_apply] using congrFun₂ hV₂₁ b a'
    · simpa [U₁, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hV₂ b b'
  let e : Fin k ⊕ Fin l ≃ Fin m := finSumFinEquiv.trans (finCongr hkl)
  let W : Matrix (Fin m) (Fin m) ℝ := U₁.submatrix id e.symm
  have hWTW : Wᵀ * W = 1 := by
    ext i j
    simpa [W, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
      congrFun₂ hU₁TU₁ (e.symm i) (e.symm j)
  have hWWT : W * Wᵀ = 1 := mul_eq_one_comm.mp hWTW
  have hU₁U₁T : U₁ * U₁ᵀ = 1 := by
    ext i j
    have hij := congrFun₂ hWWT i j
    have hsum : ∑ x : Fin k ⊕ Fin l, U₁ i x * U₁ j x = ∑ x : Fin m, W i x * W j x :=
      (Equiv.sum_comp e.symm fun x ↦ U₁ i x * U₁ j x).symm
    simpa [W, Matrix.mul_apply, Matrix.one_apply] using hsum.trans hij
  have hU₁_vecMul : Function.Injective U₁.vecMul := fun x y hxy ↦ by
    have h1 := congrArg (fun w ↦ w ᵥ* U₁ᵀ) hxy
    simpa [Matrix.vecMul_vecMul, hU₁U₁T, Matrix.vecMul_one] using h1
  have hU₁T_vecMul : Function.Injective U₁ᵀ.vecMul := fun x y hxy ↦ by
    have h1 := congrArg (fun w ↦ w ᵥ* U₁) hxy
    simpa [Matrix.vecMul_vecMul, hU₁TU₁, Matrix.vecMul_one] using h1
  let R : Matrix (Fin m) (Fin m) ℝ := R_bar + V₁ * Z * V₁ᵀ
  have hcong : R.PosDef ↔ (U₁ᵀ * R * U₁).PosDef := by
    refine ⟨fun hR ↦ ?_, fun hU ↦ ?_⟩
    · simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hR.mul_mul_conjTranspose_same hU₁T_vecMul
    · have hU2 : (U₁ * (U₁ᵀ * R * U₁) * U₁ᵀ).PosDef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          hU.mul_mul_conjTranspose_same hU₁_vecMul
      have hback : U₁ * (U₁ᵀ * R * U₁) * U₁ᵀ = R := by
        calc U₁ * (U₁ᵀ * R * U₁) * U₁ᵀ = (U₁ * U₁ᵀ) * R * (U₁ * U₁ᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = R := by rw [hU₁U₁T, Matrix.one_mul, Matrix.mul_one]
      rwa [hback] at hU2
  have hRbar_symm : R_barᵀ = R_bar := hR_bar.isHermitian.isSymm.eq
  have htr_eq : (V₁ᵀ * R_bar * V₂)ᵀ = V₂ᵀ * R_bar * V₁ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hRbar_symm, Matrix.mul_assoc]
  have hU₁TV₁ : ∀ (x : Fin k ⊕ Fin l) (c : Fin k),
      (U₁ᵀ * V₁) x c = match x with
        | Sum.inl a => (1 : Matrix (Fin k) (Fin k) ℝ) a c
        | Sum.inr _ => 0 := by
    intro x c; cases x with
    | inl a => simpa [U₁, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hV₁ a c
    | inr b => simpa [U₁, Matrix.mul_apply] using congrFun₂ hV₂₁ b c
  have hU₁RbarU₁ : U₁ᵀ * R_bar * U₁ =
      fromBlocks (V₁ᵀ * R_bar * V₁) (V₁ᵀ * R_bar * V₂)
        (V₁ᵀ * R_bar * V₂)ᵀ (V₂ᵀ * R_bar * V₂) := by
    ext (a | b) (a' | b')
    · rfl
    · rfl
    · rw [fromBlocks_apply₂₁, htr_eq]; rfl
    · rfl
  have hU₁VZVU₁ : (U₁ᵀ * V₁) * Z * (U₁ᵀ * V₁)ᵀ =
      fromBlocks Z (0 : Matrix (Fin k) (Fin l) ℝ) 0 0 := by
    have h1Z1 : (1 : Matrix (Fin k) (Fin k) ℝ) * Z * (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ = Z := by simp
    ext (a | b) (a' | b')
    · simp only [fromBlocks_apply₁₁, Matrix.mul_apply, transpose_apply, hU₁TV₁]
      simpa only [Matrix.mul_apply, transpose_apply] using congrFun₂ h1Z1 a a'
    · simp only [fromBlocks_apply₁₂, Matrix.mul_apply, transpose_apply, hU₁TV₁, mul_zero,
        Finset.sum_const_zero]
      rfl
    · simp only [fromBlocks_apply₂₁, Matrix.mul_apply, transpose_apply, hU₁TV₁, zero_mul,
        Finset.sum_const_zero]
      rfl
    · simp only [fromBlocks_apply₂₂, Matrix.mul_apply, transpose_apply, hU₁TV₁, mul_zero,
        zero_mul, Finset.sum_const_zero]
      rfl
  have hblock_eq : U₁ᵀ * R * U₁ =
      fromBlocks (Z + V₁ᵀ * R_bar * V₁) (V₁ᵀ * R_bar * V₂)
        (V₁ᵀ * R_bar * V₂)ᵀ (V₂ᵀ * R_bar * V₂) := by
    have hsplit : U₁ᵀ * R * U₁ = U₁ᵀ * R_bar * U₁ + (U₁ᵀ * V₁) * Z * (U₁ᵀ * V₁)ᵀ := by
      simp only [R, Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc]
    rw [hsplit, hU₁RbarU₁, hU₁VZVU₁]
    ext (a | b) (a' | b') <;> simp [add_comm]
  have hV₂_inj : Function.Injective V₂.mulVec := fun x y hxy ↦ by
    have h1 := congrArg (V₂ᵀ *ᵥ ·) hxy
    simpa [mulVec_mulVec, hV₂, one_mulVec] using h1
  have hV₂RbarV₂ : (V₂ᵀ * R_bar * V₂).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR_bar.conjTranspose_mul_mul_same hV₂_inj
  rw [hcong, hblock_eq, Matrix.posDef_fromBlocks_iff_schurComplement₂₂, htr_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hV₂RbarV₂, h⟩⟩

end Theorem1

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- **Concrete full-rank `Fin 2` trajectory reconstruction witness**:
for $A = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$, $B = F = I_2$, $Q = 0$, and
$K(t) = -(2 - t)^{-1} I_2$ on $[0, 1]$, $L_1 = \frac{1}{2} I_2$ is invertible, Problem 1a has a
unique solution, and $L_1^{-1} L_2 = I_2$. -/
theorem trajectory_R_reconstruction_fin2_fullRank_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ -((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    gramFeedback K 0 1 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsUnit (gramFeedback K 0 1) ∧
      (∃! R, R ∈ problem1aSolutions A 1 0 1 K 0 1) ∧
      (gramFeedback K 0 1)⁻¹ * crossFeedback A 0 1 K 1 0 1 = 1 := by
  intro A K
  have hCont : ContinuousOn K (Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
        fun t ht ↦ show (2 : ℝ) - t ≠ 0 by linarith [ht.2]
    exact (hinv.smul continuousOn_const).neg
  have hftc : ∫ s in (0 : ℝ)..1, (2 - s)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ (2 - u)⁻¹) ((2 - s)⁻¹ ^ 2) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hne : 2 - s ≠ 0 := by linarith [hs.2]
      have hd : HasDerivAt (fun u : ℝ ↦ 2 - u) (-1 : ℝ) s :=
        ((hasDerivAt_id' s).const_sub (2 : ℝ)).congr_deriv (by norm_num)
      refine (hd.inv hne).congr_deriv ?_
      field_simp [hne]
    have hint : IntervalIntegrable (fun s : ℝ ↦ (2 - s)⁻¹ ^ 2) volume 0 1 :=
      ((((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
        fun s hs ↦ show (2 : ℝ) - s ≠ 0 by linarith [hs.2]).pow 2).intervalIntegrable_of_Icc
        zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num
  have hL₁ : gramFeedback K 0 1 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [gramFeedback_apply, Matrix.smul_apply, smul_eq_mul]
    have hfun : EqOn (fun s ↦ (K s * (K s)ᵀ) i j)
        (fun s ↦ (2 - s)⁻¹ ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) (uIcc (0 : ℝ) 1) :=
      fun s _ ↦ by simp [K, smul_smul, sq]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_mul_const, hftc]
  have hL₁_unit : IsUnit (gramFeedback K 0 1) := by
    rw [hL₁]
    exact Units.isUnit ⟨(1 / 2 : ℝ) • 1, (2 : ℝ) • 1, by simp [smul_smul], by simp [smul_smul]⟩
  have hOneSol : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ problem1aSolutions A 1 0 1 K 0 1 :=
    (inverseLQR_preliminaries_fin2_witnesses).2.2.2.2.1
  exact ⟨hL₁, hL₁_unit,
    (existsUnique_problem1aSolutions_iff_isUnit zero_lt_one isSymm_zero isSymm_one hCont
      ⟨1, hOneSol⟩).mpr hL₁_unit,
    (eq_inv_gramFeedback_mul_crossFeedback_of_isUnit zero_le_one isSymm_zero isSymm_one hCont
      hL₁_unit hOneSol).symm⟩

/-- **Concrete rank-deficient `Fin 2` witness (`B = diag(1, 0)`)**:
for $A = 0$, $B = Q = F = \mathrm{diag}(1, 0)$, and $K(t) = \mathrm{diag}(-1, 0)$
on $[0, 1]$:
1. $L_1 = L_2 = \mathrm{diag}(1, 0)$ and $\bar{R} = \mathrm{diag}(1, 0)$;
2. `problem1aSolutions` consists of all $\mathrm{diag}(1, z)$ with $z > 0$;
3. The Schur complement criterion holds on orthonormal columns $V_1 = e_2$, $V_2 = e_1$ with
   $\bar{R}_{\mathrm{pd}} = I_2$. -/
theorem trajectory_R_reconstruction_fin2_rankDeficient_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-1, 0]
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    gramFeedback K 0 1 = Matrix.diagonal ![1, 0] ∧
      crossFeedback 0 Q B K F 0 1 = Matrix.diagonal ![1, 0] ∧
      particularFullR (gramFeedback K 0 1) (crossFeedback 0 Q B K F 0 1) =
        Matrix.diagonal ![1, 0] ∧
      Matrix.diagonal ![(1 : ℝ), 2] ∈ problem1aSolutions 0 B Q F K 0 1 ∧
      Matrix.diagonal ![(1 : ℝ), 0] ∉ problem1aSolutions 0 B Q F K 0 1 ∧
      V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧
      ∀ Z : Matrix (Fin 1) (Fin 1) ℝ, Z.IsSymm →
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) + V₁ * Z * V₁ᵀ).PosDef ↔ (Z + 1).PosDef) := by
  intro B Q F K V₁ V₂
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hP_sylv : IsBackwardSylvesterOn (0 : Matrix (Fin 2) (Fin 2) ℝ) Q B K (fun _ ↦ D₁) 0 1 := by
    rw [isBackwardSylvesterOn_iff]; intro t _
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) D₁).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, B, Q, K]
  have hP_sol : ∀ t ∈ Icc (0 : ℝ) 1,
      backwardSylvesterSol (0 : Matrix (Fin 2) (Fin 2) ℝ) Q B K F 0 1 t = D₁ := fun t ht ↦
    (eqOn_backwardSylvesterSol zero_le_one continuousOn_const rfl hP_sylv ht).symm
  have hL₁ : gramFeedback K 0 1 = D₁ := by
    ext i j
    simp only [gramFeedback_apply]
    have hfun : EqOn (fun s ↦ (K s * (K s)ᵀ) i j) (fun _ ↦ D₁ i j) (uIcc (0 : ℝ) 1) := fun s _ ↦ by
      fin_cases i <;> fin_cases j <;> simp [K, D₁]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_const]; simp
  have hL₂ : crossFeedback 0 Q B K F 0 1 = D₁ := by
    ext i j
    simp only [crossFeedback_apply]
    have hfun : EqOn (fun s ↦ (-(K s * backwardSylvesterSol 0 Q B K F 0 1 s * B)) i j)
        (fun _ ↦ D₁ i j) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; intro s hs; dsimp only; rw [hP_sol s hs]
      fin_cases i <;> fin_cases j <;> simp [K, B, D₁]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_const]; simp
  have hpinv : D₁.pinv = D₁ := pinv_eq_iff_isMoorePenroseInverse.mpr ⟨
    by ext i j; fin_cases i <;> fin_cases j <;> simp [D₁],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [D₁],
    by rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [D₁],
    by rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [D₁]⟩
  have hRbar : particularFullR (gramFeedback K 0 1) (crossFeedback 0 Q B K F 0 1) = D₁ := by
    rw [particularFullR_def, hL₁, hL₂, hpinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁]
  have hR2 : Matrix.diagonal ![(1 : ℝ), 2] ∈ problem1aSolutions 0 B Q F K 0 1 := by
    refine mem_problem1aSolutions_iff.mpr
      ⟨PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num), fun t ht ↦ ?_⟩
    rw [hP_sol t ht]; ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, B, K]
  have hR0 : D₁ ∉ problem1aSolutions 0 B Q F K 0 1 := fun hmem ↦ by
    have hpos := (mem_problem1aSolutions_iff.mp hmem).1.diag_pos (i := (1 : Fin 2))
    simp [D₁] at hpos
  have hV₁V₁ : V₁ᵀ * V₁ = 1 := by ext i j; fin_cases i; fin_cases j; simp [V₁, Matrix.mul_apply]
  have hV₂V₂ : V₂ᵀ * V₂ = 1 := by ext i j; fin_cases i; fin_cases j; simp [V₂, Matrix.mul_apply]
  have hV₁V₂ : V₁ᵀ * V₂ = 0 := by ext i j; fin_cases i; fin_cases j; simp [V₁, V₂, Matrix.mul_apply]
  have hSchur : ∀ Z : Matrix (Fin 1) (Fin 1) ℝ, Z.IsSymm →
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) + V₁ * Z * V₁ᵀ).PosDef ↔ (Z + 1).PosDef) := by
    intro Z hZ
    have h1 : V₁ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * V₁ = 1 := by rw [Matrix.mul_one, hV₁V₁]
    have h2 : V₁ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * V₂ = 0 := by rw [Matrix.mul_one, hV₁V₂]
    rw [posDef_add_mul_mul_transpose_iff_schurComplement (by decide : 1 + 1 = 2)
      PosDef.one hV₁V₁ hV₂V₂ hV₁V₂ hZ, h1, h2]
    simp
  exact ⟨hL₁, hL₂, hRbar, hR2, hR0, hV₁V₁, hV₂V₂, hV₁V₂, hSchur⟩

end Witnesses

end Papers.arxiv_2510_04083
