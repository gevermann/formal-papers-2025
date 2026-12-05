module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.CounterexampleModels
public import Papers.arxiv_2512_22697.RemainingAndComparison

import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples for Conditional Mean, Radius Scaling, and Restricted Eigenvalue Assumptions

This module establishes Counterexamples 1--3 on canonical matrix, compact-SVD, and
probability-measure carriers (satisfying all standing and stated local assumptions of
`arXiv:2512.22697v1`) under standard Lean axioms:

1. `Papers.arxiv_2512_22697.counterexample_nonzero_cond_mean_projected_mse`: endogenous IV law
   with $\mathbb{E}[\varepsilon^* \mid W] = 0$ and positive conditional variance refuting universal
   constants in uncentered Lemma 3 (`A_proofs.tex:128-134`) and Theorem 1.
2. `Papers.arxiv_2512_22697.counterexample_missing_radius_sq_projected_and_remaining_mse`:
   rational $(40, 9, 41)$ PCA-2SLS perturbation refuting omitted $B^2$ simultaneously in Theorem
   1 and Theorem 2.
3. `Papers.arxiv_2512_22697.counterexample_restricted_eigenvalue_high_dim_zero`: high-dimensional
   low-noise system where both full and thin overlap matrices have rank $m > k$, forcing
   $\lambda_{\min}(R_k^\top R_k) = 0$ (`¬ HasRestrictedEigenvalue` in
   `\label{ass:full-column-rank}`).

## Source correspondence

Backs Errata entries 1--3 in `README.md#formalization-notes` against `arXiv:2512.22697v1`.
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### Private Euclidean, Measure, and Householder Helpers -/

private theorem mul_toEuclideanLin {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private theorem integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

private theorem singularValue_one_zero {r : ℕ} (hr : 1 ≤ r) :
    (1 : Matrix (Fin r) (Fin r) ℝ).singularValue 0 = 1 := by
  simpa [Matrix.diagonal_one] using
    singularValue_diagonal_of_antitone (r := r) (d := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      antitone_const ⟨0, hr⟩

private theorem hasRestrictedEigenvalue_one :
    HasRestrictedEigenvalue (le_refl 1) (le_refl 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 1 := by
  rw [hasRestrictedEigenvalue_iff]
  have htr : rowTruncate (le_refl 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [rowTruncate_apply, Matrix.one_apply]
  rw [minGramEigenvalue_def, htr, Nat.sub_self, singularValue_one_zero (le_refl 1)]; norm_num

private noncomputable def householderOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  let u : Fin n → ℝ := fun _ ↦ 1 / Real.sqrt n
  let w : Fin n → ℝ := fun i ↦ u i - if i.1 = 0 then 1 else 0
  1 - (1 / (1 - 1 / Real.sqrt n)) • Matrix.vecMulVec w w

private theorem householderOnes_mem_orthogonal {n : ℕ} (hn : 4 ≤ n) :
    householderOnes n ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ∀ i : Fin n, householderOnes n i ⟨0, by omega⟩ = 1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 2 ^ 2 ≤ n))
  have hden_pos : 0 < 1 - 1 / Real.sqrt n := by
    have hlt : 1 / Real.sqrt n < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hsub_pos : 0 < Real.sqrt n - 1 := by linarith
  let u : Fin n → ℝ := fun _ ↦ 1 / Real.sqrt n
  let w : Fin n → ℝ := fun i ↦ u i - if i.1 = 0 then 1 else 0
  let α : ℝ := 1 / (1 - 1 / Real.sqrt n)
  have hw_sq : ∑ a : Fin n, w a * w a = 2 * (1 - 1 / Real.sqrt n) := by
    let h0 : Fin n := ⟨0, by omega⟩
    have hsum_u : ∑ a : Fin n, (1 / Real.sqrt n) ^ 2 = 1 := by
      simp [Real.sq_sqrt hn_pos.le, hn_pos.ne']
    have hexp : ∀ a : Fin n, w a * w a =
        (1 / Real.sqrt n) ^ 2 - 2 * (if a = h0 then 1 / Real.sqrt n else 0) +
          (if a = h0 then 1 else 0) := fun a ↦ by
      have ha : (a.1 = 0) ↔ (a = h0) := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp only [w, u, ha]; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_u]
    simp; ring
  have hsym : (householderOnes n)ᵀ = householderOnes n := by
    ext i j; simp [householderOnes, Matrix.one_apply, eq_comm, Matrix.vecMulVec_apply, mul_comm]
  have hsq : (householderOnes n)ᵀ * householderOnes n = 1 := by
    rw [hsym]; ext i j
    have hmul : (Matrix.vecMulVec w w * Matrix.vecMulVec w w) i j =
        (∑ a : Fin n, w a * w a) * (w i * w j) := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ a : Fin n, w i * w a * (w a * w j)
          = ∑ a : Fin n, (w a * w a) * (w i * w j) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ a : Fin n, w a * w a) * (w i * w j) := (Finset.sum_mul _ _ _).symm
    change ((1 - α • Matrix.vecMulVec w w) * (1 - α • Matrix.vecMulVec w w)) i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, hmul, hw_sq, Matrix.vecMulVec_apply,
      smul_eq_mul]
    have hcancel : α * α * (2 * (1 - 1 / Real.sqrt n) * (w i * w j)) =
        2 * (α * (w i * w j)) := by dsimp [α]; field_simp [hden_pos.ne']
    linarith
  refine ⟨by rw [Matrix.mem_orthogonalGroup_iff']; exact hsq, fun i ↦ ?_⟩
  change (1 - α • Matrix.vecMulVec w w) i ⟨0, by omega⟩ = 1 / Real.sqrt n
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, α, w, u, ↓reduceIte]
  have hstep : 1 / (1 - 1 / Real.sqrt n) *
      ((1 / Real.sqrt n - if i.1 = 0 then 1 else 0) * (1 / Real.sqrt n - 1)) =
      -(1 / Real.sqrt n - if i.1 = 0 then 1 else 0) := by
    field_simp [hden_pos.ne', hsub_pos.ne', hn_pos.ne']; ring
  rw [hstep]; split_ifs <;> ring

/-! ### 1. Nonzero Conditional Mean Under Endogeneity (Lemma 3 and Theorem 1) -/

/-- **Counterexample 1 (`\label{ass:var_bounded}`, Lemma 3, and Theorem `\label{thm:pub}`)**:
On an endogenous joint linear IV model where $W$ is fixed, $\mathbb{E}[\varepsilon^* \mid W] = 0$,
and conditioning on the positive-probability event $\{X_{\mathrm{joint}} = X\}$ yields an
independent bounded disturbance law `ℙ_cond` with strictly positive conditional variance and all
standing and local assumptions of Lemma 3 and Theorem 1 (except `HasZeroMeanDisturbance`), no
universal constant $C > 0$ bounds the conditional projected MSE in either Lemma 3 or Theorem 1. -/
theorem counterexample_nonzero_cond_mean_projected_mse (C : ℝ) (_ : 0 < C) :
    ∃ (m : ℕ) (σBar : ℝ) (X W H_X H_W : Matrix (Fin (2 * m)) (Fin 2) ℝ)
      (DX DW DXhat DWhat : Matrix.CompactSVD (2 * m) 2 1) (A_L A_R : Matrix (Fin 1) (Fin 1) ℝ)
      (βStar : EuclideanSpace ℝ (Fin 2)) (ℙ_joint : Measure (Bool × (Fin (2 * m) → Bool)))
      (X_joint : Bool × (Fin (2 * m) → Bool) → Matrix (Fin (2 * m)) (Fin 2) ℝ)
      (ε_joint : Bool × (Fin (2 * m) → Bool) → EuclideanSpace ℝ (Fin (2 * m)))
      (ℙ_cond : Measure (Fin (2 * m) → Bool))
      (ε_cond : (Fin (2 * m) → Bool) → EuclideanSpace ℝ (Fin (2 * m))),
      2 ≤ m ∧ σBar = m ∧ IsProbabilityMeasure ℙ_joint ∧ ℙ_joint {ω | X_joint ω = X} = 1 / 2 ∧
      (∀ i : Fin (2 * m), ∫ ω, ε_joint ω i ∂ℙ_joint = 0) ∧
      (∀ b : Fin (2 * m) → Bool, X_joint (true, b) = X ∧ ε_joint (true, b) = ε_cond b) ∧
      IsIndepBoundedDisturbance ℙ_cond ε_cond σBar ∧
      (∀ i : Fin (2 * m), 0 < ∫ b, (ε_cond b i - ∫ b', ε_cond b' i ∂ℙ_cond) ^ 2 ∂ℙ_cond) ∧
      IsBoundedMinNormTarget X βStar βStar 1 ∧ ‖βStar‖ = 1 ∧
      IsLowRankIVPair X W 1 1 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
      IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DWhat (W + H_W) ∧
      HasFullSubspaceOverlap DW.U DX.U ∧ HasLowNoiseToSignal X H_X W H_W 1 1 (1 / 10) ∧
      HasRestrictedEigenvalue (le_refl 1) (le_refl 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 1 ∧
      A_L = 1 ∧ A_R = Matrix.diagonal DXhat.s ∧ IsPosDiagWeights A_L A_R ∧
      C * (((weightedCorr DWhat.U DXhat.U A_L A_R).singularValue 0 ^ 2)⁻¹ * ‖βStar‖ ^ 2 *
          (Matrix.spectralNorm (oracleWeightedCorr DX DW -
              weightedCorr DWhat.U DXhat.U A_L A_R) ^ 2 +
            Matrix.spectralNorm (DX.Vᵀ - DXhat.Vᵀ) ^ 2 *
              Matrix.spectralNorm (weightedCorr DWhat.U DXhat.U A_L A_R) ^ 2 +
            Matrix.spectralNorm (DWhat.U - DW.U) ^ 2 * X.singularValue 0 ^ 2) +
          σBar ^ 2 / (weightedCorr DWhat.U DXhat.U A_L A_R).singularValue 0 ^ 2) <
        ∫ b, ‖(piRow DXhat.V (weightedCorr DWhat.U DXhat.U A_L A_R)).toEuclideanLin
          (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R
            (X.toEuclideanLin βStar + ε_cond b) - βStar)‖ ^ 2 ∂ℙ_cond ∧
      C * (weightingBiasTerm X H_X W H_W DX DWhat.U DXhat.U A_L A_R 1 +
          conditioningBiasTerm X H_X DWhat.U DXhat.U A_L A_R 1 +
          varianceBoundTerm DWhat.U DXhat.U A_L A_R σBar
            (weightedCorr DWhat.U DXhat.U A_L A_R).rank 1) <
        ∫ b, ‖(piRow DXhat.V (weightedCorr DWhat.U DXhat.U A_L A_R)).toEuclideanLin
          (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R
            (X.toEuclideanLin βStar + ε_cond b) - βStar)‖ ^ 2 ∂ℙ_cond := by
  let m : ℕ := max 2 (Nat.ceil (2 * C) + 1)
  have hm : 2 ≤ m := le_max_left _ _
  have hmC : 2 * C + 1 ≤ (m : ℝ) := by
    have h1 : (Nat.ceil (2 * C) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith [Nat.le_ceil (2 * C)]
  let n : ℕ := 2 * m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let σBar : ℝ := m
  have hσ_pos : 0 < σBar := by dsimp [σBar]; exact_mod_cast (by omega : 0 < m)
  obtain ⟨hH_orth, hH_col0⟩ := householderOnes_mem_orthogonal (n := n) (by omega)
  let sFull : Fin (min n 2) → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  have hs_nn : ∀ i, 0 ≤ sFull i := fun i ↦ by dsimp [sFull]; split_ifs <;> norm_num
  have hs_ant : Antitone sFull := fun a b hab ↦ by
    dsimp [sFull]; split_ifs with hb ha
    · exact le_rfl
    · exfalso; exact ha (by omega)
    · exact zero_le_one
    · exact le_rfl
  let F : Matrix.FullSVD n 2 := ⟨householderOnes n, sFull, 1⟩
  let X : Matrix (Fin n) (Fin 2) ℝ := F.eval
  have hF : F.IsFullSVD X :=
    (Matrix.FullSVD.isFullSVD_iff _ _).mpr ⟨hH_orth, Submonoid.one_mem _, hs_nn, hs_ant, rfl⟩
  have hr1 : 1 ≤ min n 2 := by omega
  let DX : Matrix.CompactSVD n 2 1 :=
    ⟨(householderOnes n).submatrix id (Fin.castLE (by omega : 1 ≤ n)),
      fun _ ↦ 1, coordBasis 2 1 (by decide)⟩
  have hDX_trunc : IsTruncatedCompactSVD DX X := isTruncatedCompactSVD_iff.mpr
    ⟨F, hr1, hF, rfl, by ext i; fin_cases i; simp [DX, F, sFull], by simp [DX, F, coordBasis_def]⟩
  have hH_ortho_cols : DX.U.IsOrthonormalCols := hDX_trunc.isOrthonormalCols_U
  have hDX_eval : X = DX.eval := by
    ext i j
    have hX : X i j = (F.U * F.sigmaMatrix) i j := by
      simp only [X, F, Matrix.FullSVD.eval_def, Matrix.transpose_one, Matrix.mul_one]
    rw [hX, Matrix.mul_apply, Matrix.CompactSVD.eval_apply, Fin.sum_univ_one]
    fin_cases j
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, F, sFull, DX, coordBasis_apply]; rfl
      · intro a _ ha
        simp [Matrix.FullSVD.sigmaMatrix_apply, show a.1 ≠ 0 from fun h ↦ ha (Fin.ext h)]
      · simp
    · have hV1 : DX.V ((fun i : Fin 2 ↦ i) ⟨1, by decide⟩) 0 = 0 := by simp [DX, coordBasis_apply]
      rw [hV1, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : a.1 = 1
      · simp [F, sFull, ha]
      · simp [ha]
  have hDX : IsRankCompactSVD DX X := isRankCompactSVD_iff.mpr
    ⟨(Matrix.CompactSVD.isCompactSVD_def DX X).mpr
      ⟨hH_ortho_cols, isOrthonormalCols_coordBasis _, fun _ ↦ zero_le_one, hDX_eval⟩,
      antitone_const, fun _ ↦ zero_lt_one⟩
  have hX_ne : X ≠ 0 := fun h0 ↦ by have hrk := hDX.rank_eq; rw [h0, Matrix.rank_zero] at hrk; omega
  let βStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hβ_norm : ‖βStar‖ = 1 := by
    have hsq1 : ‖βStar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [βStar]
    nlinarith [norm_nonneg βStar]
  have hβ : IsBoundedMinNormTarget X βStar βStar 1 := by
    rw [isBoundedMinNormTarget_iff]
    refine ⟨rfl, fun β hXβ ↦ ?_, zero_lt_one, hβ_norm.le⟩
    have hUtX : DX.Uᵀ * X = (coordBasis 2 1 (by decide))ᵀ := by
      nth_rw 1 [hDX_eval]
      rw [Matrix.CompactSVD.eval_def, Matrix.diagonal_one, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.isOrthonormalCols_iff.mp hH_ortho_cols, Matrix.one_mul]
    have h0_eq : β.ofLp 0 = 1 := by
      have hlin := congrArg DX.Uᵀ.toEuclideanLin hXβ
      rw [← mul_toEuclideanLin, ← mul_toEuclideanLin, hUtX] at hlin
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hlin
      change ((coordBasis 2 1 (by decide))ᵀ *ᵥ β.ofLp) 0 =
        ((coordBasis 2 1 (by decide))ᵀ *ᵥ βStar.ofLp) 0 at hc
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, βStar] using hc
    have hsq : (1 : ℝ) ^ 2 ≤ ‖β‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0_eq, norm_one]
      nlinarith [sq_nonneg ‖β.ofLp 1‖]
    rw [hβ_norm]; exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg β) (by simpa only [sq] using hsq)
  let ℙ_cond : Measure (Fin n → Bool) := boolPiMeasure n
  let g_cond : Bool → ℝ := fun b ↦ if b then σBar else 0
  let ε_cond : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
    fun b ↦ WithLp.toLp 2 (fun i ↦ g_cond (b i))
  let ℙ_joint : Measure (Bool × (Fin n → Bool)) := uniformBoolMeasure.prod ℙ_cond
  let X_joint : Bool × (Fin n → Bool) → Matrix (Fin n) (Fin 2) ℝ :=
    fun ω ↦ if ω.1 then X else (2 : ℝ) • X
  let ε_joint : Bool × (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ (if ω.1 then (1 : ℝ) else -1) • ε_cond ω.2
  have hX2_ne : (2 : ℝ) • X ≠ X := fun h ↦ hX_ne (by
    have hsub : (2 : ℝ) • X - (1 : ℝ) • X = 0 := by rw [one_smul, h, sub_self]
    rwa [← sub_smul, show (2 : ℝ) - 1 = 1 by ring, one_smul] at hsub)
  have hprob_event : ℙ_joint {ω | X_joint ω = X} = 1 / 2 := by
    have hev : {ω : Bool × (Fin n → Bool) | X_joint ω = X} = {true} ×ˢ Set.univ := by
      ext ⟨s, b⟩; cases s <;> simp [X_joint, hX2_ne]
    rw [hev, Measure.prod_prod]; simp [uniformBoolMeasure_def]
  have hmg : Measurable g_cond := Measurable.of_discrete
  have hmean_joint : ∀ i : Fin n, ∫ ω, ε_joint ω i ∂ℙ_joint = 0 := fun i ↦ by
    let f1 : Bool → ℝ := fun s ↦ if s then 1 else -1
    let f2 : (Fin n → Bool) → ℝ := fun b ↦ g_cond (b i)
    rw [show (fun ω : Bool × (Fin n → Bool) ↦ ε_joint ω i) = fun ω ↦ f1 ω.1 * f2 ω.2 by
        ext ⟨s, b⟩; cases s <;> simp [ε_joint, ε_cond, f1, f2],
      show ℙ_joint = uniformBoolMeasure.prod ℙ_cond from rfl,
      integral_prod_mul (f := f1) (g := f2), integral_uniformBoolMeasure]
    simp [f1]
  have hindep_cond : IsIndepBoundedDisturbance ℙ_cond ε_cond σBar :=
    isIndepBoundedDisturbance_boolPi n g_cond hσ_pos.le
      (by simp [g_cond]; nlinarith [sq_nonneg σBar])
  obtain ⟨_, _, hindep_pi, _, _⟩ := isIndepBoundedDisturbance_iff.mp hindep_cond
  have hvar_pos : ∀ i : Fin n,
      0 < ∫ b, (ε_cond b i - ∫ b', ε_cond b' i ∂ℙ_cond) ^ 2 ∂ℙ_cond := fun i ↦ by
    have hm1 : ∫ b', ε_cond b' i ∂ℙ_cond = σBar / 2 := by
      simpa [ε_cond, g_cond] using integral_coord_boolPi g_cond i
    rw [hm1]; change 0 < ∫ b, (g_cond (b i) - σBar / 2) ^ 2 ∂boolPiMeasure n
    rw [integral_coord_boolPi (n := n) (fun x ↦ (g_cond x - σBar / 2) ^ 2) i]
    simp only [g_cond, ↓reduceIte, Bool.false_eq_true]
    rw [show (σBar - σBar / 2) ^ 2 + (0 - σBar / 2) ^ 2 = σBar ^ 2 / 2 by ring]; positivity
  have hUtU : DX.Uᵀ * DX.U = 1 := Matrix.isOrthonormalCols_iff.mp hH_ortho_cols
  have hover : HasFullSubspaceOverlap DX.U DX.U := by
    rw [hasFullSubspaceOverlap_iff, hUtU, Matrix.rank_one, Fintype.card_fin]
  have hX_sv0 : X.singularValue 0 = 1 := (hDX.s_eq_singularValue 0).symm
  let A_L : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A_R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal DX.s
  have hAR_eq : A_R = 1 := by ext i j; fin_cases i; fin_cases j; rfl
  have hweights : IsPosDiagWeights A_L A_R :=
    isPosDiagWeights_iff.mpr ⟨⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, Matrix.diagonal_one.symm⟩,
      ⟨DX.s, hDX.s_pos, rfl⟩⟩
  have hΔ : weightedCorr DX.U DX.U A_L A_R = 1 := by
    rw [weightedCorr_def, hAR_eq, Matrix.one_mul, Matrix.mul_one, hUtU]
  have horacle_eq : oracleWeightedCorr DX DX = 1 := by
    rw [oracleWeightedCorr_def, hUtU, show Matrix.diagonal DX.s = 1 from hAR_eq, Matrix.mul_one]
  have hrow_norm : ∀ b : Fin n → Bool,
      ‖(piRow DX.V (weightedCorr DX.U DX.U A_L A_R)).toEuclideanLin
        (ccrEstimator DX.U DX.U DX.V A_L A_R (X.toEuclideanLin βStar + ε_cond b) - βStar)‖ ^ 2 =
      (1 / (n : ℝ)) * (∑ i : Fin n, g_cond (b i)) ^ 2 := fun b ↦ by
    have hPcheck : ccrRegressor DX.U DX.U DX.V A_L A_R = X := by
      rw [ccrRegressor_def, hΔ, hDX_eval, Matrix.CompactSVD.eval_def,
        show Matrix.diagonal DX.s = 1 from hAR_eq]
    have hpinvX : X.pinv = DX.V * DX.Uᵀ := by
      rw [hDX.pinv_eq, show Matrix.diagonal (fun i : Fin 1 ↦ (DX.s i)⁻¹) = 1 by
        ext i j; fin_cases i; fin_cases j; simp [DX], Matrix.mul_one]
    have hpiRow : piRow DX.V (weightedCorr DX.U DX.U A_L A_R) = DX.V * DX.Vᵀ := by
      rw [piRow_def, hΔ, rowProj_eq_one_of_rank_eq (by simp), Matrix.mul_one]
    have hVtV : DX.Vᵀ * DX.V = 1 := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_coordBasis _)
    have hest : ccrEstimator DX.U DX.U DX.V A_L A_R (X.toEuclideanLin βStar + ε_cond b) - βStar =
        (DX.V * DX.Uᵀ).toEuclideanLin (ε_cond b) := by
      rw [ccrEstimator_def, hPcheck, map_add, ← mul_toEuclideanLin, ← rowProj_def,
        ← hβ.eq_rowProj_beta0, hpinvX, add_sub_cancel_left]
    have hproj : (DX.V * DX.Vᵀ).toEuclideanLin ((DX.V * DX.Uᵀ).toEuclideanLin (ε_cond b)) =
        DX.V.toEuclideanLin (DX.Uᵀ.toEuclideanLin (ε_cond b)) := by
      rw [← mul_toEuclideanLin, show (DX.V * DX.Vᵀ) * (DX.V * DX.Uᵀ) = DX.V * DX.Uᵀ by
        calc (DX.V * DX.Vᵀ) * (DX.V * DX.Uᵀ) = DX.V * (DX.Vᵀ * DX.V) * DX.Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = DX.V * DX.Uᵀ := by rw [hVtV, Matrix.mul_one], mul_toEuclideanLin]
    rw [hpiRow, hest, hproj, (isOrthonormalCols_coordBasis _).norm_toEuclideanLin,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have hc : (DX.Uᵀ.toEuclideanLin (ε_cond b)).ofLp 0 =
        (1 / Real.sqrt n) * ∑ i : Fin n, g_cond (b i) := by
      change (DX.Uᵀ *ᵥ (ε_cond b).ofLp) 0 = _
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change DX.U i 0 * g_cond (b i) = _; rw [show DX.U i 0 = 1 / Real.sqrt n from hH_col0 i]
    rw [hc, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  have hint_lhs : (2 * (m : ℝ) + 1) / 4 * σBar ^ 2 =
      ∫ b, ‖(piRow DX.V (weightedCorr DX.U DX.U A_L A_R)).toEuclideanLin
        (ccrEstimator DX.U DX.U DX.V A_L A_R
          (X.toEuclideanLin βStar + ε_cond b) - βStar)‖ ^ 2 ∂ℙ_cond := by
    simp_rw [hrow_norm]; rw [integral_const_mul]
    have hexp : ∀ b : Fin n → Bool, (∑ i : Fin n, g_cond (b i)) ^ 2 =
        ∑ p : Fin n × Fin n, g_cond (b p.1) * g_cond (b p.2) := fun b ↦ by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']; rfl
    simp_rw [hexp]
    have hint_pair : ∀ p : Fin n × Fin n,
        Integrable (fun b : Fin n → Bool ↦ g_cond (b p.1) * g_cond (b p.2)) ℙ_cond := fun p ↦ by
      have hm_pair : Measurable (fun b : Fin n → Bool ↦ g_cond (b p.1) * g_cond (b p.2)) :=
        (hmg.comp (measurable_pi_apply p.1)).mul (hmg.comp (measurable_pi_apply p.2))
      refine Integrable.of_bound hm_pair.aestronglyMeasurable (σBar ^ 2)
        (Filter.Eventually.of_forall fun b ↦ ?_)
      cases b p.1 <;> cases b p.2
      · simp only [g_cond, Bool.false_eq_true, ↓reduceIte, mul_zero, norm_zero]; positivity
      · simp only [g_cond, Bool.false_eq_true, ↓reduceIte, zero_mul, norm_zero]; positivity
      · simp only [g_cond, Bool.false_eq_true, ↓reduceIte, mul_zero, norm_zero]; positivity
      · simp only [g_cond, ↓reduceIte, Real.norm_eq_abs, ← sq, abs_sq]; exact le_rfl
    rw [(integrable_and_integral_finset_sum Finset.univ fun p _ ↦ hint_pair p).2]
    have hpair_val : ∀ p : Fin n × Fin n,
        ∫ b, g_cond (b p.1) * g_cond (b p.2) ∂ℙ_cond =
          if p.1 = p.2 then σBar ^ 2 / 2 else σBar ^ 2 / 4 := fun ⟨i, j⟩ ↦ by
      by_cases hij : i = j
      · subst hij; simpa [ℙ_cond, g_cond, sq] using
          integral_coord_boolPi (n := n) (fun x ↦ g_cond x * g_cond x) i
      · simp only [hij, ↓reduceIte]
        have hprod := (hindep_pi.indepFun hij).integral_fun_mul_eq_mul_integral
          (hmg.comp (measurable_pi_apply i)).aestronglyMeasurable
          (hmg.comp (measurable_pi_apply j)).aestronglyMeasurable
        change ∫ b, g_cond (b i) * g_cond (b j) ∂boolPiMeasure n = σBar ^ 2 / 4
        rw [show (∫ b, g_cond (b i) * g_cond (b j) ∂boolPiMeasure n) =
          (∫ b, g_cond (b i) ∂boolPiMeasure n) * (∫ b, g_cond (b j) ∂boolPiMeasure n) from hprod,
          integral_coord_boolPi (n := n) g_cond i, integral_coord_boolPi (n := n) g_cond j]
        simp [g_cond]; ring
    simp_rw [hpair_val]; rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, if i = j then σBar ^ 2 / 2 else σBar ^ 2 / 4) =
          ((n : ℝ) + 1) * (σBar ^ 2 / 4) := fun i ↦ by
      have hsplit : ∀ j : Fin n, (if i = j then σBar ^ 2 / 2 else σBar ^ 2 / 4) =
          σBar ^ 2 / 4 + if j = i then σBar ^ 2 / 4 else 0 := fun j ↦ by
        by_cases hij : i = j <;> simp [hij, eq_comm]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [Finset.sum_ite_eq' Finset.univ i (fun _ ↦ σBar ^ 2 / 4)]; simp [Finset.mem_univ]
      ring
    simp_rw [hinner]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; rfl
    field_simp [hn_pos.ne']; rw [hn_eq]
  have hsv1 := singularValue_one_zero (le_refl 1)
  have hnsr0 : nsr X 0 1 = 0 := by
    rw [nsr_def, Matrix.spectralNorm_zero, zero_div, zero_pow two_ne_zero]
  have hrhs_lem3 : (((weightedCorr DX.U DX.U A_L A_R).singularValue 0 ^ 2)⁻¹ * ‖βStar‖ ^ 2 *
      (Matrix.spectralNorm (oracleWeightedCorr DX DX - weightedCorr DX.U DX.U A_L A_R) ^ 2 +
        Matrix.spectralNorm (DX.Vᵀ - DX.Vᵀ) ^ 2 *
          Matrix.spectralNorm (weightedCorr DX.U DX.U A_L A_R) ^ 2 +
        Matrix.spectralNorm (DX.U - DX.U) ^ 2 * X.singularValue 0 ^ 2) +
      σBar ^ 2 / (weightedCorr DX.U DX.U A_L A_R).singularValue 0 ^ 2) = σBar ^ 2 := by
    simp [hΔ, horacle_eq, hsv1]
  have hrhs_thm1 : weightingBiasTerm X 0 X 0 DX DX.U DX.U A_L A_R 1 +
      conditioningBiasTerm X 0 DX.U DX.U A_L A_R 1 +
      varianceBoundTerm DX.U DX.U A_L A_R σBar (weightedCorr DX.U DX.U A_L A_R).rank 1 =
      σBar ^ 2 := by
    rw [hΔ, Matrix.rank_one, Fintype.card_fin, weightingBiasTerm_eq_div, conditioningBiasTerm_def,
      varianceBoundTerm_def, hUtU, show Matrix.diagonal DX.s = 1 from hAR_eq, hAR_eq]
    have hAL_eq : A_L = 1 := rfl
    rw [hAL_eq, sub_self, Matrix.spectralNorm_zero, hnsr0]
    simp only [Nat.sub_self, hsv1]; norm_num
  have hstrict : C * σBar ^ 2 < (2 * (m : ℝ) + 1) / 4 * σBar ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hσ_pos)
  refine ⟨m, σBar, X, X, 0, 0, DX, DX, DX, DX, A_L, A_R, βStar,
    ℙ_joint, X_joint, ε_joint, ℙ_cond, ε_cond, hm, rfl, inferInstance, hprob_event, hmean_joint,
    fun b ↦ ⟨rfl, by simp [ε_joint]⟩, hindep_cond, hvar_pos, hβ, hβ_norm,
    isLowRankIVPair_iff.mpr ⟨le_refl 1, le_refl 1, hr1, hr1, hDX.rank_eq, hDX.rank_eq⟩,
    hDX, hDX, by simpa using hDX_trunc, by simpa using hDX_trunc, hover,
    by rw [hasLowNoiseToSignal_iff, Matrix.spectralNorm_zero, hX_sv0]; norm_num,
    hasRestrictedEigenvalue_one, rfl, rfl, hweights, ?_, ?_⟩
  · rw [hrhs_lem3, ← hint_lhs]; exact hstrict
  · rw [hrhs_thm1, ← hint_lhs]; exact hstrict

/-! ### 2. Omitted Target Radius Squared $B^2$ (Theorems 1 and 2) -/

/-- **Counterexample 2 (Theorems `\label{thm:pub}` and `\label{thm:2s-ub}`)**:
Even under `HasZeroMeanDisturbance`, unit-variance independent Rademacher disturbances, PCA-2SLS
weights ($A_L = I_1$, $A_R = \Sigma_1$), and all standing and local assumptions of Theorems 1 and 2,
omitting the target norm factor $B^2$ on the bias terms of Theorem 1 and the RHS of Theorem 2
refutes every universal constant $C > 0$ simultaneously on a single $(40, 9, 41)$ instance. -/
theorem counterexample_missing_radius_sq_projected_and_remaining_mse (C : ℝ) (_ : 0 < C) :
    ∃ (B : ℝ) (X H_X W H_W : Matrix (Fin 4) (Fin 2) ℝ)
      (DX DW DXhat DWhat : Matrix.CompactSVD 4 2 1) (A_L A_R : Matrix (Fin 1) (Fin 1) ℝ)
      (βStar : EuclideanSpace ℝ (Fin 2)) (μ : Measure (Fin 4 → Bool))
      (ε : (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 4)),
      0 < B ∧ HasZeroMeanDisturbance μ ε ∧ IsIndepBoundedDisturbance μ ε 1 ∧
      (∀ i : Fin 4, ∫ ω, (ε ω i) ^ 2 ∂μ = 1) ∧
      IsBoundedMinNormTarget X βStar βStar B ∧ ‖βStar‖ = B ∧
      IsLowRankIVPair X W 1 1 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
      IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DWhat (W + H_W) ∧
      HasFullSubspaceOverlap DW.U DX.U ∧
      HasLowNoiseToSignal X H_X W H_W 1 1 (1 / 4) ∧ 0 < nsr X H_X 1 ∧
      HasRestrictedEigenvalue (le_refl 1) (le_refl 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 1 ∧
      A_L = 1 ∧ A_R = Matrix.diagonal DXhat.s ∧ IsPosDiagWeights A_L A_R ∧
      C * (weightingBiasTerm X H_X W H_W DX DWhat.U DXhat.U A_L A_R 1 +
          conditioningBiasTerm X H_X DWhat.U DXhat.U A_L A_R 1 +
          varianceBoundTerm DWhat.U DXhat.U A_L A_R 1
            (weightedCorr DWhat.U DXhat.U A_L A_R).rank 1) <
        ∫ ω, ‖(piRow DXhat.V (weightedCorr DWhat.U DXhat.U A_L A_R)).toEuclideanLin
          (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R
            (X.toEuclideanLin βStar + ε ω) - βStar)‖ ^ 2 ∂μ ∧
      C * (remainingNoiseTerm X H_X W H_W DX DW + remainingMismatchTerm X W DX DW A_R) <
        ‖(piNullOracle DX DW -
            piNull DXhat.V (weightedCorr DWhat.U DXhat.U A_L A_R)).toEuclideanLin βStar‖ ^ 2 +
          ‖(piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar‖ ^ 2 := by
  let s41 : Fin (min 4 2) → ℝ := fun i ↦ if i.1 = 0 then 41 else 0
  have hs_ant : Antitone s41 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      (first | exact False.elim (by revert hab; decide) | norm_num [s41])
  have hs_nn : ∀ i, 0 ≤ s41 i := fun i ↦ by fin_cases i <;> norm_num [s41]
  let X : Matrix (Fin 4) (Fin 2) ℝ := (diagFullSVD 4 2 s41).eval
  let DX : Matrix.CompactSVD 4 2 1 := truncDiagSVD 4 2 1 (by decide) s41
  have hDX : IsRankCompactSVD DX X := isRankCompactSVD_truncDiagSVD (by decide) hs_ant
    (fun i ↦ by fin_cases i; norm_num [s41]) (fun j hj ↦ by fin_cases j <;> simp [s41] at hj ⊢)
  have hDW_trunc : IsTruncatedCompactSVD DX X :=
    isTruncatedCompactSVD_truncDiagSVD (by decide) hs_nn hs_ant
  let Vrot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![40 / 41, -9 / 41], ![9 / 41, 40 / 41]]
  have hVrot : Vrot ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Vrot, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let F_X : Matrix.FullSVD 4 2 := ⟨1, s41, Vrot⟩
  let H_X : Matrix (Fin 4) (Fin 2) ℝ := F_X.eval - X
  have hFX : F_X.IsFullSVD (X + H_X) := by
    rw [add_sub_cancel, Matrix.FullSVD.isFullSVD_iff]
    exact ⟨Submonoid.one_mem _, hVrot, hs_nn, hs_ant, rfl⟩
  let DXhat : Matrix.CompactSVD 4 2 1 :=
    ⟨coordBasis 4 1 (by decide), fun _ ↦ 41, Vrot.submatrix id (Fin.castLE (by decide : 1 ≤ 2))⟩
  have hZX_trunc : IsTruncatedCompactSVD DXhat (X + H_X) := isTruncatedCompactSVD_iff.mpr
    ⟨F_X, by decide, hFX, coordBasis_def 4 1 (by decide), by ext i; fin_cases i; rfl, rfl⟩
  have hHX_apply : ∀ i : Fin 4, ∀ j : Fin 2,
      H_X i j = if i.1 = 0 then (if j.1 = 0 then -1 else 9) else 0 := fun i j ↦ by
    (fin_cases i <;> fin_cases j <;>
      simp [H_X, X, F_X, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Vrot, s41])
    all_goals norm_num
  have hHX_le : Matrix.spectralNorm H_X ≤ 10 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    have hsq : ‖H_X.toEuclideanLin x‖ ^ 2 ≤ (10 * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hc : ∀ i : Fin 4, (H_X.toEuclideanLin x).ofLp i =
          if i.1 = 0 then -x.ofLp 0 + 9 * x.ofLp 1 else 0 := fun i ↦ by
        change (H_X *ᵥ x.ofLp) i = _
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hHX_apply]
      have h0 : ((H_X.toEuclideanLin x).ofLp 0) ^ 2 = (-x.ofLp 0 + 9 * x.ofLp 1) ^ 2 := by
        rw [hc 0]; simp
      have h1 : ((H_X.toEuclideanLin x).ofLp 1) ^ 2 = 0 := by rw [hc 1]; simp
      have h2 : ((H_X.toEuclideanLin x).ofLp 2) ^ 2 = 0 := by rw [hc 2]; simp
      have h3 : ((H_X.toEuclideanLin x).ofLp 3) ^ 2 = 0 := by rw [hc 3]; simp
      rw [h0, h1, h2, h3, add_zero, add_zero, add_zero]
      nlinarith [sq_nonneg (9 * x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (by norm_num) (norm_nonneg x))
      (by simpa only [sq] using hsq)
  have hHX_pos : 0 < Matrix.spectralNorm H_X := by
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm H_X e1
    rw [show ‖e1‖ = 1 by simp [e1], mul_one] at hle
    have hc0 : (H_X.toEuclideanLin e1).ofLp 0 = 9 := by
      change (H_X *ᵥ e1.ofLp) 0 = 9
      simp [Matrix.mulVec, dotProduct, hHX_apply, e1]
    have hsq : (9 : ℝ) ^ 2 ≤ ‖H_X.toEuclideanLin e1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← hc0]
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(H_X.toEuclideanLin e1).ofLp i‖)
          (Finset.mem_univ (0 : Fin 4))
    have h9 : (9 : ℝ) ≤ ‖H_X.toEuclideanLin e1‖ :=
      nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    linarith [h9.trans hle]
  have hX_sv0 : X.singularValue 0 = 41 := by
    simpa [DX, truncDiagSVD_s, s41] using (hDX.s_eq_singularValue 0).symm
  let μ : Measure (Fin 4 → Bool) := boolPiMeasure 4
  let g_rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ε : (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 4) :=
    fun ω ↦ WithLp.toLp 2 (fun i ↦ g_rad (ω i))
  have hUtU : DX.Uᵀ * DX.U = 1 := by
    simp only [DX, truncDiagSVD_U]
    exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_coordBasis _)
  have hover : HasFullSubspaceOverlap DX.U DX.U := by
    rw [hasFullSubspaceOverlap_iff, hUtU, Matrix.rank_one, Fintype.card_fin]
  let A_L : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A_R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal DXhat.s
  have hΔ : weightedCorr DX.U DXhat.U A_L A_R = Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)) := by
    have hDXhat_U : DXhat.U = DX.U := by simp [DXhat, DX, truncDiagSVD_U]
    rw [weightedCorr_def, Matrix.one_mul, hDXhat_U, hUtU, Matrix.one_mul]
  have hΔ_rank : (weightedCorr DX.U DXhat.U A_L A_R).rank = 1 :=
    hΔ ▸ rank_diagonal_one_pos (by norm_num)
  let R1 : ℝ := weightingBiasTerm X H_X X 0 DX DX.U DXhat.U A_L A_R 1 +
    conditioningBiasTerm X H_X DX.U DXhat.U A_L A_R 1 +
    varianceBoundTerm DX.U DXhat.U A_L A_R 1 (weightedCorr DX.U DXhat.U A_L A_R).rank 1
  let R2 : ℝ := remainingNoiseTerm X H_X X 0 DX DX + remainingMismatchTerm X X DX DX A_R
  let B : ℝ := Real.sqrt (1681 * (|C * R1| + |C * R2| + 1))
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hB_sq : B ^ 2 = 1681 * (|C * R1| + |C * R2| + 1) := Real.sq_sqrt (by positivity)
  let βStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![B, 0]
  have hβ_norm : ‖βStar‖ = B := by
    have hsq : ‖βStar‖ ^ 2 = B ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [βStar]
    nlinarith [norm_nonneg βStar]
  have hβ : IsBoundedMinNormTarget X βStar βStar B := by
    rw [isBoundedMinNormTarget_iff]
    refine ⟨rfl, fun β hXβ ↦ ?_, hB_pos, hβ_norm.le⟩
    have hc0 : β.ofLp 0 = B := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) hXβ
      change (X *ᵥ β.ofLp) 0 = (X *ᵥ βStar.ofLp) 0 at h0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, eval_diagFullSVD,
        coordDiagMat_apply, s41, βStar] at h0
      norm_num at h0; linarith
    have hsq : B ^ 2 ≤ ‖β‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hc0, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ‖β.ofLp 1‖]
    rw [hβ_norm]; exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg β) (by simpa only [sq] using hsq)
  have hproj_mse : ∫ ω, ‖(piRow DXhat.V (weightedCorr DX.U DXhat.U A_L A_R)).toEuclideanLin
      (ccrEstimator DX.U DXhat.U DXhat.V A_L A_R
        (X.toEuclideanLin βStar + ε ω) - βStar)‖ ^ 2 ∂μ = (B ^ 2 + 1) / 1681 := by
    have hVhat_orth : DXhat.V.IsOrthonormalCols := hZX_trunc.isOrthonormalCols_V
    have hpinv_P : (ccrRegressor DX.U DXhat.U DXhat.V A_L A_R).pinv =
        DXhat.V * Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ := by
      rw [ccrRegressor_def, hΔ, pinv_orthonormal_sandwich
        (by simp only [DX, truncDiagSVD_U]; exact isOrthonormalCols_coordBasis _)
        hVhat_orth, pinv_diagonal_of_pos (fun _ ↦ by norm_num)]
    have hpiRow : piRow DXhat.V (weightedCorr DX.U DXhat.U A_L A_R) = DXhat.V * DXhat.Vᵀ := by
      rw [piRow_def, rowProj_eq_one_of_rank_eq hΔ_rank, Matrix.mul_one]
    have hpoint : ∀ ω : Fin 4 → Bool,
        ‖(piRow DXhat.V (weightedCorr DX.U DXhat.U A_L A_R)).toEuclideanLin
          (ccrEstimator DX.U DXhat.U DXhat.V A_L A_R
            (X.toEuclideanLin βStar + ε ω) - βStar)‖ ^ 2 = ((B + g_rad (ω 0)) / 41) ^ 2 := by
      intro ω; rw [hpiRow, ccrEstimator_def, hpinv_P]
      have hVtV : DXhat.Vᵀ * DXhat.V = 1 := Matrix.isOrthonormalCols_iff.mp hVhat_orth
      rw [mul_toEuclideanLin DXhat.V DXhat.Vᵀ, hVhat_orth.norm_toEuclideanLin,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      have hc : (DXhat.Vᵀ.toEuclideanLin
          ((DXhat.V * Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ).toEuclideanLin
            (X.toEuclideanLin βStar + ε ω) - βStar)).ofLp 0 = (B + g_rad (ω 0)) / 41 := by
        rw [map_sub, ← mul_toEuclideanLin,
          show DXhat.Vᵀ * (DXhat.V * Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ) =
            Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ by
            calc DXhat.Vᵀ * (DXhat.V * Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ)
                = (DXhat.Vᵀ * DXhat.V) * Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ := by
                  simp only [Matrix.mul_assoc]
              _ = Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ := by
                  rw [hVtV, Matrix.one_mul]]
        have hXβ0 : (X.toEuclideanLin βStar).ofLp 0 = 41 * B := by
          change (X *ᵥ βStar.ofLp) 0 = _
          simp [X, eval_diagFullSVD, s41, Matrix.mulVec, dotProduct, βStar]
        have hUε : ((Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ) *ᵥ
            (X.toEuclideanLin βStar + ε ω).ofLp) 0 = (41 * B + g_rad (ω 0)) / 41 := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          simp [Matrix.diagonal_mul, Matrix.transpose_apply, DX, coordBasis_apply, ε, hXβ0]
          ring
        have hVβ : (DXhat.Vᵀ *ᵥ βStar.ofLp) 0 = (40 / 41) * B := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, DXhat, Vrot, βStar]
        change ((Matrix.diagonal (fun _ : Fin 1 ↦ (41 : ℝ)⁻¹) * DX.Uᵀ) *ᵥ
            (X.toEuclideanLin βStar + ε ω).ofLp) 0 - (DXhat.Vᵀ *ᵥ βStar.ofLp) 0 = _
        rw [hUε, hVβ]; ring
      rw [hc, Real.norm_eq_abs, sq_abs]
    simp_rw [hpoint]
    simpa [μ, g_rad] using
      (integral_coord_boolPi (n := 4) (fun b ↦ ((B + g_rad b) / 41) ^ 2) 0).trans (by
        simp [g_rad]; ring)
  have hrem_mse : ‖(piNullOracle DX DX -
        piNull DXhat.V (weightedCorr DX.U DXhat.U A_L A_R)).toEuclideanLin βStar‖ ^ 2 +
      ‖(piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar‖ ^ 2 =
      (81 / 1681) * B ^ 2 := by
    have hpiNull0 : piNull DXhat.V (weightedCorr DX.U DXhat.U A_L A_R) = 0 := by
      rw [piNull_def, rowProj_eq_one_of_rank_eq hΔ_rank, sub_self, Matrix.mul_zero,
        Matrix.zero_mul]
    rw [piNullOracle_eq_zero DX hDX hover, hpiNull0,
      sub_self, map_zero, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, zero_add,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc0 : ((piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar).ofLp 0 =
        -(81 / 1681) * B := by
      rw [piPerpOracle_def, piPerp_def]
      change ((1 - DX.V * DX.Vᵀ - (1 - DXhat.V * DXhat.Vᵀ)) *ᵥ βStar.ofLp) 0 = _
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, DX, DXhat, Vrot, βStar,
        -mul_eq_mul_right_iff]; ring
    have hc1 : ((piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar).ofLp 1 =
        (360 / 1681) * B := by
      rw [piPerpOracle_def, piPerp_def]
      change ((1 - DX.V * DX.Vᵀ - (1 - DXhat.V * DXhat.Vᵀ)) *ᵥ βStar.ofLp) 1 = _
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, DX, DXhat, Vrot, βStar,
        -mul_eq_mul_right_iff]; ring
    rw [hc0, hc1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  refine ⟨B, X, H_X, X, 0, DX, DX, DXhat, DX, A_L, A_R, βStar, μ, ε, hB_pos,
    hasZeroMeanDisturbance_iff.mpr fun i ↦ by
      simpa [μ, ε, g_rad] using integral_coord_boolPi (n := 4) g_rad i,
    isIndepBoundedDisturbance_boolPi 4 g_rad zero_le_one (by simp [g_rad]),
    fun i ↦ by simp [μ, ε, g_rad],
    hβ, hβ_norm,
    isLowRankIVPair_iff.mpr ⟨le_refl 1, le_refl 1, by decide, by decide, hDX.rank_eq, hDX.rank_eq⟩,
    hDX, hDX, hZX_trunc, (add_zero X).symm ▸ hDW_trunc, hover,
    by rw [hasLowNoiseToSignal_iff, hX_sv0, Matrix.spectralNorm_zero]
       exact ⟨by norm_num, by linarith, by linarith⟩,
    by rw [nsr_def, hX_sv0]; positivity, hasRestrictedEigenvalue_one, rfl, rfl,
    isPosDiagWeights_iff.mpr ⟨⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, Matrix.diagonal_one.symm⟩,
      ⟨DXhat.s, fun i ↦ by fin_cases i; norm_num [DXhat], rfl⟩⟩, ?_, ?_⟩
  · rw [hproj_mse]; change C * R1 < (B ^ 2 + 1) / 1681
    have hexp1 : (B ^ 2 + 1) / 1681 = |C * R1| + |C * R2| + 1 + 1 / 1681 := by
      rw [hB_sq]; ring
    rw [hexp1]; linarith [le_abs_self (C * R1), abs_nonneg (C * R2)]
  · rw [hrem_mse]; change C * R2 < (81 / 1681) * B ^ 2
    have hexp2 : (81 / 1681 : ℝ) * B ^ 2 = 81 * |C * R1| + 81 * |C * R2| + 81 := by
      rw [hB_sq]; ring
    rw [hexp2]; linarith [abs_nonneg (C * R1), abs_nonneg (C * R2), le_abs_self (C * R2)]

/-! ### 3. Vanishing Restricted Eigenvalue on Untruncated High-Dimensional Overlap -/

private theorem minGramEigenvalue_eq_zero_of_lt {r m : ℕ} (hrm : r < m)
    (B : Matrix (Fin r) (Fin m) ℝ) : minGramEigenvalue B = 0 := by
  rw [minGramEigenvalue_def]
  have hrk : B.rank ≤ m - 1 := by
    have h1 : B.rank ≤ r := by simpa using B.rank_le_card_height
    omega
  rw [(Matrix.singularValue_eq_zero_iff B (m - 1)).mpr hrk, zero_pow two_ne_zero]

/-- **Counterexample 3 (`\label{ass:full-column-rank}`, `A_proofs.tex:217-220`)**:
In high dimensions ($n = 4, p = 3, q = 3, k = 1, \ell = 2$) with non-degenerate low noise
satisfying all standing assumptions and unit empirical truncated singular value
$\sigma_1(\widetilde{U}_\ell^\top U_k) = 1$, both the full overlap $F_W.U^\top F_X.U$ and the thin
overlap $F_W.\mathrm{toThin}.U^\top F_X.\mathrm{toThin}.U$ have rank $m > k$, forcing
`minGramEigenvalue (rowTruncate hk R) = 0` and refuting `HasRestrictedEigenvalue`. -/
theorem counterexample_restricted_eigenvalue_high_dim_zero :
    ∃ (X H_X W H_W : Matrix (Fin 4) (Fin 3) ℝ) (DX DXhat : Matrix.CompactSVD 4 3 1)
      (DW DWhat : Matrix.CompactSVD 4 3 2) (F_X F_W : Matrix.FullSVD 4 3),
      IsLowRankIVPair X W 1 2 ∧ IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
      F_X.IsFullSVD (X + H_X) ∧ F_W.IsFullSVD (W + H_W) ∧
      IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DWhat (W + H_W) ∧
      HasFullSubspaceOverlap DW.U DX.U ∧ HasLowNoiseToSignal X H_X W H_W 1 2 (1 / 10) ∧
      0 < nsr X H_X 1 ∧ 0 < nsr W H_W 2 ∧ (DWhat.Uᵀ * DXhat.U).singularValue 0 = 1 ∧
      (∀ (m : ℕ) (D : Matrix.CompactSVD 4 4 m),
        IsRankCompactSVD D (F_W.Uᵀ * F_X.U) →
          m = 4 ∧ minGramEigenvalue (rowTruncate (by decide : 1 ≤ 4) D.V) = 0 ∧
          ∀ c_ℓ c_k C,
            ¬ HasRestrictedEigenvalue (by decide : 2 ≤ 4) (by decide : 1 ≤ 4) D.U D.V c_ℓ c_k C) ∧
      (∀ (m : ℕ) (D : Matrix.CompactSVD (min 4 3) (min 4 3) m),
        IsRankCompactSVD D (F_W.toThin.Uᵀ * F_X.toThin.U) →
          m = 3 ∧ minGramEigenvalue (rowTruncate (by decide : 1 ≤ min 4 3) D.V) = 0 ∧
          ∀ c_ℓ c_k C, ¬ HasRestrictedEigenvalue (by decide : 2 ≤ min 4 3)
            (by decide : 1 ≤ min 4 3) D.U D.V c_ℓ c_k C) := by
  let sX : Fin (min 4 3) → ℝ := ![10, 0, 0]
  let sW : Fin (min 4 3) → ℝ := ![10, 10, 0]
  let sZX : Fin (min 4 3) → ℝ := ![10, 1, 1]
  let sZW : Fin (min 4 3) → ℝ := ![10, 10, 1]
  have hsX_ant : Antitone sX := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      (first | exact False.elim (by revert h; decide) | norm_num [sX])
  have hsW_ant : Antitone sW := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      (first | exact False.elim (by revert h; decide) | norm_num [sW])
  have hsZX_ant : Antitone sZX := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      (first | exact False.elim (by revert h; decide) | norm_num [sZX])
  have hsZW_ant : Antitone sZW := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      (first | exact False.elim (by revert h; decide) | norm_num [sZW])
  have hsZX_nn : ∀ i, 0 ≤ sZX i := fun i ↦ by fin_cases i <;> norm_num [sZX]
  have hsZW_nn : ∀ i, 0 ≤ sZW i := fun i ↦ by fin_cases i <;> norm_num [sZW]
  let X : Matrix (Fin 4) (Fin 3) ℝ := (diagFullSVD 4 3 sX).eval
  let W : Matrix (Fin 4) (Fin 3) ℝ := (diagFullSVD 4 3 sW).eval
  let H_X : Matrix (Fin 4) (Fin 3) ℝ := coordDiagMat 4 3 (fun t ↦ if t = 1 ∨ t = 2 then 1 else 0)
  let H_W : Matrix (Fin 4) (Fin 3) ℝ := coordDiagMat 4 3 (fun t ↦ if t = 2 then 1 else 0)
  have hZX_eq : X + H_X = (diagFullSVD 4 3 sZX).eval := by
    rw [show X = _ from eval_diagFullSVD 4 3 sX, eval_diagFullSVD, coordDiagMat_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sX, sZX]
  have hZW_eq : W + H_W = (diagFullSVD 4 3 sZW).eval := by
    rw [show W = _ from eval_diagFullSVD 4 3 sW, eval_diagFullSVD, coordDiagMat_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sW, sZW]
  let DX : Matrix.CompactSVD 4 3 1 := truncDiagSVD 4 3 1 (by decide) sX
  let DW : Matrix.CompactSVD 4 3 2 := truncDiagSVD 4 3 2 (by decide) sW
  let DXhat : Matrix.CompactSVD 4 3 1 := truncDiagSVD 4 3 1 (by decide) sZX
  let DWhat : Matrix.CompactSVD 4 3 2 := truncDiagSVD 4 3 2 (by decide) sZW
  have hDX : IsRankCompactSVD DX X := isRankCompactSVD_truncDiagSVD (by decide) hsX_ant
    (fun i ↦ by fin_cases i; norm_num [sX]) (fun j hj ↦ by fin_cases j <;> simp [sX] at hj ⊢)
  have hDW : IsRankCompactSVD DW W := isRankCompactSVD_truncDiagSVD (by decide) hsW_ant
    (fun i ↦ by fin_cases i <;> change 0 < sW ⟨_, _⟩ <;> norm_num [sW])
    (fun j hj ↦ by fin_cases j <;> simp [sW] at hj ⊢)
  have hHX_norm : Matrix.spectralNorm H_X = 1 := spectralNorm_coordDiagMat_eq zero_le_one
    (fun t _ ↦ by split_ifs <;> norm_num) (t₀ := 1) (by decide) (by decide) (by norm_num)
  have hHW_norm : Matrix.spectralNorm H_W = 1 := spectralNorm_coordDiagMat_eq zero_le_one
    (fun t _ ↦ by split_ifs <;> norm_num) (t₀ := 2) (by decide) (by decide) (by norm_num)
  have hX_sv0 : X.singularValue 0 = 10 := by
    simpa [DX, sX] using (hDX.s_eq_singularValue 0).symm
  have hW_sv1 : W.singularValue 1 = 10 :=
    (hDW.s_eq_singularValue ⟨1, by decide⟩).symm.trans (by
      simp only [DW, truncDiagSVD_s]; rfl)
  have hover_mat : DW.Uᵀ * DX.U = coordBasis 2 1 (by decide) := by
    simp only [DW, DX, truncDiagSVD_U]
    exact coordBasis_overlap (by decide) (by decide) (by decide)
  obtain ⟨hrk_cb, hsv_cb⟩ := coordBasis_rank_and_sv (by decide : 1 ≤ 2)
  have hsv_cb0 : (coordBasis 2 1 (by decide)).singularValue 0 = 1 := hsv_cb 0
  refine ⟨X, H_X, W, H_W, DX, DXhat, DW, DWhat, diagFullSVD 4 3 sZX, diagFullSVD 4 3 sZW,
    isLowRankIVPair_iff.mpr ⟨le_refl 1, by decide, by decide, by decide, hDX.rank_eq, hDW.rank_eq⟩,
    hDX, hDW, hZX_eq ▸ isFullSVD_diagFullSVD hsZX_nn hsZX_ant,
    hZW_eq ▸ isFullSVD_diagFullSVD hsZW_nn hsZW_ant,
    hZX_eq ▸ isTruncatedCompactSVD_truncDiagSVD (by decide) hsZX_nn hsZX_ant,
    hZW_eq ▸ isTruncatedCompactSVD_truncDiagSVD (by decide) hsZW_nn hsZW_ant,
    hasFullSubspaceOverlap_iff.mpr (hover_mat ▸ hrk_cb),
    by rw [hasLowNoiseToSignal_iff, hHX_norm, hHW_norm, hX_sv0, hW_sv1]; norm_num,
    by rw [nsr_def, hHX_norm, hX_sv0]; norm_num,
    by rw [nsr_def, hHW_norm, hW_sv1]; norm_num,
    by simp only [DWhat, DXhat, truncDiagSVD_U]
       rw [coordBasis_overlap (by decide) (by decide) (by decide), hsv_cb0], ?_, ?_⟩
  · intro m D hD
    have hm4 : m = 4 := by
      have hrk := hD.rank_eq
      simp only [diagFullSVD_U, Matrix.transpose_one, Matrix.one_mul, Matrix.rank_one,
        Fintype.card_fin] at hrk
      exact hrk.symm
    have hzero : minGramEigenvalue (rowTruncate (by decide : 1 ≤ 4) D.V) = 0 :=
      minGramEigenvalue_eq_zero_of_lt (by omega) _
    refine ⟨hm4, hzero, fun c_ℓ c_k C hRE ↦ ?_⟩
    obtain ⟨hC, _, hck, _, hle⟩ := hasRestrictedEigenvalue_iff.mp hRE; linarith
  · intro m D hD
    have hthin : (diagFullSVD 4 3 sZW).toThin.Uᵀ * (diagFullSVD 4 3 sZX).toThin.U = 1 := by
      simp only [Matrix.FullSVD.toThin_U, diagFullSVD_U, ← coordBasis_def]
      exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_coordBasis (min_le_left 4 3))
    have hm3 : m = 3 := by
      have hrk := hD.rank_eq; rw [hthin, Matrix.rank_one, Fintype.card_fin] at hrk; omega
    have hzero : minGramEigenvalue (rowTruncate (by decide : 1 ≤ min 4 3) D.V) = 0 :=
      minGramEigenvalue_eq_zero_of_lt (by omega) _
    refine ⟨hm3, hzero, fun c_ℓ c_k C hRE ↦ ?_⟩
    obtain ⟨hC, _, hck, _, hle⟩ := hasRestrictedEigenvalue_iff.mp hRE; linarith

end Papers.arxiv_2512_22697
