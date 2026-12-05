module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Jorge Cortes, "Set-valued
   regression and cautious suboptimization: From noisy data to optimality", arXiv:2506.07622,
   https://arxiv.org/abs/2506.07622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07622.EllipsoidMeasure

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology

/-!
# Basis Continuity and Interior-History Regularity for Online Cautious Optimization

This module develops the regularity and continuity foundations used in the stochastic convergence
analysis of Section IV of Jaap Eising and Jorge Cortés, *Set-valued regression and cautious
suboptimization: From noisy data to optimality* (`arXiv:2506.07622v1`), under standard Lean
axioms:

1. **Automatic basis continuity and degenerate-noise collapse**: when `0 < schurComp N₀`, strict
   convexity on `Γ₀` automatically implies continuity of every basis function `φ i`; when
   `schurComp N₀ ≤ 0`, cumulative consistent sets collapse to `{γHat}` with zero uncertainty.
2. **Interior-history regularity**: on the open product set `openHistorySet P m`, the finite-horizon
   online trajectory `trajHist`, cumulative parameter set `cumParamsHist`, worst-case envelopes
   `phiUpper`/`phiLower`, `uncertainty`, `supportFun`, `meanWidth`, maximum parameter error, and
   compact-domain extrema `sSup (uncertainty '' S)` and `sInf (phiUpper '' S)` vary continuously.

## Main declarations

- `Papers.arxiv_2506_07622.phiUpper_singleton`,
  `Papers.arxiv_2506_07622.phiLower_singleton`,
  `Papers.arxiv_2506_07622.uncertainty_singleton`,
  `Papers.arxiv_2506_07622.convex_consistentParams`,
  `Papers.arxiv_2506_07622.convex_cumConsistentParams`,
  `Papers.arxiv_2506_07622.continuous_basis_of_schurComp_pos`,
  `Papers.arxiv_2506_07622.cumConsistentParams_eq_singleton_of_schurComp_nonpos`,
  `Papers.arxiv_2506_07622.uncertainty_cumConsistentParams_eq_zero_of_schurComp_nonpos`.
- `Papers.arxiv_2506_07622.openHistorySet`, `Papers.arxiv_2506_07622.extendNoiseHistory`,
  `Papers.arxiv_2506_07622.trajHist`, `Papers.arxiv_2506_07622.cumParamsHist`,
  `Papers.arxiv_2506_07622.cumParamsHist_succ`,
  `Papers.arxiv_2506_07622.trajHist_eq_onlineTrajectory`,
  `Papers.arxiv_2506_07622.cumParamsHist_eq_cumConsistentParams`.
- `Papers.arxiv_2506_07622.continuousOn_trajHist`,
  `Papers.arxiv_2506_07622.continuousOn_sSup_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_phiUpper_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_phiLower_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_uncertainty_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_supportFun_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_meanWidth_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_maxDist_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_sSup_uncertainty_cumParamsHist`,
  `Papers.arxiv_2506_07622.continuousOn_sInf_phiUpper_cumParamsHist`.

## Source correspondence

In `main.tex` (`arXiv:2506.07622v1`):
- Section IV, lines 1180–1294 (continuity and measurability groundwork for Theorem IV.3
  `\label{thm:stochastics}` and Lemma IV.2 `\label{lem:stop}`):
  `continuous_basis_of_schurComp_pos`, `openHistorySet`, `trajHist`, `cumParamsHist`,
  `continuousOn_trajHist`, `continuousOn_uncertainty_cumParamsHist`,
  `continuousOn_meanWidth_cumParamsHist`, `continuousOn_maxDist_cumParamsHist`,
  `continuousOn_sSup_uncertainty_cumParamsHist`, `continuousOn_sInf_phiUpper_cumParamsHist`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Matrix MatrixOrder InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2506_07622

/-! ### Basis Continuity and Interior-History Regularity -/

section HistoryRegularity
variable {n k T : ℕ}

/-- Worst-case upper bound `phiUpper φ {γ} y` over a singleton equals `paramFun φ γ y`. -/
@[simp, grind =] theorem phiUpper_singleton (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : Fin k → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    phiUpper φ {γ} y = paramFun φ γ y := by simp [phiUpper_def]
/-- Worst-case lower bound `phiLower φ {γ} y` over a singleton equals `paramFun φ γ y`. -/
@[simp, grind =] theorem phiLower_singleton (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : Fin k → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    phiLower φ {γ} y = paramFun φ γ y := by simp [phiLower_def]
/-- Uncertainty `uncertainty φ {γ} y` over a singleton parameter set vanishes. -/
@[simp, grind =] theorem uncertainty_singleton (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : Fin k → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    uncertainty φ {γ} y = 0 := by simp [uncertainty_def]

/-- Convexity of `consistentParams P Y Φ` when `quadSet P` is convex. -/
theorem convex_consistentParams {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ) :
    Convex ℝ (consistentParams P Y Φ) := by
  intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
  rw [mem_consistentParams_iff] at hγ₁ hγ₂ ⊢
  have hcomb : Y - (a • γ₁ + b • γ₂) ᵥ* Φ = a • (Y - γ₁ ᵥ* Φ) + b • (Y - γ₂ ᵥ* Φ) := by
    calc Y - (a • γ₁ + b • γ₂) ᵥ* Φ
        = (a + b) • Y - (a • (γ₁ ᵥ* Φ) + b • (γ₂ ᵥ* Φ)) := by
            rw [hab, one_smul, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul]
      _ = a • (Y - γ₁ ᵥ* Φ) + b • (Y - γ₂ ᵥ* Φ) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb]; exact hP.convex_quadSet hγ₁ hγ₂ ha hb hab

/-- Convexity of `stepConsistentParams` under `IsNoiseMatrix P`. -/
theorem convex_stepConsistentParams (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (γHat : Fin k → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) :
    Convex ℝ (stepConsistentParams φ F P γHat z W m) := by
  rw [stepConsistentParams_def]; exact convex_consistentParams hP _ _

/-- Convexity of `cumConsistentParams` under `IsNoiseMatrix P`. -/
theorem convex_cumConsistentParams (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (γHat : Fin k → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) :
    Convex ℝ (cumConsistentParams φ F P γHat z W m) := by
  rw [cumConsistentParams_def]
  exact convex_iInter fun j ↦ convex_iInter fun _ ↦ convex_stepConsistentParams φ F hP γHat z W j

/-- Automatic continuity of every basis function `φ i` when the initial regression matrix has
strictly positive Schur complement and every parameter in the initial consistent set induces a
strictly convex function on `ℝ^n`. -/
theorem continuous_basis_of_schurComp_pos {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {w₀ : Fin T → ℝ}
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hs0 : 0 < schurComp (regressionMatrix P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀))) :
    ∀ i : Fin k, Continuous (φ i) := by
  set Φ₀ := localFeatureMatrix φ F z₀; set Y₀ := γHat ᵥ* Φ₀ + w₀; set N₀ := regressionMatrix P Y₀ Φ₀
  have hSymm : N₀.IsSymm := regressionMatrix_isSymm hP.isSymm Y₀ Φ₀
  have h22 : (-block22 N₀).PosDef :=
    (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y₀ Φ₀).mpr hrank0
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_openQuadSet N₀).mem_nhds (lseParam_mem_openQuadSet hSymm h22 hs0))
  have hsub_Γ₀ : Metric.ball (lseParam N₀) r ⊆ consistentParams P Y₀ Φ₀ := by
    rw [consistentParams_eq_quadSet]; exact hball.trans (openQuadSet_subset_quadSet N₀)
  have hc_cont : Continuous (paramFun φ (lseParam N₀)) := continuousOn_univ.mp
    ((hstrict0 _ (hsub_Γ₀ (Metric.mem_ball_self hr_pos))).convexOn.continuousOn isOpen_univ)
  intro i
  set δ : ℝ := r / 2; have hδ_pos : 0 < δ := half_pos hr_pos
  set γ_i : Fin k → ℝ := lseParam N₀ + δ • Pi.single i 1
  have hγ_i_mem : γ_i ∈ consistentParams P Y₀ Φ₀ := by
    apply hsub_Γ₀; rw [Metric.mem_ball, dist_eq_norm, show γ_i - lseParam N₀ = δ • Pi.single i 1
      from add_sub_cancel_left _ _]
    refine ((pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun j ↦ ?_).trans_lt (half_lt_self hr_pos)
    by_cases hji : j = i
    · subst hji; simp [Real.norm_eq_abs, abs_of_pos hδ_pos]
    · simp [Pi.single_eq_of_ne hji, hδ_pos.le]
  have hγ_i_cont : Continuous (paramFun φ γ_i) :=
    continuousOn_univ.mp ((hstrict0 _ hγ_i_mem).convexOn.continuousOn isOpen_univ)
  have hφ_eq : φ i = fun y ↦ δ⁻¹ * (paramFun φ γ_i y - paramFun φ (lseParam N₀) y) := by
    ext y
    have hsingle : paramFun φ (Pi.single i 1) y = φ i y := by simp [paramFun_def, basisVec_def]
    rw [show γ_i = lseParam N₀ + δ • Pi.single i 1 from rfl, paramFun_add, paramFun_smul,
      hsingle, add_sub_cancel_left, inv_mul_cancel_left₀ hδ_pos.ne']
  rw [hφ_eq]; exact continuous_const.mul (hγ_i_cont.sub hc_cont)

/-- When the initial regression matrix has nonpositive Schur complement and `w₀ ∈ quadSet P`,
the initial consistent parameter set collapses to `{γHat}`. -/
theorem consistentParams_eq_singleton_of_schurComp_nonpos
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} {w₀ : Fin T → ℝ}
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hs0 : schurComp (regressionMatrix P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀)) ≤ 0) :
    consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀) = {γHat} := by
  set Φ₀ := localFeatureMatrix φ F z₀; set Y₀ := γHat ᵥ* Φ₀ + w₀; set N₀ := regressionMatrix P Y₀ Φ₀
  have hγHat0 : γHat ∈ consistentParams P Y₀ Φ₀ := trueParam_mem_consistentParams hw₀ rfl
  have hSymm : N₀.IsSymm := regressionMatrix_isSymm hP.isSymm Y₀ Φ₀
  have h22 : (-block22 N₀).PosDef :=
    (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y₀ Φ₀).mpr hrank0
  have hs_eq : schurComp N₀ = 0 :=
    le_antisymm hs0 (schurComp_regressionMatrix_nonneg hP.isSymm ⟨γHat, hγHat0⟩ h22)
  have hΓ₀_sing : consistentParams P Y₀ Φ₀ = {lseParam N₀} := by
    rw [consistentParams_eq_quadSet]
    exact quadSet_eq_singleton_lseParam_of_schurComp_eq_zero hSymm h22 hs_eq
  have hlse : γHat = lseParam N₀ := Set.mem_singleton_iff.mp (hΓ₀_sing ▸ hγHat0)
  rw [hΓ₀_sing, hlse]

/-- When the initial regression matrix has nonpositive Schur complement, every cumulative
consistent parameter set along any bounded-noise realization collapses to `{γHat}`. -/
theorem cumConsistentParams_eq_singleton_of_schurComp_nonpos
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} {w₀ : Fin T → ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Fin T → ℝ}
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hz0 : z 0 = z₀) (hW0 : W 0 = w₀) {m : ℕ} (hW : ∀ j ≤ m, W j ∈ quadSet P)
    (hs0 : schurComp (regressionMatrix P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀)) ≤ 0) :
    cumConsistentParams φ F P γHat z W m = {γHat} := by
  have hw₀ : w₀ ∈ quadSet P := hW0 ▸ hW 0 (Nat.zero_le m)
  have hstep0 : stepConsistentParams φ F P γHat z W 0 = {γHat} := by
    rw [stepConsistentParams_def, stepMeasurement_def, hz0, hW0]
    exact consistentParams_eq_singleton_of_schurComp_nonpos hP hrank0 hw₀ hs0
  exact Set.Subset.antisymm ((cumConsistentParams_subset_zero φ F P γHat z W m).trans hstep0.subset)
    (Set.singleton_subset_iff.mpr (trueParam_mem_cumConsistentParams γHat z hW))

/-- When the initial Schur complement is nonpositive, `uncertainty` vanishes identically. -/
theorem uncertainty_cumConsistentParams_eq_zero_of_schurComp_nonpos
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} {w₀ : Fin T → ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Fin T → ℝ}
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hz0 : z 0 = z₀) (hW0 : W 0 = w₀) {m : ℕ} (hW : ∀ j ≤ m, W j ∈ quadSet P)
    (hs0 : schurComp (regressionMatrix P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀)) ≤ 0) (y : EuclideanSpace ℝ (Fin n)) :
    uncertainty φ (cumConsistentParams φ F P γHat z W m) y = 0 := by
  rw [cumConsistentParams_eq_singleton_of_schurComp_nonpos hP hrank0 hz0 hW0 hW hs0,
    uncertainty_singleton]

/-- Open product domain `{w : Fin m → Fin T → ℝ | ∀ j, w j ∈ openQuadSet P}` of strict-interior
noise histories of length `m`. -/
def openHistorySet (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (m : ℕ) :
    Set (Fin m → Fin T → ℝ) := {w | ∀ j : Fin m, w j ∈ openQuadSet P}
/-- Definitional expansion of `openHistorySet`. -/
lemma openHistorySet_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (m : ℕ) :
    openHistorySet P m = {w | ∀ j : Fin m, w j ∈ openQuadSet P} := by rfl
/-- Membership characterization for `openHistorySet P m`. -/
@[simp, grind =] lemma mem_openHistorySet_iff {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {m : ℕ} {w : Fin m → Fin T → ℝ} :
    w ∈ openHistorySet P m ↔ ∀ j : Fin m, w j ∈ openQuadSet P := by rfl
/-- Openness of `openHistorySet P m`. -/
theorem isOpen_openHistorySet (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (m : ℕ) :
    IsOpen (openHistorySet P m) := by
  rw [show openHistorySet P m = Set.pi Set.univ (fun _ : Fin m ↦ openQuadSet P) by ext; simp]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_openQuadSet P
/-- Borel measurability of `openHistorySet P m`. -/
theorem measurableSet_openHistorySet (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (m : ℕ) :
    MeasurableSet (openHistorySet P m) := (isOpen_openHistorySet P m).measurableSet

/-- Appending `w_last` via `Fin.snoc` lies in `openHistorySet P (m + 1)` iff the prefix lies in
`openHistorySet P m` and `w_last ∈ openQuadSet P`. -/
@[grind =] theorem snoc_mem_openHistorySet_iff {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {m : ℕ} {w : Fin m → Fin T → ℝ} {w_last : Fin T → ℝ} :
    Fin.snoc w w_last ∈ openHistorySet P (m + 1) ↔
      w ∈ openHistorySet P m ∧ w_last ∈ openQuadSet P := by
  rw [mem_openHistorySet_iff, mem_openHistorySet_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last m)⟩,
    fun ⟨hw, hlast⟩ j ↦ Fin.lastCases (by simpa using hlast) (fun i ↦ by simpa using hw i) j⟩

/-- Prefix closure: `w ∈ openHistorySet P (m + 1)` implies `Fin.init w ∈ openHistorySet P m`. -/
theorem init_mem_openHistorySet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {m : ℕ} {w : Fin (m + 1) → Fin T → ℝ} (hw : w ∈ openHistorySet P (m + 1)) :
    Fin.init w ∈ openHistorySet P m := fun j ↦ hw j.castSucc

/-- Causal extension of a finite noise history `w : Fin m → Fin T → ℝ` (for steps `1, …, m`) to
`ℕ → Fin T → ℝ` with initial disturbance `w₀` at step `0` and padding `w₀` beyond step `m`. -/
def extendNoiseHistory (w₀ : Fin T → ℝ) {m : ℕ} (w : Fin m → Fin T → ℝ) : ℕ → Fin T → ℝ
  | 0 => w₀
  | j + 1 => if h : j < m then w ⟨j, h⟩ else w₀
/-- Step-`0` value of `extendNoiseHistory`. -/
@[simp, grind =] lemma extendNoiseHistory_zero (w₀ : Fin T → ℝ) {m : ℕ}
    (w : Fin m → Fin T → ℝ) : extendNoiseHistory w₀ w 0 = w₀ := by rfl
/-- Step-`(j + 1)` value of `extendNoiseHistory` for `j < m`. -/
@[simp, grind =] lemma extendNoiseHistory_succ_of_lt (w₀ : Fin T → ℝ) {m j : ℕ}
    (w : Fin m → Fin T → ℝ) (hj : j < m) :
    extendNoiseHistory w₀ w (j + 1) = w ⟨j, hj⟩ := by simp [extendNoiseHistory, hj]

/-- Every entry of `extendNoiseHistory w₀ w` lies in `quadSet P` when `w₀ ∈ quadSet P` and each
`w j ∈ quadSet P`. -/
theorem extendNoiseHistory_mem_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {w₀ : Fin T → ℝ} (hw₀ : w₀ ∈ quadSet P) {m : ℕ} {w : Fin m → Fin T → ℝ}
    (hw : ∀ j : Fin m, w j ∈ quadSet P) (r : ℕ) :
    extendNoiseHistory w₀ w r ∈ quadSet P := by
  rcases r with _ | j
  · exact hw₀
  · dsimp only [extendNoiseHistory]; split_ifs with hj; exacts [hw ⟨j, hj⟩, hw₀]

/-- Finite-history online trajectory iterate `z_r(w)` generated by `extendNoiseHistory w₀ w`. -/
def trajHist (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (w₀ : Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    {m : ℕ} (w : Fin m → Fin T → ℝ) (r : ℕ) : EuclideanSpace ℝ (Fin n) :=
  onlineTrajectory φ F P γHat (extendNoiseHistory w₀ w) z₀ r
/-- Definitional expansion of `trajHist`. -/
lemma trajHist_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (w₀ : Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    {m : ℕ} (w : Fin m → Fin T → ℝ) (r : ℕ) :
    trajHist φ F P γHat w₀ z₀ w r =
      onlineTrajectory φ F P γHat (extendNoiseHistory w₀ w) z₀ r := by rfl
/-- Initial iterate `trajHist ... w 0 = z₀`. -/
@[simp, grind =] theorem trajHist_zero (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (w₀ : Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    {m : ℕ} (w : Fin m → Fin T → ℝ) :
    trajHist φ F P γHat w₀ z₀ w 0 = z₀ := by rw [trajHist_def, onlineTrajectory_zero]

/-- Cumulative consistent parameter set `Γ₀ ∩ ⋯ ∩ Γ_m` generated by a finite noise history `w`. -/
def cumParamsHist (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (w₀ : Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    {m : ℕ} (w : Fin m → Fin T → ℝ) : Set (Fin k → ℝ) :=
  cumConsistentParams φ F P γHat (onlineTrajectory φ F P γHat (extendNoiseHistory w₀ w) z₀)
    (extendNoiseHistory w₀ w) m
/-- Definitional expansion of `cumParamsHist`. -/
lemma cumParamsHist_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (w₀ : Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    {m : ℕ} (w : Fin m → Fin T → ℝ) :
    cumParamsHist φ F P γHat w₀ z₀ w =
      cumConsistentParams φ F P γHat (onlineTrajectory φ F P γHat (extendNoiseHistory w₀ w) z₀)
        (extendNoiseHistory w₀ w) m := by rfl

private lemma extendNoiseHistory_init_eq (w₀ : Fin T → ℝ) {m : ℕ}
    (w : Fin (m + 1) → Fin T → ℝ) {r : ℕ} (hr : r ≤ m) :
    extendNoiseHistory w₀ w r = extendNoiseHistory w₀ (Fin.init w) r := by
  rcases r with _ | j
  · rfl
  · have hj : j < m := Nat.lt_of_succ_le hr
    rw [extendNoiseHistory_succ_of_lt w₀ w (Nat.lt_succ_of_lt hj),
      extendNoiseHistory_succ_of_lt w₀ (Fin.init w) hj]; rfl

/-- Causal invariance of `trajHist` under dropping the last noise sample when `r ≤ m + 1`. -/
theorem trajHist_init (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (w₀ : Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    {m r : ℕ} (w : Fin (m + 1) → Fin T → ℝ) (hr : r ≤ m + 1) :
    trajHist φ F P γHat w₀ z₀ w r = trajHist φ F P γHat w₀ z₀ (Fin.init w) r := by
  rw [trajHist_def, trajHist_def]
  exact onlineTrajectory_congr φ F P γHat z₀ fun j hj ↦
    extendNoiseHistory_init_eq w₀ w (Nat.le_of_lt_succ (hj.trans_le hr))

/-- One-step intersection formula expressing `cumParamsHist` at `w : Fin (m + 1) → Fin T → ℝ` in
terms of `Fin.init w` and `w (Fin.last m)`. -/
theorem cumParamsHist_succ (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (w₀ : Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    {m : ℕ} (w : Fin (m + 1) → Fin T → ℝ) :
    cumParamsHist φ F P γHat w₀ z₀ w =
      cumParamsHist φ F P γHat w₀ z₀ (Fin.init w) ∩
        consistentParams P
          (γHat ᵥ* localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ (Fin.init w) (m + 1)) +
            w (Fin.last m))
          (localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ (Fin.init w) (m + 1))) := by
  rw [cumParamsHist_def, cumConsistentParams_succ]
  have hprefix : cumConsistentParams φ F P γHat
      (onlineTrajectory φ F P γHat (extendNoiseHistory w₀ w) z₀) (extendNoiseHistory w₀ w) m =
      cumParamsHist φ F P γHat w₀ z₀ (Fin.init w) := by
    rw [cumParamsHist_def]
    exact cumConsistentParams_congr φ F P γHat
      (fun j hj ↦ by simpa only [trajHist_def] using
        trajHist_init φ F P γHat w₀ z₀ w (Nat.le_succ_of_le hj))
      (fun j hj ↦ extendNoiseHistory_init_eq w₀ w hj)
  have hz : onlineTrajectory φ F P γHat (extendNoiseHistory w₀ w) z₀ (m + 1) =
      trajHist φ F P γHat w₀ z₀ (Fin.init w) (m + 1) := by
    simpa only [trajHist_def] using trajHist_init φ F P γHat w₀ z₀ w le_rfl
  rw [hprefix, stepConsistentParams_def, stepMeasurement_def, hz,
    extendNoiseHistory_succ_of_lt w₀ w (Nat.lt_succ_self m)]; rfl

/-- Agreement of `trajHist` on `(fun j : Fin m ↦ W (j.1 + 1))` with `onlineTrajectory` for
`r ≤ m + 1` whenever `W 0 = w₀`. -/
theorem trajHist_eq_onlineTrajectory (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) {w₀ : Fin T → ℝ} (z₀ : EuclideanSpace ℝ (Fin n))
    {W : ℕ → Fin T → ℝ} (hW0 : W 0 = w₀) {m r : ℕ} (hr : r ≤ m + 1) :
    trajHist φ F P γHat w₀ z₀ (fun j : Fin m ↦ W (j.1 + 1)) r =
      onlineTrajectory φ F P γHat W z₀ r := by
  rw [trajHist_def]; refine onlineTrajectory_congr φ F P γHat z₀ fun j hj ↦ ?_
  rcases j with _ | j; · exact hW0.symm
  exact extendNoiseHistory_succ_of_lt w₀ _ (by omega)

/-- Agreement of `cumParamsHist` on `(fun j : Fin m ↦ W (j.1 + 1))` with `cumConsistentParams`
whenever `W 0 = w₀`. -/
theorem cumParamsHist_eq_cumConsistentParams (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) {w₀ : Fin T → ℝ} (z₀ : EuclideanSpace ℝ (Fin n))
    {W : ℕ → Fin T → ℝ} (hW0 : W 0 = w₀) (m : ℕ) :
    cumParamsHist φ F P γHat w₀ z₀ (fun j : Fin m ↦ W (j.1 + 1)) =
      cumConsistentParams φ F P γHat (onlineTrajectory φ F P γHat W z₀) W m := by
  rw [cumParamsHist_def]
  refine cumConsistentParams_congr φ F P γHat
    (fun j hj ↦ by simpa only [trajHist_def] using
      trajHist_eq_onlineTrajectory φ F P γHat z₀ hW0 (Nat.le_succ_of_le hj))
    fun j hj ↦ ?_
  rcases j with _ | j; · exact hW0.symm
  exact extendNoiseHistory_succ_of_lt w₀ _ (Nat.lt_of_succ_le hj)

/-- Membership characterization for `cumParamsHist`. -/
@[simp, grind =] lemma mem_cumParamsHist_iff {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {m : ℕ} {w : Fin m → Fin T → ℝ} {γ : Fin k → ℝ} :
    γ ∈ cumParamsHist φ F P γHat w₀ z₀ w ↔
      γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
          (localFeatureMatrix φ F z₀) ∧
        ∀ j : Fin m,
          (γHat - γ) ᵥ* localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ w (j.1 + 1)) + w j ∈
            quadSet P := by
  rw [cumParamsHist_def, mem_cumConsistentParams_iff]
  refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨h0, hj⟩ r hr ↦ ?_⟩
  · simpa only [stepConsistentParams_def, stepMeasurement_def, onlineTrajectory_zero,
      extendNoiseHistory_zero] using h 0 (Nat.zero_le m)
  · simpa only [mem_stepConsistentParams_iff, trajHist_def,
      extendNoiseHistory_succ_of_lt w₀ w j.isLt] using h (j.1 + 1) j.isLt
  · rcases r with _ | r
    · simpa only [stepConsistentParams_def, stepMeasurement_def, onlineTrajectory_zero,
        extendNoiseHistory_zero] using h0
    · have hrm : r < m := Nat.lt_of_succ_le hr
      simpa only [mem_stepConsistentParams_iff, extendNoiseHistory_succ_of_lt w₀ w hrm,
        ← trajHist_def] using hj ⟨r, hrm⟩

/-- Nonemptiness of `cumParamsHist` when `w₀ ∈ quadSet P` and `w ∈ openHistorySet P m`. -/
theorem cumParamsHist_nonempty {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (γHat : Fin k → ℝ) {w₀ : Fin T → ℝ} (hw₀ : w₀ ∈ quadSet P)
    (z₀ : EuclideanSpace ℝ (Fin n)) {m : ℕ} {w : Fin m → Fin T → ℝ}
    (hw : w ∈ openHistorySet P m) :
    (cumParamsHist φ F P γHat w₀ z₀ w).Nonempty := by
  rw [cumParamsHist_def]
  exact cumConsistentParams_nonempty γHat _ fun r _ ↦
    extendNoiseHistory_mem_quadSet hw₀ (fun j ↦ openQuadSet_subset_quadSet P (hw j)) r

/-- Compactness of `cumParamsHist` under `IsNoiseMatrix P`, `w₀ ∈ quadSet P`, and initial full
row rank. -/
theorem isCompact_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (γHat : Fin k → ℝ) {w₀ : Fin T → ℝ} (hP : IsNoiseMatrix P) (hw₀ : w₀ ∈ quadSet P)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    {m : ℕ} (w : Fin m → Fin T → ℝ) :
    IsCompact (cumParamsHist φ F P γHat w₀ z₀ w) := by
  rw [cumParamsHist_def]
  exact isCompact_cumConsistentParams γHat hP hw₀
    (by simpa only [onlineTrajectory_zero] using hrank0) m

private lemma sSup_cumParamsHist_continuousOn_of_traj_continuousOn
    {X : Type*} [MetricSpace X]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P) (hφ : ∀ i, Continuous (φ i))
    (htraj : ∀ j : Fin m,
      ContinuousOn (fun w : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w (j.1 + 1))
        (openHistorySet P m))
    {g : X × (Fin k → ℝ) → ℝ} (hg : Continuous g) :
    ContinuousOn
      (fun p : (Fin m → Fin T → ℝ) × X ↦
        sSup ((fun γ ↦ g (p.2, γ)) '' cumParamsHist φ F P γHat w₀ z₀ p.1))
      (openHistorySet P m ×ˢ Set.univ) := by
  set Γ₀ := consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
    (localFeatureMatrix φ F z₀)
  have hγHat0 : γHat ∈ Γ₀ := trueParam_mem_consistentParams hw₀ rfl
  have hΓ₀_comp : IsCompact Γ₀ :=
    (isCompact_consistentParams_iff_rank_eq hP ⟨γHat, hγHat0⟩).mpr hrank0
  have hΓ₀_conv : Convex ℝ Γ₀ := convex_consistentParams hP _ _
  rw [((isOpen_openHistorySet P m).prod (isOpen_univ : IsOpen (Set.univ : Set X))).continuousOn_iff]
  rintro ⟨w_star, x_star⟩ ⟨hw_star, -⟩
  dsimp only at hw_star
  set K_star := cumParamsHist φ F P γHat w₀ z₀ w_star
  set L := sSup ((fun γ ↦ g (x_star, γ)) '' K_star)
  have hK_ne : ∀ w ∈ openHistorySet P m, (cumParamsHist φ F P γHat w₀ z₀ w).Nonempty :=
    fun _ hw ↦ cumParamsHist_nonempty γHat hw₀ z₀ hw
  have hK_comp : ∀ w : Fin m → Fin T → ℝ, IsCompact (cumParamsHist φ F P γHat w₀ z₀ w) :=
    isCompact_cumParamsHist γHat hP hw₀ hrank0
  have hvec_cont : Continuous (fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin T) ℝ ↦ p.1 ᵥ* p.2) := by
    refine continuous_pi fun r ↦ ?_; simp only [Matrix.vecMul, dotProduct]; fun_prop
  have hres_contAt : ∀ (j : Fin m) (γ : Fin k → ℝ),
      ContinuousAt (fun q : ((Fin m → Fin T → ℝ) × X) × (Fin k → ℝ) ↦
        (γHat - q.2) ᵥ* localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ q.1.1 (j.1 + 1)) +
          q.1.1 j) ((w_star, x_star), γ) := fun j γ ↦ by
    have hw_at : ContinuousAt (fun w : Fin m → Fin T → ℝ ↦
        trajHist φ F P γHat w₀ z₀ w (j.1 + 1)) w_star :=
      (isOpen_openHistorySet P m).continuousOn_iff.mp (htraj j) hw_star
    have hz_at : ContinuousAt (fun q : ((Fin m → Fin T → ℝ) × X) × (Fin k → ℝ) ↦
        trajHist φ F P γHat w₀ z₀ q.1.1 (j.1 + 1)) ((w_star, x_star), γ) :=
      ContinuousAt.comp (g := fun w ↦ trajHist φ F P γHat w₀ z₀ w (j.1 + 1)) hw_at
        (continuous_fst.comp continuous_fst).continuousAt
    have hΦ_at := (continuous_localFeatureMatrix hφ F).continuousAt.comp hz_at
    have hdiff_at : ContinuousAt (fun q : ((Fin m → Fin T → ℝ) × X) × (Fin k → ℝ) ↦
        γHat - q.2) ((w_star, x_star), γ) :=
      continuous_const.continuousAt.sub continuous_snd.continuousAt
    have hj_at : ContinuousAt (fun q : ((Fin m → Fin T → ℝ) × X) × (Fin k → ℝ) ↦ q.1.1 j)
        ((w_star, x_star), γ) :=
      ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).continuousAt
    exact (hvec_cont.continuousAt.comp (hdiff_at.prodMk_nhds hΦ_at)).add hj_at
  rw [Metric.continuousAt_iff]; intro ε hε
  set S_up : Set (((Fin m → Fin T → ℝ) × X) × (Fin k → ℝ)) :=
    {q | q.1.1 ∈ openHistorySet P m ∧
      (q.2 ∈ cumParamsHist φ F P γHat w₀ z₀ q.1.1 → g (q.1.2, q.2) < L + ε / 2)}
  have hS_up_nhds : S_up ∈ 𝓝ˢ ({(w_star, x_star)} ×ˢ Γ₀) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨⟨w', x'⟩, γ⟩ ⟨hp_eq, hγΓ₀⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq] at hp_eq; rw [hp_eq.1, hp_eq.2]
    have hU_open : {q : ((Fin m → Fin T → ℝ) × X) × (Fin k → ℝ) |
        q.1.1 ∈ openHistorySet P m} ∈ 𝓝 ((w_star, x_star), γ) :=
      ((isOpen_openHistorySet P m).preimage
        (continuous_fst.comp continuous_fst)).mem_nhds hw_star
    by_cases hγK : γ ∈ K_star
    · have hle_L : g (x_star, γ) ≤ L := le_csSup ((hK_comp w_star).image
        (hg.comp (continuous_const.prodMk continuous_id))).bddAbove ⟨γ, hγK, rfl⟩
      have hg_lt : {q : ((Fin m → Fin T → ℝ) × X) × (Fin k → ℝ) |
          g (q.1.2, q.2) < L + ε / 2} ∈ 𝓝 ((w_star, x_star), γ) :=
        (isOpen_lt (hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
          continuous_const).mem_nhds (by change g (x_star, γ) < L + ε / 2; linarith)
      filter_upwards [hU_open, hg_lt] with q hq1 hq2 using ⟨hq1, fun _ ↦ hq2⟩
    · have hnot : ¬ ∀ j : Fin m,
          (γHat - γ) ᵥ* localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ w_star (j.1 + 1)) +
            w_star j ∈ quadSet P := fun hall ↦ hγK (mem_cumParamsHist_iff.mpr ⟨hγΓ₀, hall⟩)
      push Not at hnot; obtain ⟨j, hj_out⟩ := hnot
      have hout_nhds := (hres_contAt j γ).preimage_mem_nhds
        ((isClosed_quadSet P).isOpen_compl.mem_nhds hj_out)
      filter_upwards [hU_open, hout_nhds] with q hq1 hq_out
      exact ⟨hq1, fun hqK ↦ False.elim (hq_out ((mem_cumParamsHist_iff.mp hqK).2 j))⟩
  rw [(isCompact_singleton (x := (w_star, x_star))).nhdsSet_prod_eq hΓ₀_comp,
    nhdsSet_singleton, Filter.mem_prod_iff] at hS_up_nhds
  obtain ⟨U_up, hU_up, B_up, hB_up, hprod_up⟩ := hS_up_nhds
  have hΓ₀_sub_B : Γ₀ ⊆ B_up := subset_of_mem_nhdsSet hB_up
  obtain ⟨γ_max, hγ_max_mem, hγ_max_eq⟩ : ∃ γ ∈ K_star, g (x_star, γ) = L :=
    ((hK_comp w_star).image (hg.comp (continuous_const.prodMk continuous_id))).sSup_mem
      ((hK_ne w_star hw_star).image _)
  have hline_cont : Continuous (fun t : ℝ ↦ g (x_star, (1 - t) • γ_max + t • γHat)) :=
    hg.comp (continuous_const.prodMk (by fun_prop))
  obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ :=
    Metric.continuousAt_iff.mp hline_cont.continuousAt (ε / 2) (half_pos hε)
  set t₀ : ℝ := min 1 (δ_t / 2)
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (half_pos hδ_t_pos)
  have ht₀_le : t₀ ≤ 1 := min_le_left _ _
  set γ_t : Fin k → ℝ := (1 - t₀) • γ_max + t₀ • γHat
  have hγ_t_val : L - ε / 2 < g (x_star, γ_t) := by
    have hlt := hδ_t (show dist t₀ 0 < δ_t by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_right 1 (δ_t / 2)).trans_lt (half_lt_self hδ_t_pos))
    have hz0 : g (x_star, (1 - (0 : ℝ)) • γ_max + (0 : ℝ) • γHat) = L := by simpa using hγ_max_eq
    rw [hz0, Real.dist_eq, abs_lt] at hlt; linarith
  have hγ_t_Γ₀ : γ_t ∈ Γ₀ := hΓ₀_conv (mem_cumParamsHist_iff.mp hγ_max_mem).1 hγHat0
    (sub_nonneg.mpr ht₀_le) ht₀_pos.le (sub_add_cancel 1 t₀)
  have hγ_t_open : ∀ j : Fin m,
      (γHat - γ_t) ᵥ* localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ w_star (j.1 + 1)) +
        w_star j ∈ openQuadSet P := fun j ↦ by
    have hident : (γHat - γ_t) ᵥ*
          localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ w_star (j.1 + 1)) + w_star j =
        (1 - (1 - t₀)) • w_star j + (1 - t₀) • ((γHat - γ_max) ᵥ*
          localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ w_star (j.1 + 1)) + w_star j) := by
      have hsub_γ : γHat - γ_t = (1 - t₀) • (γHat - γ_max) := by
        ext r; simp only [γ_t, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub_γ, Matrix.smul_vecMul]
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hident]; exact combo_mem_openQuadSet hP.isSymm hP.neg_block22_posDef (hw_star j)
      ((mem_cumParamsHist_iff.mp hγ_max_mem).2 j) (sub_nonneg.mpr ht₀_le) (by linarith)
  have hU_in : {p : (Fin m → Fin T → ℝ) × X | ∀ j : Fin m,
      (γHat - γ_t) ᵥ* localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ p.1 (j.1 + 1)) +
        p.1 j ∈ openQuadSet P} ∈ 𝓝 (w_star, x_star) := by
    rw [show {p : (Fin m → Fin T → ℝ) × X | ∀ j : Fin m,
        (γHat - γ_t) ᵥ* localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ p.1 (j.1 + 1)) +
          p.1 j ∈ openQuadSet P} = ⋂ j : Fin m, {p | (γHat - γ_t) ᵥ*
        localFeatureMatrix φ F (trajHist φ F P γHat w₀ z₀ p.1 (j.1 + 1)) + p.1 j ∈
          openQuadSet P} by ext; simp, Filter.iInter_mem]
    intro j
    have hcont_mk : ContinuousAt
        (fun p : (Fin m → Fin T → ℝ) × X ↦ (p, γ_t)) (w_star, x_star) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (hres_contAt j γ_t).tendsto.comp hcont_mk.tendsto
      ((isOpen_openQuadSet P).mem_nhds (hγ_t_open j))
  have hg_low : {p : (Fin m → Fin T → ℝ) × X | L - ε < g (p.2, γ_t)} ∈ 𝓝 (w_star, x_star) :=
    (isOpen_lt continuous_const (hg.comp (continuous_snd.prodMk continuous_const))).mem_nhds
      (by change L - ε < g (x_star, γ_t); linarith)
  obtain ⟨δ, hδ_pos, hball_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hU_up (Filter.inter_mem hU_in hg_low))
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  obtain ⟨hp_up, hp_in, hp_low⟩ := hball_sub hp
  have hp_w_open : p.1 ∈ openHistorySet P m :=
    (@Set.mem_of_subset_of_mem _ _ _ (p, γHat) hprod_up ⟨hp_up, hΓ₀_sub_B hγHat0⟩).1
  have hγ_t_mem : γ_t ∈ cumParamsHist φ F P γHat w₀ z₀ p.1 :=
    mem_cumParamsHist_iff.mpr ⟨hγ_t_Γ₀, fun j ↦ openQuadSet_subset_quadSet P (hp_in j)⟩
  have hcomp_p : IsCompact ((fun γ ↦ g (p.2, γ)) '' cumParamsHist φ F P γHat w₀ z₀ p.1) :=
    (hK_comp p.1).image (hg.comp (continuous_const.prodMk continuous_id))
  have hlo : L - ε < sSup ((fun γ ↦ g (p.2, γ)) '' cumParamsHist φ F P γHat w₀ z₀ p.1) :=
    lt_of_lt_of_le hp_low (le_csSup hcomp_p.bddAbove ⟨γ_t, hγ_t_mem, rfl⟩)
  have hle_half : sSup ((fun γ ↦ g (p.2, γ)) '' cumParamsHist φ F P γHat w₀ z₀ p.1) ≤
      L + ε / 2 := by
    refine csSup_le ((hK_ne p.1 hp_w_open).image _) ?_; rintro _ ⟨γ, hγ, rfl⟩
    exact ((@Set.mem_of_subset_of_mem _ _ _ (p, γ) hprod_up
      ⟨hp_up, hΓ₀_sub_B (mem_cumParamsHist_iff.mp hγ).1⟩).2 hγ).le
  change dist (sSup ((fun γ ↦ g (p.2, γ)) '' cumParamsHist φ F P γHat w₀ z₀ p.1)) L < ε
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma trajHist_continuousOn_aux {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) :
    ∀ (m : ℕ), (∀ r ≤ m,
      ContinuousOn (fun w : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w r)
        (openHistorySet P m)) ∧
      ContinuousOn (fun w : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w (m + 1))
        (openHistorySet P m) := by
  have hstep_from_le : ∀ (m : ℕ),
      (∀ r ≤ m, ContinuousOn (fun w : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w r)
        (openHistorySet P m)) →
      ContinuousOn (fun w : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w (m + 1))
        (openHistorySet P m) := by
    intro m hle
    have hphi_joint : ContinuousOn
        (fun p : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦
          phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ p.1) p.2)
        (openHistorySet P m ×ˢ Set.univ) := by
      have hg_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) ↦
          paramFun φ q.2 q.1) := by simp only [paramFun_eq_sum]; fun_prop
      exact (sSup_cumParamsHist_continuousOn_of_traj_continuousOn hP hrank0 hw₀ hφ
        (fun j ↦ hle (j.1 + 1) j.isLt) hg_cont).congr fun p _ ↦ phiUpper_def φ _ _
    set C : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (Set.range F)
    have hC_comp : IsCompact C := (Set.finite_range F).isCompact_convexHull ℝ
    set v_opt : (Fin m → Fin T → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ trajHist φ F P γHat w₀ z₀ w (m + 1) - trajHist φ F P γHat w₀ z₀ w m
    have hv_spec : ∀ w ∈ openHistorySet P m,
        v_opt w ∈ C ∧ IsMinOn (fun v ↦ phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ w)
          (trajHist φ F P γHat w₀ z₀ w m + v)) C (v_opt w) := fun w hw ↦ by
      have hW_mem : ∀ r, extendNoiseHistory w₀ w r ∈ quadSet P :=
        extendNoiseHistory_mem_quadSet hw₀ fun j ↦ openQuadSet_subset_quadSet P (hw j)
      have hrun := isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn
        (φ := φ) (F := F) (γHat := γHat) hP hT hrank0 hW_mem
        (by simpa only [extendNoiseHistory_zero] using hstrict0)
      obtain ⟨hz_mem, hz_min⟩ := (isOnlineOptimizationRun_iff.mp hrun).2 m
      rw [← trajHist_def, ← trajHist_def] at hz_mem hz_min; rw [← cumParamsHist_def] at hz_min
      refine ⟨mem_localSearchSet_iff.mp hz_mem, fun v hv ↦ ?_⟩
      have hle_min : phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ w)
          (trajHist φ F P γHat w₀ z₀ w m + v_opt w) ≤
          phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ w)
            (trajHist φ F P γHat w₀ z₀ w m + v) := by
        rw [add_sub_cancel]; exact hz_min (add_mem_localSearchSet_iff.mpr hv)
      exact hle_min
    have hv_cont : ContinuousOn v_opt (openHistorySet P m) := by
      rw [(isOpen_openHistorySet P m).continuousOn_iff]
      intro w_star hw_star; rw [Metric.continuousAt_iff]; intro r hr_pos
      set K_out : Set (EuclideanSpace ℝ (Fin n)) := C \ Metric.ball (v_opt w_star) r
      have hK_out_comp : IsCompact K_out := hC_comp.diff Metric.isOpen_ball
      set obj : (Fin m → Fin T → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun w v ↦ phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ w)
          (trajHist φ F P γHat w₀ z₀ w m + v)
      have hobj_contAt : ∀ v₀ : EuclideanSpace ℝ (Fin n),
          ContinuousAt (fun q : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦ obj q.1 q.2)
            (w_star, v₀) := fun v₀ ↦ by
        have hw_at : ContinuousAt (fun w : Fin m → Fin T → ℝ ↦
            trajHist φ F P γHat w₀ z₀ w m) w_star :=
          (isOpen_openHistorySet P m).continuousOn_iff.mp (hle m le_rfl) hw_star
        have hsum_at : ContinuousAt
            (fun q : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦
              trajHist φ F P γHat w₀ z₀ q.1 m + q.2) (w_star, v₀) :=
          (ContinuousAt.comp (g := fun w ↦ trajHist φ F P γHat w₀ z₀ w m) hw_at
            continuous_fst.continuousAt).add continuous_snd.continuousAt
        have h2 : ContinuousAt
            (fun p : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦
              phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ p.1) p.2)
            (w_star, trajHist φ F P γHat w₀ z₀ w_star m + v₀) :=
          ((isOpen_openHistorySet P m).prod isOpen_univ).continuousOn_iff.mp hphi_joint
            ⟨hw_star, trivial⟩
        exact h2.tendsto.comp (continuous_fst.continuousAt.prodMk_nhds hsum_at)
      have hstrict_star : StrictConvexOn ℝ Set.univ
          (phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ w_star)) :=
        strictConvexOn_phiUpper_of_subset (fun _ hγ ↦ (mem_cumParamsHist_iff.mp hγ).1)
          (cumParamsHist_nonempty γHat hw₀ z₀ hw_star)
          (isCompact_cumParamsHist γHat hP hw₀ hrank0 w_star).isClosed
          ((isCompact_consistentParams_iff_rank_eq hP
            ⟨γHat, trueParam_mem_consistentParams hw₀ rfl⟩).mpr hrank0) hstrict0
      set S_sep : Set ((Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n)) :=
        {q | obj q.1 (v_opt w_star) < obj q.1 q.2}
      have hS_sep_nhds : S_sep ∈ 𝓝ˢ ({w_star} ×ˢ K_out) := by
        rw [mem_nhdsSet_iff_forall]
        rintro ⟨w', v⟩ ⟨hw', hvC, hv_not_ball⟩
        dsimp only at hw'; rw [Set.mem_singleton_iff.mp hw']
        have hv_ne : v_opt w_star ≠ v := fun h_eq ↦
          hv_not_ball (h_eq ▸ Metric.mem_ball_self hr_pos)
        have hW_mem : ∀ r, extendNoiseHistory w₀ w_star r ∈ quadSet P :=
          extendNoiseHistory_mem_quadSet hw₀ fun j ↦ openQuadSet_subset_quadSet P (hw_star j)
        have hrun := isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn
          (φ := φ) (F := F) (γHat := γHat) hP hT hrank0 hW_mem
          (by simpa only [extendNoiseHistory_zero] using hstrict0)
        obtain ⟨hz_mem, hz_min⟩ := (isOnlineOptimizationRun_iff.mp hrun).2 m
        rw [← trajHist_def, ← trajHist_def] at hz_mem hz_min; rw [← cumParamsHist_def] at hz_min
        have hlt_val : obj w_star (v_opt w_star) < obj w_star v := by
          dsimp only [obj]
          rw [show trajHist φ F P γHat w₀ z₀ w_star m + v_opt w_star =
              trajHist φ F P γHat w₀ z₀ w_star (m + 1) from add_sub_cancel _ _]
          exact strict_lt_of_isMinOn_of_strictConvexOn
            (convex_localSearchSet F _) hstrict_star hz_mem
            (add_mem_localSearchSet_iff.mpr hvC) hz_min
            (fun h_add ↦ hv_ne (by dsimp only [v_opt]; rw [h_add, add_sub_cancel_left]))
        have hleft_cont : ContinuousAt
            (fun q : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦ obj q.1 (v_opt w_star))
            (w_star, v) := by
          have h2 : ContinuousAt
              (fun q : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦ (q.1, v_opt w_star))
              (w_star, v) := (continuous_fst.prodMk continuous_const).continuousAt
          exact (hobj_contAt (v_opt w_star)).tendsto.comp h2.tendsto
        filter_upwards [((hobj_contAt v).sub hleft_cont).preimage_mem_nhds
          (Ioi_mem_nhds (sub_pos.mpr hlt_val))] with q hq using sub_pos.mp hq
      rw [(isCompact_singleton (x := w_star)).nhdsSet_prod_eq hK_out_comp,
        nhdsSet_singleton, Filter.mem_prod_iff] at hS_sep_nhds
      obtain ⟨U_sep, hU_sep, B_sep, hB_sep, hprod_sep⟩ := hS_sep_nhds
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem ((isOpen_openHistorySet P m).mem_nhds hw_star) hU_sep)
      refine ⟨δ, hδ_pos, fun w' hw' ↦ ?_⟩
      obtain ⟨hw'_open, hw'_sep⟩ := hball_sub hw'
      obtain ⟨hv'_C, hv'_min⟩ := hv_spec w' hw'_open
      by_contra hnot_ball
      have hv'_B : v_opt w' ∈ B_sep := subset_of_mem_nhdsSet hB_sep
        ⟨hv'_C, fun hmem ↦ hnot_ball (by simpa [Metric.mem_ball] using hmem)⟩
      exact (@Set.mem_of_subset_of_mem _ _ _ (w', v_opt w') hprod_sep ⟨hw'_sep, hv'_B⟩).not_ge
        (hv'_min (hv_spec w_star hw_star).1)
    rw [show (fun w : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w (m + 1)) =
      fun w ↦ trajHist φ F P γHat w₀ z₀ w m + v_opt w from funext fun _ ↦ (add_sub_cancel _ _).symm]
    exact (hle m le_rfl).add hv_cont
  intro m; induction m with
  | zero =>
    have hle0 : ∀ r ≤ 0,
        ContinuousOn (fun w : Fin 0 → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w r)
          (openHistorySet P 0) := fun r hr ↦ by
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      simpa only [trajHist_zero] using continuousOn_const
    exact ⟨hle0, hstep_from_le 0 hle0⟩
  | succ m ih =>
    have hinit_cont : Continuous (Fin.init : (Fin (m + 1) → Fin T → ℝ) → Fin m → Fin T → ℝ) :=
      continuous_pi fun j ↦ continuous_apply j.castSucc
    have hinit_maps : Set.MapsTo (Fin.init : (Fin (m + 1) → Fin T → ℝ) → Fin m → Fin T → ℝ)
        (openHistorySet P (m + 1)) (openHistorySet P m) := fun _ hw ↦ init_mem_openHistorySet hw
    have hle_succ : ∀ r ≤ m + 1,
        ContinuousOn (fun w : Fin (m + 1) → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w r)
          (openHistorySet P (m + 1)) := fun r hr ↦ by
      rw [show (fun w : Fin (m + 1) → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w r) =
        (fun u : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ u r) ∘ Fin.init from
          funext fun w ↦ trajHist_init φ F P γHat w₀ z₀ w hr]
      rcases Nat.of_le_succ hr with hrm | rfl
      · exact (ih.1 r hrm).comp hinit_cont.continuousOn hinit_maps
      · exact ih.2.comp hinit_cont.continuousOn hinit_maps
    exact ⟨hle_succ, hstep_from_le (m + 1) hle_succ⟩

/-- Continuity of `w ↦ trajHist φ F P γHat w₀ z₀ w r` on `openHistorySet P m` for `r ≤ m + 1`. -/
theorem continuousOn_trajHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) {m r : ℕ} (hr : r ≤ m + 1) :
    ContinuousOn (fun w : Fin m → Fin T → ℝ ↦ trajHist φ F P γHat w₀ z₀ w r)
      (openHistorySet P m) := by
  have haux := trajHist_continuousOn_aux hP hT hrank0 hw₀ hstrict0 hφ m
  rcases Nat.of_le_succ hr with hrm | rfl; exacts [haux.1 r hrm, haux.2]

/-- Joint continuity on `openHistorySet P m ×ˢ Set.univ` of parametric suprema
`(w, x) ↦ sSup ((fun γ ↦ g (x, γ)) '' cumParamsHist φ F P γHat w₀ z₀ w)`. -/
theorem continuousOn_sSup_cumParamsHist {X : Type*} [MetricSpace X]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) {g : X × (Fin k → ℝ) → ℝ} (hg : Continuous g) :
    ContinuousOn
      (fun p : (Fin m → Fin T → ℝ) × X ↦
        sSup ((fun γ ↦ g (p.2, γ)) '' cumParamsHist φ F P γHat w₀ z₀ p.1))
      (openHistorySet P m ×ˢ Set.univ) :=
  sSup_cumParamsHist_continuousOn_of_traj_continuousOn hP hrank0 hw₀ hφ
    (fun j ↦ continuousOn_trajHist hP hT hrank0 hw₀ hstrict0 hφ (Nat.le_succ_of_le j.isLt)) hg

/-- Joint continuity of `(w, y) ↦ phiUpper φ (cumParamsHist ... w) y` on
`openHistorySet P m ×ˢ Set.univ`. -/
theorem continuousOn_phiUpper_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) :
    ContinuousOn
      (fun p : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ p.1) p.2)
      (openHistorySet P m ×ˢ Set.univ) := by
  have hg : Continuous (fun q : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) ↦ paramFun φ q.2 q.1) := by
    simp only [paramFun_eq_sum]; fun_prop
  exact (continuousOn_sSup_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ hg).congr
    fun p _ ↦ phiUpper_def φ _ _

/-- Joint continuity of `(w, y) ↦ phiLower φ (cumParamsHist ... w) y` on
`openHistorySet P m ×ˢ Set.univ`. -/
theorem continuousOn_phiLower_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) :
    ContinuousOn
      (fun p : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        phiLower φ (cumParamsHist φ F P γHat w₀ z₀ p.1) p.2)
      (openHistorySet P m ×ˢ Set.univ) := by
  have hg : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) ↦ -paramFun φ q.2 q.1) := by
    simp only [paramFun_eq_sum]; fun_prop
  refine (continuousOn_sSup_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ hg).neg.congr ?_
  rintro ⟨w, y⟩ ⟨hw, -⟩; dsimp only [Pi.neg_apply]
  rw [phiLower_eq_neg_phiUpper_neg φ (isCompact_cumParamsHist γHat hP hw₀ hrank0 w).isBounded
    (cumParamsHist_nonempty γHat hw₀ z₀ hw) y, phiUpper_def]
  congr 2; ext v; simp [paramFun_eq_sum, Finset.sum_neg_distrib]

/-- Joint continuity of `(w, y) ↦ uncertainty φ (cumParamsHist ... w) y` on
`openHistorySet P m ×ˢ Set.univ`. -/
theorem continuousOn_uncertainty_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) :
    ContinuousOn
      (fun p : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        uncertainty φ (cumParamsHist φ F P γHat w₀ z₀ p.1) p.2)
      (openHistorySet P m ×ˢ Set.univ) :=
  ((continuousOn_phiUpper_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ).sub
    (continuousOn_phiLower_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ)).congr
    fun _ _ ↦ uncertainty_def φ _ _

/-- Joint continuity of `(w, u) ↦ supportFun (shiftedParamSet γHat (cumParamsHist ... w)) u` on
`openHistorySet P m ×ˢ Set.univ`. -/
theorem continuousOn_supportFun_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) :
    ContinuousOn
      (fun p : (Fin m → Fin T → ℝ) × EuclideanSpace ℝ (Fin k) ↦
        supportFun (shiftedParamSet γHat (cumParamsHist φ F P γHat w₀ z₀ p.1)) p.2)
      (openHistorySet P m ×ˢ Set.univ) := by
  have hg : Continuous (fun q : EuclideanSpace ℝ (Fin k) × (Fin k → ℝ) ↦
      @inner ℝ _ _ q.1 (WithLp.toLp 2 (q.2 - γHat))) :=
    continuous_fst.inner ((PiLp.continuous_toLp 2 _).comp (continuous_snd.sub continuous_const))
  refine (continuousOn_sSup_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ hg).congr ?_
  rintro ⟨w, u⟩ _; simp [supportFun_def, shiftedParamSet_def, Set.image_image]

private lemma exists_nhds_uniform_close_on_isCompact {W_dom Y : Type*}
    [MetricSpace W_dom] [TopologicalSpace Y] {U : Set W_dom} (hU : IsOpen U)
    {K : Set Y} (hK : IsCompact K) {f : W_dom × Y → ℝ} (hf : ContinuousOn f (U ×ˢ Set.univ))
    {w_star : W_dom} (hw_star : w_star ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w', dist w' w_star < δ →
      w' ∈ U ∧ ∀ y ∈ K, |f (w', y) - f (w_star, y)| < ε := by
  set S_close : Set (W_dom × Y) := {q | q.1 ∈ U ∧ |f q - f (w_star, q.2)| < ε}
  have hS_nhds : S_close ∈ 𝓝ˢ ({w_star} ×ˢ K) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨w', y⟩ ⟨hw', _⟩; dsimp only at hw'; rw [Set.mem_singleton_iff.mp hw']
    have hcont_at : ContinuousAt f (w_star, y) :=
      (hU.prod isOpen_univ).continuousOn_iff.mp hf ⟨hw_star, trivial⟩
    have hdiff_at : ContinuousAt (fun q : W_dom × Y ↦ |f q - f (w_star, q.2)|) (w_star, y) :=
      (hcont_at.sub (ContinuousAt.comp hcont_at
        (continuous_const.prodMk continuous_snd).continuousAt)).abs
    have hpre := hdiff_at.preimage_mem_nhds
      ((show |f (w_star, y) - f (w_star, y)| = 0 by simp) ▸ Iio_mem_nhds hε)
    filter_upwards [(hU.preimage continuous_fst).mem_nhds hw_star, hpre] with _ hq1 hq2 using
      ⟨hq1, hq2⟩
  rw [(isCompact_singleton (x := w_star)).nhdsSet_prod_eq hK,
    nhdsSet_singleton, Filter.mem_prod_iff] at hS_nhds
  obtain ⟨U_w, hU_w, V_y, hV_y, hprod⟩ := hS_nhds
  have hK_sub : K ⊆ V_y := subset_of_mem_nhdsSet hV_y
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hw_star) hU_w)
  exact ⟨δ, hδ_pos, fun w' hw' ↦ ⟨(hball_sub hw').1, fun y hy ↦
    (@Set.mem_of_subset_of_mem _ _ _ (w', y) hprod ⟨(hball_sub hw').2, hK_sub hy⟩).2⟩⟩

/-- Continuity of `w ↦ meanWidth (shiftedParamSet γHat (cumParamsHist ... w))` on
`openHistorySet P m`. -/
theorem continuousOn_meanWidth_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) :
    ContinuousOn
      (fun w : Fin m → Fin T → ℝ ↦
        meanWidth (shiftedParamSet γHat (cumParamsHist φ F P γHat w₀ z₀ w)))
      (openHistorySet P m) := by
  have hsupp := continuousOn_supportFun_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ
  let ν := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  rw [(isOpen_openHistorySet P m).continuousOn_iff]
  intro w_star hw_star; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_nhds_uniform_close_on_isCompact (isOpen_openHistorySet P m)
    (isCompact_closedBall 0 1) hsupp hw_star (half_pos hε)
  refine ⟨δ, hδ_pos, fun w' hw' ↦ ?_⟩
  have hbdd_hist : ∀ w : Fin m → Fin T → ℝ,
      Bornology.IsBounded (shiftedParamSet γHat (cumParamsHist φ F P γHat w₀ z₀ w)) := fun w ↦
    (isCompact_shiftedParamSet γHat (isCompact_cumParamsHist γHat hP hw₀ hrank0 w)).isBounded
  have hint' := integrable_supportFun (hbdd_hist w')
  have hint_star := integrable_supportFun (hbdd_hist w_star)
  rw [Real.dist_eq, meanWidth_def, meanWidth_def, ← integral_sub hint' hint_star]
  have hae : ∀ᵐ u ∂ν,
      ‖supportFun (shiftedParamSet γHat (cumParamsHist φ F P γHat w₀ z₀ w')) u -
        supportFun (shiftedParamSet γHat (cumParamsHist φ F P γHat w₀ z₀ w_star)) u‖ ≤ ε / 2 := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin k)) 1] with u hu
    rw [Real.norm_eq_abs]; exact ((hδ w' hw').2 u hu).le
  have hnorm_le : |∫ u, (supportFun (shiftedParamSet γHat (cumParamsHist φ F P γHat w₀ z₀ w')) u -
        supportFun (shiftedParamSet γHat (cumParamsHist φ F P γHat w₀ z₀ w_star)) u) ∂ν| ≤
      ε / 2 := by
    calc |∫ u, _ ∂ν| = ‖∫ u, _ ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖_‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 2) ∂ν := integral_mono_ae (hint'.sub hint_star).norm (integrable_const _) hae
      _ = ε / 2 := by simp [probReal_univ]
  linarith

/-- Continuity of the worst-case Euclidean parameter error
`w ↦ sSup ((fun γ ↦ ‖WithLp.toLp 2 (γ - γHat)‖) '' cumParamsHist ... w)` on `openHistorySet P m`. -/
theorem continuousOn_maxDist_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) :
    ContinuousOn
      (fun w : Fin m → Fin T → ℝ ↦
        sSup ((fun γ ↦ ‖WithLp.toLp 2 (γ - γHat)‖) '' cumParamsHist φ F P γHat w₀ z₀ w))
      (openHistorySet P m) := by
  have hg : Continuous (fun q : Unit × (Fin k → ℝ) ↦ ‖WithLp.toLp 2 (q.2 - γHat)‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_snd.sub continuous_const))
  have hprod := continuousOn_sSup_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ hg
  exact hprod.comp (continuous_id.prodMk (continuous_const (y := ()))).continuousOn
    fun w hw ↦ ⟨hw, trivial⟩

private lemma continuousOn_sSup_image_isCompact {W_dom Y : Type*}
    [MetricSpace W_dom] [TopologicalSpace Y] {U : Set W_dom} (hU : IsOpen U)
    {S : Set Y} (hS_ne : S.Nonempty) (hS : IsCompact S)
    {f : W_dom × Y → ℝ} (hf : ContinuousOn f (U ×ˢ Set.univ)) :
    ContinuousOn (fun w : W_dom ↦ sSup ((fun y ↦ f (w, y)) '' S)) U := by
  rw [hU.continuousOn_iff]; intro w_star hw_star; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_nhds_uniform_close_on_isCompact hU hS hf hw_star (half_pos hε)
  refine ⟨δ, hδ_pos, fun w' hw' ↦ ?_⟩
  obtain ⟨hw'_open, hclose_all⟩ := hδ w' hw'
  have hcomp_for : ∀ w ∈ U, IsCompact ((fun y ↦ f (w, y)) '' S) := fun w hw ↦
    hS.image_of_continuousOn
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hw, trivial⟩)
  have hle1 : sSup ((fun y ↦ f (w', y)) '' S) ≤ sSup ((fun y ↦ f (w_star, y)) '' S) + ε / 2 := by
    refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
    linarith [(abs_lt.mp (hclose_all y hy)).2,
      le_csSup (hcomp_for w_star hw_star).bddAbove ⟨y, hy, rfl⟩]
  have hle2 : sSup ((fun y ↦ f (w_star, y)) '' S) ≤ sSup ((fun y ↦ f (w', y)) '' S) + ε / 2 := by
    refine csSup_le (hS_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
    linarith [(abs_lt.mp (hclose_all y hy)).1,
      le_csSup (hcomp_for w' hw'_open).bddAbove ⟨y, hy, rfl⟩]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Continuity of `w ↦ sSup (uncertainty φ (cumParamsHist ... w) '' S)` on `openHistorySet P m`
for any nonempty compact set `S`. -/
theorem continuousOn_sSup_uncertainty_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS : IsCompact S) :
    ContinuousOn
      (fun w : Fin m → Fin T → ℝ ↦ sSup (uncertainty φ (cumParamsHist φ F P γHat w₀ z₀ w) '' S))
      (openHistorySet P m) :=
  continuousOn_sSup_image_isCompact (isOpen_openHistorySet P m) hS_ne hS
    (continuousOn_uncertainty_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ)

/-- Continuity of `w ↦ sInf (phiUpper φ (cumParamsHist ... w) '' S)` on `openHistorySet P m`
for any nonempty compact set `S`. -/
theorem continuousOn_sInf_phiUpper_cumParamsHist {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Fin T → EuclideanSpace ℝ (Fin n)} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {γHat : Fin k → ℝ} {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS : IsCompact S) :
    ContinuousOn
      (fun w : Fin m → Fin T → ℝ ↦ sInf (phiUpper φ (cumParamsHist φ F P γHat w₀ z₀ w) '' S))
      (openHistorySet P m) := by
  refine (continuousOn_sSup_image_isCompact (isOpen_openHistorySet P m) hS_ne hS
    (continuousOn_phiUpper_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ).neg).neg.congr
    fun w _ ↦ ?_
  dsimp only [Pi.neg_apply]; rw [← Real.sInf_neg]; congr 1; ext v; simp

end HistoryRegularity

end Papers.arxiv_2506_07622
