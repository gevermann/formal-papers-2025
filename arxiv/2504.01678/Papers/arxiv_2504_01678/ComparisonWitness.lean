module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01678.UniformSOCP
public import Papers.arxiv_2504_01678.TriangularSOCP

/-!
# Kernel Comparison (Section 6.3) and 2-Bar Truss Non-Vacuity Witness (Section 6.1)

This module formalizes two concluding results from Section 6 of Fujiyama and Kanno
(`arXiv:2504.01678`) under standard Lean axioms:

1. **Kernel Comparison (`6.tex:348`, Section 6.3)**:
   - `upsilonKernel_triangularKernel_le_rectKernel`: pointwise ordering
     `upsilonKernel triangularKernel h c ≤ upsilonKernel rectKernel h c` for every `h > 0` and
     `c : ℝ`.
   - Feasible-set inclusions (`droComplianceFeasible_rectKernel_subset_triangularKernel`,
     `droECVaRFeasible_rectKernel_subset_triangularKernel`,
     `kdeApproxFeasible_rectKernel_subset_triangularKernel`,
     `extensionFeasible_rectKernel_subset_triangularKernel`,
     `extensionModifiedFeasible_rectKernel_subset_triangularKernel`, and
     `exists_extensionModifiedTriangular_of_uniform`) and optimal-value dominance
     (`iInf_extensionModifiedTriangularObj_le_iInf_extensionModifiedUniformObj`,
     `iInf_extensionTau0TriangularObj_le_iInf_extensionTau0UniformObj`).
2. **Concrete 2-Bar Truss Witness (`6.tex:8-64`, Figure `fig:2-bar_truss`, Section 6.1)**:
   - `twoBarTruss`: the concrete `m = 2, d = 2` right-isosceles truss (horizontal bar of length `1`,
     45-degree diagonal bar of length `√2`, `E = 20`, `V_bar = 1000`, `γ = 19/20`, `h = 10`,
     `τ = 3/10`, `n = 2` distinct nonzero loads, uniform nominal weights `w₀ = ![1/2, 1/2]`).
   - `twoBarTruss_joint_witness`: joint inhabitation of `StructuralTruss.IsWellPosed`,
     `droECVaRFeasible`, `droComplianceFeasible`, `extensionFeasible`, `extensionModifiedFeasible`,
     `extensionModifiedUniformFeasible`, `extensionModifiedTriangularFeasible`,
     `extensionTau0UniformFeasible`, and `extensionTau0TriangularFeasible`.
   - `twoBarTruss_infeasible_of_neg_nu`: negative feasibility boundary showing infeasibility of
     `\eqref{DRO_Compliance}` for every `ν < 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open Filter Set BigOperators ProbabilityTheory

/-! ### Section 6.3: Uniform vs. Triangular Kernel Comparison -/

section KernelComparison

/-- Pointwise kernel dominance (`6.tex:348`): for every bandwidth `h > 0` and `c : ℝ`,
the smoothed excess-loss kernel for the triangular kernel is bounded above by that for the
uniform (rectangular) kernel. -/
theorem upsilonKernel_triangularKernel_le_rectKernel {h : ℝ} (hh : 0 < h) (c : ℝ) :
    upsilonKernel triangularKernel h c ≤ upsilonKernel rectKernel h c := by
  rw [upsilonKernel_triangularKernel_eq hh c, upsilonKernel_rectKernel_eq hh c]
  have hden : 0 < 12 * h ^ 2 := by positivity
  by_cases h1 : c < -h
  · simp [h1]
  · have hc_ge : -h ≤ c := not_lt.mp h1
    by_cases h2 : c < 0
    · have hc_lt : c < h := lt_trans h2 hh
      simp only [h1, ite_false, h2, ite_true, hc_lt]
      rw [← sub_nonneg]
      have hdiff : (c + h) ^ 2 / (4 * h) - (c + h) ^ 3 / (6 * h ^ 2) =
          (c + h) ^ 2 * (h - 2 * c) / (12 * h ^ 2) := by
        field_simp [hh.ne']
        ring
      rw [hdiff]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hden.le
    · have hc_nn : 0 ≤ c := not_lt.mp h2
      by_cases h3 : c < h
      · simp only [h1, ite_false, h2, h3, ite_true]
        rw [← sub_nonneg]
        have hdiff : (c + h) ^ 2 / (4 * h) - ((h - c) ^ 3 / (6 * h ^ 2) + c) =
            (h - c) ^ 2 * (h + 2 * c) / (12 * h ^ 2) := by
          field_simp [hh.ne']
          ring
        rw [hdiff]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hden.le
      · simp [h1, h2, h3]

/-- Feasible-set inclusion for `\eqref{DRO_Compliance}` from `rectKernel` to `triangularKernel`. -/
theorem droComplianceFeasible_rectKernel_subset_triangularKernel {m d n : ℕ}
    {T : StructuralTruss m d} {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal}
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℝ} {α : ℝ}
    (hfeas : droComplianceFeasible T rectKernel h φ w₀ τ γ ν ξ x α) :
    droComplianceFeasible T triangularKernel h φ w₀ τ γ ν ξ x α := by
  rw [droComplianceFeasible_iff] at hfeas ⊢
  refine ⟨hfeas.1, hfeas.2.1, fun w hwW ↦ ?_⟩
  have hwnn : ∀ i, 0 ≤ w i := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hwW).1.nonneg
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hfeas.2.2 w hwW)
  exact mul_le_mul_of_nonneg_left (upsilonKernel_triangularKernel_le_rectKernel hh _) (hwnn i)

/-- Feasible-set inclusion for `\eqref{ECVaR}` from `rectKernel` to `triangularKernel` over
`γ ∈ [0, 1)`. -/
theorem droECVaRFeasible_rectKernel_subset_triangularKernel {m d n : ℕ}
    {T : StructuralTruss m d} {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal}
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} (hγ : γ ∈ Set.Ico 0 1)
    {ξ : Fin n → EuclideanSpace ℝ (Fin d)} {x : Fin m → ℝ}
    (hfeas : droECVaRFeasible T rectKernel h φ w₀ τ γ ν ξ x) :
    droECVaRFeasible T triangularKernel h φ w₀ τ γ ν ξ x := by
  rw [droECVaRFeasible_iff] at hfeas ⊢
  refine ⟨hfeas.1, hfeas.2.1, fun w hwW ↦ ?_⟩
  have hwP : IsProbDist w := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hwW).1
  let c : Fin n → ℝ := fun i ↦ (T.compliance x (ξ i)).toReal
  have hrect : expectedShortfall (weightedKDEMeasure rectKernel h w c) γ ≤ ν :=
    hfeas.2.2 w hwW
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · rw [expectedShortfall_weightedKDEMeasure_zero isPaperKernel_triangularKernel hh hwP]
    rw [expectedShortfall_weightedKDEMeasure_zero isPaperKernel_rectKernel hh hwP] at hrect
    exact hrect
  · have hγ_oo : γ ∈ Ioo 0 1 := ⟨hγ_pos, hγ.2⟩
    obtain ⟨α, hα⟩ := (isLeast_rockafellarUryasevObj_weightedKDEMeasure
      isPaperKernel_rectKernel hh hwP c hγ_oo).1
    have hle_tri : expectedShortfall (weightedKDEMeasure triangularKernel h w c) γ ≤
        rockafellarUryasevObj (weightedKDEMeasure triangularKernel h w c) γ α :=
      (isLeast_rockafellarUryasevObj_weightedKDEMeasure
        isPaperKernel_triangularKernel hh hwP c hγ_oo).2 ⟨α, rfl⟩
    have hru_le : rockafellarUryasevObj (weightedKDEMeasure triangularKernel h w c) γ α ≤
        rockafellarUryasevObj (weightedKDEMeasure rectKernel h w c) γ α := by
      rw [rockafellarUryasevObj_weightedKDEMeasure isPaperKernel_triangularKernel hh hwP,
        rockafellarUryasevObj_weightedKDEMeasure isPaperKernel_rectKernel hh hwP]
      have hsum : ∑ i, w i * upsilonKernel triangularKernel h (c i - α) ≤
          ∑ i, w i * upsilonKernel rectKernel h (c i - α) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (upsilonKernel_triangularKernel_le_rectKernel hh _) (hwP.nonneg i)
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sub_pos.mpr hγ.2).le))
    exact hle_tri.trans (hru_le.trans (hα.trans_le hrect))

/-- Feasible-set inclusion for Remark 1 (`\eqref{KDE-based approximation}`) from `rectKernel` to
`triangularKernel`. -/
theorem kdeApproxFeasible_rectKernel_subset_triangularKernel {m d n : ℕ}
    {T : StructuralTruss m d} {h : ℝ} (hh : 0 < h) {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    {γ : ℝ} (hγ : γ < 1) {ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℝ} {α : ℝ}
    (hfeas : kdeApproxFeasible T rectKernel h w₀ γ ν ξ x α) :
    kdeApproxFeasible T triangularKernel h w₀ γ ν ξ x α := by
  rw [kdeApproxFeasible_iff] at hfeas ⊢
  refine ⟨hfeas.1, hfeas.2.1, ?_⟩
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hγ).le
  have hsum : ∑ i, w₀ i * upsilonKernel triangularKernel h ((T.compliance x (ξ i)).toReal - α) ≤
      ∑ i, w₀ i * upsilonKernel rectKernel h ((T.compliance x (ξ i)).toReal - α) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (upsilonKernel_triangularKernel_le_rectKernel hh _) (hw₀ i)
  linarith [mul_le_mul_of_nonneg_left hsum hinv_nn]

/-- Feasible-set inclusion for `\eqref{Extension}` from `rectKernel` to `triangularKernel`. -/
theorem extensionFeasible_rectKernel_subset_triangularKernel {m d n : ℕ}
    {T : StructuralTruss m d} {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal}
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {v : ExtensionVariables m n}
    (hfeas : extensionFeasible T rectKernel h φ w₀ τ γ ν ξ v) :
    extensionFeasible T triangularKernel h φ w₀ τ γ ν ξ v := by
  rw [extensionFeasible_iff] at hfeas ⊢
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, fun i ↦ ?_,
    hfeas.2.2.2.2.2.2⟩
  exact (sub_le_sub_right (upsilonKernel_triangularKernel_le_rectKernel hh _) v.η₁).trans
    (hfeas.2.2.2.2.2.1 i)

/-- Feasible-set inclusion for `\eqref{Extension_Modified}` from `rectKernel` to
`triangularKernel`. -/
theorem extensionModifiedFeasible_rectKernel_subset_triangularKernel {m d n : ℕ}
    {T : StructuralTruss m d} {h : ℝ} (hh : 0 < h) {w₀ : Fin n → ℝ} {τ γ ν : ℝ}
    {ξ : Fin n → EuclideanSpace ℝ (Fin d)} {v : ExtensionModifiedVariables m n}
    (hfeas : extensionModifiedFeasible T rectKernel h w₀ τ γ ν ξ v) :
    extensionModifiedFeasible T triangularKernel h w₀ τ γ ν ξ v := by
  rw [extensionModifiedFeasible_iff] at hfeas ⊢
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.2.1,
    fun i ↦ ?_⟩
  exact (sub_le_sub_right (upsilonKernel_triangularKernel_le_rectKernel hh _) v.η₁).trans
    (hfeas.2.2.2.2.2.2.2.2.2.2.2.2 i)

/-- Lifting (`6.tex:348`): every feasible point of `\eqref{Extension_Modified_Uniform_Compliance}`
projects to a feasible `(x, α)` in `\eqref{Extension_Modified_Triangular_Compliance}` with the
exact same objective value. -/
theorem exists_extensionModifiedTriangular_of_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} {τ γ ν : ℝ} {ξ : Fin n → EuclideanSpace ℝ (Fin d)}
    {vu : ExtensionModifiedUniformVariables m n}
    (hvu : extensionModifiedUniformFeasible T w₀ h τ γ ν ξ vu) :
    ∃ vt : ExtensionModifiedTriangularVariables m n,
      vt.x = vu.x ∧ vt.α = vu.α ∧
      extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ vt ∧
      extensionModifiedTriangularObj w₀ τ vt = extensionModifiedUniformObj w₀ τ vu := by
  obtain ⟨vm, hmx, hmα, hvm_rect, hvm_obj⟩ :=
    exists_extensionModified_of_extensionModifiedUniform hT hh hvu
  have hvm_tri := extensionModifiedFeasible_rectKernel_subset_triangularKernel hh hvm_rect
  obtain ⟨vt, htx, htα, hvt_tri, hvt_obj⟩ :=
    exists_extensionModifiedTriangular_of_extensionModified hT hh hvm_tri
  exact ⟨vt, htx.trans hmx, htα.trans hmα, hvt_tri, hvt_obj.trans hvm_obj⟩

/-- Optimal-value dominance (`6.tex:348`): the optimal value of
`\eqref{Extension_Modified_Triangular_Compliance}` is at most that of
`\eqref{Extension_Modified_Uniform_Compliance}`. -/
theorem iInf_extensionModifiedTriangularObj_le_iInf_extensionModifiedUniformObj {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    (w₀ : Fin n → ℝ) (τ γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (vt : {vt : ExtensionModifiedTriangularVariables m n //
        extensionModifiedTriangularFeasible T w₀ h τ γ ν ξ vt}),
        ((extensionModifiedTriangularObj w₀ τ vt.1 : ℝ) : EReal) ≤
      ⨅ (vu : {vu : ExtensionModifiedUniformVariables m n //
        extensionModifiedUniformFeasible T w₀ h τ γ ν ξ vu}),
        ((extensionModifiedUniformObj w₀ τ vu.1 : ℝ) : EReal) := by
  refine le_iInf fun vu ↦ ?_
  obtain ⟨vt, _, _, hvt_feas, hvt_obj⟩ :=
    exists_extensionModifiedTriangular_of_uniform hT hh vu.2
  exact iInf_le_of_le ⟨vt, hvt_feas⟩ (EReal.coe_le_coe_iff.mpr hvt_obj.le)

/-- `τ = 0` lifting from `\eqref{Extension_tau0_Uniform_Compliance}` to repaired
`\eqref{Extension_tau0_Triangular_Compliance}` with identical `(x, α)` and objective. -/
theorem exists_extensionTau0Triangular_of_uniform {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {γ : ℝ} (hγ : γ < 1) {ν : ℝ}
    {ξ : Fin n → EuclideanSpace ℝ (Fin d)} {vu : ExtensionTau0UniformVariables m n}
    (hvu : extensionTau0UniformFeasible T w₀ h γ ν ξ vu) :
    ∃ vt : ExtensionTau0TriangularVariables m n,
      vt.x = vu.x ∧ vt.α = vu.α ∧
      extensionTau0TriangularFeasible T w₀ h γ ν ξ vt ∧
      extensionTau0TriangularObj T w₀ ξ vt = extensionTau0UniformObj T w₀ ξ vu := by
  have hkde_rect :=
    (kdeApproxFeasible_rectKernel_iff_tau0Uniform hT hh hw₀ hγ ν ξ vu.x vu.α).mpr
      ⟨vu, rfl, rfl, hvu⟩
  have hkde_tri := kdeApproxFeasible_rectKernel_subset_triangularKernel hh hw₀ hγ hkde_rect
  obtain ⟨vt, htx, htα, hvt_tri⟩ :=
    (kdeApproxFeasible_triangularKernel_iff_tau0Triangular hT hh hw₀ hγ ν ξ vu.x vu.α).mp hkde_tri
  refine ⟨vt, htx, htα, hvt_tri, ?_⟩
  simp only [extensionTau0TriangularObj_apply, extensionTau0UniformObj_apply, htx]

/-- `τ = 0` optimal-value dominance: repaired `\eqref{Extension_tau0_Triangular_Compliance}`
achieves at most the optimal value of `\eqref{Extension_tau0_Uniform_Compliance}`. -/
theorem iInf_extensionTau0TriangularObj_le_iInf_extensionTau0UniformObj {m d n : ℕ}
    {T : StructuralTruss m d} (hT : T.IsWellPosed) {h : ℝ} (hh : 0 < h)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {γ : ℝ} (hγ : γ < 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (vt : {vt : ExtensionTau0TriangularVariables m n //
        extensionTau0TriangularFeasible T w₀ h γ ν ξ vt}),
        ((extensionTau0TriangularObj T w₀ ξ vt.1 : ℝ) : EReal) ≤
      ⨅ (vu : {vu : ExtensionTau0UniformVariables m n //
        extensionTau0UniformFeasible T w₀ h γ ν ξ vu}),
        ((extensionTau0UniformObj T w₀ ξ vu.1 : ℝ) : EReal) := by
  refine le_iInf fun vu ↦ ?_
  obtain ⟨vt, _, _, hvt_feas, hvt_obj⟩ :=
    exists_extensionTau0Triangular_of_uniform hT hh hw₀ hγ vu.2
  exact iInf_le_of_le ⟨vt, hvt_feas⟩ (EReal.coe_le_coe_iff.mpr hvt_obj.le)

end KernelComparison

/-! ### Section 6.1: Non-Vacuity Witness on the 2-Bar Truss (`fig:2-bar_truss`) -/

section TwoBarWitness

/-- Concrete 2-bar truss from Section 6.1 (`6.tex:8-14`, `fig:2-bar_truss`):
horizontal bar of length `1` along `e₁`, 45-degree diagonal bar of length `√2` along
`(1/√2, 1/√2)`, Young modulus `E = 20`, and volume bound `V_bar = 1000`. -/
def twoBarTruss : StructuralTruss 2 2 where
  lengths := ![1, Real.sqrt 2]
  barVectors := ![(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]]
  youngModulus := 20
  volumeBound := 1000

/-- Nominal uniform probability weights `w₀ = ![1 / 2, 1 / 2]` for the 2-scenario witness. -/
def twoBarWeights : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Two distinct nonzero load scenarios matching the right-and-upward load regime of
Section 6.1 (`6.tex:25-39`, `fig:2-bar_truss`). -/
def twoBarLoads : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![(!₂[100, 0] : EuclideanSpace ℝ (Fin 2)), !₂[100, 10]]

/-- Unfolding formula for `twoBarWeights`. -/
lemma twoBarWeights_def : twoBarWeights = ![1 / 2, 1 / 2] := by rfl

/-- Evaluation formula for `twoBarWeights`. -/
@[simp, grind =]
lemma twoBarWeights_apply (i : Fin 2) : twoBarWeights i = (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
  rfl

/-- Unfolding formula for `twoBarLoads`. -/
lemma twoBarLoads_def :
    twoBarLoads = ![(!₂[100, 0] : EuclideanSpace ℝ (Fin 2)), !₂[100, 10]] := by rfl

/-- Evaluation formula for `twoBarLoads`. -/
@[simp, grind =]
lemma twoBarLoads_apply (i : Fin 2) :
    twoBarLoads i =
      (![(!₂[100, 0] : EuclideanSpace ℝ (Fin 2)), !₂[100, 10]] :
        Fin 2 → EuclideanSpace ℝ (Fin 2)) i := by
  rfl

/-- `twoBarTruss` is well-posed (`IsWellPosed`). -/
theorem twoBarTruss_isWellPosed : twoBarTruss.IsWellPosed := by
  rw [StructuralTruss.isWellPosed_iff]
  refine ⟨fun j ↦ ?_, by dsimp [twoBarTruss]; norm_num, by dsimp [twoBarTruss]; norm_num⟩
  fin_cases j <;> dsimp [twoBarTruss] <;> positivity

/-- `twoBarWeights` is a strictly positive probability distribution. -/
theorem twoBarWeights_isProbDist :
    IsProbDist twoBarWeights ∧ ∀ i, 0 < twoBarWeights i := by
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> simp [twoBarWeights]
  · simp [Fin.sum_univ_two, twoBarWeights]; norm_num
  · fin_cases i <;> simp [twoBarWeights]

/-- The two scenarios in `twoBarLoads` are distinct and nonzero. -/
theorem twoBarLoads_distinct_nonzero :
    twoBarLoads 0 ≠ twoBarLoads 1 ∧ twoBarLoads 0 ≠ 0 ∧ twoBarLoads 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [twoBarLoads] at h1
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [twoBarLoads] at h0
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [twoBarLoads] at h1

private def twoBarUniformWitness : ExtensionModifiedUniformVariables 2 2 where
  x := ![100, 100]
  α := 0
  lam₁ := 0
  lam₂ := 0
  η₁ := 20
  η₂ := 20
  ι₁ := 0
  ι₂ := 0
  y₁ := 0
  y₂ := 0
  z₁ := 0
  z₂ := 0
  cq := ![20, 20]
  ca := ![0, 0]
  s := ![10, 10]
  b := ![![5 / 2, 0], ![5 / 2, 1]]
  q := ![![100, 0], ![90, 10 * Real.sqrt 2]]

private def twoBarTau0UniformWitness : ExtensionTau0UniformVariables 2 2 where
  x := twoBarUniformWitness.x
  α := twoBarUniformWitness.α
  ca := twoBarUniformWitness.ca
  cq := twoBarUniformWitness.cq
  s := twoBarUniformWitness.s
  b := twoBarUniformWitness.b
  q := twoBarUniformWitness.q

private lemma twoBar_sqrt2_le : Real.sqrt 2 ≤ 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private lemma twoBar_admissible : twoBarUniformWitness.x ∈ twoBarTruss.admissibleSet := by
  rw [StructuralTruss.mem_admissibleSet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> dsimp [twoBarUniformWitness] <;> norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoBarTruss, twoBarUniformWitness]
    nlinarith [twoBar_sqrt2_le]

private lemma twoBar_socp_constraints (i : Fin 2) :
    twoBarTruss.ComplianceSOCPConstraints
      twoBarUniformWitness.x (twoBarUniformWitness.b i) (twoBarUniformWitness.q i)
      (twoBarLoads i) := by
  rw [StructuralTruss.complianceSOCPConstraints_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [mem_secondOrderCone_fin2_iff]
    fin_cases i <;> fin_cases j
    · dsimp [twoBarTruss, twoBarUniformWitness]
      constructor
      · norm_num
      · rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    · dsimp [twoBarTruss, twoBarUniformWitness]
      norm_num
    · dsimp [twoBarTruss, twoBarUniformWitness]
      constructor
      · norm_num
      · rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    · dsimp [twoBarTruss, twoBarUniformWitness]
      constructor
      · norm_num
      · have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpos : 0 ≤ 2 * Real.sqrt 2 / 20 := by positivity
        rw [mul_pow, Real.sq_sqrt hpos, mul_pow]
        nlinarith [twoBar_sqrt2_le]
  · ext k
    fin_cases i <;> fin_cases k
    · simp [Fin.sum_univ_two, twoBarTruss, twoBarUniformWitness, twoBarLoads]
    · simp [Fin.sum_univ_two, twoBarTruss, twoBarUniformWitness, twoBarLoads]
    · simp [Fin.sum_univ_two, twoBarTruss, twoBarUniformWitness, twoBarLoads]
      norm_num
    · simp [Fin.sum_univ_two, twoBarTruss, twoBarUniformWitness, twoBarLoads]

private lemma twoBar_uniform_feasible :
    extensionModifiedUniformFeasible twoBarTruss twoBarWeights 10 (3 / 10) (19 / 20) 500
      twoBarLoads twoBarUniformWitness := by
  rw [extensionModifiedUniformFeasible_iff]
  refine ⟨twoBar_admissible, le_rfl, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i ↦ ?_,
    fun _ ↦ by norm_num [twoBarUniformWitness], fun i ↦ ?_, ?_, fun i ↦ ?_,
    fun _ ↦ by norm_num [twoBarUniformWitness], fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, twoBar_socp_constraints⟩
  · rw [mem_secondOrderCone_fin2_iff]; norm_num [twoBarUniformWitness]
  · fin_cases i <;> simp [Fin.sum_univ_two, twoBarUniformWitness] <;> norm_num
  · simp [twoBarUniformWitness]; norm_num
  · rw [mem_secondOrderCone_fin2_iff]; norm_num [twoBarUniformWitness]
  · fin_cases i <;> dsimp [twoBarUniformWitness] <;> norm_num
  · rw [mem_secondOrderCone_fin2_iff]
    fin_cases i <;> dsimp [twoBarUniformWitness] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two, twoBarUniformWitness] <;> norm_num
  · fin_cases i <;> dsimp [twoBarUniformWitness] <;> norm_num
  · fin_cases i <;> dsimp [twoBarUniformWitness] <;> norm_num
  · fin_cases i <;> dsimp [twoBarUniformWitness] <;> norm_num

private lemma twoBar_tau0_uniform_feasible :
    extensionTau0UniformFeasible twoBarTruss twoBarWeights 10 (19 / 20) 500
      twoBarLoads twoBarTau0UniformWitness := by
  rw [extensionTau0UniformFeasible_iff]
  refine ⟨twoBar_admissible, ?_, fun i ↦ ?_, fun i ↦ ?_, twoBar_socp_constraints,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoBarWeights, twoBarTau0UniformWitness, twoBarUniformWitness]
    norm_num
  · rw [mem_secondOrderCone_fin2_iff]
    fin_cases i <;> dsimp [twoBarTau0UniformWitness, twoBarUniformWitness] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two, twoBarTau0UniformWitness, twoBarUniformWitness] <;>
      norm_num
  · fin_cases i <;> dsimp [twoBarTau0UniformWitness, twoBarUniformWitness] <;> norm_num
  · fin_cases i <;> dsimp [twoBarTau0UniformWitness, twoBarUniformWitness] <;> norm_num
  · fin_cases i <;> dsimp [twoBarTau0UniformWitness, twoBarUniformWitness] <;> norm_num

/-- Joint non-vacuity witness on `twoBarTruss` (`6.tex:8-64`) with parameters `γ = 19/20`,
`h = 10`, `τ = 3/10`, `ν = 500`, uniform weights `twoBarWeights`, and two distinct nonzero loads
`twoBarLoads`: simultaneously inhabits `IsWellPosed`, `droECVaRFeasible`,
`droComplianceFeasible`, `extensionFeasible`, `extensionModifiedFeasible`,
`extensionModifiedUniformFeasible`, `extensionModifiedTriangularFeasible`,
`extensionTau0UniformFeasible`, and `extensionTau0TriangularFeasible`. -/
theorem twoBarTruss_joint_witness :
    let x := (![100, 100] : Fin 2 → ℝ)
    let γ : ℝ := 19 / 20
    let h : ℝ := 10
    let τ : ℝ := 3 / 10
    let ν : ℝ := 500
    twoBarTruss.IsWellPosed ∧
      IsProbDist twoBarWeights ∧
      (∀ i, 0 < twoBarWeights i) ∧
      (∃ vu : ExtensionModifiedUniformVariables 2 2,
        vu.x = x ∧ extensionModifiedUniformFeasible twoBarTruss twoBarWeights h τ γ ν
          twoBarLoads vu) ∧
      (∃ vt : ExtensionModifiedTriangularVariables 2 2,
        vt.x = x ∧ extensionModifiedTriangularFeasible twoBarTruss twoBarWeights h τ γ ν
          twoBarLoads vt) ∧
      (∃ vm : ExtensionModifiedVariables 2 2,
        vm.x = x ∧ extensionModifiedFeasible twoBarTruss rectKernel h twoBarWeights τ γ ν
          twoBarLoads vm) ∧
      (∃ vm : ExtensionModifiedVariables 2 2,
        vm.x = x ∧ extensionModifiedFeasible twoBarTruss triangularKernel h twoBarWeights τ γ ν
          twoBarLoads vm) ∧
      (∃ v : ExtensionVariables 2 2,
        v.x = x ∧ extensionFeasible twoBarTruss rectKernel h modifiedChiSqPhi twoBarWeights
          τ γ ν twoBarLoads v) ∧
      (∃ α : ℝ,
        droComplianceFeasible twoBarTruss rectKernel h modifiedChiSqPhi twoBarWeights
          τ γ ν twoBarLoads x α) ∧
      (∃ α : ℝ,
        droComplianceFeasible twoBarTruss triangularKernel h modifiedChiSqPhi twoBarWeights
          τ γ ν twoBarLoads x α) ∧
      droECVaRFeasible twoBarTruss rectKernel h modifiedChiSqPhi twoBarWeights
        τ γ ν twoBarLoads x ∧
      droECVaRFeasible twoBarTruss triangularKernel h modifiedChiSqPhi twoBarWeights
        τ γ ν twoBarLoads x ∧
      (∃ v0u : ExtensionTau0UniformVariables 2 2,
        v0u.x = x ∧ extensionTau0UniformFeasible twoBarTruss twoBarWeights h γ ν
          twoBarLoads v0u) ∧
      (∃ v0t : ExtensionTau0TriangularVariables 2 2,
        v0t.x = x ∧ extensionTau0TriangularFeasible twoBarTruss twoBarWeights h γ ν
          twoBarLoads v0t) := by
  dsimp only
  have hT := twoBarTruss_isWellPosed
  have ⟨hw₀, hw₀_pos⟩ := twoBarWeights_isProbDist
  have hγ : (19 / 20 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hh : (0 : ℝ) < 10 := by norm_num
  have hτ : (0 : ℝ) < 3 / 10 := by norm_num
  have hvu := twoBar_uniform_feasible
  obtain ⟨vt, htx, _, hvt, _⟩ := exists_extensionModifiedTriangular_of_uniform hT hh hvu
  obtain ⟨vm_rect, hmx, hmα, hvm_rect, _⟩ :=
    exists_extensionModified_of_extensionModifiedUniform hT hh hvu
  have hvm_tri := extensionModifiedFeasible_rectKernel_subset_triangularKernel hh hvm_rect
  have hdro_rect := (droCompliance_modifiedChiSq_rectKernel_epigraph_iff_uniform hT hh hw₀ hw₀_pos
    hτ (19 / 20) 500 twoBarLoads ![100, 100] 0
    (extensionModifiedUniformObj twoBarWeights (3 / 10) twoBarUniformWitness)).mpr
    ⟨twoBarUniformWitness, rfl, rfl, hvu, le_rfl⟩
  obtain ⟨lam₁, lam₂, η₁, η₂, ι₁, ι₂, hv_ext, _⟩ :=
    (droCompliance_epigraph_iff_extension isDivGenerator_modifiedChiSqPhi
      hw₀ hw₀_pos hτ (19 / 20) 500 twoBarLoads ![100, 100] 0
      (droComplianceObj twoBarTruss modifiedChiSqPhi twoBarWeights (3 / 10)
        twoBarLoads ![100, 100])).mp ⟨hdro_rect.1, le_rfl⟩
  have hdro_tri := droComplianceFeasible_rectKernel_subset_triangularKernel hh hdro_rect.1
  have hecvar_rect := (droECVaRFeasible_modifiedChiSq_rectKernel_iff_uniform hT hh hw₀ hw₀_pos
    hτ hγ 500 twoBarLoads ![100, 100]).mpr ⟨twoBarUniformWitness, rfl, hvu⟩
  have hecvar_tri :=
    droECVaRFeasible_rectKernel_subset_triangularKernel hh ⟨hγ.1.le, hγ.2⟩ hecvar_rect
  have hv0u := twoBar_tau0_uniform_feasible
  obtain ⟨v0t, hv0tx, _, hv0t, _⟩ :=
    exists_extensionTau0Triangular_of_uniform hT hh hw₀.nonneg hγ.2 hv0u
  refine ⟨hT, hw₀, hw₀_pos, ⟨twoBarUniformWitness, rfl, hvu⟩, ⟨vt, htx, hvt⟩,
    ⟨vm_rect, hmx, hvm_rect⟩, ⟨vm_rect, hmx, hvm_tri⟩,
    ⟨⟨![100, 100], 0, lam₁, lam₂, η₁, η₂, ι₁, ι₂⟩, rfl, hv_ext⟩, ⟨0, hdro_rect.1⟩,
    ⟨0, hdro_tri⟩, hecvar_rect, hecvar_tri, ⟨twoBarTau0UniformWitness, rfl, hv0u⟩,
    ⟨v0t, hv0tx, hv0t⟩⟩

/-- Negative feasibility boundary check: `\eqref{DRO_Compliance}` is infeasible for every
`ν < 0`, every `IsPaperKernel k`, every `h > 0`, `0 ≤ τ`, and `γ ∈ [0, 1)`, because compliance
is nonnegative and `upsilonKernel k h c ≥ max c 0`. -/
theorem twoBarTruss_infeasible_of_neg_nu {k : ℝ → ℝ} (hk : IsPaperKernel k)
    {h : ℝ} (hh : 0 < h) {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ν : ℝ} (hν : ν < 0) :
    ¬ ∃ x α, droComplianceFeasible twoBarTruss k h modifiedChiSqPhi twoBarWeights
      τ γ ν twoBarLoads x α := by
  rintro ⟨x, α, hfeas⟩
  rw [droComplianceFeasible_iff] at hfeas
  rcases hfeas with ⟨_, hcomp, hall⟩
  have hw₀ := twoBarWeights_isProbDist.1
  have hw_mem := mem_weightUncertaintySet_self isDivGenerator_modifiedChiSqPhi.map_one hw₀ hτ
  have hbound := hall _ hw_mem
  have hcomp_nn : ∀ i, 0 ≤ (twoBarTruss.compliance x (twoBarLoads i)).toReal := fun i ↦ by
    have hnbot : twoBarTruss.compliance x (twoBarLoads i) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (compliance_nonneg twoBarTruss x (twoBarLoads i)))
    rw [← EReal.coe_nonneg, EReal.coe_toReal (hcomp i) hnbot]
    exact compliance_nonneg twoBarTruss x (twoBarLoads i)
  have hmax : ∀ i, max (-α) 0 ≤
      upsilonKernel k h ((twoBarTruss.compliance x (twoBarLoads i)).toReal - α) := fun i ↦
    (max_le_max (by linarith [hcomp_nn i]) le_rfl).trans (upsilonKernel_ge_max hk hh _)
  have hsum : max (-α) 0 ≤
      ∑ i, twoBarWeights i *
        upsilonKernel k h ((twoBarTruss.compliance x (twoBarLoads i)).toReal - α) := by
    calc max (-α) 0 = ∑ i, twoBarWeights i * max (-α) 0 := by
          rw [← Finset.sum_mul, hw₀.sum_eq_one, one_mul]
      _ ≤ ∑ i, twoBarWeights i *
          upsilonKernel k h ((twoBarTruss.compliance x (twoBarLoads i)).toReal - α) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmax i) (hw₀.nonneg i)
  have hrhs := hsum.trans hbound
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hν_ge : 0 ≤ ν - α := nonneg_of_mul_nonneg_right ((le_max_right _ _).trans hrhs) h1γ
  have hle : (1 - γ) * (ν - α) ≤ ν - α := by nlinarith
  linarith [(le_max_left _ _).trans hrhs]

end TwoBarWitness

end Papers.arxiv_2504_01678

end

end
