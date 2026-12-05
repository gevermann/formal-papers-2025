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

public import Papers.arxiv_2504_01678.SlaterDuality
public import Papers.arxiv_2504_01678.TrussCompliance

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# KDE-DRO CVaR Compliance Model, Single-Stage Extension, Remark 1, and Proposition 3

This module formalizes Section 3.2 and Appendix A.1 of Fujiyama and Kanno (`arXiv:2504.01678`)
under standard Lean axioms:

- `upsilonKernel_ge_max`: global lower bound `max c 0 ≤ upsilonKernel k h c` for every
  `IsPaperKernel k` and `0 < h`.
- `droECVaRFeasible` (`\eqref{ECVaR}`, `3.tex:90-95`), `droOriginalFeasible` (`\eqref{Original}`,
  `3.tex:110-115`), `droComplianceFeasible`, and `droComplianceObj` (`\eqref{DRO_Compliance}`,
  `3.tex:154-159`), together with the Sion minimax equivalence
  `droECVaRFeasible_iff_droOriginalFeasible`, `droOriginalFeasible_iff_droComplianceFeasible`, and
  `droECVaRFeasible_iff_exists_droComplianceFeasible` on `γ ∈ (0, 1)`, as well as the endpoint
  extension to the full paper interval `γ ∈ [0, 1)` (`Set.Ico 0 1`, `3.tex:69`) for kernels with
  lower-bounded support (`droECVaRFeasible_zero_iff_droOriginalFeasible`,
  `droECVaRFeasible_Ico_iff_droOriginalFeasible`, and
  `droECVaRFeasible_Ico_iff_exists_droComplianceFeasible`).
- `ExtensionVariables`, `extensionFeasible`, and `extensionObj` (`\eqref{Extension}`,
  `3.tex:163-172`), with `droCompliance_epigraph_iff_extension` and
  `iInf_droCompliance_eq_iInf_extension`.
- Remark 1 (`\eqref{KDE-based approximation}`, `3.tex:182-190`): `kdeApproxFeasible`,
  `kdeApproxObj`, and `droCompliance_tau_zero_iff_kdeApprox`.
- Proposition 3 (`\label{prop_convex}`, `3.tex:175-177`, Appendix A.1):
  `convex_extensionFeasible`, `convexOn_extensionObj`, and `prop_convex_extension` (noting that
  the paper's subscript `ℝ_{++}^m` for the weight space in `3.tex:176` is `ℝ_{++}^n`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open MeasureTheory Filter Set BigOperators ProbabilityTheory
open scoped Topology

/-! ### Section 3.2: Global Lower Bound and Lipschitz Continuity of `upsilonKernel` -/

section UpsilonBounds

private lemma integrable_sub_mul_k {k : ℝ → ℝ} (hk : IsPaperKernel k) (h c : ℝ) :
    Integrable (fun y ↦ (c - h * y) * k y) volume := by
  have heq : (fun y ↦ (c - h * y) * k y) = fun y ↦ c * k y - h * (y * k y) := by
    ext y; ring
  rw [heq]
  exact (hk.integrable.const_mul c).sub (hk.integrable_id_mul.const_mul h)

private lemma integrable_max_sub_mul_k {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h)
    (c : ℝ) :
    Integrable (fun y ↦ max (c - h * y) 0 * k y) volume := by
  have heq : (fun y ↦ max (c - h * y) 0 * k y) =
      (Set.Iic (c / h)).indicator (fun y ↦ (c - h * y) * k y) := by
    ext y
    by_cases hy : y ∈ Set.Iic (c / h)
    · have hle : 0 ≤ c - h * y := sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hy)
      rw [Set.indicator_of_mem hy, max_eq_left hle]
    · have hlt : c - h * y < 0 :=
        sub_neg.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hh).mp (lt_of_not_ge hy))
      rw [Set.indicator_of_notMem hy, max_eq_right hlt.le, zero_mul]
  exact heq ▸ (integrable_sub_mul_k hk h c).indicator measurableSet_Iic

/-- Global positive-part lower bound for `upsilonKernel` under `IsPaperKernel k` (Assumptions 1
and 2) and `0 < h`: `max c 0 ≤ upsilonKernel k h c`. -/
theorem upsilonKernel_ge_max {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    max c 0 ≤ upsilonKernel k h c := by
  rw [upsilonKernel_eq_integral_max hk hh c]
  refine max_le ?_ (integral_nonneg fun y ↦ mul_nonneg (le_max_right _ _) (hk.nonneg y))
  have hc : ∫ y, (c - h * y) * k y = c := by
    have heq : (fun y ↦ (c - h * y) * k y) = fun y ↦ c * k y - h * (y * k y) := by
      ext y; ring
    rw [heq, integral_sub (hk.integrable.const_mul c) (hk.integrable_id_mul.const_mul h),
      integral_const_mul, integral_const_mul, hk.integral_eq_one, hk.integral_id_mul_eq_zero]
    ring
  calc c = ∫ y, (c - h * y) * k y := hc.symm
    _ ≤ ∫ y, max (c - h * y) 0 * k y :=
        integral_mono (integrable_sub_mul_k hk h c) (integrable_max_sub_mul_k hk hh c) fun y ↦
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hk.nonneg y)

private lemma abs_upsilonKernel_sub_le {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h)
    (c₁ c₂ : ℝ) :
    |upsilonKernel k h c₁ - upsilonKernel k h c₂| ≤ |c₁ - c₂| := by
  rw [upsilonKernel_eq_integral_max hk hh c₁, upsilonKernel_eq_integral_max hk hh c₂,
    ← integral_sub (integrable_max_sub_mul_k hk hh c₁) (integrable_max_sub_mul_k hk hh c₂)]
  have hnorm : |∫ y, (max (c₁ - h * y) 0 * k y - max (c₂ - h * y) 0 * k y)| ≤
      ∫ y, |max (c₁ - h * y) 0 * k y - max (c₂ - h * y) 0 * k y| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm
        (fun y ↦ max (c₁ - h * y) 0 * k y - max (c₂ - h * y) 0 * k y)
  refine hnorm.trans ((integral_mono
    ((integrable_max_sub_mul_k hk hh c₁).sub (integrable_max_sub_mul_k hk hh c₂)).abs
    (hk.integrable.const_mul |c₁ - c₂|) fun y ↦ ?_).trans_eq ?_)
  · dsimp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hk.nonneg y)]
    refine mul_le_mul_of_nonneg_right ?_ (hk.nonneg y)
    rw [abs_sub_le_iff]
    have ha := le_abs_self (c₁ - c₂)
    have hb := le_abs_self (c₂ - c₁)
    have habs : 0 ≤ |c₁ - c₂| := abs_nonneg _
    rw [abs_sub_comm] at hb
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  · rw [integral_const_mul, hk.integral_eq_one, mul_one]

private lemma continuous_upsilonKernel {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) :
    Continuous (upsilonKernel k h) := by
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨ε, hε, fun c' hc' ↦ ?_⟩
  rw [Real.dist_eq] at hc' ⊢
  exact (abs_upsilonKernel_sub_le hk hh c' c).trans_lt hc'

end UpsilonBounds

/-! ### Section 3.2: `\eqref{ECVaR}`, `\eqref{Original}`, and `\eqref{DRO_Compliance}` -/

section DROProblems

/-- Feasible set for the KDE-DRO expected shortfall constrained problem `\eqref{ECVaR}`
(`3.tex:90-95`). -/
def droECVaRFeasible {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) : Prop :=
  x ∈ T.admissibleSet ∧ (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧
    ∀ w ∈ weightUncertaintySet φ w₀ τ,
      expectedShortfall
        (weightedKDEMeasure k h w (fun i ↦ (T.compliance x (ξ i)).toReal)) γ ≤ ν

/-- Unfolding formula for `droECVaRFeasible`. -/
lemma droECVaRFeasible_def {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    droECVaRFeasible T k h φ w₀ τ γ ν ξ = fun x ↦ x ∈ T.admissibleSet ∧
      (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧ ∀ w ∈ weightUncertaintySet φ w₀ τ,
        expectedShortfall
          (weightedKDEMeasure k h w (fun i ↦ (T.compliance x (ξ i)).toReal)) γ ≤ ν := by rfl

/-- Characterization of `droECVaRFeasible`. -/
@[simp, grind =]
lemma droECVaRFeasible_iff {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T k h φ w₀ τ γ ν ξ x ↔ x ∈ T.admissibleSet ∧
      (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧ ∀ w ∈ weightUncertaintySet φ w₀ τ,
        expectedShortfall
          (weightedKDEMeasure k h w (fun i ↦ (T.compliance x (ξ i)).toReal)) γ ≤ ν := by
  exact Iff.rfl

/-- Equivalence between weight-indexed `droECVaRFeasible` and measure-set quantification over
`kdeDistributionSet`. -/
theorem droECVaRFeasible_iff_kdeDistributionSet {m d n : ℕ} (T : StructuralTruss m d)
    (k : ℝ → ℝ) (h : ℝ) (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T k h φ w₀ τ γ ν ξ x ↔
      x ∈ T.admissibleSet ∧ (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧
        ∀ P ∈ kdeDistributionSet k h φ w₀ τ (fun i ↦ (T.compliance x (ξ i)).toReal),
          expectedShortfall P γ ≤ ν := by
  rw [droECVaRFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hw P hP ↦ ?_, fun hP w hwW ↦ ?_⟩
  · obtain ⟨w, hwW, rfl⟩ :=
      (mem_kdeDistributionSet_iff k h φ w₀ τ (fun i ↦ (T.compliance x (ξ i)).toReal) P).mp hP
    exact hw w hwW
  · exact hP _ ((mem_kdeDistributionSet_iff k h φ w₀ τ _ _).mpr ⟨w, hwW, rfl⟩)

/-- Feasible set for the Rockafellar–Uryasev variational DRO problem `\eqref{Original}`
(`3.tex:110-115`). -/
def droOriginalFeasible {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) : Prop :=
  x ∈ T.admissibleSet ∧ (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧
    ∃ α : ℝ, ∀ w ∈ weightUncertaintySet φ w₀ τ,
      rockafellarUryasevObj
        (weightedKDEMeasure k h w (fun i ↦ (T.compliance x (ξ i)).toReal)) γ α ≤ ν

/-- Unfolding formula for `droOriginalFeasible`. -/
lemma droOriginalFeasible_def {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    droOriginalFeasible T k h φ w₀ τ γ ν ξ = fun x ↦ x ∈ T.admissibleSet ∧
      (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧ ∃ α : ℝ, ∀ w ∈ weightUncertaintySet φ w₀ τ,
        rockafellarUryasevObj
          (weightedKDEMeasure k h w (fun i ↦ (T.compliance x (ξ i)).toReal)) γ α ≤ ν := by rfl

/-- Characterization of `droOriginalFeasible`. -/
@[simp, grind =]
lemma droOriginalFeasible_iff {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droOriginalFeasible T k h φ w₀ τ γ ν ξ x ↔ x ∈ T.admissibleSet ∧
      (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧ ∃ α : ℝ, ∀ w ∈ weightUncertaintySet φ w₀ τ,
        rockafellarUryasevObj
          (weightedKDEMeasure k h w (fun i ↦ (T.compliance x (ξ i)).toReal)) γ α ≤ ν := by
  exact Iff.rfl

/-- Feasible set for the KDE-approximated DRO compliance problem `\eqref{DRO_Compliance}`
(`3.tex:154-159`). -/
def droComplianceFeasible {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α : ℝ) : Prop :=
  x ∈ T.admissibleSet ∧ (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧
    ∀ w ∈ weightUncertaintySet φ w₀ τ,
      ∑ i, w i * upsilonKernel k h ((T.compliance x (ξ i)).toReal - α) ≤ (1 - γ) * (ν - α)

/-- Unfolding formula for `droComplianceFeasible`. -/
lemma droComplianceFeasible_def {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    droComplianceFeasible T k h φ w₀ τ γ ν ξ = fun x α ↦ x ∈ T.admissibleSet ∧
      (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧ ∀ w ∈ weightUncertaintySet φ w₀ τ,
        ∑ i, w i * upsilonKernel k h ((T.compliance x (ξ i)).toReal - α) ≤
          (1 - γ) * (ν - α) := by rfl

/-- Characterization of `droComplianceFeasible`. -/
@[simp, grind =]
lemma droComplianceFeasible_iff {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α : ℝ) :
    droComplianceFeasible T k h φ w₀ τ γ ν ξ x α ↔ x ∈ T.admissibleSet ∧
      (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧ ∀ w ∈ weightUncertaintySet φ w₀ τ,
        ∑ i, w i * upsilonKernel k h ((T.compliance x (ξ i)).toReal - α) ≤
          (1 - γ) * (ν - α) := by exact Iff.rfl

/-- Objective function of `\eqref{DRO_Compliance}`: worst-case expected compliance. -/
def droComplianceObj {m d n : ℕ} (T : StructuralTruss m d) (φ : ℝ → EReal) (w₀ : Fin n → ℝ)
    (τ : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) : ℝ :=
  sSup ((fun w ↦ ∑ i, w i * (T.compliance x (ξ i)).toReal) '' weightUncertaintySet φ w₀ τ)

/-- Unfolding formula for `droComplianceObj`. -/
lemma droComplianceObj_def {m d n : ℕ} (T : StructuralTruss m d) (φ : ℝ → EReal) (w₀ : Fin n → ℝ)
    (τ : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    droComplianceObj T φ w₀ τ ξ = fun x ↦ sSup
      ((fun w ↦ ∑ i, w i * (T.compliance x (ξ i)).toReal) '' weightUncertaintySet φ w₀ τ) := by
  rfl

/-- Evaluation formula for `droComplianceObj`. -/
@[simp, grind =]
lemma droComplianceObj_apply {m d n : ℕ} (T : StructuralTruss m d) (φ : ℝ → EReal)
    (w₀ : Fin n → ℝ) (τ : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droComplianceObj T φ w₀ τ ξ x = sSup
      ((fun w ↦ ∑ i, w i * (T.compliance x (ξ i)).toReal) '' weightUncertaintySet φ w₀ τ) := by
  rfl

end DROProblems

/-! ### Section 3.2: Sion Minimax Equivalence of `\eqref{ECVaR}`, `\eqref{Original}`, and
`\eqref{DRO_Compliance}` -/

section MinimaxEquivalence

private lemma convex_weightUncertaintySet_general {n : ℕ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) (τ : ℝ) :
    Convex ℝ (weightUncertaintySet φ w₀ τ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_weightUncertaintySet_iff] at hw₁ hw₂ ⊢
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1.nonneg i)) (mul_nonneg hb (hw₂.1.nonneg i)),
    ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.1.sum_eq_one, hw₂.1.sum_eq_one, mul_one, hab]
  · have hw₁_le := hw₁.2
    have hw₂_le := hw₂.2
    rw [phiDivergenceVec_apply] at hw₁_le hw₂_le
    choose r₁ hr₁ using fun i ↦
      eq_coe_of_sum_le_coe (fun j ↦ phiPerspective_ne_bot hφ (w₁ j) (hw₀ j)) hw₁_le i
    choose r₂ hr₂ using fun i ↦
      eq_coe_of_sum_le_coe (fun j ↦ phiPerspective_ne_bot hφ (w₂ j) (hw₀ j)) hw₂_le i
    have hsum_le : ∀ {w r : Fin n → ℝ}, (∀ i, phiPerspective φ (w i) (w₀ i) = (r i : EReal)) →
        phiDivergenceVec φ w w₀ ≤ (τ : EReal) → ∑ i, r i ≤ τ := fun hr hle ↦ by
      simp only [phiDivergenceVec_apply, hr, ← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff] at hle
      exact hle
    have hterm : ∀ i, phiPerspective φ ((a • w₁ + b • w₂) i) (w₀ i) ≤
        ((a * r₁ i + b * r₂ i : ℝ) : EReal) := fun i ↦ by
      rcases eq_or_lt_of_le (hw₀ i) with h0 | hpos
      · set L : EReal := phiPerspective φ 1 0
        have hL_ne_bot : L ≠ ⊥ := phiPerspective_ne_bot hφ 1 le_rfl
        have hL_eq : L = Filter.liminf (fun t : ℝ ↦ φ t / (t : EReal)) Filter.atTop := by
          simp [L, phiPerspective_apply]
        have h_of_nonneg : ∀ {x : ℝ}, 0 ≤ x →
            phiPerspective φ x 0 = if x = 0 then 0 else (x : EReal) * L := fun {x} hx ↦ by
          rw [phiPerspective_apply]
          simp only [lt_self_iff_false, ↓reduceIte]
          split_ifs with hx0 hxpos
          · rfl
          · rw [hL_eq]
          · exfalso; exact hx0 (le_antisymm (not_lt.mp hxpos) hx)
        have hw1_nn : 0 ≤ w₁ i := hw₁.1.nonneg i
        have hw2_nn : 0 ≤ w₂ i := hw₂.1.nonneg i
        have hw12_nn : 0 ≤ (a • w₁ + b • w₂) i :=
          add_nonneg (mul_nonneg ha hw1_nn) (mul_nonneg hb hw2_nn)
        have hr1_0 : phiPerspective φ (w₁ i) 0 = (r₁ i : EReal) := by rw [h0]; exact hr₁ i
        have hr2_0 : phiPerspective φ (w₂ i) 0 = (r₂ i : EReal) := by rw [h0]; exact hr₂ i
        rw [← h0]
        rcases eq_or_ne L ⊤ with hL_top | hL_ntop
        · have hw1_zero : w₁ i = 0 := by
            by_contra hne
            have hpos1 : 0 < w₁ i := lt_of_le_of_ne hw1_nn (Ne.symm hne)
            rw [h_of_nonneg hw1_nn, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hL_top,
              EReal.coe_mul_top_of_pos hpos1] at hr1_0
            exact EReal.coe_ne_top _ hr1_0.symm
          have hw2_zero : w₂ i = 0 := by
            by_contra hne
            have hpos2 : 0 < w₂ i := lt_of_le_of_ne hw2_nn (Ne.symm hne)
            rw [h_of_nonneg hw2_nn, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hL_top,
              EReal.coe_mul_top_of_pos hpos2] at hr2_0
            exact EReal.coe_ne_top _ hr2_0.symm
          rw [hw1_zero, phiPerspective_zero_zero] at hr1_0
          rw [hw2_zero, phiPerspective_zero_zero] at hr2_0
          have hr1_val : r₁ i = 0 := EReal.coe_eq_zero.mp hr1_0.symm
          have hr2_val : r₂ i = 0 := EReal.coe_eq_zero.mp hr2_0.symm
          have hw12_zero : (a • w₁ + b • w₂) i = 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw1_zero, hw2_zero, mul_zero,
              add_zero]
          rw [hw12_zero, phiPerspective_zero_zero, hr1_val, hr2_val]
          simp
        · set l : ℝ := L.toReal
          have hl : L = (l : EReal) := (EReal.coe_toReal hL_ntop hL_ne_bot).symm
          have hmul_eq : ∀ {x : ℝ}, 0 ≤ x → phiPerspective φ x 0 = ((x * l : ℝ) : EReal) :=
            fun {x} hx ↦ by
              rw [h_of_nonneg hx]
              split_ifs with hx0
              · simp [hx0]
              · rw [hl, ← EReal.coe_mul]
          have hr1_eq : r₁ i = w₁ i * l := by
            rw [hmul_eq hw1_nn, EReal.coe_eq_coe_iff] at hr1_0
            exact hr1_0.symm
          have hr2_eq : r₂ i = w₂ i * l := by
            rw [hmul_eq hw2_nn, EReal.coe_eq_coe_iff] at hr2_0
            exact hr2_0.symm
          rw [hmul_eq hw12_nn, hr1_eq, hr2_eq, EReal.coe_le_coe_iff]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact le_of_eq (by ring)
      · have hp1 : φ (w₁ i / w₀ i) ≤ ((r₁ i / w₀ i : ℝ) : EReal) := by
          have hm := congrArg (fun z : EReal ↦ (((w₀ i)⁻¹ : ℝ) : EReal) * z) (hr₁ i)
          rw [phiPerspective_of_pos _ _ hpos, ← mul_assoc, ← EReal.coe_mul,
            inv_mul_cancel₀ hpos.ne', EReal.coe_one, one_mul, ← EReal.coe_mul,
            inv_mul_eq_div] at hm
          exact hm.le
        have hp2 : φ (w₂ i / w₀ i) ≤ ((r₂ i / w₀ i : ℝ) : EReal) := by
          have hm := congrArg (fun z : EReal ↦ (((w₀ i)⁻¹ : ℝ) : EReal) * z) (hr₂ i)
          rw [phiPerspective_of_pos _ _ hpos, ← mul_assoc, ← EReal.coe_mul,
            inv_mul_cancel₀ hpos.ne', EReal.coe_one, one_mul, ← EReal.coe_mul,
            inv_mul_eq_div] at hm
          exact hm.le
        have hep := hφ.convex_epigraph (x := (w₁ i / w₀ i, r₁ i / w₀ i))
          (y := (w₂ i / w₀ i, r₂ i / w₀ i)) hp1 hp2 ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul] at hep
        rw [show a * (w₁ i / w₀ i) + b * (w₂ i / w₀ i) = (a • w₁ + b • w₂) i / w₀ i by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
          show a * (r₁ i / w₀ i) + b * (r₂ i / w₀ i) = (a * r₁ i + b * r₂ i) / w₀ i by ring] at hep
        rw [phiPerspective_of_pos _ _ hpos]
        have hmul := mul_le_mul_of_nonneg_left hep (EReal.coe_nonneg.mpr hpos.le)
        rwa [← EReal.coe_mul, mul_div_cancel₀ _ hpos.ne'] at hmul
    rw [phiDivergenceVec_apply]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← coe_sum_eq_sum_coe, EReal.coe_le_coe_iff]
    calc ∑ i, (a * r₁ i + b * r₂ i) = a * ∑ i, r₁ i + b * ∑ i, r₂ i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * τ + b * τ := add_le_add (mul_le_mul_of_nonneg_left (hsum_le hr₁ hw₁.2) ha)
          (mul_le_mul_of_nonneg_left (hsum_le hr₂ hw₂.2) hb)
      _ = τ := by rw [← add_mul, hab, one_mul]

private lemma droECVaR_minimax_aux {n : ℕ} {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ) (c : Fin n → ℝ) :
    (∀ w ∈ weightUncertaintySet φ w₀ τ,
        expectedShortfall (weightedKDEMeasure k h w c) γ ≤ ν) ↔
      ∃ α : ℝ, ∀ w ∈ weightUncertaintySet φ w₀ τ,
        rockafellarUryasevObj (weightedKDEMeasure k h w c) γ α ≤ ν := by
  let W : Set (Fin n → ℝ) := weightUncertaintySet φ w₀ τ
  let Wc : Set (Fin n → ℝ) := closure W
  let L : ℝ → (Fin n → ℝ) → ℝ := fun α w ↦
    α + (1 - γ)⁻¹ * ∑ i, w i * upsilonKernel k h (c i - α)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hinv_gt : 1 < (1 - γ)⁻¹ := (one_lt_inv₀ h1γ_pos).mpr (sub_lt_self 1 hγ.1)
  have hL_eq : ∀ {w : Fin n → ℝ}, IsProbDist w → ∀ α : ℝ,
      rockafellarUryasevObj (weightedKDEMeasure k h w c) γ α = L α w := fun hw α ↦
    rockafellarUryasevObj_weightedKDEMeasure hk hh hw c γ α
  constructor
  · intro hall
    have hw₀W : w₀ ∈ W := mem_weightUncertaintySet_self hφ.map_one hw₀ hτ
    have hw₀Wc : w₀ ∈ Wc := subset_closure hw₀W
    have hWc_ne : Wc.Nonempty := ⟨w₀, hw₀Wc⟩
    have hWc_sub : ∀ w ∈ Wc, IsProbDist w := fun w hw ↦
      closure_minimal (fun w' hw' ↦ ((mem_weightUncertaintySet_iff φ w₀ τ w').mp hw').1)
        isCompact_probDistSet.isClosed hw
    have hWc_conv : Convex ℝ Wc := (convex_weightUncertaintySet_general hφ hw₀.nonneg τ).closure
    have hWc_comp : IsCompact Wc :=
      isCompact_probDistSet.of_isClosed_subset isClosed_closure hWc_sub
    have hcu : Continuous (upsilonKernel k h) := continuous_upsilonKernel hk hh
    have hL_joint_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ L p.1 p.2) := by
      classical
      have hsum : ∀ s : Finset (Fin n),
          Continuous (fun p : ℝ × (Fin n → ℝ) ↦ ∑ i ∈ s, p.2 i * upsilonKernel k h (c i - p.1)) :=
        fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            refine Continuous.add (Continuous.mul ((continuous_apply a).comp continuous_snd)
              (hcu.comp (continuous_const.sub continuous_fst))) ih
      exact continuous_fst.add (continuous_const.mul (hsum Finset.univ))
    have hcont_x : ∀ w ∈ Wc, ContinuousOn (fun α ↦ L α w) Set.univ := fun w _ ↦
      (hL_joint_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hconv_x : ∀ w ∈ Wc, ConvexOn ℝ Set.univ (fun α ↦ L α w) := fun w hw ↦ by
      have hwP := hWc_sub w hw
      refine ⟨convex_univ, fun α₁ _ α₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, L]
      have hsum_le : ∑ i, w i * upsilonKernel k h (c i - (a * α₁ + b * α₂)) ≤
          a * ∑ i, w i * upsilonKernel k h (c i - α₁) +
            b * ∑ i, w i * upsilonKernel k h (c i - α₂) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hups := (convexOn_upsilonKernel hk hh).2 (Set.mem_univ (c i - α₁))
          (Set.mem_univ (c i - α₂)) ha hb hab
        simp only [smul_eq_mul] at hups
        rw [show c i - (a * α₁ + b * α₂) = a * (c i - α₁) + b * (c i - α₂) by
          calc c i - (a * α₁ + b * α₂)
              = (a + b) * c i - (a * α₁ + b * α₂) := by rw [hab, one_mul]
            _ = a * (c i - α₁) + b * (c i - α₂) := by ring]
        exact (mul_le_mul_of_nonneg_left hups (hwP.nonneg i)).trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1γ_pos.le)]
    have hcont_y : ∀ α ∈ Set.univ, ContinuousOn (fun w ↦ L α w) Wc := fun α _ ↦
      (hL_joint_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hconc_y : ∀ α ∈ Set.univ, ConcaveOn ℝ Wc (fun w ↦ L α w) := fun α _ ↦ by
      refine ⟨hWc_conv, fun w₁ _ w₂ _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul, L, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      exact le_of_eq <| by
        calc a * (α + (1 - γ)⁻¹ * ∑ i, w₁ i * upsilonKernel k h (c i - α)) +
              b * (α + (1 - γ)⁻¹ * ∑ i, w₂ i * upsilonKernel k h (c i - α))
            = (a + b) * α + (1 - γ)⁻¹ * (a * ∑ i, w₁ i * upsilonKernel k h (c i - α) +
                b * ∑ i, w₂ i * upsilonKernel k h (c i - α)) := by ring
          _ = _ := by rw [hab, one_mul]
    let δ : ℝ := (1 - γ)⁻¹ - 1
    have hδ : 0 < δ := sub_pos.mpr hinv_gt
    let Cabs : ℝ := ∑ i, |c i|
    let M₀ : ℝ := (1 - γ)⁻¹ * ∑ i, |upsilonKernel k h (c i)|
    let R₀ : ℝ := max 1 (max (M₀ + 1) ((M₀ + 1 + (1 - γ)⁻¹ * Cabs) / δ))
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR₀_right : M₀ + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hR₀_left : M₀ + 1 ≤ δ * R₀ - (1 - γ)⁻¹ * Cabs := by
      have hle : (M₀ + 1 + (1 - γ)⁻¹ * Cabs) / δ ≤ R₀ :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith [(div_le_iff₀ hδ).mp hle]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R₀) R₀ := ⟨neg_nonpos.mpr hR₀_pos.le, hR₀_pos.le⟩
    have hL_zero_le : ∀ {w : Fin n → ℝ}, IsProbDist w → L 0 w ≤ M₀ := fun {w} hwP ↦ by
      dsimp only [L, M₀]
      rw [zero_add]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr h1γ_pos.le)
      rw [sub_zero]
      calc w i * upsilonKernel k h (c i) ≤ w i * |upsilonKernel k h (c i)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hwP.nonneg i)
        _ ≤ 1 * |upsilonKernel k h (c i)| :=
            mul_le_mul_of_nonneg_right (hwP.le_one i) (abs_nonneg _)
        _ = |upsilonKernel k h (c i)| := one_mul _
    have hL_out : ∀ {w : Fin n → ℝ}, IsProbDist w → ∀ α : ℝ,
        α ∉ Set.Icc (-R₀) R₀ → M₀ < L α w := fun {w} hwP α hα ↦ by
      rcases lt_or_ge α (-R₀) with hlt | hge
      · have hsum_ge : -Cabs - α ≤ ∑ i, w i * upsilonKernel k h (c i - α) := by
          have h1 : ∑ i, w i * (c i - α) ≤ ∑ i, w i * upsilonKernel k h (c i - α) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              ((le_max_left _ _).trans (upsilonKernel_ge_max hk hh (c i - α))) (hwP.nonneg i)
          have h2 : ∑ i, w i * (c i - α) = ∑ i, w i * c i - α := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwP.sum_eq_one, one_mul]
          have h3 : -Cabs ≤ ∑ i, w i * c i := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle1 := mul_le_mul_of_nonneg_left (neg_abs_le (c i)) (hwP.nonneg i)
            have hpos := mul_nonneg (abs_nonneg (c i)) (sub_nonneg.mpr (hwP.le_one i))
            linarith
          linarith
        have hL_ge : δ * (-α) - (1 - γ)⁻¹ * Cabs ≤ L α w := by
          have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr h1γ_pos.le)
          dsimp only [L, δ]; linarith
        linarith [mul_lt_mul_of_pos_left (show R₀ < -α by linarith) hδ]
      · have hlt : R₀ < α := by by_contra! hle; exact hα ⟨hge, hle⟩
        have hsum_nn : 0 ≤ ∑ i, w i * upsilonKernel k h (c i - α) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hwP.nonneg i)
            ((le_max_right _ _).trans (upsilonKernel_ge_max hk hh (c i - α)))
        have hL_ge : α ≤ L α w := by
          dsimp only [L]; linarith [mul_nonneg (inv_nonneg.mpr h1γ_pos.le) hsum_nn]
        linarith
    have hall_Wc : ∀ w ∈ Wc, expectedShortfall (weightedKDEMeasure k h w c) γ ≤ ν := by
      intro w hw
      have hwP : IsProbDist w := hWc_sub w hw
      have hw_seq_ex : ∀ m : ℕ, ∃ w' ∈ W, dist w' w < (1 : ℝ) / (m + 1 : ℝ) := fun m ↦ by
        obtain ⟨w', hw', hdist⟩ := Metric.mem_closure_iff.mp hw (1 / (m + 1 : ℝ)) (by positivity)
        exact ⟨w', hw', by rwa [dist_comm]⟩
      choose w_seq hw_seq_W hw_seq_dist using hw_seq_ex
      have hw_seq_tendsto : Filter.Tendsto w_seq Filter.atTop (𝓝 w) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun m hm ↦ (hw_seq_dist m).trans_le ?_⟩
        refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN.le
        exact_mod_cast Nat.succ_le_succ hm
      have hα_seq_ex : ∀ m : ℕ, ∃ α ∈ Set.Icc (-R₀) R₀, L α (w_seq m) ≤ ν := fun m ↦ by
        have hwmP : IsProbDist (w_seq m) :=
          ((mem_weightUncertaintySet_iff φ w₀ τ _).mp (hw_seq_W m)).1
        have hcont_m : Continuous (fun α ↦ L α (w_seq m)) :=
          hL_joint_cont.comp (continuous_id.prodMk continuous_const)
        obtain ⟨α_m, hα_m_mem, hα_m_min⟩ :=
          isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hcont_m.continuousOn
        refine ⟨α_m, hα_m_mem, ?_⟩
        obtain ⟨α₀, hα₀⟩ := (isLeast_rockafellarUryasevObj_weightedKDEMeasure hk hh hwmP c hγ).1
        have hle_α₀ : L α_m (w_seq m) ≤ L α₀ (w_seq m) := by
          by_cases hmem : α₀ ∈ Set.Icc (-R₀) R₀
          · exact hα_m_min hmem
          · exact (hα_m_min h0_mem).trans ((hL_zero_le hwmP).trans (hL_out hwmP α₀ hmem).le)
        rw [← hL_eq hwmP α₀, hα₀] at hle_α₀
        exact hle_α₀.trans (hall (w_seq m) (hw_seq_W m))
      choose α_seq hα_seq_mem hα_seq_le using hα_seq_ex
      obtain ⟨α_lim, _, φ_sub, hφ_mono, hα_tendsto⟩ := isCompact_Icc.tendsto_subseq hα_seq_mem
      have hpair_tendsto :
          Filter.Tendsto (fun m ↦ (α_seq (φ_sub m), w_seq (φ_sub m))) Filter.atTop
            (𝓝 (α_lim, w)) :=
        hα_tendsto.prodMk_nhds (hw_seq_tendsto.comp hφ_mono.tendsto_atTop)
      have hL_tendsto :
          Filter.Tendsto (fun m ↦ L (α_seq (φ_sub m)) (w_seq (φ_sub m))) Filter.atTop
            (𝓝 (L α_lim w)) :=
        (hL_joint_cont.tendsto (α_lim, w)).comp hpair_tendsto
      have hL_lim_le : L α_lim w ≤ ν :=
        le_of_tendsto hL_tendsto (Filter.Eventually.of_forall fun m ↦ hα_seq_le (φ_sub m))
      exact (((isLeast_rockafellarUryasevObj_weightedKDEMeasure hk hh hwP c hγ).2
        ⟨α_lim, rfl⟩).trans_eq (hL_eq hwP α_lim)).trans hL_lim_le
    have hminmax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      hWc_ne hWc_conv hWc_comp hcont_x hconv_x hcont_y hconc_y
    let g : ℝ → ℝ := fun α ↦ sSup ((fun w ↦ L α w) '' Wc)
    have hbdd_α : ∀ α : ℝ, BddAbove ((fun w ↦ L α w) '' Wc) := fun α ↦
      (hWc_comp.image_of_continuousOn (hcont_y α (Set.mem_univ α))).bddAbove
    have hg_coe : ∀ α : ℝ, (g α : EReal) = ⨆ w ∈ Wc, (L α w : EReal) := fun α ↦ by
      refine le_antisymm ?_ (iSup₂_le fun w hw ↦
        EReal.coe_le_coe_iff.mpr (le_csSup (hbdd_α α) ⟨w, hw, rfl⟩))
      have hbot : (⨆ w ∈ Wc, (L α w : EReal)) ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe (L α w₀)) (le_iSup₂_of_le w₀ hw₀Wc le_rfl)).ne'
      obtain ⟨B, hB⟩ := hbdd_α α
      have htop : (⨆ w ∈ Wc, (L α w : EReal)) ≠ ⊤ :=
        (lt_of_le_of_lt (iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (hB ⟨w, hw, rfl⟩))
          (EReal.coe_lt_top B)).ne
      have hM : (((⨆ w ∈ Wc, (L α w : EReal)).toReal : ℝ) : EReal) =
          ⨆ w ∈ Wc, (L α w : EReal) := EReal.coe_toReal htop hbot
      rw [← hM, EReal.coe_le_coe_iff]
      refine csSup_le (hWc_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le w hw le_rfl).trans_eq hM.symm)
    have hg_cont : Continuous g := by
      let K : ℝ := 1 + (1 - γ)⁻¹
      have hK : 0 < K := by positivity
      have hle : ∀ x y : ℝ, g x ≤ g y + K * |x - y| := fun x y ↦ by
        refine csSup_le (hWc_ne.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        have hwP := hWc_sub w hw
        have hsum_le : ∑ i, w i * upsilonKernel k h (c i - x) -
            ∑ i, w i * upsilonKernel k h (c i - y) ≤ |x - y| := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ i, (w i * upsilonKernel k h (c i - x) - w i * upsilonKernel k h (c i - y))
              ≤ ∑ i, w i * |x - y| := Finset.sum_le_sum fun i _ ↦ by
                rw [← mul_sub]
                refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (hwP.nonneg i)
                have h1 := abs_upsilonKernel_sub_le hk hh (c i - x) (c i - y)
                rwa [show c i - x - (c i - y) = -(x - y) by ring, abs_neg] at h1
            _ = |x - y| := by rw [← Finset.sum_mul, hwP.sum_eq_one, one_mul]
        have hLw : L x w ≤ L y w + K * |x - y| := by
          have hxy := le_abs_self (x - y)
          have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1γ_pos.le)
          dsimp only [L, K]; linarith
        exact hLw.trans (add_le_add (le_csSup (hbdd_α y) ⟨w, hw, rfl⟩) le_rfl)
      rw [Metric.continuous_iff]
      intro α ε hε
      refine ⟨ε / K, div_pos hε hK, fun α' hα' ↦ ?_⟩
      rw [Real.dist_eq] at hα' ⊢
      have h1 := hle α' α
      have h2 := hle α α'
      rw [abs_sub_comm] at h2
      exact (abs_sub_lt_iff.mpr ⟨by linarith [mul_lt_mul_of_pos_left hα' hK],
        by linarith [mul_lt_mul_of_pos_left hα' hK]⟩).trans_eq (mul_div_cancel₀ ε hK.ne')
    have hg_zero_le : g 0 ≤ M₀ := by
      refine csSup_le (hWc_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hL_zero_le (hWc_sub w hw)
    have hg_out : ∀ α : ℝ, α ∉ Set.Icc (-R₀) R₀ → g 0 < g α := fun α hα ↦
      hg_zero_le.trans_lt ((hL_out hw₀ α hα).trans_le (le_csSup (hbdd_α α) ⟨w₀, hw₀Wc, rfl⟩))
    obtain ⟨αStar, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hg_cont.continuousOn
    have hmin_all : ∀ α : ℝ, g αStar ≤ g α := fun α ↦ by
      by_cases hmem : α ∈ Set.Icc (-R₀) R₀
      · exact hmin hmem
      · exact (hmin h0_mem).trans (hg_out α hmem).le
    have hg_le_nu : (g αStar : EReal) ≤ (ν : EReal) := by
      have hle_iInf : (g αStar : EReal) ≤ ⨅ α ∈ Set.univ, ⨆ w ∈ Wc, (L α w : EReal) :=
        le_iInf₂ fun α _ ↦ by rw [← hg_coe α, EReal.coe_le_coe_iff]; exact hmin_all α
      rw [← hminmax] at hle_iInf
      refine hle_iInf.trans (iSup₂_le fun w hw ↦ ?_)
      have hwP := hWc_sub w hw
      obtain ⟨α₀, hα₀⟩ := (isLeast_rockafellarUryasevObj_weightedKDEMeasure hk hh hwP c hγ).1
      exact (iInf₂_le_of_le α₀ (Set.mem_univ α₀) (by rw [← hL_eq hwP α₀, hα₀])).trans
        (EReal.coe_le_coe_iff.mpr (hall_Wc w hw))
    refine ⟨αStar, fun w hw ↦ ?_⟩
    have hwP := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).1
    rw [hL_eq hwP αStar]
    exact (le_csSup (hbdd_α αStar) ⟨w, subset_closure hw, rfl⟩).trans
      (EReal.coe_le_coe_iff.mp hg_le_nu)
  · rintro ⟨α, hα⟩ w hw
    have hwP := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).1
    exact ((isLeast_rockafellarUryasevObj_weightedKDEMeasure hk hh hwP c hγ).2 ⟨α, rfl⟩).trans
      (hα w hw)

/-- Equivalence between `\eqref{ECVaR}` and `\eqref{Original}` (`3.tex:90-115`) via Sion's minimax
theorem and coercivity of the KDE Rockafellar–Uryasev objective for `γ ∈ (0, 1)`. -/
theorem droECVaRFeasible_iff_droOriginalFeasible {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) :
    droECVaRFeasible T k h φ w₀ τ γ ν ξ x ↔ droOriginalFeasible T k h φ w₀ τ γ ν ξ x := by
  rw [droECVaRFeasible_iff, droOriginalFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact droECVaR_minimax_aux hk hh hφ hw₀ hτ hγ ν (fun i ↦ (T.compliance x (ξ i)).toReal)

/-- Equivalence between `\eqref{Original}` and `\eqref{DRO_Compliance}` (`3.tex:110-159`). -/
theorem droOriginalFeasible_iff_droComplianceFeasible {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) (φ : ℝ → EReal) (w₀ : Fin n → ℝ)
    (τ : ℝ) {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) :
    droOriginalFeasible T k h φ w₀ τ γ ν ξ x ↔
      ∃ α : ℝ, droComplianceFeasible T k h φ w₀ τ γ ν ξ x α := by
  rw [droOriginalFeasible_iff]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  simp only [droComplianceFeasible_iff, exists_and_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun α ↦
    forall₂_congr fun w hw ↦ ?_
  have hwP := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).1
  rw [rockafellarUryasevObj_weightedKDEMeasure hk hh hwP _ γ α, ← le_sub_iff_add_le',
    inv_mul_le_iff₀ h1γ]

/-- Combined equivalence between `\eqref{ECVaR}` and `\eqref{DRO_Compliance}`. -/
theorem droECVaRFeasible_iff_exists_droComplianceFeasible {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal}
    (hφ : IsDivGenerator φ) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) :
    droECVaRFeasible T k h φ w₀ τ γ ν ξ x ↔
      ∃ α : ℝ, droComplianceFeasible T k h φ w₀ τ γ ν ξ x α :=
  (droECVaRFeasible_iff_droOriginalFeasible hk hh hφ hw₀ hτ hγ ν ξ x).trans
    (droOriginalFeasible_iff_droComplianceFeasible hk hh φ w₀ τ hγ.2 ν ξ x)

/-- Endpoint equivalence between `\eqref{ECVaR}` and `\eqref{Original}` at `γ = 0` (`3.tex:69`)
when the smoothing kernel `k` has lower-bounded support (`∀ y < -M, k y = 0`), achieved uniformly
across `w ∈ weightUncertaintySet φ w₀ τ` by `α = min_i c_i - h * max M 0`. -/
theorem droECVaRFeasible_zero_iff_droOriginalFeasible {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {M : ℝ} (hkM : ∀ y < -M, k y = 0) {h : ℝ} (hh : 0 < h)
    (φ : ℝ → EReal) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (τ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T k h φ w₀ τ 0 ν ξ x ↔ droOriginalFeasible T k h φ w₀ τ 0 ν ξ x := by
  rw [droECVaRFeasible_iff, droOriginalFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  let c : Fin n → ℝ := fun i ↦ (T.compliance x (ξ i)).toReal
  constructor
  · intro hall
    cases n with
    | zero =>
      have hsum := hw₀.sum_eq_one
      simp at hsum
    | succ n' =>
      let B : ℝ := max M 0
      have hB_nonneg : 0 ≤ B := le_max_right M 0
      have hM_le_B : M ≤ B := le_max_left M 0
      have hk_gt_B : ∀ y > B, k y = 0 := fun y hy ↦ by
        rw [hk.even y]; exact hkM (-y) (by linarith)
      let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
      refine ⟨cmin - h * B, fun w hw ↦ ?_⟩
      have hwP : IsProbDist w := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).1
      have heq : rockafellarUryasevObj (weightedKDEMeasure k h w c) 0 (cmin - h * B) =
          expectedShortfall (weightedKDEMeasure k h w c) 0 := by
        rw [rockafellarUryasevObj_weightedKDEMeasure hk hh hwP c 0 (cmin - h * B),
          expectedShortfall_weightedKDEMeasure_zero hk hh hwP c]
        have hu : ∀ i : Fin (n' + 1), upsilonKernel k h (c i - (cmin - h * B)) =
            c i - (cmin - h * B) := fun i ↦ by
          have hcmin : cmin ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
          have hB_le : B ≤ (c i - (cmin - h * B)) / h := by
            rw [le_div_iff₀ hh]
            have hdiff : c i - (cmin - h * B) = (c i - cmin) + h * B := by ring
            nlinarith
          have hcompl : ∀ g : ℝ → ℝ, (∀ y > B, g y = 0) →
              ∫ y in (Set.Iic ((c i - (cmin - h * B)) / h))ᶜ, g y = 0 := fun g hg ↦
            setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
              rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy
              exact hg y (lt_of_le_of_lt hB_le hy)
          have hcdf : kernelCdf k ((c i - (cmin - h * B)) / h) = 1 := by
            rw [kernelCdf_apply]
            have hadd := integral_add_compl (s := Set.Iic ((c i - (cmin - h * B)) / h))
              measurableSet_Iic hk.integrable
            rw [hcompl k hk_gt_B, add_zero, hk.integral_eq_one] at hadd
            exact hadd
          have hmom : kernelFirstMoment k ((c i - (cmin - h * B)) / h) = 0 := by
            rw [kernelFirstMoment_apply]
            have hadd := integral_add_compl (s := Set.Iic ((c i - (cmin - h * B)) / h))
              measurableSet_Iic hk.integrable_id_mul
            rw [hcompl (fun y ↦ y * k y) (fun y hy ↦ by rw [hk_gt_B y hy, mul_zero]), add_zero,
              hk.integral_id_mul_eq_zero] at hadd
            exact hadd
          rw [upsilonKernel_eq_decomp k hh.ne' (c i - (cmin - h * B)), hcdf, hmom, mul_one,
            mul_zero, sub_zero]
        simp only [sub_zero, inv_one, one_mul, hu]
        have hsum_α : ∑ i, w i * (cmin - h * B) = cmin - h * B := by
          rw [← Finset.sum_mul, hwP.sum_eq_one, one_mul]
        have hsplit_sum :
            (∑ i, w i * (cmin - h * B)) + ∑ i, w i * (c i - (cmin - h * B)) =
              ∑ i, w i * c i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      exact heq.trans_le (hall w hw)
  · rintro ⟨α, hα⟩ w hw
    have hwP : IsProbDist w := ((mem_weightUncertaintySet_iff φ w₀ τ w).mp hw).1
    exact ((isLeast_rockafellarUryasevObj_weightedKDEMeasure_zero hk hkM hh hwP c).2
      ⟨α, rfl⟩).trans (hα w hw)

/-- Equivalence between `\eqref{ECVaR}` and `\eqref{Original}` (`3.tex:90-115`) over the full
paper confidence-level interval `γ ∈ [0, 1)` (`Set.Ico 0 1`, `3.tex:69`) whenever the smoothing
kernel `k` has lower-bounded support (`∀ y < -M, k y = 0`). -/
theorem droECVaRFeasible_Ico_iff_droOriginalFeasible {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {M : ℝ} (hkM : ∀ y < -M, k y = 0) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {τ : ℝ}
    (hτ : 0 ≤ τ) {γ : ℝ} (hγ : γ ∈ Set.Ico 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T k h φ w₀ τ γ ν ξ x ↔ droOriginalFeasible T k h φ w₀ τ γ ν ξ x := by
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · exact droECVaRFeasible_zero_iff_droOriginalFeasible hk hkM hh φ hw₀ τ ν ξ x
  · exact droECVaRFeasible_iff_droOriginalFeasible hk hh hφ hw₀ hτ ⟨hγ_pos, hγ.2⟩ ν ξ x

/-- Combined equivalence between `\eqref{ECVaR}` and `\eqref{DRO_Compliance}` over the full
paper confidence-level interval `γ ∈ [0, 1)` (`Set.Ico 0 1`, `3.tex:69`) whenever the smoothing
kernel `k` has lower-bounded support (`∀ y < -M, k y = 0`). -/
theorem droECVaRFeasible_Ico_iff_exists_droComplianceFeasible {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {M : ℝ} (hkM : ∀ y < -M, k y = 0) {h : ℝ} (hh : 0 < h)
    {φ : ℝ → EReal} (hφ : IsDivGenerator φ) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {τ : ℝ}
    (hτ : 0 ≤ τ) {γ : ℝ} (hγ : γ ∈ Set.Ico 0 1) (ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    droECVaRFeasible T k h φ w₀ τ γ ν ξ x ↔
      ∃ α : ℝ, droComplianceFeasible T k h φ w₀ τ γ ν ξ x α :=
  (droECVaRFeasible_Ico_iff_droOriginalFeasible hk hkM hh hφ hw₀ hτ hγ ν ξ x).trans
    (droOriginalFeasible_iff_droComplianceFeasible hk hh φ w₀ τ hγ.2 ν ξ x)

end MinimaxEquivalence

/-! ### Section 3.2: Single-Stage Extension `\eqref{Extension}` and Remark 1 -/

section ExtensionAndRemark1

/-- Decision variables for the single-stage DRO problem `\eqref{Extension}` (`3.tex:172`). -/
@[ext]
structure ExtensionVariables (m n : ℕ) where
  /-- Cross-sectional areas of the `m` truss bars. -/
  x : Fin m → ℝ
  /-- CVaR auxiliary threshold `α`. -/
  α : ℝ
  /-- Divergence multiplier `λ₁` for the CVaR constraint. -/
  lam₁ : ℝ
  /-- Divergence multiplier `λ₂` for the worst-case expected compliance objective. -/
  lam₂ : ℝ
  /-- Simplex multiplier `η₁` for the CVaR constraint. -/
  η₁ : ℝ
  /-- Simplex multiplier `η₂` for the worst-case expected compliance objective. -/
  η₂ : ℝ
  /-- Epigraph slack vector `ι₁` for the CVaR constraint. -/
  ι₁ : Fin n → ℝ
  /-- Epigraph slack vector `ι₂` for the expected compliance objective. -/
  ι₂ : Fin n → ℝ

section ExtensionAlgebra
variable {m n : ℕ}

instance : Zero (ExtensionVariables m n) where zero := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Add (ExtensionVariables m n) where
  add v w := ⟨v.x + w.x, v.α + w.α, v.lam₁ + w.lam₁, v.lam₂ + w.lam₂,
    v.η₁ + w.η₁, v.η₂ + w.η₂, v.ι₁ + w.ι₁, v.ι₂ + w.ι₂⟩

instance : Neg (ExtensionVariables m n) where
  neg v := ⟨-v.x, -v.α, -v.lam₁, -v.lam₂, -v.η₁, -v.η₂, -v.ι₁, -v.ι₂⟩

instance : Sub (ExtensionVariables m n) where
  sub v w := ⟨v.x - w.x, v.α - w.α, v.lam₁ - w.lam₁, v.lam₂ - w.lam₂,
    v.η₁ - w.η₁, v.η₂ - w.η₂, v.ι₁ - w.ι₁, v.ι₂ - w.ι₂⟩

instance : SMul ℝ (ExtensionVariables m n) where
  smul a v := ⟨a • v.x, a * v.α, a * v.lam₁, a * v.lam₂,
    a * v.η₁, a * v.η₂, a • v.ι₁, a • v.ι₂⟩

/-- Zero `x` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_x : (0 : ExtensionVariables m n).x = 0 := by rfl
/-- Zero `α` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_α : (0 : ExtensionVariables m n).α = 0 := by rfl
/-- Zero `lam₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_lam₁ : (0 : ExtensionVariables m n).lam₁ = 0 := by rfl
/-- Zero `lam₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_lam₂ : (0 : ExtensionVariables m n).lam₂ = 0 := by rfl
/-- Zero `η₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_η₁ : (0 : ExtensionVariables m n).η₁ = 0 := by rfl
/-- Zero `η₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_η₂ : (0 : ExtensionVariables m n).η₂ = 0 := by rfl
/-- Zero `ι₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_ι₁ : (0 : ExtensionVariables m n).ι₁ = 0 := by rfl
/-- Zero `ι₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_zero_ι₂ : (0 : ExtensionVariables m n).ι₂ = 0 := by rfl

/-- Addition `x` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_x (v w : ExtensionVariables m n) :
    (v + w).x = v.x + w.x := by rfl
/-- Addition `α` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_α (v w : ExtensionVariables m n) :
    (v + w).α = v.α + w.α := by rfl
/-- Addition `lam₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_lam₁ (v w : ExtensionVariables m n) :
    (v + w).lam₁ = v.lam₁ + w.lam₁ := by rfl
/-- Addition `lam₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_lam₂ (v w : ExtensionVariables m n) :
    (v + w).lam₂ = v.lam₂ + w.lam₂ := by rfl
/-- Addition `η₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_η₁ (v w : ExtensionVariables m n) :
    (v + w).η₁ = v.η₁ + w.η₁ := by rfl
/-- Addition `η₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_η₂ (v w : ExtensionVariables m n) :
    (v + w).η₂ = v.η₂ + w.η₂ := by rfl
/-- Addition `ι₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_ι₁ (v w : ExtensionVariables m n) :
    (v + w).ι₁ = v.ι₁ + w.ι₁ := by rfl
/-- Addition `ι₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_add_ι₂ (v w : ExtensionVariables m n) :
    (v + w).ι₂ = v.ι₂ + w.ι₂ := by rfl

/-- Scalar-multiplication `x` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_x (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).x = a • v.x := by rfl
/-- Scalar-multiplication `α` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_α (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).α = a * v.α := by rfl
/-- Scalar-multiplication `lam₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_lam₁ (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).lam₁ = a * v.lam₁ := by rfl
/-- Scalar-multiplication `lam₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_lam₂ (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).lam₂ = a * v.lam₂ := by rfl
/-- Scalar-multiplication `η₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_η₁ (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).η₁ = a * v.η₁ := by rfl
/-- Scalar-multiplication `η₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_η₂ (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).η₂ = a * v.η₂ := by rfl
/-- Scalar-multiplication `ι₁` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_ι₁ (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).ι₁ = a • v.ι₁ := by rfl
/-- Scalar-multiplication `ι₂` projection of `ExtensionVariables`. -/
@[simp] lemma extensionVariables_smul_ι₂ (a : ℝ) (v : ExtensionVariables m n) :
    (a • v).ι₂ = a • v.ι₂ := by rfl

instance : AddCommGroup (ExtensionVariables m n) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance : Module ℝ (ExtensionVariables m n) where
  one_smul a := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

end ExtensionAlgebra

/-- Feasible set for the single-stage optimization problem `\eqref{Extension}`
(`3.tex:166-169`). -/
def extensionFeasible {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (v : ExtensionVariables m n) : Prop :=
  v.x ∈ T.admissibleSet ∧ (∀ i, T.compliance v.x (ξ i) ≠ ⊤) ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧
    (∀ i, (T.compliance v.x (ξ i)).toReal - v.η₂ ≤ v.ι₂ i) ∧
    (∀ i, upsilonKernel k h ((T.compliance v.x (ξ i)).toReal - v.α) - v.η₁ ≤ v.ι₁ i) ∧
    droDualSlackObj φ w₀ τ v.lam₁ v.η₁ v.ι₁ ≤ (((1 - γ) * (ν - v.α) : ℝ) : EReal)

/-- Unfolding formula for `extensionFeasible`. -/
lemma extensionFeasible_def {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    extensionFeasible T k h φ w₀ τ γ ν ξ = fun v ↦
      v.x ∈ T.admissibleSet ∧ (∀ i, T.compliance v.x (ξ i) ≠ ⊤) ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧
        (∀ i, (T.compliance v.x (ξ i)).toReal - v.η₂ ≤ v.ι₂ i) ∧
        (∀ i, upsilonKernel k h ((T.compliance v.x (ξ i)).toReal - v.α) - v.η₁ ≤ v.ι₁ i) ∧
        droDualSlackObj φ w₀ τ v.lam₁ v.η₁ v.ι₁ ≤ (((1 - γ) * (ν - v.α) : ℝ) : EReal) := by rfl

/-- Characterization of `extensionFeasible`. -/
@[simp, grind =]
lemma extensionFeasible_iff {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (v : ExtensionVariables m n) :
    extensionFeasible T k h φ w₀ τ γ ν ξ v ↔
      v.x ∈ T.admissibleSet ∧ (∀ i, T.compliance v.x (ξ i) ≠ ⊤) ∧ 0 ≤ v.lam₁ ∧ 0 ≤ v.lam₂ ∧
        (∀ i, (T.compliance v.x (ξ i)).toReal - v.η₂ ≤ v.ι₂ i) ∧
        (∀ i, upsilonKernel k h ((T.compliance v.x (ξ i)).toReal - v.α) - v.η₁ ≤ v.ι₁ i) ∧
        droDualSlackObj φ w₀ τ v.lam₁ v.η₁ v.ι₁ ≤ (((1 - γ) * (ν - v.α) : ℝ) : EReal) := by
  exact Iff.rfl

/-- Objective function of `\eqref{Extension}` (`3.tex:165`). -/
def extensionObj {m n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionVariables m n) : EReal :=
  droDualSlackObj φ w₀ τ v.lam₂ v.η₂ v.ι₂

/-- Unfolding formula for `extensionObj`. -/
lemma extensionObj_def {m n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ) :
    extensionObj (m := m) φ w₀ τ = fun v ↦ droDualSlackObj φ w₀ τ v.lam₂ v.η₂ v.ι₂ := by rfl

/-- Evaluation formula for `extensionObj`. -/
@[simp, grind =]
lemma extensionObj_apply {m n : ℕ} (φ : ℝ → EReal) (w₀ : Fin n → ℝ) (τ : ℝ)
    (v : ExtensionVariables m n) :
    extensionObj φ w₀ τ v = droDualSlackObj φ w₀ τ v.lam₂ v.η₂ v.ι₂ := by rfl

/-- Epigraph equivalence between `\eqref{DRO_Compliance}` and `\eqref{Extension}`. -/
theorem droCompliance_epigraph_iff_extension {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} {h : ℝ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ)
    (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) (α : ℝ) (z : EReal) :
    (droComplianceFeasible T k h φ w₀ τ γ ν ξ x α ∧
      ((droComplianceObj T φ w₀ τ ξ x : ℝ) : EReal) ≤ z) ↔
    ∃ lam₁ lam₂ η₁ η₂ ι₁ ι₂,
      let v : ExtensionVariables m n := ⟨x, α, lam₁, lam₂, η₁, η₂, ι₁, ι₂⟩
      extensionFeasible T k h φ w₀ τ γ ν ξ v ∧ extensionObj φ w₀ τ v ≤ z := by
  let c₁ : Fin n → ℝ := fun i ↦ upsilonKernel k h ((T.compliance x (ξ i)).toReal - α)
  let c₂ : Fin n → ℝ := fun i ↦ (T.compliance x (ξ i)).toReal
  have hc₁ := forall_weightUncertaintySet_sum_mul_le_iff hφ hw₀ hw₀_pos hτ c₁
    ((1 - γ) * (ν - α))
  constructor
  · rintro ⟨⟨hx, hcomp, hups⟩, hobj⟩
    obtain ⟨lam₁, η₁, ι₁, hlam₁, hι₁, hslack₁⟩ := hc₁.mp hups
    obtain ⟨lam₂, η₂, hlam₂, heq₂⟩ := exists_droDual_eq_max hφ hw₀ hw₀_pos hτ c₂
    refine ⟨lam₁, lam₂, η₁, η₂, ι₁, fun i ↦ c₂ i - η₂,
      ⟨hx, hcomp, hlam₁, hlam₂, fun _ ↦ le_rfl, hι₁, hslack₁⟩, ?_⟩
    rw [extensionObj_apply, droDualSlackObj_apply, ← droDualObj_apply, ← heq₂]
    exact hobj
  · rintro ⟨lam₁, lam₂, η₁, η₂, ι₁, ι₂, ⟨hx, hcomp, hlam₁, hlam₂, hι₂, hι₁, hslack₁⟩, hslack₂⟩
    refine ⟨⟨hx, hcomp, hc₁.mpr ⟨lam₁, η₁, ι₁, hlam₁, hι₁, hslack₁⟩⟩, ?_⟩
    rcases eq_or_ne z ⊤ with rfl | hz_top
    · exact le_top
    · have hz_bot : z ≠ ⊥ := fun hbot ↦
        droDualSlackObj_ne_bot (by rw [hφ.map_one]; exact EReal.coe_ne_top 0) (hφ.ne_bot 1)
          (fun i ↦ (hw₀_pos i).le) τ lam₂ η₂ ι₂ (le_bot_iff.mp (hbot ▸ hslack₂))
      have hr : (z.toReal : EReal) = z := EReal.coe_toReal hz_top hz_bot
      rw [← hr, droComplianceObj_apply, EReal.coe_le_coe_iff]
      refine csSup_le (Set.image_nonempty.mpr
        ⟨w₀, mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le⟩) ?_
      rintro _ ⟨w, hwW, rfl⟩
      have hweak := sum_mul_le_droDualSlackObj hφ hw₀_pos hwW c₂ hlam₂ η₂ hι₂
      rw [← hr] at hslack₂
      exact EReal.coe_le_coe_iff.mp (hweak.trans hslack₂)

/-- Optimal-value equality between `\eqref{DRO_Compliance}` and `\eqref{Extension}`. -/
theorem iInf_droCompliance_eq_iInf_extension {m d n : ℕ} {T : StructuralTruss m d}
    {k : ℝ → ℝ} {h : ℝ} {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) (hw₀_pos : ∀ i, 0 < w₀ i) {τ : ℝ} (hτ : 0 < τ)
    (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⨅ (p : {p : (Fin m → ℝ) × ℝ // droComplianceFeasible T k h φ w₀ τ γ ν ξ p.1 p.2}),
        ((droComplianceObj T φ w₀ τ ξ p.1.1 : ℝ) : EReal) =
      ⨅ (v : {v : ExtensionVariables m n // extensionFeasible T k h φ w₀ τ γ ν ξ v}),
        extensionObj φ w₀ τ v.1 := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun v ↦ ?_
    rcases eq_or_ne (extensionObj φ w₀ τ v.1) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · have hnbot : extensionObj φ w₀ τ v.1 ≠ ⊥ := by
        rw [extensionObj_apply]
        exact droDualSlackObj_ne_bot (by rw [hφ.map_one]; exact EReal.coe_ne_top 0)
          (hφ.ne_bot 1) (fun i ↦ (hw₀_pos i).le) τ _ _ _
      have hr : ((extensionObj φ w₀ τ v.1).toReal : EReal) = extensionObj φ w₀ τ v.1 :=
        EReal.coe_toReal hntop hnbot
      have hepi := (droCompliance_epigraph_iff_extension hφ hw₀ hw₀_pos hτ γ ν ξ
        v.1.x v.1.α ((extensionObj φ w₀ τ v.1).toReal : EReal)).mpr
        ⟨v.1.lam₁, v.1.lam₂, v.1.η₁, v.1.η₂, v.1.ι₁, v.1.ι₂, v.2, hr.symm.le⟩
      exact iInf_le_of_le ⟨(v.1.x, v.1.α), hepi.1⟩ (hepi.2.trans hr.le)
  · refine le_iInf fun p ↦ ?_
    obtain ⟨lam₁, lam₂, η₁, η₂, ι₁, ι₂, hv_feas, hv_obj⟩ :=
      (droCompliance_epigraph_iff_extension hφ hw₀ hw₀_pos hτ γ ν ξ p.1.1 p.1.2
        ((droComplianceObj T φ w₀ τ ξ p.1.1 : ℝ) : EReal)).mp ⟨p.2, le_rfl⟩
    exact iInf_le_of_le ⟨⟨p.1.1, p.1.2, lam₁, lam₂, η₁, η₂, ι₁, ι₂⟩, hv_feas⟩ hv_obj

/-- Feasible set for Remark 1 (`\eqref{KDE-based approximation}`, `3.tex:184-189`). -/
def kdeApproxFeasible {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (w₀ : Fin n → ℝ) (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α : ℝ) : Prop :=
  x ∈ T.admissibleSet ∧ (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧
    α + (1 - γ)⁻¹ * ∑ i, w₀ i * upsilonKernel k h ((T.compliance x (ξ i)).toReal - α) ≤ ν

/-- Unfolding formula for `kdeApproxFeasible`. -/
lemma kdeApproxFeasible_def {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (w₀ : Fin n → ℝ) (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    kdeApproxFeasible T k h w₀ γ ν ξ = fun x α ↦
      x ∈ T.admissibleSet ∧ (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧
        α + (1 - γ)⁻¹ * ∑ i, w₀ i * upsilonKernel k h ((T.compliance x (ξ i)).toReal - α) ≤
          ν := by rfl

/-- Characterization of `kdeApproxFeasible`. -/
@[simp, grind =]
lemma kdeApproxFeasible_iff {m d n : ℕ} (T : StructuralTruss m d) (k : ℝ → ℝ) (h : ℝ)
    (w₀ : Fin n → ℝ) (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α : ℝ) :
    kdeApproxFeasible T k h w₀ γ ν ξ x α ↔
      x ∈ T.admissibleSet ∧ (∀ i, T.compliance x (ξ i) ≠ ⊤) ∧
        α + (1 - γ)⁻¹ * ∑ i, w₀ i * upsilonKernel k h ((T.compliance x (ξ i)).toReal - α) ≤
          ν := by exact Iff.rfl

/-- Objective function for Remark 1 (`\eqref{KDE-based approximation}`, `3.tex:186`). -/
def kdeApproxObj {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) : ℝ :=
  ∑ i, w₀ i * (T.compliance x (ξ i)).toReal

/-- Unfolding formula for `kdeApproxObj`. -/
lemma kdeApproxObj_def {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    kdeApproxObj T w₀ ξ = fun x ↦ ∑ i, w₀ i * (T.compliance x (ξ i)).toReal := by rfl

/-- Evaluation formula for `kdeApproxObj`. -/
@[simp, grind =]
lemma kdeApproxObj_apply {m d n : ℕ} (T : StructuralTruss m d) (w₀ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℝ) :
    kdeApproxObj T w₀ ξ x = ∑ i, w₀ i * (T.compliance x (ξ i)).toReal := by rfl

/-- Equivalence between `\eqref{DRO_Compliance}` at `τ = 0` and Remark 1
(`\eqref{KDE-based approximation}`). -/
theorem droCompliance_tau_zero_iff_kdeApprox {m d n : ℕ} (T : StructuralTruss m d)
    (k : ℝ → ℝ) (h : ℝ) {φ : ℝ → EReal} (hφ : IsDivGenerator φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_eq : ∀ t ≥ 0, φ t = 0 → t = 1) {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀)
    {γ : ℝ} (hγ : γ < 1) (ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℝ) (α : ℝ) :
    (droComplianceFeasible T k h φ w₀ 0 γ ν ξ x α ↔ kdeApproxFeasible T k h w₀ γ ν ξ x α) ∧
      droComplianceObj T φ w₀ 0 ξ x = kdeApproxObj T w₀ ξ x := by
  have hw0 : weightUncertaintySet φ w₀ 0 = {w₀} :=
    weightUncertaintySet_zero_eq_singleton hφ hφ_nn hφ_eq hw₀
  refine ⟨?_, ?_⟩
  · simp only [droComplianceFeasible_iff, kdeApproxFeasible_iff, hw0, Set.mem_singleton_iff,
      forall_eq]
    have hpos : 0 < 1 - γ := sub_pos.mpr hγ
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [← le_sub_iff_add_le', inv_mul_le_iff₀ hpos]
  · simp only [droComplianceObj_apply, kdeApproxObj_apply, hw0, Set.image_singleton,
      csSup_singleton]

end ExtensionAndRemark1

/-! ### Section 3.2 & Appendix A.1: Proposition 3 (Convexity of `\eqref{Extension}`) -/

section Proposition3

/-- Proposition 3 (`\label{prop_convex}`, `3.tex:175-177`; note the source subscript `ℝ_{++}^m`
for the weight space is `ℝ_{++}^n`): `extensionFeasible` is a convex set. -/
theorem convex_extensionFeasible {m d n : ℕ} {T : StructuralTruss m d} {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {v : ExtensionVariables m n | extensionFeasible T k h φ w₀ τ γ ν ξ v} := by
  let D : Set (ExtensionVariables m n) :=
    {v | v.x ∈ T.admissibleSet ∧ ∀ i, T.compliance v.x (ξ i) ≠ ⊤}
  have hD_conv : Convex ℝ D := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    refine ⟨convex_admissibleSet T hv₁.1 hv₂.1 ha hb hab, fun i ↦ ?_⟩
    exact ((convexOn_compliance_toReal T (ξ i)).1 ⟨hv₁.1, hv₁.2 i⟩ ⟨hv₂.1, hv₂.2 i⟩
      ha hb hab).2
  have hcomp_conv : ∀ i, ConvexOn ℝ D (fun v ↦ (T.compliance v.x (ξ i)).toReal) := fun i ↦
    ⟨hD_conv, fun _ hv₁ _ hv₂ _ _ ha hb hab ↦
      (convexOn_compliance_toReal T (ξ i)).2 ⟨hv₁.1, hv₁.2 i⟩ ⟨hv₂.1, hv₂.2 i⟩ ha hb hab⟩
  have hups_conv : ∀ i, ConvexOn ℝ D
      (fun v ↦ upsilonKernel k h ((T.compliance v.x (ξ i)).toReal - v.α)) := fun i ↦ by
    have hsub : ConvexOn ℝ D (fun v ↦ (T.compliance v.x (ξ i)).toReal - v.α) := by
      refine ⟨hD_conv, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
      have hc := (hcomp_conv i).2 hv₁ hv₂ ha hb hab
      simp only [smul_eq_mul, extensionVariables_add_α, extensionVariables_smul_α] at hc ⊢
      linarith
    exact convexOn_comp_real hsub (convexOn_upsilonKernel hk hh) (monotone_upsilonKernel hk hh)
  have hslack_conv : Convex ℝ {v : ExtensionVariables m n |
      droDualSlackObj φ w₀ τ v.lam₁ v.η₁ v.ι₁ ≤ (((1 - γ) * (ν - v.α) : ℝ) : EReal)} := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    have hep := (convex_epigraph_droDualSlackObj (by rw [hφ.map_one]; exact EReal.coe_ne_top 0)
      hφ.ne_bot hw₀ τ)
      (x := ((v₁.lam₁, v₁.η₁, v₁.ι₁), (1 - γ) * (ν - v₁.α)))
      (y := ((v₂.lam₁, v₂.η₁, v₂.ι₁), (1 - γ) * (ν - v₂.α)))
      hv₁ hv₂ ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hep ⊢
    have hα : a * ((1 - γ) * (ν - v₁.α)) + b * ((1 - γ) * (ν - v₂.α)) =
        (1 - γ) * (ν - (a * v₁.α + b * v₂.α)) := by
      calc a * ((1 - γ) * (ν - v₁.α)) + b * ((1 - γ) * (ν - v₂.α))
          = (1 - γ) * ((a + b) * ν - (a * v₁.α + b * v₂.α)) := by ring
        _ = (1 - γ) * (ν - (a * v₁.α + b * v₂.α)) := by rw [hab, one_mul]
    simpa [hα] using hep
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, extensionFeasible_iff] at hv₁ hv₂ ⊢
  have hv₁D : v₁ ∈ D := ⟨hv₁.1, hv₁.2.1⟩
  have hv₂D : v₂ ∈ D := ⟨hv₂.1, hv₂.2.1⟩
  have hD := hD_conv hv₁D hv₂D ha hb hab
  refine ⟨hD.1, hD.2, add_nonneg (mul_nonneg ha hv₁.2.2.1) (mul_nonneg hb hv₂.2.2.1),
    add_nonneg (mul_nonneg ha hv₁.2.2.2.1) (mul_nonneg hb hv₂.2.2.2.1), fun i ↦ ?_, fun i ↦ ?_,
    hslack_conv hv₁.2.2.2.2.2.2 hv₂.2.2.2.2.2.2 ha hb hab⟩
  · have hc := (hcomp_conv i).2 hv₁D hv₂D ha hb hab
    simp only [smul_eq_mul, extensionVariables_add_η₂, extensionVariables_smul_η₂,
      extensionVariables_add_ι₂, extensionVariables_smul_ι₂, Pi.add_apply, Pi.smul_apply] at hc ⊢
    linarith [mul_le_mul_of_nonneg_left (hv₁.2.2.2.2.1 i) ha,
      mul_le_mul_of_nonneg_left (hv₂.2.2.2.2.1 i) hb]
  · have hu := (hups_conv i).2 hv₁D hv₂D ha hb hab
    simp only [smul_eq_mul, extensionVariables_add_η₁, extensionVariables_smul_η₁,
      extensionVariables_add_ι₁, extensionVariables_smul_ι₁, Pi.add_apply, Pi.smul_apply] at hu ⊢
    linarith [mul_le_mul_of_nonneg_left (hv₁.2.2.2.2.2.1 i) ha,
      mul_le_mul_of_nonneg_left (hv₂.2.2.2.2.2.1 i) hb]

/-- Proposition 3 (`\label{prop_convex}`, `3.tex:175-177`): convexity of the objective
`extensionObj` on its feasible finite locus. -/
theorem convexOn_extensionObj {m d n : ℕ} {T : StructuralTruss m d} {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) (τ γ ν : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ
      {v : ExtensionVariables m n |
        extensionFeasible T k h φ w₀ τ γ ν ξ v ∧ extensionObj φ w₀ τ v ≠ ⊤}
      (fun v ↦ (extensionObj φ w₀ τ v).toReal) := by
  have hbot : ∀ v : ExtensionVariables m n, extensionObj φ w₀ τ v ≠ ⊥ := fun v ↦ by
    rw [extensionObj_apply]
    exact droDualSlackObj_ne_bot (by rw [hφ.map_one]; exact EReal.coe_ne_top 0) (hφ.ne_bot 1)
      hw₀ τ _ _ _
  have hepi : Convex ℝ
      {p : ExtensionVariables m n × ℝ | extensionObj φ w₀ τ p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨v₁, r₁⟩ h₁ ⟨v₂, r₂⟩ h₂ a b ha hb hab
    have hcomb := (convex_epigraph_droDualSlackObj
      (by rw [hφ.map_one]; exact EReal.coe_ne_top 0) hφ.ne_bot hw₀ τ)
      (x := ((v₁.lam₂, v₁.η₂, v₁.ι₂), r₁)) (y := ((v₂.lam₂, v₂.η₂, v₂.ι₂), r₂))
      h₁ h₂ ha hb hab
    simpa [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, extensionObj_apply] using hcomb
  have hcomb_fn : ∀ (v₁ v₂ : ExtensionVariables m n),
      extensionObj φ w₀ τ v₁ ≠ ⊤ → extensionObj φ w₀ τ v₂ ≠ ⊤ →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      extensionObj φ w₀ τ (a • v₁ + b • v₂) ≤
        ((a * (extensionObj φ w₀ τ v₁).toReal + b * (extensionObj φ w₀ τ v₂).toReal : ℝ) :
          EReal) := by
    intro v₁ v₂ hv₁ hv₂ a b ha hb hab
    have hr₁ : ((extensionObj φ w₀ τ v₁).toReal : EReal) = extensionObj φ w₀ τ v₁ :=
      EReal.coe_toReal hv₁ (hbot v₁)
    have hr₂ : ((extensionObj φ w₀ τ v₂).toReal : EReal) = extensionObj φ w₀ τ v₂ :=
      EReal.coe_toReal hv₂ (hbot v₂)
    have hcomb := hepi (x := (v₁, (extensionObj φ w₀ τ v₁).toReal))
      (y := (v₂, (extensionObj φ w₀ τ v₂).toReal))
      (by rw [Set.mem_ofPred_eq, hr₁])
      (by rw [Set.mem_ofPred_eq, hr₂]) ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] using hcomb
  have hfeas_conv := convex_extensionFeasible (T := T) hk hh hφ hw₀ τ γ ν ξ
  refine ⟨fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
  · have hcomb := hcomb_fn v₁ v₂ hv₁.2 hv₂.2 ha hb hab
    exact ⟨hfeas_conv hv₁.1 hv₂.1 ha hb hab,
      ne_of_lt (lt_of_le_of_lt hcomb (EReal.coe_lt_top _))⟩
  · have hcomb := hcomb_fn v₁ v₂ hv₁.2 hv₂.2 ha hb hab
    have hntop : extensionObj φ w₀ τ (a • v₁ + b • v₂) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hcomb (EReal.coe_lt_top _))
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hntop (hbot _)]
    simpa only [smul_eq_mul] using hcomb

/-- Proposition 3 (`\label{prop_convex}`, `3.tex:175-177`, Appendix A.1): under Assumptions 1
and 2 (`IsPaperKernel k`), `0 < h`, `0 < τ`, and `weightUncertaintySet φ w₀ τ ⊆ ℝ_{++}^n`
(written `ℝ_{++}^m` in `3.tex:176`), problem `\eqref{Extension}` is a convex optimization
problem. -/
theorem prop_convex_extension {m d n : ℕ} {T : StructuralTruss m d} {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {φ : ℝ → EReal} (hφ : IsDivGenerator φ)
    {w₀ : Fin n → ℝ} (hw₀ : IsProbDist w₀) {τ : ℝ} (hτ : 0 < τ)
    (hW_pos : weightUncertaintySet φ w₀ τ ⊆ {w : Fin n → ℝ | ∀ i, 0 < w i})
    (γ ν : ℝ) (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {v : ExtensionVariables m n | extensionFeasible T k h φ w₀ τ γ ν ξ v} ∧
      ConvexOn ℝ
        {v : ExtensionVariables m n |
          extensionFeasible T k h φ w₀ τ γ ν ξ v ∧ extensionObj φ w₀ τ v ≠ ⊤}
        (fun v ↦ (extensionObj φ w₀ τ v).toReal) := by
  have hw₀_pos : ∀ i, 0 < w₀ i := hW_pos (mem_weightUncertaintySet_self hφ.map_one hw₀ hτ.le)
  exact ⟨convex_extensionFeasible hk hh hφ (fun i ↦ (hw₀_pos i).le) τ γ ν ξ,
    convexOn_extensionObj hk hh hφ (fun i ↦ (hw₀_pos i).le) τ γ ν ξ⟩

end Proposition3

end Papers.arxiv_2504_01678

end

end
