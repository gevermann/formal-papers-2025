module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.FullyKnown
public import Papers.arxiv_2508_01032.SampleApprox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Fixed-Length Service Time Windows (Extension 1)

Formalizes Extension 1 on fixed-length service time windows (`[ℓ^k, ℓ^k + w]` with common width
`w ≥ 0`) from Sections 3.1.1 and 4.1.1 of "Service Time Window Design in Last-Mile Delivery"
(`arXiv:2508.01032`): continuous fixed-width cost, `C¹` regularity, quantile optimality, and
confidence; single-customer SAA LP equivalence and closed-form solution via `critIdx1`/`critIdx2`;
coupled multi-customer SAA LP strong duality, `convexOn_fixedSMSubproblemOpt`, `SM`/`MP(SM)`
equivalence, and Benders cuts; and `uniformMeasure 1 2` / `Q = 4` non-vacuity witnesses.
All results are proved under standard Lean axioms.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Papers.arxiv_2508_01032

/-! ### Section 1: Continuous Fixed-Length Time Windows -/

section ContinuousFixedLength

/-- Substitute a common fixed-width penalty `aW ∈ (0, 1]` into a customer's weight record. -/
@[expose]
def fixedWidthWeights (w : TimeWindowWeights) (aW : ℝ) (haW : 0 < aW) (haW1 : aW ≤ 1) :
    TimeWindowWeights where
  aW := aW; aL := w.aL; aU := w.aU
  aW_pos := haW; aL_pos := w.aL_pos; aU_pos := w.aU_pos
  aW_le_one := haW1; aL_le_one := w.aL_le_one; aU_le_one := w.aU_le_one

/-- Width weight of `fixedWidthWeights`. -/
@[simp] theorem fixedWidthWeights_aW (w : TimeWindowWeights) (aW : ℝ) (haW : 0 < aW)
    (haW1 : aW ≤ 1) : (fixedWidthWeights w aW haW haW1).aW = aW := rfl
/-- Earliness weight of `fixedWidthWeights`. -/
@[simp] theorem fixedWidthWeights_aL (w : TimeWindowWeights) (aW : ℝ) (haW : 0 < aW)
    (haW1 : aW ≤ 1) : (fixedWidthWeights w aW haW haW1).aL = w.aL := rfl
/-- Tardiness weight of `fixedWidthWeights`. -/
@[simp] theorem fixedWidthWeights_aU (w : TimeWindowWeights) (aW : ℝ) (haW : 0 < aW)
    (haW1 : aW ≤ 1) : (fixedWidthWeights w aW haW haW1).aU = w.aU := rfl

/-- Ratio sum of `fixedWidthWeights`. -/
theorem fixedWidthWeights_ratioSum (w : TimeWindowWeights) (aW : ℝ) (haW : 0 < aW)
    (haW1 : aW ≤ 1) : (fixedWidthWeights w aW haW haW1).ratioSum = aW / w.aL + aW / w.aU := by
  rw [TimeWindowWeights.ratioSum_def, fixedWidthWeights_aW w, fixedWidthWeights_aL w,
    fixedWidthWeights_aU w]

/-- Expected fixed-width service time window cost `aW * w + aL * H_ℓ(ℓ) + aU * H_u(ℓ + w)`. -/
@[expose] noncomputable def fixedWidthStochCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (aW aL aU l width : ℝ) : ℝ :=
  aW * width + aL * stochEarliness P τ l + aU * stochTardiness P τ (l + width)
/-- Definitional unfolding of `fixedWidthStochCost`. -/
lemma fixedWidthStochCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (aW aL aU l width : ℝ) : fixedWidthStochCost P τ aW aL aU l width =
      aW * width + aL * stochEarliness P τ l + aU * stochTardiness P τ (l + width) := rfl
/-- Evaluation of `fixedWidthStochCost`. -/
@[simp] theorem fixedWidthStochCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (aW aL aU l width : ℝ) : fixedWidthStochCost P τ aW aL aU l width =
      aW * width + aL * stochEarliness P τ l + aU * stochTardiness P τ (l + width) := rfl

/-- Bridge identifying `fixedWidthStochCost` with `stochWindowCost` at `(ℓ, ℓ + w)`. -/
theorem fixedWidthStochCost_eq_stochWindowCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) {w : TimeWindowWeights} {aW aL aU : ℝ}
    (hW : w.aW = aW) (hL : w.aL = aL) (hU : w.aU = aU) (l width : ℝ) :
    fixedWidthStochCost P τ aW aL aU l width = stochWindowCost P τ w l (l + width) := by
  rw [fixedWidthStochCost_def, stochWindowCost_apply, hW, hL, hU, add_sub_cancel_left]

/-- Feasibility predicate for a fixed-length time window `[ℓ, ℓ + w]`: `0 ≤ ℓ ∧ 0 ≤ w`. -/
@[expose] def IsFixedWindowFeasible (l width : ℝ) : Prop := 0 ≤ l ∧ 0 ≤ width
/-- Definitional unfolding of `IsFixedWindowFeasible`. -/
lemma isFixedWindowFeasible_def (l width : ℝ) :
    IsFixedWindowFeasible l width = (0 ≤ l ∧ 0 ≤ width) := rfl
/-- Characterization of `IsFixedWindowFeasible`. -/
@[simp, grind =] theorem isFixedWindowFeasible_iff {l width : ℝ} :
    IsFixedWindowFeasible l width ↔ 0 ≤ l ∧ 0 ≤ width := .rfl

/-- Equivalence between `IsFixedWindowFeasible l width` and `IsWindowFeasible l (l + width)`. -/
theorem isFixedWindowFeasible_iff_isWindowFeasible {l width : ℝ} :
    IsFixedWindowFeasible l width ↔ IsWindowFeasible l (l + width) := by
  rw [isFixedWindowFeasible_iff, isWindowFeasible_iff]
  exact and_congr_right fun _ ↦ (le_add_iff_nonneg_right l).symm

/-- Joint convexity of `(ℓ, w) ↦ fixedWidthStochCost P τ aW aL aU ℓ w` on `ℝ × ℝ`. -/
theorem convexOn_fixedWidthStochCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P)
    (aW : ℝ) {aL aU : ℝ} (haL : 0 ≤ aL) (haU : 0 ≤ aU) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ fixedWidthStochCost P τ aW aL aU p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hE := (convexOn_stochEarliness hτ).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  have hT := (convexOn_stochTardiness hτ).2 (mem_univ (p.1 + p.2)) (mem_univ (q.1 + q.2))
    ha hb hab
  simp only [fixedWidthStochCost_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hE hT ⊢
  rw [show a * p.1 + b * q.1 + (a * p.2 + b * q.2) = a * (p.1 + p.2) + b * (q.1 + q.2) by ring]
  nlinarith

/-- `C¹` regularity of `(ℓ, w) ↦ fixedWidthStochCost P τ aW aL aU ℓ w` when atomless. -/
theorem contDiff_fixedWidthStochCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (aW aL aU : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fixedWidthStochCost P τ aW aL aU p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ fixedWidthStochCost P τ aW aL aU p.1 p.2) = fun p : ℝ × ℝ ↦
      aW * p.2 + aL * stochEarliness P τ p.1 + aU * stochTardiness P τ (p.1 + p.2) from
    funext fun p ↦ fixedWidthStochCost_apply P τ aW aL aU p.1 p.2]
  exact ((contDiff_const.mul contDiff_snd).add
    (contDiff_const.mul ((contDiff_stochEarliness hτ).comp contDiff_fst))).add
    (contDiff_const.mul ((contDiff_stochTardiness hτ).comp (contDiff_fst.add contDiff_snd)))

/-- Partial derivative of `fixedWidthStochCost` with respect to width `w`. -/
theorem hasDerivAt_fixedWidthStochCost_width {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (aW aL aU l width : ℝ) :
    HasDerivAt (fun x ↦ fixedWidthStochCost P τ aW aL aU l x)
      (aW + aU * (cdf (P.map τ) (l + width) - 1)) width := by
  rw [show (fun x ↦ fixedWidthStochCost P τ aW aL aU l x) = fun x ↦
      aW * x + aL * stochEarliness P τ l + aU * stochTardiness P τ (l + x) from
    funext fun x ↦ fixedWidthStochCost_apply P τ aW aL aU l x]
  have h1 : HasDerivAt (fun x ↦ aW * x) aW width := by
    simpa using (hasDerivAt_id width).const_mul aW
  have h2 : HasDerivAt (fun x ↦ stochTardiness P τ (l + x))
      (cdf (P.map τ) (l + width) - 1) width := by
    have hc := (hasDerivAt_stochTardiness hτ (l + width)).comp width
      ((hasDerivAt_id width).const_add l)
    rw [mul_one] at hc; exact hc
  simpa [add_assoc] using (h1.add_const _).fun_add (h2.const_mul aU)

/-- Partial derivative of `fixedWidthStochCost` with respect to lower bound `ℓ`. -/
theorem hasDerivAt_fixedWidthStochCost_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (aW aL aU l width : ℝ) :
    HasDerivAt (fun x ↦ fixedWidthStochCost P τ aW aL aU x width)
      (aL * cdf (P.map τ) l + aU * (cdf (P.map τ) (l + width) - 1)) l := by
  rw [show (fun x ↦ fixedWidthStochCost P τ aW aL aU x width) = fun x ↦
      aW * width + aL * stochEarliness P τ x + aU * stochTardiness P τ (x + width) from
    funext fun x ↦ fixedWidthStochCost_apply P τ aW aL aU x width]
  have hE := (hasDerivAt_stochEarliness hτ l).const_mul aL
  have hT : HasDerivAt (fun x ↦ stochTardiness P τ (x + width))
      (cdf (P.map τ) (l + width) - 1) l := by
    have hc := (hasDerivAt_stochTardiness hτ (l + width)).comp l ((hasDerivAt_id l).add_const width)
    rw [mul_one] at hc; exact hc
  exact (hE.const_add _).fun_add (hT.const_mul aU)

/-- Global optimality of `(ℓ, w)` solving `F(ℓ) = a_w / a_ℓ` and `F(ℓ + w) = 1 - a_w / a_u`. -/
theorem isMin_fixedWidthStochCost_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) {w : TimeWindowWeights}
    {l width : ℝ} (hl : cdf (P.map τ) l = w.aW / w.aL)
    (hu : cdf (P.map τ) (l + width) = 1 - w.aW / w.aU) :
    ∀ l' width', fixedWidthStochCost P τ w.aW w.aL w.aU l width ≤
      fixedWidthStochCost P τ w.aW w.aL w.aU l' width' := by
  intro l' width'
  rw [fixedWidthStochCost_eq_stochWindowCost P τ rfl rfl rfl l width,
    fixedWidthStochCost_eq_stochWindowCost P τ rfl rfl rfl l' width']
  exact isMin_stochWindowCost_of_cdf_eq hτ hl hu l' (l' + width')

/-- Existence of a globally optimal feasible fixed-length window `(ℓ, w)` when `ratioSum ≤ 1`. -/
theorem exists_isFixedWindowFeasible_isMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (hτ0 : 0 ≤ᵐ[P] τ) {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) :
    ∃ l width, IsFixedWindowFeasible l width ∧
      ∀ l' width', fixedWidthStochCost P τ w.aW w.aL w.aU l width ≤
        fixedWidthStochCost P τ w.aW w.aL w.aU l' width' := by
  obtain ⟨l, u, hlu, hmin⟩ := exists_isWindowFeasible_isMin_stochWindowCost hτ hτ0 hw
  refine ⟨l, u - l, isFixedWindowFeasible_iff_isWindowFeasible.mpr (by simpa using hlu),
    fun l' width' ↦ ?_⟩
  rw [fixedWidthStochCost_eq_stochWindowCost P τ rfl rfl rfl,
    fixedWidthStochCost_eq_stochWindowCost P τ rfl rfl rfl, add_sub_cancel]
  exact hmin l' (l' + width')

/-- Explicit optimal fixed-length window `(ℓ̄, w̄)` and joint confidence `1 - a_w / a_ℓ - a_w / a_u`
under `w.ratioSum < 1` and an atomless nonnegative arrival-time law. -/
theorem stochOpt_fixedWidth_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (hτ0 : 0 ≤ᵐ[P] τ) {w : TimeWindowWeights} (hw : w.ratioSum < 1) :
    let l_bar := stochOptLower (P.map τ) w
    let w_bar := stochOptUpper (P.map τ) w - stochOptLower (P.map τ) w
    IsFixedWindowFeasible l_bar w_bar ∧
    (∀ l' width', fixedWidthStochCost P τ w.aW w.aL w.aU l_bar w_bar ≤
      fixedWidthStochCost P τ w.aW w.aL w.aU l' width') ∧
    P.real {ω | l_bar ≤ τ ω ∧ τ ω ≤ l_bar + w_bar} = 1 - w.aW / w.aL - w.aW / w.aU := by
  intro l_bar w_bar
  have hsum : l_bar + w_bar = stochOptUpper (P.map τ) w := add_sub_cancel _ _
  refine ⟨isFixedWindowFeasible_iff_isWindowFeasible.mpr
      (by simpa [hsum] using isWindowFeasible_stochOpt hτ.aemeasurable hτ0 hw),
    isMin_fixedWidthStochCost_of_cdf_eq hτ (cdf_stochOptLower hw.le)
      (by simpa [hsum] using cdf_stochOptUpper hw.le), ?_⟩
  simpa [hsum] using measureReal_mem_Icc_eq hτ.aemeasurable
    (stochOptLower_le_stochOptUpper (P.map τ) hw) (cdf_stochOptLower hw.le)
    (cdf_stochOptUpper hw.le)

end ContinuousFixedLength

/-! ### Section 2: Fixed-Width SAA LP and Closed-Form Single-Customer Optimality -/

section FixedWidthSAA

/-- Fixed-width SAA time window cost `aW * w + aL * saaEarliness + aU * saaTardiness`. -/
@[expose] noncomputable def fixedWidthSAACost {Q : ℕ} (τ : Fin Q → ℝ) (aW aL aU l width : ℝ) :
    ℝ :=
  aW * width + aL * saaEarliness τ l + aU * saaTardiness τ (l + width)
/-- Definitional unfolding of `fixedWidthSAACost`. -/
lemma fixedWidthSAACost_def {Q : ℕ} (τ : Fin Q → ℝ) (aW aL aU l width : ℝ) :
    fixedWidthSAACost τ aW aL aU l width =
      aW * width + aL * saaEarliness τ l + aU * saaTardiness τ (l + width) := rfl
/-- Evaluation of `fixedWidthSAACost`. -/
@[simp] theorem fixedWidthSAACost_apply {Q : ℕ} (τ : Fin Q → ℝ) (aW aL aU l width : ℝ) :
    fixedWidthSAACost τ aW aL aU l width =
      aW * width + aL * saaEarliness τ l + aU * saaTardiness τ (l + width) := rfl

/-- Bridge identifying `fixedWidthSAACost` with `saaWindowCost` at `(ℓ, ℓ + w)`. -/
theorem fixedWidthSAACost_eq_saaWindowCost {Q : ℕ} (τ : Fin Q → ℝ) {w : TimeWindowWeights}
    {aW aL aU : ℝ} (hW : w.aW = aW) (hL : w.aL = aL) (hU : w.aU = aU) (l width : ℝ) :
    fixedWidthSAACost τ aW aL aU l width = saaWindowCost τ w l (l + width) := by
  rw [fixedWidthSAACost_def, saaWindowCost_def, windowCost_def, hW, hL, hU, add_sub_cancel_left]

/-- Primal feasibility of `(ℓ, w, v₁, v₂)` for the single-customer fixed-width SAA LP. -/
@[expose] def IsFixedSAAPrimalFeasible {Q : ℕ} (τ : Fin Q → ℝ) (l width : ℝ)
    (v₁ v₂ : Fin Q → ℝ) : Prop :=
  IsFixedWindowFeasible l width ∧ (∀ q, 0 ≤ v₁ q) ∧ (∀ q, 0 ≤ v₂ q) ∧
    (∀ q, l - τ q ≤ v₁ q) ∧ (∀ q, τ q - (l + width) ≤ v₂ q)
/-- Definitional unfolding of `IsFixedSAAPrimalFeasible`. -/
lemma isFixedSAAPrimalFeasible_def {Q : ℕ} (τ : Fin Q → ℝ) (l width : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    IsFixedSAAPrimalFeasible τ l width v₁ v₂ = (IsFixedWindowFeasible l width ∧
      (∀ q, 0 ≤ v₁ q) ∧ (∀ q, 0 ≤ v₂ q) ∧
      (∀ q, l - τ q ≤ v₁ q) ∧ (∀ q, τ q - (l + width) ≤ v₂ q)) := rfl
/-- Characterization of `IsFixedSAAPrimalFeasible`. -/
@[simp, grind =] lemma isFixedSAAPrimalFeasible_iff {Q : ℕ} {τ : Fin Q → ℝ} {l width : ℝ}
    {v₁ v₂ : Fin Q → ℝ} : IsFixedSAAPrimalFeasible τ l width v₁ v₂ ↔ IsFixedWindowFeasible l width ∧
      (∀ q, 0 ≤ v₁ q) ∧ (∀ q, 0 ≤ v₂ q) ∧
      (∀ q, l - τ q ≤ v₁ q) ∧ (∀ q, τ q - (l + width) ≤ v₂ q) := .rfl

/-- Equivalence between `IsFixedSAAPrimalFeasible` and `IsSAAPrimalFeasible` at `(ℓ, ℓ + w)`. -/
theorem isFixedSAAPrimalFeasible_iff_isSAAPrimalFeasible {Q : ℕ} {τ : Fin Q → ℝ}
    {l width : ℝ} {v₁ v₂ : Fin Q → ℝ} :
    IsFixedSAAPrimalFeasible τ l width v₁ v₂ ↔ IsSAAPrimalFeasible τ l (l + width) v₁ v₂ := by
  rw [isFixedSAAPrimalFeasible_iff, isSAAPrimalFeasible_iff,
    isFixedWindowFeasible_iff_isWindowFeasible]

/-- Objective function of the fixed-width SAA LP. -/
@[expose] noncomputable def fixedSAAPrimalObj {Q : ℕ} (aW aL aU width : ℝ)
    (v₁ v₂ : Fin Q → ℝ) : ℝ :=
  aW * width + (aL / (Q : ℝ)) * ∑ q : Fin Q, v₁ q + (aU / (Q : ℝ)) * ∑ q : Fin Q, v₂ q
/-- Definitional unfolding of `fixedSAAPrimalObj`. -/
lemma fixedSAAPrimalObj_def {Q : ℕ} (aW aL aU width : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    fixedSAAPrimalObj aW aL aU width v₁ v₂ =
      aW * width + (aL / (Q : ℝ)) * ∑ q : Fin Q, v₁ q + (aU / (Q : ℝ)) * ∑ q : Fin Q, v₂ q :=
  rfl

/-- Bridge identifying `fixedSAAPrimalObj` with `saaPrimalObj` at `(ℓ, ℓ + w)`. -/
theorem fixedSAAPrimalObj_eq_saaPrimalObj {Q : ℕ} {w : TimeWindowWeights} {aW aL aU : ℝ}
    (hW : w.aW = aW) (hL : w.aL = aL) (hU : w.aU = aU) (l width : ℝ) (v₁ v₂ : Fin Q → ℝ) :
    fixedSAAPrimalObj aW aL aU width v₁ v₂ = saaPrimalObj w l (l + width) v₁ v₂ := by
  rw [fixedSAAPrimalObj_def, saaPrimalObj_def, hW, hL, hU, add_sub_cancel_left]

/-- Nonnegativity of `fixedSAAPrimalObj` on any primal feasible tuple. -/
theorem fixedSAAPrimalObj_nonneg {Q : ℕ} {τ : Fin Q → ℝ} {aW aL aU l width : ℝ}
    {v₁ v₂ : Fin Q → ℝ} (haW : 0 ≤ aW) (haL : 0 ≤ aL) (haU : 0 ≤ aU)
    (hf : IsFixedSAAPrimalFeasible τ l width v₁ v₂) :
    0 ≤ fixedSAAPrimalObj aW aL aU width v₁ v₂ :=
  add_nonneg (add_nonneg (mul_nonneg haW hf.1.2)
    (mul_nonneg (div_nonneg haL (Nat.cast_nonneg Q)) (sum_nonneg fun q _ ↦ hf.2.1 q)))
    (mul_nonneg (div_nonneg haU (Nat.cast_nonneg Q)) (sum_nonneg fun q _ ↦ hf.2.2.1 q))

/-- Primal optimality for the single-customer fixed-width SAA LP. -/
@[expose] def IsFixedSAAPrimalOptimal {Q : ℕ} (τ : Fin Q → ℝ) (aW aL aU l width : ℝ)
    (v₁ v₂ : Fin Q → ℝ) : Prop :=
  IsFixedSAAPrimalFeasible τ l width v₁ v₂ ∧
    ∀ l' width' v₁' v₂', IsFixedSAAPrimalFeasible τ l' width' v₁' v₂' →
      fixedSAAPrimalObj aW aL aU width v₁ v₂ ≤ fixedSAAPrimalObj aW aL aU width' v₁' v₂'
/-- Definitional unfolding of `IsFixedSAAPrimalOptimal`. -/
lemma isFixedSAAPrimalOptimal_def {Q : ℕ} (τ : Fin Q → ℝ) (aW aL aU l width : ℝ)
    (v₁ v₂ : Fin Q → ℝ) : IsFixedSAAPrimalOptimal τ aW aL aU l width v₁ v₂ =
      (IsFixedSAAPrimalFeasible τ l width v₁ v₂ ∧ ∀ l' width' v₁' v₂',
        IsFixedSAAPrimalFeasible τ l' width' v₁' v₂' →
          fixedSAAPrimalObj aW aL aU width v₁ v₂ ≤ fixedSAAPrimalObj aW aL aU width' v₁' v₂') := rfl
/-- Characterization of `IsFixedSAAPrimalOptimal`. -/
@[simp, grind =] lemma isFixedSAAPrimalOptimal_iff {Q : ℕ} {τ : Fin Q → ℝ}
    {aW aL aU l width : ℝ} {v₁ v₂ : Fin Q → ℝ} : IsFixedSAAPrimalOptimal τ aW aL aU l width v₁ v₂ ↔
      IsFixedSAAPrimalFeasible τ l width v₁ v₂ ∧ ∀ l' width' v₁' v₂',
        IsFixedSAAPrimalFeasible τ l' width' v₁' v₂' →
          fixedSAAPrimalObj aW aL aU width v₁ v₂ ≤ fixedSAAPrimalObj aW aL aU width' v₁' v₂' := .rfl

/-- Exact equivalence between `IsFixedSAAPrimalOptimal` and `IsSAAPrimalOptimal` at `(ℓ, ℓ + w)`. -/
theorem isFixedSAAPrimalOptimal_iff_isSAAPrimalOptimal {Q : ℕ} {τ : Fin Q → ℝ}
    {w : TimeWindowWeights} {aW aL aU : ℝ} (hW : w.aW = aW) (hL : w.aL = aL) (hU : w.aU = aU)
    {l width : ℝ} {v₁ v₂ : Fin Q → ℝ} :
    IsFixedSAAPrimalOptimal τ aW aL aU l width v₁ v₂ ↔
      IsSAAPrimalOptimal τ w l (l + width) v₁ v₂ := by
  rw [isFixedSAAPrimalOptimal_iff, isSAAPrimalOptimal_iff,
    isFixedSAAPrimalFeasible_iff_isSAAPrimalFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h l' u' v₁' v₂' hf' ↦ ?_, fun h l' width' v₁' v₂' hf' ↦ ?_⟩
  · have h' := h l' (u' - l') v₁' v₂' (isFixedSAAPrimalFeasible_iff_isSAAPrimalFeasible.mpr
      (by simpa [add_sub_cancel] using hf'))
    rwa [fixedSAAPrimalObj_eq_saaPrimalObj hW hL hU l width,
      fixedSAAPrimalObj_eq_saaPrimalObj hW hL hU l' (u' - l'), add_sub_cancel] at h'
  · have h' := h l' (l' + width') v₁' v₂' (isFixedSAAPrimalFeasible_iff_isSAAPrimalFeasible.mp hf')
    rwa [← fixedSAAPrimalObj_eq_saaPrimalObj hW hL hU l width,
      ← fixedSAAPrimalObj_eq_saaPrimalObj hW hL hU l' width'] at h'

/-- Equivalence of the fixed-width SAA LP minimum and the `fixedWidthSAACost` minimum. -/
theorem saaPrimal_equiv_fixedWidthSAACost {Q : ℕ} (τ : Fin Q → ℝ) (w : TimeWindowWeights) :
    sInf {z | ∃ l width v₁ v₂, IsFixedSAAPrimalFeasible τ l width v₁ v₂ ∧
        z = fixedSAAPrimalObj w.aW w.aL w.aU width v₁ v₂} =
      sInf {z | ∃ l width, IsFixedWindowFeasible l width ∧
        z = fixedWidthSAACost τ w.aW w.aL w.aU l width} := by
  have h1 : {z | ∃ l width v₁ v₂, IsFixedSAAPrimalFeasible τ l width v₁ v₂ ∧
        z = fixedSAAPrimalObj w.aW w.aL w.aU width v₁ v₂} =
      {z | ∃ l u v₁ v₂, IsSAAPrimalFeasible τ l u v₁ v₂ ∧ z = saaPrimalObj w l u v₁ v₂} := by
    ext z; constructor
    · rintro ⟨l, width, v₁, v₂, hf, rfl⟩
      exact ⟨l, l + width, v₁, v₂, isFixedSAAPrimalFeasible_iff_isSAAPrimalFeasible.mp hf,
        fixedSAAPrimalObj_eq_saaPrimalObj rfl rfl rfl l width v₁ v₂⟩
    · rintro ⟨l, u, v₁, v₂, hf, rfl⟩
      refine ⟨l, u - l, v₁, v₂, isFixedSAAPrimalFeasible_iff_isSAAPrimalFeasible.mpr
        (by simpa [add_sub_cancel] using hf), ?_⟩
      rw [fixedSAAPrimalObj_eq_saaPrimalObj rfl rfl rfl, add_sub_cancel]
  have h2 : {z | ∃ l width, IsFixedWindowFeasible l width ∧
        z = fixedWidthSAACost τ w.aW w.aL w.aU l width} =
      {z | ∃ l u, IsWindowFeasible l u ∧ z = saaWindowCost τ w l u} := by
    ext z; constructor
    · rintro ⟨l, width, hf, rfl⟩
      exact ⟨l, l + width, isFixedWindowFeasible_iff_isWindowFeasible.mp hf,
        fixedWidthSAACost_eq_saaWindowCost τ rfl rfl rfl l width⟩
    · rintro ⟨l, u, hf, rfl⟩
      refine ⟨l, u - l, isFixedWindowFeasible_iff_isWindowFeasible.mpr
        (by simpa [add_sub_cancel] using hf), ?_⟩
      rw [fixedWidthSAACost_eq_saaWindowCost τ rfl rfl rfl, add_sub_cancel]
  rw [h1, h2, saaPrimal_equiv_saaWindowCost]

/-- Closed-form primal optimality for the fixed-width SAA LP on sorted arrival times. -/
theorem isFixedSAAPrimalOptimal_saaOpt {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) {τ : Fin Q → ℝ} (hmono : Monotone τ)
    (hnonneg : 0 ≤ τ (critIdx1 Q w hQ hw)) :
    IsFixedSAAPrimalOptimal τ w.aW w.aL w.aU (saaOptLower Q w hQ hw τ)
      (saaOptUpper Q w hQ hw τ - saaOptLower Q w hQ hw τ)
      (saaOptV1 Q w hQ hw τ) (saaOptV2 Q w hQ hw τ) := by
  rw [isFixedSAAPrimalOptimal_iff_isSAAPrimalOptimal rfl rfl rfl, add_sub_cancel]
  exact isSAAPrimalOptimal_saaOpt hQ hw hmono hnonneg

/-- Closed-form primal optimality for the fixed-width SAA LP on unsorted arrival times via
`Tuple.sort`, with optimal width `τ_raw (Λ P₂) - τ_raw (Λ P₁) ≥ 0`. -/
theorem isFixedSAAPrimalOptimal_saaOpt_unsorted {Q : ℕ} (hQ : 0 < Q) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) (τ_raw : Fin Q → ℝ)
    (hnonneg : 0 ≤ τ_raw (Tuple.sort τ_raw (critIdx1 Q w hQ hw))) :
    let Λ := Tuple.sort τ_raw
    0 ≤ τ_raw (Λ (critIdx2 Q w hQ hw)) - τ_raw (Λ (critIdx1 Q w hQ hw)) ∧
    IsFixedSAAPrimalOptimal τ_raw w.aW w.aL w.aU (τ_raw (Λ (critIdx1 Q w hQ hw)))
      (τ_raw (Λ (critIdx2 Q w hQ hw)) - τ_raw (Λ (critIdx1 Q w hQ hw)))
      (fun q ↦ saaOptV1 Q w hQ hw (τ_raw ∘ Λ) (Λ⁻¹ q))
      (fun q ↦ saaOptV2 Q w hQ hw (τ_raw ∘ Λ) (Λ⁻¹ q)) := by
  intro Λ
  refine ⟨sub_nonneg.mpr (Tuple.monotone_sort τ_raw (critIdx1_le_critIdx2 Q w hQ hw)), ?_⟩
  rw [isFixedSAAPrimalOptimal_iff_isSAAPrimalOptimal rfl rfl rfl, add_sub_cancel]
  exact isSAAPrimalOptimal_saaOpt_unsorted hQ hw τ_raw hnonneg

end FixedWidthSAA

/-! ### Section 3: Coupled Multi-Customer Fixed-Width SM, Duality, and Benders Cuts -/

section MultiCustomerFixedSM

/-- Primal feasibility of `(ℓ, w, v₁, v₂)` for the coupled multi-customer fixed-width SAA LP. -/
@[expose] def IsFixedMultiSAAPrimalFeasible {K : Type*} {Q : ℕ} (τ : K → Fin Q → ℝ) (l : K → ℝ)
    (width : ℝ) (v₁ v₂ : K → Fin Q → ℝ) : Prop :=
  0 ≤ width ∧ (∀ k, 0 ≤ l k) ∧ (∀ k q, 0 ≤ v₁ k q) ∧ (∀ k q, 0 ≤ v₂ k q) ∧
    (∀ k q, l k - τ k q ≤ v₁ k q) ∧ (∀ k q, τ k q - (l k + width) ≤ v₂ k q)
/-- Definitional unfolding of `IsFixedMultiSAAPrimalFeasible`. -/
lemma isFixedMultiSAAPrimalFeasible_def {K : Type*} {Q : ℕ} (τ : K → Fin Q → ℝ) (l : K → ℝ)
    (width : ℝ) (v₁ v₂ : K → Fin Q → ℝ) : IsFixedMultiSAAPrimalFeasible τ l width v₁ v₂ =
      (0 ≤ width ∧ (∀ k, 0 ≤ l k) ∧ (∀ k q, 0 ≤ v₁ k q) ∧ (∀ k q, 0 ≤ v₂ k q) ∧
      (∀ k q, l k - τ k q ≤ v₁ k q) ∧ (∀ k q, τ k q - (l k + width) ≤ v₂ k q)) := rfl
/-- Characterization of `IsFixedMultiSAAPrimalFeasible`. -/
@[simp, grind =] lemma isFixedMultiSAAPrimalFeasible_iff {K : Type*} {Q : ℕ}
    {τ : K → Fin Q → ℝ} {l : K → ℝ} {width : ℝ} {v₁ v₂ : K → Fin Q → ℝ} :
    IsFixedMultiSAAPrimalFeasible τ l width v₁ v₂ ↔ 0 ≤ width ∧ (∀ k, 0 ≤ l k) ∧
      (∀ k q, 0 ≤ v₁ k q) ∧ (∀ k q, 0 ≤ v₂ k q) ∧
      (∀ k q, l k - τ k q ≤ v₁ k q) ∧ (∀ k q, τ k q - (l k + width) ≤ v₂ k q) := .rfl

/-- Hinge-metric feasible lift for `IsFixedMultiSAAPrimalFeasible`. -/
theorem isFixedMultiSAAPrimalFeasible_hinge {K : Type*} {Q : ℕ} (τ : K → Fin Q → ℝ)
    {l : K → ℝ} {width : ℝ} (hw : 0 ≤ width) (hl : ∀ k, 0 ≤ l k) :
    IsFixedMultiSAAPrimalFeasible τ l width (fun k q ↦ earliness (τ k q) (l k))
      (fun k q ↦ tardiness (τ k q) (l k + width)) :=
  ⟨hw, hl, fun _ _ ↦ earliness_nonneg _ _, fun _ _ ↦ tardiness_nonneg _ _,
    fun _ _ ↦ le_max_left _ _, fun _ _ ↦ le_max_left _ _⟩

/-- Objective of the coupled multi-customer fixed-width SAA LP. -/
@[expose] noncomputable def fixedMultiSAAPrimalObj {K : Type*} [Fintype K] {Q : ℕ} (aW : ℝ)
    (aL aU : K → ℝ) (width : ℝ) (v₁ v₂ : K → Fin Q → ℝ) : ℝ :=
  ∑ k : K, fixedSAAPrimalObj aW (aL k) (aU k) width (v₁ k) (v₂ k)
/-- Definitional unfolding of `fixedMultiSAAPrimalObj`. -/
lemma fixedMultiSAAPrimalObj_def {K : Type*} [Fintype K] {Q : ℕ} (aW : ℝ) (aL aU : K → ℝ)
    (width : ℝ) (v₁ v₂ : K → Fin Q → ℝ) : fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ =
      ∑ k : K, fixedSAAPrimalObj aW (aL k) (aU k) width (v₁ k) (v₂ k) := rfl

/-- Nonnegativity of `fixedMultiSAAPrimalObj`. -/
theorem fixedMultiSAAPrimalObj_nonneg {K : Type*} [Fintype K] {Q : ℕ} {τ : K → Fin Q → ℝ}
    {aW : ℝ} {aL aU l : K → ℝ} {width : ℝ} {v₁ v₂ : K → Fin Q → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k)
    (hf : IsFixedMultiSAAPrimalFeasible τ l width v₁ v₂) :
    0 ≤ fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ :=
  sum_nonneg fun k _ ↦ fixedSAAPrimalObj_nonneg haW (haL k) (haU k)
    ⟨⟨hf.2.1 k, hf.1⟩, hf.2.2.1 k, hf.2.2.2.1 k, hf.2.2.2.2.1 k, hf.2.2.2.2.2 k⟩

/-- Dual feasibility for the coupled multi-customer fixed-width SAA LP. -/
@[expose] def IsFixedSMDualFeasible (K : Type*) [Fintype K] (Q : ℕ) (aW : ℝ) (aL aU : K → ℝ)
    (ρ₁ ρ₂ : K → Fin Q → ℝ) : Prop :=
  (∑ k : K, ∑ q : Fin Q, ρ₂ k q ≤ (Fintype.card K : ℝ) * aW) ∧
    (∀ k : K, ∑ q : Fin Q, ρ₂ k q ≤ ∑ q : Fin Q, ρ₁ k q) ∧
    (∀ k q, 0 ≤ ρ₁ k q ∧ ρ₁ k q ≤ aL k / (Q : ℝ)) ∧
    (∀ k q, 0 ≤ ρ₂ k q ∧ ρ₂ k q ≤ aU k / (Q : ℝ))
/-- Definitional unfolding of `IsFixedSMDualFeasible`. -/
lemma isFixedSMDualFeasible_def (K : Type*) [Fintype K] (Q : ℕ) (aW : ℝ) (aL aU : K → ℝ)
    (ρ₁ ρ₂ : K → Fin Q → ℝ) : IsFixedSMDualFeasible K Q aW aL aU ρ₁ ρ₂ =
      ((∑ k : K, ∑ q : Fin Q, ρ₂ k q ≤ (Fintype.card K : ℝ) * aW) ∧
        (∀ k : K, ∑ q : Fin Q, ρ₂ k q ≤ ∑ q : Fin Q, ρ₁ k q) ∧
        (∀ k q, 0 ≤ ρ₁ k q ∧ ρ₁ k q ≤ aL k / (Q : ℝ)) ∧
        (∀ k q, 0 ≤ ρ₂ k q ∧ ρ₂ k q ≤ aU k / (Q : ℝ))) := rfl
/-- Characterization of `IsFixedSMDualFeasible`. -/
@[simp, grind =] lemma isFixedSMDualFeasible_iff {K : Type*} [Fintype K] {Q : ℕ} {aW : ℝ}
    {aL aU : K → ℝ} {ρ₁ ρ₂ : K → Fin Q → ℝ} : IsFixedSMDualFeasible K Q aW aL aU ρ₁ ρ₂ ↔
      (∑ k : K, ∑ q : Fin Q, ρ₂ k q ≤ (Fintype.card K : ℝ) * aW) ∧
        (∀ k : K, ∑ q : Fin Q, ρ₂ k q ≤ ∑ q : Fin Q, ρ₁ k q) ∧
        (∀ k q, 0 ≤ ρ₁ k q ∧ ρ₁ k q ≤ aL k / (Q : ℝ)) ∧
        (∀ k q, 0 ≤ ρ₂ k q ∧ ρ₂ k q ≤ aU k / (Q : ℝ)) := .rfl

/-- Dual objective function for the coupled multi-customer fixed-width SAA LP. -/
@[expose] noncomputable def fixedSMDualObj {K : Type*} [Fintype K] {Q : ℕ}
    (τ ρ₁ ρ₂ : K → Fin Q → ℝ) : ℝ :=
  ∑ k : K, ∑ q : Fin Q, τ k q * (ρ₂ k q - ρ₁ k q)
/-- Definitional unfolding of `fixedSMDualObj`. -/
lemma fixedSMDualObj_def {K : Type*} [Fintype K] {Q : ℕ} (τ ρ₁ ρ₂ : K → Fin Q → ℝ) :
    fixedSMDualObj τ ρ₁ ρ₂ = ∑ k : K, ∑ q : Fin Q, τ k q * (ρ₂ k q - ρ₁ k q) := rfl

private abbrev FixedMultiPrimalVar (K : Type*) (Q : ℕ) : Type _ :=
  Unit ⊕ (K ⊕ ((K × Fin Q) ⊕ (K × Fin Q)))
private abbrev FixedMultiConstraintIdx (K : Type*) (Q : ℕ) : Type _ :=
  (K × Fin Q) ⊕ (K × Fin Q)

private noncomputable def fixedMultiSMLP_A (K : Type*) (Q : ℕ) :
    Matrix (FixedMultiConstraintIdx K Q) (FixedMultiPrimalVar K Q) ℝ := by
  classical
  exact Matrix.of fun r j ↦ match r, j with
    | .inl (k, _), .inr (.inl k') => if k = k' then -1 else 0
    | .inl kq, .inr (.inr (.inl kq')) => if kq = kq' then 1 else 0
    | .inr _, .inl () => 1
    | .inr (k, _), .inr (.inl k') => if k = k' then 1 else 0
    | .inr kq, .inr (.inr (.inr kq')) => if kq = kq' then 1 else 0
    | _, _ => 0

private noncomputable def fixedMultiSMLP_b {K : Type*} {Q : ℕ} (τ : K → Fin Q → ℝ) :
    FixedMultiConstraintIdx K Q → ℝ
  | .inl (k, q) => -τ k q | .inr (k, q) => τ k q

private noncomputable def fixedMultiSMLP_c (K : Type*) [Fintype K] (Q : ℕ) (aW : ℝ)
    (aL aU : K → ℝ) : FixedMultiPrimalVar K Q → ℝ
  | .inl () => (Fintype.card K : ℝ) * aW | .inr (.inl _) => 0
  | .inr (.inr (.inl (k, _))) => aL k / (Q : ℝ) | .inr (.inr (.inr (k, _))) => aU k / (Q : ℝ)

private def packFixedMultiPrimal {K : Type*} {Q : ℕ} (l : K → ℝ) (width : ℝ)
    (v₁ v₂ : K → Fin Q → ℝ) : FixedMultiPrimalVar K Q → ℝ
  | .inl () => width | .inr (.inl k) => l k
  | .inr (.inr (.inl (k, q))) => v₁ k q | .inr (.inr (.inr (k, q))) => v₂ k q

private def packFixedMultiDual {K : Type*} {Q : ℕ} (ρ₁ ρ₂ : K → Fin Q → ℝ) :
    FixedMultiConstraintIdx K Q → ℝ
  | .inl (k, q) => ρ₁ k q | .inr (k, q) => ρ₂ k q

private lemma fixedMultiSMLP_c_dot {K : Type*} [Fintype K] {Q : ℕ} (aW : ℝ)
    (aL aU l : K → ℝ) (width : ℝ) (v₁ v₂ : K → Fin Q → ℝ) :
    fixedMultiSMLP_c K Q aW aL aU ⬝ᵥ packFixedMultiPrimal l width v₁ v₂ =
      fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ := by
  calc fixedMultiSMLP_c K Q aW aL aU ⬝ᵥ packFixedMultiPrimal l width v₁ v₂
    _ = ((Fintype.card K : ℝ) * aW) * width +
        (∑ k : K, ∑ q : Fin Q, (aL k / Q) * v₁ k q) +
        (∑ k : K, ∑ q : Fin Q, (aU k / Q) * v₂ k q) := by
      simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, fixedMultiSMLP_c,
        packFixedMultiPrimal, add_assoc]
    _ = fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ := by
      simp only [fixedMultiSAAPrimalObj_def, fixedSAAPrimalObj_def, sum_add_distrib,
        sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sum]; ring

private lemma fixedMultiSMLP_b_dot {K : Type*} [Fintype K] {Q : ℕ}
    (τ ρ₁ ρ₂ : K → Fin Q → ℝ) :
    fixedMultiSMLP_b τ ⬝ᵥ packFixedMultiDual ρ₁ ρ₂ = fixedSMDualObj τ ρ₁ ρ₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, fixedMultiSMLP_b,
    packFixedMultiDual, fixedSMDualObj_def, neg_mul, sum_neg_distrib]
  simp_rw [mul_sub, sum_sub_distrib]; ring

private lemma isIneqPrimalFeasible_packFixed_iff {K : Type*} [Fintype K] {Q : ℕ}
    {τ : K → Fin Q → ℝ} {l : K → ℝ} {width : ℝ} {v₁ v₂ : K → Fin Q → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible (fixedMultiSMLP_A K Q) (fixedMultiSMLP_b τ)
        (packFixedMultiPrimal l width v₁ v₂) ↔ IsFixedMultiSAAPrimalFeasible τ l width v₁ v₂ := by
  classical
  have h1 : ∀ k q, (fixedMultiSMLP_A K Q *ᵥ packFixedMultiPrimal l width v₁ v₂) (.inl (k, q)) =
      v₁ k q - l k := fun k q ↦ by
    simp [fixedMultiSMLP_A, packFixedMultiPrimal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      ite_mul, sub_eq_add_neg, add_comm]
  have h2 : ∀ k q, (fixedMultiSMLP_A K Q *ᵥ packFixedMultiPrimal l width v₁ v₂) (.inr (k, q)) =
      l k + width + v₂ k q := fun k q ↦ by
    simp [fixedMultiSMLP_A, packFixedMultiPrimal, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      ite_mul]; ring
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isFixedMultiSAAPrimalFeasible_iff]
  refine ⟨fun ⟨hb, hx0⟩ ↦ ⟨hx0 (.inl ()), fun k ↦ hx0 (.inr (.inl k)),
      fun k q ↦ hx0 (.inr (.inr (.inl (k, q)))), fun k q ↦ hx0 (.inr (.inr (.inr (k, q)))),
      fun k q ↦ by have := hb (.inl (k, q)); rw [h1 k q] at this
                   simp only [fixedMultiSMLP_b] at this; linarith,
      fun k q ↦ by have := hb (.inr (k, q)); rw [h2 k q] at this
                   simp only [fixedMultiSMLP_b] at this; linarith⟩,
    fun ⟨hw, hl, hv₁, hv₂, hc₁, hc₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro (⟨k, q⟩ | ⟨k, q⟩)
    · rw [h1 k q]; simp only [fixedMultiSMLP_b]; linarith [hc₁ k q]
    · rw [h2 k q]; simp only [fixedMultiSMLP_b]; linarith [hc₂ k q]
  · rintro (⟨⟩ | k | ⟨k, q⟩ | ⟨k, q⟩); exacts [hw, hl k, hv₁ k q, hv₂ k q]

private lemma isIneqDualFeasible_packFixed_iff {K : Type*} [Fintype K] {Q : ℕ}
    {aW : ℝ} {aL aU : K → ℝ} {ρ₁ ρ₂ : K → Fin Q → ℝ} :
    LinearProgramming.IsIneqDualFeasible (fixedMultiSMLP_A K Q) (fixedMultiSMLP_c K Q aW aL aU)
        (packFixedMultiDual ρ₁ ρ₂) ↔ IsFixedSMDualFeasible K Q aW aL aU ρ₁ ρ₂ := by
  classical
  have ht0 : ((fixedMultiSMLP_A K Q)ᵀ *ᵥ packFixedMultiDual ρ₁ ρ₂) (.inl ()) =
      ∑ k : K, ∑ q : Fin Q, ρ₂ k q := by
    simp [fixedMultiSMLP_A, packFixedMultiDual, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
  have ht1 : ∀ k, ((fixedMultiSMLP_A K Q)ᵀ *ᵥ packFixedMultiDual ρ₁ ρ₂) (.inr (.inl k)) =
      -(∑ q : Fin Q, ρ₁ k q) + ∑ q : Fin Q, ρ₂ k q := fun k ↦ by
    simp [fixedMultiSMLP_A, packFixedMultiDual, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, sum_neg_distrib, eq_comm]
  have ht2 : ∀ k q, ((fixedMultiSMLP_A K Q)ᵀ *ᵥ packFixedMultiDual ρ₁ ρ₂)
      (.inr (.inr (.inl (k, q)))) = ρ₁ k q := fun k q ↦ by
    simp [fixedMultiSMLP_A, packFixedMultiDual, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have ht3 : ∀ k q, ((fixedMultiSMLP_A K Q)ᵀ *ᵥ packFixedMultiDual ρ₁ ρ₂)
      (.inr (.inr (.inr (k, q)))) = ρ₂ k q := fun k q ↦ by
    simp [fixedMultiSMLP_A, packFixedMultiDual, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [LinearProgramming.isIneqDualFeasible_iff, isFixedSMDualFeasible_iff]
  refine ⟨fun ⟨hc, hy0⟩ ↦ ⟨by simpa [ht0, fixedMultiSMLP_c] using hc (.inl ()),
      fun k ↦ (by
        have := hc (.inr (.inl k)); rw [ht1 k] at this; simp [fixedMultiSMLP_c] at this; linarith),
      fun k q ↦ ⟨hy0 (.inl (k, q)),
        (by simpa [ht2 k q, fixedMultiSMLP_c] using hc (.inr (.inr (.inl (k, q)))))⟩,
      fun k q ↦ ⟨hy0 (.inr (k, q)),
        (by simpa [ht3 k q, fixedMultiSMLP_c] using hc (.inr (.inr (.inr (k, q)))))⟩⟩,
    fun ⟨hs0, hsk, hr1, hr2⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro (⟨⟩ | k | ⟨k, q⟩ | ⟨k, q⟩)
    · simpa [ht0, fixedMultiSMLP_c] using hs0
    · rw [ht1 k]; simp [fixedMultiSMLP_c]; linarith [hsk k]
    · simpa [ht2 k q, fixedMultiSMLP_c] using (hr1 k q).2
    · simpa [ht3 k q, fixedMultiSMLP_c] using (hr2 k q).2
  · rintro (⟨k, q⟩ | ⟨k, q⟩); exacts [(hr1 k q).1, (hr2 k q).1]

/-- Weak duality for the coupled multi-customer fixed-width SAA LP. -/
theorem fixedSMDual_le_fixedMultiSAAPrimal {K : Type*} [Fintype K] {Q : ℕ}
    {τ : K → Fin Q → ℝ} {aW : ℝ} {aL aU l : K → ℝ} {width : ℝ}
    {v₁ v₂ ρ₁ ρ₂ : K → Fin Q → ℝ} (hp : IsFixedMultiSAAPrimalFeasible τ l width v₁ v₂)
    (hd : IsFixedSMDualFeasible K Q aW aL aU ρ₁ ρ₂) :
    fixedSMDualObj τ ρ₁ ρ₂ ≤ fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ := by
  simpa [fixedMultiSMLP_b_dot, fixedMultiSMLP_c_dot] using
    LinearProgramming.ineq_weak_duality (isIneqPrimalFeasible_packFixed_iff.mpr hp)
      (isIneqDualFeasible_packFixed_iff.mpr hd)

/-- Strong LP duality attainment for the coupled multi-customer fixed-width SAA LP. -/
theorem exists_isFixedMultiSAAPrimal_and_isFixedSMDual_eq {K : Type*} [Fintype K] {Q : ℕ}
    (τ : K → Fin Q → ℝ) {aW : ℝ} {aL aU : K → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k) :
    ∃ l width v₁ v₂ ρ₁ ρ₂, IsFixedMultiSAAPrimalFeasible τ l width v₁ v₂ ∧
      IsFixedSMDualFeasible K Q aW aL aU ρ₁ ρ₂ ∧
      fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ = fixedSMDualObj τ ρ₁ ρ₂ ∧
      (∀ l' width' v₁' v₂', IsFixedMultiSAAPrimalFeasible τ l' width' v₁' v₂' →
        fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ ≤
          fixedMultiSAAPrimalObj aW aL aU width' v₁' v₂') := by
  have hpx : ∀ x : FixedMultiPrimalVar K Q → ℝ, x = packFixedMultiPrimal
      (fun k ↦ x (.inr (.inl k))) (x (.inl ())) (fun k q ↦ x (.inr (.inr (.inl (k, q)))))
      (fun k q ↦ x (.inr (.inr (.inr (k, q))))) := fun x ↦ by ext (⟨⟩ | k | ⟨k, q⟩ | ⟨k, q⟩) <;> rfl
  have hdy : ∀ y : FixedMultiConstraintIdx K Q → ℝ, y = packFixedMultiDual
      (fun k q ↦ y (.inl (k, q))) (fun k q ↦ y (.inr (k, q))) := fun y ↦ by
    ext (⟨k, q⟩ | ⟨k, q⟩) <;> rfl
  have hfeas : ∃ x, LinearProgramming.IsIneqPrimalFeasible (fixedMultiSMLP_A K Q)
      (fixedMultiSMLP_b τ) x :=
    ⟨_, isIneqPrimalFeasible_packFixed_iff.mpr
      (isFixedMultiSAAPrimalFeasible_hinge τ le_rfl fun _ ↦ le_rfl)⟩
  have hbdd : BddBelow ((fixedMultiSMLP_c K Q aW aL aU ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible (fixedMultiSMLP_A K Q)
        (fixedMultiSMLP_b τ) x}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    rw [hpx x] at hx ⊢; dsimp only; rw [fixedMultiSMLP_c_dot]
    exact fixedMultiSAAPrimalObj_nonneg haW haL haU (isIneqPrimalFeasible_packFixed_iff.mp hx)
  obtain ⟨x, y, hx_opt, hy_opt, heq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd
  refine ⟨fun k ↦ x (.inr (.inl k)), x (.inl ()), fun k q ↦ x (.inr (.inr (.inl (k, q)))),
    fun k q ↦ x (.inr (.inr (.inr (k, q)))), fun k q ↦ y (.inl (k, q)),
    fun k q ↦ y (.inr (k, q)), ?_, ?_, ?_, fun l' width' v₁' v₂' hf' ↦ ?_⟩
  · rw [← isIneqPrimalFeasible_packFixed_iff, ← hpx x]; exact hx_opt.isIneqPrimalFeasible
  · rw [← isIneqDualFeasible_packFixed_iff, ← hdy y]; exact hy_opt.isIneqDualFeasible
  · have h1 : fixedMultiSMLP_c K Q aW aL aU ⬝ᵥ x = fixedMultiSAAPrimalObj aW aL aU (x (.inl ()))
        (fun k q ↦ x (.inr (.inr (.inl (k, q))))) (fun k q ↦ x (.inr (.inr (.inr (k, q))))) := by
      rw [hpx x]; exact fixedMultiSMLP_c_dot _ _ _ _ _ _ _
    have h2 : fixedMultiSMLP_b τ ⬝ᵥ y =
        fixedSMDualObj τ (fun k q ↦ y (.inl (k, q))) (fun k q ↦ y (.inr (k, q))) := by
      rw [hdy y]; exact fixedMultiSMLP_b_dot _ _ _
    linarith
  · have hle := hx_opt.le_dotProduct (isIneqPrimalFeasible_packFixed_iff.mpr hf')
    rw [fixedMultiSMLP_c_dot] at hle; rwa [hpx x, fixedMultiSMLP_c_dot] at hle

/-- Optimal second-stage value of the coupled multi-customer fixed-width SAA subproblem at `y`. -/
@[expose] noncomputable def fixedSMSubproblemOpt {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (aW : ℝ) (aL aU : K → ℝ) (y : K → A → ℝ) : ℝ :=
  sInf {z | ∃ l width v₁ v₂,
    IsFixedMultiSAAPrimalFeasible (fun k q ↦ arrivalTimeVec (y k) (t q)) l width v₁ v₂ ∧
      z = fixedMultiSAAPrimalObj aW aL aU width v₁ v₂}
/-- Definitional unfolding of `fixedSMSubproblemOpt`. -/
lemma fixedSMSubproblemOpt_def {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (aW : ℝ) (aL aU : K → ℝ) (y : K → A → ℝ) :
    fixedSMSubproblemOpt t aW aL aU y = sInf {z | ∃ l width v₁ v₂,
      IsFixedMultiSAAPrimalFeasible (fun k q ↦ arrivalTimeVec (y k) (t q)) l width v₁ v₂ ∧
        z = fixedMultiSAAPrimalObj aW aL aU width v₁ v₂} := rfl

/-- Nonnegativity of `fixedSMSubproblemOpt`. -/
theorem fixedSMSubproblemOpt_nonneg {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) {aW : ℝ} {aL aU : K → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k) (y : K → A → ℝ) :
    0 ≤ fixedSMSubproblemOpt t aW aL aU y :=
  le_csInf ⟨_, 0, 0, _, _, isFixedMultiSAAPrimalFeasible_hinge _ le_rfl fun _ ↦ le_rfl, rfl⟩
    fun _ ⟨_, _, _, _, hf, h⟩ ↦ h ▸ fixedMultiSAAPrimalObj_nonneg haW haL haU hf

/-- Attainment of `fixedSMSubproblemOpt` by an optimal primal tuple `(ℓ, w, v₁, v₂)`. -/
theorem fixedSMSubproblemOpt_attained {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) {aW : ℝ} {aL aU : K → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k) (y : K → A → ℝ) :
    ∃ l width v₁ v₂,
      IsFixedMultiSAAPrimalFeasible (fun k q ↦ arrivalTimeVec (y k) (t q)) l width v₁ v₂ ∧
        fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ = fixedSMSubproblemOpt t aW aL aU y := by
  obtain ⟨l, width, v₁, v₂, _, _, hp, _, _, hopt⟩ :=
    exists_isFixedMultiSAAPrimal_and_isFixedSMDual_eq (fun k q ↦ arrivalTimeVec (y k) (t q))
      haW haL haU
  exact ⟨l, width, v₁, v₂, hp, (show IsLeast {z | ∃ l' width' v₁' v₂',
      IsFixedMultiSAAPrimalFeasible (fun k q ↦ arrivalTimeVec (y k) (t q)) l' width' v₁' v₂' ∧
        z = fixedMultiSAAPrimalObj aW aL aU width' v₁' v₂'}
      (fixedMultiSAAPrimalObj aW aL aU width v₁ v₂) from
    ⟨⟨l, width, v₁, v₂, hp, rfl⟩,
      by rintro _ ⟨_, _, _, _, hf', rfl⟩; exact hopt _ _ _ _ hf'⟩).csInf_eq.symm⟩

private lemma fixedSMSubproblemOpt_le_primalObj {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    {t : Fin Q → A → ℝ} {aW : ℝ} {aL aU : K → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k)
    {y : K → A → ℝ} {l : K → ℝ} {width : ℝ} {v₁ v₂ : K → Fin Q → ℝ}
    (hf : IsFixedMultiSAAPrimalFeasible (fun k q ↦ arrivalTimeVec (y k) (t q)) l width v₁ v₂) :
    fixedSMSubproblemOpt t aW aL aU y ≤ fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, hk, h⟩ ↦ h ▸ fixedMultiSAAPrimalObj_nonneg haW haL haU hk⟩
    ⟨l, width, v₁, v₂, hf, rfl⟩

/-- Convexity of `fixedSMSubproblemOpt t aW aL aU` on the entire space `K → A → ℝ`. -/
theorem convexOn_fixedSMSubproblemOpt {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) {aW : ℝ} {aL aU : K → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k) :
    ConvexOn ℝ Set.univ (fixedSMSubproblemOpt t aW aL aU) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨l₁, w₁, v₁₁, v₂₁, hf₁, heq₁⟩ := fixedSMSubproblemOpt_attained t haW haL haU y₁
  obtain ⟨l₂, w₂, v₁₂, v₂₂, hf₂, heq₂⟩ := fixedSMSubproblemOpt_attained t haW haL haU y₂
  have hlin : ∀ k q, arrivalTimeVec ((a • y₁ + b • y₂) k) (t q) =
      a * arrivalTimeVec (y₁ k) (t q) + b * arrivalTimeVec (y₂ k) (t q) := fun k q ↦ by
    simp only [arrivalTimeVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, ← mul_sum]
  have hf_comb : IsFixedMultiSAAPrimalFeasible
      (fun k q ↦ arrivalTimeVec ((a • y₁ + b • y₂) k) (t q)) (fun k ↦ a * l₁ k + b * l₂ k)
      (a * w₁ + b * w₂) (fun k q ↦ a * v₁₁ k q + b * v₁₂ k q)
      (fun k q ↦ a * v₂₁ k q + b * v₂₂ k q) := by
    refine ⟨add_nonneg (mul_nonneg ha hf₁.1) (mul_nonneg hb hf₂.1),
      fun k ↦ add_nonneg (mul_nonneg ha (hf₁.2.1 k)) (mul_nonneg hb (hf₂.2.1 k)),
      fun k q ↦ add_nonneg (mul_nonneg ha (hf₁.2.2.1 k q)) (mul_nonneg hb (hf₂.2.2.1 k q)),
      fun k q ↦ add_nonneg (mul_nonneg ha (hf₁.2.2.2.1 k q)) (mul_nonneg hb (hf₂.2.2.2.1 k q)),
      fun k q ↦ ?_, fun k q ↦ ?_⟩ <;> dsimp only <;> rw [hlin k q]
    · linarith [mul_le_mul_of_nonneg_left (hf₁.2.2.2.2.1 k q) ha,
        mul_le_mul_of_nonneg_left (hf₂.2.2.2.2.1 k q) hb]
    · linarith [mul_le_mul_of_nonneg_left (hf₁.2.2.2.2.2 k q) ha,
        mul_le_mul_of_nonneg_left (hf₂.2.2.2.2.2 k q) hb]
  have hle := fixedSMSubproblemOpt_le_primalObj haW haL haU hf_comb
  have hobj : fixedMultiSAAPrimalObj aW aL aU (a * w₁ + b * w₂)
      (fun k q ↦ a * v₁₁ k q + b * v₁₂ k q) (fun k q ↦ a * v₂₁ k q + b * v₂₂ k q) =
      a * fixedMultiSAAPrimalObj aW aL aU w₁ v₁₁ v₂₁ +
        b * fixedMultiSAAPrimalObj aW aL aU w₂ v₁₂ v₂₂ := by
    simp only [fixedMultiSAAPrimalObj_def, fixedSAAPrimalObj_def]
    calc ∑ k : K, (aW * (a * w₁ + b * w₂) + aL k / Q * ∑ q, (a * v₁₁ k q + b * v₁₂ k q) +
          aU k / Q * ∑ q, (a * v₂₁ k q + b * v₂₂ k q))
      _ = ∑ k : K, (a * (aW * w₁ + aL k / Q * ∑ q, v₁₁ k q + aU k / Q * ∑ q, v₂₁ k q) +
            b * (aW * w₂ + aL k / Q * ∑ q, v₁₂ k q + aU k / Q * ∑ q, v₂₂ k q)) :=
          sum_congr rfl fun k _ ↦ by simp only [sum_add_distrib, ← mul_sum]; ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [hobj, heq₁, heq₂] at hle; simpa [smul_eq_mul] using hle

/-- Explicit Benders subgradient vector associated with dual multipliers `(ρ₁, ρ₂)`. -/
@[expose] def fixedBendersSubgrad {K A : Type*} {Q : ℕ} (t : Fin Q → A → ℝ)
    (ρ₁ ρ₂ : K → Fin Q → ℝ) (k : K) (a : A) : ℝ :=
  ∑ q : Fin Q, t q a * (ρ₂ k q - ρ₁ k q)
/-- Definitional unfolding of `fixedBendersSubgrad`. -/
lemma fixedBendersSubgrad_def {K A : Type*} {Q : ℕ} (t : Fin Q → A → ℝ)
    (ρ₁ ρ₂ : K → Fin Q → ℝ) (k : K) (a : A) :
    fixedBendersSubgrad t ρ₁ ρ₂ k a = ∑ q : Fin Q, t q a * (ρ₂ k q - ρ₁ k q) := rfl

private lemma sum_fixedBendersSubgrad_dotProduct {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) (ρ₁ ρ₂ : K → Fin Q → ℝ) (y : K → A → ℝ) :
    ∑ k : K, fixedBendersSubgrad t ρ₁ ρ₂ k ⬝ᵥ y k =
      fixedSMDualObj (fun k q ↦ arrivalTimeVec (y k) (t q)) ρ₁ ρ₂ := by
  simp only [dotProduct, fixedBendersSubgrad_def, fixedSMDualObj_def, arrivalTimeVec_def, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Weak-duality Benders lower bound for any dual feasible multipliers `(ρ₁, ρ₂)`. -/
theorem fixedSMDualObj_le_fixedSMSubproblemOpt {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) {aW : ℝ} {aL aU : K → ℝ} {ρ₁ ρ₂ : K → Fin Q → ℝ}
    (hd : IsFixedSMDualFeasible K Q aW aL aU ρ₁ ρ₂) (y : K → A → ℝ) :
    fixedSMDualObj (fun k q ↦ arrivalTimeVec (y k) (t q)) ρ₁ ρ₂ ≤
      fixedSMSubproblemOpt t aW aL aU y :=
  le_csInf ⟨_, 0, 0, _, _, isFixedMultiSAAPrimalFeasible_hinge _ le_rfl fun _ ↦ le_rfl, rfl⟩
    fun _ ⟨_, _, _, _, hp, h⟩ ↦ h ▸ fixedSMDual_le_fixedMultiSAAPrimal hp hd

/-- Strong-duality generalized Benders cut existence at any routing vector `y_hat`. -/
theorem exists_fixedBendersCut {K A : Type*} [Fintype K] [Fintype A] {Q : ℕ}
    (t : Fin Q → A → ℝ) {aW : ℝ} {aL aU : K → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k) (y_hat : K → A → ℝ) :
    ∃ ρ₁ ρ₂, IsFixedSMDualFeasible K Q aW aL aU ρ₁ ρ₂ ∧
      fixedSMDualObj (fun k q ↦ arrivalTimeVec (y_hat k) (t q)) ρ₁ ρ₂ =
        fixedSMSubproblemOpt t aW aL aU y_hat ∧
      ∀ y, fixedSMSubproblemOpt t aW aL aU y_hat +
        ∑ k : K, fixedBendersSubgrad t ρ₁ ρ₂ k ⬝ᵥ (y k - y_hat k) ≤
          fixedSMSubproblemOpt t aW aL aU y := by
  obtain ⟨l, width, v₁, v₂, ρ₁, ρ₂, hp, hd, heq, hopt⟩ :=
    exists_isFixedMultiSAAPrimal_and_isFixedSMDual_eq
      (fun k q ↦ arrivalTimeVec (y_hat k) (t q)) haW haL haU
  have hsub : fixedSMDualObj (fun k q ↦ arrivalTimeVec (y_hat k) (t q)) ρ₁ ρ₂ =
      fixedSMSubproblemOpt t aW aL aU y_hat := by
    rw [fixedSMSubproblemOpt_def, (show IsLeast {z | ∃ l' width' v₁' v₂',
        IsFixedMultiSAAPrimalFeasible (fun k q ↦ arrivalTimeVec (y_hat k) (t q))
          l' width' v₁' v₂' ∧ z = fixedMultiSAAPrimalObj aW aL aU width' v₁' v₂'}
        (fixedMultiSAAPrimalObj aW aL aU width v₁ v₂) from
      ⟨⟨l, width, v₁, v₂, hp, rfl⟩,
        (by rintro _ ⟨_, _, _, _, hf', rfl⟩; exact hopt _ _ _ _ hf')⟩).csInf_eq, heq]
  refine ⟨ρ₁, ρ₂, hd, hsub, fun y ↦ ?_⟩
  have hlb := fixedSMDualObj_le_fixedSMSubproblemOpt t hd y
  rw [← sum_fixedBendersSubgrad_dotProduct t ρ₁ ρ₂ y] at hlb
  have hhat := sum_fixedBendersSubgrad_dotProduct t ρ₁ ρ₂ y_hat
  simp_rw [dotProduct_sub, sum_sub_distrib]; linarith

section IntegratedFixedSM
variable {V : Type*} [Fintype V] [DecidableEq V]
  (D : Digraph V) [DecidableRel D.Adj] (depot : V) {Q : ℕ}
  (t : Fin Q → NetworkArc D → ℝ) (TB : ℝ)

/-- Feasibility for the integrated fixed-width stochastic MILP `SM_fixed`. -/
@[expose] def IsFixedSMFeasible (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (l : Customer depot → ℝ) (width : ℝ) (v₁ v₂ : Customer depot → Fin Q → ℝ) : Prop :=
  IsRouteFlow D depot x y ∧ (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
    0 ≤ width ∧ ∀ k : Customer depot, 0 ≤ l k ∧ ∀ q : Fin Q,
      0 ≤ v₁ k q ∧ 0 ≤ v₂ k q ∧ l k - arrivalTimeVec (y k) (t q) ≤ v₁ k q ∧
        arrivalTimeVec (y k) (t q) - (l k + width) ≤ v₂ k q
/-- Definitional unfolding of `IsFixedSMFeasible`. -/
lemma isFixedSMFeasible_def (x : NetworkArc D → ℝ) (y : Customer depot → NetworkArc D → ℝ)
    (l : Customer depot → ℝ) (width : ℝ) (v₁ v₂ : Customer depot → Fin Q → ℝ) :
    IsFixedSMFeasible D depot t TB x y l width v₁ v₂ =
      (IsRouteFlow D depot x y ∧ (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
        0 ≤ width ∧ ∀ k : Customer depot, 0 ≤ l k ∧ ∀ q : Fin Q,
          0 ≤ v₁ k q ∧ 0 ≤ v₂ k q ∧ l k - arrivalTimeVec (y k) (t q) ≤ v₁ k q ∧
            arrivalTimeVec (y k) (t q) - (l k + width) ≤ v₂ k q) := rfl

private lemma isFixedSMFeasible_iff_multi {x : NetworkArc D → ℝ}
    {y : Customer depot → NetworkArc D → ℝ} {l : Customer depot → ℝ} {width : ℝ}
    {v₁ v₂ : Customer depot → Fin Q → ℝ} :
    IsFixedSMFeasible D depot t TB x y l width v₁ v₂ ↔
      IsRouteFlow D depot x y ∧ (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
        IsFixedMultiSAAPrimalFeasible (fun k q ↦ arrivalTimeVec (y k) (t q)) l width v₁ v₂ := by
  rw [isFixedSMFeasible_def, isFixedMultiSAAPrimalFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hw, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨hw, fun k ↦ (hk k).1, fun k q ↦ ((hk k).2 q).1, fun k q ↦ ((hk k).2 q).2.1,
      fun k q ↦ ((hk k).2 q).2.2.1, fun k q ↦ ((hk k).2 q).2.2.2⟩
  · exact ⟨h.1, fun k ↦ ⟨h.2.1 k, fun q ↦ ⟨h.2.2.1 k q, h.2.2.2.1 k q, h.2.2.2.2.1 k q,
      h.2.2.2.2.2 k q⟩⟩⟩

/-- Objective of the integrated fixed-width model `SM_fixed`. -/
@[expose] noncomputable def fixedSMObj (aW : ℝ) (aL aU : Customer depot → ℝ) (width : ℝ)
    (v₁ v₂ : Customer depot → Fin Q → ℝ) : ℝ := fixedMultiSAAPrimalObj aW aL aU width v₁ v₂
/-- Definitional unfolding of `fixedSMObj`. -/
lemma fixedSMObj_def (aW : ℝ) (aL aU : Customer depot → ℝ) (width : ℝ)
    (v₁ v₂ : Customer depot → Fin Q → ℝ) :
    fixedSMObj depot aW aL aU width v₁ v₂ = fixedMultiSAAPrimalObj aW aL aU width v₁ v₂ := rfl

/-- Optimality for the integrated fixed-width model `SM_fixed`. -/
@[expose] def IsFixedSMOptimal (aW : ℝ) (aL aU : Customer depot → ℝ) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (l : Customer depot → ℝ) (width : ℝ)
    (v₁ v₂ : Customer depot → Fin Q → ℝ) : Prop :=
  IsFixedSMFeasible D depot t TB x y l width v₁ v₂ ∧
    ∀ x' y' l' width' v₁' v₂', IsFixedSMFeasible D depot t TB x' y' l' width' v₁' v₂' →
      fixedSMObj depot aW aL aU width v₁ v₂ ≤ fixedSMObj depot aW aL aU width' v₁' v₂'
/-- Definitional unfolding of `IsFixedSMOptimal`. -/
lemma isFixedSMOptimal_def (aW : ℝ) (aL aU : Customer depot → ℝ) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (l : Customer depot → ℝ) (width : ℝ)
    (v₁ v₂ : Customer depot → Fin Q → ℝ) :
    IsFixedSMOptimal D depot t TB aW aL aU x y l width v₁ v₂ =
      (IsFixedSMFeasible D depot t TB x y l width v₁ v₂ ∧
        ∀ x' y' l' width' v₁' v₂', IsFixedSMFeasible D depot t TB x' y' l' width' v₁' v₂' →
          fixedSMObj depot aW aL aU width v₁ v₂ ≤ fixedSMObj depot aW aL aU width' v₁' v₂') := rfl

/-- Feasibility for the coupled fixed-width Benders master problem `MP(SM_fixed)`. -/
@[expose] def IsFixedMPSMFeasible (aW : ℝ) (aL aU : Customer depot → ℝ) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : ℝ) : Prop :=
  IsRouteFlow D depot x y ∧ (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
    fixedSMSubproblemOpt t aW aL aU y ≤ ω ∧ 0 ≤ ω
/-- Definitional unfolding of `IsFixedMPSMFeasible`. -/
lemma isFixedMPSMFeasible_def (aW : ℝ) (aL aU : Customer depot → ℝ) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : ℝ) :
    IsFixedMPSMFeasible D depot t TB aW aL aU x y ω =
      (IsRouteFlow D depot x y ∧ (1 / (Q : ℝ)) * ∑ q : Fin Q, arrivalTimeVec x (t q) ≤ TB ∧
        fixedSMSubproblemOpt t aW aL aU y ≤ ω ∧ 0 ≤ ω) := rfl

/-- Optimality for the coupled fixed-width Benders master problem `MP(SM_fixed)`. -/
@[expose] def IsFixedMPSMOptimal (aW : ℝ) (aL aU : Customer depot → ℝ) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : ℝ) : Prop :=
  IsFixedMPSMFeasible D depot t TB aW aL aU x y ω ∧
    ∀ x' y' ω', IsFixedMPSMFeasible D depot t TB aW aL aU x' y' ω' → ω ≤ ω'
/-- Definitional unfolding of `IsFixedMPSMOptimal`. -/
lemma isFixedMPSMOptimal_def (aW : ℝ) (aL aU : Customer depot → ℝ) (x : NetworkArc D → ℝ)
    (y : Customer depot → NetworkArc D → ℝ) (ω : ℝ) :
    IsFixedMPSMOptimal D depot t TB aW aL aU x y ω =
      (IsFixedMPSMFeasible D depot t TB aW aL aU x y ω ∧
        ∀ x' y' ω', IsFixedMPSMFeasible D depot t TB aW aL aU x' y' ω' → ω ≤ ω') := rfl

/-- Equivalence of optimal values between `SM_fixed` and `MP(SM_fixed)`. -/
theorem fixedSM_equiv_fixedMPSM {aW : ℝ} {aL aU : Customer depot → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k) :
    sInf {z | ∃ x y l width v₁ v₂,
        IsFixedSMFeasible D depot t TB x y l width v₁ v₂ ∧
          z = fixedSMObj depot aW aL aU width v₁ v₂} =
      sInf {z | ∃ x y ω, IsFixedMPSMFeasible D depot t TB aW aL aU x y ω ∧ z = ω} := by
  let S₁ := {z | ∃ x y l width v₁ v₂,
    IsFixedSMFeasible D depot t TB x y l width v₁ v₂ ∧ z = fixedSMObj depot aW aL aU width v₁ v₂}
  let S₂ := {z | ∃ x y ω, IsFixedMPSMFeasible D depot t TB aW aL aU x y ω ∧ z = ω}
  have hbdd₁ : BddBelow S₁ := ⟨0, by
    rintro _ ⟨_, _, _, _, _, _, hf, rfl⟩
    exact fixedMultiSAAPrimalObj_nonneg haW haL haU
      ((isFixedSMFeasible_iff_multi D depot t TB).mp hf).2.2⟩
  have hbdd₂ : BddBelow S₂ := ⟨0, by rintro _ ⟨_, _, _, hf, rfl⟩; exact hf.2.2.2⟩
  by_cases hne₂ : S₂.Nonempty
  · have hne₁ : S₁.Nonempty := by
      obtain ⟨_, x, y, ω, hf, rfl⟩ := hne₂
      obtain ⟨l, width, v₁, v₂, hfk, _⟩ := fixedSMSubproblemOpt_attained t haW haL haU y
      exact ⟨_, x, y, l, width, v₁, v₂,
        (isFixedSMFeasible_iff_multi D depot t TB).mpr ⟨hf.1, hf.2.1, hfk⟩, rfl⟩
    refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
    · rintro _ ⟨x, y, ω, hf, rfl⟩
      obtain ⟨l, width, v₁, v₂, hfk, heqk⟩ := fixedSMSubproblemOpt_attained t haW haL haU y
      exact (csInf_le hbdd₁ ⟨x, y, l, width, v₁, v₂,
        (isFixedSMFeasible_iff_multi D depot t TB).mpr ⟨hf.1, hf.2.1, hfk⟩, rfl⟩).trans
        (heqk.trans_le hf.2.2.1)
    · rintro _ ⟨x, y, l, width, v₁, v₂, hf, rfl⟩
      have hm := (isFixedSMFeasible_iff_multi D depot t TB).mp hf
      exact csInf_le hbdd₂ ⟨x, y, fixedSMObj depot aW aL aU width v₁ v₂,
        ⟨hm.1, hm.2.1, fixedSMSubproblemOpt_le_primalObj haW haL haU hm.2.2,
          fixedMultiSAAPrimalObj_nonneg haW haL haU hm.2.2⟩, rfl⟩
  · have hne₁ : ¬ S₁.Nonempty := by
      rintro ⟨_, x, y, l, width, v₁, v₂, hf, rfl⟩
      have hm := (isFixedSMFeasible_iff_multi D depot t TB).mp hf
      exact hne₂ ⟨_, x, y, fixedSMObj depot aW aL aU width v₁ v₂,
        ⟨hm.1, hm.2.1, fixedSMSubproblemOpt_le_primalObj haW haL haU hm.2.2,
          fixedMultiSAAPrimalObj_nonneg haW haL haU hm.2.2⟩, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne₁ hne₂
    change sInf S₁ = sInf S₂; rw [hne₁, hne₂]

/-- Every optimal solution of `SM_fixed` projects to an optimal solution of `MP(SM_fixed)`. -/
theorem isFixedMPSMOptimal_of_isFixedSMOptimal {aW : ℝ} {aL aU : Customer depot → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    {l : Customer depot → ℝ} {width : ℝ} {v₁ v₂ : Customer depot → Fin Q → ℝ}
    (hopt : IsFixedSMOptimal D depot t TB aW aL aU x y l width v₁ v₂) :
    IsFixedMPSMOptimal D depot t TB aW aL aU x y (fixedSMObj depot aW aL aU width v₁ v₂) := by
  have hm := (isFixedSMFeasible_iff_multi D depot t TB).mp hopt.1
  refine ⟨⟨hm.1, hm.2.1, fixedSMSubproblemOpt_le_primalObj haW haL haU hm.2.2,
      fixedMultiSAAPrimalObj_nonneg haW haL haU hm.2.2⟩, fun x' y' ω' hf' ↦ ?_⟩
  obtain ⟨l', width', v₁', v₂', hfk', heqk'⟩ := fixedSMSubproblemOpt_attained t haW haL haU y'
  exact (hopt.2 x' y' l' width' v₁' v₂'
    ((isFixedSMFeasible_iff_multi D depot t TB).mpr ⟨hf'.1, hf'.2.1, hfk'⟩)).trans
    (heqk'.trans_le hf'.2.2.1)

/-- Every optimal solution of `MP(SM_fixed)` lifts to an optimal solution of `SM_fixed`. -/
theorem isFixedSMOptimal_of_isFixedMPSMOptimal {aW : ℝ} {aL aU : Customer depot → ℝ}
    (haW : 0 ≤ aW) (haL : ∀ k, 0 ≤ aL k) (haU : ∀ k, 0 ≤ aU k)
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ω : ℝ}
    (hopt : IsFixedMPSMOptimal D depot t TB aW aL aU x y ω) :
    ∃ l width v₁ v₂, IsFixedSMOptimal D depot t TB aW aL aU x y l width v₁ v₂ ∧
      fixedSMObj depot aW aL aU width v₁ v₂ = ω := by
  obtain ⟨l, width, v₁, v₂, hfk, heqk⟩ := fixedSMSubproblemOpt_attained t haW haL haU y
  have hω_eq : fixedSMObj depot aW aL aU width v₁ v₂ = ω := le_antisymm (heqk.trans_le hopt.1.2.2.1)
    ((hopt.2 x y (fixedSMSubproblemOpt t aW aL aU y) ⟨hopt.1.1, hopt.1.2.1, le_rfl,
      fixedSMSubproblemOpt_nonneg t haW haL haU y⟩).trans_eq heqk.symm)
  refine ⟨l, width, v₁, v₂,
    ⟨(isFixedSMFeasible_iff_multi D depot t TB).mpr ⟨hopt.1.1, hopt.1.2.1, hfk⟩,
      fun x' y' l' width' v₁' v₂' hf' ↦ ?_⟩, hω_eq⟩
  have hm' := (isFixedSMFeasible_iff_multi D depot t TB).mp hf'
  rw [hω_eq]
  exact hopt.2 x' y' (fixedSMObj depot aW aL aU width' v₁' v₂')
    ⟨hm'.1, hm'.2.1, fixedSMSubproblemOpt_le_primalObj haW haL haU hm'.2.2,
      fixedMultiSAAPrimalObj_nonneg haW haL haU hm'.2.2⟩

/-- Valid generalized Benders cut on every feasible `MP(SM_fixed)` solution `(x, y, ω)`. -/
theorem fixedMPSM_bendersCut_valid {aW : ℝ} {aL aU : Customer depot → ℝ}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ} {ω : ℝ}
    (hf : IsFixedMPSMFeasible D depot t TB aW aL aU x y ω)
    {y_hat : Customer depot → NetworkArc D → ℝ} {ρ₁ ρ₂ : Customer depot → Fin Q → ℝ}
    (hd : IsFixedSMDualFeasible (Customer depot) Q aW aL aU ρ₁ ρ₂)
    (heq : fixedSMDualObj (fun k q ↦ arrivalTimeVec (y_hat k) (t q)) ρ₁ ρ₂ =
      fixedSMSubproblemOpt t aW aL aU y_hat) :
    fixedSMSubproblemOpt t aW aL aU y_hat +
      ∑ k : Customer depot, fixedBendersSubgrad t ρ₁ ρ₂ k ⬝ᵥ (y k - y_hat k) ≤ ω := by
  have hlb := fixedSMDualObj_le_fixedSMSubproblemOpt t hd y
  rw [← sum_fixedBendersSubgrad_dotProduct t ρ₁ ρ₂ y] at hlb
  have hhat := sum_fixedBendersSubgrad_dotProduct t ρ₁ ρ₂ y_hat
  simp_rw [dotProduct_sub, sum_sub_distrib]; linarith [hf.2.2.1]

end IntegratedFixedSM

end MultiCustomerFixedSM

/-! ### Section 4: Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Four-sample link travel times on `Fin 2` for the fixed-width `Q = 4` SAA witness. -/
@[expose] noncomputable def fixedTravelTimes : Fin 4 → Fin 2 → ℝ
  | 0 => ![5, 3] | 1 => ![1, 1] | 2 => ![4, 2] | 3 => ![1, 3]

/-- Concrete witness on `TauCeti.Probability.uniformMeasure 1 2` verifying `C¹` regularity,
feasibility, global optimality of `(6/5, 7/10)`, joint confidence `7/10`, and non-optimality of
`(0, 10)`. -/
theorem fixedWidth_uniformMeasure_witness :
    let P := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fixedWidthStochCost P id (1 / 10) (1 / 2) 1 p.1 p.2) ∧
    IsFixedWindowFeasible (6 / 5) (7 / 10) ∧
    (∀ l' width', fixedWidthStochCost P id (1 / 10) (1 / 2) 1 (6 / 5) (7 / 10) ≤
      fixedWidthStochCost P id (1 / 10) (1 / 2) 1 l' width') ∧
    P.real {ω | 6 / 5 ≤ ω ∧ ω ≤ 6 / 5 + 7 / 10} = 7 / 10 ∧
    fixedWidthStochCost P id (1 / 10) (1 / 2) 1 (6 / 5) (7 / 10) <
      fixedWidthStochCost P id (1 / 10) (1 / 2) 1 0 10 := by
  intro P
  let wBase : TimeWindowWeights :=
    { aW := 1 / 10, aL := 1 / 2, aU := 1
      aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
      aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
  let w := fixedWidthWeights wBase (1 / 10) (by norm_num) (by norm_num)
  have h12 : (1 : ℝ) < 2 := by norm_num
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h12
  have hnull : NullSingletonClass (P.map id) := by
    simpa [Measure.map_id] using nullSingletonClass_uniformMeasure 1 2
  have hint := integrable_id_uniformMeasure 1 2
  have hl : cdf (P.map id) (6 / 5) = w.aW / w.aL := by
    rw [Measure.map_id, TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w, wBase]
  have hu : cdf (P.map id) (6 / 5 + 7 / 10) = 1 - w.aW / w.aU := by
    rw [Measure.map_id, TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w, wBase]
  have hmin := isMin_fixedWidthStochCost_of_cdf_eq hint (w := w) hl hu
  have hconf := measureReal_mem_Icc_eq (P := P) measurable_id.aemeasurable (w := w)
    (by norm_num : (6 / 5 : ℝ) ≤ 6 / 5 + 7 / 10) hl hu
  have hE1 : stochEarliness P id 1 = 0 := by
    rw [stochEarliness_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact earliness_eq_zero_of_le hx.1.le
  have hT2 : stochTardiness P id (1 + 1) = 0 := by
    rw [stochTardiness_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact tardiness_eq_zero_of_le (hx.2.trans (by norm_num))
  have h11_val : fixedWidthStochCost P id (1 / 10) (1 / 2) 1 1 1 = 1 / 10 := by
    rw [fixedWidthStochCost_apply, hE1, hT2]; ring
  have h010 : 1 ≤ fixedWidthStochCost P id (1 / 10) (1 / 2) 1 0 10 := by
    rw [fixedWidthStochCost_apply, show (0 + 10 : ℝ) = 10 by norm_num]
    have hE0 := stochEarliness_nonneg P id 0
    have hT0 := stochTardiness_nonneg P id 10
    linarith
  have hmin' : ∀ l' width',
      fixedWidthStochCost P id (1 / 10) (1 / 2) 1 (6 / 5) (7 / 10) ≤
        fixedWidthStochCost P id (1 / 10) (1 / 2) 1 l' width' := by
    simpa [w, wBase] using hmin
  have h11_le := hmin' 1 1
  have hconf' : P.real {ω | 6 / 5 ≤ ω ∧ ω ≤ 6 / 5 + 7 / 10} = 7 / 10 := by
    rw [show {ω : ℝ | 6 / 5 ≤ ω ∧ ω ≤ 6 / 5 + 7 / 10} =
      {ω : ℝ | 6 / 5 ≤ id ω ∧ id ω ≤ 6 / 5 + 7 / 10} from rfl, hconf]
    norm_num [w, wBase]
  exact ⟨contDiff_fixedWidthStochCost P hint (1 / 10) (1 / 2) 1,
    ⟨by norm_num, by norm_num⟩, hmin', hconf', by linarith⟩

/-- Concrete `Q = 4` SAA fixed-width witness on `Fin 2` verifying closed-form optimality `(4, 2)`
for single-customer SAA, coupled multi-customer dual attainment and Benders cut validity, positive
subproblem value, and strict suboptimality of `(0, 0)`. -/
theorem fixedWidth_saa_witness_fin4 :
    let y₀ : Fin 2 → ℝ := ![1, 1]
    let τ : Fin 4 → ℝ := fun q ↦ arrivalTimeVec y₀ (fixedTravelTimes q)
    let y_hat : Fin 2 → Fin 2 → ℝ := ![y₀, ![0, 1]]
    let y_alt : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![2, 0]]
    IsFixedSAAPrimalOptimal τ (3 / 8) 1 1 4 2 ![0, 2, 0, 0] ![2, 0, 0, 0] ∧
    ¬ IsFixedSAAPrimalOptimal τ (3 / 8) 1 1 0 0 (fun _ ↦ 0) τ ∧
    (∃ ρ₁ ρ₂, IsFixedSMDualFeasible (Fin 2) 4 (3 / 8) (fun _ ↦ 1) (fun _ ↦ 1) ρ₁ ρ₂ ∧
      fixedSMDualObj (fun k q ↦ arrivalTimeVec (y_hat k) (fixedTravelTimes q)) ρ₁ ρ₂ =
        fixedSMSubproblemOpt fixedTravelTimes (3 / 8) (fun _ ↦ 1) (fun _ ↦ 1) y_hat ∧
      ∀ y, fixedSMSubproblemOpt fixedTravelTimes (3 / 8) (fun _ ↦ 1) (fun _ ↦ 1) y_hat +
        ∑ k : Fin 2, fixedBendersSubgrad fixedTravelTimes ρ₁ ρ₂ k ⬝ᵥ (y k - y_hat k) ≤
          fixedSMSubproblemOpt fixedTravelTimes (3 / 8) (fun _ ↦ 1) (fun _ ↦ 1) y) ∧
    0 < fixedSMSubproblemOpt fixedTravelTimes (3 / 8) (fun _ ↦ 1) (fun _ ↦ 1) y_alt := by
  intro y₀ τ y_hat y_alt
  let w : TimeWindowWeights :=
    { aW := 3 / 8, aL := 1, aU := 1
      aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
      aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
  have hw : w.ratioSum ≤ 1 := by rw [TimeWindowWeights.ratioSum_def]; dsimp [w]; norm_num
  have h1 : critIdx1 4 w (by decide) hw = 1 :=
    (critIdx1_unique (by decide) hw (by dsimp [w]; norm_num)).symm
  have h2 : critIdx2 4 w (by decide) hw = 2 :=
    (critIdx2_unique (by decide) hw (by dsimp [w]; norm_num)).symm
  let Λ := Tuple.sort τ
  let σ : Equiv.Perm (Fin 4) := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
  have hτ_inj : Function.Injective τ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (norm_num [τ, y₀, fixedTravelTimes, arrivalTimeVec_def, Fin.sum_univ_two] at hab)
  have hΛ : Λ = σ := Equiv.ext (congrFun (hτ_inj.comp_left
    (Tuple.unique_monotone (Tuple.monotone_sort τ) (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        norm_num [Function.comp_apply, σ, τ, y₀, fixedTravelTimes, arrivalTimeVec_def,
          Fin.sum_univ_two]))))
  have hpt : 0 ≤ τ (Λ (critIdx1 4 w (by decide) hw)) := by
    rw [h1, hΛ]; norm_num [σ, τ, y₀, fixedTravelTimes, arrivalTimeVec_def, Fin.sum_univ_two]
  obtain ⟨_, hopt⟩ := isFixedSAAPrimalOptimal_saaOpt_unsorted (by decide) hw τ hpt
  have hl_eq : τ (Λ (critIdx1 4 w (by decide) hw)) = 4 := by
    rw [h1, hΛ]; norm_num [σ, τ, y₀, fixedTravelTimes, arrivalTimeVec_def, Fin.sum_univ_two]
  have hu_eq : τ (Λ (critIdx2 4 w (by decide) hw)) = 6 := by
    rw [h2, hΛ]; norm_num [σ, τ, y₀, fixedTravelTimes, arrivalTimeVec_def, Fin.sum_univ_two]
  have hv1_eq : (fun q ↦ saaOptV1 4 w (by decide) hw (τ ∘ Λ) (Λ⁻¹ q)) = ![0, 2, 0, 0] := by
    ext q; fin_cases q <;>
      norm_num [saaOptV1_def, h1, hΛ, σ, τ, y₀, fixedTravelTimes, arrivalTimeVec_def,
        Fin.sum_univ_two]
  have hv2_eq : (fun q ↦ saaOptV2 4 w (by decide) hw (τ ∘ Λ) (Λ⁻¹ q)) = ![2, 0, 0, 0] := by
    ext q; fin_cases q <;>
      norm_num [saaOptV2_def, h2, hΛ, σ, τ, y₀, fixedTravelTimes, arrivalTimeVec_def,
        Fin.sum_univ_two]
  rw [hl_eq, hu_eq, hv1_eq, hv2_eq, show (6 - 4 : ℝ) = 2 by norm_num] at hopt
  rw [show w.aW = 3 / 8 from rfl, show w.aL = 1 from rfl, show w.aU = 1 from rfl] at hopt
  have hnot : ¬ IsFixedSAAPrimalOptimal τ (3 / 8) 1 1 0 0 (fun _ ↦ 0) τ := by
    intro ho
    have hle := ho.2 4 2 ![0, 2, 0, 0] ![2, 0, 0, 0] hopt.1
    norm_num [fixedSAAPrimalObj_def, Fin.sum_univ_four, τ, y₀, fixedTravelTimes,
      arrivalTimeVec_def, Fin.sum_univ_two] at hle
  have hcut := exists_fixedBendersCut fixedTravelTimes (K := Fin 2)
    (aL := fun _ ↦ 1) (aU := fun _ ↦ 1) (by norm_num : (0 : ℝ) ≤ 3 / 8)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) y_hat
  have hd_alt : IsFixedSMDualFeasible (Fin 2) 4 (3 / 8) (fun _ ↦ 1) (fun _ ↦ 1)
      ![![0, 1 / 4, 0, 0], ![0, 0, 0, 0]] ![![1 / 4, 0, 0, 0], ![0, 0, 0, 0]] := by
    refine ⟨by norm_num [Fin.sum_univ_two, Fin.sum_univ_four],
      fun k ↦ by fin_cases k <;> norm_num [Fin.sum_univ_four],
      fun k q ↦ ?_, fun k q ↦ ?_⟩ <;>
      fin_cases k <;> fin_cases q <;> simp
  have hpos_alt : 0 < fixedSMSubproblemOpt fixedTravelTimes (3 / 8) (fun _ ↦ 1) (fun _ ↦ 1)
      y_alt := by
    have hlb := fixedSMDualObj_le_fixedSMSubproblemOpt fixedTravelTimes hd_alt y_alt
    have hval : fixedSMDualObj (fun k q ↦ arrivalTimeVec (y_alt k) (fixedTravelTimes q))
        ![![0, 1 / 4, 0, 0], ![0, 0, 0, 0]] ![![1 / 4, 0, 0, 0], ![0, 0, 0, 0]] = 1 := by
      norm_num [fixedSMDualObj_def, Fin.sum_univ_two, Fin.sum_univ_four, y_alt,
        fixedTravelTimes, arrivalTimeVec_def]
    linarith
  exact ⟨hopt, hnot, hcut, hpos_alt⟩

end Witnesses

end Papers.arxiv_2508_01032
