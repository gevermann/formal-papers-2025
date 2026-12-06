module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangli Ge, Xiaojie Yang, Jinyu Chen,
   Francesco Flammini, and Noboru Koshizuka, "A Traffic Evacuation Model for Enhancing Resilience
   During Railway Disruption", arXiv:2503.05078v1, https://arxiv.org/abs/2503.05078v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_05078.Optimization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Thresholded Extended-Real Evacuation Objective and Direct Equation (14) Optimality

This module formalizes the `ℝ≥0∞`-valued evaluation of Equations (11)–(14) (`conference_101719.tex`,
Section III-B Equation (3) lines 254–266 and Section III-E lines 369–392) **directly** on the
duration-thresholded cost matrix `thresholdedCostMatrix Acost Tlm` over the constraint polytope
`evacuationFeasibleSet Jhat Y X` (Constraints (1)–(4)), without decoupling `Tlm` into an auxiliary
constraint set, and proves its exact equivalence with minimizing `evacuationObj Acost ε` on
`durationFeasibleSet Jhat Y X Acost Tlm`.

## Main declarations

* `Papers.arxiv_2503_05078.onesColENNReal`,
  `Papers.arxiv_2503_05078.extendedTotalCost_eq_matrix_mul`: all-ones column vector in `ℝ≥0∞` and
  matrix-product identity `((onesColENNReal n)ᵀ * (thresholdedCostMatrix Acost Tlm ⊙
  ennrealFlowMatrix K) * onesColENNReal n) 0 0 = extendedTotalCost Acost Tlm K`.
* `Papers.arxiv_2503_05078.extendedEvacuationObj`,
  `Papers.arxiv_2503_05078.extendedEvacuationObj_eq_ofReal_evacuationObj`,
  `Papers.arxiv_2503_05078.extendedEvacuationObj_eq_top_of_not_isWithinDuration`,
  `Papers.arxiv_2503_05078.extendedEvacuationObj_ne_top_iff`: regularized objective evaluated
  directly on `thresholdedCostMatrix Acost Tlm`, its finite reduction when `IsWithinDuration`
  holds, and its `⊤` divergence whenever any positive flow exceeds `Tlm`.
* `Papers.arxiv_2503_05078.IsThresholdedEvacuationOptimal`,
  `Papers.arxiv_2503_05078.isThresholdedEvacuationOptimal_iff_isMinOn_durationFeasibleSet`,
  `Papers.arxiv_2503_05078.isThresholdedEvacuationOptimal_iff_isMinOn_sumAK`,
  `Papers.arxiv_2503_05078.isThresholdedEvacuationOptimal_iff_of_eps_pos`,
  `Papers.arxiv_2503_05078.exists_thresholdedEvacuationOptimal_of_nonempty`,
  `Papers.arxiv_2503_05078.isThresholdedEvacuationOptimal_of_isEvacuationOptimal`: direct
  `ℝ≥0∞` optimality predicate over `evacuationFeasibleSet Jhat Y X`, exact equivalence with
  duration-bounded finite minimization, `ε`-invariance, and global attainment.
* `Papers.arxiv_2503_05078.exists_greaterTokyo_hub_thresholded_evacuation_witness`,
  `Papers.arxiv_2503_05078.exists_multiStation_thresholded_evacuation_witness`,
  `Papers.arxiv_2503_05078.exists_thresholdedOptimal_ne_unthresholdedOptimal_witness`:
  Greater Tokyo thresholded-objective witnesses and a concrete separation example between
  thresholded and unthresholded optimality.

## Source correspondence

* `conference_101719.tex`, Section III-B Equation (3) (lines 254–266) and Section III-E Equations
  (11)–(14) (lines 369–392): `extendedEvacuationObj`, `IsThresholdedEvacuationOptimal`, and
  `isThresholdedEvacuationOptimal_iff_isMinOn_durationFeasibleSet`.
-/

public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2503_05078

/-! ### Extended-Real Matrix Product and Regularized Objective on `thresholdedCostMatrix` -/

/-- All-ones column vector $\bm{J} \in \mathbb{R}_{\ge 0,\infty}^{n \times 1}$. -/
def onesColENNReal (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ≥0∞ :=
  Matrix.of 1

/-- Unfolding lemma for `Papers.arxiv_2503_05078.onesColENNReal`. -/
theorem onesColENNReal_def (n : ℕ) : onesColENNReal n = Matrix.of 1 := by
  rfl

/-- Every entry of `Papers.arxiv_2503_05078.onesColENNReal` is `1`. -/
@[simp, grind =]
theorem onesColENNReal_apply (n : ℕ) (i : Fin n) (j : Fin 1) : onesColENNReal n i j = 1 := by
  rfl

/-- Matrix-product expansion of `extendedTotalCost Acost Tlm K` matching Equation (11)
(`conference_101719.tex`, line 369) evaluated directly on `thresholdedCostMatrix Acost Tlm`. -/
theorem extendedTotalCost_eq_matrix_mul {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    ((onesColENNReal n)ᵀ * (thresholdedCostMatrix Acost Tlm ⊙ ennrealFlowMatrix K) *
        onesColENNReal n) 0 0 =
      extendedTotalCost Acost Tlm K := by
  rw [extendedTotalCost_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, onesColENNReal_apply, one_mul, mul_one]
  rw [Finset.sum_comm]

/-- Regularized evacuation objective evaluated directly on the `ℝ≥0∞`-valued duration-thresholded
cost matrix `thresholdedCostMatrix Acost Tlm` (`conference_101719.tex`, Equations 3 & 11–14):
`extendedTotalCost Acost Tlm K / ENNReal.ofReal (sumK K + ε)`. -/
noncomputable def extendedEvacuationObj {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  extendedTotalCost Acost Tlm K / ENNReal.ofReal (sumK K + ε)

/-- Definitional formula for `Papers.arxiv_2503_05078.extendedEvacuationObj`. -/
theorem extendedEvacuationObj_def {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    extendedEvacuationObj Acost Tlm ε K =
      extendedTotalCost Acost Tlm K / ENNReal.ofReal (sumK K + ε) := by
  rfl

/-- Matrix-product expansion of `extendedEvacuationObj` matching Equations (11)–(13) on
`thresholdedCostMatrix Acost Tlm`. -/
theorem extendedEvacuationObj_apply {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    extendedEvacuationObj Acost Tlm ε K =
      ((onesColENNReal n)ᵀ * (thresholdedCostMatrix Acost Tlm ⊙ ennrealFlowMatrix K) *
          onesColENNReal n) 0 0 /
        ENNReal.ofReal (((onesCol n)ᵀ * K * onesCol n) 0 0 + ε) := by
  rw [extendedEvacuationObj_def, extendedTotalCost_eq_matrix_mul, sumK_def]

/-- When `Acost` and `K` are entrywise nonnegative and `IsWithinDuration Acost Tlm K` holds,
`extendedTotalCost Acost Tlm K` equals `ENNReal.ofReal (sumAK Acost K)`. -/
theorem extendedTotalCost_eq_ofReal_sumAK {n : ℕ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ Acost i j) (hK : ∀ i j, 0 ≤ K i j)
    (hW : IsWithinDuration Acost Tlm K) :
    extendedTotalCost Acost Tlm K = ENNReal.ofReal (sumAK Acost K) := by
  have hne : extendedTotalCost Acost Tlm K ≠ ⊤ := (extendedTotalCost_ne_top_iff hK).mpr hW
  have hreal : (extendedTotalCost Acost Tlm K).toReal = sumAK Acost K :=
    (toReal_extendedTotalCost_eq_sumAK hA hK hW).2
  rw [← hreal, ENNReal.ofReal_toReal hne]

/-- When `Acost` and `K` are entrywise nonnegative, `0 < sumK K + ε`, and
`IsWithinDuration Acost Tlm K` holds, `extendedEvacuationObj Acost Tlm ε K` reduces to
`ENNReal.ofReal (evacuationObj Acost ε K)`. -/
theorem extendedEvacuationObj_eq_ofReal_evacuationObj {n : ℕ} {Acost : Matrix (Fin n) (Fin n) ℝ}
    {Tlm ε : ℝ} {K : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ Acost i j)
    (hK : ∀ i j, 0 ≤ K i j) (hden : 0 < sumK K + ε) (hW : IsWithinDuration Acost Tlm K) :
    extendedEvacuationObj Acost Tlm ε K = ENNReal.ofReal (evacuationObj Acost ε K) := by
  rw [extendedEvacuationObj_def, extendedTotalCost_eq_ofReal_sumAK hA hK hW, evacuationObj_def,
    ENNReal.ofReal_div_of_pos hden]

/-- Whenever `K` is entrywise nonnegative and violates `IsWithinDuration Acost Tlm K`,
`extendedEvacuationObj Acost Tlm ε K = ⊤`. -/
theorem extendedEvacuationObj_eq_top_of_not_isWithinDuration {n : ℕ}
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm ε : ℝ) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hnW : ¬ IsWithinDuration Acost Tlm K) :
    extendedEvacuationObj Acost Tlm ε K = ⊤ := by
  have htop : extendedTotalCost Acost Tlm K = ⊤ := by
    by_contra hne
    exact hnW ((extendedTotalCost_ne_top_iff hK).mp hne)
  rw [extendedEvacuationObj_def, htop]
  exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top

/-- For any entrywise nonnegative flow matrix `K` and `0 < ε`,
`extendedEvacuationObj Acost Tlm ε K` is finite (`≠ ⊤`) if and only if
`IsWithinDuration Acost Tlm K` holds. -/
theorem extendedEvacuationObj_ne_top_iff {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (Fin n) (Fin n) ℝ} (hK : ∀ i j, 0 ≤ K i j) :
    extendedEvacuationObj Acost Tlm ε K ≠ ⊤ ↔ IsWithinDuration Acost Tlm K := by
  constructor
  · intro hne
    by_contra hnW
    exact hne (extendedEvacuationObj_eq_top_of_not_isWithinDuration Acost Tlm ε hK hnW)
  · intro hW
    rw [extendedEvacuationObj_def]
    have hsum_nn : 0 ≤ sumK K := by
      rw [sumK_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hK i j
    have hden : 0 < sumK K + ε := add_pos_of_nonneg_of_pos hsum_nn hε
    exact ENNReal.div_ne_top ((extendedTotalCost_ne_top_iff hK).mpr hW)
      ((ENNReal.ofReal_pos.2 hden).ne')

/-- On every flow-conserved nonnegative matrix `K` within duration `Tlm`,
`extendedEvacuationObj` reduces to `ENNReal.ofReal ((affectedVolume Jhat Y + ε)⁻¹ * sumAK Acost K)`
with constant positive denominator. -/
theorem extendedEvacuationObj_eq_const_denom {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {Acost K : Matrix (Fin n) (Fin n) ℝ} {Tlm ε : ℝ} (hJ : IsBinaryCol Jhat)
    (hY : ∀ i, 0 ≤ Y i 0) (hA : ∀ i j, 0 ≤ Acost i j) (hK : ∀ i j, 0 ≤ K i j) (hε : 0 < ε)
    (hF : IsFlowConserved Jhat Y K) (hW : IsWithinDuration Acost Tlm K) :
    extendedEvacuationObj Acost Tlm ε K =
      ENNReal.ofReal ((affectedVolume Jhat Y + ε)⁻¹ * sumAK Acost K) := by
  rw [extendedEvacuationObj_eq_ofReal_evacuationObj hA hK (sumK_add_eps_pos hJ hY hε hF) hW,
    evacuationObj_eq_const_denom Acost ε hF]

/-! ### Direct Equation (14) Optimality on `thresholdedCostMatrix` and Equivalence -/

/-- Direct Equation (14) global optimality predicate (`conference_101719.tex`, lines 254–266 &
385–392): `K` minimizes the `ℝ≥0∞`-valued objective `extendedEvacuationObj Acost Tlm ε`
(evaluated directly on `thresholdedCostMatrix Acost Tlm`) over `evacuationFeasibleSet Jhat Y X`
(Constraints (1)–(4)). -/
def IsThresholdedEvacuationOptimal {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm ε : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMinOn (extendedEvacuationObj Acost Tlm ε) (evacuationFeasibleSet Jhat Y X) K

/-- Definitional unfolding of `Papers.arxiv_2503_05078.IsThresholdedEvacuationOptimal`. -/
theorem isThresholdedEvacuationOptimal_def {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm ε : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε K ↔
      IsMinOn (extendedEvacuationObj Acost Tlm ε) (evacuationFeasibleSet Jhat Y X) K :=
  Iff.rfl

private lemma evacuationObj_nonneg_of_mem {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    {Acost K : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hJ : IsBinaryCol Jhat)
    (hY : ∀ i, 0 ≤ Y i 0) (hA : ∀ i j, 0 ≤ Acost i j) (hε : 0 < ε)
    (hK : K ∈ evacuationFeasibleSet Jhat Y X) :
    0 ≤ evacuationObj Acost ε K := by
  rcases (isEvacuationFeasible_def _ _ _ _).mp
    ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK) with ⟨hF, _, hD, hS⟩
  have hKnn : ∀ i j, 0 ≤ K i j := apply_nonneg_of_status hJ hD hS
  rw [evacuationObj_def]
  refine div_nonneg ?_ (sumK_add_eps_pos hJ hY hε hF).le
  rw [sumAK_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hKnn i j)

/-- Exact equivalence theorem bridging direct Equation (14) optimality on `thresholdedCostMatrix`
over `evacuationFeasibleSet Jhat Y X` to finite real minimization of `evacuationObj Acost ε` over
`durationFeasibleSet Jhat Y X Acost Tlm` whenever a duration-feasible solution exists. -/
theorem isThresholdedEvacuationOptimal_iff_isMinOn_durationFeasibleSet {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm ε : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hA : ∀ i j, 0 ≤ Acost i j) (hε : 0 < ε)
    (hne : (durationFeasibleSet Jhat Y X Acost Tlm).Nonempty)
    (hK : K ∈ evacuationFeasibleSet Jhat Y X) :
    IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε K ↔
      K ∈ durationFeasibleSet Jhat Y X Acost Tlm ∧
        IsMinOn (evacuationObj Acost ε) (durationFeasibleSet Jhat Y X Acost Tlm) K := by
  rcases (isEvacuationFeasible_def _ _ _ _).mp
    ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK) with ⟨hF, _, hD, hS⟩
  have hKnn : ∀ i j, 0 ≤ K i j := apply_nonneg_of_status hJ hD hS
  constructor
  · intro hopt
    rw [isThresholdedEvacuationOptimal_def, isMinOn_iff] at hopt
    obtain ⟨K₀, hK₀⟩ := hne
    have hK₀_feas : K₀ ∈ evacuationFeasibleSet Jhat Y X :=
      (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
        ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK₀).1
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK₀_feas) with ⟨hF₀, _, hD₀, hS₀⟩
    have hK₀_nn : ∀ i j, 0 ≤ K₀ i j := apply_nonneg_of_status hJ hD₀ hS₀
    have hW₀ : IsWithinDuration Acost Tlm K₀ :=
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK₀).2
    have hle₀ := hopt K₀ hK₀_feas
    have hne_top₀ : extendedEvacuationObj Acost Tlm ε K₀ ≠ ⊤ :=
      (extendedEvacuationObj_ne_top_iff Acost Tlm hε hK₀_nn).mpr hW₀
    have hne_top : extendedEvacuationObj Acost Tlm ε K ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top₀ hle₀
    have hW : IsWithinDuration Acost Tlm K :=
      (extendedEvacuationObj_ne_top_iff Acost Tlm hε hKnn).mp hne_top
    have hK_dur : K ∈ durationFeasibleSet Jhat Y X Acost Tlm :=
      (mem_durationFeasibleSet_iff _ _ _ _ _ _).mpr
        ⟨(mem_evacuationFeasibleSet_iff _ _ _ _).mp hK, hW⟩
    refine ⟨hK_dur, ?_⟩
    rw [isMinOn_iff]
    intro K' hK'
    have hK'_feas : K' ∈ evacuationFeasibleSet Jhat Y X :=
      (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
        ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK').1
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK'_feas) with ⟨hF', _, hD', hS'⟩
    have hK'_nn : ∀ i j, 0 ≤ K' i j := apply_nonneg_of_status hJ hD' hS'
    have hW' : IsWithinDuration Acost Tlm K' :=
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK').2
    have hle := hopt K' hK'_feas
    rw [extendedEvacuationObj_eq_ofReal_evacuationObj hA hKnn (sumK_add_eps_pos hJ hY hε hF) hW,
      extendedEvacuationObj_eq_ofReal_evacuationObj hA hK'_nn (sumK_add_eps_pos hJ hY hε hF') hW']
      at hle
    exact (ENNReal.ofReal_le_ofReal_iff (evacuationObj_nonneg_of_mem hJ hY hA hε hK'_feas)).mp hle
  · rintro ⟨hK_dur, hmin⟩
    have hW : IsWithinDuration Acost Tlm K :=
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK_dur).2
    rw [isThresholdedEvacuationOptimal_def, isMinOn_iff]
    intro K' hK'
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK') with ⟨hF', _, hD', hS'⟩
    have hK'_nn : ∀ i j, 0 ≤ K' i j := apply_nonneg_of_status hJ hD' hS'
    by_cases hW' : IsWithinDuration Acost Tlm K'
    · have hK'_dur : K' ∈ durationFeasibleSet Jhat Y X Acost Tlm :=
        (mem_durationFeasibleSet_iff _ _ _ _ _ _).mpr
          ⟨(mem_evacuationFeasibleSet_iff _ _ _ _).mp hK', hW'⟩
      have hle := isMinOn_iff.mp hmin K' hK'_dur
      rw [extendedEvacuationObj_eq_ofReal_evacuationObj hA hKnn (sumK_add_eps_pos hJ hY hε hF) hW,
        extendedEvacuationObj_eq_ofReal_evacuationObj hA hK'_nn (sumK_add_eps_pos hJ hY hε hF')
          hW']
      exact ENNReal.ofReal_le_ofReal hle
    · rw [extendedEvacuationObj_eq_top_of_not_isWithinDuration Acost Tlm ε hK'_nn hW']
      exact le_top

/-- Exact linear reduction for the direct `thresholdedCostMatrix` objective: when
`durationFeasibleSet Jhat Y X Acost Tlm` is nonempty, `IsThresholdedEvacuationOptimal` coincides
with minimizing `sumAK Acost` over `durationFeasibleSet Jhat Y X Acost Tlm`. -/
theorem isThresholdedEvacuationOptimal_iff_isMinOn_sumAK {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm ε : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hA : ∀ i j, 0 ≤ Acost i j) (hε : 0 < ε)
    (hne : (durationFeasibleSet Jhat Y X Acost Tlm).Nonempty)
    (hK : K ∈ evacuationFeasibleSet Jhat Y X) :
    IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε K ↔
      K ∈ durationFeasibleSet Jhat Y X Acost Tlm ∧
        IsMinOn (sumAK Acost) (durationFeasibleSet Jhat Y X Acost Tlm) K := by
  rw [isThresholdedEvacuationOptimal_iff_isMinOn_durationFeasibleSet hJ hY hA hε hne hK]
  refine and_congr_right fun hK_dur ↦ ?_
  have hFK : IsFlowConserved Jhat Y K :=
    ((isEvacuationFeasible_def _ _ _ _).mp
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK_dur).1).1
  have hpos : 0 < (affectedVolume Jhat Y + ε)⁻¹ :=
    inv_pos.mpr (by linarith [affectedVolume_nonneg hJ hY])
  rw [isMinOn_iff, isMinOn_iff]
  refine forall_congr' fun K' ↦ imp_congr_right fun hK' ↦ ?_
  have hFK' : IsFlowConserved Jhat Y K' :=
    ((isEvacuationFeasible_def _ _ _ _).mp
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK').1).1
  rw [evacuationObj_eq_const_denom Acost ε hFK, evacuationObj_eq_const_denom Acost ε hFK',
    mul_le_mul_iff_right₀ hpos]

/-- Regularization `ε`-invariance for `IsThresholdedEvacuationOptimal`. -/
theorem isThresholdedEvacuationOptimal_iff_of_eps_pos {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    {ε₁ ε₂ : ℝ} {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hA : ∀ i j, 0 ≤ Acost i j) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hne : (durationFeasibleSet Jhat Y X Acost Tlm).Nonempty)
    (hK : K ∈ evacuationFeasibleSet Jhat Y X) :
    IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε₁ K ↔
      IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε₂ K := by
  rw [isThresholdedEvacuationOptimal_iff_isMinOn_sumAK hJ hY hA hε₁ hne hK,
    isThresholdedEvacuationOptimal_iff_isMinOn_sumAK hJ hY hA hε₂ hne hK]

/-- Global attainment for the direct `thresholdedCostMatrix` objective: whenever
`durationFeasibleSet Jhat Y X Acost Tlm` is nonempty, `extendedEvacuationObj Acost Tlm ε` attains
a global minimum on `evacuationFeasibleSet Jhat Y X` satisfying `IsWithinDuration Acost Tlm K`. -/
theorem exists_thresholdedEvacuationOptimal_of_nonempty {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ Acost i j) (Tlm : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hne : (durationFeasibleSet Jhat Y X Acost Tlm).Nonempty) :
    ∃ K ∈ evacuationFeasibleSet Jhat Y X,
      IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε K ∧
      IsWithinDuration Acost Tlm K := by
  obtain ⟨K, hK_dur, hmin_obj, _⟩ := exists_isMinOn_durationFeasibleSet hJ hY Acost Tlm hε hne
  have hK_feas : K ∈ evacuationFeasibleSet Jhat Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK_dur).1
  have hW : IsWithinDuration Acost Tlm K :=
    ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK_dur).2
  have hopt : IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε K :=
    (isThresholdedEvacuationOptimal_iff_isMinOn_durationFeasibleSet hJ hY hA hε hne hK_feas).mpr
      ⟨hK_dur, hmin_obj⟩
  exact ⟨K, hK_feas, hopt, hW⟩

/-- Any unthresholded global optimizer `IsEvacuationOptimal` that already lies in
`durationFeasibleSet Jhat Y X Acost Tlm` is also optimal for the direct `thresholdedCostMatrix`
objective `IsThresholdedEvacuationOptimal`. -/
theorem isThresholdedEvacuationOptimal_of_isEvacuationOptimal {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm ε : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hA : ∀ i j, 0 ≤ Acost i j) (hε : 0 < ε)
    (hK_dur : K ∈ durationFeasibleSet Jhat Y X Acost Tlm)
    (hopt : IsEvacuationOptimal Jhat Y X Acost ε K) :
    IsThresholdedEvacuationOptimal Jhat Y X Acost Tlm ε K := by
  have hK_feas : K ∈ evacuationFeasibleSet Jhat Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK_dur).1
  have hmin : IsMinOn (evacuationObj Acost ε) (durationFeasibleSet Jhat Y X Acost Tlm) K := by
    rw [isMinOn_iff]
    intro K' hK'
    exact isMinOn_iff.mp ((isEvacuationOptimal_def _ _ _ _ _ K).mp hopt) K'
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mpr
        ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK').1)
  exact (isThresholdedEvacuationOptimal_iff_isMinOn_durationFeasibleSet hJ hY hA hε ⟨K, hK_dur⟩
    hK_feas).mpr ⟨hK_dur, hmin⟩

/-! ### Greater Tokyo Thresholded-Objective Witnesses and Separation Example -/

/-- Greater Tokyo single-hub witness (`0`: Tokyo, `1`: Shinjuku, `2`: Shibuya,
`3`: Meiji-Jingumae/Harajuku) proving that the Shibuya-disruption optimizer `Kstar` directly
minimizes the `ℝ≥0∞`-valued `thresholdedCostMatrix`-based objective
`IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon Kstar` on
`evacuationFeasibleSet Jhat Y X`. -/
theorem exists_greaterTokyo_hub_thresholded_evacuation_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (lat lon : Fin 4 → ℝ) (Ttrain : Matrix (Fin 4) (Fin 4) ℝ)
      (Jhat Y X : Matrix (Fin 4) (Fin 1) ℝ) (Kstar : Matrix (Fin 4) (Fin 4) ℝ),
      let Acost := fusedCostRaw (connMatrix G) Ttrain
        (distMatrix earthRadiusKm lat lon) defaultWalkSpeedKmPerMin
      (∀ i, lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ i, lon i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      Function.Injective (fun i ↦ (lat i, lon i)) ∧
      (∀ i j, i ≠ j → 0 < distMatrix earthRadiusKm lat lon i j) ∧
      G.Adj 0 1 ∧ G.Adj 1 2 ∧ (∀ i j, Ttrain i j = 2) ∧
      X = colOfVec (fun _ ↦ 1.5) ∧ (∀ i, 0 < Y i 0) ∧
      Jhat = blockedCol {2} ∧
      Acost.IsSymm ∧ (∀ i j, 0 ≤ Acost i j) ∧
      Kstar ∈ evacuationFeasibleSet Jhat Y X ∧
      IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon Kstar ∧
      extendedEvacuationObj Acost 30 defaultEpsilon Kstar ≠ ⊤ ∧
      Kstar 2 1 = (X 1 0 - 1) * Y 1 0 ∧
      0 < sumK Kstar ∧ 0 < att Acost Kstar ∧ att Acost Kstar ≤ 30 := by
  obtain ⟨G, hdec, lat, lon, Ttrain, Jhat, Y, X, Kstar, hlat, hlon, hinj, hdist, h01, h12, hT,
    hX, hY, hJhat, hsymm, hnn, hmem_dur, hopt, hsat, hsumK, hatt_pos, hatt_le⟩ :=
    exists_greaterTokyo_hub_evacuation_witness
  set Acost := fusedCostRaw (connMatrix G) Ttrain
    (distMatrix earthRadiusKm lat lon) defaultWalkSpeedKmPerMin
  have hJ : IsBinaryCol Jhat := by rw [hJhat]; exact isBinaryCol_blockedCol {2}
  have hK_feas : Kstar ∈ evacuationFeasibleSet Jhat Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hmem_dur).1
  have hthresh : IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon Kstar :=
    isThresholdedEvacuationOptimal_of_isEvacuationOptimal hJ (fun i ↦ (hY i).le) hnn
      defaultEpsilon_pos hmem_dur hopt
  rcases (isEvacuationFeasible_def _ _ _ _).mp
    ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK_feas) with ⟨_, _, hD, hS⟩
  have hne_top : extendedEvacuationObj Acost 30 defaultEpsilon Kstar ≠ ⊤ :=
    (extendedEvacuationObj_ne_top_iff Acost 30 defaultEpsilon_pos
      (apply_nonneg_of_status hJ hD hS)).mpr
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hmem_dur).2
  exact ⟨G, hdec, lat, lon, Ttrain, Jhat, Y, X, Kstar, hlat, hlon, hinj, hdist, h01, h12, hT, hX,
    hY, hJhat, hsymm, hnn, hK_feas, hthresh, hne_top, hsat, hsumK, hatt_pos, hatt_le⟩

private lemma three_le_pi' : (3 : ℝ) ≤ Real.pi := by
  have h := Real.sin_le (div_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 6))
  rw [Real.sin_pi_div_six] at h
  linarith

private lemma meridional_half_bounds' {lat₁ lat₂ : ℝ}
    (hlat₁ : lat₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlat₂ : lat₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin ((lat₁ - lat₂) / 2) ^ 2 = Real.sin (|lat₁ - lat₂| / 2) ^ 2 ∧
      0 ≤ Real.sin (|lat₁ - lat₂| / 2) ∧
      Real.arcsin (Real.sin (|lat₁ - lat₂| / 2)) = |lat₁ - lat₂| / 2 := by
  have hlo : 0 ≤ |lat₁ - lat₂| / 2 := div_nonneg (abs_nonneg _) zero_le_two
  have hhi : |lat₁ - lat₂| / 2 ≤ Real.pi / 2 := by
    rw [div_le_div_iff_of_pos_right zero_lt_two, abs_le]
    exact ⟨by linarith [hlat₁.1, hlat₂.2], by linarith [hlat₁.2, hlat₂.1]⟩
  refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos]),
    Real.arcsin_sin (by linarith [Real.pi_pos]) hhi⟩
  rcases le_total 0 (lat₁ - lat₂) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]

private lemma mul_abs_sub_le_haversineDist' {R lat₁ lon₁ lat₂ lon₂ : ℝ} (hR : 0 ≤ R)
    (hlat₁ : lat₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlat₂ : lat₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    R * |lat₁ - lat₂| ≤ haversineDist R lat₁ lon₁ lat₂ lon₂ := by
  obtain ⟨hsin_sq, hsin_nn, harcsin⟩ := meridional_half_bounds' hlat₁ hlat₂
  have hcos₁ : 0 < Real.cos lat₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlat₁.1], hlat₁.2⟩
  have hcos₂ : 0 < Real.cos lat₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlat₂.1], hlat₂.2⟩
  have hrad : Real.sin (|lat₁ - lat₂| / 2) ^ 2 ≤ haversineRadicand lat₁ lon₁ lat₂ lon₂ := by
    rw [← hsin_sq, haversineRadicand_def]
    linarith [mul_nonneg (mul_pos hcos₁ hcos₂).le (sq_nonneg (Real.sin ((lon₁ - lon₂) / 2)))]
  have harc : |lat₁ - lat₂| / 2 ≤
      Real.arcsin (Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂)) := by
    rw [← harcsin]
    exact Real.arcsin_le_arcsin (Real.sqrt_sq hsin_nn ▸ Real.sqrt_le_sqrt hrad)
  rw [haversineDist_def]; nlinarith

/-- Concrete multi-station disruption witness (`Jhat = blockedCol {0, 2}`) proving direct
thresholded optimality `IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon Kstar` on
`thresholdedCostMatrix` over `evacuationFeasibleSet Jhat Y X`. -/
theorem exists_multiStation_thresholded_evacuation_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (lat lon : Fin 4 → ℝ) (Ttrain : Matrix (Fin 4) (Fin 4) ℝ)
      (Jhat Y X : Matrix (Fin 4) (Fin 1) ℝ) (Kstar : Matrix (Fin 4) (Fin 4) ℝ),
      let Acost := fusedCostRaw (connMatrix G) Ttrain
        (distMatrix earthRadiusKm lat lon) defaultWalkSpeedKmPerMin
      (∀ i, lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ i, lon i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      Function.Injective (fun i ↦ (lat i, lon i)) ∧
      2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1).card ∧
      X = colOfVec (fun _ ↦ 1.5) ∧ (∀ i, 0 < Y i 0) ∧
      Kstar ∈ evacuationFeasibleSet Jhat Y X ∧
      IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon Kstar ∧
      extendedEvacuationObj Acost 30 defaultEpsilon Kstar ≠ ⊤ ∧
      0 < sumK Kstar ∧ 0 < att Acost Kstar ∧ att Acost Kstar ≤ 30 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      symm := ⟨by intro i j h; omega⟩
      loopless := ⟨by intro i h; omega⟩ }
  let lat : Fin 4 → ℝ := ![6228 / 10000, 6229 / 10000, 6223 / 10000, 6226 / 10000]
  let lon : Fin 4 → ℝ := ![24394 / 10000, 24382 / 10000, 24383 / 10000, 24383 / 10000]
  let Ttrain : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 2
  let Jhat : Matrix (Fin 4) (Fin 1) ℝ := blockedCol {0, 2}
  let Y : Matrix (Fin 4) (Fin 1) ℝ := colOfVec ![33488, 81639, 25000, 60000]
  let X : Matrix (Fin 4) (Fin 1) ℝ := colOfVec fun _ ↦ 1.5
  let Kstar : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 33488 else if i = 2 ∧ j = 3 then 25000 else 0
  let Acost : Matrix (Fin 4) (Fin 4) ℝ :=
    fusedCostRaw (connMatrix G) Ttrain (distMatrix earthRadiusKm lat lon)
      defaultWalkSpeedKmPerMin
  have hpi := three_le_pi'
  have hlat : ∀ i, lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro i; fin_cases i <;> rw [Set.mem_Ioo] <;>
      exact ⟨by norm_num [lat]; linarith, by norm_num [lat]; linarith⟩
  have hlon : ∀ i, lon i ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro i; fin_cases i <;> rw [Set.mem_Ioc] <;>
      exact ⟨by norm_num [lon]; linarith, by norm_num [lon]; linarith⟩
  have hinj : Function.Injective (fun i ↦ (lat i, lon i)) := by
    intro i j hij
    have h1 : lat i = lat j := congrArg Prod.fst hij
    have h2 : lon i = lon j := congrArg Prod.snd hij
    fin_cases i <;> fin_cases j <;> simp [lat, lon] at h1 h2 ⊢
  have hcard : 2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1).card := by
    have hflt : (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1) = {0, 2} := by
      ext i; fin_cases i <;> simp [Jhat]
    rw [hflt]; decide
  have hJ : IsBinaryCol Jhat := isBinaryCol_blockedCol {0, 2}
  have hY_pos : ∀ i, 0 < Y i 0 := by intro i; fin_cases i <;> norm_num [Y]
  have hAcost_nn : ∀ i j, 0 ≤ Acost i j :=
    fusedCostRaw_connMatrix_nonneg G defaultWalkSpeedKmPerMin_pos (fun _ _ ↦ by norm_num [Ttrain])
      (distMatrix_nonneg earthRadiusKm_pos.le lat lon)
  have hDS : IsZeroDiag Kstar ∧ IsStatusConsistent Jhat Kstar := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨fun i j ↦ ?_, fun i j hi0 ↦ ?_, fun i j hj1 ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [Kstar]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, Kstar]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, Kstar]
  have hF : IsFlowConserved Jhat Y Kstar := by
    rw [isFlowConserved_iff_row_sum]
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, Jhat, Y, Kstar]
  have hCap : IsCapacityFeasible Jhat Y X Kstar := by
    rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS.1 hDS.2]
    intro j hj0
    fin_cases j
    · simp [Jhat] at hj0
    · norm_num [Fin.sum_univ_four, Y, X, Kstar]
    · simp [Jhat] at hj0
    · norm_num [Fin.sum_univ_four, Y, X, Kstar]
  have hcost01 : Acost 0 1 = 2 :=
    fusedCostRaw_connMatrix_of_adj Ttrain _ _ (Or.inl ⟨rfl, rfl⟩)
  have hcost23 : Acost 2 3 = 2 :=
    fusedCostRaw_connMatrix_of_adj Ttrain _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hwalk_ge : ∀ i j,
      earthRadiusKm * |lat i - lat j| / defaultWalkSpeedKmPerMin ≤
        distMatrix earthRadiusKm lat lon i j / defaultWalkSpeedKmPerMin := by
    intro i j
    rw [distMatrix_apply]
    exact div_le_div_of_nonneg_right
      (mul_abs_sub_le_haversineDist' earthRadiusKm_pos.le (hlat i) (hlat j))
      defaultWalkSpeedKmPerMin_pos.le
  have hcost03 : 2 ≤ Acost 0 3 := by
    have h1 : Acost 0 3 = distMatrix earthRadiusKm lat lon 0 3 / defaultWalkSpeedKmPerMin :=
      fusedCostRaw_connMatrix_of_not_adj Ttrain _ _ (by decide)
    have h2 := hwalk_ge 0 3
    have h3 : (2 : ℝ) ≤ earthRadiusKm * |lat 0 - lat 3| / defaultWalkSpeedKmPerMin := by
      norm_num [earthRadiusKm_def, defaultWalkSpeedKmPerMin_def, lat]
    linarith
  have hcost21 : 2 ≤ Acost 2 1 := by
    have h1 : Acost 2 1 = distMatrix earthRadiusKm lat lon 2 1 / defaultWalkSpeedKmPerMin :=
      fusedCostRaw_connMatrix_of_not_adj Ttrain _ _ (by decide)
    have h2 := hwalk_ge 2 1
    have h3 : (2 : ℝ) ≤ earthRadiusKm * |lat 2 - lat 1| / defaultWalkSpeedKmPerMin := by
      norm_num [earthRadiusKm_def, defaultWalkSpeedKmPerMin_def, lat]
    linarith
  have hdur : IsWithinDuration Acost 30 Kstar := by
    rw [isWithinDuration_iff]
    intro i j hij
    by_cases h01 : i = 0 ∧ j = 1
    · rcases h01 with ⟨rfl, rfl⟩; linarith
    · by_cases h23 : i = 2 ∧ j = 3
      · rcases h23 with ⟨rfl, rfl⟩; linarith
      · simp [Kstar, h01, h23]
  have hmem_feas : Kstar ∈ evacuationFeasibleSet Jhat Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((isEvacuationFeasible_def _ _ _ _).mpr ⟨hF, hCap, hDS.1, hDS.2⟩)
  have hmem_dur : Kstar ∈ durationFeasibleSet Jhat Y X Acost 30 :=
    (mem_durationFeasibleSet_iff _ _ _ _ _ _).mpr
      ⟨(mem_evacuationFeasibleSet_iff _ _ _ _).mp hmem_feas, hdur⟩
  have hsumAK_star : sumAK Acost Kstar = 116976 := by
    rw [sumAK_eq_sum]; norm_num [Fin.sum_univ_four, Kstar, hcost01, hcost23]
  have hmin_sum : IsMinOn (sumAK Acost) (evacuationFeasibleSet Jhat Y X) Kstar := by
    rw [isMinOn_iff]
    intro K hK
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK) with ⟨hFK, _, hDK, hSK⟩
    have hnn : ∀ i j, 0 ≤ K i j := apply_nonneg_of_status hJ hDK hSK
    have h2le : ∀ i, Jhat i 0 = 1 → ∀ j, Jhat j 0 = 0 → 2 * K i j ≤ Acost i j * K i j := by
      intro i hi j hj
      refine mul_le_mul_of_nonneg_right ?_ (hnn i j)
      fin_cases i <;> fin_cases j <;> dsimp only at * <;> simp [Jhat] at hi hj
      · exact hcost01.ge
      · exact hcost03
      · exact hcost21
      · exact hcost23.ge
    have htotK : sumK K = 58488 := by
      rw [sumK_eq_affectedVolume hFK, affectedVolume_def]
      norm_num [Fin.sum_univ_four, Jhat, Y]
    have hsum_blk : (∑ i with Jhat i 0 = 1, ∑ j with Jhat j 0 = 0, K i j) = 58488 := by
      have h1 := sumAK_eq_blocked_sum (Acost := Matrix.of 1) hJ hDK hSK
      have h2 : sumAK (Matrix.of 1) K = sumK K := by simp
      rw [h2, htotK] at h1
      simpa using h1.symm
    rw [hsumAK_star, sumAK_eq_blocked_sum hJ hDK hSK]
    have hcalc :
        2 * (∑ i with Jhat i 0 = 1, ∑ j with Jhat j 0 = 0, K i j) ≤
          ∑ i with Jhat i 0 = 1, ∑ j with Jhat j 0 = 0, Acost i j * K i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦
        h2le i (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).2
    linarith
  have hopt : IsEvacuationOptimal Jhat Y X Acost defaultEpsilon Kstar :=
    (isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ (fun i ↦ (hY_pos i).le) defaultEpsilon_pos
      hmem_feas).mpr hmin_sum
  have hthresh : IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon Kstar :=
    isThresholdedEvacuationOptimal_of_isEvacuationOptimal hJ (fun i ↦ (hY_pos i).le) hAcost_nn
      defaultEpsilon_pos hmem_dur hopt
  have hne_top : extendedEvacuationObj Acost 30 defaultEpsilon Kstar ≠ ⊤ :=
    (extendedEvacuationObj_ne_top_iff Acost 30 defaultEpsilon_pos
      (apply_nonneg_of_status hJ hDS.1 hDS.2)).mpr hdur
  have hsumK : sumK Kstar = 58488 := by
    rw [sumK_eq_affectedVolume hF, affectedVolume_def]
    norm_num [Fin.sum_univ_four, Jhat, Y]
  have hsumK_pos : 0 < sumK Kstar := by linarith
  have hatt_pos : 0 < att Acost Kstar := by rw [att_def, hsumAK_star, hsumK]; norm_num
  have hatt_le : att Acost Kstar ≤ 30 :=
    att_le_Tlm_of_isWithinDuration (apply_nonneg_of_status hJ hDS.1 hDS.2) hsumK_pos hdur
  exact ⟨G, inferInstance, lat, lon, Ttrain, Jhat, Y, X, Kstar, hlat, hlon, hinj, hcard, rfl,
    hY_pos, hmem_feas, hthresh, hne_top, hsumK_pos, hatt_pos, hatt_le⟩

/-- Concrete `4`-station separation witness showing why evaluating Equation (14) directly on
`thresholdedCostMatrix` (`IsThresholdedEvacuationOptimal`) strictly distinguishes duration-bounded
optimality from unthresholded optimality (`IsEvacuationOptimal`): `K_thresh` is the unique
thresholded optimizer (`att ≤ 30`) while `K_unthresh` is the unique unthresholded optimizer yet
incurs `extendedEvacuationObj = ⊤` due to routing across a `31 > 30` minute link. -/
theorem exists_thresholdedOptimal_ne_unthresholdedOptimal_witness :
    let Jhat : Matrix (Fin 4) (Fin 1) ℝ := blockedCol {0, 1}
    let Y : Matrix (Fin 4) (Fin 1) ℝ := colOfVec ![10, 10, 20, 20]
    let X : Matrix (Fin 4) (Fin 1) ℝ := colOfVec ![1.5, 1.5, 1.5, 1.5]
    let Acost : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 1, 10, 31], ![1, 0, 1, 30], ![10, 1, 0, 1], ![31, 30, 1, 0]]
    let K_thresh : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 10 else 0
    let K_unthresh : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 10 else 0
    (∀ i, 0 < Y i 0) ∧ (∀ i, 1 < X i 0) ∧ (∀ i j, 0 ≤ Acost i j) ∧ Acost.IsSymm ∧
      K_thresh ∈ evacuationFeasibleSet Jhat Y X ∧
      K_unthresh ∈ evacuationFeasibleSet Jhat Y X ∧
      IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon K_thresh ∧
      ¬ IsEvacuationOptimal Jhat Y X Acost defaultEpsilon K_thresh ∧
      IsEvacuationOptimal Jhat Y X Acost defaultEpsilon K_unthresh ∧
      ¬ IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon K_unthresh ∧
      extendedEvacuationObj Acost 30 defaultEpsilon K_unthresh = ⊤ := by
  dsimp only
  set Jhat : Matrix (Fin 4) (Fin 1) ℝ := blockedCol {0, 1}
  set Y : Matrix (Fin 4) (Fin 1) ℝ := colOfVec ![10, 10, 20, 20]
  set X : Matrix (Fin 4) (Fin 1) ℝ := colOfVec ![1.5, 1.5, 1.5, 1.5]
  set Acost : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 10, 31], ![1, 0, 1, 30], ![10, 1, 0, 1], ![31, 30, 1, 0]]
  set K_thresh : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 10 else 0
  set K_unthresh : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 10 else 0
  have hJ : IsBinaryCol Jhat := isBinaryCol_blockedCol {0, 1}
  have hY : ∀ i, 0 < Y i 0 := by intro i; fin_cases i <;> norm_num [Y]
  have hX : ∀ i, 1 < X i 0 := by intro i; fin_cases i <;> norm_num [X]
  have hA : ∀ i j, 0 ≤ Acost i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [Acost]
  have hAsymm : Acost.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Acost]
  have hDS_t : IsZeroDiag K_thresh ∧ IsStatusConsistent Jhat K_thresh := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨fun i j ↦ ?_, fun i j hi0 ↦ ?_, fun i j hj1 ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [K_thresh]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_thresh]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_thresh]
  have hF_t : IsFlowConserved Jhat Y K_thresh := by
    rw [isFlowConserved_iff_row_sum]
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, Jhat, Y, K_thresh]
  have hCap_t : IsCapacityFeasible Jhat Y X K_thresh := by
    rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS_t.1 hDS_t.2]
    intro j hj0
    fin_cases j
    · simp [Jhat] at hj0
    · simp [Jhat] at hj0
    · norm_num [Fin.sum_univ_four, Y, X, K_thresh]
    · norm_num [Fin.sum_univ_four, Y, X, K_thresh]
  have hmem_t : K_thresh ∈ evacuationFeasibleSet Jhat Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((isEvacuationFeasible_def _ _ _ _).mpr ⟨hF_t, hCap_t, hDS_t.1, hDS_t.2⟩)
  have hdur_t : IsWithinDuration Acost 30 K_thresh := by
    rw [isWithinDuration_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals norm_num [Acost] at hij
    all_goals norm_num [K_thresh]
  have hmem_dur_t : K_thresh ∈ durationFeasibleSet Jhat Y X Acost 30 :=
    (mem_durationFeasibleSet_iff _ _ _ _ _ _).mpr
      ⟨(mem_evacuationFeasibleSet_iff _ _ _ _).mp hmem_t, hdur_t⟩
  have hDS_u : IsZeroDiag K_unthresh ∧ IsStatusConsistent Jhat K_unthresh := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨fun i j ↦ ?_, fun i j hi0 ↦ ?_, fun i j hj1 ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [K_unthresh]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_unthresh]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, K_unthresh]
  have hF_u : IsFlowConserved Jhat Y K_unthresh := by
    rw [isFlowConserved_iff_row_sum]
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, Jhat, Y, K_unthresh]
  have hCap_u : IsCapacityFeasible Jhat Y X K_unthresh := by
    rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS_u.1 hDS_u.2]
    intro j hj0
    fin_cases j
    · simp [Jhat] at hj0
    · simp [Jhat] at hj0
    · norm_num [Fin.sum_univ_four, Y, X, K_unthresh]
    · norm_num [Fin.sum_univ_four, Y, X, K_unthresh]
  have hmem_u : K_unthresh ∈ evacuationFeasibleSet Jhat Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((isEvacuationFeasible_def _ _ _ _).mpr ⟨hF_u, hCap_u, hDS_u.1, hDS_u.2⟩)
  have hdur_u : ¬ IsWithinDuration Acost 30 K_unthresh := by
    intro hW
    have h03 : K_unthresh 0 3 = 0 := isWithinDuration_iff.mp hW 0 3 (by norm_num [Acost])
    norm_num [K_unthresh] at h03
  have htop_u : extendedEvacuationObj Acost 30 defaultEpsilon K_unthresh = ⊤ :=
    extendedEvacuationObj_eq_top_of_not_isWithinDuration Acost 30 defaultEpsilon
      (apply_nonneg_of_status hJ hDS_u.1 hDS_u.2) hdur_u
  have hthresh_t : IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon K_thresh := by
    refine (isThresholdedEvacuationOptimal_iff_isMinOn_sumAK hJ (fun i ↦ (hY i).le) hA
      defaultEpsilon_pos ⟨K_thresh, hmem_dur_t⟩ hmem_t).mpr ⟨hmem_dur_t, ?_⟩
    rw [isMinOn_iff]
    intro K hK
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK).1 with ⟨hFK, hCapK, hDK, hSK⟩
    have hWK : IsWithinDuration Acost 30 K :=
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK).2
    have hK03 : K 0 3 = 0 := isWithinDuration_iff.mp hWK 0 3 (by norm_num [Acost])
    have hK00 : K 0 0 = 0 := (isZeroDiag_def K).mp hDK 0
    have hK01 : K 0 1 = 0 := apply_eq_zero_of_blocked_right hDK hSK 0 (by simp [Jhat])
    have hrow0 : K 0 0 + K 0 1 + K 0 2 + K 0 3 = 10 := by
      simpa [Fin.sum_univ_four, Y, add_assoc] using
        row_sum_eq_of_blocked hFK (i := 0) (by simp [Jhat])
    have hK02 : K 0 2 = 10 := by linarith
    have hKnn : ∀ i j, 0 ≤ K i j := apply_nonneg_of_status hJ hDK hSK
    have hcap2 : K 0 2 + K 1 2 + K 2 2 + K 3 2 ≤ 10 := by
      have hc := (isCapacityFeasible_iff_inflow_le_spare hJ hDK hSK).mp hCapK 2 (by simp [Jhat])
      simp only [Fin.sum_univ_four, add_assoc] at hc
      norm_num [Y, X] at hc
      linarith
    have hK12 : K 1 2 = 0 := by linarith [hKnn 1 2, hKnn 2 2, hKnn 3 2]
    have hK10 : K 1 0 = 0 := apply_eq_zero_of_blocked_right hDK hSK 1 (by simp [Jhat])
    have hK11 : K 1 1 = 0 := (isZeroDiag_def K).mp hDK 1
    have hrow1 : K 1 0 + K 1 1 + K 1 2 + K 1 3 = 10 := by
      simpa [Fin.sum_univ_four, Y, add_assoc] using
        row_sum_eq_of_blocked hFK (i := 1) (by simp [Jhat])
    have hK13 : K 1 3 = 10 := by linarith
    have hsum_t : sumAK Acost K_thresh = 400 := by
      rw [sumAK_eq_sum]; norm_num [Fin.sum_univ_four, Acost, K_thresh]
    have hsum_K : sumAK Acost K = 400 := by
      rw [sumAK_eq_blocked_sum hJ hDK hSK]
      have hB : (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1) = {0, 1} := by
        ext i; fin_cases i <;> simp [Jhat]
      have hN : (Finset.univ.filter fun j : Fin 4 ↦ Jhat j 0 = 0) = {2, 3} := by
        ext j; fin_cases j <;> simp [Jhat]
      rw [hB, hN]
      simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), hK02, hK03, hK12, hK13]
      norm_num [Acost]
    linarith
  have hsum_t : sumAK Acost K_thresh = 400 := by
    rw [sumAK_eq_sum]; norm_num [Fin.sum_univ_four, Acost, K_thresh]
  have hsum_u : sumAK Acost K_unthresh = 320 := by
    rw [sumAK_eq_sum]; norm_num [Fin.sum_univ_four, Acost, K_unthresh]
  have hopt_u : IsEvacuationOptimal Jhat Y X Acost defaultEpsilon K_unthresh := by
    refine (isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ (fun i ↦ (hY i).le) defaultEpsilon_pos
      hmem_u).mpr ?_
    rw [isMinOn_iff]
    intro K hK
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK) with ⟨hFK, hCapK, hDK, hSK⟩
    have hKnn : ∀ i j, 0 ≤ K i j := apply_nonneg_of_status hJ hDK hSK
    have hK00 : K 0 0 = 0 := (isZeroDiag_def K).mp hDK 0
    have hK01 : K 0 1 = 0 := apply_eq_zero_of_blocked_right hDK hSK 0 (by simp [Jhat])
    have hK10 : K 1 0 = 0 := apply_eq_zero_of_blocked_right hDK hSK 1 (by simp [Jhat])
    have hK11 : K 1 1 = 0 := (isZeroDiag_def K).mp hDK 1
    have hrow0 : K 0 2 + K 0 3 = 10 := by
      have h := row_sum_eq_of_blocked hFK (i := 0) (by simp [Jhat])
      simp only [Fin.sum_univ_four, hK00, hK01, zero_add] at h
      simpa [Y] using h
    have hrow1 : K 1 2 + K 1 3 = 10 := by
      have h := row_sum_eq_of_blocked hFK (i := 1) (by simp [Jhat])
      simp only [Fin.sum_univ_four, hK10, hK11, zero_add] at h
      simpa [Y] using h
    have hcap2 : K 0 2 + K 1 2 ≤ 10 := by
      have hc := (isCapacityFeasible_iff_inflow_le_spare hJ hDK hSK).mp hCapK 2 (by simp [Jhat])
      have h22 : K 2 2 = 0 := (isZeroDiag_def K).mp hDK 2
      have h32 : K 3 2 = 0 := apply_eq_zero_of_normal_left hDK hSK (by simp [Jhat]) 2
      simp only [Fin.sum_univ_four, h22, h32, add_zero] at hc
      linarith [show (X 2 0 - 1) * Y 2 0 = 10 by norm_num [X, Y]]
    have hsum_K : sumAK Acost K = 10 * K 0 2 + 31 * K 0 3 + K 1 2 + 30 * K 1 3 := by
      rw [sumAK_eq_blocked_sum hJ hDK hSK]
      have hB : (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1) = {0, 1} := by
        ext i; fin_cases i <;> simp [Jhat]
      have hN : (Finset.univ.filter fun j : Fin 4 ↦ Jhat j 0 = 0) = {2, 3} := by
        ext j; fin_cases j <;> simp [Jhat]
      rw [hB, hN]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num [Acost]
      ring
    linarith [hKnn 0 2, hKnn 0 3, hKnn 1 2, hKnn 1 3]
  have hnot_opt_t : ¬ IsEvacuationOptimal Jhat Y X Acost defaultEpsilon K_thresh := by
    intro hopt_t
    have hmin_t : IsMinOn (sumAK Acost) (evacuationFeasibleSet Jhat Y X) K_thresh :=
      (isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ (fun i ↦ (hY i).le) defaultEpsilon_pos
        hmem_t).mp hopt_t
    have hle := isMinOn_iff.mp hmin_t K_unthresh hmem_u
    linarith
  have hnot_thresh_u :
      ¬ IsThresholdedEvacuationOptimal Jhat Y X Acost 30 defaultEpsilon K_unthresh := by
    intro hthresh_u
    have hdur_mem :=
      ((isThresholdedEvacuationOptimal_iff_isMinOn_durationFeasibleSet hJ (fun i ↦ (hY i).le) hA
        defaultEpsilon_pos ⟨K_thresh, hmem_dur_t⟩ hmem_u).mp hthresh_u).1
    exact hdur_u ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hdur_mem).2
  exact ⟨hY, hX, hA, hAsymm, hmem_t, hmem_u, hthresh_t, hnot_opt_t, hopt_u, hnot_thresh_u, htop_u⟩

end Papers.arxiv_2503_05078

end
