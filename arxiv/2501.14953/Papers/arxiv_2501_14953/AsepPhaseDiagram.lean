module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs

import Papers.arxiv_2501_14953.AsepNormalization
import Papers.arxiv_2501_14953.DyckLimits
import Papers.arxiv_2501_14953.DyckLocus
import Papers.arxiv_2501_14953.DyckPaths
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Open-Boundary TASEP Phase Diagram, Thermodynamic Limit, and Critical Curves

Formalization of the ASEP phase diagram, thermodynamic free-energy limit, critical Yang--Lee zero
loci, and electrostatic boundary matching from Sections 6--7 of `arXiv:2501.14953v1`
(Equations (60)--(64) and Figures `ASEPphase`, `fig:beta34`, `fig:beta14`):

1. **Phase diagram and boundary continuity (Eq. (61), Fig. `ASEPphase`)**:
   `asepFreeEnergy_symm`, `asepFreeEnergy_lowDensity`, `asepFreeEnergy_highDensity`,
   `asepFreeEnergy_maximalCurrent`, `asepFreeEnergy_eq_on_secondOrder_alpha`,
   `asepFreeEnergy_eq_on_secondOrder_beta`, `asepFreeEnergy_eq_on_firstOrder`,
   `classifyAsepPhase_*`, `asepCriticalAlpha_ge_half`, `asepCriticalAlpha_lt_half`.
2. **Thermodynamic free-energy limit (repaired Eq. (60), Eq. (61))**:
   `asepFreeEnergy_eq_max_dyck` and `asepFreeEnergy_tendsto` proving
   `lim_{N → ∞} (ln Z_N(α, β)) / N = F(α, β)` for all `α, β > 0`.
3. **Critical zero loci, impact angle, and critical density (Section 6)**:
   `asepSecondOrderCurve_norm_eq`, `asepFirstOrderCurve_norm_eq`,
   `asepFirstOrderCurve_at_zero`, `asepFirstOrderCurve_hasDerivAt_zero`,
   `asepFirstOrderCriticalDensity`, `asepFirstOrderCriticalDensity_eq`,
   `asepFirstOrderCriticalDensity_quarter`.
4. **Electrostatic matching across phase boundaries (Section 7, Eqs. (62)--(64))**:
   `asepElectrostatic_secondOrder_match`, `asepElectrostatic_firstOrder_match`.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Section 6
  (lines 686--754) and Section 7, Equations (60)--(64) (lines 758--802).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators
open Filter

/-! ### 1. Phase Regions, Boundary Continuity, and Critical Point -/

/-- Symmetry `F(α, β) = F(β, α)` of the ASEP thermodynamic free energy. -/
theorem asepFreeEnergy_symm (α β : ℝ) : asepFreeEnergy α β = asepFreeEnergy β α := by
  simp only [asepFreeEnergy_def]
  by_cases h1 : α ≤ β ∧ α ≤ 1 / 2 <;> by_cases h2 : β ≤ α ∧ β ≤ 1 / 2
  · obtain rfl : α = β := le_antisymm h1.1 h2.1
    rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]

/-- Thermodynamic free energy `F_1 = -ln(α(1 - α))` in the low-density phase
(`0 < α < β`, `α < 1/2`; Equation (61) `\label{eq:fsdef}` of `arXiv:2501.14953v1`). -/
theorem asepFreeEnergy_lowDensity {α β : ℝ} (hαβ : α < β) (hα : α < 1 / 2) :
    asepFreeEnergy α β = -Real.log (α * (1 - α)) := by
  simp only [asepFreeEnergy_def, le_of_lt hαβ, le_of_lt hα, and_self, ↓reduceIte]

/-- Thermodynamic free energy `F_2 = -ln(β(1 - β))` in the high-density phase
(`0 < β < α`, `β < 1/2`; Equation (61) `\label{eq:fsdef}` of `arXiv:2501.14953v1`). -/
theorem asepFreeEnergy_highDensity {α β : ℝ} (hβα : β < α) (hβ : β < 1 / 2) :
    asepFreeEnergy α β = -Real.log (β * (1 - β)) := by
  simp only [asepFreeEnergy_def, not_le.mpr hβα, false_and, ↓reduceIte, le_of_lt hβα,
    le_of_lt hβ, and_self]

/-- Thermodynamic free energy `F_3 = -ln(1/4)` in the maximal-current phase
(`α > 1/2`, `β > 1/2`; Equation (61) `\label{eq:fsdef}` of `arXiv:2501.14953v1`). -/
theorem asepFreeEnergy_maximalCurrent {α β : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β) :
    asepFreeEnergy α β = -Real.log (1 / 4) := by
  simp only [asepFreeEnergy_def, not_le.mpr hα, and_false, ↓reduceIte, not_le.mpr hβ]

/-- Continuity of the ASEP free energy along the second-order transition line `α = 1/2`,
`β ≥ 1/2` (`F_1 = F_3`; Equation (61) `\label{eq:fsdef}`, Eq. (62)). -/
theorem asepFreeEnergy_eq_on_secondOrder_alpha {β : ℝ} (hβ : 1 / 2 ≤ β) :
    asepFreeEnergy (1 / 2) β = -Real.log (1 / 4) := by
  simp only [asepFreeEnergy_def, hβ, le_rfl, and_self, ↓reduceIte]; norm_num

/-- Continuity of the ASEP free energy along the second-order transition line `β = 1/2`,
`α ≥ 1/2` (`F_2 = F_3`; Equation (61) `\label{eq:fsdef}`, Eq. (63)). -/
theorem asepFreeEnergy_eq_on_secondOrder_beta {α : ℝ} (hα : 1 / 2 ≤ α) :
    asepFreeEnergy α (1 / 2) = -Real.log (1 / 4) := by
  rw [asepFreeEnergy_symm, asepFreeEnergy_eq_on_secondOrder_alpha hα]

/-- Continuity of the ASEP free energy along the first-order coexistence line `α = β ≤ 1/2`
(`F_1 = F_2`; Equation (61) `\label{eq:fsdef}`, Eq. (64)). -/
theorem asepFreeEnergy_eq_on_firstOrder {α : ℝ} (hα : α ≤ 1 / 2) :
    asepFreeEnergy α α = -Real.log (α * (1 - α)) := by
  simp only [asepFreeEnergy_def, le_rfl, hα, and_self, ↓reduceIte]

/-- Phase classification in the low-density region (`α < β`, `α < 1/2`; Fig. `ASEPphase`). -/
theorem classifyAsepPhase_lowDensity {α β : ℝ} (hαβ : α < β) (hα : α < 1 / 2) :
    classifyAsepPhase α β = AsepPhase.lowDensity := by
  simp only [classifyAsepPhase_def, hαβ, hα, and_self, ↓reduceIte]

/-- Phase classification in the high-density region (`β < α`, `β < 1/2`; Fig. `ASEPphase`). -/
theorem classifyAsepPhase_highDensity {α β : ℝ} (hβα : β < α) (hβ : β < 1 / 2) :
    classifyAsepPhase α β = AsepPhase.highDensity := by
  simp only [classifyAsepPhase_def, hβα, hβ, and_self, not_lt.mpr hβα.le, false_and, ↓reduceIte]

/-- Phase classification in the maximal-current region (`α > 1/2`, `β > 1/2`; Fig. `ASEPphase`). -/
theorem classifyAsepPhase_maximalCurrent {α β : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β) :
    classifyAsepPhase α β = AsepPhase.maximalCurrent := by
  simp only [classifyAsepPhase_def, hα, hβ, and_self, not_lt.mpr hα.le, not_lt.mpr hβ.le,
    and_false, ↓reduceIte]

/-- Phase classification along the first-order coexistence line `α = β ≤ 1/2`. -/
theorem classifyAsepPhase_boundary_firstOrder {α : ℝ} (hα : α ≤ 1 / 2) :
    classifyAsepPhase α α = AsepPhase.boundary := by
  simp only [classifyAsepPhase_def, lt_irrefl, false_and, ↓reduceIte, not_lt.mpr hα]

/-- Phase classification along the second-order boundary line `α = 1/2`, `β ≥ 1/2`. -/
theorem classifyAsepPhase_boundary_secondOrder_alpha {β : ℝ} (hβ : 1 / 2 ≤ β) :
    classifyAsepPhase (1 / 2) β = AsepPhase.boundary := by
  simp only [classifyAsepPhase_def, lt_irrefl, and_false, ↓reduceIte, not_lt.mpr hβ, false_and]

/-- Phase classification along the second-order boundary line `β = 1/2`, `α ≥ 1/2`. -/
theorem classifyAsepPhase_boundary_secondOrder_beta {α : ℝ} (hα : 1 / 2 ≤ α) :
    classifyAsepPhase α (1 / 2) = AsepPhase.boundary := by
  simp only [classifyAsepPhase_def, not_lt.mpr hα, and_false, ↓reduceIte, lt_irrefl]

/-- Critical transition point `α_{cr}(β) = 1/2` for `β ≥ 1/2` (Section 6). -/
theorem asepCriticalAlpha_ge_half {β : ℝ} (hβ : 1 / 2 ≤ β) : asepCriticalAlpha β = 1 / 2 := by
  rw [asepCriticalAlpha_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβ h)]

/-- Critical transition point `α_{cr}(β) = β` for `β < 1/2` (Section 6). -/
theorem asepCriticalAlpha_lt_half {β : ℝ} (hβ : β < 1 / 2) : asepCriticalAlpha β = β := by
  rw [asepCriticalAlpha_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hβ))]

/-! ### 2. Thermodynamic Limit `F(α, β) = lim_{N → ∞} (ln Z_N(α, β)) / N` -/

private lemma dyckThermoPotential_re_of_pos {v : ℝ} (hv : 0 < v) :
    (dyckThermoPotential v).re =
      if v ≤ 1 / 2 then -Real.log (v * (1 - v)) else -Real.log (1 / 4) := by
  by_cases hv_lt : v < 1 / 2
  · have hv_le : v ≤ 1 / 2 := hv_lt.le
    have hpos : 0 < v * (1 - v) := mul_pos hv (by linarith)
    have hreal : (v : ℂ) * (1 - (v : ℂ)) = ((v * (1 - v) : ℝ) : ℂ) := by push_cast; ring
    have hnorm : ‖(v : ℂ) * (1 - (v : ℂ))‖ < 1 / 4 := by
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hpos.le]; nlinarith
    rw [dyckThermoPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hv_lt, hnorm⟩ h),
      hreal, ← Complex.ofReal_log hpos.le, Complex.neg_re, Complex.ofReal_re,
      ite_eq_left_iff.mpr (fun h ↦ absurd hv_le h)]
  · have hv_ge : 1 / 2 ≤ v := not_lt.mp hv_lt
    have hlog4 : Real.log 4 = -Real.log (1 / 4) := by
      rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv, neg_neg]
    rw [dyckThermoPotential_def,
      ite_eq_right_iff.mpr (fun h ↦ by simp only [Complex.ofReal_re] at h; linarith [h.1]),
      Complex.ofReal_re, hlog4]
    by_cases hv_eq : v = 1 / 2
    · subst hv_eq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦
        absurd h (not_le.mpr (lt_of_le_of_ne hv_ge (Ne.symm hv_eq))))]

private lemma neg_log_quad_le_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    -Real.log (y * (1 - y)) ≤ -Real.log (x * (1 - x)) := by
  have hxpos : 0 < x * (1 - x) := mul_pos hx (by linarith)
  have hle : x * (1 - x) ≤ y * (1 - y) := by nlinarith
  exact neg_le_neg (Real.log_le_log hxpos hle)

private lemma neg_log_quarter_le_of_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 / 4) ≤ -Real.log (x * (1 - x)) := by
  have h := neg_log_quad_le_of_le hx hx1 le_rfl
  rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num] at h

/-- Identification of the ASEP thermodynamic free energy with the maximum of the two boundary
Dyck-walk thermodynamic potentials: `F(α, β) = max (Re ψ_D(α)) (Re ψ_D(β))` for all `α, β > 0`. -/
theorem asepFreeEnergy_eq_max_dyck {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    asepFreeEnergy α β = max (dyckThermoPotential α).re (dyckThermoPotential β).re := by
  rw [asepFreeEnergy_def, dyckThermoPotential_re_of_pos hα, dyckThermoPotential_re_of_pos hβ]
  by_cases h1 : α ≤ β ∧ α ≤ 1 / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1.2 h)]
    by_cases hβ1 : β ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hβ1 h)]
      exact (max_eq_left (neg_log_quad_le_of_le hα h1.1 hβ1)).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ1)]
      exact (max_eq_left (neg_log_quarter_le_of_le hα h1.2)).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : β ≤ α ∧ β ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2.2 h)]
      by_cases hα1 : α ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα1 h)]
        exact (max_eq_right (neg_log_quad_le_of_le hβ h2.1 hα1)).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα1)]
        exact (max_eq_right (neg_log_quarter_le_of_le hβ h2.2)).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hα_gt : ¬ α ≤ 1 / 2 := fun hα1 ↦ by
        rcases le_total α β with hle | hle
        · exact h1 ⟨hle, hα1⟩
        · exact h2 ⟨hle, hle.trans hα1⟩
      have hβ_gt : ¬ β ≤ 1 / 2 := fun hβ1 ↦ by
        rcases le_total β α with hle | hle
        · exact h2 ⟨hle, hβ1⟩
        · exact h1 ⟨hle, hle.trans hβ1⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα_gt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hβ_gt), max_self]

private lemma dyck_partition_exp_bound {v r : ℝ} (hv : 0 < v)
    (hr : (dyckThermoPotential v).re < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ,
      (if s = 0 then (1 : ℝ)
       else (fixedParticlePartition (fun k ↦ (dyckExcursionWeight k : ℂ)) s (v⁻¹ : ℂ)).re) ≤
      C * Real.exp (r * (s : ℝ)) := by
  let ZD : ℕ → ℝ := fun s ↦
    if s = 0 then (1 : ℝ)
    else (fixedParticlePartition (fun k ↦ (dyckExcursionWeight k : ℂ)) s (v⁻¹ : ℂ)).re
  have hZD_pos : ∀ s : ℕ, 0 < ZD s := fun s ↦ by
    cases s with
    | zero => simp [ZD]
    | succ k =>
      simp only [ZD, Nat.succ_ne_zero, ↓reduceIte]
      exact fixedParticlePartition_dyck_pos (Nat.succ_pos k) hv
  have hev := (tendsto_order.1 (dyckThermoPotential_tendsto hv)).2 r hr
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp hev
  let S₁ : ℕ := max S₀ 1
  have hge : ∀ s : ℕ, S₁ ≤ s → ZD s ≤ Real.exp (r * (s : ℝ)) := fun s hs ↦ by
    have hs1 : 1 ≤ s := le_trans (le_max_right S₀ 1) hs
    have hs0 : S₀ ≤ s := le_trans (le_max_left S₀ 1) hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hlog := hS₀ s hs0
    have hZeq : ZD s =
        (fixedParticlePartition (fun k ↦ (dyckExcursionWeight k : ℂ)) s (v⁻¹ : ℂ)).re := by
      simp only [ZD, show s ≠ 0 by omega, ↓reduceIte]
    rw [← hZeq, div_lt_iff₀ hs_pos] at hlog
    exact ((Real.log_lt_iff_lt_exp (hZD_pos s)).mp hlog).le
  let C : ℝ := max 1 (∑ s ∈ Finset.range S₁, ZD s / Real.exp (r * (s : ℝ)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s ↦ ?_⟩
  by_cases hs : S₁ ≤ s
  · calc ZD s ≤ 1 * Real.exp (r * (s : ℝ)) := by rw [one_mul]; exact hge s hs
      _ ≤ C * Real.exp (r * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hmem : s ∈ Finset.range S₁ := Finset.mem_range.mpr (not_le.mp hs)
    have hle_sum : ZD s / Real.exp (r * (s : ℝ)) ≤ C :=
      le_trans (Finset.single_le_sum (f := fun k ↦ ZD k / Real.exp (r * (k : ℝ))) (fun k _ ↦
        div_nonneg (hZD_pos k).le (Real.exp_pos _).le) hmem) (le_max_right _ _)
    exact (div_le_iff₀ (Real.exp_pos _)).mp hle_sum

private lemma real_log_add_one_mul_div_tendsto_zero (C : ℝ) (hC : 0 < C) :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (((N + 1 : ℕ) : ℝ) * C ^ 2) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog_le : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := fun x hx ↦ by
    have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← Real.sq_sqrt hx.le]
      rw [Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hrt]
  have hsqrt_lim :
      Filter.Tendsto (fun N : ℕ ↦ 2 * Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹ +
        Real.log (C ^ 2) / (N : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 2 * Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
      have hinv :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using hinv.const_mul (2 * Real.sqrt 2)
    have h2 : Filter.Tendsto (fun N : ℕ ↦ Real.log (C ^ 2) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  have hlow_lim :
      Filter.Tendsto (fun N : ℕ ↦ Real.log (C ^ 2) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hsqrt_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 N
    rw [Real.log_mul (by positivity) (by positivity), add_div]
    exact le_add_of_nonneg_left (div_nonneg (Real.log_nonneg hN1) hNpos.le)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have hlog1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (N : ℝ) := by
      have h1 := hlog_le ((N + 1 : ℕ) : ℝ) (by positivity)
      have h2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt hN1_le
      linarith
    have hdiv1 : Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ) ≤
        2 * Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹ := by
      rw [div_le_iff₀ hNpos]
      calc Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (N : ℝ) := hlog1
        _ = 2 * Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) := by
            have hsq : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) :=
              calc (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ)
                  = (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
                      rw [Real.mul_self_sqrt hNpos.le]
                _ = Real.sqrt (N : ℝ) := by
                      rw [← mul_assoc, inv_mul_cancel₀ hrtN.ne', one_mul]
            rw [mul_assoc (2 * Real.sqrt 2), hsq, mul_assoc]
    rw [Real.log_mul (by positivity) (by positivity), add_div]
    linarith [hdiv1]

/-- Thermodynamic limit `lim_{N → ∞} (ln Z_N(α, β)) / N = F(α, β)` across all phases for all
`α > 0`, `β > 0` (repaired Eq. (60) and Eq. (61) of `arXiv:2501.14953v1`). -/
theorem asepFreeEnergy_tendsto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (fun N : ℕ ↦ Real.log (asepNormPoly N α β).re / (N : ℝ))
      Filter.atTop (nhds (asepFreeEnergy α β)) := by
  let wD : ℕ → ℂ := fun s ↦ (dyckExcursionWeight s : ℂ)
  let ZD : ℝ → ℕ → ℝ := fun v s ↦
    if s = 0 then (1 : ℝ) else (fixedParticlePartition wD s (v⁻¹ : ℂ)).re
  have hZD_pos : ∀ {v : ℝ}, 0 < v → ∀ s : ℕ, 0 < ZD v s := fun hv s ↦ by
    cases s with
    | zero => simp [ZD]
    | succ k =>
      simp only [ZD, Nat.succ_ne_zero, ↓reduceIte]
      exact fixedParticlePartition_dyck_pos (Nat.succ_pos k) hv
  have hlower : ∀ {N : ℕ}, 1 ≤ N → max (ZD α N) (ZD β N) ≤ (asepNormPoly N α β).re :=
      fun {N} hN ↦ by
    rw [asepNormPoly_re_eq_dyck_conv hN α β]
    refine max_le ?_ ?_
    · have hNmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
      have hterm : ZD α N = ZD α N * ZD β (N - N) := by simp [ZD]
      rw [hterm]
      exact Finset.single_le_sum (fun s _ ↦
        mul_nonneg (hZD_pos hα s).le (hZD_pos hβ (N - s)).le) hNmem
    · have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
      have hterm : ZD β N = ZD α 0 * ZD β (N - 0) := by simp [ZD]
      rw [hterm]
      exact Finset.single_le_sum (fun s _ ↦
        mul_nonneg (hZD_pos hα s).le (hZD_pos hβ (N - s)).le) h0mem
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [asepFreeEnergy_eq_max_dyck hα hβ, lt_max_iff] at ha
    rcases ha with ha_α | ha_β
    · have hev := (tendsto_order.1 (dyckThermoPotential_tendsto hα)).1 a ha_α
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hNa hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hZ_eq : ZD α N = (fixedParticlePartition wD N (α⁻¹ : ℂ)).re := by
        simp only [ZD, show N ≠ 0 by omega, ↓reduceIte]
      have hlog : Real.log (ZD α N) ≤ Real.log (asepNormPoly N α β).re :=
        Real.log_le_log (hZD_pos hα N) (le_trans (le_max_left _ _) (hlower hN1))
      rw [← hZ_eq] at hNa
      exact lt_of_lt_of_le hNa (div_le_div_of_nonneg_right hlog hNpos.le)
    · have hev := (tendsto_order.1 (dyckThermoPotential_tendsto hβ)).1 a ha_β
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hNb hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hZ_eq : ZD β N = (fixedParticlePartition wD N (β⁻¹ : ℂ)).re := by
        simp only [ZD, show N ≠ 0 by omega, ↓reduceIte]
      have hlog : Real.log (ZD β N) ≤ Real.log (asepNormPoly N α β).re :=
        Real.log_le_log (hZD_pos hβ N) (le_trans (le_max_right _ _) (hlower hN1))
      rw [← hZ_eq] at hNb
      exact lt_of_lt_of_le hNb (div_le_div_of_nonneg_right hlog hNpos.le)
  · let F := asepFreeEnergy α β
    let δ : ℝ := (b - F) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let r : ℝ := F + δ
    have hmax : F = max (dyckThermoPotential α).re (dyckThermoPotential β).re :=
      asepFreeEnergy_eq_max_dyck hα hβ
    have hrα : (dyckThermoPotential α).re < r := by
      dsimp [r]; linarith [le_max_left (dyckThermoPotential α).re (dyckThermoPotential β).re, hmax]
    have hrβ : (dyckThermoPotential β).re < r := by
      dsimp [r]; linarith [le_max_right (dyckThermoPotential α).re (dyckThermoPotential β).re, hmax]
    obtain ⟨Cα, hCα_pos, hCα⟩ := dyck_partition_exp_bound hα hrα
    obtain ⟨Cβ, hCβ_pos, hCβ⟩ := dyck_partition_exp_bound hβ hrβ
    let C : ℝ := max Cα Cβ
    have hC_pos : 0 < C := lt_of_lt_of_le hCα_pos (le_max_left _ _)
    have hlim_err := (tendsto_order.1
      (real_log_add_one_mul_div_tendsto_zero C hC_pos)).2 δ hδ
    filter_upwards [hlim_err, Filter.eventually_ge_atTop 1] with N hNerr hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hsum_le : (asepNormPoly N α β).re ≤
        ((N + 1 : ℕ) : ℝ) * C ^ 2 * Real.exp (r * (N : ℝ)) := by
      rw [asepNormPoly_re_eq_dyck_conv hN1 α β]
      have hterm_le : ∀ s₁ ∈ Finset.range (N + 1),
          ZD α s₁ * ZD β (N - s₁) ≤ C ^ 2 * Real.exp (r * (N : ℝ)) := fun s₁ hs₁ ↦ by
        have hs₁_le : s₁ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
        have h1 : ZD α s₁ ≤ C * Real.exp (r * (s₁ : ℝ)) :=
          le_trans (hCα s₁) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        have h2 : ZD β (N - s₁) ≤ C * Real.exp (r * ((N - s₁ : ℕ) : ℝ)) :=
          le_trans (hCβ (N - s₁))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        calc ZD α s₁ * ZD β (N - s₁)
            ≤ (C * Real.exp (r * (s₁ : ℝ))) * (C * Real.exp (r * ((N - s₁ : ℕ) : ℝ))) :=
                mul_le_mul h1 h2 (hZD_pos hβ _).le (by positivity)
          _ = C ^ 2 * Real.exp (r * (N : ℝ)) := by
              rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, ← mul_add, ← Nat.cast_add,
                Nat.add_sub_of_le hs₁_le]
      calc ∑ s₁ ∈ Finset.range (N + 1), ZD α s₁ * ZD β (N - s₁)
          ≤ ∑ _s₁ ∈ Finset.range (N + 1), C ^ 2 * Real.exp (r * (N : ℝ)) :=
              Finset.sum_le_sum hterm_le
        _ = ((N + 1 : ℕ) : ℝ) * C ^ 2 * Real.exp (r * (N : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    have hlog_le : Real.log (asepNormPoly N α β).re ≤
        Real.log (((N + 1 : ℕ) : ℝ) * C ^ 2) + r * (N : ℝ) := by
      have h1 := Real.log_le_log (asepNormPoly_pos hN1 hα hβ) hsum_le
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hdiv_le : Real.log (asepNormPoly N α β).re / (N : ℝ) ≤
        Real.log (((N + 1 : ℕ) : ℝ) * C ^ 2) / (N : ℝ) + r := by
      rw [div_le_iff₀ hNpos]
      calc Real.log (asepNormPoly N α β).re
          ≤ Real.log (((N + 1 : ℕ) : ℝ) * C ^ 2) + r * (N : ℝ) := hlog_le
        _ = (Real.log (((N + 1 : ℕ) : ℝ) * C ^ 2) / (N : ℝ) + r) * (N : ℝ) := by
            field_simp [hNpos.ne']
    linarith [hNerr, hdiv_le, show r + δ = b by dsimp [r, δ]; ring]

/-! ### 3. Critical Zero Loci, Impact Angles, and Critical Zero Density -/

/-- Second-order zero-locus modulus identity `|γ(s)(1 - γ(s))| = 1/4` along
`γ(s) = f_D(e^{i s} / 4)` (Section 6, Figure `fig:beta34` of `arXiv:2501.14953v1`). -/
theorem asepSecondOrderCurve_norm_eq (s : ℝ) :
    ‖dyckCriticalCurve s * (1 - dyckCriticalCurve s)‖ = 1 / 4 :=
  (dyckCriticalCurve_poly_eq s).2

/-- First-order zero-locus modulus identity `|γ_I(s)(1 - γ_I(s))| = β(1 - β)` along
`γ_I(s) = f_D(β(1 - β) e^{i s})` for `0 < β < 1/2` (Section 6, Figure `fig:beta14`). -/
theorem asepFirstOrderCurve_norm_eq {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) (s : ℝ) :
    ‖asepFirstOrderCurve β s * (1 - asepFirstOrderCurve β s)‖ = β * (1 - β) := by
  rw [asepFirstOrderCurve_apply, dyckExcursionGenFun_mul_one_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos hβ0 (by linarith)), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The first-order critical curve `γ_I(s)` meets the positive real axis at `γ_I(0) = β`
for `β ≤ 1/2`. -/
theorem asepFirstOrderCurve_at_zero {β : ℝ} (hβ : β ≤ 1 / 2) :
    asepFirstOrderCurve β 0 = (β : ℂ) := by
  rw [asepFirstOrderCurve_apply, dyckExcursionGenFun_apply,
    show 1 - 4 * (((β * (1 - β) : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) =
      (((1 - 2 * β) ^ 2 : ℝ) : ℂ) by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; push_cast; ring,
    ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * β)]
  push_cast; ring

/-- Orthogonal impact angle `π/2` of the first-order zero locus at the real transition point
`α_{cr} = β`: `γ_I'(0) = i β(1 - β) / (1 - 2β)` is purely imaginary with strictly positive
imaginary part for `0 < β < 1/2` (Section 6, line 744). -/
theorem asepFirstOrderCurve_hasDerivAt_zero {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    HasDerivAt (asepFirstOrderCurve β)
      (Complex.I * ((β * (1 - β) / (1 - 2 * β) : ℝ) : ℂ)) 0 ∧
    0 < β * (1 - β) / (1 - 2 * β) := by
  refine ⟨?_, div_pos (mul_pos hβ0 (by linarith)) (by linarith)⟩
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
  have h4 : HasDerivAt (fun s : ℝ ↦ 1 - 4 * (((β * (1 - β) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (s : ℂ)))) (-4 * (((β * (1 - β) : ℝ) : ℂ) * Complex.I)) 0 := by
    simpa using (((by simpa using h2.cexp :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) Complex.I 0).const_mul
      ((β * (1 - β) : ℝ) : ℂ)).const_mul (4 : ℂ)).const_sub 1
  have h0_val : 1 - 4 * (((β * (1 - β) : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) =
      (((1 - 2 * β) ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; push_cast; ring
  have hslit : 1 - 4 * (((β * (1 - β) : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) ∈
      Complex.slitPlane := by
    rw [h0_val, Complex.mem_slitPlane_iff]; left
    simp only [Complex.ofReal_re]; exact sq_pos_of_pos (by linarith)
  have h5 :=
    (HasDerivAt.cpow_const (hasDerivAt_id _) hslit (c := ((1 / 2 : ℝ) : ℂ))).comp (0 : ℝ) h4
  have h6 : HasDerivAt (asepFirstOrderCurve β) (-(((1 / 2 : ℝ) : ℂ) *
      (1 - 4 * (((β * (1 - β) : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))) ^
        (((1 / 2 : ℝ) : ℂ) - 1) * (-4 * (((β * (1 - β) : ℝ) : ℂ) * Complex.I))) / 2) 0 := by
    rw [show asepFirstOrderCurve β = fun s : ℝ ↦ (1 - (1 - 4 * (((β * (1 - β) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (s : ℂ)))) ^ ((1 / 2 : ℝ) : ℂ)) / 2 from
      funext fun s ↦ by simp [asepFirstOrderCurve_apply, dyckExcursionGenFun_apply]]
    simpa [Function.comp_def] using (h5.const_sub 1).div_const 2
  refine h6.congr_deriv ?_
  rw [h0_val, show (((1 / 2 : ℝ) : ℂ) - 1) = ((-1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    ← Complex.ofReal_cpow (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hne : ((1 - 2 * β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast; field_simp [hne]; ring

/-- Critical density of zeros `μ_{cr}(β) = (2π |γ_I'(0)|)⁻¹` at the first-order transition point
`α_{cr} = β` (`0 < β < 1/2`). -/
noncomputable def asepFirstOrderCriticalDensity (β : ℝ) : ℝ :=
  (2 * Real.pi * ‖deriv (asepFirstOrderCurve β) 0‖)⁻¹

@[simp]
theorem asepFirstOrderCriticalDensity_apply (β : ℝ) :
    asepFirstOrderCriticalDensity β =
      (2 * Real.pi * ‖deriv (asepFirstOrderCurve β) 0‖)⁻¹ := by rfl

/-- Exact critical zero density `μ_{cr}(β) = (1 - 2β) / (2π β(1 - β)) > 0` at the first-order
transition point `α_{cr} = β` for `0 < β < 1/2` (Section 6, line 753 of `arXiv:2501.14953v1`). -/
theorem asepFirstOrderCriticalDensity_eq {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    asepFirstOrderCriticalDensity β = (1 - 2 * β) / (2 * Real.pi * β * (1 - β)) ∧
      0 < asepFirstOrderCriticalDensity β := by
  obtain ⟨hd, hpos⟩ := asepFirstOrderCurve_hasDerivAt_zero hβ0 hβ
  rw [asepFirstOrderCriticalDensity_apply, hd.deriv,
    show ‖Complex.I * ((β * (1 - β) / (1 - 2 * β) : ℝ) : ℂ)‖ = β * (1 - β) / (1 - 2 * β) by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]]
  have hval : (2 * Real.pi * (β * (1 - β) / (1 - 2 * β)))⁻¹ =
      (1 - 2 * β) / (2 * Real.pi * β * (1 - β)) := by
    field_simp [ne_of_gt hβ0, show 1 - β ≠ 0 by linarith, show 1 - 2 * β ≠ 0 by linarith,
      Real.pi_ne_zero]
  exact ⟨hval, hval ▸ div_pos (by linarith)
    (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ0) (by linarith))⟩

/-- At `β = 1/4`, the critical zero density at the first-order transition point `α_{cr} = 1/4`
is `μ_{cr}(1/4) = 4 / (3π)` (Section 6, line 753 of `arXiv:2501.14953v1`). -/
theorem asepFirstOrderCriticalDensity_quarter :
    asepFirstOrderCriticalDensity (1 / 4) = 4 / (3 * Real.pi) := by
  rw [(asepFirstOrderCriticalDensity_eq (by norm_num) (by norm_num)).1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; norm_num

/-! ### 4. Electrostatic Potential Matching Across Phase Boundaries -/

/-- Electrostatic matching `Re ψ_1 = Re ψ_3` across the second-order transition boundary
(`|α(1 - α)| = 1/4`; Section 7, Equations (62)--(63) of `arXiv:2501.14953v1`). -/
theorem asepElectrostatic_secondOrder_match {α : ℂ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    -Real.log ‖α * (1 - α)‖ = -Real.log (1 / 4) ↔ ‖α * (1 - α)‖ = 1 / 4 := by
  have hne : α * (1 - α) ≠ 0 := mul_ne_zero hα0 (sub_ne_zero.mpr hα1.symm)
  rw [neg_inj]
  exact Real.log_injOn_pos.eq_iff (norm_pos_iff.mpr hne) (by norm_num)

/-- Electrostatic matching `Re ψ_1 = Re ψ_2` across the first-order coexistence boundary
(`|α(1 - α)| = |β(1 - β)|`; Section 7, Equation (64) of `arXiv:2501.14953v1`). -/
theorem asepElectrostatic_firstOrder_match {α β : ℂ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    -Real.log ‖α * (1 - α)‖ = -Real.log ‖β * (1 - β)‖ ↔ ‖α * (1 - α)‖ = ‖β * (1 - β)‖ := by
  have hα_ne : α * (1 - α) ≠ 0 := mul_ne_zero hα0 (sub_ne_zero.mpr hα1.symm)
  have hβ_ne : β * (1 - β) ≠ 0 := mul_ne_zero hβ0 (sub_ne_zero.mpr hβ1.symm)
  rw [neg_inj]
  exact Real.log_injOn_pos.eq_iff (norm_pos_iff.mpr hα_ne) (norm_pos_iff.mpr hβ_ne)

end Papers.arxiv_2501_14953
