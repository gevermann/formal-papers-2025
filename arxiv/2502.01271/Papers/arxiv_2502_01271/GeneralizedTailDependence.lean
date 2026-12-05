module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victory Idowu,
"On tail dependence parameters for non-continuous and autocorrelated margins",
arXiv:2502.01271 (v1), https://arxiv.org/abs/2502.01271.
Original paper copyright (c) 2025 Victory Idowu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2502.01271/README.md.
-/

public import PaperLib.Probability.Copula.GeneralSklar
public import Papers.arxiv_2502_01271.Preliminaries
public import Papers.arxiv_2502_01271.RegularVariation

import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Generalized Tail Dependence via Copula Volume

This module formalizes Section 3 (`\label{sec:c1b-generalizedtail}`) of Victory Idowu,
*On tail dependence parameters for non-continuous and autocorrelated margins*
(`arXiv:2502.01271v1`):

1. **Generalized upper and lower tail dependence** (`genUpperTailQuotient`,
   `genLowerTailQuotient`, `HasGenUpperTailDep`, `HasGenLowerTailDep`): volume-based tail
   quotients `V_C([t, 1] × [t, 1]) / (1 - t)` and `V_C([0, t] × [0, t]) / t` (Definition 5,
   Equations (5)–(6)), `[0, 1]` bounds, uniqueness, and equivalence with `Copula.HasUpperTailDep`
   and `Copula.HasLowerTailDep`.
2. **Equivalence on continuous margins** (`rectVol_lower_diag_eq`, `rectVol_upper_diag_eq`,
   `genUpperTailQuotient_eq_two_sub`, `genLowerTailQuotient_eq_div`,
   `hasGenUpperTailDep_iff_hasCondUpperTailDep`, `hasGenLowerTailDep_iff_hasCondLowerTailDep`):
   Lemma 3.1 (`main.tex:155-161`).
3. **Grid partition additivity and well-definedness** (`genLowerTailQuotient_eq_grid_sum`,
   `genUpperTailQuotient_eq_grid_sum`, `hasGenLowerTailDep_wellDefined`,
   `hasGenUpperTailDep_wellDefined`, `hasGenUpperTailDep_eq_of_isSklarCopula`,
   `hasGenLowerTailDep_eq_of_isSklarCopula`): Theorem 3.1 (`\label{def:c1b-bivaraite-defined1}`,
   `main.tex:163-198`).
4. **Generalized autocorrelation tail dependence** (`HasGenAutoTailDep`,
   `hasGenAutoTailDep_wellDefined`, `hasGenAutoTailDep_eq_of_isSklarCopula`,
   `hasGenAutoTailDep_iff_hasAutoTailDep`): Definition 6 and Lemma 3.2
   (`\label{lemma:c1b-autocorr}`, `main.tex:201-213`).
5. **Upper-quadrant survival volumes and bivariate regular variation** (`upperQuadrantVol`,
   `HasUpperTailDepFun`, `upperQuadrantVol_eq_grid_sum`,
   `prob_div_tailQuantile_gt_one_eq_upperQuadrantVol`,
   `prob_div_tailQuantile_gt_pareto_eq_upperQuadrantVol`,
   `hasUpperTailDepFun_at_one_iff_hasGenUpperTailDep`, `hasGenUpperTailDep_of_hasUpperTailDepFun`,
   `hasGenUpperTailDep_of_isNonStandardBivariateRV`): Theorem 3.2 and Equations (7)–(9)
   (`\label{eq:c1b-prob1}`, `main.tex:215-239`).

## Main declarations

* `Papers.«arxiv-2502.01271».genUpperTailQuotient`,
  `Papers.«arxiv-2502.01271».genLowerTailQuotient`,
  `Papers.«arxiv-2502.01271».HasGenUpperTailDep`,
  `Papers.«arxiv-2502.01271».HasGenLowerTailDep`,
  `Papers.«arxiv-2502.01271».hasGenUpperTailDep_iff_hasUpperTailDep`,
  `Papers.«arxiv-2502.01271».hasGenLowerTailDep_iff_hasLowerTailDep`.
* `Papers.«arxiv-2502.01271».hasGenUpperTailDep_iff_hasCondUpperTailDep`,
  `Papers.«arxiv-2502.01271».hasGenLowerTailDep_iff_hasCondLowerTailDep`.
* `Papers.«arxiv-2502.01271».genLowerTailQuotient_eq_grid_sum`,
  `Papers.«arxiv-2502.01271».genUpperTailQuotient_eq_grid_sum`,
  `Papers.«arxiv-2502.01271».hasGenLowerTailDep_wellDefined`,
  `Papers.«arxiv-2502.01271».hasGenUpperTailDep_wellDefined`,
  `Papers.«arxiv-2502.01271».hasGenUpperTailDep_eq_of_isSklarCopula`,
  `Papers.«arxiv-2502.01271».hasGenLowerTailDep_eq_of_isSklarCopula`.
* `Papers.«arxiv-2502.01271».HasGenAutoTailDep`,
  `Papers.«arxiv-2502.01271».hasGenAutoTailDep_wellDefined`,
  `Papers.«arxiv-2502.01271».hasGenAutoTailDep_eq_of_isSklarCopula`,
  `Papers.«arxiv-2502.01271».hasGenAutoTailDep_iff_hasAutoTailDep`.
* `Papers.«arxiv-2502.01271».upperQuadrantVol`,
  `Papers.«arxiv-2502.01271».HasUpperTailDepFun`,
  `Papers.«arxiv-2502.01271».upperQuadrantVol_eq_grid_sum`,
  `Papers.«arxiv-2502.01271».prob_div_tailQuantile_gt_one_eq_upperQuadrantVol`,
  `Papers.«arxiv-2502.01271».prob_div_tailQuantile_gt_pareto_eq_upperQuadrantVol`,
  `Papers.«arxiv-2502.01271».hasUpperTailDepFun_at_one_iff_hasGenUpperTailDep`,
  `Papers.«arxiv-2502.01271».hasGenUpperTailDep_of_hasUpperTailDepFun`,
  `Papers.«arxiv-2502.01271».hasGenUpperTailDep_of_isNonStandardBivariateRV`.

## Source correspondence

* Section 3 (`\label{sec:c1b-generalizedtail}`), Definition 5 and Equations (5)–(6)
  (`main.tex:141-153`) of `arXiv:2502.01271v1`: `genUpperTailQuotient`, `genLowerTailQuotient`,
  `HasGenUpperTailDep`, `HasGenLowerTailDep`, `hasGenUpperTailDep_iff_hasUpperTailDep`, and
  `hasGenLowerTailDep_iff_hasLowerTailDep`.
* Section 3, Lemma 3.1 (`main.tex:155-161`) of `arXiv:2502.01271v1`: `rectVol_lower_diag_eq`,
  `rectVol_upper_diag_eq`, `genUpperTailQuotient_eq_two_sub`, `genLowerTailQuotient_eq_div`,
  `hasGenUpperTailDep_iff_hasCondUpperTailDep`, and `hasGenLowerTailDep_iff_hasCondLowerTailDep`.
* Section 3, Theorem 3.1 (`\label{def:c1b-bivaraite-defined1}`, `main.tex:163-198`) of
  `arXiv:2502.01271v1`: `genLowerTailQuotient_eq_grid_sum`, `genUpperTailQuotient_eq_grid_sum`,
  `hasGenLowerTailDep_wellDefined`, `hasGenUpperTailDep_wellDefined`,
  `hasGenUpperTailDep_eq_of_isSklarCopula`, and `hasGenLowerTailDep_eq_of_isSklarCopula`.
* Section 3, Definition 6 (`main.tex:201-206`) and Lemma 3.2 (`\label{lemma:c1b-autocorr}`,
  `main.tex:208-213`) of `arXiv:2502.01271v1`: `HasGenAutoTailDep`,
  `hasGenAutoTailDep_wellDefined`, `hasGenAutoTailDep_eq_of_isSklarCopula`, and
  `hasGenAutoTailDep_iff_hasAutoTailDep`.
* Section 3, Theorem 3.2 and Equations (7)–(9) (`\label{eq:c1b-prob1}`, `main.tex:215-239`) of
  `arXiv:2502.01271v1`: `upperQuadrantVol`, `HasUpperTailDepFun`, `upperQuadrantVol_eq_grid_sum`,
  `prob_div_tailQuantile_gt_one_eq_upperQuadrantVol`,
  `prob_div_tailQuantile_gt_pareto_eq_upperQuadrantVol`,
  `hasUpperTailDepFun_at_one_iff_hasGenUpperTailDep`, `hasGenUpperTailDep_of_hasUpperTailDepFun`,
  and `hasGenUpperTailDep_of_isNonStandardBivariateRV`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Papers.arxiv_2502_01271

namespace Papers.arxiv_2502_01271

/-! ### 1. Generalized Tail Dependence and Equivalence on Continuous Margins (Def. 5, Lemma 3.1) -/

section GeneralizedTailDefs

/-- Generalized upper tail quotient `V_C([t, 1] × [t, 1]) / (1 - t)` of a bivariate copula `C`
(clamping `t` to `unitInterval`). -/
def genUpperTailQuotient (C : Copula) (t : ℝ) : ℝ :=
  C.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 / (1 - t)

/-- Definitional unfolding of `genUpperTailQuotient`. -/
theorem genUpperTailQuotient_def (C : Copula) (t : ℝ) :
    genUpperTailQuotient C t =
      C.rectVol (Set.projIcc 0 1 zero_le_one t) 1 (Set.projIcc 0 1 zero_le_one t) 1 / (1 - t) :=
  (rfl)

/-- Generalized lower tail quotient `V_C([0, t] × [0, t]) / t` of a bivariate copula `C`
(clamping `t` to `unitInterval`). -/
def genLowerTailQuotient (C : Copula) (t : ℝ) : ℝ :=
  C.rectVol 0 (Set.projIcc 0 1 zero_le_one t) 0 (Set.projIcc 0 1 zero_le_one t) / t

/-- Definitional unfolding of `genLowerTailQuotient`. -/
theorem genLowerTailQuotient_def (C : Copula) (t : ℝ) :
    genLowerTailQuotient C t =
      C.rectVol 0 (Set.projIcc 0 1 zero_le_one t) 0 (Set.projIcc 0 1 zero_le_one t) / t := (rfl)

/-- Predicate asserting that a bivariate copula `C` has generalized upper tail-dependence parameter
`c = lim_{t → 1⁻} V_C([t, 1] × [t, 1]) / (1 - t)`. -/
def HasGenUpperTailDep (C : Copula) (c : ℝ) : Prop :=
  Tendsto (genUpperTailQuotient C) (𝓝[<] 1) (𝓝 c)

/-- Definitional unfolding of `HasGenUpperTailDep`. -/
theorem hasGenUpperTailDep_def (C : Copula) (c : ℝ) :
    HasGenUpperTailDep C c = Tendsto (genUpperTailQuotient C) (𝓝[<] 1) (𝓝 c) := (rfl)

@[simp, grind =]
theorem hasGenUpperTailDep_iff {C : Copula} {c : ℝ} :
    HasGenUpperTailDep C c ↔ Tendsto (genUpperTailQuotient C) (𝓝[<] 1) (𝓝 c) := Iff.rfl

/-- Predicate asserting that a bivariate copula `C` has generalized lower tail-dependence parameter
`c = lim_{t → 0⁺} V_C([0, t] × [0, t]) / t`. -/
def HasGenLowerTailDep (C : Copula) (c : ℝ) : Prop :=
  Tendsto (genLowerTailQuotient C) (𝓝[>] 0) (𝓝 c)

/-- Definitional unfolding of `HasGenLowerTailDep`. -/
theorem hasGenLowerTailDep_def (C : Copula) (c : ℝ) :
    HasGenLowerTailDep C c = Tendsto (genLowerTailQuotient C) (𝓝[>] 0) (𝓝 c) := (rfl)

@[simp, grind =]
theorem hasGenLowerTailDep_iff {C : Copula} {c : ℝ} :
    HasGenLowerTailDep C c ↔ Tendsto (genLowerTailQuotient C) (𝓝[>] 0) (𝓝 c) := Iff.rfl

/-- Grounded lower-left diagonal volume `V_C([0, t] × [0, t]) = C(t, t)`. -/
theorem rectVol_lower_diag_eq (C : Copula) (t : unitInterval) :
    C.rectVol 0 t 0 t = C t t :=
  C.rectVol_zero_left_zero_right t t

/-- Upper-right diagonal volume `V_C([t, 1] × [t, 1]) = 1 - 2 t + C(t, t)`. -/
theorem rectVol_upper_diag_eq (C : Copula) (t : unitInterval) :
    C.rectVol t 1 t 1 = 1 - 2 * (t : ℝ) + C t t := by
  rw [C.rectVol_one_right_one_left t t]; ring

/-- For `t ∈ (0, 1)`, `genUpperTailQuotient C t = 2 - (1 - C(t, t)) / (1 - t)`. -/
theorem genUpperTailQuotient_eq_two_sub (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    genUpperTailQuotient C t =
      2 - (1 - C ⟨t, ht.1.le, ht.2.le⟩ ⟨t, ht.1.le, ht.2.le⟩) / (1 - t) := by
  have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  rw [genUpperTailQuotient_def, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩,
    rectVol_upper_diag_eq]
  change (1 - 2 * t + C ⟨t, ht.1.le, ht.2.le⟩ ⟨t, ht.1.le, ht.2.le⟩) / (1 - t) = _
  field_simp [h1mt]; ring

/-- For `t ∈ (0, 1)`, `genUpperTailQuotient C t` agrees with `C.upperTailQuotient t`. -/
theorem genUpperTailQuotient_of_mem_Ioo (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    genUpperTailQuotient C t = C.upperTailQuotient t := by
  have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  rw [genUpperTailQuotient_eq_two_sub C ht, C.upperTailQuotient_of_mem_Ioo ht]
  field_simp [h1mt]; ring

/-- For `t ∈ (0, 1)`, `genLowerTailQuotient C t = C(t, t) / t`. -/
theorem genLowerTailQuotient_eq_div (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    genLowerTailQuotient C t = C ⟨t, ht.1.le, ht.2.le⟩ ⟨t, ht.1.le, ht.2.le⟩ / t := by
  rw [genLowerTailQuotient_def, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩,
    rectVol_lower_diag_eq]

/-- For `t ∈ (0, 1)`, `genLowerTailQuotient C t` agrees with `C.lowerTailQuotient t`. -/
theorem genLowerTailQuotient_of_mem_Ioo (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    genLowerTailQuotient C t = C.lowerTailQuotient t := by
  rw [genLowerTailQuotient_eq_div C ht, C.lowerTailQuotient_of_mem_Ioo ht]

/-- For `t ∈ (0, 1)`, `genUpperTailQuotient C t ∈ [0, 1]`. -/
theorem genUpperTailQuotient_mem_Icc (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    genUpperTailQuotient C t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [genUpperTailQuotient_of_mem_Ioo C ht]
  exact C.upperTailQuotient_mem_Icc ht

/-- For `t ∈ (0, 1)`, `genLowerTailQuotient C t ∈ [0, 1]`. -/
theorem genLowerTailQuotient_mem_Icc (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    genLowerTailQuotient C t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [genLowerTailQuotient_of_mem_Ioo C ht]
  exact C.lowerTailQuotient_mem_Icc ht

/-- Equivalence between `HasGenUpperTailDep C c` and `C.HasUpperTailDep c`. -/
theorem hasGenUpperTailDep_iff_hasUpperTailDep (C : Copula) (c : ℝ) :
    HasGenUpperTailDep C c ↔ C.HasUpperTailDep c := by
  rw [hasGenUpperTailDep_iff, Copula.hasUpperTailDep_iff_nhdsLT]
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact genUpperTailQuotient_of_mem_Ioo C ht

/-- Equivalence between `HasGenLowerTailDep C c` and `C.HasLowerTailDep c`. -/
theorem hasGenLowerTailDep_iff_hasLowerTailDep (C : Copula) (c : ℝ) :
    HasGenLowerTailDep C c ↔ C.HasLowerTailDep c := by
  rw [hasGenLowerTailDep_iff, Copula.hasLowerTailDep_iff_nhdsGT]
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact genLowerTailQuotient_of_mem_Ioo C ht

/-- **Lemma 3.1 (Upper Tail)**: for continuous (atomless) marginals `μ.map X` and `μ.map Y`,
generalized upper tail dependence of the unique Sklar copula `C = sklarCopula (μ.map (X, Y))` is
equivalent to conditional-quantile upper tail dependence `HasCondUpperTailDep μ X Y c`. -/
theorem hasGenUpperTailDep_iff_hasCondUpperTailDep {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] {c : ℝ} :
    HasGenUpperTailDep (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))) c ↔
      HasCondUpperTailDep μ X Y c := by
  rw [hasGenUpperTailDep_iff_hasUpperTailDep,
    hasCondUpperTailDep_iff_hasUpperTailDep_sklarCopula μ hX hY]

/-- **Lemma 3.1 (Lower Tail)**: for continuous (atomless) marginals `μ.map X` and `μ.map Y`,
generalized lower tail dependence of the unique Sklar copula `C = sklarCopula (μ.map (X, Y))` is
equivalent to conditional-quantile lower tail dependence `HasCondLowerTailDep μ X Y c`. -/
theorem hasGenLowerTailDep_iff_hasCondLowerTailDep {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] {c : ℝ} :
    HasGenLowerTailDep (sklarCopula (μ.map fun ω ↦ (X ω, Y ω))) c ↔
      HasCondLowerTailDep μ X Y c := by
  rw [hasGenLowerTailDep_iff_hasLowerTailDep,
    hasCondLowerTailDep_iff_hasLowerTailDep_sklarCopula μ hX hY]

end GeneralizedTailDefs

/-! ### 2. Grid Volume Decomposition and Well-Definedness (Theorem 3.1) -/

section WellDefinedness

/-- **Grid decomposition of `genLowerTailQuotient` (Theorem 3.1)**: for `t ∈ (0, 1)` and any
partition `0 = u₀, u₁, ..., u_m = t` and `0 = v₀, v₁, ..., v_p = t`,
`genLowerTailQuotient C t = (1 / t) * ∑ k, ∑ j, V_C([u_k, u_{k+1}] × [v_j, v_{j+1}])`. -/
theorem genLowerTailQuotient_eq_grid_sum (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {m p : ℕ} (u : Fin (m + 1) → unitInterval) (v : Fin (p + 1) → unitInterval)
    (hu0 : u 0 = 0) (hum : u (Fin.last m) = ⟨t, ht.1.le, ht.2.le⟩)
    (hv0 : v 0 = 0) (hvp : v (Fin.last p) = ⟨t, ht.1.le, ht.2.le⟩) :
    genLowerTailQuotient C t =
      (1 / t) * ∑ k : Fin m, ∑ j : Fin p,
        C.rectVol (u k.castSucc) (u k.succ) (v j.castSucc) (v j.succ) := by
  rw [genLowerTailQuotient_def, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩,
    C.sum_rectVol_grid u v, hu0, hum, hv0, hvp, one_div_mul_eq_div]

/-- **Grid decomposition of `genUpperTailQuotient` (Theorem 3.1)**: for `t ∈ (0, 1)` and any
partition `t = u₀, u₁, ..., u_m = 1` and `t = v₀, v₁, ..., v_p = 1`,
`genUpperTailQuotient C t = (1 / (1 - t)) * ∑ k, ∑ j, V_C([u_k, u_{k+1}] × [v_j, v_{j+1}])`. -/
theorem genUpperTailQuotient_eq_grid_sum (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {m p : ℕ} (u : Fin (m + 1) → unitInterval) (v : Fin (p + 1) → unitInterval)
    (hu0 : u 0 = ⟨t, ht.1.le, ht.2.le⟩) (hum : u (Fin.last m) = 1)
    (hv0 : v 0 = ⟨t, ht.1.le, ht.2.le⟩) (hvp : v (Fin.last p) = 1) :
    genUpperTailQuotient C t =
      (1 / (1 - t)) * ∑ k : Fin m, ∑ j : Fin p,
        C.rectVol (u k.castSucc) (u k.succ) (v j.castSucc) (v j.succ) := by
  rw [genUpperTailQuotient_def, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩,
    C.sum_rectVol_grid u v, hu0, hum, hv0, hvp, one_div_mul_eq_div]

/-- **Theorem 3.1 (Lower Tail Well-Definedness)**: whenever `HasGenLowerTailDep C c` holds, the
parameter `c` is uniquely determined and lies in `[0, 1]`. -/
theorem hasGenLowerTailDep_wellDefined (C : Copula) {c : ℝ} (hc : HasGenLowerTailDep C c) :
    c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ c' : ℝ, HasGenLowerTailDep C c' → c' = c := by
  refine ⟨isClosed_Icc.mem_of_tendsto hc ?_, fun c' hc' ↦ tendsto_nhds_unique hc' hc⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact genLowerTailQuotient_mem_Icc C ht

/-- **Theorem 3.1 (Upper Tail Well-Definedness)**: whenever `HasGenUpperTailDep C c` holds, the
parameter `c` is uniquely determined and lies in `[0, 1]`. -/
theorem hasGenUpperTailDep_wellDefined (C : Copula) {c : ℝ} (hc : HasGenUpperTailDep C c) :
    c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ c' : ℝ, HasGenUpperTailDep C c' → c' = c := by
  refine ⟨isClosed_Icc.mem_of_tendsto hc ?_, fun c' hc' ↦ tendsto_nhds_unique hc' hc⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact genUpperTailQuotient_mem_Icc C ht

private lemma neBot_nhdsWithin_inf_principal_of_clusterPt {a : ℝ} {B A : Set ℝ}
    (hacc : ClusterPt a (𝓟 (A ∩ B))) : NeBot (𝓝[B] a ⊓ 𝓟 A) := by
  have heq : 𝓝[B] a ⊓ 𝓟 A = 𝓝[A ∩ B] a := by
    rw [nhdsWithin, nhdsWithin, inf_assoc, Filter.inf_principal, Set.inter_comm B A]
  rw [heq]
  exact hacc

/-- **Sklar invariance of `HasGenUpperTailDep` on discontinuous margins**: if `C₁` and `C₂` are
Sklar copulas for `π` and `1` is a left-accumulation point of the common marginal CDF-range
closure `S = closure (Set.range (cdfUnit π.fst)) ∩ closure (Set.range (cdfUnit π.snd))`, then any
generalized upper tail-dependence limits of `C₁` and `C₂` coincide. -/
theorem hasGenUpperTailDep_eq_of_isSklarCopula {π : Measure (ℝ × ℝ)}
    {C₁ C₂ : Copula} (hC₁ : IsSklarCopula C₁ π) (hC₂ : IsSklarCopula C₂ π)
    (hacc : ClusterPt (1 : ℝ)
      (𝓟 ((Subtype.val '' (closure (Set.range (cdfUnit π.fst)) ∩
        closure (Set.range (cdfUnit π.snd)))) ∩ Set.Iio 1)))
    {c₁ c₂ : ℝ} (hl₁ : HasGenUpperTailDep C₁ c₁) (hl₂ : HasGenUpperTailDep C₂ c₂) :
    c₁ = c₂ := by
  let S : Set unitInterval :=
    closure (Set.range (cdfUnit π.fst)) ∩ closure (Set.range (cdfUnit π.snd))
  let F : Filter ℝ := 𝓝[<] 1 ⊓ 𝓟 (Subtype.val '' S)
  have _ : NeBot F := neBot_nhdsWithin_inf_principal_of_clusterPt hacc
  have hcongr : genUpperTailQuotient C₁ =ᶠ[F] genUpperTailQuotient C₂ := by
    filter_upwards [Filter.inter_mem (Filter.mem_inf_of_left (Ioo_mem_nhdsLT zero_lt_one))
      (Filter.mem_inf_of_right (mem_principal_self (Subtype.val '' S)))] with t ⟨ht, u, huS, hval⟩
    rw [genUpperTailQuotient_eq_two_sub C₁ ht, genUpperTailQuotient_eq_two_sub C₂ ht]
    have hu_eq : (⟨t, ht.1.le, ht.2.le⟩ : unitInterval) = u := by ext; exact hval.symm
    rw [hu_eq, hC₁.eq_of_mem_closure_range hC₂ huS.1 huS.2]
  have ht₁ : Tendsto (genUpperTailQuotient C₁) F (𝓝 c₁) := hl₁.mono_left inf_le_left
  have ht₂ : Tendsto (genUpperTailQuotient C₂) F (𝓝 c₂) := hl₂.mono_left inf_le_left
  exact tendsto_nhds_unique ht₁ (ht₂.congr' hcongr.symm)

/-- **Sklar invariance of `HasGenLowerTailDep` on discontinuous margins**: if `C₁` and `C₂` are
Sklar copulas for `π` and `0` is a right-accumulation point of the common marginal CDF-range
closure `S = closure (Set.range (cdfUnit π.fst)) ∩ closure (Set.range (cdfUnit π.snd))`, then any
generalized lower tail-dependence limits of `C₁` and `C₂` coincide. -/
theorem hasGenLowerTailDep_eq_of_isSklarCopula {π : Measure (ℝ × ℝ)}
    {C₁ C₂ : Copula} (hC₁ : IsSklarCopula C₁ π) (hC₂ : IsSklarCopula C₂ π)
    (hacc : ClusterPt (0 : ℝ)
      (𝓟 ((Subtype.val '' (closure (Set.range (cdfUnit π.fst)) ∩
        closure (Set.range (cdfUnit π.snd)))) ∩ Set.Ioi 0)))
    {c₁ c₂ : ℝ} (hl₁ : HasGenLowerTailDep C₁ c₁) (hl₂ : HasGenLowerTailDep C₂ c₂) :
    c₁ = c₂ := by
  let S : Set unitInterval :=
    closure (Set.range (cdfUnit π.fst)) ∩ closure (Set.range (cdfUnit π.snd))
  let F : Filter ℝ := 𝓝[>] 0 ⊓ 𝓟 (Subtype.val '' S)
  have _ : NeBot F := neBot_nhdsWithin_inf_principal_of_clusterPt hacc
  have hcongr : genLowerTailQuotient C₁ =ᶠ[F] genLowerTailQuotient C₂ := by
    filter_upwards [Filter.inter_mem (Filter.mem_inf_of_left (Ioo_mem_nhdsGT zero_lt_one))
      (Filter.mem_inf_of_right (mem_principal_self (Subtype.val '' S)))] with t ⟨ht, u, huS, hval⟩
    rw [genLowerTailQuotient_eq_div C₁ ht, genLowerTailQuotient_eq_div C₂ ht]
    have hu_eq : (⟨t, ht.1.le, ht.2.le⟩ : unitInterval) = u := by ext; exact hval.symm
    rw [hu_eq, hC₁.eq_of_mem_closure_range hC₂ huS.1 huS.2]
  have ht₁ : Tendsto (genLowerTailQuotient C₁) F (𝓝 c₁) := hl₁.mono_left inf_le_left
  have ht₂ : Tendsto (genLowerTailQuotient C₂) F (𝓝 c₂) := hl₂.mono_left inf_le_left
  exact tendsto_nhds_unique ht₁ (ht₂.congr' hcongr.symm)

end WellDefinedness

/-! ### 3. Generalized Autocorrelation Tail Dependence (Definition 6 & Lemma 3.2) -/

section GeneralizedAutoTail

/-- **Definition 6 (Generalized Autocorrelation Tail Dependence)**: for a sequence
`X : ℕ → Ω → ℝ`, index `i`, lag `h`, and bivariate copula `C`, `HasGenAutoTailDep μ X i h C c`
asserts that `C` is a Sklar copula of `(X_i, X_{i+h})` under `μ` and `C` has generalized upper
tail-dependence parameter `c`. -/
def HasGenAutoTailDep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (i h : ℕ) (C : Copula) (c : ℝ) : Prop :=
  IsSklarCopula C (μ.map fun ω ↦ (X i ω, X (i + h) ω)) ∧ HasGenUpperTailDep C c

/-- Definitional unfolding of `HasGenAutoTailDep`. -/
theorem hasGenAutoTailDep_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (i h : ℕ) (C : Copula) (c : ℝ) :
    HasGenAutoTailDep μ X i h C c =
      (IsSklarCopula C (μ.map fun ω ↦ (X i ω, X (i + h) ω)) ∧ HasGenUpperTailDep C c) := (rfl)

@[simp, grind =]
theorem hasGenAutoTailDep_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {i h : ℕ} {C : Copula} {c : ℝ} :
    HasGenAutoTailDep μ X i h C c ↔
      IsSklarCopula C (μ.map fun ω ↦ (X i ω, X (i + h) ω)) ∧ HasGenUpperTailDep C c := Iff.rfl

/-- **Lemma 3.2 (Well-Definedness for a Fixed Sklar Copula)**: whenever
`HasGenAutoTailDep μ X i h C c` holds, `c` is uniquely determined for `C` and lies in `[0, 1]`. -/
theorem hasGenAutoTailDep_wellDefined {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {i h : ℕ} {C : Copula} {c : ℝ} (hc : HasGenAutoTailDep μ X i h C c) :
    c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ c' : ℝ, HasGenAutoTailDep μ X i h C c' → c' = c :=
  ⟨(hasGenUpperTailDep_wellDefined C hc.2).1,
    fun c' hc' ↦ (hasGenUpperTailDep_wellDefined C hc.2).2 c' hc'.2⟩

/-- **Invariance across Sklar copulas for `HasGenAutoTailDep`**: if `1` is a left-accumulation
point of the common marginal CDF-range closure of `(X_i, X_{i+h})`, then any two Sklar copulas
`C₁, C₂` realizing generalized auto-tail dependence yield the same limit `c₁ = c₂`. -/
theorem hasGenAutoTailDep_eq_of_isSklarCopula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {i h : ℕ} (hXi : Measurable (X i))
    (hXih : Measurable (X (i + h)))
    (hacc : ClusterPt (1 : ℝ)
      (𝓟 ((Subtype.val '' (closure (Set.range (cdfUnit (μ.map (X i)))) ∩
        closure (Set.range (cdfUnit (μ.map (X (i + h))))))) ∩ Set.Iio 1)))
    {C₁ C₂ : Copula} {c₁ c₂ : ℝ}
    (hc₁ : HasGenAutoTailDep μ X i h C₁ c₁) (hc₂ : HasGenAutoTailDep μ X i h C₂ c₂) :
    c₁ = c₂ := by
  have _ : IsProbabilityMeasure (μ.map fun ω ↦ (X i ω, X (i + h) ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hXi.prodMk hXih).aemeasurable).mpr inferInstance
  have hfst : (μ.map fun ω ↦ (X i ω, X (i + h) ω)).fst = μ.map (X i) := by
    rw [Measure.fst, Measure.map_map measurable_fst (hXi.prodMk hXih)]; rfl
  have hsnd : (μ.map fun ω ↦ (X i ω, X (i + h) ω)).snd = μ.map (X (i + h)) := by
    rw [Measure.snd, Measure.map_map measurable_snd (hXi.prodMk hXih)]; rfl
  rw [← hfst, ← hsnd] at hacc
  exact hasGenUpperTailDep_eq_of_isSklarCopula hc₁.1 hc₂.1 hacc hc₁.2 hc₂.2

/-- On identically distributed continuous (atomless) margins, `HasGenAutoTailDep` for any Sklar
copula `C` of `(X_i, X_{i+h})` is equivalent to `HasAutoTailDep`. -/
theorem hasGenAutoTailDep_iff_hasAutoTailDep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {i h : ℕ}
    (hXi : Measurable (X i)) (hXih : Measurable (X (i + h)))
    (hid : IdentDistrib (X (i + h)) (X i) μ μ) [NullSingletonClass (μ.map (X i))]
    {C : Copula} (hC : IsSklarCopula C (μ.map fun ω ↦ (X i ω, X (i + h) ω))) {c : ℝ} :
    HasGenAutoTailDep μ X i h C c ↔ HasAutoTailDep μ X i h c := by
  have _ : IsProbabilityMeasure (μ.map fun ω ↦ (X i ω, X (i + h) ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hXi.prodMk hXih).aemeasurable).mpr inferInstance
  have _ : NullSingletonClass (μ.map (X (i + h))) := by rw [hid.map_eq]; infer_instance
  have _ : NullSingletonClass (μ.map fun ω ↦ (X i ω, X (i + h) ω)).fst :=
    instNullSingletonClassFstMapPair μ (X i) (X (i + h))
  have _ : NullSingletonClass (μ.map fun ω ↦ (X i ω, X (i + h) ω)).snd :=
    instNullSingletonClassSndMapPair μ (X i) (X (i + h))
  have hCeq : C = sklarCopula (μ.map fun ω ↦ (X i ω, X (i + h) ω)) :=
    (isSklarCopula_iff_eq_sklarCopula _).mp hC
  rw [hasGenAutoTailDep_iff, hCeq, hasAutoTailDep_iff_hasCondUpperTailDep hid,
    hasGenUpperTailDep_iff_hasCondUpperTailDep μ hXi hXih, and_iff_right_iff_imp]
  intro _
  exact hCeq ▸ hC

end GeneralizedAutoTail

/-! ### 4. Upper-Quadrant Copula Volumes and Regular Variation (Theorem 3.2, Eqs. (7)–(9)) -/

section RegularVariationBridge

/-- Upper-quadrant copula volume `V_C([1 - z / x, 1] × [1 - w / x, 1])` (with endpoints clamped to
`unitInterval`). -/
def upperQuadrantVol (C : Copula) (w z x : ℝ) : ℝ :=
  C.rectVol (Set.projIcc 0 1 zero_le_one (1 - z / x)) 1
    (Set.projIcc 0 1 zero_le_one (1 - w / x)) 1

/-- Definitional unfolding of `upperQuadrantVol`. -/
theorem upperQuadrantVol_def (C : Copula) (w z x : ℝ) :
    upperQuadrantVol C w z x =
      C.rectVol (Set.projIcc 0 1 zero_le_one (1 - z / x)) 1
        (Set.projIcc 0 1 zero_le_one (1 - w / x)) 1 := (rfl)

/-- Predicate asserting that `C` admits an upper tail-dependence function `ν : ℝ → ℝ → ℝ`, i.e.,
`lim_{x → ∞} x * V_C([1 - z / x, 1] × [1 - w / x, 1]) = ν(w, z)` for all `w, z > 0`. -/
def HasUpperTailDepFun (C : Copula) (ν : ℝ → ℝ → ℝ) : Prop :=
  ∀ w z : ℝ, 0 < w → 0 < z →
    Tendsto (fun x : ℝ ↦ x * upperQuadrantVol C w z x) atTop (𝓝 (ν w z))

/-- Definitional unfolding of `HasUpperTailDepFun`. -/
theorem hasUpperTailDepFun_def (C : Copula) (ν : ℝ → ℝ → ℝ) :
    HasUpperTailDepFun C ν =
      (∀ w z : ℝ, 0 < w → 0 < z →
        Tendsto (fun x : ℝ ↦ x * upperQuadrantVol C w z x) atTop (𝓝 (ν w z))) := (rfl)

@[simp, grind =]
theorem hasUpperTailDepFun_iff {C : Copula} {ν : ℝ → ℝ → ℝ} :
    HasUpperTailDepFun C ν ↔
      ∀ w z : ℝ, 0 < w → 0 < z →
        Tendsto (fun x : ℝ ↦ x * upperQuadrantVol C w z x) atTop (𝓝 (ν w z)) := Iff.rfl

/-- **Equation (8) Grid Partition Decomposition**: for `0 ≤ w`, `0 ≤ z`, `0 < x`, and
`max w z ≤ x`, `upperQuadrantVol C w z x` equals the double sum of `C.rectVol` over any finite
2D grid partitioning `[1 - z / x, 1] × [1 - w / x, 1]`. -/
theorem upperQuadrantVol_eq_grid_sum (C : Copula) {w z x : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hx : 0 < x) (hmax : max w z ≤ x)
    {m p : ℕ} (u : Fin (m + 1) → unitInterval) (v : Fin (p + 1) → unitInterval)
    (hu0 : u 0 = ⟨1 - z / x, sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_right w z).trans hmax)),
      sub_le_self 1 (div_nonneg hz hx.le)⟩)
    (hum : u (Fin.last m) = 1)
    (hv0 : v 0 = ⟨1 - w / x, sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_left w z).trans hmax)),
      sub_le_self 1 (div_nonneg hw hx.le)⟩)
    (hvp : v (Fin.last p) = 1) :
    upperQuadrantVol C w z x =
      ∑ k : Fin m, ∑ j : Fin p,
        C.rectVol (u k.castSucc) (u k.succ) (v j.castSucc) (v j.succ) := by
  have hu_mem : 1 - z / x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_right w z).trans hmax)),
      sub_le_self 1 (div_nonneg hz hx.le)⟩
  have hv_mem : 1 - w / x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx).mpr ((le_max_left w z).trans hmax)),
      sub_le_self 1 (div_nonneg hw hx.le)⟩
  rw [upperQuadrantVol_def, Set.projIcc_of_mem zero_le_one hu_mem,
    Set.projIcc_of_mem zero_le_one hv_mem, C.sum_rectVol_grid u v, hu0, hum, hv0, hvp]

/-- **Equation (9) Upper-Quadrant Survival Identity (General Atomless Marginals at `w = z = 1`)**:
for any probability measure `μ`, measurable `X, Y` with atomless marginals and Sklar copula `C`
of `(X, Y)`, and any `1 < x` with `0 < U_X(x)` and `0 < U_Y(x)`,
`ℙ(X / U_X(x) > 1, Y / U_Y(x) > 1) = V_C([1 - 1 / x, 1] × [1 - 1 / x, 1])`. -/
theorem prob_div_tailQuantile_gt_one_eq_upperQuadrantVol {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {C : Copula} (hC : IsSklarCopula C (μ.map fun ω ↦ (X ω, Y ω)))
    {x : ℝ} (hx : 1 < x) (hUX : 0 < tailQuantile (μ.map X) x)
    (hUY : 0 < tailQuantile (μ.map Y) x) :
    μ.real {ω | 1 < X ω / tailQuantile (μ.map X) x ∧ 1 < Y ω / tailQuantile (μ.map Y) x} =
      upperQuadrantVol C 1 1 x := by
  let π := μ.map fun ω ↦ (X ω, Y ω)
  let qX := tailQuantile (μ.map X) x
  let qY := tailQuantile (μ.map Y) x
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have h1mx : 1 - 1 / x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx_pos).mpr hx.le), sub_le_self 1 (one_div_pos.mpr hx_pos).le⟩
  have hfst : π.fst = μ.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY)]; rfl
  have hsnd : π.snd = μ.map Y := by
    rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY)]; rfl
  have hpre : {ω | 1 < X ω / qX ∧ 1 < Y ω / qY} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.Ioi qX ×ˢ Set.Ioi qY) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(one_lt_div hUX).mp h1, (one_lt_div hUY).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(one_lt_div hUX).mpr h1, (one_lt_div hUY).mpr h2⟩⟩
  have hu₁ : cdfUnit π.fst qX = ⟨1 - 1 / x, h1mx⟩ := by
    ext; rw [coe_cdfUnit, hfst, cdf_tailQuantile_of_noAtoms (μ.map X) hx]
  have hu₂ : cdfUnit π.snd qY = ⟨1 - 1 / x, h1mx⟩ := by
    ext; rw [coe_cdfUnit, hsnd, cdf_tailQuantile_of_noAtoms (μ.map Y) hx]
  rw [hpre, ← map_measureReal_apply (hX.prodMk hY) (measurableSet_Ioi.prod measurableSet_Ioi),
    ← jointSurvival_def, jointSurvival_eq π qX qY, hfst, hsnd,
    cdf_tailQuantile_of_noAtoms (μ.map X) hx, cdf_tailQuantile_of_noAtoms (μ.map Y) hx,
    isSklarCopula_iff.mp hC qX qY, hu₁, hu₂, upperQuadrantVol_def,
    Set.projIcc_of_mem zero_le_one h1mx, Copula.rectVol_one_right_one_left]

/-- **Equation (9) Upper-Quadrant Survival Identity (Unit-Pareto Marginals for Arbitrary
`w, z > 0`)**: when `μ.map X = paretoMeasure 1 1` and `μ.map Y = paretoMeasure 1 1` with Sklar
copula `C`, for all `w > 0`, `z > 0`, and `x ≥ max 2 (max w z)`,
`ℙ(X / U_X(x) > 1 / z, Y / U_Y(x) > 1 / w) = V_C([1 - z / x, 1] × [1 - w / x, 1])`. -/
theorem prob_div_tailQuantile_gt_pareto_eq_upperQuadrantVol {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hmX : μ.map X = paretoMeasure 1 1) (hmY : μ.map Y = paretoMeasure 1 1)
    {C : Copula} (hC : IsSklarCopula C (μ.map fun ω ↦ (X ω, Y ω)))
    {w z x : ℝ} (hw : 0 < w) (hz : 0 < z) (hx : max 2 (max w z) ≤ x) :
    μ.real {ω | 1 / z < X ω / tailQuantile (μ.map X) x ∧
        1 / w < Y ω / tailQuantile (μ.map Y) x} =
      upperQuadrantVol C w z x := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hwx : w ≤ x := (le_max_left w z).trans ((le_max_right 2 _).trans hx)
  have hzx : z ≤ x := (le_max_right w z).trans ((le_max_right 2 _).trans hx)
  have hUX : tailQuantile (μ.map X) x = x := by
    rw [hmX, tailQuantile_paretoMeasure_one zero_lt_one hx1, div_one, Real.rpow_one]
  have hUY : tailQuantile (μ.map Y) x = x := by
    rw [hmY, tailQuantile_paretoMeasure_one zero_lt_one hx1, div_one, Real.rpow_one]
  let π := μ.map fun ω ↦ (X ω, Y ω)
  have hfst : π.fst = paretoMeasure 1 1 := by
    rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY), ← hmX]; rfl
  have hsnd : π.snd = paretoMeasure 1 1 := by
    rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY), ← hmY]; rfl
  have h1zx : 1 - z / x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx_pos).mpr hzx), sub_le_self 1 (div_nonneg hz.le hx_pos.le)⟩
  have h1wx : 1 - w / x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx_pos).mpr hwx), sub_le_self 1 (div_nonneg hw.le hx_pos.le)⟩
  have hge1z : 1 ≤ x / z := (one_le_div hz).mpr hzx
  have hge1w : 1 ≤ x / w := (one_le_div hw).mpr hwx
  have hcdf_z : cdf (paretoMeasure 1 1) (x / z) = 1 - z / x := by
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one (x / z),
      ite_eq_right (not_lt.mpr hge1z), Real.rpow_one, one_div, inv_div]
  have hcdf_w : cdf (paretoMeasure 1 1) (x / w) = 1 - w / x := by
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one (x / w),
      ite_eq_right (not_lt.mpr hge1w), Real.rpow_one, one_div, inv_div]
  have hpre : {ω | 1 / z < X ω / tailQuantile (μ.map X) x ∧
      1 / w < Y ω / tailQuantile (μ.map Y) x} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.Ioi (x / z) ×ˢ Set.Ioi (x / w)) := by
    ext ω; rw [hUX, hUY]
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioi,
      div_lt_div_iff₀ hz hx_pos, div_lt_div_iff₀ hw hx_pos, one_mul, div_lt_iff₀ hz, div_lt_iff₀ hw]
  have hu₁ : cdfUnit π.fst (x / z) = ⟨1 - z / x, h1zx⟩ := by
    ext; rw [coe_cdfUnit, hfst, hcdf_z]
  have hu₂ : cdfUnit π.snd (x / w) = ⟨1 - w / x, h1wx⟩ := by
    ext; rw [coe_cdfUnit, hsnd, hcdf_w]
  rw [hpre, ← map_measureReal_apply (hX.prodMk hY) (measurableSet_Ioi.prod measurableSet_Ioi),
    ← jointSurvival_def, jointSurvival_eq π (x / z) (x / w), hfst, hsnd, hcdf_z, hcdf_w,
    isSklarCopula_iff.mp hC (x / z) (x / w), hu₁, hu₂, upperQuadrantVol_def,
    Set.projIcc_of_mem zero_le_one h1zx, Set.projIcc_of_mem zero_le_one h1wx,
    Copula.rectVol_one_right_one_left]

private lemma tendsto_one_sub_inv_nhdsLT :
    Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝[<] 1) := by
  have h0 : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using tendsto_const_nhds.sub h0)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      mem_Iio.mpr (sub_lt_self 1 (one_div_pos.mpr hx)))

private lemma tendsto_inv_one_sub_atTop :
    Tendsto (fun t : ℝ ↦ 1 / (1 - t)) (𝓝[<] 1) atTop := by
  have hsub1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub tendsto_id :
      Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)))
  have h0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hsub1.mono_left nhdsWithin_le_nhds)
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ mem_Ioi.mpr (sub_pos.mpr ht))
  convert h0.inv_tendsto_nhdsGT_zero using 1
  ext t; exact one_div (1 - t)

/-- **Theorem 3.2 (Substitution `t = 1 - 1 / x` at `(w, z) = (1, 1)`)**:
`lim_{x → ∞} x * V_C([1 - 1 / x, 1] × [1 - 1 / x, 1]) = c` if and only if
`HasGenUpperTailDep C c`. -/
theorem hasUpperTailDepFun_at_one_iff_hasGenUpperTailDep (C : Copula) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x * upperQuadrantVol C 1 1 x) atTop (𝓝 c) ↔ HasGenUpperTailDep C c := by
  constructor
  · intro hx
    have hcomp := hx.comp tendsto_inv_one_sub_atTop
    rw [hasGenUpperTailDep_iff]
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hsub : 1 - 1 / (1 / (1 - t)) = t := by field_simp [h1mt]; ring
    dsimp only [Function.comp_def]
    rw [upperQuadrantVol_def, hsub, genUpperTailQuotient_def, one_div_mul_eq_div]
  · intro ht
    have hcomp := ht.comp tendsto_one_sub_inv_nhdsLT
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hsub : 1 - (1 - 1 / x) = 1 / x := by ring
    dsimp only [Function.comp_def]
    rw [genUpperTailQuotient_def, hsub, one_div, div_inv_eq_mul, mul_comm, upperQuadrantVol_def]
    simp only [one_div]

/-- **Theorem 3.2 (Upper Tail Parameter from Upper Tail-Dependence Function)**: if `C` admits
an upper tail-dependence function `ν`, then `C` has generalized upper tail dependence
`λ̃_U = ν(1, 1)`. -/
theorem hasGenUpperTailDep_of_hasUpperTailDepFun {C : Copula} {ν : ℝ → ℝ → ℝ}
    (hν : HasUpperTailDepFun C ν) : HasGenUpperTailDep C (ν 1 1) :=
  (hasUpperTailDepFun_at_one_iff_hasGenUpperTailDep C (ν 1 1)).mp
    (hν 1 1 zero_lt_one zero_lt_one)

/-- **Theorem 3.2 (From Non-Standard Bivariate Regular Variation to Generalized Upper Tail
Dependence)**: if `(X, Y)` has atomless marginals, Sklar copula `C`, and non-standard bivariate
regular variation with exponent measure `ν` for which `B = (1, ∞) × (1, ∞)` is `ν`-continuous
(`ν (frontier B) = 0`), then `C` has generalized upper tail-dependence parameter
`λ̃_U = ν.real ((1, ∞) × (1, ∞))`. -/
theorem hasGenUpperTailDep_of_isNonStandardBivariateRV {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {C : Copula} (hC : IsSklarCopula C (μ.map fun ω ↦ (X ω, Y ω)))
    {ν : Measure (NNReal × NNReal)} (hrv : IsNonStandardBivariateRV μ X Y ν)
    (hfront : ν (frontier (Set.Ioi (1 : ℝ≥0) ×ˢ Set.Ioi (1 : ℝ≥0))) = 0) :
    HasGenUpperTailDep C (ν.real (Set.Ioi (1 : ℝ≥0) ×ˢ Set.Ioi (1 : ℝ≥0))) := by
  let B : Set (NNReal × NNReal) := Set.Ioi (1 : ℝ≥0) ×ˢ Set.Ioi (1 : ℝ≥0)
  have hB_meas : MeasurableSet B := measurableSet_Ioi.prod measurableSet_Ioi
  have h0B : (0 : NNReal × NNReal) ∉ closure B := by
    rw [closure_prod_eq, closure_Ioi]
    simp
  rw [isNonStandardBivariateRV_iff] at hrv
  obtain ⟨_, hpos, _, hlim⟩ := hrv
  have hB_lim := hlim B hB_meas h0B hfront
  rw [← hasUpperTailDepFun_at_one_iff_hasGenUpperTailDep]
  refine hB_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hpos] with x hx1 ⟨hUX, hUY⟩
  congr 1
  have hset : {ω | bivariateTailRescale μ X Y x ω ∈ B} =
      {ω | 1 < X ω / tailQuantile (μ.map X) x ∧ 1 < Y ω / tailQuantile (μ.map Y) x} := by
    ext ω
    simp only [B, bivariateTailRescale_apply, Set.mem_ofPred_eq, mem_prod, mem_Ioi,
      Real.one_lt_toNNReal]
  rw [hset, prob_div_tailQuantile_gt_one_eq_upperQuadrantVol μ hX hY hC hx1 hUX hUY]

end RegularVariationBridge

end Papers.arxiv_2502_01271
