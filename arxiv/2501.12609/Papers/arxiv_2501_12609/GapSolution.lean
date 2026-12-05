module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuji Watanabe, "The BCS-Bogoliubov gap
   equation with external magnetic field and the first-order phase transition",
   arXiv:2501.12609, https://arxiv.org/abs/2501.12609, DOI:
   https://doi.org/10.1088/1751-8121/ada743. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2501_12609.CriticalField

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Gap Function Solution $Y = f(T, H)$ and $\Delta(T, H)$ to the BCS-Bogoliubov Gap Equation

Existence, uniqueness, global box continuity, smoothness, strict monotonicity, partial derivatives,
and boundary derivative behavior of the squared gap solution $Y = f(T, H)$ and the physical gap
function $\Delta(T, H) = \sqrt{f(T, H)}$ defined implicitly by $F(T, H, Y) = 0$.

## Main declarations

* **Domains and solution definitions**: `gapFieldBox`, `gapOmega`,
  `gapOmegaInterior`, `squaredGap`, `gapSol`,
  `partialTSquaredGap`, `partialHSquaredGap`,
  `partialTGapSol`, `partialHGapSol`.
* **Existence, uniqueness, positivity, and monotonicity**:
  `existsUnique_squaredGap`, `existsUnique_squaredGap_omega`,
  `squaredGap_spec`, `squaredGap_pos_of_mem_interior`,
  `squaredGap_at_criticalField`, `gapSol_pos_of_mem_interior`,
  `gapSol_at_criticalField`, `strictAntiOn_squaredGap_T`,
  `strictAntiOn_squaredGap_H`, `strictAntiOn_gapSol_T`,
  `strictAntiOn_gapSol_H`.
* **Continuity and smoothness**:
  `continuousOn_squaredGap_box`, `continuousOn_gapSol_box`,
  `contDiffOn_squaredGap_omega`, `hasFDerivWithinAt_squaredGap_omega`,
  `hasDerivAt_squaredGap_T`, `hasDerivAt_squaredGap_H`,
  `hasDerivWithinAt_squaredGap_H_zero`,
  `hasDerivWithinAt_squaredGap_Iic_criticalField`,
  `contDiffOn_gapSol_interior`, `hasFDerivWithinAt_gapSol_interior`,
  `hasDerivAt_gapSol_T_interior`, `hasDerivAt_gapSol_H_interior`,
  `hasDerivWithinAt_gapSol_H_zero`, `partialTSquaredGap_neg`,
  `partialHSquaredGap_neg_of_pos`, `partialHSquaredGap_at_zero`,
  `partialTGapSol_neg`, `partialHGapSol_neg_of_pos`,
  `partialHGapSol_at_zero`.
* **Boundary asymptotics and `sampleGapParams` instantiations**:
  `neBot_nhdsWithin_gapOmegaInterior`,
  `tendsto_partialTGapSol_atBot`,
  `tendsto_deriv_T_gapSol_atBot`,
  `tendsto_partialHGapSol_atBot`,
  `tendsto_deriv_H_gapSol_atBot`,
  `not_tendsto_partialHGapSol_atBot_criticalTemp`,
  `not_tendsto_derivWithin_H_gapSol_atBot_criticalTemp`,
  `sampleGapParams_gapSol_box`,
  `sampleGapParams_partialH_at_zero`,
  `sampleGapParams_not_tendsto_partialH_criticalTemp`.

## Source correspondence

Corresponds to `shuji-watanabe.TEX` (`arXiv:2501.12609`):
* Proposition 4.5 (`\label{prp:f}`, (1)–(3)) and Remark 4.6 (`lines 629–631`): `gapOmega`,
  `squaredGap`, `existsUnique_squaredGap_omega`, `contDiffOn_squaredGap_omega`,
  `partialTSquaredGap_neg`, `partialHSquaredGap_neg_of_pos`, and `partialHSquaredGap_at_zero`.
* Corollary 4.7 ((1)–(4), `lines 641–675`): `gapFieldBox`, `gapOmegaInterior`, `gapSol`,
  `continuousOn_gapSol_box`, `gapSol_pos_of_mem_interior`, `gapSol_at_criticalField`,
  `contDiffOn_gapSol_interior`, `partialTGapSol_neg`, `partialHGapSol_neg_of_pos`,
  `tendsto_partialTGapSol_atBot`, and `tendsto_partialHGapSol_atBot`.

## Formalization Notes

* Proposition 4.5(3), Remark 4.6 (`lines 629–631`), and Corollary 4.7(3) state
  $\partial_H f(T, H) < 0$ on all of $\Omega$ and $\partial_H \Delta(T, H) < 0$ on all of the
  interior domain $\Omega_{\mathrm{int}}$, explicitly claiming that the statements hold at $H = 0$.
  However, $\partial_H F(T, 0, Y) = 0$ identically (`partialHGapFun_at_zero`),
  so $\partial_H f(T, 0) = 0$ (`partialHSquaredGap_at_zero`,
  `hasDerivWithinAt_squaredGap_H_zero`) and $\partial_H \Delta(T, 0) = 0$ for
  $T \in [T_0, \tau_1)$ (`partialHGapSol_at_zero`, `hasDerivWithinAt_gapSol_H_zero`,
  `sampleGapParams_partialH_at_zero`). The strict inequalities hold for $0 < H$.
* Corollary 4.7(4) states $\partial_H \Delta(T, H) \to -\infty$ as $(T, H) \to (T_1, H_c(T_1))$ for
  every $T_1 \in [T_0, \tau_1]$. This holds for $T_1 \in [T_0, \tau_1)$
  (`tendsto_partialHGapSol_atBot`, `tendsto_deriv_H_gapSol_atBot`), where $H_c(T_1) > 0$, but
  fails at the endpoint $T_1 = \tau_1$ where $(T_1, H_c(T_1)) = (\tau_1, 0)$: points $(T, 0)$
  with $T \to \tau_1^-$ lie in $\Omega_{\mathrm{int}}$ and satisfy $\partial_H \Delta(T, 0) = 0$,
  so $\partial_H \Delta$ does not tend to $-\infty$ along `𝓝[gapOmegaInterior p T₀] (τ₁, 0)`
  (`not_tendsto_partialHGapSol_atBot_criticalTemp`,
  `not_tendsto_derivWithin_H_gapSol_atBot_criticalTemp`,
  `sampleGapParams_not_tendsto_partialH_criticalTemp`). Meanwhile $\partial_T \Delta \to -\infty$
  holds for every $T_1 \in [T_0, \tau_1]$ (`tendsto_partialTGapSol_atBot`).
-/

public section

noncomputable section

open Filter Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2501_12609

/-! ### 1. Domains, solution definitions, existence, uniqueness, and monotonicity -/

/-- Rectangular $(T, H)$-domain $[T_0, \tau_1] \times [0, 1.24\,T_0 / \mu_B]$ for the gap
function $\Delta(T, H)$. -/
def gapFieldBox (p : GapParams) (T₀ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc T₀ (criticalTemp p) ×ˢ Set.Icc 0 (1.24 * T₀ / p.muB)

/-- Definitional unfolding of `gapFieldBox`. -/
theorem gapFieldBox_def (p : GapParams) (T₀ : ℝ) :
    gapFieldBox p T₀ = Set.Icc T₀ (criticalTemp p) ×ˢ Set.Icc 0 (1.24 * T₀ / p.muB) := (rfl)

/-- Membership criterion for `gapFieldBox`. -/
@[simp]
theorem mem_gapFieldBox {p : GapParams} {T₀ : ℝ} {q : ℝ × ℝ} :
    q ∈ gapFieldBox p T₀ ↔
      q.1 ∈ Set.Icc T₀ (criticalTemp p) ∧ q.2 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) := Iff.rfl

/-- Domain $\Omega = \{(T, H) \in [T_0, \tau_1] \times [0, 1.24\,T_0/\mu_B] : H \le H_c(T)\}$
of the squared gap function $f(T, H)$. -/
def gapOmega (p : GapParams) (T₀ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    q.1 ∈ Set.Icc T₀ (criticalTemp p) ∧
    q.2 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧
    q.2 ≤ criticalField p q.1}

/-- Definitional unfolding of `gapOmega`. -/
theorem gapOmega_def (p : GapParams) (T₀ : ℝ) :
    gapOmega p T₀ =
      {q : ℝ × ℝ |
        q.1 ∈ Set.Icc T₀ (criticalTemp p) ∧
        q.2 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧
        q.2 ≤ criticalField p q.1} := (rfl)

/-- Membership criterion for `gapOmega`. -/
@[simp]
theorem mem_gapOmega {p : GapParams} {T₀ : ℝ} {q : ℝ × ℝ} :
    q ∈ gapOmega p T₀ ↔
      q.1 ∈ Set.Icc T₀ (criticalTemp p) ∧
      q.2 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧
      q.2 ≤ criticalField p q.1 := Iff.rfl

/-- Every point of `gapOmega p T₀` lies in `gapFieldBox p T₀`. -/
theorem gapOmega_subset_gapFieldBox (p : GapParams) (T₀ : ℝ) :
    gapOmega p T₀ ⊆ gapFieldBox p T₀ := fun _ hq ↦ ⟨hq.1, hq.2.1⟩

/-- Subcritical domain $\Omega_{\mathrm{int}} = \{(T, H) \in [T_0, \tau_1] \times
[0, 1.24\,T_0 / \mu_B] : 0 \le H < H_c(T)\}$ where $\Delta(T, H) > 0$. -/
def gapOmegaInterior (p : GapParams) (T₀ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    q.1 ∈ Set.Icc T₀ (criticalTemp p) ∧
    q.2 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧
    q.2 < criticalField p q.1}

/-- Definitional unfolding of `gapOmegaInterior`. -/
theorem gapOmegaInterior_def (p : GapParams) (T₀ : ℝ) :
    gapOmegaInterior p T₀ =
      {q : ℝ × ℝ |
        q.1 ∈ Set.Icc T₀ (criticalTemp p) ∧
        q.2 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧
        q.2 < criticalField p q.1} := (rfl)

/-- Membership criterion for `gapOmegaInterior`. -/
@[simp]
theorem mem_gapOmegaInterior {p : GapParams} {T₀ : ℝ} {q : ℝ × ℝ} :
    q ∈ gapOmegaInterior p T₀ ↔
      q.1 ∈ Set.Icc T₀ (criticalTemp p) ∧
      q.2 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧
      q.2 < criticalField p q.1 := Iff.rfl

/-- Every point of `gapOmegaInterior p T₀` lies in `gapOmega p T₀`. -/
theorem gapOmegaInterior_subset_gapOmega (p : GapParams) (T₀ : ℝ) :
    gapOmegaInterior p T₀ ⊆ gapOmega p T₀ := fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.le⟩

/-- Every point of `gapOmegaInterior p T₀` lies in `gapFieldBox p T₀`. -/
theorem gapOmegaInterior_subset_gapFieldBox (p : GapParams) (T₀ : ℝ) :
    gapOmegaInterior p T₀ ⊆ gapFieldBox p T₀ := fun _ hq ↦ ⟨hq.1, hq.2.1⟩

/-- Points in `gapOmegaInterior p T₀` have temperature strictly below `criticalTemp p`. -/
theorem lt_criticalTemp_of_mem_gapOmegaInterior {p : GapParams} (hp : p.IsPositive)
    {T₀ : ℝ} {q : ℝ × ℝ} (hq : q ∈ gapOmegaInterior p T₀) : q.1 < criticalTemp p := by
  refine lt_of_le_of_ne hq.1.2 fun hτ ↦ ?_
  have h1 := hq.2.1.1
  have h2 := hq.2.2
  rw [hτ, criticalField_at_criticalTemp hp] at h2
  linarith

private def gapAdmissible (p : GapParams) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 ∧ p.muB * q.2 / q.1 ≤ 1.245}

private def gapSolDomain (p : GapParams) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 ∧ p.muB * q.2 / q.1 ≤ 1.245 ∧ 0 ≤ gapFun p q.1 q.2 0}

private lemma mem_gapAdmissible_of_box {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) {q : ℝ × ℝ} (hq : q ∈ gapFieldBox p T₀) : q ∈ gapAdmissible p := by
  have hT : 0 < q.1 := lt_of_lt_of_le hT₀ hq.1.1
  refine ⟨hT, hq.2.1, ?_⟩
  have hm := (le_div_iff₀ hp.muB_pos).mp hq.2.2
  exact (div_le_iff₀ hT).mpr (by linarith [hq.1.1])

private lemma muB_mul_div_lt_of_box {p : GapParams} (hp : p.IsPositive) {T₀ T H : ℝ}
    (hT₀ : 0 < T₀) (hT : T₀ ≤ T) (hH : H ≤ 1.24 * T₀ / p.muB) :
    p.muB * H / T < 1.245 := by
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT
  have hm := (le_div_iff₀ hp.muB_pos).mp hH
  exact (div_lt_iff₀ hTpos).mpr (by linarith)

private lemma box_gapFun_maxH_neg {p : GapParams} (hp : p.IsPositive) {T₀ T : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) (hT : T₀ ≤ T) :
    gapFun p T (1.245 * T / p.muB) 0 < 0 := by
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT
  set H₀ := 1.24 * T₀ / p.muB
  have hH₀_nn : 0 ≤ H₀ := div_nonneg (mul_nonneg (by norm_num) hT₀.le) hp.muB_pos.le
  have hHT₀ : p.muB * H₀ / T₀ ≤ 1.245 := by
    dsimp [H₀]; rw [mul_div_cancel₀ _ hp.muB_pos.ne', mul_div_cancel_right₀ _ hT₀.ne']; norm_num
  have hle_H₀ : gapFun p T H₀ 0 ≤ gapFun p T₀ H₀ 0 := by
    rcases hT.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_gapFun_T hp hT₀ hH₀_nn hHT₀ le_rfl
        Set.self_mem_Ici (Set.mem_Ici.mpr hlt.le) hlt).le
  have hle : gapFun p T H₀ 0 ≤ 0 := hle_H₀.trans hbound
  have hH₀_lt : H₀ < 1.245 * T / p.muB := by
    dsimp [H₀]; exact div_lt_div_of_pos_right (by linarith) hp.muB_pos
  have hmax_nn : 0 ≤ 1.245 * T / p.muB :=
    div_nonneg (mul_nonneg (by norm_num) hTpos.le) hp.muB_pos.le
  have hneg := strictAntiOn_gapFun_H hp hTpos le_rfl
    ⟨hH₀_nn, hH₀_lt.le⟩ (Set.right_mem_Icc.mpr hmax_nn) hH₀_lt
  linarith

private lemma mem_gapSolDomain_of_omega {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmega p T₀) : q ∈ gapSolDomain p := by
  have hadm := mem_gapAdmissible_of_box hp hT₀ (gapOmega_subset_gapFieldBox p T₀ hq)
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hq.1.1).le
  have hF0 : 0 ≤ gapFun p q.1 q.2 0 := by
    rcases hq.2.2.eq_or_lt with heq | hlt
    · rw [heq, criticalField_spec hp hadm.1 hq.1.2 hbd]
    · exact (gapFun_pos_of_lt_criticalField hp hadm.1 hq.1.2 hbd hadm.2.1 hlt).le
  exact ⟨hadm.1, hadm.2.1, hadm.2.2, hF0⟩

/-- Squared gap function $Y = f(T, H) = \Delta(T, H)^2$, defined as the unique nonnegative root
of $F(T, H, Y) = 0$ on the admissible domain and `0` elsewhere. -/
def squaredGap (p : GapParams) (T H : ℝ) : ℝ :=
  if 0 < T ∧ 0 ≤ H ∧ p.muB * H / T ≤ 1.245 ∧ 0 ≤ gapFun p T H 0 then
    Classical.epsilon fun Y : ℝ ↦ 0 ≤ Y ∧ gapFun p T H Y = 0
  else 0

/-- Definitional unfolding of `squaredGap`. -/
theorem squaredGap_def (p : GapParams) (T H : ℝ) :
    squaredGap p T H =
      if 0 < T ∧ 0 ≤ H ∧ p.muB * H / T ≤ 1.245 ∧ 0 ≤ gapFun p T H 0 then
        Classical.epsilon fun Y : ℝ ↦ 0 ≤ Y ∧ gapFun p T H Y = 0
      else 0 := (rfl)

/-- Existence and uniqueness of a nonnegative solution $Y \ge 0$ to `gapFun p T H Y = 0` under
the standard positivity and field-ratio conditions. -/
theorem existsUnique_squaredGap {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T)
    (hH : 0 ≤ H) (hHT : p.muB * H / T ≤ 1.245) (hF0 : 0 ≤ gapFun p T H 0) :
    ∃! Y : ℝ, 0 ≤ Y ∧ gapFun p T H Y = 0 := by
  have hlim : Tendsto (fun Y ↦ gapFun p T H Y) atTop (nhds (-(1 / p.u1))) :=
    tendsto_gapFun_Y_atTop hT
  have hneg_lim : -(1 / p.u1) < 0 := neg_neg_of_pos (one_div_pos.mpr hp.u1_pos)
  obtain ⟨Y₀, hY₀_pos, hY₀_neg⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hneg_lim))).exists
  have hcont : ContinuousOn (fun Y ↦ gapFun p T H Y) (Set.Icc 0 Y₀) := fun Y hY ↦
    (hasDerivAt_gapFun_Y p
      (mem_gapDomainOpen.mpr ⟨hT, by linarith [sq_pos_of_pos hT, hY.1]⟩))
      |>.continuousAt.continuousWithinAt
  obtain ⟨Y, hY_mem, hY_eq⟩ := intermediate_value_Icc' hY₀_pos.le hcont ⟨hY₀_neg.le, hF0⟩
  refine ⟨Y, ⟨hY_mem.1, hY_eq⟩, fun Y' ⟨hY'_nn, hY'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_gapFun_Y hp hT hH hHT).injOn hY'_nn hY_mem.1 (hY'_eq.trans hY_eq.symm)

private lemma squaredGap_props {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T)
    (hH : 0 ≤ H) (hHT : p.muB * H / T ≤ 1.245) (hF0 : 0 ≤ gapFun p T H 0) :
    0 ≤ squaredGap p T H ∧ gapFun p T H (squaredGap p T H) = 0 := by
  have hcond : 0 < T ∧ 0 ≤ H ∧ p.muB * H / T ≤ 1.245 ∧ 0 ≤ gapFun p T H 0 :=
    ⟨hT, hH, hHT, hF0⟩
  rw [squaredGap_def]
  split_ifs
  exact Classical.epsilon_spec (existsUnique_squaredGap hp hT hH hHT hF0).exists

/-- Nonnegativity of `squaredGap p T H` everywhere. -/
theorem squaredGap_nonneg {p : GapParams} (hp : p.IsPositive) (T H : ℝ) :
    0 ≤ squaredGap p T H := by
  by_cases hcond : 0 < T ∧ 0 ≤ H ∧ p.muB * H / T ≤ 1.245 ∧ 0 ≤ gapFun p T H 0
  · exact (squaredGap_props hp hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).1
  · rw [squaredGap_def]
    simp only [hcond, ↓reduceIte, le_refl]

/-- Defining implicit equation `gapFun p T H (squaredGap p T H) = 0` on the solution domain. -/
theorem squaredGap_spec {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T) (hH : 0 ≤ H)
    (hHT : p.muB * H / T ≤ 1.245) (hF0 : 0 ≤ gapFun p T H 0) :
    gapFun p T H (squaredGap p T H) = 0 :=
  (squaredGap_props hp hT hH hHT hF0).2

/-- Uniqueness of `squaredGap p T H`: any `Y ≥ 0` solving `gapFun p T H Y = 0` equals
`squaredGap p T H`. -/
theorem squaredGap_unique {p : GapParams} (hp : p.IsPositive) {T H Y : ℝ} (hT : 0 < T)
    (hH : 0 ≤ H) (hHT : p.muB * H / T ≤ 1.245) (hY : 0 ≤ Y) (hF : gapFun p T H Y = 0) :
    Y = squaredGap p T H := by
  have hF0 : 0 ≤ gapFun p T H 0 := by
    rcases hY.eq_or_lt with rfl | hpos
    · exact hF.ge
    · have hlt := strictAntiOn_gapFun_Y hp hT hH hHT (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hY) hpos
      linarith
  exact (existsUnique_squaredGap hp hT hH hHT hF0).unique ⟨hY, hF⟩
    (squaredGap_props hp hT hH hHT hF0)

/-- Existence and uniqueness of the squared gap solution on `gapOmega p T₀`, realized by
`squaredGap`. -/
theorem existsUnique_squaredGap_omega {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmega p T₀) :
    (∃! Y : ℝ, 0 ≤ Y ∧ gapFun p q.1 q.2 Y = 0) ∧
      gapFun p q.1 q.2 (squaredGap p q.1 q.2) = 0 := by
  have hs := mem_gapSolDomain_of_omega hp hT₀ hbound hq
  exact ⟨existsUnique_squaredGap hp hs.1 hs.2.1 hs.2.2.1 hs.2.2.2,
    squaredGap_spec hp hs.1 hs.2.1 hs.2.2.1 hs.2.2.2⟩

/-- Strict positivity of `squaredGap p T H` whenever `0 < gapFun p T H 0`. -/
theorem squaredGap_pos {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T) (hH : 0 ≤ H)
    (hHT : p.muB * H / T ≤ 1.245) (hF0 : 0 < gapFun p T H 0) : 0 < squaredGap p T H := by
  refine lt_of_le_of_ne (squaredGap_nonneg hp T H) fun h0 ↦ ?_
  have hsp := squaredGap_spec hp hT hH hHT hF0.le
  rw [← h0] at hsp
  linarith

/-- Strict positivity of `squaredGap p q.1 q.2` on `gapOmegaInterior p T₀`. -/
theorem squaredGap_pos_of_mem_interior {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) : 0 < squaredGap p q.1 q.2 := by
  have hs := mem_gapSolDomain_of_omega hp hT₀ hbound (gapOmegaInterior_subset_gapOmega p T₀ hq)
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hq.1.1).le
  exact squaredGap_pos hp hs.1 hs.2.1 hs.2.2.1
    (gapFun_pos_of_lt_criticalField hp hs.1 hq.1.2 hbd hs.2.1 hq.2.2)

/-- Vanishing of `squaredGap` at the critical field $H = H_c(T)$. -/
theorem squaredGap_at_criticalField {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    squaredGap p T (criticalField p T) = 0 := by
  have hHc_nn := criticalField_nonneg hp hT hT_le hbound
  have hHc_le := criticalField_le hp hT hT_le hbound
  have hHT : p.muB * criticalField p T / T ≤ 1.245 := by
    have hm := (le_div_iff₀ hp.muB_pos).mp hHc_le
    exact (div_le_iff₀ hT).mpr (by linarith)
  exact (squaredGap_unique hp hT hHc_nn hHT le_rfl
    (criticalField_spec hp hT hT_le hbound)).symm

/-- Vanishing of `squaredGap p T H` whenever `gapFun p T H 0 ≤ 0`. -/
theorem squaredGap_eq_zero_of_gapFun_nonpos {p : GapParams} (hp : p.IsPositive) {T H : ℝ}
    (hF0 : gapFun p T H 0 ≤ 0) : squaredGap p T H = 0 := by
  by_cases hcond : 0 < T ∧ 0 ≤ H ∧ p.muB * H / T ≤ 1.245 ∧ 0 ≤ gapFun p T H 0
  · have h0 : gapFun p T H 0 = 0 := le_antisymm hF0 hcond.2.2.2
    exact (squaredGap_unique hp hcond.1 hcond.2.1 hcond.2.2.1 le_rfl h0).symm
  · rw [squaredGap_def]
    simp only [hcond, ↓reduceIte]

/-- Above or at $H_c(T)$ inside the box, `squaredGap p T H = 0`. -/
theorem squaredGap_eq_zero_of_criticalField_le {p : GapParams} (hp : p.IsPositive) {T₀ T H : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT : T ∈ Set.Icc T₀ (criticalTemp p)) (hHc : criticalField p T ≤ H)
    (hHm : H ≤ 1.24 * T₀ / p.muB) : squaredGap p T H = 0 := by
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT.1
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hT.1).le
  rcases hHc.eq_or_lt with rfl | hlt
  · exact squaredGap_at_criticalField hp hTpos hT.2 hbd
  · have hH_le : H ≤ 1.245 * T / p.muB :=
      hHm.trans (div_le_div_of_nonneg_right (by linarith [hT.1]) hp.muB_pos.le)
    exact squaredGap_eq_zero_of_gapFun_nonpos hp
      (gapFun_neg_of_criticalField_lt hp hTpos hT.2 hbd hlt hH_le).le

/-- The BCS-Bogoliubov gap function $\Delta(T, H) = \sqrt{f(T, H)}$. -/
def gapSol (p : GapParams) (T H : ℝ) : ℝ := √(squaredGap p T H)

/-- Definitional unfolding of `gapSol`. -/
theorem gapSol_def (p : GapParams) (T H : ℝ) : gapSol p T H = √(squaredGap p T H) := (rfl)

/-- Nonnegativity of `gapSol p T H` everywhere. -/
theorem gapSol_nonneg (p : GapParams) (T H : ℝ) : 0 ≤ gapSol p T H := Real.sqrt_nonneg _

/-- Identity `gapSol p T H ^ 2 = squaredGap p T H`. -/
@[simp]
theorem gapSol_sq {p : GapParams} (hp : p.IsPositive) (T H : ℝ) :
    gapSol p T H ^ 2 = squaredGap p T H :=
  Real.sq_sqrt (squaredGap_nonneg hp T H)

/-- Strict positivity of `gapSol p q.1 q.2` on `gapOmegaInterior p T₀`. -/
theorem gapSol_pos_of_mem_interior {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) : 0 < gapSol p q.1 q.2 :=
  Real.sqrt_pos.mpr (squaredGap_pos_of_mem_interior hp hT₀ hbound hq)

/-- Vanishing of `gapSol` at the critical field $H = H_c(T)$. -/
theorem gapSol_at_criticalField {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    gapSol p T (criticalField p T) = 0 := by
  rw [gapSol_def, squaredGap_at_criticalField hp hT hT_le hbound, Real.sqrt_zero]

/-- Above or at $H_c(T)$ inside the box, `gapSol p T H = 0`. -/
theorem gapSol_eq_zero_of_criticalField_le {p : GapParams} (hp : p.IsPositive) {T₀ T H : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT : T ∈ Set.Icc T₀ (criticalTemp p)) (hHc : criticalField p T ≤ H)
    (hHm : H ≤ 1.24 * T₀ / p.muB) : gapSol p T H = 0 := by
  rw [gapSol_def, squaredGap_eq_zero_of_criticalField_le hp hT₀ hbound hT hHc hHm, Real.sqrt_zero]

/-- On `gapOmega p T₀`, `gapSol p q.1 q.2` satisfies `gapFun p q.1 q.2 (gapSol p q.1 q.2 ^ 2) = 0`.
-/
theorem gapFun_gapSol_sq_eq_zero {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmega p T₀) : gapFun p q.1 q.2 (gapSol p q.1 q.2 ^ 2) = 0 := by
  rw [gapSol_sq hp]
  exact (existsUnique_squaredGap_omega hp hT₀ hbound hq).2

/-- Strict decreasingness of $T \mapsto f(T, H)$ along constant-$H$ slices in `gapOmega p T₀`. -/
theorem strictAntiOn_squaredGap_T {p : GapParams} (hp : p.IsPositive) {T₀ H : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) (hH : 0 ≤ H)
    (hHm : H ≤ 1.24 * T₀ / p.muB) :
    StrictAntiOn (fun T ↦ squaredGap p T H)
      {T : ℝ | T ∈ Set.Icc T₀ (criticalTemp p) ∧ H ≤ criticalField p T} := by
  intro T₁ hT₁ T₂ hT₂ h12
  have hs₁ := mem_gapSolDomain_of_omega hp hT₀ hbound (q := (T₁, H)) ⟨hT₁.1, ⟨hH, hHm⟩, hT₁.2⟩
  have hs₂ := mem_gapSolDomain_of_omega hp hT₀ hbound (q := (T₂, H)) ⟨hT₂.1, ⟨hH, hHm⟩, hT₂.2⟩
  have hY₁ := squaredGap_nonneg hp T₁ H
  have hY₂ := squaredGap_nonneg hp T₂ H
  have hHT₁ : p.muB * H / T₁ ≤ 1.245 := hs₁.2.2.1
  have hlt_T : gapFun p T₂ H (squaredGap p T₁ H) < gapFun p T₁ H (squaredGap p T₁ H) :=
    strictAntiOn_gapFun_T hp hs₁.1 hH hHT₁ hY₁ Set.self_mem_Ici (Set.mem_Ici.mpr h12.le) h12
  rw [squaredGap_spec hp hs₁.1 hs₁.2.1 hs₁.2.2.1 hs₁.2.2.2,
    ← squaredGap_spec hp hs₂.1 hs₂.2.1 hs₂.2.2.1 hs₂.2.2.2] at hlt_T
  by_contra! hle
  rcases hle.eq_or_lt with heq | hgt
  · rw [heq] at hlt_T; exact hlt_T.false
  · have hantiY := strictAntiOn_gapFun_Y hp hs₂.1 hs₂.2.1 hs₂.2.2.1
      (Set.mem_Ici.mpr hY₁) (Set.mem_Ici.mpr hY₂) hgt
    linarith

/-- Strict decreasingness of $H \mapsto f(T, H)$ on $[0, H_c(T)]$. -/
theorem strictAntiOn_squaredGap_H {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    StrictAntiOn (fun H ↦ squaredGap p T H) (Set.Icc 0 (criticalField p T)) := by
  intro H₁ hH₁ H₂ hH₂ h12
  have hHc_le := criticalField_le hp hT hT_le hbound
  have hHT₁ : p.muB * H₁ / T ≤ 1.245 := by
    have hm := (le_div_iff₀ hp.muB_pos).mp (hH₁.2.trans hHc_le)
    exact (div_le_iff₀ hT).mpr (by linarith)
  have hHT₂ : p.muB * H₂ / T ≤ 1.245 := by
    have hm := (le_div_iff₀ hp.muB_pos).mp (hH₂.2.trans hHc_le)
    exact (div_le_iff₀ hT).mpr (by linarith)
  have hF0₁ : 0 ≤ gapFun p T H₁ 0 := by
    have hlt := strictAntiOn_gapFun_H hp hT le_rfl ⟨hH₁.1, hH₁.2.trans hHc_le⟩
      ⟨hH₁.1.trans h12.le, hH₂.2.trans hHc_le⟩ h12
    have hF0₂ : 0 ≤ gapFun p T H₂ 0 := by
      rcases hH₂.2.eq_or_lt with rfl | hlt2
      · exact (criticalField_spec hp hT hT_le hbound).ge
      · exact (gapFun_pos_of_lt_criticalField hp hT hT_le hbound hH₂.1 hlt2).le
    linarith
  have hF0₂ : 0 ≤ gapFun p T H₂ 0 := by
    rcases hH₂.2.eq_or_lt with rfl | hlt2
    · exact (criticalField_spec hp hT hT_le hbound).ge
    · exact (gapFun_pos_of_lt_criticalField hp hT hT_le hbound hH₂.1 hlt2).le
  have hY₁ := squaredGap_nonneg hp T H₁
  have hY₂ := squaredGap_nonneg hp T H₂
  have hlt_H : gapFun p T H₂ (squaredGap p T H₁) < gapFun p T H₁ (squaredGap p T H₁) :=
    strictAntiOn_gapFun_H hp hT hY₁ ⟨hH₁.1, hH₁.2.trans hHc_le⟩ ⟨hH₂.1, hH₂.2.trans hHc_le⟩ h12
  rw [squaredGap_spec hp hT hH₁.1 hHT₁ hF0₁,
    ← squaredGap_spec hp hT hH₂.1 hHT₂ hF0₂] at hlt_H
  by_contra! hle
  rcases hle.eq_or_lt with heq | hgt
  · rw [heq] at hlt_H; exact hlt_H.false
  · have hantiY := strictAntiOn_gapFun_Y hp hT hH₂.1 hHT₂ hY₁ hY₂ hgt
    linarith

/-- Strict decreasingness of $T \mapsto \Delta(T, H)$ along constant-$H$ slices in
`gapOmega p T₀`. -/
theorem strictAntiOn_gapSol_T {p : GapParams} (hp : p.IsPositive) {T₀ H : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) (hH : 0 ≤ H)
    (hHm : H ≤ 1.24 * T₀ / p.muB) :
    StrictAntiOn (fun T ↦ gapSol p T H)
      {T : ℝ | T ∈ Set.Icc T₀ (criticalTemp p) ∧ H ≤ criticalField p T} := fun _ h₁ _ h₂ hlt ↦
  Real.sqrt_lt_sqrt (squaredGap_nonneg hp _ H)
    (strictAntiOn_squaredGap_T hp hT₀ hbound hH hHm h₁ h₂ hlt)

/-- Strict decreasingness of $H \mapsto \Delta(T, H)$ on $[0, H_c(T)]$. -/
theorem strictAntiOn_gapSol_H {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    StrictAntiOn (fun H ↦ gapSol p T H) (Set.Icc 0 (criticalField p T)) := fun _ h₁ _ h₂ hlt ↦
  Real.sqrt_lt_sqrt (squaredGap_nonneg hp T _)
    (strictAntiOn_squaredGap_H hp hT hT_le hbound h₁ h₂ hlt)

/-! ### 2. Continuity on the admissible domain and `gapFieldBox` -/

private lemma continuousAt_gapFun_TH_slice (p : GapParams) {T H Y : ℝ} (hT : 0 < T)
    (hY : 0 ≤ Y) : ContinuousAt (fun q : ℝ × ℝ ↦ gapFun p q.1 q.2 Y) (T, H) := by
  have hF : ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ gapFun p z.1 z.2.1 z.2.2) (T, H, Y) :=
    (contDiffOn_gapFun p).continuousOn.continuousAt
      (isOpen_gapDomainOpen.mem_nhds
        (mem_gapDomainOpen.mpr ⟨hT, by linarith [sq_pos_of_pos hT]⟩))
  have hpath : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1, q.2, Y)) (T, H) := by fun_prop
  exact hF.comp_of_eq hpath rfl

private lemma continuousOn_squaredGap_admissible {p : GapParams} (hp : p.IsPositive) :
    ContinuousOn (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2) (gapAdmissible p) := by
  intro q₁ hq₁
  rcases hq₁ with ⟨hT₁, hH₁, hHT₁⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hF0 : gapFun p q₁.1 q₁.2 0 ≤ 0
  · have hY₁ : squaredGap p q₁.1 q₁.2 = 0 := squaredGap_eq_zero_of_gapFun_nonpos hp hF0
    have hε_neg : gapFun p q₁.1 q₁.2 ε < 0 := by
      have hlt := strictAntiOn_gapFun_Y hp hT₁ hH₁ hHT₁ (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hε.le) hε
      linarith
    have hcont := continuousAt_gapFun_TH_slice p (T := q₁.1) (H := q₁.2) (Y := ε) hT₁ hε.le
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hε_neg))
    refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
    have hFε : gapFun p q.1 q.2 ε < 0 := hδ_lt hdist
    rw [hY₁, Real.dist_eq, sub_zero, abs_of_nonneg (squaredGap_nonneg hp q.1 q.2)]
    by_cases hFq0 : gapFun p q.1 q.2 0 ≤ 0
    · rw [squaredGap_eq_zero_of_gapFun_nonpos hp hFq0]; exact hε
    · rw [not_le] at hFq0
      have hspec := squaredGap_spec hp hq.1 hq.2.1 hq.2.2 hFq0.le
      by_contra! hle
      have hanti := strictAntiOn_gapFun_Y hp hq.1 hq.2.1 hq.2.2 (Set.mem_Ici.mpr hε.le)
        (Set.mem_Ici.mpr (squaredGap_nonneg hp q.1 q.2))
      rcases hle.eq_or_lt with heq | hlt
      · rw [← heq] at hspec; linarith
      · have := hanti hlt; linarith
  · rw [not_le] at hF0
    set Y₁ := squaredGap p q₁.1 q₁.2
    have hY₁_pos : 0 < Y₁ := squaredGap_pos hp hT₁ hH₁ hHT₁ hF0
    have hY₁_sp : gapFun p q₁.1 q₁.2 Y₁ = 0 := squaredGap_spec hp hT₁ hH₁ hHT₁ hF0.le
    set η := min ε (Y₁ / 2)
    have hη_pos : 0 < η := lt_min hε (half_pos hY₁_pos)
    have hlow_nn : 0 ≤ Y₁ - η := by have := min_le_right ε (Y₁ / 2); linarith
    have hhigh_neg : gapFun p q₁.1 q₁.2 (Y₁ + η) < 0 := by
      have hlt := strictAntiOn_gapFun_Y hp hT₁ hH₁ hHT₁ (Set.mem_Ici.mpr hY₁_pos.le)
        (Set.mem_Ici.mpr (by linarith : 0 ≤ Y₁ + η)) (by linarith : Y₁ < Y₁ + η)
      linarith
    have hlow_pos : 0 < gapFun p q₁.1 q₁.2 (Y₁ - η) := by
      have hlt := strictAntiOn_gapFun_Y hp hT₁ hH₁ hHT₁ (Set.mem_Ici.mpr hlow_nn)
        (Set.mem_Ici.mpr hY₁_pos.le) (by linarith : Y₁ - η < Y₁)
      linarith
    have hc0 := (continuousAt_gapFun_TH_slice p (T := q₁.1) (H := q₁.2) (Y := 0) hT₁ le_rfl)
      |>.eventually (lt_mem_nhds hF0)
    have hc_low := (continuousAt_gapFun_TH_slice p (T := q₁.1) (H := q₁.2) (Y := Y₁ - η)
      hT₁ hlow_nn).eventually (lt_mem_nhds hlow_pos)
    have hc_high := (continuousAt_gapFun_TH_slice p (T := q₁.1) (H := q₁.2) (Y := Y₁ + η)
      hT₁ (by linarith)).eventually (gt_mem_nhds hhigh_neg)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp ((hc0.and hc_low).and hc_high)
    refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
    obtain ⟨⟨hq0, hq_low⟩, hq_high⟩ := hδ_lt hdist
    have hsp := squaredGap_spec hp hq.1 hq.2.1 hq.2.2 hq0.le
    have hYq_nn := squaredGap_nonneg hp q.1 q.2
    have hanti := strictAntiOn_gapFun_Y hp hq.1 hq.2.1 hq.2.2
    have hlow_lt : Y₁ - η < squaredGap p q.1 q.2 := by
      by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq] at hsp; linarith
      · have := hanti (Set.mem_Ici.mpr hYq_nn) (Set.mem_Ici.mpr hlow_nn) hlt; linarith
    have hlt_high : squaredGap p q.1 q.2 < Y₁ + η := by
      by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [← heq] at hsp; linarith
      · have := hanti (Set.mem_Ici.mpr (by linarith : 0 ≤ Y₁ + η)) (Set.mem_Ici.mpr hYq_nn) hlt
        linarith
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hη_le : η ≤ ε := min_le_left _ _
    constructor <;> linarith

/-- Continuity of the squared gap function `(T, H) ↦ squaredGap p T H` on
`gapFieldBox p T₀` for every positive `GapParams` and `0 < T₀`. -/
theorem continuousOn_squaredGap_box {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) :
    ContinuousOn (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2) (gapFieldBox p T₀) :=
  (continuousOn_squaredGap_admissible hp).mono fun _ hq ↦ mem_gapAdmissible_of_box hp hT₀ hq

/-- Continuity of the gap function `(T, H) ↦ gapSol p T H` on `gapFieldBox p T₀`. -/
theorem continuousOn_gapSol_box {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ContinuousOn (fun q : ℝ × ℝ ↦ gapSol p q.1 q.2) (gapFieldBox p T₀) :=
  (continuousOn_squaredGap_box hp hT₀).sqrt

/-! ### 3. Smoothness, partial derivatives, and strict negativity of derivatives -/

/-- Exact implicit partial derivative $\partial_T f(T, H) = -\partial_T F / \partial_Y F$ at
`(T, H, squaredGap p T H)`. -/
def partialTSquaredGap (p : GapParams) (T H : ℝ) : ℝ :=
  -partialTGapFun p T H (squaredGap p T H) / partialYGapFun p T H (squaredGap p T H)

/-- Definitional unfolding of `partialTSquaredGap`. -/
theorem partialTSquaredGap_def (p : GapParams) (T H : ℝ) :
    partialTSquaredGap p T H =
      -partialTGapFun p T H (squaredGap p T H) / partialYGapFun p T H (squaredGap p T H) :=
  (rfl)

/-- Exact implicit partial derivative $\partial_H f(T, H) = -\partial_H F / \partial_Y F$ at
`(T, H, squaredGap p T H)`. -/
def partialHSquaredGap (p : GapParams) (T H : ℝ) : ℝ :=
  -partialHGapFun p T H (squaredGap p T H) / partialYGapFun p T H (squaredGap p T H)

/-- Definitional unfolding of `partialHSquaredGap`. -/
theorem partialHSquaredGap_def (p : GapParams) (T H : ℝ) :
    partialHSquaredGap p T H =
      -partialHGapFun p T H (squaredGap p T H) / partialYGapFun p T H (squaredGap p T H) :=
  (rfl)

/-- Exact implicit partial derivative $\partial_T \Delta(T, H) = \partial_T f / (2\Delta)$. -/
def partialTGapSol (p : GapParams) (T H : ℝ) : ℝ :=
  partialTSquaredGap p T H / (2 * gapSol p T H)

/-- Definitional unfolding of `partialTGapSol`. -/
theorem partialTGapSol_def (p : GapParams) (T H : ℝ) :
    partialTGapSol p T H = partialTSquaredGap p T H / (2 * gapSol p T H) := (rfl)

/-- Exact implicit partial derivative $\partial_H \Delta(T, H) = \partial_H f / (2\Delta)$. -/
def partialHGapSol (p : GapParams) (T H : ℝ) : ℝ :=
  partialHSquaredGap p T H / (2 * gapSol p T H)

/-- Definitional unfolding of `partialHGapSol`. -/
theorem partialHGapSol_def (p : GapParams) (T H : ℝ) :
    partialHGapSol p T H = partialHSquaredGap p T H / (2 * gapSol p T H) := (rfl)

/-- Strict negativity of `partialTSquaredGap p T H` whenever `p.IsPositive`, `0 < T`, `0 ≤ H`,
and `p.muB * H / T ≤ 1.245` (in particular on all of `gapOmega p T₀`). -/
theorem partialTSquaredGap_neg {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T)
    (hH : 0 ≤ H) (hHT : p.muB * H / T ≤ 1.245) : partialTSquaredGap p T H < 0 := by
  rw [partialTSquaredGap_def]
  have hY := squaredGap_nonneg hp T H
  exact div_neg_of_pos_of_neg (neg_pos.mpr (partialTGapFun_neg hp hT hH hHT hY))
    (partialYGapFun_neg hp hT hH hHT hY)

/-- Vanishing of `partialHSquaredGap` at zero external magnetic field $H = 0$. -/
theorem partialHSquaredGap_at_zero (p : GapParams) (T : ℝ) :
    partialHSquaredGap p T 0 = 0 := by
  rw [partialHSquaredGap_def, partialHGapFun_at_zero, neg_zero, zero_div]

/-- Strict negativity of `partialHSquaredGap p T H` whenever `p.IsPositive`, `0 < T`, `0 < H`,
and `p.muB * H / T ≤ 1.245`. -/
theorem partialHSquaredGap_neg_of_pos {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T)
    (hH : 0 < H) (hHT : p.muB * H / T ≤ 1.245) : partialHSquaredGap p T H < 0 := by
  rw [partialHSquaredGap_def]
  have hY := squaredGap_nonneg hp T H
  exact div_neg_of_pos_of_neg (neg_pos.mpr (partialHGapFun_neg_of_pos hp hT hH hHT hY))
    (partialYGapFun_neg hp hT hH.le hHT hY)

/-- Strict negativity of `partialTGapSol p q.1 q.2` on `gapOmegaInterior p T₀`. -/
theorem partialTGapSol_neg {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) : partialTGapSol p q.1 q.2 < 0 := by
  have hadm := mem_gapAdmissible_of_box hp hT₀ (gapOmegaInterior_subset_gapFieldBox p T₀ hq)
  rw [partialTGapSol_def]
  exact div_neg_of_neg_of_pos (partialTSquaredGap_neg hp hadm.1 hadm.2.1 hadm.2.2)
    (mul_pos two_pos (gapSol_pos_of_mem_interior hp hT₀ hbound hq))

/-- Vanishing of `partialHGapSol` at zero external magnetic field $H = 0$. -/
theorem partialHGapSol_at_zero (p : GapParams) (T : ℝ) : partialHGapSol p T 0 = 0 := by
  rw [partialHGapSol_def, partialHSquaredGap_at_zero, zero_div]

/-- Strict negativity of `partialHGapSol p q.1 q.2` on `gapOmegaInterior p T₀` whenever `0 < q.2`.
-/
theorem partialHGapSol_neg_of_pos {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) (hH : 0 < q.2) : partialHGapSol p q.1 q.2 < 0 := by
  have hadm := mem_gapAdmissible_of_box hp hT₀ (gapOmegaInterior_subset_gapFieldBox p T₀ hq)
  rw [partialHGapSol_def]
  exact div_neg_of_neg_of_pos (partialHSquaredGap_neg_of_pos hp hadm.1 hH hadm.2.2)
    (mul_pos two_pos (gapSol_pos_of_mem_interior hp hT₀ hbound hq))

private noncomputable def mulRightEquiv (b : ℝ) (hb : b ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun := fun x ↦ x * b
  invFun := fun x ↦ x / b
  left_inv := fun x ↦ mul_div_cancel_right₀ x hb
  right_inv := fun x ↦ div_mul_cancel₀ x hb
  map_add' := fun x y ↦ add_mul x y b
  map_smul' := fun c x ↦ by simp [smul_eq_mul]; ring
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.div_const b

private lemma squaredGap_local_implicit {p : GapParams} (hp : p.IsPositive) {q₁ : ℝ × ℝ}
    (hq₁ : q₁ ∈ gapSolDomain p) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ q₁ ∈ U ∧
      ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g U ∧ g q₁ = squaredGap p q₁.1 q₁.2 ∧
        HasFDerivAt g
          (partialTSquaredGap p q₁.1 q₁.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialHSquaredGap p q₁.1 q₁.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q₁ ∧
        (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2) =ᶠ[𝓝[gapSolDomain p] q₁] g := by
  rcases hq₁ with ⟨hT₁, hH₁, hHT₁, hF0₁⟩
  set Y₁ := squaredGap p q₁.1 q₁.2
  have hY₁_nn : 0 ≤ Y₁ := squaredGap_nonneg hp q₁.1 q₁.2
  have hY₁_sp : gapFun p q₁.1 q₁.2 Y₁ = 0 := squaredGap_spec hp hT₁ hH₁ hHT₁ hF0₁
  let G : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ gapFun p z.1.1 z.1.2 z.2
  let W : Set ((ℝ × ℝ) × ℝ) := {z | (z.1.1, z.1.2, z.2) ∈ gapDomainOpen}
  have hW_open : IsOpen W := isOpen_gapDomainOpen.preimage (by fun_prop)
  have hW_mem : (q₁, Y₁) ∈ W := mem_gapDomainOpen.mpr ⟨hT₁, by linarith [sq_pos_of_pos hT₁]⟩
  have hG_cd : ContDiffOn ℝ ∞ G W :=
    (contDiffOn_gapFun p).comp
      ((by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1, z.1.2, z.2))).contDiffOn)
      fun _ hz ↦ hz
  have hG_at : ContDiffAt ℝ ∞ G (q₁, Y₁) := hG_cd.contDiffAt (hW_open.mem_nhds hW_mem)
  have hfd_G : HasFDerivAt G (fderiv ℝ G (q₁, Y₁)) (q₁, Y₁) :=
    (hG_at.differentiableAt (by simp)).hasFDerivAt
  have hG_T : fderiv ℝ G (q₁, Y₁) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) =
      partialTGapFun p q₁.1 q₁.2 Y₁ := by
    have hd := hfd_G.comp_hasDerivAt q₁.1
      (((hasDerivAt_id' q₁.1).prodMk (hasDerivAt_const q₁.1 q₁.2)).prodMk
        (hasDerivAt_const q₁.1 Y₁))
    exact hd.unique (hasDerivAt_gapFun_T p hW_mem)
  have hG_H : fderiv ℝ G (q₁, Y₁) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) =
      partialHGapFun p q₁.1 q₁.2 Y₁ := by
    have hd := hfd_G.comp_hasDerivAt q₁.2
      (((hasDerivAt_const q₁.2 q₁.1).prodMk (hasDerivAt_id' q₁.2)).prodMk
        (hasDerivAt_const q₁.2 Y₁))
    exact hd.unique (hasDerivAt_gapFun_H p hW_mem)
  have hG_Y : fderiv ℝ G (q₁, Y₁) (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) =
      partialYGapFun p q₁.1 q₁.2 Y₁ := by
    have hd := hfd_G.comp_hasDerivAt Y₁
      ((hasDerivAt_const Y₁ q₁).prodMk (hasDerivAt_id' Y₁))
    exact hd.unique (hasDerivAt_gapFun_Y p hW_mem)
  have hparY_ne : partialYGapFun p q₁.1 q₁.2 Y₁ ≠ 0 :=
    (partialYGapFun_neg hp hT₁ hH₁ hHT₁ hY₁_nn).ne
  have hi_eq : (mulRightEquiv (partialYGapFun p q₁.1 q₁.2 Y₁) hparY_ne : ℝ →L[ℝ] ℝ) =
      fderiv ℝ G (q₁, Y₁) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, mulRightEquiv, ContinuousLinearEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk]
    have hsm : ((0 : ℝ × ℝ), x) = x • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, hG_Y, smul_eq_mul]
    rfl
  have hi : (fderiv ℝ G (q₁, Y₁) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨mulRightEquiv (partialYGapFun p q₁.1 q₁.2 Y₁) hparY_ne, hi_eq⟩
  obtain ⟨U, hU_open, hq₁U, hcd_U⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG_cd hW_open hW_mem (by simp) hi
  set g := hG_at.implicitFunction (by simp) hi
  have hg_self : g q₁ = Y₁ := hG_at.implicitFunction_apply_self (by simp) hi
  have hstrict := hG_at.hasStrictFDerivAt_implicitFunction (by simp) hi
  have hderiv : HasFDerivAt g
      (partialTSquaredGap p q₁.1 q₁.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialHSquaredGap p q₁.1 q₁.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q₁ := by
    refine hstrict.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.inl_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    have hw : (w, (0 : ℝ)) =
        w.1 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) + w.2 • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by
      ext <;> simp
    rw [← hi_eq, ContinuousLinearMap.inverse_equiv, hw, map_add, map_smul, map_smul,
      hG_T, hG_H, smul_eq_mul, smul_eq_mul]
    rw [ContinuousLinearEquiv.coe_coe,
      show ((mulRightEquiv (partialYGapFun p q₁.1 q₁.2 Y₁) hparY_ne).symm
        (w.1 * partialTGapFun p q₁.1 q₁.2 Y₁ + w.2 * partialHGapFun p q₁.1 q₁.2 Y₁)) =
        (w.1 * partialTGapFun p q₁.1 q₁.2 Y₁ + w.2 * partialHGapFun p q₁.1 q₁.2 Y₁) /
          partialYGapFun p q₁.1 q₁.2 Y₁ from rfl,
      partialTSquaredGap_def, partialHSquaredGap_def]
    ring
  have hiff : ∀ᶠ z in 𝓝 (q₁, Y₁), G z = 0 ↔ g z.1 = z.2 := by
    filter_upwards [hG_at.eventually_apply_eq_iff_implicitFunction (by simp) hi] with z hz
    dsimp [G] at hz
    rw [hY₁_sp] at hz
    exact hz
  have hcont_at : ContinuousWithinAt (fun q : ℝ × ℝ ↦ (q, squaredGap p q.1 q.2))
      (gapSolDomain p) q₁ :=
    continuousWithinAt_id.prodMk
      ((continuousOn_squaredGap_admissible hp q₁ ⟨hT₁, hH₁, hHT₁⟩).mono
        fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1⟩)
  have htend : Tendsto (fun q : ℝ × ℝ ↦ (q, squaredGap p q.1 q.2))
      (𝓝[gapSolDomain p] q₁) (𝓝 (q₁, Y₁)) := by
    simpa only [ContinuousWithinAt] using hcont_at
  have hev_iff := hiff.filter_mono htend
  have hev_eq : (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2) =ᶠ[𝓝[gapSolDomain p] q₁] g := by
    filter_upwards [hev_iff, eventually_mem_nhdsWithin] with q hq_iff hq_mem
    have hG0 : G (q, squaredGap p q.1 q.2) = 0 :=
      squaredGap_spec hp hq_mem.1 hq_mem.2.1 hq_mem.2.2.1 hq_mem.2.2.2
    exact (hq_iff.mp hG0).symm
  exact ⟨U, hU_open, hq₁U, g, hcd_U, hg_self, hderiv, hev_eq⟩

private lemma hasFDerivWithinAt_squaredGap_solDomain {p : GapParams} (hp : p.IsPositive)
    {q₁ : ℝ × ℝ} (hq₁ : q₁ ∈ gapSolDomain p) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2)
      (partialTSquaredGap p q₁.1 q₁.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialHSquaredGap p q₁.1 q₁.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (gapSolDomain p) q₁ := by
  obtain ⟨_, _, _, g, _, hg_self, hg_fd, hev⟩ := squaredGap_local_implicit hp hq₁
  exact hg_fd.hasFDerivWithinAt.congr_of_eventuallyEq hev hg_self.symm

/-- Smoothness (`ContDiffOn ℝ ∞`) of `(T, H) ↦ squaredGap p T H` on the closed domain
`gapOmega p T₀`. -/
theorem contDiffOn_squaredGap_omega {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2) (gapOmega p T₀) := by
  intro q₁ hq₁
  obtain ⟨U, hU_open, hq₁U, g, hg_cd, hg_self, _, hev⟩ :=
    squaredGap_local_implicit hp (mem_gapSolDomain_of_omega hp hT₀ hbound hq₁)
  have hev_om : (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2) =ᶠ[𝓝[gapOmega p T₀] q₁] g :=
    hev.filter_mono (nhdsWithin_mono _ fun _ hq ↦ mem_gapSolDomain_of_omega hp hT₀ hbound hq)
  exact (hg_cd.contDiffAt (hU_open.mem_nhds hq₁U)).contDiffWithinAt.congr_of_eventuallyEq
    hev_om hg_self.symm

/-- Exact Fréchet derivative within `gapOmega p T₀` for `squaredGap`. -/
theorem hasFDerivWithinAt_squaredGap_omega {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmega p T₀) :
    HasFDerivWithinAt (fun x : ℝ × ℝ ↦ squaredGap p x.1 x.2)
      (partialTSquaredGap p q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialHSquaredGap p q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (gapOmega p T₀) q :=
  (hasFDerivWithinAt_squaredGap_solDomain hp (mem_gapSolDomain_of_omega hp hT₀ hbound hq)).mono
    fun _ hx ↦ mem_gapSolDomain_of_omega hp hT₀ hbound hx

/-- Two-sided temperature derivative
`HasDerivAt (fun t ↦ squaredGap p t H) (partialTSquaredGap p T H) T` whenever `0 < T`, `0 ≤ H`,
`p.muB * H / T < 1.245`, and `0 < gapFun p T H 0` (everywhere on `gapOmegaInterior p T₀`). -/
theorem hasDerivAt_squaredGap_T {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T)
    (hH : 0 ≤ H) (hHT : p.muB * H / T < 1.245) (hF0 : 0 < gapFun p T H 0) :
    HasDerivAt (fun t ↦ squaredGap p t H) (partialTSquaredGap p T H) T := by
  obtain ⟨_, _, _, g, _, _, hg_fd, hev⟩ :=
    squaredGap_local_implicit hp (q₁ := (T, H)) ⟨hT, hH, hHT.le, hF0.le⟩
  have hcont_ht : ContinuousAt (fun t : ℝ ↦ p.muB * H / t) T := by fun_prop (disch := exact hT.ne')
  have hcont_f : ContinuousAt (fun t : ℝ ↦ gapFun p t H 0) T :=
    (continuousAt_gapFun_TH_slice p (T := T) (H := H) (Y := 0) hT le_rfl).comp_of_eq
      ((continuousAt_id).prodMk continuousAt_const) rfl
  have hmem : ∀ᶠ t in 𝓝 T, (t, H) ∈ gapSolDomain p := by
    filter_upwards [lt_mem_nhds hT, hcont_ht.eventually (gt_mem_nhds hHT),
      hcont_f.eventually (lt_mem_nhds hF0)] with t ht hht hhf
    exact ⟨ht, hH, hht.le, hhf.le⟩
  have htend : Tendsto (fun t : ℝ ↦ (t, H)) (𝓝 T) (𝓝[gapSolDomain p] (T, H)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuousAt_id).prodMk continuousAt_const).tendsto, hmem⟩
  have hev_T : (fun t ↦ squaredGap p t H) =ᶠ[𝓝 T] fun t ↦ g (t, H) := hev.filter_mono htend
  have hcomp :=
    (hg_fd.comp_hasDerivAt T ((hasDerivAt_id' T).prodMk (hasDerivAt_const T H)))
      |>.congr_of_eventuallyEq hev_T
  refine hcomp.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero]

/-- Two-sided magnetic-field derivative `HasDerivAt (fun h ↦ squaredGap p T h)` when `0 < T`,
`0 < H`, `p.muB * H / T < 1.245`, and `0 < gapFun p T H 0`. -/
theorem hasDerivAt_squaredGap_H {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T)
    (hH : 0 < H) (hHT : p.muB * H / T < 1.245) (hF0 : 0 < gapFun p T H 0) :
    HasDerivAt (fun h ↦ squaredGap p T h) (partialHSquaredGap p T H) H := by
  obtain ⟨_, _, _, g, _, _, hg_fd, hev⟩ :=
    squaredGap_local_implicit hp (q₁ := (T, H)) ⟨hT, hH.le, hHT.le, hF0.le⟩
  have hcont_ht : ContinuousAt (fun h : ℝ ↦ p.muB * h / T) H := by fun_prop (disch := exact hT.ne')
  have hcont_f : ContinuousAt (fun h : ℝ ↦ gapFun p T h 0) H :=
    (continuousAt_gapFun_TH_slice p (T := T) (H := H) (Y := 0) hT le_rfl).comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl
  have hmem : ∀ᶠ h in 𝓝 H, (T, h) ∈ gapSolDomain p := by
    filter_upwards [lt_mem_nhds hH, hcont_ht.eventually (gt_mem_nhds hHT),
      hcont_f.eventually (lt_mem_nhds hF0)] with h hh hht hhf
    exact ⟨hT, hh.le, hht.le, hhf.le⟩
  have htend : Tendsto (fun h : ℝ ↦ (T, h)) (𝓝 H) (𝓝[gapSolDomain p] (T, H)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.prodMk continuousAt_id).tendsto, hmem⟩
  have hev_H : (fun h ↦ squaredGap p T h) =ᶠ[𝓝 H] fun h ↦ g (T, h) := hev.filter_mono htend
  have hcomp :=
    (hg_fd.comp_hasDerivAt H ((hasDerivAt_const H T).prodMk (hasDerivAt_id' H)))
      |>.congr_of_eventuallyEq hev_H
  refine hcomp.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_zero, mul_one, zero_add]

/-- Right derivative at $H = 0$ of $h \mapsto f(T, h)$ equals `0` whenever `0 < T` and
`0 < gapFun p T 0 0`. -/
theorem hasDerivWithinAt_squaredGap_H_zero {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT : 0 < T) (hF0 : 0 < gapFun p T 0 0) :
    HasDerivWithinAt (fun h ↦ squaredGap p T h) 0 (Set.Ici 0) 0 := by
  have hHT0 : p.muB * 0 / T ≤ 1.245 := by rw [mul_zero, zero_div]; norm_num
  obtain ⟨_, _, _, g, _, hg_self, hg_fd, hev⟩ :=
    squaredGap_local_implicit hp (q₁ := (T, 0)) ⟨hT, le_rfl, hHT0, hF0.le⟩
  have hcont_ht : ContinuousAt (fun h : ℝ ↦ p.muB * h / T) 0 := by fun_prop (disch := exact hT.ne')
  have hcont_f : ContinuousAt (fun h : ℝ ↦ gapFun p T h 0) 0 :=
    (continuousAt_gapFun_TH_slice p (T := T) (H := 0) (Y := 0) hT le_rfl).comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl
  have hmem : ∀ᶠ h in 𝓝[Set.Ici 0] 0, (T, h) ∈ gapSolDomain p := by
    have hht : ∀ᶠ h in 𝓝[Set.Ici 0] 0, p.muB * h / T < 1.245 :=
      nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)) (hcont_ht.eventually
        (gt_mem_nhds (by rw [mul_zero, zero_div]; norm_num : p.muB * 0 / T < 1.245)))
    have hhf : ∀ᶠ h in 𝓝[Set.Ici 0] 0, 0 < gapFun p T h 0 :=
      nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)) (hcont_f.eventually (lt_mem_nhds hF0))
    filter_upwards [eventually_mem_nhdsWithin, hht, hhf] with h hh h1 h2
    exact ⟨hT, hh, h1.le, h2.le⟩
  have htend : Tendsto (fun h : ℝ ↦ (T, h)) (𝓝[Set.Ici 0] 0) (𝓝[gapSolDomain p] (T, 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuousAt_const.prodMk continuousAt_id).continuousWithinAt.tendsto, hmem⟩
  have hev_H : (fun h ↦ squaredGap p T h) =ᶠ[𝓝[Set.Ici 0] 0] fun h ↦ g (T, h) :=
    hev.filter_mono htend
  have hcomp :=
    (hg_fd.comp_hasDerivAt 0 ((hasDerivAt_const 0 T).prodMk (hasDerivAt_id' 0))).hasDerivWithinAt
      |>.congr_of_eventuallyEq hev_H hg_self.symm
  refine hcomp.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_zero, mul_one, zero_add, partialHSquaredGap_at_zero]

/-- Left derivative along `t ↦ squaredGap p t (criticalField p T₁)` at `t = T₁`, equal to
`partialTSquaredGap p T₁ (criticalField p T₁)`, for every `T₁ ∈ (0, τ₁]` satisfying
`gapFun p T₁ (1.245 * T₁ / p.muB) 0 < 0`. -/
theorem hasDerivWithinAt_squaredGap_Iic_criticalField {p : GapParams} (hp : p.IsPositive)
    {T₁ : ℝ} (hT₁ : 0 < T₁) (hT₁_le : T₁ ≤ criticalTemp p)
    (hbound : gapFun p T₁ (1.245 * T₁ / p.muB) 0 < 0) :
    HasDerivWithinAt (fun t ↦ squaredGap p t (criticalField p T₁))
      (partialTSquaredGap p T₁ (criticalField p T₁)) (Set.Iic T₁) T₁ := by
  set H₁ := criticalField p T₁
  have hH₁_nn := criticalField_nonneg hp hT₁ hT₁_le hbound.le
  have hH₁_le := criticalField_le hp hT₁ hT₁_le hbound.le
  have hH₁_sp : gapFun p T₁ H₁ 0 = 0 := criticalField_spec hp hT₁ hT₁_le hbound.le
  have hH₁_lt : H₁ < 1.245 * T₁ / p.muB := lt_of_le_of_ne hH₁_le fun heq ↦ by
    rw [heq] at hH₁_sp; exact hbound.ne hH₁_sp
  have hHT₁ : p.muB * H₁ / T₁ < 1.245 := by
    have hm := (lt_div_iff₀ hp.muB_pos).mp hH₁_lt
    exact (div_lt_iff₀ hT₁).mpr (by linarith)
  obtain ⟨_, _, _, g, _, hg_self, hg_fd, hev⟩ :=
    squaredGap_local_implicit hp (q₁ := (T₁, H₁)) ⟨hT₁, hH₁_nn, hHT₁.le, hH₁_sp.ge⟩
  have hcont_ht : ContinuousAt (fun t : ℝ ↦ p.muB * H₁ / t) T₁ := by
    fun_prop (disch := exact hT₁.ne')
  have hhalf : 0 < T₁ / 2 := half_pos hT₁
  have hmem : ∀ᶠ t in 𝓝[Set.Iic T₁] T₁, (t, H₁) ∈ gapSolDomain p := by
    have ht_pos : ∀ᶠ t in 𝓝[Set.Iic T₁] T₁, T₁ / 2 < t :=
      nhdsWithin_le_nhds (lt_mem_nhds (half_lt_self hT₁))
    have ht_ratio : ∀ᶠ t in 𝓝[Set.Iic T₁] T₁, p.muB * H₁ / t < 1.245 :=
      nhdsWithin_le_nhds (hcont_ht.eventually (gt_mem_nhds hHT₁))
    filter_upwards [eventually_mem_nhdsWithin, ht_pos, ht_ratio] with t ht_le ht_gt hrat
    have ht_pos' : 0 < t := lt_trans hhalf ht_gt
    have hF0 : 0 ≤ gapFun p t H₁ 0 := by
      rcases (ht_le : t ≤ T₁).eq_or_lt with rfl | hlt
      · exact hH₁_sp.ge
      · have hanti := strictAntiOn_gapFun_T hp ht_pos' hH₁_nn hrat.le le_rfl
          Set.self_mem_Ici (Set.mem_Ici.mpr hlt.le) hlt
        linarith
    exact ⟨ht_pos', hH₁_nn, hrat.le, hF0⟩
  have htend : Tendsto (fun t : ℝ ↦ (t, H₁)) (𝓝[Set.Iic T₁] T₁) (𝓝[gapSolDomain p] (T₁, H₁)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuousAt_id).prodMk continuousAt_const).continuousWithinAt.tendsto, hmem⟩
  have hev_t : (fun t ↦ squaredGap p t H₁) =ᶠ[𝓝[Set.Iic T₁] T₁] fun t ↦ g (t, H₁) :=
    hev.filter_mono htend
  have hcomp :=
    (hg_fd.comp_hasDerivAt T₁ ((hasDerivAt_id' T₁).prodMk (hasDerivAt_const T₁ H₁)))
      |>.hasDerivWithinAt.congr_of_eventuallyEq hev_t hg_self.symm
  refine hcomp.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `(T, H) ↦ gapSol p T H` on `gapOmegaInterior p T₀`. -/
theorem contDiffOn_gapSol_interior {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ gapSol p q.1 q.2) (gapOmegaInterior p T₀) := by
  have hsq : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ squaredGap p q.1 q.2) (gapOmegaInterior p T₀) :=
    (contDiffOn_squaredGap_omega hp hT₀ hbound).mono (gapOmegaInterior_subset_gapOmega p T₀)
  exact hsq.sqrt fun _ hq ↦ (squaredGap_pos_of_mem_interior hp hT₀ hbound hq).ne'

/-- Exact Fréchet derivative within `gapOmegaInterior p T₀` for `gapSol`. -/
theorem hasFDerivWithinAt_gapSol_interior {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) :
    HasFDerivWithinAt (fun x : ℝ × ℝ ↦ gapSol p x.1 x.2)
      (partialTGapSol p q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialHGapSol p q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (gapOmegaInterior p T₀) q := by
  have hsq_fd := (hasFDerivWithinAt_squaredGap_omega hp hT₀ hbound
    (gapOmegaInterior_subset_gapOmega p T₀ hq)).mono (gapOmegaInterior_subset_gapOmega p T₀)
  have hsq_ne : squaredGap p q.1 q.2 ≠ 0 :=
    (squaredGap_pos_of_mem_interior hp hT₀ hbound hq).ne'
  refine (hsq_fd.sqrt hsq_ne).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [partialTGapSol_def, partialHGapSol_def, gapSol_def]
  ring

/-- Two-sided temperature derivative `HasDerivAt (fun t ↦ gapSol p t q.2)` at every
`q ∈ gapOmegaInterior p T₀`. -/
theorem hasDerivAt_gapSol_T_interior {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) :
    HasDerivAt (fun t ↦ gapSol p t q.2) (partialTGapSol p q.1 q.2) q.1 := by
  have hs := mem_gapSolDomain_of_omega hp hT₀ hbound (gapOmegaInterior_subset_gapOmega p T₀ hq)
  have hHT := muB_mul_div_lt_of_box hp hT₀ hq.1.1 hq.2.1.2
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hq.1.1).le
  have hF0 := gapFun_pos_of_lt_criticalField hp hs.1 hq.1.2 hbd hs.2.1 hq.2.2
  have hsq_d := hasDerivAt_squaredGap_T hp hs.1 hs.2.1 hHT hF0
  have hsq_ne := (squaredGap_pos_of_mem_interior hp hT₀ hbound hq).ne'
  exact (hsq_d.sqrt hsq_ne).congr_deriv (by rw [partialTGapSol_def, gapSol_def])

/-- Two-sided magnetic-field derivative `HasDerivAt (fun h ↦ gapSol p q.1 h)` at every
`q ∈ gapOmegaInterior p T₀` with `0 < q.2`. -/
theorem hasDerivAt_gapSol_H_interior {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) (hH : 0 < q.2) :
    HasDerivAt (fun h ↦ gapSol p q.1 h) (partialHGapSol p q.1 q.2) q.2 := by
  have hs := mem_gapSolDomain_of_omega hp hT₀ hbound (gapOmegaInterior_subset_gapOmega p T₀ hq)
  have hHT := muB_mul_div_lt_of_box hp hT₀ hq.1.1 hq.2.1.2
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hq.1.1).le
  have hF0 := gapFun_pos_of_lt_criticalField hp hs.1 hq.1.2 hbd hs.2.1 hq.2.2
  have hsq_d := hasDerivAt_squaredGap_H hp hs.1 hH hHT hF0
  have hsq_ne := (squaredGap_pos_of_mem_interior hp hT₀ hbound hq).ne'
  exact (hsq_d.sqrt hsq_ne).congr_deriv (by rw [partialHGapSol_def, gapSol_def])

/-- Right derivative at $H = 0$ of $h \mapsto \Delta(T, h)$ equals `0` whenever `0 < T` and
`T < criticalTemp p`. -/
theorem hasDerivWithinAt_gapSol_H_zero {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT : 0 < T) (hT_lt : T < criticalTemp p) :
    HasDerivWithinAt (fun h ↦ gapSol p T h) 0 (Set.Ici 0) 0 := by
  have hF0 : 0 < gapFun p T 0 0 := gapFun_zero_zero_pos_of_lt hp hT hT_lt
  have hsq_pos : 0 < squaredGap p T 0 :=
    squaredGap_pos hp hT le_rfl (by rw [mul_zero, zero_div]; norm_num) hF0
  have hsq_d := hasDerivWithinAt_squaredGap_H_zero hp hT hF0
  refine (hsq_d.sqrt hsq_pos.ne').congr_deriv ?_
  rw [zero_div]

/-- Exact right derivative `derivWithin (fun h ↦ gapSol p T h) (Set.Ici 0) 0 = 0` at $H = 0$
for `0 < T < criticalTemp p`. -/
theorem derivWithin_gapSol_H_zero {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT : 0 < T) (hT_lt : T < criticalTemp p) :
    derivWithin (fun h ↦ gapSol p T h) (Set.Ici 0) 0 = 0 :=
  (hasDerivWithinAt_gapSol_H_zero hp hT hT_lt).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))

/-- Strict negativity of `deriv (fun t ↦ gapSol p t q.2) q.1` on `gapOmegaInterior p T₀`. -/
theorem deriv_T_gapSol_neg {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) :
    deriv (fun t ↦ gapSol p t q.2) q.1 < 0 := by
  rw [(hasDerivAt_gapSol_T_interior hp hT₀ hbound hq).deriv]
  exact partialTGapSol_neg hp hT₀ hbound hq

/-- Strict negativity of `deriv (fun h ↦ gapSol p q.1 h) q.2` on `gapOmegaInterior p T₀`
whenever `0 < q.2`. -/
theorem deriv_H_gapSol_neg {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) {q : ℝ × ℝ}
    (hq : q ∈ gapOmegaInterior p T₀) (hH : 0 < q.2) :
    deriv (fun h ↦ gapSol p q.1 h) q.2 < 0 := by
  rw [(hasDerivAt_gapSol_H_interior hp hT₀ hbound hq hH).deriv]
  exact partialHGapSol_neg_of_pos hp hT₀ hbound hq hH

/-! ### 4. Boundary derivative blowup and `sampleGapParams` witnesses -/

/-- Non-vacuity of the approach filter `𝓝[gapOmegaInterior p T₀] (T₁, H_c(T₁))` for every
`T₁ ∈ [T₀, τ₁]`. -/
theorem neBot_nhdsWithin_gapOmegaInterior {p : GapParams} (hp : p.IsPositive) {T₀ T₁ : ℝ}
    (hT₀ : 0 < T₀) (hT₀_lt : T₀ < criticalTemp p)
    (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT₁ : T₁ ∈ Set.Icc T₀ (criticalTemp p)) :
    NeBot (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro r hr
  rcases hT₁.2.eq_or_lt with hτ | hlt
  · rw [hτ, criticalField_at_criticalTemp hp]
    set τ₁ := criticalTemp p
    set T := max T₀ (τ₁ - r / 2)
    have hT_mem : T ∈ Set.Ico T₀ τ₁ := ⟨le_max_left _ _, max_lt hT₀_lt (by linarith)⟩
    have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT_mem.1
    have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hT_mem.1).le
    have hHc_pos : 0 < criticalField p T := criticalField_pos_of_lt hp hTpos hT_mem.2 hbd
    have hHmax_nn : 0 ≤ 1.24 * T₀ / p.muB :=
      div_nonneg (mul_nonneg (by norm_num) hT₀.le) hp.muB_pos.le
    have hq_in : (T, (0 : ℝ)) ∈ gapOmegaInterior p T₀ :=
      ⟨⟨hT_mem.1, hT_mem.2.le⟩, ⟨le_rfl, hHmax_nn⟩, hHc_pos⟩
    have hdist : dist (τ₁, (0 : ℝ)) (T, (0 : ℝ)) < r := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hT_mem.2)]
      have : τ₁ - r / 2 ≤ T := le_max_right _ _
      linarith
    exact ⟨(T, 0), hq_in, hdist⟩
  · have hT₁pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₁.1
    have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hT₁.1).le
    have hHc_pos : 0 < criticalField p T₁ := criticalField_pos_of_lt hp hT₁pos hlt hbd
    have hHc_box : criticalField p T₁ ≤ 1.24 * T₀ / p.muB :=
      criticalField_le_box hp hT₀ hbound hT₁
    set H := max 0 (criticalField p T₁ - r / 2)
    have hH_lt : H < criticalField p T₁ := max_lt hHc_pos (by linarith)
    have hq_in : (T₁, H) ∈ gapOmegaInterior p T₀ :=
      ⟨hT₁, ⟨le_max_left _ _, hH_lt.le.trans hHc_box⟩, hH_lt⟩
    have hdist : dist (T₁, criticalField p T₁) (T₁, H) < r := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hH_lt)]
      have : criticalField p T₁ - r / 2 ≤ H := le_max_right _ _
      linarith
    exact ⟨(T₁, H), hq_in, hdist⟩

private lemma tendsto_ratio_atBot_of_neg_limit {p : GapParams} (hp : p.IsPositive)
    {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT₁ : T₁ ∈ Set.Icc T₀ (criticalTemp p)) {fnum : ℝ × ℝ → ℝ} {L : ℝ} (hL : L < 0)
    (htend : Tendsto fnum (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) (𝓝 L)) :
    Tendsto (fun q : ℝ × ℝ ↦ fnum q / (2 * gapSol p q.1 q.2))
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) atBot := by
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₁.1
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hT₁.1).le
  have hHc_box : criticalField p T₁ ≤ 1.24 * T₀ / p.muB :=
    criticalField_le_box hp hT₀ hbound hT₁
  have hHc_nn : 0 ≤ criticalField p T₁ := criticalField_nonneg hp hT₁pos hT₁.2 hbd
  have hpt : (T₁, criticalField p T₁) ∈ gapFieldBox p T₀ := ⟨hT₁, ⟨hHc_nn, hHc_box⟩⟩
  have hcont_g := (continuousOn_gapSol_box hp hT₀ _ hpt).mono
    (gapOmegaInterior_subset_gapFieldBox p T₀)
  have hg_tend : Tendsto (fun q : ℝ × ℝ ↦ 2 * gapSol p q.1 q.2)
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) (𝓝 0) := by
    have h : Tendsto (fun q : ℝ × ℝ ↦ (2 : ℝ) * gapSol p q.1 q.2)
        (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁))
        (𝓝 ((2 : ℝ) * gapSol p T₁ (criticalField p T₁))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul hcont_g.tendsto
    rw [gapSol_at_criticalField hp hT₁pos hT₁.2 hbd, mul_zero] at h
    exact h
  have hinv : Tendsto (fun q : ℝ × ℝ ↦ (2 * gapSol p q.1 q.2)⁻¹)
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hg_tend, ?_⟩)
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    exact mul_pos two_pos (gapSol_pos_of_mem_interior hp hT₀ hbound hq)
  have hscaled : Tendsto (fun q : ℝ × ℝ ↦ (L / 2) * (2 * gapSol p q.1 q.2)⁻¹)
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hinv
  refine tendsto_atBot_mono' _ ?_ hscaled
  filter_upwards [eventually_mem_nhdsWithin, htend.eventually (gt_mem_nhds (by linarith :
    L < L / 2))] with q hq hlt
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hlt.le
    (inv_nonneg.mpr (mul_pos two_pos (gapSol_pos_of_mem_interior hp hT₀ hbound hq)).le)

private lemma continuousOn_fderiv_gapFun_apply (p : GapParams) (v : ℝ × ℝ × ℝ) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
      fderiv ℝ (fun z : ℝ × ℝ × ℝ ↦ gapFun p z.1 z.2.1 z.2.2) q v) gapDomainOpen :=
  ((contDiffOn_gapFun p).continuousOn_fderiv_of_isOpen isOpen_gapDomainOpen (by simp)).clm_apply
    continuousOn_const

private lemma continuousOn_partialSquaredGap {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (v : ℝ × ℝ × ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦
      -(fderiv ℝ (fun z : ℝ × ℝ × ℝ ↦ gapFun p z.1 z.2.1 z.2.2)
          (q.1, q.2, squaredGap p q.1 q.2) v) /
        partialYGapFun p q.1 q.2 (squaredGap p q.1 q.2)) (gapFieldBox p T₀) := by
  have hsq := continuousOn_squaredGap_box hp hT₀
  have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2, squaredGap p q.1 q.2))
      (gapFieldBox p T₀) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk hsq)
  have hsub : ∀ q ∈ gapFieldBox p T₀, (q.1, q.2, squaredGap p q.1 q.2) ∈ gapDomainOpen := by
    intro q hq
    exact mem_gapDomainOpen.mpr ⟨lt_of_lt_of_le hT₀ hq.1.1,
      by linarith [sq_pos_of_pos (lt_of_lt_of_le hT₀ hq.1.1), squaredGap_nonneg hp q.1 q.2]⟩
  have hcY : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ partialYGapFun p z.1 z.2.1 z.2.2)
      gapDomainOpen :=
    (continuousOn_fderiv_gapFun_apply p (0, 0, 1)).congr fun z hz ↦ by
      have hz_eq : z = (z.1, z.2.1, z.2.2) := rfl
      dsimp only
      conv_rhs => rw [hz_eq, fderiv_gapFun_eq p hz (0, 0, 1)]
      ring
  have hnum := ((continuousOn_fderiv_gapFun_apply p v).comp hmap hsub).neg
  have hden := hcY.comp hmap hsub
  refine (hnum.div hden fun q hq ↦ ?_).congr fun _ _ ↦ rfl
  have hadm := mem_gapAdmissible_of_box hp hT₀ hq
  exact (partialYGapFun_neg hp hadm.1 hadm.2.1 hadm.2.2 (squaredGap_nonneg hp q.1 q.2)).ne

private lemma continuousOn_partialTSquaredGap {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) :
    ContinuousOn (fun q : ℝ × ℝ ↦ partialTSquaredGap p q.1 q.2) (gapFieldBox p T₀) := by
  refine (continuousOn_partialSquaredGap hp hT₀ (1, 0, 0)).congr fun q hq ↦ ?_
  have hdom : (q.1, q.2, squaredGap p q.1 q.2) ∈ gapDomainOpen := mem_gapDomainOpen.mpr
    ⟨lt_of_lt_of_le hT₀ hq.1.1,
      by linarith [sq_pos_of_pos (lt_of_lt_of_le hT₀ hq.1.1), squaredGap_nonneg hp q.1 q.2]⟩
  dsimp only
  rw [partialTSquaredGap_def, fderiv_gapFun_eq p hdom (1, 0, 0)]
  ring

private lemma continuousOn_partialHSquaredGap {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) :
    ContinuousOn (fun q : ℝ × ℝ ↦ partialHSquaredGap p q.1 q.2) (gapFieldBox p T₀) := by
  refine (continuousOn_partialSquaredGap hp hT₀ (0, 1, 0)).congr fun q hq ↦ ?_
  have hdom : (q.1, q.2, squaredGap p q.1 q.2) ∈ gapDomainOpen := mem_gapDomainOpen.mpr
    ⟨lt_of_lt_of_le hT₀ hq.1.1,
      by linarith [sq_pos_of_pos (lt_of_lt_of_le hT₀ hq.1.1), squaredGap_nonneg hp q.1 q.2]⟩
  dsimp only
  rw [partialHSquaredGap_def, fderiv_gapFun_eq p hdom (0, 1, 0)]
  ring

/-- Boundary divergence $\partial_T \Delta(T, H) \to -\infty$ as $(T, H) \to (T_1, H_c(T_1))$
within `gapOmegaInterior p T₀` for every $T_1 \in [T_0, \tau_1]$. -/
theorem tendsto_partialTGapSol_atBot {p : GapParams} (hp : p.IsPositive) {T₀ T₁ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT₁ : T₁ ∈ Set.Icc T₀ (criticalTemp p)) :
    Tendsto (fun q : ℝ × ℝ ↦ partialTGapSol p q.1 q.2)
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) atBot := by
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₁.1
  have hHc_nn := criticalField_nonneg hp hT₁pos hT₁.2
    (box_gapFun_maxH_neg hp hT₀ hbound hT₁.1).le
  have hHc_box := criticalField_le_box hp hT₀ hbound hT₁
  have hpt : (T₁, criticalField p T₁) ∈ gapFieldBox p T₀ := ⟨hT₁, ⟨hHc_nn, hHc_box⟩⟩
  have hL_neg : partialTSquaredGap p T₁ (criticalField p T₁) < 0 :=
    partialTSquaredGap_neg hp hT₁pos hHc_nn
      (muB_mul_div_lt_of_box hp hT₀ hT₁.1 hHc_box).le
  have htend := ((continuousOn_partialTSquaredGap hp hT₀ _ hpt).mono
    (gapOmegaInterior_subset_gapFieldBox p T₀)).tendsto
  simpa only [partialTGapSol] using
    tendsto_ratio_atBot_of_neg_limit hp hT₀ hbound hT₁ hL_neg htend

/-- The temperature partial derivative `deriv (fun t ↦ gapSol p t q.2) q.1` tends to $-\infty$
along `𝓝[gapOmegaInterior p T₀] (T₁, H_c(T₁))` for every $T_1 \in [T_0, \tau_1]$. -/
theorem tendsto_deriv_T_gapSol_atBot {p : GapParams} (hp : p.IsPositive) {T₀ T₁ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT₁ : T₁ ∈ Set.Icc T₀ (criticalTemp p)) :
    Tendsto (fun q : ℝ × ℝ ↦ deriv (fun t ↦ gapSol p t q.2) q.1)
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) atBot := by
  refine (tendsto_partialTGapSol_atBot hp hT₀ hbound hT₁).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  exact (hasDerivAt_gapSol_T_interior hp hT₀ hbound hq).deriv.symm

/-- Boundary divergence $\partial_H \Delta(T, H) \to -\infty$ as $(T, H) \to (T_1, H_c(T_1))$
within `gapOmegaInterior p T₀` for every $T_1 \in [T_0, \tau_1)$. -/
theorem tendsto_partialHGapSol_atBot {p : GapParams} (hp : p.IsPositive) {T₀ T₁ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT₁ : T₁ ∈ Set.Ico T₀ (criticalTemp p)) :
    Tendsto (fun q : ℝ × ℝ ↦ partialHGapSol p q.1 q.2)
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) atBot := by
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₁.1
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hT₁.1).le
  have hHc_pos : 0 < criticalField p T₁ := criticalField_pos_of_lt hp hT₁pos hT₁.2 hbd
  have hHc_box := criticalField_le_box hp hT₀ hbound ⟨hT₁.1, hT₁.2.le⟩
  have hpt : (T₁, criticalField p T₁) ∈ gapFieldBox p T₀ :=
    ⟨⟨hT₁.1, hT₁.2.le⟩, ⟨hHc_pos.le, hHc_box⟩⟩
  have hL_neg : partialHSquaredGap p T₁ (criticalField p T₁) < 0 :=
    partialHSquaredGap_neg_of_pos hp hT₁pos hHc_pos
      (muB_mul_div_lt_of_box hp hT₀ hT₁.1 hHc_box).le
  have htend := ((continuousOn_partialHSquaredGap hp hT₀ _ hpt).mono
    (gapOmegaInterior_subset_gapFieldBox p T₀)).tendsto
  simpa only [partialHGapSol] using
    tendsto_ratio_atBot_of_neg_limit hp hT₀ hbound ⟨hT₁.1, hT₁.2.le⟩ hL_neg htend

/-- The magnetic-field partial derivative `deriv (fun h ↦ gapSol p q.1 h) q.2` tends to $-\infty$
along `𝓝[gapOmegaInterior p T₀] (T₁, H_c(T₁))` for every $T_1 \in [T_0, \tau_1)$. -/
theorem tendsto_deriv_H_gapSol_atBot {p : GapParams} (hp : p.IsPositive) {T₀ T₁ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT₁ : T₁ ∈ Set.Ico T₀ (criticalTemp p)) :
    Tendsto (fun q : ℝ × ℝ ↦ deriv (fun h ↦ gapSol p q.1 h) q.2)
      (𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁)) atBot := by
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₁.1
  have hbd := (box_gapFun_maxH_neg hp hT₀ hbound hT₁.1).le
  have hHc_pos : 0 < criticalField p T₁ := criticalField_pos_of_lt hp hT₁pos hT₁.2 hbd
  have hpos_ev : ∀ᶠ q : ℝ × ℝ in 𝓝[gapOmegaInterior p T₀] (T₁, criticalField p T₁), 0 < q.2 :=
    nhdsWithin_le_nhds (continuousAt_snd.eventually (lt_mem_nhds hHc_pos))
  refine (tendsto_partialHGapSol_atBot hp hT₀ hbound hT₁).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hpos_ev] with q hq hH
  exact (hasDerivAt_gapSol_H_interior hp hT₀ hbound hq hH).deriv.symm

private lemma frequently_zero_H_in_gapOmegaInterior {p : GapParams} (hp : p.IsPositive)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hT₀_lt : T₀ < criticalTemp p)
    (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ∃ᶠ q : ℝ × ℝ in 𝓝[gapOmegaInterior p T₀] (criticalTemp p, criticalField p (criticalTemp p)),
      q ∈ gapOmegaInterior p T₀ ∧ q.1 ∈ Set.Ico T₀ (criticalTemp p) ∧ q.2 = 0 := by
  rw [criticalField_at_criticalTemp hp, Filter.frequently_iff]
  intro U hU
  obtain ⟨s, hs_open, hs_mem, hsu⟩ := mem_nhdsWithin.mp hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs_open.mem_nhds hs_mem)
  set τ₁ := criticalTemp p
  set T := max T₀ (τ₁ - r / 2)
  have hT_mem : T ∈ Set.Ico T₀ τ₁ := ⟨le_max_left _ _, max_lt hT₀_lt (by linarith)⟩
  have hHc_pos : 0 < criticalField p T :=
    criticalField_pos_of_lt hp (lt_of_lt_of_le hT₀ hT_mem.1) hT_mem.2
      (box_gapFun_maxH_neg hp hT₀ hbound hT_mem.1).le
  have hHmax_nn : 0 ≤ 1.24 * T₀ / p.muB :=
    div_nonneg (mul_nonneg (by norm_num) hT₀.le) hp.muB_pos.le
  have hq_in : (T, (0 : ℝ)) ∈ gapOmegaInterior p T₀ :=
    ⟨⟨hT_mem.1, hT_mem.2.le⟩, ⟨le_rfl, hHmax_nn⟩, hHc_pos⟩
  have hdist : dist (T, (0 : ℝ)) (τ₁, (0 : ℝ)) < r := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      abs_of_neg (sub_neg.mpr hT_mem.2)]
    have : τ₁ - r / 2 ≤ T := le_max_right _ _
    linarith
  exact ⟨(T, 0), hsu ⟨hball hdist, hq_in⟩, hq_in, hT_mem, rfl⟩

/-- At the critical-temperature endpoint $T_1 = \tau_1$, `partialHGapSol p q.1 q.2` does not
converge to $-\infty$ along `𝓝[gapOmegaInterior p T₀] (τ₁, H_c(τ₁))`. -/
theorem not_tendsto_partialHGapSol_atBot_criticalTemp {p : GapParams} (hp : p.IsPositive)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hT₀_lt : T₀ < criticalTemp p)
    (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ¬ Tendsto (fun q : ℝ × ℝ ↦ partialHGapSol p q.1 q.2)
      (𝓝[gapOmegaInterior p T₀] (criticalTemp p, criticalField p (criticalTemp p))) atBot := by
  intro htend
  have hfreq := frequently_zero_H_in_gapOmegaInterior hp hT₀ hT₀_lt hbound
  have hev := htend.eventually (eventually_lt_atBot (-1 : ℝ))
  obtain ⟨q, ⟨_, _, hq2⟩, hlt⟩ := (hfreq.and_eventually hev).exists
  rw [hq2, partialHGapSol_at_zero] at hlt
  linarith

/-- At the critical-temperature endpoint $T_1 = \tau_1$, the right magnetic-field derivative
`derivWithin (fun h ↦ gapSol p q.1 h) (Set.Ici 0) q.2` does not converge to $-\infty$ along
`𝓝[gapOmegaInterior p T₀] (τ₁, H_c(τ₁))`. -/
theorem not_tendsto_derivWithin_H_gapSol_atBot_criticalTemp {p : GapParams} (hp : p.IsPositive)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hT₀_lt : T₀ < criticalTemp p)
    (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ¬ Tendsto (fun q : ℝ × ℝ ↦ derivWithin (fun h ↦ gapSol p q.1 h) (Set.Ici 0) q.2)
      (𝓝[gapOmegaInterior p T₀] (criticalTemp p, criticalField p (criticalTemp p))) atBot := by
  intro htend
  have hfreq := frequently_zero_H_in_gapOmegaInterior hp hT₀ hT₀_lt hbound
  have hev := htend.eventually (eventually_lt_atBot (-1 : ℝ))
  obtain ⟨q, ⟨_, hT_mem, hq2⟩, hlt⟩ := (hfreq.and_eventually hev).exists
  have hTpos : 0 < q.1 := lt_of_lt_of_le hT₀ hT_mem.1
  rw [hq2, derivWithin_gapSol_H_zero hp hTpos hT_mem.2] at hlt
  linarith

/-- Concrete intended-domain witness on `sampleGapParams` at $T_0 = 1/2$:
`(1/2, 0) ∈ gapOmegaInterior sampleGapParams (1/2)`. -/
theorem sampleGapParams_mem_gapOmegaInterior_half :
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ gapOmegaInterior sampleGapParams (1 / 2) := by
  refine ⟨⟨le_rfl, sampleGapParams_half_lt_criticalTemp.le⟩,
    ⟨le_rfl, by simp [sampleGapParams_muB]; norm_num⟩, ?_⟩
  exact criticalField_pos_of_lt sampleGapParams_isPositive (by norm_num)
    sampleGapParams_half_lt_criticalTemp
    (box_gapFun_maxH_neg sampleGapParams_isPositive (by norm_num)
      sampleGapParams_half_maxH_neg.le le_rfl).le

/-- Joint box continuity, interior $C^\infty$ smoothness, strict positivity, negative temperature
derivative, and boundary temperature-derivative divergence of `gapSol` on `sampleGapParams` at
$T_0 = 1/2$. -/
theorem sampleGapParams_gapSol_box :
    ContinuousOn (fun q : ℝ × ℝ ↦ gapSol sampleGapParams q.1 q.2)
        (gapFieldBox sampleGapParams (1 / 2)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ gapSol sampleGapParams q.1 q.2)
        (gapOmegaInterior sampleGapParams (1 / 2)) ∧
      (∀ q ∈ gapOmegaInterior sampleGapParams (1 / 2),
        0 < gapSol sampleGapParams q.1 q.2 ∧
        deriv (fun t ↦ gapSol sampleGapParams t q.2) q.1 < 0) ∧
      Tendsto (fun q : ℝ × ℝ ↦ deriv (fun t ↦ gapSol sampleGapParams t q.2) q.1)
        (𝓝[gapOmegaInterior sampleGapParams (1 / 2)]
          (criticalTemp sampleGapParams, criticalField sampleGapParams
            (criticalTemp sampleGapParams)))
        atBot := by
  have hT₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hbd := sampleGapParams_half_maxH_neg.le
  refine ⟨continuousOn_gapSol_box sampleGapParams_isPositive hT₀,
    contDiffOn_gapSol_interior sampleGapParams_isPositive hT₀ hbd,
    fun q hq ↦ ⟨gapSol_pos_of_mem_interior sampleGapParams_isPositive hT₀ hbd hq,
      deriv_T_gapSol_neg sampleGapParams_isPositive hT₀ hbd hq⟩,
    tendsto_deriv_T_gapSol_atBot sampleGapParams_isPositive hT₀ hbd
      ⟨sampleGapParams_half_lt_criticalTemp.le, le_rfl⟩⟩

/-- On `sampleGapParams` at `(1/2, 0) ∈ gapOmegaInterior sampleGapParams (1/2)`, the right
$H$-derivative of `gapSol` vanishes identically and is therefore not strictly negative. -/
theorem sampleGapParams_partialH_at_zero :
    HasDerivWithinAt (fun h ↦ gapSol sampleGapParams (1 / 2) h) 0 (Set.Ici 0) 0 ∧
      ¬ derivWithin (fun h ↦ gapSol sampleGapParams (1 / 2) h) (Set.Ici 0) 0 < 0 := by
  have hd := hasDerivWithinAt_gapSol_H_zero sampleGapParams_isPositive (by norm_num)
    sampleGapParams_half_lt_criticalTemp
  have hval := derivWithin_gapSol_H_zero sampleGapParams_isPositive (by norm_num)
    sampleGapParams_half_lt_criticalTemp
  exact ⟨hd, by rw [hval]; exact lt_irrefl 0⟩

/-- On `sampleGapParams`, `partialHGapSol` does not tend to $-\infty$ at the zero-field endpoint
`(criticalTemp sampleGapParams, criticalField sampleGapParams (criticalTemp sampleGapParams))`. -/
theorem sampleGapParams_not_tendsto_partialH_criticalTemp :
    ¬ Tendsto (fun q : ℝ × ℝ ↦ partialHGapSol sampleGapParams q.1 q.2)
      (𝓝[gapOmegaInterior sampleGapParams (1 / 2)]
        (criticalTemp sampleGapParams,
          criticalField sampleGapParams (criticalTemp sampleGapParams)))
      atBot :=
  not_tendsto_partialHGapSol_atBot_criticalTemp sampleGapParams_isPositive (by norm_num)
    sampleGapParams_half_lt_criticalTemp sampleGapParams_half_maxH_neg.le

end Papers.arxiv_2501_12609

end

end
