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
public import Papers.arxiv_2501_12609.GapFunctionProps

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.OneSidedDerivLimit

/-!
# Critical Magnetic Field Curve $H_c(T)$ and Boundary Slope at $\tau_1$

Existence, uniqueness, strict monotonicity, continuity, and $C^\infty$ smoothness away from
$\tau_1$ of the critical magnetic field $H_c(T)$ defined implicitly by $F(T, H_c(T), 0) = 0$,
together with the $C^1$ regularity of $H_c(T)^2$ up to $T = \tau_1$, the divergence
$\frac{dH_c}{dT}(T) \to -\infty$ as $T \to \tau_1^-$, and concrete instantiations on
`sampleGapParams`.

## Main declarations

* **Critical field definition, existence, and uniqueness**:
  `criticalField`, `criticalField_def`,
  `existsUnique_criticalField`,
  `existsUnique_criticalField_box`,
  `exists_threshold_gapFun_maxH_neg`,
  `criticalField_spec`, `criticalField_nonneg`,
  `criticalField_le`, `criticalField_le_box`,
  `criticalField_lt_maxH`, `criticalField_unique`,
  `criticalField_at_criticalTemp`, `criticalField_pos_of_lt`,
  `gapFun_pos_of_lt_criticalField`,
  `gapFun_neg_of_criticalField_lt`.
* **Smoothness away from $\tau_1$, exact derivative, monotonicity, and continuity**:
  `contDiffAt_criticalField`, `contDiffOn_criticalField`,
  `hasDerivAt_criticalField`, `deriv_criticalField_eq`,
  `deriv_criticalField_neg`,
  `strictAntiOn_criticalField`, `strictAntiOn_criticalField_box`,
  `continuousWithinAt_criticalField_criticalTemp`,
  `continuousOn_criticalField`.
* **Boundary asymptotics at $\tau_1$ and `sampleGapParams` bounds**:
  `criticalField_sq_hasDerivWithinAt_criticalTemp`,
  `contDiffOn_criticalField_sq`,
  `tendsto_deriv_criticalField_nhdsWithin_criticalTemp`,
  `not_differentiableWithinAt_criticalField_criticalTemp`,
  `paperCriticalSlopeRHS`,
  `not_hasDerivWithinAt_criticalField_paperSlope`,
  `sampleGapParams_criticalTemp_lt_inv`,
  `sampleGapParams_debye_criticalTemp_lt`,
  `sampleGapParams_criticalField_box`,
  `sampleGapParams_not_differentiableWithinAt_criticalField`.

## Source correspondence

Corresponds to `shuji-watanabe.TEX` (`arXiv:2501.12609`):
* Eq. `\label{eqn:tau-one}` and Lemma `\label{lm:hct}`: `criticalField`,
  `existsUnique_criticalField_box`, `criticalField_at_criticalTemp`, `continuousOn_criticalField`,
  `contDiffOn_criticalField`, `hasDerivAt_criticalField`, and
  `exists_threshold_gapFun_maxH_neg`.
* Eq. `\label{eqn:slope}`: `paperCriticalSlopeRHS` and boundary analysis of $H_c$ and $H_c^2$
  at $\tau_1$.

## Formalization Notes

* Lemma `\label{lm:hct}` requires $T_0 \in (0, \tau_1)$ such that $F(T_0, 1.24\,T_0 / \mu_B, 0)
  \le 0$ (achieved for $T_0$ sufficiently close to $\tau_1$, `exists_threshold_gapFun_maxH_neg`,
  and for `sampleGapParams` at $T_0 = 1/2$, `sampleGapParams_criticalField_box`), whereas arbitrary
  $T_0 \in (0, \tau_1)$ need not admit a root in $[0, 1.24\,T_0 / \mu_B]$
  (`sampleGapParams_one_twentieth_maxH_pos`).
* Lemma `\label{lm:hct}` states $H_c \in C^1[T_0, \tau_1]$ and `\label{eqn:slope}` gives a finite
  value for $(dH_c / dT)(\tau_1)$. Because $\partial_H F(T, 0, 0) = 0$ and
  $\partial_H F(T, H, 0) = H \cdot Q(T, H)$ with $Q(\tau_1, 0) < 0$, the square $H_c^2$ is $C^1$
  on $[T_0, \tau_1]$ (`contDiffOn_criticalField_sq`), while $H_c$ itself is $C^\infty$ on
  $[T_0, \tau_1)$ (`contDiffOn_criticalField`) and continuous on $[T_0, \tau_1]$, with
  $(dH_c / dT)(T) \to -\infty$ as $T \to \tau_1^-$
  (`tendsto_deriv_criticalField_nhdsWithin_criticalTemp`), so $H_c$ has no finite left
  derivative at $\tau_1$ (`not_differentiableWithinAt_criticalField_criticalTemp`, instantiated on
  `sampleGapParams` in `sampleGapParams_not_differentiableWithinAt_criticalField`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2501_12609

/-! ### 1. Existence, uniqueness, and basic properties of `criticalField` -/

private lemma continuousOn_partialTGapFun (p : GapParams) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialTGapFun p q.1 q.2.1 q.2.2) gapDomainOpen := by
  have hfd : ContinuousOn (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ gapFun p q.1 q.2.1 q.2.2))
      gapDomainOpen :=
    (contDiffOn_gapFun p).continuousOn_fderiv_of_isOpen isOpen_gapDomainOpen (by simp)
  have hv : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ), (0 : ℝ))) gapDomainOpen :=
    continuousOn_const
  refine (hfd.clm_apply hv).congr fun q hq ↦ ?_
  dsimp only
  rw [fderiv_gapFun_eq p hq ((1 : ℝ), (0 : ℝ), (0 : ℝ))]
  ring

private lemma mem_gapDomainOpen_zero {T H : ℝ} (hT : 0 < T) :
    (T, H, (0 : ℝ)) ∈ gapDomainOpen :=
  mem_gapDomainOpen.mpr ⟨hT, by linarith [sq_pos_of_pos hT]⟩

private lemma continuousAt_gapFun_zero_slice (p : GapParams) {T : ℝ} (hT : 0 < T) (H : ℝ) :
    ContinuousAt (fun t : ℝ ↦ gapFun p t H 0) T := by
  have hF : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ gapFun p q.1 q.2.1 q.2.2) (T, H, (0 : ℝ)) :=
    (contDiffOn_gapFun p).continuousOn.continuousAt
      (isOpen_gapDomainOpen.mem_nhds (mem_gapDomainOpen_zero (H := H) hT))
  have hpath : ContinuousAt (fun t : ℝ ↦ (t, H, (0 : ℝ))) T := by fun_prop
  exact hF.comp_of_eq hpath rfl

private lemma continuousAt_gapFun_linear_zero (p : GapParams) {c T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun t : ℝ ↦ gapFun p t (c * t / p.muB) 0) T := by
  have hF : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ gapFun p q.1 q.2.1 q.2.2)
      (T, c * T / p.muB, (0 : ℝ)) :=
    (contDiffOn_gapFun p).continuousOn.continuousAt
      (isOpen_gapDomainOpen.mem_nhds (mem_gapDomainOpen_zero (H := c * T / p.muB) hT))
  have hpath : ContinuousAt (fun t : ℝ ↦ (t, c * t / p.muB, (0 : ℝ))) T := by fun_prop
  exact hF.comp_of_eq hpath rfl

/-- The critical magnetic field $H_c(T)$ solving $F(T, H, 0) = 0$ on $[0, 1.245\,T / \mu_B]$
whenever $0 < T \le \tau_1$ and $F(T, 1.245\,T / \mu_B, 0) \le 0$ (and defaulting to `0`
elsewhere). -/
def criticalField (p : GapParams) (T : ℝ) : ℝ :=
  if 0 < T ∧ T ≤ criticalTemp p ∧ gapFun p T (1.245 * T / p.muB) 0 ≤ 0 then
    Classical.epsilon fun H : ℝ ↦ 0 ≤ H ∧ H ≤ 1.245 * T / p.muB ∧ gapFun p T H 0 = 0
  else 0

/-- Definitional unfolding of `criticalField`. -/
theorem criticalField_def (p : GapParams) (T : ℝ) :
    criticalField p T =
      if 0 < T ∧ T ≤ criticalTemp p ∧ gapFun p T (1.245 * T / p.muB) 0 ≤ 0 then
        Classical.epsilon fun H : ℝ ↦ 0 ≤ H ∧ H ≤ 1.245 * T / p.muB ∧ gapFun p T H 0 = 0
      else 0 := (rfl)

/-- Existence and uniqueness of a root $H \in [0, 1.245\,T / \mu_B]$ of `gapFun p T H 0 = 0`
whenever `p.IsPositive`, `0 < T`, `T ≤ criticalTemp p`, and
`gapFun p T (1.245 * T / p.muB) 0 ≤ 0`. -/
theorem existsUnique_criticalField {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    ∃! H : ℝ, 0 ≤ H ∧ H ≤ 1.245 * T / p.muB ∧ gapFun p T H 0 = 0 := by
  have hleft_nn : 0 ≤ gapFun p T 0 0 := by
    rcases hT_le.eq_or_lt with rfl | hlt
    · exact (criticalTemp_spec hp).ge
    · exact (gapFun_zero_zero_pos_of_lt hp hT hlt).le
  set Hmax := 1.245 * T / p.muB
  have hHmax_nn : 0 ≤ Hmax := div_nonneg (mul_nonneg (by norm_num) hT.le) hp.muB_pos.le
  have hcont : ContinuousOn (fun H : ℝ ↦ gapFun p T H 0) (Set.Icc 0 Hmax) := fun H _ ↦
    (hasDerivAt_gapFun_H p (mem_gapDomainOpen_zero hT)).continuousAt.continuousWithinAt
  obtain ⟨H, hH_mem, hH_eq⟩ := intermediate_value_Icc' hHmax_nn hcont ⟨hbound, hleft_nn⟩
  refine ⟨H, ⟨hH_mem.1, hH_mem.2, hH_eq⟩, fun H' ⟨hH'0, hH'm, hH'eq⟩ ↦ ?_⟩
  exact (strictAntiOn_gapFun_H hp hT le_rfl).injOn ⟨hH'0, hH'm⟩ hH_mem (hH'eq.trans hH_eq.symm)

private lemma criticalField_props {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    0 ≤ criticalField p T ∧ criticalField p T ≤ 1.245 * T / p.muB ∧
      gapFun p T (criticalField p T) 0 = 0 := by
  have hcond : 0 < T ∧ T ≤ criticalTemp p ∧ gapFun p T (1.245 * T / p.muB) 0 ≤ 0 :=
    ⟨hT, hT_le, hbound⟩
  rw [criticalField_def]
  split_ifs
  exact Classical.epsilon_spec (existsUnique_criticalField hp hT hT_le hbound).exists

/-- Nonnegativity of `criticalField p T` under the existence hypotheses. -/
theorem criticalField_nonneg {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    0 ≤ criticalField p T :=
  (criticalField_props hp hT hT_le hbound).1

/-- Upper bound `criticalField p T ≤ 1.245 * T / p.muB` under the existence hypotheses. -/
theorem criticalField_le {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    criticalField p T ≤ 1.245 * T / p.muB :=
  (criticalField_props hp hT hT_le hbound).2.1

/-- Defining implicit equation `gapFun p T (criticalField p T) 0 = 0`. -/
theorem criticalField_spec {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    gapFun p T (criticalField p T) 0 = 0 :=
  (criticalField_props hp hT hT_le hbound).2.2

/-- Uniqueness of `criticalField p T`: any `H ∈ [0, 1.245 * T / p.muB]` with
`gapFun p T H 0 = 0` equals `criticalField p T`. -/
theorem criticalField_unique {p : GapParams} (hp : p.IsPositive) {T H : ℝ} (hT : 0 < T)
    (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0)
    (hH0 : 0 ≤ H) (hHm : H ≤ 1.245 * T / p.muB) (hF : gapFun p T H 0 = 0) :
    H = criticalField p T :=
  (existsUnique_criticalField hp hT hT_le hbound).unique ⟨hH0, hHm, hF⟩
    (criticalField_props hp hT hT_le hbound)

/-- At $T = \tau_1$, the critical magnetic field vanishes: `criticalField p (criticalTemp p) = 0`.
-/
theorem criticalField_at_criticalTemp {p : GapParams} (hp : p.IsPositive) :
    criticalField p (criticalTemp p) = 0 := by
  have hτ : 0 < criticalTemp p := criticalTemp_pos hp
  have hmax : 0 < 1.245 * criticalTemp p / p.muB :=
    div_pos (mul_pos (by norm_num) hτ) hp.muB_pos
  have hbound : gapFun p (criticalTemp p) (1.245 * criticalTemp p / p.muB) 0 ≤ 0 := by
    have hlt := strictAntiOn_gapFun_H hp hτ le_rfl
      (Set.left_mem_Icc.mpr hmax.le) (Set.right_mem_Icc.mpr hmax.le) hmax
    linarith [criticalTemp_spec hp]
  exact (criticalField_unique hp hτ le_rfl hbound le_rfl hmax.le (criticalTemp_spec hp)).symm

/-- For `T < criticalTemp p`, `criticalField p T` is strictly positive. -/
theorem criticalField_pos_of_lt {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T)
    (hT_lt : T < criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0) :
    0 < criticalField p T := by
  have hnn := criticalField_nonneg hp hT hT_lt.le hbound
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hspec := criticalField_spec hp hT hT_lt.le hbound
  rw [← h0] at hspec
  exact (gapFun_zero_zero_pos_of_lt hp hT hT_lt).ne' hspec

private lemma gapFun_maxH_neg_of_box {p : GapParams} (hp : p.IsPositive) {T₀ T : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) (hT : T₀ ≤ T) :
    gapFun p T (1.24 * T₀ / p.muB) 0 ≤ 0 ∧ gapFun p T (1.245 * T / p.muB) 0 < 0 := by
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
  have hmax : 1.245 * T / p.muB ∈ Set.Icc 0 (1.245 * T / p.muB) :=
    Set.right_mem_Icc.mpr hmax_nn
  have hH₀_mem : H₀ ∈ Set.Icc 0 (1.245 * T / p.muB) := ⟨hH₀_nn, hH₀_lt.le⟩
  have hneg := strictAntiOn_gapFun_H hp hTpos le_rfl hH₀_mem hmax hH₀_lt
  exact ⟨hle, lt_of_lt_of_le hneg hle⟩

/-- Existence and uniqueness of `H_c(T) ∈ [0, 1.24 * T₀ / μ_B]` on the full temperature interval
`[T₀, τ₁]` whenever `0 < T₀` and `gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0`. -/
theorem existsUnique_criticalField_box {p : GapParams} (hp : p.IsPositive) {T₀ T : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT : T ∈ Set.Icc T₀ (criticalTemp p)) :
    ∃! H : ℝ, H ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧ gapFun p T H 0 = 0 := by
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT.1
  set H₀ := 1.24 * T₀ / p.muB
  have hH₀_nn : 0 ≤ H₀ := div_nonneg (mul_nonneg (by norm_num) hT₀.le) hp.muB_pos.le
  have hleft_nn : 0 ≤ gapFun p T 0 0 := by
    rcases hT.2.eq_or_lt with hτ | hlt
    · rw [hτ]; exact (criticalTemp_spec hp).ge
    · exact (gapFun_zero_zero_pos_of_lt hp hTpos hlt).le
  have hright_le := (gapFun_maxH_neg_of_box hp hT₀ hbound hT.1).1
  have hcont : ContinuousOn (fun H : ℝ ↦ gapFun p T H 0) (Set.Icc 0 H₀) := fun H _ ↦
    (hasDerivAt_gapFun_H p (mem_gapDomainOpen_zero hTpos)).continuousAt.continuousWithinAt
  obtain ⟨H, hH_mem, hH_eq⟩ := intermediate_value_Icc' hH₀_nn hcont ⟨hright_le, hleft_nn⟩
  have hsub : Set.Icc 0 H₀ ⊆ Set.Icc 0 (1.245 * T / p.muB) :=
    Set.Icc_subset_Icc_right (div_le_div_of_nonneg_right (by linarith [hT.1]) hp.muB_pos.le)
  refine ⟨H, ⟨hH_mem, hH_eq⟩, fun H' ⟨hH'_mem, hH'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_gapFun_H hp hTpos le_rfl).injOn (hsub hH'_mem) (hsub hH_mem)
    (hH'_eq.trans hH_eq.symm)

/-- Under the box hypothesis `gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0`, `criticalField p T` lies
inside `[0, 1.24 * T₀ / p.muB]` for every `T ∈ [T₀, τ₁]`. -/
theorem criticalField_le_box {p : GapParams} (hp : p.IsPositive) {T₀ T : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT : T ∈ Set.Icc T₀ (criticalTemp p)) :
    criticalField p T ≤ 1.24 * T₀ / p.muB := by
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT.1
  have hmax := (gapFun_maxH_neg_of_box hp hT₀ hbound hT.1).2
  obtain ⟨H, hH_mem, hH_eq⟩ := (existsUnique_criticalField_box hp hT₀ hbound hT).exists
  have hHm : H ≤ 1.245 * T / p.muB :=
    hH_mem.2.trans (div_le_div_of_nonneg_right (by linarith [hT.1]) hp.muB_pos.le)
  rw [← criticalField_unique hp hTpos hT.2 hmax.le hH_mem.1 hHm hH_eq]
  exact hH_mem.2

/-- Under the box hypothesis `gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0`, `criticalField p T` is
strictly smaller than `1.245 * T / p.muB` for every `T ∈ [T₀, τ₁]`. -/
theorem criticalField_lt_maxH {p : GapParams} (hp : p.IsPositive) {T₀ T : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0)
    (hT : T ∈ Set.Icc T₀ (criticalTemp p)) :
    criticalField p T < 1.245 * T / p.muB :=
  lt_of_le_of_lt (criticalField_le_box hp hT₀ hbound hT)
    (div_lt_div_of_pos_right (by linarith [hT.1]) hp.muB_pos)

/-- For every `p.IsPositive`, there exists a lower temperature threshold `T₀ ∈ (0, τ₁)` satisfying
the box condition `gapFun p T₀ (1.24 * T₀ / p.muB) 0 < 0`. -/
theorem exists_threshold_gapFun_maxH_neg {p : GapParams} (hp : p.IsPositive) :
    ∃ T₀ ∈ Set.Ioo 0 (criticalTemp p), gapFun p T₀ (1.24 * T₀ / p.muB) 0 < 0 := by
  set τ₁ := criticalTemp p
  have hτ : 0 < τ₁ := criticalTemp_pos hp
  set H₁ := 1.24 * τ₁ / p.muB
  have hH₁_pos : 0 < H₁ := div_pos (mul_pos (by norm_num) hτ) hp.muB_pos
  have hH₁_le : H₁ ≤ 1.245 * τ₁ / p.muB :=
    div_le_div_of_nonneg_right (by linarith) hp.muB_pos.le
  have hmax_nn : 0 ≤ 1.245 * τ₁ / p.muB :=
    div_nonneg (mul_nonneg (by norm_num) hτ.le) hp.muB_pos.le
  have hneg : gapFun p τ₁ H₁ 0 < 0 := by
    have hlt := strictAntiOn_gapFun_H hp hτ le_rfl
      (Set.left_mem_Icc.mpr hmax_nn) ⟨hH₁_pos.le, hH₁_le⟩ hH₁_pos
    linarith [criticalTemp_spec hp]
  have hcont : ContinuousAt (fun T : ℝ ↦ gapFun p T (1.24 * T / p.muB) 0) τ₁ :=
    continuousAt_gapFun_linear_zero p hτ
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hneg))
  set T₀ := max (τ₁ / 2) (τ₁ - δ / 2)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (half_pos hτ) (le_max_left _ _)
  have hT₀_lt : T₀ < τ₁ := max_lt (half_lt_self hτ) (by linarith)
  have hdist : dist T₀ τ₁ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hT₀_lt)]
    have : τ₁ - δ / 2 ≤ T₀ := le_max_right _ _
    linarith
  exact ⟨T₀, ⟨hT₀_pos, hT₀_lt⟩, hδ_lt hdist⟩

/-- Sign characterization below `H_c(T)`: `0 ≤ H < H_c(T)` implies `0 < gapFun p T H 0`. -/
theorem gapFun_pos_of_lt_criticalField {p : GapParams} (hp : p.IsPositive) {T H : ℝ}
    (hT : 0 < T) (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0)
    (hH0 : 0 ≤ H) (hH : H < criticalField p T) : 0 < gapFun p T H 0 := by
  have hHc_le := criticalField_le hp hT hT_le hbound
  have hspec := criticalField_spec hp hT hT_le hbound
  have hlt := strictAntiOn_gapFun_H hp hT le_rfl ⟨hH0, hH.le.trans hHc_le⟩
    ⟨hH0.trans hH.le, hHc_le⟩ hH
  linarith

/-- Sign characterization above `H_c(T)`: `H_c(T) < H ≤ 1.245 * T / p.muB` implies
`gapFun p T H 0 < 0`. -/
theorem gapFun_neg_of_criticalField_lt {p : GapParams} (hp : p.IsPositive) {T H : ℝ}
    (hT : 0 < T) (hT_le : T ≤ criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 ≤ 0)
    (hH : criticalField p T < H) (hHm : H ≤ 1.245 * T / p.muB) : gapFun p T H 0 < 0 := by
  have hHc0 := criticalField_nonneg hp hT hT_le hbound
  have hHc_le := criticalField_le hp hT hT_le hbound
  have hspec := criticalField_spec hp hT hT_le hbound
  have hlt := strictAntiOn_gapFun_H hp hT le_rfl ⟨hHc0, hHc_le⟩
    ⟨hHc0.trans hH.le, hHm⟩ hH
  linarith

/-! ### 2. Smoothness away from $\tau_1$, exact derivative, monotonicity, and continuity -/

private noncomputable def mulRightEquiv (b : ℝ) (hb : b ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun := fun x ↦ x * b
  invFun := fun x ↦ x / b
  left_inv := fun x ↦ mul_div_cancel_right₀ x hb
  right_inv := fun x ↦ div_mul_cancel₀ x hb
  map_add' := fun x y ↦ add_mul x y b
  map_smul' := fun c x ↦ by simp [smul_eq_mul]; ring
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.div_const b

private lemma criticalField_local_implicit {p : GapParams} (hp : p.IsPositive) {T₁ : ℝ}
    (hT₁ : 0 < T₁) (hT₁_lt : T₁ < criticalTemp p)
    (hbound : gapFun p T₁ (1.245 * T₁ / p.muB) 0 < 0) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ ∞ ψ T₁ ∧
      HasDerivAt ψ (-(partialTGapFun p T₁ (criticalField p T₁) 0) /
        (partialHGapFun p T₁ (criticalField p T₁) 0)) T₁ ∧
      ψ =ᶠ[𝓝 T₁] criticalField p := by
  set H₁ := criticalField p T₁
  have hH₁_pos : 0 < H₁ := criticalField_pos_of_lt hp hT₁ hT₁_lt hbound.le
  have hH₁_le : H₁ ≤ 1.245 * T₁ / p.muB := criticalField_le hp hT₁ hT₁_lt.le hbound.le
  have hH₁_spec : gapFun p T₁ H₁ 0 = 0 := criticalField_spec hp hT₁ hT₁_lt.le hbound.le
  have hH₁_lt : H₁ < 1.245 * T₁ / p.muB := lt_of_le_of_ne hH₁_le fun heq ↦ by
    rw [heq] at hH₁_spec; exact hbound.ne hH₁_spec
  let G : ℝ × ℝ → ℝ := fun q ↦ gapFun p q.1 q.2 0
  let W : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hW : IsOpen W := isOpen_lt continuous_const continuous_fst
  have hG_cd : ContDiffOn ℝ ∞ G W :=
    (contDiffOn_gapFun p).comp
      ((by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1, q.2, (0 : ℝ)))).contDiffOn)
      fun _ hq ↦ mem_gapDomainOpen_zero hq
  have hG_at : ContDiffAt ℝ ∞ G (T₁, H₁) := hG_cd.contDiffAt (hW.mem_nhds hT₁)
  have hfd_G : HasFDerivAt G (fderiv ℝ G (T₁, H₁)) (T₁, H₁) :=
    (hG_at.differentiableAt (by simp)).hasFDerivAt
  have hHT₁ : p.muB * H₁ / T₁ ≤ 1.245 := by
    have hm := (le_div_iff₀ hp.muB_pos).mp hH₁_le
    exact (div_le_iff₀ hT₁).mpr (by linarith)
  have hG_T : fderiv ℝ G (T₁, H₁) (1, 0) = partialTGapFun p T₁ H₁ 0 := by
    have hd := hfd_G.comp_hasDerivAt T₁ ((hasDerivAt_id' T₁).prodMk (hasDerivAt_const T₁ H₁))
    exact hd.unique (hasDerivAt_gapFun_T p (mem_gapDomainOpen_zero hT₁))
  have hG_H : fderiv ℝ G (T₁, H₁) (0, 1) = partialHGapFun p T₁ H₁ 0 := by
    have hd := hfd_G.comp_hasDerivAt H₁ ((hasDerivAt_const H₁ T₁).prodMk (hasDerivAt_id' H₁))
    exact hd.unique (hasDerivAt_gapFun_H p (mem_gapDomainOpen_zero hT₁))
  have hparH_neg : partialHGapFun p T₁ H₁ 0 < 0 :=
    partialHGapFun_neg_of_pos hp hT₁ hH₁_pos hHT₁ le_rfl
  have hparH_ne : partialHGapFun p T₁ H₁ 0 ≠ 0 := hparH_neg.ne
  have hi_eq : (mulRightEquiv (partialHGapFun p T₁ H₁ 0) hparH_ne : ℝ →L[ℝ] ℝ) =
      fderiv ℝ G (T₁, H₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, mulRightEquiv, ContinuousLinearEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk]
    have hsm : ((0 : ℝ), x) = x • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, hG_H, smul_eq_mul]
    rfl
  have hi : (fderiv ℝ G (T₁, H₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨mulRightEquiv (partialHGapFun p T₁ H₁ 0) hparH_ne, hi_eq⟩
  obtain ⟨U, hU_open, hT₁U, hcd_U⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG_cd hW hT₁ (by simp) hi
  set ψ := hG_at.implicitFunction (by simp) hi
  have hψ_self : ψ T₁ = H₁ := hG_at.implicitFunction_apply_self (by simp) hi
  have hψ_cd : ContDiffAt ℝ ∞ ψ T₁ := hcd_U.contDiffAt (hU_open.mem_nhds hT₁U)
  have hψ_eq0 : ∀ᶠ t in 𝓝 T₁, G (t, ψ t) = 0 := by
    filter_upwards [hG_at.eventually_apply_implicitFunction (by simp) hi] with t ht
    exact ht.trans hH₁_spec
  have hcont_bound : ContinuousAt (fun t : ℝ ↦ gapFun p t (1.245 * t / p.muB) 0) T₁ :=
    continuousAt_gapFun_linear_zero p hT₁
  have hψ_cont : ContinuousAt ψ T₁ := hψ_cd.continuousAt
  have hlt_max : ∀ᶠ t in 𝓝 T₁, ψ t < 1.245 * t / p.muB := by
    have hsub : ContinuousAt (fun t : ℝ ↦ 1.245 * t / p.muB - ψ t) T₁ :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1.245 * t / p.muB) T₁).sub hψ_cont
    have hpos : 0 < 1.245 * T₁ / p.muB - ψ T₁ := by rw [hψ_self]; linarith
    filter_upwards [hsub.eventually (lt_mem_nhds hpos)] with t ht
    linarith
  have hev_eq : ψ =ᶠ[𝓝 T₁] criticalField p := by
    filter_upwards [(isOpen_Ioo.mem_nhds ⟨hT₁, hT₁_lt⟩),
      hcont_bound.eventually (gt_mem_nhds hbound),
      hψ_cont.eventually (lt_mem_nhds (hψ_self.symm ▸ hH₁_pos)),
      hlt_max, hψ_eq0] with t ht_ioo ht_bd ht_pos ht_lt ht_eq
    exact criticalField_unique hp ht_ioo.1 ht_ioo.2.le ht_bd.le ht_pos.le ht_lt.le ht_eq
  have hstrict := hG_at.hasStrictFDerivAt_implicitFunction (by simp) hi
  have hderiv : HasDerivAt ψ (-(partialTGapFun p T₁ H₁ 0) / (partialHGapFun p T₁ H₁ 0)) T₁ := by
    have hd1 := hstrict.hasFDerivAt.comp_hasDerivAt T₁ (hasDerivAt_id' T₁)
    refine hd1.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.inl_apply]
    rw [← hi_eq, ContinuousLinearMap.inverse_equiv, hG_T]
    change -((partialTGapFun p T₁ H₁ 0) / (partialHGapFun p T₁ H₁ 0)) = _
    rw [neg_div]
  exact ⟨ψ, hψ_cd, hderiv, hev_eq⟩

/-- Smoothness (`ContDiffAt ℝ ∞`) of `criticalField p` at every `T ∈ (0, τ₁)` satisfying
`gapFun p T (1.245 * T / p.muB) 0 < 0`. -/
theorem contDiffAt_criticalField {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT : 0 < T) (hT_lt : T < criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 < 0) :
    ContDiffAt ℝ ∞ (criticalField p) T := by
  obtain ⟨ψ, hψ_cd, _, hev⟩ := criticalField_local_implicit hp hT hT_lt hbound
  exact hψ_cd.congr_of_eventuallyEq hev.symm

/-- Smoothness (`ContDiffOn ℝ ∞`) of `criticalField p` on `[T₀, τ₁)` under `0 < T₀` and
`gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0`. -/
theorem contDiffOn_criticalField {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ContDiffOn ℝ ∞ (criticalField p) (Set.Ico T₀ (criticalTemp p)) := fun _ hT ↦
  (contDiffAt_criticalField hp (lt_of_lt_of_le hT₀ hT.1) hT.2
    (gapFun_maxH_neg_of_box hp hT₀ hbound hT.1).2).contDiffWithinAt

/-- Exact derivative of `criticalField p` at `T ∈ (0, τ₁)` satisfying
`gapFun p T (1.245 * T / p.muB) 0 < 0`. -/
theorem hasDerivAt_criticalField {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT : 0 < T) (hT_lt : T < criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 < 0) :
    HasDerivAt (criticalField p)
      (-(partialTGapFun p T (criticalField p T) 0) /
        (partialHGapFun p T (criticalField p T) 0)) T := by
  obtain ⟨ψ, _, hψ_d, hev⟩ := criticalField_local_implicit hp hT hT_lt hbound
  exact hψ_d.congr_of_eventuallyEq hev.symm

/-- Exact formula for `deriv (criticalField p) T`. -/
theorem deriv_criticalField_eq {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT : 0 < T) (hT_lt : T < criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 < 0) :
    deriv (criticalField p) T =
      -(partialTGapFun p T (criticalField p T) 0) /
        (partialHGapFun p T (criticalField p T) 0) :=
  (hasDerivAt_criticalField hp hT hT_lt hbound).deriv

/-- Strict negativity of `deriv (criticalField p) T` for `T ∈ (0, τ₁)` satisfying
`gapFun p T (1.245 * T / p.muB) 0 < 0`. -/
theorem deriv_criticalField_neg {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT : 0 < T) (hT_lt : T < criticalTemp p) (hbound : gapFun p T (1.245 * T / p.muB) 0 < 0) :
    deriv (criticalField p) T < 0 := by
  rw [deriv_criticalField_eq hp hT hT_lt hbound]
  set H := criticalField p T
  have hH_pos : 0 < H := criticalField_pos_of_lt hp hT hT_lt hbound.le
  have hH_le : H ≤ 1.245 * T / p.muB := criticalField_le hp hT hT_lt.le hbound.le
  have hHT : p.muB * H / T ≤ 1.245 := by
    have hm := (le_div_iff₀ hp.muB_pos).mp hH_le
    exact (div_le_iff₀ hT).mpr (by linarith)
  have hT_neg : partialTGapFun p T H 0 < 0 := partialTGapFun_neg hp hT hH_pos.le hHT le_rfl
  have hH_neg : partialHGapFun p T H 0 < 0 := partialHGapFun_neg_of_pos hp hT hH_pos hHT le_rfl
  exact div_neg_of_pos_of_neg (neg_pos.mpr hT_neg) hH_neg

/-- Strict decreasingness of `criticalField p` on the domain where it solves
`gapFun p T H 0 = 0` inside `[0, 1.245 * T / p.muB]`. -/
theorem strictAntiOn_criticalField {p : GapParams} (hp : p.IsPositive) :
    StrictAntiOn (criticalField p)
      {T : ℝ | 0 < T ∧ T ≤ criticalTemp p ∧ gapFun p T (1.245 * T / p.muB) 0 ≤ 0} := by
  intro T₁ hT₁ T₂ hT₂ hT12
  rcases hT₁ with ⟨hT₁pos, hT₁le, hbound₁⟩
  rcases hT₂ with ⟨hT₂pos, hT₂le, hbound₂⟩
  have hH₁_nn := criticalField_nonneg hp hT₁pos hT₁le hbound₁
  have hH₁_le := criticalField_le hp hT₁pos hT₁le hbound₁
  have hHT₁ : p.muB * criticalField p T₁ / T₁ ≤ 1.245 := by
    have hm := (le_div_iff₀ hp.muB_pos).mp hH₁_le
    exact (div_le_iff₀ hT₁pos).mpr (by linarith)
  have hgap_neg : gapFun p T₂ (criticalField p T₁) 0 < 0 := by
    have hT_lt := strictAntiOn_gapFun_T hp hT₁pos hH₁_nn hHT₁ le_rfl Set.self_mem_Ici
      (Set.mem_Ici.mpr hT12.le) hT12
    linarith [criticalField_spec hp hT₁pos hT₁le hbound₁]
  by_contra! hle
  rcases hle.eq_or_lt with h_eq | hlt
  · rw [h_eq] at hgap_neg
    exact hgap_neg.ne (criticalField_spec hp hT₂pos hT₂le hbound₂)
  · have hpos := gapFun_pos_of_lt_criticalField hp hT₂pos hT₂le hbound₂ hH₁_nn hlt
    linarith

/-- Strict decreasingness of `criticalField p` on `[T₀, τ₁]` under `0 < T₀` and
`gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0`. -/
theorem strictAntiOn_criticalField_box {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    StrictAntiOn (criticalField p) (Set.Icc T₀ (criticalTemp p)) :=
  (strictAntiOn_criticalField hp).mono fun _ hT ↦
    ⟨lt_of_lt_of_le hT₀ hT.1, hT.2, (gapFun_maxH_neg_of_box hp hT₀ hbound hT.1).2.le⟩

/-- Left continuity of `criticalField p` at `T = criticalTemp p`. -/
theorem continuousWithinAt_criticalField_criticalTemp {p : GapParams} (hp : p.IsPositive) :
    ContinuousWithinAt (criticalField p) (Set.Iic (criticalTemp p)) (criticalTemp p) := by
  set τ₁ := criticalTemp p
  have hτ : 0 < τ₁ := criticalTemp_pos hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h2mu_pos : 0 < 2 * p.muB := mul_pos two_pos hp.muB_pos
  have hhalf_max_pos : 0 < 1.245 * τ₁ / (2 * p.muB) :=
    div_pos (mul_pos (by norm_num) hτ) h2mu_pos
  have hmax_pos : 0 < 1.245 * τ₁ / p.muB := div_pos (mul_pos (by norm_num) hτ) hp.muB_pos
  set Hplus := min (ε / 2) (1.245 * τ₁ / (2 * p.muB))
  have hHplus_pos : 0 < Hplus := lt_min (half_pos hε) hhalf_max_pos
  have hHplus_lt_max : Hplus < 1.245 * τ₁ / p.muB :=
    (min_le_right _ _).trans_lt
      (by rw [div_lt_div_iff₀ h2mu_pos hp.muB_pos]; nlinarith [hp.muB_pos, hτ])
  have hFplus_neg : gapFun p τ₁ Hplus 0 < 0 := by
    have hlt := strictAntiOn_gapFun_H hp hτ le_rfl (Set.left_mem_Icc.mpr hmax_pos.le)
      ⟨hHplus_pos.le, hHplus_lt_max.le⟩ hHplus_pos
    linarith [criticalTemp_spec hp]
  have hF_bd_neg : gapFun p τ₁ (1.245 * τ₁ / p.muB) 0 < 0 := by
    have hlt := strictAntiOn_gapFun_H hp hτ le_rfl (Set.left_mem_Icc.mpr hmax_pos.le)
      (Set.right_mem_Icc.mpr hmax_pos.le) hmax_pos
    linarith [criticalTemp_spec hp]
  have hcont_plus : ContinuousAt (fun T : ℝ ↦ gapFun p T Hplus 0) τ₁ :=
    continuousAt_gapFun_zero_slice p hτ Hplus
  have hcont_bd : ContinuousAt (fun T : ℝ ↦ gapFun p T (1.245 * T / p.muB) 0) τ₁ :=
    continuousAt_gapFun_linear_zero p hτ
  obtain ⟨δ, hδ, hδ_good⟩ := Metric.eventually_nhds_iff.mp
    (((lt_mem_nhds hτ).and (hcont_plus.eventually (gt_mem_nhds hFplus_neg))).and
      (hcont_bd.eventually (gt_mem_nhds hF_bd_neg)))
  set δ₂ := (1.245 * τ₁ / p.muB - Hplus) * p.muB / 1.245
  have hδ₂ : 0 < δ₂ := div_pos (mul_pos (sub_pos.mpr hHplus_lt_max) hp.muB_pos) (by norm_num)
  refine ⟨min δ δ₂, lt_min hδ hδ₂, fun T hT hdist ↦ ?_⟩
  obtain ⟨⟨hTpos, hFplus⟩, hFbd⟩ := hδ_good (lt_of_lt_of_le hdist (min_le_left _ _))
  have hH_nn := criticalField_nonneg hp hTpos hT hFbd.le
  have hHplus_le : Hplus ≤ 1.245 * T / p.muB := by
    have hd : |T - τ₁| < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hδ₂_eq : τ₁ - δ₂ = Hplus * p.muB / 1.245 := by
      dsimp [δ₂]; field_simp [hp.muB_pos.ne']; ring
    have hT_gt : Hplus * p.muB / 1.245 < T := by linarith [(abs_lt.mp hd).1]
    have hmul := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.245)).mp hT_gt
    rw [le_div_iff₀ hp.muB_pos]
    linarith
  have hH_lt : criticalField p T < Hplus := by
    by_contra! hge
    rcases hge.eq_or_lt with heq | hlt
    · rw [heq] at hFplus; exact hFplus.ne (criticalField_spec hp hTpos hT hFbd.le)
    · have hpos := gapFun_pos_of_lt_criticalField hp hTpos hT hFbd.le hHplus_pos.le hlt
      linarith
  rw [Real.dist_eq, criticalField_at_criticalTemp hp, sub_zero, abs_of_nonneg hH_nn]
  exact hH_lt.trans ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- Continuity of `criticalField p` on `[T₀, τ₁]` under `0 < T₀` and
`gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0`. -/
theorem continuousOn_criticalField {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ContinuousOn (criticalField p) (Set.Icc T₀ (criticalTemp p)) := by
  intro T hT
  rcases hT.2.eq_or_lt with hτ | hlt
  · rw [hτ]
    exact (continuousWithinAt_criticalField_criticalTemp hp).mono fun _ ht ↦ ht.2
  · exact (contDiffAt_criticalField hp (lt_of_lt_of_le hT₀ hT.1) hlt
      (gapFun_maxH_neg_of_box hp hT₀ hbound hT.1).2).continuousAt.continuousWithinAt

/-! ### 3. Boundary asymptotics of $H_c$ and $H_c^2$ at $\tau_1$ and `sampleGapParams` bounds -/

/-- The squared critical field $T \mapsto H_c(T)^2$ has a finite strictly negative left derivative
at $T = \tau_1$, equal to $-2\,\partial_T F(\tau_1, 0, 0) / Q(\tau_1, 0)$. -/
theorem criticalField_sq_hasDerivWithinAt_criticalTemp {p : GapParams} (hp : p.IsPositive) :
    HasDerivWithinAt (fun T : ℝ ↦ criticalField p T ^ 2)
      (-2 * partialTGapFun p (criticalTemp p) 0 0 / partialHOverH p (criticalTemp p) 0)
      (Set.Iic (criticalTemp p)) (criticalTemp p) := by
  set τ₁ := criticalTemp p
  set φ : ℝ → ℝ := fun T ↦ criticalField p T ^ 2
  set L : ℝ := -2 * partialTGapFun p τ₁ 0 0 / partialHOverH p τ₁ 0
  have hτ : 0 < τ₁ := criticalTemp_pos hp
  have hparT_neg : partialTGapFun p τ₁ 0 0 < 0 :=
    partialTGapFun_neg hp hτ le_rfl (by simp; norm_num) le_rfl
  have hQ_neg : partialHOverH p τ₁ 0 < 0 := partialHOverH_at_zero_neg hp hτ
  have hL_neg : L < 0 := div_neg_of_pos_of_neg (by nlinarith) hQ_neg
  have hcont_φ : ContinuousWithinAt φ (Set.Iic τ₁) τ₁ :=
    (continuousWithinAt_criticalField_criticalTemp hp).pow 2
  have hmax_pos : 0 < 1.245 * τ₁ / p.muB :=
    div_pos (mul_pos (by norm_num) hτ) hp.muB_pos
  have hbd_τ₁ : gapFun p τ₁ (1.245 * τ₁ / p.muB) 0 < 0 := by
    have hlt := strictAntiOn_gapFun_H hp hτ le_rfl (Set.left_mem_Icc.mpr hmax_pos.le)
      (Set.right_mem_Icc.mpr hmax_pos.le) hmax_pos
    linarith [criticalTemp_spec hp]
  have hcont_bd : ContinuousAt (fun T : ℝ ↦ gapFun p T (1.245 * T / p.muB) 0) τ₁ :=
    continuousAt_gapFun_linear_zero p hτ
  have hev_deriv : ∀ᶠ T in 𝓝[<] τ₁,
      deriv φ T = -2 * partialTGapFun p T (criticalField p T) 0 /
        partialHOverH p T (criticalField p T) := by
    have hlt_ev : ∀ᶠ T in 𝓝[<] τ₁, T < τ₁ := eventually_nhdsWithin_of_forall fun _ h ↦ h
    have hpos_ev : ∀ᶠ T in 𝓝[<] τ₁, 0 < T :=
      nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hτ)
    have hbd_ev : ∀ᶠ T in 𝓝[<] τ₁, gapFun p T (1.245 * T / p.muB) 0 < 0 :=
      nhdsWithin_le_nhds (hcont_bd.eventually (gt_mem_nhds hbd_τ₁))
    filter_upwards [hpos_ev, hlt_ev, hbd_ev] with T hT hT_lt hT_bd
    have hH_pos : 0 < criticalField p T := criticalField_pos_of_lt hp hT hT_lt hT_bd.le
    have hd_Hc := hasDerivAt_criticalField hp hT hT_lt hT_bd
    have hd_φ : HasDerivAt φ
        (2 * criticalField p T *
          (-(partialTGapFun p T (criticalField p T) 0) /
            partialHGapFun p T (criticalField p T) 0)) T := by
      have hm := hd_Hc.mul hd_Hc
      refine hm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp [φ]; ring)
        |>.congr_deriv (by ring)
    rw [hd_φ.deriv, partialHGapFun_eq_mul_partialHOverH p T (criticalField p T) hT]
    have hHT : p.muB * criticalField p T / T ≤ 1.245 := by
      have hm := (le_div_iff₀ hp.muB_pos).mp (criticalField_le hp hT hT_lt.le hT_bd.le)
      exact (div_le_iff₀ hT).mpr (by linarith)
    have hparH_ne : partialHGapFun p T (criticalField p T) 0 ≠ 0 :=
      (partialHGapFun_neg_of_pos hp hT hH_pos hHT le_rfl).ne
    have hQ_ne : partialHOverH p T (criticalField p T) ≠ 0 := fun h0 ↦ by
      apply hparH_ne
      rw [partialHGapFun_eq_mul_partialHOverH p T (criticalField p T) hT, h0, mul_zero]
    field_simp [hH_pos.ne', hQ_ne]
  have hHc_tend : Tendsto (criticalField p) (𝓝[<] τ₁) (𝓝 0) := by
    have h := (continuousWithinAt_criticalField_criticalTemp hp).mono Iio_subset_Iic_self
    rwa [ContinuousWithinAt, criticalField_at_criticalTemp hp] at h
  have hT_tend : Tendsto (fun T : ℝ ↦ (T, criticalField p T, (0 : ℝ))) (𝓝[<] τ₁)
      (𝓝 (τ₁, 0, 0)) := by
    have hp1 : Tendsto (fun T : ℝ ↦ (T, criticalField p T, (0 : ℝ))) (𝓝[<] τ₁)
        (𝓝 τ₁ ×ˢ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk
        (hHc_tend.prodMk tendsto_const_nhds)
    simpa only [← nhds_prod_eq] using hp1
  have hT2_tend : Tendsto (fun T : ℝ ↦ (T, criticalField p T)) (𝓝[<] τ₁) (𝓝 (τ₁, 0)) := by
    have hp2 : Tendsto (fun T : ℝ ↦ (T, criticalField p T)) (𝓝[<] τ₁) (𝓝 τ₁ ×ˢ 𝓝 (0 : ℝ)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk hHc_tend
    simpa only [← nhds_prod_eq] using hp2
  have hnum_tend : Tendsto (fun T : ℝ ↦ -2 * partialTGapFun p T (criticalField p T) 0)
      (𝓝[<] τ₁) (𝓝 (-2 * partialTGapFun p τ₁ 0 0)) := by
    have hcont_at : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ partialTGapFun p q.1 q.2.1 q.2.2)
        (τ₁, 0, 0) :=
      (continuousOn_partialTGapFun p).continuousAt
        (isOpen_gapDomainOpen.mem_nhds (mem_gapDomainOpen_zero hτ))
    exact tendsto_const_nhds.mul (hcont_at.tendsto.comp hT_tend)
  have hden_tend : Tendsto (fun T : ℝ ↦ partialHOverH p T (criticalField p T))
      (𝓝[<] τ₁) (𝓝 (partialHOverH p τ₁ 0)) := by
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦ partialHOverH p q.1 q.2) (τ₁, 0) :=
      (continuousOn_partialHOverH p).continuousAt (hopen.mem_nhds hτ)
    exact hcont_at.tendsto.comp hT2_tend
  have hderiv_tend : Tendsto (deriv φ) (𝓝[<] τ₁) (𝓝 L) :=
    (hnum_tend.div hden_tend hQ_neg.ne).congr' (hev_deriv.mono fun _ h ↦ h.symm)
  exact hasDerivWithinAt_Iio_iff_Iic.mp
    (TauCeti.hasDerivWithinAt_Iio_of_tendsto_deriv_of_ne_zero hcont_φ hL_neg.ne hderiv_tend)

/-- On the closed interval `[T₀, τ₁]`, the squared critical field `T ↦ criticalField p T ^ 2`
is $C^1$ whenever `0 < T₀ < criticalTemp p` and `gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0`. -/
theorem contDiffOn_criticalField_sq {p : GapParams} (hp : p.IsPositive) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hT₀_lt : T₀ < criticalTemp p)
    (hbound : gapFun p T₀ (1.24 * T₀ / p.muB) 0 ≤ 0) :
    ContDiffOn ℝ 1 (fun T : ℝ ↦ criticalField p T ^ 2) (Set.Icc T₀ (criticalTemp p)) := by
  set τ₁ := criticalTemp p
  set φ : ℝ → ℝ := fun T ↦ criticalField p T ^ 2
  set L : ℝ := -2 * partialTGapFun p τ₁ 0 0 / partialHOverH p τ₁ 0
  have hQ_neg : partialHOverH p τ₁ 0 < 0 := partialHOverH_at_zero_neg hp (criticalTemp_pos hp)
  have hd_within : ∀ T ∈ Set.Icc T₀ τ₁,
      HasDerivWithinAt φ
        (if T < τ₁ then
          -2 * partialTGapFun p T (criticalField p T) 0 / partialHOverH p T (criticalField p T)
        else L)
        (Set.Icc T₀ τ₁) T := by
    intro T hT
    rcases hT.2.eq_or_lt with hτ | hlt
    · rw [hτ]
      simp only [lt_irrefl, ↓reduceIte]
      exact (criticalField_sq_hasDerivWithinAt_criticalTemp hp).mono Set.Icc_subset_Iic_self
    · simp only [hlt, ↓reduceIte]
      have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT.1
      have hbd := (gapFun_maxH_neg_of_box hp hT₀ hbound hT.1).2
      have hH_pos := criticalField_pos_of_lt hp hTpos hlt hbd.le
      have hHT : p.muB * criticalField p T / T ≤ 1.245 := by
        have hm := (le_div_iff₀ hp.muB_pos).mp (criticalField_le hp hTpos hlt.le hbd.le)
        exact (div_le_iff₀ hTpos).mpr (by linarith)
      have hQ_ne : partialHOverH p T (criticalField p T) ≠ 0 := fun h0 ↦ by
        have hpar_ne := (partialHGapFun_neg_of_pos hp hTpos hH_pos hHT le_rfl).ne
        apply hpar_ne
        rw [partialHGapFun_eq_mul_partialHOverH p T (criticalField p T) hTpos, h0, mul_zero]
      have hd := (hasDerivAt_criticalField hp hTpos hlt hbd).pow 2
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      rw [partialHGapFun_eq_mul_partialHOverH p T (criticalField p T) hTpos]
      field_simp [hH_pos.ne', hQ_ne]; ring
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT₀_lt)]
  refine ⟨fun T hT ↦ (hd_within T hT).differentiableWithinAt, ?_⟩
  have heq : Set.EqOn (derivWithin φ (Set.Icc T₀ τ₁))
      (fun T ↦ if T < τ₁ then
        -2 * partialTGapFun p T (criticalField p T) 0 / partialHOverH p T (criticalField p T)
      else L) (Set.Icc T₀ τ₁) := fun T hT ↦
    (hd_within T hT).derivWithin ((uniqueDiffOn_Icc hT₀_lt) T hT)
  refine ContinuousOn.congr ?_ heq
  have hg_cont : ContinuousOn
      (fun T : ℝ ↦ -2 * partialTGapFun p T (criticalField p T) 0 /
        partialHOverH p T (criticalField p T))
      (Set.Icc T₀ τ₁) := by
    have hHc := continuousOn_criticalField hp hT₀ hbound
    have hT_cont : ContinuousOn (fun T : ℝ ↦ (T, criticalField p T, (0 : ℝ))) (Set.Icc T₀ τ₁) :=
      continuousOn_id.prodMk (hHc.prodMk continuousOn_const)
    have hT2_cont : ContinuousOn (fun T : ℝ ↦ (T, criticalField p T)) (Set.Icc T₀ τ₁) :=
      continuousOn_id.prodMk hHc
    have hnum : ContinuousOn (fun T : ℝ ↦ -2 * partialTGapFun p T (criticalField p T) 0)
        (Set.Icc T₀ τ₁) :=
      continuousOn_const.mul ((continuousOn_partialTGapFun p).comp hT_cont
        fun T hT ↦ mem_gapDomainOpen_zero (lt_of_lt_of_le hT₀ hT.1))
    have hden : ContinuousOn (fun T : ℝ ↦ partialHOverH p T (criticalField p T))
        (Set.Icc T₀ τ₁) :=
      (continuousOn_partialHOverH p).comp hT2_cont fun T hT ↦ lt_of_lt_of_le hT₀ hT.1
    refine hnum.div hden fun T hT ↦ ?_
    rcases hT.2.eq_or_lt with hτ | hlt
    · rw [hτ, criticalField_at_criticalTemp hp]; exact hQ_neg.ne
    · have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT.1
      have hbd := (gapFun_maxH_neg_of_box hp hT₀ hbound hT.1).2
      have hH_pos := criticalField_pos_of_lt hp hTpos hlt hbd.le
      have hHT : p.muB * criticalField p T / T ≤ 1.245 := by
        have hm := (le_div_iff₀ hp.muB_pos).mp (criticalField_le hp hTpos hlt.le hbd.le)
        exact (div_le_iff₀ hTpos).mpr (by linarith)
      intro h0
      have hpar_ne := (partialHGapFun_neg_of_pos hp hTpos hH_pos hHT le_rfl).ne
      apply hpar_ne
      rw [partialHGapFun_eq_mul_partialHOverH p T (criticalField p T) hTpos, h0, mul_zero]
  refine hg_cont.congr fun T hT ↦ ?_
  by_cases hlt : T < τ₁
  · simp only [hlt, ↓reduceIte]
  · obtain rfl : T = τ₁ := le_antisymm hT.2 (not_lt.mp hlt)
    simp only [lt_irrefl, ↓reduceIte]
    dsimp [L]
    rw [criticalField_at_criticalTemp hp]

/-- Divergence of the slope $\frac{dH_c}{dT}(T) \to -\infty$ as $T \to \tau_1^-$. -/
theorem tendsto_deriv_criticalField_nhdsWithin_criticalTemp {p : GapParams} (hp : p.IsPositive) :
    Tendsto (deriv (criticalField p)) (𝓝[<] (criticalTemp p)) Filter.atBot := by
  set τ₁ := criticalTemp p
  set L : ℝ := -2 * partialTGapFun p τ₁ 0 0 / partialHOverH p τ₁ 0
  have hτ : 0 < τ₁ := criticalTemp_pos hp
  have hL_neg : L < 0 := div_neg_of_pos_of_neg
    (by nlinarith [partialTGapFun_neg hp hτ le_rfl (by simp; norm_num) le_rfl])
    (partialHOverH_at_zero_neg hp hτ)
  have hmax_pos : 0 < 1.245 * τ₁ / p.muB :=
    div_pos (mul_pos (by norm_num) hτ) hp.muB_pos
  have hbd_τ₁ : gapFun p τ₁ (1.245 * τ₁ / p.muB) 0 < 0 := by
    have hlt := strictAntiOn_gapFun_H hp hτ le_rfl (Set.left_mem_Icc.mpr hmax_pos.le)
      (Set.right_mem_Icc.mpr hmax_pos.le) hmax_pos
    linarith [criticalTemp_spec hp]
  have hcont_bd : ContinuousAt (fun T : ℝ ↦ gapFun p T (1.245 * T / p.muB) 0) τ₁ :=
    continuousAt_gapFun_linear_zero p hτ
  have hHc_pos_ev : ∀ᶠ T in 𝓝[<] τ₁,
      0 < criticalField p T ∧ 0 < T ∧ T < τ₁ ∧ gapFun p T (1.245 * T / p.muB) 0 < 0 := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hτ),
      eventually_nhdsWithin_of_forall fun _ hT ↦ hT,
      nhdsWithin_le_nhds (hcont_bd.eventually (gt_mem_nhds hbd_τ₁))] with T hT hT_lt hbd
    exact ⟨criticalField_pos_of_lt hp hT hT_lt hbd.le, hT, hT_lt, hbd⟩
  have hHc_tend0 : Tendsto (criticalField p) (𝓝[<] τ₁) (𝓝 0) := by
    have h := (continuousWithinAt_criticalField_criticalTemp hp).mono Iio_subset_Iic_self
    rwa [ContinuousWithinAt, criticalField_at_criticalTemp hp] at h
  have hnum_tend : Tendsto (fun T : ℝ ↦ -partialTGapFun p T (criticalField p T) 0 /
      partialHOverH p T (criticalField p T)) (𝓝[<] τ₁) (𝓝 (L / 2)) := by
    have hT_tend : Tendsto (fun T : ℝ ↦ (T, criticalField p T, (0 : ℝ))) (𝓝[<] τ₁)
        (𝓝 (τ₁, 0, 0)) := by
      have hp1 : Tendsto (fun T : ℝ ↦ (T, criticalField p T, (0 : ℝ))) (𝓝[<] τ₁)
          (𝓝 τ₁ ×ˢ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk
          (hHc_tend0.prodMk tendsto_const_nhds)
      simpa only [← nhds_prod_eq] using hp1
    have hT2_tend : Tendsto (fun T : ℝ ↦ (T, criticalField p T)) (𝓝[<] τ₁) (𝓝 (τ₁, 0)) := by
      have hp2 : Tendsto (fun T : ℝ ↦ (T, criticalField p T)) (𝓝[<] τ₁) (𝓝 τ₁ ×ˢ 𝓝 (0 : ℝ)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk hHc_tend0
      simpa only [← nhds_prod_eq] using hp2
    have hcont_t : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ partialTGapFun p q.1 q.2.1 q.2.2)
        (τ₁, 0, 0) :=
      (continuousOn_partialTGapFun p).continuousAt
        (isOpen_gapDomainOpen.mem_nhds (mem_gapDomainOpen_zero hτ))
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hcont_q : ContinuousAt (fun q : ℝ × ℝ ↦ partialHOverH p q.1 q.2) (τ₁, 0) :=
      (continuousOn_partialHOverH p).continuousAt (hopen.mem_nhds hτ)
    have hlim : -partialTGapFun p τ₁ 0 0 / partialHOverH p τ₁ 0 = L / 2 := by
      dsimp [L]; ring
    rw [← hlim]
    exact (hcont_t.tendsto.comp hT_tend).neg.div (hcont_q.tendsto.comp hT2_tend)
      (partialHOverH_at_zero_neg hp hτ).ne
  have hinv_tend : Tendsto (fun T : ℝ ↦ (criticalField p T)⁻¹) (𝓝[<] τ₁) Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hHc_tend0, ?_⟩)
    filter_upwards [hHc_pos_ev] with T hT; exact hT.1
  have hscaled : Tendsto (fun T : ℝ ↦ (L / 4) * (criticalField p T)⁻¹) (𝓝[<] τ₁) Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hinv_tend
  refine tendsto_atBot_mono' (𝓝[<] τ₁) ?_ hscaled
  filter_upwards [hHc_pos_ev, hnum_tend.eventually (gt_mem_nhds (by linarith : L / 2 < L / 4))]
    with T ⟨hHpos, hTpos, hTlt, hbd⟩ hnum_lt
  rw [deriv_criticalField_eq hp hTpos hTlt hbd,
    partialHGapFun_eq_mul_partialHOverH p T (criticalField p T) hTpos,
    show -partialTGapFun p T (criticalField p T) 0 /
        (criticalField p T * partialHOverH p T (criticalField p T)) =
      (-partialTGapFun p T (criticalField p T) 0 / partialHOverH p T (criticalField p T)) *
        (criticalField p T)⁻¹ by ring]
  exact mul_le_mul_of_nonneg_right hnum_lt.le (inv_pos.mpr hHpos).le

/-- Non-differentiability of `criticalField p` from the left at `T = criticalTemp p` for every
`p.IsPositive`. -/
theorem not_differentiableWithinAt_criticalField_criticalTemp {p : GapParams} (hp : p.IsPositive) :
    ¬ DifferentiableWithinAt ℝ (criticalField p) (Set.Iic (criticalTemp p)) (criticalTemp p) := by
  intro hdiff
  set τ₁ := criticalTemp p
  set L : ℝ := -2 * partialTGapFun p τ₁ 0 0 / partialHOverH p τ₁ 0
  have hτ : 0 < τ₁ := criticalTemp_pos hp
  have hL_neg : L < 0 := div_neg_of_pos_of_neg
    (by nlinarith [partialTGapFun_neg hp hτ le_rfl (by simp; norm_num) le_rfl])
    (partialHOverH_at_zero_neg hp hτ)
  have hs := hdiff.hasDerivWithinAt
  set s := derivWithin (criticalField p) (Set.Iic τ₁) τ₁
  have hslope_Hc : Tendsto (fun T : ℝ ↦ criticalField p T / (T - τ₁)) (𝓝[<] τ₁) (𝓝 s) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ₁)).mp
      (hs.mono Iio_subset_Iic_self)
    refine h.congr fun T ↦ ?_
    rw [slope_def_field, show criticalField p τ₁ = 0 from criticalField_at_criticalTemp hp,
      sub_zero]
  have hsq_tend : Tendsto (fun T : ℝ ↦ criticalField p T ^ 2 / (T - τ₁)) (𝓝[<] τ₁) (𝓝 L) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ₁)).mp
      ((criticalField_sq_hasDerivWithinAt_criticalTemp hp).mono Iio_subset_Iic_self)
    refine h.congr fun T ↦ ?_
    have h0 : criticalField p (criticalTemp p) = 0 := criticalField_at_criticalTemp hp
    rw [slope_def_field, h0, zero_pow two_ne_zero, sub_zero]
  have hzero_tend :
      Tendsto (fun T : ℝ ↦ criticalField p T ^ 2 / (T - τ₁)) (𝓝[<] τ₁) (𝓝 (0 * s)) := by
    have hHc0 : Tendsto (criticalField p) (𝓝[<] τ₁) (𝓝 0) := by
      have h := (continuousWithinAt_criticalField_criticalTemp hp).mono Iio_subset_Iic_self
      rwa [ContinuousWithinAt, criticalField_at_criticalTemp hp] at h
    exact (hHc0.mul hslope_Hc).congr fun T ↦ by ring
  rw [zero_mul] at hzero_tend
  exact hL_neg.ne (tendsto_nhds_unique hsq_tend hzero_tend)

/-- Explicit integral ratio expression for the formal critical-field slope at temperature $\tau$.
-/
def paperCriticalSlopeRHS (p : GapParams) (τ : ℝ) : ℝ :=
  -(1 / (p.a * τ)) *
    (∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD), 1 / (1 + Real.cosh (ξ / τ))) /
    (∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
      (sinhDivSqrt ((ξ / τ) ^ 2) - 1) / (1 + Real.cosh (ξ / τ)))

/-- Definitional unfolding of `paperCriticalSlopeRHS`. -/
theorem paperCriticalSlopeRHS_def (p : GapParams) (τ : ℝ) :
    paperCriticalSlopeRHS p τ =
      -(1 / (p.a * τ)) *
        (∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD), 1 / (1 + Real.cosh (ξ / τ))) /
        (∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
          (sinhDivSqrt ((ξ / τ) ^ 2) - 1) / (1 + Real.cosh (ξ / τ))) := (rfl)

/-- For every `p.IsPositive`, the paper's `paperCriticalSlopeRHS` is not the left derivative of
`criticalField p` at `criticalTemp p`. -/
theorem not_hasDerivWithinAt_criticalField_paperSlope {p : GapParams} (hp : p.IsPositive) :
    ¬ HasDerivWithinAt (criticalField p) (paperCriticalSlopeRHS p (criticalTemp p))
      (Set.Iic (criticalTemp p)) (criticalTemp p) := fun h ↦
  not_differentiableWithinAt_criticalField_criticalTemp hp ⟨_, h⟩

private lemma hasDerivAt_realTanh (t : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
    (Real.cosh_pos t).ne').congr_deriv ?_
  have hsq : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq t]
  rw [hsq]

private lemma tanh_le_id_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  let φ : ℝ → ℝ := fun t ↦ t - Real.tanh t
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt φ (1 - 1 / Real.cosh t ^ 2) t := fun t _ ↦
    (hasDerivAt_id' t).sub (hasDerivAt_realTanh t)
  have hm : MonotoneOn φ (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ fun t ht ↦ ?_
    · exact continuousOn_id.sub (continuous_iff_continuousAt.mpr
        fun t ↦ (hasDerivAt_realTanh t).continuousAt).continuousOn
    · exact differentiableOn_id.sub fun t _ ↦
        (hasDerivAt_realTanh t).differentiableAt.differentiableWithinAt
    · rw [(hderiv t (interior_subset ht)).deriv]
      have h1 : (1 : ℝ) ≤ Real.cosh t ^ 2 := by
        have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
        nlinarith
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h1)
  have h0u := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  dsimp [φ] at h0u
  rw [Real.tanh_zero, sub_zero] at h0u
  linarith

/-- On `sampleGapParams`, the zero-field critical temperature satisfies `τ₁ < 1 / 1.24`,
so the weak-field Debye inequality `1.24 * τ₁ < ħ * ω_D` holds automatically. -/
theorem sampleGapParams_criticalTemp_lt_inv : criticalTemp sampleGapParams < 1 / 1.24 := by
  by_contra! hge
  set T := (1 / 1.24 : ℝ)
  have hT_pos : 0 < T := by norm_num
  have hlt_gap : gapFun sampleGapParams T 0 0 < 0 := by
    rw [gapFun_def, sampleGapParams_hbar, sampleGapParams_omegaD, sampleGapParams_u1, mul_one]
    have hcont_on : ContinuousOn (fun ξ : ℝ ↦ gapKernel sampleGapParams T 0 0 ξ)
        (Set.uIcc (-1 : ℝ) 1) :=
      ((contDiffOn_gapKernel sampleGapParams).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦
        ⟨mem_gapDomainOpen_zero hT_pos, trivial⟩).congr fun _ _ ↦ rfl
    have hcont := hcont_on.intervalIntegrable (μ := volume)
    have hmono : ∀ ξ : ℝ, gapKernel sampleGapParams T 0 0 ξ ≤ 0.62 := fun ξ ↦ by
      by_cases h0 : ξ = 0
      · rw [h0, gapKernel_def, shiftXi_def]
        simp only [sampleGapParams_muB, mul_zero, zero_pow two_ne_zero, add_zero, zero_div,
          sinhDivSqrt_zero, coshSqrt_zero, Real.cosh_zero]
        norm_num [T]
      · rw [gapKernel_at_zero hT_pos h0]
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have hle_u : Real.tanh (-ξ / (2 * T)) ≤ -ξ / (2 * T) :=
            tanh_le_id_of_nonneg (div_nonneg (neg_pos.mpr hneg).le (by norm_num [T]))
          rw [neg_div, Real.tanh_neg] at hle_u
          have hdiv : Real.tanh (ξ / (2 * T)) / ξ = (-Real.tanh (ξ / (2 * T))) / (-ξ) := by ring
          rw [hdiv, div_le_iff₀ (neg_pos.mpr hneg)]
          calc -Real.tanh (ξ / (2 * T)) ≤ -(ξ / (2 * T)) := hle_u
            _ = 0.62 * (-ξ) := by norm_num [T]; ring
        · have hle_u : Real.tanh (ξ / (2 * T)) ≤ ξ / (2 * T) :=
            tanh_le_id_of_nonneg (div_nonneg hpos.le (by norm_num [T]))
          rw [div_le_iff₀ hpos]
          calc Real.tanh (ξ / (2 * T)) ≤ ξ / (2 * T) := hle_u
            _ = 0.62 * ξ := by norm_num [T]; ring
    have hint_le : (∫ ξ in (-1 : ℝ)..1, gapKernel sampleGapParams T 0 0 ξ) ≤
        ∫ ξ in (-1 : ℝ)..1, (0.62 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) hcont intervalIntegrable_const
        fun ξ _ ↦ hmono ξ
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    linarith
  rcases hge.eq_or_lt with heq | hlt
  · have hzero := criticalTemp_spec sampleGapParams_isPositive
    change gapFun sampleGapParams (criticalTemp sampleGapParams) 0 0 = 0 at hzero
    change T ≤ criticalTemp sampleGapParams at hge
    change T = criticalTemp sampleGapParams at heq
    rw [← heq] at hzero
    linarith
  · exact absurd (gapFun_zero_zero_pos_of_lt sampleGapParams_isPositive hT_pos hlt)
      (not_lt.mpr hlt_gap.le)

/-- On `sampleGapParams`, the weak-field Debye bound
`1.24 * criticalTemp sampleGapParams < sampleGapParams.hbar * sampleGapParams.omegaD` holds. -/
theorem sampleGapParams_debye_criticalTemp_lt :
    1.24 * criticalTemp sampleGapParams < sampleGapParams.hbar * sampleGapParams.omegaD := by
  simp only [sampleGapParams_hbar, sampleGapParams_omegaD, mul_one]
  linarith [sampleGapParams_criticalTemp_lt_inv]

/-- Concrete intended-domain box verification for `sampleGapParams` at $T_0 = 1/2$:
for every $T \in [1/2, \tau_1]$, `criticalField sampleGapParams T` uniquely solves the gap
equation in $[0, 1.24\,(1/2) / \mu_B]$ and satisfies the strict Debye bound
`μ_B * H_c(T) < ħ * ω_D`. -/
theorem sampleGapParams_criticalField_box :
    ∀ T ∈ Set.Icc (1 / 2 : ℝ) (criticalTemp sampleGapParams),
      0 ≤ criticalField sampleGapParams T ∧
      criticalField sampleGapParams T ≤ 1.24 * (1 / 2) / sampleGapParams.muB ∧
      gapFun sampleGapParams T (criticalField sampleGapParams T) 0 = 0 ∧
      sampleGapParams.muB * criticalField sampleGapParams T <
        sampleGapParams.hbar * sampleGapParams.omegaD := by
  intro T hT
  have hT₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hbd := sampleGapParams_half_maxH_neg.le
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT.1
  have hmax := (gapFun_maxH_neg_of_box sampleGapParams_isPositive hT₀ hbd hT.1).2
  have hnn := criticalField_nonneg sampleGapParams_isPositive hTpos hT.2 hmax.le
  have hbox := criticalField_le_box sampleGapParams_isPositive hT₀ hbd hT
  have hsp := criticalField_spec sampleGapParams_isPositive hTpos hT.2 hmax.le
  have hdeb : sampleGapParams.muB * criticalField sampleGapParams T <
      sampleGapParams.hbar * sampleGapParams.omegaD := by
    calc sampleGapParams.muB * criticalField sampleGapParams T
        ≤ sampleGapParams.muB * (1.24 * (1 / 2) / sampleGapParams.muB) :=
          mul_le_mul_of_nonneg_left hbox sampleGapParams_isPositive.muB_pos.le
      _ = 1.24 * (1 / 2) := by
          rw [mul_div_cancel₀ _ sampleGapParams_isPositive.muB_pos.ne']
      _ < sampleGapParams.hbar * sampleGapParams.omegaD := by
          simp only [sampleGapParams_hbar, sampleGapParams_omegaD]; norm_num
  exact ⟨hnn, hbox, hsp, hdeb⟩

/-- On `sampleGapParams`, `criticalField sampleGapParams` is not left-differentiable at
`criticalTemp sampleGapParams`, and in particular does not admit `paperCriticalSlopeRHS` as its
left derivative at `τ₁`. -/
theorem sampleGapParams_not_differentiableWithinAt_criticalField :
    ¬ DifferentiableWithinAt ℝ (criticalField sampleGapParams)
        (Set.Iic (criticalTemp sampleGapParams)) (criticalTemp sampleGapParams) ∧
      ¬ HasDerivWithinAt (criticalField sampleGapParams)
        (paperCriticalSlopeRHS sampleGapParams (criticalTemp sampleGapParams))
        (Set.Iic (criticalTemp sampleGapParams)) (criticalTemp sampleGapParams) :=
  ⟨not_differentiableWithinAt_criticalField_criticalTemp sampleGapParams_isPositive,
    not_hasDerivWithinAt_criticalField_paperSlope sampleGapParams_isPositive⟩

end Papers.arxiv_2501_12609

end

end
