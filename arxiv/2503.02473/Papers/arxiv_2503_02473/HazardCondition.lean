module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2503_02473.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Logarithmic Hazard Condition $\mathbf{H_3}$ and Pareto Intensity Measure

This module formalizes the logarithmic hazard setup and Condition $\mathbf{H_3}$ from Section 4
of Davydov–Rotar (`arXiv:2503.02473`): the cumulative distribution function
$F_j(x) = P(X_j \le x)$ and logarithmic hazard $\nu_j(x) = -\ln F_j(x)$ (`\eqref{nu0}`,
`\eqref{nu1}`), the regular-variation condition $\mathbf{H_3}$ (`\eqref{cond1}`–`\eqref{cond1++}`),
invariance of $\mathbf{H_3}$ and $\mathrm{argmax}$ under strictly increasing homeomorphisms
of $(0, \infty)$, and the Pareto intensity measure $\gamma$ on $\mathbb{R}_+$.

## Main declarations

- `Papers.«arxiv-2503.02473».cdfSeq`, `Papers.«arxiv-2503.02473».negLogCdf`: distribution
  functions $F_j(x) = P(X_j \le x)$ and logarithmic hazards $\nu_j(x) = -\ln F_j(x)$.
- `Papers.«arxiv-2503.02473».ConditionH3`: regular-variation condition $\mathbf{H_3}$
  (`\eqref{cond1}`–`\eqref{cond1++}`).
- `Papers.«arxiv-2503.02473».conditionH3_comp_strictMono`,
  `Papers.«arxiv-2503.02473».argmaxSet_comp_strictMono`: invariance of $\mathbf{H_3}$ and
  maximizer index sets under strictly increasing transformations.
- `Papers.«arxiv-2503.02473».toRPlus`, `Papers.«arxiv-2503.02473».paretoIntensityMeasure`:
  embedding of $\mathbb{R}$ into $\mathbb{R}_+$ and Pareto intensity measure $\gamma$ on
  $\mathbb{R}_+$ satisfying $\gamma([t, \infty]) = t^{-\alpha}$ for $t > 0$ and
  $\gamma(\{+\infty\}) = 0$.

## Source correspondence

- `main.tex` (Section 4, lines 373–498):
  - Equations `\eqref{nu0}`, `\eqref{nu1}` (lines 381–393): `cdfSeq`, `negLogCdf`,
    `cdfSeq_eq_exp_neg_negLogCdf`, `negLogCdf_antitoneOn`, `tendsto_negLogCdf_atTop`.
  - Condition $\mathbf{H_3}$, `\eqref{cond1}`–`\eqref{cond1++}` (lines 401–413): `ConditionH3`.
  - Monotone rescaling invariance (lines 416–430): `conditionH3_comp_strictMono`,
    `argmaxSet_comp_strictMono`, `argmaxSet_comp_strictMonoOn`.
  - Theorem `\ref{th3}` proof (lines 484–497): `paretoIntensityMeasure`,
    `paretoIntensityMeasure_tailSet`, `paretoIntensityMeasure_singleton_top`,
    `paretoIntensityMeasure_nullSingletonClass`, `paretoIntensityMeasure_univ`.

## Formalization notes

- `main.tex:492` writes $\gamma([t, \infty)) = t^\alpha$ ($t > 0$)
  for the Pareto intensity measure of $d_n^{-1/\alpha} X_j$; the exponent is $-\alpha$, so
  $\gamma([t, \infty]) = t^{-\alpha}$ (`paretoIntensityMeasure_tailSet`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. Cumulative distribution and logarithmic hazard functions -/

section HazardSetup

/-- Cumulative distribution function $F_j(x) = P(X_j \le x)$ of the $j$-th variable. -/
def cdfSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (j : ℕ) (x : ℝ) : ℝ :=
  P.real { ω | X j ω ≤ x }

theorem cdfSeq_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) :
    cdfSeq P X = fun j x ↦ P.real { ω | X j ω ≤ x } := rfl

@[simp]
theorem cdfSeq_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (j : ℕ) (x : ℝ) :
    cdfSeq P X j x = P.real { ω | X j ω ≤ x } := rfl

/-- Logarithmic hazard function $\nu_j(x) = -\ln F_j(x)$ (`\eqref{nu0}`). -/
def negLogCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (j : ℕ) (x : ℝ) : ℝ :=
  -Real.log (cdfSeq P X j x)

theorem negLogCdf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) :
    negLogCdf P X = fun j x ↦ -Real.log (cdfSeq P X j x) := rfl

@[simp]
theorem negLogCdf_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (j : ℕ) (x : ℝ) :
    negLogCdf P X j x = -Real.log (cdfSeq P X j x) := rfl

theorem cdfSeq_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (j : ℕ) (x : ℝ) :
    0 ≤ cdfSeq P X j x :=
  measureReal_nonneg

theorem cdfSeq_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (j : ℕ) (x : ℝ) :
    cdfSeq P X j x ≤ 1 :=
  measureReal_le_one

theorem cdfSeq_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℕ → Ω → ℝ) (j : ℕ) :
    Monotone (cdfSeq P X j) :=
  fun _ _ hxy ↦ measureReal_mono fun _ hω ↦ le_trans hω hxy

/-- Identity $F_j(x) = \exp(-\nu_j(x))$ (`\eqref{nu0}`) whenever $F_j(x) > 0$. -/
theorem cdfSeq_eq_exp_neg_negLogCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {j : ℕ} {x : ℝ} (hpos : 0 < cdfSeq P X j x) :
    cdfSeq P X j x = Real.exp (-negLogCdf P X j x) := by
  simp only [negLogCdf_apply, neg_neg]
  exact (Real.exp_log hpos).symm

theorem negLogCdf_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) {j : ℕ} {x : ℝ} (hpos : 0 < cdfSeq P X j x) :
    0 ≤ negLogCdf P X j x := by
  rw [negLogCdf_apply, Left.nonneg_neg_iff]
  exact Real.log_nonpos hpos.le (cdfSeq_le_one P X j x)

/-- Monotonicity of $\nu_j(x) = -\ln F_j(x)$ on $(0, \infty)$ (`\eqref{nu1}`). -/
theorem negLogCdf_antitoneOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (j : ℕ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < cdfSeq P X j x) :
    AntitoneOn (negLogCdf P X j) (Set.Ioi 0) := by
  intro x hx _ _ hxy
  simp only [negLogCdf_apply, neg_le_neg_iff]
  exact Real.log_le_log (hpos x hx) (cdfSeq_mono P X j hxy)

/-- Right-tail convergence $F_j(x) \to 1$ as $x \to \infty$ for any real random variable. -/
theorem tendsto_cdfSeq_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {j : ℕ} (hX : Measurable (X j)) :
    Tendsto (cdfSeq P X j) atTop (𝓝 1) := by
  let _ := hX
  let A : ℕ → Set Ω := fun n ↦ { ω | X j ω ≤ (n : ℝ) }
  have hA_mono : Monotone A := by
    intro _ _ hmn _ hω
    dsimp only [A, mem_ofPred_eq] at hω ⊢
    exact le_trans hω (Nat.cast_le.mpr hmn)
  have hA_union : (⋃ n : ℕ, A n) = Set.univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true, A, mem_ofPred_eq]
    exact exists_nat_ge (X j ω)
  have hlim_nat : Tendsto (fun n : ℕ ↦ cdfSeq P X j (n : ℝ)) atTop (𝓝 1) := by
    have hmeas : Tendsto (fun n : ℕ ↦ P (A n)) atTop (𝓝 (P (⋃ n : ℕ, A n))) :=
      tendsto_measure_iUnion_atTop hA_mono
    rw [hA_union, measure_univ] at hmeas
    have hreal : Tendsto (fun n : ℕ ↦ (P (A n)).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hmeas
    simpa [cdfSeq_apply, measureReal_def, A] using hreal
  rw [Metric.tendsto_nhds] at hlim_nat ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_nat ε hε)
  refine eventually_atTop.mpr ⟨(N : ℝ), fun x hx ↦ ?_⟩
  rw [Real.dist_eq]
  have hN_close := hN N le_rfl
  rw [Real.dist_eq] at hN_close
  have h1 : 1 - ε < cdfSeq P X j (N : ℝ) := by linarith [(abs_lt.mp hN_close).1]
  have h2 : cdfSeq P X j (N : ℝ) ≤ cdfSeq P X j x := cdfSeq_mono P X j hx
  have h3 : cdfSeq P X j x ≤ 1 := cdfSeq_le_one P X j x
  rw [abs_lt]
  constructor <;> linarith

/-- Boundary limit $\nu_j(x) = -\ln F_j(x) \to 0$ as $x \to \infty$ (`\eqref{nu1}`). -/
theorem tendsto_negLogCdf_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {j : ℕ} (hX : Measurable (X j)) :
    Tendsto (negLogCdf P X j) atTop (𝓝 0) := by
  have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
  have hlog : Tendsto (fun x ↦ Real.log (cdfSeq P X j x)) atTop (𝓝 (Real.log 1)) :=
    hcont.tendsto.comp (tendsto_cdfSeq_atTop P hX)
  rw [Real.log_one] at hlog
  have hneg : Tendsto (fun x ↦ -Real.log (cdfSeq P X j x)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hlog.neg
  exact hneg

end HazardSetup

/-! ### 2. Condition $\mathbf{H_3}$ -/

section ConditionH3Section

/-- **Condition $\mathbf{H_3}$** (`\eqref{cond1}`, `\eqref{cond1+}`, `\eqref{cond1++}`):
$\nu_j(x) = c_j r(x) (1 + \delta_j(x))$ for $x > 0$, where $c_j > 0$, $r$ is strictly decreasing and
continuous on $(0, \infty)$ with $r(0^+) = +\infty$ and $r(+\infty) = 0$, and $\delta_j$ are
continuous, uniformly bounded in $[-m, M]$ ($m < 1$, $M \ge 0$), and vanish uniformly as
$x \to \infty$. -/
def ConditionH3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (r : ℝ → ℝ) (δ : ℕ → ℝ → ℝ) : Prop :=
  (∀ j, 0 < c j) ∧
  StrictAntiOn r (Set.Ioi 0) ∧ ContinuousOn r (Set.Ioi 0) ∧
  Tendsto r (𝓝[>] 0) atTop ∧ Tendsto r atTop (𝓝 0) ∧
  (∀ j, ContinuousOn (δ j) (Set.Ioi 0)) ∧
  Tendsto (fun M : ℝ ↦ ⨆ (j : ℕ) (x : ℝ) (_ : M ≤ x), |δ j x|) atTop (𝓝 0) ∧
  ∃ (m M : ℝ), m < 1 ∧ 0 ≤ M ∧
    (∀ j (x : ℝ), 0 < x → -m ≤ δ j x ∧ δ j x ≤ M) ∧
    (∀ j (x : ℝ), 0 < x → negLogCdf P X j x = c j * r x * (1 + δ j x))

theorem r_pos_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) {x : ℝ} (hx : 0 < x) :
    0 < r x := by
  obtain ⟨_, hr_anti, _, _, hr_top, _⟩ := hH3
  have hy_pos : 0 < x + 1 := by linarith
  have hlt : r (x + 1) < r x := hr_anti hx hy_pos (by linarith)
  have hle : 0 ≤ r (x + 1) :=
    le_of_tendsto hr_top
      (eventually_atTop.mpr ⟨x + 1, fun w hw ↦
        hr_anti.antitoneOn hy_pos (lt_of_lt_of_le hy_pos hw) hw⟩)
  linarith

theorem negLogCdf_pos_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < negLogCdf P X j x := by
  have hr_pos := r_pos_of_conditionH3 hH3 hx
  obtain ⟨hc, _, _, _, _, _, _, m, M, hm, _, hbound, hform⟩ := hH3
  rw [hform j x hx]
  have h1 : 0 < 1 + δ j x := by linarith [(hbound j x hx).1]
  exact mul_pos (mul_pos (hc j) hr_pos) h1

theorem cdfSeq_pos_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < cdfSeq P X j x := by
  have hpos := negLogCdf_pos_of_conditionH3 hH3 j hx
  rw [negLogCdf_apply, neg_pos] at hpos
  by_contra hle
  push Not at hle
  have hzero : cdfSeq P X j x = 0 := le_antisymm hle (cdfSeq_nonneg P X j x)
  rw [hzero, Real.log_zero] at hpos
  exact lt_irrefl 0 hpos

theorem cdfSeq_lt_one_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    cdfSeq P X j x < 1 := by
  have hpos := cdfSeq_pos_of_conditionH3 hH3 j hx
  rw [cdfSeq_eq_exp_neg_negLogCdf P X hpos, Real.exp_lt_one_iff, neg_lt_zero]
  exact negLogCdf_pos_of_conditionH3 hH3 j hx

private lemma abs_delta_le_iSup_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) {L : ℝ} (hL : 0 < L) {j : ℕ} {x : ℝ} (hx : L ≤ x) :
    |δ j x| ≤ ⨆ (k : ℕ) (y : ℝ) (_ : L ≤ y), |δ k y| := by
  obtain ⟨_, _, _, _, _, _, _, m, M, _, hM, hbound, _⟩ := hH3
  have hub : ∀ (k : ℕ) (y : ℝ) (_ : L ≤ y), |δ k y| ≤ max m M := by
    intro k y hy
    obtain ⟨hlo, hhi⟩ := hbound k y (lt_of_lt_of_le hL hy)
    rw [abs_le]
    exact ⟨by linarith [le_max_left m M], hhi.trans (le_max_right m M)⟩
  have hx_bdd (k : ℕ) : BddAbove (Set.range fun y : ℝ ↦ ⨆ (_ : L ≤ y), |δ k y|) := by
    refine ⟨max m M, ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy : L ≤ y
    · have : Nonempty (L ≤ y) := ⟨hy⟩
      exact ciSup_le fun h ↦ hub k y h
    · have : IsEmpty (L ≤ y) := ⟨hy⟩
      dsimp only
      rw [Real.iSup_of_isEmpty]
      exact hM.trans (le_max_right m M)
  have hk_bdd : BddAbove (Set.range fun k : ℕ ↦ ⨆ (y : ℝ) (_ : L ≤ y), |δ k y|) := by
    refine ⟨max m M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ciSup_le fun y ↦ by
      by_cases hy : L ≤ y
      · have : Nonempty (L ≤ y) := ⟨hy⟩
        exact ciSup_le fun h ↦ hub k y h
      · have : IsEmpty (L ≤ y) := ⟨hy⟩
        rw [Real.iSup_of_isEmpty]
        exact hM.trans (le_max_right m M)
  have : Nonempty (L ≤ x) := ⟨hx⟩
  calc |δ j x| = ⨆ (_ : L ≤ x), |δ j x| := ciSup_const.symm
    _ ≤ ⨆ (y : ℝ) (_ : L ≤ y), |δ j y| := le_ciSup (hx_bdd j) x
    _ ≤ ⨆ (k : ℕ) (y : ℝ) (_ : L ≤ y), |δ k y| := le_ciSup hk_bdd j

end ConditionH3Section

/-! ### 3. Monotone transformation invariance -/

section MonotoneInvariance

private lemma strictMonoOn_inv_of_strictMonoOn {g gInv : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0))
    (hgInv_mem : ∀ {y : ℝ}, 0 < y → 0 < gInv y)
    (hgInv_right : ∀ {y : ℝ}, 0 < y → g (gInv y) = y) :
    StrictMonoOn gInv (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have h1 : g (gInv y₂) ≤ g (gInv y₁) :=
    hg_mono.monotoneOn (hgInv_mem hy₂) (hgInv_mem hy₁) hle
  rw [hgInv_right hy₂, hgInv_right hy₁] at h1
  linarith

private lemma continuousOn_inv_of_strictMonoOn {g gInv : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0))
    (hgInv_mem : ∀ {y : ℝ}, 0 < y → 0 < gInv y)
    (hgInv_right : ∀ {y : ℝ}, 0 < y → g (gInv y) = y)
    (hgInv_left : ∀ {x : ℝ}, 0 < x → gInv (g x) = x) :
    ContinuousOn gInv (Set.Ioi 0) := by
  have hgInv_mono := strictMonoOn_inv_of_strictMonoOn hg_mono hgInv_mem hgInv_right
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x₀ := gInv y₀
  have hx₀ : 0 < x₀ := hgInv_mem hy₀
  have hy₂ : 0 < y₀ / 2 := half_pos hy₀
  have hgy₂_lt : gInv (y₀ / 2) < x₀ := hgInv_mono hy₂ hy₀ (half_lt_self hy₀)
  let a := max (max (x₀ / 2) (x₀ - ε / 2)) (gInv (y₀ / 2))
  let b := x₀ + ε / 2
  have ha_pos : 0 < a := lt_of_lt_of_le (hgInv_mem hy₂) (le_max_right _ _)
  have ha_lt : a < x₀ := max_lt (max_lt (half_lt_self hx₀) (by linarith)) hgy₂_lt
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hga : g a < y₀ := by rw [← hgInv_right hy₀]; exact hg_mono ha_pos hx₀ ha_lt
  have hgb : y₀ < g b := by
    rw [← hgInv_right hy₀]
    exact hg_mono hx₀ hb_pos (by dsimp only [b]; linarith)
  have hga_pos : 0 < g a := by
    have hle : y₀ / 2 ≤ g a := by
      rw [← hgInv_right hy₂]
      exact hg_mono.monotoneOn (hgInv_mem hy₂) ha_pos (le_max_right _ _)
    linarith
  let δ := min (y₀ - g a) (g b - y₀)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlo_y : g a < y := by linarith [(abs_lt.mp hdist).1, min_le_left (y₀ - g a) (g b - y₀)]
  have hhi_y : y < g b := by linarith [(abs_lt.mp hdist).2, min_le_right (y₀ - g a) (g b - y₀)]
  have hlo_x : a < gInv y := by
    rw [← hgInv_left ha_pos]; exact hgInv_mono hga_pos hy hlo_y
  have hhi_x : gInv y < b := by
    rw [← hgInv_left hb_pos]; exact hgInv_mono hy (lt_trans hy hhi_y) hhi_y
  have h_a_ge : x₀ - ε / 2 ≤ a := (le_max_right (x₀ / 2) (x₀ - ε / 2)).trans (le_max_left _ _)
  rw [abs_lt]
  exact ⟨by dsimp [x₀] at h_a_ge; linarith, by dsimp [x₀, b] at hhi_x; linarith⟩

private lemma tendsto_inv_nhdsGT_zero {g gInv : ℝ → ℝ}
    (hg_img : g '' Set.Ioi 0 = Set.Ioi 0)
    (hgInv_mem : ∀ {y : ℝ}, 0 < y → 0 < gInv y)
    (hgInv_mono : StrictMonoOn gInv (Set.Ioi 0))
    (hgInv_left : ∀ {x : ℝ}, 0 < x → gInv (g x) = x) :
    Tendsto gInv (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hgε_pos : 0 < g ε := by
      have hmem : g ε ∈ g '' Set.Ioi 0 := mem_image_of_mem g hε
      rwa [hg_img] at hmem
    filter_upwards [Ioo_mem_nhdsGT hgε_pos] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_pos (hgInv_mem hy.1)]
    have hlt : gInv y < gInv (g ε) := hgInv_mono hy.1 hgε_pos hy.2
    rwa [hgInv_left hε] at hlt
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact hgInv_mem hy

/-- **Monotone transformation invariance of $\mathbf{H_3}$** (lines 416–430):
if $g : (0, \infty) \to (0, \infty)$ is a strictly increasing homeomorphism with inverse $g^{-1}$,
then $\widetilde{X}_j = g(X_j)$ satisfies $\mathbf{H_3}$ with $\tilde{r}(y) = r(g^{-1}(y))$ and
$\tilde{\delta}_j(y) = \delta_j(g^{-1}(y))$. -/
theorem conditionH3_comp_strictMono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    {g gInv : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0))
    (hg_img : g '' Set.Ioi 0 = Set.Ioi 0)
    (hgInv_mem : ∀ {y : ℝ}, 0 < y → 0 < gInv y)
    (hgInv_right : ∀ {y : ℝ}, 0 < y → g (gInv y) = y)
    (hgInv_left : ∀ {x : ℝ}, 0 < x → gInv (g x) = x)
    (hX_pos : ∀ j ω, 0 < X j ω)
    (hH3 : ConditionH3 P X c r δ) :
    ConditionH3 P (fun j ω ↦ g (X j ω)) c
      (fun y ↦ r (gInv y)) (fun j y ↦ δ j (gInv y)) := by
  have hgInv_mono := strictMonoOn_inv_of_strictMonoOn hg_mono hgInv_mem hgInv_right
  have hgInv_cont := continuousOn_inv_of_strictMonoOn hg_mono hgInv_mem hgInv_right hgInv_left
  have hgInv_zero := tendsto_inv_nhdsGT_zero hg_img hgInv_mem hgInv_mono hgInv_left
  have hgInv_top : Tendsto gInv atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let x₀ := max B 1
    have hx₀ : 0 < x₀ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hgx₀ : 0 < g x₀ := by
      have hmem : g x₀ ∈ g '' Set.Ioi 0 := mem_image_of_mem g hx₀
      rwa [hg_img] at hmem
    refine ⟨g x₀, fun y hy ↦ ?_⟩
    have hle : gInv (g x₀) ≤ gInv y :=
      hgInv_mono.monotoneOn hgx₀ (lt_of_lt_of_le hgx₀ hy) hy
    rw [hgInv_left hx₀] at hle
    exact (le_max_left B 1).trans hle
  have hH3' := hH3
  obtain ⟨hc, hr_anti, hr_cont, hr_zero, hr_top, hδ_cont, hδ_top, m, M, hm, hM, hbound, hform⟩ :=
    hH3
  have hgInv_maps : MapsTo gInv (Set.Ioi 0) (Set.Ioi 0) := fun _ hy ↦ hgInv_mem hy
  refine ⟨hc, ?_, hr_cont.comp hgInv_cont hgInv_maps, hr_zero.comp hgInv_zero,
    hr_top.comp hgInv_top, fun j ↦ (hδ_cont j).comp hgInv_cont hgInv_maps, ?_,
    m, M, hm, hM, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ hlt
    exact hr_anti (hgInv_mem hy₁) (hgInv_mem hy₂) (hgInv_mono hy₁ hy₂ hlt)
  · rw [Metric.tendsto_nhds] at hδ_top ⊢
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hδ_top (ε / 2) (half_pos hε))
    let M₁ := max M₀ 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    refine eventually_atTop.mpr ⟨g M₁, fun L hL ↦ ?_⟩
    have hgM₁_pos : 0 < g M₁ := by
      have hmem : g M₁ ∈ g '' Set.Ioi 0 := mem_image_of_mem g hM₁_pos
      rwa [hg_img] at hmem
    have hL_pos : 0 < L := lt_of_lt_of_le hgM₁_pos hL
    have hsup_small : (⨆ (k : ℕ) (x : ℝ) (_ : M₁ ≤ x), |δ k x|) < ε / 2 := by
      have h1 := hM₀ M₁ (le_max_left M₀ 1)
      rw [Real.dist_eq, sub_zero] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    have hsup_le : (⨆ (j : ℕ) (y : ℝ) (_ : L ≤ y), |δ j (gInv y)|) ≤ ε / 2 := by
      refine ciSup_le fun j ↦ ciSup_le fun y ↦ ?_
      by_cases hy : L ≤ y
      · have : Nonempty (L ≤ y) := ⟨hy⟩
        refine ciSup_le fun _ ↦ ?_
        have hx_ge : M₁ ≤ gInv y := by
          rw [← hgInv_left hM₁_pos]
          exact hgInv_mono.monotoneOn hgM₁_pos (lt_of_lt_of_le hL_pos hy) (le_trans hL hy)
        exact (abs_delta_le_iSup_of_conditionH3 hH3' hM₁_pos hx_ge).trans hsup_small.le
      · have : IsEmpty (L ≤ y) := ⟨hy⟩
        rw [Real.iSup_of_isEmpty]
        exact (half_pos hε).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · exact lt_of_le_of_lt hsup_le (half_lt_self hε)
    · refine Real.iSup_nonneg fun j ↦ Real.iSup_nonneg fun y ↦ ?_
      by_cases hy : L ≤ y
      · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
      · have : IsEmpty (L ≤ y) := ⟨hy⟩
        rw [Real.iSup_of_isEmpty]
  · intro j y hy
    exact hbound j (gInv y) (hgInv_mem hy)
  · intro j y hy
    have hset : { ω | g (X j ω) ≤ y } = { ω | X j ω ≤ gInv y } := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor
      · intro hle
        rw [← hgInv_left (hX_pos j ω)]
        exact hgInv_mono.monotoneOn
          (by have hmem : g (X j ω) ∈ g '' Set.Ioi 0 := mem_image_of_mem g (hX_pos j ω)
              rwa [hg_img] at hmem) hy hle
      · intro hle
        rw [← hgInv_right hy]
        exact hg_mono.monotoneOn (hX_pos j ω) (hgInv_mem hy) hle
    have hcdf : cdfSeq P (fun k ω ↦ g (X k ω)) j y = cdfSeq P X j (gInv y) := by
      simp only [cdfSeq_apply, hset]
    simp only [negLogCdf_apply, hcdf]
    exact hform j (gInv y) (hgInv_mem hy)

/-- **Invariance of maximizer sets under strictly increasing maps** (lines 421–424):
$\mathrm{argmax}_{j \le n} g(x_j) = \mathrm{argmax}_{j \le n} x_j$ for any strictly
increasing function $g : \mathbb{R} \to \mathbb{R}$. -/
theorem argmaxSet_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g) (n : ℕ) (x : Fin n → ℝ) :
    { j : Fin n | ∀ k : Fin n, g (x k) ≤ g (x j) } =
      { j : Fin n | ∀ k : Fin n, x k ≤ x j } := by
  ext j
  simp only [mem_ofPred_eq, hg.le_iff_le]

/-- Variant of `argmaxSet_comp_strictMono` for functions strictly increasing on $(0, \infty)$
applied to positive coordinates $x_j > 0$. -/
theorem argmaxSet_comp_strictMonoOn {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ioi 0))
    (n : ℕ) {x : Fin n → ℝ} (hx : ∀ j : Fin n, 0 < x j) :
    { j : Fin n | ∀ k : Fin n, g (x k) ≤ g (x j) } =
      { j : Fin n | ∀ k : Fin n, x k ≤ x j } := by
  ext j
  simp only [mem_ofPred_eq]
  exact ⟨fun h k ↦ (hg.le_iff_le (hx k) (hx j)).mp (h k),
    fun h k ↦ (hg.le_iff_le (hx k) (hx j)).mpr (h k)⟩

end MonotoneInvariance

/-! ### 4. Pareto intensity measure $\gamma$ on $\mathbb{R}_+$ -/

section ParetoMeasure

/-- Embed a real number into `RPlus`, mapping $x > 0$ to `RPlus.ofReal` and $x \le 0$ to
`RPlus.top`. -/
def toRPlus (x : ℝ) : RPlus :=
  if hx : 0 < x then RPlus.ofReal hx else RPlus.top

theorem toRPlus_of_pos {x : ℝ} (hx : 0 < x) : toRPlus x = RPlus.ofReal hx := by
  rw [toRPlus]
  split_ifs
  rfl

theorem toRPlus_of_nonpos {x : ℝ} (hx : x ≤ 0) : toRPlus x = RPlus.top := by
  rw [toRPlus]
  split_ifs with h
  · exact False.elim (not_lt.mpr hx h)
  · rfl

theorem measurable_toRPlus : Measurable toRPlus := by
  let fpos : Set.Ioi (0 : ℝ) → RPlus := fun x ↦ RPlus.ofReal (Set.mem_Ioi.mp x.2)
  have hfpos_cont : Continuous fpos := by
    refine RPlus.invToRealEquiv.toHomeomorph.isInducing.continuous_iff.mpr ?_
    have heq : (RPlus.invToRealEquiv.toHomeomorph ∘ fpos) =
        fun x : Set.Ioi (0 : ℝ) ↦ (⟨x.1⁻¹, inv_nonneg.mpr x.2.le⟩ : Set.Ici (0 : ℝ)) := by
      ext x
      change (RPlus.invToReal (RPlus.ofReal (Set.mem_Ioi.mp x.2))).1 = x.1⁻¹
      rw [RPlus.invToReal_ofReal]
    rw [heq]
    exact (continuous_subtype_val.inv₀ fun x ↦ x.2.ne').subtype_mk _
  have hext :
      Measurable (Function.extend Subtype.val fpos (fun _ : ℝ ↦ RPlus.top)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
      hfpos_cont.measurable measurable_const
  convert hext using 1
  ext x
  by_cases hx : 0 < x
  · have hval : (⟨x, hx⟩ : Set.Ioi (0 : ℝ)).1 = x := rfl
    rw [← hval, Subtype.val_injective.extend_apply, toRPlus_of_pos hx]
  · rw [Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ ↦ hx (hy.symm ▸ y.2)),
      toRPlus_of_nonpos (not_lt.mp hx)]

/-- Extended-nonnegative Pareto density $\alpha x^{-\alpha - 1} \mathbf{1}_{(0, \infty)}(x)$. -/
def paretoDensity (α x : ℝ) : ℝ≥0∞ :=
  (Set.Ioi (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (α * y ^ (-α - 1))) x

/-- Lebesgue measure on $\mathbb{R}$ weighted by `paretoDensity α`. -/
def paretoBaseMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (paretoDensity α)

private lemma paretoBaseMeasure_Iic_zero (α : ℝ) : paretoBaseMeasure α (Set.Iic 0) = 0 := by
  rw [paretoBaseMeasure, withDensity_apply _ measurableSet_Iic]
  have h_zero : Set.EqOn (paretoDensity α) 0 (Set.Iic 0) := fun _ hx ↦
    indicator_of_notMem (not_lt.mpr hx) _
  rw [setLIntegral_congr_fun measurableSet_Iic h_zero]
  simp

private lemma paretoBaseMeasure_Ici_eq {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    paretoBaseMeasure α (Set.Ici t) = ENNReal.ofReal (t ^ (-α)) := by
  have h_ae_Ici : paretoBaseMeasure α (Set.Ici t) = paretoBaseMeasure α (Set.Ioi t) := by
    have h_union : Set.Ici t = Set.Ioi t ∪ {t} := by
      ext x
      simp [le_iff_lt_or_eq]
    rw [h_union, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl t))
      (measurableSet_singleton t)]
    simp [paretoBaseMeasure, withDensity_apply _ (measurableSet_singleton t)]
  rw [h_ae_Ici, paretoBaseMeasure, withDensity_apply _ measurableSet_Ioi]
  have h_eq_on : Set.EqOn (paretoDensity α)
      (fun x ↦ ENNReal.ofReal (α * x ^ (-α - 1))) (Set.Ioi t) := fun _ hx ↦
    indicator_of_mem (lt_trans ht hx) _
  rw [setLIntegral_congr_fun measurableSet_Ioi h_eq_on]
  let F : ℝ → ℝ := fun x ↦ -(x ^ (-α))
  have hderiv : ∀ x ∈ Set.Ici t, HasDerivAt F (α * x ^ (-α - 1)) x := by
    intro x hx
    have hd := (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ht hx).ne') (p := -α)).neg
    convert hd using 1
    ring
  have htend : Tendsto F atTop (𝓝 0) := by simpa [F] using (tendsto_rpow_neg_atTop hα).neg
  have hnonneg : ∀ x ∈ Set.Ioi t, 0 ≤ α * x ^ (-α - 1) := fun _ hx ↦
    mul_nonneg hα.le (Real.rpow_nonneg (lt_trans ht hx).le _)
  have hint_on : IntegrableOn (fun x ↦ α * x ^ (-α - 1)) (Set.Ioi t) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hint_val : ∫ x in Set.Ioi t, α * x ^ (-α - 1) = t ^ (-α) := by
    simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg), hint_val]

private lemma paretoRaw_tailSet_eq {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    ((paretoBaseMeasure α).map toRPlus) (RPlus.tailSet t ht) = ENNReal.ofReal (t ^ (-α)) := by
  rw [Measure.map_apply measurable_toRPlus (RPlus.measurableSet_tailSet ht)]
  have hpre : toRPlus ⁻¹' RPlus.tailSet t ht = Set.Iic 0 ∪ Set.Ici t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    by_cases hx : 0 < x
    · rw [toRPlus_of_pos hx, RPlus.ofReal_mem_tailSet_iff]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h0 ↦ False.elim (not_lt.mpr h0 hx)) id⟩
    · rw [toRPlus_of_nonpos (not_lt.mp hx)]
      exact ⟨fun _ ↦ Or.inl (not_lt.mp hx), fun _ ↦ RPlus.top_mem_tailSet ht⟩
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ici t) :=
    Set.disjoint_left.mpr fun _ hx0 hxt ↦ not_lt.mpr hx0 (lt_of_lt_of_le ht hxt)
  rw [hpre, measure_union hdisj measurableSet_Ici, paretoBaseMeasure_Iic_zero, zero_add,
    paretoBaseMeasure_Ici_eq hα ht]

/-- **Pareto intensity measure** $\gamma$ on $\mathbb{R}_+$ (`\label{th3}`, line 492), having
density $\alpha x^{-\alpha - 1} \, dx$ on $(0, \infty)$ and zero mass at $+\infty$. -/
def paretoIntensityMeasure (α : ℝ) (hα : 0 < α) : LocallyFiniteMeasure RPlus :=
  ⟨(paretoBaseMeasure α).map toRPlus, by
    constructor
    intro y
    have h_nbhd {t : ℝ} (ht : 0 < t) (hy_lt : (RPlus.invToReal y : ℝ) < t⁻¹) :
        RPlus.tailSet t ht ∈ 𝓝 y := by
      rw [mem_nhds_iff]
      refine ⟨RPlus.invToRealEquiv ⁻¹' { u : Set.Ici (0 : ℝ) | u.1 < t⁻¹ }, ?_, ?_, hy_lt⟩
      · intro z hz
        have hmem : RPlus.invToReal z ∈ RPlus.invToReal '' RPlus.tailSet t ht := by
          rw [RPlus.image_invToReal_tailSet]
          exact le_of_lt (show (RPlus.invToRealEquiv z).1 < t⁻¹ from hz)
        rcases hmem with ⟨w, hw, hwz⟩
        rwa [← RPlus.invToReal_injective hwz]
      · exact (isOpen_lt continuous_subtype_val continuous_const).preimage
          RPlus.invToRealEquiv.continuous
    by_cases hy : y = RPlus.top
    · subst hy
      refine ⟨RPlus.tailSet 1 zero_lt_one, h_nbhd zero_lt_one (by simp), ?_⟩
      rw [paretoRaw_tailSet_eq hα zero_lt_one]; exact ENNReal.ofReal_lt_top
    · have hy_ne_top : y.val ≠ ⊤ := fun htop ↦ hy (RPlus.ext htop)
      let r := y.val.toReal
      have hr : 0 < r := ENNReal.toReal_pos y.pos.ne' hy_ne_top
      have hy_eq : y = RPlus.ofReal hr := RPlus.ext (ENNReal.ofReal_toReal hy_ne_top).symm
      refine ⟨RPlus.tailSet (r / 2) (half_pos hr), h_nbhd (half_pos hr) ?_, ?_⟩
      · rw [hy_eq, RPlus.invToReal_ofReal]
        exact inv_strictAnti₀ (half_pos hr) (half_lt_self hr)
      · rw [paretoRaw_tailSet_eq hα (half_pos hr)]; exact ENNReal.ofReal_lt_top⟩

theorem paretoIntensityMeasure_tailSet {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    (paretoIntensityMeasure α hα : Measure RPlus) (RPlus.tailSet t ht) =
      ENNReal.ofReal (t ^ (-α)) :=
  paretoRaw_tailSet_eq hα ht

theorem paretoIntensityMeasure_real_tailSet {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    (paretoIntensityMeasure α hα : Measure RPlus).real (RPlus.tailSet t ht) = t ^ (-α) := by
  simp only [measureReal_def, paretoIntensityMeasure_tailSet hα ht]
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)

theorem paretoIntensityMeasure_singleton_top {α : ℝ} (hα : 0 < α) :
    (paretoIntensityMeasure α hα : Measure RPlus) {RPlus.top} = 0 := by
  change ((paretoBaseMeasure α).map toRPlus) {RPlus.top} = 0
  rw [Measure.map_apply measurable_toRPlus (measurableSet_singleton RPlus.top)]
  have hpre : toRPlus ⁻¹' {RPlus.top} = Set.Iic 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic]
    by_cases hx : 0 < x
    · rw [toRPlus_of_pos hx]
      refine ⟨fun h ↦ ?_, fun h0 ↦ False.elim (not_lt.mpr h0 hx)⟩
      exact False.elim (ENNReal.ofReal_ne_top (congrArg RPlus.val h))
    · rw [toRPlus_of_nonpos (not_lt.mp hx)]
      exact ⟨fun _ ↦ not_lt.mp hx, fun _ ↦ rfl⟩
  rw [hpre, paretoBaseMeasure_Iic_zero]

theorem paretoIntensityMeasure_nullSingletonClass {α : ℝ} (hα : 0 < α) :
    NullSingletonClass (paretoIntensityMeasure α hα : Measure RPlus) := by
  constructor
  intro y
  by_cases hy : y = RPlus.top
  · subst hy; exact paretoIntensityMeasure_singleton_top hα
  · have hy_ne_top : y.val ≠ ⊤ := fun htop ↦ hy (RPlus.ext htop)
    let r := y.val.toReal
    have hr : 0 < r := ENNReal.toReal_pos y.pos.ne' hy_ne_top
    have hy_eq : y = RPlus.ofReal hr := RPlus.ext (ENNReal.ofReal_toReal hy_ne_top).symm
    change ((paretoBaseMeasure α).map toRPlus) {y} = 0
    rw [Measure.map_apply measurable_toRPlus (measurableSet_singleton y)]
    have hpre : toRPlus ⁻¹' {y} = {r} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hx : 0 < x
      · rw [toRPlus_of_pos hx, hy_eq]
        exact ⟨fun h ↦ (ENNReal.ofReal_eq_ofReal_iff hx.le hr.le).mp (congrArg RPlus.val h),
          fun h ↦ h ▸ rfl⟩
      · rw [toRPlus_of_nonpos (not_lt.mp hx)]
        exact ⟨fun h ↦ False.elim (hy h.symm), fun h ↦ False.elim (hx (h ▸ hr))⟩
    rw [hpre, paretoBaseMeasure, withDensity_apply _ (measurableSet_singleton r)]
    simp

theorem paretoIntensityMeasure_univ {α : ℝ} (hα : 0 < α) :
    (paretoIntensityMeasure α hα : Measure RPlus) Set.univ = ∞ := by
  rw [eq_top_iff]
  refine le_of_tendsto'
    (f := fun n : ℕ ↦
      (paretoIntensityMeasure α hα : Measure RPlus)
        (RPlus.tailSet (1 / ((n : ℝ) + 1)) (by positivity)))
    (x := (Filter.atTop : Filter ℕ)) ?_ ?_
  · have h_rpow : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) ^ (-α))) atTop atTop := by
      have heq : (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) ^ (-α))) =
          fun n : ℕ ↦ ((n : ℝ) + 1) ^ α := by
        ext n
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
      rw [heq]
      exact (tendsto_rpow_atTop hα).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (ENNReal.tendsto_ofReal_atTop.comp h_rpow).congr fun n ↦
      (paretoIntensityMeasure_tailSet hα (by positivity)).symm
  · intro _; exact measure_mono (subset_univ _)

end ParetoMeasure

end Papers.arxiv_2503_02473

end

end
