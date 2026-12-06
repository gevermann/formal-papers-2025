module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Eglė Matulevičiūtė,
   Mindaugas Venckevičius, "Several facts about Theodor Wittstein, Gaetano Balducci, and some
   expressions of the net single premiums under their mortality assumption", arXiv:2501.03794
   (v1), https://arxiv.org/abs/2501.03794, DOI: https://doi.org/10.1007/s13385-025-00433-8.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Statistics.Survival.Defs

/-!
# Actuarial Survival, Balducci Interpolation, and Net Single Premium Definitions

Foundational actuarial and probabilistic definitions for the formalization of
Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius,
*Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the net single
premiums under their mortality assumption* (`arXiv:2501.03794v1`).

Given a measurable space `Ω`, a measure `P : Measure Ω`, and a real-valued lifetime random
variable `X : Ω → ℝ`, we define the survival function `lifetimeSurvival`, the conditional measure
`condAtAge` given survival to integer age `x`, the residual future lifetime `futureLifetime`,
standard international actuarial survival, mortality, cohort, conditional density, and force of
mortality functions, the uniform distribution of deaths (`IsUDDInterpolated`) and Balducci
harmonic (`IsBalducciInterpolated`) fractional-age assumptions, discrete survival tables
(`IsDiscreteSurvivalTable`), compound-interest discount parameters (`forceOfInterest`,
`discountFactor`), and the Cauchy principal-value exponential-integral differences
(`balducciEiDiff`, `balducciSubEiDiff`, `increasingMomentI1`, `increasingMomentI2`) governing
net single premium moments under Balducci's mortality assumption.

## Main declarations

- `Papers.arxiv_2501_03794.lifetimeSurvival`, `Papers.arxiv_2501_03794.condAtAge`,
  `Papers.arxiv_2501_03794.futureLifetime`: lifetime survival $s(u) = \mathbb{P}(X \ge u)$,
  conditional law given $X \ge x$, and future lifetime $T_x = X - x$, bridged to
  `ProbabilityTheory.survivalFun`.
- `Papers.arxiv_2501_03794.condSurvival`, `Papers.arxiv_2501_03794.condMort`,
  `Papers.arxiv_2501_03794.oneYrSurv`, `Papers.arxiv_2501_03794.oneYrMort`,
  `Papers.arxiv_2501_03794.deferredOneYrMort`: actuarial conditional survival ${}_u p_x$, mortality
  ${}_u q_x$, one-year rates $p_y$, $q_y$, and deferred mortality ${}_{k|1} q_x$.
- `Papers.arxiv_2501_03794.expectedSurvivors`, `Papers.arxiv_2501_03794.expectedDeaths`,
  `Papers.arxiv_2501_03794.condDensity`, `Papers.arxiv_2501_03794.forceOfMortality`: cohort
  survivors $l_y$, deaths $d_y$, conditional density $f_x(u)$, and force of mortality $\mu_y$.
- `Papers.arxiv_2501_03794.IsUDDInterpolated`, `Papers.arxiv_2501_03794.IsBalducciInterpolated`,
  `Papers.arxiv_2501_03794.IsDiscreteSurvivalTable`: UDD and Balducci fractional-age interpolation
  predicates and discrete mortality table axioms.
- `Papers.arxiv_2501_03794.forceOfInterest`, `Papers.arxiv_2501_03794.discountFactor`,
  `Papers.arxiv_2501_03794.balducciEiDiff`, `Papers.arxiv_2501_03794.balducciSubEiDiff`,
  `Papers.arxiv_2501_03794.increasingMomentI1`, `Papers.arxiv_2501_03794.increasingMomentI2`:
  force of interest $\delta$, discount factor $\nu$, and exponential-integral moment building
  blocks.

## Source correspondence

Cited from `sn-article.tex` (`arXiv:2501.03794v1`):
- Section 1 (`sn-article.tex:95-137`): `lifetimeSurvival`, `condAtAge`, `futureLifetime`,
  `condSurvival`, `condMort`, `oneYrSurv`, `oneYrMort`, `deferredOneYrMort`, `expectedSurvivors`,
  `expectedDeaths`, `IsDiscreteSurvivalTable`.
- Eq. (1) (`sn-article.tex:98-100`): `IsUDDInterpolated`, `isUDDInterpolated_iff_add`,
  `condSurvival_add_of_isUDDInterpolated`.
- Eq. (2) (`sn-article.tex:104-106`): `IsBalducciInterpolated`, `isBalducciInterpolated_iff_add`,
  `lifetimeSurvival_add_of_isBalducciInterpolated`,
  `condSurvival_add_of_isBalducciInterpolated`.
- Eq. (3) (`sn-article.tex:121-123`): `condDensity`.
- Eq. (7) (`sn-article.tex:156-158`): `forceOfMortality`.
- Section 2 and Eq. (13) (`sn-article.tex:186-215, 409-413`): `forceOfInterest`, `discountFactor`,
  `balducciEiDiff`, `balducciSubEiDiff`.
- Section 5 (`sn-article.tex:786-799`): `increasingMomentI1`, `increasingMomentI2`.
-/

public section

open Filter Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2501_03794

/-! ### Lifetime survival, age conditioning, and future lifetime -/

section FutureLifetimePure

variable {Ω : Type*}

/-- Residual future lifetime $T_x(\omega) = X(\omega) - x$ at integer age $x$. -/
@[nolint defsWithUnderscore]
def futureLifetime (X : Ω → ℝ) (x : ℕ) (ω : Ω) : ℝ :=
  X ω - x

/-- Definitional expansion of `futureLifetime`. -/
theorem futureLifetime_def (X : Ω → ℝ) (x : ℕ) :
    futureLifetime X x = fun ω ↦ X ω - x := by rfl

/-- Pointwise evaluation of `futureLifetime`. -/
@[simp, grind =]
theorem futureLifetime_apply (X : Ω → ℝ) (x : ℕ) (ω : Ω) :
    futureLifetime X x ω = X ω - x := by rfl

end FutureLifetimePure

section LifetimeAndAge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lifetime survival function $s(u) = \mathbb{P}(X \ge u)$ of a real random variable $X$ under a
measure $P$. -/
@[nolint defsWithUnderscore]
noncomputable def lifetimeSurvival (P : Measure Ω) (X : Ω → ℝ) (u : ℝ) : ℝ :=
  P.real {ω | u ≤ X ω}

/-- Definitional expansion of `lifetimeSurvival`. -/
theorem lifetimeSurvival_def (P : Measure Ω) (X : Ω → ℝ) (u : ℝ) :
    lifetimeSurvival P X u = P.real {ω | u ≤ X ω} := by rfl

/-- The lifetime survival function is everywhere nonnegative. -/
theorem lifetimeSurvival_nonneg (P : Measure Ω) (X : Ω → ℝ) (u : ℝ) :
    0 ≤ lifetimeSurvival P X u :=
  measureReal_nonneg

/-- Under a finite measure, `lifetimeSurvival P X` is antitone on `ℝ`. -/
theorem antitone_lifetimeSurvival (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) :
    Antitone (lifetimeSurvival P X) :=
  fun _ _ huv ↦ measureReal_mono fun _ hω ↦ huv.trans hω

/-- Under a probability measure, `lifetimeSurvival P X` is bounded above by `1`. -/
theorem lifetimeSurvival_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (u : ℝ) :
    lifetimeSurvival P X u ≤ 1 := by
  rw [lifetimeSurvival_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Under a probability measure, an almost everywhere nonnegative lifetime has survival `1` at
age `0`. -/
theorem lifetimeSurvival_zero_eq_one {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : 0 ≤ᵐ[P] X) : lifetimeSurvival P X 0 = 1 := by
  rw [lifetimeSurvival_def]
  have hae : ({ω | (0 : ℝ) ≤ X ω} : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [hX] with ω hω
    simpa using hω
  rw [measureReal_congr hae, probReal_univ]

/-- If `X` has a probability density with respect to Lebesgue measure on `ℝ`, its pushforward law
`P.map X` assigns measure zero to every singleton. -/
theorem nullSingletonClass_map_of_hasPDF (P : Measure Ω) (X : Ω → ℝ) [HasPDF X P volume] :
    NullSingletonClass (P.map X) :=
  ⟨fun x ↦ HasPDF.absolutelyContinuous (measure_singleton (μ := (volume : Measure ℝ)) x)⟩

/-- For a real random variable with a Lebesgue density on a probability space,
`lifetimeSurvival P X` agrees everywhere with `survivalFun (P.map X)`. -/
theorem lifetimeSurvival_eq_survivalFun_map (P : Measure Ω) (X : Ω → ℝ)
    [IsProbabilityMeasure P] [HasPDF X P volume] (u : ℝ) :
    lifetimeSurvival P X u = survivalFun (P.map X) u := by
  have hno : NullSingletonClass (P.map X) := nullSingletonClass_map_of_hasPDF P X
  rw [survivalFun_eq_measureReal_Ioi (P.map X) u, measureReal_congr Ioi_ae_eq_Ici,
    map_measureReal_apply_of_aemeasurable (HasPDF.aemeasurable X P volume) measurableSet_Ici]
  rfl

/-- Continuity of `lifetimeSurvival P X` when `X` has a Lebesgue density on a probability space. -/
theorem continuous_lifetimeSurvival (P : Measure Ω) (X : Ω → ℝ)
    [IsProbabilityMeasure P] [HasPDF X P volume] :
    Continuous (lifetimeSurvival P X) := by
  have hno : NullSingletonClass (P.map X) := nullSingletonClass_map_of_hasPDF P X
  have heq : lifetimeSurvival P X = survivalFun (P.map X) :=
    funext (lifetimeSurvival_eq_survivalFun_map P X)
  rw [heq]
  exact continuous_survivalFun_of_noAtoms (P.map X)

/-- Limit $\lim_{u \to +\infty} s(u) = 0$ when `X` has a Lebesgue density on a probability space. -/
theorem tendsto_lifetimeSurvival_atTop (P : Measure Ω) (X : Ω → ℝ)
    [IsProbabilityMeasure P] [HasPDF X P volume] :
    Tendsto (lifetimeSurvival P X) atTop (𝓝 0) := by
  have heq : lifetimeSurvival P X = survivalFun (P.map X) :=
    funext (lifetimeSurvival_eq_survivalFun_map P X)
  rw [heq]
  exact tendsto_survivalFun_atTop (P.map X)

/-- Conditional probability measure `P[| {ω | (x : ℝ) ≤ X ω}]` given survival to integer age `x`. -/
@[nolint defsWithUnderscore]
noncomputable def condAtAge (P : Measure Ω) (X : Ω → ℝ) (x : ℕ) : Measure Ω :=
  ProbabilityTheory.cond P {ω | (x : ℝ) ≤ X ω}

/-- Definitional expansion of `condAtAge`. -/
theorem condAtAge_def (P : Measure Ω) (X : Ω → ℝ) (x : ℕ) :
    condAtAge P X x = ProbabilityTheory.cond P {ω | (x : ℝ) ≤ X ω} := by rfl

/-- When `P` is finite and `0 < lifetimeSurvival P X x`, `condAtAge P X x` is a probability
measure. -/
theorem isProbabilityMeasure_condAtAge {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {x : ℕ}
    (hx : 0 < lifetimeSurvival P X x) : IsProbabilityMeasure (condAtAge P X x) := by
  rw [condAtAge_def]
  refine cond_isProbabilityMeasure ?_
  intro hzero
  rw [lifetimeSurvival_def, measureReal_def, hzero, ENNReal.toReal_zero] at hx
  exact lt_irrefl 0 hx

/-- `condAtAge P X x` is absolutely continuous with respect to `P`. -/
theorem condAtAge_absolutelyContinuous (P : Measure Ω) (X : Ω → ℝ) (x : ℕ) :
    condAtAge P X x ≪ P :=
  cond_absolutelyContinuous

/-- Real measure evaluation of `condAtAge P X x` when `X` has a Lebesgue density. -/
theorem condAtAge_real_apply (P : Measure Ω) (X : Ω → ℝ) [HasPDF X P volume] (x : ℕ) (s : Set Ω) :
    (condAtAge P X x).real s =
      P.real (s ∩ {ω | (x : ℝ) ≤ X ω}) / lifetimeSurvival P X x := by
  have hnm : NullMeasurableSet {ω | (x : ℝ) ≤ X ω} P :=
    (HasPDF.aemeasurable X P volume).nullMeasurable measurableSet_Ici
  rw [condAtAge_def, ProbabilityTheory.cond, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    measureReal_def, Measure.restrict_apply₀' hnm, ← measureReal_def, ← measureReal_def,
    ← lifetimeSurvival_def, inv_mul_eq_div]

/-- Almost-everywhere measurability of `futureLifetime X x` under `P` when `X` has a density. -/
theorem aemeasurable_futureLifetime (P : Measure Ω) (X : Ω → ℝ) [HasPDF X P volume] (x : ℕ) :
    AEMeasurable (futureLifetime X x) P :=
  (HasPDF.aemeasurable X P volume).sub_const (x : ℝ)

/-- Almost-everywhere measurability of `futureLifetime X x` under `condAtAge P X x` when `X` has a
density. -/
theorem aemeasurable_futureLifetime_condAtAge (P : Measure Ω) (X : Ω → ℝ) [HasPDF X P volume]
    (x : ℕ) : AEMeasurable (futureLifetime X x) (condAtAge P X x) :=
  (aemeasurable_futureLifetime P X x).mono_ac (condAtAge_absolutelyContinuous P X x)

/-- Pushforward of `condAtAge P X x` by `futureLifetime X x` is a probability measure whenever
`P` is finite and `0 < lifetimeSurvival P X x`. -/
theorem isProbabilityMeasure_map_futureLifetime_condAtAge {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℕ} (hx : 0 < lifetimeSurvival P X x) :
    IsProbabilityMeasure ((condAtAge P X x).map (futureLifetime X x)) := by
  have : IsProbabilityMeasure (condAtAge P X x) := isProbabilityMeasure_condAtAge hx
  infer_instance

/-- The conditional future-lifetime distribution `(condAtAge P X x).map (futureLifetime X x)` is
atomless whenever `X` has a Lebesgue density under `P`. -/
theorem nullSingletonClass_map_futureLifetime_condAtAge (P : Measure Ω) (X : Ω → ℝ)
    [HasPDF X P volume] (x : ℕ) :
    NullSingletonClass ((condAtAge P X x).map (futureLifetime X x)) := by
  refine ⟨fun u ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x)
    (measurableSet_singleton u)]
  refine condAtAge_absolutelyContinuous P X x ?_
  have hpre : futureLifetime X x ⁻¹' ({u} : Set ℝ) = X ⁻¹' ({u + (x : ℝ)} : Set ℝ) := by
    ext ω
    simp [sub_eq_iff_eq_add]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable X P volume)
    (measurableSet_singleton _)]
  exact HasPDF.absolutelyContinuous (measure_singleton (μ := (volume : Measure ℝ)) (u + (x : ℝ)))

end LifetimeAndAge

/-! ### Actuarial conditional survival, mortality, cohort, density, and hazard functions -/

section ActuarialFunctions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actuarial conditional survival function ${}_u p_x = s(x + u) / s(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def condSurvival (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) : ℝ :=
  lifetimeSurvival P X (x + u) / lifetimeSurvival P X x

/-- Definitional expansion of `condSurvival`. -/
theorem condSurvival_def (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) :
    condSurvival P X x u = lifetimeSurvival P X (x + u) / lifetimeSurvival P X x := by rfl

/-- At duration `0`, `condSurvival P X x 0 = 1` whenever `0 < lifetimeSurvival P X x`. -/
theorem condSurvival_zero_of_pos {P : Measure Ω} {X : Ω → ℝ} {x : ℝ}
    (hx : 0 < lifetimeSurvival P X x) : condSurvival P X x 0 = 1 := by
  rw [condSurvival_def, add_zero, div_self hx.ne']

/-- The conditional survival function is everywhere nonnegative. -/
theorem condSurvival_nonneg (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) :
    0 ≤ condSurvival P X x u :=
  div_nonneg (lifetimeSurvival_nonneg P X (x + u)) (lifetimeSurvival_nonneg P X x)

/-- Under a finite measure, `condSurvival P X x u ≤ 1` for all `0 ≤ u`. -/
theorem condSurvival_le_one (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : condSurvival P X x u ≤ 1 :=
  div_le_one_of_le₀ (antitone_lifetimeSurvival P X (le_add_of_nonneg_right hu))
    (lifetimeSurvival_nonneg P X x)

/-- Under a finite measure, `u ↦ condSurvival P X x u` is antitone. -/
theorem antitone_condSurvival (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x : ℝ) :
    Antitone (condSurvival P X x) :=
  fun _ _ huv ↦ div_le_div_of_nonneg_right
    (antitone_lifetimeSurvival P X (by linarith))
    (lifetimeSurvival_nonneg P X x)

/-- Multiplicative chain rule ${}_{u+v} p_x = {}_u p_x \cdot {}_v p_{x+u}$ whenever
$s(x + u) > 0$. -/
theorem condSurvival_add {P : Measure Ω} {X : Ω → ℝ} {x u : ℝ}
    (hxu : 0 < lifetimeSurvival P X (x + u)) (v : ℝ) :
    condSurvival P X x (u + v) = condSurvival P X x u * condSurvival P X (x + u) v := by
  rw [condSurvival_def, condSurvival_def, condSurvival_def, ← add_assoc,
    mul_comm, div_mul_div_cancel₀ hxu.ne']

/-- Under a finite measure, ${}_{u+v} p_x = {}_u p_x \cdot {}_v p_{x+u}$ holds unconditionally for
all $v \ge 0$. -/
theorem condSurvival_add_of_nonneg (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x u : ℝ)
    {v : ℝ} (hv : 0 ≤ v) :
    condSurvival P X x (u + v) = condSurvival P X x u * condSurvival P X (x + u) v := by
  rcases (lifetimeSurvival_nonneg P X (x + u)).eq_or_lt with hzero | hpos
  · have hzero' : lifetimeSurvival P X (x + (u + v)) = 0 :=
      le_antisymm
        ((antitone_lifetimeSurvival P X (by linarith)).trans hzero.symm.le)
        (lifetimeSurvival_nonneg P X _)
    rw [condSurvival_def, condSurvival_def, condSurvival_def, hzero', ← hzero, zero_div, zero_mul]
  · exact condSurvival_add hpos v

/-- Conditional probability identity $\mathbb{P}(T_x \ge u \mid X \ge x) = {}_u p_x$ for $u \ge 0$
when `X` has a Lebesgue density. -/
theorem prob_futureLifetime_ge_eq_condSurvival {P : Measure Ω} {X : Ω → ℝ}
    [HasPDF X P volume] (x : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (condAtAge P X x).real {ω | u ≤ futureLifetime X x ω} = condSurvival P X x u := by
  rw [condAtAge_real_apply, condSurvival_def, lifetimeSurvival_def]
  congr 2
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, futureLifetime_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Conditional interval probability
$\mathbb{P}(a \le T_x < b \mid X \ge x) = {}_a p_x - {}_b p_x$ for $0 \le a \le b$. -/
theorem prob_futureLifetime_Ico_eq_sub {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    [HasPDF X P volume] (x : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (condAtAge P X x).real {ω | a ≤ futureLifetime X x ω ∧ futureLifetime X x ω < b} =
      condSurvival P X x a - condSurvival P X x b := by
  rw [condAtAge_real_apply, condSurvival_def, condSurvival_def, ← sub_div]
  congr 1
  have hinter : ({ω | a ≤ futureLifetime X x ω ∧ futureLifetime X x ω < b} ∩
      {ω | (x : ℝ) ≤ X ω} : Set Ω) = X ⁻¹' Set.Ico ((x : ℝ) + a) ((x : ℝ) + b) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, futureLifetime_apply, mem_preimage, mem_Ico]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hsdiff : Set.Ico ((x : ℝ) + a) ((x : ℝ) + b) =
      Set.Ici ((x : ℝ) + a) \ Set.Ici ((x : ℝ) + b) := by
    ext y
    simp
  have hsub : Set.Ici ((x : ℝ) + b) ⊆ Set.Ici ((x : ℝ) + a) :=
    Set.Ici_subset_Ici.mpr (by linarith)
  rw [hinter, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Ico, hsdiff,
    measureReal_sdiff hsub measurableSet_Ici,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Ici,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Ici,
    lifetimeSurvival_def, lifetimeSurvival_def]
  rfl

/-- Actuarial conditional mortality function ${}_u q_x = 1 - {}_u p_x$. -/
@[nolint defsWithUnderscore]
noncomputable def condMort (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) : ℝ :=
  1 - condSurvival P X x u

/-- Definitional expansion of `condMort`. -/
theorem condMort_def (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) :
    condMort P X x u = 1 - condSurvival P X x u := by rfl

/-- Partition of unity ${}_u p_x + {}_u q_x = 1$. -/
@[simp, grind =]
theorem condSurvival_add_condMort (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) :
    condSurvival P X x u + condMort P X x u = 1 := by
  rw [condMort_def, add_sub_cancel]

/-- Under a finite measure, `0 ≤ condMort P X x u` for all `0 ≤ u`. -/
theorem condMort_nonneg (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ condMort P X x u :=
  sub_nonneg.mpr (condSurvival_le_one P X x hu)

/-- `condMort P X x u ≤ 1` for all `x, u : ℝ`. -/
theorem condMort_le_one (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) :
    condMort P X x u ≤ 1 :=
  sub_le_self 1 (condSurvival_nonneg P X x u)

/-- On `[0, ∞)`, `survivalFun ((condAtAge P X x).map (futureLifetime X x))` equals
`condSurvival P X x` whenever `P` is finite, `X` has a density, and `0 < lifetimeSurvival P X x`. -/
theorem survivalFun_map_futureLifetime_condAtAge {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] {x : ℕ} (hx : 0 < lifetimeSurvival P X x)
    {u : ℝ} (hu : 0 ≤ u) :
    survivalFun ((condAtAge P X x).map (futureLifetime X x)) u = condSurvival P X x u := by
  have hprob : IsProbabilityMeasure ((condAtAge P X x).map (futureLifetime X x)) :=
    isProbabilityMeasure_map_futureLifetime_condAtAge hx
  have hno : NullSingletonClass ((condAtAge P X x).map (futureLifetime X x)) :=
    nullSingletonClass_map_futureLifetime_condAtAge P X x
  rw [survivalFun_eq_measureReal_Ioi _ u, measureReal_congr Ioi_ae_eq_Ici,
    map_measureReal_apply_of_aemeasurable (aemeasurable_futureLifetime_condAtAge P X x)
      measurableSet_Ici]
  exact prob_futureLifetime_ge_eq_condSurvival x hu

/-- On `[0, ∞)`, the cumulative distribution of `(condAtAge P X x).map (futureLifetime X x)`
equals `condMort P X x` whenever `P` is finite, `X` has a density, and
`0 < lifetimeSurvival P X x`. -/
theorem cdf_map_futureLifetime_condAtAge_of_nonneg {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] {x : ℕ} (hx : 0 < lifetimeSurvival P X x)
    {u : ℝ} (hu : 0 ≤ u) :
    cdf ((condAtAge P X x).map (futureLifetime X x)) u = condMort P X x u := by
  rw [condMort_def, ← survivalFun_map_futureLifetime_condAtAge hx hu, survivalFun_def,
    sub_sub_cancel]

/-- Below `0`, the cumulative distribution of `(condAtAge P X x).map (futureLifetime X x)`
vanishes whenever `P` is finite and `X` has a density. -/
theorem cdf_map_futureLifetime_condAtAge_of_neg {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (x : ℕ) {u : ℝ} (hu : u < 0) :
    cdf ((condAtAge P X x).map (futureLifetime X x)) u = 0 := by
  rcases (lifetimeSurvival_nonneg P X x).eq_or_lt with hzero | hx
  · have hmeas0 : P {ω | (x : ℝ) ≤ X ω} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp hzero.symm
    rw [condAtAge_def, cond_eq_zero_of_meas_eq_zero hmeas0, Measure.map_zero, cdf_zero,
      ite_eq_right_iff]
    exact fun h ↦ (hu.not_ge h).elim
  · have : IsProbabilityMeasure ((condAtAge P X x).map (futureLifetime X x)) :=
      isProbabilityMeasure_map_futureLifetime_condAtAge hx
    rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable
      (aemeasurable_futureLifetime_condAtAge P X x) measurableSet_Iic, condAtAge_real_apply]
    have hemp : (futureLifetime X x ⁻¹' Set.Iic u ∩ {ω | (x : ℝ) ≤ X ω} : Set Ω) = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Iic, futureLifetime_apply, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]
      intro ⟨h1, h2⟩
      linarith
    rw [hemp, measureReal_empty, zero_div]

/-- One-year conditional survival probability $p_y = {}_1 p_y$. -/
@[nolint defsWithUnderscore]
noncomputable def oneYrSurv (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) : ℝ := condSurvival P X y 1

/-- Definitional expansion of `oneYrSurv`. -/
theorem oneYrSurv_def (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    oneYrSurv P X y = condSurvival P X y 1 := by rfl

/-- Ratio representation $p_y = s(y + 1) / s(y)$ of `oneYrSurv`. -/
theorem oneYrSurv_eq_div (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    oneYrSurv P X y = lifetimeSurvival P X (y + 1) / lifetimeSurvival P X y := by rfl

/-- One-year conditional mortality probability $q_y = 1 - p_y$. -/
@[nolint defsWithUnderscore]
noncomputable def oneYrMort (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) : ℝ := 1 - oneYrSurv P X y

/-- Definitional expansion of `oneYrMort`. -/
theorem oneYrMort_def (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    oneYrMort P X y = 1 - oneYrSurv P X y := by rfl

/-- Identification $q_y = {}_1 q_y$. -/
theorem oneYrMort_eq_condMort (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    oneYrMort P X y = condMort P X y 1 := by rfl

/-- Partition of unity $p_y + q_y = 1$. -/
@[simp, grind =]
theorem oneYrSurv_add_oneYrMort (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    oneYrSurv P X y + oneYrMort P X y = 1 := by rw [oneYrMort_def, add_sub_cancel]

/-- Characterization $q_y < 1 \leftrightarrow 0 < p_y$. -/
@[simp, grind =]
theorem oneYrMort_lt_one_iff {P : Measure Ω} {X : Ω → ℝ} {y : ℝ} :
    oneYrMort P X y < 1 ↔ 0 < oneYrSurv P X y := by rw [oneYrMort_def, sub_lt_self_iff]

/-- Characterization $p_y < 1 \leftrightarrow 0 < q_y$. -/
@[simp, grind =]
theorem oneYrSurv_lt_one_iff {P : Measure Ω} {X : Ω → ℝ} {y : ℝ} :
    oneYrSurv P X y < 1 ↔ 0 < oneYrMort P X y := by rw [oneYrMort_def, sub_pos]

/-- Nonnegativity $0 \le p_y$. -/
theorem oneYrSurv_nonneg (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    0 ≤ oneYrSurv P X y :=
  condSurvival_nonneg P X y 1

/-- Under a finite measure, $p_y \le 1$. -/
theorem oneYrSurv_le_one (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (y : ℝ) :
    oneYrSurv P X y ≤ 1 :=
  condSurvival_le_one P X y zero_le_one

/-- Under a finite measure, $0 \le q_y$. -/
theorem oneYrMort_nonneg (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (y : ℝ) :
    0 ≤ oneYrMort P X y :=
  sub_nonneg.mpr (oneYrSurv_le_one P X y)

/-- Upper bound $q_y \le 1$. -/
theorem oneYrMort_le_one (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    oneYrMort P X y ≤ 1 :=
  sub_le_self 1 (oneYrSurv_nonneg P X y)

/-- Positivity of $p_y$ implies positivity of $s(y)$. -/
theorem lifetimeSurvival_pos_of_oneYrSurv_pos {P : Measure Ω} {X : Ω → ℝ} {y : ℝ}
    (h : 0 < oneYrSurv P X y) : 0 < lifetimeSurvival P X y := by
  rcases (lifetimeSurvival_nonneg P X y).eq_or_lt with hzero | hpos
  · rw [oneYrSurv_eq_div, ← hzero, div_zero] at h
    exact (lt_irrefl 0 h).elim
  · exact hpos

/-- Positivity of $p_y$ implies positivity of $s(y + 1)$. -/
theorem lifetimeSurvival_add_one_pos_of_oneYrSurv_pos {P : Measure Ω} {X : Ω → ℝ} {y : ℝ}
    (h : 0 < oneYrSurv P X y) : 0 < lifetimeSurvival P X (y + 1) := by
  rcases (lifetimeSurvival_nonneg P X (y + 1)).eq_or_lt with hzero | hpos
  · rw [oneYrSurv_eq_div, ← hzero, zero_div] at h
    exact (lt_irrefl 0 h).elim
  · exact hpos

/-- Under a finite measure, positivity of $p_{x+u}$ for $u \ge 0$ implies $s(x) > 0$. -/
theorem lifetimeSurvival_pos_of_oneYrSurv_add_pos {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x u : ℝ} (hu : 0 ≤ u) (h : 0 < oneYrSurv P X (x + u)) :
    0 < lifetimeSurvival P X x :=
  (lifetimeSurvival_pos_of_oneYrSurv_pos h).trans_le
    (antitone_lifetimeSurvival P X (le_add_of_nonneg_right hu))

/-- Under a finite measure, positivity of $p_{x+l}$ for integer ages $x, l \in \mathbb{N}$ implies
$s(x) > 0$. -/
theorem lifetimeSurvival_nat_pos_of_oneYrSurv_add_pos {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x l : ℕ} (h : 0 < oneYrSurv P X (x + l)) :
    0 < lifetimeSurvival P X x :=
  lifetimeSurvival_pos_of_oneYrSurv_add_pos (Nat.cast_nonneg l) h

/-- One-step recursion ${}_{u+1} p_x = {}_u p_x \cdot p_{x+u}$ under a finite measure. -/
theorem condSurvival_add_one_eq_mul (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x u : ℝ) :
    condSurvival P X x (u + 1) = condSurvival P X x u * oneYrSurv P X (x + u) :=
  condSurvival_add_of_nonneg P X x u zero_le_one

/-- Deferred one-year mortality probability ${}_{k|1} q_x = {}_k p_x - {}_{k+1} p_x$. -/
@[nolint defsWithUnderscore]
noncomputable def deferredOneYrMort (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  condSurvival P X x k - condSurvival P X x (k + 1)

/-- Definitional expansion of `deferredOneYrMort`. -/
theorem deferredOneYrMort_def (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) :
    deferredOneYrMort P X x k = condSurvival P X x k - condSurvival P X x (k + 1) := by rfl

/-- Factorization ${}_{k|1} q_x = {}_k p_x \cdot q_{x+k}$ under a finite measure. -/
theorem deferredOneYrMort_eq_mul (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x : ℝ)
    (k : ℕ) : deferredOneYrMort P X x k = condSurvival P X x k * oneYrMort P X (x + k) := by
  rw [deferredOneYrMort_def, condSurvival_add_one_eq_mul, oneYrMort_def]; ring

/-- Nonnegativity of `deferredOneYrMort` under a finite measure. -/
theorem deferredOneYrMort_nonneg (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x : ℝ)
    (k : ℕ) : 0 ≤ deferredOneYrMort P X x k :=
  sub_nonneg.mpr (antitone_condSurvival P X x (by linarith))

/-- Expected number of survivors $l_y = l_0 s(y)$ at age $y$ from an initial cohort $l_0$. -/
@[nolint defsWithUnderscore]
noncomputable def expectedSurvivors (P : Measure Ω) (X : Ω → ℝ) (l₀ y : ℝ) : ℝ :=
  l₀ * lifetimeSurvival P X y

/-- Definitional expansion of `expectedSurvivors`. -/
theorem expectedSurvivors_def (P : Measure Ω) (X : Ω → ℝ) (l₀ y : ℝ) :
    expectedSurvivors P X l₀ y = l₀ * lifetimeSurvival P X y := by rfl

/-- Expected number of cohort deaths $d_y = l_y - l_{y+1}$ between ages $y$ and $y + 1$. -/
@[nolint defsWithUnderscore]
noncomputable def expectedDeaths (P : Measure Ω) (X : Ω → ℝ) (l₀ y : ℝ) : ℝ :=
  expectedSurvivors P X l₀ y - expectedSurvivors P X l₀ (y + 1)

/-- Definitional expansion of `expectedDeaths`. -/
theorem expectedDeaths_def (P : Measure Ω) (X : Ω → ℝ) (l₀ y : ℝ) :
    expectedDeaths P X l₀ y =
      expectedSurvivors P X l₀ y - expectedSurvivors P X l₀ (y + 1) := by rfl

/-- Cohort identity $d_{x+k} / l_x = {}_{k|1} q_x$ for any nonzero initial cohort $l_0 \ne 0$. -/
theorem expectedDeaths_div_expectedSurvivors {P : Measure Ω} {X : Ω → ℝ} {l₀ : ℝ}
    (hl₀ : l₀ ≠ 0) (x : ℝ) (k : ℕ) :
    expectedDeaths P X l₀ (x + k) / expectedSurvivors P X l₀ x = deferredOneYrMort P X x k := by
  rw [expectedDeaths_def, expectedSurvivors_def, expectedSurvivors_def, expectedSurvivors_def,
    ← mul_sub, mul_div_mul_left _ _ hl₀, sub_div, deferredOneYrMort_def, condSurvival_def,
    condSurvival_def, add_assoc]

/-- Conditional lifetime density $f_x(u) = -\frac{\mathrm{d}}{\mathrm{d}u}({}_u p_x)$ given
survival to age $x$. -/
@[nolint defsWithUnderscore]
noncomputable def condDensity (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) : ℝ :=
  -deriv (condSurvival P X x) u

/-- Definitional expansion of `condDensity`. -/
theorem condDensity_def (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) :
    condDensity P X x u = -deriv (condSurvival P X x) u := by rfl

/-- Identification $f_x(u) = \frac{\mathrm{d}}{\mathrm{d}u}({}_u q_x)$. -/
theorem condDensity_eq_deriv_condMort (P : Measure Ω) (X : Ω → ℝ) (x u : ℝ) :
    condDensity P X x u = deriv (condMort P X x) u := by
  have heq : condMort P X x = fun t ↦ 1 - condSurvival P X x t := by rfl
  rw [heq, deriv_const_sub, condDensity_def]

/-- Force of mortality $\mu_y = -s'(y) / s(y)$ at age $y$. -/
@[nolint defsWithUnderscore]
noncomputable def forceOfMortality (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) : ℝ :=
  -deriv (lifetimeSurvival P X) y / lifetimeSurvival P X y

/-- Definitional expansion of `forceOfMortality`. -/
theorem forceOfMortality_def (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    forceOfMortality P X y = -deriv (lifetimeSurvival P X) y / lifetimeSurvival P X y := by rfl

end ActuarialFunctions

/-! ### UDD and Balducci fractional-age interpolation predicates and discrete survival tables -/

section Interpolation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform distribution of deaths (UDD) fractional-age interpolation:
$s(m + t) = (1 - t) s(m) + t s(m + 1)$ for all $m \in \mathbb{N}$ and $t \in [0, 1]$. -/
@[nolint defsWithUnderscore]
def IsUDDInterpolated (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    lifetimeSurvival P X (m + t) =
      (1 - t) * lifetimeSurvival P X m + t * lifetimeSurvival P X (m + 1)

/-- Definitional expansion of `IsUDDInterpolated`. -/
theorem isUDDInterpolated_def (P : Measure Ω) (X : Ω → ℝ) :
    IsUDDInterpolated P X =
      (∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lifetimeSurvival P X (m + t) =
          (1 - t) * lifetimeSurvival P X m + t * lifetimeSurvival P X (m + 1)) := by rfl

/-- Quantifier characterization of `IsUDDInterpolated`. -/
@[simp, grind =]
theorem isUDDInterpolated_iff {P : Measure Ω} {X : Ω → ℝ} :
    IsUDDInterpolated P X ↔
      ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lifetimeSurvival P X (m + t) =
          (1 - t) * lifetimeSurvival P X m + t * lifetimeSurvival P X (m + 1) := by rfl

/-- Equivalent two-index age-and-duration formulation of `IsUDDInterpolated`. -/
theorem isUDDInterpolated_iff_add {P : Measure Ω} {X : Ω → ℝ} :
    IsUDDInterpolated P X ↔
      ∀ x k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lifetimeSurvival P X (x + k + t) =
          (1 - t) * lifetimeSurvival P X (x + k) + t * lifetimeSurvival P X (x + k + 1) := by
  rw [isUDDInterpolated_iff]
  constructor
  · intro h x k t ht
    simpa [Nat.cast_add, add_assoc] using h (x + k) t ht
  · intro h m t ht
    simpa using h 0 m t ht

/-- Under `IsUDDInterpolated P X`, conditional survival is linear on every unit interval
$[k, k + 1]$. -/
theorem condSurvival_add_of_isUDDInterpolated {P : Measure Ω} {X : Ω → ℝ}
    (h : IsUDDInterpolated P X) (x k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condSurvival P X x (k + t) =
      (1 - t) * condSurvival P X x k + t * condSurvival P X x ((k : ℝ) + 1) := by
  rw [condSurvival_def, ← add_assoc, isUDDInterpolated_iff_add.mp h x k t ht, add_div,
    mul_div_assoc, mul_div_assoc, condSurvival_def, condSurvival_def, add_assoc]

/-- Balducci (harmonic) fractional-age interpolation: whenever $s(m + 1) > 0$,
$(s(m + t))^{-1} = (1 - t) / s(m) + t / s(m + 1)$ for all $t \in [0, 1]$. -/
@[nolint defsWithUnderscore]
def IsBalducciInterpolated (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ m : ℕ, 0 < lifetimeSurvival P X (m + 1) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (lifetimeSurvival P X (m + t))⁻¹ =
      (1 - t) / lifetimeSurvival P X m + t / lifetimeSurvival P X (m + 1)

/-- Definitional expansion of `IsBalducciInterpolated`. -/
theorem isBalducciInterpolated_def (P : Measure Ω) (X : Ω → ℝ) :
    IsBalducciInterpolated P X =
      (∀ m : ℕ, 0 < lifetimeSurvival P X (m + 1) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (lifetimeSurvival P X (m + t))⁻¹ =
          (1 - t) / lifetimeSurvival P X m + t / lifetimeSurvival P X (m + 1)) := by rfl

/-- Quantifier characterization of `IsBalducciInterpolated`. -/
@[simp, grind =]
theorem isBalducciInterpolated_iff {P : Measure Ω} {X : Ω → ℝ} :
    IsBalducciInterpolated P X ↔
      ∀ m : ℕ, 0 < lifetimeSurvival P X (m + 1) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (lifetimeSurvival P X (m + t))⁻¹ =
          (1 - t) / lifetimeSurvival P X m + t / lifetimeSurvival P X (m + 1) := by rfl

/-- Equivalent two-index age-and-duration formulation of `IsBalducciInterpolated`. -/
theorem isBalducciInterpolated_iff_add {P : Measure Ω} {X : Ω → ℝ} :
    IsBalducciInterpolated P X ↔
      ∀ x k : ℕ, 0 < lifetimeSurvival P X (x + k + 1) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (lifetimeSurvival P X (x + k + t))⁻¹ =
          (1 - t) / lifetimeSurvival P X (x + k) + t / lifetimeSurvival P X (x + k + 1) := by
  rw [isBalducciInterpolated_iff]
  constructor
  · intro h x k hpos t ht
    have hpos' : 0 < lifetimeSurvival P X ((x + k : ℕ) + 1) := by
      simpa [Nat.cast_add, add_assoc] using hpos
    simpa [Nat.cast_add, add_assoc] using h (x + k) hpos' t ht
  · intro h m hpos t ht
    simpa using h 0 m (by simpa using hpos) t ht

/-- Whenever $p_y > 0$ and $t \in [0, 1]$, the Balducci denominator $1 - (1 - t) q_y$ is strictly
positive. -/
theorem pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos {P : Measure Ω} {X : Ω → ℝ} {y t : ℝ}
    (hp : 0 < oneYrSurv P X y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - (1 - t) * oneYrMort P X y := by
  have heq : 1 - (1 - t) * oneYrMort P X y = (1 - t) * oneYrSurv P X y + t := by
    rw [oneYrMort_def]
    ring
  rw [heq]
  rcases ht.2.eq_or_lt with rfl | hlt
  · simp
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hp) ht.1

/-- Whenever $p_y > 0$ and $t \in [0, 1]$, $p_y + t q_y > 0$. -/
theorem pos_oneYrSurv_add_mul_oneYrMort {P : Measure Ω} {X : Ω → ℝ} {y t : ℝ}
    (hp : 0 < oneYrSurv P X y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < oneYrSurv P X y + t * oneYrMort P X y := by
  have heq : oneYrSurv P X y + t * oneYrMort P X y = 1 - (1 - t) * oneYrMort P X y := by
    rw [oneYrMort_def]
    ring
  rw [heq]
  exact pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp ht

/-- Explicit rational formula for `lifetimeSurvival P X (m + t)` under `IsBalducciInterpolated`
when $p_m > 0$ and $t \in [0, 1]$. -/
theorem lifetimeSurvival_nat_add_of_isBalducciInterpolated {P : Measure Ω} {X : Ω → ℝ}
    (h : IsBalducciInterpolated P X) {m : ℕ} (hp : 0 < oneYrSurv P X m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lifetimeSurvival P X (m + t) =
      lifetimeSurvival P X (m + 1) / (1 - (1 - t) * oneYrMort P X m) := by
  have hs0 : 0 < lifetimeSurvival P X m := lifetimeSurvival_pos_of_oneYrSurv_pos hp
  have hs1 : 0 < lifetimeSurvival P X (m + 1) := lifetimeSurvival_add_one_pos_of_oneYrSurv_pos hp
  have hden : 0 < 1 - (1 - t) * oneYrMort P X m :=
    pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp ht
  have hinv := h m hs1 t ht
  rw [← inv_inv (lifetimeSurvival P X (m + t)), hinv]
  rw [oneYrMort_def, oneYrSurv_eq_div]
  field_simp [hs0.ne', hs1.ne', hden.ne']
  ring

/-- Explicit rational formula for `lifetimeSurvival P X (x + k + t)` under `IsBalducciInterpolated`
when $p_{x+k} > 0$ and $t \in [0, 1]$. -/
theorem lifetimeSurvival_add_of_isBalducciInterpolated {P : Measure Ω} {X : Ω → ℝ}
    (h : IsBalducciInterpolated P X) {x k : ℕ} (hp : 0 < oneYrSurv P X (x + k))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lifetimeSurvival P X (x + k + t) =
      lifetimeSurvival P X (x + k + 1) / (1 - (1 - t) * oneYrMort P X (x + k)) := by
  have hp' : 0 < oneYrSurv P X (x + k : ℕ) := by simpa [Nat.cast_add] using hp
  simpa [Nat.cast_add, add_assoc] using lifetimeSurvival_nat_add_of_isBalducciInterpolated h hp' ht

/-- Symmetric rational formula
$s(x + k + t) = s(x + k) s(x + k + 1) / (t s(x + k) + (1 - t) s(x + k + 1))$ under
`IsBalducciInterpolated` when $P$ is finite and $s(x + k + 1) > 0$. -/
theorem lifetimeSurvival_add_eq_mul_div_of_isBalducciInterpolated {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (h : IsBalducciInterpolated P X) {x k : ℕ}
    (hs1 : 0 < lifetimeSurvival P X (x + k + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lifetimeSurvival P X (x + k + t) =
      lifetimeSurvival P X (x + k) * lifetimeSurvival P X (x + k + 1) /
        (t * lifetimeSurvival P X (x + k) + (1 - t) * lifetimeSurvival P X (x + k + 1)) := by
  have hs0 : 0 < lifetimeSurvival P X (x + k) :=
    hs1.trans_le (antitone_lifetimeSurvival P X (by linarith))
  have hinv := isBalducciInterpolated_iff_add.mp h x k hs1 t ht
  rw [← inv_inv (lifetimeSurvival P X (x + k + t)), hinv]
  field_simp [hs0.ne', hs1.ne']
  ring

/-- Under `IsBalducciInterpolated P X`,
${}_{k+t} p_x = {}_{k+1} p_x / (1 - (1 - t) q_{x+k})$ for $p_{x+k} > 0$ and $t \in [0, 1]$. -/
theorem condSurvival_add_of_isBalducciInterpolated {P : Measure Ω} {X : Ω → ℝ}
    (h : IsBalducciInterpolated P X) {x k : ℕ} (hp : 0 < oneYrSurv P X (x + k))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condSurvival P X x (k + t) =
      condSurvival P X x ((k : ℝ) + 1) / (1 - (1 - t) * oneYrMort P X (x + k)) := by
  rw [condSurvival_def, ← add_assoc, lifetimeSurvival_add_of_isBalducciInterpolated h hp ht,
    div_right_comm, condSurvival_def, add_assoc]

/-- Under `IsBalducciInterpolated P X`,
${}_{k+t} p_x = {}_{k+1} p_x / (p_{x+k} + t q_{x+k})$ for $p_{x+k} > 0$ and $t \in [0, 1]$. -/
theorem condSurvival_add_of_isBalducciInterpolated' {P : Measure Ω} {X : Ω → ℝ}
    (h : IsBalducciInterpolated P X) {x k : ℕ} (hp : 0 < oneYrSurv P X (x + k))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condSurvival P X x (k + t) =
      condSurvival P X x ((k : ℝ) + 1) /
        (oneYrSurv P X (x + k) + t * oneYrMort P X (x + k)) := by
  rw [condSurvival_add_of_isBalducciInterpolated h hp ht]
  congr 1
  rw [oneYrMort_def]
  ring

/-- Axioms for a discrete survival table $S : \mathbb{N} \to \mathbb{R}$: $S(0) = 1$,
antitonicity, nonnegativity, and $\lim_{k \to \infty} S(k) = 0$. -/
@[nolint defsWithUnderscore]
def IsDiscreteSurvivalTable (S : ℕ → ℝ) : Prop :=
  S 0 = 1 ∧ Antitone S ∧ (∀ k, 0 ≤ S k) ∧ Tendsto S atTop (𝓝 0)

/-- Definitional expansion of `IsDiscreteSurvivalTable`. -/
theorem isDiscreteSurvivalTable_def (S : ℕ → ℝ) :
    IsDiscreteSurvivalTable S =
      (S 0 = 1 ∧ Antitone S ∧ (∀ k, 0 ≤ S k) ∧ Tendsto S atTop (𝓝 0)) := by rfl

/-- Conjunction characterization of `IsDiscreteSurvivalTable`. -/
@[simp, grind =]
theorem isDiscreteSurvivalTable_iff {S : ℕ → ℝ} :
    IsDiscreteSurvivalTable S ↔
      S 0 = 1 ∧ Antitone S ∧ (∀ k, 0 ≤ S k) ∧ Tendsto S atTop (𝓝 0) := by rfl

/-- Any almost everywhere nonnegative real random variable with a Lebesgue density on a probability
space induces a discrete survival table at integer ages. -/
theorem isDiscreteSurvivalTable_lifetimeSurvival {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hX : 0 ≤ᵐ[P] X) :
    IsDiscreteSurvivalTable (fun k : ℕ ↦ lifetimeSurvival P X k) :=
  ⟨by simpa using lifetimeSurvival_zero_eq_one hX,
    (antitone_lifetimeSurvival P X).comp_monotone Nat.mono_cast,
    fun k ↦ lifetimeSurvival_nonneg P X k,
    (tendsto_lifetimeSurvival_atTop P X).comp tendsto_natCast_atTop_atTop⟩

end Interpolation

/-! ### Compound-interest discount parameters and exponential-integral expressions -/

section DiscountAndExpIntegral

/-- Force of interest $\delta = \log(1 + i)$ associated with annual interest rate $i$. -/
@[nolint defsWithUnderscore]
noncomputable def forceOfInterest (i : ℝ) : ℝ :=
  Real.log (1 + i)

/-- Definitional expansion of `forceOfInterest`. -/
theorem forceOfInterest_def (i : ℝ) : forceOfInterest i = Real.log (1 + i) := by rfl

/-- At zero interest rate, the force of interest vanishes. -/
@[simp, grind =]
theorem forceOfInterest_zero : forceOfInterest 0 = 0 := by simp [forceOfInterest_def]

/-- Annual discount factor $\nu = (1 + i)^{-1}$ associated with annual interest rate $i$. -/
@[nolint defsWithUnderscore]
noncomputable def discountFactor (i : ℝ) : ℝ := (1 + i)⁻¹

/-- Definitional expansion of `discountFactor`. -/
theorem discountFactor_def (i : ℝ) : discountFactor i = (1 + i)⁻¹ := by rfl

/-- At zero interest rate, the discount factor equals `1`. -/
@[simp, grind =]
theorem discountFactor_zero : discountFactor 0 = 1 := by simp [discountFactor_def]

/-- For every interest rate $i > -1$, the discount factor $\nu = (1 + i)^{-1}$ is strictly
positive. -/
theorem discountFactor_pos {i : ℝ} (hi : -1 < i) : 0 < discountFactor i :=
  inv_pos.mpr (by linarith)

/-- For every $i \ge -1$, the discount factor is nonnegative. -/
theorem discountFactor_nonneg {i : ℝ} (hi : -1 ≤ i) : 0 ≤ discountFactor i :=
  inv_nonneg.mpr (by linarith)

/-- For every $i > -1$, the discount factor is nonzero. -/
theorem discountFactor_ne_zero {i : ℝ} (hi : -1 < i) : discountFactor i ≠ 0 :=
  (discountFactor_pos hi).ne'

/-- For $i > -1$, $\delta = 0$ if and only if $i = 0$. -/
theorem forceOfInterest_eq_zero_iff {i : ℝ} (hi : -1 < i) :
    forceOfInterest i = 0 ↔ i = 0 := by
  rw [forceOfInterest_def, Real.log_eq_zero]
  constructor
  · rintro (h | h | h) <;> linarith
  · rintro rfl; exact Or.inr (Or.inl (add_zero 1))

/-- For $i > -1$, $\delta > 0$ if and only if $i > 0$. -/
theorem forceOfInterest_pos_iff {i : ℝ} (hi : -1 < i) :
    0 < forceOfInterest i ↔ 0 < i := by
  rw [forceOfInterest_def, Real.log_pos_iff (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $i > -1$, $\delta < 0$ if and only if $i < 0$. -/
theorem forceOfInterest_neg_iff {i : ℝ} (hi : -1 < i) :
    forceOfInterest i < 0 ↔ i < 0 := by
  rw [forceOfInterest_def, Real.log_neg_iff (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exponential identity $e^\delta = 1 + i$ for $i > -1$. -/
theorem exp_forceOfInterest {i : ℝ} (hi : -1 < i) :
    Real.exp (forceOfInterest i) = 1 + i :=
  Real.exp_log (by linarith)

/-- Exponential identity $e^{-\delta} = \nu$ for $i > -1$. -/
theorem exp_neg_forceOfInterest {i : ℝ} (hi : -1 < i) :
    Real.exp (-forceOfInterest i) = discountFactor i := by
  rw [Real.exp_neg, exp_forceOfInterest hi, discountFactor_def]

/-- Logarithm identity $\log \nu = -\delta$. -/
theorem log_discountFactor (i : ℝ) :
    Real.log (discountFactor i) = -forceOfInterest i := by
  rw [discountFactor_def, Real.log_inv, forceOfInterest_def]

/-- Real power identity $\nu^t = e^{-\delta t}$ for $i > -1$ and $t \in \mathbb{R}$. -/
theorem discountFactor_rpow_eq_exp_neg {i : ℝ} (hi : -1 < i) (t : ℝ) :
    discountFactor i ^ t = Real.exp (-forceOfInterest i * t) := by
  rw [Real.rpow_def_of_pos (discountFactor_pos hi), log_discountFactor]

/-- Natural power identity $\nu^n = e^{-\delta n}$ for $i > -1$ and $n \in \mathbb{N}$. -/
theorem discountFactor_pow_eq_exp_neg {i : ℝ} (hi : -1 < i) (n : ℕ) :
    discountFactor i ^ n = Real.exp (-forceOfInterest i * n) := by
  rw [← Real.rpow_natCast, discountFactor_rpow_eq_exp_neg hi]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Yearly difference of Cauchy principal-value exponential integrals
$\mathrm{Ei}_k(\delta) = \mathrm{Ei}(-\delta p_{x+k} / q_{x+k}) -
\mathrm{Ei}(-\delta / q_{x+k})$. -/
@[nolint defsWithUnderscore]
noncomputable def balducciEiDiff (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  Real.cauchyExpIntegral (-δ * oneYrSurv P X (x + k) / oneYrMort P X (x + k)) -
    Real.cauchyExpIntegral (-δ / oneYrMort P X (x + k))

/-- Definitional expansion of `balducciEiDiff`. -/
theorem balducciEiDiff_def (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) (δ : ℝ) :
    balducciEiDiff P X x k δ =
      Real.cauchyExpIntegral (-δ * oneYrSurv P X (x + k) / oneYrMort P X (x + k)) -
        Real.cauchyExpIntegral (-δ / oneYrMort P X (x + k)) := by rfl

/-- At $\delta = 0$, `balducciEiDiff` vanishes. -/
@[simp, grind =]
theorem balducciEiDiff_zero (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) :
    balducciEiDiff P X x k 0 = 0 := by simp [balducciEiDiff_def]

/-- Sub-annual difference of Cauchy principal-value exponential integrals
$\mathrm{Ei}_k(\delta, d, j) = \mathrm{Ei}(-\delta (p_{x+k} / q_{x+k} + (d + 1) / j)) -
\mathrm{Ei}(-\delta (p_{x+k} / q_{x+k} + d / j))$. -/
@[nolint defsWithUnderscore]
noncomputable def balducciSubEiDiff (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) (δ : ℝ)
    (d j : ℕ) : ℝ :=
  Real.cauchyExpIntegral
      (-δ * (oneYrSurv P X (x + k) / oneYrMort P X (x + k) + ((d : ℝ) + 1) / (j : ℝ))) -
    Real.cauchyExpIntegral
      (-δ * (oneYrSurv P X (x + k) / oneYrMort P X (x + k) + (d : ℝ) / (j : ℝ)))

/-- Definitional expansion of `balducciSubEiDiff`. -/
theorem balducciSubEiDiff_def (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) (δ : ℝ) (d j : ℕ) :
    balducciSubEiDiff P X x k δ d j =
      Real.cauchyExpIntegral
          (-δ * (oneYrSurv P X (x + k) / oneYrMort P X (x + k) + ((d : ℝ) + 1) / (j : ℝ))) -
        Real.cauchyExpIntegral
          (-δ * (oneYrSurv P X (x + k) / oneYrMort P X (x + k) + (d : ℝ) / (j : ℝ))) := by rfl

/-- At $\delta = 0$, `balducciSubEiDiff` vanishes. -/
@[simp, grind =]
theorem balducciSubEiDiff_zero_delta (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) (d j : ℕ) :
    balducciSubEiDiff P X x k 0 d j = 0 := by simp [balducciSubEiDiff_def]

/-- Specialization $\mathrm{Ei}_k(\delta, 0, 1) = -\mathrm{Ei}_k(\delta)$ when $q_{x+k} \ne 0$. -/
theorem balducciSubEiDiff_zero_one {P : Measure Ω} {X : Ω → ℝ} {x : ℝ} {k : ℕ}
    (hq : oneYrMort P X (x + k) ≠ 0) (δ : ℝ) :
    balducciSubEiDiff P X x k δ 0 1 = -balducciEiDiff P X x k δ := by
  rw [balducciSubEiDiff_def, balducciEiDiff_def]
  have hpq : oneYrSurv P X (x + k) / oneYrMort P X (x + k) + 1 =
      1 / oneYrMort P X (x + k) := by rw [div_add_one hq, oneYrSurv_add_oneYrMort]
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, div_one, add_zero]
  rw [hpq]
  have h1 : -δ * (1 / oneYrMort P X (x + k)) = -δ / oneYrMort P X (x + k) := by ring
  have h2 : -δ * (oneYrSurv P X (x + k) / oneYrMort P X (x + k)) =
      -δ * oneYrSurv P X (x + k) / oneYrMort P X (x + k) := by ring
  rw [h1, h2]; ring

/-- Auxiliary term $I_{1,k}$ in the second moment of uniformly increasing life insurance under
Balducci's mortality assumption. -/
@[nolint defsWithUnderscore]
noncomputable def increasingMomentI1 (P : Measure Ω) (X : Ω → ℝ) (i x : ℝ) (k : ℕ) : ℝ :=
  discountFactor i ^ (2 * k) / oneYrMort P X (x + k) *
    ((1 - discountFactor i ^ 2) / forceOfInterest i +
      2 * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) *
        discountFactor i ^ ((2 : ℝ) - 2 / oneYrMort P X (x + k)) *
        (Real.cauchyExpIntegral (-2 * forceOfInterest i / oneYrMort P X (x + k)) -
          Real.cauchyExpIntegral
            (-2 * forceOfInterest i * oneYrSurv P X (x + k) / oneYrMort P X (x + k))))

/-- Definitional expansion of `increasingMomentI1`. -/
theorem increasingMomentI1_def (P : Measure Ω) (X : Ω → ℝ) (i x : ℝ) (k : ℕ) :
    increasingMomentI1 P X i x k =
      discountFactor i ^ (2 * k) / oneYrMort P X (x + k) *
        ((1 - discountFactor i ^ 2) / forceOfInterest i +
          2 * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) *
            discountFactor i ^ ((2 : ℝ) - 2 / oneYrMort P X (x + k)) *
            (Real.cauchyExpIntegral (-2 * forceOfInterest i / oneYrMort P X (x + k)) -
              Real.cauchyExpIntegral
                (-2 * forceOfInterest i * oneYrSurv P X (x + k) / oneYrMort P X (x + k)))) := by
  rfl

/-- Representation of `increasingMomentI1` in terms of `balducciEiDiff`. -/
theorem increasingMomentI1_eq_balducciEiDiff (P : Measure Ω) (X : Ω → ℝ) (i x : ℝ) (k : ℕ) :
    increasingMomentI1 P X i x k =
      discountFactor i ^ (2 * k) / oneYrMort P X (x + k) *
        ((1 - discountFactor i ^ 2) / forceOfInterest i -
          2 * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) *
            discountFactor i ^ ((2 : ℝ) - 2 / oneYrMort P X (x + k)) *
            balducciEiDiff P X x k (2 * forceOfInterest i)) := by
  rw [increasingMomentI1_def, balducciEiDiff_def]
  have h1 : -(2 * forceOfInterest i) = -2 * forceOfInterest i := by ring
  rw [h1]; ring

/-- Auxiliary term $I_{2,k}$ in the second moment of uniformly increasing life insurance under
Balducci's mortality assumption. -/
@[nolint defsWithUnderscore]
noncomputable def increasingMomentI2 (P : Measure Ω) (X : Ω → ℝ) (i x : ℝ) (k : ℕ) : ℝ :=
  discountFactor i ^ (2 * k) / oneYrMort P X (x + k) *
    ((1 - discountFactor i ^ 2) / oneYrMort P X (x + k) +
      (-1 + discountFactor i ^ 2 +
          forceOfInterest i *
            (-2 + 4 * discountFactor i ^ 2 + 4 * (k : ℝ) * (-1 + discountFactor i ^ 2))) /
        (2 * forceOfInterest i) -
      2 * forceOfInterest i * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) ^ 2 *
        discountFactor i ^ ((2 : ℝ) - 2 / oneYrMort P X (x + k)) *
        (Real.cauchyExpIntegral (-2 * forceOfInterest i / oneYrMort P X (x + k)) -
          Real.cauchyExpIntegral
            (-2 * forceOfInterest i * oneYrSurv P X (x + k) / oneYrMort P X (x + k))))

/-- Definitional expansion of `increasingMomentI2`. -/
theorem increasingMomentI2_def (P : Measure Ω) (X : Ω → ℝ) (i x : ℝ) (k : ℕ) :
    increasingMomentI2 P X i x k =
      discountFactor i ^ (2 * k) / oneYrMort P X (x + k) *
        ((1 - discountFactor i ^ 2) / oneYrMort P X (x + k) +
          (-1 + discountFactor i ^ 2 +
              forceOfInterest i *
                (-2 + 4 * discountFactor i ^ 2 + 4 * (k : ℝ) * (-1 + discountFactor i ^ 2))) /
            (2 * forceOfInterest i) -
          2 * forceOfInterest i * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) ^ 2 *
            discountFactor i ^ ((2 : ℝ) - 2 / oneYrMort P X (x + k)) *
            (Real.cauchyExpIntegral (-2 * forceOfInterest i / oneYrMort P X (x + k)) -
              Real.cauchyExpIntegral
                (-2 * forceOfInterest i * oneYrSurv P X (x + k) / oneYrMort P X (x + k)))) := by
  rfl

/-- Representation of `increasingMomentI2` in terms of `balducciEiDiff`. -/
theorem increasingMomentI2_eq_balducciEiDiff (P : Measure Ω) (X : Ω → ℝ) (i x : ℝ) (k : ℕ) :
    increasingMomentI2 P X i x k =
      discountFactor i ^ (2 * k) / oneYrMort P X (x + k) *
        ((1 - discountFactor i ^ 2) / oneYrMort P X (x + k) +
          (-1 + discountFactor i ^ 2 +
              forceOfInterest i *
                (-2 + 4 * discountFactor i ^ 2 + 4 * (k : ℝ) * (-1 + discountFactor i ^ 2))) /
            (2 * forceOfInterest i) +
          2 * forceOfInterest i * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) ^ 2 *
            discountFactor i ^ ((2 : ℝ) - 2 / oneYrMort P X (x + k)) *
            balducciEiDiff P X x k (2 * forceOfInterest i)) := by
  rw [increasingMomentI2_def, balducciEiDiff_def]
  have h1 : -(2 * forceOfInterest i) = -2 * forceOfInterest i := by ring
  rw [h1]; ring

end DiscountAndExpIntegral

end Papers.arxiv_2501_03794
