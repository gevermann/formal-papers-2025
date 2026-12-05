module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2511_18461.DeterministicMildSol
public import Papers.arxiv_2511_18461.OUTailTightness
public import Papers.arxiv_2511_18461.RandomDynamicalSystem

/-!
# Convergence of Mild and Conjugated SDE Solutions (Section 3)

Formalizes Section 3 (`inertial_manifolds251010.tex` lines 293--443) of Wu and Shu
(`arXiv:2511.18461v1`): coupled OU path drivers `ouLevyPath` and `ouBrownianPath`, coupled mild
and SDE flows (`mildSolLevy`, `mildSolBrownian`, `sdeSolLevy`, `sdeSolBrownian`) with RDS
properties (Eqs. (3.4)--(3.5)), Lemma 3.3 (`\label{lem:3-3.3}`), Lemma 3.4 (`\label{lem:3-3.4}`),
and Theorem 3.1 (`\label{th:3-3.1}`).

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - `\label{eq:3-2.4}`, `\label{eq:3-2.5}` (lines 293--317): `ouLevyPath`, `ouBrownianPath`,
    `mildSolLevy`, `mildSolBrownian`, `sdeSolLevy`, `sdeSolBrownian`, and RDS theorems.
  - `\label{lem:3-3.3}` (lines 325--352): `norm_mildSolBrownian_le_const`,
    `norm_mildSolBrownian_le`, `norm_mildSolLevy_le_const`, `norm_mildSolLevy_le`.
  - `\label{lem:3-3.4}` (lines 354--405): `tendstoInMeasure_sup_mildSolLevy_sub_mildSolBrownian`.
  - `\label{th:3-3.1}` (lines 406--443): `sdeSolLevyCadlag`, `sdeSolBrownianCadlag`,
    `tendstoInMeasure_sup_sdeSolLevy_sub_sdeSolBrownian`, `tendstoInMeasure_uniformDistIcc_sdeSol`,
    `tendstoInMeasure_skorokhodJ1DistIcc_sdeSol`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Canonical Coupled Ornstein--Uhlenbeck Path Drivers -/

section CanonicalOUPaths

/-- Canonical coupled $\alpha$-stable OU path driver on `LevySampleSpace`, matching
`ouLevy α (levyShift α t ωπ)` on `levyTemperedSet α` and `0` on the null complement. -/
noncomputable def ouLevyPath (α : ℝ) (ωπ : LevySampleSpace) (t : ℝ) : ℝ :=
  (levyTemperedSet α).indicator (fun ω ↦ ouLevy α (levyShift α t ω)) ωπ
lemma ouLevyPath_def (α : ℝ) (ωπ : LevySampleSpace) (t : ℝ) : ouLevyPath α ωπ t =
    (levyTemperedSet α).indicator (fun ω ↦ ouLevy α (levyShift α t ω)) ωπ := by rfl
lemma ouLevyPath_eq_of_mem {α : ℝ} {ωπ : LevySampleSpace} (h : ωπ ∈ levyTemperedSet α) (t : ℝ) :
    ouLevyPath α ωπ t = ouLevy α (levyShift α t ωπ) := Set.indicator_of_mem h _
lemma ouLevyPath_eq_zero_of_notMem {α : ℝ} {ωπ : LevySampleSpace} (h : ωπ ∉ levyTemperedSet α)
    (t : ℝ) : ouLevyPath α ωπ t = 0 := Set.indicator_of_notMem h _
lemma ouLevyPath_zero_eq {α : ℝ} {ωπ : LevySampleSpace} (h : ωπ ∈ levyTemperedSet α) :
    ouLevyPath α ωπ 0 = ouLevy α ωπ := by rw [ouLevyPath_eq_of_mem h, levyShift_zero]

/-- Canonical coupled Brownian OU path driver on `LevySampleSpace`, matching
`ouBrownian (brownianShift t ωπ)` on `brownianTemperedSet` and `0` on the null complement. -/
noncomputable def ouBrownianPath (ωπ : LevySampleSpace) (t : ℝ) : ℝ :=
  brownianTemperedSet.indicator (fun ω ↦ ouBrownian (brownianShift t ω)) ωπ
lemma ouBrownianPath_def (ωπ : LevySampleSpace) (t : ℝ) : ouBrownianPath ωπ t =
    brownianTemperedSet.indicator (fun ω ↦ ouBrownian (brownianShift t ω)) ωπ := by rfl
lemma ouBrownianPath_eq_of_mem {ωπ : LevySampleSpace} (h : ωπ ∈ brownianTemperedSet) (t : ℝ) :
    ouBrownianPath ωπ t = ouBrownian (brownianShift t ωπ) := Set.indicator_of_mem h _
lemma ouBrownianPath_eq_zero_of_notMem {ωπ : LevySampleSpace} (h : ωπ ∉ brownianTemperedSet)
    (t : ℝ) : ouBrownianPath ωπ t = 0 := Set.indicator_of_notMem h _
lemma ouBrownianPath_zero_eq {ωπ : LevySampleSpace} (h : ωπ ∈ brownianTemperedSet) :
    ouBrownianPath ωπ 0 = ouBrownian ωπ := by rw [ouBrownianPath_eq_of_mem h, brownianShift_zero]

theorem ouLevyPath_shift {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (s t : ℝ) (ωπ : LevySampleSpace) :
    ouLevyPath α (levyShift α s ωπ) t = ouLevyPath α ωπ (t + s) := by
  have hiff := Set.ext_iff.mp (levyShift_preimage_levyTemperedSet hα1 hα2 s) ωπ
  by_cases h : ωπ ∈ levyTemperedSet α
  · rw [ouLevyPath_eq_of_mem (hiff.mpr h), ouLevyPath_eq_of_mem h, ← levyShift_add hα1 hα2 t s ωπ]
  · rw [ouLevyPath_eq_zero_of_notMem (h ∘ hiff.mp), ouLevyPath_eq_zero_of_notMem h]

theorem ouBrownianPath_shift (s t : ℝ) (ωπ : LevySampleSpace) :
    ouBrownianPath (brownianShift s ωπ) t = ouBrownianPath ωπ (t + s) := by
  have hiff := Set.ext_iff.mp (brownianShift_preimage_brownianTemperedSet s) ωπ
  by_cases h : ωπ ∈ brownianTemperedSet
  · rw [ouBrownianPath_eq_of_mem (hiff.mpr h), ouBrownianPath_eq_of_mem h,
      ← brownianShift_add t s ωπ]
  · rw [ouBrownianPath_eq_zero_of_notMem (h ∘ hiff.mp), ouBrownianPath_eq_zero_of_notMem h]

theorem isCadlag_ouLevyPath {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    IsCadlag (ouLevyPath α ωπ) := by
  by_cases h : ωπ ∈ levyTemperedSet α
  · simpa [funext (ouLevyPath_eq_of_mem h)] using isCadlag_ouLevy_shift hα1 hα2 h
  · simp [funext (ouLevyPath_eq_zero_of_notMem h)]
theorem continuous_ouBrownianPath (ωπ : LevySampleSpace) : Continuous (ouBrownianPath ωπ) := by
  by_cases h : ωπ ∈ brownianTemperedSet
  · exact (continuous_ouBrownian_shift h).congr fun t ↦ (ouBrownianPath_eq_of_mem h t).symm
  · simpa [funext (ouBrownianPath_eq_zero_of_notMem h)] using continuous_const

theorem locallyBoundedMeasurable_ouLevyPath {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : IsLocallyBoundedMeasurable (ouLevyPath α ωπ) :=
  IsCadlag.locallyBoundedMeasurable (isCadlag_ouLevyPath hα1 hα2 ωπ)
theorem locallyBoundedMeasurable_ouBrownianPath (ωπ : LevySampleSpace) :
    IsLocallyBoundedMeasurable (ouBrownianPath ωπ) :=
  IsCadlag.locallyBoundedMeasurable (continuous_ouBrownianPath ωπ).isCadlag
theorem bddAbove_ouLevyPath_Icc {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (T : ℝ) : BddAbove (ouLevyPath α ωπ '' Set.Icc 0 T) :=
  let ⟨M, hM⟩ := (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ).bddAbove_abs_Icc 0 T
  ⟨M, fun _ ⟨t, ht, h⟩ ↦ h ▸ (le_abs_self _).trans (hM ⟨t, ht, rfl⟩)⟩
theorem bddAbove_ouBrownianPath_Icc (ωπ : LevySampleSpace) (T : ℝ) :
    BddAbove (ouBrownianPath ωπ '' Set.Icc 0 T) :=
  let ⟨M, hM⟩ := (locallyBoundedMeasurable_ouBrownianPath ωπ).bddAbove_abs_Icc 0 T
  ⟨M, fun _ ⟨t, ht, h⟩ ↦ h ▸ (le_abs_self _).trans (hM ⟨t, ht, rfl⟩)⟩
theorem locallyIntegrable_ouLevyPath {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : LocallyIntegrable (ouLevyPath α ωπ) volume := fun t ↦
  ⟨Set.Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith),
    ((locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ).intervalIntegrable
      (t - 1) (t + 1)).1.mono_set Set.Ioo_subset_Ioc_self⟩
theorem locallyIntegrable_ouBrownianPath (ωπ : LevySampleSpace) :
    LocallyIntegrable (ouBrownianPath ωπ) volume := (continuous_ouBrownianPath ωπ).locallyIntegrable

private lemma measurable_uncurry_ind {S : Set LevySampleSpace} (hS : MeasurableSet S)
    {g : ℝ → LevySampleSpace → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun ωπ t ↦ S.indicator (fun ω ↦ g t ω) ωπ) := by
  convert (hg.comp measurable_swap).indicator (hS.prod MeasurableSet.univ) using 1
  ext ⟨ωπ, t⟩; by_cases h : ωπ ∈ S <;> simp [h]
theorem measurable_uncurry_ouLevyPath (α : ℝ) : Measurable (Function.uncurry (ouLevyPath α)) :=
  measurable_uncurry_ind (measurableSet_levyTemperedSet α) (measurable_uncurry_ouLevy_shift α)
theorem measurable_uncurry_ouBrownianPath : Measurable (Function.uncurry ouBrownianPath) :=
  measurable_uncurry_ind measurableSet_brownianTemperedSet measurable_uncurry_ouBrownian_shift
theorem measurable_ouLevyPath_zero (α : ℝ) : Measurable (fun ωπ ↦ ouLevyPath α ωπ 0) :=
  (measurable_uncurry_ouLevyPath α).comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
theorem measurable_ouBrownianPath_zero : Measurable (fun ωπ ↦ ouBrownianPath ωπ 0) :=
  measurable_uncurry_ouBrownianPath.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

private lemma tendsto_ind_div_abs {S : Set LevySampleSpace} {g : LevySampleSpace → ℝ → ℝ}
    {l : Filter ℝ} {ωπ : LevySampleSpace}
    (hg : ωπ ∈ S → Tendsto (fun t : ℝ ↦ |g ωπ t| / |t|) l (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ |S.indicator (fun ω ↦ g ω t) ωπ| / |t|) l (𝓝 0) := by
  by_cases h : ωπ ∈ S
  · simpa only [Set.indicator_of_mem h] using hg h
  · simp only [Set.indicator_of_notMem h, abs_zero, zero_div, tendsto_const_nhds]
private lemma tendsto_ind_cesaro {S : Set LevySampleSpace} {g : LevySampleSpace → ℝ → ℝ}
    {l : Filter ℝ} {ωπ : LevySampleSpace}
    (hg : ωπ ∈ S → Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, g ωπ s) l (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, S.indicator (fun ω ↦ g ω s) ωπ) l (𝓝 0) := by
  by_cases h : ωπ ∈ S
  · simpa only [Set.indicator_of_mem h] using hg h
  · simp only [Set.indicator_of_notMem h, intervalIntegral.integral_zero, mul_zero,
      tendsto_const_nhds]

theorem ouLevyPath_tendsto_div_abs_atTop {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : Tendsto (fun t : ℝ ↦ |ouLevyPath α ωπ t| / |t|) atTop (𝓝 0) :=
  tendsto_ind_div_abs (ouLevy_tendsto_div_abs_atTop hα1 hα2)
theorem ouLevyPath_tendsto_div_abs_atBot {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : Tendsto (fun t : ℝ ↦ |ouLevyPath α ωπ t| / |t|) atBot (𝓝 0) :=
  tendsto_ind_div_abs (ouLevy_tendsto_div_abs_atBot hα1 hα2)
theorem ouLevyPath_tendsto_div_atTop {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : Tendsto (fun t : ℝ ↦ ouLevyPath α ωπ t / t) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    ((ouLevyPath_tendsto_div_abs_atTop hα1 hα2 ωπ).congr fun t ↦ by simp [Real.norm_eq_abs])
theorem ouLevyPath_tendsto_cesaro_atTop {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouLevyPath α ωπ s) atTop (𝓝 0) :=
  tendsto_ind_cesaro (ouLevy_tendsto_cesaro_atTop hα1 hα2)
theorem ouLevyPath_tendsto_cesaro_atBot {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouLevyPath α ωπ s) atBot (𝓝 0) :=
  tendsto_ind_cesaro (ouLevy_tendsto_cesaro_atBot hα1 hα2)
theorem ouLevyPath_tendsto_integral_div_atTop {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ouLevyPath α ωπ s) / t) atTop (𝓝 0) :=
  (ouLevyPath_tendsto_cesaro_atTop hα1 hα2 ωπ).congr fun _ ↦ by rw [one_div, inv_mul_eq_div]
theorem ouLevyPath_tendsto_integral_div_atBot {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ouLevyPath α ωπ s) / t) atBot (𝓝 0) :=
  (ouLevyPath_tendsto_cesaro_atBot hα1 hα2 ωπ).congr fun _ ↦ by rw [one_div, inv_mul_eq_div]

theorem ouBrownianPath_tendsto_div_abs_atTop (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ |ouBrownianPath ωπ t| / |t|) atTop (𝓝 0) :=
  tendsto_ind_div_abs ouBrownian_tendsto_div_abs_atTop
theorem ouBrownianPath_tendsto_div_abs_atBot (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ |ouBrownianPath ωπ t| / |t|) atBot (𝓝 0) :=
  tendsto_ind_div_abs ouBrownian_tendsto_div_abs_atBot
theorem ouBrownianPath_tendsto_div_atTop (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ ouBrownianPath ωπ t / t) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    ((ouBrownianPath_tendsto_div_abs_atTop ωπ).congr fun t ↦ by simp [Real.norm_eq_abs])
theorem ouBrownianPath_tendsto_cesaro_atTop (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouBrownianPath ωπ s) atTop (𝓝 0) :=
  tendsto_ind_cesaro ouBrownian_tendsto_cesaro_atTop
theorem ouBrownianPath_tendsto_cesaro_atBot (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouBrownianPath ωπ s) atBot (𝓝 0) :=
  tendsto_ind_cesaro ouBrownian_tendsto_cesaro_atBot
theorem ouBrownianPath_tendsto_integral_div_atTop (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ouBrownianPath ωπ s) / t) atTop (𝓝 0) :=
  (ouBrownianPath_tendsto_cesaro_atTop ωπ).congr fun _ ↦ by rw [one_div, inv_mul_eq_div]
theorem ouBrownianPath_tendsto_integral_div_atBot (ωπ : LevySampleSpace) :
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ouBrownianPath ωπ s) / t) atBot (𝓝 0) :=
  (ouBrownianPath_tendsto_cesaro_atBot ωπ).congr fun _ ↦ by rw [one_div, inv_mul_eq_div]

end CanonicalOUPaths

/-! ### 2. Coupled Mild Solutions and Conjugated SDE Random Dynamical Systems -/

section CoupledFlows

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled mild solution $u^\alpha(t, \omega_{\ell^\alpha}, x)$ of Eq. (3.4)
(`\label{eq:3-2.4}`). -/
noncomputable def mildSolLevy (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (α : ℝ) (t : ℝ≥0) (ωπ : LevySampleSpace)
    (x : FractionalPowerSpace A σ) : FractionalPowerSpace A σ :=
  pathMildSol A σ F (ouLevyPath α ωπ) x (t : ℝ)
lemma mildSolLevy_def (A : DiscretePositiveOperator H) (σ : ℝ) (F : FractionalPowerSpace A σ → H)
    (α : ℝ) (t : ℝ≥0) (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    mildSolLevy A σ F α t ωπ x = pathMildSol A σ F (ouLevyPath α ωπ) x (t : ℝ) := by rfl

/-- Coupled mild solution $u(t, \omega, x)$ of Eq. (3.5) (`\label{eq:3-2.5}`). -/
noncomputable def mildSolBrownian (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (t : ℝ≥0) (ωπ : LevySampleSpace)
    (x : FractionalPowerSpace A σ) : FractionalPowerSpace A σ :=
  pathMildSol A σ F (ouBrownianPath ωπ) x (t : ℝ)
lemma mildSolBrownian_def (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (t : ℝ≥0) (ωπ : LevySampleSpace)
    (x : FractionalPowerSpace A σ) :
    mildSolBrownian A σ F t ωπ x = pathMildSol A σ F (ouBrownianPath ωπ) x (t : ℝ) := by rfl

/-- Conjugated $\alpha$-stable SDE solution $v^\alpha(t, \omega_{\ell^\alpha}, x)$. -/
noncomputable def sdeSolLevy (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (α : ℝ) :
    ℝ≥0 → LevySampleSpace → FractionalPowerSpace A σ → FractionalPowerSpace A σ :=
  expConjugateFlow (fun ωπ ↦ ouLevyPath α ωπ 0) (mildSolLevy A σ F α) (levyShift α)
lemma sdeSolLevy_def (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (α : ℝ) : sdeSolLevy A σ F α =
      expConjugateFlow (fun ωπ ↦ ouLevyPath α ωπ 0) (mildSolLevy A σ F α) (levyShift α) := by rfl
theorem sdeSolLevy_eq {A : DiscretePositiveOperator H} {σ : ℝ}
    {F : FractionalPowerSpace A σ → H} {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (t : ℝ≥0) (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    sdeSolLevy A σ F α t ωπ x = Real.exp (ouLevyPath α ωπ (t : ℝ)) •
      mildSolLevy A σ F α t ωπ (Real.exp (-ouLevyPath α ωπ 0) • x) := by
  rw [sdeSolLevy_def, expConjugateFlow_def, ouLevyPath_shift hα1 hα2 (t : ℝ) 0 ωπ, zero_add]

/-- Conjugated Brownian SDE solution $v(t, \omega, x)$. -/
noncomputable def sdeSolBrownian (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) :
    ℝ≥0 → LevySampleSpace → FractionalPowerSpace A σ → FractionalPowerSpace A σ :=
  expConjugateFlow (fun ωπ ↦ ouBrownianPath ωπ 0) (mildSolBrownian A σ F) brownianShift
lemma sdeSolBrownian_def (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) : sdeSolBrownian A σ F = expConjugateFlow
      (fun ωπ ↦ ouBrownianPath ωπ 0) (mildSolBrownian A σ F) brownianShift := by rfl
theorem sdeSolBrownian_eq (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (t : ℝ≥0) (ωπ : LevySampleSpace)
    (x : FractionalPowerSpace A σ) :
    sdeSolBrownian A σ F t ωπ x = Real.exp (ouBrownianPath ωπ (t : ℝ)) •
      mildSolBrownian A σ F t ωπ (Real.exp (-ouBrownianPath ωπ 0) • x) := by
  rw [sdeSolBrownian_def, expConjugateFlow_def, ouBrownianPath_shift (t : ℝ) 0 ωπ, zero_add]

private lemma pathMildSol_toNNReal_eq {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) {t : ℝ} (ht : 0 ≤ t) :
    pathMildSol A σ F z x t = Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t x +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDrift z F s (pathMildSol A σ F z x (Real.toNNReal s))) := by
  rw [((isGlobalPathMildSol_def _ _ _ _ _ _).mp (isGlobalPathMildSol_pathMildSol hF hz x)).2 t ht]
  congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs; rw [conjDriftVal_eq_conjDrift, Real.coe_toNNReal s hs.1]
private lemma eq_pathMildSol_of_conj {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {v : ℝ → FractionalPowerSpace A σ}
    (hv_c : ContinuousOn v (Set.Ici 0)) (hv_m : ∀ t ≥ 0, v t =
      Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t (v 0) + ∫ s in (0 : ℝ)..t,
        Real.exp (∫ r in s..t, z r) • expNegAFromH A σ (t - s) (conjDrift z F s (v s)))
    (t : ℝ≥0) : v (t : ℝ) = pathMildSol A σ F z (v 0) (t : ℝ) :=
  eq_pathMildSol_of_isGlobalPathMildSol hF hz ((isGlobalPathMildSol_def _ _ _ _ _ _).mpr
    ⟨hv_c, fun r hr ↦ by simpa [conjDriftVal_eq_conjDrift] using hv_m r hr⟩) (t : ℝ) t.2
private lemma isRandomDynamicalSystem_pathMildSol {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {θ : ℝ → LevySampleSpace → LevySampleSpace} (hθ : IsMetricDynamicalSystem levyProbMeasure θ)
    {z : LevySampleSpace → ℝ → ℝ} (hz_m : Measurable (Function.uncurry z))
    (hz_loc : ∀ ωπ, IsLocallyBoundedMeasurable (z ωπ))
    (hz_sh : ∀ s r ωπ, z (θ s ωπ) r = z ωπ (r + s)) :
    IsRandomDynamicalSystem levyProbMeasure θ
      (fun t ωπ x ↦ pathMildSol A σ F (z ωπ) x (t : ℝ)) where
  base := hθ
  measurable_uncurry := (measurable_pathMildSol hF hz_m hz_loc).comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  map_zero ωπ x := by simp [pathMildSol_zero hF (hz_loc ωπ) x]
  cocycle t s ωπ x := by
    rw [NNReal.coe_add, (funext (fun r ↦ hz_sh s r ωπ) : z (θ s ωπ) = fun r ↦ z ωπ (r + s))]
    exact (pathMildSol_add hF (hz_loc ωπ) x s.2 t.2).symm

theorem continuousOn_mildSolLevy {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    ContinuousOn (fun t : ℝ ↦ mildSolLevy A σ F α (Real.toNNReal t) ωπ x) (Set.Ici 0) :=
  ((isGlobalPathMildSol_def _ _ _ _ _ _).mp (isGlobalPathMildSol_pathMildSol hF
    (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ) x)).1.congr fun t ht ↦ by
      rw [mildSolLevy_def, Real.coe_toNNReal t ht]
theorem continuousOn_mildSolBrownian {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    ContinuousOn (fun t : ℝ ↦ mildSolBrownian A σ F (Real.toNNReal t) ωπ x) (Set.Ici 0) :=
  ((isGlobalPathMildSol_def _ _ _ _ _ _).mp (isGlobalPathMildSol_pathMildSol hF
    (locallyBoundedMeasurable_ouBrownianPath ωπ) x)).1.congr fun t ht ↦ by
      rw [mildSolBrownian_def, Real.coe_toNNReal t ht]
theorem mildSolLevy_eq {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (x : FractionalPowerSpace A σ) {t : ℝ} (ht : 0 ≤ t) :
    mildSolLevy A σ F α (Real.toNNReal t) ωπ x =
      Real.exp (∫ r in (0 : ℝ)..t, ouLevyPath α ωπ r) • expNegAOnFrac A σ t x +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) • expNegAFromH A σ (t - s)
        (conjDrift (ouLevyPath α ωπ) F s (mildSolLevy A σ F α (Real.toNNReal s) ωπ x)) := by
  simpa only [mildSolLevy_def, Real.coe_toNNReal t ht] using
    pathMildSol_toNNReal_eq hF (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ) x ht
theorem mildSolBrownian_eq {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) {t : ℝ} (ht : 0 ≤ t) :
    mildSolBrownian A σ F (Real.toNNReal t) ωπ x =
      Real.exp (∫ r in (0 : ℝ)..t, ouBrownianPath ωπ r) • expNegAOnFrac A σ t x +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) • expNegAFromH A σ (t - s)
        (conjDrift (ouBrownianPath ωπ) F s (mildSolBrownian A σ F (Real.toNNReal s) ωπ x)) := by
  simpa only [mildSolBrownian_def, Real.coe_toNNReal t ht] using
    pathMildSol_toNNReal_eq hF (locallyBoundedMeasurable_ouBrownianPath ωπ) x ht
theorem eq_mildSolLevy_of_isMild {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    {v : ℝ → FractionalPowerSpace A σ} (hv_c : ContinuousOn v (Set.Ici 0))
    (hv_m : ∀ t ≥ 0, v t = Real.exp (∫ r in (0 : ℝ)..t, ouLevyPath α ωπ r) •
        expNegAOnFrac A σ t (v 0) + ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) •
        expNegAFromH A σ (t - s) (conjDrift (ouLevyPath α ωπ) F s (v s))) :
    ∀ t : ℝ≥0, v (t : ℝ) = mildSolLevy A σ F α t ωπ (v 0) :=
  eq_pathMildSol_of_conj hF (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ) hv_c hv_m
theorem eq_mildSolBrownian_of_isMild {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (ωπ : LevySampleSpace) {v : ℝ → FractionalPowerSpace A σ} (hv_c : ContinuousOn v (Set.Ici 0))
    (hv_m : ∀ t ≥ 0, v t = Real.exp (∫ r in (0 : ℝ)..t, ouBrownianPath ωπ r) •
        expNegAOnFrac A σ t (v 0) + ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) •
        expNegAFromH A σ (t - s) (conjDrift (ouBrownianPath ωπ) F s (v s))) :
    ∀ t : ℝ≥0, v (t : ℝ) = mildSolBrownian A σ F t ωπ (v 0) :=
  eq_pathMildSol_of_conj hF (locallyBoundedMeasurable_ouBrownianPath ωπ) hv_c hv_m

/-- Eq. (3.4) (`\label{eq:3-2.4}`): `mildSolLevy` generates an RDS over `levyProbMeasure` and
`levyShift α`. -/
theorem isRandomDynamicalSystem_mildSolLevy {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsRandomDynamicalSystem levyProbMeasure (levyShift α) (mildSolLevy A σ F α) :=
  isRandomDynamicalSystem_pathMildSol hF (isMetricDynamicalSystem_levyShift hα1 hα2)
    (measurable_uncurry_ouLevyPath α) (locallyBoundedMeasurable_ouLevyPath hα1 hα2)
    (ouLevyPath_shift hα1 hα2)
/-- Eq. (3.5) (`\label{eq:3-2.5}`): `mildSolBrownian` generates an RDS over `levyProbMeasure`
and `brownianShift`. -/
theorem isRandomDynamicalSystem_mildSolBrownian {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) :
    IsRandomDynamicalSystem levyProbMeasure brownianShift (mildSolBrownian A σ F) :=
  isRandomDynamicalSystem_pathMildSol hF isMetricDynamicalSystem_brownianShift
    measurable_uncurry_ouBrownianPath locallyBoundedMeasurable_ouBrownianPath ouBrownianPath_shift
/-- `sdeSolLevy` generates a random dynamical system via exponential conjugacy. -/
theorem isRandomDynamicalSystem_sdeSolLevy {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsRandomDynamicalSystem levyProbMeasure (levyShift α) (sdeSolLevy A σ F α) :=
  isRandomDynamicalSystem_expConjugateFlow (isRandomDynamicalSystem_mildSolLevy hF hα1 hα2)
    (measurable_ouLevyPath_zero α)
/-- `sdeSolBrownian` generates a random dynamical system via exponential conjugacy. -/
theorem isRandomDynamicalSystem_sdeSolBrownian {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) :
    IsRandomDynamicalSystem levyProbMeasure brownianShift (sdeSolBrownian A σ F) :=
  isRandomDynamicalSystem_expConjugateFlow (isRandomDynamicalSystem_mildSolBrownian hF)
    measurable_ouBrownianPath_zero

end CoupledFlows

/-! ### 3. Lemma 3.3 (`\label{lem:3-3.3}`) and Lemma 3.4 (`\label{lem:3-3.4}`) -/

section Lemma33AndLemma34

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma 3.3 (`\label{lem:3-3.3}`), explicit constant bound for `mildSolBrownian`. -/
theorem norm_mildSolBrownian_le_const {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ)
    (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    ∀ t ∈ Set.Icc 0 T, ‖mildSolBrownian A σ F (Real.toNNReal t) ωπ x‖ ≤
      pathMildSolGrowthConst σ L T (∫ r in (0 : ℝ)..T, |ouBrownianPath ωπ r|) * ‖x‖ := fun t ht ↦ by
  rw [mildSolBrownian_def, Real.coe_toNNReal t ht.1]
  exact norm_pathMildSol_le hF (locallyBoundedMeasurable_ouBrownianPath ωπ) x t ht
/-- Lemma 3.3 (`\label{lem:3-3.3}`): uniform $H^\sigma$ bound on `[0, T]` for `mildSolBrownian`. -/
theorem norm_mildSolBrownian_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ)
    (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ‖mildSolBrownian A σ F (Real.toNNReal t) ωπ x‖ ≤ C :=
  ⟨_, zero_lt_one.trans_le (le_max_right _ 1), fun t ht ↦
    (norm_mildSolBrownian_le_const hF T ωπ x t ht).trans (le_max_left _ 1)⟩
/-- Explicit constant bound on `[0, T]` for `mildSolLevy` (`1 < α < 2`). -/
theorem norm_mildSolLevy_le_const {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    ∀ t ∈ Set.Icc 0 T, ‖mildSolLevy A σ F α (Real.toNNReal t) ωπ x‖ ≤
      pathMildSolGrowthConst σ L T (∫ r in (0 : ℝ)..T, |ouLevyPath α ωπ r|) * ‖x‖ := fun t ht ↦ by
  rw [mildSolLevy_def, Real.coe_toNNReal t ht.1]
  exact norm_pathMildSol_le hF (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ) x t ht
/-- Uniform $H^\sigma$ bound on `[0, T]` for `mildSolLevy` (`1 < α < 2`). -/
theorem norm_mildSolLevy_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ‖mildSolLevy A σ F α (Real.toNNReal t) ωπ x‖ ≤ C :=
  ⟨_, zero_lt_one.trans_le (le_max_right _ 1), fun t ht ↦
    (norm_mildSolLevy_le_const hF T hα1 hα2 ωπ x t ht).trans (le_max_left _ 1)⟩

private lemma mittagLefflerOne_mono_nonneg {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.mittagLefflerOne a x ≤ Real.mittagLefflerOne a y :=
  hasSum_le (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy n)
    (Real.Gamma_pos_of_pos (by positivity)).le)
    (Real.mittagLefflerOne_def a x ▸ Real.hasSum_mittagLeffler ha 1 x)
    (Real.mittagLefflerOne_def a y ▸ Real.hasSum_mittagLeffler ha 1 y)
private lemma pathMildSolGrowthConst_mono {σ L T Z Z' : ℝ} (hσ1 : σ < 1) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hZ : Z ≤ Z') :
    pathMildSolGrowthConst σ L T Z ≤ pathMildSolGrowthConst σ L T Z' := by
  have h1σ := sub_pos.mpr hσ1; have hG := Real.Gamma_pos_of_pos h1σ
  rw [pathMildSolGrowthConst_def, pathMildSolGrowthConst_def]
  exact mul_le_mul (Real.exp_le_exp.mpr hZ) (mittagLefflerOne_mono_nonneg h1σ (by positivity)
    (by gcongr)) (Real.mittagLefflerOne_pos h1σ (by positivity)).le (Real.exp_nonneg _)
private lemma pathMildSolPerturbConst_nonneg {σ L T xNorm Z₁ Z₂ : ℝ} (hσ1 : σ < 1) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hx : 0 ≤ xNorm) : 0 ≤ pathMildSolPerturbConst σ L T xNorm Z₁ Z₂ := by
  have h1σ := sub_pos.mpr hσ1; have hG := Real.Gamma_pos_of_pos h1σ
  have hgnn := pathMildSolGrowthConst_nonneg hσ1 hL hT (Z := Z₂)
  have hml := (Real.mittagLefflerOne_pos h1σ (by positivity :
    0 ≤ 2 * L * Real.exp Z₁ * Real.Gamma (1 - σ) * T ^ (1 - σ))).le
  rw [pathMildSolPerturbConst_def]; positivity
private lemma pathMildSolPerturbConst_mono {σ L T xNorm xNorm' Z₁ Z₁' Z₂ Z₂' : ℝ} (hσ1 : σ < 1)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hx : 0 ≤ xNorm) (hxx : xNorm ≤ xNorm')
    (hZ₁ : Z₁ ≤ Z₁') (hZ₂ : Z₂ ≤ Z₂') :
    pathMildSolPerturbConst σ L T xNorm Z₁ Z₂ ≤ pathMildSolPerturbConst σ L T xNorm' Z₁' Z₂' := by
  have h1σ := sub_pos.mpr hσ1; have hG := Real.Gamma_pos_of_pos h1σ
  have hgnn' := pathMildSolGrowthConst_nonneg hσ1 hL hT (Z := Z₂')
  have hgr := pathMildSolGrowthConst_mono hσ1 hL hT hZ₂; have hx' := hx.trans hxx
  have hML := mittagLefflerOne_mono_nonneg h1σ (by positivity) (show 2 * L * Real.exp Z₁ *
    Real.Gamma (1 - σ) * T ^ (1 - σ) ≤ 2 * L * Real.exp Z₁' * Real.Gamma (1 - σ) * T ^ (1 - σ) by
      gcongr)
  have hexp := Real.exp_le_exp.mpr (max_le_max hZ₁ hZ₂)
  rw [pathMildSolPerturbConst_def, pathMildSolPerturbConst_def]
  exact mul_le_mul (add_le_add (by gcongr) (mul_le_mul (by gcongr) (by gcongr) (by positivity)
    (by positivity))) hML (Real.mittagLefflerOne_pos h1σ (by positivity)).le (by positivity)

private noncomputable def ouBrownianSup (T : ℝ) (ωπ : LevySampleSpace) : ℝ :=
  sSup ((fun t : ℝ ↦ |ouBrownianPath ωπ t|) '' Set.Icc 0 T)
private lemma measurable_ouBrownianSup {T : ℝ} (hT : 0 < T) : Measurable (ouBrownianSup T) := by
  let QSet := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ T}
  let f : QSet → LevySampleSpace → ℝ≥0∞ := fun q ωπ ↦ ENNReal.ofReal |ouBrownianPath ωπ q.1|
  let supENN : LevySampleSpace → ℝ≥0∞ := fun ωπ ↦ ⨆ q : QSet, f q ωπ
  convert (Measurable.iSup fun q : QSet ↦ (continuous_abs.measurable.comp
    (measurable_uncurry_ouBrownianPath.comp (measurable_id.prodMk
      (measurable_const (a := (q.1 : ℝ)))))).ennreal_ofReal).ennreal_toReal using 1; ext ωπ
  have hbdd :=
    bddAbove_abs_image_of_isCadlag (continuous_ouBrownianPath ωπ).isCadlag (a := 0) (b := T)
  have hS_nn : 0 ≤ ouBrownianSup T ωπ :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  have hle1 : supENN ωπ ≤ ENNReal.ofReal (ouBrownianSup T ωπ) :=
    iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q.1, q.2, rfl⟩)
  have hfin : supENN ωπ ≠ ∞ := (hle1.trans_lt ENNReal.ofReal_lt_top).ne
  have hle2 : ENNReal.ofReal (ouBrownianSup T ωπ) ≤ supENN ωπ := by
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine csSup_le (Nonempty.image _ ⟨0, ⟨le_rfl, hT.le⟩⟩) fun _ ⟨t, ht, htx⟩ ↦ htx ▸
      le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨r, _, hr⟩ := Metric.continuousAt_iff.mp
      ((continuous_ouBrownianPath ωπ).continuousAt (x := t)) δ hδ
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - r) < min T (t + r) by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨hT, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩)
    have hq_le : |ouBrownianPath ωπ q| ≤ (supENN ωπ).toReal :=
      (ENNReal.toReal_ofReal (abs_nonneg _)).symm ▸ ENNReal.toReal_mono hfin
        (le_iSup (fun q' : QSet ↦ f q' ωπ)
          ⟨q, (le_max_left 0 _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩)
    have hd := hr (x := (q : ℝ)) (Real.dist_eq _ _ ▸ abs_sub_lt_iff.mpr
      ⟨by linarith [hq2.trans_le (min_le_right T _)],
        by linarith [(le_max_right 0 _).trans_lt hq1]⟩)
    rw [Real.dist_eq, abs_sub_comm] at hd; dsimp only
    linarith [abs_sub_abs_le_abs_sub (ouBrownianPath ωπ t) (ouBrownianPath ωπ q), hd, hq_le]
  exact (ENNReal.toReal_ofReal hS_nn ▸ congrArg ENNReal.toReal (le_antisymm hle1 hle2)).symm
private lemma exists_bound_prob_ouBrownianSup {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ B : ℕ, levyProbMeasure {ωπ | (B : ℝ) < ouBrownianSup T ωπ} < ENNReal.ofReal η := by
  have hA_inter : (⋂ M : ℕ, {ωπ | (M : ℝ) < ouBrownianSup T ωπ}) = ∅ := by
    ext ωπ; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, not_lt,
      mem_ofPred_eq]; exact exists_nat_ge (ouBrownianSup T ωπ)
  have hlim := tendsto_measure_iInter_atTop (μ := levyProbMeasure)
    (fun M ↦ (measurableSet_lt measurable_const (measurable_ouBrownianSup hT)).nullMeasurableSet)
    (fun _ _ hmn _ hω ↦ lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω) ⟨0, measure_ne_top _ _⟩
  rw [hA_inter, measure_empty] at hlim
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))
  exact ⟨B, hB B le_rfl⟩
private lemma tendstoInMeasure_of_ouDiffSup {T : ℝ} (hT : 0 < T) {G : ℝ → LevySampleSpace → ℝ}
    (hG : ∀ (ε : ℝ), 0 < ε → ∀ B : ℕ, ∃ δ > 0, ∀ ⦃α : ℝ⦄, 1 < α → α < 2 →
      ∀ ⦃ωπ : LevySampleSpace⦄, ωπ ∈ levyTemperedSet α → ωπ ∈ brownianTemperedSet →
        ouBrownianSup T ωπ ≤ (B : ℝ) → ouDiffSup α T ωπ < δ → ‖G α ωπ‖ < ε) :
    TendstoInMeasure levyProbMeasure G (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε; rw [ENNReal.tendsto_nhds_zero]; intro η_enn hη_enn
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ η_enn :=
    if htop : η_enn = ∞ then ⟨1, one_pos, htop ▸ le_top⟩
    else ⟨η_enn.toReal, ENNReal.toReal_pos hη_enn.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨B, hB_prob⟩ := exists_bound_prob_ouBrownianSup hT (half_pos hη_pos)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hG ε hε B
  have hprob_sup := (tendsto_prob_sup_ouLevy_sub_ouBrownian_ge hT hδ_pos).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη_pos)))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2), hprob_sup] with α hα hsup_small
  have hsub : {ωπ | ε ≤ ‖G α ωπ - 0‖} ⊆ {ωπ | (B : ℝ) < ouBrownianSup T ωπ} ∪
      ({ωπ | δ ≤ ouDiffSup α T ωπ} ∪ ((levyTemperedSet α)ᶜ ∪ brownianTemperedSetᶜ)) :=
    fun ωπ hω ↦ by
      by_cases hL : ωπ ∈ levyTemperedSet α; swap; · exact Or.inr (Or.inr (Or.inl hL))
      by_cases hBm : ωπ ∈ brownianTemperedSet; swap; · exact Or.inr (Or.inr (Or.inr hBm))
      by_cases hB : (B : ℝ) < ouBrownianSup T ωπ; · exact Or.inl hB
      exact Or.inr (Or.inl (not_lt.mp fun hlt ↦ not_lt_of_ge (by simpa using hω)
        (hδ_bound hα.1 hα.2 hL hBm (not_lt.mp hB) hlt)))
  simp_rw [← ouDiffSup_def] at hsup_small
  have hmu := (measure_mono (μ := levyProbMeasure) hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
  rw [levyProbMeasure_compl_levyTemperedSet hα.1 hα.2, levyProbMeasure_compl_brownianTemperedSet,
    add_zero, add_zero] at hmu
  refine hmu.trans ((add_le_add hB_prob.le hsup_small.le).trans ?_)
  rwa [← ENNReal.ofReal_add (half_pos hη_pos).le (half_pos hη_pos).le, add_halves]
private lemma ouPath_bounds_of_ouDiffSup {α T δ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T)
    (hδ1 : δ ≤ 1) {B : ℕ} {ωπ : LevySampleSpace} (hL : ωπ ∈ levyTemperedSet α)
    (hBm : ωπ ∈ brownianTemperedSet) (hB : ouBrownianSup T ωπ ≤ (B : ℝ))
    (hsup : ouDiffSup α T ωπ < δ) :
    (∀ s ∈ Set.Icc 0 T, |ouLevyPath α ωπ s - ouBrownianPath ωπ s| ≤ δ) ∧
    (∀ s ∈ Set.Icc 0 T, |ouBrownianPath ωπ s| ≤ (B : ℝ)) ∧
    (∀ s ∈ Set.Icc 0 T, |ouLevyPath α ωπ s| ≤ (B : ℝ) + 1) ∧
    (∫ r in (0 : ℝ)..T, |ouBrownianPath ωπ r|) ≤ T * (B : ℝ) ∧
    (∫ r in (0 : ℝ)..T, |ouLevyPath α ωπ r|) ≤ T * ((B : ℝ) + 1) := by
  have hdiff : ∀ s ∈ Set.Icc 0 T, |ouLevyPath α ωπ s - ouBrownianPath ωπ s| ≤ δ := fun s hs ↦ by
    have hcad := (isCadlag_ouLevy_shift hα1 hα2 hL).continuous_comp₂
      (continuous_ouBrownian_shift hBm).isCadlag continuous_sub
    rw [ouLevyPath_eq_of_mem hL, ouBrownianPath_eq_of_mem hBm, ouDiffSup_def] at *
    exact (le_csSup (bddAbove_abs_image_of_isCadlag hcad (a := -T) (b := T))
      ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩).trans hsup.le
  have hbd2 : ∀ s ∈ Set.Icc 0 T, |ouBrownianPath ωπ s| ≤ (B : ℝ) := fun s hs ↦
    (le_csSup (bddAbove_abs_image_of_isCadlag (continuous_ouBrownianPath ωπ).isCadlag
      (a := 0) (b := T)) ⟨s, hs, rfl⟩).trans hB
  have hbd1 : ∀ s ∈ Set.Icc 0 T, |ouLevyPath α ωπ s| ≤ (B : ℝ) + 1 := fun s hs ↦ by
    linarith [abs_sub_abs_le_abs_sub (ouLevyPath α ωπ s) (ouBrownianPath ωπ s),
      hbd2 s hs, (hdiff s hs).trans hδ1]
  have hint (z : ℝ → ℝ) (hz : IsLocallyBoundedMeasurable z) {C : ℝ}
      (h : ∀ s ∈ Set.Icc 0 T, |z s| ≤ C) : (∫ r in (0 : ℝ)..T, |z r|) ≤ T * C :=
    (intervalIntegral.integral_mono_on hT.le (hz.intervalIntegrable_abs 0 T)
      intervalIntegrable_const h).trans_eq (by simp [sub_zero, smul_eq_mul])
  exact ⟨hdiff, hbd2, hbd1, hint _ (locallyBoundedMeasurable_ouBrownianPath ωπ) hbd2,
    hint _ (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ) hbd1⟩
private lemma exp_sub_one_add_le_of_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.exp δ - 1 + δ ≤ (Real.exp 1 + 1) * δ := by
  have h := abs_exp_sub_one_le δ
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ0.le)), abs_of_pos hδ0] at h
  linarith [h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ1) hδ0.le)]

/-- Lemma 3.4 (`\label{lem:3-3.4}`): $\sup_{t \in [0, T]} \|u^\alpha(t, \omega_{\ell^\alpha}, x)
- u(t, \omega, x)\|_\sigma \to 0$ in probability as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_sup_mildSolLevy_sub_mildSolBrownian
    {A : DiscretePositiveOperator H} {σ L T : ℝ} {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) (hT : 0 < T) (x : FractionalPowerSpace A σ) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ sSup ((fun t : ℝ ↦ ‖mildSolLevy A σ F α (Real.toNNReal t) ωπ x -
        mildSolBrownian A σ F (Real.toNNReal t) ωπ x‖) '' Set.Icc 0 T))
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  refine tendstoInMeasure_of_ouDiffSup hT fun ε hε B ↦ ?_
  let K := pathMildSolPerturbConst σ L T ‖x‖ (T * ((B : ℝ) + 1)) (T * (B : ℝ))
  let M := max K 1 * (Real.exp 1 + 1); have hM_pos : 0 < M := by positivity
  let δ := min 1 (ε / (2 * M)); have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun α hα1 hα2 ωπ hL hBm hB hsup ↦ ?_⟩
  have hS_nn : 0 ≤ sSup ((fun t : ℝ ↦ ‖mildSolLevy A σ F α (Real.toNNReal t) ωπ x -
      mildSolBrownian A σ F (Real.toNNReal t) ωπ x‖) '' Set.Icc 0 T) := (norm_nonneg _).trans
    (le_csSup (isCompact_Icc.image_of_continuousOn (((continuousOn_mildSolLevy hF hα1 hα2 ωπ x).sub
      (continuousOn_mildSolBrownian hF ωπ x)).mono Set.Icc_subset_Ici_self).norm).bddAbove
      ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  obtain ⟨hz_diff, _, _, hZ₂, hZ₁⟩ :=
    ouPath_bounds_of_ouDiffSup hα1 hα2 hT (min_le_left _ _) hL hBm hB hsup
  rw [Real.norm_of_nonneg hS_nn]; refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine csSup_le (Nonempty.image _ ⟨0, ⟨le_rfl, hT.le⟩⟩) fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ?_
  dsimp only; rw [mildSolLevy_def, mildSolBrownian_def, Real.coe_toNNReal t ht.1]
  have hconst := pathMildSolPerturbConst_mono hF.σ_lt_one hF.L_pos.le hT.le
    (norm_nonneg x) le_rfl hZ₁ hZ₂
  have he1 := add_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ_pos.le)) hδ_pos.le
  calc ‖pathMildSol A σ F (ouLevyPath α ωπ) x t - pathMildSol A σ F (ouBrownianPath ωπ) x t‖
      ≤ K * (Real.exp δ - 1 + δ) := (norm_pathMildSol_sub_path_le hF
        (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ)
        (locallyBoundedMeasurable_ouBrownianPath ωπ) x hδ_pos.le hz_diff t ht).trans
          (mul_le_mul_of_nonneg_right hconst he1)
    _ ≤ max K 1 * ((Real.exp 1 + 1) * δ) := mul_le_mul (le_max_left _ _)
        (exp_sub_one_add_le_of_le_one hδ_pos (min_le_left _ _)) he1 (by positivity)
    _ ≤ M * (ε / (2 * M)) := by rw [← mul_assoc]; gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp

end Lemma33AndLemma34

/-! ### 4. Theorem 3.1 (`\label{th:3-3.1}`): Convergence of Original SDE Solutions -/

section Theorem31

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isCadlag_exp_smul_mildSol {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hzc : IsCadlag z) (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) T ↦ Real.exp (z t.1) • pathMildSol A σ F z x t.1) :=
  (({ isRightContinuous a := Tendsto.comp (hzc.isRightContinuous a.1)
        (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin fun _ hs ↦ hs)
      tendsto_nhdsLT a := let ⟨l, hl⟩ := hzc.tendsto_nhdsLT a.1
        ⟨l, hl.comp (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
          fun _ hs ↦ hs)⟩ } : IsCadlag fun t : Set.Icc (0 : ℝ) T ↦ z t.1).continuous_comp
    Real.continuous_exp).continuous_comp₂ (((isGlobalPathMildSol_def _ _ _ _ _ _).mp
      (isGlobalPathMildSol_pathMildSol hF hz x)).1.comp_continuous continuous_subtype_val
        fun t ↦ t.2.1).isCadlag continuous_smul

/-- Path of `sdeSolLevy` on `[0, T]` as an element of $D([0, T], H^\sigma)$. -/
noncomputable def sdeSolLevyCadlag {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (x : FractionalPowerSpace A σ) : CadlagPathIcc T (FractionalPowerSpace A σ) where
  toFun t := sdeSolLevy A σ F α (Real.toNNReal t.1) ωπ x
  isCadlag := (funext fun t : Set.Icc (0 : ℝ) T ↦ by
    rw [sdeSolLevy_eq hα1 hα2, mildSolLevy_def, Real.coe_toNNReal t.1 t.2.1] :
      (fun t : Set.Icc (0 : ℝ) T ↦ sdeSolLevy A σ F α (Real.toNNReal t.1) ωπ x) =
      fun t ↦ Real.exp (ouLevyPath α ωπ t.1) • pathMildSol A σ F (ouLevyPath α ωπ)
        (Real.exp (-ouLevyPath α ωπ 0) • x) t.1).symm ▸ isCadlag_exp_smul_mildSol hF
      (isCadlag_ouLevyPath hα1 hα2 ωπ) (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ) _
@[simp] lemma sdeSolLevyCadlag_apply {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ)
    (t : Set.Icc (0 : ℝ) T) : (sdeSolLevyCadlag hF T hα1 hα2 ωπ x).toFun t =
      sdeSolLevy A σ F α (Real.toNNReal t.1) ωπ x := by rfl

/-- Path of `sdeSolBrownian` on `[0, T]` as an element of $D([0, T], H^\sigma)$. -/
noncomputable def sdeSolBrownianCadlag {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ)
    (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    CadlagPathIcc T (FractionalPowerSpace A σ) where
  toFun t := sdeSolBrownian A σ F (Real.toNNReal t.1) ωπ x
  isCadlag := (funext fun t : Set.Icc (0 : ℝ) T ↦ by
    rw [sdeSolBrownian_eq, mildSolBrownian_def, Real.coe_toNNReal t.1 t.2.1] :
      (fun t : Set.Icc (0 : ℝ) T ↦ sdeSolBrownian A σ F (Real.toNNReal t.1) ωπ x) =
      fun t ↦ Real.exp (ouBrownianPath ωπ t.1) • pathMildSol A σ F (ouBrownianPath ωπ)
        (Real.exp (-ouBrownianPath ωπ 0) • x) t.1).symm ▸ isCadlag_exp_smul_mildSol hF
      (continuous_ouBrownianPath ωπ).isCadlag (locallyBoundedMeasurable_ouBrownianPath ωπ) _
@[simp] lemma sdeSolBrownianCadlag_apply {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (T : ℝ)
    (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) (t : Set.Icc (0 : ℝ) T) :
    (sdeSolBrownianCadlag hF T ωπ x).toFun t =
      sdeSolBrownian A σ F (Real.toNNReal t.1) ωπ x := by rfl

theorem uniformDistIcc_sdeSol_eq_sSup {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hT : 0 < T)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) (x : FractionalPowerSpace A σ) :
    uniformDistIcc hT (sdeSolLevyCadlag hF T hα1 hα2 ωπ x) (sdeSolBrownianCadlag hF T ωπ x) =
      sSup ((fun t : ℝ ↦ ‖sdeSolLevy A σ F α (Real.toNNReal t) ωπ x -
        sdeSolBrownian A σ F (Real.toNNReal t) ωπ x‖) '' Set.Icc 0 T) := by
  rw [uniformDistIcc_def]; congr 1; ext r; simp only [Set.mem_range, Set.mem_image, Subtype.exists,
    dist_eq_norm, sdeSolLevyCadlag_apply, sdeSolBrownianCadlag_apply]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h⟩⟩

private lemma abs_exp_sub_exp_le {B δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha : |a| ≤ B) (hab : |b - a| ≤ δ) :
    |Real.exp b - Real.exp a| ≤ Real.exp B * Real.exp 1 * δ := by
  rw [show Real.exp b - Real.exp a = Real.exp a * (Real.exp (b - a) - 1) by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one], abs_mul, abs_of_pos (Real.exp_pos a)]
  exact (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self a).trans ha)) ((abs_exp_sub_one_le _).trans
    (mul_le_mul hab (Real.exp_le_exp.mpr (hab.trans hδ1)) (Real.exp_nonneg _) hδ0))
    (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
private lemma norm_smul_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (u₁ u₁₂ u₂ : E) :
    ‖a • u₁ - b • u₂‖ ≤ |a| * ‖u₁ - u₁₂‖ + |a| * ‖u₁₂ - u₂‖ + |a - b| * ‖u₂‖ := by
  rw [show a • u₁ - b • u₂ = a • (u₁ - u₁₂) + a • (u₁₂ - u₂) + (a - b) • u₂ by
    simp only [smul_sub, sub_smul]; abel]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, le_rfl]

/-- Theorem 3.1 (`\label{th:3-3.1}`, uniform metric): $d_U(v^\alpha(\cdot, \omega_{\ell^\alpha},
x), v(\cdot, \omega, x)) \to 0$ in probability on $[0, T]$ as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_uniformDistIcc_sdeSol {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hT : 0 < T) (x : FractionalPowerSpace A σ) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then
        uniformDistIcc hT (sdeSolLevyCadlag hF T hα.1 hα.2 ωπ x)
          (sdeSolBrownianCadlag hF T ωπ x) else 0)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  refine tendstoInMeasure_of_ouDiffSup hT fun ε hε B ↦ ?_
  let xB := Real.exp (B : ℝ) * ‖x‖; let Z₁ := T * ((B : ℝ) + 1); let Z₂ := T * (B : ℝ)
  let G₁ := pathMildSolGrowthConst σ L T Z₁; let G₂ := pathMildSolGrowthConst σ L T Z₂
  let P₀ := pathMildSolPerturbConst σ L T xB Z₁ Z₂
  let C := Real.exp ((B : ℝ) + 1) * (G₁ * (xB * Real.exp 1) + P₀ * (Real.exp 1 + 1)) +
    Real.exp (B : ℝ) * Real.exp 1 * (G₂ * xB)
  let K := max C 1; have hK_pos : 0 < K := by positivity
  let δ := min 1 (ε / (2 * K)); have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun α hα1 hα2 ωπ hL hBm hB hsup ↦ ?_⟩
  rw [dite_eq_left ⟨hα1, hα2⟩]
  let z₁ := ouLevyPath α ωπ; let z₂ := ouBrownianPath ωπ
  let loc₁ := locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ
  let loc₂ := locallyBoundedMeasurable_ouBrownianPath ωπ
  let x₁ := Real.exp (-z₁ 0) • x; let x₂ := Real.exp (-z₂ 0) • x
  obtain ⟨hz_diff, hz₂_bd, hz₁_bd, hZ₂, hZ₁⟩ :=
    ouPath_bounds_of_ouDiffSup hα1 hα2 hT (min_le_left _ _) hL hBm hB hsup
  have he1 := add_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ_pos.le)) hδ_pos.le
  have hx₂_norm : ‖x₂‖ ≤ xB := (norm_smul _ x).trans_le (mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs _).trans_le ((abs_of_pos (Real.exp_pos _)).symm ▸ Real.exp_le_exp.mpr
      ((neg_le_abs _).trans (hz₂_bd 0 ⟨le_rfl, hT.le⟩)))) (norm_nonneg _))
  have hx₁₂_norm : ‖x₁ - x₂‖ ≤ xB * Real.exp 1 * δ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (abs_exp_sub_exp_le (B := (B : ℝ)) hδ_pos.le
      (min_le_left _ _) (by rw [abs_neg]; exact hz₂_bd 0 ⟨le_rfl, hT.le⟩) ?_)
      (norm_nonneg _)).trans_eq (by dsimp [xB]; ring)
    rw [show -z₁ 0 - (-z₂ 0) = -(z₁ 0 - z₂ 0) by ring, abs_neg]; exact hz_diff 0 ⟨le_rfl, hT.le⟩
  have hG₁ := pathMildSolGrowthConst_mono hF.σ_lt_one hF.L_pos.le hT.le hZ₁
  have hG₂ := pathMildSolGrowthConst_mono hF.σ_lt_one hF.L_pos.le hT.le hZ₂
  have hP := pathMildSolPerturbConst_mono hF.σ_lt_one hF.L_pos.le hT.le
    (norm_nonneg _) hx₂_norm hZ₁ hZ₂
  have hdist_le : ∀ t : Set.Icc (0 : ℝ) T, dist ((sdeSolLevyCadlag hF T hα1 hα2 ωπ x).toFun t)
      ((sdeSolBrownianCadlag hF T ωπ x).toFun t) ≤ ε / 2 := fun t ↦ by
    rw [dist_eq_norm, sdeSolLevyCadlag_apply, sdeSolBrownianCadlag_apply, sdeSolLevy_eq hα1 hα2,
      sdeSolBrownian_eq, mildSolLevy_def, mildSolBrownian_def, Real.coe_toNNReal t.1 t.2.1]
    let u₁ := pathMildSol A σ F z₁ x₁ t.1; let u₁₂ := pathMildSol A σ F z₁ x₂ t.1
    let u₂ := pathMildSol A σ F z₂ x₂ t.1
    have h1 := (norm_pathMildSol_sub_x_le hF loc₁ x₁ x₂ t.1 t.2).trans (mul_le_mul hG₁
      hx₁₂_norm (norm_nonneg _) (pathMildSolGrowthConst_nonneg hF.σ_lt_one hF.L_pos.le hT.le))
    have h2 := (norm_pathMildSol_sub_path_le hF loc₁ loc₂ x₂ hδ_pos.le hz_diff t.1 t.2).trans
      (mul_le_mul hP (exp_sub_one_add_le_of_le_one hδ_pos (min_le_left _ _)) he1
        (pathMildSolPerturbConst_nonneg hF.σ_lt_one hF.L_pos.le hT.le (by positivity)))
    have h3 := (norm_pathMildSol_le hF loc₂ x₂ t.1 t.2).trans (mul_le_mul hG₂ hx₂_norm
      (norm_nonneg _) (pathMildSolGrowthConst_nonneg hF.σ_lt_one hF.L_pos.le hT.le))
    have hz₁_exp : |Real.exp (z₁ t.1)| ≤ Real.exp ((B : ℝ) + 1) := (abs_of_pos
      (Real.exp_pos _)).symm ▸ Real.exp_le_exp.mpr ((le_abs_self _).trans (hz₁_bd t.1 t.2))
    have hexp_d := abs_exp_sub_exp_le hδ_pos.le (min_le_left _ _) (hz₂_bd t.1 t.2) (hz_diff t.1 t.2)
    calc ‖Real.exp (z₁ t.1) • u₁ - Real.exp (z₂ t.1) • u₂‖
        ≤ C * δ := (norm_smul_sub_smul_le _ _ u₁ u₁₂ u₂).trans ((add_le_add (add_le_add
          (mul_le_mul hz₁_exp h1 (norm_nonneg _) (Real.exp_nonneg _)) (mul_le_mul hz₁_exp h2
            (norm_nonneg _) (Real.exp_nonneg _))) (mul_le_mul hexp_d h3 (norm_nonneg _)
          (by positivity))).trans_eq (by dsimp [C]; ring))
      _ ≤ K * (ε / (2 * K)) := mul_le_mul (le_max_left _ _) (min_le_right _ _) hδ_pos.le hK_pos.le
      _ = ε / 2 := by field_simp
  rw [Real.norm_of_nonneg (uniformDistIcc_nonneg hT _ _), uniformDistIcc_def]
  exact lt_of_le_of_lt (csSup_le ⟨_, ⟨⟨0, left_mem_Icc.mpr hT.le⟩, rfl⟩⟩
    (by rintro _ ⟨t, rfl⟩; exact hdist_le t)) (half_lt_self hε)

private lemma tendstoInMeasure_mono_of_Ioo {f g : ℝ → LevySampleSpace → ℝ}
    (hbound : ∀ α ∈ Set.Ioo (1 : ℝ) 2, ∀ ωπ, ‖f α ωπ‖ ≤ ‖g α ωπ‖)
    (hg : TendstoInMeasure levyProbMeasure g (𝓝[<] 2) (0 : LevySampleSpace → ℝ)) :
    TendstoInMeasure levyProbMeasure f (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with α hα
  exact measure_mono fun ωπ hω ↦ by
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢; exact hω.trans (hbound α hα ωπ)

/-- Theorem 3.1 (`\label{th:3-3.1}`, pathwise supremum):
$\sup_{t \in [0, T]} \|v^\alpha(t, \omega_{\ell^\alpha}, x) - v(t, \omega, x)\|_\sigma \to 0$
in probability as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_sup_sdeSolLevy_sub_sdeSolBrownian
    {A : DiscretePositiveOperator H} {σ L T : ℝ} {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) (hT : 0 < T) (x : FractionalPowerSpace A σ) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ sSup ((fun t : ℝ ↦ ‖sdeSolLevy A σ F α (Real.toNNReal t) ωπ x -
        sdeSolBrownian A σ F (Real.toNNReal t) ωπ x‖) '' Set.Icc 0 T))
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  refine tendstoInMeasure_mono_of_Ioo (fun α hα ωπ ↦ ?_)
    (tendstoInMeasure_uniformDistIcc_sdeSol hF hT x)
  rw [dite_eq_left (And.intro hα.1 hα.2), uniformDistIcc_sdeSol_eq_sSup hF hT hα.1 hα.2 ωπ x]

/-- Theorem 3.1 (`\label{th:3-3.1}`, Skorokhod $J_1$ metric):
$d_{J_1}(v^\alpha(\cdot, \omega_{\ell^\alpha}, x), v(\cdot, \omega, x)) \to 0$ in probability on
$[0, T]$ as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_skorokhodJ1DistIcc_sdeSol
    {A : DiscretePositiveOperator H} {σ L T : ℝ} {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) (hT : 0 < T) (x : FractionalPowerSpace A σ) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then skorokhodJ1DistIcc hT
        (sdeSolLevyCadlag hF T hα.1 hα.2 ωπ x) (sdeSolBrownianCadlag hF T ωπ x) else 0)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  refine tendstoInMeasure_mono_of_Ioo (fun α hα ωπ ↦ ?_)
    (tendstoInMeasure_uniformDistIcc_sdeSol hF hT x)
  simp only [dite_eq_left (And.intro hα.1 hα.2),
    Real.norm_of_nonneg (skorokhodJ1DistIcc_nonneg hT _ _),
    Real.norm_of_nonneg (uniformDistIcc_nonneg hT _ _)]
  exact skorokhodJ1DistIcc_le_uniformDistIcc hT _ _

end Theorem31

end Papers.arxiv_2511_18461
