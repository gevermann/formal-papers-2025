module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetsuya Hattori, "Choquet integration with
   submodular function on measurable space with sigma-algebra generating chain",
   arXiv:2509.11033, https://arxiv.org/abs/2509.11033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11033.Representation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Law-Invariant Uniform Submodular Capacities and Choquet Integrals

This module formalizes the first half of Section 4 of Tetsuya Hattori, *Choquet integration with
submodular function on measurable space with sigma-algebra generating chain* (`arXiv:2509.11033`):

- **Proposition 4.1** (`\prpa{uniformsubmodularfcn}`): submodularity of `A ↦ min c (ν.real A)`
  (`min_measureReal_submodular`, `isSubmodularCapacity_min_measureReal`).
- Radon-Nikodym density `rnDerivReal`, distribution functions `distFunc` and `rnDistFunc`,
  layercake identities `(Fubininonsigmafinite)` and `(Fubininonsigmafiniteindefinite2)`, and
  the `ν`-uniform submodular capacity `uniformCapacity` (`v_μ`, Eq. `(fcnintgl2submodular)`).
- **Theorem 4.2** (`\thma{uniformsubmodularfcn}`): continuity and submodularity of
  `uniformCapacity` (`uniformCapacity_properties`), exact evaluation on Radon-Nikodym
  superlevel sets (`uniformCapacity_superlevel_rnDeriv`), and Delbaen-Kusuoka-type upper bound
  (`uniformCapacity_choquetIntegral_ge_sSup`, `uniformCapacity_ge_sSup`).
- **Theorem 4.3** (`\thma{comonotoneChoquetExprep}`): comonotonicity `AreComonotone` and equality
  attainment (`comonotone_choquetIntegral_eq`).
- **Lemma 4.5** (`\lema{uniformsubmodularfcn}`), **Proposition 4.4**
  (`\prpa{uniformsubmodularfcn3}`), and **Proposition 4.6** (`\prpa{FubiniChoquetintegration}`):
  right-continuous inverse `rightContInv` (`F⁻¹`), rectangle-area identities
  (`rightContInv_integral_add_eq`, `rightContInv_integral_sub_eq`), quantile representation of
  `uniformCapacity` (`uniformCapacity_eq_integral_rightContInv`), and Fubini quantile product
  formula for Choquet integrals (`uniformCapacity_choquetIntegral_eq_integral_mul`).

## Source correspondence

- `cmod24TMJt.tex`
  (Section 4, lines 1523–2165, `arXiv:2509.11033v1`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_11033

section UniformSubmodularBasic

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Proposition 4.1 (`\prpa{uniformsubmodularfcn}`) -/

/-- **Proposition 4.1** (`\prpa{uniformsubmodularfcn}`): for any finite measure `ν` and real
constant `c`, the function `A ↦ min c (ν.real A)` satisfies the submodular inequality. -/
theorem min_measureReal_submodular (ν : Measure Ω) [IsFiniteMeasure ν] (c : ℝ) :
    ∀ ⦃A B : Set Ω⦄, MeasurableSet B →
      min c (ν.real (A ∪ B)) + min c (ν.real (A ∩ B)) ≤
        min c (ν.real A) + min c (ν.real B) := by
  intro A B hB
  have hA_le : ν.real A ≤ ν.real (A ∪ B) := measureReal_mono Set.subset_union_left
  have hB_le : ν.real B ≤ ν.real (A ∪ B) := measureReal_mono Set.subset_union_right
  have hI_leA : ν.real (A ∩ B) ≤ ν.real A := measureReal_mono Set.inter_subset_left
  have hI_leB : ν.real (A ∩ B) ≤ ν.real B := measureReal_mono Set.inter_subset_right
  have hadd : ν.real (A ∪ B) + ν.real (A ∩ B) = ν.real A + ν.real B :=
    measureReal_union_add_inter hB
  simp only [min_def]
  split_ifs <;> linarith

/-- When `0 ≤ c`, `A ↦ min c (ν.real A)` is a submodular capacity. -/
theorem isSubmodularCapacity_min_measureReal (ν : Measure Ω) [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) : IsSubmodularCapacity (fun A ↦ min c (ν.real A)) :=
  ⟨⟨by simp [hc], fun _ _ _ _ hAB ↦ min_le_min_left c (measureReal_mono hAB)⟩,
    fun _ _ _ hB ↦ min_measureReal_submodular ν c hB⟩

/-! ### Radon-Nikodym Density and Distribution Functions -/

/-- Real-valued Radon-Nikodym derivative `(μ.rnDeriv ν ω).toReal`. -/
noncomputable def rnDerivReal (μ ν : Measure Ω) (ω : Ω) : ℝ :=
  (μ.rnDeriv ν ω).toReal

/-- Pointwise evaluation of `rnDerivReal`. -/
@[simp]
theorem rnDerivReal_apply (μ ν : Measure Ω) (ω : Ω) :
    rnDerivReal μ ν ω = (μ.rnDeriv ν ω).toReal := by
  rfl

/-- Measurability of `rnDerivReal μ ν`. -/
theorem measurable_rnDerivReal (μ ν : Measure Ω) : Measurable (rnDerivReal μ ν) :=
  (Measure.measurable_rnDeriv μ ν).ennreal_toReal

/-- Nonnegativity of `rnDerivReal μ ν`. -/
theorem rnDerivReal_nonneg (μ ν : Measure Ω) (ω : Ω) : 0 ≤ rnDerivReal μ ν ω :=
  ENNReal.toReal_nonneg

/-- `rnDerivReal μ ν` is `ν`-integrable whenever `μ` is finite. -/
theorem integrable_rnDerivReal (μ ν : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (rnDerivReal μ ν) ν :=
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ Set.univ))

/-- Set integral of `rnDerivReal μ ν` with respect to `ν` equals `μ.real A` when `μ ≪ ν`. -/
theorem setIntegral_rnDerivReal {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (A : Set Ω) :
    ∫ ω in A, rnDerivReal μ ν ω ∂ν = μ.real A :=
  Measure.setIntegral_toReal_rnDeriv hμν A

/-- Integral of `rnDerivReal μ ν` with respect to `ν` equals `μ.real Set.univ` when `μ ≪ ν`. -/
theorem integral_rnDerivReal {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    ∫ ω, rnDerivReal μ ν ω ∂ν = μ.real Set.univ :=
  Measure.integral_toReal_rnDeriv hμν

/-- Distribution function `y ↦ ν.real {ω | f ω ≤ y}` of `f : Ω → ℝ` under `ν`. -/
noncomputable def distFunc (ν : Measure Ω) (f : Ω → ℝ) (y : ℝ) : ℝ :=
  ν.real {ω | f ω ≤ y}

/-- Pointwise evaluation of `distFunc`. -/
@[simp]
theorem distFunc_apply (ν : Measure Ω) (f : Ω → ℝ) (y : ℝ) :
    distFunc ν f y = ν.real {ω | f ω ≤ y} := by
  rfl

/-- Nonnegativity of `distFunc`. -/
theorem distFunc_nonneg (ν : Measure Ω) (f : Ω → ℝ) (y : ℝ) : 0 ≤ distFunc ν f y :=
  measureReal_nonneg

/-- Upper bound `distFunc ν f y ≤ ν.real Set.univ`. -/
theorem distFunc_le_univ (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → ℝ) (y : ℝ) :
    distFunc ν f y ≤ ν.real Set.univ :=
  measureReal_mono (Set.subset_univ _)

/-- Monotonicity of `distFunc ν f`. -/
theorem monotone_distFunc (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → ℝ) :
    Monotone (distFunc ν f) :=
  fun _ _ hyz ↦ measureReal_mono fun _ hω ↦ le_trans hω hyz

/-- Right-continuity of `distFunc ν f` for measurable `f`. -/
theorem tendsto_distFunc_nhdsGT (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (y : ℝ) :
    Tendsto (distFunc ν f) (𝓝[>] y) (𝓝 (distFunc ν f y)) := by
  let A : ℕ → Set Ω := fun n ↦ {ω | f ω ≤ y + 1 / ((n : ℝ) + 1)}
  have hA_anti : Antitone A := fun i j hij ω hω ↦
    le_trans hω (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) y)
  have hA_inter : (⋂ n, A n) = {ω | f ω ≤ y} := by
    ext ω; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun h n ↦ h.trans (le_add_of_nonneg_right (by positivity))⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n).trans (add_le_add_right hn.le y)
  have htend_seq : Tendsto (fun n ↦ ν.real (A n)) atTop (𝓝 (distFunc ν f y)) := by
    have h2 := (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp
      (tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_le hf measurable_const).nullMeasurableSet)
        hA_anti ⟨0, measure_ne_top ν (A 0)⟩)
    rwa [hA_inter] at h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend_seq ε hε
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr
    ⟨y + 1 / ((n : ℝ) + 1), lt_add_of_pos_right y (by positivity), fun z hz ↦ ?_⟩
  have hmono_lo : distFunc ν f y ≤ distFunc ν f z := monotone_distFunc ν f hz.1.le
  have hmono_hi : distFunc ν f z ≤ distFunc ν f (y + 1 / ((n : ℝ) + 1)) :=
    monotone_distFunc ν f hz.2.le
  have hn' := hn n le_rfl
  dsimp only [A, Set.mem_ofPred_eq] at hn' ⊢
  rw [← distFunc_apply, Real.dist_eq, abs_lt] at hn'
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Right-continuity of `distFunc ν f` within `Set.Ici y`. -/
theorem continuousWithinAt_distFunc_Ici (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (y : ℝ) :
    ContinuousWithinAt (distFunc ν f) (Set.Ici y) y := by
  have heq : Set.Ici y = insert y (Set.Ioi y) := by ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [ContinuousWithinAt, heq, nhdsWithin_insert]
  exact Tendsto.sup (tendsto_pure_nhds (distFunc ν f) y) (tendsto_distFunc_nhdsGT ν hf y)

/-- Limit of `distFunc ν f` at `+∞` equals `ν.real Set.univ`. -/
theorem tendsto_distFunc_atTop (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → ℝ) :
    Tendsto (distFunc ν f) atTop (𝓝 (ν.real Set.univ)) := by
  let A : ℕ → Set Ω := fun n ↦ {ω | f ω ≤ (n : ℝ)}
  have hA_mono : Monotone A := fun i j hij ω hω ↦
    le_trans (show f ω ≤ (i : ℝ) from hω) (by exact_mod_cast hij)
  have hA_union : (⋃ n, A n) = Set.univ := by
    ext ω; simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge (f ω)
  have htend_seq : Tendsto (fun n ↦ ν.real (A n)) atTop (𝓝 (ν.real Set.univ)) := by
    have h2 := (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := ν) hA_mono)
    rwa [hA_union] at h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_seq ε hε
  refine ⟨(N : ℝ), fun z hz ↦ ?_⟩
  have hmono_lo : distFunc ν f N ≤ distFunc ν f z := monotone_distFunc ν f hz
  have hmono_hi : distFunc ν f z ≤ ν.real Set.univ := distFunc_le_univ ν f z
  have hN' := hN N le_rfl
  dsimp only [A] at hN'
  rw [← distFunc_apply, Real.dist_eq, abs_lt] at hN'
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Complement identity `ν.real {ω | y < f ω} = ν.real Set.univ - distFunc ν f y`. -/
theorem measureReal_lt_eq_univ_sub_distFunc (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (y : ℝ) :
    ν.real {ω | y < f ω} = ν.real Set.univ - distFunc ν f y := by
  have hcompl : {ω | y < f ω} = {ω | f ω ≤ y}ᶜ := by ext ω; simp
  rw [hcompl, measureReal_compl (measurableSet_le hf measurable_const), distFunc_apply]

/-- Distribution function `F_μ` of the Radon-Nikodym derivative `rnDerivReal μ ν`
(Eq. `(distributionfcn)`). -/
noncomputable def rnDistFunc (μ ν : Measure Ω) (y : ℝ) : ℝ :=
  distFunc ν (rnDerivReal μ ν) y

/-- Pointwise evaluation of `rnDistFunc`. -/
@[simp]
theorem rnDistFunc_apply (μ ν : Measure Ω) (y : ℝ) :
    rnDistFunc μ ν y = distFunc ν (rnDerivReal μ ν) y := by
  rfl

/-- Superlevel measure complement identity for `rnDerivReal μ ν`. -/
theorem measureReal_rnDerivReal_gt_eq (μ ν : Measure Ω) [IsFiniteMeasure ν] (y : ℝ) :
    ν.real {ω | y < rnDerivReal μ ν ω} = ν.real Set.univ - rnDistFunc μ ν y :=
  measureReal_lt_eq_univ_sub_distFunc ν (measurable_rnDerivReal μ ν) y

/-! ### Layercake and Choquet Helpers -/

/-- For a monotone capacity `v` and nonnegative measurable `f`, `choquetIntegral v f` equals
the set integral over `Ioi 0` of strict superlevel capacities `v {ω | z < f ω}`. -/
theorem choquetIntegral_eq_setIntegral_Ioi_of_nonneg {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) :
    choquetIntegral v f = ∫ z in Set.Ioi (0 : ℝ), v {ω | z < f ω} := by
  rw [choquetIntegral_eq_integral_of_nonneg hf0]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  let g : ℝ → ℝ := fun z ↦ v {ω | z ≤ f ω}
  have hg_anti : Antitone g := fun z₁ z₂ hle ↦
    hv.mono (measurableSet_le measurable_const hf) (measurableSet_le measurable_const hf)
      fun _ hω ↦ le_trans hle hω
  have hae : ∀ᵐ z ∂volume, ContinuousAt g z := by
    rw [ae_iff]; simpa only [not_not] using hg_anti.countable_not_continuousAt.measure_zero volume
  filter_upwards [hae] with z hz _
  have hle_right : v {ω | z < f ω} ≤ g z :=
    hv.mono (measurableSet_lt measurable_const hf) (measurableSet_le measurable_const hf)
      fun _ hω ↦ by dsimp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
  have htend_seq : Tendsto (fun n : ℕ ↦ g (z + 1 / ((n : ℝ) + 1))) atTop (𝓝 (g z)) :=
    hz.tendsto.comp <| by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using tendsto_const_nhds.add h0
  have hge : g z ≤ v {ω | z < f ω} :=
    le_of_tendsto htend_seq (Eventually.of_forall fun n ↦
      hv.mono (measurableSet_le measurable_const hf) (measurableSet_lt measurable_const hf)
        fun _ hω ↦ lt_of_lt_of_le (lt_add_of_pos_right z (by positivity)) hω)
  exact le_antisymm hge hle_right

/-- For finite `ν` and integrable nonnegative `f`, `z ↦ ν.real {ω | z < f ω}` is integrable on
`Set.Ioi a` for every `a ≥ 0`. -/
theorem integrableOn_Ioi_measureReal_gt {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f ν) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun z : ℝ ↦ ν.real {ω | z < f ω}) (Set.Ioi a) volume := by
  have hlt : ∫⁻ z in Set.Ioi (0 : ℝ), ν {ω | z < f ω} < ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hf0) hf.aemeasurable]
    exact Integrable.lintegral_lt_top hf_int
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ ν.real {ω | z < f ω})
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Measurable.ennreal_toReal (Antitone.measurable fun _ _ hle ↦
      measure_mono fun _ hω ↦ lt_of_le_of_lt hle hω)).aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun z : ℝ ↦ ν.real {ω | z < f ω})
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
      rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]]
    exact hlt
  exact IntegrableOn.mono_set ⟨hmeas, hfin⟩ (Set.Ioi_subset_Ioi ha)

/-- Basic layercake identity `(Fubininonsigmafinite)` for a measure `ν` and nonnegative integrable
`f`. -/
theorem integral_eq_setIntegral_Ioi_measureReal_gt {ν : Measure Ω}
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f ν) :
    ∫ z in Set.Ioi (0 : ℝ), ν.real {ω | z < f ω} = ∫ ω, f ω ∂ν :=
  (hf_int.integral_eq_integral_meas_lt (Eventually.of_forall hf0)).symm

/-- Tail layercake identity `(Fubininonsigmafiniteindefinite2)` for a finite measure `ν`,
nonnegative integrable `f`, and `a ≥ 0`. -/
theorem setIntegral_Ioi_measureReal_gt {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f ν) {a : ℝ} (ha : 0 ≤ a) :
    ∫ z in Set.Ioi a, ν.real {ω | z < f ω} =
      (∫ ω in {ω | a < f ω}, f ω ∂ν) - a * ν.real {ω | a < f ω} := by
  let g : Ω → ℝ := fun ω ↦ max (f ω) a
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ le_trans (hf0 ω) (le_max_left _ _)
  have hg_int : Integrable g ν := hf_int.sup (integrable_const a)
  have hlayer := integral_eq_setIntegral_Ioi_measureReal_gt hg0 hg_int
  have hg_int0 : IntegrableOn (fun z : ℝ ↦ ν.real {ω | z < g ω}) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_measureReal_gt (hf.max measurable_const) hg0 hg_int le_rfl
  rw [(Set.Ioc_union_Ioi_eq_Ioi ha).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_int0.mono_set Set.Ioc_subset_Ioi_self) (hg_int0.mono_set (Set.Ioi_subset_Ioi ha))]
    at hlayer
  have hIoc : ∫ z in Set.Ioc 0 a, ν.real {ω | z < g ω} = a * ν.real Set.univ := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have heq : EqOn (fun z : ℝ ↦ ν.real {ω | z < g ω}) (fun _ ↦ ν.real Set.univ) (Set.Ioo 0 a) :=
      fun z hz ↦ by
        have hset : {ω | z < g ω} = Set.univ := by
          ext ω; simp [g, lt_of_lt_of_le hz.2 (le_max_right _ _)]
        simp [hset]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le ha, sub_zero]
  have hIoi : ∫ z in Set.Ioi a, ν.real {ω | z < g ω} =
      ∫ z in Set.Ioi a, ν.real {ω | z < f ω} :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      have hset : {ω | z < g ω} = {ω | z < f ω} := by
        ext ω; simp only [g, Set.mem_ofPred_eq, lt_max_iff]
        exact ⟨fun h ↦ h.elim id fun hza ↦ absurd (Set.mem_Ioi.mp hz) (not_lt.mpr hza.le), Or.inl⟩
      simp [hset]
  let S : Set Ω := {ω | a < f ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf
  have hsplit_dom := integral_add_compl hS_meas hg_int
  have hS_int : ∫ ω in S, g ω ∂ν = ∫ ω in S, f ω ∂ν :=
    setIntegral_congr_fun hS_meas fun ω hω ↦ max_eq_left (le_of_lt hω)
  have hSc_int : ∫ ω in Sᶜ, g ω ∂ν = a * ν.real Sᶜ := by
    have heq : EqOn g (fun _ ↦ a) Sᶜ := fun ω hω ↦
      max_eq_right (not_lt.mp (show ¬ a < f ω from hω))
    rw [setIntegral_congr_fun hS_meas.compl heq, setIntegral_const, smul_eq_mul, mul_comm]
  rw [hIoc, hIoi] at hlayer
  rw [← hsplit_dom, hS_int, hSc_int, measureReal_compl hS_meas] at hlayer
  linarith

/-- Integrability of `z ↦ ν.real Set.univ - rnDistFunc μ ν z` on `Set.Ioi a` for `a ≥ 0`. -/
theorem integrableOn_Ioi_univ_sub_rnDistFunc (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun z : ℝ ↦ ν.real Set.univ - rnDistFunc μ ν z) (Set.Ioi a) volume := by
  have h := integrableOn_Ioi_measureReal_gt (measurable_rnDerivReal μ ν)
    (rnDerivReal_nonneg μ ν) (integrable_rnDerivReal μ ν) ha
  refine h.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [measureReal_rnDerivReal_gt_eq μ ν z]

/-- Tail integral formula for `ν.real Set.univ - rnDistFunc μ ν z` when `μ ≪ ν` and `y ≥ 0`. -/
theorem setIntegral_Ioi_univ_sub_rnDistFunc {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) {y : ℝ} (hy : 0 ≤ y) :
    ∫ z in Set.Ioi y, (ν.real Set.univ - rnDistFunc μ ν z) =
      μ.real {ω | y < rnDerivReal μ ν ω} - y * (ν.real Set.univ - rnDistFunc μ ν y) := by
  have heq : ∀ z : ℝ, ν.real Set.univ - rnDistFunc μ ν z = ν.real {ω | z < rnDerivReal μ ν ω} :=
    fun z ↦ (measureReal_rnDerivReal_gt_eq μ ν z).symm
  simp_rw [heq]
  rw [setIntegral_Ioi_measureReal_gt (measurable_rnDerivReal μ ν) (rnDerivReal_nonneg μ ν)
      (integrable_rnDerivReal μ ν) hy,
    setIntegral_rnDerivReal hμν {ω | y < rnDerivReal μ ν ω}]

/-! ### Uniform Submodular Capacity and Theorem 4.2 (`\thma{uniformsubmodularfcn}`) -/

/-- The `ν`-uniform submodular capacity `v_μ(A) = ∫ z in (0, ∞), min (ν(Ω) - F_μ(z)) (ν(A))`
(Eq. `(fcnintgl2submodular)`). -/
noncomputable def uniformCapacity (μ ν : Measure Ω) (A : Set Ω) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A)

/-- Pointwise evaluation of `uniformCapacity`. -/
@[simp]
theorem uniformCapacity_apply (μ ν : Measure Ω) (A : Set Ω) :
    uniformCapacity μ ν A =
      ∫ z in Set.Ioi (0 : ℝ), min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A) := by
  rfl

/-- Integrability of the integrand defining `uniformCapacity μ ν A` on `Set.Ioi 0`. -/
theorem integrableOn_uniformCapacity_integrand (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (A : Set Ω) :
    IntegrableOn (fun z : ℝ ↦ min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A))
      (Set.Ioi (0 : ℝ)) volume := by
  have hbound := integrableOn_Ioi_univ_sub_rnDistFunc μ ν le_rfl
  have hanti : Antitone (fun z : ℝ ↦ min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A)) :=
    fun _ _ hle ↦ min_le_min_right _ (sub_le_sub_left (monotone_distFunc ν _ hle) _)
  refine hbound.mono' hanti.measurable.aestronglyMeasurable ?_
  filter_upwards with z
  have h0 : 0 ≤ min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A) :=
    le_min (sub_nonneg.mpr (distFunc_le_univ ν _ z)) measureReal_nonneg
  rw [Real.norm_of_nonneg h0]
  exact min_le_left _ _

/-- `uniformCapacity μ ν` vanishes on `∅`. -/
theorem uniformCapacity_empty (μ ν : Measure Ω) [IsFiniteMeasure ν] :
    uniformCapacity μ ν ∅ = 0 := by
  rw [uniformCapacity_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
  have h0 : 0 ≤ ν.real Set.univ - rnDistFunc μ ν z := sub_nonneg.mpr (distFunc_le_univ ν _ z)
  rw [measureReal_empty, min_eq_right h0]

/-- Monotonicity of `uniformCapacity μ ν`. -/
theorem uniformCapacity_mono (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B : Set Ω} (hAB : A ⊆ B) :
    uniformCapacity μ ν A ≤ uniformCapacity μ ν B := by
  refine setIntegral_mono_on (integrableOn_uniformCapacity_integrand μ ν A)
    (integrableOn_uniformCapacity_integrand μ ν B) measurableSet_Ioi fun z _ ↦ ?_
  exact min_le_min_left _ (measureReal_mono hAB)

/-- Submodularity of `uniformCapacity μ ν`. -/
theorem isSubmodularCapacity_uniformCapacity (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    IsSubmodularCapacity (uniformCapacity μ ν) := by
  refine ⟨⟨uniformCapacity_empty μ ν, fun _ _ _ _ hAB ↦ uniformCapacity_mono μ ν hAB⟩, ?_⟩
  intro A B _ hB
  rw [uniformCapacity_apply, uniformCapacity_apply, uniformCapacity_apply, uniformCapacity_apply]
  have hAU := integrableOn_uniformCapacity_integrand μ ν (A ∪ B)
  have hAI := integrableOn_uniformCapacity_integrand μ ν (A ∩ B)
  have hA := integrableOn_uniformCapacity_integrand μ ν A
  have hB' := integrableOn_uniformCapacity_integrand μ ν B
  rw [← integral_add hAU hAI, ← integral_add hA hB']
  refine setIntegral_mono_on (hAU.add hAI) (hA.add hB') measurableSet_Ioi fun z _ ↦ ?_
  exact min_measureReal_submodular ν (ν.real Set.univ - rnDistFunc μ ν z) hB

private lemma uniformCapacity_tendsto_of_measure_tendsto (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : ℕ → Set Ω} {L : Set Ω}
    (hν_tend : Tendsto (fun n ↦ ν.real (A n)) atTop (𝓝 (ν.real L))) :
    Tendsto (fun n ↦ uniformCapacity μ ν (A n)) atTop (𝓝 (uniformCapacity μ ν L)) := by
  let bound : ℝ → ℝ := fun z ↦ ν.real Set.univ - rnDistFunc μ ν z
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (integrableOn_uniformCapacity_integrand μ ν (A n)).aestronglyMeasurable)
    (integrableOn_Ioi_univ_sub_rnDistFunc μ ν le_rfl) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
    (Eventually.of_forall fun z ↦
      (continuous_const.min continuous_id).continuousAt.tendsto.comp hν_tend)
  have h0 : 0 ≤ ν.real Set.univ - rnDistFunc μ ν z := by
    rw [rnDistFunc_apply]; exact sub_nonneg.mpr (distFunc_le_univ ν _ z)
  rw [Real.norm_of_nonneg (le_min h0 measureReal_nonneg)]
  exact min_le_left _ _

/-- Upper continuity of `uniformCapacity μ ν`. -/
theorem uniformCapacity_isUpperContinuous (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    IsUpperContinuous (uniformCapacity μ ν) := by
  rw [isUpperContinuous_iff]
  intro A _ hA_mono
  exact uniformCapacity_tendsto_of_measure_tendsto μ ν
    ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hA_mono))

/-- Lower continuity of `uniformCapacity μ ν`. -/
theorem uniformCapacity_isLowerContinuous (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    IsLowerContinuous (uniformCapacity μ ν) := by
  rw [isLowerContinuous_iff]
  intro A hA_meas hA_anti
  exact uniformCapacity_tendsto_of_measure_tendsto μ ν
    ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
        ⟨0, measure_ne_top ν (A 0)⟩))

/-- **Theorem 4.2 (i)** (`\thma{uniformsubmodularfcn}`): when `generatingChains Ω` is nonempty,
`uniformCapacity μ ν` is a submodular continuous capacity (without needing `μ ≪ ν`). -/
theorem uniformCapacity_properties (hX : (generatingChains Ω).Nonempty)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsSubmodularCapacity (uniformCapacity μ ν) ∧ IsContinuousCapacity (uniformCapacity μ ν) := by
  have hsub := isSubmodularCapacity_uniformCapacity μ ν
  refine ⟨hsub, (isContinuousCapacity_iff_upper_and_lower_of_submodular hX hsub).mpr ?_⟩
  exact ⟨uniformCapacity_isUpperContinuous μ ν, uniformCapacity_isLowerContinuous μ ν⟩

/-- **Theorem 4.2 (ii)** (`\thma{uniformsubmodularfcn}`, Eq. `(fmuincreasingsaddgencompliment)`):
for `μ ≪ ν` and `y ≥ 0`, `uniformCapacity μ ν` agrees with `μ.real` on
`{ω | y < rnDerivReal μ ν ω}`. -/
theorem uniformCapacity_superlevel_rnDeriv {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) {y : ℝ} (hy : 0 ≤ y) :
    uniformCapacity μ ν {ω | y < rnDerivReal μ ν ω} = μ.real {ω | y < rnDerivReal μ ν ω} := by
  let A : Set Ω := {ω | y < rnDerivReal μ ν ω}
  have hνA : ν.real A = ν.real Set.univ - rnDistFunc μ ν y :=
    measureReal_rnDerivReal_gt_eq μ ν y
  have hint := integrableOn_uniformCapacity_integrand μ ν A
  rw [uniformCapacity_apply, (Set.Ioc_union_Ioi_eq_Ioi hy).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hy))]
  have hIoc : ∫ z in Set.Ioc (0 : ℝ) y, min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A) =
      y * (ν.real Set.univ - rnDistFunc μ ν y) := by
    have heq : EqOn (fun z : ℝ ↦ min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A))
        (fun _ ↦ ν.real Set.univ - rnDistFunc μ ν y) (Set.Ioc 0 y) := fun z hz ↦ by
      dsimp only
      rw [min_eq_right (hνA ▸ sub_le_sub_left (monotone_distFunc ν _ hz.2) _), hνA]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hy, sub_zero]
  have hIoi : ∫ z in Set.Ioi y, min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A) =
      ∫ z in Set.Ioi y, (ν.real Set.univ - rnDistFunc μ ν z) :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
      min_eq_left (hνA ▸ sub_le_sub_left (monotone_distFunc ν _ (Set.mem_Ioi.mp hz).le) _)
  rw [hIoc, hIoi, setIntegral_Ioi_univ_sub_rnDistFunc hμν hy]
  ring

/-- Total mass of `uniformCapacity μ ν` equals `μ.real Set.univ` when `μ ≪ ν`. -/
theorem uniformCapacity_univ {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    uniformCapacity μ ν Set.univ = μ.real Set.univ := by
  have heq : EqOn (fun z : ℝ ↦ min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real Set.univ))
      (fun z : ℝ ↦ ν.real {ω | z < rnDerivReal μ ν ω}) (Set.Ioi 0) := fun z _ ↦ by
    dsimp only
    rw [min_eq_left (sub_le_self _ (by rw [rnDistFunc_apply]; exact distFunc_nonneg ν _ z)),
      ← measureReal_rnDerivReal_gt_eq μ ν z]
  rw [uniformCapacity_apply, setIntegral_congr_fun measurableSet_Ioi heq,
    integral_eq_setIntegral_Ioi_measureReal_gt (rnDerivReal_nonneg μ ν)
      (integrable_rnDerivReal μ ν),
    integral_rnDerivReal hμν]

/-- Helper for Theorem 4.2 (iii): any finite measure `μ' ≪ ν` sharing `rnDistFunc μ ν` on
`[0, ∞)` integrates nonnegative `f` cleanly and is bounded above by the Choquet integral. -/
theorem integral_le_choquetIntegral_uniformCapacity_of_eq_rnDistFunc
    {μ ν μ' : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ']
    (hμ'ν : μ' ≪ ν) (hdist : ∀ y ≥ (0 : ℝ), rnDistFunc μ' ν y = rnDistFunc μ ν y)
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    Integrable f μ' ∧ ∫ ω, f ω ∂μ' ≤ choquetIntegral (uniformCapacity μ ν) f := by
  have hcap_mono := (isSubmodularCapacity_uniformCapacity μ ν).isMonotoneCapacity
  have hofReal_choq : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (uniformCapacity μ ν {ω | z < f ω}) =
      ENNReal.ofReal (choquetIntegral (uniformCapacity μ ν) f) := by
    rw [choquetIntegral_eq_setIntegral_Ioi_of_nonneg hcap_mono hf_meas hf_nn,
      ofReal_integral_eq_lintegral_ofReal (isChoquetIntegrable_iff.mp hf_int).1]
    exact Eventually.of_forall fun z ↦ hcap_mono.nonneg (measurableSet_lt measurable_const hf_meas)
  have h_le_z : ∀ z : ℝ, 0 < z →
      μ' {ω | z < f ω} ≤ ENNReal.ofReal (uniformCapacity μ ν {ω | z < f ω}) := by
    intro z _
    let S : Set Ω := {ω | z < f ω}
    have hae_rn : (fun ω ↦ μ'.rnDeriv ν ω) =ᵐ[ν.restrict S]
        fun ω ↦ ENNReal.ofReal (rnDerivReal μ' ν ω) := by
      filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top μ' ν)] with ω hω
      rw [rnDerivReal_apply, ENNReal.ofReal_toReal hω.ne]
    rw [← Measure.setLIntegral_rnDeriv hμ'ν S, lintegral_congr_ae hae_rn,
      lintegral_eq_lintegral_meas_lt (ν.restrict S) (Eventually.of_forall (rnDerivReal_nonneg μ' ν))
        (measurable_rnDerivReal μ' ν).aemeasurable]
    have h_inner_le : ∫⁻ y in Set.Ioi (0 : ℝ), (ν.restrict S) {ω | y < rnDerivReal μ' ν ω} ≤
        ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (min (ν.real Set.univ - rnDistFunc μ ν y) (ν.real S)) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi ?_
      filter_upwards with y hy
      rw [Measure.restrict_apply (measurableSet_lt measurable_const (measurable_rnDerivReal μ' ν))]
      have h_min_meas : ν ({ω | y < rnDerivReal μ' ν ω} ∩ S) ≤
          min (ν {ω | y < rnDerivReal μ' ν ω}) (ν S) :=
        le_min (measure_mono Set.inter_subset_left) (measure_mono Set.inter_subset_right)
      have h_eq1 : ν {ω | y < rnDerivReal μ' ν ω} =
          ENNReal.ofReal (ν.real Set.univ - rnDistFunc μ ν y) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def,
          measureReal_rnDerivReal_gt_eq μ' ν y, hdist y (Set.mem_Ioi.mp hy).le]
      rw [h_eq1, ← ENNReal.ofReal_toReal (measure_ne_top ν S), ← measureReal_def,
        ← ENNReal.ofReal_min] at h_min_meas
      exact h_min_meas
    refine h_inner_le.trans_eq ?_
    rw [uniformCapacity_apply, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_uniformCapacity_integrand μ ν S)]
    exact Eventually.of_forall fun y ↦ le_min
      (sub_nonneg.mpr (by rw [rnDistFunc_apply]; exact distFunc_le_univ ν _ y)) measureReal_nonneg
  have h_lint_le : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ' ≤
      ENNReal.ofReal (choquetIntegral (uniformCapacity μ ν) f) := by
    rw [lintegral_eq_lintegral_meas_lt μ' (Eventually.of_forall hf_nn) hf_meas.aemeasurable,
      ← hofReal_choq]
    exact setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall h_le_z)
  have hf_int_μ' : Integrable f μ' := ⟨hf_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hf_nn ω)]
    exact h_lint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf_int_μ', ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (choquetIntegral_nonneg hcap_mono hf_meas hf_nn),
    ofReal_integral_eq_lintegral_ofReal hf_int_μ' (Eventually.of_forall hf_nn)]
  exact h_lint_le

/-- **Theorem 4.2 (iii)** (`\thma{uniformsubmodularfcn}`, Eq. `(genDKChoquetsubmodular)`):
upper bound over all `μ' ≪ ν` sharing `rnDistFunc μ ν` on `[0, ∞)`. -/
theorem uniformCapacity_choquetIntegral_ge_sSup (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    sSup {r : ℝ | ∃ μ' : Measure Ω, IsFiniteMeasure μ' ∧ μ' ≪ ν ∧
        (∀ y ≥ (0 : ℝ), rnDistFunc μ' ν y = rnDistFunc μ ν y) ∧ r = ∫ ω, f ω ∂μ'} ≤
      choquetIntegral (uniformCapacity μ ν) f := by
  have hnonneg : 0 ≤ choquetIntegral (uniformCapacity μ ν) f :=
    choquetIntegral_nonneg (isSubmodularCapacity_uniformCapacity μ ν).isMonotoneCapacity
      hf_meas hf_nn
  refine Real.sSup_le ?_ hnonneg
  rintro r ⟨μ', hfin', hμ'ν, hdist, rfl⟩
  exact (integral_le_choquetIntegral_uniformCapacity_of_eq_rnDistFunc hμ'ν hdist
    hf_meas hf_nn hf_int).2

omit [MeasurableSpace Ω] in
/-- For any `f ≥ 0` and set function `v`, the negative-part Choquet integrand vanishes `a.e.`
on `Set.Iic 0`, hence is integrable on `Set.Iic 0`. -/
theorem integrableOn_Iic_choquet_of_nonneg (v : Set Ω → ℝ) {f : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) :
    IntegrableOn (fun z : ℝ ↦ v {ω | z < f ω} - v Set.univ) (Set.Iic (0 : ℝ)) volume := by
  have hae : (fun z : ℝ ↦ v {ω | z < f ω} - v Set.univ) =ᵐ[volume.restrict (Set.Iic (0 : ℝ))]
      (0 : ℝ → ℝ) := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
    filter_upwards [ae_restrict_mem measurableSet_Iio] with z hz
    have hset : {ω | z < f ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le (Set.mem_Iio.mp hz) (hf0 ω)
    simp [hset]
  exact (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun_ae hae.symm

omit [MeasurableSpace Ω] in
private lemma eqOn_indicator_superlevel (v : Set Ω → ℝ) (hv0 : v ∅ = 0) (A : Set Ω) :
    EqOn (fun z : ℝ ↦ v {ω | z < A.indicator (fun _ ↦ (1 : ℝ)) ω})
      ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ v A)) (Set.Ioi 0) := by
  intro z hz
  have hz0 : 0 < z := Set.mem_Ioi.mp hz
  dsimp only
  by_cases hz1 : z < 1
  · have hset : {ω | z < A.indicator (fun _ ↦ (1 : ℝ)) ω} = A := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [hω, hz1]
      · simp [hω, hz0.le]
    rw [hset, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hz0, hz1⟩)]
  · have hset : {ω | z < A.indicator (fun _ ↦ (1 : ℝ)) ω} = ∅ := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω, hz0.le, not_lt.mp hz1]
    have hnot : z ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hz1 h.2
    rw [hset, hv0, Set.indicator_of_notMem hnot]

/-- Indicator `A.indicator 1` of a measurable set is Choquet integrable for any monotone
capacity. -/
theorem isChoquetIntegrable_indicator_one {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    (A : Set Ω) :
    IsChoquetIntegrable v (A.indicator (fun _ ↦ (1 : ℝ))) := by
  let f : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hIoi : IntegrableOn (fun z : ℝ ↦ v {ω | z < f ω}) (Set.Ioi (0 : ℝ)) volume := by
    have hcongr := eqOn_indicator_superlevel v hv.map_empty A
    have hmeas_lt : volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) < ⊤ :=
      lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioo_lt_top
    have hint_ind : IntegrableOn ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ v A))
        (Set.Ioi (0 : ℝ)) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const hmeas_lt.ne
    exact hint_ind.congr_fun hcongr.symm measurableSet_Ioi
  exact isChoquetIntegrable_iff.mpr ⟨hIoi, integrableOn_Iic_choquet_of_nonneg v hf_nn⟩

/-- The Choquet integral of `A.indicator 1` with respect to a monotone capacity `v` equals `v A`. -/
theorem choquetIntegral_indicator_one {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {A : Set Ω} (hA : MeasurableSet A) :
    choquetIntegral v (A.indicator (fun _ ↦ (1 : ℝ))) = v A := by
  let f : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  rw [choquetIntegral_eq_setIntegral_Ioi_of_nonneg hv hf_meas hf_nn]
  have hcongr := eqOn_indicator_superlevel v hv.map_empty A
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
    Set.Ioi_inter_Ioo, max_self, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_mul]

/-- **Theorem 4.2 (iii) (set case)** (`\thma{uniformsubmodularfcn}`, Eq. `(DelbaenKusuokabd)`):
for any measurable set `A`, `uniformCapacity μ ν A` dominates `μ'.real A` over all `μ' ≪ ν`
sharing `rnDistFunc μ ν` on `[0, ∞)`. -/
theorem uniformCapacity_ge_sSup (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) :
    sSup {r : ℝ | ∃ μ' : Measure Ω, IsFiniteMeasure μ' ∧ μ' ≪ ν ∧
        (∀ y ≥ (0 : ℝ), rnDistFunc μ' ν y = rnDistFunc μ ν y) ∧ r = μ'.real A} ≤
      uniformCapacity μ ν A := by
  have hcap_mono := (isSubmodularCapacity_uniformCapacity μ ν).isMonotoneCapacity
  have hchoq := uniformCapacity_choquetIntegral_ge_sSup μ ν (measurable_const.indicator hA)
    (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (isChoquetIntegrable_indicator_one hcap_mono A)
  rw [choquetIntegral_indicator_one hcap_mono hA] at hchoq
  have heq : {r : ℝ | ∃ μ' : Measure Ω, IsFiniteMeasure μ' ∧ μ' ≪ ν ∧
      (∀ y ≥ (0 : ℝ), rnDistFunc μ' ν y = rnDistFunc μ ν y) ∧ r = μ'.real A} =
      {r : ℝ | ∃ μ' : Measure Ω, IsFiniteMeasure μ' ∧ μ' ≪ ν ∧
      (∀ y ≥ (0 : ℝ), rnDistFunc μ' ν y = rnDistFunc μ ν y) ∧
        r = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ'} := by
    ext r
    refine exists_congr fun μ' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rwa [heq]

end UniformSubmodularBasic

/-! ### Comonotonicity and Theorem 4.3 (`\thma{comonotoneChoquetExprep}`) -/

section ComonotonicPure

variable {Ω : Type*}

/-- Two real-valued functions `f, g : Ω → ℝ` are *comonotone* if the union of their sublevel
collections is a chain under `⊆`. -/
def AreComonotone (f g : Ω → ℝ) : Prop :=
  ∀ y z : ℝ, {ω | f ω ≤ z} ⊆ {ω | g ω ≤ y} ∨ {ω | g ω ≤ y} ⊆ {ω | f ω ≤ z}

/-- Logical characterization of `AreComonotone`. -/
@[simp]
theorem areComonotone_iff {f g : Ω → ℝ} :
    AreComonotone f g ↔
      ∀ y z : ℝ, {ω | f ω ≤ z} ⊆ {ω | g ω ≤ y} ∨ {ω | g ω ≤ y} ⊆ {ω | f ω ≤ z} := by
  rfl

/-- Comonotone functions have comparable strict superlevel sets. -/
theorem AreComonotone.gt_comparable {f g : Ω → ℝ} (h : AreComonotone f g) (y z : ℝ) :
    {ω | z < f ω} ⊆ {ω | y < g ω} ∨ {ω | y < g ω} ⊆ {ω | z < f ω} := by
  rcases h y z with hfg | hgf
  · right; intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_not_ge fun h' ↦ not_lt_of_ge (hfg h') hω
  · left; intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_not_ge fun h' ↦ not_lt_of_ge (hgf h') hω

end ComonotonicPure

section ComonotonicMeas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Chain `ℐ_μ = {∅, Ω} ∪ { {ω | y < rnDerivReal μ ν ω} | y ≥ 0 }` (Eq. `(mugeneratedsadd)`). -/
def rnChain (μ ν : Measure Ω) : Set (Set Ω) :=
  {∅, Set.univ} ∪ {s | ∃ y ≥ (0 : ℝ), s = {ω | y < rnDerivReal μ ν ω}}

/-- `∅` belongs to `rnChain μ ν`. -/
theorem empty_mem_rnChain (μ ν : Measure Ω) : ∅ ∈ rnChain μ ν :=
  Or.inl (Or.inl rfl)

/-- `Set.univ` belongs to `rnChain μ ν`. -/
theorem univ_mem_rnChain (μ ν : Measure Ω) : Set.univ ∈ rnChain μ ν :=
  Or.inl (Or.inr rfl)

/-- Every set in `rnChain μ ν` is measurable. -/
theorem measurableSet_of_mem_rnChain (μ ν : Measure Ω) {s : Set Ω} (hs : s ∈ rnChain μ ν) :
    MeasurableSet s := by
  rcases hs with (rfl | rfl) | ⟨y, _, rfl⟩
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact measurableSet_lt measurable_const (measurable_rnDerivReal μ ν)

/-- `rnChain μ ν` is a chain under `⊆`. -/
theorem isChain_rnChain (μ ν : Measure Ω) : IsChain (· ⊆ ·) (rnChain μ ν) := by
  intro s hs t ht _
  rcases hs with (rfl | rfl) | ⟨y₁, _, rfl⟩ <;> rcases ht with (rfl | rfl) | ⟨y₂, _, rfl⟩ <;>
    first
    | exact Or.inl Subset.rfl | exact Or.inl (Set.empty_subset _)
    | exact Or.inr (Set.empty_subset _) | exact Or.inl (Set.subset_univ _)
    | exact Or.inr (Set.subset_univ _)
    | exact (le_total y₁ y₂).elim (fun h ↦ Or.inr fun _ ↦ lt_of_le_of_lt h)
        (fun h ↦ Or.inl fun _ ↦ lt_of_le_of_lt h)

/-- Under `μ ≪ ν`, image surjectivity `hImg`, and comonotonicity of `f` with `rnDerivReal μ ν`,
`uniformCapacity μ ν` agrees with `μ.real` on every strict superlevel set `{ω | z < f ω}`. -/
theorem uniformCapacity_superlevel_eq_measureReal_of_comonotone {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hImg : ∀ A : Set Ω, MeasurableSet A → ∃ y ≥ (0 : ℝ), rnDistFunc μ ν y = ν.real A)
    {f : Ω → ℝ} (hf : Measurable f) (hcom : AreComonotone f (rnDerivReal μ ν)) (z : ℝ) :
    uniformCapacity μ ν {ω | z < f ω} = μ.real {ω | z < f ω} := by
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := hImg {ω | f ω ≤ z} (measurableSet_le hf measurable_const)
  let S : Set Ω := {ω | z < f ω}
  let T : Set Ω := {ω | y₀ < rnDerivReal μ ν ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const (measurable_rnDerivReal μ ν)
  have hν_eq : ν.real S = ν.real T := by
    rw [measureReal_lt_eq_univ_sub_distFunc ν hf z, distFunc_apply, ← hy₀_eq,
      ← measureReal_rnDerivReal_gt_eq μ ν y₀]
  have hv_eq : uniformCapacity μ ν S = uniformCapacity μ ν T := by
    simp only [uniformCapacity_apply, hν_eq]
  rw [hv_eq, uniformCapacity_superlevel_rnDeriv hμν hy₀]
  have h_diff_null : ∀ {A B : Set Ω}, MeasurableSet A → MeasurableSet B → A ⊆ B →
      ν.real A = ν.real B → μ.real A = μ.real B := by
    intro A B hAm _ hAB hνAB
    have hν0 : ν (B \ A) = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (B \ A)), ← measureReal_def,
        measureReal_sdiff hAB hAm (measure_ne_top ν B), hνAB, sub_self, ENNReal.ofReal_zero]
    have hμr : μ.real (B \ A) = 0 := by simp [measureReal_def, hμν hν0]
    rw [measureReal_sdiff hAB hAm (measure_ne_top μ B)] at hμr
    linarith
  rcases hcom.gt_comparable y₀ z with hST | hTS
  · exact (h_diff_null hS_meas hT_meas hST hν_eq).symm
  · exact h_diff_null hT_meas hS_meas hTS hν_eq.symm

/-- Equivalence between `IsChoquetIntegrable (uniformCapacity μ ν) f` and `Integrable f μ`
under the assumptions of Theorem 4.3. -/
theorem isChoquetIntegrable_uniformCapacity_iff_integrable {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hImg : ∀ A : Set Ω, MeasurableSet A → ∃ y ≥ (0 : ℝ), rnDistFunc μ ν y = ν.real A)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hcom : AreComonotone f (rnDerivReal μ ν)) :
    IsChoquetIntegrable (uniformCapacity μ ν) f ↔ Integrable f μ := by
  have heq := uniformCapacity_superlevel_eq_measureReal_of_comonotone hμν hImg hf hcom
  constructor
  · intro hchoq
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    have h2 : ∫⁻ z in Set.Ioi (0 : ℝ), μ {ω | z < f ω} =
        ∫⁻ z in Set.Ioi (0 : ℝ), ‖μ.real {ω | z < f ω}‖ₑ :=
      setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hf0 ω),
      lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hf0) hf.aemeasurable, h2]
    exact ((isChoquetIntegrable_iff.mp hchoq).1.congr_fun (fun z _ ↦ heq z)
      measurableSet_Ioi).hasFiniteIntegral
  · intro hf_int
    exact isChoquetIntegrable_iff.mpr
      ⟨(integrableOn_Ioi_measureReal_gt hf hf0 hf_int le_rfl).congr_fun
        (fun z _ ↦ (heq z).symm) measurableSet_Ioi, integrableOn_Iic_choquet_of_nonneg _ hf0⟩

/-- **Theorem 4.3** (`\thma{comonotoneChoquetExprep}`, Eq. `(DelbaenKusuokaf2)`):
when `f ≥ 0` is measurable and comonotone with `rnDerivReal μ ν`, and `rnDistFunc μ ν` covers the
range of `ν.real`, `μ` attains the Delbaen-Kusuoka supremum. -/
theorem comonotone_choquetIntegral_eq {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν)
    (hImg : ∀ A : Set Ω, MeasurableSet A → ∃ y ≥ (0 : ℝ), rnDistFunc μ ν y = ν.real A)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hcom : AreComonotone f (rnDerivReal μ ν))
    (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    choquetIntegral (uniformCapacity μ ν) f = ∫ ω, f ω ∂μ ∧
      ∫ ω, f ω ∂μ = sSup {r : ℝ | ∃ μ' : Measure Ω, IsFiniteMeasure μ' ∧ μ' ≪ ν ∧
        (∀ y ≥ (0 : ℝ), rnDistFunc μ' ν y = rnDistFunc μ ν y) ∧ r = ∫ ω, f ω ∂μ'} := by
  have hcap_mono := (isSubmodularCapacity_uniformCapacity μ ν).isMonotoneCapacity
  have heq := uniformCapacity_superlevel_eq_measureReal_of_comonotone hμν hImg hf hcom
  have hf_int_μ : Integrable f μ :=
    (isChoquetIntegrable_uniformCapacity_iff_integrable hμν hImg hf hf0 hcom).mp hf_int
  have hchoq : choquetIntegral (uniformCapacity μ ν) f = ∫ ω, f ω ∂μ := by
    rw [choquetIntegral_eq_setIntegral_Ioi_of_nonneg hcap_mono hf hf0,
      setIntegral_congr_fun measurableSet_Ioi (fun z _ ↦ heq z),
      integral_eq_setIntegral_Ioi_measureReal_gt hf0 hf_int_μ]
  have hbdd : BddAbove {r : ℝ | ∃ μ' : Measure Ω, IsFiniteMeasure μ' ∧ μ' ≪ ν ∧
      (∀ y ≥ (0 : ℝ), rnDistFunc μ' ν y = rnDistFunc μ ν y) ∧ r = ∫ ω, f ω ∂μ'} :=
    ⟨choquetIntegral (uniformCapacity μ ν) f, by rintro r ⟨μ', _, hμ'ν, hdist, rfl⟩; exact
      (integral_le_choquetIntegral_uniformCapacity_of_eq_rnDistFunc hμ'ν hdist hf hf0 hf_int).2⟩
  exact ⟨hchoq, le_antisymm (le_csSup hbdd ⟨μ, inferInstance, hμν, fun _ _ ↦ rfl, rfl⟩)
    (hchoq ▸ uniformCapacity_choquetIntegral_ge_sSup μ ν hf hf0 hf_int)⟩

end ComonotonicMeas

/-! ### Right-Continuous Inverse and Lemma 4.5 (`\lema{uniformsubmodularfcn}`) -/

section RightContInv

/-- Right-continuous inverse `F⁻¹(β) = inf {z ≥ 0 | F(z) > β}`
(Eqs. `(densitydistrfcninv)`, `(fdensitydistrfcninv)`). -/
noncomputable def rightContInv (F : ℝ → ℝ) (β : ℝ) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ β < F z}

/-- Pointwise evaluation of `rightContInv`. -/
@[simp]
theorem rightContInv_apply (F : ℝ → ℝ) (β : ℝ) :
    rightContInv F β = sInf {z : ℝ | 0 ≤ z ∧ β < F z} := by
  rfl

/-- `rightContInv F β` is always nonnegative. -/
theorem rightContInv_nonneg (F : ℝ → ℝ) (β : ℝ) : 0 ≤ rightContInv F β := by
  by_cases hne : {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty
  · exact le_csInf hne fun _ hz ↦ hz.1
  · simp [rightContInv, Set.not_nonempty_iff_eq_empty.mp hne]

/-- If `rightContInv F β < z` and `{w ≥ 0 | β < F w}` is nonempty, then `β < F z` for monotone
`F` on `[0, ∞)`. -/
theorem lt_apply_of_rightContInv_lt {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {β z : ℝ} (hz : 0 ≤ z) (h : rightContInv F β < z)
    (hne : {w : ℝ | 0 ≤ w ∧ β < F w}.Nonempty) : β < F z := by
  obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt hne h
  exact lt_of_lt_of_le hw.2 (hF_mono hw.1 hz hwz.le)

/-- If `0 ≤ z < rightContInv F β`, then `F z ≤ β`. -/
theorem apply_le_of_lt_rightContInv (F : ℝ → ℝ) {β z : ℝ} (hz : 0 ≤ z)
    (h : z < rightContInv F β) : F z ≤ β := by
  by_contra hlt
  push Not at hlt
  have hle : rightContInv F β ≤ z := csInf_le ⟨0, fun _ hw ↦ hw.1⟩ ⟨hz, hlt⟩
  linarith

/-- If `0 ≤ z` and `β < F z`, then `rightContInv F β ≤ z`. -/
theorem rightContInv_le {F : ℝ → ℝ} {β z : ℝ} (hz : 0 ≤ z) (h : β < F z) :
    rightContInv F β ≤ z :=
  csInf_le ⟨0, fun _ hw ↦ hw.1⟩ ⟨hz, h⟩

/-- Right-continuity inequality `β ≤ F (rightContInv F β)` when `{z ≥ 0 | β < F z}` is nonempty. -/
theorem le_apply_rightContInv {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_rc : ∀ z ≥ (0 : ℝ), ContinuousWithinAt F (Set.Ici z) z) {β : ℝ}
    (hne : {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty) :
    β ≤ F (rightContInv F β) := by
  let a := rightContInv F β
  have ha : 0 ≤ a := rightContInv_nonneg F β
  have hseq : Tendsto (fun n : ℕ ↦ a + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici a] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using tendsto_const_nhds.add h0
    · exact Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (le_add_of_nonneg_right (by positivity))
  have htend : Tendsto (fun n : ℕ ↦ F (a + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F a)) :=
    (hF_rc a ha).tendsto.comp hseq
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  exact (lt_apply_of_rightContInv_lt hF_mono (le_trans ha (le_add_of_nonneg_right (by positivity)))
    (lt_add_of_pos_right a (by positivity)) hne).le

/-- Monotonicity of `rightContInv F` on the domain where `{z ≥ 0 | β₂ < F z}` is nonempty. -/
theorem rightContInv_le_rightContInv (F : ℝ → ℝ) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂)
    (hne₂ : {z : ℝ | 0 ≤ z ∧ β₂ < F z}.Nonempty) :
    rightContInv F β₁ ≤ rightContInv F β₂ :=
  csInf_le_csInf ⟨0, fun _ hw ↦ hw.1⟩ hne₂ fun _ hw ↦ ⟨hw.1, lt_of_le_of_lt h hw.2⟩

/-- `rightContInv F` is Borel measurable for every function `F : ℝ → ℝ`. -/
theorem measurable_rightContInv (F : ℝ → ℝ) : Measurable (rightContInv F) := by
  let U : Set ℝ := {β : ℝ | {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty}
  have hUc_ord : Uᶜ.OrdConnected :=
    ⟨fun _ h₁ _ _ β hβ hUβ ↦ h₁ (let ⟨z, hz, hlt⟩ := hUβ; ⟨z, hz, lt_of_le_of_lt hβ.1 hlt⟩)⟩
  refine measurable_of_Iic fun c ↦ ?_
  by_cases hc : c < 0
  · have hemp : rightContInv F ⁻¹' Set.Iic c = ∅ := by
      ext β; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hc (rightContInv_nonneg F β)
    rw [hemp]; exact MeasurableSet.empty
  · push Not at hc
    have hsplit : rightContInv F ⁻¹' Set.Iic c = ({β ∈ U | rightContInv F β ≤ c} ∪ Uᶜ) := by
      ext β
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      refine ⟨fun hle ↦ by by_cases hU : β ∈ U <;> [exact Or.inl ⟨hU, hle⟩; exact Or.inr hU], ?_⟩
      rintro (⟨_, hle⟩ | hUc)
      · exact hle
      · have heq : rightContInv F β = 0 := by
          simp [rightContInv, Set.not_nonempty_iff_eq_empty.mp hUc]
        rwa [heq]
    have hA_ord : {β ∈ U | rightContInv F β ≤ c}.OrdConnected := ⟨fun _ _ _ h₂ _ hβ ↦
      ⟨let ⟨z, hz, hlt⟩ := h₂.1; ⟨z, hz, lt_of_le_of_lt hβ.2 hlt⟩,
        (rightContInv_le_rightContInv F hβ.2 h₂.1).trans h₂.2⟩⟩
    rw [hsplit]
    exact hA_ord.measurableSet.union hUc_ord.measurableSet

private lemma volume_eq_ofReal_sub_of_Ioo_Icc {s : Set ℝ} {a b : ℝ}
    (h1 : Set.Ioo a b ⊆ s) (h2 : s ⊆ Set.Icc a b) : volume s = ENNReal.ofReal (b - a) :=
  le_antisymm ((measure_mono h2).trans_eq Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono h1))

/-- Sublevel measure identity on `[0, ∞)`: `volume {z | 0 ≤ z ∧ F z ≤ β} = ofReal (F⁻¹ β)`. -/
theorem volume_nonneg_le_eq_ofReal_rightContInv {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {β : ℝ} (hne : {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty) :
    volume {z : ℝ | 0 ≤ z ∧ F z ≤ β} = ENNReal.ofReal (rightContInv F β) := by
  rw [← sub_zero (rightContInv F β)]
  refine volume_eq_ofReal_sub_of_Ioo_Icc
    (fun _ hz ↦ ⟨hz.1.le, apply_le_of_lt_rightContInv F hz.1.le hz.2⟩)
    fun z hz ↦ ⟨hz.1, not_lt.mp fun hlt ↦ (not_lt_of_ge hz.2)
      (lt_apply_of_rightContInv_lt hF_mono hz.1 hlt hne)⟩

/-- Sublevel measure identity on `(0, ∞)`: `volume {z ∈ Ioi 0 | F z ≤ β} = ofReal (F⁻¹ β)`. -/
theorem volume_Ioi_le_eq_ofReal_rightContInv {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {β : ℝ} (hne : {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty) :
    volume {z ∈ Set.Ioi (0 : ℝ) | F z ≤ β} = ENNReal.ofReal (rightContInv F β) := by
  rw [← sub_zero (rightContInv F β)]
  refine volume_eq_ofReal_sub_of_Ioo_Icc
    (fun _ hz ↦ ⟨hz.1, apply_le_of_lt_rightContInv F hz.1.le hz.2⟩)
    fun z hz ↦ ⟨hz.1.le, not_lt.mp fun hlt ↦ (not_lt_of_ge hz.2)
      (lt_apply_of_rightContInv_lt hF_mono hz.1.le hlt hne)⟩

private lemma monotone_comp_max_zero {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0)) :
    Monotone (fun z : ℝ ↦ F (max z 0)) :=
  fun _ _ hle ↦ hF_mono (le_max_right _ _) (le_max_right _ _) (max_le_max hle le_rfl)

private lemma monotoneOn_Ici_le_of_tendsto {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {F_inf : ℝ} (hF_lim : Tendsto F atTop (𝓝 F_inf)) {z : ℝ} (hz : 0 ≤ z) : F z ≤ F_inf :=
  ge_of_tendsto hF_lim ((eventually_ge_atTop z).mono fun _ hw ↦ hF_mono hz (hz.trans hw) hw)

private lemma nonempty_rightContInv_of_lt_tendsto {F : ℝ → ℝ} {F_inf β : ℝ}
    (hF_lim : Tendsto F atTop (𝓝 F_inf)) (hβ : β < F_inf) :
    {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty :=
  let ⟨z, h1, h2⟩ := (((tendsto_order.mp hF_lim).1 β hβ).and (eventually_ge_atTop (0 : ℝ))).exists
  ⟨z, h2, h1⟩

private lemma le_of_match_left {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {a α z : ℝ} (hz : 0 ≤ z) (hza : z < a)
    (h_match : F a = α ∨ ({w : ℝ | 0 ≤ w ∧ α < F w}.Nonempty ∧ rightContInv F α = a)) :
    F z ≤ α :=
  h_match.elim (fun hFa ↦ (hF_mono hz (hz.trans hza.le) hza.le).trans_eq hFa)
    fun ⟨_, hinv⟩ ↦ apply_le_of_lt_rightContInv F hz (hinv.symm ▸ hza)

private lemma ge_of_match_right {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {a α z : ℝ} (ha : 0 ≤ a) (haz : a < z)
    (h_match : F a = α ∨ ({w : ℝ | 0 ≤ w ∧ α < F w}.Nonempty ∧ rightContInv F α = a)) :
    α ≤ F z :=
  h_match.elim (fun hFa ↦ hFa.symm.trans_le (hF_mono ha (ha.trans haz.le) haz.le))
    fun ⟨hne, hinv⟩ ↦ (lt_apply_of_rightContInv_lt hF_mono (ha.trans haz.le)
      (hinv.symm ▸ haz) hne).le

private lemma le_tendsto_of_match {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {F_inf a α : ℝ} (hF_lim : Tendsto F atTop (𝓝 F_inf)) (ha : 0 ≤ a)
    (h_match : F a = α ∨ ({w : ℝ | 0 ≤ w ∧ α < F w}.Nonempty ∧ rightContInv F α = a)) :
    α ≤ F_inf :=
  h_match.elim (fun hFa ↦ hFa ▸ monotoneOn_Ici_le_of_tendsto hF_mono hF_lim ha)
    fun ⟨⟨_, hw, hlt⟩, _⟩ ↦ hlt.le.trans (monotoneOn_Ici_le_of_tendsto hF_mono hF_lim hw)

/-- **Lemma 4.5 (bounded rectangle identity)** (`\lema{uniformsubmodularfcn}`,
Eq. `(invfcnintglint)`):
`(∫ β in Ioo 0 α, rightContInv F β) + (∫ z in Ioo 0 a, F z) = a * α`. -/
theorem rightContInv_integral_add_eq {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF0 : ∀ z ≥ (0 : ℝ), 0 ≤ F z) {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (h_match : F a = α ∨ ({z : ℝ | 0 ≤ z ∧ α < F z}.Nonempty ∧ rightContInv F α = a)) :
    (∫ β in Set.Ioo (0 : ℝ) α, rightContInv F β) + (∫ z in Set.Ioo (0 : ℝ) a, F z) = a * α := by
  let G : ℝ → ℝ := fun z ↦ F (max z 0)
  have hG_meas : Measurable G := (monotone_comp_max_zero hF_mono).measurable
  let R : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (0 : ℝ) α
  let S_le : Set (ℝ × ℝ) := R ∩ {p | G p.1 ≤ p.2}
  let S_gt : Set (ℝ × ℝ) := R ∩ {p | p.2 < G p.1}
  have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hS_le_meas : MeasurableSet S_le :=
    hR_meas.inter (measurableSet_le (hG_meas.comp measurable_fst) measurable_snd)
  have hS_gt_meas : MeasurableSet S_gt :=
    hR_meas.inter (measurableSet_lt measurable_snd (hG_meas.comp measurable_fst))
  have hdisj : Disjoint S_le S_gt :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (show G _ ≤ _ from h1.2) h2.2
  have hunion : S_le ∪ S_gt = R := by
    ext p; simp only [S_le, S_gt, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hp ↦ (le_or_gt (G p.1) p.2).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩)⟩
  have hvol_sum : volume S_le + volume S_gt = ENNReal.ofReal (a * α) := by
    rw [← measure_union hdisj hS_gt_meas, hunion, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero, ENNReal.ofReal_mul ha]
  have hvol_le : volume S_le = ∫⁻ β in Set.Ioo (0 : ℝ) α, ENNReal.ofReal (rightContInv F β) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_le_meas,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun β ↦ ?_
    by_cases hβ : β ∈ Set.Ioo (0 : ℝ) α
    · rw [Set.indicator_of_mem hβ, ← sub_zero (rightContInv F β)]
      have hneβ : {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty := h_match.elim
        (fun hFa ↦ ⟨a, ha, hFa.symm ▸ hβ.2⟩) fun ⟨⟨w, hw, hlt⟩, _⟩ ↦ ⟨w, hw, lt_trans hβ.2 hlt⟩
      have hinv_le : rightContInv F β ≤ a := h_match.elim
        (fun hFa ↦ rightContInv_le ha (hFa.symm ▸ hβ.2))
        fun ⟨hneα, hinv⟩ ↦ hinv ▸ rightContInv_le_rightContInv F hβ.2.le hneα
      refine volume_eq_ofReal_sub_of_Ioo_Icc (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · exact ⟨⟨⟨hz.1, hz.2.trans_le hinv_le⟩, hβ⟩, by
          dsimp only [Set.mem_ofPred_eq, G]; rw [max_eq_left hz.1.le]
          exact apply_le_of_lt_rightContInv F hz.1.le hz.2⟩
      · refine ⟨hz.1.1.1.le, not_lt.mp fun hlt ↦ ?_⟩
        have hGz : G z ≤ β := hz.2
        dsimp only [G] at hGz; rw [max_eq_left hz.1.1.1.le] at hGz
        exact (not_lt_of_ge hGz) (lt_apply_of_rightContInv_lt hF_mono hz.1.1.1.le hlt hneβ)
    · rw [Set.indicator_of_notMem hβ,
        show (fun z ↦ (z, β)) ⁻¹' S_le = ∅ by ext z; simp [S_le, R, hβ], measure_empty]
  have hvol_gt : volume S_gt = ∫⁻ z in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (F z) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_gt_meas,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Set.Ioo (0 : ℝ) a
    · rw [Set.indicator_of_mem hz]
      have hFz_le : F z ≤ α := le_of_match_left hF_mono hz.1.le hz.2 h_match
      have hpre : Prod.mk z ⁻¹' S_gt = Set.Ioo (0 : ℝ) (F z) := by
        ext β; simp only [S_gt, R, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo,
          Set.mem_ofPred_eq, G, max_eq_left hz.1.le]
        exact ⟨fun ⟨⟨_, hβα⟩, hlt⟩ ↦ ⟨hβα.1, hlt⟩,
          fun ⟨h0β, hβF⟩ ↦ ⟨⟨hz, h0β, hβF.trans_le hFz_le⟩, hβF⟩⟩
      rw [hpre, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hz,
        show Prod.mk z ⁻¹' S_gt = ∅ by ext β; simp [S_gt, R, hz], measure_empty]
  have hint_inv : IntegrableOn (rightContInv F) (Set.Ioo (0 : ℝ) α) volume :=
    ⟨(measurable_rightContInv F).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioo
        (fun β _ ↦ Real.eNorm_of_nonneg (rightContInv_nonneg F β)), ← hvol_le]
      exact (le_self_add.trans_eq hvol_sum).trans_lt ENNReal.ofReal_lt_top⟩
  have hint_F : IntegrableOn F (Set.Ioo (0 : ℝ) a) volume :=
    ⟨hG_meas.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioo
      fun z hz ↦ by simp [G, max_eq_left hz.1.le]), by
      rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioo
        (fun z hz ↦ Real.eNorm_of_nonneg (hF0 z hz.1.le)), ← hvol_gt]
      exact (le_add_self.trans_eq hvol_sum).trans_lt ENNReal.ofReal_lt_top⟩
  have hnn1 : 0 ≤ ∫ β in Set.Ioo (0 : ℝ) α, rightContInv F β :=
    setIntegral_nonneg measurableSet_Ioo fun β _ ↦ rightContInv_nonneg F β
  have hnn2 : 0 ≤ ∫ z in Set.Ioo (0 : ℝ) a, F z :=
    setIntegral_nonneg measurableSet_Ioo fun z hz ↦ hF0 z hz.1.le
  rw [hvol_le, hvol_gt,
    ← ofReal_integral_eq_lintegral_ofReal hint_inv (Eventually.of_forall (rightContInv_nonneg F)),
    ← ofReal_integral_eq_lintegral_ofReal hint_F
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ hF0 z hz.1.le),
    ← ENNReal.ofReal_add hnn1 hnn2] at hvol_sum
  exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hnn1 hnn2) (mul_nonneg ha hα)).mp hvol_sum

/-- Interval-integral version of `rightContInv_integral_add_eq`. -/
theorem rightContInv_intervalIntegral_add_eq {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF0 : ∀ z ≥ (0 : ℝ), 0 ≤ F z) {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (h_match : F a = α ∨ ({z : ℝ | 0 ≤ z ∧ α < F z}.Nonempty ∧ rightContInv F α = a)) :
    (∫ β in (0 : ℝ)..α, rightContInv F β) + (∫ z in (0 : ℝ)..a, F z) = a * α := by
  rw [intervalIntegral.integral_of_le hα, intervalIntegral.integral_of_le ha,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact rightContInv_integral_add_eq hF_mono hF0 ha hα h_match

private lemma lintegral_rightContInv_Ioo_eq {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {F_inf a α : ℝ} (hF_lim : Tendsto F atTop (𝓝 F_inf))
    (hF_int : IntegrableOn (fun z ↦ F_inf - F z) (Set.Ioi 0) volume) (ha : 0 ≤ a)
    (h_match : F a = α ∨ ({z : ℝ | 0 ≤ z ∧ α < F z}.Nonempty ∧ rightContInv F α = a)) :
    ∫⁻ β in Set.Ioo α F_inf, ENNReal.ofReal (rightContInv F β) =
      ENNReal.ofReal (a * (F_inf - α)) + ENNReal.ofReal (∫ z in Set.Ioi a, (F_inf - F z)) := by
  let G : ℝ → ℝ := fun z ↦ F (max z 0)
  let R : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo α F_inf
  let S_le : Set (ℝ × ℝ) := R ∩ {p | G p.1 ≤ p.2}
  have hS_le_meas : MeasurableSet S_le := (measurableSet_Ioi.prod measurableSet_Ioo).inter
    (measurableSet_le ((monotone_comp_max_zero hF_mono).measurable.comp measurable_fst)
      measurable_snd)
  have h_lhs : volume S_le = ∫⁻ β in Set.Ioo α F_inf, ENNReal.ofReal (rightContInv F β) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_le_meas,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun β ↦ ?_
    by_cases hβ : β ∈ Set.Ioo α F_inf
    · rw [Set.indicator_of_mem hβ]
      have hpre : (fun z ↦ (z, β)) ⁻¹' S_le = {z ∈ Set.Ioi (0 : ℝ) | F z ≤ β} := by
        ext z; simp only [S_le, R, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi,
          Set.mem_Ioo, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨hz0, _⟩, hGz⟩ ↦ ⟨hz0, by simpa [G, max_eq_left hz0.le] using hGz⟩,
          fun ⟨hz0, hFz⟩ ↦ ⟨⟨hz0, hβ⟩, by simpa [G, max_eq_left hz0.le] using hFz⟩⟩
      rw [hpre, volume_Ioi_le_eq_ofReal_rightContInv hF_mono
        (nonempty_rightContInv_of_lt_tendsto hF_lim hβ.2)]
    · rw [Set.indicator_of_notMem hβ,
        show (fun z ↦ (z, β)) ⁻¹' S_le = ∅ by ext z; simp [S_le, R, hβ], measure_empty]
  have h_rhs : volume S_le = ENNReal.ofReal (a * (F_inf - α)) +
      ENNReal.ofReal (∫ z in Set.Ioi a, (F_inf - F z)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_le_meas]
    have h_out : ∫⁻ z, volume (Prod.mk z ⁻¹' S_le) =
        ∫⁻ z in Set.Ioi (0 : ℝ), volume (Prod.mk z ⁻¹' S_le) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz,
          show Prod.mk z ⁻¹' S_le = ∅ by ext β; simp [S_le, R, hz], measure_empty]
    rw [h_out, (Set.Ioc_union_Ioi_eq_Ioi ha).symm,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    have hpart1 : ∫⁻ z in Set.Ioc (0 : ℝ) a, volume (Prod.mk z ⁻¹' S_le) =
        ENNReal.ofReal (a * (F_inf - α)) := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
      have hcongr : ∫⁻ z in Set.Ioo (0 : ℝ) a, volume (Prod.mk z ⁻¹' S_le) =
          ∫⁻ _ in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (F_inf - α) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
        have hFz_le : F z ≤ α := le_of_match_left hF_mono hz.1.le hz.2 h_match
        have hpre : Prod.mk z ⁻¹' S_le = Set.Ioo α F_inf := by
          ext β; simp only [S_le, R, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi,
            Set.mem_Ioo, Set.mem_ofPred_eq, G, max_eq_left hz.1.le]
          exact ⟨fun ⟨⟨_, hβ⟩, _⟩ ↦ hβ, fun hβ ↦ ⟨⟨hz.1, hβ⟩, hFz_le.trans hβ.1.le⟩⟩
        rw [hpre, Real.volume_Ioo]
      rw [hcongr, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, ENNReal.ofReal_mul ha]
    have hpart2 : ∫⁻ z in Set.Ioi a, volume (Prod.mk z ⁻¹' S_le) =
        ENNReal.ofReal (∫ z in Set.Ioi a, (F_inf - F z)) := by
      have hcongr : ∫⁻ z in Set.Ioi a, volume (Prod.mk z ⁻¹' S_le) =
          ∫⁻ z in Set.Ioi a, ENNReal.ofReal (F_inf - F z) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
        have hz0 : 0 < z := lt_of_le_of_lt ha (Set.mem_Ioi.mp hz)
        have hαF : α ≤ F z := ge_of_match_right hF_mono ha (Set.mem_Ioi.mp hz) h_match
        refine volume_eq_ofReal_sub_of_Ioo_Icc (fun β hβ ↦ ?_) (fun β hβ ↦ ?_)
        · exact ⟨⟨hz0, hαF.trans_lt hβ.1, hβ.2⟩, by
            dsimp only [Set.mem_ofPred_eq, G]; rw [max_eq_left hz0.le]; exact hβ.1.le⟩
        · have hGz : G z ≤ β := hβ.2
          dsimp only [G] at hGz; rw [max_eq_left hz0.le] at hGz
          exact ⟨hGz, hβ.1.2.2.le⟩
      rw [hcongr, ofReal_integral_eq_lintegral_ofReal (hF_int.mono_set (Set.Ioi_subset_Ioi ha))]
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
        sub_nonneg.mpr (monotoneOn_Ici_le_of_tendsto hF_mono hF_lim
          (ha.trans (Set.mem_Ioi.mp hz).le))
    rw [hpart1, hpart2]
  exact h_lhs.symm.trans h_rhs

/-- Integrability of `rightContInv F` on `Set.Ioo α F_inf` under the hypotheses of Lemma 4.5. -/
theorem integrableOn_rightContInv_Ioo {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {F_inf a α : ℝ} (hF_lim : Tendsto F atTop (𝓝 F_inf))
    (hF_int : IntegrableOn (fun z ↦ F_inf - F z) (Set.Ioi 0) volume) (ha : 0 ≤ a)
    (h_match : F a = α ∨ ({z : ℝ | 0 ≤ z ∧ α < F z}.Nonempty ∧ rightContInv F α = a)) :
    IntegrableOn (rightContInv F) (Set.Ioo α F_inf) volume := by
  refine ⟨(measurable_rightContInv F).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioo
    (fun β _ ↦ Real.eNorm_of_nonneg (rightContInv_nonneg F β)),
    lintegral_rightContInv_Ioo_eq hF_mono hF_lim hF_int ha h_match]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- **Lemma 4.5 (unbounded rectangle identity)** (`\lema{uniformsubmodularfcn}`,
Eq. `(invfcnintglext)`):
`(∫ β in Ioo α F_inf, rightContInv F β) - (∫ z in Ioi a, (F_inf - F z)) = a * (F_inf - α)`. -/
theorem rightContInv_integral_sub_eq {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {F_inf a α : ℝ} (hF_lim : Tendsto F atTop (𝓝 F_inf))
    (hF_int : IntegrableOn (fun z ↦ F_inf - F z) (Set.Ioi 0) volume) (ha : 0 ≤ a)
    (h_match : F a = α ∨ ({z : ℝ | 0 ≤ z ∧ α < F z}.Nonempty ∧ rightContInv F α = a)) :
    (∫ β in Set.Ioo α F_inf, rightContInv F β) - (∫ z in Set.Ioi a, (F_inf - F z)) =
      a * (F_inf - α) := by
  have hint := integrableOn_rightContInv_Ioo hF_mono hF_lim hF_int ha h_match
  have hlint := lintegral_rightContInv_Ioo_eq hF_mono hF_lim hF_int ha h_match
  have h_nn1 : 0 ≤ a * (F_inf - α) :=
    mul_nonneg ha (sub_nonneg.mpr (le_tendsto_of_match hF_mono hF_lim ha h_match))
  have h_nn2 : 0 ≤ ∫ z in Set.Ioi a, (F_inf - F z) :=
    setIntegral_nonneg measurableSet_Ioi fun z hz ↦
      sub_nonneg.mpr (monotoneOn_Ici_le_of_tendsto hF_mono hF_lim (ha.trans hz.le))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (rightContInv_nonneg F)),
    ← ENNReal.ofReal_add h_nn1 h_nn2] at hlint
  have heq := (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioo fun β _ ↦ rightContInv_nonneg F β)
    (add_nonneg h_nn1 h_nn2)).mp hlint
  linarith

/-- Interval-integral version of `rightContInv_integral_sub_eq`. -/
theorem rightContInv_intervalIntegral_sub_eq {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    {F_inf a α : ℝ} (hF_lim : Tendsto F atTop (𝓝 F_inf))
    (hF_int : IntegrableOn (fun z ↦ F_inf - F z) (Set.Ioi 0) volume) (ha : 0 ≤ a)
    (h_match : F a = α ∨ ({z : ℝ | 0 ≤ z ∧ α < F z}.Nonempty ∧ rightContInv F α = a)) :
    (∫ β in α..F_inf, rightContInv F β) - (∫ z in Set.Ioi a, (F_inf - F z)) =
      a * (F_inf - α) := by
  rw [intervalIntegral.integral_of_le (le_tendsto_of_match hF_mono hF_lim ha h_match),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact rightContInv_integral_sub_eq hF_mono hF_lim hF_int ha h_match

end RightContInv

/-! ### Propositions 4.4 and 4.6 -/

section UniformCapacityQuantiles

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 4.4** (`\prpa{uniformsubmodularfcn3}`, Eq. `(invfcnintgl2submodular)`):
`uniformCapacity μ ν A = ∫ β in Ioo (ν.real Aᶜ) (ν.real Set.univ), rightContInv (rnDistFunc μ ν) β`.
(Holds for any finite measures `μ, ν`, without needing `generatingChains.Nonempty` or `μ ≪ ν`.) -/
theorem uniformCapacity_eq_integral_rightContInv (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : Set Ω} (hA : MeasurableSet A) :
    uniformCapacity μ ν A =
      ∫ β in Set.Ioo (ν.real Aᶜ) (ν.real Set.univ), rightContInv (rnDistFunc μ ν) β := by
  have hcomp : ν.real Aᶜ = ν.real Set.univ - ν.real A := measureReal_compl hA
  by_cases hνA : ν.real A = 0
  · have hzero : uniformCapacity μ ν A = 0 := by
      rw [uniformCapacity_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
      rw [hνA, min_eq_right (sub_nonneg.mpr
        (by rw [rnDistFunc_apply]; exact distFunc_le_univ ν _ z))]
    have hemp : Set.Ioo (ν.real Aᶜ) (ν.real Set.univ) = ∅ := by
      rw [hcomp, hνA, sub_zero, Set.Ioo_self]
    rw [hzero, hemp, setIntegral_empty]
  · have hpos : 0 < ν.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hνA)
    let α := ν.real Aᶜ
    have hα_lt : α < ν.real Set.univ := by dsimp only [α]; rw [hcomp]; linarith
    have hne : {z : ℝ | 0 ≤ z ∧ α < rnDistFunc μ ν z}.Nonempty :=
      nonempty_rightContInv_of_lt_tendsto (tendsto_distFunc_atTop ν _) hα_lt
    let a := rightContInv (rnDistFunc μ ν) α
    have ha : 0 ≤ a := rightContInv_nonneg _ α
    have hint := integrableOn_uniformCapacity_integrand μ ν A
    rw [uniformCapacity_apply, (Set.Ioc_union_Ioi_eq_Ioi ha).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ha))]
    have hIoc : ∫ z in Set.Ioc (0 : ℝ) a, min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A) =
        a * (ν.real Set.univ - α) := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have heq : EqOn (fun z : ℝ ↦ min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A))
          (fun _ ↦ ν.real Set.univ - α) (Set.Ioo 0 a) := fun z hz ↦ by
        have hle1 : rnDistFunc μ ν z ≤ α := apply_le_of_lt_rightContInv _ hz.1.le hz.2
        have hle2 : ν.real A ≤ ν.real Set.univ - rnDistFunc μ ν z := by
          dsimp only [α] at hle1; rw [hcomp] at hle1; linarith
        dsimp only
        rw [min_eq_right hle2, show ν.real Set.univ - α = ν.real A by dsimp only [α]; linarith]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le ha, sub_zero]
    have hIoi : ∫ z in Set.Ioi a, min (ν.real Set.univ - rnDistFunc μ ν z) (ν.real A) =
        ∫ z in Set.Ioi a, (ν.real Set.univ - rnDistFunc μ ν z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hlt : α < rnDistFunc μ ν z :=
        lt_apply_of_rightContInv_lt (F := rnDistFunc μ ν)
          ((monotone_distFunc ν (rnDerivReal μ ν)).monotoneOn (Set.Ici 0))
          (ha.trans (Set.mem_Ioi.mp hz).le) (Set.mem_Ioi.mp hz) hne
      exact min_eq_left (by dsimp only [α] at hlt; rw [hcomp] at hlt; linarith)
    have hsub := rightContInv_integral_sub_eq (F := rnDistFunc μ ν)
      ((monotone_distFunc ν _).monotoneOn (Set.Ici 0))
      (tendsto_distFunc_atTop ν _) (integrableOn_Ioi_univ_sub_rnDistFunc μ ν le_rfl) ha
      (Or.inr ⟨hne, rfl⟩)
    rw [hIoc, hIoi]
    linarith

/-- Interval-integral version of Proposition 4.4 (`uniformCapacity_eq_integral_rightContInv`). -/
theorem uniformCapacity_eq_intervalIntegral_rightContInv (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : Set Ω} (hA : MeasurableSet A) :
    uniformCapacity μ ν A =
      ∫ β in (ν.real Aᶜ)..(ν.real Set.univ), rightContInv (rnDistFunc μ ν) β := by
  rw [intervalIntegral.integral_of_le (measureReal_mono (Set.subset_univ Aᶜ)),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact uniformCapacity_eq_integral_rightContInv μ ν hA

private lemma lintegral_Ioi_ite_comp_max {F : ℝ → ℝ} (hF_mono : Monotone F) {β : ℝ}
    (hne : {z : ℝ | 0 ≤ z ∧ β < F z}.Nonempty) :
    (∫⁻ z in Set.Ioi (0 : ℝ), if F (max z 0) ≤ β then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (rightContInv F β) := by
  have hG_meas : Measurable (fun x : ℝ ↦ F (max x 0)) :=
    (monotone_comp_max_zero (hF_mono.monotoneOn (Set.Ici 0))).measurable
  have hsm : MeasurableSet {x : ℝ | F (max x 0) ≤ β} := measurableSet_le hG_meas measurable_const
  have hind : (fun z : ℝ ↦ if F (max z 0) ≤ β then (1 : ℝ≥0∞) else 0) =
      {x : ℝ | F (max x 0) ≤ β}.indicator (fun _ ↦ 1) := by
    ext z; simp [Set.indicator]
  rw [hind, lintegral_indicator hsm, setLIntegral_const, one_mul, Measure.restrict_apply hsm]
  have hset_eq : {x : ℝ | F (max x 0) ≤ β} ∩ Set.Ioi 0 = {z ∈ Set.Ioi (0 : ℝ) | F z ≤ β} := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [max_eq_left h2.le] using h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simpa [max_eq_left h1.le] using h2, h1⟩⟩
  rw [hset_eq, volume_Ioi_le_eq_ofReal_rightContInv (hF_mono.monotoneOn (Set.Ici 0)) hne]

private lemma lintegral_ofReal_choquet_eq_rightContInv_mul {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    ENNReal.ofReal (choquetIntegral (uniformCapacity μ ν) f) =
      ∫⁻ β in Set.Ioo (0 : ℝ) (ν.real Set.univ),
        ENNReal.ofReal (rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β) := by
  let U := ν.real Set.univ
  let Fμ := rnDistFunc μ ν
  let Ff := distFunc ν f
  let Gμ : ℝ → ℝ := fun z ↦ Fμ (max z 0)
  let Gf : ℝ → ℝ := fun y ↦ Ff (max y 0)
  have hGμ_meas : Measurable Gμ :=
    (monotone_comp_max_zero ((monotone_distFunc ν _).monotoneOn (Set.Ici 0))).measurable
  have hGf_meas : Measurable Gf :=
    (monotone_comp_max_zero ((monotone_distFunc ν _).monotoneOn (Set.Ici 0))).measurable
  have hcap_mono := (isSubmodularCapacity_uniformCapacity μ ν).isMonotoneCapacity
  have h_step1 : ENNReal.ofReal (choquetIntegral (uniformCapacity μ ν) f) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (uniformCapacity μ ν {ω | y < f ω}) := by
    rw [choquetIntegral_eq_setIntegral_Ioi_of_nonneg hcap_mono hf hf0,
      ofReal_integral_eq_lintegral_ofReal (isChoquetIntegrable_iff.mp hf_int).1]
    exact Eventually.of_forall fun y ↦ hcap_mono.nonneg (measurableSet_lt measurable_const hf)
  let indμ : ℝ → ℝ → ℝ≥0∞ := fun β z ↦ if Gμ z ≤ β then 1 else 0
  let indf : ℝ → ℝ → ℝ≥0∞ := fun β y ↦ if Gf y ≤ β then 1 else 0
  let φ : ℝ → ℝ → ℝ → ℝ≥0∞ := fun β z y ↦ indμ β z * indf β y
  have hφ_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ φ p.2 p.1.1 p.1.2) :=
    (Measurable.ite (measurableSet_le (hGμ_meas.comp (measurable_fst.comp measurable_fst))
      measurable_snd) measurable_const measurable_const).mul
      (Measurable.ite (measurableSet_le (hGf_meas.comp (measurable_snd.comp measurable_fst))
        measurable_snd) measurable_const measurable_const)
  have h_step2 : ∀ y ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (uniformCapacity μ ν {ω | y < f ω}) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioo (0 : ℝ) U, φ β z y := by
    intro y hy
    rw [uniformCapacity_apply, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_uniformCapacity_integrand μ ν _) (Eventually.of_forall fun z ↦
        le_min (sub_nonneg.mpr (distFunc_le_univ ν _ z)) measureReal_nonneg)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hmin_eq : min (U - Fμ z) (ν.real {ω | y < f ω}) = U - max (Fμ z) (Ff y) := by
      rw [measureReal_lt_eq_univ_sub_distFunc ν hf y]; exact min_sub_sub_left U (Fμ z) (Ff y)
    have h_nn : 0 ≤ max (Fμ z) (Ff y) := le_max_of_le_left (distFunc_nonneg ν _ z)
    have hG_eq : Gμ z = Fμ z ∧ Gf y = Ff y := by
      simp only [Gμ, Gf, max_eq_left (Set.mem_Ioi.mp hz).le, max_eq_left (Set.mem_Ioi.mp hy).le,
        and_self]
    have h_vol : volume {β ∈ Set.Ioo (0 : ℝ) U | Gμ z ≤ β ∧ Gf y ≤ β} =
        ENNReal.ofReal (U - max (Fμ z) (Ff y)) :=
      volume_eq_ofReal_sub_of_Ioo_Icc
        (fun β hβ ↦ by rw [hG_eq.1, hG_eq.2]; exact ⟨⟨lt_of_le_of_lt h_nn hβ.1, hβ.2⟩,
          (le_max_left _ _).trans hβ.1.le, (le_max_right _ _).trans hβ.1.le⟩)
        (fun β ⟨hβ, h1, h2⟩ ↦ by
          rw [hG_eq.1] at h1; rw [hG_eq.2] at h2; exact ⟨max_le h1 h2, hβ.2.le⟩)
    rw [hmin_eq, ← h_vol]
    have hset_meas : MeasurableSet {β : ℝ | Gμ z ≤ β ∧ Gf y ≤ β} :=
      (measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_const measurable_id)
    have hind_eq : (fun β ↦ φ β z y) = {β : ℝ | Gμ z ≤ β ∧ Gf y ≤ β}.indicator (fun _ ↦ 1) := by
      ext β; by_cases h1 : Gμ z ≤ β <;> by_cases h2 : Gf y ≤ β <;>
        simp [φ, indμ, indf, Set.indicator, h1, h2]
    rw [hind_eq, lintegral_indicator hset_meas, setLIntegral_const, one_mul,
      Measure.restrict_apply hset_meas, Set.inter_comm]
    rfl
  have h_swap1 : ∀ y : ℝ,
      (∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioo (0 : ℝ) U, φ β z y) =
        ∫⁻ β in Set.Ioo (0 : ℝ) U, ∫⁻ z in Set.Ioi (0 : ℝ), φ β z y := fun y ↦
    lintegral_lintegral_swap
      (hφ_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  have h_swap2 :
      (∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ β in Set.Ioo (0 : ℝ) U, ∫⁻ z in Set.Ioi (0 : ℝ), φ β z y) =
        ∫⁻ β in Set.Ioo (0 : ℝ) U, ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ), φ β z y :=
    lintegral_lintegral_swap (Measurable.lintegral_prod_right (f := fun (p : ℝ × ℝ) z ↦ φ p.2 z p.1)
      (hφ_meas.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))).aemeasurable
  rw [h_step1, setLIntegral_congr_fun measurableSet_Ioi h_step2]
  simp_rw [h_swap1]
  rw [h_swap2]
  refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
  have h_inner_y :
      (∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ), φ β z y) =
        (∫⁻ z in Set.Ioi (0 : ℝ), indμ β z) * (∫⁻ y in Set.Ioi (0 : ℝ), indf β y) := by
    have hmul_z : ∀ y : ℝ, (∫⁻ z in Set.Ioi (0 : ℝ), φ β z y) =
        (∫⁻ z in Set.Ioi (0 : ℝ), indμ β z) * indf β y := fun y ↦
      lintegral_mul_const _ (Measurable.ite (measurableSet_le hGμ_meas measurable_const)
        measurable_const measurable_const)
    simp_rw [hmul_z]
    exact lintegral_const_mul _ (Measurable.ite (measurableSet_le hGf_meas measurable_const)
      measurable_const measurable_const)
  rw [h_inner_y]
  dsimp only [indμ, indf, Gμ, Gf, Fμ, Ff]
  have hFμ : rnDistFunc μ ν = distFunc ν (rnDerivReal μ ν) := funext (rnDistFunc_apply μ ν)
  simp only [hFμ]
  rw [lintegral_Ioi_ite_comp_max (monotone_distFunc ν (rnDerivReal μ ν))
      (nonempty_rightContInv_of_lt_tendsto (tendsto_distFunc_atTop ν _) (Set.mem_Ioo.mp hβ).2),
    lintegral_Ioi_ite_comp_max (monotone_distFunc ν f)
      (nonempty_rightContInv_of_lt_tendsto (tendsto_distFunc_atTop ν _) (Set.mem_Ioo.mp hβ).2),
    ← ENNReal.ofReal_mul (rightContInv_nonneg _ β)]

/-- Integrability of `β ↦ rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β` on
`Set.Ioo 0 (ν.real Set.univ)` for nonnegative measurable Choquet-integrable `f`. -/
theorem integrableOn_mul_rightContInv_of_isChoquetIntegrable {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    IntegrableOn (fun β : ℝ ↦ rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β)
      (Set.Ioo (0 : ℝ) (ν.real Set.univ)) volume := by
  refine ⟨((measurable_rightContInv _).mul (measurable_rightContInv _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioo (fun β _ ↦
    Real.eNorm_of_nonneg (mul_nonneg (rightContInv_nonneg _ β) (rightContInv_nonneg _ β))),
    ← lintegral_ofReal_choquet_eq_rightContInv_mul hf hf0 hf_int]
  exact ENNReal.ofReal_lt_top

/-- **Proposition 4.6** (`\prpa{FubiniChoquetintegration}`,
Eq. `(FubiniChoquetintegrationsubmodular)`):
`choquetIntegral (uniformCapacity μ ν) f` equals the integral over `Ioo 0 (ν.real Set.univ)` of
`rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β`. -/
theorem uniformCapacity_choquetIntegral_eq_integral_mul {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    choquetIntegral (uniformCapacity μ ν) f =
      ∫ β in Set.Ioo (0 : ℝ) (ν.real Set.univ),
        rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β := by
  have hint := integrableOn_mul_rightContInv_of_isChoquetIntegrable hf hf0 hf_int
  have hlint := lintegral_ofReal_choquet_eq_rightContInv_mul hf hf0 hf_int
  have h_boch : ∫⁻ β in Set.Ioo (0 : ℝ) (ν.real Set.univ),
      ENNReal.ofReal (rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β) =
      ENNReal.ofReal (∫ β in Set.Ioo (0 : ℝ) (ν.real Set.univ),
        rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun β ↦
      mul_nonneg (rightContInv_nonneg _ β) (rightContInv_nonneg _ β))).symm
  rw [h_boch] at hlint
  have hcap_mono := (isSubmodularCapacity_uniformCapacity μ ν).isMonotoneCapacity
  exact (ENNReal.ofReal_eq_ofReal_iff (choquetIntegral_nonneg hcap_mono hf hf0)
    (setIntegral_nonneg measurableSet_Ioo fun β _ ↦
      mul_nonneg (rightContInv_nonneg _ β) (rightContInv_nonneg _ β))).mp hlint

/-- Interval-integral version of Proposition 4.6
(`uniformCapacity_choquetIntegral_eq_integral_mul`). -/
theorem uniformCapacity_choquetIntegral_eq_intervalIntegral_mul {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    choquetIntegral (uniformCapacity μ ν) f =
      ∫ β in (0 : ℝ)..(ν.real Set.univ),
        rightContInv (rnDistFunc μ ν) β * rightContInv (distFunc ν f) β := by
  rw [intervalIntegral.integral_of_le measureReal_nonneg, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact uniformCapacity_choquetIntegral_eq_integral_mul hf hf0 hf_int

end UniformCapacityQuantiles

end Papers.arxiv_2509_11033
