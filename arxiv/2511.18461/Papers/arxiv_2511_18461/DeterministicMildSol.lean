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

public import PaperLib.Analysis.ODE.SingularGronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_18461.SpectralSetting

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Deterministic Pathwise Mild-Solution Theory for the Conjugated Evolution Equation

Deterministic pathwise mild-solution theory for
$$\frac{du}{dt} + A u = z(t) u + e^{-z(t)} F(e^{z(t)} u), \qquad u(0) = x \in H^\sigma,$$
driven by a locally bounded measurable (in particular càdlàg) path $z : \mathbb{R} \to \mathbb{R}$,
serving Eqs. (3.4)–(3.5) and Section 3 estimates of Wu and Shu (`arXiv:2511.18461v1`).

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - `\label{eq:3-2.4}`, `\label{eq:3-2.5}` (lines 293–305): `conjDriftVal`, `IsPathMildSolOn`,
    `IsGlobalPathMildSol`, `pathMildSol`, `pathMildSol_add`, `measurable_pathMildSol`.
  - `\label{lem:3-3.3}` (lines 325–352): `norm_pathMildSol_le`.
  - `\label{lem:3-3.4}` (lines 354–405): `norm_pathMildSol_sub_path_le`.
  - `\label{th:3-3.1}` (lines 406–443): `norm_pathMildSol_sub_x_le`, `projP_pathMildSol_eq`,
    `projQ_pathMildSol_eq`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2511_18461

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### 1. Pointwise Conjugated Nonlinearity -/

/-- Pointwise conjugated nonlinearity $G(c, u) = e^{-c} F(e^c u)$ for a scalar shift $c$. -/
noncomputable def conjDriftVal {A : DiscretePositiveOperator H} {σ : ℝ} (c : ℝ)
    (F : FractionalPowerSpace A σ → H) (u : FractionalPowerSpace A σ) : H :=
  Real.exp (-c) • F (Real.exp c • u)

lemma conjDriftVal_def {A : DiscretePositiveOperator H} {σ : ℝ} (c : ℝ)
    (F : FractionalPowerSpace A σ → H) (u : FractionalPowerSpace A σ) :
    conjDriftVal c F u = Real.exp (-c) • F (Real.exp c • u) := by rfl

lemma conjDriftVal_eq_conjDrift {Ω : Type*} {A : DiscretePositiveOperator H} {σ : ℝ} (z : Ω → ℝ)
    (F : FractionalPowerSpace A σ → H) (ω : Ω) (u : FractionalPowerSpace A σ) :
    conjDriftVal (z ω) F u = conjDrift z F ω u := by rw [conjDriftVal_def, conjDrift_def]

theorem IsNonlinearDrift.conjDriftVal {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (c : ℝ) :
    IsNonlinearDrift A σ (Papers.arxiv_2511_18461.conjDriftVal c F) L := by
  have heq : Papers.arxiv_2511_18461.conjDriftVal c F =
      Papers.arxiv_2511_18461.conjDrift (fun _ : Unit ↦ c) F () :=
    funext fun _ ↦ by rw [conjDriftVal_def, conjDrift_def]
  rw [heq]; exact hF.conjDrift (fun _ : Unit ↦ c) ()

theorem norm_conjDriftVal_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (c : ℝ)
    (u : FractionalPowerSpace A σ) : ‖conjDriftVal c F u‖ ≤ L * ‖u‖ :=
  (hF.conjDriftVal c).norm_apply_le u

theorem norm_conjDriftVal_sub_same_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (c : ℝ)
    (u₁ u₂ : FractionalPowerSpace A σ) :
    ‖conjDriftVal c F u₁ - conjDriftVal c F u₂‖ ≤ L * ‖u₁ - u₂‖ :=
  (hF.conjDriftVal c).lipschitz u₁ u₂

/-- Pointwise perturbation estimate on the conjugated nonlinearity $G(c, u)$. -/
theorem norm_conjDriftVal_sub_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (c₁ c₂ : ℝ) (u₁ u₂ : FractionalPowerSpace A σ) :
    ‖conjDriftVal c₁ F u₁ - conjDriftVal c₂ F u₂‖ ≤
      L * ‖u₁ - u₂‖ + 2 * L * (Real.exp |c₁ - c₂| - 1) * ‖u₂‖ := by
  simpa [conjDriftVal_def, conjDrift_def] using
    hF.norm_conjDrift_sub_le (id : ℝ → ℝ) (id : ℝ → ℝ) c₁ c₂ u₁ u₂

/-! ### 2. Scalar Path Regularity and Primitive Continuity -/

/-- A scalar path $z : \mathbb{R} \to \mathbb{R}$ is locally bounded and measurable if it is
Borel measurable and $|z|$ is bounded above on every compact interval $[a, b]$. -/
structure IsLocallyBoundedMeasurable (z : ℝ → ℝ) : Prop where
  /-- Borel measurability of the path. -/
  measurable : Measurable z
  /-- Uniform upper bound of `|z|` on every compact interval `[a, b]`. -/
  bddAbove_abs_Icc : ∀ a b : ℝ, BddAbove ((fun t ↦ |z t|) '' Set.Icc a b)

lemma isLocallyBoundedMeasurable_iff {z : ℝ → ℝ} :
    IsLocallyBoundedMeasurable z ↔
      Measurable z ∧ ∀ a b : ℝ, BddAbove ((fun t ↦ |z t|) '' Set.Icc a b) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

lemma IsLocallyBoundedMeasurable.shift {z : ℝ → ℝ} (hz : IsLocallyBoundedMeasurable z) (s : ℝ) :
    IsLocallyBoundedMeasurable (fun r ↦ z (r + s)) where
  measurable := hz.measurable.comp (measurable_id.add measurable_const)
  bddAbove_abs_Icc a b := by
    obtain ⟨M, hM⟩ := hz.bddAbove_abs_Icc (a + s) (b + s)
    exact ⟨M, by rintro _ ⟨r, ⟨ha, hb⟩, rfl⟩; exact hM ⟨r + s, ⟨by linarith, by linarith⟩, rfl⟩⟩

lemma IsLocallyBoundedMeasurable.intervalIntegrable {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (a b : ℝ) : IntervalIntegrable z volume a b := by
  obtain ⟨M, hM⟩ := hz.bddAbove_abs_Icc (min a b) (max a b)
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := max M 0))
    hz.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs]; exact (hM ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩).trans (le_max_left M 0)

lemma IsLocallyBoundedMeasurable.intervalIntegrable_abs {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ |z r|) volume a b := (hz.intervalIntegrable a b).abs

/-- The integral primitive $t \mapsto \int_0^t z(r)\,dr$ of any locally bounded measurable path
is continuous on $\mathbb{R}$. -/
theorem continuous_intervalIntegral_of_bdd {z : ℝ → ℝ} (hz : IsLocallyBoundedMeasurable z) :
    Continuous (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, z r) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hz.intervalIntegrable a b) 0

theorem intervalIntegral_eq_sub {z : ℝ → ℝ} (hz : IsLocallyBoundedMeasurable z) (s t : ℝ) :
    (∫ r in s..t, z r) = (∫ r in (0 : ℝ)..t, z r) - (∫ r in (0 : ℝ)..s, z r) := by
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hz.intervalIntegrable 0 s) (hz.intervalIntegrable s t)]

lemma abs_intervalIntegral_le_of_le {z : ℝ → ℝ} (hz : IsLocallyBoundedMeasurable z)
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |∫ r in s..t, z r| ≤ ∫ r in (0 : ℝ)..T, |z r| := by
  have h1 : |∫ r in s..t, z r| ≤ ∫ r in s..t, |z r| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := z) hst
  have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..s, |z r| :=
    intervalIntegral.integral_nonneg hs fun _ _ ↦ abs_nonneg _
  have hnn2 : 0 ≤ ∫ r in t..T, |z r| := intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _
  linarith [intervalIntegral.integral_add_adjacent_intervals
      (hz.intervalIntegrable_abs 0 s) (hz.intervalIntegrable_abs s t),
    intervalIntegral.integral_add_adjacent_intervals
      (hz.intervalIntegrable_abs 0 t) (hz.intervalIntegrable_abs t T)]

lemma exp_intervalIntegral_le {z : ℝ → ℝ} (hz : IsLocallyBoundedMeasurable z)
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Real.exp (∫ r in s..t, z r) ≤ Real.exp (∫ r in (0 : ℝ)..T, |z r|) :=
  Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_intervalIntegral_le_of_le hz hs hst ht))

/-- Every càdlàg real path has bounded absolute value on every compact interval $[a, b]$. -/
theorem IsCadlag.bddAbove_abs_Icc {z : ℝ → ℝ} (hz : IsCadlag z) (a b : ℝ) :
    BddAbove ((fun t ↦ |z t|) '' Set.Icc a b) := by
  obtain ⟨C, hC⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact hz isCompact_Icc).subset_closedBall (0 : ℝ)
  exact ⟨C, by rintro _ ⟨t, ht, rfl⟩
               simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨t, ht, rfl⟩⟩

/-- Every càdlàg real path is Borel measurable (pointwise limit of right-step functions). -/
theorem IsCadlag.measurable {z : ℝ → ℝ} (hz : IsCadlag z) : Measurable z := by
  have hfloor : Measurable (fun t : ℝ ↦ Int.floor t) := measurable_to_countable' fun k ↦ by
    rw [show (fun t : ℝ ↦ Int.floor t) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) by ext t; simp]
    exact measurableSet_Ico
  refine measurable_of_tendsto_metrizable (f := fun n t ↦
      z (((Int.floor (((n : ℝ) + 1) * t) + 1 : ℤ) : ℝ) / ((n : ℝ) + 1)))
    (fun n ↦ (measurable_of_countable (fun k : ℤ ↦ z ((((k + 1 : ℤ) : ℝ)) / ((n : ℝ) + 1)))).comp
      (hfloor.comp (measurable_const.mul measurable_id))) (tendsto_pi_nhds.mpr fun t ↦ ?_)
  refine (hz.isRightContinuous t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ by rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm]; push_cast
                  exact (Int.lt_floor_add_one _).le)
      (fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hn]; push_cast
        have hrhs : (t + ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * t + 1 := by field_simp
        linarith [Int.floor_le (((n : ℝ) + 1) * t)])
  · exact Eventually.of_forall fun n ↦ by
      change t < _; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm]
      push_cast; exact Int.lt_floor_add_one _

/-- Every càdlàg real path is locally bounded and measurable. -/
theorem IsCadlag.locallyBoundedMeasurable {z : ℝ → ℝ} (hz : IsCadlag z) :
    IsLocallyBoundedMeasurable z := ⟨IsCadlag.measurable hz, IsCadlag.bddAbove_abs_Icc hz⟩

/-! ### 3. Propagator Joint Continuity and Volterra Integral Regularity -/

private lemma secondCountable_of_discretePositiveOperator (A : DiscretePositiveOperator H) :
    SecondCountableTopology H := by
  obtain ⟨s, hs_count, hs_dense⟩ :=
    TopologicalSpace.exists_countable_dense (FractionalPowerSpace A 0)
  have _ : TopologicalSpace.SeparableSpace H := ⟨fracPowerIso A 0 '' s, hs_count.image _,
    (fracPowerIso A 0).surjective.denseRange.dense_image (fracPowerIso A 0).continuous hs_dense⟩
  exact UniformSpace.secondCountable_of_separable H

private lemma norm_expNegAFromH_le_two (A : DiscretePositiveOperator H) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) {r : ℝ} (hr : 0 < r) : ‖expNegAFromH A σ r‖ ≤ 2 * r ^ (-σ) :=
  (norm_expNegAFromH_le A hσ0 hσ1 hr).trans <|
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [A.eig_pos 0, hr]))
      (by positivity)).trans_eq (mul_one _)

private lemma continuous_conjDriftVal {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) :
    Continuous (fun p : ℝ × FractionalPowerSpace A σ ↦ conjDriftVal p.1 F p.2) := by
  have heq : (fun p : ℝ × FractionalPowerSpace A σ ↦ conjDriftVal p.1 F p.2) =
      fun p ↦ Real.exp (-p.1) • F (Real.exp p.1 • p.2) := funext fun _ ↦ conjDriftVal_def _ _ _
  rw [heq]; exact (Real.continuous_exp.comp continuous_fst.neg).smul
    (hF.continuous.comp ((Real.continuous_exp.comp continuous_fst).smul continuous_snd))

private lemma continuous_expNegAOnFrac_uncurry (A : DiscretePositiveOperator H) (σ : ℝ) :
    Continuous (fun p : ℝ≥0 × FractionalPowerSpace A σ ↦ expNegAOnFrac A σ (p.1 : ℝ) p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, u₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp
    ((continuous_expNegAOnFrac_apply A σ u₀).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩; rintro ⟨t, u⟩ htu
  have hop : ‖expNegAOnFrac A σ (t : ℝ)‖ ≤ 1 := (norm_expNegAOnFrac_le A σ t.2).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [A.eig_pos 0, t.2]))
  have hd := dist_triangle (expNegAOnFrac A σ (t : ℝ) u) (expNegAOnFrac A σ (t : ℝ) u₀)
    (expNegAOnFrac A σ (t₀ : ℝ) u₀)
  have h1 : dist (expNegAOnFrac A σ (t : ℝ) u) (expNegAOnFrac A σ (t : ℝ) u₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (one_mul _))).trans_lt <|
      (dist_eq_norm u u₀ ▸ (le_max_right _ _).trans_lt (htu.trans_le (min_le_right _ _)))
  linarith [h₁ ((le_max_left _ _).trans_lt (htu.trans_le (min_le_left _ _)))]

private lemma continuousOn_expNegAFromH_uncurry (A : DiscretePositiveOperator H) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ContinuousOn (fun p : ℝ × H ↦ expNegAFromH A σ p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  rintro ⟨r₀, y₀⟩ ⟨hr₀, _⟩; refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_expNegAFromH_apply A σ y₀ r₀ hr₀).continuousAt (Ioi_mem_nhds hr₀))
    (ε / 2) (half_pos hε)
  let C : ℝ := 2 * (r₀ / 2) ^ (-σ)
  have hC : 0 < C := mul_pos zero_lt_two (Real.rpow_pos_of_pos (half_pos hr₀) _)
  refine ⟨min (min δ₁ (r₀ / 2)) (ε / (2 * C)),
    lt_min (lt_min hδ₁ (half_pos hr₀)) (div_pos hε (by positivity)), ?_⟩; rintro ⟨r, y⟩ hry
  have hr_lt : dist r r₀ < min δ₁ (r₀ / 2) :=
    (le_max_left _ _).trans_lt (hry.trans_le (min_le_left _ _))
  have hr_gt : r₀ / 2 < r := by
    linarith [(abs_lt.mp (Real.dist_eq r r₀ ▸ hr_lt.trans_le (min_le_right _ _))).1]
  have hop : ‖expNegAFromH A σ r‖ ≤ C :=
    (norm_expNegAFromH_le_two A hσ0 hσ1 (lt_trans (half_pos hr₀) hr_gt)).trans <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hr₀) hr_gt.le (neg_nonpos.mpr hσ0)) zero_le_two
  have hterm1 : dist (expNegAFromH A σ r y) (expNegAFromH A σ r y₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))).trans_lt <|
      (mul_lt_mul_of_pos_left (dist_eq_norm y y₀ ▸ (le_max_right _ _).trans_lt
        (hry.trans_le (min_le_right _ _))) hC).trans_eq (by field_simp)
  have hd := dist_triangle (expNegAFromH A σ r y) (expNegAFromH A σ r y₀) (expNegAFromH A σ r₀ y₀)
  linarith [h₁ (hr_lt.trans_le (min_le_left _ _))]

private lemma measurable_expNegAFromH_ite (A : DiscretePositiveOperator H) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    let _ : MeasurableSpace H := borel H
    Measurable (fun p : ℝ × H ↦ if 0 < p.1 then expNegAFromH A σ p.1 p.2 else 0) := by
  classical
  have _ : SecondCountableTopology H := secondCountable_of_discretePositiveOperator A
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  let U : Set (ℝ × H) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  rw [BorelSpace.measurable_eq (α := FractionalPowerSpace A σ)]
  refine measurable_generateFrom fun V hV ↦ ?_
  rw [show (fun p : ℝ × H ↦ if 0 < p.1 then expNegAFromH A σ p.1 p.2 else 0) ⁻¹' V =
      (U ∩ (fun p : ℝ × H ↦ expNegAFromH A σ p.1 p.2) ⁻¹' V) ∪
        (if (0 : FractionalPowerSpace A σ) ∈ V then Uᶜ else ∅) by
    ext p; by_cases hp : 0 < p.1
    · have hpU : p ∈ U := ⟨hp, trivial⟩; simp [hp, hpU]
    · have hpU : p ∉ U := fun h ↦ hp h.1
      by_cases h0 : (0 : FractionalPowerSpace A σ) ∈ V <;> simp [hp, hpU, h0]]
  refine ((continuousOn_expNegAFromH_uncurry A hσ0 hσ1).isOpen_inter_preimage hU
    hV).measurableSet.union ?_
  split_ifs; exacts [hU.measurableSet.compl, MeasurableSet.empty]

private lemma aestronglyMeasurable_expNegAFromH_comp_measure (A : DiscretePositiveOperator H)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {μ : Measure ℝ} {t : ℝ} {h : ℝ → H}
    (hh : AEStronglyMeasurable h μ) (hlt : ∀ᵐ s ∂μ, s < t) :
    AEStronglyMeasurable (fun s ↦ expNegAFromH A σ (t - s) (h s)) μ := by
  have _ : SecondCountableTopology H := secondCountable_of_discretePositiveOperator A
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  have hpair : AEMeasurable (fun s ↦ (t - s, h s)) μ :=
    (measurable_const.sub measurable_id).aemeasurable.prodMk hh.aemeasurable
  refine (((measurable_expNegAFromH_ite A hσ0 hσ1).comp_aemeasurable
    hpair).aestronglyMeasurable).congr ?_
  filter_upwards [hlt] with s hs; simp [sub_pos.mpr hs]

private lemma integrableOn_Ioo_rpow_sub (σ : ℝ) (hσ : σ < 1) (t : ℝ) :
    IntegrableOn (fun s ↦ (t - s) ^ (-σ)) (Set.Ioo 0 t) := by
  simpa using ODE.integrableOn_Ioo_rpow_sub_mul_rpow hσ neg_one_lt_zero t

private lemma integral_Ioo_rpow_sub {σ t : ℝ} (hσ : σ < 1) (ht : 0 ≤ t) :
    (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ)) = t ^ (1 - σ) / (1 - σ) := by
  have h := ODE.integral_Ioo_rpow_sub_mul_rpow_of_nonneg (γ := 0) hσ le_rfl ht
  simp only [Real.rpow_zero, mul_one, zero_add, add_zero, Real.Gamma_one] at h
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ
  have hG : Real.Gamma (2 - σ) = (1 - σ) * Real.Gamma (1 - σ) := by
    rw [show (2 - σ : ℝ) = (1 - σ) + 1 by ring, Real.Gamma_add_one h1σ.ne']
  rw [h, hG]; field_simp [(Real.Gamma_pos_of_pos h1σ).ne', h1σ.ne']

private lemma integral_Ioo_rpow_sub_Ioo {σ a t : ℝ} (hσ : σ < 1) (hat : a ≤ t) :
    (∫ s in Set.Ioo a t, (t - s) ^ (-σ)) = (t - a) ^ (1 - σ) / (1 - σ) := by
  have hsub : (∫ s in Set.Ioo a t, (t - s) ^ (-σ)) =
      ∫ u in Set.Ioo 0 (t - a), ((t - a) - u) ^ (-σ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hat, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hat)]
    have h := intervalIntegral.integral_comp_add_right
      (f := fun s ↦ (t - s) ^ (-σ)) (a := 0) (b := t - a) a
    rw [zero_add, sub_add_cancel] at h; rw [← h]; congr 1; ext x; congr 1; ring
  rw [hsub, integral_Ioo_rpow_sub hσ (sub_nonneg.mpr hat)]

private lemma integral_Ioo_rpow_sub_mul_exp_le {σ η t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hη : 0 < η) (ht : 0 ≤ t) :
    (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * Real.exp (-η * (t - s))) ≤
      (1 / (1 - σ) + 1) * η ^ (σ - 1) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hsub : (∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * Real.exp (-η * (t - s))) =
      ∫ r in Set.Ioo 0 t, r ^ (-σ) * Real.exp (-η * r) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]
    simpa using intervalIntegral.integral_comp_sub_left
      (f := fun r ↦ r ^ (-σ) * Real.exp (-η * r)) t (a := 0) (b := t)
  rw [hsub]; let a : ℝ := min t η⁻¹
  have ha0 : 0 ≤ a := le_min ht (inv_nonneg.mpr hη.le); have hat : a ≤ t := min_le_left t η⁻¹
  have hrpow_Ioo : ∀ v : ℝ, 0 ≤ v → IntegrableOn (fun r ↦ r ^ (-σ)) (Set.Ioo 0 v) := fun v hv ↦ by
    have h3 : IntervalIntegrable (fun s ↦ (v - s) ^ (-σ)) volume 0 v :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr
        ((integrableOn_Ioo_rpow_sub σ hσ1 v).congr_set_ae Ioo_ae_eq_Ioc.symm)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mp
      (by simpa using h3.comp_sub_left v : IntervalIntegrable (fun r ↦ r ^ (-σ)) volume v 0).symm
      ).congr_set_ae Ioo_ae_eq_Ioc
  have hker_int : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntegrableOn (fun r ↦ r ^ (-σ) * Real.exp (-η * r)) (Set.Ioo u v) := fun u v hu huv ↦ by
    have hsub_int := (hrpow_Ioo v (hu.trans huv)).mono_set (Set.Ioo_subset_Ioo hu le_rfl)
    refine hsub_int.mono' (hsub_int.aestronglyMeasurable.mul
      (continuous_const.mul continuous_id).rexp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := lt_of_le_of_lt hu hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
      (Real.rpow_nonneg hr0.le _)).trans_eq (mul_one _)
  have hsplit : (∫ r in Set.Ioo 0 t, r ^ (-σ) * Real.exp (-η * r)) =
      (∫ r in Set.Ioo 0 a, r ^ (-σ) * Real.exp (-η * r)) +
        ∫ r in Set.Ioo a t, r ^ (-σ) * Real.exp (-η * r) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_of_le ha0, ← intervalIntegral.integral_of_le hat]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0).mpr
        ((hker_int 0 a le_rfl ha0).congr_set_ae Ioo_ae_eq_Ioc.symm))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr
        ((hker_int a t ha0 hat).congr_set_ae Ioo_ae_eq_Ioc.symm))).symm
  have hpart1 : (∫ r in Set.Ioo 0 a, r ^ (-σ) * Real.exp (-η * r)) ≤ 1 / (1 - σ) * η ^ (σ - 1) := by
    have hle := setIntegral_mono_on (hker_int 0 a le_rfl ha0) (hrpow_Ioo a ha0) measurableSet_Ioo
      fun r hr ↦ (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
        (Real.rpow_nonneg hr.1.le _)).trans_eq (mul_one _)
    have heval : (∫ r in Set.Ioo 0 a, r ^ (-σ)) = a ^ (1 - σ) / (1 - σ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha0]
      have h := intervalIntegral.integral_comp_sub_left (f := fun r ↦ r ^ (-σ)) a (a := 0) (b := a)
      simp only [sub_self, sub_zero] at h
      rw [← h, intervalIntegral.integral_of_le ha0, integral_Ioc_eq_integral_Ioo,
        integral_Ioo_rpow_sub hσ1 ha0]
    have hapow : a ^ (1 - σ) ≤ η ^ (σ - 1) :=
      (Real.rpow_le_rpow ha0 (min_le_right t η⁻¹) h1σ.le).trans_eq <| by
        rw [Real.inv_rpow hη.le, ← Real.rpow_neg hη.le]; congr 1; ring
    exact (hle.trans_eq heval).trans <| (div_le_div_of_nonneg_right hapow h1σ.le).trans_eq (by ring)
  have hpart2 : (∫ r in Set.Ioo a t, r ^ (-σ) * Real.exp (-η * r)) ≤ η ^ (σ - 1) := by
    rcases le_or_gt t η⁻¹ with hle | hgt
    · simp only [a, min_eq_left hle, Set.Ioo_self, Measure.restrict_empty, integral_zero_measure]
      exact Real.rpow_nonneg hη.le _
    · have ha_eq : a = η⁻¹ := min_eq_right hgt.le
      have hexp_int : IntegrableOn (fun r ↦ η ^ σ * Real.exp (-η * r)) (Set.Ioo a t) :=
        ((continuous_const.mul
          (continuous_const.mul continuous_id).rexp).integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hle := setIntegral_mono_on (hker_int a t ha0 hat) hexp_int measurableSet_Ioo fun r hr ↦
        mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hη)
          (ha_eq ▸ hr.1.le) (neg_nonpos.mpr hσ0)).trans_eq
          (by rw [Real.inv_rpow hη.le, ← Real.rpow_neg hη.le, neg_neg])) (Real.exp_nonneg _)
      have heval : (∫ r in Set.Ioo a t, Real.exp (-η * r)) =
          (Real.exp (-η * a) - Real.exp (-η * t)) / η := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
          intervalIntegral.integral_comp_mul_left (f := Real.exp) (c := -η)
            (neg_ne_zero.mpr hη.ne'),
          integral_exp, smul_eq_mul, inv_neg, neg_mul, ← div_eq_inv_mul, ← neg_div, neg_sub]
      have hexp_le : (Real.exp (-η * a) - Real.exp (-η * t)) / η ≤ 1 / η :=
        div_le_div_of_nonneg_right
          (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -η * a ≤ 0),
            Real.exp_nonneg (-η * t)]) hη.le
      calc (∫ r in Set.Ioo a t, r ^ (-σ) * Real.exp (-η * r))
          ≤ η ^ σ * ∫ r in Set.Ioo a t, Real.exp (-η * r) := hle.trans_eq (integral_const_mul _ _)
        _ ≤ η ^ σ * (1 / η) := by rw [heval]; gcongr
        _ = η ^ (σ - 1) := by rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hη, sub_eq_add_neg]
  rw [hsplit]; linarith

private lemma integrableOn_volterra_of_bdd (A : DiscretePositiveOperator H) {σ T M : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {h : ℝ → H}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc 0 T)))
    (hh_bdd : ∀ s ∈ Set.Icc 0 T, ‖h s‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (fun s ↦ expNegAFromH A σ (t - s) (h s)) (Set.Ioo 0 t) := by
  have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  refine ((integrableOn_Ioo_rpow_sub σ hσ1 t).const_mul (2 * max M 0)).mono'
    (aestronglyMeasurable_expNegAFromH_comp_measure A hσ0 hσ1
      (hh_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hs.2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    (mul_le_mul (norm_expNegAFromH_le_two A hσ0 hσ1 hts)
      ((hh_bdd s (hsub hs)).trans (le_max_left M 0)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)

private lemma intervalIntegrable_volterra_of_bdd (A : DiscretePositiveOperator H) {σ T M : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {h : ℝ → H}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc 0 T)))
    (hh_bdd : ∀ s ∈ Set.Icc 0 T, ‖h s‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ expNegAFromH A σ (t - s) (h s)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    ((integrableOn_volterra_of_bdd A hσ0 hσ1 hh_meas hh_bdd ht).congr_set_ae Ioo_ae_eq_Ioc.symm)

private lemma norm_integral_volterra_sub_le (A : DiscretePositiveOperator H) {σ T M : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {h : ℝ → H}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc 0 T)))
    (hh_bdd : ∀ s ∈ Set.Icc 0 T, ‖h s‖ ≤ M) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    ‖∫ s in a..t, expNegAFromH A σ (t - s) (h s)‖ ≤ 2 * max M 0 * (t - a) ^ (1 - σ) / (1 - σ) := by
  have hint := (integrableOn_volterra_of_bdd A hσ0 hσ1 hh_meas hh_bdd ⟨ha.trans hat, ht⟩).mono_set
    (Set.Ioo_subset_Ioo ha le_rfl)
  rw [intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
  calc _ ≤ ∫ s in Set.Ioo a t, ‖expNegAFromH A σ (t - s) (h s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioo a t, (2 * max M 0) * (t - s) ^ (-σ) := setIntegral_mono_on hint.norm
        (((integrableOn_Ioo_rpow_sub σ hσ1 t).mono_set (Set.Ioo_subset_Ioo ha le_rfl)).const_mul _)
        measurableSet_Ioo fun s hs ↦ by
          have hts : 0 < t - s := sub_pos.mpr hs.2
          exact (ContinuousLinearMap.le_opNorm _ _).trans <|
            (mul_le_mul (norm_expNegAFromH_le_two A hσ0 hσ1 hts)
              ((hh_bdd s ⟨ha.trans hs.1.le, hs.2.le.trans ht⟩).trans (le_max_left M 0))
              (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = 2 * max M 0 * (t - a) ^ (1 - σ) / (1 - σ) := by
        rw [integral_const_mul, integral_Ioo_rpow_sub_Ioo hσ1 hat]; ring

private lemma continuousOn_volterra_base (A : DiscretePositiveOperator H) {σ T M : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {h : ℝ → H}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc 0 T)))
    (hh_bdd : ∀ s ∈ Set.Icc 0 T, ‖h s‖ ≤ M) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, expNegAFromH A σ (t - s) (h s)) (Set.Icc 0 T) := by
  let M' : ℝ := max M 0; have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have htend : Tendsto (fun t : ℝ ↦ 2 * M' * t ^ (1 - σ) / (1 - σ)) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (1 - σ)) (𝓝[≥] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 - σ))) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1σ.le) 0 Set.self_mem_Ici
    rw [Real.zero_rpow h1σ.ne'] at h1; simpa using (h1.const_mul (2 * M')).div_const (1 - σ)
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases eq_or_lt_of_le ht₀.1 with h0 | ht₀_pos
  · obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
    refine ⟨δ, hδ, fun t ht htdist ↦ ?_⟩
    rw [← h0, intervalIntegral.integral_same, dist_zero_right]
    have ht1 : 0 ≤ t := ht.1; have hlt := hδ_lt ht1 (by simpa [← h0] using htdist)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hb := norm_integral_volterra_sub_le A hσ0 hσ1 hh_meas hh_bdd le_rfl ht1 ht.2
    rw [sub_zero] at hb; exact hb.trans_lt hlt
  · obtain ⟨η₀, hη₀, hη₀_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (ε / 3) (by positivity)
    let δ : ℝ := min (t₀ / 2) (η₀ / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos) (by positivity)
    have htail_lt : 2 * M' * (2 * δ) ^ (1 - σ) / (1 - σ) < ε / 3 := by
      have hlt := hη₀_lt (by positivity : (0 : ℝ) ≤ 2 * δ)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
              (by linarith))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    let a : ℝ := t₀ - δ; have ha0 : 0 ≤ a := by linarith [min_le_left (t₀ / 2) (η₀ / 4)]
    have hat₀ : a ≤ t₀ := by linarith
    have hsub_aT : Set.Ioc 0 a ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.trans (hat₀.trans ht₀.2)⟩
    have hdom_tend : Tendsto (fun t : ℝ ↦ ∫ s in Set.Ioc 0 a, expNegAFromH A σ (t - s) (h s))
        (𝓝 t₀) (𝓝 (∫ s in Set.Ioc 0 a, expNegAFromH A σ (t₀ - s) (h s))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * (δ / 2) ^ (-σ) * M') ?_ ?_ (integrableOn_const (by simp)) ?_
      · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ_pos)] with t ht
        refine aestronglyMeasurable_expNegAFromH_comp_measure A hσ0 hσ1
          (hh_meas.mono_measure (Measure.restrict_mono hsub_aT le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        linarith [(abs_lt.mp (Real.dist_eq t t₀ ▸ Metric.mem_ball.mp ht)).1, hs.2]
      · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ_pos)] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hts_ge : δ / 2 ≤ t - s := by
          linarith [(abs_lt.mp (Real.dist_eq t t₀ ▸ Metric.mem_ball.mp ht)).1, hs.2]
        have hrp := Real.rpow_le_rpow_of_nonpos (half_pos hδ_pos) hts_ge (neg_nonpos.mpr hσ0)
        exact (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul
          ((norm_expNegAFromH_le_two A hσ0 hσ1 (lt_of_lt_of_le (half_pos hδ_pos) hts_ge)).trans
            (by linarith)) ((hh_bdd s (hsub_aT hs)).trans (le_max_left M 0)) (norm_nonneg _)
          (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have ht₀s : 0 < t₀ - s := by linarith [hs.2]
        exact ((continuousOn_expNegAFromH_apply A σ (h s) (t₀ - s) ht₀s).continuousAt
          (Ioi_mem_nhds ht₀s)).tendsto.comp ((continuous_id.sub continuous_const).tendsto t₀)
    obtain ⟨η, hη_pos, hη_lt⟩ :=
      Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hdom_tend (ε / 3) (by linarith))
    refine ⟨min η (δ / 2), lt_min hη_pos (half_pos hδ_pos), fun t ht htdist ↦ ?_⟩
    have ht_δ : |t - t₀| < δ / 2 := by simpa [Real.dist_eq] using htdist.trans_le (min_le_right _ _)
    have hat : a ≤ t := by linarith [(abs_lt.mp ht_δ).1]
    have hsplit_of : ∀ {r : ℝ}, r ∈ Set.Icc 0 T → a ≤ r →
        (∫ s in (0 : ℝ)..r, expNegAFromH A σ (r - s) (h s)) =
          (∫ s in (0 : ℝ)..a, expNegAFromH A σ (r - s) (h s)) +
            ∫ s in a..r, expNegAFromH A σ (r - s) (h s) := fun hr har ↦
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_volterra_of_bdd A hσ0 hσ1 hh_meas hh_bdd hr).mono_set
          (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ha0, har⟩))))
        ((intervalIntegrable_volterra_of_bdd A hσ0 hσ1 hh_meas hh_bdd hr).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ha0, har⟩))))).symm
    have hmain : ‖(∫ s in (0 : ℝ)..a, expNegAFromH A σ (t - s) (h s)) -
        (∫ s in (0 : ℝ)..a, expNegAFromH A σ (t₀ - s) (h s))‖ < ε / 3 := by
      rw [intervalIntegral.integral_of_le ha0, intervalIntegral.integral_of_le ha0, ← dist_eq_norm]
      exact hη_lt (htdist.trans_le (min_le_left _ _))
    have htail_of : ∀ {r : ℝ}, r ∈ Set.Icc 0 T → a ≤ r → r - a ≤ 2 * δ →
        ‖∫ s in a..r, expNegAFromH A σ (r - s) (h s)‖ < ε / 3 := fun hr har hra ↦
      (norm_integral_volterra_sub_le A hσ0 hσ1 hh_meas hh_bdd ha0 har hr.2).trans_lt <|
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr har) hra h1σ.le) (by positivity)) h1σ.le).trans_lt
          htail_lt
    rw [dist_eq_norm, hsplit_of ht hat, hsplit_of ht₀ hat₀,
      show ∀ x₁ x₂ y₁ y₂ : FractionalPowerSpace A σ,
        (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) from fun _ _ _ _ ↦ by abel]
    have h1 := htail_of ht hat (by linarith [(abs_lt.mp ht_δ).2])
    have h2 := htail_of ht₀ hat₀ (by linarith)
    linarith [norm_add_le
      ((∫ s in (0 : ℝ)..a, expNegAFromH A σ (t - s) (h s)) -
        ∫ s in (0 : ℝ)..a, expNegAFromH A σ (t₀ - s) (h s))
      ((∫ s in a..t, expNegAFromH A σ (t - s) (h s)) -
        ∫ s in a..t₀, expNegAFromH A σ (t₀ - s) (h s)),
      norm_sub_le (∫ s in a..t, expNegAFromH A σ (t - s) (h s))
        (∫ s in a..t₀, expNegAFromH A σ (t₀ - s) (h s))]

private noncomputable def volterraOp (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ) (x : FractionalPowerSpace A σ)
    (u : ℝ → FractionalPowerSpace A σ) (t : ℝ) : FractionalPowerSpace A σ :=
  Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t x +
    ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
      expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u s))

private lemma volterraScaled_data {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {u : ℝ → FractionalPowerSpace A σ}
    (hu : ContinuousOn u (Set.Icc 0 T)) :
    let h : ℝ → H := fun s ↦ Real.exp (-(∫ r in (0 : ℝ)..s, z r)) • conjDriftVal (z s) F (u s)
    AEStronglyMeasurable h (volume.restrict (Set.Icc 0 T)) ∧ ∃ M, ∀ s ∈ Set.Icc 0 T, ‖h s‖ ≤ M := by
  have _ : SecondCountableTopology H := secondCountable_of_discretePositiveOperator A
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  have hZ := continuous_intervalIntegral_of_bdd hz
  have hG : AEStronglyMeasurable (fun s ↦ conjDriftVal (z s) F (u s))
      (volume.restrict (Set.Icc 0 T)) :=
    ((continuous_conjDriftVal hF).measurable.comp_aemeasurable
      (hz.measurable.aemeasurable.prodMk
        (hu.aestronglyMeasurable measurableSet_Icc).aemeasurable)).aestronglyMeasurable
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hZ.neg).continuousOn
  refine ⟨((Real.continuous_exp.comp hZ.neg).aestronglyMeasurable).smul hG,
    Me * (L * max Mu 0), fun s hs ↦ ?_⟩
  rw [norm_smul]
  exact (mul_le_mul (hMe s hs) (norm_conjDriftVal_le hF _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (hMe s hs))).trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hMu s hs).trans (le_max_left Mu 0)) hF.L_pos.le)
      ((norm_nonneg _).trans (hMe s hs))

private lemma continuousOn_volterraOp {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ)
    {u : ℝ → FractionalPowerSpace A σ} (hu : ContinuousOn u (Set.Icc 0 T)) :
    ContinuousOn (volterraOp A σ F z x u) (Set.Icc 0 T) := by
  have hZ := continuous_intervalIntegral_of_bdd hz
  have h1 : ContinuousOn (fun t ↦ Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t x)
      (Set.Icc 0 T) :=
    (Real.continuous_exp.comp hZ).continuousOn.smul <|
      ((continuous_expNegAOnFrac_apply A σ x).comp continuous_real_toNNReal).continuousOn.congr
        fun t ht ↦ by simp [Real.coe_toNNReal t ht.1]
  obtain ⟨hh_meas, M, hh_bdd⟩ := volterraScaled_data hF hz hu
  refine (h1.add ((Real.continuous_exp.comp hZ).continuousOn.smul
    (continuousOn_volterra_base A hF.σ_nonneg hF.σ_lt_one hh_meas hh_bdd))).congr fun t _ ↦ ?_
  dsimp [volterraOp]; congr 1; rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_smul, smul_smul, ← Real.exp_add, ← sub_eq_add_neg, intervalIntegral_eq_sub hz s t]

private lemma integrableOn_volterraTerm {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {u : ℝ → FractionalPowerSpace A σ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (fun s ↦ Real.exp (∫ r in s..t, z r) •
      expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u s))) (Set.Ioo 0 t) := by
  obtain ⟨hh_meas, M, hh_bdd⟩ := volterraScaled_data hF hz hu
  refine ((integrableOn_volterra_of_bdd A hF.σ_nonneg hF.σ_lt_one hh_meas hh_bdd ht).smul
    (Real.exp (∫ r in (0 : ℝ)..t, z r))).congr (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [map_smul, smul_smul, ← Real.exp_add, ← sub_eq_add_neg, intervalIntegral_eq_sub hz s t]

private lemma integrableOn_volterraTerm_sub {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {u₁ u₂ : ℝ → FractionalPowerSpace A σ}
    (hu₁ : ContinuousOn u₁ (Set.Icc 0 T)) (hu₂ : ContinuousOn u₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (fun s ↦ Real.exp (∫ r in s..t, z r) •
      expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u₁ s) - conjDriftVal (z s) F (u₂ s)))
      (Set.Ioo 0 t) :=
  ((integrableOn_volterraTerm hF hz hu₁ ht).sub (integrableOn_volterraTerm hF hz hu₂ ht)).congr
    (Eventually.of_forall fun s ↦ by dsimp only [Pi.sub_apply]; rw [← smul_sub, ← map_sub])

private lemma integral_volterra_sub_eq {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {u₁ u₂ : ℝ → FractionalPowerSpace A σ}
    (hu₁ : ContinuousOn u₁ (Set.Icc 0 T)) (hu₂ : ContinuousOn u₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u₁ s))) -
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u₂ s))) =
      ∫ s in Set.Ioo 0 t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u₁ s) - conjDriftVal (z s) F (u₂ s)) := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_sub (integrableOn_volterraTerm hF hz hu₁ ht)
      (integrableOn_volterraTerm hF hz hu₂ ht)]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [← smul_sub, ← map_sub]

/-! ### 4. Mild Solution Well-Posedness, Uniqueness, Global Patching, and Cocycle -/

/-- Mild solution of the conjugated evolution equation on `[0, T]` with scalar path `z` and
initial value `x ∈ H^σ`. -/
def IsPathMildSolOn (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ) (T : ℝ)
    (x : FractionalPowerSpace A σ) (u : ℝ → FractionalPowerSpace A σ) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
    u t = Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t x +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u s))

lemma isPathMildSolOn_def (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ) (T : ℝ)
    (x : FractionalPowerSpace A σ) (u : ℝ → FractionalPowerSpace A σ) :
    IsPathMildSolOn A σ F z T x u ↔ ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
      u t = Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
          expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u s)) := by rfl

/-- Global mild solution of the conjugated evolution equation on `[0, ∞)`. -/
def IsGlobalPathMildSol (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ)
    (x : FractionalPowerSpace A σ) (u : ℝ → FractionalPowerSpace A σ) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
    u t = Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t x +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u s))

lemma isGlobalPathMildSol_def (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ)
    (x : FractionalPowerSpace A σ) (u : ℝ → FractionalPowerSpace A σ) :
    IsGlobalPathMildSol A σ F z x u ↔ ContinuousOn u (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
      u t = Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
          expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u s)) := by rfl

lemma IsGlobalPathMildSol.on_Icc {A : DiscretePositiveOperator H} {σ : ℝ}
    {F : FractionalPowerSpace A σ → H} {z : ℝ → ℝ} {x : FractionalPowerSpace A σ}
    {u : ℝ → FractionalPowerSpace A σ} (hu : IsGlobalPathMildSol A σ F z x u) (T : ℝ) :
    IsPathMildSolOn A σ F z T x u := ⟨hu.1.mono fun _ ht ↦ ht.1, fun t ht ↦ hu.2 t ht.1⟩

lemma IsPathMildSolOn.mono {A : DiscretePositiveOperator H} {σ T₁ T₂ : ℝ}
    {F : FractionalPowerSpace A σ → H} {z : ℝ → ℝ} {x : FractionalPowerSpace A σ}
    {u : ℝ → FractionalPowerSpace A σ} (hu : IsPathMildSolOn A σ F z T₂ x u) (hT : T₁ ≤ T₂) :
    IsPathMildSolOn A σ F z T₁ x u :=
  ⟨hu.1.mono (Set.Icc_subset_Icc_right hT), fun t ht ↦ hu.2 t (Set.Icc_subset_Icc_right hT ht)⟩

private lemma norm_sub_le_exp_of_isPathMildSolOn {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {x₁ x₂ : FractionalPowerSpace A σ}
    {u₁ u₂ : ℝ → FractionalPowerSpace A σ}
    (hu₁ : IsPathMildSolOn A σ F z T x₁ u₁) (hu₂ : IsPathMildSolOn A σ F z T x₂ u₂) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u₁ t - u₂ t‖ ≤
        Real.exp (∫ r in (0 : ℝ)..T, |z r|) * ‖x₁ - x₂‖ * Real.exp (-(A.eig 0 / 2) * t) *
          Real.mittagLefflerOne (1 - σ)
            (2 * L * Real.exp (∫ r in (0 : ℝ)..T, |z r|) * Real.Gamma (1 - σ) * t ^ (1 - σ)) := by
  let w : ℝ → ℝ := fun t ↦ ‖u₁ t - u₂ t‖
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := (hu₁.1.sub hu₂.1).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  let Z : ℝ := ∫ r in (0 : ℝ)..T, |z r|; let κ : ℝ := A.eig 0 / 2
  have hκ : 0 < κ := half_pos (A.eig_pos 0); have hL := hF.L_pos
  refine ODE.le_mul_mittagLefflerOne_of_le_add_exp_singularIntegral
    (κ := κ) (a := Real.exp Z * ‖x₁ - x₂‖) (b := 2 * L * Real.exp Z) (M := M)
    hF.σ_lt_one (by positivity) (hw_cont.aestronglyMeasurable measurableSet_Icc)
    (fun _ _ ↦ norm_nonneg _)
    (fun t ht ↦ by simpa [w, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM t ht)
    (fun t ht ↦ ?_)
  have hdiff : u₁ t - u₂ t = Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t (x₁ - x₂) +
      ∫ s in Set.Ioo 0 t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u₁ s) - conjDriftVal (z s) F (u₂ s)) := by
    rw [hu₁.2 t ht, hu₂.2 t ht, ← integral_volterra_sub_eq hF hz hu₁.1 hu₂.1 ht, map_sub, smul_sub]
    abel
  have h1 : ‖Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t (x₁ - x₂)‖ ≤
      Real.exp Z * ‖x₁ - x₂‖ * Real.exp (-κ * t) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsemi : ‖expNegAOnFrac A σ t (x₁ - x₂)‖ ≤ Real.exp (-κ * t) * ‖x₁ - x₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
        ((norm_expNegAOnFrac_le A σ ht.1).trans
          (Real.exp_le_exp.mpr (by dsimp [κ]; nlinarith [A.eig_pos 0, ht.1]))) (norm_nonneg _)
    exact (mul_le_mul (exp_intervalIntegral_le hz le_rfl ht.1 ht.2) hsemi (norm_nonneg _)
      (Real.exp_nonneg _)).trans_eq (by ring)
  have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hrhs_int : IntegrableOn
      (fun s ↦ (2 * L * Real.exp Z) * ((t - s) ^ (-σ) * Real.exp (-κ * (t - s)) * w s))
      (Set.Ioo 0 t) := by
    refine ((ODE.integrableOn_Ioo_rpow_sub_of_bdd hF.σ_lt_one
      (hw_cont.aestronglyMeasurable measurableSet_Icc)
      (fun s hs ↦ by simpa [w, Real.norm_eq_abs] using hM s hs) ht).const_mul
      (2 * L * Real.exp Z)).mono'
      ((((integrableOn_Ioo_rpow_sub σ hF.σ_lt_one t).aestronglyMeasurable.mul
        ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.aestronglyMeasurable)).mul
        ((hw_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono hsub le_rfl))).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2; have hws : 0 ≤ w s := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1e := (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith : -κ * (t - s) ≤ 0))
      (Real.rpow_nonneg hts.le (-σ))).trans_eq (mul_one _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1e hws) (by positivity)
  have h2 : ‖∫ s in Set.Ioo 0 t, Real.exp (∫ r in s..t, z r) •
      expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u₁ s) - conjDriftVal (z s) F (u₂ s))‖ ≤
      (2 * L * Real.exp Z) *
        ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * Real.exp (-κ * (t - s)) * w s := by
    calc _ ≤ ∫ s in Set.Ioo 0 t, ‖Real.exp (∫ r in s..t, z r) • expNegAFromH A σ (t - s)
              (conjDriftVal (z s) F (u₁ s) - conjDriftVal (z s) F (u₂ s))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioo 0 t,
            (2 * L * Real.exp Z) * ((t - s) ^ (-σ) * Real.exp (-κ * (t - s)) * w s) :=
          setIntegral_mono_on (integrableOn_volterraTerm_sub hF hz hu₁.1 hu₂.1 ht).norm hrhs_int
            measurableSet_Ioo fun s hs ↦ by
              have hts : 0 < t - s := sub_pos.mpr hs.2
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul (exp_intervalIntegral_le hz hs.1.le hs.2.le ht.2)
                ((ContinuousLinearMap.le_opNorm _ _).trans <|
                  mul_le_mul (norm_expNegAFromH_le A hF.σ_nonneg hF.σ_lt_one hts)
                    (norm_conjDriftVal_sub_same_le hF _ _ _) (norm_nonneg _) (by positivity))
                (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
      _ = _ := integral_const_mul _ _
  change ‖u₁ t - u₂ t‖ ≤ _; rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Uniqueness of mild solutions on `[0, T]` via Henry's singular Gronwall inequality. -/
theorem eq_on_Icc_of_isPathMildSolOn {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {x : FractionalPowerSpace A σ}
    {u₁ u₂ : ℝ → FractionalPowerSpace A σ}
    (hu₁ : IsPathMildSolOn A σ F z T x u₁) (hu₂ : IsPathMildSolOn A σ F z T x u₂) :
    ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t := fun t ht ↦ by
  have hle := norm_sub_le_exp_of_isPathMildSolOn hF hz hu₁ hu₂ t ht
  simp only [sub_self, norm_zero, mul_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

private noncomputable def picardIter (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ) (x : FractionalPowerSpace A σ) :
    ℕ → ℝ → FractionalPowerSpace A σ
  | 0, _ => 0
  | n + 1, t => volterraOp A σ F z x (picardIter A σ F z x n) t

private lemma exists_isPathMildSolOn_and_picard {A : DiscretePositiveOperator H} {σ L T : ℝ}
    (hT : 0 ≤ T) {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {z : ℝ → ℝ} (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) :
    ∃ u : ℝ → FractionalPowerSpace A σ, IsPathMildSolOn A σ F z T x u ∧
      ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ picardIter A σ F z x n t) atTop (𝓝 (u t)) := by
  have _ : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp : ℝ → Set.Icc (0 : ℝ) T := fun s ↦
    ⟨min (max s 0) T, ⟨le_min (le_max_right s 0) hT, min_le_right _ T⟩⟩
  have hclamp_cont : Continuous clamp :=
    ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
  have hclamp_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) T), clamp s = ⟨s, hs⟩ := fun s hs ↦
    Subtype.ext (by simp [clamp, max_eq_left hs.1, min_eq_left hs.2])
  let Z : ℝ := ∫ r in (0 : ℝ)..T, |z r|
  have h1σ : 0 < 1 - σ := sub_pos.mpr hF.σ_lt_one; have hL := hF.L_pos
  let C₀ : ℝ := 2 * L * Real.exp Z * (1 / (1 - σ) + 1); have hC₀_pos : 0 < C₀ := by positivity
  let η : ℝ := max 1 ((2 * C₀) ^ (1 / (1 - σ)))
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_c : ∀ r (y : FractionalPowerSpace A σ),
      Real.exp (η * r) • (Real.exp (-η * r) • y) = y := fun r y ↦ by
    rw [smul_smul, ← Real.exp_add, show η * r + -η * r = 0 by ring, Real.exp_zero, one_smul]
  have hη_bound : C₀ * η ^ (σ - 1) ≤ 1 / 2 := by
    have hpow : 2 * C₀ ≤ η ^ (1 - σ) := by
      calc 2 * C₀ = ((2 * C₀) ^ (1 / (1 - σ))) ^ (1 - σ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1σ.ne', Real.rpow_one]
        _ ≤ η ^ (1 - σ) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) h1σ.le
    rw [show η ^ (σ - 1) = (η ^ (1 - σ))⁻¹ by rw [← Real.rpow_neg hη_pos.le]; congr 1; ring,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hη_pos _) zero_lt_two]; linarith
  let extU : (Set.Icc (0 : ℝ) T →ᵇ FractionalPowerSpace A σ) → ℝ → FractionalPowerSpace A σ :=
    fun v s ↦ Real.exp (η * s) • v (clamp s)
  have hextU_cont : ∀ v, ContinuousOn (extU v) (Set.Icc 0 T) := fun v ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (v.continuous.comp hclamp_cont)).continuousOn
  let Ψ : (Set.Icc (0 : ℝ) T →ᵇ FractionalPowerSpace A σ) →
      (Set.Icc (0 : ℝ) T →ᵇ FractionalPowerSpace A σ) := fun v ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ Real.exp (-η * t.1) • volterraOp A σ F z x (extU v) t.1,
        ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
          ((continuousOn_volterraOp hF hz x (hextU_cont v)).comp_continuous
            continuous_subtype_val fun t ↦ t.2))⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
    change ‖Real.exp (-η * t.1) • volterraOp A σ F z x (extU v₁) t.1 -
      Real.exp (-η * t.1) • volterraOp A σ F z x (extU v₂) t.1‖ ≤ 1 / 2 * ‖v₁ - v₂‖
    let g s := Real.exp (-η * t.1) • (Real.exp (∫ r in s..t.1, z r) • expNegAFromH A σ (t.1 - s)
      (conjDriftVal (z s) F (extU v₁ s) - conjDriftVal (z s) F (extU v₂ s)))
    have hdiff : Real.exp (-η * t.1) • volterraOp A σ F z x (extU v₁) t.1 -
        Real.exp (-η * t.1) • volterraOp A σ F z x (extU v₂) t.1 = ∫ s in Set.Ioo 0 t.1, g s := by
      rw [← smul_sub]; dsimp only [volterraOp]
      rw [add_sub_add_left_eq_sub,
        integral_volterra_sub_eq hF hz (hextU_cont v₁) (hextU_cont v₂) t.2, ← integral_smul]
    have hint_diff : Integrable g (volume.restrict (Set.Ioo 0 t.1)) :=
      ((integrableOn_volterraTerm_sub hF hz (hextU_cont v₁) (hextU_cont v₂) t.2).smul
        (Real.exp (-η * t.1))).congr (Eventually.of_forall fun _ ↦ rfl)
    let K : ℝ := 2 * L * Real.exp Z * ‖v₁ - v₂‖; have hK_nn : 0 ≤ K := by positivity
    have hker : IntegrableOn (fun s ↦ K * ((t.1 - s) ^ (-σ) * Real.exp (-η * (t.1 - s))))
        (Set.Ioo 0 t.1) := by
      refine ((integrableOn_Ioo_rpow_sub σ hF.σ_lt_one t.1).const_mul K).mono'
        (((integrableOn_Ioo_rpow_sub σ hF.σ_lt_one t.1).aestronglyMeasurable.mul
          (continuous_const.mul (continuous_const.sub continuous_id)).rexp.aestronglyMeasurable
          ).const_mul K) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t.1 - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
          (Real.rpow_nonneg hts.le _)).trans_eq (mul_one _)) hK_nn
    calc _ ≤ ∫ s in Set.Ioo 0 t.1, ‖g s‖ := by rw [hdiff]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioo 0 t.1, K * ((t.1 - s) ^ (-σ) * Real.exp (-η * (t.1 - s))) :=
          setIntegral_mono_on hint_diff.norm hker measurableSet_Ioo fun s hs ↦ by
            have hts : 0 < t.1 - s := sub_pos.mpr hs.2
            have hlip : ‖conjDriftVal (z s) F (extU v₁ s) - conjDriftVal (z s) F (extU v₂ s)‖ ≤
                L * (Real.exp (η * s) * ‖v₁ - v₂‖) := by
              calc _ ≤ L * ‖extU v₁ s - extU v₂ s‖ := norm_conjDriftVal_sub_same_le hF _ _ _
                _ = L * (Real.exp (η * s) * ‖(v₁ - v₂) (clamp s)‖) := by
                    dsimp [extU]; rw [← smul_sub, norm_smul, Real.norm_eq_abs,
                      abs_of_pos (Real.exp_pos _)]; rfl
                _ ≤ L * (Real.exp (η * s) * ‖v₁ - v₂‖) := by
                    gcongr; exact BoundedContinuousFunction.norm_coe_le_norm (v₁ - v₂) (clamp s)
            dsimp only [g]; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            calc Real.exp (-η * t.1) * (Real.exp (∫ r in s..t.1, z r) *
                  ‖expNegAFromH A σ (t.1 - s) _‖)
                ≤ Real.exp (-η * t.1) * (Real.exp Z * ((2 * (t.1 - s) ^ (-σ)) *
                    (L * (Real.exp (η * s) * ‖v₁ - v₂‖)))) := mul_le_mul_of_nonneg_left
                    (mul_le_mul (exp_intervalIntegral_le hz hs.1.le hs.2.le t.2.2)
                      ((ContinuousLinearMap.le_opNorm _ _).trans <|
                        mul_le_mul (norm_expNegAFromH_le_two A hF.σ_nonneg hF.σ_lt_one hts) hlip
                          (norm_nonneg _) (by positivity))
                      (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
              _ = K * ((t.1 - s) ^ (-σ) * (Real.exp (-η * t.1) * Real.exp (η * s))) := by
                  dsimp [K]; ring
              _ = K * ((t.1 - s) ^ (-σ) * Real.exp (-η * (t.1 - s))) := by
                  rw [← Real.exp_add]; congr 3; ring
      _ = K * ∫ s in Set.Ioo 0 t.1, (t.1 - s) ^ (-σ) * Real.exp (-η * (t.1 - s)) :=
          integral_const_mul _ _
      _ ≤ K * ((1 / (1 - σ) + 1) * η ^ (σ - 1)) := mul_le_mul_of_nonneg_left
          (integral_Ioo_rpow_sub_mul_exp_le hF.σ_nonneg hF.σ_lt_one hη_pos t.2.1) hK_nn
      _ = (C₀ * η ^ (σ - 1)) * ‖v₁ - v₂‖ := by dsimp [K, C₀]; ring
      _ ≤ 1 / 2 * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hη_bound (norm_nonneg _)
  obtain ⟨vstar, hv_fix, hv_tend, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  let u : ℝ → FractionalPowerSpace A σ := extU vstar
  have hu_sol : IsPathMildSolOn A σ F z T x u := ⟨hextU_cont vstar, fun t ht ↦ by
    have hfix_t := congrArg (fun f : Set.Icc (0 : ℝ) T →ᵇ _ ↦ f ⟨t, ht⟩) hv_fix
    change Real.exp (-η * t) • volterraOp A σ F z x u t = vstar ⟨t, ht⟩ at hfix_t
    have hmul := congrArg (Real.exp (η * t) • ·) hfix_t
    rw [hexp_c] at hmul; simpa [u, extU, hclamp_eq t ht, volterraOp] using hmul.symm⟩
  have hiter_eq : ∀ (n : ℕ) (t : Set.Icc (0 : ℝ) T),
      (Ψ^[n] 0) t = Real.exp (-η * t.1) • picardIter A σ F z x n t.1 := by
    intro n; induction n with
    | zero => intro t; simp [picardIter]
    | succ n ih =>
      intro t; rw [Function.iterate_succ_apply']
      change Real.exp (-η * t.1) • volterraOp A σ F z x (extU (Ψ^[n] 0)) t.1 =
        Real.exp (-η * t.1) • volterraOp A σ F z x (picardIter A σ F z x n) t.1
      congr 1; dsimp [volterraOp]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.2.1] at hs; have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [show extU (Ψ^[n] 0) s = picardIter A σ F z x n s by
        dsimp [extU]; rw [hclamp_eq s hs_mem, ih ⟨s, hs_mem⟩, hexp_c]]
  refine ⟨u, hu_sol, fun t ht ↦ ?_⟩
  have hpt : Tendsto (fun n ↦ (Ψ^[n] 0) ⟨t, ht⟩) atTop (𝓝 (vstar ⟨t, ht⟩)) := by
    rw [Metric.tendsto_nhds] at hv_tend ⊢; intro ε hε
    exact (hv_tend ε hε).mono fun n hn ↦ by
      rw [dist_eq_norm] at hn ⊢
      exact (BoundedContinuousFunction.norm_coe_le_norm ((Ψ^[n] 0) - vstar) ⟨t, ht⟩).trans_lt hn
  simpa [u, extU, hclamp_eq t ht] using (hpt.const_smul (Real.exp (η * t))).congr'
    (Eventually.of_forall fun n ↦ by rw [hiter_eq n ⟨t, ht⟩, hexp_c])

/-- Existence of a mild solution on `[0, T]` for every `T : ℝ`. -/
theorem exists_isPathMildSolOn {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (T : ℝ) (x : FractionalPowerSpace A σ) :
    ∃ u : ℝ → FractionalPowerSpace A σ, IsPathMildSolOn A σ F z T x u := by
  by_cases hT : 0 ≤ T
  · obtain ⟨u, hu, _⟩ := exists_isPathMildSolOn_and_picard hT hF hz x; exact ⟨u, hu⟩
  · refine ⟨fun _ ↦ x, ?_, fun t ht ↦ absurd (ht.1.trans ht.2) hT⟩
    rw [Set.Icc_eq_empty hT]; exact continuousOn_empty _

/-- Global existence of a mild solution on `[0, ∞)` by patching local solutions on `[0, n]`. -/
theorem exists_isGlobalPathMildSol {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) :
    ∃ u : ℝ → FractionalPowerSpace A σ, IsGlobalPathMildSol A σ F z x u := by
  let loc (n : ℕ) := (exists_isPathMildSolOn hF hz (n : ℝ) x).choose
  have hloc : ∀ n : ℕ, IsPathMildSolOn A σ F z (n : ℝ) x (loc n) := fun n ↦
    (exists_isPathMildSolOn hF hz (n : ℝ) x).choose_spec
  let u (t : ℝ) := loc (Nat.floor (max t 0) + 1) t
  have hu_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) N → u t = loc N t := fun N t ht ↦ by
    let k := Nat.floor (max t 0) + 1
    have ht_k : t ∈ Set.Icc (0 : ℝ) k := ⟨ht.1, by
      dsimp [k]; rw [max_eq_left ht.1]; push_cast; exact (Nat.lt_floor_add_one t).le⟩
    rcases le_total k N with h | h
    · exact eq_on_Icc_of_isPathMildSolOn hF hz (hloc k) ((hloc N).mono (Nat.cast_le.mpr h)) t ht_k
    · exact (eq_on_Icc_of_isPathMildSolOn hF hz (hloc N) ((hloc k).mono (Nat.cast_le.mpr h)) t ht
        ).symm
  refine ⟨u, fun t₀ ht₀ ↦ ?_, fun t ht ↦ ?_⟩
  · let N : ℕ := Nat.floor t₀ + 1
    have ht₀_lt : t₀ < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one t₀
    have hnhds : Set.Icc (0 : ℝ) (N : ℝ) ∈ 𝓝[Set.Ici (0 : ℝ)] t₀ :=
      mem_nhdsWithin.mpr ⟨Set.Iio (N : ℝ), isOpen_Iio, ht₀_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
    exact (continuousWithinAt_inter' hnhds).mp
      ((((hloc N).1 t₀ ⟨ht₀, ht₀_lt.le⟩).congr (fun _ hs ↦ hu_eq N hs)
        (hu_eq N ⟨ht₀, ht₀_lt.le⟩)).mono Set.inter_subset_right)
  · let N : ℕ := Nat.floor t + 1
    have htN : t ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
      ⟨ht, by dsimp [N]; push_cast; exact (Nat.lt_floor_add_one t).le⟩
    rw [hu_eq N htN, (hloc N).2 t htN]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs; rw [hu_eq N ⟨hs.1, hs.2.trans htN.2⟩]

/-- The unique global mild solution $u(t) = u(t; z, x)$ of the conjugated evolution equation on
$[0, \infty)$ (chosen via `Classical.epsilon`). -/
noncomputable def pathMildSol (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ)
    (x : FractionalPowerSpace A σ) (t : ℝ) : FractionalPowerSpace A σ :=
  Classical.epsilon (IsGlobalPathMildSol A σ F z x) t

lemma pathMildSol_def (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (z : ℝ → ℝ)
    (x : FractionalPowerSpace A σ) (t : ℝ) :
    pathMildSol A σ F z x t = Classical.epsilon (IsGlobalPathMildSol A σ F z x) t := by rfl

/-- `pathMildSol` satisfies `IsGlobalPathMildSol`. -/
theorem isGlobalPathMildSol_pathMildSol {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) :
    IsGlobalPathMildSol A σ F z x (pathMildSol A σ F z x) :=
  Classical.epsilon_spec (exists_isGlobalPathMildSol hF hz x)

/-- Any mild solution on `[0, T]` coincides with `pathMildSol` on `[0, T]`. -/
theorem eq_pathMildSol_on_Icc_of_isPathMildSolOn {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {x : FractionalPowerSpace A σ}
    {u : ℝ → FractionalPowerSpace A σ} (hu : IsPathMildSolOn A σ F z T x u) :
    ∀ t ∈ Set.Icc 0 T, u t = pathMildSol A σ F z x t :=
  eq_on_Icc_of_isPathMildSolOn hF hz hu ((isGlobalPathMildSol_pathMildSol hF hz x).on_Icc T)

/-- Any global mild solution coincides with `pathMildSol` on `[0, ∞)`. -/
theorem eq_pathMildSol_of_isGlobalPathMildSol {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {x : FractionalPowerSpace A σ}
    {u : ℝ → FractionalPowerSpace A σ} (hu : IsGlobalPathMildSol A σ F z x u) :
    ∀ t : ℝ, 0 ≤ t → u t = pathMildSol A σ F z x t := fun t ht ↦
  eq_pathMildSol_on_Icc_of_isPathMildSolOn hF hz (hu.on_Icc t) t ⟨ht, le_rfl⟩

/-- Initial condition `pathMildSol A σ F z x 0 = x`. -/
theorem pathMildSol_zero {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) :
    pathMildSol A σ F z x 0 = x := by
  simpa using (isGlobalPathMildSol_pathMildSol hF hz x).2 0 le_rfl

/-- Semigroup / cocycle property of `pathMildSol`: for `s ≥ 0` and `t ≥ 0`,
`pathMildSol A σ F (fun r ↦ z (r + s)) (pathMildSol A σ F z x s) t = pathMildSol A σ F z x (t + s)`.
-/
theorem pathMildSol_add {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pathMildSol A σ F (fun r ↦ z (r + s)) (pathMildSol A σ F z x s) t =
      pathMildSol A σ F z x (t + s) := by
  let u := pathMildSol A σ F z x; have hu := isGlobalPathMildSol_pathMildSol hF hz x
  let v : ℝ → FractionalPowerSpace A σ := fun r ↦ u (r + s)
  let g (T r : ℝ) := Real.exp (∫ ρ in r..T, z ρ) •
    expNegAFromH A σ (T - r) (conjDriftVal (z r) F (u r))
  have hv_sol : IsGlobalPathMildSol A σ F (fun r ↦ z (r + s)) (u s) v := by
    refine ⟨hu.1.comp (continuous_id.add continuous_const).continuousOn
        (fun _ hr ↦ add_nonneg hr hs), fun τ hτ ↦ ?_⟩
    have hτs : 0 ≤ τ + s := add_nonneg hτ hs
    have hint_full : IntervalIntegrable (g (τ + s)) volume 0 (τ + s) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hτs).mpr
        ((integrableOn_volterraTerm hF hz (hu.on_Icc (τ + s)).1 ⟨hτs, le_rfl⟩).congr_set_ae
          Ioo_ae_eq_Ioc.symm)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hs, by linarith⟩))))
      (hint_full.mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hs, by linarith⟩))))).symm
    have hshift_z : ∀ a b : ℝ, (∫ ρ in a..b, z (ρ + s)) = ∫ ρ in (a + s)..(b + s), z ρ :=
      fun _ _ ↦ intervalIntegral.integral_comp_add_right z s
    have hterm1 : Real.exp (∫ ρ in (0 : ℝ)..(τ + s), z ρ) • expNegAOnFrac A σ (τ + s) x +
        (∫ r in (0 : ℝ)..s, g (τ + s) r) =
        Real.exp (∫ ρ in (0 : ℝ)..τ, z (ρ + s)) • expNegAOnFrac A σ τ (u s) := by
      have hcomm : expNegAOnFrac A σ τ (∫ r in (0 : ℝ)..s, g s r) =
          ∫ r in (0 : ℝ)..s, Real.exp (∫ ρ in r..s, z ρ) •
            expNegAFromH A σ (τ + s - r) (conjDriftVal (z r) F (u r)) := by
        rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          ← (expNegAOnFrac A σ τ).integral_comp_comm
            (integrableOn_volterraTerm hF hz (hu.on_Icc s).1 ⟨hs, le_rfl⟩)]
        exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          rw [map_smul, expNegAOnFrac_expNegAFromH A σ hτ (sub_pos.mpr hr.2)]; congr 2; ring
      have hlin : Real.exp (∫ ρ in (0 : ℝ)..τ, z (ρ + s)) • expNegAOnFrac A σ τ (u s) =
          Real.exp (∫ ρ in s..(τ + s), z ρ) •
            (Real.exp (∫ ρ in (0 : ℝ)..s, z ρ) • expNegAOnFrac A σ (τ + s) x +
              ∫ r in (0 : ℝ)..s, Real.exp (∫ ρ in r..s, z ρ) •
                expNegAFromH A σ (τ + s - r) (conjDriftVal (z r) F (u r))) := by
        rw [hshift_z 0 τ, zero_add]; dsimp only [u]; rw [hu.2 s hs, map_add, map_smul, hcomm,
          show (expNegAOnFrac A σ τ) (expNegAOnFrac A σ s x) = expNegAOnFrac A σ (τ + s) x by
            rw [expNegAOnFrac_add A σ hτ hs]; rfl]
      rw [hlin, smul_add, smul_smul, ← Real.exp_add, ← intervalIntegral.integral_smul,
        show (∫ ρ in s..(τ + s), z ρ) + (∫ ρ in (0 : ℝ)..s, z ρ) = ∫ ρ in (0 : ℝ)..(τ + s), z ρ by
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hz.intervalIntegrable 0 s) (hz.intervalIntegrable s (τ + s))]]
      congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [smul_smul, ← Real.exp_add,
        show (∫ ρ in s..(τ + s), z ρ) + (∫ ρ in r..s, z ρ) = ∫ ρ in r..(τ + s), z ρ by
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hz.intervalIntegrable r s) (hz.intervalIntegrable s (τ + s))]]
    have hterm2 : (∫ r in s..(τ + s), g (τ + s) r) =
        ∫ r in (0 : ℝ)..τ, Real.exp (∫ ρ in r..τ, z (ρ + s)) •
          expNegAFromH A σ (τ - r) (conjDriftVal (z (r + s)) F (v r)) := by
      have hcomp := intervalIntegral.integral_comp_add_right (f := g (τ + s)) (a := 0) (b := τ) s
      rw [zero_add] at hcomp; rw [← hcomp]; refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [g, v]; rw [hshift_z r τ, show τ + s - (r + s) = τ - r by ring]
    change u (τ + s) = _
    dsimp only [u]; rw [hu.2 (τ + s) hτs, hsplit, ← add_assoc, hterm1, hterm2]
  exact (eq_pathMildSol_of_isGlobalPathMildSol hF (hz.shift s) hv_sol t ht).symm

/-! ### 5. Deterministic Section 3 Estimates and Spectral Variation of Constants -/

private lemma mittagLefflerOne_mono_nonneg {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.mittagLefflerOne α x ≤ Real.mittagLefflerOne α y :=
  hasSum_le (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy n)
    (Real.Gamma_pos_of_pos (by positivity)).le)
    (Real.mittagLefflerOne_def α x ▸ Real.hasSum_mittagLeffler hα 1 x)
    (Real.mittagLefflerOne_def α y ▸ Real.hasSum_mittagLeffler hα 1 y)

private lemma abs_exp_sub_exp_le_of_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hdiff : 0 ≤ a - b := sub_nonneg.mpr hab
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonneg hdiff]
  calc Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (-(a - b))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp a * (a - b) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(a - b))]) (Real.exp_nonneg _)
    _ ≤ Real.exp M * (a - b) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) hdiff

/-- Explicit Gronwall-Mittag-Leffler growth constant on `[0, T]` with path integral `Z`. -/
noncomputable def pathMildSolGrowthConst (σ L T Z : ℝ) : ℝ :=
  Real.exp Z * Real.mittagLefflerOne (1 - σ)
    (2 * L * Real.exp Z * Real.Gamma (1 - σ) * T ^ (1 - σ))

lemma pathMildSolGrowthConst_def (σ L T Z : ℝ) :
    pathMildSolGrowthConst σ L T Z = Real.exp Z * Real.mittagLefflerOne (1 - σ)
      (2 * L * Real.exp Z * Real.Gamma (1 - σ) * T ^ (1 - σ)) := by rfl

lemma pathMildSolGrowthConst_nonneg {σ L T Z : ℝ} (hσ1 : σ < 1) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    0 ≤ pathMildSolGrowthConst σ L T Z := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hG : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos h1σ
  exact mul_nonneg (Real.exp_nonneg _) (Real.mittagLefflerOne_pos h1σ (by positivity)).le

/-- Deterministic Lipschitz dependence on initial data (sharp exponentially damped form). -/
theorem norm_pathMildSol_sub_x_le_exp {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x₁ x₂ : FractionalPowerSpace A σ) :
    ∀ t ∈ Set.Icc 0 T,
      ‖pathMildSol A σ F z x₁ t - pathMildSol A σ F z x₂ t‖ ≤
        Real.exp (∫ r in (0 : ℝ)..T, |z r|) * ‖x₁ - x₂‖ * Real.exp (-(A.eig 0 / 2) * t) *
          Real.mittagLefflerOne (1 - σ)
            (2 * L * Real.exp (∫ r in (0 : ℝ)..T, |z r|) * Real.Gamma (1 - σ) * t ^ (1 - σ)) :=
  norm_sub_le_exp_of_isPathMildSolOn hF hz ((isGlobalPathMildSol_pathMildSol hF hz x₁).on_Icc T)
    ((isGlobalPathMildSol_pathMildSol hF hz x₂).on_Icc T)

/-- Deterministic Lipschitz dependence on initial data (uniform bound on `[0, T]`). -/
theorem norm_pathMildSol_sub_x_le {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x₁ x₂ : FractionalPowerSpace A σ) :
    ∀ t ∈ Set.Icc 0 T,
      ‖pathMildSol A σ F z x₁ t - pathMildSol A σ F z x₂ t‖ ≤
        pathMildSolGrowthConst σ L T (∫ r in (0 : ℝ)..T, |z r|) * ‖x₁ - x₂‖ := fun t ht ↦ by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hF.σ_lt_one; have hL := hF.L_pos; have ht_nn : 0 ≤ t := ht.1
  have hG : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos h1σ
  have hexp : Real.exp (-(A.eig 0 / 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [A.eig_pos 0, ht.1])
  have hml := mittagLefflerOne_mono_nonneg h1σ (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 h1σ.le)
      (by positivity : 0 ≤ 2 * L * Real.exp (∫ r in (0 : ℝ)..T, |z r|) * Real.Gamma (1 - σ)))
  calc _ ≤ _ := norm_pathMildSol_sub_x_le_exp hF hz x₁ x₂ t ht
    _ ≤ Real.exp (∫ r in (0 : ℝ)..T, |z r|) * ‖x₁ - x₂‖ * 1 * Real.mittagLefflerOne (1 - σ)
          (2 * L * Real.exp (∫ r in (0 : ℝ)..T, |z r|) * Real.Gamma (1 - σ) * T ^ (1 - σ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hml
          (Real.mittagLefflerOne_pos h1σ (by positivity)).le (by positivity)
    _ = _ := by rw [pathMildSolGrowthConst_def]; ring

private lemma pathMildSol_zero_init {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) {t : ℝ} (ht : 0 ≤ t) :
    pathMildSol A σ F z 0 t = 0 :=
  (eq_pathMildSol_of_isGlobalPathMildSol hF hz
    ⟨continuousOn_const, fun _ _ ↦ by simp [conjDriftVal_def, hF.map_zero]⟩ t ht).symm

/-- Deterministic Lemma 3.3 (`\label{lem:3-3.3}`): uniform $H^\sigma$ norm bound on `[0, T]`. -/
theorem norm_pathMildSol_le {A : DiscretePositiveOperator H} {σ L T : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) :
    ∀ t ∈ Set.Icc 0 T,
      ‖pathMildSol A σ F z x t‖ ≤
        pathMildSolGrowthConst σ L T (∫ r in (0 : ℝ)..T, |z r|) * ‖x‖ := fun t ht ↦ by
  simpa [pathMildSol_zero_init hF hz ht.1] using norm_pathMildSol_sub_x_le hF hz x 0 t ht

/-- Explicit perturbation constant for Deterministic Lemma 3.4 on `[0, T]`. -/
noncomputable def pathMildSolPerturbConst (σ L T xNorm Z₁ Z₂ : ℝ) : ℝ :=
  let M₂ := pathMildSolGrowthConst σ L T Z₂ * xNorm
  let E := Real.exp (max Z₁ Z₂)
  (E * T * xNorm + 2 * L * M₂ * T ^ (1 - σ) / (1 - σ) * (E * T + 2 * Real.exp Z₁)) *
    Real.mittagLefflerOne (1 - σ) (2 * L * Real.exp Z₁ * Real.Gamma (1 - σ) * T ^ (1 - σ))

lemma pathMildSolPerturbConst_def (σ L T xNorm Z₁ Z₂ : ℝ) :
    pathMildSolPerturbConst σ L T xNorm Z₁ Z₂ =
      (Real.exp (max Z₁ Z₂) * T * xNorm +
        2 * L * (pathMildSolGrowthConst σ L T Z₂ * xNorm) * T ^ (1 - σ) / (1 - σ) *
          (Real.exp (max Z₁ Z₂) * T + 2 * Real.exp Z₁)) *
        Real.mittagLefflerOne (1 - σ)
          (2 * L * Real.exp Z₁ * Real.Gamma (1 - σ) * T ^ (1 - σ)) := by rfl

/-- Deterministic Lemma 3.4 (`\label{lem:3-3.4}`): stability of `pathMildSol` under uniform
perturbations of the driving scalar path `z` on `[0, T]`. -/
theorem norm_pathMildSol_sub_path_le {A : DiscretePositiveOperator H} {σ L T ε : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {z₁ z₂ : ℝ → ℝ} (hz₁ : IsLocallyBoundedMeasurable z₁) (hz₂ : IsLocallyBoundedMeasurable z₂)
    (x : FractionalPowerSpace A σ) (hε : 0 ≤ ε)
    (hz_diff : ∀ s ∈ Set.Icc 0 T, |z₁ s - z₂ s| ≤ ε) :
    ∀ t ∈ Set.Icc 0 T,
      ‖pathMildSol A σ F z₁ x t - pathMildSol A σ F z₂ x t‖ ≤
        pathMildSolPerturbConst σ L T ‖x‖ (∫ r in (0 : ℝ)..T, |z₁ r|)
          (∫ r in (0 : ℝ)..T, |z₂ r|) * (Real.exp ε - 1 + ε) := by
  let u₁ := pathMildSol A σ F z₁ x; let u₂ := pathMildSol A σ F z₂ x
  have hu₁ := (isGlobalPathMildSol_pathMildSol hF hz₁ x).on_Icc T
  have hu₂ := (isGlobalPathMildSol_pathMildSol hF hz₂ x).on_Icc T
  let Z₁ : ℝ := ∫ r in (0 : ℝ)..T, |z₁ r|; let Z₂ : ℝ := ∫ r in (0 : ℝ)..T, |z₂ r|
  let E : ℝ := Real.exp (max Z₁ Z₂); let M₂ : ℝ := pathMildSolGrowthConst σ L T Z₂ * ‖x‖
  let K (z : ℝ → ℝ) (u : ℝ → FractionalPowerSpace A σ) (t s : ℝ) : FractionalPowerSpace A σ :=
    Real.exp (∫ r in s..t, z r) • expNegAFromH A σ (t - s) (conjDriftVal (z s) F (u s))
  have h1σ : 0 < 1 - σ := sub_pos.mpr hF.σ_lt_one; have hL := hF.L_pos
  have hG : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos h1σ
  have he1_nn : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  let w : ℝ → ℝ := fun t ↦ ‖u₁ t - u₂ t‖
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := (hu₁.1.sub hu₂.1).norm
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  by_cases hT : 0 ≤ T
  · have hM₂_nn : 0 ≤ M₂ :=
      mul_nonneg (pathMildSolGrowthConst_nonneg hF.σ_lt_one hL.le hT) (norm_nonneg _)
    let a : ℝ := (E * T * ‖x‖ + 2 * L * M₂ * T ^ (1 - σ) / (1 - σ) *
      (E * T + 2 * Real.exp Z₁)) * (Real.exp ε - 1 + ε)
    have hgron : ∀ t ∈ Set.Icc 0 T, w t ≤ a * Real.mittagLefflerOne (1 - σ)
        (2 * L * Real.exp Z₁ * Real.Gamma (1 - σ) * t ^ (1 - σ)) := by
      refine ODE.le_mul_mittagLefflerOne_of_le_add_singularIntegral
        (a := a) (b := 2 * L * Real.exp Z₁) (M := Mw) hF.σ_lt_one (by positivity)
        (hw_cont.aestronglyMeasurable measurableSet_Icc) (fun _ _ ↦ norm_nonneg _)
        (fun t ht ↦ by simpa [w, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMw t ht)
        (fun t ht ↦ ?_)
      have hexp_diff : ∀ s ∈ Set.Icc 0 t,
          |Real.exp (∫ r in s..t, z₁ r) - Real.exp (∫ r in s..t, z₂ r)| ≤ E * T * ε := fun s hs ↦ by
        have hint_diff : |(∫ r in s..t, z₁ r) - (∫ r in s..t, z₂ r)| ≤ T * ε := by
          rw [← intervalIntegral.integral_sub (hz₁.intervalIntegrable s t)
            (hz₂.intervalIntegrable s t)]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
            (f := fun r ↦ z₁ r - z₂ r) (a := s) (b := t) fun r hr ↦ by
              rw [Set.uIoc_of_le hs.2] at hr
              simpa [Real.norm_eq_abs] using hz_diff r ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hnorm
          exact hnorm.trans <|
            (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hε).trans_eq (mul_comm ε T)
        exact (abs_exp_sub_exp_le_of_le
          (((le_abs_self _).trans (abs_intervalIntegral_le_of_le hz₁ hs.1 hs.2 ht.2)).trans
            (le_max_left _ _))
          (((le_abs_self _).trans (abs_intervalIntegral_le_of_le hz₂ hs.1 hs.2 ht.2)).trans
            (le_max_right _ _))).trans
          ((mul_le_mul_of_nonneg_left hint_diff (Real.exp_nonneg _)).trans_eq (by ring))
      have hterm0 : ‖(Real.exp (∫ r in (0 : ℝ)..t, z₁ r) - Real.exp (∫ r in (0 : ℝ)..t, z₂ r)) •
          expNegAOnFrac A σ t x‖ ≤ E * T * ‖x‖ * ε := by
        rw [norm_smul, Real.norm_eq_abs]
        have hsemi : ‖expNegAOnFrac A σ t x‖ ≤ ‖x‖ := (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul_of_nonneg_right ((norm_expNegAOnFrac_le A σ ht.1).trans
            (Real.exp_le_one_iff.mpr (by nlinarith [A.eig_pos 0, ht.1])))
            (norm_nonneg x)).trans_eq (one_mul _)
        exact (mul_le_mul (hexp_diff 0 ⟨le_rfl, ht.1⟩) hsemi (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hsplit : u₁ t - u₂ t =
          (Real.exp (∫ r in (0 : ℝ)..t, z₁ r) - Real.exp (∫ r in (0 : ℝ)..t, z₂ r)) •
            expNegAOnFrac A σ t x + ∫ s in Set.Ioo 0 t, (K z₁ u₁ t s - K z₂ u₂ t s) := by
        have h1 := hu₁.2 t ht; have h2 := hu₂.2 t ht; change u₁ t = _ at h1; change u₂ t = _ at h2
        rw [h1, h2, show ∀ a₁ b₁ a₂ b₂ : FractionalPowerSpace A σ,
            (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) from fun _ _ _ _ ↦ by abel, ← sub_smul]
        congr 1; rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          ← integral_sub (integrableOn_volterraTerm hF hz₁ hu₁.1 ht)
            (integrableOn_volterraTerm hF hz₂ hu₂.1 ht)]
      let c_ker : ℝ := 2 * L * M₂ * (E * T * ε + 2 * Real.exp Z₁ * (Real.exp ε - 1))
      have hc_ker_nn : 0 ≤ c_ker := by positivity
      have hdom1 := (integrableOn_Ioo_rpow_sub σ hF.σ_lt_one t).const_mul c_ker
      have hdom2 := (ODE.integrableOn_Ioo_rpow_sub_of_bdd hF.σ_lt_one
        (hw_cont.aestronglyMeasurable measurableSet_Icc)
        (fun s hs ↦ by simpa [w, Real.norm_eq_abs] using hMw s hs) ht).const_mul
        (2 * L * Real.exp Z₁)
      have hint_bound : ‖∫ s in Set.Ioo 0 t, (K z₁ u₁ t s - K z₂ u₂ t s)‖ ≤
          c_ker * (T ^ (1 - σ) / (1 - σ)) +
            (2 * L * Real.exp Z₁) * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * w s := by
        calc _ ≤ ∫ s in Set.Ioo 0 t, ‖K z₁ u₁ t s - K z₂ u₂ t s‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ s in Set.Ioo 0 t,
                (c_ker * (t - s) ^ (-σ) + (2 * L * Real.exp Z₁) * ((t - s) ^ (-σ) * w s)) := by
              refine setIntegral_mono_on ((integrableOn_volterraTerm hF hz₁ hu₁.1 ht).sub
                (integrableOn_volterraTerm hF hz₂ hu₂.1 ht)).norm
                (hdom1.add hdom2) measurableSet_Ioo fun s hs ↦ ?_
              have hts : 0 < t - s := sub_pos.mpr hs.2
              have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
              have hu₂s : ‖u₂ s‖ ≤ M₂ := norm_pathMildSol_le hF hz₂ x s hsT
              have hop := norm_expNegAFromH_le_two A hF.σ_nonneg hF.σ_lt_one hts
              rw [show K z₁ u₁ t s - K z₂ u₂ t s =
                  (Real.exp (∫ r in s..t, z₁ r) - Real.exp (∫ r in s..t, z₂ r)) •
                    expNegAFromH A σ (t - s) (conjDriftVal (z₂ s) F (u₂ s)) +
                  Real.exp (∫ r in s..t, z₁ r) • expNegAFromH A σ (t - s)
                    (conjDriftVal (z₁ s) F (u₁ s) - conjDriftVal (z₂ s) F (u₂ s)) by
                  dsimp only [K]; rw [map_sub, smul_sub, sub_smul]; abel]
              have hA : ‖(Real.exp (∫ r in s..t, z₁ r) - Real.exp (∫ r in s..t, z₂ r)) •
                  expNegAFromH A σ (t - s) (conjDriftVal (z₂ s) F (u₂ s))‖ ≤
                  (E * T * ε) * (2 * (t - s) ^ (-σ) * (L * M₂)) := by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hexp_diff s ⟨hs.1.le, hs.2.le⟩)
                  ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul hop
                    ((norm_conjDriftVal_le hF (z₂ s) (u₂ s)).trans
                      (mul_le_mul_of_nonneg_left hu₂s hL.le)) (norm_nonneg _) (by positivity))
                  (norm_nonneg _) (by positivity)
              have hB : ‖Real.exp (∫ r in s..t, z₁ r) • expNegAFromH A σ (t - s)
                  (conjDriftVal (z₁ s) F (u₁ s) - conjDriftVal (z₂ s) F (u₂ s))‖ ≤
                  Real.exp Z₁ * ((2 * (t - s) ^ (-σ)) *
                    (L * w s + 2 * L * (Real.exp ε - 1) * M₂)) := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                have h2L : 0 ≤ 2 * L := mul_nonneg zero_le_two hL.le
                have hGdiff := (norm_conjDriftVal_sub_le hF (z₁ s) (z₂ s) (u₁ s) (u₂ s)).trans <|
                  add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left
                    (sub_le_sub_right (Real.exp_le_exp.mpr (hz_diff s hsT)) 1) h2L) hu₂s
                    (norm_nonneg _) (mul_nonneg h2L he1_nn)) _
                exact mul_le_mul (exp_intervalIntegral_le hz₁ hs.1.le hs.2.le ht.2)
                  ((ContinuousLinearMap.le_opNorm _ _).trans <|
                    mul_le_mul hop hGdiff (norm_nonneg _) (by positivity))
                  (norm_nonneg _) (Real.exp_nonneg _)
              exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by dsimp [c_ker]; ring))
          _ = c_ker * (t ^ (1 - σ) / (1 - σ)) +
                (2 * L * Real.exp Z₁) * ∫ s in Set.Ioo 0 t, (t - s) ^ (-σ) * w s := by
              rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul,
                integral_Ioo_rpow_sub hF.σ_lt_one ht.1]
          _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow ht.1 ht.2 h1σ.le) h1σ.le) hc_ker_nn) _
      have ha_ge : E * T * ‖x‖ * ε + c_ker * (T ^ (1 - σ) / (1 - σ)) ≤ a := by
        dsimp only [a, c_ker]
        have h1 := mul_le_mul_of_nonneg_left (show ε ≤ Real.exp ε - 1 + ε by linarith)
          (show 0 ≤ E * T * ‖x‖ by positivity)
        have h2 : E * T * ε + 2 * Real.exp Z₁ * (Real.exp ε - 1) ≤
            (E * T + 2 * Real.exp Z₁) * (Real.exp ε - 1 + ε) := by
          have h2a := mul_le_mul_of_nonneg_left (show ε ≤ Real.exp ε - 1 + ε by linarith)
            (show 0 ≤ E * T by dsimp only [E]; positivity)
          have h2b := mul_le_mul_of_nonneg_left
            (show Real.exp ε - 1 ≤ Real.exp ε - 1 + ε by linarith)
            (show 0 ≤ 2 * Real.exp Z₁ by positivity)
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2
          (show 0 ≤ 2 * L * M₂ * T ^ (1 - σ) / (1 - σ) by positivity)
        linarith [show (2 * L * M₂ * (E * T * ε + 2 * Real.exp Z₁ * (Real.exp ε - 1))) *
            (T ^ (1 - σ) / (1 - σ)) = 2 * L * M₂ * T ^ (1 - σ) / (1 - σ) *
              (E * T * ε + 2 * Real.exp Z₁ * (Real.exp ε - 1)) by ring]
      change ‖u₁ t - u₂ t‖ ≤ _; rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [hterm0, hint_bound, ha_ge])
    intro t ht; have ht_nn : 0 ≤ t := ht.1
    have hml := mittagLefflerOne_mono_nonneg h1σ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 h1σ.le)
        (by positivity : 0 ≤ 2 * L * Real.exp Z₁ * Real.Gamma (1 - σ)))
    calc ‖u₁ t - u₂ t‖
        ≤ a * Real.mittagLefflerOne (1 - σ)
            (2 * L * Real.exp Z₁ * Real.Gamma (1 - σ) * T ^ (1 - σ)) :=
          (hgron t ht).trans (mul_le_mul_of_nonneg_left hml (by positivity))
      _ = pathMildSolPerturbConst σ L T ‖x‖ Z₁ Z₂ * (Real.exp ε - 1 + ε) := by
          rw [pathMildSolPerturbConst_def]; dsimp only [a, E, M₂]; ring
  · intro t ht; exact absurd (ht.1.trans ht.2) hT

/-- Variation of constants from `τ` to `t` (`0 ≤ τ ≤ t`) for `pathMildSol`. -/
theorem pathMildSol_eq_of_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (x : FractionalPowerSpace A σ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    pathMildSol A σ F z x t =
      Real.exp (∫ r in τ..t, z r) • expNegAOnFrac A σ (t - τ) (pathMildSol A σ F z x τ) +
      ∫ s in τ..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDriftVal (z s) F (pathMildSol A σ F z x s)) := by
  have hsub := pathMildSol_add hF hz x hτ (sub_nonneg.mpr hτt); rw [sub_add_cancel] at hsub
  rw [← hsub, (isGlobalPathMildSol_pathMildSol hF (hz.shift τ) _).2 (t - τ) (sub_nonneg.mpr hτt)]
  have hshift_z : ∀ a b : ℝ, (∫ r in a..b, z (r + τ)) = ∫ r in (a + τ)..(b + τ), z r :=
    fun _ _ ↦ intervalIntegral.integral_comp_add_right z τ
  rw [hshift_z 0 (t - τ), zero_add, sub_add_cancel]; congr 1
  have hcomp := intervalIntegral.integral_comp_add_right
    (f := fun s ↦ Real.exp (∫ r in s..t, z r) •
      expNegAFromH A σ (t - s) (conjDriftVal (z s) F (pathMildSol A σ F z x s)))
    (a := 0) (b := t - τ) τ
  rw [zero_add, sub_add_cancel] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (sub_nonneg.mpr hτt)] at hs
  rw [hshift_z s (t - τ), sub_add_cancel, show t - τ - s = t - (s + τ) by ring,
    pathMildSol_add hF hz x hτ hs.1]

private lemma map_pathMildSol_eq_of_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z)
    (P : FractionalPowerSpace A σ →L[ℝ] FractionalPowerSpace A σ)
    (x : FractionalPowerSpace A σ) {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    P (pathMildSol A σ F z x t) =
      Real.exp (∫ r in τ..t, z r) • P (expNegAOnFrac A σ (t - τ) (pathMildSol A σ F z x τ)) +
      ∫ s in τ..t, Real.exp (∫ r in s..t, z r) •
        P (expNegAFromH A σ (t - s) (conjDriftVal (z s) F (pathMildSol A σ F z x s))) := by
  have hint := (integrableOn_volterraTerm hF hz
    ((isGlobalPathMildSol_pathMildSol hF hz x).on_Icc t).1 ⟨hτ.trans hτt, le_rfl⟩).mono_set
    (Set.Ioo_subset_Ioo hτ le_rfl)
  rw [pathMildSol_eq_of_le hF hz x hτ hτt, map_add, map_smul]; congr 1
  rw [intervalIntegral.integral_of_le hτt, intervalIntegral.integral_of_le hτt,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← P.integral_comp_comm hint]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ map_smul P _ _

/-- Low-mode ($P_N$) variation of constants for `pathMildSol` on `0 ≤ τ ≤ t`. -/
theorem projP_pathMildSol_eq {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (N : ℕ) (x : FractionalPowerSpace A σ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    projP A σ N (pathMildSol A σ F z x t) =
      Real.exp (∫ r in τ..t, z r) • expNegALow A σ N (t - τ) (pathMildSol A σ F z x τ) +
      ∫ s in τ..t, Real.exp (∫ r in s..t, z r) •
        expNegALowFromH A σ N (t - s) (conjDriftVal (z s) F (pathMildSol A σ F z x s)) := by
  rw [map_pathMildSol_eq_of_le hF hz (projP A σ N) x hτ hτt,
    projP_expNegAOnFrac A σ N (sub_nonneg.mpr hτt)]; congr 1
  rw [intervalIntegral.integral_of_le hτt, intervalIntegral.integral_of_le hτt,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [projP_expNegAFromH A σ N (sub_pos.mpr hs.2)]

/-- High-mode ($Q_N$) variation of constants for `pathMildSol` on `0 ≤ τ ≤ t`. -/
theorem projQ_pathMildSol_eq {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ}
    (hz : IsLocallyBoundedMeasurable z) (N : ℕ) (x : FractionalPowerSpace A σ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    projQ A σ N (pathMildSol A σ F z x t) =
      Real.exp (∫ r in τ..t, z r) • expNegAHigh A σ N (t - τ) (pathMildSol A σ F z x τ) +
      ∫ s in τ..t, Real.exp (∫ r in s..t, z r) •
        expNegAHighFromH A σ N (t - s) (conjDriftVal (z s) F (pathMildSol A σ F z x s)) := by
  rw [map_pathMildSol_eq_of_le hF hz (projQ A σ N) x hτ hτt, projQ_expNegAOnFrac A σ N (t - τ)]
  congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [projQ_expNegAFromH A σ N (t - s)]

/-! ### 6. Joint Measurability and Random Dynamical System Generation -/

section JointMeasurability
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint measurability of `(t, ω, x) ↦ pathMildSol A σ F (z ω) x t` via Picard iteration. -/
theorem measurable_pathMildSol {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    {z : Ω → ℝ → ℝ} (hz_meas : Measurable (Function.uncurry z))
    (hz_loc : ∀ ω, IsLocallyBoundedMeasurable (z ω)) :
    Measurable (fun p : ℝ≥0 × Ω × FractionalPowerSpace A σ ↦
      pathMildSol A σ F (z p.2.1) p.2.2 (p.1 : ℝ)) := by
  have _ : SecondCountableTopology H := secondCountable_of_discretePositiveOperator A
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  have hZ_meas : Measurable (fun q : ℝ≥0 × Ω ↦ ∫ r in (0 : ℝ)..(q.1 : ℝ), z q.2 r) := by
    suffices Measurable (fun q : ℝ≥0 × Ω ↦ ∫ r : ℝ, if 0 < r ∧ r ≤ (q.1 : ℝ) then z q.2 r else 0) by
      convert this using 1; funext q
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg q.1),
        ← integral_indicator measurableSet_Ioc]
      congr 1; funext r; by_cases h : r ∈ Set.Ioc (0 : ℝ) (q.1 : ℝ)
      · simp [h.1, h.2]
      · rw [Set.indicator_of_notMem h]; exact (ite_eq_right_iff.mpr fun hc ↦ absurd hc h).symm
    have hset : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ | 0 < p.2 ∧ p.2 ≤ (p.1.1 : ℝ)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)))
    exact (Measurable.ite hset
      (hz_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hiter_meas : ∀ n : ℕ, Measurable (fun p : ℝ≥0 × Ω × FractionalPowerSpace A σ ↦
      picardIter A σ F (z p.2.1) p.2.2 n (p.1 : ℝ)) := by
    intro n; induction n with
    | zero => simp [picardIter]
    | succ n ih =>
      have h1 : Measurable (fun p : ℝ≥0 × Ω × FractionalPowerSpace A σ ↦
          Real.exp (∫ r in (0 : ℝ)..(p.1 : ℝ), z p.2.1 r) •
            expNegAOnFrac A σ (p.1 : ℝ) p.2.2) :=
        (Real.continuous_exp.measurable.comp
          (hZ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).smul
          ((continuous_expNegAOnFrac_uncurry A σ).measurable.comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      let qT : (ℝ≥0 × Ω × FractionalPowerSpace A σ) × ℝ → ℝ≥0 := fun q ↦ q.1.1
      let qS : (ℝ≥0 × Ω × FractionalPowerSpace A σ) × ℝ → ℝ≥0 := fun q ↦ Real.toNNReal q.2
      let qΩ : (ℝ≥0 × Ω × FractionalPowerSpace A σ) × ℝ → Ω := fun q ↦ q.1.2.1
      have hqT : Measurable qT := measurable_fst.comp measurable_fst
      have hqS : Measurable qS := continuous_real_toNNReal.measurable.comp measurable_snd
      have hqΩ : Measurable qΩ := measurable_fst.comp (measurable_snd.comp measurable_fst)
      let K : (ℝ≥0 × Ω × FractionalPowerSpace A σ) × ℝ → FractionalPowerSpace A σ := fun q ↦
        if 0 < q.2 ∧ q.2 < (qT q : ℝ) then
          Real.exp ((∫ r in (0 : ℝ)..(qT q : ℝ), z (qΩ q) r) -
            (∫ r in (0 : ℝ)..(qS q : ℝ), z (qΩ q) r)) •
          (if 0 < (qT q : ℝ) - q.2 then
            expNegAFromH A σ ((qT q : ℝ) - q.2)
              (conjDriftVal (z (qΩ q) q.2) F (picardIter A σ F (z (qΩ q)) q.1.2.2 n (qS q : ℝ)))
          else 0)
        else 0
      have h2 : Measurable (fun p : ℝ≥0 × Ω × FractionalPowerSpace A σ ↦
          ∫ s in (0 : ℝ)..(p.1 : ℝ), Real.exp (∫ r in s..(p.1 : ℝ), z p.2.1 r) •
            expNegAFromH A σ ((p.1 : ℝ) - s)
              (conjDriftVal (z p.2.1 s) F (picardIter A σ F (z p.2.1) p.2.2 n s))) := by
        suffices Measurable (fun p : ℝ≥0 × Ω × FractionalPowerSpace A σ ↦ ∫ s : ℝ, K (p, s)) by
          convert this using 1; funext p
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg p.1),
            integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
          congr 1; funext s; by_cases hs : s ∈ Set.Ioo (0 : ℝ) (p.1 : ℝ)
          · simp only [Set.indicator_of_mem hs, K, qT, qS, qΩ, hs.1, hs.2, and_self, ↓reduceIte,
              sub_pos.mpr hs.2, Real.coe_toNNReal s hs.1.le,
              intervalIntegral_eq_sub (hz_loc p.2.1) s (p.1 : ℝ)]
          · rw [Set.indicator_of_notMem hs]; exact (ite_eq_right_iff.mpr fun hc ↦ absurd hc hs).symm
        have hset : MeasurableSet
            {q : (ℝ≥0 × Ω × FractionalPowerSpace A σ) × ℝ | 0 < q.2 ∧ q.2 < (qT q : ℝ)} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp hqT))
        have hsc := Real.continuous_exp.measurable.comp
          ((hZ_meas.comp (hqT.prodMk hqΩ)).sub (hZ_meas.comp (hqS.prodMk hqΩ)))
        have hsem := (measurable_expNegAFromH_ite A hF.σ_nonneg hF.σ_lt_one).comp
          (((NNReal.continuous_coe.measurable.comp hqT).sub measurable_snd).prodMk
            ((continuous_conjDriftVal hF).measurable.comp
              ((hz_meas.comp (hqΩ.prodMk measurable_snd)).prodMk
                (ih.comp (hqS.prodMk (measurable_snd.comp measurable_fst))))))
        exact (Measurable.ite hset (hsc.smul hsem)
          measurable_const).stronglyMeasurable.integral_prod_right'.measurable
      exact h1.add h2
  refine measurable_of_tendsto_metrizable hiter_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  obtain ⟨u, hu_sol, hu_tend⟩ := exists_isPathMildSolOn_and_picard p.1.2 hF (hz_loc p.2.1) p.2.2
  have heq := eq_pathMildSol_on_Icc_of_isPathMildSolOn hF (hz_loc p.2.1) hu_sol (p.1 : ℝ)
    ⟨p.1.2, le_rfl⟩
  simpa [heq] using hu_tend (p.1 : ℝ) ⟨p.1.2, le_rfl⟩

end JointMeasurability

end Papers.arxiv_2511_18461
