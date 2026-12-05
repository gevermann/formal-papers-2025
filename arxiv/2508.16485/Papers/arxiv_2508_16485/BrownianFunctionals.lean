module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.WienerIntegrals
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.BrownianMotion.Filtered
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import TauCeti.Probability.Independence.Sup
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Conditional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Filtered Brownian Motion and Independent Space-Time Functionals `(W_n, H_n, K_n, M_n)`

This module establishes the filtered Brownian motion and space-time Levy area properties from
`arXiv:2508.16485v1` under standard Lean axioms:

* `IsFilteredStandardBrownianVec`: `d`-dimensional standard Brownian motion adapted to a filtration
  `ℱ` with independent future increments, constructed on both the natural filtration and enlarged
  filtrations incorporating independent initial random variables;
* Pointwise `a.e.` bridge for `C¹` Paley–Wiener–Zygmund integrals (`wienerIntegralL2`), yielding
  exact centered Gaussian coordinate laws for `bmW`, `bmH`, `bmK`, `bmM`, mutual independence
  `iIndepFun (fun k ↦ bmVec k W t₀ t₁) P`, `eq:levy_area_bounds`, `thm:levy_space_time_1_2`,
  `eq:levy_space_time_3`, and zero conditional expectations given `ℱ_{t_n}`.

## Source correspondence

* `def:W_K_K`, `thm:levy_space_time_1_2`, `eq:M_definition`, `eq:levy_space_time_3`, and
  `eq:levy_area_bounds` in `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace MatrixOrder

/-! ### Filtered `d`-dimensional Brownian Motion and Future-Increment Independence -/

section FilteredBrownianVec

/-- A filtered `d`-dimensional standard Brownian motion: `W` is a standard `d`-dimensional
Brownian motion adapted to `ℱ : Filtration ℝ≥0 mΩ`, and for every `t₀ : ℝ≥0`, the post-`t₀`
increment process `s ↦ W (t₀ + s) - W t₀` is independent of `ℱ t₀`. -/
structure IsFilteredStandardBrownianVec {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω := by volume_tac) : Prop extends IsStandardBrownianVec W P where
  /-- `W` restricted to `ℝ≥0` is `ℱ`-adapted. -/
  adapted : Adapted ℱ (fun (t : ℝ≥0) ω ↦ W t ω)
  /-- For each `t₀ : ℝ≥0`, the post-`t₀` increment process is independent of `ℱ t₀`. -/
  indep_shift : ∀ t₀ : ℝ≥0,
    Indep (.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance) (ℱ t₀) P

/-- Every coordinate of a filtered `d`-dimensional Brownian motion is a filtered real pre-Brownian
motion (`TauCeti.Probability.IsFilteredPreBrownianReal`). -/
theorem IsFilteredStandardBrownianVec.coord_isFilteredPreBrownianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hW : IsFilteredStandardBrownianVec ℱ W P) (i : Fin d) :
    IsFilteredPreBrownianReal ℱ (fun (t : ℝ≥0) ω ↦ W t ω i) P where
  toIsPreBrownianReal := hW.coord_preBrownian i
  adapted t := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.adapted t)
  indep_sub s t hst := by
    have hle : MeasurableSpace.comap (fun ω ↦ W t ω i - W s ω i) inferInstance ≤
        MeasurableSpace.comap (fun ω (r : ℝ≥0) ↦ W (s + r : ℝ) ω - W s ω) inferInstance := by
      have hcomp : (fun ω ↦ W t ω i - W s ω i) =
          (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ f (t - s) i) ∘
            (fun ω (r : ℝ≥0) ↦ W (s + r : ℝ) ω - W s ω) := by
        ext ω
        have hst' : (s : ℝ) + ((t - s : ℝ≥0) : ℝ) = (t : ℝ) := by
          norm_cast
          exact add_tsub_cancel_of_le hst
        simp [hst']
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
          (measurable_pi_apply (t - s))).comap_le)
    exact indep_of_indep_of_le_left (hW.indep_shift s) hle

/-- The coordinate-time family `(t, i) ↦ W t ω i` of a standard `d`-dimensional Brownian motion
is a Gaussian process. -/
theorem isGaussianProcess_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hW : IsStandardBrownianVec W P) :
    IsGaussianProcess (fun (p : ℝ≥0 × Fin d) ω ↦ W p.1 ω p.2) P where
  hasGaussianLaw I := by
    have : IsProbabilityMeasure P := hW.isProbabilityMeasure
    classical
    let J : Finset ℝ≥0 := I.image Prod.fst
    have hcoord_gauss : ∀ i : Fin d,
        HasGaussianLaw (fun ω ↦ J.restrict (fun t ↦ W t ω i)) P := fun i ↦
      (hW.coord_preBrownian i).isGaussianProcess.hasGaussianLaw J
    have hcoord_meas : ∀ i : Fin d, Measurable (fun (f : ℝ≥0 → ℝ) ↦ J.restrict f) :=
      fun _ ↦ measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
    have hcoord_ind : iIndepFun (fun (i : Fin d) ω ↦ J.restrict (fun t ↦ W t ω i)) P :=
      hW.coord_indep.comp (fun _ f ↦ J.restrict f) hcoord_meas
    have hjoint := iIndepFun.hasGaussianLaw hcoord_gauss hcoord_ind
    let L : (Fin d → (J → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun := fun x p ↦ x p.1.2 ⟨p.1.1, Finset.mem_image_of_mem Prod.fst p.2⟩
        map_add' := fun x y ↦ by ext p; rfl
        map_smul' := fun c x ↦ by ext p; rfl }
    have heq : (fun ω ↦ I.restrict (fun (p : ℝ≥0 × Fin d) ↦ W p.1 ω p.2)) =
        L ∘ (fun ω i ↦ J.restrict (fun t ↦ W t ω i)) := by
      ext ω p
      rfl
    rw [heq]
    exact hjoint.map L

/-- **Multivariate weak Markov property**: for any `t₀ : ℝ≥0`, the post-`t₀` Brownian increment
process `s ↦ W (t₀ + s) - W t₀` is independent of the past path `(W t : t ≤ t₀)`. -/
theorem indepFun_shift_vec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0) :
    IndepFun (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω)
      (fun ω (t : Set.Iic t₀) ↦ W t ω) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let X : ℝ≥0 × Fin d → Ω → ℝ := fun (s, i) ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i
  let Y : Set.Iic t₀ × Fin d → Ω → ℝ := fun (t, j) ω ↦ W t ω j
  have hG : IsGaussianProcess (fun p : ℝ≥0 × Fin d ↦ fun ω ↦ W p.1 ω p.2) P :=
    isGaussianProcess_coord hW
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    classical
    refine hG.of_isGaussianProcess ?_
    rintro (⟨s, i⟩ | ⟨⟨t, ht⟩, j⟩)
    · refine ⟨{(t₀, i), (t₀ + s, i)},
        { toFun := fun z ↦ z ⟨(t₀ + s, i), by simp⟩ - z ⟨(t₀, i), by simp⟩
          map_add' := fun a b ↦ by simp; abel
          map_smul' := fun c a ↦ by simp; ring }, fun ω ↦ ?_⟩
      simp [X, NNReal.coe_add]
    · exact ⟨{(t, j)},
        { toFun := fun z ↦ z ⟨(t, j), by simp⟩
          map_add' := fun a b ↦ rfl
          map_smul' := fun c a ↦ rfl }, fun ω ↦ rfl⟩
  have mX : ∀ p : ℝ≥0 × Fin d, AEMeasurable (X p) P := fun p ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.2).measurable.comp
        (hW.measurable_eval _)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.2).measurable.comp
        (hW.measurable_eval _))).aemeasurable
  have mY : ∀ q : Set.Iic t₀ × Fin d, AEMeasurable (Y q) P := fun q ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) q.2).measurable.comp
      (hW.measurable_eval _)).aemeasurable
  have hcov : ∀ p : ℝ≥0 × Fin d, ∀ q : Set.Iic t₀ × Fin d, cov[X p, Y q; P] = 0 := by
    rintro ⟨s, i⟩ ⟨⟨t, ht⟩, j⟩
    rcases eq_or_ne i j with rfl | hij
    · have hc1 : MemLp (fun ω ↦ W ((t₀ + s : ℝ≥0) : ℝ) ω i) 2 P :=
        ((hW.coord_preBrownian i).isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      have hc2 : MemLp (fun ω ↦ W (t₀ : ℝ) ω i) 2 P :=
        ((hW.coord_preBrownian i).isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      have hc3 : MemLp (fun ω ↦ W (t : ℝ) ω i) 2 P :=
        ((hW.coord_preBrownian i).isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      have hcov_eq : cov[X (s, i), Y (⟨t, ht⟩, i); P] =
          cov[(fun ω ↦ W ((t₀ + s : ℝ≥0) : ℝ) ω i) - (fun ω ↦ W (t₀ : ℝ) ω i),
            fun ω ↦ W (t : ℝ) ω i; P] := by
        have hXeq : X (s, i) = (fun ω ↦ W ((t₀ + s : ℝ≥0) : ℝ) ω i) - (fun ω ↦ W (t₀ : ℝ) ω i) := by
          ext ω; simp [X, NNReal.coe_add]
        rw [hXeq]
      rw [hcov_eq, covariance_sub_left hc1 hc2 hc3,
        (hW.coord_preBrownian i).covariance_eval (t₀ + s) t,
        (hW.coord_preBrownian i).covariance_eval t₀ t]
      have ht_nn : t ≤ t₀ := ht
      have ht1 : t ≤ t₀ + s := ht_nn.trans le_self_add
      simp [min_eq_right ht1, min_eq_right ht_nn]
    · have hind_ij : IndepFun (fun ω (r : ℝ≥0) ↦ W r ω i) (fun ω (r : ℝ≥0) ↦ W r ω j) P :=
        hW.coord_indep.indepFun hij
      have h1 : X (s, i) = (fun f : ℝ≥0 → ℝ ↦ f (t₀ + s) - f t₀) ∘
          (fun ω (r : ℝ≥0) ↦ W r ω i) := by
        ext ω; simp [X, NNReal.coe_add]
      have h2 : Y (⟨t, ht⟩, j) = (fun f : ℝ≥0 → ℝ ↦ f t) ∘
          (fun ω (r : ℝ≥0) ↦ W r ω j) := rfl
      rw [h1, h2]
      refine (hind_ij.comp ((measurable_pi_apply (t₀ + s)).sub (measurable_pi_apply t₀))
        (measurable_pi_apply t)).covariance_eq_zero ?_ ?_
      · change MemLp (X (s, i)) 2 P
        exact (hXY.hasGaussianLaw_eval (.inl (s, i))).memLp_two
      · exact (hXY.hasGaussianLaw_eval (.inr (⟨t, ht⟩, j))).memLp_two
  have hind_raw := hXY.indepFun_of_covariance_eq_zero mX mY hcov
  let Φ₁ : (ℝ≥0 × Fin d → ℝ) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun f s ↦ WithLp.toLp 2 (fun i ↦ f (s, i))
  let Φ₂ : (Set.Iic t₀ × Fin d → ℝ) → (Set.Iic t₀ → EuclideanSpace ℝ (Fin d)) :=
    fun g t ↦ WithLp.toLp 2 (fun j ↦ g (t, j))
  have hΦ₁ : Measurable Φ₁ := measurable_pi_iff.mpr fun s ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (s, i))
  have hΦ₂ : Measurable Φ₂ := measurable_pi_iff.mpr fun t ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (t, j))
  convert hind_raw.comp hΦ₁ hΦ₂ using 1 <;> ext ω _ i <;> simp [Φ₁, Φ₂, X, Y]

/-- A standard `d`-dimensional Brownian motion is a filtered `d`-dimensional Brownian motion
relative to its natural filtration. -/
theorem isFilteredStandardBrownianVec_natural {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hW : IsStandardBrownianVec W P) :
    IsFilteredStandardBrownianVec
      (Filtration.natural (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω)
        fun t ↦ (hW.measurable_eval t).stronglyMeasurable) W P where
  toIsStandardBrownianVec := hW
  adapted t := (Filtration.stronglyAdapted_natural
    (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
    (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) t).measurable
  indep_shift t₀ := by
    rw [Filtration.natural_eq_comap]
    exact (IndepFun_iff_Indep _ _ _).mp (indepFun_shift_vec hW t₀)

/-- Enlarging the natural filtration of `W` by an independent initial random variable `q₀` yields
a filtered `d`-dimensional Brownian motion adapted to `σ(q₀) ⊔ Filtration.natural W`. -/
theorem isFilteredStandardBrownianVec_sup_comap {Ω E₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₀] {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hW : IsStandardBrownianVec W P) {q₀ : Ω → E₀} (hq₀ : Measurable q₀)
    (hind : IndepFun q₀ (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) P) :
    IsFilteredStandardBrownianVec
      { seq := fun t ↦ MeasurableSpace.comap q₀ inferInstance ⊔
          Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
            (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) t
        mono' := fun _ _ hst ↦ sup_le_sup_left
          ((Filtration.natural (u := fun (r : ℝ≥0) ω ↦ W (r : ℝ) ω)
            (fun r ↦ (hW.measurable_eval r).stronglyMeasurable)).mono hst) _
        le' := fun t ↦ sup_le hq₀.comap_le
          ((Filtration.natural (u := fun (r : ℝ≥0) ω ↦ W (r : ℝ) ω)
            (fun r ↦ (hW.measurable_eval r).stronglyMeasurable)).le t) } W P where
  toIsStandardBrownianVec := hW
  adapted t := ((Filtration.stronglyAdapted_natural
    (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
    (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) t).measurable).mono le_sup_right le_rfl
  indep_shift t₀ := by
    have : IsProbabilityMeasure P := hW.isProbabilityMeasure
    have hmPast_le : Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) t₀ ≤
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) inferInstance := by
      rw [Filtration.natural_eq_comap]
      have hcomp : (fun ω (t : Set.Iic t₀) ↦ W (t : ℝ) ω) =
          (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ fun t : Set.Iic t₀ ↦ f t.1) ∘
            (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1).comap_le)
    have hmFut_le :
        MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance ≤
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) inferInstance := by
      have hcomp : (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) =
          (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ fun s : ℝ≥0 ↦ f (t₀ + s) - f t₀) ∘
            (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) := by
        ext ω s; simp [NNReal.coe_add]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_pi_iff.mpr fun s ↦
          (measurable_pi_apply (t₀ + s)).sub (measurable_pi_apply t₀)).comap_le)
    have hmFull_le : MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) inferInstance ≤
        ‹MeasurableSpace Ω› :=
      (measurable_pi_iff.mpr fun t : ℝ≥0 ↦ hW.measurable_eval t).comap_le
    have h₁ : Indep
        (Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
          (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) t₀)
        (MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance) P := by
      rw [Filtration.natural_eq_comap]
      exact ((IndepFun_iff_Indep _ _ _).mp (indepFun_shift_vec hW t₀)).symm
    have hind_m : Indep (MeasurableSpace.comap q₀ inferInstance)
        (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) inferInstance) P :=
      (IndepFun_iff_Indep _ _ _).mp hind
    have h₂ : Indep (MeasurableSpace.comap q₀ inferInstance)
        (Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
          (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) t₀ ⊔
        MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance) P :=
      indep_of_indep_of_le_right hind_m (sup_le hmPast_le hmFut_le)
    dsimp only
    rw [sup_comm]
    exact (Indep.sup_left h₁ h₂ (hmPast_le.trans hmFull_le) hq₀.comap_le
      (hmFut_le.trans hmFull_le)).symm

end FilteredBrownianVec

/-! ### Pointwise `a.e.` Bridge and Joint Gaussianity of Wiener Integrals -/

section WienerIntegralBridge

/-- Pointwise `a.e.` representation of the Paley–Wiener–Zygmund integral `hB.wienerIntegralL2 T φLp`
for a continuous pre-Brownian motion `B` and `ContDiff ℝ 1` integrand `φ`:
`hB.wienerIntegralL2 T φLp =ᵐ[P] fun ω ↦ φ T * B T ω - ∫ u in (0 : ℝ)..T, deriv φ u * B u ω`. -/
theorem wienerIntegralL2_contDiff_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω))
    (hmeas : ∀ t : ℝ≥0, Measurable (B t))
    (T : ℝ≥0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {φLp : Lp ℝ 2 (timeMeasure T)}
    (hφLp : ⇑φLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ φ s) :
    ⇑(hB.wienerIntegralL2 T φLp) =ᵐ[P]
      fun ω ↦ φ T * B T ω - ∫ u in (0 : ℝ)..T, deriv φ u * B u.toNNReal ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hibp := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral T hφ hφLp
  let J : Lp ℝ 2 P := ∫ u in (0 : ℝ)..(T : ℝ), deriv φ u • hB.toL2 u.toNNReal
  let G : ℝ → Ω → ℝ := fun u ω ↦ deriv φ u * B u.toNNReal ω
  let Jpt : Ω → ℝ := fun ω ↦ ∫ u in (0 : ℝ)..(T : ℝ), G u ω
  let μI : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hG_cont : ∀ ω, Continuous (fun u ↦ G u ω) := fun ω ↦
    hφ'.mul ((hcont ω).comp continuous_real_toNNReal)
  have hG_meas_pt : ∀ u : ℝ, Measurable (G u) := fun u ↦
    measurable_const.mul (hmeas u.toNNReal)
  have hG_uncurry : Measurable (Function.uncurry G) :=
    measurable_uncurry_of_continuous_of_measurable hG_cont hG_meas_pt
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image hφ' |>.isBounded.exists_norm_le
  let C : ℝ := max K 0
  have hC_nn : 0 ≤ C := le_max_right K 0
  have hG_int_prod : Integrable (Function.uncurry G) (μI.prod P) := by
    refine ⟨hG_uncurry.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hG_uncurry.eNorm.aemeasurable]
    have hinner : ∀ u ∈ Ioc (0 : ℝ) T,
        ∫⁻ ω, ‖G u ω‖ₑ ∂P ≤ ENNReal.ofReal (C * √(T : ℝ)) := fun u hu ↦ by
      have hu_Icc : u ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hu
      have hKu : |deriv φ u| ≤ C := by
        have h1 : ‖deriv φ u‖ ≤ K := hK (deriv φ u) ⟨u, hu_Icc, rfl⟩
        exact (Real.norm_eq_abs _ ▸ h1).trans (le_max_left _ _)
      have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1.le
      have hB_l2 : MemLp (B u.toNNReal) 2 P :=
        (hB.hasLaw_eval u.toNNReal).memLp (memLp_id_gaussianReal 2)
      have hB_l1_le : eLpNorm (B u.toNNReal) 1 P ≤ eLpNorm (B u.toNNReal) 2 P := by
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
          hB_l2.aestronglyMeasurable (μ := P)
      have hB_l1_eq : eLpNorm (B u.toNNReal) 1 P = ∫⁻ ω, ‖B u.toNNReal ω‖ₑ ∂P := by
        rw [eLpNorm_one_eq_lintegral_eNorm hB_l2.aestronglyMeasurable]
      have hB_l2_eq : eLpNorm (B u.toNNReal) 2 P = ENNReal.ofReal √u := by
        have hcoe := (eLpNorm_congr_ae (p := 2) (hB.coeFn_toL2 u.toNNReal)).symm
        rw [hcoe]
        have hnorm : ‖hB.toL2 u.toNNReal‖ = √u := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            hB.inner_toL2, min_self, hu_coe]
        have heq : ENNReal.ofReal ‖hB.toL2 u.toNNReal‖ = eLpNorm (⇑(hB.toL2 u.toNNReal)) 2 P := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        rw [← heq, hnorm]
      have hB_int_le : ∫⁻ ω, ‖B u.toNNReal ω‖ₑ ∂P ≤ ENNReal.ofReal √(T : ℝ) := by
        rw [← hB_l1_eq]
        exact (hB_l1_le.trans_eq hB_l2_eq).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hu.2))
      calc ∫⁻ ω, ‖G u ω‖ₑ ∂P
          = ∫⁻ ω, ‖deriv φ u‖ₑ * ‖B u.toNNReal ω‖ₑ ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              dsimp only [G]
              rw [eNorm_mul]
        _ = ‖deriv φ u‖ₑ * ∫⁻ ω, ‖B u.toNNReal ω‖ₑ ∂P := lintegral_const_mul _ (hmeas _).eNorm
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal √(T : ℝ) := by
              gcongr
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal hKu
        _ = ENNReal.ofReal (C * √(T : ℝ)) := (ENNReal.ofReal_mul hC_nn).symm
    calc ∫⁻ u, (∫⁻ ω, ‖G u ω‖ₑ ∂P) ∂μI
        ≤ ∫⁻ _u, ENNReal.ofReal (C * √(T : ℝ)) ∂μI := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hinner u hu
      _ = ENNReal.ofReal (C * √(T : ℝ)) * μI univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hJpt_int : Integrable Jpt P := by
    have hp : Integrable (fun ω ↦ ∫ u, G u ω ∂μI) P := hG_int_prod.integral_prod_right
    refine hp.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Jpt]
    exact (intervalIntegral.integral_of_le T.coe_nonneg).symm
  have hJ_int : Integrable (⇑J) P := (Lp.memLp J).integrable one_le_two
  have hset : ∀ S : Set Ω, MeasurableSet S → P S < ∞ → ∫ ω in S, J ω ∂P = ∫ ω in S, Jpt ω ∂P := by
    intro S hS _
    let indS : Lp ℝ 2 P := indicatorConstLp 2 hS (measure_lt_top P S).ne (1 : ℝ)
    have hL : ∫ ω in S, J ω ∂P = ⟪indS, J⟫ :=
      (L2.inner_indicatorConstLp_one hS (measure_lt_top P S).ne J).symm
    have hcomm : ⟪indS, J⟫ = ∫ u in (0 : ℝ)..(T : ℝ), ⟪indS, deriv φ u • hB.toL2 u.toNNReal⟫ :=
      ((innerSL ℝ indS).intervalIntegral_comp_comm
        ((hφ'.smul hB.continuous_toL2_toNNReal).intervalIntegrable 0 T)).symm
    have hint_u : (fun u : ℝ ↦ ⟪indS, deriv φ u • hB.toL2 u.toNNReal⟫) =
        fun u ↦ ∫ ω in S, G u ω ∂P := by
      ext u
      rw [inner_smul_right, L2.inner_indicatorConstLp_one hS (measure_lt_top P S).ne,
        setIntegral_congr_ae hS ((hB.coeFn_toL2 u.toNNReal).mono fun ω hω _ ↦ hω),
        ← integral_const_mul]
    have hswap : ∫ u in (0 : ℝ)..(T : ℝ), ∫ ω in S, G u ω ∂P = ∫ ω in S, Jpt ω ∂P := by
      rw [intervalIntegral.integral_of_le T.coe_nonneg]
      have hG_sub : Integrable (Function.uncurry G) (μI.prod (P.restrict S)) :=
        hG_int_prod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hsw := integral_integral_swap hG_sub
      refine hsw.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
      exact (intervalIntegral.integral_of_le T.coe_nonneg).symm
    rw [hL, hcomm, hint_u, hswap]
  have hJ_ae : ⇑J =ᵐ[P] Jpt :=
    Integrable.ae_eq_of_forall_setIntegral_eq (⇑J) Jpt hJ_int hJpt_int hset
  have hterm0 : ⇑(φ T • hB.toL2 T) =ᵐ[P] fun ω ↦ φ T * B T ω := by
    filter_upwards [Lp.coeFn_smul (φ T) (hB.toL2 T), hB.coeFn_toL2 T] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  rw [hibp]
  filter_upwards [Lp.coeFn_sub (φ T • hB.toL2 T) J, hterm0, hJ_ae] with ω hsub h0 h1
  change (φ ↑T • hB.toL2 T - J) ω = φ ↑T * B T ω - Jpt ω
  rw [hsub, Pi.sub_apply, h0, h1]

/-- Any finite tuple of Paley–Wiener–Zygmund integrals `ω ↦ (k ↦ hB.wienerIntegralL2 T (f k) ω)`
is jointly Gaussian (`HasGaussianLaw`). -/
theorem hasGaussianLaw_pi_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0) {m : ℕ}
    (f : Fin m → Lp ℝ 2 (timeMeasure T)) :
    HasGaussianLaw (fun ω (k : Fin m) ↦ hB.wienerIntegralL2 T (f k) ω) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have haemeas : AEMeasurable (fun ω (k : Fin m) ↦ hB.wienerIntegralL2 T (f k) ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c : Fin m → ℝ := fun k ↦ L (Pi.single k 1)
  have hL_eq : ∀ x : Fin m → ℝ, L x = ∑ k : Fin m, c k * x k := fun x ↦ by
    have hdecomp : x = ∑ k : Fin m, x k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let g : Lp ℝ 2 (timeMeasure T) := ∑ k : Fin m, c k • f k
  refine ⟨0, ‖g‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω (k : Fin m) ↦ hB.wienerIntegralL2 T (f k) ω) =ᵐ[P]
      hB.wienerIntegralL2 T g := by
    have hlin : hB.wienerIntegralL2 T g = ∑ k : Fin m, c k • hB.wienerIntegralL2 T (f k) := by
      simp [g, map_sum, map_smul]
    have hsum_ae := Lp.coeFn_finsetSum (Finset.univ)
      (fun k : Fin m ↦ c k • hB.wienerIntegralL2 T (f k))
    have hsmul_ae : ∀ᵐ ω ∂P, ∀ k : Fin m,
        (c k • hB.wienerIntegralL2 T (f k)) ω = c k * hB.wienerIntegralL2 T (f k) ω :=
      ae_all_iff.mpr fun k ↦
        (Lp.coeFn_smul (c k) (hB.wienerIntegralL2 T (f k))).mono fun ω h ↦ by
          simpa [smul_eq_mul] using h
    rw [hlin]
    filter_upwards [hsum_ae, hsmul_ae] with ω hs hm
    simp only [Function.comp_apply, hL_eq]
    rw [hs, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (hm k).symm
  rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 T g).map_eq]

end WienerIntegralBridge

/-! ### Brownian Functionals `W_n, H_n, K_n, M_n`: Laws, Independence, and `L_{2p}` Bounds -/

section BrownianPolyFunctionals

/-- Increment `W_n = W(t₁) - W(t₀)` (`def:W_K_K`). -/
def bmW {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  pathW (fun t ↦ W t ω) t₀ t₁

/-- Shifted first Legendre Brownian integral `H_n` (`def:W_K_K`). -/
def bmH {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  pathH (fun t ↦ W t ω) t₀ t₁

/-- Shifted second Legendre Brownian integral `K_n` (`def:W_K_K`). -/
def bmK {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  pathK (fun t ↦ W t ω) t₀ t₁

/-- Shifted third Legendre Brownian integral `M_n` (`eq:M_definition`). -/
def bmM {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  pathM (fun t ↦ W t ω) t₀ t₁

/-- Indexed 4-tuple `(bmW, bmH, bmK, bmM)` over `Fin 4`. -/
def bmVec {Ω : Type*} {d : ℕ} (k : Fin 4) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t₀ t₁ : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  match k with
  | 0 => bmW W t₀ t₁ ω
  | 1 => bmH W t₀ t₁ ω
  | 2 => bmK W t₀ t₁ ω
  | 3 => bmM W t₀ t₁ ω

theorem bmVec_zero {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t₀ t₁ : ℝ) (ω : Ω) : bmVec 0 W t₀ t₁ ω = bmW W t₀ t₁ ω := by rw [bmVec]

theorem bmVec_one {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t₀ t₁ : ℝ) (ω : Ω) : bmVec 1 W t₀ t₁ ω = bmH W t₀ t₁ ω := by rw [bmVec]

theorem bmVec_two {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t₀ t₁ : ℝ) (ω : Ω) : bmVec 2 W t₀ t₁ ω = bmK W t₀ t₁ ω := by rw [bmVec]

theorem bmVec_three {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t₀ t₁ : ℝ) (ω : Ω) : bmVec 3 W t₀ t₁ ω = bmM W t₀ t₁ ω := by rw [bmVec]

/-- Variance scale of `(W_n, H_n, K_n, M_n)` for step size `h`. -/
def bmVariance (k : Fin 4) (h : ℝ) : ℝ :=
  match k with
  | 0 => h
  | 1 => h / 12
  | 2 => h / 720
  | 3 => h / 100800

theorem bmVariance_nonneg {k : Fin 4} {h : ℝ} (hh : 0 ≤ h) : 0 ≤ bmVariance k h := by
  fin_cases k <;> simp only [bmVariance] <;> positivity

theorem bmW_eq {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (t₀ t₁ : ℝ) (ω : Ω) :
    bmW W t₀ t₁ ω = W t₁ ω - W t₀ ω := by
  rw [bmW, pathW_eq_sub]

theorem bmH_eq_shifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (ω : Ω) :
    bmH W t₀ t₁ ω =
      (t₁ - t₀)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀), (W (t₀ + u) ω - W t₀ ω)) -
        (1 / 2 : ℝ) • (W t₁ ω - W t₀ ω) :=
  pathH_eq_shifted (hW.continuous_path ω) hlt

theorem bmK_eq_shifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (ω : Ω) :
    bmK W t₀ t₁ ω =
      ((t₁ - t₀) ^ 2)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
          ((t₁ - t₀) / 2 - u) • (W (t₀ + u) ω - W t₀ ω)) +
        (1 / 12 : ℝ) • (W t₁ ω - W t₀ ω) :=
  pathK_eq_shifted (hW.continuous_path ω) hlt

theorem bmM_eq_shifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (ω : Ω) :
    bmM W t₀ t₁ ω =
      ((t₁ - t₀) ^ 3)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
          ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) • (W (t₀ + u) ω - W t₀ ω)) -
        (1 / 120 : ℝ) • (W t₁ ω - W t₀ ω) :=
  pathM_eq_shifted (hW.continuous_path ω) hlt

/-- Single space-time integral identity (`eq:levy_space_time_1_2`(1)) for `W`. -/
theorem bm_levy_space_time_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (ω : Ω) :
    ∫ r₁ in t₀..t₁, (W r₁ ω - W t₀ ω) =
      ((1 / 2 : ℝ) * (t₁ - t₀)) • bmW W t₀ t₁ ω + (t₁ - t₀) • bmH W t₀ t₁ ω :=
  levy_space_time_one (hW.continuous_path ω) hlt

/-- Double space-time integral identity (`eq:levy_space_time_1_2`(2)) for `W`. -/
theorem bm_levy_space_time_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (ω : Ω) :
    ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (W r₂ ω - W t₀ ω) =
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 2) • bmW W t₀ t₁ ω +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • bmH W t₀ t₁ ω +
        ((t₁ - t₀) ^ 2) • bmK W t₀ t₁ ω :=
  levy_space_time_two (hW.continuous_path ω) hlt

/-- Triple space-time integral identity (`eq:levy_space_time_3`) for `W`. -/
theorem bm_levy_space_time_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (ω : Ω) :
    ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, (W r₃ ω - W t₀ ω) =
      ((1 / 24 : ℝ) * (t₁ - t₀) ^ 3) • bmW W t₀ t₁ ω +
        ((3 / 20 : ℝ) * (t₁ - t₀) ^ 3) • bmH W t₀ t₁ ω +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 3) • bmK W t₀ t₁ ω +
        ((t₁ - t₀) ^ 3) • bmM W t₀ t₁ ω :=
  levy_space_time_three (hW.continuous_path ω) hlt

private lemma measurable_shift_inc_of_le {Ω : Type*} {d : ℕ}
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance]
      (fun ω ↦ W (t₀ + u) ω - W t₀ ω) := by
  have heq : (fun ω ↦ W (t₀ + u) ω - W t₀ ω) =
      (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ f u.toNNReal) ∘
        (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) := by
    ext ω
    simp [Real.coe_toNNReal u hu]
  rw [heq]
  exact (measurable_pi_apply u.toNNReal).comp (measurable_iff_comap_le.mpr le_rfl)

/-- Measurability of `bmVec k W t₀ t₁` relative to the post-`t₀` Brownian increment σ-algebra. -/
theorem measurable_shift_bmVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance]
      (bmVec k W t₀ t₁) := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have ht1_eq : (t₀ : ℝ) + (t₁ - t₀) = t₁ := add_sub_cancel _ _
  have hW_end :
      Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance]
        (fun ω ↦ W t₁ ω - W t₀ ω) := by
    simpa [ht1_eq] using measurable_shift_inc_of_le W t₀ hpos.le
  fin_cases k
  · have heq : bmVec ⟨0, by decide⟩ W t₀ t₁ = fun ω ↦ W t₁ ω - W t₀ ω := funext (bmW_eq W t₀ t₁)
    rw [heq]; exact hW_end
  · have heq : bmVec ⟨1, by decide⟩ W t₀ t₁ = fun ω ↦
        (t₁ - t₀)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀), (W (t₀ + u) ω - W t₀ ω)) -
          (1 / 2 : ℝ) • (W t₁ ω - W t₀ ω) := funext (bmH_eq_shifted hW hlt)
    rw [heq]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ W (t₀ + u) ω - W t₀ ω)
      (fun ω ↦ ((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub
        continuous_const)
      (fun u hu ↦ measurable_shift_inc_of_le W t₀ hu.1)
    exact (hint.const_smul (t₁ - t₀)⁻¹).sub (hW_end.const_smul (1 / 2 : ℝ))
  · have heq : bmVec ⟨2, by decide⟩ W t₀ t₁ = fun ω ↦
        ((t₁ - t₀) ^ 2)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
            ((t₁ - t₀) / 2 - u) • (W (t₀ + u) ω - W t₀ ω)) +
          (1 / 12 : ℝ) • (W t₁ ω - W t₀ ω) := funext (bmK_eq_shifted hW hlt)
    rw [heq]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ ((t₁ - t₀) / 2 - u) • (W (t₀ + u) ω - W t₀ ω))
      (fun ω ↦ (continuous_const.sub continuous_id).smul
        (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const))
      (fun u hu ↦ (measurable_shift_inc_of_le W t₀ hu.1).const_smul ((t₁ - t₀) / 2 - u))
    exact (hint.const_smul ((t₁ - t₀) ^ 2)⁻¹).add (hW_end.const_smul (1 / 12 : ℝ))
  · have heq : bmVec ⟨3, by decide⟩ W t₀ t₁ = fun ω ↦
        ((t₁ - t₀) ^ 3)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
            ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) •
              (W (t₀ + u) ω - W t₀ ω)) -
          (1 / 120 : ℝ) • (W t₁ ω - W t₀ ω) := funext (bmM_eq_shifted hW hlt)
    rw [heq]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) •
        (W (t₀ + u) ω - W t₀ ω))
      (fun ω ↦ (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
          ((continuous_pow 2).div_const 2))).smul
        (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const))
      (fun u hu ↦ (measurable_shift_inc_of_le W t₀ hu.1).const_smul
        ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2))
    exact (hint.const_smul ((t₁ - t₀) ^ 3)⁻¹).sub (hW_end.const_smul (1 / 120 : ℝ))

/-- Global measurability of `bmVec k W t₀ t₁`. -/
theorem measurable_bmVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    Measurable (bmVec k W t₀ t₁) := by
  have hle : MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance ≤
      ‹MeasurableSpace Ω› :=
    (measurable_pi_iff.mpr fun s ↦ (hW.measurable_eval _).sub (hW.measurable_eval _)).comap_le
  exact (measurable_shift_bmVec hW t₀ hlt k).mono hle le_rfl

private lemma measurable_coord_bmVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (i : Fin d) (k : Fin 4) :
    Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W s ω i) inferInstance]
      (fun ω ↦ bmVec k W t₀ t₁ ω i) := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have ht1_eq : (t₀ : ℝ) + (t₁ - t₀) = t₁ := add_sub_cancel _ _
  have hinc : ∀ u : ℝ, 0 ≤ u →
      Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W s ω i) inferInstance]
        (fun ω ↦ W (t₀ + u) ω i - W t₀ ω i) := fun u hu ↦ by
    have heq : (fun ω ↦ W (t₀ + u) ω i - W t₀ ω i) =
        (fun f : ℝ≥0 → ℝ ↦ f (t₀ + u.toNNReal) - f t₀) ∘
          (fun ω (s : ℝ≥0) ↦ W s ω i) := by
      ext ω
      simp [Real.coe_toNNReal u hu]
    rw [heq]
    have hfun : Measurable (fun f : ℝ≥0 → ℝ ↦ f (t₀ + u.toNNReal) - f t₀) :=
      (measurable_pi_apply (t₀ + u.toNNReal)).sub (measurable_pi_apply t₀)
    exact hfun.comp (measurable_iff_comap_le.mpr le_rfl)
  have hW_end :
      Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W s ω i) inferInstance]
        (fun ω ↦ W t₁ ω i - W t₀ ω i) := by
    simpa [ht1_eq] using hinc (t₁ - t₀) hpos.le
  have hcont_i : ∀ ω, Continuous (fun u : ℝ ↦ W (t₀ + u) ω i - W t₀ ω i) := fun ω ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      ((hW.continuous_path ω).comp (continuous_const.add continuous_id))).sub continuous_const
  fin_cases k
  · have heq : (fun ω ↦ bmVec ⟨0, by decide⟩ W t₀ t₁ ω i) = fun ω ↦ W t₁ ω i - W t₀ ω i :=
      funext fun ω ↦ by simp [bmVec, bmW_eq]
    rw [heq]; exact hW_end
  · have heq : (fun ω ↦ bmVec ⟨1, by decide⟩ W t₀ t₁ ω i) = fun ω ↦
        (t₁ - t₀)⁻¹ * (∫ u in (0 : ℝ)..(t₁ - t₀), (W (t₀ + u) ω i - W t₀ ω i)) -
          (1 / 2 : ℝ) * (W t₁ ω i - W t₀ ω i) := funext fun ω ↦ by
      change bmH W t₀ t₁ ω i = _
      rw [bmH_eq_shifted hW hlt]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      congr 2
      have hcont_w : Continuous (fun u : ℝ ↦ W (t₀ + u) ω - W t₀ ω) :=
        ((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const
      exact ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ]
          Fin d → ℝ)).intervalIntegral_comp_comm (hcont_w.intervalIntegrable 0 _) |>.symm
    rw [heq]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le hcont_i
      fun u hu ↦ hinc u hu.1
    exact (hint.const_mul _).sub (hW_end.const_mul _)
  · have heq : (fun ω ↦ bmVec ⟨2, by decide⟩ W t₀ t₁ ω i) = fun ω ↦
        ((t₁ - t₀) ^ 2)⁻¹ * (∫ u in (0 : ℝ)..(t₁ - t₀),
            ((t₁ - t₀) / 2 - u) * (W (t₀ + u) ω i - W t₀ ω i)) +
          (1 / 12 : ℝ) * (W t₁ ω i - W t₀ ω i) := funext fun ω ↦ by
      change bmK W t₀ t₁ ω i = _
      rw [bmK_eq_shifted hW hlt]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      congr 2
      have hcont_w : Continuous (fun u : ℝ ↦ ((t₁ - t₀) / 2 - u) • (W (t₀ + u) ω - W t₀ ω)) :=
        (continuous_const.sub continuous_id).smul
          (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const)
      exact ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ]
          Fin d → ℝ)).intervalIntegral_comp_comm (hcont_w.intervalIntegrable 0 _) |>.symm
    rw [heq]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ ((t₁ - t₀) / 2 - u) * (W (t₀ + u) ω i - W t₀ ω i))
      (fun ω ↦ (continuous_const.sub continuous_id).mul (hcont_i ω))
      fun u hu ↦ (hinc u hu.1).const_mul _
    exact (hint.const_mul _).add (hW_end.const_mul _)
  · have heq : (fun ω ↦ bmVec ⟨3, by decide⟩ W t₀ t₁ ω i) = fun ω ↦
        ((t₁ - t₀) ^ 3)⁻¹ * (∫ u in (0 : ℝ)..(t₁ - t₀),
            ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) *
              (W (t₀ + u) ω i - W t₀ ω i)) -
          (1 / 120 : ℝ) * (W t₁ ω i - W t₀ ω i) := funext fun ω ↦ by
      change bmM W t₀ t₁ ω i = _
      rw [bmM_eq_shifted hW hlt]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      congr 2
      have hcont_w : Continuous (fun u : ℝ ↦
          ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) • (W (t₀ + u) ω - W t₀ ω)) :=
        (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
            ((continuous_pow 2).div_const 2))).smul
          (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const)
      exact ((ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ]
          Fin d → ℝ)).intervalIntegral_comp_comm (hcont_w.intervalIntegrable 0 _) |>.symm
    rw [heq]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) *
        (W (t₀ + u) ω i - W t₀ ω i))
      (fun ω ↦ (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
          ((continuous_pow 2).div_const 2))).mul (hcont_i ω))
      fun u hu ↦ (hinc u hu.1).const_mul _
    exact (hint.const_mul _).sub (hW_end.const_mul _)

/-- The post-`t₀` shifted coordinate process `s ↦ W (t₀ + s) ω i - W t₀ ω i` is a real
pre-Brownian motion under `P`. -/
theorem isPreBrownianReal_shift_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) (i : Fin d) :
    IsPreBrownianReal (fun (s : ℝ≥0) ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let hℱ := (isFilteredStandardBrownianVec_natural hW).coord_isFilteredPreBrownianReal i
  let ℱ := Filtration.natural (fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
    fun s ↦ (hW.measurable_eval s).stronglyMeasurable
  let ℱ' : Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
    { seq := fun s ↦ ℱ (t₀ + s)
      mono' := fun _ _ hst ↦ ℱ.mono (by gcongr)
      le' := fun s ↦ ℱ.le (t₀ + s) }
  have hadapt : Adapted ℱ' (fun (s : ℝ≥0) ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i) := by
    intro s
    have h1 : Measurable[ℱ (t₀ + s)] (fun ω ↦ W (t₀ + s : ℝ) ω i) := by
      simpa only [NNReal.coe_add] using hℱ.adapted (t₀ + s)
    have h2 : Measurable[ℱ (t₀ + s)] (fun ω ↦ W t₀ ω i) :=
      (hℱ.adapted t₀).mono (ℱ.mono le_self_add) le_rfl
    exact h1.sub h2
  have h0 : ∀ᵐ ω ∂P, (fun (s : ℝ≥0) ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i) 0 ω = 0 :=
    .of_forall fun ω ↦ by simp
  have hlaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw ((fun ω ↦ W (t₀ + t : ℝ) ω i - W t₀ ω i) -
        (fun ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i)) (gaussianReal 0 (t - s)) P := by
    intro s t hst
    have hle : t₀ + s ≤ t₀ + t := by gcongr
    have heq : ((fun ω ↦ W (t₀ + t : ℝ) ω i - W t₀ ω i) -
        (fun ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i)) =
        (fun ω ↦ W ((t₀ + t : ℝ≥0) : ℝ) ω i) - (fun ω ↦ W ((t₀ + s : ℝ≥0) : ℝ) ω i) := by
      ext ω; simp only [Pi.sub_apply, NNReal.coe_add]; ring
    rw [heq]
    have hsub : (t₀ + t) - (t₀ + s) = t - s := by
      ext
      simp only [NNReal.coe_sub hle, NNReal.coe_sub hst, NNReal.coe_add]
      ring
    simpa only [hsub] using (hW.coord_preBrownian i).hasLaw_sub_of_le hle
  have hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap ((fun ω ↦ W (t₀ + t : ℝ) ω i - W t₀ ω i) -
        (fun ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i)) inferInstance) (ℱ' s) P := by
    intro s t hst
    have hle : t₀ + s ≤ t₀ + t := by gcongr
    have heq : ((fun ω ↦ W (t₀ + t : ℝ) ω i - W t₀ ω i) -
        (fun ω ↦ W (t₀ + s : ℝ) ω i - W t₀ ω i)) =
        (fun ω ↦ W ((t₀ + t : ℝ≥0) : ℝ) ω i) - (fun ω ↦ W ((t₀ + s : ℝ≥0) : ℝ) ω i) := by
      ext ω; simp only [Pi.sub_apply, NNReal.coe_add]; ring
    rw [heq]
    exact hℱ.indep_sub hle
  exact (hadapt.isFilteredPreBrownianReal h0 hlaw hindep).toIsPreBrownianReal

private def bmCoeff (h : ℝ) (k j : Fin 4) : ℝ :=
  match k.1, j.1 with
  | 0, 0 => 1
  | 0, _ => 0
  | 1, 0 => 1 / 2
  | 1, 1 => -h⁻¹
  | 1, _ => 0
  | 2, 0 => 1 / 12
  | 2, 1 => -(2 * h)⁻¹
  | 2, 2 => (2 * h ^ 2)⁻¹
  | 2, _ => 0
  | 3, 0 => 1 / 120
  | 3, 1 => -(10 * h)⁻¹
  | 3, 2 => (4 * h ^ 2)⁻¹
  | 3, 3 => -(6 * h ^ 3)⁻¹
  | _, _ => 0

private def bmPoly (h : ℝ) (k : Fin 4) (u : ℝ) : ℝ :=
  match k.1 with
  | 0 => 1
  | 1 => 1 / 2 - u / h
  | 2 => u ^ 2 / (2 * h ^ 2) - u / (2 * h) + 1 / 12
  | 3 => 1 / 120 - u / (10 * h) + u ^ 2 / (4 * h ^ 2) - u ^ 3 / (6 * h ^ 3)
  | _ => 0

private lemma bmPoly_eq_sum (h : ℝ) (k : Fin 4) (u : ℝ) :
    bmPoly h k u = ∑ j : Fin 4, bmCoeff h k j * u ^ (j : ℕ) := by
  fin_cases k <;>
    simp [bmPoly, bmCoeff, Fin.sum_univ_four] <;>
    ring

private lemma bmPoly_contDiff (h : ℝ) (k : Fin 4) : ContDiff ℝ 1 (bmPoly h k) := by
  fin_cases k
  · rw [show bmPoly h ⟨0, by decide⟩ = fun _ ↦ 1 from rfl]; fun_prop
  · rw [show bmPoly h ⟨1, by decide⟩ = fun u ↦ 1 / 2 - u / h from rfl]; fun_prop
  · rw [show bmPoly h ⟨2, by decide⟩ =
      fun u ↦ u ^ 2 / (2 * h ^ 2) - u / (2 * h) + 1 / 12 from rfl]; fun_prop
  · rw [show bmPoly h ⟨3, by decide⟩ =
      fun u ↦ 1 / 120 - u / (10 * h) + u ^ 2 / (4 * h ^ 2) - u ^ 3 / (6 * h ^ 3) from rfl]
    fun_prop

private lemma bmPoly_eval_end {h : ℝ} (hh : h ≠ 0) (k : Fin 4) :
    bmPoly h k h =
      match k.1 with
      | 0 => 1
      | 1 => -1 / 2
      | 2 => 1 / 12
      | 3 => -1 / 120
      | _ => 0 := by
  fin_cases k <;> dsimp only [bmPoly] <;> field_simp <;> ring

private lemma hasDerivAt_bmPoly (h u : ℝ) (k : Fin 4) :
    HasDerivAt (bmPoly h k)
      (match k.1 with
      | 0 => 0
      | 1 => -h⁻¹
      | 2 => u / h ^ 2 - (2 * h)⁻¹
      | 3 => -(10 * h)⁻¹ + u / (2 * h ^ 2) - u ^ 2 / (2 * h ^ 3)
      | _ => 0) u := by
  fin_cases k
  · rw [show bmPoly h ⟨0, by decide⟩ = fun _ ↦ (1 : ℝ) from rfl]
    exact hasDerivAt_const u (1 : ℝ)
  · rw [show bmPoly h ⟨1, by decide⟩ = fun x : ℝ ↦ 1 / 2 - x / h from rfl]
    have hd := (hasDerivAt_const u (1 / 2 : ℝ)).sub ((hasDerivAt_id u).div_const h)
    refine hd.congr_deriv ?_
    simp only []
    ring
  · rw [show bmPoly h ⟨2, by decide⟩ =
      fun x : ℝ ↦ x ^ 2 / (2 * h ^ 2) - x / (2 * h) + 1 / 12 from rfl]
    have hd := (((hasDerivAt_pow 2 u).div_const (2 * h ^ 2)).sub
      ((hasDerivAt_id u).div_const (2 * h))).add (hasDerivAt_const u (1 / 12 : ℝ))
    refine hd.congr_deriv ?_
    simp only []
    ring
  · rw [show bmPoly h ⟨3, by decide⟩ =
      fun x : ℝ ↦ 1 / 120 - x / (10 * h) + x ^ 2 / (4 * h ^ 2) - x ^ 3 / (6 * h ^ 3) from rfl]
    have hd := (((hasDerivAt_const u (1 / 120 : ℝ)).sub
      ((hasDerivAt_id u).div_const (10 * h))).add
        ((hasDerivAt_pow 2 u).div_const (4 * h ^ 2))).sub
        ((hasDerivAt_pow 3 u).div_const (6 * h ^ 3))
    refine hd.congr_deriv ?_
    simp only []
    ring

private def bmPolyLp (h' : ℝ≥0) (k : Fin 4) : Lp ℝ 2 (timeMeasure h') :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure h'
    ((bmPoly_contDiff h' k).continuous.comp NNReal.continuous_coe)).toLp _

private lemma bmPolyLp_ae (h' : ℝ≥0) (k : Fin 4) :
    ⇑(bmPolyLp h' k) =ᵐ[timeMeasure h'] fun s : ℝ≥0 ↦ bmPoly h' k s :=
  MemLp.coeFn_toLp _

private lemma integral_timeMeasure_eq_intervalIntegral_local (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun u hu ↦ mem_Ici.mpr hu.1.le
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · have hmeas : AEStronglyMeasurable f ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap]; exact hint.aestronglyMeasurable
    have hmap_int := integral_map (φ := ((↑) : ℝ≥0 → ℝ))
      (NNReal.continuous_coe.measurable.aemeasurable) hmeas
    rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap, hmap_int]
  · have hnot_map : ¬ Integrable f ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap]; exact hint
    have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦
      hnot_map ((NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

private lemma intervalIntegral_sum_local {ι : Type*} (T : ℝ) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume 0 T) :
    ∫ u in (0 : ℝ)..T, ∑ x ∈ s, f x u = ∑ x ∈ s, ∫ u in (0 : ℝ)..T, f x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hsum_int : IntervalIntegrable (fun u ↦ ∑ x ∈ s, f x u) volume 0 T := by
        have h := IntervalIntegrable.sum (s := s) fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
        rwa [show (∑ i ∈ s, f i) = fun u ↦ ∑ x ∈ s, f x u by ext u; simp] at h
      rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
        ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma inner_bmPolyLp (h' : ℝ≥0) (hh : (0 : ℝ) < h') (k l : Fin 4) :
    ⟪bmPolyLp h' k, bmPolyLp h' l⟫ = if k = l then bmVariance k h' else 0 := by
  have hne : (h' : ℝ) ≠ 0 := hh.ne'
  rw [L2.inner_def]
  have hae : (fun s : ℝ≥0 ↦ ⟪(bmPolyLp h' k) s, (bmPolyLp h' l) s⟫) =ᵐ[timeMeasure h']
      fun s ↦ bmPoly h' k s * bmPoly h' l s := by
    filter_upwards [bmPolyLp_ae h' k, bmPolyLp_ae h' l] with s h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  rw [integral_congr_ae hae, integral_timeMeasure_eq_intervalIntegral_local h'
    (fun u ↦ bmPoly h' k u * bmPoly h' l u)]
  have hexpand : ∀ u : ℝ, bmPoly h' k u * bmPoly h' l u =
      ∑ i : Fin 4, ∑ j : Fin 4, (bmCoeff h' k i * bmCoeff h' l j) * u ^ (i.1 + j.1) := by
    intro u
    rw [bmPoly_eq_sum h' k u, bmPoly_eq_sum h' l u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  simp_rw [hexpand]
  have hint_term : ∀ i j : Fin 4, IntervalIntegrable
      (fun u : ℝ ↦ (bmCoeff h' k i * bmCoeff h' l j) * u ^ (i.1 + j.1)) volume 0 h' :=
    fun i j ↦ (continuous_const.mul (continuous_pow (i.1 + j.1))).intervalIntegrable 0 h'
  rw [intervalIntegral_sum_local (h' : ℝ) Finset.univ
    (fun i u ↦ ∑ j : Fin 4, (bmCoeff h' k i * bmCoeff h' l j) * u ^ (i.1 + j.1))
    fun i _ ↦ by
      have h := IntervalIntegrable.sum (s := Finset.univ) fun j _ ↦ hint_term i j
      rwa [show (∑ j : Fin 4, fun u ↦ (bmCoeff h' k i * bmCoeff h' l j) * u ^ (i.1 + j.1)) =
        fun u ↦ ∑ j : Fin 4, (bmCoeff h' k i * bmCoeff h' l j) * u ^ (i.1 + j.1) by
        ext u; simp] at h]
  have hsum : ∑ i : Fin 4,
      (∫ u in (0 : ℝ)..h', ∑ j : Fin 4, (bmCoeff h' k i * bmCoeff h' l j) * u ^ (i.1 + j.1)) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (bmCoeff h' k i * bmCoeff h' l j) * ((h' : ℝ) ^ (i.1 + j.1 + 1) / (i.1 + j.1 + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_sum_local (h' : ℝ) Finset.univ
      (fun j u ↦ (bmCoeff h' k i * bmCoeff h' l j) * u ^ (i.1 + j.1)) fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero]
    push_cast
    rfl
  rw [hsum]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_four, bmCoeff, bmVariance] <;>
    field_simp <;> ring

private lemma norm_sq_bmPolyLp (h' : ℝ≥0) (hh : (0 : ℝ) < h') (k : Fin 4) :
    ‖bmPolyLp h' k‖ ^ 2 = bmVariance k h' := by
  rw [← real_inner_self_eq_norm_sq, inner_bmPolyLp h' hh k k]
  simp

private lemma bmVec_coord_ae_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (i : Fin d) (k : Fin 4) :
    (fun ω ↦ bmVec k W t₀ t₁ ω i) =ᵐ[P]
      ⇑((isPreBrownianReal_shift_coord hW t₀ i).wienerIntegralL2
        (t₁ - t₀).toNNReal (bmPolyLp (t₁ - t₀).toNNReal k)) := by
  let h' : ℝ≥0 := (t₁ - t₀).toNNReal
  have hh_coe : (h' : ℝ) = t₁ - t₀ := Real.coe_toNNReal _ (sub_pos.mpr hlt).le
  have hh_pos : (0 : ℝ) < h' := by rw [hh_coe]; exact sub_pos.mpr hlt
  have hB := isPreBrownianReal_shift_coord hW t₀ i
  change (fun ω ↦ bmVec k W t₀ t₁ ω i) =ᵐ[P] ⇑(hB.wienerIntegralL2 h' (bmPolyLp h' k))
  have hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ W (t₀ + t : ℝ) ω i - W t₀ ω i) := fun ω ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      ((hW.continuous_path ω).comp (continuous_const.add NNReal.continuous_coe))).sub
      continuous_const
  have hmeas : ∀ t : ℝ≥0, Measurable (fun ω ↦ W (t₀ + t : ℝ) ω i - W t₀ ω i) := fun t ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (hW.measurable_eval _)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval _))
  have hae := wienerIntegralL2_contDiff_ae_eq hB hcont hmeas h' (bmPoly_contDiff h' k)
    (bmPolyLp_ae h' k)
  refine hae.symm.mono fun ω hω ↦ ?_
  rw [← hω]
  dsimp only []
  have hint_nn : ∀ (g : ℝ → ℝ),
      ∫ u in (0 : ℝ)..h', g u * (W (t₀ + u.toNNReal : ℝ) ω i - W t₀ ω i) =
      ∫ u in (0 : ℝ)..(t₁ - t₀), g u * (W (t₀ + u) ω i - W t₀ ω i) := fun g ↦ by
    rw [hh_coe]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (sub_pos.mpr hlt).le] at hu
      rw [Real.coe_toNNReal u hu.1]
  have hderiv_eq : (fun u : ℝ ↦ deriv (bmPoly h' k) u *
      (W (t₀ + u.toNNReal : ℝ) ω i - W t₀ ω i)) =
      fun u : ℝ ↦ (match k.1 with
        | 0 => 0
        | 1 => -(h' : ℝ)⁻¹
        | 2 => u / (h' : ℝ) ^ 2 - (2 * (h' : ℝ))⁻¹
        | 3 => -(10 * (h' : ℝ))⁻¹ + u / (2 * (h' : ℝ) ^ 2) - u ^ 2 / (2 * (h' : ℝ) ^ 3)
        | _ => 0) *
        (W (t₀ + u.toNNReal : ℝ) ω i - W t₀ ω i) := by
    ext u; rw [(hasDerivAt_bmPoly h' u k).deriv]
  rw [bmPoly_eval_end hh_pos.ne' k, hderiv_eq, hint_nn]
  have hproj : ∀ (g : ℝ → EuclideanSpace ℝ (Fin d)), Continuous g →
      (∫ u in (0 : ℝ)..(t₁ - t₀), g u) i = ∫ u in (0 : ℝ)..(t₁ - t₀), g u i := fun g hg ↦
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).intervalIntegral_comp_comm
      (hg.intervalIntegrable 0 _)).symm
  have ht1_eq : (t₀ : ℝ) + (t₁ - t₀) = t₁ := add_sub_cancel _ _
  symm
  fin_cases k
  · change (1 : ℝ) * (W (↑t₀ + ↑h') ω i - W t₀ ω i) -
        ∫ u in (0 : ℝ)..(t₁ - t₀), 0 * (W (t₀ + u) ω i - W t₀ ω i) = bmVec 0 W t₀ t₁ ω i
    simp [hh_coe, ht1_eq, bmVec, bmW_eq]
  · change (-1 / 2 : ℝ) * (W (↑t₀ + ↑h') ω i - W t₀ ω i) -
        ∫ u in (0 : ℝ)..(t₁ - t₀), (-(h' : ℝ)⁻¹) * (W (t₀ + u) ω i - W t₀ ω i) =
        bmVec 1 W t₀ t₁ ω i
    rw [intervalIntegral.integral_const_mul]
    change _ = bmH W t₀ t₁ ω i
    rw [bmH_eq_shifted hW hlt]
    have hcont_w : Continuous (fun u : ℝ ↦ W (t₀ + u) ω - W t₀ ω) :=
      ((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hproj _ hcont_w, hh_coe, ht1_eq]
    ring
  · change (1 / 12 : ℝ) * (W (↑t₀ + ↑h') ω i - W t₀ ω i) -
        ∫ u in (0 : ℝ)..(t₁ - t₀),
          (u / (h' : ℝ) ^ 2 - (2 * (h' : ℝ))⁻¹) * (W (t₀ + u) ω i - W t₀ ω i) =
        bmVec 2 W t₀ t₁ ω i
    change _ = bmK W t₀ t₁ ω i
    rw [bmK_eq_shifted hW hlt]
    have hcont_w : Continuous (fun u : ℝ ↦ ((t₁ - t₀) / 2 - u) • (W (t₀ + u) ω - W t₀ ω)) :=
      (continuous_const.sub continuous_id).smul
        (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hproj _ hcont_w, hh_coe, ht1_eq,
      PiLp.sub_apply]
    have hfn : (fun u : ℝ ↦
        (u / (t₁ - t₀) ^ 2 - (2 * (t₁ - t₀))⁻¹) * (W (t₀ + u) ω i - W t₀ ω i)) =
        fun u ↦ -(((t₁ - t₀) ^ 2)⁻¹ * (((t₁ - t₀) / 2 - u) * (W (t₀ + u) ω i - W t₀ ω i))) := by
      ext u
      have : u / (t₁ - t₀) ^ 2 - (2 * (t₁ - t₀))⁻¹ =
          -(((t₁ - t₀) ^ 2)⁻¹ * ((t₁ - t₀) / 2 - u)) := by
        have hne : t₁ - t₀ ≠ 0 := (sub_pos.mpr hlt).ne'
        field_simp
        ring
      rw [this]
      ring
    rw [hfn, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    ring
  · change (-1 / 120 : ℝ) * (W (↑t₀ + ↑h') ω i - W t₀ ω i) -
        ∫ u in (0 : ℝ)..(t₁ - t₀),
          (-(10 * (h' : ℝ))⁻¹ + u / (2 * (h' : ℝ) ^ 2) - u ^ 2 / (2 * (h' : ℝ) ^ 3)) *
          (W (t₀ + u) ω i - W t₀ ω i) = bmVec 3 W t₀ t₁ ω i
    change _ = bmM W t₀ t₁ ω i
    rw [bmM_eq_shifted hW hlt]
    have hcont_w : Continuous (fun u : ℝ ↦
        ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) • (W (t₀ + u) ω - W t₀ ω)) :=
      (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
          ((continuous_pow 2).div_const 2))).smul
        (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hproj _ hcont_w, hh_coe, ht1_eq]
    have hfn : (fun u : ℝ ↦
        (-(10 * (t₁ - t₀))⁻¹ + u / (2 * (t₁ - t₀) ^ 2) - u ^ 2 / (2 * (t₁ - t₀) ^ 3)) *
        (W (t₀ + u) ω i - W t₀ ω i)) =
        fun u ↦ -(((t₁ - t₀) ^ 3)⁻¹ *
          (((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) *
            (W (t₀ + u) ω i - W t₀ ω i))) := by
      ext u
      have : -(10 * (t₁ - t₀))⁻¹ + u / (2 * (t₁ - t₀) ^ 2) - u ^ 2 / (2 * (t₁ - t₀) ^ 3) =
          -(((t₁ - t₀) ^ 3)⁻¹ * ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2)) := by
        have hne : t₁ - t₀ ≠ 0 := (sub_pos.mpr hlt).ne'
        field_simp
        ring
      rw [this]
      ring
    rw [hfn, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    ring

/-- Coordinate law (`thm:levy_space_time_1_2` and `eq:M_definition`): each coordinate of
`bmVec k W t₀ t₁` has centered Gaussian law
`gaussianReal 0 (Real.toNNReal (bmVariance k (t₁ - t₀)))`. -/
theorem bmVec_coord_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) (i : Fin d) :
    HasLaw (fun ω ↦ bmVec k W t₀ t₁ ω i)
      (gaussianReal 0 (Real.toNNReal (bmVariance k (t₁ - t₀)))) P := by
  let h' : ℝ≥0 := (t₁ - t₀).toNNReal
  have hh_coe : (h' : ℝ) = t₁ - t₀ := Real.coe_toNNReal _ (sub_pos.mpr hlt).le
  have hh_pos : (0 : ℝ) < h' := by rw [hh_coe]; exact sub_pos.mpr hlt
  have hB := isPreBrownianReal_shift_coord hW t₀ i
  have hl := (hB.hasLaw_wienerIntegralL2 h' (bmPolyLp h' k)).congr
    (bmVec_coord_ae_eq_wienerIntegralL2 hW t₀ hlt i k)
  have hvar : ‖bmPolyLp h' k‖₊ ^ 2 = Real.toNNReal (bmVariance k (t₁ - t₀)) := by
    apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnNorm, norm_sq_bmPolyLp h' hh_pos k, hh_coe,
      Real.coe_toNNReal _ (bmVariance_nonneg (sub_pos.mpr hlt).le)]
  rwa [← hvar]

/-- Coordinate independence (`thm:levy_space_time_1_2` and `eq:M_definition`): the coordinates
`i ↦ (ω ↦ bmVec k W t₀ t₁ ω i)` are mutually independent under `P`. -/
theorem iIndepFun_bmVec_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    iIndepFun (fun (i : Fin d) ω ↦ bmVec k W t₀ t₁ ω i) P := by
  have hind_W := (iIndepFun_iff_iIndep _ _ _).mp hW.coord_indep
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  rw [iIndep_iff] at hind_W
  intro s f hf
  exact hind_W s fun i hi ↦ (measurable_coord_bmVec hW t₀ hlt i k).comap_le _ (hf i hi)

/-- Multivariate Gaussian law (`thm:levy_space_time_1_2` and `eq:M_definition`): `bmVec k W t₀ t₁`
has law `N(0, bmVariance k (t₁ - t₀) • I_d)`. -/
theorem bmVec_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    HasLaw (bmVec k W t₀ t₁)
      (multivariateGaussian 0 (bmVariance k (t₁ - t₀) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let v : ℝ := bmVariance k (t₁ - t₀)
  have hv : 0 ≤ v := bmVariance_nonneg (sub_pos.mpr hlt).le
  refine ⟨(measurable_bmVec hW t₀ hlt k).aemeasurable, ?_⟩
  have hcm : ∀ i : Fin d, Measurable (fun ω ↦ bmVec k W t₀ t₁ ω i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (measurable_bmVec hW t₀ hlt k)
  have hpi : P.map (fun ω (i : Fin d) ↦ bmVec k W t₀ t₁ ω i) =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v.toNNReal) := by
    rw [(iIndepFun_bmVec_coord hW t₀ hlt k).map_fun_eq_pi_map fun i ↦ (hcm i).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (bmVec_coord_hasLaw hW t₀ hlt k i).map_eq)
  have hcomp : bmVec k W t₀ t₁ =
      (WithLp.toLp 2) ∘ fun ω (i : Fin d) ↦ bmVec k W t₀ t₁ ω i := by
    ext ω i; rfl
  have hscale : Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v.toNNReal) =
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
        (fun (x : Fin d → ℝ) i ↦ √v * x i) := by
    symm
    rw [Measure.pi_map_pi fun _ : Fin d ↦ (measurable_const_mul √v).aemeasurable]
    congr 1; funext i
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hv, Real.coe_toNNReal v hv]
  have hsqrt : CFC.sqrt (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      √v • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine CFC.sqrt_unique (a := v • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b := √v • (1 : Matrix (Fin d) (Fin d) ℝ)) ?_
      (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg v)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Real.mul_self_sqrt hv]
  have hsplit : (WithLp.toLp 2 ∘ fun (x : Fin d → ℝ) i ↦ √v * x i) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ √v • x) ∘ WithLp.toLp 2 := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (.of_eval hcm), hpi, hscale,
    Measure.map_map (by fun_prop) (by fun_prop), hsplit,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
    multivariateGaussian, hsqrt]
  congr 1; ext x i; simp

/-- Mutual independence of `(W_n, H_n, K_n, M_n)` (`thm:levy_space_time_1_2`,
`eq:M_definition`). -/
theorem iIndepFun_bmVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    iIndepFun (fun k ↦ bmVec k W t₀ t₁) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let h' : ℝ≥0 := (t₁ - t₀).toNNReal
  have hh_coe : (h' : ℝ) = t₁ - t₀ := Real.coe_toNNReal _ (sub_pos.mpr hlt).le
  have hh_pos : (0 : ℝ) < h' := by rw [hh_coe]; exact sub_pos.mpr hlt
  have hgauss_coord : ∀ i : Fin d,
      HasGaussianLaw (fun ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω i) P := fun i ↦ by
    refine (hasGaussianLaw_pi_wienerIntegralL2 (isPreBrownianReal_shift_coord hW t₀ i) h'
      (bmPolyLp h')).congr ?_
    filter_upwards [ae_all_iff.mpr fun k ↦ bmVec_coord_ae_eq_wienerIntegralL2 hW t₀ hlt i k] with
      ω hω
    ext k; exact (hω k).symm
  have hind_coord : iIndepFun (fun (i : Fin d) ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω i) P := by
    have hind_W := (iIndepFun_iff_iIndep _ _ _).mp hW.coord_indep
    rw [iIndepFun_iff_iIndep, iIndep_iff]
    rw [iIndep_iff] at hind_W
    intro s f hf
    refine hind_W s fun i hi ↦ ?_
    have hm : Measurable[MeasurableSpace.comap (fun ω (r : ℝ≥0) ↦ W r ω i) inferInstance]
        (fun ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω i) :=
      (@measurable_pi_iff Ω (Fin 4) (fun _ ↦ ℝ)
        (MeasurableSpace.comap (fun ω (r : ℝ≥0) ↦ W r ω i) inferInstance)
        (fun _ ↦ inferInstance) (fun ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω i)).mpr
        fun k ↦ measurable_coord_bmVec hW t₀ hlt i k
    exact hm.comap_le _ (hf i hi)
  have hjoint_i : HasGaussianLaw (fun ω (i : Fin d) (k : Fin 4) ↦ bmVec k W t₀ t₁ ω i) P :=
    iIndepFun.hasGaussianLaw hgauss_coord hind_coord
  let S : (Fin d → Fin 4 → ℝ) →L[ℝ] (Fin 4 → Fin d → ℝ) :=
    { toFun := fun x k i ↦ x i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hjoint : HasGaussianLaw (fun ω (k : Fin 4) (i : Fin d) ↦ bmVec k W t₀ t₁ ω i) P :=
    hjoint_i.map S
  have hcov : ∀ k l : Fin 4, k ≠ l → ∀ i j : Fin d,
      cov[fun ω ↦ bmVec k W t₀ t₁ ω i, fun ω ↦ bmVec l W t₀ t₁ ω j; P] = 0 := by
    intro k l hkl i j
    rcases eq_or_ne i j with rfl | hij
    · have haek := bmVec_coord_ae_eq_wienerIntegralL2 hW t₀ hlt i k
      have hael := bmVec_coord_ae_eq_wienerIntegralL2 hW t₀ hlt i l
      have hB := isPreBrownianReal_shift_coord hW t₀ i
      have heq_cov :
          cov[fun ω ↦ bmVec k W t₀ t₁ ω i, fun ω ↦ bmVec l W t₀ t₁ ω i; P] =
          cov[⇑(hB.wienerIntegralL2 h' (bmPolyLp h' k)),
            ⇑(hB.wienerIntegralL2 h' (bmPolyLp h' l)); P] := by
        simp only [covariance]
        rw [integral_congr_ae haek, integral_congr_ae hael]
        exact integral_congr_ae (by filter_upwards [haek, hael] with ω hk hl; rw [hk, hl])
      rw [heq_cov, hB.covariance_wienerIntegralL2, inner_bmPolyLp h' hh_pos]; simp [hkl]
    · exact ((hind_coord.indepFun hij).comp (measurable_pi_apply k)
        (measurable_pi_apply l)).covariance_eq_zero
        ((bmVec_coord_hasLaw hW t₀ hlt k i).memLp (memLp_id_gaussianReal 2))
        ((bmVec_coord_hasLaw hW t₀ hlt l j).memLp (memLp_id_gaussianReal 2))
  have hind_raw := HasGaussianLaw.iIndepFun_of_covariance_eval hjoint hcov
  have hcomp_toLp : (fun k ↦ bmVec k W t₀ t₁) =
      fun k ↦ (WithLp.toLp 2) ∘ fun ω i ↦ bmVec k W t₀ t₁ ω i := by ext k ω i; rfl
  rw [hcomp_toLp]
  exact hind_raw.comp (fun _ ↦ WithLp.toLp 2)
    (fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable)

/-- Integrability `MemLp (bmVec k W t₀ t₁) n P` for every `n : ℕ`. -/
theorem memLp_bmVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) (n : ℕ) :
    MemLp (bmVec k W t₀ t₁) n P :=
  memLp_of_coord_hasLaw_gaussianReal (measurable_bmVec hW t₀ hlt k)
    (fun i ↦ by
      have hl := bmVec_coord_hasLaw hW t₀ hlt k i
      have hpos : 0 ≤ bmVariance k (t₁ - t₀) := bmVariance_nonneg (sub_pos.mpr hlt).le
      have hs : (⟨(Real.sqrt (bmVariance k (t₁ - t₀))) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
          Real.toNNReal (bmVariance k (t₁ - t₀)) := by
        apply NNReal.eq; change (Real.sqrt _) ^ 2 = _
        rw [Real.sq_sqrt hpos, Real.coe_toNNReal _ hpos]
      rwa [hs]) n

/-- `L_{2p}` bounds (`eq:levy_area_bounds`) for `W_n, H_n, K_n, M_n`. -/
theorem lpNorm_bmVec_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (bmVec k W t₀ t₁) ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
        Real.sqrt (bmVariance k (t₁ - t₀) * d) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hpos : 0 ≤ bmVariance k (t₁ - t₀) := bmVariance_nonneg (sub_pos.mpr hlt).le
  let s := Real.sqrt (bmVariance k (t₁ - t₀))
  have hs : s ^ 2 = bmVariance k (t₁ - t₀) := Real.sq_sqrt hpos
  have hs_nn : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) = Real.toNNReal (bmVariance k (t₁ - t₀)) := by
    apply NNReal.eq; change s ^ 2 = _; rw [hs, Real.coe_toNNReal _ hpos]
  have hlaw : ∀ i : Fin d, HasLaw (fun ω ↦ bmVec k W t₀ t₁ ω i)
      (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) P := fun i ↦ by
    rw [hs_nn]; exact bmVec_coord_hasLaw hW t₀ hlt k i
  simpa only [hs] using general_multivariate_bound (measurable_bmVec hW t₀ hlt k) hlaw hp

theorem lpNorm_bmW_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (bmW W t₀ t₁) ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
        Real.sqrt (d * (t₁ - t₀)) := by
  change lpNorm (bmVec 0 W t₀ t₁) _ P ≤ _
  simpa [bmVariance, mul_comm] using lpNorm_bmVec_le hW t₀ hlt 0 hp

theorem lpNorm_bmH_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (bmH W t₀ t₁) ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
        Real.sqrt ((1 / 12 : ℝ) * d * (t₁ - t₀)) := by
  change lpNorm (bmVec 1 W t₀ t₁) _ P ≤ _
  simpa [bmVariance, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using
    lpNorm_bmVec_le hW t₀ hlt 1 hp

theorem lpNorm_bmK_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (bmK W t₀ t₁) ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
        Real.sqrt ((1 / 720 : ℝ) * d * (t₁ - t₀)) := by
  change lpNorm (bmVec 2 W t₀ t₁) _ P ≤ _
  simpa [bmVariance, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using
    lpNorm_bmVec_le hW t₀ hlt 2 hp

theorem lpNorm_bmM_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (bmM W t₀ t₁) ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) *
        Real.sqrt ((1 / 100800 : ℝ) * d * (t₁ - t₀)) := by
  change lpNorm (bmVec 3 W t₀ t₁) _ P ≤ _
  simpa [bmVariance, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using
    lpNorm_bmVec_le hW t₀ hlt 3 hp

/-- Independence of `(W_n, H_n, K_n, M_n)` from `ℱ t₀`. -/
theorem indep_bmVec_filtration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    Indep (.comap (bmVec k W t₀ t₁) inferInstance) (ℱ t₀) P :=
  indep_of_indep_of_le_left (hW.indep_shift t₀)
    (measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt k).comap_le

/-- Zero Bochner expectation `∫ ω, bmVec k W t₀ t₁ ω ∂P = 0`. -/
theorem integral_bmVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    ∫ ω, bmVec k W t₀ t₁ ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hint : Integrable (bmVec k W t₀ t₁) P := (memLp_bmVec hW t₀ hlt k 2).integrable one_le_two
  ext i
  have hcomp : (∫ ω, bmVec k W t₀ t₁ ω ∂P) i = ∫ ω, bmVec k W t₀ t₁ ω i ∂P :=
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).integral_comp_comm hint).symm
  rw [hcomp, PiLp.zero_apply, integral_congr_ae (bmVec_coord_ae_eq_wienerIntegralL2 hW t₀ hlt i k)]
  exact (isPreBrownianReal_shift_coord hW t₀ i).integral_wienerIntegralL2_eq_zero _ _

/-- Zero conditional expectation `P[bmVec k W t₀ t₁ | ℱ t₀] =ᵐ[P] 0`. -/
theorem condExp_bmVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    P[bmVec k W t₀ t₁ | ℱ t₀] =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hshift_le :
      MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance ≤
        ‹MeasurableSpace Ω› :=
    (measurable_pi_iff.mpr fun s ↦ (hW.measurable_eval _).sub (hW.measurable_eval _)).comap_le
  have hcond := condExp_indep_eq hshift_le (ℱ.le t₀)
    (measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt k).stronglyMeasurable
    (hW.indep_shift t₀)
  exact hcond.trans (.of_forall fun _ ↦ integral_bmVec_eq_zero hW.toIsStandardBrownianVec t₀ hlt k)

/-- Filtration measurability of `bmVec k W t₀ t₁` at `ℱ t₁.toNNReal`. -/
theorem measurable_bmVec_filtration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    Measurable[ℱ t₁.toNNReal] (bmVec k W t₀ t₁) := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have ht1_nn : 0 ≤ t₁ := t₀.coe_nonneg.trans hlt.le
  have ht1_coe : (t₁.toNNReal : ℝ) = t₁ := Real.coe_toNNReal t₁ ht1_nn
  have ht0_le : t₀ ≤ t₁.toNNReal := by rw [← NNReal.coe_le_coe, ht1_coe]; exact hlt.le
  have hinc : ∀ u ∈ Icc 0 (t₁ - t₀),
      Measurable[ℱ t₁.toNNReal] (fun ω ↦ W (t₀ + u) ω - W t₀ ω) := fun u hu ↦ by
    have hr_le : t₀ + u.toNNReal ≤ t₁.toNNReal := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal u hu.1, ht1_coe]; linarith [hu.2]
    have h1 : Measurable[ℱ t₁.toNNReal] (fun ω ↦ W (t₀ + u) ω) := by
      simpa only [NNReal.coe_add, Real.coe_toNNReal u hu.1] using
        (hW.adapted (t₀ + u.toNNReal)).mono (ℱ.mono hr_le) le_rfl
    exact h1.sub ((hW.adapted t₀).mono (ℱ.mono ht0_le) le_rfl)
  have ht1_eq : (t₀ : ℝ) + (t₁ - t₀) = t₁ := add_sub_cancel _ _
  have hW_end : Measurable[ℱ t₁.toNNReal] (fun ω ↦ W t₁ ω - W t₀ ω) := by
    simpa [ht1_eq] using hinc (t₁ - t₀) (right_mem_Icc.mpr hpos.le)
  fin_cases k
  · rw [show bmVec ⟨0, by decide⟩ W t₀ t₁ = fun ω ↦ W t₁ ω - W t₀ ω from funext (bmW_eq W t₀ t₁)]
    exact hW_end
  · rw [show bmVec ⟨1, by decide⟩ W t₀ t₁ = fun ω ↦
        (t₁ - t₀)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀), (W (t₀ + u) ω - W t₀ ω)) -
          (1 / 2 : ℝ) • (W t₁ ω - W t₀ ω) from
        funext (bmH_eq_shifted hW.toIsStandardBrownianVec hlt)]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ W (t₀ + u) ω - W t₀ ω)
      (fun ω ↦ ((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub
        continuous_const) hinc
    exact (hint.const_smul (t₁ - t₀)⁻¹).sub (hW_end.const_smul (1 / 2 : ℝ))
  · rw [show bmVec ⟨2, by decide⟩ W t₀ t₁ = fun ω ↦
        ((t₁ - t₀) ^ 2)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
            ((t₁ - t₀) / 2 - u) • (W (t₀ + u) ω - W t₀ ω)) +
          (1 / 12 : ℝ) • (W t₁ ω - W t₀ ω) from
        funext (bmK_eq_shifted hW.toIsStandardBrownianVec hlt)]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ ((t₁ - t₀) / 2 - u) • (W (t₀ + u) ω - W t₀ ω))
      (fun ω ↦ (continuous_const.sub continuous_id).smul
        (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const))
      (fun u hu ↦ (hinc u hu).const_smul ((t₁ - t₀) / 2 - u))
    exact (hint.const_smul ((t₁ - t₀) ^ 2)⁻¹).add (hW_end.const_smul (1 / 12 : ℝ))
  · rw [show bmVec ⟨3, by decide⟩ W t₀ t₁ = fun ω ↦
        ((t₁ - t₀) ^ 3)⁻¹ • (∫ u in (0 : ℝ)..(t₁ - t₀),
            ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) •
              (W (t₀ + u) ω - W t₀ ω)) -
          (1 / 120 : ℝ) • (W t₁ ω - W t₀ ω) from
        funext (bmM_eq_shifted hW.toIsStandardBrownianVec hlt)]
    have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le
      (g := fun u ω ↦ ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2) •
        (W (t₀ + u) ω - W t₀ ω))
      (fun ω ↦ (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
          ((continuous_pow 2).div_const 2))).smul
        (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub continuous_const))
      (fun u hu ↦ (hinc u hu).const_smul ((t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2))
    exact (hint.const_smul ((t₁ - t₀) ^ 3)⁻¹).sub (hW_end.const_smul (1 / 120 : ℝ))

/-- Joint independence of `(bmVec · W t₀ t₁)` from `ℱ t₀`. -/
theorem indep_bmVec_tuple_filtration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    Indep (.comap (fun ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω) inferInstance) (ℱ t₀) P :=
  indep_of_indep_of_le_left (hW.indep_shift t₀)
    ((@measurable_pi_iff Ω (Fin 4) (fun _ ↦ EuclideanSpace ℝ (Fin d))
      (MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance)
      (fun _ ↦ inferInstance) (fun ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω)).mpr
      fun k ↦ measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt k).comap_le

/-- Joint independence of `(bmW, bmH, bmK)` from `ℱ t₀`. -/
theorem indep_bmWHK_filtration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    Indep (.comap (fun ω ↦ (bmW W t₀ t₁ ω, bmH W t₀ t₁ ω, bmK W t₀ t₁ ω)) inferInstance)
      (ℱ t₀) P :=
  indep_of_indep_of_le_left (hW.indep_shift t₀)
    ((measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt 0).prodMk
      ((measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt 1).prodMk
        (measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt 2))).comap_le

theorem bmW_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    HasLaw (bmW W t₀ t₁)
      (multivariateGaussian 0 ((t₁ - t₀) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  change HasLaw (bmVec 0 W t₀ t₁) _ P; simpa [bmVariance] using bmVec_hasLaw hW t₀ hlt 0
theorem bmH_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    HasLaw (bmH W t₀ t₁)
      (multivariateGaussian 0 (((t₁ - t₀) / 12) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  change HasLaw (bmVec 1 W t₀ t₁) _ P; simpa [bmVariance] using bmVec_hasLaw hW t₀ hlt 1
theorem bmK_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    HasLaw (bmK W t₀ t₁)
      (multivariateGaussian 0 (((t₁ - t₀) / 720) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  change HasLaw (bmVec 2 W t₀ t₁) _ P; simpa [bmVariance] using bmVec_hasLaw hW t₀ hlt 2
theorem bmM_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    HasLaw (bmM W t₀ t₁)
      (multivariateGaussian 0 (((t₁ - t₀) / 100800) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  change HasLaw (bmVec 3 W t₀ t₁) _ P; simpa [bmVariance] using bmVec_hasLaw hW t₀ hlt 3

theorem measurable_bmW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) : Measurable (bmW W t₀ t₁) := measurable_bmVec hW t₀ hlt 0
theorem measurable_bmH {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) : Measurable (bmH W t₀ t₁) := measurable_bmVec hW t₀ hlt 1
theorem measurable_bmK {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) : Measurable (bmK W t₀ t₁) := measurable_bmVec hW t₀ hlt 2
theorem measurable_bmM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) : Measurable (bmM W t₀ t₁) := measurable_bmVec hW t₀ hlt 3

theorem memLp_bmW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (n : ℕ) : MemLp (bmW W t₀ t₁) n P := memLp_bmVec hW t₀ hlt 0 n
theorem memLp_bmH {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (n : ℕ) : MemLp (bmH W t₀ t₁) n P := memLp_bmVec hW t₀ hlt 1 n
theorem memLp_bmK {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (n : ℕ) : MemLp (bmK W t₀ t₁) n P := memLp_bmVec hW t₀ hlt 2 n
theorem memLp_bmM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (n : ℕ) : MemLp (bmM W t₀ t₁) n P := memLp_bmVec hW t₀ hlt 3 n

theorem condExp_bmW_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P) (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    P[bmW W t₀ t₁ | ℱ t₀] =ᵐ[P] 0 := condExp_bmVec_eq_zero hW t₀ hlt 0
theorem condExp_bmH_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P) (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    P[bmH W t₀ t₁ | ℱ t₀] =ᵐ[P] 0 := condExp_bmVec_eq_zero hW t₀ hlt 1
theorem condExp_bmK_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P) (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    P[bmK W t₀ t₁ | ℱ t₀] =ᵐ[P] 0 := condExp_bmVec_eq_zero hW t₀ hlt 2
theorem condExp_bmM_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P) (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    P[bmM W t₀ t₁ | ℱ t₀] =ᵐ[P] 0 := condExp_bmVec_eq_zero hW t₀ hlt 3

end BrownianPolyFunctionals

end Papers.arxiv_2508_16485

end
