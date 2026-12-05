module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27615.GaussianSteinSemigroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Concrete $N$-Particle Stochastic Branching-Diffusion Realization

Constructs the canonical probability space `(ConstCoeffBDSpace d N, constCoeffBDMeasure ν₀)` and
coupled $N$-particle continuous-time branching-diffusion process
`(constCoeffBDAlive r₀, constCoeffBDPos a₀ D)` on $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$,
proving `isBranchingDiffusionProcess_constCoeff` (`IsBranchingDiffusionProcess`, Eq. (21)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2510_27615

private theorem integrable_sum_finset_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_add := (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h_add.congr (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hat])

private theorem integral_sum_finset_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_head := hg a (Finset.mem_insert_self a t)
    have h_tail : ∀ i ∈ t, Integrable (g i) P := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add h_head (integrable_sum_finset_bd t h_tail), ih h_tail]

private theorem integrable_add_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω + g ω) P :=
  (hf.add hg).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])

/-! ### 3. Coupled $N$-Particle Branching-Diffusion Construction & Realization Theorem -/

section NParticleBranchingModel

/-- Uniform probability measure on `[0, 1]` used for particle survival thresholds. -/
def unitUnifMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_unitUnifMeasure : IsProbabilityMeasure unitUnifMeasure := by
  refine ⟨?_⟩
  rw [unitUnifMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Survival indicator `1_{min(u, 1) ≤ p}` for threshold `p ∈ [0, 1]`. -/
def survInd (p u : ℝ) : ℝ :=
  if min u 1 ≤ p then 1 else 0

private theorem measurable_survInd (p : ℝ) : Measurable (survInd p) := by
  have heq : survInd p = Set.indicator {u : ℝ | min u 1 ≤ p} (fun _ ↦ (1 : ℝ)) := by
    ext u; simp [survInd, Set.indicator_apply]
  rw [heq]
  exact measurable_const.indicator (measurableSet_le (measurable_id.min measurable_const)
    measurable_const)

private theorem abs_survInd_le_one (p u : ℝ) : |survInd p u| ≤ 1 := by
  unfold survInd; split_ifs <;> norm_num

private theorem survInd_sq (p u : ℝ) : (survInd p u) ^ 2 = survInd p u := by
  unfold survInd; split_ifs <;> norm_num

private theorem integral_survInd_unitUnifMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u : ℝ, survInd p u ∂unitUnifMeasure = p := by
  have hae : survInd p =ᵐ[unitUnifMeasure] Set.indicator (Set.Icc (0 : ℝ) p) (fun _ ↦ (1 : ℝ)) := by
    rw [unitUnifMeasure]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [survInd, Set.indicator_apply, Set.mem_Icc, min_eq_left hu.2, hu.1, true_and]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, unitUnifMeasure,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.2 (Set.Icc_subset_Icc_right hp1), integral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal hp0]

/-- Product standard Gaussian measure on `N` independent `d`-dimensional particle noises. -/
def stdGaussianMatrix (d N : ℕ) : Measure (Fin N → Fin d → ℝ) :=
  Measure.pi fun _ : Fin N ↦ stdGaussianVec d

instance isProbabilityMeasure_stdGaussianMatrix (d N : ℕ) :
    IsProbabilityMeasure (stdGaussianMatrix d N) := by
  rw [stdGaussianMatrix]; infer_instance

/-- Product uniform measure on `N` independent survival thresholds. -/
def unitUnifPi (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ unitUnifMeasure

instance isProbabilityMeasure_unitUnifPi (N : ℕ) :
    IsProbabilityMeasure (unitUnifPi N) := by
  rw [unitUnifPi]; infer_instance

/-- Sample space `(x₀, (z, u))` for the $N$-particle constant-coefficient branching-diffusion
system on `Torus2Pi d`. -/
abbrev ConstCoeffBDSpace (d N : ℕ) : Type :=
  (Fin N → Torus2Pi d) × ((Fin N → Fin d → ℝ) × (Fin N → ℝ))

/-- Canonical probability measure `ν₀ ⊗ (γ_{d,N} ⊗ Unif[0,1]^N)` on `ConstCoeffBDSpace d N`. -/
def constCoeffBDMeasure {d N : ℕ} (ν₀ : Measure (Fin N → Torus2Pi d)) :
    Measure (ConstCoeffBDSpace d N) :=
  ν₀.prod ((stdGaussianMatrix d N).prod (unitUnifPi N))

/-- Definitional unfolding of `constCoeffBDMeasure`. -/
theorem constCoeffBDMeasure_def {d N : ℕ} (ν₀ : Measure (Fin N → Torus2Pi d)) :
    constCoeffBDMeasure ν₀ = ν₀.prod ((stdGaussianMatrix d N).prod (unitUnifPi N)) := by rfl

instance isProbabilityMeasure_constCoeffBDMeasure {d N : ℕ}
    (ν₀ : Measure (Fin N → Torus2Pi d)) [IsProbabilityMeasure ν₀] :
    IsProbabilityMeasure (constCoeffBDMeasure ν₀) := by
  rw [constCoeffBDMeasure]; infer_instance

/-- Active particle set `I(t, ω) = {i ∈ Fin N | min(u_i, 1) ≤ exp(-r₀ * t)}` at time `t`. -/
def constCoeffBDAlive {d N : ℕ} (r₀ : ℝ) (t : ℝ) (ω : ConstCoeffBDSpace d N) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ min (ω.2.2 i) 1 ≤ Real.exp (-r₀ * t)

/-- Particle trajectories `X_i(t, ω) = x_{0,i} - a₀ t + √(2 D t) z_i` on `Torus2Pi d`. -/
def constCoeffBDPos {d N : ℕ} (a₀ : Fin d → ℝ) (D : ℝ) (t : ℝ)
    (ω : ConstCoeffBDSpace d N) (i : Fin N) : Torus2Pi d :=
  torusShift (ω.1 i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * ω.2.1 i j)

/-- At `t = 0`, every particle in `Fin N` is alive (`constCoeffBDAlive r₀ 0 ω = Finset.univ`). -/
@[simp]
theorem constCoeffBDAlive_zero {d N : ℕ} (r₀ : ℝ) (ω : ConstCoeffBDSpace d N) :
    constCoeffBDAlive r₀ 0 ω = Finset.univ := by
  ext i; simp [constCoeffBDAlive]

/-- When `r₀ = 0`, no particles die (`constCoeffBDAlive 0 t ω = Finset.univ` for all `t, ω`). -/
@[simp]
theorem constCoeffBDAlive_zero_rate {d N : ℕ} (t : ℝ) (ω : ConstCoeffBDSpace d N) :
    constCoeffBDAlive 0 t ω = Finset.univ := by
  ext i; simp [constCoeffBDAlive]

/-- At `t = 0`, `constCoeffBDPos a₀ D 0 ω i = ω.1 i`. -/
@[simp]
theorem constCoeffBDPos_zero {d N : ℕ} (a₀ : Fin d → ℝ) (D : ℝ)
    (ω : ConstCoeffBDSpace d N) (i : Fin N) :
    constCoeffBDPos a₀ D 0 ω i = ω.1 i := by
  ext j; simp [constCoeffBDPos]

/-- At `t = 0`, the empirical measure of `(constCoeffBDAlive r₀ 0 ω, constCoeffBDPos a₀ D 0 ω)`
equals `empiricalMeasure N ω.1` identically. -/
theorem empiricalMeasure_constCoeffBD_zero {d N : ℕ} (a₀ : Fin d → ℝ) (D r₀ : ℝ)
    (ω : ConstCoeffBDSpace d N) :
    empiricalMeasure N (fun i : constCoeffBDAlive r₀ 0 ω ↦ constCoeffBDPos a₀ D 0 ω i) =
      empiricalMeasure N (fun i : Fin N ↦ ω.1 i) := by
  rw [empiricalMeasure_def, empiricalMeasure_def]
  congr 1
  simp_rw [constCoeffBDPos_zero]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_bij (fun (i : constCoeffBDAlive r₀ 0 ω) _ ↦ (i : Fin N))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j _ ↦ ⟨⟨j, by simp⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Population bound `|constCoeffBDAlive r₀ t ω| ≤ 1 * N` for all `t, ω`. -/
theorem card_constCoeffBDAlive_le {d N : ℕ} (r₀ t : ℝ) (ω : ConstCoeffBDSpace d N) :
    ((constCoeffBDAlive r₀ t ω).card : ℝ) ≤ 1 * (N : ℝ) := by
  rw [one_mul]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

/-- For i.i.d. initial measure `Measure.pi (fun _ : Fin N ↦ initDensityMeasure u₀)`, the initial
positions `ω ↦ ω.1 i` under `constCoeffBDMeasure` have marginal law `initDensityMeasure u₀` and are
pairwise independent. -/
theorem constCoeffBD_iid_init {d N : ℕ} {u₀ : Torus2Pi d → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x)
    (hu₀_mass : ∫ x : Torus2Pi d, u₀ x ∂torusMeasure d = 1) :
    let ν₀ := Measure.pi fun _ : Fin N ↦ initDensityMeasure u₀;
    (∀ i : Fin N, HasLaw (fun ω : ConstCoeffBDSpace d N ↦ ω.1 i)
      (initDensityMeasure u₀) (constCoeffBDMeasure ν₀)) ∧
    (Pairwise fun i l : Fin N ↦
      IndepFun (fun ω : ConstCoeffBDSpace d N ↦ ω.1 i)
        (fun ω : ConstCoeffBDSpace d N ↦ ω.1 l) (constCoeffBDMeasure ν₀)) := by
  intro ν₀
  have : IsProbabilityMeasure (initDensityMeasure u₀) :=
    isProbabilityMeasure_initDensityMeasure hu₀_cont hu₀_nonneg hu₀_mass
  have : IsProbabilityMeasure ν₀ := by dsimp only [ν₀]; infer_instance
  refine ⟨fun i ↦ ?_, fun i l hne ↦ ?_⟩
  · have mp1 := MeasureTheory.measurePreserving_fst (μ := ν₀)
      (ν := (stdGaussianMatrix d N).prod (unitUnifPi N))
    have mp2 := MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ initDensityMeasure u₀) i
    exact (mp2.comp mp1).hasLaw
  · exact indepFun_fst_prod
      (indepFun_eval_pi (fun _ : Fin N ↦ initDensityMeasure u₀) hne)

private theorem meas_constCoeffBDPos {d N : ℕ} (a₀ : Fin d → ℝ) (D t : ℝ) (i : Fin N) :
    Measurable (fun ω : ConstCoeffBDSpace d N ↦ constCoeffBDPos a₀ D t ω i) := by
  have hcont : Continuous (fun ω : ConstCoeffBDSpace d N ↦ constCoeffBDPos a₀ D t ω i) := by
    refine continuous_pi fun j ↦ ?_
    dsimp only [constCoeffBDPos]
    simp_rw [torusShift_def]
    have h1 : Continuous (fun ω : ConstCoeffBDSpace d N ↦ ω.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    have h2 : Continuous (fun ω : ConstCoeffBDSpace d N ↦ ω.2.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    exact h1.add (continuous_quotient_mk'.comp (continuous_const.add (continuous_const.mul h2)))
  exact hcont.measurable

private theorem integral_particleSingle_constCoeffBD {d N : ℕ}
    (ν₀ : Measure (Fin N → Torus2Pi d)) [IsProbabilityMeasure ν₀]
    (a₀ : Fin d → ℝ) (D : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {t : ℝ} (ht : 0 ≤ t)
    {h : Torus2Pi d → ℝ} (hh : Continuous h) (i : Fin N) :
    ∫ ω : ConstCoeffBDSpace d N,
        survInd (Real.exp (-r₀ * t)) (ω.2.2 i) * h (constCoeffBDPos a₀ D t ω i)
        ∂constCoeffBDMeasure ν₀ =
      Real.exp (-r₀ * t) * ∫ x₀ : Fin N → Torus2Pi d,
        singleParticleSemigroup a₀ D h t (x₀ i) ∂ν₀ := by
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  set p := Real.exp (-r₀ * t)
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hmeas_prod : AEStronglyMeasurable
      (fun ω : ConstCoeffBDSpace d N ↦ survInd p (ω.2.2 i) * h (constCoeffBDPos a₀ D t ω i))
      (constCoeffBDMeasure ν₀) :=
    (((measurable_survInd p).comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd))).mul
      (hh.measurable.comp (meas_constCoeffBDPos a₀ D t i))).aestronglyMeasurable
  have hint_prod : Integrable
      (fun ω : ConstCoeffBDSpace d N ↦ survInd p (ω.2.2 i) * h (constCoeffBDPos a₀ D t ω i))
      (constCoeffBDMeasure ν₀) :=
    Integrable.of_bound hmeas_prod (max 0 Mh) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans
        ((Real.norm_eq_abs _ ▸ hMh _ (Set.mem_univ _)).trans (le_max_right 0 Mh)))
  rw [constCoeffBDMeasure, MeasureTheory.integral_prod _ hint_prod]
  have inner_eq : ∀ x₀ : Fin N → Torus2Pi d,
      (∫ q : (Fin N → Fin d → ℝ) × (Fin N → ℝ),
        survInd p (q.2 i) *
          h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 i j))
        ∂((stdGaussianMatrix d N).prod (unitUnifPi N))) =
      p * singleParticleSemigroup a₀ D h t (x₀ i) := by
    intro x₀
    have hz_int : Integrable (fun z : Fin N → Fin d → ℝ ↦
        h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j)))
        (stdGaussianMatrix d N) := by
      have hc : Continuous (fun z : Fin N → Fin d → ℝ ↦
          h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j))) :=
        hh.comp (continuous_pi fun j ↦ by
          simp_rw [torusShift_def]
          exact continuous_const.add
            (continuous_quotient_mk'.comp (continuous_const.add
              (continuous_const.mul ((continuous_apply j).comp (continuous_apply i))))))
      exact Integrable.of_bound hc.aestronglyMeasurable Mh
        (ae_of_all _ fun z ↦ hMh _ (Set.mem_univ _))
    have hu_int : Integrable (fun u : Fin N → ℝ ↦ survInd p (u i)) (unitUnifPi N) :=
      Integrable.of_bound (((measurable_survInd p).comp
        (measurable_pi_apply i)).aestronglyMeasurable) 1
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact abs_survInd_le_one p _)
    have hmul_eq : (∫ q : (Fin N → Fin d → ℝ) × (Fin N → ℝ),
        h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 i j)) *
          survInd p (q.2 i) ∂((stdGaussianMatrix d N).prod (unitUnifPi N))) =
        (∫ z, h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j))
          ∂stdGaussianMatrix d N) * (∫ u, survInd p (u i) ∂unitUnifPi N) :=
      integral_prod_mul (f := fun z : Fin N → Fin d → ℝ ↦
        h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j)))
        (g := fun u : Fin N → ℝ ↦ survInd p (u i))
    have hcomm : (∫ q : (Fin N → Fin d → ℝ) × (Fin N → ℝ),
        survInd p (q.2 i) *
          h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 i j))
        ∂((stdGaussianMatrix d N).prod (unitUnifPi N))) =
        ∫ q : (Fin N → Fin d → ℝ) × (Fin N → ℝ),
        h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 i j)) *
          survInd p (q.2 i) ∂((stdGaussianMatrix d N).prod (unitUnifPi N)) :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hcomm, hmul_eq]
    have hz_eval : (∫ z : Fin N → Fin d → ℝ,
        h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j))
        ∂stdGaussianMatrix d N) = singleParticleSemigroup a₀ D h t (x₀ i) := by
      have hlawz : HasLaw (fun z : Fin N → Fin d → ℝ ↦ z i) (stdGaussianVec d)
          (stdGaussianMatrix d N) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ stdGaussianVec d) i).hasLaw
      have hc : Continuous (fun w : Fin d → ℝ ↦
          h (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * w j))) :=
        hh.comp (continuous_pi fun j ↦ by
          simp_rw [torusShift_def]
          exact continuous_const.add
            (continuous_quotient_mk'.comp (continuous_const.add
              (continuous_const.mul (continuous_apply j)))))
      simpa only [Function.comp_def, singleParticleSemigroup_def] using
        hlawz.integral_comp hc.aestronglyMeasurable
    have hu_eval : (∫ u : Fin N → ℝ, survInd p (u i) ∂unitUnifPi N) = p := by
      have hlawu : HasLaw (fun u : Fin N → ℝ ↦ u i) unitUnifMeasure (unitUnifPi N) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ unitUnifMeasure) i).hasLaw
      have hc := hlawu.integral_comp (measurable_survInd p).aestronglyMeasurable
      dsimp only [Function.comp_def] at hc
      rw [hc, integral_survInd_unitUnifMeasure hp0 hp1]
    rw [hz_eval, hu_eval, mul_comm]
  simp_rw [constCoeffBDPos, inner_eq, integral_const_mul]

private theorem integral_particleSum_constCoeffBD {d N : ℕ}
    (ν₀ : Measure (Fin N → Torus2Pi d)) [IsProbabilityMeasure ν₀]
    (a₀ : Fin d → ℝ) (D : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {t : ℝ} (ht : 0 ≤ t)
    {h : Torus2Pi d → ℝ} (hh : Continuous h) :
    ∫ ω : ConstCoeffBDSpace d N,
        (∑ i ∈ constCoeffBDAlive r₀ t ω, h (constCoeffBDPos a₀ D t ω i))
        ∂constCoeffBDMeasure ν₀ =
      ∫ x₀ : Fin N → Torus2Pi d,
        (∑ i : Fin N, Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D h t (x₀ i)) ∂ν₀ := by
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  set p := Real.exp (-r₀ * t)
  have hsum_eq : ∀ ω : ConstCoeffBDSpace d N,
      (∑ i ∈ constCoeffBDAlive r₀ t ω, h (constCoeffBDPos a₀ D t ω i)) =
      ∑ i : Fin N, survInd p (ω.2.2 i) * h (constCoeffBDPos a₀ D t ω i) := fun ω ↦ by
    rw [constCoeffBDAlive, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [survInd, p]
  simp_rw [hsum_eq]
  have hint_w : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable
      (fun ω : ConstCoeffBDSpace d N ↦ survInd p (ω.2.2 i) * h (constCoeffBDPos a₀ D t ω i))
      (constCoeffBDMeasure ν₀) := fun i _ ↦
    Integrable.of_bound
      ((((measurable_survInd p).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd))).mul
        (hh.measurable.comp (meas_constCoeffBDPos a₀ D t i)))).aestronglyMeasurable
      (max 0 Mh) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans
          ((Real.norm_eq_abs _ ▸ hMh _ (Set.mem_univ _)).trans
            (le_max_right 0 Mh)))
  have hint_x : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable
      (fun x₀ : Fin N → Torus2Pi d ↦ p * singleParticleSemigroup a₀ D h t (x₀ i)) ν₀ :=
    fun i _ ↦ Integrable.of_bound
      ((continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hh t).comp
        (continuous_apply i))).aestronglyMeasurable)
      (p * max 0 Mh) (ae_of_all _ fun x₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (abs_singleParticleSemigroup_le a₀ D (le_max_left 0 Mh)
            (fun y ↦ (Real.norm_eq_abs _ ▸ hMh y (Set.mem_univ y)).trans
              (le_max_right 0 Mh)) t (x₀ i))
          (Real.exp_pos _).le)
  rw [integral_sum_finset_bd Finset.univ hint_w, integral_sum_finset_bd Finset.univ hint_x]
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_particleSingle_constCoeffBD ν₀ a₀ D hr₀ ht hh i).trans
      (integral_const_mul p _).symm

private theorem integral_particleOffDiag_constCoeffBD {d N : ℕ}
    (ν₀ : Measure (Fin N → Torus2Pi d)) [IsProbabilityMeasure ν₀]
    (a₀ : Fin d → ℝ) (D : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {t : ℝ} (ht : 0 ≤ t)
    {h₁ h₂ : Torus2Pi d → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    {i l : Fin N} (hne : i ≠ l) :
    ∫ ω : ConstCoeffBDSpace d N,
        (survInd (Real.exp (-r₀ * t)) (ω.2.2 i) * h₁ (constCoeffBDPos a₀ D t ω i)) *
          (survInd (Real.exp (-r₀ * t)) (ω.2.2 l) * h₂ (constCoeffBDPos a₀ D t ω l))
        ∂constCoeffBDMeasure ν₀ =
      ∫ x₀ : Fin N → Torus2Pi d,
        (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D h₁ t (x₀ i)) *
          (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D h₂ t (x₀ l)) ∂ν₀ := by
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hh₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hh₂.continuousOn
  set p := Real.exp (-r₀ * t)
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hmeas_i : Measurable (fun ω : ConstCoeffBDSpace d N ↦
      survInd p (ω.2.2 i) * h₁ (constCoeffBDPos a₀ D t ω i)) :=
    ((measurable_survInd p).comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd))).mul
      (hh₁.measurable.comp (meas_constCoeffBDPos a₀ D t i))
  have hmeas_l : Measurable (fun ω : ConstCoeffBDSpace d N ↦
      survInd p (ω.2.2 l) * h₂ (constCoeffBDPos a₀ D t ω l)) :=
    ((measurable_survInd p).comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_snd))).mul
      (hh₂.measurable.comp (meas_constCoeffBDPos a₀ D t l))
  have hint_prod : Integrable (fun ω : ConstCoeffBDSpace d N ↦
      (survInd p (ω.2.2 i) * h₁ (constCoeffBDPos a₀ D t ω i)) *
        (survInd p (ω.2.2 l) * h₂ (constCoeffBDPos a₀ D t ω l)))
      (constCoeffBDMeasure ν₀) :=
    Integrable.of_bound (hmeas_i.mul hmeas_l).aestronglyMeasurable
      (max 0 M₁ * max 0 M₂) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        exact mul_le_mul
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans
            ((Real.norm_eq_abs _ ▸ hM₁ _ (Set.mem_univ _)).trans
              (le_max_right 0 M₁)))
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans
            ((Real.norm_eq_abs _ ▸ hM₂ _ (Set.mem_univ _)).trans
              (le_max_right 0 M₂)))
          (by positivity) (by positivity))
  rw [constCoeffBDMeasure, MeasureTheory.integral_prod _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only [constCoeffBDPos]
  have hrearr : (fun q : (Fin N → Fin d → ℝ) × (Fin N → ℝ) ↦
      (survInd p (q.2 i) *
          h₁ (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 i j))) *
        (survInd p (q.2 l) *
          h₂ (torusShift (x₀ l) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 l j)))) =
      fun q ↦
        (h₁ (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 i j)) *
          h₂ (torusShift (x₀ l) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * q.1 l j))) *
        (survInd p (q.2 i) * survInd p (q.2 l)) := by ext q; ring
  rw [hrearr, integral_prod_mul
    (f := fun z : Fin N → Fin d → ℝ ↦
      h₁ (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j)) *
        h₂ (torusShift (x₀ l) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z l j)))
    (g := fun u : Fin N → ℝ ↦ survInd p (u i) * survInd p (u l))]
  have hc₁ : Continuous (fun w : Fin d → ℝ ↦
      h₁ (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * w j))) :=
    hh₁.comp (continuous_pi fun j ↦ by
      simp_rw [torusShift_def]
      exact continuous_const.add
        (continuous_quotient_mk'.comp (continuous_const.add
          (continuous_const.mul (continuous_apply j)))))
  have hc₂ : Continuous (fun w : Fin d → ℝ ↦
      h₂ (torusShift (x₀ l) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * w j))) :=
    hh₂.comp (continuous_pi fun j ↦ by
      simp_rw [torusShift_def]
      exact continuous_const.add
        (continuous_quotient_mk'.comp (continuous_const.add
          (continuous_const.mul (continuous_apply j)))))
  have hz_ind : IndepFun
      (fun z : Fin N → Fin d → ℝ ↦
        h₁ (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j)))
      (fun z : Fin N → Fin d → ℝ ↦
        h₂ (torusShift (x₀ l) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z l j)))
      (stdGaussianMatrix d N) :=
    (indepFun_eval_pi (fun _ : Fin N ↦ stdGaussianVec d) hne).comp hc₁.measurable hc₂.measurable
  have hz_eq := hz_ind.integral_mul_eq_mul_integral
    (hc₁.comp (continuous_apply i)).aestronglyMeasurable
    (hc₂.comp (continuous_apply l)).aestronglyMeasurable
  dsimp only [Pi.mul_apply] at hz_eq
  have hz_i : (∫ z : Fin N → Fin d → ℝ,
      h₁ (torusShift (x₀ i) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z i j))
      ∂stdGaussianMatrix d N) = singleParticleSemigroup a₀ D h₁ t (x₀ i) := by
    have hlaw : HasLaw (fun z : Fin N → Fin d → ℝ ↦ z i) (stdGaussianVec d)
        (stdGaussianMatrix d N) :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ stdGaussianVec d) i).hasLaw
    simpa only [Function.comp_def, singleParticleSemigroup_def] using
      hlaw.integral_comp hc₁.aestronglyMeasurable
  have hz_l : (∫ z : Fin N → Fin d → ℝ,
      h₂ (torusShift (x₀ l) (fun j ↦ -a₀ j * t + Real.sqrt (2 * D * t) * z l j))
      ∂stdGaussianMatrix d N) = singleParticleSemigroup a₀ D h₂ t (x₀ l) := by
    have hlaw : HasLaw (fun z : Fin N → Fin d → ℝ ↦ z l) (stdGaussianVec d)
        (stdGaussianMatrix d N) :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ stdGaussianVec d) l).hasLaw
    simpa only [Function.comp_def, singleParticleSemigroup_def] using
      hlaw.integral_comp hc₂.aestronglyMeasurable
  have hu_ind : IndepFun (fun u : Fin N → ℝ ↦ survInd p (u i))
      (fun u : Fin N → ℝ ↦ survInd p (u l)) (unitUnifPi N) :=
    (indepFun_eval_pi (fun _ : Fin N ↦ unitUnifMeasure) hne).comp
      (measurable_survInd p) (measurable_survInd p)
  have hu_eq := hu_ind.integral_mul_eq_mul_integral
    ((measurable_survInd p).comp (measurable_pi_apply i)).aestronglyMeasurable
    ((measurable_survInd p).comp (measurable_pi_apply l)).aestronglyMeasurable
  dsimp only [Pi.mul_apply] at hu_eq
  have hu_one : ∀ m : Fin N, (∫ u : Fin N → ℝ, survInd p (u m) ∂unitUnifPi N) = p := fun m ↦ by
    have hlaw : HasLaw (fun u : Fin N → ℝ ↦ u m) unitUnifMeasure (unitUnifPi N) :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ unitUnifMeasure) m).hasLaw
    have hc := hlaw.integral_comp (measurable_survInd p).aestronglyMeasurable
    dsimp only [Function.comp_def] at hc
    rw [hc, integral_survInd_unitUnifMeasure hp0 hp1]
  rw [hz_eq, hz_i, hz_l, hu_eq, hu_one i, hu_one l]
  ring

private theorem integral_pairSq_constCoeffBD {d N : ℕ}
    (ν₀ : Measure (Fin N → Torus2Pi d)) [IsProbabilityMeasure ν₀]
    (a₀ : Fin d → ℝ) (D : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {t : ℝ} (ht : 0 ≤ t)
    {f : Torus2Pi d → ℝ} (hf_cont : Continuous f) :
    ∫ ω : ConstCoeffBDSpace d N,
        (measurePairing f
          (empiricalMeasure N (fun i : constCoeffBDAlive r₀ t ω ↦ constCoeffBDPos a₀ D t ω i))) ^ 2
        ∂constCoeffBDMeasure ν₀ =
      ∫ x₀ : Fin N → Torus2Pi d,
        (((N : ℝ)⁻¹) ^ 2 * ((∑ i : Fin N, Real.exp (-r₀ * t) *
            singleParticleSemigroup a₀ D (fun y ↦ (f y) ^ 2) t (x₀ i)) +
          ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
            (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)) *
              (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ l)))) ∂ν₀ := by
  have hf2_cont : Continuous (fun y ↦ (f y) ^ 2) := hf_cont.pow 2
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  let Bf : ℝ := max 0 Mf
  have hBf_nn : 0 ≤ Bf := le_max_left 0 Mf
  have hBf : ∀ y, |f y| ≤ Bf := fun y ↦
    (Real.norm_eq_abs _ ▸ hMf y (Set.mem_univ y)).trans (le_max_right 0 Mf)
  set p := Real.exp (-r₀ * t)
  have hpair_sq : ∀ ω : ConstCoeffBDSpace d N,
      (measurePairing f
        (empiricalMeasure N (fun i : constCoeffBDAlive r₀ t ω ↦
          constCoeffBDPos a₀ D t ω i))) ^ 2 =
      ((N : ℝ)⁻¹) ^ 2 * ((∑ i ∈ constCoeffBDAlive r₀ t ω,
          (f (constCoeffBDPos a₀ D t ω i)) ^ 2) +
        ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
          (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
            (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l))) := by
    intro ω
    rw [measurePairing_empiricalMeasure_finset N _ _ hf_cont.measurable, mul_pow]
    congr 1
    have hsum_ind : (∑ i ∈ constCoeffBDAlive r₀ t ω, f (constCoeffBDPos a₀ D t ω i)) =
        ∑ i : Fin N, survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i) := by
      rw [constCoeffBDAlive, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [survInd, p]
    have hsum_sq_ind : (∑ i ∈ constCoeffBDAlive r₀ t ω,
        (f (constCoeffBDPos a₀ D t ω i)) ^ 2) =
        ∑ i : Fin N, (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) ^ 2 := by
      rw [constCoeffBDAlive, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, survInd_sq]; simp [survInd, p]
    rw [hsum_ind, hsum_sq_ind, sq, Finset.sum_mul]
    have hsplit : ∀ i : Fin N,
        (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
          (∑ l : Fin N, survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l)) =
        (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) ^ 2 +
          ∑ l ∈ Finset.univ.erase i,
            (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
              (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l)) := fun i ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
  simp_rw [hpair_sq, integral_const_mul]
  have hdiag_int : Integrable (fun ω : ConstCoeffBDSpace d N ↦
      ∑ i ∈ constCoeffBDAlive r₀ t ω, (f (constCoeffBDPos a₀ D t ω i)) ^ 2)
      (constCoeffBDMeasure ν₀) := by
    have heq : (fun ω : ConstCoeffBDSpace d N ↦
        ∑ i ∈ constCoeffBDAlive r₀ t ω, (f (constCoeffBDPos a₀ D t ω i)) ^ 2) =
        fun ω ↦ ∑ i : Fin N, survInd p (ω.2.2 i) * (f (constCoeffBDPos a₀ D t ω i)) ^ 2 := by
      ext ω; rw [constCoeffBDAlive, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [survInd, p]
    rw [heq]
    exact integrable_sum_finset_bd Finset.univ fun i _ ↦
      Integrable.of_bound
        ((((measurable_survInd p).comp ((measurable_pi_apply i).comp
          (measurable_snd.comp measurable_snd))).mul
          (hf2_cont.measurable.comp (meas_constCoeffBDPos a₀ D t i)))).aestronglyMeasurable
        (Bf ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (sq_nonneg (f (constCoeffBDPos a₀ D t ω i))), ← sq_abs]
          exact (mul_le_of_le_one_left (sq_nonneg _) (abs_survInd_le_one p _)).trans
            (pow_le_pow_left₀ (abs_nonneg _) (hBf _) 2))
  have hoff_pair_int : ∀ i l : Fin N, Integrable (fun ω : ConstCoeffBDSpace d N ↦
      (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
        (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l)))
      (constCoeffBDMeasure ν₀) := fun i l ↦
    Integrable.of_bound
      (((((measurable_survInd p).comp ((measurable_pi_apply i).comp
          (measurable_snd.comp measurable_snd))).mul
          (hf_cont.measurable.comp (meas_constCoeffBDPos a₀ D t i))).mul
        (((measurable_survInd p).comp ((measurable_pi_apply l).comp
          (measurable_snd.comp measurable_snd))).mul
          (hf_cont.measurable.comp (meas_constCoeffBDPos a₀ D t l))))).aestronglyMeasurable
      (Bf ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
        exact mul_le_mul
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans (hBf _))
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans (hBf _))
          (by positivity) hBf_nn)
  have hx_int : ∀ i l : Fin N, Integrable (fun x₀ : Fin N → Torus2Pi d ↦
      (p * singleParticleSemigroup a₀ D f t (x₀ i)) *
        (p * singleParticleSemigroup a₀ D f t (x₀ l))) ν₀ := fun i l ↦
    Integrable.of_bound
      (((continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hf_cont t).comp
          (continuous_apply i))).mul
        (continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hf_cont t).comp
          (continuous_apply l)))).aestronglyMeasurable)
      ((p * Bf) ^ 2) (ae_of_all _ fun x₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), sq]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _)
            (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _)
            (Real.exp_pos _).le)
          (by positivity) (by positivity))
  have hx_d_int : Integrable (fun x₀ : Fin N → Torus2Pi d ↦
      ∑ i : Fin N, p * singleParticleSemigroup a₀ D (fun y ↦ (f y) ^ 2) t (x₀ i)) ν₀ :=
    integrable_sum_finset_bd Finset.univ fun i _ ↦
      Integrable.of_bound
        ((continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hf2_cont t).comp
          (continuous_apply i))).aestronglyMeasurable)
        (p * Bf ^ 2) (ae_of_all _ fun x₀ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (abs_singleParticleSemigroup_le a₀ D (sq_nonneg Bf)
              (fun y ↦ by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact
                pow_le_pow_left₀ (abs_nonneg _) (hBf y) 2) t _)
            (Real.exp_pos _).le)
  rw [integral_add hdiag_int (integrable_sum_finset_bd Finset.univ fun i _ ↦
      integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦ hoff_pair_int i l),
    integral_particleSum_constCoeffBD ν₀ a₀ D hr₀ ht hf2_cont,
    integral_sum_finset_bd Finset.univ fun i _ ↦
      integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦ hoff_pair_int i l]
  have hoff_eq : (∑ i : Fin N, ∫ ω, (∑ l ∈ Finset.univ.erase i,
      (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
        (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l))) ∂constCoeffBDMeasure ν₀) =
      ∫ x₀, (∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
        (p * singleParticleSemigroup a₀ D f t (x₀ i)) *
          (p * singleParticleSemigroup a₀ D f t (x₀ l))) ∂ν₀ := by
    rw [integral_sum_finset_bd Finset.univ fun i _ ↦
      integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦ hx_int i l]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset_bd (Finset.univ.erase i) fun l _ ↦ hoff_pair_int i l,
      integral_sum_finset_bd (Finset.univ.erase i) fun l _ ↦ hx_int i l]
    exact Finset.sum_congr rfl fun l hl ↦
      integral_particleOffDiag_constCoeffBD ν₀ a₀ D hr₀ ht hf_cont hf_cont
        (Finset.mem_erase.1 hl).1.symm
  rw [hoff_eq, ← integral_add hx_d_int (integrable_sum_finset_bd Finset.univ fun i _ ↦
    integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦ hx_int i l),
    ← integral_const_mul]

/-- **Existence / Realization Theorem for `IsBranchingDiffusionProcess` (Eq. (21))**: for every
dimension `d`, particle count `N`, time horizon `T`, drift `a₀ : Fin d → ℝ`, diffusion `D ≥ 0`,
non-conservative death rate `-r₀ ≤ 0` (`r₀ ≥ 0`), Fourier cutoff `K : ℕ`, and initial probability
law `ν₀` on `Fin N → Torus2Pi d`, `(constCoeffBDAlive r₀, constCoeffBDPos a₀ D)` on
`(ConstCoeffBDSpace d N, constCoeffBDMeasure ν₀)` satisfies `IsBranchingDiffusionProcess`. -/
theorem isBranchingDiffusionProcess_constCoeff {d : ℕ} (a₀ : Fin d → ℝ) {D r₀ : ℝ}
    (hD : 0 ≤ D) (hr₀ : 0 ≤ r₀) (K N : ℕ) (T : ℝ)
    (ν₀ : Measure (Fin N → Torus2Pi d)) [IsProbabilityMeasure ν₀] :
    IsBranchingDiffusionProcess (fun _ ↦ a₀) D (fun _ ↦ -r₀) K N T
      (constCoeffBDMeasure ν₀) (constCoeffBDAlive r₀) (constCoeffBDPos a₀ D) := by
  rw [isBranchingDiffusionProcess_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t _ i
    have heq : {ω : ConstCoeffBDSpace d N | i ∈ constCoeffBDAlive r₀ t ω} =
        {ω | min (ω.2.2 i) 1 ≤ Real.exp (-r₀ * t)} := by
      ext ω; simp [constCoeffBDAlive]
    rw [heq]
    exact measurableSet_le
      (((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).min measurable_const)
      measurable_const
  · intro t _ i
    exact meas_constCoeffBDPos a₀ D t i
  · -- Continuity of first and second empirical moments on `[0, T]`
    intro f hf
    have hf_cont : Continuous f := hf.continuous
    have hf2_cont : Continuous (fun y ↦ (f y) ^ 2) := hf_cont.pow 2
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    let Bf : ℝ := max 0 Mf
    have hBf_nn : 0 ≤ Bf := le_max_left 0 Mf
    have hBf : ∀ y, |f y| ≤ Bf := fun y ↦
      (Real.norm_eq_abs _ ▸ hMf y (Set.mem_univ y)).trans (le_max_right 0 Mf)
    have hm1_eq : ∀ t ∈ Set.Icc 0 T,
        (∫ ω, measurePairing f
          (empiricalMeasure N (fun i : constCoeffBDAlive r₀ t ω ↦ constCoeffBDPos a₀ D t ω i))
          ∂constCoeffBDMeasure ν₀) =
        ∫ x₀ : Fin N → Torus2Pi d,
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
            Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)) ∂ν₀ := by
      intro t ht
      simp_rw [measurePairing_empiricalMeasure_finset N _ _ hf_cont.measurable, integral_const_mul,
        integral_particleSum_constCoeffBD ν₀ a₀ D hr₀ ht.1 hf_cont]
    have hm2_eq : ∀ t ∈ Set.Icc 0 T,
        (∫ ω, (measurePairing f
          (empiricalMeasure N (fun i : constCoeffBDAlive r₀ t ω ↦ constCoeffBDPos a₀ D t ω i))) ^ 2
          ∂constCoeffBDMeasure ν₀) =
        ∫ x₀ : Fin N → Torus2Pi d,
          (((N : ℝ)⁻¹) ^ 2 * ((∑ i : Fin N, Real.exp (-r₀ * t) *
              singleParticleSemigroup a₀ D (fun y ↦ (f y) ^ 2) t (x₀ i)) +
            ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
              (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)) *
                (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ l)))) ∂ν₀ :=
      fun t ht ↦ integral_pairSq_constCoeffBD ν₀ a₀ D hr₀ ht.1 hf_cont
    constructor
    · refine ContinuousOn.congr ?_ hm1_eq
      refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun t₀ ↦ ?_)
      let C₁ : ℝ := (N : ℝ)⁻¹ * ((N : ℝ) * (Real.exp (|r₀| * (|t₀| + 1)) * Bf))
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C₁)
        (Eventually.of_forall fun t ↦ (continuous_const.mul
          (continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul
            ((continuous_singleParticleSemigroup_space a₀ D hf_cont t).comp
              (continuous_apply i)))).aestronglyMeasurable)
        (Eventually.mono (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦ ae_of_all _ fun x₀ ↦ ?_)
        (integrable_const C₁) (ae_of_all _ fun x₀ ↦ ?_)
      · have ht_bd : -r₀ * t ≤ |r₀| * (|t₀| + 1) := by
          have h1 : |t| ≤ |t₀| + 1 := by
            have hd : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 ht
            linarith [abs_sub_abs_le_abs_sub t t₀]
          calc -r₀ * t ≤ |-r₀ * t| := le_abs_self _
            _ = |r₀| * |t| := by rw [abs_mul, abs_neg]
            _ ≤ |r₀| * (|t₀| + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg r₀)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin N, |Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)|
            ≤ ∑ _ : Fin N, Real.exp (|r₀| * (|t₀| + 1)) * Bf :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul (Real.exp_le_exp.2 ht_bd)
                  (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t (x₀ i))
                  (abs_nonneg _) (Real.exp_pos _).le
          _ = (N : ℝ) * (Real.exp (|r₀| * (|t₀| + 1)) * Bf) := by simp
      · exact (continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_singleParticleSemigroup_time a₀ D hf_cont (x₀ i)))).continuousAt
    · refine ContinuousOn.congr ?_ hm2_eq
      refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun t₀ ↦ ?_)
      let E₀ : ℝ := Real.exp (|r₀| * (|t₀| + 1))
      let C₂ : ℝ := ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * (E₀ * Bf ^ 2) +
        (N : ℝ) * ((N : ℝ) * (E₀ * Bf) ^ 2))
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C₂)
        (Eventually.of_forall fun t ↦ (continuous_const.mul
          ((continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul
              ((continuous_singleParticleSemigroup_space a₀ D hf2_cont t).comp
                (continuous_apply i))).add
            (continuous_sum_finset Finset.univ fun i _ ↦
              continuous_sum_finset (Finset.univ.erase i) fun l _ ↦
                (continuous_const.mul
                  ((continuous_singleParticleSemigroup_space a₀ D hf_cont t).comp
                    (continuous_apply i))).mul
                  (continuous_const.mul
                    ((continuous_singleParticleSemigroup_space a₀ D hf_cont t).comp
                      (continuous_apply l)))))).aestronglyMeasurable)
        (Eventually.mono (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦ ae_of_all _ fun x₀ ↦ ?_)
        (integrable_const C₂) (ae_of_all _ fun x₀ ↦ ?_)
      · have ht_bd : Real.exp (-r₀ * t) ≤ E₀ := by
          refine Real.exp_le_exp.2 ?_
          have h1 : |t| ≤ |t₀| + 1 := by
            have hd : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 ht
            linarith [abs_sub_abs_le_abs_sub t t₀]
          calc -r₀ * t ≤ |-r₀ * t| := le_abs_self _
            _ = |r₀| * |t| := by rw [abs_mul, abs_neg]
            _ ≤ |r₀| * (|t₀| + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg r₀)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : Fin N,
                |Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D (fun y ↦ (f y) ^ 2) t (x₀ i)|
              ≤ ∑ _ : Fin N, Real.exp (|r₀| * (|t₀| + 1)) * Bf ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul ht_bd
                    (abs_singleParticleSemigroup_le a₀ D (sq_nonneg Bf)
                      (fun y ↦ by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact
                        pow_le_pow_left₀ (abs_nonneg _) (hBf y) 2) t (x₀ i))
                    (abs_nonneg _) (Real.exp_pos _).le
            _ = (N : ℝ) * (Real.exp (|r₀| * (|t₀| + 1)) * Bf ^ 2) := by simp
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : Fin N, |∑ l ∈ Finset.univ.erase i,
                (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)) *
                  (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ l))|
              ≤ ∑ _ : Fin N, (N : ℝ) * (Real.exp (|r₀| * (|t₀| + 1)) * Bf) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  calc ∑ l ∈ Finset.univ.erase i,
                        |(Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)) *
                          (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ l))|
                      ≤ ∑ _ ∈ Finset.univ.erase i,
                          (Real.exp (|r₀| * (|t₀| + 1)) * Bf) ^ 2 :=
                        Finset.sum_le_sum fun l _ ↦ by
                          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), sq]
                          exact mul_le_mul
                            (mul_le_mul ht_bd (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _)
                              (abs_nonneg _) (Real.exp_pos _).le)
                            (mul_le_mul ht_bd (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _)
                              (abs_nonneg _) (Real.exp_pos _).le)
                            (by positivity) (by positivity)
                    _ ≤ (N : ℝ) * (Real.exp (|r₀| * (|t₀| + 1)) * Bf) ^ 2 := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                        exact mul_le_mul_of_nonneg_right
                          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
                          (sq_nonneg _)
            _ = (N : ℝ) * ((N : ℝ) * (Real.exp (|r₀| * (|t₀| + 1)) * Bf) ^ 2) := by simp
      · exact (continuous_const.mul
          ((continuous_sum_finset Finset.univ fun i _ ↦
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                (continuous_singleParticleSemigroup_time a₀ D hf2_cont (x₀ i))).add
            (continuous_sum_finset Finset.univ fun i _ ↦
              continuous_sum_finset (Finset.univ.erase i) fun l _ ↦
                ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                  (continuous_singleParticleSemigroup_time a₀ D hf_cont (x₀ i))).mul
                ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                  (continuous_singleParticleSemigroup_time a₀ D hf_cont (x₀ l)))))).continuousAt
  · -- First moment derivative (`HasDerivAt` on `(0, T)`)
    intro f hf t ht
    have hf1 : TorusContDiff 1 f := hf.of_le (by norm_num)
    have hf_cont : Continuous f := hf.continuous
    let L₀ : Torus2Pi d → ℝ := fun y ↦
      -(∑ j : Fin d, torusGrad f y j * a₀ j) + D * torusLaplacian f y - r₀ * f y
    have hL₀_cont : Continuous L₀ := by
      dsimp only [L₀]
      simp_rw [torusGrad_def, torusLaplacian_def]
      refine ((continuous_sum_finset Finset.univ fun j _ ↦
        (continuous_torusPartialDeriv j hf1).mul continuous_const).neg.add
        (continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
          continuous_torusPartialDeriv j (torusContDiff_one_torusPartialDeriv j hf)))).sub
        (continuous_const.mul hf_cont)
    obtain ⟨ML, hML⟩ := isCompact_univ.exists_bound_of_continuousOn hL₀_cont.continuousOn
    let BL : ℝ := max 0 ML
    have hBL_nn : 0 ≤ BL := le_max_left 0 ML
    have hBL : ∀ y, |L₀ y| ≤ BL := fun y ↦
      (Real.norm_eq_abs _ ▸ hML y (Set.mem_univ y)).trans (le_max_right 0 ML)
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    let Bf : ℝ := max 0 Mf
    have hBf_nn : 0 ≤ Bf := le_max_left 0 Mf
    have hBf : ∀ y, |f y| ≤ Bf := fun y ↦
      (Real.norm_eq_abs _ ▸ hMf y (Set.mem_univ y)).trans (le_max_right 0 Mf)
    let F : ℝ → (Fin N → Torus2Pi d) → ℝ := fun τ x₀ ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ i)
    let F' : ℝ → (Fin N → Torus2Pi d) → ℝ := fun τ x₀ ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ i)
    have hs_nhds : Set.Ioo (0 : ℝ) T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hF_cont : ∀ τ : ℝ, Continuous (F τ) := fun τ ↦
      continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul
        ((continuous_singleParticleSemigroup_space a₀ D hf_cont τ).comp (continuous_apply i)))
    have hF'_cont : ∀ τ : ℝ, Continuous (F' τ) := fun τ ↦
      continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul
        ((continuous_singleParticleSemigroup_space a₀ D hL₀_cont τ).comp (continuous_apply i)))
    have hFt_int : Integrable (F t) ν₀ :=
      Integrable.of_bound (hF_cont t).aestronglyMeasurable
        ((N : ℝ)⁻¹ * ((N : ℝ) * (Real.exp (-r₀ * t) * Bf))) (ae_of_all _ fun x₀ ↦ by
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (by positivity)
          calc ∑ i : Fin N, |Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)|
              ≤ ∑ _ : Fin N, Real.exp (-r₀ * t) * Bf := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _)
                  (Real.exp_pos _).le
            _ = (N : ℝ) * (Real.exp (-r₀ * t) * Bf) := by simp)
    have hpt_deriv : ∀ x₀ : Fin N → Torus2Pi d, ∀ τ ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt (fun u ↦ F u x₀) (F' τ x₀) τ := by
      intro x₀ τ hτ
      dsimp only [F, F']
      refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (N : ℝ)⁻¹
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r₀ * u)) (-r₀ * Real.exp (-r₀ * τ)) τ :=
        (((hasDerivAt_id τ).const_mul (-r₀)).exp).congr_deriv (by dsimp only [id]; ring)
      have hsem := hasDerivAt_singleParticleSemigroup a₀ hD hf hτ.1 (x₀ i)
      refine (hexp.mul hsem).congr_deriv ?_
      have hlin : singleParticleSemigroup a₀ D L₀ τ (x₀ i) =
          singleParticleSemigroup a₀ D
            (fun y ↦ -(∑ j : Fin d, torusGrad f y j * a₀ j) + D * torusLaplacian f y) τ (x₀ i) -
          r₀ * singleParticleSemigroup a₀ D f τ (x₀ i) := by
        simp only [singleParticleSemigroup_def, L₀]
        have hi1 : Integrable (fun w : Fin d → ℝ ↦
            -(∑ j : Fin d, torusGrad f
              (torusShift (x₀ i) (fun j' ↦ -a₀ j' * τ + Real.sqrt (2 * D * τ) * w j')) j * a₀ j) +
            D * torusLaplacian f
              (torusShift (x₀ i) (fun j' ↦ -a₀ j' * τ + Real.sqrt (2 * D * τ) * w j')))
            (stdGaussianVec d) := by
          have hc : Continuous (fun y : Torus2Pi d ↦
              -(∑ j : Fin d, torusGrad f y j * a₀ j) + D * torusLaplacian f y) := by
            simp_rw [torusGrad_def, torusLaplacian_def]
            exact (continuous_sum_finset Finset.univ fun j _ ↦
              (continuous_torusPartialDeriv j hf1).mul continuous_const).neg.add
              (continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
                continuous_torusPartialDeriv j (torusContDiff_one_torusPartialDeriv j hf)))
          obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact Integrable.of_bound (hc.comp (continuous_pi fun j' ↦ by
            simp_rw [torusShift_def]
            exact continuous_const.add
              (continuous_quotient_mk'.comp (continuous_const.add
                (continuous_const.mul (continuous_apply j')))))).aestronglyMeasurable M₁
            (ae_of_all _ fun w ↦ hM₁ _ (Set.mem_univ _))
        have hi2 : Integrable (fun w : Fin d → ℝ ↦ r₀ * f
            (torusShift (x₀ i) (fun j' ↦ -a₀ j' * τ + Real.sqrt (2 * D * τ) * w j')))
            (stdGaussianVec d) :=
          (Integrable.of_bound (hf_cont.comp (continuous_pi fun j' ↦ by
            simp_rw [torusShift_def]
            exact continuous_const.add
              (continuous_quotient_mk'.comp (continuous_const.add
                (continuous_const.mul (continuous_apply j')))))).aestronglyMeasurable Mf
            (ae_of_all _ fun w ↦ hMf _ (Set.mem_univ _))).const_mul r₀
        rw [integral_sub hi1 hi2, integral_const_mul]
      rw [hlin]; ring
    have hpt_bd : ∀ x₀ : Fin N → Torus2Pi d, ∀ τ ∈ Set.Ioo (0 : ℝ) T,
        ‖F' τ x₀‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * BL) := by
      intro x₀ τ hτ
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      calc ∑ i : Fin N, |Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ i)|
          ≤ ∑ _ : Fin N, BL := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (Real.exp_le_one_iff.2 (by nlinarith [hτ.1]))).trans
              (abs_singleParticleSemigroup_le a₀ D hBL_nn hBL τ (x₀ i))
        _ = (N : ℝ) * BL := by simp
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Eventually.of_forall fun τ ↦ (hF_cont τ).aestronglyMeasurable) hFt_int
      (hF'_cont t).aestronglyMeasurable (ae_of_all _ hpt_bd) (integrable_const _)
      (ae_of_all _ hpt_deriv)
    have hcongr : (fun τ ↦ ∫ ω, measurePairing f
        (empiricalMeasure N (fun i : constCoeffBDAlive r₀ τ ω ↦ constCoeffBDPos a₀ D τ ω i))
        ∂constCoeffBDMeasure ν₀) =ᶠ[𝓝 t] fun τ ↦ ∫ x₀, F τ x₀ ∂ν₀ := by
      filter_upwards [hs_nhds] with τ hτ
      simp_rw [measurePairing_empiricalMeasure_finset N _ _ hf_cont.measurable, integral_const_mul,
        integral_particleSum_constCoeffBD ν₀ a₀ D hr₀ hτ.1.le hf_cont, ← integral_const_mul, F]
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hderiv hcongr) ?_
    symm
    have hgen_eq : ∀ ω : ConstCoeffBDSpace d N,
        branchingGeneratorPairing (fun _ ↦ a₀) D (fun _ ↦ -r₀) K N
          (constCoeffBDAlive r₀ t ω) (constCoeffBDPos a₀ D t ω) f =
        (N : ℝ)⁻¹ * ∑ i ∈ constCoeffBDAlive r₀ t ω, L₀ (constCoeffBDPos a₀ D t ω i) := by
      intro ω
      have hg1 : Measurable (fun x : Torus2Pi d ↦ ∑ j : Fin d, torusGrad f x j * a₀ j) := by
        simp_rw [torusGrad_def]
        exact (continuous_sum_finset Finset.univ fun j _ ↦
          (continuous_torusPartialDeriv j hf1).mul continuous_const).measurable
      have hg2 : Measurable (torusLaplacian f) := by
        rw [funext fun x ↦ torusLaplacian_def f x]
        exact (continuous_sum_finset Finset.univ fun j _ ↦
          continuous_torusPartialDeriv j (torusContDiff_one_torusPartialDeriv j hf)).measurable
      have hg3 : Measurable (fun x : Torus2Pi d ↦ f x * (-r₀)) :=
        (hf_cont.mul continuous_const).measurable
      simp only [branchingGeneratorPairing_def,
        measurePairing_empiricalMeasure_finset N _ _ hg1,
        measurePairing_empiricalMeasure_finset N _ _ hg2,
        measurePairing_empiricalMeasure_finset N _ _ hg3]
      rw [← mul_neg, ← mul_assoc D, mul_comm D (N : ℝ)⁻¹, mul_assoc (N : ℝ)⁻¹, ← mul_add,
        ← mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [L₀]; ring
    simp_rw [hgen_eq, integral_const_mul,
      integral_particleSum_constCoeffBD ν₀ a₀ D hr₀ ht.1.le hL₀_cont, ← integral_const_mul, F']
  · -- Second moment derivative (`HasDerivAt` on `(0, T)`)
    intro f hf t ht
    have hf1 : TorusContDiff 1 f := hf.of_le (by norm_num)
    have hf_cont : Continuous f := hf.continuous
    have hf2_smooth : TorusContDiff 2 (fun y ↦ (f y) ^ 2) := torusContDiff_sq hf
    have hf2_cont : Continuous (fun y ↦ (f y) ^ 2) := hf_cont.pow 2
    let L₀ : Torus2Pi d → ℝ := fun y ↦
      -(∑ j : Fin d, torusGrad f y j * a₀ j) + D * torusLaplacian f y - r₀ * f y
    let L₂ : Torus2Pi d → ℝ := fun y ↦
      -(∑ j : Fin d, torusGrad (fun w ↦ (f w) ^ 2) y j * a₀ j) +
        D * torusLaplacian (fun w ↦ (f w) ^ 2) y - r₀ * (f y) ^ 2
    have hL₂_eq : ∀ y : Torus2Pi d,
        L₂ y = 2 * f y * L₀ y + 2 * D * (∑ j : Fin d, (torusGrad f y j) ^ 2) +
          |-r₀| * (f y) ^ 2 := fun y ↦ by
      dsimp only [L₂, L₀]
      simp_rw [torusGrad_sq hf1 y, torusLaplacian_sq hf y, abs_neg, abs_of_nonneg hr₀]
      have hsum : (∑ j : Fin d, 2 * f y * torusGrad f y j * a₀ j) =
          2 * f y * ∑ j : Fin d, torusGrad f y j * a₀ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
    have hL₀_cont : Continuous L₀ := by
      dsimp only [L₀]
      simp_rw [torusGrad_def, torusLaplacian_def]
      exact ((continuous_sum_finset Finset.univ fun j _ ↦
        (continuous_torusPartialDeriv j hf1).mul continuous_const).neg.add
        (continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
          continuous_torusPartialDeriv j (torusContDiff_one_torusPartialDeriv j hf)))).sub
        (continuous_const.mul hf_cont)
    have hL₂_cont : Continuous L₂ := by
      rw [funext hL₂_eq]
      simp_rw [torusGrad_def]
      exact (((continuous_const.mul hf_cont).mul hL₀_cont).add
        (continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
          (continuous_torusPartialDeriv j hf1).pow 2))).add (continuous_const.mul hf2_cont)
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    let Bf : ℝ := max 0 Mf
    have hBf_nn : 0 ≤ Bf := le_max_left 0 Mf
    have hBf : ∀ y, |f y| ≤ Bf := fun y ↦
      (Real.norm_eq_abs _ ▸ hMf y (Set.mem_univ y)).trans (le_max_right 0 Mf)
    obtain ⟨ML₀, hML₀⟩ := isCompact_univ.exists_bound_of_continuousOn hL₀_cont.continuousOn
    let BL₀ : ℝ := max 0 ML₀
    have hBL₀_nn : 0 ≤ BL₀ := le_max_left 0 ML₀
    have hBL₀ : ∀ y, |L₀ y| ≤ BL₀ := fun y ↦
      (Real.norm_eq_abs _ ▸ hML₀ y (Set.mem_univ y)).trans (le_max_right 0 ML₀)
    obtain ⟨ML₂, hML₂⟩ := isCompact_univ.exists_bound_of_continuousOn hL₂_cont.continuousOn
    let BL₂ : ℝ := max 0 ML₂
    have hBL₂_nn : 0 ≤ BL₂ := le_max_left 0 ML₂
    have hBL₂ : ∀ y, |L₂ y| ≤ BL₂ := fun y ↦
      (Real.norm_eq_abs _ ▸ hML₂ y (Set.mem_univ y)).trans (le_max_right 0 ML₂)
    let G : ℝ → (Fin N → Torus2Pi d) → ℝ := fun τ x₀ ↦
      ((N : ℝ)⁻¹) ^ 2 * ((∑ i : Fin N, Real.exp (-r₀ * τ) *
          singleParticleSemigroup a₀ D (fun y ↦ (f y) ^ 2) τ (x₀ i)) +
        ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
          (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ i)) *
            (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ l)))
    let G' : ℝ → (Fin N → Torus2Pi d) → ℝ := fun τ x₀ ↦
      ((N : ℝ)⁻¹) ^ 2 * ((∑ i : Fin N, Real.exp (-r₀ * τ) *
          singleParticleSemigroup a₀ D L₂ τ (x₀ i)) +
        ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
          ((Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ i)) *
              (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ l)) +
            (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ i)) *
              (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ l))))
    have hs_nhds : Set.Ioo (0 : ℝ) T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hG_cont : ∀ τ : ℝ, Continuous (G τ) := fun τ ↦
      continuous_const.mul
        ((continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul
            ((continuous_singleParticleSemigroup_space a₀ D hf2_cont τ).comp
              (continuous_apply i))).add
          (continuous_sum_finset Finset.univ fun i _ ↦
            continuous_sum_finset (Finset.univ.erase i) fun l _ ↦
              (continuous_const.mul
                ((continuous_singleParticleSemigroup_space a₀ D hf_cont τ).comp
                  (continuous_apply i))).mul
              (continuous_const.mul
                ((continuous_singleParticleSemigroup_space a₀ D hf_cont τ).comp
                  (continuous_apply l)))))
    have hG'_cont : ∀ τ : ℝ, Continuous (G' τ) := fun τ ↦
      continuous_const.mul
        ((continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul
            ((continuous_singleParticleSemigroup_space a₀ D hL₂_cont τ).comp
              (continuous_apply i))).add
          (continuous_sum_finset Finset.univ fun i _ ↦
            continuous_sum_finset (Finset.univ.erase i) fun l _ ↦
              ((continuous_const.mul
                  ((continuous_singleParticleSemigroup_space a₀ D hL₀_cont τ).comp
                    (continuous_apply i))).mul
                (continuous_const.mul
                  ((continuous_singleParticleSemigroup_space a₀ D hf_cont τ).comp
                    (continuous_apply l)))).add
              ((continuous_const.mul
                  ((continuous_singleParticleSemigroup_space a₀ D hf_cont τ).comp
                    (continuous_apply i))).mul
                (continuous_const.mul
                  ((continuous_singleParticleSemigroup_space a₀ D hL₀_cont τ).comp
                    (continuous_apply l))))))
    have hGt_int : Integrable (G t) ν₀ := by
      refine Integrable.of_bound (hG_cont t).aestronglyMeasurable
        (((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * Bf ^ 2 + (N : ℝ) * ((N : ℝ) * Bf ^ 2)))
        (ae_of_all _ fun x₀ ↦ ?_)
      dsimp only [G]
      have hp1 : Real.exp (-r₀ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin N,
              |Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D (fun y ↦ (f y) ^ 2) t (x₀ i)|
            ≤ ∑ _ : Fin N, Bf ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                (abs_singleParticleSemigroup_le a₀ D (sq_nonneg Bf)
                  (fun y ↦ by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact
                    pow_le_pow_left₀ (abs_nonneg _) (hBf y) 2) t _)
          _ = (N : ℝ) * Bf ^ 2 := by simp
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin N, |∑ l ∈ Finset.univ.erase i,
              (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)) *
                (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ l))|
            ≤ ∑ _ : Fin N, (N : ℝ) * Bf ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ l ∈ Finset.univ.erase i,
                    |(Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ i)) *
                      (Real.exp (-r₀ * t) * singleParticleSemigroup a₀ D f t (x₀ l))|
                  ≤ ∑ _ ∈ Finset.univ.erase i, Bf ^ 2 := Finset.sum_le_sum fun l _ ↦ by
                    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), sq]
                    exact mul_le_mul
                      ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                        (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _))
                      ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                        (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _))
                      (by positivity) hBf_nn
                _ ≤ (N : ℝ) * Bf ^ 2 := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right
                      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
                      (sq_nonneg Bf)
          _ = (N : ℝ) * ((N : ℝ) * Bf ^ 2) := by simp
    have h1_deriv : ∀ (g gL : Torus2Pi d → ℝ), TorusContDiff 2 g →
        (∀ y, gL y = -(∑ j : Fin d, torusGrad g y j * a₀ j) + D * torusLaplacian g y - r₀ * g y) →
        ∀ (y₀ : Torus2Pi d), ∀ τ ∈ Set.Ioo (0 : ℝ) T,
          HasDerivAt (fun u ↦ Real.exp (-r₀ * u) * singleParticleSemigroup a₀ D g u y₀)
            (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D gL τ y₀) τ := by
      intro g gL hg hgL y₀ τ hτ
      have hg1 : TorusContDiff 1 g := hg.of_le (by norm_num)
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r₀ * u)) (-r₀ * Real.exp (-r₀ * τ)) τ :=
        (((hasDerivAt_id τ).const_mul (-r₀)).exp).congr_deriv (by dsimp only [id]; ring)
      have hsem := hasDerivAt_singleParticleSemigroup a₀ hD hg hτ.1 y₀
      refine (hexp.mul hsem).congr_deriv ?_
      have hlin : singleParticleSemigroup a₀ D gL τ y₀ =
          singleParticleSemigroup a₀ D
            (fun y ↦ -(∑ j : Fin d, torusGrad g y j * a₀ j) + D * torusLaplacian g y) τ y₀ -
          r₀ * singleParticleSemigroup a₀ D g τ y₀ := by
        rw [funext hgL]; simp only [singleParticleSemigroup_def]
        have hc1 : Continuous (fun y : Torus2Pi d ↦
            -(∑ j : Fin d, torusGrad g y j * a₀ j) + D * torusLaplacian g y) := by
          simp_rw [torusGrad_def, torusLaplacian_def]
          exact (continuous_sum_finset Finset.univ fun j _ ↦
            (continuous_torusPartialDeriv j hg1).mul continuous_const).neg.add
            (continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
              continuous_torusPartialDeriv j (torusContDiff_one_torusPartialDeriv j hg)))
        obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hc1.continuousOn
        obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
        have hi1 : Integrable (fun w : Fin d → ℝ ↦
            -(∑ j : Fin d, torusGrad g
              (torusShift y₀ (fun j' ↦ -a₀ j' * τ + Real.sqrt (2 * D * τ) * w j')) j * a₀ j) +
            D * torusLaplacian g
              (torusShift y₀ (fun j' ↦ -a₀ j' * τ + Real.sqrt (2 * D * τ) * w j')))
            (stdGaussianVec d) :=
          Integrable.of_bound (hc1.comp (continuous_pi fun j' ↦ by
            simp_rw [torusShift_def]
            exact continuous_const.add
              (continuous_quotient_mk'.comp (continuous_const.add
                (continuous_const.mul (continuous_apply j')))))).aestronglyMeasurable M₁
            (ae_of_all _ fun w ↦ hM₁ _ (Set.mem_univ _))
        have hi2 : Integrable (fun w : Fin d → ℝ ↦ r₀ * g
            (torusShift y₀ (fun j' ↦ -a₀ j' * τ + Real.sqrt (2 * D * τ) * w j')))
            (stdGaussianVec d) :=
          (Integrable.of_bound (hg.continuous.comp (continuous_pi fun j' ↦ by
            simp_rw [torusShift_def]
            exact continuous_const.add
              (continuous_quotient_mk'.comp (continuous_const.add
                (continuous_const.mul (continuous_apply j')))))).aestronglyMeasurable M₂
            (ae_of_all _ fun w ↦ hM₂ _ (Set.mem_univ _))).const_mul r₀
        rw [integral_sub hi1 hi2, integral_const_mul]
      rw [hlin]; ring
    have hpt_deriv : ∀ x₀ : Fin N → Torus2Pi d, ∀ τ ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt (fun u ↦ G u x₀) (G' τ x₀) τ := by
      intro x₀ τ hτ
      dsimp only [G, G']
      refine ((HasDerivAt.fun_sum fun i _ ↦
          h1_deriv (fun y ↦ (f y) ^ 2) L₂ hf2_smooth (fun _ ↦ rfl) (x₀ i) τ hτ).add
        (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_)).const_mul
          (((N : ℝ)⁻¹) ^ 2)
      exact (h1_deriv f L₀ hf (fun _ ↦ rfl) (x₀ i) τ hτ).mul
        (h1_deriv f L₀ hf (fun _ ↦ rfl) (x₀ l) τ hτ)
    let BG' : ℝ := ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * BL₂ +
      (N : ℝ) * ((N : ℝ) * (2 * BL₀ * Bf)))
    have hpt_bd : ∀ x₀ : Fin N → Torus2Pi d, ∀ τ ∈ Set.Ioo (0 : ℝ) T, ‖G' τ x₀‖ ≤ BG' := by
      intro x₀ τ hτ
      dsimp only [G', BG']
      have hp1 : Real.exp (-r₀ * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin N, |Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₂ τ (x₀ i)|
            ≤ ∑ _ : Fin N, BL₂ := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                (abs_singleParticleSemigroup_le a₀ D hBL₂_nn hBL₂ τ _)
          _ = (N : ℝ) * BL₂ := by simp
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin N, |∑ l ∈ Finset.univ.erase i,
              ((Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ i)) *
                  (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ l)) +
                (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ i)) *
                  (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ l)))|
            ≤ ∑ _ : Fin N, (N : ℝ) * (2 * BL₀ * Bf) := Finset.sum_le_sum fun i _ ↦ by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ l ∈ Finset.univ.erase i, _
                  ≤ ∑ _ ∈ Finset.univ.erase i, (2 * BL₀ * Bf) := Finset.sum_le_sum fun l _ ↦ by
                    have hb1 : |(Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ i)) *
                        (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ l))| ≤
                        BL₀ * Bf := by
                      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                      exact mul_le_mul
                        ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                          (abs_singleParticleSemigroup_le a₀ D hBL₀_nn hBL₀ τ _))
                        ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                          (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf τ _))
                        (by positivity) hBL₀_nn
                    have hb2 : |(Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D f τ (x₀ i)) *
                        (Real.exp (-r₀ * τ) * singleParticleSemigroup a₀ D L₀ τ (x₀ l))| ≤
                        Bf * BL₀ := by
                      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                      exact mul_le_mul
                        ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                          (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf τ _))
                        ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans
                          (abs_singleParticleSemigroup_le a₀ D hBL₀_nn hBL₀ τ _))
                        (by positivity) hBf_nn
                    exact (abs_add_le _ _).trans (by linarith)
                _ ≤ (N : ℝ) * (2 * BL₀ * Bf) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right
                      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
                      (by positivity)
          _ = (N : ℝ) * ((N : ℝ) * (2 * BL₀ * Bf)) := by simp
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Eventually.of_forall fun τ ↦ (hG_cont τ).aestronglyMeasurable) hGt_int
      (hG'_cont t).aestronglyMeasurable (ae_of_all _ hpt_bd) (integrable_const BG')
      (ae_of_all _ hpt_deriv)
    -- Match LHS eventually on `(0, T)` and RHS at `t`
    have hG_lhs : ∀ τ ∈ Set.Ioo (0 : ℝ) T,
        (∫ ω, (measurePairing f
          (empiricalMeasure N (fun i : constCoeffBDAlive r₀ τ ω ↦ constCoeffBDPos a₀ D τ ω i))) ^ 2
          ∂constCoeffBDMeasure ν₀) = ∫ x₀, G τ x₀ ∂ν₀ :=
      fun τ hτ ↦ integral_pairSq_constCoeffBD ν₀ a₀ D hr₀ hτ.1.le hf_cont
    refine HasDerivAt.congr_deriv
      (HasDerivAt.congr_of_eventuallyEq hderiv
        (Eventually.mono hs_nhds fun τ hτ ↦ hG_lhs τ hτ)) ?_
    symm
    set p := Real.exp (-r₀ * t)
    have hrhs_pt : ∀ ω : ConstCoeffBDSpace d N,
        2 * measurePairing f
          (empiricalMeasure N (fun i : constCoeffBDAlive r₀ t ω ↦ constCoeffBDPos a₀ D t ω i)) *
          branchingGeneratorPairing (fun _ ↦ a₀) D (fun _ ↦ -r₀) K N
            (constCoeffBDAlive r₀ t ω) (constCoeffBDPos a₀ D t ω) f +
        branchingMartingaleQv D (fun _ ↦ -r₀) K N
          (constCoeffBDAlive r₀ t ω) (constCoeffBDPos a₀ D t ω) f =
        ((N : ℝ)⁻¹) ^ 2 * ((∑ i ∈ constCoeffBDAlive r₀ t ω, L₂ (constCoeffBDPos a₀ D t ω i)) +
          ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
            ((survInd p (ω.2.2 i) * L₀ (constCoeffBDPos a₀ D t ω i)) *
                (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l)) +
              (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
                (survInd p (ω.2.2 l) * L₀ (constCoeffBDPos a₀ D t ω l)))) := by
      intro ω
      have hg1 : Measurable (fun x : Torus2Pi d ↦ ∑ j : Fin d, torusGrad f x j * a₀ j) := by
        simp_rw [torusGrad_def]
        exact (continuous_sum_finset Finset.univ fun j _ ↦
          (continuous_torusPartialDeriv j hf1).mul continuous_const).measurable
      have hg2 : Measurable (torusLaplacian f) := by
        rw [funext fun x ↦ torusLaplacian_def f x]
        exact (continuous_sum_finset Finset.univ fun j _ ↦
          continuous_torusPartialDeriv j (torusContDiff_one_torusPartialDeriv j hf)).measurable
      have hg3 : Measurable (fun x : Torus2Pi d ↦ f x * (-r₀)) :=
        (hf_cont.mul continuous_const).measurable
      have hgen_ω : branchingGeneratorPairing (fun _ ↦ a₀) D (fun _ ↦ -r₀) K N
          (constCoeffBDAlive r₀ t ω) (constCoeffBDPos a₀ D t ω) f =
          (N : ℝ)⁻¹ * ∑ i ∈ constCoeffBDAlive r₀ t ω, L₀ (constCoeffBDPos a₀ D t ω i) := by
        simp only [branchingGeneratorPairing_def,
          measurePairing_empiricalMeasure_finset N _ _ hg1,
          measurePairing_empiricalMeasure_finset N _ _ hg2,
          measurePairing_empiricalMeasure_finset N _ _ hg3]
        rw [← mul_neg, ← mul_assoc D, mul_comm D (N : ℝ)⁻¹, mul_assoc (N : ℝ)⁻¹, ← mul_add,
          ← mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [L₀]; ring
      rw [measurePairing_empiricalMeasure_finset N _ _ hf_cont.measurable, hgen_ω,
        branchingMartingaleQv_def]
      dsimp only
      have hsum_f : (∑ i ∈ constCoeffBDAlive r₀ t ω, f (constCoeffBDPos a₀ D t ω i)) =
          ∑ i : Fin N, survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i) := by
        rw [constCoeffBDAlive, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [survInd, p]
      have hsum_L₀ : (∑ i ∈ constCoeffBDAlive r₀ t ω, L₀ (constCoeffBDPos a₀ D t ω i)) =
          ∑ i : Fin N, survInd p (ω.2.2 i) * L₀ (constCoeffBDPos a₀ D t ω i) := by
        rw [constCoeffBDAlive, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [survInd, p]
      have hprod_expand :
          2 * (∑ i ∈ constCoeffBDAlive r₀ t ω, f (constCoeffBDPos a₀ D t ω i)) *
            (∑ l ∈ constCoeffBDAlive r₀ t ω, L₀ (constCoeffBDPos a₀ D t ω l)) =
          (∑ i ∈ constCoeffBDAlive r₀ t ω,
              2 * f (constCoeffBDPos a₀ D t ω i) * L₀ (constCoeffBDPos a₀ D t ω i)) +
            ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
              ((survInd p (ω.2.2 i) * L₀ (constCoeffBDPos a₀ D t ω i)) *
                  (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l)) +
                (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
                  (survInd p (ω.2.2 l) * L₀ (constCoeffBDPos a₀ D t ω l))) := by
        let A : Fin N → ℝ := fun i ↦ survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)
        let B : Fin N → ℝ := fun i ↦ survInd p (ω.2.2 i) * L₀ (constCoeffBDPos a₀ D t ω i)
        have hdiag_2 : (∑ i ∈ constCoeffBDAlive r₀ t ω,
            2 * f (constCoeffBDPos a₀ D t ω i) * L₀ (constCoeffBDPos a₀ D t ω i)) =
            ∑ i : Fin N, 2 * A i * B i := by
          rw [constCoeffBDAlive, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [A, B]
          change (if min (ω.2.2 i) 1 ≤ p then
              2 * f (constCoeffBDPos a₀ D t ω i) * L₀ (constCoeffBDPos a₀ D t ω i) else 0) = _
          by_cases hmem : min (ω.2.2 i) 1 ≤ p <;> simp only [survInd, hmem, ↓reduceIte] <;> ring
        rw [hsum_f, hsum_L₀, hdiag_2]
        change 2 * (∑ i : Fin N, A i) * (∑ l : Fin N, B l) =
          (∑ i : Fin N, 2 * A i * B i) +
            ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, (B i * A l + A i * B l)
        have hAB : (∑ i : Fin N, A i) * (∑ l : Fin N, B l) =
            (∑ i : Fin N, A i * B i) + ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, A i * B l := by
          rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)],
            Finset.sum_add_distrib]
        have hBA : (∑ i : Fin N, B i) * (∑ l : Fin N, A l) =
            (∑ i : Fin N, B i * A i) + ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, B i * A l := by
          rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)],
            Finset.sum_add_distrib]
        have hcomm : (∑ i : Fin N, B i) * (∑ l : Fin N, A l) =
            (∑ i : Fin N, A i) * (∑ l : Fin N, B l) := mul_comm _ _
        have hadd := congrArg₂ (· + ·) hBA hAB
        rw [hcomm, ← two_mul] at hadd
        rw [mul_assoc, hadd]
        have hrearr_sum :
            ((∑ i : Fin N, B i * A i) + ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, B i * A l) +
              ((∑ i : Fin N, A i * B i) + ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, A i * B l) =
            ((∑ i : Fin N, B i * A i) + ∑ i : Fin N, A i * B i) +
              ((∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, B i * A l) +
                ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, A i * B l) := by ring
        rw [hrearr_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ by ring)
          (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm)
      have hL₂_sum : (∑ i ∈ constCoeffBDAlive r₀ t ω, L₂ (constCoeffBDPos a₀ D t ω i)) =
          (∑ i ∈ constCoeffBDAlive r₀ t ω,
              2 * f (constCoeffBDPos a₀ D t ω i) * L₀ (constCoeffBDPos a₀ D t ω i)) +
          2 * D * (∑ i ∈ constCoeffBDAlive r₀ t ω,
              ∑ j : Fin d, (torusGrad f (constCoeffBDPos a₀ D t ω i) j) ^ 2) +
          (∑ i ∈ constCoeffBDAlive r₀ t ω,
              (f (constCoeffBDPos a₀ D t ω i)) ^ 2 * |-r₀|) := by
        simp_rw [hL₂_eq, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hfactor :
          2 * ((N : ℝ)⁻¹ * ∑ i ∈ constCoeffBDAlive r₀ t ω, f (constCoeffBDPos a₀ D t ω i)) *
            ((N : ℝ)⁻¹ * ∑ i ∈ constCoeffBDAlive r₀ t ω, L₀ (constCoeffBDPos a₀ D t ω i)) +
          (2 * D / (N : ℝ) ^ 2 * ∑ i ∈ constCoeffBDAlive r₀ t ω,
              ∑ j : Fin d, (torusGrad f (constCoeffBDPos a₀ D t ω i) j) ^ 2 +
            1 / (N : ℝ) ^ 2 * ∑ i ∈ constCoeffBDAlive r₀ t ω,
              (f (constCoeffBDPos a₀ D t ω i)) ^ 2 * |-r₀|) =
          ((N : ℝ)⁻¹) ^ 2 *
            (2 * (∑ i ∈ constCoeffBDAlive r₀ t ω, f (constCoeffBDPos a₀ D t ω i)) *
                (∑ i ∈ constCoeffBDAlive r₀ t ω, L₀ (constCoeffBDPos a₀ D t ω i)) +
              2 * D * (∑ i ∈ constCoeffBDAlive r₀ t ω,
                ∑ j : Fin d, (torusGrad f (constCoeffBDPos a₀ D t ω i) j) ^ 2) +
              (∑ i ∈ constCoeffBDAlive r₀ t ω,
                (f (constCoeffBDPos a₀ D t ω i)) ^ 2 * |-r₀|)) := by
        simp only [div_eq_mul_inv, inv_pow]
        ring
      rw [hfactor, hprod_expand, hL₂_sum]
      ring
    simp_rw [hrhs_pt, integral_const_mul]
    have hL₂_int : Integrable (fun ω : ConstCoeffBDSpace d N ↦
        ∑ i ∈ constCoeffBDAlive r₀ t ω, L₂ (constCoeffBDPos a₀ D t ω i))
        (constCoeffBDMeasure ν₀) := by
      have heq : (fun ω : ConstCoeffBDSpace d N ↦
          ∑ i ∈ constCoeffBDAlive r₀ t ω, L₂ (constCoeffBDPos a₀ D t ω i)) =
          fun ω ↦ ∑ i : Fin N, survInd p (ω.2.2 i) * L₂ (constCoeffBDPos a₀ D t ω i) := by
        ext ω; rw [constCoeffBDAlive, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [survInd, p]
      rw [heq]
      exact integrable_sum_finset_bd Finset.univ fun i _ ↦
        Integrable.of_bound
          ((((measurable_survInd p).comp ((measurable_pi_apply i).comp
            (measurable_snd.comp measurable_snd))).mul
            (hL₂_cont.measurable.comp (meas_constCoeffBDPos a₀ D t i)))).aestronglyMeasurable
          BL₂ (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans (hBL₂ _))
    have hoff_Lf : ∀ i l : Fin N, Integrable (fun ω : ConstCoeffBDSpace d N ↦
        (survInd p (ω.2.2 i) * L₀ (constCoeffBDPos a₀ D t ω i)) *
          (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l))) (constCoeffBDMeasure ν₀) :=
      fun i l ↦ Integrable.of_bound
        (((((measurable_survInd p).comp ((measurable_pi_apply i).comp
            (measurable_snd.comp measurable_snd))).mul
            (hL₀_cont.measurable.comp (meas_constCoeffBDPos a₀ D t i))).mul
          (((measurable_survInd p).comp ((measurable_pi_apply l).comp
            (measurable_snd.comp measurable_snd))).mul
            (hf_cont.measurable.comp (meas_constCoeffBDPos a₀ D t l))))).aestronglyMeasurable
        (BL₀ * Bf) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          exact mul_le_mul
            ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans (hBL₀ _))
            ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans (hBf _))
            (by positivity) hBL₀_nn)
    have hoff_fL : ∀ i l : Fin N, Integrable (fun ω : ConstCoeffBDSpace d N ↦
        (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
          (survInd p (ω.2.2 l) * L₀ (constCoeffBDPos a₀ D t ω l))) (constCoeffBDMeasure ν₀) :=
      fun i l ↦ Integrable.of_bound
        (((((measurable_survInd p).comp ((measurable_pi_apply i).comp
            (measurable_snd.comp measurable_snd))).mul
            (hf_cont.measurable.comp (meas_constCoeffBDPos a₀ D t i))).mul
          (((measurable_survInd p).comp ((measurable_pi_apply l).comp
            (measurable_snd.comp measurable_snd))).mul
            (hL₀_cont.measurable.comp (meas_constCoeffBDPos a₀ D t l))))).aestronglyMeasurable
        (Bf * BL₀) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          exact mul_le_mul
            ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans (hBf _))
            ((mul_le_of_le_one_left (abs_nonneg _) (abs_survInd_le_one p _)).trans (hBL₀ _))
            (by positivity) hBf_nn)
    have hx_L₂ : Integrable (fun x₀ : Fin N → Torus2Pi d ↦
        ∑ i : Fin N, p * singleParticleSemigroup a₀ D L₂ t (x₀ i)) ν₀ :=
      integrable_sum_finset_bd Finset.univ fun i _ ↦
        Integrable.of_bound
          ((continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hL₂_cont t).comp
            (continuous_apply i))).aestronglyMeasurable)
          (p * BL₂) (ae_of_all _ fun x₀ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left
              (abs_singleParticleSemigroup_le a₀ D hBL₂_nn hBL₂ t _) (Real.exp_pos _).le)
    have hx_Lf : ∀ i l : Fin N, Integrable (fun x₀ : Fin N → Torus2Pi d ↦
        (p * singleParticleSemigroup a₀ D L₀ t (x₀ i)) *
          (p * singleParticleSemigroup a₀ D f t (x₀ l))) ν₀ := fun i l ↦
      Integrable.of_bound
        (((continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hL₀_cont t).comp
            (continuous_apply i))).mul
          (continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hf_cont t).comp
            (continuous_apply l)))).aestronglyMeasurable)
        ((p * BL₀) * (p * Bf)) (ae_of_all _ fun x₀ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (abs_singleParticleSemigroup_le a₀ D hBL₀_nn hBL₀ t _)
              (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _)
              (Real.exp_pos _).le)
            (by positivity) (by positivity))
    have hx_fL : ∀ i l : Fin N, Integrable (fun x₀ : Fin N → Torus2Pi d ↦
        (p * singleParticleSemigroup a₀ D f t (x₀ i)) *
          (p * singleParticleSemigroup a₀ D L₀ t (x₀ l))) ν₀ := fun i l ↦
      Integrable.of_bound
        (((continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hf_cont t).comp
            (continuous_apply i))).mul
          (continuous_const.mul ((continuous_singleParticleSemigroup_space a₀ D hL₀_cont t).comp
            (continuous_apply l)))).aestronglyMeasurable)
        ((p * Bf) * (p * BL₀)) (ae_of_all _ fun x₀ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (abs_singleParticleSemigroup_le a₀ D hBf_nn hBf t _)
              (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left (abs_singleParticleSemigroup_le a₀ D hBL₀_nn hBL₀ t _)
              (Real.exp_pos _).le)
            (by positivity) (by positivity))
    rw [integral_add hL₂_int (integrable_sum_finset_bd Finset.univ fun i _ ↦
        integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦
          integrable_add_fn (hoff_Lf i l) (hoff_fL i l)),
      integral_particleSum_constCoeffBD ν₀ a₀ D hr₀ ht.1.le hL₂_cont,
      integral_sum_finset_bd Finset.univ fun i _ ↦
        integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦
          integrable_add_fn (hoff_Lf i l) (hoff_fL i l)]
    have hoff_eq : (∑ i : Fin N, ∫ ω, (∑ l ∈ Finset.univ.erase i,
        ((survInd p (ω.2.2 i) * L₀ (constCoeffBDPos a₀ D t ω i)) *
            (survInd p (ω.2.2 l) * f (constCoeffBDPos a₀ D t ω l)) +
          (survInd p (ω.2.2 i) * f (constCoeffBDPos a₀ D t ω i)) *
            (survInd p (ω.2.2 l) * L₀ (constCoeffBDPos a₀ D t ω l))))
        ∂constCoeffBDMeasure ν₀) =
        ∫ x₀, (∑ i : Fin N, ∑ l ∈ Finset.univ.erase i,
          ((p * singleParticleSemigroup a₀ D L₀ t (x₀ i)) *
              (p * singleParticleSemigroup a₀ D f t (x₀ l)) +
            (p * singleParticleSemigroup a₀ D f t (x₀ i)) *
              (p * singleParticleSemigroup a₀ D L₀ t (x₀ l)))) ∂ν₀ := by
      rw [integral_sum_finset_bd Finset.univ fun i _ ↦
        integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦
          integrable_add_fn (hx_Lf i l) (hx_fL i l)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_sum_finset_bd (Finset.univ.erase i) fun l _ ↦
          integrable_add_fn (hoff_Lf i l) (hoff_fL i l),
        integral_sum_finset_bd (Finset.univ.erase i) fun l _ ↦
          integrable_add_fn (hx_Lf i l) (hx_fL i l)]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hne : i ≠ l := (Finset.mem_erase.1 hl).1.symm
      rw [integral_add (hoff_Lf i l) (hoff_fL i l), integral_add (hx_Lf i l) (hx_fL i l),
        integral_particleOffDiag_constCoeffBD ν₀ a₀ D hr₀ ht.1.le hL₀_cont hf_cont hne,
        integral_particleOffDiag_constCoeffBD ν₀ a₀ D hr₀ ht.1.le hf_cont hL₀_cont hne]
    rw [hoff_eq, ← integral_add hx_L₂ (integrable_sum_finset_bd Finset.univ fun i _ ↦
      integrable_sum_finset_bd (Finset.univ.erase i) fun l _ ↦
        integrable_add_fn (hx_Lf i l) (hx_fL i l)),
      ← integral_const_mul]

end NParticleBranchingModel

end Papers.arxiv_2510_27615
