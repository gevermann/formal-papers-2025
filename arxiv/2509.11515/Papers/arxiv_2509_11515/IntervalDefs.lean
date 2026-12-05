module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2509_11515.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Periodic Interval Function Spaces and Operators for Bi-Laplacian Equations with Transport

This module defines the periodic fourth-order Sobolev submodules $H^4(I)$ and $H^4_0(I)$ inside
$W^{4,2}(0, 2\pi)$ on $I = [0, 2\pi]$, the fourth-order differential operator $\mathcal{L}_{a,b}$,
discrete Fourier coefficients and multiplier quantities $\mathcal{N}_{a,b}$, and periodic auxiliary
and stationary integro-differential equation predicates (`arXiv:2509.11515`, under standard Lean
axioms).

## Main declarations

* `Papers.arxiv_2509_11515.IntervalI`, `Papers.arxiv_2509_11515.intervalMeasure`,
  `Papers.arxiv_2509_11515.openIntervalI`: closed interval $I = [0, 2\pi]$, restricted Lebesgue
  measure on $I$, and open interior $(0, 2\pi)$.
* `Papers.arxiv_2509_11515.periodicH4Submodule`,
  `Papers.arxiv_2509_11515.periodicH4ZeroMeanSubmodule`: closed periodic Sobolev submodule
  $H^4(I) \subseteq W^{4,2}(0, 2\pi)$ and zero-mean constrained submodule $H^4_0(I)$.
* `Papers.arxiv_2509_11515.h4IntervalGraphNorm`,
  `Papers.arxiv_2509_11515.intervalBiLaplacianTransportOp`,
  `Papers.arxiv_2509_11515.intervalSymbol`,
  `Papers.arxiv_2509_11515.intervalFourierCoeff`,
  `Papers.arxiv_2509_11515.intervalFourierCoeffOnI`,
  `Papers.arxiv_2509_11515.intervalContFourierCoeff`,
  `Papers.arxiv_2509_11515.intervalMultiplierNorm`,
  `Papers.arxiv_2509_11515.HasIntervalZeroMean`,
  `Papers.arxiv_2509_11515.SolvesIntervalAuxProblem`,
  `Papers.arxiv_2509_11515.SolvesIntervalEquation`: periodic graph norm, differential operator
  $\mathcal{L}_{a,b}$, symbol $\lambda_{a,b}(n)$, Fourier coefficients, multiplier norm
  $\mathcal{N}_{a,b}$, zero-mean orthogonality condition, and equation predicates.

## Source correspondence

* Periodic Sobolev spaces (`nfnldbi.tex:445-460`): `periodicH4Submodule`,
  `isClosed_periodicH4Submodule`, `periodicH4ZeroMeanSubmodule`,
  `isClosed_periodicH4ZeroMeanSubmodule`.
* Periodic operator and eigenvalues (`nfnldbi.tex:848-857`):
  `intervalBiLaplacianTransportOp`, `intervalSymbol`, `h4IntervalGraphNorm`.
* Periodic Fourier transform and multiplier norm (`nfnldbi.tex:1410-1434`, `1453-1456`,
  `1508-1514`): `intervalFourierCoeff`, `intervalFourierCoeffOnI`, `intervalContFourierCoeff`,
  `intervalMultiplierNorm`, `HasIntervalZeroMean`.
* Periodic auxiliary and nonlinear equations (`nfnldbi.tex:193-197`, `262-265`, `517-521`):
  `SolvesIntervalAuxProblem`, `SolvesIntervalEquation`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology TopologicalSpace Set ContinuousLinearMap TauCeti
open scoped ENNReal NNReal

/-- Closed interval $I := [0, 2\pi]$. -/
abbrev IntervalI : Set ℝ := Set.Icc 0 (2 * Real.pi)

/-- Restricted Lebesgue measure on $I = [0, 2\pi]$. -/
def intervalMeasure : Measure IntervalI :=
  Measure.comap Subtype.val (volume : Measure ℝ)

theorem intervalMeasure_def :
    intervalMeasure = Measure.comap Subtype.val (volume : Measure ℝ) := by rfl

/-- Left endpoint $0 \in I = [0, 2\pi]$. -/
def intervalLeft : IntervalI := ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩

/-- Right endpoint $2\pi \in I = [0, 2\pi]$. -/
def intervalRight : IntervalI := ⟨2 * Real.pi, Set.right_mem_Icc.mpr Real.two_pi_pos.le⟩

@[simp] theorem coe_intervalLeft : (intervalLeft : ℝ) = 0 := by rfl
@[simp] theorem coe_intervalRight : (intervalRight : ℝ) = 2 * Real.pi := by rfl

/-- Open interior $(0, 2\pi)$ as an `Opens ℝ` domain for `TauCeti.Wkp`. -/
def openIntervalI : Opens ℝ := ⟨Set.Ioo 0 (2 * Real.pi), isOpen_Ioo⟩

@[simp] theorem coe_openIntervalI : (openIntervalI : Set ℝ) = Set.Ioo 0 (2 * Real.pi) := by rfl

private instance instIsFiniteMeasureOpenIntervalI :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) := by
  have hfin : Fact ((volume : Measure ℝ) (openIntervalI : Set ℝ) < ⊤) :=
    ⟨by rw [coe_openIntervalI, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

private lemma integrableOn_of_lp_openIntervalI
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
    IntegrableOn f (Set.Ioo 0 (2 * Real.pi)) volume :=
  (Lp.memLp f).integrable one_le_two

private theorem periodicBoundary_iff_integral_zero (j : Fin 4)
    (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    (∃ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 (2 * Real.pi)) ∧
      (wkpDerivL openIntervalI j.castSucc u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] v
      ∧ v 0 = v (2 * Real.pi)) ↔
    ∫ x in (0 : ℝ)..(2 * Real.pi), wkpDerivL openIntervalI j.succ u x = 0 := by
  have hw := hasWeakLineDerivOn_wkpDerivL openIntervalI j u
  have hint := integrableOn_of_lp_openIntervalI (wkpDerivL openIntervalI j.succ u)
  rw [hw.integral_eq_zero_iff_exists_absolutelyContinuousOnInterval hint Real.two_pi_pos.le]
  constructor
  · rintro ⟨v, hv_cont, hae, hv_eq⟩
    exact ⟨v, hw.absolutelyContinuousOnInterval hint hv_cont hae Real.two_pi_pos.le, hae, hv_eq⟩
  · rintro ⟨v, hv_ac, hae, hv_eq⟩
    exact ⟨v, (uIcc_of_le Real.two_pi_pos.le) ▸ hv_ac.continuousOn, hae, hv_eq⟩

private def lpOpenIntervalIntegralCLM :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))
      map_add' := fun f g ↦ by
        refine (integral_congr_ae (Lp.coeFn_add f g)).trans ?_
        exact integral_add ((Lp.memLp f).integrable one_le_two)
          ((Lp.memLp g).integrable one_le_two)
      map_smul' := fun c f ↦ by
        refine (integral_congr_ae (Lp.coeFn_smul c f)).trans ?_
        simp only [Pi.smul_apply, integral_smul, RingHom.id_apply] }
    (Real.sqrt (2 * Real.pi))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖∫ x, f x ∂((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))‖ ≤
          ∫ x, ‖f x‖ ∂((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) :=
        norm_integral_le_integral_norm _
      have hmul := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := (volume : Measure ℝ).restrict (openIntervalI : Set ℝ))
        (one_le_two : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable f)
      have hmeas : ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) Set.univ =
          ENNReal.ofReal (2 * Real.pi) := by
        rw [Measure.restrict_apply_univ, coe_openIntervalI, Real.volume_Ioo, sub_zero]
      have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
      rw [hmeas, hexp] at hmul
      have h1eq : ∫ x, ‖f x‖ ∂((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) =
          (eLpNorm f 1 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Lp.aestronglyMeasurable f).norm]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [ofReal_norm]
      rw [h1eq] at h1
      rw [Lp.norm_def]
      have hfin_rhs : eLpNorm f 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) *
          ENNReal.ofReal (2 * Real.pi) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      exact h1.trans ((ENNReal.toReal_mono hfin_rhs hmul).trans_eq <| by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal Real.two_pi_pos.le,
          Real.sqrt_eq_rpow, mul_comm]))

private def intervalDerivIntegralCLM (j : Fin 4) :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 →L[ℝ] ℝ :=
  lpOpenIntervalIntegralCLM.comp (wkpDerivL openIntervalI j.succ)

private theorem intervalDerivIntegralCLM_apply (j : Fin 4)
    (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    intervalDerivIntegralCLM j u =
      ∫ x in (0 : ℝ)..(2 * Real.pi), wkpDerivL openIntervalI j.succ u x := by
  change ∫ x, wkpDerivL openIntervalI j.succ u x
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi))) =
    ∫ x in (0 : ℝ)..(2 * Real.pi), wkpDerivL openIntervalI j.succ u x
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private def intervalMeanWkpCLM :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 →L[ℝ] ℝ :=
  lpOpenIntervalIntegralCLM.comp (wkpDerivL openIntervalI 0)

private theorem intervalMeanWkpCLM_apply (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    intervalMeanWkpCLM u =
      ∫ x in (0 : ℝ)..(2 * Real.pi), wkpDerivL openIntervalI 0 u x := by
  change ∫ x, wkpDerivL openIntervalI 0 u x
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi))) =
    ∫ x in (0 : ℝ)..(2 * Real.pi), wkpDerivL openIntervalI 0 u x
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Periodic Sobolev submodule $H^4(I) \subseteq W^{4,2}(0, 2\pi)$ consisting of functions whose
continuous representatives of orders $0, 1, 2, 3$ on $I = [0, 2\pi]$ satisfy
$u^{(j)}(0) = u^{(j)}(2\pi)$. -/
def periodicH4Submodule : Submodule ℝ (Wkp (volume : Measure ℝ) openIntervalI 2 4) where
  carrier := {u | ∀ j : Fin 4, ∃ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 (2 * Real.pi)) ∧
    (wkpDerivL openIntervalI j.castSucc u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] v ∧
    v 0 = v (2 * Real.pi)}
  zero_mem' j := ⟨fun _ ↦ 0, continuousOn_const, by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 _, rfl⟩
  add_mem' {u₁ u₂} hu₁ hu₂ j := by
    rw [periodicBoundary_iff_integral_zero, ← intervalDerivIntegralCLM_apply, map_add,
      intervalDerivIntegralCLM_apply, intervalDerivIntegralCLM_apply,
      (periodicBoundary_iff_integral_zero j u₁).mp (hu₁ j),
      (periodicBoundary_iff_integral_zero j u₂).mp (hu₂ j), add_zero]
  smul_mem' c {u} hu j := by
    rw [periodicBoundary_iff_integral_zero, ← intervalDerivIntegralCLM_apply, map_smul,
      intervalDerivIntegralCLM_apply, (periodicBoundary_iff_integral_zero j u).mp (hu j),
      smul_zero]

theorem mem_periodicH4Submodule_iff {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} :
    u ∈ periodicH4Submodule ↔
      ∀ j : Fin 4, ∃ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 (2 * Real.pi)) ∧
        (wkpDerivL openIntervalI j.castSucc u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))]
          v ∧
        v 0 = v (2 * Real.pi) := Iff.rfl

theorem mem_periodicH4Submodule_iff_integral_zero
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} :
    u ∈ periodicH4Submodule ↔
      ∀ j : Fin 4, ∫ x in (0 : ℝ)..(2 * Real.pi), wkpDerivL openIntervalI j.succ u x = 0 :=
  forall_congr' fun j ↦ periodicBoundary_iff_integral_zero j u

/-- Closedness of $H^4(I)$ as a submodule of the complete Sobolev space $W^{4,2}(0, 2\pi)$. -/
theorem isClosed_periodicH4Submodule :
    IsClosed (periodicH4Submodule : Set (Wkp (volume : Measure ℝ) openIntervalI 2 4)) := by
  have heq : (periodicH4Submodule : Set (Wkp (volume : Measure ℝ) openIntervalI 2 4)) =
      ⋂ j : Fin 4, (intervalDerivIntegralCLM j) ⁻¹' {0} := by
    ext u
    rw [SetLike.mem_coe, mem_periodicH4Submodule_iff_integral_zero]
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact forall_congr' fun j ↦ by rw [intervalDerivIntegralCLM_apply]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_singleton.preimage (intervalDerivIntegralCLM j).continuous

attribute [irreducible] periodicH4Submodule

/-- Zero-mean constrained periodic Sobolev submodule
$H^4_0(I) = \{u \in H^4(I) \mid (u(x), 1)_{L^2(I)} = 0\} \subseteq W^{4,2}(0, 2\pi)$. -/
def periodicH4ZeroMeanSubmodule : Submodule ℝ (Wkp (volume : Measure ℝ) openIntervalI 2 4) :=
  periodicH4Submodule ⊓ LinearMap.ker intervalMeanWkpCLM.toLinearMap

theorem mem_periodicH4ZeroMeanSubmodule_iff
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} :
    u ∈ periodicH4ZeroMeanSubmodule ↔
      u ∈ periodicH4Submodule ∧
        ∫ x in (0 : ℝ)..(2 * Real.pi), wkpDerivL openIntervalI 0 u x = 0 := by
  change u ∈ periodicH4Submodule ∧ intervalMeanWkpCLM u = 0 ↔ _
  rw [intervalMeanWkpCLM_apply]

theorem periodicH4ZeroMeanSubmodule_le :
    periodicH4ZeroMeanSubmodule ≤ periodicH4Submodule :=
  inf_le_left

/-- Closedness of $H^4_0(I)$ as a submodule of the complete Sobolev space $W^{4,2}(0, 2\pi)$. -/
theorem isClosed_periodicH4ZeroMeanSubmodule :
    IsClosed (periodicH4ZeroMeanSubmodule : Set (Wkp (volume : Measure ℝ) openIntervalI 2 4)) := by
  change IsClosed ((periodicH4Submodule : Set _) ∩ (intervalMeanWkpCLM ⁻¹' {0}))
  exact isClosed_periodicH4Submodule.inter
    (isClosed_singleton.preimage intervalMeanWkpCLM.continuous)

attribute [irreducible] periodicH4ZeroMeanSubmodule

/-- Graph norm $\|u\|_{H^4(I)} := \sqrt{\|u\|_{L^2(I)}^2 + \|u^{(4)}\|_{L^2(I)}^2}$ on
$W^{4,2}(0, 2\pi)$ (and in particular on $H^4(I)$). -/
def h4IntervalGraphNorm (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) : ℝ :=
  Real.sqrt (‖wkpDerivL openIntervalI 0 u‖ ^ 2 + ‖wkpDerivL openIntervalI 4 u‖ ^ 2)

theorem h4IntervalGraphNorm_def (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm u =
      Real.sqrt (‖wkpDerivL openIntervalI 0 u‖ ^ 2 + ‖wkpDerivL openIntervalI 4 u‖ ^ 2) :=
  by rfl

@[simp]
theorem h4IntervalGraphNorm_sq (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm u ^ 2 =
      ‖wkpDerivL openIntervalI 0 u‖ ^ 2 + ‖wkpDerivL openIntervalI 4 u‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem h4IntervalGraphNorm_nonneg (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    0 ≤ h4IntervalGraphNorm u :=
  Real.sqrt_nonneg _

@[simp]
theorem h4IntervalGraphNorm_zero : h4IntervalGraphNorm 0 = 0 := by
  simp [h4IntervalGraphNorm_def]

theorem h4IntervalGraphNorm_neg (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (-u) = h4IntervalGraphNorm u := by
  simp [h4IntervalGraphNorm_def]

theorem norm_wkpDerivL_zero_le_h4IntervalGraphNorm
    (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    ‖wkpDerivL openIntervalI 0 u‖ ≤ h4IntervalGraphNorm u := by
  rw [h4IntervalGraphNorm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖wkpDerivL openIntervalI 4 u‖])

theorem h4IntervalGraphNorm_le_norm (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm u ≤ ‖u‖ := by
  rw [h4IntervalGraphNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg u, ?_⟩
  rw [norm_sq_wkp_four_eq, Fin.sum_univ_five]
  linarith [sq_nonneg ‖wkpDerivL openIntervalI 1 u‖,
    sq_nonneg ‖wkpDerivL openIntervalI 2 u‖,
    sq_nonneg ‖wkpDerivL openIntervalI 3 u‖]

theorem h4IntervalGraphNorm_add_le (u v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (u + v) ≤ h4IntervalGraphNorm u + h4IntervalGraphNorm v := by
  have h0 : ‖wkpDerivL openIntervalI 0 (u + v)‖ ≤
      ‖wkpDerivL openIntervalI 0 u‖ + ‖wkpDerivL openIntervalI 0 v‖ := by
    rw [map_add]; exact norm_add_le _ _
  have h4 : ‖wkpDerivL openIntervalI 4 (u + v)‖ ≤
      ‖wkpDerivL openIntervalI 4 u‖ + ‖wkpDerivL openIntervalI 4 v‖ := by
    rw [map_add]; exact norm_add_le _ _
  have hcs : ‖wkpDerivL openIntervalI 0 u‖ * ‖wkpDerivL openIntervalI 0 v‖ +
      ‖wkpDerivL openIntervalI 4 u‖ * ‖wkpDerivL openIntervalI 4 v‖ ≤
      h4IntervalGraphNorm u * h4IntervalGraphNorm v := by
    refine (sq_le_sq₀ (by positivity)
      (mul_nonneg (h4IntervalGraphNorm_nonneg u) (h4IntervalGraphNorm_nonneg v))).mp ?_
    rw [mul_pow, h4IntervalGraphNorm_sq, h4IntervalGraphNorm_sq]
    nlinarith [sq_nonneg (‖wkpDerivL openIntervalI 0 u‖ * ‖wkpDerivL openIntervalI 4 v‖ -
      ‖wkpDerivL openIntervalI 4 u‖ * ‖wkpDerivL openIntervalI 0 v‖)]
  have hsum_nonneg : 0 ≤ h4IntervalGraphNorm u + h4IntervalGraphNorm v :=
    add_nonneg (h4IntervalGraphNorm_nonneg u) (h4IntervalGraphNorm_nonneg v)
  refine (sq_le_sq₀ (h4IntervalGraphNorm_nonneg _) hsum_nonneg).mp ?_
  have h0sq := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have h4sq := pow_le_pow_left₀ (norm_nonneg _) h4 2
  calc h4IntervalGraphNorm (u + v) ^ 2
      = ‖wkpDerivL openIntervalI 0 (u + v)‖ ^ 2 +
        ‖wkpDerivL openIntervalI 4 (u + v)‖ ^ 2 := h4IntervalGraphNorm_sq _
    _ ≤ (‖wkpDerivL openIntervalI 0 u‖ + ‖wkpDerivL openIntervalI 0 v‖) ^ 2 +
        (‖wkpDerivL openIntervalI 4 u‖ + ‖wkpDerivL openIntervalI 4 v‖) ^ 2 :=
        add_le_add h0sq h4sq
    _ = h4IntervalGraphNorm u ^ 2 + h4IntervalGraphNorm v ^ 2 +
        2 * (‖wkpDerivL openIntervalI 0 u‖ * ‖wkpDerivL openIntervalI 0 v‖ +
          ‖wkpDerivL openIntervalI 4 u‖ * ‖wkpDerivL openIntervalI 4 v‖) := by
        rw [h4IntervalGraphNorm_sq, h4IntervalGraphNorm_sq]; ring
    _ ≤ (h4IntervalGraphNorm u + h4IntervalGraphNorm v) ^ 2 := by nlinarith

/-- Fourth-order differential operator with transport
$\mathcal{L}_{a,b} u := \frac{d^4 u}{dx^4} - b \frac{du}{dx} - a u$ on $I = [0, 2\pi]$. -/
def intervalBiLaplacianTransportOp (a b : ℝ) :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) :=
  wkpDerivL openIntervalI 4 - b • wkpDerivL openIntervalI 1 - a • wkpDerivL openIntervalI 0

theorem intervalBiLaplacianTransportOp_def (a b : ℝ) :
    intervalBiLaplacianTransportOp a b =
      wkpDerivL openIntervalI 4 - b • wkpDerivL openIntervalI 1 -
        a • wkpDerivL openIntervalI 0 := by rfl

theorem intervalBiLaplacianTransportOp_apply (a b : ℝ)
    (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    intervalBiLaplacianTransportOp a b u =
      wkpDerivL openIntervalI 4 u - b • wkpDerivL openIntervalI 1 u -
        a • wkpDerivL openIntervalI 0 u := by rfl

/-- Discrete eigenvalue symbol $\lambda_{a,b}(n) = n^4 - a - i b n$ ($n \in \mathbb{Z}$) of
$\mathcal{L}_{a,b}$ on $I = [0, 2\pi]$. -/
def intervalSymbol (a b : ℝ) (n : ℤ) : ℂ :=
  (n : ℂ) ^ 4 - (a : ℂ) - Complex.I * (b : ℂ) * (n : ℂ)

theorem intervalSymbol_def (a b : ℝ) (n : ℤ) :
    intervalSymbol a b n = (n : ℂ) ^ 4 - (a : ℂ) - Complex.I * (b : ℂ) * (n : ℂ) := by rfl

@[simp]
theorem intervalSymbol_apply (a b : ℝ) (n : ℤ) :
    intervalSymbol a b n = (n : ℂ) ^ 4 - (a : ℂ) - Complex.I * (b : ℂ) * (n : ℂ) := by rfl

/-- Fourier coefficient $g_n := \int_0^{2\pi} g(x) \frac{e^{-inx}}{\sqrt{2\pi}}\,dx$ on
$I = [0, 2\pi]$ for $g : \mathbb{R} \to \mathbb{R}$. -/
def intervalFourierCoeff (g : ℝ → ℝ) (n : ℤ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) •
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (g x : ℂ)

theorem intervalFourierCoeff_def (g : ℝ → ℝ) (n : ℤ) :
    intervalFourierCoeff g n =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) •
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (g x : ℂ) := by rfl

/-- Extension of $g : I \to \mathbb{R}$ by zero outside $I = [0, 2\pi]$. -/
def extendZeroIntervalI (g : IntervalI → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ IntervalI then g ⟨x, hx⟩ else 0

theorem extendZeroIntervalI_of_mem (g : IntervalI → ℝ) {x : ℝ} (hx : x ∈ IntervalI) :
    extendZeroIntervalI g x = g ⟨x, hx⟩ := by
  simp [extendZeroIntervalI, hx]

@[simp]
theorem extendZeroIntervalI_coe (g : IntervalI → ℝ) (x : IntervalI) :
    extendZeroIntervalI g x = g x := by
  simp [extendZeroIntervalI, x.2]

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- $2\pi$-periodic extension of $g : I \to \mathbb{R}$ to $\mathbb{R}$ via
`AddCircle.liftIco (2 * Real.pi) 0`. -/
def periodicExtend2Pi (g : IntervalI → ℝ) (x : ℝ) : ℝ :=
  AddCircle.liftIco (2 * Real.pi) 0 (extendZeroIntervalI g) (x : AddCircle (2 * Real.pi))

theorem periodicExtend2Pi_def (g : IntervalI → ℝ) (x : ℝ) :
    periodicExtend2Pi g x =
      AddCircle.liftIco (2 * Real.pi) 0 (extendZeroIntervalI g) (x : AddCircle (2 * Real.pi)) :=
  by rfl

/-- Fourier coefficient $g_n := \int_0^{2\pi} g(x) \frac{e^{-inx}}{\sqrt{2\pi}}\,dx$ for a
profile $g : I \to \mathbb{R}$ defined on $I = [0, 2\pi]$. -/
def intervalFourierCoeffOnI (g : IntervalI → ℝ) (n : ℤ) : ℂ :=
  intervalFourierCoeff (extendZeroIntervalI g) n

theorem intervalFourierCoeffOnI_def (g : IntervalI → ℝ) (n : ℤ) :
    intervalFourierCoeffOnI g n = intervalFourierCoeff (extendZeroIntervalI g) n := by rfl

/-- Fourier coefficient $G_n := \int_0^{2\pi} G(x) \frac{e^{-inx}}{\sqrt{2\pi}}\,dx$ of a
continuous kernel $G \in C(I)$. -/
def intervalContFourierCoeff (G : C(IntervalI, ℝ)) (n : ℤ) : ℂ :=
  intervalFourierCoeffOnI G n

theorem intervalContFourierCoeff_def (G : C(IntervalI, ℝ)) (n : ℤ) :
    intervalContFourierCoeff G n = intervalFourierCoeffOnI G n := by rfl

/-- Auxiliary multiplier quantity $\mathcal{N}_{a,b} \in [0, \infty]$ on $I = [0, 2\pi]$:
$\max\bigl(\|G_n / (n^4 - a - ibn)\|_{\ell^\infty},
\|n^4 G_n / (n^4 - a - ibn)\|_{\ell^\infty}\bigr)$, using extended `ℝ≥0∞` division so that a
nonzero zero-mode divided by zero evaluates to $\infty$. -/
def intervalMultiplierNorm (G : C(IntervalI, ℝ)) (a b : ℝ) : ℝ≥0∞ :=
  max (⨆ n : ℤ, ‖intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ)
    (⨆ n : ℤ, ‖(n : ℂ) ^ 4 * intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ)

theorem intervalMultiplierNorm_def (G : C(IntervalI, ℝ)) (a b : ℝ) :
    intervalMultiplierNorm G a b =
      max (⨆ n : ℤ, ‖intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ)
        (⨆ n : ℤ, ‖(n : ℂ) ^ 4 * intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ) :=
  by rfl

/-- Interval orthogonality relation $(G(x), 1)_{L^2(I)} = \int_0^{2\pi} G(x)\,dx = 0$. -/
def HasIntervalZeroMean (G : C(IntervalI, ℝ)) : Prop :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), extendZeroIntervalI G x = 0

theorem hasIntervalZeroMean_def (G : C(IntervalI, ℝ)) :
    HasIntervalZeroMean G = (∫ x in (0 : ℝ)..(2 * Real.pi), extendZeroIntervalI G x = 0) :=
  by rfl

@[simp]
theorem hasIntervalZeroMean_iff {G : C(IntervalI, ℝ)} :
    HasIntervalZeroMean G ↔ ∫ x in (0 : ℝ)..(2 * Real.pi), extendZeroIntervalI G x = 0 := Iff.rfl

/-- Periodic nonlocal convolution integral $\int_0^{2\pi} G(x - y) F(v(y), y)\,dy$ on
$I = [0, 2\pi]$. -/
def intervalNonlocalConv (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (x : ℝ) : ℝ :=
  ∫ y : IntervalI,
    periodicExtend2Pi G (x - (y : ℝ)) * F (wkpDerivL openIntervalI 0 v y) y ∂intervalMeasure

theorem intervalNonlocalConv_def (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (x : ℝ) :
    intervalNonlocalConv G F v x =
      ∫ y : IntervalI,
        periodicExtend2Pi G (x - (y : ℝ)) *
          F (wkpDerivL openIntervalI 0 v y) y ∂intervalMeasure := by rfl

@[simp]
theorem intervalNonlocalConv_apply (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (x : ℝ) :
    intervalNonlocalConv G F v x =
      ∫ y : IntervalI,
        periodicExtend2Pi G (x - (y : ℝ)) *
          F (wkpDerivL openIntervalI 0 v y) y ∂intervalMeasure := by rfl

/-- Solution predicate for the linear auxiliary equation
$\frac{d^4 u}{dx^4} - b \frac{du}{dx} - a u = \int_0^{2\pi} G(x - y) F(v(y), y)\,dy$ in
$L^2(I)$. -/
def SolvesIntervalAuxProblem (a b : ℝ) (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (v u : Wkp (volume : Measure ℝ) openIntervalI 2 4) : Prop :=
  ∀ᵐ x : ℝ ∂volume.restrict (openIntervalI : Set ℝ),
    intervalBiLaplacianTransportOp a b u x = intervalNonlocalConv G F v x

theorem solvesIntervalAuxProblem_def (a b : ℝ) (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (v u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    SolvesIntervalAuxProblem a b G F v u =
      (∀ᵐ x : ℝ ∂volume.restrict (openIntervalI : Set ℝ),
        intervalBiLaplacianTransportOp a b u x = intervalNonlocalConv G F v x) := by rfl

@[simp]
theorem solvesIntervalAuxProblem_iff {a b : ℝ} {G : C(IntervalI, ℝ)} {F : ℝ → IntervalI → ℝ}
    {v u : Wkp (volume : Measure ℝ) openIntervalI 2 4} :
    SolvesIntervalAuxProblem a b G F v u ↔
      ∀ᵐ x : ℝ ∂volume.restrict (openIntervalI : Set ℝ),
        intervalBiLaplacianTransportOp a b u x = intervalNonlocalConv G F v x := Iff.rfl

/-- Solution predicate for the periodic nonlinear integro-differential equation
$-\frac{d^4 u}{dx^4} + b \frac{du}{dx} + a u + \int_0^{2\pi} G(x - y) F(u(y), y)\,dy = 0$ in
$L^2(I)$. -/
def SolvesIntervalEquation (a b : ℝ) (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) : Prop :=
  ∀ᵐ x : ℝ ∂volume.restrict (openIntervalI : Set ℝ),
    -(wkpDerivL openIntervalI 4 u x) + b * wkpDerivL openIntervalI 1 u x +
      a * wkpDerivL openIntervalI 0 u x + intervalNonlocalConv G F u x = 0

theorem solvesIntervalEquation_def (a b : ℝ) (G : C(IntervalI, ℝ)) (F : ℝ → IntervalI → ℝ)
    (u : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    SolvesIntervalEquation a b G F u =
      (∀ᵐ x : ℝ ∂volume.restrict (openIntervalI : Set ℝ),
        -(wkpDerivL openIntervalI 4 u x) + b * wkpDerivL openIntervalI 1 u x +
          a * wkpDerivL openIntervalI 0 u x + intervalNonlocalConv G F u x = 0) := by rfl

/-- Equivalence between the periodic nonlinear equation and being a fixed-point solution of the
periodic auxiliary linear problem. -/
theorem solvesIntervalEquation_iff_aux {a b : ℝ} {G : C(IntervalI, ℝ)} {F : ℝ → IntervalI → ℝ}
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} :
    SolvesIntervalEquation a b G F u ↔ SolvesIntervalAuxProblem a b G F u u := by
  rw [solvesIntervalEquation_def, solvesIntervalAuxProblem_iff]
  have hsub1 := Lp.coeFn_sub
    (wkpDerivL openIntervalI 4 u - b • wkpDerivL openIntervalI 1 u)
    (a • wkpDerivL openIntervalI 0 u)
  have hsub2 := Lp.coeFn_sub (wkpDerivL openIntervalI 4 u) (b • wkpDerivL openIntervalI 1 u)
  have hsmulb := Lp.coeFn_smul b (wkpDerivL openIntervalI 1 u)
  have hsmula := Lp.coeFn_smul a (wkpDerivL openIntervalI 0 u)
  constructor <;> intro h
  · filter_upwards [h, hsub1, hsub2, hsmulb, hsmula] with x hx hs1 hs2 hsb hsa
    rw [intervalBiLaplacianTransportOp_apply, hs1, Pi.sub_apply, hs2, Pi.sub_apply,
      hsb, Pi.smul_apply, smul_eq_mul, hsa, Pi.smul_apply, smul_eq_mul]
    linarith
  · filter_upwards [h, hsub1, hsub2, hsmulb, hsmula] with x hx hs1 hs2 hsb hsa
    rw [intervalBiLaplacianTransportOp_apply, hs1, Pi.sub_apply, hs2, Pi.sub_apply,
      hsb, Pi.smul_apply, smul_eq_mul, hsa, Pi.smul_apply, smul_eq_mul] at hx
    linarith

end Papers.arxiv_2509_11515
