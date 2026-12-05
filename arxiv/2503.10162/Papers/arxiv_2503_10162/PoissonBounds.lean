module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana, Hunduma
   Legesse Geleta, "Bounded Composition Operators on Hilbert Space of Complex-Valued Harmonic
   Functions", arXiv:2503.10162 (v1), https://arxiv.org/abs/2503.10162. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import Papers.arxiv_2503_10162.Defs
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Poisson Integral Representation and Norm Bound for $C_\phi$ on $H_h^2(\mathbb{D})$

Formalizes Definition 3.4, Lemma 3.5, and Theorem 3.6 of Gebrehana and Geleta
(`arXiv:2503.10162v1`, `main.tex:297-418`) under standard Lean axioms: the Poisson integral
formula for $f \in H_h^2(\mathbb{D})$, the pointwise Cauchy–Schwarz estimate on $|f(z)|^2$,
harmonic majorization of $M_2^2(C_\phi f, r)$, and the operator norm bound
$\|C_\phi\|_{H_h^2(\mathbb{D})} \le 2\sqrt{(1 + |\phi(0)|)/(1 - |\phi(0)|)}$.

## Main declarations

* `Papers.arxiv_2503_10162.boundaryVal`: radial $L^2$ boundary trace $x^*$ on
  $\partial\mathbb{D}$ transferred from `Complex.DiskHardySpace.boundaryLp 2`.
* `Papers.arxiv_2503_10162.eval_eq_circleAverage_poissonKernel`,
  `Papers.arxiv_2503_10162.eval_eq_planarPoissonIntegral`: Definition 3.4, Poisson integral
  representation $f(z) = \frac{1}{2\pi}\int_0^{2\pi} P_z(e^{i\theta})
  (h^*(e^{i\theta}) + \overline{g^*(e^{i\theta})})\,d\theta$.
* `Papers.arxiv_2503_10162.poissonBoundaryNormSq`,
  `Papers.arxiv_2503_10162.norm_eval_sq_le_poissonBoundaryNormSq`: Lemma 3.5, pointwise
  Cauchy–Schwarz bound on $|f(z)|^2$ in terms of the Poisson-weighted boundary $L^2$ integrals of
  $h$ and $g$.
* `Papers.arxiv_2503_10162.poissonBoundaryNormSq_le`,
  `Papers.arxiv_2503_10162.integralMeanSq_compOp_le`,
  `Papers.arxiv_2503_10162.norm_compOp_le`: Theorem 3.6, harmonic majorization and the operator
  norm bound $\|C_\phi\| \le 2\sqrt{(1 + |\phi(0)|)/(1 - |\phi(0)|)}$.

## Source correspondence

In `main.tex` (`arXiv:2503.10162v1`, Section 3.2):
- Definition 3.4 (`main.tex:297-302`): `boundaryVal`, `eval_eq_circleAverage_poissonKernel`,
  `eval_ofPair_eq_circleAverage_poissonKernel`, `eval_eq_planarPoissonIntegral`.
- Lemma 3.5 (`main.tex:303-332`): `poissonBoundaryNormSq`,
  `norm_eval_sq_le_poissonBoundaryNormSq`.
- Theorem 3.6 (`main.tex:334-418`): `poissonBoundaryNormSq_le`, `integralMeanSq_compOp_le`,
  `integralMeanSq_compOp_le_two_mul`, `norm_compOp_le`.

## Formalization notes

In Theorem 3.6 (`main.tex:374`), $\|C_\phi f\|_{H_h^2(\mathbb{D})}^2$ is bounded by
$\lim_{r \to 1^-} M_2^2(C_\phi f, r)$ without accounting for the cross term
$2\mathrm{Re}(a_0 b_0)$ (for $f = (1, -1)$ and $\phi = \mathrm{id}$, $M_2^2(f, r) = 0$ whereas
$\|f\|_{H_h^2(\mathbb{D})}^2 = 2$). Using the componentwise Hardy bound on $H^2(\mathbb{D})$,
the stated operator norm bound $\|C_\phi\| \le 2\sqrt{(1 + |\phi(0)|)/(1 - |\phi(0)|)}$ holds
unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10162

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Boundary Trace and Poisson Integral Formula (Definition 3.4) -/

private def sphereToUnitCircle (ζ : ℂ) : AddCircle (1 : ℝ) :=
  ((Complex.arg ζ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))

private lemma sphereToUnitCircle_circleMap (θ : ℝ) :
    sphereToUnitCircle (circleMap 0 1 θ) =
      ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  have hexp_arg :
      Complex.exp ((Complex.arg (circleMap 0 1 θ) : ℂ) * Complex.I) =
        circleMap 0 1 θ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (circleMap 0 1 θ)
    simpa [norm_circleMap_zero] using h1
  have hexp_eq :
      Complex.exp ((Complex.arg (circleMap 0 1 θ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa [circleMap] using hexp_arg
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have him : Complex.arg (circleMap 0 1 θ) = θ + (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simpa [mul_comm (2 * Real.pi)] using h
  have hdiv : Complex.arg (circleMap 0 1 θ) / (2 * Real.pi) =
      θ / (2 * Real.pi) + (k : ℝ) := by
    rw [him, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    simp
  dsimp only [sphereToUnitCircle]
  rw [hdiv, AddCircle.coe_add, hk0, add_zero]

private lemma circleChar_sphereToUnitCircle {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    PolydiscHardyCore.circleChar (sphereToUnitCircle ζ) = ζ := by
  dsimp only [sphereToUnitCircle]
  rw [PolydiscHardyCore.circleChar_coe_real]
  have harg : (2 * Real.pi * Complex.I) * ((Complex.arg ζ / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg ζ : ℂ) * Complex.I := by
    push_cast
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hpi]
  rw [harg]
  have h1 := Complex.norm_mul_exp_arg_mul_I ζ
  rw [mem_sphere_zero_iff_norm.mp hζ, Complex.ofReal_one, one_mul] at h1
  exact h1

private lemma circleAverage_comp_sphereToUnitCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : AddCircle (1 : ℝ) → E) :
    Real.circleAverage (fun ζ ↦ F (sphereToUnitCircle ζ)) 0 1 =
      ∫ t : AddCircle (1 : ℝ), F t ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [Real.circleAverage_def]
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F (sphereToUnitCircle (circleMap 0 1 θ))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F (((2 * Real.pi)⁻¹ * θ : ℝ) : AddCircle (1 : ℝ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [sphereToUnitCircle_circleMap, div_eq_inv_mul]
  rw [hcongr, intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ F (u : AddCircle (1 : ℝ))) (inv_ne_zero Real.two_pi_pos.ne'),
    mul_zero, inv_mul_cancel₀ Real.two_pi_pos.ne', inv_inv, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul,
    PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage 1 0, zero_add, inv_one, one_smul]

private lemma circleIntegrable_comp_sphereToUnitCircle {E : Type*} [NormedAddCommGroup E]
    {F : AddCircle (1 : ℝ) → E}
    (hF : Integrable F PolydiscHardyCore.unitCircleMeasure) :
    CircleIntegrable (fun ζ ↦ F (sphereToUnitCircle ζ)) 0 1 := by
  rw [CircleIntegrable]
  have hint01 : IntervalIntegrable (fun u : ℝ ↦ F (u : AddCircle (1 : ℝ))) volume 0 1 := by
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    rw [PolydiscHardyCore.unitCircleMeasure_def] at hF
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
        (volume.restrict (Set.Ioc 0 1)) (AddCircle.haarAddCircle (T := 1)) := by
      rw [← hvol]
      simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0
    have hion : IntegrableOn (fun u : ℝ ↦ F (u : AddCircle (1 : ℝ))) (Set.Ioc 0 1) volume :=
      (hmp.integrable_comp hF.aestronglyMeasurable).mpr hF
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hion
  have hcomp : IntervalIntegrable
      (fun θ : ℝ ↦ F (((2 * Real.pi)⁻¹ * θ : ℝ) : AddCircle (1 : ℝ))) volume 0 (2 * Real.pi) := by
    have hc := hint01.comp_mul_left (c := (2 * Real.pi)⁻¹)
    simpa [zero_div, div_inv_eq_mul, one_mul] using hc
  refine hcomp.congr fun θ _ ↦ ?_
  rw [sphereToUnitCircle_circleMap, div_eq_inv_mul]

/-- Radial $L^2$ boundary trace $x^*$ on $\partial\mathbb{D}$ of $x \in H^2(\mathbb{D})$,
obtained from `Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x)` via the angle map
$\zeta \mapsto \arg(\zeta)/(2\pi)$. -/
def boundaryVal (x : TauCeti.HardySpace) (ζ : ℂ) : ℂ :=
  (Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x) : AddCircle (1 : ℝ) → ℂ)
    (sphereToUnitCircle ζ)

theorem boundaryVal_def (x : TauCeti.HardySpace) (ζ : ℂ) :
    boundaryVal x ζ =
      (Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x) : AddCircle (1 : ℝ) → ℂ)
        ((Complex.arg ζ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  simp only [boundaryVal, sphereToUnitCircle]

private lemma circleIntegrable_boundaryVal (x : TauCeti.HardySpace) :
    CircleIntegrable (boundaryVal x) 0 1 := by
  have hint : Integrable
      (Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x) : AddCircle (1 : ℝ) → ℂ)
      PolydiscHardyCore.unitCircleMeasure :=
    (Lp.memLp _).integrable (by norm_num)
  exact circleIntegrable_comp_sphereToUnitCircle hint

private lemma circleIntegrable_norm_boundaryVal_sq (x : TauCeti.HardySpace) :
    CircleIntegrable (fun ζ ↦ ‖boundaryVal x ζ‖ ^ 2) 0 1 := by
  have hmem : MemLp
      (Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x) : AddCircle (1 : ℝ) → ℂ)
      2 PolydiscHardyCore.unitCircleMeasure := by
    simpa using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, boundaryVal] using
    circleIntegrable_comp_sphereToUnitCircle hmem.integrable_norm_rpow'

/-- Parseval identity on the unit circle: $\frac{1}{2\pi}\int_0^{2\pi} |x^*(e^{i\theta})|^2\,d\theta
= \|x\|_{H^2(\mathbb{D})}^2$. -/
theorem circleAverage_norm_boundaryVal_sq (x : TauCeti.HardySpace) :
    Real.circleAverage (fun ζ ↦ ‖boundaryVal x ζ‖ ^ 2) 0 1 = ‖x‖ ^ 2 := by
  let bv : Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure :=
    Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x)
  have h1 : Real.circleAverage (fun ζ ↦ ‖boundaryVal x ζ‖ ^ 2) 0 1 =
      ∫ t : AddCircle (1 : ℝ), ‖(bv : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2
        ∂PolydiscHardyCore.unitCircleMeasure :=
    circleAverage_comp_sphereToUnitCircle
      (fun t : AddCircle (1 : ℝ) ↦ ‖(bv : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2)
  have hint_sq : Integrable (fun t : AddCircle (1 : ℝ) ↦ ‖(bv : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2)
      PolydiscHardyCore.unitCircleMeasure := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two] using
      (Lp.memLp bv).integrable_norm_rpow'
  have hlint : ∫⁻ t, ‖(bv : AddCircle (1 : ℝ) → ℂ) t‖ₑ ^ (2 : ℝ)
        ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (∫ t, ‖(bv : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2
        ∂PolydiscHardyCore.unitCircleMeasure) := by
    have hof := (ofReal_integral_eq_lintegral_ofReal hint_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    refine (lintegral_congr fun t ↦ ?_).trans hof
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  have hnorm_sq : ‖bv‖ ^ 2 =
      ∫ t : AddCircle (1 : ℝ), ‖(bv : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2
        ∂PolydiscHardyCore.unitCircleMeasure := by
    have hdef : ‖bv‖ = (eLpNorm (bv : AddCircle (1 : ℝ) → ℂ) 2
        PolydiscHardyCore.unitCircleMeasure).toReal := by
      simpa [ENNReal.ofReal_ofNat] using Lp.norm_def bv
    have heLp : eLpNorm (bv : AddCircle (1 : ℝ) → ℂ) 2 PolydiscHardyCore.unitCircleMeasure =
        (∫⁻ t, ‖(bv : AddCircle (1 : ℝ) → ℂ) t‖ₑ ^ (2 : ℝ)
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / 2 : ℝ) := by
      simpa [ENNReal.toReal_ofNat] using
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable bv)
    rw [hdef, heLp, hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h1, ← hnorm_sq]
  simp only [bv, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]

/-- Poisson integral representation of a Hardy space function $x \in H^2(\mathbb{D})$ on
$\mathbb{D}$ in terms of its boundary trace $x^*$. -/
theorem diskFunction_eq_circleAverage_poissonKernel (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    x.diskFunction z =
      Real.circleAverage (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) * boundaryVal x ζ) 0 1 := by
  let fD : Complex.DiskHardySpace 2 := toDiskHardySpace x
  let bv : Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure :=
    Complex.DiskHardySpace.boundaryLp 2 fD
  let K : AddCircle (1 : ℝ) → ℂ :=
    fun θ ↦ (poissonKernel 0 z (PolydiscHardyCore.circleChar θ) : ℂ)
  have hK_cont : Continuous K :=
    Complex.continuous_ofReal.comp ((TauCeti.continuousOn_poissonKernel (c := 0)
      (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hz)).comp_continuous
      PolydiscHardyCore.continuous_circleChar fun θ ↦ by
        rw [mem_sphere_zero_iff_norm, PolydiscHardyCore.norm_circleChar])
  obtain ⟨MK, hMK⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (AddCircle (1 : ℝ)))).exists_bound_of_continuousOn
      hK_cont.continuousOn
  let uFn : ℝ → Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure :=
    fun r ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
      Complex.DiskHardySpace.radialSliceLp 2 r hr.1 hr.2 fD else 0
  have hlim_lhs : Tendsto (fun r : ℝ ↦ x.diskFunction ((r : ℂ) * z))
      (𝓝[<] (1 : ℝ)) (𝓝 (x.diskFunction z)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ x.diskFunction ((r : ℂ) * z)) 1 :=
      (x.analyticOnNhd_diskFunction z hz).continuousAt.comp_of_eq
        (Continuous.continuousAt (by fun_prop)) (one_mul z)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto
      (fun r : ℝ ↦ ∫ θ : AddCircle (1 : ℝ),
        K θ * (uFn r : AddCircle (1 : ℝ) → ℂ) θ ∂PolydiscHardyCore.unitCircleMeasure)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ : AddCircle (1 : ℝ),
        K θ * (bv : AddCircle (1 : ℝ) → ℂ) θ ∂PolydiscHardyCore.unitCircleMeasure)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend := tendsto_iff_norm_sub_tendsto_zero.mp
      (Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 2 fD)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun r ↦ ?_) (by simpa using htend.const_mul (max MK 0))
    have hint_mul : ∀ v : Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure,
        Integrable (fun θ ↦ K θ * (v : AddCircle (1 : ℝ) → ℂ) θ)
          PolydiscHardyCore.unitCircleMeasure := fun v ↦
      Integrable.mono' (((Lp.memLp v).integrable (by norm_num)).norm.const_mul (max MK 0))
        (hK_cont.aestronglyMeasurable.mul
          ((Lp.memLp v).integrable (by norm_num)).aestronglyMeasurable)
        (Eventually.of_forall fun θ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hMK θ trivial).trans (le_max_left _ _))
            (norm_nonneg _))
    rw [← integral_sub (hint_mul (uFn r)) (hint_mul bv)]
    calc ‖∫ θ, (K θ * (uFn r : AddCircle (1 : ℝ) → ℂ) θ -
            K θ * (bv : AddCircle (1 : ℝ) → ℂ) θ) ∂PolydiscHardyCore.unitCircleMeasure‖
        ≤ ∫ θ, ‖K θ * (uFn r : AddCircle (1 : ℝ) → ℂ) θ -
            K θ * (bv : AddCircle (1 : ℝ) → ℂ) θ‖ ∂PolydiscHardyCore.unitCircleMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ θ, (max MK 0) * ‖((uFn r - bv :
            Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) θ‖ ∂PolydiscHardyCore.unitCircleMeasure := by
          refine integral_mono_ae ?_
            ((((Lp.memLp (uFn r - bv)).integrable (by norm_num)).norm).const_mul (max MK 0)) ?_
          · exact ((hint_mul (uFn r)).sub (hint_mul bv)).norm
          · filter_upwards [Lp.coeFn_sub (uFn r) bv] with θ hθ
            rw [← mul_sub, norm_mul, hθ, Pi.sub_apply]
            exact mul_le_mul_of_nonneg_right ((hMK θ trivial).trans (le_max_left _ _))
              (norm_nonneg _)
      _ = (max MK 0) * ∫ θ, ‖((uFn r - bv :
            Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure) :
            AddCircle (1 : ℝ) → ℂ) θ‖ ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_const_mul _ _
      _ ≤ (max MK 0) * ‖uFn r - bv‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          have h1 : ∫ θ, ‖((uFn r - bv :
              Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure) :
              AddCircle (1 : ℝ) → ℂ) θ‖ ∂PolydiscHardyCore.unitCircleMeasure =
              (eLpNorm (uFn r - bv :
                Lp ℂ (ENNReal.ofReal 2) PolydiscHardyCore.unitCircleMeasure) 1
                PolydiscHardyCore.unitCircleMeasure).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
              ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable (by norm_num)),
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          rw [h1, Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      x.diskFunction ((r : ℂ) * z) =
        ∫ θ : AddCircle (1 : ℝ),
          K θ * (uFn r : AddCircle (1 : ℝ) → ℂ) θ ∂PolydiscHardyCore.unitCircleMeasure := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_sub : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
      intro w hw
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hw)).trans_lt hr.2
    have hdiff : DiffContOnCl ℂ (fun w ↦ x.diskFunction ((r : ℂ) * w)) (Metric.ball (0 : ℂ) 1) :=
      ⟨fun w hw ↦ ((x.differentiableOn_diskFunction ((r : ℂ) * w)
          (hr_sub w (ball_subset_closedBall hw))).comp w
          ((differentiableAt_const (r : ℂ)).mul differentiableAt_id).differentiableWithinAt
          (fun y hy ↦ hr_sub y (ball_subset_closedBall hy))),
        fun w hw ↦ ((x.analyticOnNhd_diskFunction ((r : ℂ) * w)
          (hr_sub w (by simpa [closure_ball (0 : ℂ) one_ne_zero] using hw))).continuousAt.comp
          (Continuous.continuousAt (by fun_prop))).continuousWithinAt⟩
    have hpois := hdiff.circleAverage_poissonKernel_smul (by simpa [abs_one] using hz)
    have hca := circleAverage_comp_sphereToUnitCircle
      (fun t : AddCircle (1 : ℝ) ↦
        poissonKernel 0 z (PolydiscHardyCore.circleChar t) •
          x.diskFunction ((r : ℂ) * PolydiscHardyCore.circleChar t))
    rw [← hpois]
    refine (Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_).trans (hca.trans ?_)
    · change poissonKernel 0 z ζ • x.diskFunction ((r : ℂ) * ζ) = _
      rw [circleChar_sphereToUnitCircle (by simpa [abs_one] using hζ)]
    · dsimp only [uFn]
      split_ifs with hmem
      · refine integral_congr_ae ?_
        filter_upwards [Complex.DiskHardySpace.radialSliceLp_ae_eq r hr.1.le hr.2 fD] with θ hθ
        dsimp only [K]
        rw [hθ, Complex.real_smul, toDiskHardySpace_apply_of_mem x (by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
          exact hr.2)]
      · exact absurd ⟨hr.1.le, hr.2⟩ hmem
  have hlim_eq := tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  rw [hlim_eq,
    ← circleAverage_comp_sphereToUnitCircle
      (fun t : AddCircle (1 : ℝ) ↦
        (poissonKernel 0 z (PolydiscHardyCore.circleChar t) : ℂ) *
          (bv : AddCircle (1 : ℝ) → ℂ) t)]
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  dsimp only [bv, fD, boundaryVal]
  rw [circleChar_sphereToUnitCircle (by simpa [abs_one] using hζ)]

private lemma circleIntegrable_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] F) {g : ℂ → ℂ} (hg : CircleIntegrable g 0 1) :
    CircleIntegrable (fun ζ ↦ L (g ζ)) 0 1 := by
  rw [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
  exact L.integrable_comp hg

private lemma clm_circleAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : ℂ →L[ℝ] F) {g : ℂ → ℂ} (hg : CircleIntegrable g 0 1) :
    L (Real.circleAverage g 0 1) = Real.circleAverage (fun ζ ↦ L (g ζ)) 0 1 := by
  rw [Real.circleAverage_def, Real.circleAverage_def, map_smul]
  exact congrArg ((2 * Real.pi)⁻¹ • ·) (L.intervalIntegral_comp_comm hg).symm

/-- Definition 3.4: Poisson integral formula for $f \in H_h^2(\mathbb{D})$ on $\mathbb{D}$ in
terms of the boundary traces $h^*$ and $\overline{g^*}$. -/
theorem eval_eq_circleAverage_poissonKernel (f : HarmonicHardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval f z =
      Real.circleAverage
        (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) *
          (boundaryVal (holoPart f) ζ + starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ)))
        0 1 := by
  have hK : ContinuousOn (poissonKernel 0 z) (Metric.sphere (0 : ℂ) |1|) :=
    TauCeti.continuousOn_poissonKernel (c := 0)
      (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hz)
  have hKc : ContinuousOn (fun ζ ↦ (poissonKernel 0 z ζ : ℂ)) (Metric.sphere (0 : ℂ) |1|) :=
    Complex.continuous_ofReal.comp_continuousOn hK
  let conjMap : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h1 : CircleIntegrable
      (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) * boundaryVal (holoPart f) ζ) 0 1 :=
    ((circleIntegrable_boundaryVal (holoPart f)).continuousOn_smul hKc).congr fun _ _ ↦ rfl
  have h2_raw : CircleIntegrable
      (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) * boundaryVal (antiHoloPart f) ζ) 0 1 :=
    ((circleIntegrable_boundaryVal (antiHoloPart f)).continuousOn_smul hKc).congr fun _ _ ↦ rfl
  have hconj : CircleIntegrable (fun ζ ↦ starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ)) 0 1 :=
    circleIntegrable_clm_comp conjMap (circleIntegrable_boundaryVal (antiHoloPart f))
  have h2 : CircleIntegrable
      (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) * starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ)) 0 1 :=
    (hconj.continuousOn_smul hKc).congr fun _ _ ↦ rfl
  have h2_conj :
      Real.circleAverage
          (fun ζ ↦ conjMap ((poissonKernel 0 z ζ : ℂ) * boundaryVal (antiHoloPart f) ζ)) 0 1 =
        Real.circleAverage
          (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) * starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ))
          0 1 := by
    refine Real.circleAverage_congr_sphere fun ζ _ ↦ ?_
    change starRingEnd ℂ ((poissonKernel 0 z ζ : ℂ) * boundaryVal (antiHoloPart f) ζ) = _
    rw [map_mul, Complex.conj_ofReal]
  rw [eval_def, diskFunction_eq_circleAverage_poissonKernel (holoPart f) hz,
    diskFunction_eq_circleAverage_poissonKernel (antiHoloPart f) hz]
  change Real.circleAverage _ 0 1 + conjMap (Real.circleAverage _ 0 1) = _
  rw [clm_circleAverage conjMap h2_raw, h2_conj, ← Real.circleAverage_add h1 h2]
  refine Real.circleAverage_congr_sphere fun ζ _ ↦ ?_
  dsimp only [Pi.add_apply]
  rw [mul_add]

/-- Definition 3.4 specialized to $f = h + \overline{g}$ (`ofPair h g`). -/
theorem eval_ofPair_eq_circleAverage_poissonKernel (h g : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval (ofPair h g) z =
      Real.circleAverage
        (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) *
          (boundaryVal h ζ + starRingEnd ℂ (boundaryVal g ζ)))
        0 1 := by
  simpa using eval_eq_circleAverage_poissonKernel (ofPair h g) hz

/-- Definition 3.4 expressed via `TauCeti.planarPoissonIntegral` applied to the real and imaginary
parts of the boundary function $h^* + \overline{g^*}$. -/
theorem eval_eq_planarPoissonIntegral (f : HarmonicHardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval f z =
      Complex.ofReal (TauCeti.planarPoissonIntegral
          (fun ζ ↦ (boundaryVal (holoPart f) ζ +
            starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ)).re) 0 1 z) +
        Complex.ofReal (TauCeti.planarPoissonIntegral
          (fun ζ ↦ (boundaryVal (holoPart f) ζ +
            starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ)).im) 0 1 z) * Complex.I := by
  have hK : ContinuousOn (poissonKernel 0 z) (Metric.sphere (0 : ℂ) |1|) :=
    TauCeti.continuousOn_poissonKernel (c := 0)
      (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hz)
  have hKc : ContinuousOn (fun ζ ↦ (poissonKernel 0 z ζ : ℂ)) (Metric.sphere (0 : ℂ) |1|) :=
    Complex.continuous_ofReal.comp_continuousOn hK
  have hci : CircleIntegrable
      (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) *
        (boundaryVal (holoPart f) ζ + starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ))) 0 1 := by
    have hconj : CircleIntegrable (fun ζ ↦ starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ)) 0 1 :=
      circleIntegrable_clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (circleIntegrable_boundaryVal (antiHoloPart f))
    exact (((circleIntegrable_boundaryVal (holoPart f)).add hconj).continuousOn_smul hKc).congr
      fun _ _ ↦ rfl
  rw [eval_eq_circleAverage_poissonKernel f hz, TauCeti.planarPoissonIntegral_def,
    TauCeti.planarPoissonIntegral_def,
    ← Complex.re_add_im (Real.circleAverage
      (fun ζ ↦ (poissonKernel 0 z ζ : ℂ) *
        (boundaryVal (holoPart f) ζ + starRingEnd ℂ (boundaryVal (antiHoloPart f) ζ))) 0 1)]
  change Complex.ofReal (Complex.reCLM _) + Complex.ofReal (Complex.imCLM _) * Complex.I = _
  rw [clm_circleAverage Complex.reCLM hci, clm_circleAverage Complex.imCLM hci]
  refine congrArg₂ (· + · * Complex.I) ?_ ?_ <;>
    refine congrArg Complex.ofReal (Real.circleAverage_congr_sphere fun ζ _ ↦ ?_) <;>
    simp [smul_eq_mul]

/-! ### 2. Poisson-Weighted Boundary Norm and Pointwise Estimate (Lemma 3.5) -/

/-- The Poisson-weighted boundary $L^2$ average
$\frac{1}{2\pi}\int_0^{2\pi} P_z(e^{i\theta}) |x^*(e^{i\theta})|^2\,d\theta$ for
$x \in H^2(\mathbb{D})$ and $z \in \mathbb{D}$. -/
def poissonBoundaryNormSq (x : TauCeti.HardySpace) (z : ℂ) : ℝ :=
  Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖boundaryVal x ζ‖ ^ 2) 0 1

theorem poissonBoundaryNormSq_def (x : TauCeti.HardySpace) (z : ℂ) :
    poissonBoundaryNormSq x z =
      Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖boundaryVal x ζ‖ ^ 2) 0 1 := by
  simp only [poissonBoundaryNormSq]

theorem poissonBoundaryNormSq_eq_planarPoissonIntegral (x : TauCeti.HardySpace) (z : ℂ) :
    poissonBoundaryNormSq x z =
      TauCeti.planarPoissonIntegral (fun ζ ↦ ‖boundaryVal x ζ‖ ^ 2) 0 1 z := by
  rw [poissonBoundaryNormSq_def, TauCeti.planarPoissonIntegral_def]
  rfl

theorem poissonBoundaryNormSq_nonneg (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 ≤ poissonBoundaryNormSq x z := by
  rw [poissonBoundaryNormSq_eq_planarPoissonIntegral]
  exact TauCeti.planarPoissonIntegral_nonneg (by simpa [abs_one] using hz)
    fun _ _ ↦ sq_nonneg _

theorem harmonicOnNhd_poissonBoundaryNormSq (x : TauCeti.HardySpace) :
    InnerProductSpace.HarmonicOnNhd (poissonBoundaryNormSq x) (Metric.ball (0 : ℂ) 1) := by
  have heq : poissonBoundaryNormSq x =
      TauCeti.planarPoissonIntegral (fun ζ ↦ ‖boundaryVal x ζ‖ ^ 2) 0 1 :=
    funext (poissonBoundaryNormSq_eq_planarPoissonIntegral x)
  rw [heq]
  exact (TauCeti.harmonicOnNhd_planarPoissonIntegral (circleIntegrable_norm_boundaryVal_sq x)).mono
    (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball))

private lemma integral_sq_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ1 : Integrable φ μ)
    (hφ2 : Integrable (fun ω ↦ φ ω ^ 2) μ) :
    (∫ ω, φ ω ∂μ) ^ 2 ≤ ∫ ω, φ ω ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, φ ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (φ ω ^ 2 - 2 * m * φ ω + m ^ 2) ∂μ := by
    refine integral_nonneg fun ω ↦ ?_
    change 0 ≤ φ ω ^ 2 - 2 * m * φ ω + m ^ 2
    nlinarith [sq_nonneg (φ ω - m)]
  rw [integral_add (f := fun ω ↦ φ ω ^ 2 - 2 * m * φ ω) (g := fun _ ↦ m ^ 2)
      (hφ2.sub (hφ1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun ω ↦ φ ω ^ 2) (g := fun ω ↦ 2 * m * φ ω)
      hφ2 (hφ1.const_mul (2 * m)),
    integral_const_mul, integral_const,
    MeasureTheory.probReal_univ, one_smul] at hnonneg
  dsimp only [m] at hnonneg
  nlinarith

/-- Pointwise Cauchy–Schwarz bound $|x(z)|^2 \le \frac{1}{2\pi}\int_0^{2\pi} P_z(e^{i\theta})
|x^*(e^{i\theta})|^2\,d\theta$ for $x \in H^2(\mathbb{D})$ and $z \in \mathbb{D}$. -/
theorem norm_diskFunction_sq_le_poissonBoundaryNormSq (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖x.diskFunction z‖ ^ 2 ≤ poissonBoundaryNormSq x z := by
  let K : AddCircle (1 : ℝ) → ℝ :=
    fun θ ↦ poissonKernel 0 z (PolydiscHardyCore.circleChar θ)
  let H : AddCircle (1 : ℝ) → ℂ :=
    (Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x) : AddCircle (1 : ℝ) → ℂ)
  have hK_nn : ∀ θ, 0 ≤ K θ := fun θ ↦ poissonKernel_nonneg_of_mem_ball hz (by
    rw [mem_sphere_zero_iff_norm, PolydiscHardyCore.norm_circleChar])
  have hK_cont : Continuous K :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (Set.disjoint_right.mp
      (by simpa [abs_one] using sphere_disjoint_ball) hz)).comp_continuous
      PolydiscHardyCore.continuous_circleChar fun θ ↦ by
        rw [mem_sphere_zero_iff_norm, PolydiscHardyCore.norm_circleChar]
  let μ : Measure (AddCircle (1 : ℝ)) :=
    PolydiscHardyCore.unitCircleMeasure.withDensity (fun θ ↦ ENNReal.ofReal (K θ))
  have _ : IsProbabilityMeasure μ := ⟨by
    have hK_ca := circleAverage_comp_sphereToUnitCircle K
    have hK_sph :
        Real.circleAverage (fun ζ ↦ K (sphereToUnitCircle ζ)) 0 1 =
          Real.circleAverage (poissonKernel 0 z) 0 1 :=
      Real.circleAverage_congr_sphere fun ζ hζ ↦ by
        dsimp only [K]
        rw [circleChar_sphereToUnitCircle (by simpa [abs_one] using hζ)]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall hK_nn),
      ← hK_ca, hK_sph, circleAverage_poissonKernel_eq_one hz, ENNReal.ofReal_one]⟩
  have hH_mem : MemLp H 2 PolydiscHardyCore.unitCircleMeasure := by
    simpa [H] using Lp.memLp (Complex.DiskHardySpace.boundaryLp 2 (toDiskHardySpace x))
  have hH_μ : MemLp H 2 μ := by
    obtain ⟨MK, hMK⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (AddCircle (1 : ℝ)))).exists_bound_of_continuousOn
        hK_cont.continuousOn
    have hm_le : μ ≤ ENNReal.ofReal (max MK 0) • PolydiscHardyCore.unitCircleMeasure := by
      rw [← withDensity_const (ENNReal.ofReal (max MK 0))]
      refine withDensity_mono (Eventually.of_forall fun θ ↦ ENNReal.ofReal_le_ofReal ?_)
      exact (le_abs_self (K θ)).trans ((hMK θ trivial).trans (le_max_left _ _))
    exact (hH_mem.smul_measure ENNReal.ofReal_ne_top).mono_measure hm_le
  have hxz_eq : x.diskFunction z = ∫ θ, H θ ∂μ := by
    have hca := circleAverage_comp_sphereToUnitCircle
      (fun t : AddCircle (1 : ℝ) ↦ (K t : ℂ) * H t)
    rw [diskFunction_eq_circleAverage_poissonKernel x hz,
      integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_).trans (hca.trans ?_)
    · dsimp only [K, H, boundaryVal]
      rw [circleChar_sphereToUnitCircle (by simpa [abs_one] using hζ)]
    · refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hK_nn θ), Complex.real_smul]
  have hp_eq : poissonBoundaryNormSq x z = ∫ θ, ‖H θ‖ ^ 2 ∂μ := by
    have hca := circleAverage_comp_sphereToUnitCircle
      (fun t : AddCircle (1 : ℝ) ↦ K t * ‖H t‖ ^ 2)
    rw [poissonBoundaryNormSq_def,
      integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_).trans (hca.trans ?_)
    · dsimp only [K, H, boundaryVal]
      rw [circleChar_sphereToUnitCircle (by simpa [abs_one] using hζ)]
    · refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hK_nn θ), smul_eq_mul]
  have hH_int2 : Integrable (fun θ ↦ ‖H θ‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hH_μ.integrable_norm_rpow'
  have hcs := integral_sq_ge_sq_integral μ (hH_μ.integrable (by norm_num)).norm hH_int2
  have hnorm_le : ‖x.diskFunction z‖ ≤ ∫ θ, ‖H θ‖ ∂μ := by
    rw [hxz_eq]; exact norm_integral_le_integral_norm _
  rw [hp_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- Lemma 3.5: Pointwise Cauchy–Schwarz bound on $|f(z)|^2$ for $f = h + \overline{g} \in
H_h^2(\mathbb{D})$ and $z \in \mathbb{D}$. -/
theorem norm_eval_sq_le_poissonBoundaryNormSq (h g : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖eval (ofPair h g) z‖ ^ 2 ≤
      poissonBoundaryNormSq h z + poissonBoundaryNormSq g z +
        2 * Real.sqrt (poissonBoundaryNormSq h z) * Real.sqrt (poissonBoundaryNormSq g z) := by
  have hh_sq := norm_diskFunction_sq_le_poissonBoundaryNormSq h hz
  have hg_sq := norm_diskFunction_sq_le_poissonBoundaryNormSq g hz
  have hh_nn := poissonBoundaryNormSq_nonneg h hz
  have hg_nn := poissonBoundaryNormSq_nonneg g hz
  have hh : ‖h.diskFunction z‖ ≤ Real.sqrt (poissonBoundaryNormSq h z) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hh_sq
  have hg : ‖g.diskFunction z‖ ≤ Real.sqrt (poissonBoundaryNormSq g z) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hg_sq
  have heval : ‖eval (ofPair h g) z‖ ≤
      Real.sqrt (poissonBoundaryNormSq h z) + Real.sqrt (poissonBoundaryNormSq g z) := by
    rw [eval_ofPair]
    calc ‖h.diskFunction z + starRingEnd ℂ (g.diskFunction z)‖
        ≤ ‖h.diskFunction z‖ + ‖starRingEnd ℂ (g.diskFunction z)‖ := norm_add_le _ _
      _ = ‖h.diskFunction z‖ + ‖g.diskFunction z‖ := by rw [Complex.norm_conj]
      _ ≤ Real.sqrt (poissonBoundaryNormSq h z) + Real.sqrt (poissonBoundaryNormSq g z) :=
          add_le_add hh hg
  calc ‖eval (ofPair h g) z‖ ^ 2
      ≤ (Real.sqrt (poissonBoundaryNormSq h z) + Real.sqrt (poissonBoundaryNormSq g z)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) heval 2
    _ = Real.sqrt (poissonBoundaryNormSq h z) ^ 2 + Real.sqrt (poissonBoundaryNormSq g z) ^ 2 +
          2 * Real.sqrt (poissonBoundaryNormSq h z) * Real.sqrt (poissonBoundaryNormSq g z) := by
        ring
    _ = poissonBoundaryNormSq h z + poissonBoundaryNormSq g z +
          2 * Real.sqrt (poissonBoundaryNormSq h z) * Real.sqrt (poissonBoundaryNormSq g z) := by
        rw [Real.sq_sqrt hh_nn, Real.sq_sqrt hg_nn]

/-! ### 3. Boundedness and Operator Norm Bound for $C_\phi$ (Theorem 3.6) -/

/-- Upper Poisson-kernel bound for $z \in \mathbb{D}$:
$\frac{1}{2\pi}\int_0^{2\pi} P_z(e^{i\theta}) |x^*(e^{i\theta})|^2\,d\theta
\le \frac{1 + |z|}{1 - |z|} \|x\|_{H^2(\mathbb{D})}^2$. -/
theorem poissonBoundaryNormSq_le (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    poissonBoundaryNormSq x z ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖x‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub_pos : 0 < 1 - ‖z‖ := by linarith
  have hadd_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hK_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) |1|,
      poissonKernel 0 z ζ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm, abs_one] using hζ
    have hden_sq : (1 - ‖z‖) ^ 2 ≤ ‖ζ - z‖ ^ 2 :=
      pow_le_pow_left₀ hsub_pos.le (by rw [← hζ1]; exact norm_sub_norm_le ζ z) 2
    rw [poissonKernel_def, sub_zero, sub_zero, hζ1,
      show (1 : ℝ) ^ 2 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring,
      div_le_div_iff₀ (lt_of_lt_of_le (sq_pos_of_pos hsub_pos) hden_sq) hsub_pos]
    nlinarith [mul_le_mul_of_nonneg_left hden_sq (mul_pos hsub_pos hadd_pos).le]
  have hK_cont : ContinuousOn (poissonKernel 0 z) (Metric.sphere (0 : ℂ) |1|) :=
    TauCeti.continuousOn_poissonKernel (c := 0)
      (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hz)
  have hci := circleIntegrable_norm_boundaryVal_sq x
  have hmono :
      Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * ‖boundaryVal x ζ‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun ζ ↦ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖boundaryVal x ζ‖ ^ 2) 0 1 := by
    refine Real.circleAverage_mono ?_ (hci.const_mul _) fun ζ hζ ↦
      mul_le_mul_of_nonneg_right (hK_le ζ hζ) (sq_nonneg _)
    exact (hci.continuousOn_smul hK_cont).congr fun θ _ ↦ rfl
  rw [poissonBoundaryNormSq_def]
  refine hmono.trans_eq ?_
  simp only [Real.circleAverage_def, intervalIntegral.integral_const_mul, smul_eq_mul,
    ← circleAverage_norm_boundaryVal_sq x]
  ring

private lemma harmonicOnNhd_comp_analytic {u : ℂ → ℝ} {φ : ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hu : InnerProductSpace.HarmonicOnNhd u V)
    (hφ : DifferentiableOn ℂ φ U) (hU : IsOpen U) (hmap : Set.MapsTo φ U V) :
    InnerProductSpace.HarmonicOnNhd (u ∘ φ) U := by
  intro z hz
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hV (φ z) (hmap hz)
  obtain ⟨F, hF_an, hF_re⟩ := (hu.mono hbr).exists_analyticOnNhd_ball_re_eq (z := φ z) (R := r)
  have hφ_an : AnalyticAt ℂ φ z := hφ.analyticAt (hU.mem_nhds hz)
  refine (harmonicAt_congr_nhds ?_).mpr
    ((hF_an (φ z) (mem_ball_self hr)).comp hφ_an).harmonicAt_re
  filter_upwards [hφ_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with w hw
  exact (hF_re hw).symm

private lemma integral_mul_sq_le_integral_sq_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ} (ha : Integrable (fun ω ↦ a ω ^ 2) μ)
    (hb : Integrable (fun ω ↦ b ω ^ 2) μ) (hab : Integrable (fun ω ↦ a ω * b ω) μ) :
    (∫ ω, a ω * b ω ∂μ) ^ 2 ≤ (∫ ω, a ω ^ 2 ∂μ) * (∫ ω, b ω ^ 2 ∂μ) := by
  set Iaa : ℝ := ∫ ω, a ω ^ 2 ∂μ
  set Ibb : ℝ := ∫ ω, b ω ^ 2 ∂μ
  set Iab : ℝ := ∫ ω, a ω * b ω ∂μ
  have hIaa_nn : 0 ≤ Iaa := integral_nonneg fun _ ↦ sq_nonneg _
  have hIbb_nn : 0 ≤ Ibb := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hIaa_nn with h0 | hpos
  · have ha_ae : (fun ω ↦ a ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ha).mp h0.symm
    have hab_ae : (fun ω ↦ a ω * b ω) =ᵐ[μ] 0 := by
      filter_upwards [ha_ae] with ω hω
      have ha0 : a ω = 0 := sq_eq_zero_iff.mp hω
      simp [ha0]
    have hIab0 : Iab = 0 := by
      dsimp only [Iab]
      simp [integral_congr_ae hab_ae]
    rw [hIab0, ← h0]
    norm_num
  · set t : ℝ := Iab / Iaa
    have hnonneg : 0 ≤ ∫ ω, (t ^ 2 * a ω ^ 2 - 2 * t * (a ω * b ω) + b ω ^ 2) ∂μ := by
      refine integral_nonneg fun ω ↦ ?_
      change 0 ≤ t ^ 2 * a ω ^ 2 - 2 * t * (a ω * b ω) + b ω ^ 2
      nlinarith [sq_nonneg (t * a ω - b ω)]
    rw [integral_add (f := fun ω ↦ t ^ 2 * a ω ^ 2 - 2 * t * (a ω * b ω)) (g := fun ω ↦ b ω ^ 2)
        ((ha.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))) hb,
      integral_sub (f := fun ω ↦ t ^ 2 * a ω ^ 2) (g := fun ω ↦ 2 * t * (a ω * b ω))
        (ha.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    change 0 ≤ t ^ 2 * Iaa - 2 * t * Iab + Ibb at hnonneg
    have ht_id : t ^ 2 * Iaa - 2 * t * Iab = -(Iab ^ 2 / Iaa) := by
      dsimp only [t]
      field_simp [hpos.ne']
      ring
    rw [ht_id] at hnonneg
    have hdiv : Iab ^ 2 / Iaa ≤ Ibb := by linarith
    have hmul := (div_le_iff₀ hpos).mp hdiv
    linarith

private lemma circleAverage_mul_le_sqrt_mul_sqrt {A B : ℂ → ℝ} {r : ℝ}
    (hA : ContinuousOn A (Metric.sphere (0 : ℂ) |r|))
    (hB : ContinuousOn B (Metric.sphere (0 : ℂ) |r|)) :
    Real.circleAverage (fun w ↦ A w * B w) 0 r ≤
      Real.sqrt (Real.circleAverage (fun w ↦ A w ^ 2) 0 r) *
        Real.sqrt (Real.circleAverage (fun w ↦ B w ^ 2) 0 r) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hmem : ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.sphere (0 : ℂ) |r| := fun θ ↦ by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      PolydiscHardyCore.norm_circleChar, mul_one]
  let a : AddCircle (1 : ℝ) → ℝ := fun θ ↦ A ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  let b : AddCircle (1 : ℝ) → ℝ := fun θ ↦ B ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  have ha_cont : Continuous a :=
    hA.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem
  have hb_cont : Continuous b :=
    hB.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem
  have hcs := integral_mul_sq_le_integral_sq_mul PolydiscHardyCore.unitCircleMeasure
    ((ha_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hb_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((ha_cont.mul hb_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hsqrt : ∫ θ, a θ * b θ ∂PolydiscHardyCore.unitCircleMeasure ≤
      Real.sqrt (∫ θ, a θ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure) *
        Real.sqrt (∫ θ, b θ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure) := by
    calc ∫ θ, a θ * b θ ∂PolydiscHardyCore.unitCircleMeasure
        ≤ |∫ θ, a θ * b θ ∂PolydiscHardyCore.unitCircleMeasure| := le_abs_self _
      _ = Real.sqrt ((∫ θ, a θ * b θ ∂PolydiscHardyCore.unitCircleMeasure) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∫ θ, a θ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure) *
            (∫ θ, b θ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (∫ θ, a θ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure) *
            Real.sqrt (∫ θ, b θ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure) :=
          Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _
  have hrew : ∀ g : ℂ → ℝ, Real.circleAverage g 0 r =
      ∫ θ : AddCircle (1 : ℝ), g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure := fun g ↦ by
    rw [PolydiscHardyCore.unitCircleMeasure_def,
      ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only
      rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, add_zero])
  rw [hrew (fun w ↦ A w * B w), hrew (fun w ↦ A w ^ 2), hrew (fun w ↦ B w ^ 2)]
  exact hsqrt

/-- Radial $L^2$ integral mean bound for $C_\phi f$ in Theorem 3.6 via harmonicity of the
Poisson-weighted boundary norms and the mean-value theorem. -/
theorem integralMeanSq_compOp_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : HarmonicHardySpace) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    integralMeanSq (compOp hφ hmaps f) r ≤
      poissonBoundaryNormSq (holoPart f) (φ 0) +
        poissonBoundaryNormSq (antiHoloPart f) (φ 0) +
        2 * Real.sqrt (poissonBoundaryNormSq (holoPart f) (φ 0)) *
          Real.sqrt (poissonBoundaryNormSq (antiHoloPart f) (φ 0)) := by
  let u : ℂ → ℝ := poissonBoundaryNormSq (holoPart f)
  let v : ℂ → ℝ := poissonBoundaryNormSq (antiHoloPart f)
  have huφ_harm : InnerProductSpace.HarmonicOnNhd (u ∘ φ) (Metric.closedBall (0 : ℂ) |r|) :=
    (harmonicOnNhd_comp_analytic isOpen_ball
      (harmonicOnNhd_poissonBoundaryNormSq (holoPart f)) hφ isOpen_ball hmaps).mono
      (closedBall_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1))
  have hvφ_harm : InnerProductSpace.HarmonicOnNhd (v ∘ φ) (Metric.closedBall (0 : ℂ) |r|) :=
    (harmonicOnNhd_comp_analytic isOpen_ball
      (harmonicOnNhd_poissonBoundaryNormSq (antiHoloPart f)) hφ isOpen_ball hmaps).mono
      (closedBall_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1))
  have hsub_ball : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.sphere_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1)
  have huφ_cont : ContinuousOn (u ∘ φ) (Metric.sphere (0 : ℂ) |r|) :=
    huφ_harm.continuousOn.mono sphere_subset_closedBall
  have hvφ_cont : ContinuousOn (v ∘ φ) (Metric.sphere (0 : ℂ) |r|) :=
    hvφ_harm.continuousOn.mono sphere_subset_closedBall
  have hA_cont : ContinuousOn (fun w ↦ Real.sqrt (u (φ w))) (Metric.sphere (0 : ℂ) |r|) :=
    huφ_cont.sqrt
  have hB_cont : ContinuousOn (fun w ↦ Real.sqrt (v (φ w))) (Metric.sphere (0 : ℂ) |r|) :=
    hvφ_cont.sqrt
  have hf_cont : ContinuousOn (fun w ↦ ‖eval f (φ w)‖ ^ 2) (Metric.sphere (0 : ℂ) |r|) :=
    ((((harmonicOnNhd_eval f).continuousOn.comp (hφ.continuousOn.mono hsub_ball)
      fun w hw ↦ hmaps (hsub_ball hw)).norm).pow 2)
  have hmul_ci : CircleIntegrable (fun w ↦ 2 * (Real.sqrt (u (φ w)) * Real.sqrt (v (φ w)))) 0 r :=
    ((hA_cont.mul hB_cont).const_mul 2).circleIntegrable'
  have hrhs_ci : CircleIntegrable
      (fun w ↦ u (φ w) + v (φ w) + 2 * Real.sqrt (u (φ w)) * Real.sqrt (v (φ w))) 0 r := by
    exact ((huφ_cont.circleIntegrable'.add hvφ_cont.circleIntegrable').add hmul_ci).congr
      fun θ _ ↦ by dsimp [Function.comp_apply]; ring
  have hpt : ∀ w ∈ Metric.sphere (0 : ℂ) |r|,
      ‖eval f (φ w)‖ ^ 2 ≤
        u (φ w) + v (φ w) + 2 * Real.sqrt (u (φ w)) * Real.sqrt (v (φ w)) := by
    intro w hw
    have hf_pair : f = ofPair (holoPart f) (antiHoloPart f) := by
      apply harmonicHardySpace_ext <;> simp
    have hlem := norm_eval_sq_le_poissonBoundaryNormSq (holoPart f) (antiHoloPart f)
      (hmaps (hsub_ball hw))
    rwa [← hf_pair] at hlem
  have havg_mono :
      Real.circleAverage (fun w ↦ ‖eval f (φ w)‖ ^ 2) 0 r ≤
        Real.circleAverage
          (fun w ↦ u (φ w) + v (φ w) + 2 * Real.sqrt (u (φ w)) * Real.sqrt (v (φ w))) 0 r :=
    Real.circleAverage_mono hf_cont.circleIntegrable' hrhs_ci hpt
  have havg_split :
      Real.circleAverage
          (fun w ↦ u (φ w) + v (φ w) + 2 * Real.sqrt (u (φ w)) * Real.sqrt (v (φ w))) 0 r =
        Real.circleAverage (u ∘ φ) 0 r + Real.circleAverage (v ∘ φ) 0 r +
          2 * Real.circleAverage (fun w ↦ Real.sqrt (u (φ w)) * Real.sqrt (v (φ w))) 0 r := by
    rw [Real.circleAverage_def]
    have h1 := intervalIntegral.integral_add
      (f := fun θ ↦ u (φ (circleMap 0 r θ)) + v (φ (circleMap 0 r θ)))
      (g := fun θ ↦ 2 * (Real.sqrt (u (φ (circleMap 0 r θ))) * Real.sqrt (v (φ (circleMap 0 r θ)))))
      (huφ_cont.circleIntegrable'.add hvφ_cont.circleIntegrable') hmul_ci
    have h2 := intervalIntegral.integral_add
      (f := fun θ ↦ u (φ (circleMap 0 r θ)))
      (g := fun θ ↦ v (φ (circleMap 0 r θ)))
      huφ_cont.circleIntegrable' hvφ_cont.circleIntegrable'
    have h3 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          2 * (Real.sqrt (u (φ (circleMap 0 r θ))) * Real.sqrt (v (φ (circleMap 0 r θ))))) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (u (φ (circleMap 0 r θ))) * Real.sqrt (v (φ (circleMap 0 r θ))) :=
      intervalIntegral.integral_const_mul 2 _
    simp_rw [mul_assoc] at h1 ⊢
    rw [h1, h2, h3]
    simp only [Real.circleAverage_def, smul_eq_mul, Function.comp_apply]
    ring
  have hcs := circleAverage_mul_le_sqrt_mul_sqrt hA_cont hB_cont
  have hAsq : Real.circleAverage (fun w ↦ Real.sqrt (u (φ w)) ^ 2) 0 r =
      Real.circleAverage (u ∘ φ) 0 r :=
    Real.circleAverage_congr_sphere fun w hw ↦
      Real.sq_sqrt (poissonBoundaryNormSq_nonneg (holoPart f) (hmaps (hsub_ball hw)))
  have hBsq : Real.circleAverage (fun w ↦ Real.sqrt (v (φ w)) ^ 2) 0 r =
      Real.circleAverage (v ∘ φ) 0 r :=
    Real.circleAverage_congr_sphere fun w hw ↦
      Real.sq_sqrt (poissonBoundaryNormSq_nonneg (antiHoloPart f) (hmaps (hsub_ball hw)))
  rw [hAsq, hBsq] at hcs
  have hcs2 : 2 * Real.circleAverage (fun w ↦ Real.sqrt (u (φ w)) * Real.sqrt (v (φ w))) 0 r ≤
      2 * (Real.sqrt (Real.circleAverage (u ∘ φ) 0 r) *
        Real.sqrt (Real.circleAverage (v ∘ φ) 0 r)) := by linarith
  rw [integralMeanSq_eq_circleAverage]
  have hcongr_eval : Real.circleAverage (fun w ↦ ‖eval (compOp hφ hmaps f) w‖ ^ 2) 0 r =
      Real.circleAverage (fun w ↦ ‖eval f (φ w)‖ ^ 2) 0 r :=
    Real.circleAverage_congr_sphere fun w hw ↦ by
      rw [eval_compOp hφ hmaps f (hsub_ball hw)]
  rw [hcongr_eval]
  have hmv_u : Real.circleAverage (u ∘ φ) 0 r = u (φ 0) :=
    mean_value_circleAverage huφ_harm
  have hmv_v : Real.circleAverage (v ∘ φ) 0 r = v (φ 0) :=
    mean_value_circleAverage hvφ_harm
  rw [hmv_u, hmv_v] at havg_split hcs2
  dsimp only [u, v] at havg_split hcs2
  linarith [havg_mono, havg_split, hcs2]

/-- Uniform radial $L^2$ integral mean bound for $C_\phi f$ in Theorem 3.6:
$M_2^2(C_\phi f, r) \le 2 \frac{1 + |\phi(0)|}{1 - |\phi(0)|} \|f\|_{H_h^2(\mathbb{D})}^2$. -/
theorem integralMeanSq_compOp_le_two_mul {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : HarmonicHardySpace) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    integralMeanSq (compOp hφ hmaps f) r ≤
      2 * ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ ^ 2 := by
  have hφ0 : φ 0 ∈ Metric.ball (0 : ℂ) 1 := hmaps (Metric.mem_ball_self zero_lt_one)
  have hC_nn : 0 ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (mem_ball_zero_iff.mp hφ0).le)
  have hu := poissonBoundaryNormSq_le (holoPart f) hφ0
  have hv := poissonBoundaryNormSq_le (antiHoloPart f) hφ0
  have hsqrt_u : Real.sqrt (poissonBoundaryNormSq (holoPart f) (φ 0)) ≤
      Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖holoPart f‖ := by
    calc Real.sqrt (poissonBoundaryNormSq (holoPart f) (φ 0))
        ≤ Real.sqrt (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖holoPart f‖ ^ 2) := Real.sqrt_le_sqrt hu
      _ = Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * Real.sqrt (‖holoPart f‖ ^ 2) :=
          Real.sqrt_mul hC_nn _
      _ = Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖holoPart f‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_v : Real.sqrt (poissonBoundaryNormSq (antiHoloPart f) (φ 0)) ≤
      Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖antiHoloPart f‖ := by
    calc Real.sqrt (poissonBoundaryNormSq (antiHoloPart f) (φ 0))
        ≤ Real.sqrt (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖antiHoloPart f‖ ^ 2) := Real.sqrt_le_sqrt hv
      _ = Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * Real.sqrt (‖antiHoloPart f‖ ^ 2) :=
          Real.sqrt_mul hC_nn _
      _ = Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖antiHoloPart f‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  have hprod :
      Real.sqrt (poissonBoundaryNormSq (holoPart f) (φ 0)) *
        Real.sqrt (poissonBoundaryNormSq (antiHoloPart f) (φ 0)) ≤
      ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * (‖holoPart f‖ * ‖antiHoloPart f‖) := by
    calc Real.sqrt (poissonBoundaryNormSq (holoPart f) (φ 0)) *
          Real.sqrt (poissonBoundaryNormSq (antiHoloPart f) (φ 0))
        ≤ (Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖holoPart f‖) *
            (Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖antiHoloPart f‖) :=
          mul_le_mul hsqrt_u hsqrt_v (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ 2) * (‖holoPart f‖ * ‖antiHoloPart f‖) := by
          ring
      _ = ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * (‖holoPart f‖ * ‖antiHoloPart f‖) := by
          rw [Real.sq_sqrt hC_nn]
  have hsum_sq : (‖holoPart f‖ + ‖antiHoloPart f‖) ^ 2 ≤ 2 * ‖f‖ ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [sq_nonneg (‖holoPart f‖ - ‖antiHoloPart f‖)]
  calc integralMeanSq (compOp hφ hmaps f) r
      ≤ poissonBoundaryNormSq (holoPart f) (φ 0) +
          poissonBoundaryNormSq (antiHoloPart f) (φ 0) +
          2 * Real.sqrt (poissonBoundaryNormSq (holoPart f) (φ 0)) *
            Real.sqrt (poissonBoundaryNormSq (antiHoloPart f) (φ 0)) :=
        integralMeanSq_compOp_le hφ hmaps f hr0 hr1
    _ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖holoPart f‖ ^ 2 +
          ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖antiHoloPart f‖ ^ 2 +
          2 * (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * (‖holoPart f‖ * ‖antiHoloPart f‖)) := by
        linarith
    _ = ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * (‖holoPart f‖ + ‖antiHoloPart f‖) ^ 2 := by ring
    _ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * (2 * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq hC_nn
    _ = 2 * ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ ^ 2 := by ring

/-- Theorem 3.6: Upper operator norm bound
$\|C_\phi\|_{H_h^2(\mathbb{D})} \le 2 \sqrt{\frac{1 + |\phi(0)|}{1 - |\phi(0)|}}$ for every
analytic self-map $\phi : \mathbb{D} \to \mathbb{D}$. -/
theorem norm_compOp_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ‖compOp hφ hmaps‖ ≤ 2 * Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := by
  have hhardy : ‖compHardySpace hφ hmaps‖ ≤ Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := by
    have h1 := Complex.DiskHardySpace.norm_compOp_le 2 hφ hmaps
    rw [Real.sqrt_eq_rpow]
    norm_num at h1 ⊢
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg ?_ _) fun x ↦ ?_
    · have hφ0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (Metric.mem_ball_self zero_lt_one))
      exact div_nonneg (by positivity) (by linarith)
    · simp only [compHardySpace_apply, LinearIsometryEquiv.norm_map]
      exact ((Complex.DiskHardySpace.compOp 2 hφ hmaps).le_opNorm (toDiskHardySpace x)).trans
        (by simpa [LinearIsometryEquiv.norm_map] using
          mul_le_mul_of_nonneg_right h1 (norm_nonneg (toDiskHardySpace x)))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hsq : ‖compOp hφ hmaps f‖ ^ 2 ≤ (‖compHardySpace hφ hmaps‖ * ‖f‖) ^ 2 := by
    simp only [norm_sq_eq, holoPart_compOp, antiHoloPart_compOp]
    rw [mul_pow, norm_sq_eq]
    have h1 := (compHardySpace hφ hmaps).le_opNorm (holoPart f)
    have h2 := (compHardySpace hφ hmaps).le_opNorm (antiHoloPart f)
    nlinarith [norm_nonneg (compHardySpace hφ hmaps (holoPart f)),
      norm_nonneg (compHardySpace hφ hmaps (antiHoloPart f)),
      norm_nonneg (compHardySpace hφ hmaps), norm_nonneg (holoPart f),
      norm_nonneg (antiHoloPart f)]
  have hle1 : ‖compOp hφ hmaps f‖ ≤ ‖compHardySpace hφ hmaps‖ * ‖f‖ := by
    nlinarith [norm_nonneg (compOp hφ hmaps f),
      mul_nonneg (norm_nonneg (compHardySpace hφ hmaps)) (norm_nonneg f)]
  calc ‖compOp hφ hmaps f‖
      ≤ ‖compHardySpace hφ hmaps‖ * ‖f‖ := hle1
    _ ≤ Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hhardy (norm_nonneg f)
    _ ≤ 2 * Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ := by
        nlinarith [Real.sqrt_nonneg ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)), norm_nonneg f]

end Papers.arxiv_2503_10162
