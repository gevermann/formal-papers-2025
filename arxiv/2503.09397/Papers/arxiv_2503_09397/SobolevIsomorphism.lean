module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.SchrodingerOperator
public import Papers.arxiv_2503_09397.SobolevSmoothing

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sobolev Isomorphism Theorem for $W_{\mathrm{v}}^T$ on $\mathcal{H}^2([0,T]; \mathbb{C}^n)$

Section 5 Theorem 3 (`\label{theorem isomorphism}`, `main.tex:685-813`, `arXiv:2503.09397`):
`AC1SecondDeriv`, `AC1ToH2L`, `AH2L`, `A3L2ToH2L`, `invOneAddAH2L`, `oneAddAH2CLE`, `WT_vH2CLE`,
and `theorem_isomorphism`, plus Case-1 errata counterexamples `erratum_w_tt_eq_counterexample`
(`\eqref{w-tt}`, `main.tex:411-431`, $q = I$) and `erratum_AT_second_deriv_sign_counterexample`
(`main.tex:724-742`, flipped `-` sign before $f_{\mathrm{v}}'$ integral, $q(\tau) = (1+\tau)I$).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal InnerProductSpace Interval Topology

/-! ### 1. Second Derivative of $\mathcal{A} g$ and Step 3 Smoothing $C^1 \to \mathcal{H}^2$ -/

/-- Repaired second-derivative formula for $(\mathcal{A} g)''$ when
$g \in C^1([0,T]; \mathbb{C}^n)$, correcting the `-` sign at `main.tex:740-741` to `+`. -/
def AC1SecondDeriv {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : IntervalC1 n T) (x : ℝ) : Vec n :=
  let qc := cutoffPotential T q
  let gext : ℝ → Vec n := fun s ↦ IntervalC1.valL n T g (Set.projIcc 0 T hT.le s)
  let g'ext : ℝ → Vec n := fun s ↦ IntervalC1.derivL n T g (Set.projIcc 0 T hT.le s)
  (qCLM qc x - wtX qc x x) (gext x) +
    ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (g'ext x) +
    ((1 / 4 : ℂ) • (qCLM qc ((T - x) / 2) - qCLM qc ((T + x) / 2))) (gext T) +
    (∫ s in x..T, wtXX qc x s (gext s)) +
    (1 / 2 : ℂ) • (∫ σ in x..((T + x) / 2), qCLM qc σ (g'ext (2 * σ - x))) -
    (1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..((T - x) / 2), qCLM qc σ (g'ext (2 * σ + x)))

theorem AC1SecondDeriv_def {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n) (g : IntervalC1 n T) :
    AC1SecondDeriv hT q g = fun x ↦
      let qc := cutoffPotential T q
      let gext : ℝ → Vec n := fun s ↦ IntervalC1.valL n T g (Set.projIcc 0 T hT.le s)
      let g'ext : ℝ → Vec n := fun s ↦ IntervalC1.derivL n T g (Set.projIcc 0 T hT.le s)
      (qCLM qc x - wtX qc x x) (gext x) +
        ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (g'ext x) +
        ((1 / 4 : ℂ) • (qCLM qc ((T - x) / 2) - qCLM qc ((T + x) / 2))) (gext T) +
        (∫ s in x..T, wtXX qc x s (gext s)) +
        (1 / 2 : ℂ) • (∫ σ in x..((T + x) / 2), qCLM qc σ (g'ext (2 * σ - x))) -
        (1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..((T - x) / 2), qCLM qc σ (g'ext (2 * σ + x))) := by rfl

@[simp, grind =]
theorem AC1SecondDeriv_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (q : ℝ → Mat n)
    (g : IntervalC1 n T) (x : ℝ) :
    AC1SecondDeriv hT q g x =
      (qCLM (cutoffPotential T q) x - wtX (cutoffPotential T q) x x)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le x)) +
        ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM (cutoffPotential T q) τ)
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le x)) +
        ((1 / 4 : ℂ) • (qCLM (cutoffPotential T q) ((T - x) / 2) -
            qCLM (cutoffPotential T q) ((T + x) / 2)))
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le T)) +
        (∫ s in x..T, wtXX (cutoffPotential T q) x s
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) +
        (1 / 2 : ℂ) • (∫ σ in x..((T + x) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le (2 * σ - x)))) -
        (1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..((T - x) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le (2 * σ + x)))) := by
  rw [AC1SecondDeriv_def]

theorem AC1SecondDeriv_eq_repaired_main {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    AC1SecondDeriv hT q g x =
      (qCLM (cutoffPotential T q) x - wtX (cutoffPotential T q) x x)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le x)) +
        ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM (cutoffPotential T q) τ)
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le x)) +
        ((1 / 4 : ℂ) • (qCLM (cutoffPotential T q) ((T - x) / 2) -
            qCLM (cutoffPotential T q) ((T + x) / 2)))
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le T)) +
        (∫ s in x..T, wtXX (cutoffPotential T q) x s
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) +
        ∫ s in x..T, ((1 / 4 : ℂ) • (qCLM (cutoffPotential T q) ((s + x) / 2) -
            qCLM (cutoffPotential T q) ((s - x) / 2)))
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le s)) := by
  let qc := cutoffPotential T q
  let g'ext : ℝ → Vec n := fun s ↦ IntervalC1.derivL n T g (Set.projIcc 0 T hT.le s)
  have hg'_cont : Continuous g'ext := (IntervalC1.derivL n T g).continuous.comp continuous_projIcc
  have haff : ∀ {c : ℝ} {φ : ℝ → ℝ}, (∀ s, (1 / 2 : ℝ) * s + c = φ s) →
      IntervalIntegrable (fun s ↦ (1 / 4 : ℂ) • qCLM qc (φ s) (g'ext s)) volume x T :=
    fun {c φ} hφ ↦ (show IntervalIntegrable (fun s ↦ qCLM qc (φ s) (g'ext s)) volume x T by
      simpa only [hφ] using intervalIntegrable_qCLM_affine_vec hq hx.2
        (by norm_num : (1 / 2 : ℝ) ≠ 0) hg'_cont (c := c)).smul (1 / 4 : ℂ)
  rw [AC1SecondDeriv_apply, integral_qCLM_affine_plus (T := T) q g'ext x,
    integral_qCLM_affine_minus (T := T) q g'ext x, add_sub_assoc]
  congr 1; rw [← intervalIntegral.integral_smul (1 / 4 : ℂ),
    ← intervalIntegral.integral_smul (1 / 4 : ℂ), ← intervalIntegral.integral_sub
      (haff (c := x / 2) fun _ ↦ by ring) (haff (c := -(x / 2)) fun _ ↦ by ring)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [smul_apply, sub_apply, g'ext]
  module

private lemma indicator_spacetimeTri_slice {α : Type*} [Zero α] {T : ℝ} {f : ℝ → ℝ → α}
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    (fun s ↦ (spacetimeTri T).indicator (Function.uncurry f) (x, s)) =
      (Icc x T).indicator (f x) := funext fun s ↦ by
  by_cases hs : s ∈ Icc x T <;> simp [show (x, s) ∈ spacetimeTri T ↔ s ∈ Icc x T from
    ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hx.1, h.1, h.2⟩⟩, hs]

private lemma wtXX_spacetimeTri_package {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    IntegrableOn (Function.uncurry (wtXX (cutoffPotential T q))) (spacetimeTri T) volume ∧
    MemLp (fun x ↦ ∫ s in x..T, ‖wtXX (cutoffPotential T q) x s‖) 2
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  let qc := cutoffPotential T q; have hqc := isLocallySummablePotential_cutoffPotential hq
  let F : ℝ × ℝ → OpMat n := (spacetimeTri T).indicator (Function.uncurry (wtXX qc))
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (aestronglyMeasurable_indicator_iff
      (measurableSet_charTri T)).mpr (aestronglyMeasurable_wtXX hqc hT.le)
  have hslice_out : ∀ {x}, x ∉ Icc (0 : ℝ) T → ∀ s, F (x, s) = 0 := fun {x} hx s ↦ by
    simp [F, show (x, s) ∉ spacetimeTri T from fun h ↦ hx ⟨h.1, h.2.1.trans h.2.2⟩]
  let G : ℝ → ℝ := fun x ↦ ∫ s, ‖F (x, s)‖
  have hG_meas : AEStronglyMeasurable G volume :=
    (hF_meas.stronglyMeasurable_mk.norm.integral_prod_right' (ν := volume)
      ).aestronglyMeasurable.congr <| (Measure.ae_ae_of_ae_prod hF_meas.ae_eq_mk).mono fun _ hx ↦
        integral_congr_ae (hx.mono fun _ hs ↦ congrArg norm hs.symm)
  have hG_eq : G = (Icc (0 : ℝ) T).indicator (fun x ↦ ∫ s in x..T, ‖wtXX qc x s‖) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) T
    · rw [indicator_of_mem hx]; dsimp only [G]
      rw [show (fun s ↦ ‖F (x, s)‖) = (Icc x T).indicator (fun s ↦ ‖wtXX qc x s‖) from funext
          fun s ↦ by dsimp only [F]; rw [congrFun (indicator_spacetimeTri_slice (f := wtXX qc) hx)
            s, norm_indicator_eq_indicator_norm], MeasureTheory.integral_indicator
          measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]
    · rw [indicator_of_notMem hx]; dsimp only [G]; simp [hslice_out hx]
  have hG_mem : MemLp G 2 volume := (memLp_two_iff_integrable_sq hG_meas).mpr <| by
    rw [show (fun x ↦ G x ^ 2) = (Icc (0 : ℝ) T).indicator (fun x ↦
      (∫ s in x..T, ‖wtXX qc x s‖) ^ 2) from funext fun x ↦ by
        rw [hG_eq]; by_cases hx : x ∈ Icc 0 T <;> simp [hx] ]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((integrableOn_sq_integral_norm_wtXX hT.le hqc (isL2PotentialOn_cutoffPotential hq)).2.1)
  have hG_int : Integrable G volume := by
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
    rw [show G = (Icc (0 : ℝ) T).indicator G from funext fun x ↦ by
      rw [hG_eq]; by_cases hx : x ∈ Icc 0 T <;> simp [hx] ]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((hG_mem.mono_measure Measure.restrict_le_self).integrable one_le_two)
  have hprod : Integrable F (volume.prod volume) :=
    (integrable_prod_iff hF_meas).mpr ⟨Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Icc (0 : ℝ) T
      · dsimp only [F]; rw [indicator_spacetimeTri_slice (f := wtXX qc) hx]
        exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_wtXX_t hqc hx.1 hx.2)
      · rw [show (fun s ↦ F (x, s)) = fun _ ↦ (0 : OpMat n) from funext (hslice_out hx)]
        exact integrable_zero ℝ (OpMat n) volume, hG_int⟩
  rw [← Measure.volume_eq_prod] at hprod
  exact ⟨(integrable_indicator_iff (measurableSet_charTri T)).mp hprod,
    (hG_mem.mono_measure Measure.restrict_le_self).ae_eq <| (ae_restrict_mem
      measurableSet_Ioo).mono fun x hx ↦ by rw [hG_eq, indicator_of_mem (Ioo_subset_Icc_self hx)]⟩

private lemma aestronglyMeasurable_opMat_apply {n : ℕ} {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {K : α → OpMat n} {v : α → Vec n}
    (hK : AEStronglyMeasurable K μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x ↦ K x (v x)) μ :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hK.prodMk hv)

private lemma memLp_bound_of_mul_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure ℝ} {h : ℝ → E} {f : ℝ → F} {M : ℝ} (hf : MemLp f 2 μ)
    (hh : AEStronglyMeasurable h μ) (hM : 0 ≤ M) (hbd : ∀ᵐ x ∂μ, ‖h x‖ ≤ M * ‖f x‖) :
    ∃ hm : MemLp h 2 μ, ‖hm.toLp h‖ ≤ M * (eLpNorm f 2 μ).toReal := by
  have hm : MemLp h 2 μ := (hf.norm.const_mul M).mono' hh <| hbd.mono fun x hx ↦ by
    simpa only [Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg (f x)))] using hx
  have hle : eLpNorm h 2 μ ≤ eLpNorm (M • fun x ↦ ‖f x‖) 2 μ :=
    eLpNorm_mono_ae hh <| hbd.mono fun x hx ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg (f x)))] using hx
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM,
    eLpNorm_norm f hf.aestronglyMeasurable] at hle
  refine ⟨hm, ?_⟩; rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle
    ).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

private lemma memLp_bound_of_const {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T)
    {h : ℝ → E} {C : ℝ} (hh : AEStronglyMeasurable h (volume.restrict (Ioo (0 : ℝ) T)))
    (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) T), ‖h x‖ ≤ C) :
    ∃ hm : MemLp h 2 (volume.restrict (Ioo (0 : ℝ) T)), ‖hm.toLp h‖ ≤ Real.sqrt T * C := by
  let μ := volume.restrict (Ioo (0 : ℝ) T); have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have h1 := eLpNorm_le_of_ae_bound (p := 2) hh hbd
  rw [show μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal (Real.sqrt T) by simp [μ,
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hT.le, one_div],
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg T)] at h1
  refine ⟨MemLp.of_bound hh C hbd, (Lp.norm_toLp _ _).trans_le <| (ENNReal.toReal_mono
    ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (by positivity))⟩

private lemma integrableOn_wtXX_slice_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {y : ℝ} (hy0 : 0 ≤ y) (hyT : y ≤ T) :
    IntegrableOn (fun s ↦ wtXX (cutoffPotential T q) y s
      (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) (Icc y T) volume := by
  have hwt := integrableOn_wtXX_t (isLocallySummablePotential_cutoffPotential hq) hy0 hyT
  exact (hwt.norm.mul_const ‖IntervalC1.valL n T g‖).mono' (aestronglyMeasurable_opMat_apply
    hwt.aestronglyMeasurable (((IntervalC1.valL n T g).continuous.comp
      continuous_projIcc).aestronglyMeasurable.mono_measure Measure.restrict_le_self))
    (Eventually.of_forall fun _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((IntervalC1.valL n T g).norm_coe_le_norm _) (norm_nonneg _)))

private lemma memLp_qCLM_half_bdry {n : ℕ} {T : ℝ} {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    {a : ℝ} (ha : |a| = (1 / 2 : ℝ))
    (hmap : MapsTo (fun x : ℝ ↦ a * x + T / 2) (Ioo 0 T) (Ioo 0 T)) (v : Vec n) :
    ∃ hm : MemLp (fun x ↦ ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) (a * x + T / 2)) v) 2
        (volume.restrict (Ioo (0 : ℝ) T)),
      ‖hm.toLp _‖ ≤ (1 / 4 : ℝ) * ‖v‖ * ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (eLpNorm (qCLM (cutoffPotential T q)) 2 (volume.restrict (Ioo (0 : ℝ) T))).toReal) := by
  let qc := cutoffPotential T q; let μ := volume.restrict (Ioo (0 : ℝ) T)
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, abs_zero] at ha; norm_num at ha
  have hq_mem : MemLp (qCLM qc) 2 μ := isL2PotentialOn_cutoffPotential hq
  let fCut : ℝ → OpMat n := (Ioo (0 : ℝ) T).indicator (qCLM qc)
  let ν : Measure ℝ := ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ)
  have hmp : MeasurePreserving (fun x : ℝ ↦ a * x + T / 2) volume ν :=
    ((measurePreserving_add_right volume (T / 2)).smul_measure _).comp (by
      simpa only [smul_eq_mul] using (⟨measurable_const_smul a,
        by rw [Measure.map_addHaar_smul volume ha0]; simp [ν]⟩ :
        MeasurePreserving (fun x : ℝ ↦ a • x) volume ν))
  have hfCut_ν : MemLp fCut 2 ν := ((memLp_indicator_iff_restrict
    measurableSet_Ioo.nullMeasurableSet).mpr hq_mem).smul_measure ENNReal.ofReal_ne_top
  have hae : (fCut ∘ fun x : ℝ ↦ a * x + T / 2) =ᵐ[μ] fun x ↦ qCLM qc (a * x + T / 2) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ indicator_of_mem (hmap hx) (qCLM qc)
  have hmem_q : MemLp (fun x ↦ qCLM qc (a * x + T / 2)) 2 μ :=
    ((hfCut_ν.comp_measurePreserving hmp).mono_measure Measure.restrict_le_self).ae_eq hae
  have heLp_q : (eLpNorm (fun x ↦ qCLM qc (a * x + T / 2)) 2 μ).toReal ≤
      (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (eLpNorm (qCLM qc) 2 μ).toReal := by
    have hcomp : eLpNorm (fCut ∘ fun x : ℝ ↦ a * x + T / 2) 2 volume =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) * eLpNorm (qCLM qc) 2 μ := by
      rw [eLpNorm_comp_measurePreserving hfCut_ν.aestronglyMeasurable hmp,
        eLpNorm_smul_measure_of_ne_zero (by simp [ha0])]; dsimp only [fCut]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
        show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by simp, smul_eq_mul, ha,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_mem.eLpNorm_ne_top)
      (by rw [← eLpNorm_congr_ae hae, ← hcomp]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
  obtain ⟨hm, hbd⟩ := memLp_bound_of_mul_norm hmem_q (aestronglyMeasurable_opMat_apply
    (hmem_q.aestronglyMeasurable.const_smul (1 / 4 : ℂ)) aestronglyMeasurable_const)
    (M := (1 / 4 : ℝ) * ‖v‖) (by positivity) (Eventually.of_forall fun x ↦ by
      rw [Pi.smul_apply, smul_apply, norm_smul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
      exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans_eq
        (mul_comm _ _)) (by norm_num)).trans_eq (by ring))
  exact ⟨hm, hbd.trans (mul_le_mul_of_nonneg_left heLp_q (by positivity))⟩

private lemma memLp_wtXX_integral_term {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) :
    ∃ hm : MemLp (fun x ↦ ∫ s in x..T, wtXX (cutoffPotential T q) x s
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s)))
        2 (volume.restrict (Ioo (0 : ℝ) T)),
      ‖hm.toLp _‖ ≤ (eLpNorm (fun x ↦ ∫ s in x..T, ‖wtXX (cutoffPotential T q) x s‖) 2
          (volume.restrict (Ioo (0 : ℝ) T))).toReal * ‖g‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) T); let g₀ := IntervalC1.valL n T g
  obtain ⟨hwtXX_tri, hψ_mem⟩ := wtXX_spacetimeTri_package hT hq
  let F : ℝ → ℝ → Vec n := fun x s ↦ wtXX (cutoffPotential T q) x s (g₀ (Set.projIcc 0 T hT.le s))
  let H : ℝ × ℝ → Vec n := (spacetimeTri T).indicator (Function.uncurry F)
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (aestronglyMeasurable_indicator_iff
      (measurableSet_charTri T)).mpr (aestronglyMeasurable_opMat_apply
      hwtXX_tri.aestronglyMeasurable
      (((g₀.continuous.comp continuous_projIcc).comp continuous_snd).aestronglyMeasurable))
  have hf_meas : AEStronglyMeasurable (fun x ↦ ∫ s in x..T, F x s) μ := by
    refine ((hH_meas.stronglyMeasurable_mk.integral_prod_right'
      (ν := volume)).aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hH_meas.ae_eq_mk)] with x hx hx_ae
    exact (MeasureTheory.integral_congr_ae (hx_ae.mono fun _ h ↦ h.symm)).trans <| by
      dsimp only [H]; rw [indicator_spacetimeTri_slice (f := F) (Ioo_subset_Icc_self hx),
        MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx.2.le]
  obtain ⟨hm, hle⟩ := memLp_bound_of_mul_norm hψ_mem hf_meas (norm_nonneg g₀) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hwt :=
      integrableOn_wtXX_t (isLocallySummablePotential_cutoffPotential hq) hx.1.le hx.2.le
    have h2 := intervalIntegral.integral_mono_on hx.2.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.le).mpr
        (integrableOn_wtXX_slice_apply hT hq g hx.1.le hx.2.le)).norm
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.le).mpr hwt.norm).const_mul ‖g₀‖)
      fun s _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_left
        (g₀.norm_coe_le_norm _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    rw [intervalIntegral.integral_const_mul] at h2
    exact (intervalIntegral.norm_integral_le_integral_norm hx.2.le).trans (h2.trans_eq
      (by rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hx.2.le
        fun _ _ ↦ norm_nonneg _)])))
  exact ⟨hm, hle.trans ((mul_le_mul_of_nonneg_right (IntervalC1.norm_valL_le g)
    ENNReal.toReal_nonneg).trans_eq (mul_comm _ _))⟩

private lemma memLp_and_bound_AC1SecondDeriv {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : IntervalC1 n T,
      ∃ h : MemLp (AC1SecondDeriv hT q g) 2 (volume.restrict (Ioo (0 : ℝ) T)),
        ‖h.toLp (AC1SecondDeriv hT q g)‖ ≤ C * ‖g‖ := by
  let qc := cutoffPotential T q; let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hqc := isLocallySummablePotential_cutoffPotential hq
  have hq2c : MemLp (qCLM qc) 2 μ := isL2PotentialOn_cutoffPotential hq
  have hqInt := integrable_qCLM_cutoffPotential hq
  obtain ⟨B₂₀, hB₂₀⟩ := (isCompact_spacetimeTri T).exists_bound_of_continuousOn
    (continuousOn_wtX hqc T)
  let B₂ : ℝ := max B₂₀ 0; let I₁ : ℝ := ∫ τ in (0 : ℝ)..T, ‖qCLM qc τ‖
  let a₂ : ℝ := (eLpNorm (qCLM qc) 2 μ).toReal; let r₂ : ℝ := (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))
  let b₃s : ℝ := (eLpNorm (fun x ↦ ∫ s in x..T, ‖wtXX qc x s‖) 2 μ).toReal
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
  let I1h : ℝ := Real.sqrt T * ((1 / 2 : ℝ) * I₁)
  let C : ℝ := a₂ + Real.sqrt T * B₂ + 3 * I1h + (1 / 2 : ℝ) * (r₂ * a₂) + b₃s
  refine ⟨C, by positivity, fun g ↦ ?_⟩
  let g₀ := IntervalC1.valL n T g; let g₁ := IntervalC1.derivL n T g
  let gext : ℝ → Vec n := fun s ↦ g₀ (Set.projIcc 0 T hT.le s)
  let g'ext : ℝ → Vec n := fun s ↦ g₁ (Set.projIcc 0 T hT.le s)
  have hg_cont : Continuous gext := g₀.continuous.comp continuous_projIcc
  have hg'_cont : Continuous g'ext := g₁.continuous.comp continuous_projIcc
  let f₁ := fun x ↦ qCLM qc x (gext x); let f₂ := fun x ↦ -wtX qc x x (gext x)
  let f₃ : ℝ → Vec n := fun x ↦ ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM qc τ) (g'ext x)
  let f₆ := fun x ↦ (1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2), qCLM qc σ (g'ext (2 * σ - x))
  let f₇ := fun x ↦ (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2), qCLM qc σ (g'ext (2 * σ + x))
  have hconst : ∀ {f : ℝ → Vec n} {M : ℝ}, 0 ≤ M → ContinuousOn f (Icc 0 T) →
      (∀ x ∈ Ioo 0 T, ‖f x‖ ≤ M) → ∃ hm : MemLp f 2 μ, ‖hm.toLp f‖ ≤ Real.sqrt T * M :=
    fun hM hc hbd ↦ memLp_bound_of_const hT ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) hM ((ae_restrict_mem measurableSet_Ioo).mono hbd)
  obtain ⟨hm₁, hb₁⟩ := memLp_bound_of_mul_norm (h := f₁) hq2c
    (aestronglyMeasurable_opMat_apply hq2c.aestronglyMeasurable
      (hg_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)) (norm_nonneg g₀)
    (Eventually.of_forall fun x ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left (g₀.norm_coe_le_norm _) (norm_nonneg _)).trans_eq
        (mul_comm _ _)))
  have hwt_diag : ContinuousOn (fun x : ℝ ↦ wtX qc x x) (Icc 0 T) :=
    ((continuousOn_wtX hqc T).comp ((continuous_id.prodMk continuous_id).continuousOn
      (s := Icc 0 T)) fun _ hx ↦ ⟨hx.1, le_rfl, hx.2⟩).congr fun _ _ ↦ rfl
  obtain ⟨hm₂, hb₂⟩ := hconst (f := f₂) (mul_nonneg (le_max_right B₂₀ 0) (norm_nonneg g₀))
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hwt_diag.prodMk hg_cont.continuousOn)).neg fun x hx ↦ by
      dsimp only [f₂]; rw [norm_neg]; exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hB₂₀ (x, x) ⟨hx.1.le, le_rfl, hx.2.le⟩).trans (le_max_left B₂₀ 0))
          (g₀.norm_coe_le_norm _) (norm_nonneg _) (le_max_right B₂₀ 0))
  obtain ⟨hm₃, hb₃⟩ := hconst (f := f₃) (M := (1 / 2 : ℝ) * I₁ * ‖g₁‖) (by positivity)
    (by have hp := intervalIntegral.continuousOn_primitive_interval' (b₁ := (0 : ℝ)) (b₂ := T)
          (hqInt.intervalIntegrable (a := 0) (b := T)) left_mem_uIcc
        rw [uIcc_of_le hT.le] at hp; exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((hp.const_smul (1 / 2 : ℂ)).prodMk hg'_cont.continuousOn))
    fun x hx ↦ by
      dsimp only [f₃]; refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hnorm : ‖∫ τ in (0 : ℝ)..x, qCLM qc τ‖ ≤ I₁ :=
        (intervalIntegral.norm_integral_le_integral_norm hx.1.le).trans <| by
          dsimp only [I₁]
          rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hT.le]
          exact setIntegral_mono_set hqInt.norm.integrableOn
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right hx.2.le))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by norm_num))
        (g₁.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  have hbdry : ∀ {a : ℝ}, |a| = (1 / 2 : ℝ) → MapsTo (fun x : ℝ ↦ a * x + T / 2)
      (Ioo 0 T) (Ioo 0 T) → ∃ hm : MemLp (fun x ↦ ((1 / 4 : ℂ) • qCLM qc (a * x + T / 2))
      (gext T)) 2 μ, ‖hm.toLp _‖ ≤ (1 / 4 : ℝ) * ‖g₀‖ * (r₂ * a₂) := fun ha hmap ↦ by
    obtain ⟨hm, hbd⟩ := memLp_qCLM_half_bdry hq ha hmap (gext T); exact ⟨hm, hbd.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g₀.norm_coe_le_norm _)
        (by norm_num)) (by positivity))⟩
  obtain ⟨hm₄₁, hb₄₁⟩ := hbdry (a := -(1 / 2)) (by norm_num)
    fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hm₄₂, hb₄₂⟩ := hbdry (a := 1 / 2) (by norm_num)
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hm₅, hb₅⟩ := memLp_wtXX_integral_term hT hq g
  have h6 := continuousOn_and_norm_qCLM_half_plus hT hq g₁
  have h7 := continuousOn_and_norm_qCLM_half_minus hT hq g₁
  obtain ⟨hm₆, hb₆⟩ := hconst (f := f₆) (M := (1 / 2 : ℝ) * I₁ * ‖g₁‖) (by positivity) h6.1
    fun x hx ↦ h6.2 x (Ioo_subset_Icc_self hx)
  obtain ⟨hm₇, hb₇⟩ := hconst (f := f₇) (M := (1 / 2 : ℝ) * I₁ * ‖g₁‖) (by positivity) h7.1
    fun x hx ↦ h7.2 x (Ioo_subset_Icc_self hx)
  let s1 := hm₁.toLp f₁; let s2 := hm₂.toLp f₂; let s3 := hm₃.toLp f₃; let s41 := hm₄₁.toLp _
  let s42 := hm₄₂.toLp _; let s5 := hm₅.toLp _; let s6 := hm₆.toLp f₆; let s7 := hm₇.toLp f₇
  let S : IntervalL2 n T := s1 + s2 + s3 + (s41 - s42) + s5 + s6 - s7
  have hae : (S : ℝ → Vec n) =ᵐ[μ] AC1SecondDeriv hT q g := by
    filter_upwards [Lp.coeFn_sub (s1 + s2 + s3 + (s41 - s42) + s5 + s6) s7, Lp.coeFn_add
      (s1 + s2 + s3 + (s41 - s42) + s5) s6, Lp.coeFn_add (s1 + s2 + s3 + (s41 - s42)) s5,
      Lp.coeFn_add (s1 + s2 + s3) (s41 - s42), Lp.coeFn_sub s41 s42, Lp.coeFn_add (s1 + s2) s3,
      Lp.coeFn_add s1 s2, MemLp.coeFn_toLp hm₁, MemLp.coeFn_toLp hm₂, MemLp.coeFn_toLp hm₃,
      MemLp.coeFn_toLp hm₄₁, MemLp.coeFn_toLp hm₄₂, MemLp.coeFn_toLp hm₅, MemLp.coeFn_toLp hm₆,
      MemLp.coeFn_toLp hm₇] with x hs hm6 hm5 hm4 h412 hm3 hm12 h1 h2 h3 h41 h42 h5 h6 h7
    dsimp only [S]; rw [hs, Pi.sub_apply, hm6, Pi.add_apply, hm5, Pi.add_apply, hm4, Pi.add_apply,
      h412, Pi.sub_apply, hm3, Pi.add_apply, hm12, Pi.add_apply, h1, h2, h3, h41, h42, h5, h6, h7,
      AC1SecondDeriv_apply]
    simp only [f₁, f₂, f₃, f₆, f₇, show -(1 / 2 : ℝ) * x + T / 2 = (T - x) / 2 by ring,
      show (1 / 2 : ℝ) * x + T / 2 = (T + x) / 2 by ring, qc, g₀, g₁, gext, g'ext, sub_apply,
      smul_apply, smul_sub]; abel
  have hm_ac : MemLp (AC1SecondDeriv hT q g) 2 μ := (Lp.memLp S).ae_eq hae; refine ⟨hm_ac, ?_⟩
  rw [show hm_ac.toLp (AC1SecondDeriv hT q g) = S from Lp.ext <|
    (MemLp.coeFn_toLp hm_ac).mp (hae.mono fun _ h2 h1 ↦ h1.trans h2.symm)]
  have hS : ‖S‖ ≤ ‖s1‖ + ‖s2‖ + ‖s3‖ + (‖s41‖ + ‖s42‖) + ‖s5‖ + ‖s6‖ + ‖s7‖ := by
    linarith [norm_sub_le (s1 + s2 + s3 + (s41 - s42) + s5 + s6) s7,
      norm_add_le (s1 + s2 + s3 + (s41 - s42) + s5) s6,
      norm_add_le (s1 + s2 + s3 + (s41 - s42)) s5, norm_add_le (s1 + s2 + s3) (s41 - s42),
      norm_sub_le s41 s42, norm_add_le (s1 + s2) s3, norm_add_le s1 s2]
  have hM₀ := IntervalC1.norm_valL_le g; have hM₁ := IntervalC1.norm_derivL_le g
  have h1h : ∀ {x : ℝ}, x ≤ Real.sqrt T * ((1 / 2 : ℝ) * I₁ * ‖g₁‖) → x ≤ I1h * ‖g₁‖ :=
    fun h ↦ h.trans_eq (by dsimp only [I1h]; ring)
  have hS2 : ‖S‖ ≤ ‖g₀‖ * a₂ + Real.sqrt T * (B₂ * ‖g₀‖) + I1h * ‖g₁‖ +
      ((1 / 4 : ℝ) * ‖g₀‖ * (r₂ * a₂) + (1 / 4 : ℝ) * ‖g₀‖ * (r₂ * a₂)) + b₃s * ‖g‖ +
      I1h * ‖g₁‖ + I1h * ‖g₁‖ := hS.trans (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add hb₁ hb₂) (h1h hb₃)) (add_le_add hb₄₁ hb₄₂)) hb₅) (h1h hb₆))
        (h1h hb₇))
  refine le_trans hS2 ?_; rw [show C * ‖g‖ = ‖g‖ * a₂ + Real.sqrt T * (B₂ * ‖g‖) + I1h * ‖g‖ +
    ((1 / 4 : ℝ) * ‖g‖ * (r₂ * a₂) + (1 / 4 : ℝ) * ‖g‖ * (r₂ * a₂)) + b₃s * ‖g‖ + I1h * ‖g‖ +
    I1h * ‖g‖ by dsimp only [C]; ring]; gcongr

private lemma intervalC1_ftc_projIcc {n : ℕ} {T : ℝ} (hT : 0 < T) (g : IntervalC1 n T)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalC1.valL n T g (Set.projIcc 0 T hT.le b) -
        IntervalC1.valL n T g (Set.projIcc 0 T hT.le a) =
      ∫ s in a..b, IntervalC1.derivL n T g (Set.projIcc 0 T hT.le s) := by
  rw [Set.projIcc_of_mem hT.le ha, Set.projIcc_of_mem hT.le hb]
  exact IntervalC1.ftc_integral_sub hT.le g ha hb

private lemma hasDerivAt_clm_apply_vec {n : ℕ} {P : ℝ → OpMat n} {v : ℝ → Vec n}
    {P' : OpMat n} {v' : Vec n} {y : ℝ} (hP : HasDerivAt P P' y) (hv : HasDerivAt v v' y) :
    HasDerivAt (fun t ↦ P t (v t)) (P' (v y) + P y v') y := by
  refine (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec n) (F := Vec n)).hasFDerivAt
    (P y, v y)).restrictScalars ℝ |>.comp y (hP.prodMk hv)).hasDerivAt.congr_deriv ?_
  simp [add_comm]

private lemma intervalIntegrable_qCLM_apply_vec {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {a b : ℝ} {v : ℝ → Vec n} (hv : Continuous v) :
    IntervalIntegrable (fun σ ↦ qCLM (cutoffPotential T q) σ (v σ)) volume a b := by
  rcases le_total a b with hab | hba
  · simpa only [one_mul, add_zero] using
      intervalIntegrable_qCLM_affine_vec hq hab one_ne_zero hv (c := 0)
  · simpa only [one_mul, add_zero] using
      (intervalIntegrable_qCLM_affine_vec hq hba one_ne_zero hv (c := 0)).symm

private lemma integral_qCLM_split {n : ℕ} {T : ℝ} {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    {u v₁ v₂ : ℝ → Vec n} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hu : Continuous u)
    (h1 : ∀ σ ∈ Icc a m, u σ = v₁ σ) (h2 : ∀ σ ∈ Icc m b, u σ = v₂ σ) :
    (∫ σ in a..b, qCLM (cutoffPotential T q) σ (u σ)) =
      (∫ σ in a..m, qCLM (cutoffPotential T q) σ (v₁ σ)) +
        ∫ σ in m..b, qCLM (cutoffPotential T q) σ (v₂ σ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_qCLM_apply_vec hq hu (a := a) (b := m))
    (intervalIntegrable_qCLM_apply_vec hq hu (a := m) (b := b))]
  congr 1 <;> refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  · rw [uIcc_of_le ham] at hσ; rw [h1 σ hσ]
  · rw [uIcc_of_le hmb] at hσ; rw [h2 σ hσ]

private lemma ftc_AC1_term1 {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    IntervalIntegrable (fun y ↦ ((1 / 2 : ℂ) • qCLM (cutoffPotential T q) y)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le y)) +
        ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..y, qCLM (cutoffPotential T q) τ)
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le y))) volume 0 x ∧
      ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM (cutoffPotential T q) τ)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le x)) -
        ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..0, qCLM (cutoffPotential T q) τ)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le 0)) =
      ∫ y in (0 : ℝ)..x, ((1 / 2 : ℂ) • qCLM (cutoffPotential T q) y)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le y)) +
        ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..y, qCLM (cutoffPotential T q) τ)
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le y)) := by
  let qc := cutoffPotential T q
  let gext : ℝ → Vec n := fun s ↦ IntervalC1.valL n T g (Set.projIcc 0 T hT.le s)
  let g'ext : ℝ → Vec n := fun s ↦ IntervalC1.derivL n T g (Set.projIcc 0 T hT.le s)
  have hg'_cont : Continuous g'ext := (IntervalC1.derivL n T g).continuous.comp continuous_projIcc
  let P : ℝ → OpMat n := fun y ↦ (1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..y, qCLM qc τ
  have hq_ii : IntervalIntegrable (fun τ ↦ (1 / 2 : ℂ) • qCLM qc τ) volume 0 x :=
    ((integrable_qCLM_cutoffPotential hq).intervalIntegrable (a := 0) (b := x)).smul (1 / 2 : ℂ)
  have hP_eq : P = fun y ↦ ∫ τ in (0 : ℝ)..y, (1 / 2 : ℂ) • qCLM qc τ :=
    funext fun y ↦ (intervalIntegral.integral_smul (1 / 2 : ℂ) (qCLM qc)).symm
  have hP_ac : AbsolutelyContinuousOnInterval P 0 x := by
    rw [hP_eq]; exact hq_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hg_ac : AbsolutelyContinuousOnInterval gext 0 x := (((LipschitzWith.const
      (gext 0)).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := x)).add
    ((hg'_cont.intervalIntegrable 0 x).absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc)).congr fun t ht ↦ by
    rw [uIcc_of_le hx.1] at ht; exact (eq_add_of_sub_eq' (intervalC1_ftc_projIcc hT g
      (left_mem_Icc.mpr hT.le) ⟨ht.1, ht.2.trans hx.2⟩)).symm
  have hprod_ac : AbsolutelyContinuousOnInterval (fun y ↦ P y (gext y)) 0 x :=
    (hP_ac.prodMk hg_ac).comp_of_contDiffAt (φ := fun p : OpMat n × Vec n ↦ p.1 p.2)
      fun _ _ ↦ (isBoundedBilinearMap_apply.contDiff (n := 1)).restrict_scalars ℝ |>.contDiffAt
  have h_ae_deriv : ∀ᵐ y, y ∈ uIoc 0 x → HasDerivAt (fun t ↦ P t (gext t))
      (((1 / 2 : ℂ) • qCLM qc y) (gext y) + P y (g'ext y)) y := by
    rw [hP_eq]; filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hq_ii,
      (ae_iff.mpr (by simp) : ∀ᵐ y : ℝ, y ≠ x)] with y hy hne hmem
    have hy0 := hy (uIoc_subset_uIcc hmem) 0 left_mem_uIcc; rw [uIoc_of_le hx.1] at hmem
    exact hasDerivAt_clm_apply_vec hy0 <| ((intervalIntegral.integral_hasDerivAt_right
      (hg'_cont.intervalIntegrable 0 y) (hg'_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hg'_cont.continuousAt).const_add (gext 0)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hne)) fun z hz ↦
        eq_add_of_sub_eq' (intervalC1_ftc_projIcc hT g (left_mem_Icc.mpr hT.le)
          ⟨hz.1.le, hz.2.le.trans hx.2⟩)
  exact ⟨hprod_ac.intervalIntegrable_of_ae_hasDerivAt h_ae_deriv,
    (hprod_ac.integral_eq_sub_of_ae_hasDerivAt h_ae_deriv).symm⟩

private lemma intervalIntegrable_wtX_slice {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {y a b : ℝ} (hab : a ≤ b)
    (h1 : 0 ≤ y) (h2 : y ≤ a) (h3 : b ≤ T) :
    IntervalIntegrable (fun s ↦ wtX (cutoffPotential T q) y s
      (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) volume a b :=
  (isBoundedBilinearMap_apply.continuous.comp_continuousOn ((((continuousOn_wtX
      (isLocallySummablePotential_cutoffPotential hq) T).comp ((continuous_const.prodMk
      continuous_id).continuousOn (s := Icc a b)) fun _ hs ↦ ⟨h1, h2.trans hs.1,
      hs.2.trans h3⟩).congr fun _ _ ↦ rfl).prodMk ((IntervalC1.valL n T g).continuous.comp
      continuous_projIcc).continuousOn)).intervalIntegrable_of_Icc hab

private lemma integrableOn_wtXX_apply_tri {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {D : Set (ℝ × ℝ)}
    (hD : D ⊆ spacetimeTri T) :
    IntegrableOn (Function.uncurry fun y s ↦ wtXX (cutoffPotential T q) y s
      (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) D volume := by
  let g₀ := IntervalC1.valL n T g; have hD_tri := (wtXX_spacetimeTri_package hT hq).1.mono_set hD
  exact (hD_tri.norm.mul_const ‖g₀‖).mono' (aestronglyMeasurable_opMat_apply
    hD_tri.aestronglyMeasurable (((g₀.continuous.comp continuous_projIcc).comp
      continuous_snd).aestronglyMeasurable.mono_measure Measure.restrict_le_self))
    (Eventually.of_forall fun _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (g₀.norm_coe_le_norm _) (norm_nonneg _)))

private lemma ftc_AC1_term2 {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    IntervalIntegrable (fun y ↦
        -wtX (cutoffPotential T q) y y (IntervalC1.valL n T g (Set.projIcc 0 T hT.le y)) +
          ∫ s in y..T, wtXX (cutoffPotential T q) y s
            (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) volume 0 x ∧
      (∫ s in x..T, wtX (cutoffPotential T q) x s
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) -
        (∫ s in (0 : ℝ)..T, wtX (cutoffPotential T q) 0 s
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) =
      ∫ y in (0 : ℝ)..x,
        (-wtX (cutoffPotential T q) y y (IntervalC1.valL n T g (Set.projIcc 0 T hT.le y)) +
          ∫ s in y..T, wtXX (cutoffPotential T q) y s
            (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s))) := by
  let qc := cutoffPotential T q; have hqc := isLocallySummablePotential_cutoffPotential hq
  let gext : ℝ → Vec n := fun s ↦ IntervalC1.valL n T g (Set.projIcc 0 T hT.le s)
  have hg_cont : Continuous gext := (IntervalC1.valL n T g).continuous.comp continuous_projIcc
  have hfub := fubini_split_tri_rect hx (fun y s ↦ wtXX (cutoffPotential T q) y s
      (IntervalC1.valL n T g (Set.projIcc 0 T hT.le s)))
    (integrableOn_wtXX_apply_tri hT hq g fun _ hp ↦
      ⟨hp.1.le, hp.2.2.1.le, hp.2.2.2.le.trans hx.2⟩)
    (integrableOn_wtXX_apply_tri hT hq g fun _ hp ↦
      ⟨hp.1.1.le, hp.1.2.le.trans hp.2.1.le, hp.2.2.le⟩)
    fun y hy ↦ by
      have hv := integrableOn_wtXX_slice_apply hT hq g hy.1 (hy.2.trans hx.2)
      exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hy.2).mpr
          (hv.mono_set (Icc_subset_Icc_right hx.2)),
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).mpr
          (hv.mono_set (Icc_subset_Icc_left hy.2))⟩
  have hwtX_diag : IntervalIntegrable (fun y ↦ wtX qc y y (gext y)) volume 0 x :=
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn ((((continuousOn_wtX hqc T).comp
      ((continuous_id.prodMk continuous_id).continuousOn (s := Icc 0 x)) fun _ hy ↦
      ⟨hy.1, le_rfl, hy.2.trans hx.2⟩).congr fun _ _ ↦ rfl).prodMk
      hg_cont.continuousOn)).intervalIntegrable_of_Icc hx.1
  have hwt0_0x := intervalIntegrable_wtX_slice hT hq g hx.1 le_rfl le_rfl hx.2
  have hwt0_xT := intervalIntegrable_wtX_slice hT hq g hx.2 le_rfl hx.1 le_rfl
  have hwtX_xT := intervalIntegrable_wtX_slice hT hq g hx.2 hx.1 le_rfl le_rfl
  have hT1_eq : (∫ s in (0 : ℝ)..x, ∫ y in (0 : ℝ)..s, wtXX qc y s (gext s)) =
      (∫ y in (0 : ℝ)..x, wtX qc y y (gext y)) - ∫ s in (0 : ℝ)..x, wtX qc 0 s (gext s) := by
    rw [← intervalIntegral.integral_sub hwtX_diag hwt0_0x]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hx.1] at hs
    rw [intervalIntegral_opMat_apply_const ((intervalIntegrable_iff_integrableOn_Icc_of_le
      hs.1).mpr (integrableOn_wtXX_x hqc hs.1)), ← wtX_sub_zero_left_eq_integral_wtXX hqc
      hs.1 le_rfl, sub_apply]
  have hR1_eq : (∫ s in x..T, ∫ y in (0 : ℝ)..x, wtXX qc y s (gext s)) =
      (∫ s in x..T, wtX qc x s (gext s)) - ∫ s in x..T, wtX qc 0 s (gext s) := by
    rw [← intervalIntegral.integral_sub hwtX_xT hwt0_xT]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hx.2] at hs
    have hxs := (integrableOn_wtXX_x hqc (hx.1.trans hs.1)).mono_set (Icc_subset_Icc_right hs.1)
    rw [intervalIntegral_opMat_apply_const ((intervalIntegrable_iff_integrableOn_Icc_of_le
      hx.1).mpr hxs), ← wtX_sub_zero_left_eq_integral_wtXX hqc hx.1 hs.1, sub_apply]
  have h0_split : (∫ s in (0 : ℝ)..T, wtX qc 0 s (gext s)) =
      (∫ s in (0 : ℝ)..x, wtX qc 0 s (gext s)) + ∫ s in x..T, wtX qc 0 s (gext s) :=
    (intervalIntegral.integral_add_adjacent_intervals hwt0_0x hwt0_xT).symm
  have hdiag_neg : IntervalIntegrable (fun y ↦ -wtX (cutoffPotential T q) y y
      (IntervalC1.valL n T g (Set.projIcc 0 T hT.le y))) volume 0 x := hwtX_diag.neg
  dsimp only [qc, gext] at hwtX_diag hT1_eq hR1_eq h0_split
  refine ⟨hdiag_neg.add hfub.1, ?_⟩
  rw [intervalIntegral.integral_add hdiag_neg hfub.1, hfub.2.2.2, hT1_eq, hR1_eq, h0_split,
    intervalIntegral.integral_neg,
    show ∀ a b c d : Vec n, -a + ((a - b) + (d - c)) = d - (b + c) from fun _ _ _ _ ↦ by abel]

private lemma integrableOn_qCLM_snd_apply {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {D : Set (ℝ × ℝ)} (hD_meas : MeasurableSet D)
    (hD_sub : D ⊆ Ioo 0 T ×ˢ Ioo 0 T) {H : ℝ × ℝ → Vec n} (hH : Continuous H)
    {M : ℝ} (hHM : ∀ p, ‖H p‖ ≤ M) :
    IntegrableOn (fun p : ℝ × ℝ ↦ qCLM (cutoffPotential T q) p.2 (H p)) D volume := by
  let fT : ℝ × ℝ → OpMat n :=
    fun z ↦ (Ioo (0 : ℝ) T).indicator (fun _ ↦ (1 : ℝ)) z.1 • qCLM (cutoffPotential T q) z.2
  have hfT : Integrable fT volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const
      (hs := measure_Ioo_lt_top.ne))).smul_prod (integrable_qCLM_cutoffPotential hq)
  have hqD : IntegrableOn (fun p : ℝ × ℝ ↦ qCLM (cutoffPotential T q) p.2) D volume :=
    (hfT.integrableOn (s := D)).congr_fun
      (fun p hp ↦ by dsimp only [fT]; rw [indicator_of_mem (hD_sub hp).1, one_smul]) hD_meas
  exact (hqD.norm.mul_const (max M 0)).mono' (aestronglyMeasurable_opMat_apply
    hqD.aestronglyMeasurable (hH.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
    (Eventually.of_forall fun p ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hHM p).trans (le_max_left M 0)) (norm_nonneg _)))

private lemma intervalIntegrable_qCLM_quarter_bdry {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) {a x : ℝ} (hx : 0 ≤ x) (ha : a ≠ 0)
    {φ : ℝ → ℝ} (hφ : ∀ y, a * y + T / 2 = φ y) (v : Vec n) :
    IntervalIntegrable (fun y ↦ ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) (φ y)) v) volume 0 x :=
  (show IntervalIntegrable (fun y ↦ qCLM (cutoffPotential T q) (φ y) v) volume 0 x from by
    simpa only [hφ] using intervalIntegrable_qCLM_affine_vec hq hx ha
      (continuous_const (y := v)) (c := T / 2)).smul (1 / 4 : ℂ)

private lemma integral_quarter_qCLM_affine {n : ℕ} {T : ℝ} {q : ℝ → Mat n} (v : Vec n) (x : ℝ) :
    (∫ y in (0 : ℝ)..x, ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T + y) / 2)) v =
      (1 / 2 : ℂ) • ∫ σ in (T / 2)..((T + x) / 2), qCLM (cutoffPotential T q) σ v) ∧
    (∫ y in (0 : ℝ)..x, ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T - y) / 2)) v =
      (1 / 2 : ℂ) • ∫ σ in ((T - x) / 2)..(T / 2), qCLM (cutoffPotential T q) σ v) := by
  have hc : (1 / 4 : ℂ) * algebraMap ℝ ℂ 2 = 1 / 2 := (by norm_num); refine ⟨?_, ?_⟩
  · rw [show (fun y ↦ ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T + y) / 2)) v) =
        fun y ↦ (1 / 4 : ℂ) • qCLM (cutoffPotential T q) (y / 2 + T / 2) v by
        ext y; simp only [smul_apply, show y / 2 + T / 2 = (T + y) / 2 by ring],
      intervalIntegral.integral_smul, intervalIntegral.integral_comp_div_add (f := fun σ ↦
        qCLM (cutoffPotential T q) σ v) (a := 0) (b := x) two_ne_zero (T / 2), zero_div,
      zero_add, show x / 2 + T / 2 = (T + x) / 2 by ring, ← algebraMap_smul ℂ (2 : ℝ),
      smul_smul, hc]
  · rw [show (fun y ↦ ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T - y) / 2)) v) =
        fun y ↦ (1 / 4 : ℂ) • qCLM (cutoffPotential T q) (T / 2 - y / 2) v by
        ext y; simp only [smul_apply, show T / 2 - y / 2 = (T - y) / 2 by ring],
      intervalIntegral.integral_smul, intervalIntegral.integral_comp_sub_div (f := fun σ ↦
        qCLM (cutoffPotential T q) σ v) (a := 0) (b := x) two_ne_zero (T / 2), zero_div,
      sub_zero, show T / 2 - x / 2 = (T - x) / 2 by ring, ← algebraMap_smul ℂ (2 : ℝ),
      smul_smul, hc]

private lemma ftc_AC1_term3 {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    IntervalIntegrable (fun y ↦ ((1 / 2 : ℂ) • qCLM (cutoffPotential T q) y)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le y)) -
        ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T + y) / 2))
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le T)) +
        (1 / 2 : ℂ) • ∫ σ in y..((T + y) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le (2 * σ - y)))) volume 0 x ∧
      -((1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le (2 * σ - x)))) -
        (-((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T + 0) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le (2 * σ - 0))))) =
      ∫ y in (0 : ℝ)..x, ((1 / 2 : ℂ) • qCLM (cutoffPotential T q) y)
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le y)) -
        ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T + y) / 2))
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le T)) +
        (1 / 2 : ℂ) • ∫ σ in y..((T + y) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le (2 * σ - y))) := by
  let qc := cutoffPotential T q; let g₀ := IntervalC1.valL n T g
  let g₁ := IntervalC1.derivL n T g; let gext := fun s ↦ g₀ (Set.projIcc 0 T hT.le s)
  let g'ext := fun s ↦ g₁ (Set.projIcc 0 T hT.le s)
  have hg_cont : Continuous gext := g₀.continuous.comp continuous_projIcc
  have hg'_cont : Continuous g'ext := g₁.continuous.comp continuous_projIcc
  have hD : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ p.1 < p.2 ∧ p.2 < (T + p.1) / 2} :=
    measurableSet_Ioo_region continuous_id ((continuous_const.add continuous_id).div_const 2)
  have hfub := fubini_intervalIntegral_region hx.1 (by linarith [hx.1, hT] : 0 ≤ (T + x) / 2)
    (c := fun y ↦ y) (d := fun y ↦ (T + y) / 2) (e := fun σ ↦ max 0 (2 * σ - T))
    (f := fun σ ↦ min x σ) (fun _ hy ↦ by linarith [hy.2, hx.2])
    (fun _ hσ ↦ max_le (le_min hx.1 hσ.1.le) (le_min (by linarith [hσ.2])
      (by linarith [hσ.2, hx.2]))) hD
    (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.1.trans hp.2.2.1, hp.2.2.2.trans_le (by linarith [hp.2.1])⟩⟩)
    (fun _ hy _ ↦ ⟨fun hp ↦ ⟨hp.2.2.1, hp.2.2.2⟩, fun hσ ↦ ⟨hy.1, hy.2, hσ.1, hσ.2⟩⟩)
    (fun _ _ _ ↦ ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨max_lt h1 (by linarith), lt_min h2 h3⟩, fun ⟨h1, h2⟩ ↦
      ⟨(max_lt_iff.mp h1).1, (lt_min_iff.mp h2).1, (lt_min_iff.mp h2).2,
        by linarith [(max_lt_iff.mp h1).2]⟩⟩)
    (integrableOn_qCLM_snd_apply hq hD (fun _ hp ↦ ⟨⟨hp.1, hp.2.1.trans_le hx.2⟩,
      ⟨hp.1.trans hp.2.2.1, hp.2.2.2.trans_le (by linarith [hp.2.1, hx.2])⟩⟩)
      (H := fun p : ℝ × ℝ ↦ g'ext (2 * p.2 - p.1)) (hg'_cont.comp (by fun_prop))
      (fun _ ↦ g₁.norm_coe_le_norm _))
  have h_inner : ∀ σ ∈ Icc 0 ((T + x) / 2),
      (∫ y in (max 0 (2 * σ - T))..(min x σ), qCLM qc σ (g'ext (2 * σ - y))) =
      qCLM qc σ (gext (min (2 * σ) T) - gext (max (2 * σ - x) σ)) := fun σ hσ ↦ by
    have hi : Continuous fun y ↦ g'ext (2 * σ - y) := hg'_cont.comp (by fun_prop)
    rw [(qCLM qc σ).intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]; congr 1
    have hcov := intervalIntegral.integral_comp_sub_left g'ext (2 * σ)
      (a := max 0 (2 * σ - T)) (b := min x σ)
    rw [show 2 * σ - max 0 (2 * σ - T) = min (2 * σ) T by
        simp only [max_def, min_def]; split_ifs <;> linarith,
      show 2 * σ - min x σ = max (2 * σ - x) σ by
        simp only [min_def, max_def]; split_ifs <;> linarith] at hcov
    exact hcov.trans (intervalC1_ftc_projIcc hT g
      ⟨le_max_of_le_right hσ.1, max_le (by linarith [hσ.2]) (by linarith [hσ.2, hx.2])⟩
      ⟨le_min (by linarith [hσ.1]) hT.le, min_le_right _ _⟩).symm
  have h1 : IntervalIntegrable (fun y ↦ ((1 / 2 : ℂ) • qCLM qc y) (gext y)) volume 0 x :=
    (intervalIntegrable_qCLM_apply_vec hq hg_cont).smul (1 / 2 : ℂ)
  have h2 : IntervalIntegrable (fun y ↦ ((1 / 4 : ℂ) • qCLM qc ((T + y) / 2)) (gext T))
      volume 0 x := intervalIntegrable_qCLM_quarter_bdry hq hx.1 (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (fun y ↦ show (1 / 2 : ℝ) * y + T / 2 = (T + y) / 2 by ring) (gext T)
  have h3 : IntervalIntegrable (fun y ↦ (1 / 2 : ℂ) • ∫ σ in y..((T + y) / 2),
      qCLM qc σ (g'ext (2 * σ - y))) volume 0 x := hfub.1.smul (1 / 2 : ℂ)
  have hc1 : Continuous fun σ ↦ gext (min (2 * σ) T) := hg_cont.comp (by fun_prop)
  have hc2 : Continuous fun σ ↦ gext (max (2 * σ - x) σ) := hg_cont.comp (by fun_prop)
  have h_double : (1 / 2 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ σ in y..((T + y) / 2),
        qCLM qc σ (g'ext (2 * σ - y))) =
      (1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..(T / 2), qCLM qc σ (gext (2 * σ))) +
      (1 / 2 : ℂ) • (∫ σ in (T / 2)..((T + x) / 2), qCLM qc σ (gext T)) -
      (1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..x, qCLM qc σ (gext σ)) -
      (1 / 2 : ℂ) • (∫ σ in x..((T + x) / 2), qCLM qc σ (gext (2 * σ - x))) := by
    rw [hfub.2.2, show (∫ σ in (0 : ℝ)..((T + x) / 2),
          ∫ y in (max 0 (2 * σ - T))..(min x σ), qCLM qc σ (g'ext (2 * σ - y))) =
        (∫ σ in (0 : ℝ)..((T + x) / 2), qCLM qc σ (gext (min (2 * σ) T))) -
          ∫ σ in (0 : ℝ)..((T + x) / 2), qCLM qc σ (gext (max (2 * σ - x) σ)) from by
        rw [← intervalIntegral.integral_sub (intervalIntegrable_qCLM_apply_vec hq hc1)
          (intervalIntegrable_qCLM_apply_vec hq hc2)]
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le (by linarith [hx.1, hT])] at hσ; rw [h_inner σ hσ, map_sub],
      integral_qCLM_split hq (a := 0) (m := T / 2) (b := (T + x) / 2) (by positivity)
        (by linarith [hx.1]) hc1 (fun _ hσ ↦ by rw [min_eq_left (by linarith [hσ.2])])
        (fun _ hσ ↦ by rw [min_eq_right (by linarith [hσ.1])]),
      integral_qCLM_split hq (a := 0) (m := x) (b := (T + x) / 2) hx.1 (by linarith [hx.2]) hc2
        (fun _ hσ ↦ by rw [max_eq_right (by linarith [hσ.2])])
        (fun _ hσ ↦ by rw [max_eq_left (by linarith [hσ.1])])]
    simp only [smul_add, smul_sub]; abel
  refine ⟨(h1.sub h2).add h3, ?_⟩
  change -((1 / 2 : ℂ) • ∫ σ in x..((T + x) / 2), qCLM qc σ (gext (2 * σ - x))) -
      (-((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T + 0) / 2), qCLM qc σ (gext (2 * σ - 0)))) =
    ∫ y in (0 : ℝ)..x, ((1 / 2 : ℂ) • qCLM qc y) (gext y) - ((1 / 4 : ℂ) • qCLM qc ((T + y) / 2))
      (gext T) + (1 / 2 : ℂ) • ∫ σ in y..((T + y) / 2), qCLM qc σ (g'ext (2 * σ - y))
  have hq_aff : (∫ y in (0 : ℝ)..x, ((1 / 4 : ℂ) • qCLM qc ((T + y) / 2)) (gext T)) =
      (1 / 2 : ℂ) • ∫ σ in (T / 2)..((T + x) / 2), qCLM qc σ (gext T) :=
    (integral_quarter_qCLM_affine (gext T) x).1
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_smul, show (∫ y in (0 : ℝ)..x, ((1 / 2 : ℂ) • qCLM qc y) (gext y)) =
      (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..x, qCLM qc σ (gext σ) by
      simp only [smul_apply, intervalIntegral.integral_smul],
    hq_aff, h_double, show ((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T + 0) / 2), qCLM qc σ (gext
      (2 * σ - 0))) = (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..(T / 2), qCLM qc σ (gext (2 * σ)) by simp,
    show ∀ A B C D : Vec n, (A - B) + (C + B - A - D) = -D - (-C) from fun _ _ _ _ ↦ by abel]

private lemma ftc_AC1_term4 {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    IntervalIntegrable (fun y ↦ ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T - y) / 2))
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le T)) -
        (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - y) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le (2 * σ + y)))) volume 0 x ∧
      -((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le (2 * σ + x)))) -
        (-((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - 0) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le (2 * σ + 0))))) =
      ∫ y in (0 : ℝ)..x, ((1 / 4 : ℂ) • qCLM (cutoffPotential T q) ((T - y) / 2))
          (IntervalC1.valL n T g (Set.projIcc 0 T hT.le T)) -
        (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - y) / 2), qCLM (cutoffPotential T q) σ
          (IntervalC1.derivL n T g (Set.projIcc 0 T hT.le (2 * σ + y))) := by
  let qc := cutoffPotential T q; let g₀ := IntervalC1.valL n T g
  let g₁ := IntervalC1.derivL n T g; let gext := fun s ↦ g₀ (Set.projIcc 0 T hT.le s)
  let g'ext := fun s ↦ g₁ (Set.projIcc 0 T hT.le s)
  have hg_cont : Continuous gext := g₀.continuous.comp continuous_projIcc
  have hg'_cont : Continuous g'ext := g₁.continuous.comp continuous_projIcc
  have hD : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < (T - p.1) / 2} :=
    measurableSet_Ioo_region continuous_const ((continuous_const.sub continuous_id).div_const 2)
  have hfub := fubini_intervalIntegral_region hx.1 (by linarith [hT] : 0 ≤ T / 2)
    (c := fun _ ↦ 0) (d := fun y ↦ (T - y) / 2) (e := fun _ ↦ 0) (f := fun σ ↦ min x (T - 2 * σ))
    (fun _ hy ↦ by linarith [hy.2, hx.2]) (fun _ hσ ↦ le_min hx.1 (by linarith [hσ.2])) hD
    (fun _ hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.trans_le (by linarith [hp.1])⟩⟩)
    (fun _ hy _ ↦ ⟨fun hp ↦ ⟨hp.2.2.1, hp.2.2.2⟩, fun hσ ↦ ⟨hy.1, hy.2, hσ.1, hσ.2⟩⟩)
    (fun _ hσ _ ↦ ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨h1, lt_min h2 (by linarith)⟩, fun ⟨h1, h2⟩ ↦
      ⟨h1, (lt_min_iff.mp h2).1, hσ.1, by linarith [(lt_min_iff.mp h2).2]⟩⟩)
    (integrableOn_qCLM_snd_apply hq hD (fun _ hp ↦ ⟨⟨hp.1, hp.2.1.trans_le hx.2⟩,
      ⟨hp.2.2.1, hp.2.2.2.trans_le (by linarith [hp.1, hT])⟩⟩) (H := fun p : ℝ × ℝ ↦
      g'ext (2 * p.2 + p.1)) (hg'_cont.comp (by fun_prop)) (fun _ ↦ g₁.norm_coe_le_norm _))
  have h_inner : ∀ σ ∈ Icc 0 (T / 2), (∫ y in (0 : ℝ)..(min x (T - 2 * σ)),
      qCLM qc σ (g'ext (2 * σ + y))) = qCLM qc σ (gext (min (2 * σ + x) T) - gext (2 * σ)) :=
    fun σ hσ ↦ by
      have hi : Continuous fun y ↦ g'ext (2 * σ + y) := hg'_cont.comp (by fun_prop)
      rw [(qCLM qc σ).intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]; congr 1
      have hcov := intervalIntegral.integral_comp_add_left g'ext (2 * σ)
        (a := 0) (b := min x (T - 2 * σ))
      rw [add_zero, show 2 * σ + min x (T - 2 * σ) = min (2 * σ + x) T by
        simp only [min_def]; split_ifs <;> linarith] at hcov
      exact hcov.trans (intervalC1_ftc_projIcc hT g ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        ⟨le_min (by linarith [hσ.1, hx.1]) hT.le, min_le_right _ _⟩).symm
  have h1 : IntervalIntegrable (fun y ↦ ((1 / 4 : ℂ) • qCLM qc ((T - y) / 2)) (gext T))
      volume 0 x := intervalIntegrable_qCLM_quarter_bdry hq hx.1 (by norm_num : -(1 / 2 : ℝ) ≠ 0)
    (fun y ↦ show -(1 / 2 : ℝ) * y + T / 2 = (T - y) / 2 by ring) (gext T)
  have h2 : IntervalIntegrable (fun y ↦ (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - y) / 2),
      qCLM qc σ (g'ext (2 * σ + y))) volume 0 x := hfub.1.smul (1 / 2 : ℂ)
  have hc1 : Continuous fun σ ↦ gext (min (2 * σ + x) T) := hg_cont.comp (by fun_prop)
  have hc2 : Continuous fun σ ↦ gext (2 * σ) := hg_cont.comp (by fun_prop)
  have h_double : (1 / 2 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ σ in (0 : ℝ)..((T - y) / 2), qCLM qc σ
        (g'ext (2 * σ + y))) = (1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..((T - x) / 2), qCLM qc σ
        (gext (2 * σ + x))) + (1 / 2 : ℂ) • (∫ σ in ((T - x) / 2)..(T / 2), qCLM qc σ (gext T)) -
      (1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..(T / 2), qCLM qc σ (gext (2 * σ))) := by
    rw [hfub.2.2, show (∫ σ in (0 : ℝ)..(T / 2), ∫ y in (0 : ℝ)..(min x (T - 2 * σ)), qCLM qc σ
          (g'ext (2 * σ + y))) = (∫ σ in (0 : ℝ)..(T / 2), qCLM qc σ (gext (min (2 * σ + x) T))) -
          ∫ σ in (0 : ℝ)..(T / 2), qCLM qc σ (gext (2 * σ)) from by
        rw [← intervalIntegral.integral_sub (intervalIntegrable_qCLM_apply_vec hq hc1)
          (intervalIntegrable_qCLM_apply_vec hq hc2)]
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le (by linarith [hT])] at hσ; rw [h_inner σ hσ, map_sub],
      integral_qCLM_split hq (a := 0) (m := (T - x) / 2) (b := T / 2) (by linarith [hx.2])
        (by linarith [hx.1]) hc1 (fun _ hσ ↦ by rw [min_eq_left (by linarith [hσ.2])])
        (fun _ hσ ↦ by rw [min_eq_right (by linarith [hσ.1])])]
    simp only [smul_add, smul_sub]; abel
  refine ⟨h1.sub h2, ?_⟩
  change -((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - x) / 2), qCLM qc σ (gext (2 * σ + x))) -
      (-((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - 0) / 2), qCLM qc σ (gext (2 * σ + 0)))) =
    ∫ y in (0 : ℝ)..x, ((1 / 4 : ℂ) • qCLM qc ((T - y) / 2)) (gext T) -
      (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - y) / 2), qCLM qc σ (g'ext (2 * σ + y))
  have hq_aff : (∫ y in (0 : ℝ)..x, ((1 / 4 : ℂ) • qCLM qc ((T - y) / 2)) (gext T)) =
      (1 / 2 : ℂ) • ∫ σ in ((T - x) / 2)..(T / 2), qCLM qc σ (gext T) :=
    (integral_quarter_qCLM_affine (gext T) x).2
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_smul, hq_aff, h_double,
    show ((1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((T - 0) / 2), qCLM qc σ (gext (2 * σ + 0))) =
      (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..(T / 2), qCLM qc σ (gext (2 * σ)) by simp,
    show ∀ B C D : Vec n, B - (D + B - C) = -D - (-C) from fun _ _ _ ↦ by abel]

theorem AContDeriv_of_C_sub_zero_eq_integral_AC1SecondDeriv {n : ℕ} {T : ℝ} (hT : 0 < T)
    {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    AContDeriv_of_C hT q (IntervalC1.valL n T g) x -
        AContDeriv_of_C hT q (IntervalC1.valL n T g) 0 =
      ∫ y in (0 : ℝ)..x, AC1SecondDeriv hT q g y := by
  let t1 := ftc_AC1_term1 hT hq g hx; let t2 := ftc_AC1_term2 hT hq g hx
  let t3 := ftc_AC1_term3 hT hq g hx; let t4 := ftc_AC1_term4 hT hq g hx
  rw [AContDeriv_of_C_apply, AContDeriv_of_C_apply, show ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Vec n,
      (a1 + a2 - a3 - a4) - (b1 + b2 - b3 - b4) = ((a1 - b1) + (a2 - b2)) + (-a3 - (-b3)) +
      (-a4 - (-b4)) from fun _ _ _ _ _ _ _ _ ↦ by abel, t1.2, t2.2, t3.2, t4.2,
    ← intervalIntegral.integral_add t1.1 t2.1, ← intervalIntegral.integral_add
      (t1.1.add t2.1) t3.1, ← intervalIntegral.integral_add ((t1.1.add t2.1).add t3.1) t4.1]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [AC1SecondDeriv_apply]; simp only [sub_apply, smul_apply, smul_sub]
  conv_rhs => rw [← (fun v : Vec n ↦ by rw [← add_smul]; norm_num : ∀ v : Vec n,
    (1 / 2 : ℂ) • v + (1 / 2 : ℂ) • v = v) (qCLM (cutoffPotential T q) y (IntervalC1.valL n T g
    (Set.projIcc 0 T hT.le y)))]
  abel

private def AC1ToH2Fun {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) : IntervalH2 n T :=
  let v := AContToC1L hT hq (IntervalC1.valL n T g)
  let hmem := (memLp_and_bound_AC1SecondDeriv hT hq).choose_spec.2 g
  IntervalH2.ofContinuousFTC_projIcc hT.le (IntervalC1.valL n T v) (IntervalC1.derivL n T v)
    (hmem.choose.toLp (AC1SecondDeriv hT q g)) (fun _ hx ↦ IntervalC1.ftc_integral v hx)
    fun x hx ↦ by
      rw [derivL_AContToC1L, derivL_AContToC1L,
        AContDeriv_of_C_sub_zero_eq_integral_AC1SecondDeriv hT hq g hx]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (MemLp.coeFn_toLp hmem.choose),
        (ae_iff.mpr (by simp) : ∀ᵐ s : ℝ, s ≠ T)] with s hs hne hmem_s
      rw [uIoc_of_le hx.1] at hmem_s
      exact (hs ⟨hmem_s.1, lt_of_le_of_ne (hmem_s.2.trans hx.2) hne⟩).symm

private lemma AC1ToH2Fun_valL {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) : IntervalH2.valL n T (AC1ToH2Fun hT hq g) =
      AL2 hT hq (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (IntervalC1.valL n T g)) := by
  dsimp only [AC1ToH2Fun]; rw [IntervalH2.valL_ofContinuousFTC_projIcc,
    continuousMapIccToLpL_valL_AContToC1L]

private lemma AC1ToH2Fun_bound {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : IntervalC1 n T, ‖AC1ToH2Fun hT hq g‖ ≤ K * ‖g‖ := by
  let C₂ := (memLp_and_bound_AC1SecondDeriv hT hq).choose
  let hC₂ := (memLp_and_bound_AC1SecondDeriv hT hq).choose_spec
  let V := (IntervalC1.valL n T).comp (AContToC1L hT hq)
  let D := (IntervalC1.derivL n T).comp (AContToC1L hT hq)
  refine ⟨Real.sqrt T * ‖V‖ + Real.sqrt T * ‖D‖ + C₂, by have := hC₂.1; positivity, fun g ↦ ?_⟩
  have h_lp : ∀ L : C(Icc 0 T, Vec n) →L[ℂ] C(Icc 0 T, Vec n),
      ‖MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (L (IntervalC1.valL n T g))‖ ≤
        Real.sqrt T * ‖L‖ * ‖g‖ := fun L ↦
    ((MeasureTheory.norm_continuousMapIccToLpL_apply_le (𝕜 := ℂ) hT.le _).trans_eq
      (by simp)).trans (((mul_le_mul_of_nonneg_left (L.le_opNorm _) (Real.sqrt_nonneg _)
        ).trans_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_left
          (IntervalC1.norm_valL_le g) (by positivity)))
  have h0 : ‖IntervalH2.valL n T (AC1ToH2Fun hT hq g)‖ ≤ Real.sqrt T * ‖V‖ * ‖g‖ := by
    dsimp only [AC1ToH2Fun]; rw [IntervalH2.valL_ofContinuousFTC_projIcc]; exact h_lp V
  have h1 : ‖IntervalH2.derivL n T (AC1ToH2Fun hT hq g)‖ ≤ Real.sqrt T * ‖D‖ * ‖g‖ := by
    dsimp only [AC1ToH2Fun]; rw [IntervalH2.derivL_ofContinuousFTC_projIcc]; exact h_lp D
  have h2 : ‖IntervalH2.secondDerivL n T (AC1ToH2Fun hT hq g)‖ ≤ C₂ * ‖g‖ := by
    dsimp only [AC1ToH2Fun]; rw [IntervalH2.secondDerivL_ofContinuousFTC_projIcc]
    exact (hC₂.2 g).choose_spec
  let A := Real.sqrt T * ‖V‖ * ‖g‖; let B := Real.sqrt T * ‖D‖ * ‖g‖; let C := C₂ * ‖g‖
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := mul_nonneg hC₂.1 (norm_nonneg g)
  refine le_of_sq_le_sq ?_ (mul_nonneg (by have := hC₂.1; positivity) (norm_nonneg g))
  rw [IntervalH2.norm_sq_eq, show (Real.sqrt T * ‖V‖ + Real.sqrt T * ‖D‖ + C₂) * ‖g‖ =
    A + B + C by dsimp only [A, B, C]; ring]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h0 2, pow_le_pow_left₀ (norm_nonneg _) h1 2,
    pow_le_pow_left₀ (norm_nonneg _) h2 2, mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hB hC,
    show (A + B + C) ^ 2 = A ^ 2 + B ^ 2 + C ^ 2 + 2 * (A * B + A * C + B * C) by ring]

/-- Step 3 smoothing operator
$A^T : C^1([0,T]; \mathbb{C}^n) \to \mathcal{H}^2([0,T]; \mathbb{C}^n)$. -/
def AC1ToH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalC1 n T →L[ℂ] IntervalH2 n T :=
  LinearMap.mkContinuous
    { toFun := AC1ToH2Fun hT hq
      map_add' := fun _ _ ↦ IntervalH2.ext <| by simp only [map_add, AC1ToH2Fun_valL]
      map_smul' := fun _ _ ↦ IntervalH2.ext <| by
        simp only [map_smul, AC1ToH2Fun_valL, RingHom.id_apply] }
    (AC1ToH2Fun_bound hT hq).choose (AC1ToH2Fun_bound hT hq).choose_spec.2

private lemma AC1ToH2L_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) :
    AC1ToH2L hT hq g = AC1ToH2Fun hT hq g := by
  dsimp only [AC1ToH2L]; rw [LinearMap.mkContinuous_apply]; rfl

@[simp, grind =]
theorem valL_AC1ToH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (g : IntervalC1 n T) :
    IntervalH2.valL n T (AC1ToH2L hT hq g) =
      AL2 hT hq (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (IntervalC1.valL n T g)) := by
  rw [AC1ToH2L_apply, AC1ToH2Fun_valL]

@[simp, grind =]
theorem evalContL_AC1ToH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (g : IntervalC1 n T) :
    IntervalH2.evalContL n hT (AC1ToH2L hT hq g) = AL2ToContL hT hq
      (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (IntervalC1.valL n T g)) :=
  continuousMapIccToLpL_injective hT <| by
    rw [IntervalH2.continuousMapIccToLpL_evalContL hT, valL_AC1ToH2L,
      continuousMapIccToLpL_AL2ToContL]

@[simp, grind =]
theorem derivContL_AC1ToH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) :
    IntervalH2.derivContL n hT (AC1ToH2L hT hq g) =
      IntervalC1.derivL n T (AContToC1L hT hq (IntervalC1.valL n T g)) :=
  continuousMapIccToLpL_injective hT <| by
    rw [IntervalH2.continuousMapIccToLpL_derivContL hT, AC1ToH2L_apply]
    dsimp only [AC1ToH2Fun]; rw [IntervalH2.derivL_ofContinuousFTC_projIcc]

theorem secondDerivL_AC1ToH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (g : IntervalC1 n T) :
    (IntervalH2.secondDerivL n T (AC1ToH2L hT hq g) : ℝ → Vec n) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)] AC1SecondDeriv hT q g := by
  rw [AC1ToH2L_apply]; dsimp only [AC1ToH2Fun]
  rw [IntervalH2.secondDerivL_ofContinuousFTC_projIcc]; exact MemLp.coeFn_toLp _

/-! ### 2. Sobolev Operator $A^T$, Inversion of $I + A^T$, and Theorem 3 -/

/-- The bounded integral operator $A^T : \mathcal{H}^2([0,T]; \mathbb{C}^n) \to
\mathcal{H}^2([0,T]; \mathbb{C}^n)$. -/
def AH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalH2 n T →L[ℂ] IntervalH2 n T := (AC1ToH2L hT hq).comp (IntervalH2.toIntervalC1L n hT)

theorem AH2L_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    AH2L hT hq = (AC1ToH2L hT hq).comp (IntervalH2.toIntervalC1L n hT) := by rfl

@[simp, grind =]
theorem valL_AH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (u : IntervalH2 n T) :
    IntervalH2.valL n T (AH2L hT hq u) = AL2 hT hq (IntervalH2.valL n T u) := by
  rw [AH2L_def, ContinuousLinearMap.comp_apply, valL_AC1ToH2L, IntervalH2.valL_toIntervalC1L,
    IntervalH2.continuousMapIccToLpL_evalContL]

@[simp, grind =]
theorem evalContL_AH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (u : IntervalH2 n T) :
    IntervalH2.evalContL n hT (AH2L hT hq u) = AL2ToContL hT hq (IntervalH2.valL n T u) :=
  continuousMapIccToLpL_injective hT <| by
    rw [IntervalH2.continuousMapIccToLpL_evalContL, valL_AH2L, continuousMapIccToLpL_AL2ToContL]

theorem evalContL_AH2L_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (u : IntervalH2 n T) (x : Icc 0 T) :
    IntervalH2.evalContL n hT (AH2L hT hq u) x =
      ∫ s in (x : ℝ)..T, wOp (cutoffPotential T q) x.1 s
        (IntervalH2.evalContL n hT u (Set.projIcc 0 T hT.le s)) := by
  rw [evalContL_AH2L, ← IntervalH2.continuousMapIccToLpL_evalContL hT u,
    ← ACont_of_C_eq_AL2ToContL hT hq, ACont_of_C_apply]

theorem derivContL_AH2L_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (u : IntervalH2 n T) (x : Icc 0 T) :
    IntervalH2.derivContL n hT (AH2L hT hq u) x =
      AContDeriv_of_C hT q (IntervalH2.evalContL n hT u) x.1 := by
  rw [AH2L_def, ContinuousLinearMap.comp_apply, derivContL_AC1ToH2L,
    IntervalH2.valL_toIntervalC1L, derivL_AContToC1L]

theorem secondDerivL_AH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (u : IntervalH2 n T) :
    (IntervalH2.secondDerivL n T (AH2L hT hq u) : ℝ → Vec n) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)]
      AC1SecondDeriv hT q (IntervalH2.toIntervalC1L n hT u) :=
  secondDerivL_AC1ToH2L hT hq (IntervalH2.toIntervalC1L n hT u)

/-- Three-fold smoothing operator $(A^T_{\mathcal{L}})^3 : L^2((0,T); \mathbb{C}^n) \to
\mathcal{H}^2([0,T]; \mathbb{C}^n)$ obtained by composing Steps 1, 2, and 3. -/
def A3L2ToH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalL2 n T →L[ℂ] IntervalH2 n T :=
  (AC1ToH2L hT hq).comp ((AContToC1L hT hq).comp (AL2ToContL hT hq))

theorem A3L2ToH2L_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    A3L2ToH2L hT hq = (AC1ToH2L hT hq).comp ((AContToC1L hT hq).comp (AL2ToContL hT hq)) := by rfl

@[simp, grind =]
theorem valL_A3L2ToH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (f : IntervalL2 n T) :
    IntervalH2.valL n T (A3L2ToH2L hT hq f) = (AL2 hT hq ^ 3) f := by
  rw [A3L2ToH2L_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    valL_AC1ToH2L, valL_AContToC1L, continuousMapIccToLpL_AL2ToContL,
    continuousMapIccToLpL_AL2ToContL, pow_three]; rfl

/-- Explicit bounded inverse $(I + A^T)^{-1} = I - A^T + (A^T)^2 -
(A^T_{\mathcal{L}})^3 (I + A^T_{\mathcal{L}})^{-1} J_{\mathcal{H}^2}$ on
$\mathcal{H}^2([0,T]; \mathbb{C}^n)$ matching `\eqref{Neumann series}`. -/
def invOneAddAH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalH2 n T →L[ℂ] IntervalH2 n T :=
  1 - AH2L hT hq + AH2L hT hq ^ 2 - (A3L2ToH2L hT hq).comp
    (((oneAddAL2CLE hT hq).symm : IntervalL2 n T →L[ℂ] IntervalL2 n T).comp (IntervalH2.valL n T))

theorem invOneAddAH2L_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    invOneAddAH2L hT hq = 1 - AH2L hT hq + AH2L hT hq ^ 2 - (A3L2ToH2L hT hq).comp
      (((oneAddAL2CLE hT hq).symm : IntervalL2 n T →L[ℂ] IntervalL2 n T).comp
        (IntervalH2.valL n T)) := by rfl

@[simp, grind =]
theorem valL_invOneAddAH2L {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (u : IntervalH2 n T) :
    IntervalH2.valL n T (invOneAddAH2L hT hq u) =
      (oneAddAL2CLE hT hq).symm (IntervalH2.valL n T u) := by
  rw [invOneAddAH2L_def]
  simp only [sub_apply, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub,
    map_add, sq, mul_apply_eq_comp, valL_AH2L, valL_A3L2ToH2L]
  have htrunc := inv_one_add_volterraUpperL2L_eq_sub_add_sub
    (kernelASq T q) hT.le (continuousOn_kernelASq T hq)
  rw [← AL2_def hT hq] at htrunc
  have hL := DFunLike.congr_fun htrunc.symm (IntervalH2.valL n T u)
  simp only [sub_apply, add_apply, one_apply_eq_self, mul_apply_eq_comp, sq, pow_three] at hL ⊢
  rw [← coe_oneAddAL2CLE_symm hT hq] at hL; exact hL

/-- Continuous linear automorphism $I + A^T$ on $\mathcal{H}^2([0,T]; \mathbb{C}^n)$. -/
def oneAddAH2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalH2 n T ≃L[ℂ] IntervalH2 n T :=
  ContinuousLinearEquiv.equivOfInverse (1 + AH2L hT hq) (invOneAddAH2L hT hq)
    (fun u ↦ IntervalH2.ext <| by rw [valL_invOneAddAH2L, add_apply, one_apply_eq_self, map_add,
      valL_AH2L, ← oneAddAL2CLE_apply, (oneAddAL2CLE hT hq).symm_apply_apply])
    (fun u ↦ IntervalH2.ext <| by rw [add_apply, one_apply_eq_self, map_add, valL_AH2L,
      valL_invOneAddAH2L, ← oneAddAL2CLE_apply, (oneAddAL2CLE hT hq).apply_symm_apply])

theorem oneAddAH2CLE_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    (oneAddAH2CLE hT hq : IntervalH2 n T →L[ℂ] IntervalH2 n T) = 1 + AH2L hT hq := by rfl

@[simp, grind =]
theorem oneAddAH2CLE_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (u : IntervalH2 n T) :
    oneAddAH2CLE hT hq u = u + AH2L hT hq u := by rfl

@[simp, grind =]
theorem oneAddAH2CLE_symm_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (u : IntervalH2 n T) :
    (oneAddAH2CLE hT hq).symm u = invOneAddAH2L hT hq u := by rfl

/-- Control operator $W_{\mathrm{v}}^T = (I + A^T) Y^T$ as a continuous linear isomorphism on
$\mathcal{H}^2([0,T]; \mathbb{C}^n)$. -/
def WT_vH2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    IntervalH2 n T ≃L[ℂ] IntervalH2 n T := (reflectH2CLE n T).trans (oneAddAH2CLE hT hq)

theorem WT_vH2CLE_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q) :
    WT_vH2CLE hT hq = (reflectH2CLE n T).trans (oneAddAH2CLE hT hq) := by rfl

@[simp, grind =]
theorem WT_vH2CLE_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (u : IntervalH2 n T) :
    WT_vH2CLE hT hq u = reflectH2LIE n T u + AH2L hT hq (reflectH2LIE n T u) := by
  rw [WT_vH2CLE_def, ContinuousLinearEquiv.trans_apply, reflectH2CLE_apply, oneAddAH2CLE_apply]

@[grind =]
theorem valL_WT_vH2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsL2PotentialOn T q)
    (u : IntervalH2 n T) :
    IntervalH2.valL n T (WT_vH2CLE hT hq u) = WT_vL2CLE hT hq (IntervalH2.valL n T u) := by
  rw [WT_vH2CLE_apply, map_add, valL_reflectH2LIE, valL_AH2L, valL_reflectH2LIE, WT_vL2CLE_apply]

@[grind =]
theorem evalContL_WT_vH2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) (u : IntervalH2 n T) (x : Icc 0 T) :
    IntervalH2.evalContL n hT (WT_vH2CLE hT hq u) x =
      IntervalH2.evalContL n hT u ⟨T - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self T x.2.1⟩⟩ +
        ∫ s in (x : ℝ)..T, wOp (cutoffPotential T q) x.1 s
          (IntervalH2.evalContL n hT u ⟨T - (Set.projIcc 0 T hT.le s).1,
            ⟨sub_nonneg.mpr (Set.projIcc 0 T hT.le s).2.2,
              sub_le_self T (Set.projIcc 0 T hT.le s).2.1⟩⟩) := by
  rw [WT_vH2CLE_apply, map_add, ContinuousMap.add_apply, IntervalH2.evalContL_reflectH2LIE,
    evalContL_AH2L_apply]; congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [IntervalH2.evalContL_reflectH2LIE]

/-- **Theorem 3 (`\label{theorem isomorphism}`, `main.tex:691-693`)**: for $T > 0$ and
$q \in L^2([0,T]; \mathbb{M}^n_{\mathbb{C}})$, `WT_vH2CLE hT hq` is a continuous linear
isomorphism on $\mathcal{H}^2([0,T]; \mathbb{C}^n)$ whose $L^2$ action agrees with
`WT_vL2CLE hT hq` and acts pointwise on $[0, T]$ by $(W_{\mathrm{v}}^T f_{\mathrm{v}})(x) =
f_{\mathrm{v}}(T - x) + \int_x^T w(x, s) f_{\mathrm{v}}(T - s)\,ds$. -/
theorem theorem_isomorphism {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    (∀ u : IntervalH2 n T,
      IntervalH2.valL n T (WT_vH2CLE hT hq u) = WT_vL2CLE hT hq (IntervalH2.valL n T u)) ∧
    (∀ (u : IntervalH2 n T) (x : Icc 0 T),
      IntervalH2.evalContL n hT (WT_vH2CLE hT hq u) x =
        IntervalH2.evalContL n hT u ⟨T - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self T x.2.1⟩⟩ +
          ∫ s in (x : ℝ)..T, wOp (cutoffPotential T q) x.1 s
            (IntervalH2.evalContL n hT u ⟨T - (Set.projIcc 0 T hT.le s).1,
              ⟨sub_nonneg.mpr (Set.projIcc 0 T hT.le s).2.2,
                sub_le_self T (Set.projIcc 0 T hT.le s).2.1⟩⟩)) ∧
    (∀ (u : IntervalH2 n T) (x : Icc 0 T),
      IntervalH2.evalContL n hT (WT_vH2CLE hT hq u) x =
        IntervalH2.evalContL n hT u ⟨T - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self T x.2.1⟩⟩ +
          ∫ s in (x : ℝ)..T, wOp q x.1 s
            (IntervalH2.evalContL n hT u ⟨T - (Set.projIcc 0 T hT.le s).1,
              ⟨sub_nonneg.mpr (Set.projIcc 0 T hT.le s).2.2,
                sub_le_self T (Set.projIcc 0 T hT.le s).2.1⟩⟩)) :=
  ⟨valL_WT_vH2CLE hT hq, evalContL_WT_vH2CLE hT hq, fun u x ↦ by
    rw [evalContL_WT_vH2CLE]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le x.2.2] at hs; rw [wOp_cutoffPotential T q ⟨x.2.1, hs.1, hs.2⟩]⟩

/-! ### 3. Case-1 Source Discrepancy Counterexamples -/

private lemma not_ae_eq_of_ae_ne {E : Type*} {μ : Measure ℝ} (hμ : μ Set.univ ≠ 0)
    {f g : ℝ → E} (h : ∀ᵐ x ∂μ, f x ≠ g x) : ¬ f =ᵐ[μ] g := fun h_eq ↦
  hμ <| by simpa [ae_iff] using h.mp (h_eq.mono fun _ h2 h1 ↦ h1 h2)

private lemma e0_ne_zero {n : ℕ} (hn : 0 < n) :
    (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ) : Vec n) ≠ 0 :=
  fun hz ↦ by simpa using congrArg norm hz

private lemma isPositiveDefiniteL0_of_ge_one {n : ℕ} {q : ℝ → Mat n} {φ : ℝ → ℝ}
    (hq : IsLocallySummablePotential q) (hφ : ∀ x ≥ 0, (1 : ℝ) ≤ φ x)
    (hq_eq : ∀ x, q x = ((φ x : ℝ) : ℂ) • (1 : Mat n)) : IsPositiveDefiniteL0 hq := by
  rw [isPositiveDefiniteL0_iff_LMinOp]; refine ⟨1, zero_lt_one, ?_⟩
  rw [LinearPMap.hasLowerBound_def]; intro u
  rcases (by simpa only [LMinOp_domain] using u.2 : (u : HalfLineL2 n) ∈ minDomain hq) with
    ⟨hu, a, b, ha, hab, hv⟩
  have hb := ha.le.trans hab.le; let uMax : (LMaxOp hq).domain := ⟨(u : HalfLineL2 n), hu⟩
  let y := maxRep uMax; let y' := maxRepDeriv uMax; let g : ℝ → Vec n := LMaxOp hq uMax
  have hioi : ∀ f : ℝ → Vec n, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      x ∉ Ioo 0 b → y x = 0 ∨ f x = 0 := fun _ ↦ (ae_restrict_mem measurableSet_Ioi).mono
    fun x hx hnot ↦ Or.inl (hv x hx.le fun h ↦ hnot ⟨ha.trans h.1, h.2⟩)
  have hw21 := (isCarathODESolHalfLine_maxRep uMax b hb).hasClassicalW21DerivsOn hq le_rfl
    ((integrableOn_Icc_of_halfLineL2 (LMaxOp hq uMax) le_rfl).mono_set Ioo_subset_Icc_self)
  have henergy := energy_identity_Icc_re hq le_rfl hw21 (hv 0 le_rfl fun h ↦ not_lt.mpr ha.le h.1)
    (hv b hb fun h ↦ not_lt.mpr le_rfl h.2)
  simp only [neg_sub, sub_add_cancel] at henergy
  have hinner_L : ⟪(u : HalfLineL2 n), LMinOp hq u⟫_ℂ = ∫ x in (0 : ℝ)..b, ⟪y x, g x⟫_ℂ := by
    rw [LMinOp_apply]; exact inner_halfLineL2_eq_intervalIntegral le_rfl hb (ae_eq_maxRep uMax)
      EventuallyEq.rfl (hioi g)
  have hnorm_eq : ‖(u : HalfLineL2 n)‖ ^ 2 = ∫ x in (0 : ℝ)..b, ‖y x‖ ^ 2 := by
    rw [show ‖(u : HalfLineL2 n)‖ ^ 2 = (⟪(u : HalfLineL2 n), (u : HalfLineL2 n)⟫_ℂ).re by
        simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
      inner_halfLineL2_eq_intervalIntegral le_rfl hb (ae_eq_maxRep uMax)
        (ae_eq_maxRep uMax) (hioi y),
      show ∫ x in (0 : ℝ)..b, ⟪y x, y x⟫_ℂ = ∫ x in (0 : ℝ)..b, ((‖y x‖ ^ 2 : ℝ) : ℂ) from
        intervalIntegral.integral_congr fun x _ ↦ Complex.ext (by simp) (by simp),
      intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hq_y := integrableOn_qCLM_maxRep uMax le_rfl hb
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw21.2.1
  have hq_int : IntegrableOn (fun x ↦ ⟪y x, qCLM q x (y x)⟫_ℂ) (Icc 0 b) volume :=
    (hq_y.norm.const_mul (max M 0)).mono' (continuous_inner.comp_aestronglyMeasurable
      ((hw21.2.1.aestronglyMeasurable measurableSet_Icc).prodMk hq_y.aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)))
  have h2 : IntervalIntegrable (fun x ↦ (⟪y x, qCLM q x (y x)⟫_ℂ).re) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (by simpa using hq_int.re)
  have hmono : ∫ x in (0 : ℝ)..b, ‖y x‖ ^ 2 ≤
      ∫ x in (0 : ℝ)..b, ‖y' x‖ ^ 2 + (⟪y x, qCLM q x (y x)⟫_ℂ).re :=
    intervalIntegral.integral_mono_on hb ((hw21.2.1.norm.pow 2).intervalIntegrable_of_Icc hb)
      (((hw21.2.2.1.norm.pow 2).intervalIntegrable_of_Icc hb).add h2) fun x hx ↦ by
        have hqxy : qCLM q x (y x) = ((φ x : ℝ) : ℂ) • y x := by
          rw [qCLM_apply, hq_eq x, map_smul, map_one]; rfl
        have hre : (⟪y x, y x⟫_ℂ).re = ‖y x‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (y x)
        simp only [hqxy, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hre]; nlinarith [sq_nonneg ‖y' x‖, sq_nonneg ‖y x‖, hφ x hx.1]
  simpa only [RCLike.re_to_complex, one_mul, hnorm_eq, hinner_L, henergy, y, y', g] using hmono

/-- Literal right-hand side of `\eqref{w-tt}` from `main.tex`
(lines 411--431), preserving the printed limits `t` instead of `x` and reversed matrix order. -/
def wttLiteralPaperRHS {n : ℕ} (q : ℝ → Mat n) (x t : ℝ) : OpMat n :=
  (1 / 4 : ℂ) • (qCLM q ((t - x) / 2)).comp (wOp q ((t - x) / 2) ((t - x) / 2)) -
  (1 / 4 : ℂ) • (qCLM q ((t + x) / 2)).comp (wOp q ((t + x) / 2) ((t + x) / 2)) +
  (1 / 8 : ℂ) •
    ((qCLM q ((t + x) / 2)).comp (∫ τ in t..((t + x) / 2), qCLM q τ) -
      (qCLM q ((t - x) / 2)).comp (∫ τ in (0 : ℝ)..t, qCLM q τ) -
      (qCLM q ((t - x) / 2)).comp (∫ τ in (0 : ℝ)..((t - x) / 2), qCLM q τ) +
      (∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (qCLM q ((t - x) / 2 + τ))) +
      (∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (qCLM q ((t - x) / 2 - τ))) -
      (∫ τ in x..((t + x) / 2), (qCLM q τ).comp (qCLM q ((t + x) / 2 - τ)))) +
  wHatOp q x t

/-- **Case-1 Erratum Counterexample for `\eqref{w-tt}` (`main.tex:411-431`)**: for $n \ge 1$,
$q(\tau) = I$ satisfies `IsLocallySummablePotential`, `IsHermitianPotential`, and
`IsPositiveDefiniteL0`, yet `wttLiteralPaperRHS q x t` differs from $\tilde w_{tt}(x, t)$ by
$\frac{x - t}{4} I \neq 0$ for $0 \le x < t$ (and a.e. fails $\partial_t^2 \tilde w(0, t)$). -/
theorem erratum_w_tt_eq_counterexample {n : ℕ} (hn : 0 < n) :
    let q : ℝ → Mat n := fun _ ↦ (1 : Mat n)
    ∃ (hq : IsLocallySummablePotential q), IsHermitianPotential q ∧ IsPositiveDefiniteL0 hq ∧
      (∀ {x t : ℝ}, 0 ≤ x → x ≤ t →
        wttLiteralPaperRHS q x t - wtTT q x t = (((x - t) / 4 : ℝ) : ℂ) • (1 : OpMat n)) ∧
      wttLiteralPaperRHS q 0 2 ≠ wtTT q 0 2 ∧
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        wttLiteralPaperRHS q 0 t ≠ deriv (deriv (wtOp q 0)) t) ∧
      ¬ ((fun t ↦ wttLiteralPaperRHS q 0 t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          deriv (deriv (wtOp q 0))) := by
  let q : ℝ → Mat n := fun _ ↦ (1 : Mat n)
  have hq_id : ∀ τ : ℝ, qCLM q τ = (1 : OpMat n) := fun _ ↦ by ext v; simp [q]
  have hq_loc : IsLocallySummablePotential q := fun T _ ↦ (integrableOn_const
    (hs := measure_Icc_lt_top.ne)).congr_fun (fun τ _ ↦ (hq_id τ).symm) measurableSet_Icc
  have hherm : IsHermitianPotential q := Eventually.of_forall fun _ ↦ Matrix.isHermitian_one
  have hpos : IsPositiveDefiniteL0 hq_loc :=
    isPositiveDefiniteL0_of_ge_one hq_loc (fun _ _ ↦ le_rfl) (fun _ ↦ by simp [q])
  have hdiff : ∀ {x t : ℝ}, 0 ≤ x → x ≤ t →
      wttLiteralPaperRHS q x t - wtTT q x t = (((x - t) / 4 : ℝ) : ℂ) • (1 : OpMat n) := by
    intro x t hx hxt
    have hi : ∀ (a b : ℝ) (φ : ℝ → ℝ), IntervalIntegrable
        (fun τ ↦ (qCLM q τ).comp (qCLM q (φ τ))) volume a b := fun _ _ _ ↦ by
      simp only [hq_id]; exact intervalIntegrable_const
    have hc : ∀ a b : ℝ, (∫ _ in a..b, (1 : OpMat n)) = ((b - a : ℝ) : ℂ) • (1 : OpMat n) :=
      fun a b ↦ by rw [intervalIntegral.integral_const, ← algebraMap_smul ℂ (b - a)]; rfl
    rw [wttLiteralPaperRHS, wtTT_eq hq_loc hx hxt (hi _ _ _) (hi _ _ _) (hi _ _ _)]
    simp only [hq_id, show ∀ A : OpMat n, (1 : OpMat n).comp A = A from fun _ ↦ rfl,
      show ∀ A : OpMat n, A.comp (1 : OpMat n) = A from fun _ ↦ rfl, hc, smul_add, smul_sub,
      smul_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_zero]; module
  have hne_of_lt : ∀ {x t : ℝ}, 0 ≤ x → x < t → wttLiteralPaperRHS q x t ≠ wtTT q x t := by
    intro x t hx hxt heq; have h0 := hdiff hx hxt.le; rw [heq, sub_self] at h0
    have hev := congrArg (fun A : OpMat n ↦ A (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ))) h0.symm
    simp only [smul_apply, one_apply_eq_self, zero_apply, smul_eq_zero] at hev
    exact hev.elim (fun hc ↦ by linarith [Complex.ofReal_eq_zero.mp hc]) (e0_ne_zero hn)
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      wttLiteralPaperRHS q 0 t ≠ deriv (deriv (wtOp q 0)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_hasDerivAt_wtT_t hq_loc le_rfl]
      with t ht hdt; rw [hdt.2.deriv]; exact hne_of_lt le_rfl ht
  exact ⟨hq_loc, hherm, hpos, hdiff, hne_of_lt le_rfl (by norm_num), hae,
    not_ae_eq_of_ae_ne (by simp) hae⟩

/-- Literal formula for $(A^T f_{\mathrm{v}})''(x)$ in `main.tex:724-742`, preserving the
flipped `-` sign before the $f_{\mathrm{v}}'$ integral (lines 740--741). -/
def ATSecondDerivLiteralPaperRHS {n : ℕ} (q : ℝ → Mat n) (fv fv' : ℝ → Vec n) (T x : ℝ) : Vec n :=
  (qCLM q x - wtX q x x) (fv x) + ((1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM q τ) (fv' x) +
    ((1 / 4 : ℂ) • (qCLM q ((T - x) / 2) - qCLM q ((T + x) / 2))) (fv T) +
    (∫ s in x..T, wtXX q x s (fv s)) -
    ∫ s in x..T, ((1 / 4 : ℂ) • (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))) (fv' s)

/-- **Case-1 Erratum Counterexample for `(A^T f_{\mathrm{v}})''` (`main.tex:724-742`)**: for
$n \ge 1$, $T = 2$, and $q(\tau) = (1 + \tau) I$ satisfies `IsLocallySummablePotential`,
`IsHermitianPotential`, `IsPositiveDefiniteL0`, `IsL2PotentialOn 2 q`, and $f_{\mathrm{v}}(s) =
s e_0$ gives `u : IntervalH2 n 2`, yet `ATSecondDerivLiteralPaperRHS` differs from the second
weak derivative of `AH2L hT hq2 u` by $\frac{x(2-x)}{2} e_0 \neq 0$ a.e. on $(0, 2)$. -/
theorem erratum_AT_second_deriv_sign_counterexample {n : ℕ} (hn : 0 < n) :
    let T : ℝ := 2; let hT : 0 < T := by norm_num
    let q : ℝ → Mat n := fun τ ↦ ((1 + τ : ℝ) : ℂ) • (1 : Mat n)
    let e₀ : Vec n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
    let fv : ℝ → Vec n := fun s ↦ (s : ℂ) • e₀; let fv' : ℝ → Vec n := fun _ ↦ e₀
    ∃ (hq : IsLocallySummablePotential q) (hq2 : IsL2PotentialOn T q) (u : IntervalH2 n T),
      IsHermitianPotential q ∧ IsPositiveDefiniteL0 hq ∧
      IntervalH2.valL n T u = MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le
        ⟨fun s : Icc 0 T ↦ fv s.1,
          (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩ ∧
      (fun x ↦ (IntervalH2.secondDerivL n T (AH2L hT hq2 u) : ℝ → Vec n) x -
          ATSecondDerivLiteralPaperRHS q fv fv' T x) =ᵐ[volume.restrict (Ioo 0 T)]
        (fun x ↦ (((x * (T - x) / 2 : ℝ) : ℂ) • e₀)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo 0 T),
        (IntervalH2.secondDerivL n T (AH2L hT hq2 u) : ℝ → Vec n) x ≠
          ATSecondDerivLiteralPaperRHS q fv fv' T x) ∧
      ¬ ((IntervalH2.secondDerivL n T (AH2L hT hq2 u) : ℝ → Vec n) =ᵐ[
          volume.restrict (Ioo 0 T)] ATSecondDerivLiteralPaperRHS q fv fv' T) := by
  intro T hT q e₀ fv fv'
  have hq_clm : ∀ τ : ℝ, qCLM q τ = ((1 + τ : ℝ) : ℂ) • (1 : OpMat n) :=
    fun _ ↦ by ext v; simp [q]
  have hq_cont : Continuous (qCLM q) := by
    rw [show qCLM q = fun τ : ℝ ↦ ((1 + τ : ℝ) : ℂ) • (1 : OpMat n) from funext hq_clm]
    exact (Complex.continuous_ofReal.comp (by fun_prop)).smul continuous_const
  have hq_loc : IsLocallySummablePotential q := fun _ _ ↦ hq_cont.continuousOn.integrableOn_Icc
  have hq2 : IsL2PotentialOn T q := (isL2PotentialOn_iff T q).mpr <| by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont.continuousOn
    exact MemLp.of_bound hq_cont.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hM x (Ioo_subset_Icc_self hx))
  have hherm : IsHermitianPotential q :=
    Eventually.of_forall fun x ↦ by simp [q, Matrix.IsHermitian]
  have hpos : IsPositiveDefiniteL0 hq_loc :=
    isPositiveDefiniteL0_of_ge_one hq_loc (fun _ hx ↦ by linarith) fun _ ↦ rfl
  let g₀ : C(Icc 0 T, Vec n) := ⟨fun s : Icc 0 T ↦ fv s.1,
    (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩
  let g₁ : C(Icc 0 T, Vec n) := ContinuousMap.const _ e₀
  let u : IntervalH2 n T := IntervalH2.ofContinuousFTC_projIcc hT.le g₀ g₁ (0 : IntervalL2 n T)
    (fun x _ ↦ by simp only [g₀, g₁, ContinuousMap.coe_mk, ContinuousMap.const_apply, fv,
      Complex.ofReal_zero, zero_smul, intervalIntegral.integral_const, sub_zero,
      ← algebraMap_smul ℂ x e₀, Complex.coe_algebraMap])
    (fun x hx ↦ by
      simp only [g₁, ContinuousMap.const_apply, sub_self]; symm
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_zero (Vec n) 2 _),
        (ae_iff.mpr (by simp) : ∀ᵐ s : ℝ, s ≠ x)] with s hs hne hmem
      rw [uIoc_of_le hx.1] at hmem; exact hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hne).trans_le hx.2⟩)
  have hu_valCont : IntervalH2.evalContL n hT u = g₀ := continuousMapIccToLpL_injective hT <| by
    rw [IntervalH2.continuousMapIccToLpL_evalContL, IntervalH2.valL_ofContinuousFTC_projIcc]
  have hu_derivCont : IntervalH2.derivContL n hT u = g₁ := continuousMapIccToLpL_injective hT <|
    by rw [IntervalH2.continuousMapIccToLpL_derivContL, IntervalH2.derivL_ofContinuousFTC_projIcc]
  have hae_diff : (fun x ↦ (IntervalH2.secondDerivL n T (AH2L hT hq2 u) : ℝ → Vec n) x -
      ATSecondDerivLiteralPaperRHS q fv fv' T x) =ᵐ[volume.restrict (Ioo 0 T)]
      fun x ↦ (((x * (T - x) / 2 : ℝ) : ℂ) • e₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, secondDerivL_AH2L hT hq2 u] with x hx hsd
    rw [hsd]; have hxIcc : x ∈ Icc 0 T := Ioo_subset_Icc_self hx
    let g := IntervalH2.toIntervalC1L n hT u
    have hval : ∀ s ∈ Icc 0 T, IntervalC1.valL n T g (Set.projIcc 0 T hT.le s) = fv s :=
      fun s hs ↦ by
        rw [IntervalH2.valL_toIntervalC1L, hu_valCont, Set.projIcc_of_mem hT.le hs]; rfl
    have hderiv : ∀ s : ℝ, IntervalC1.derivL n T g (Set.projIcc 0 T hT.le s) = fv' s :=
      fun _ ↦ by rw [IntervalH2.derivL_toIntervalC1L, hu_derivCont]; rfl
    have hI1 : (∫ τ in (0 : ℝ)..x, qCLM (cutoffPotential T q) τ) = ∫ τ in (0 : ℝ)..x,
        qCLM q τ := intervalIntegral.integral_congr fun τ hτ ↦ qCLM_cutoffPotential_eq_of_mem q
      ⟨(uIcc_of_le hxIcc.1 ▸ hτ).1, (uIcc_of_le hxIcc.1 ▸ hτ).2.trans hxIcc.2⟩
    have hI2 : (∫ s in x..T, wtXX (cutoffPotential T q) x s (IntervalC1.valL n T g
        (Set.projIcc 0 T hT.le s))) = ∫ s in x..T, wtXX q x s (fv s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hxIcc.2] at hs
        rw [wtXX_cutoffPotential T q ⟨hxIcc.1, hs.1, hs.2⟩, hval s ⟨hxIcc.1.trans hs.1, hs.2⟩]
    have hI3 : (∫ s in x..T, ((1 / 4 : ℂ) • (qCLM (cutoffPotential T q) ((s + x) / 2) -
        qCLM (cutoffPotential T q) ((s - x) / 2))) (IntervalC1.derivL n T g
        (Set.projIcc 0 T hT.le s))) = ∫ s in x..T, ((1 / 4 : ℂ) • (qCLM q ((s + x) / 2) -
        qCLM q ((s - x) / 2))) (fv' s) := intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hxIcc.2] at hs
      rw [qCLM_cutoffPotential_eq_of_mem q ⟨by linarith [hxIcc.1, hs.1], by linarith [hxIcc.2,
          hs.2]⟩, qCLM_cutoffPotential_eq_of_mem q ⟨by linarith [hs.1], by linarith
          [hxIcc.1, hs.2]⟩, hderiv s]
    rw [AC1SecondDeriv_eq_repaired_main hT hq2 _ hxIcc, ATSecondDerivLiteralPaperRHS,
      hval x hxIcc, hval T (right_mem_Icc.mpr hT.le), hderiv x,
      qCLM_cutoffPotential_eq_of_mem q hxIcc, wtX_cutoffPotential T q ⟨hxIcc.1, le_rfl, hxIcc.2⟩,
      qCLM_cutoffPotential_eq_of_mem q ⟨by linarith [hxIcc.2], by linarith [hxIcc.1, hT]⟩,
      qCLM_cutoffPotential_eq_of_mem q ⟨by linarith [hxIcc.1, hT], by linarith [hxIcc.2]⟩,
      hI1, hI2, hI3,
      show ∀ A B : Vec n, (A + B) - (A - B) = (2 : ℂ) • B from fun _ _ ↦ by module,
      show (fun s ↦ ((1 / 4 : ℂ) • (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))) (fv' s)) =
          fun _ ↦ ((x / 4 : ℝ) : ℂ) • e₀ from funext fun s ↦ by
        simp only [smul_apply, sub_apply, hq_clm, one_apply_eq_self, fv']
        rw [← sub_smul, smul_smul]; congr 1; push_cast; ring,
      intervalIntegral.integral_const, ← algebraMap_smul ℂ (T - x), Complex.coe_algebraMap,
      smul_smul, smul_smul]; congr 1; push_cast; ring
  have hae_ne : ∀ᵐ x ∂volume.restrict (Ioo 0 T), (IntervalH2.secondDerivL n T (AH2L hT hq2 u) :
      ℝ → Vec n) x ≠ ATSecondDerivLiteralPaperRHS q fv fv' T x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_diff] with x hx hdx heq
    rw [heq, sub_self] at hdx
    exact (smul_eq_zero.mp hdx.symm).elim (fun hc ↦ (show 0 < x * (T - x) / 2 by
      have := hx.1; have := hx.2; positivity).ne' (Complex.ofReal_eq_zero.mp hc)) (e0_ne_zero hn)
  exact ⟨hq_loc, hq2, u, hherm, hpos, by rw [IntervalH2.valL_ofContinuousFTC_projIcc], hae_diff,
    hae_ne, not_ae_eq_of_ae_ne (by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num [T]) hae_ne⟩

end Papers.arxiv_2503_09397
