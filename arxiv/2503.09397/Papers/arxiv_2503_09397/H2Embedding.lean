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

public import PaperLib.Analysis.IntegralEquation.Volterra.L2
public import Papers.arxiv_2503_09397.GoursatSecondDeriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Reflection Operators, $\mathcal{H}^2 \hookrightarrow C^1$ Embedding, and $L^2$ Cutoff Potentials

Infrastructure on finite intervals $[0, T]$ for the Sobolev isomorphism analysis of the boundary
control operator:
* Measure-preserving interval reflection $x \mapsto T - x$ on $(0, T)$ and the involutive linear
  isometric equivalences `reflectL2LIE` on $L^2((0,T); \mathbb{C}^n)$ and `reflectH2LIE` (with
  continuous linear equivalence `reflectH2CLE`) on $\mathcal{H}^2([0,T]; \mathbb{C}^n)$.
* Injectivity and interval-integral compatibility of `MeasureTheory.continuousMapIccToLpL`, the
  one-dimensional Sobolev embedding operators `IntervalH2.evalContL` and `IntervalH2.derivContL`
  into $C([0,T]; \mathbb{C}^n)$ with exact fundamental-theorem-of-calculus identities and
  classical $C^1$ differentiability, and the converse constructor `IntervalH2.ofContinuousFTC`.
* Finite-horizon potential cutoff `cutoffPotential T q = (Icc 0 T).indicator q` lifting any
  $q \in L^2([0,T]; \mathbb{M}^n_{\mathbb{C}})$ to a globally summable potential while preserving
  all characteristic Goursat kernels on `charTri (2 * T)` and all physical Goursat kernels on
  `spacetimeTri T`.

## Main declarations

* Reflection operators: `measurePreserving_sub_left_Ioo`, `reflectL2LIE`,
  `hasWeakLineDerivOn_comp_sub_left`, `hasWeakLineDerivOn_reflectL2LIE`, `reflectH2LIE`,
  `reflectH2CLE`.
* Sobolev embedding and FTC constructor: `continuousMapIccToLpL_injective`,
  `integral_continuousMapIccToLpL_eq`, `IntervalH2.evalContL`, `IntervalH2.derivContL`,
  `IntervalH2.evalContL_sub_eq_integral_derivL`,
  `IntervalH2.evalContL_sub_eq_integral_derivContL`,
  `IntervalH2.derivContL_sub_eq_integral_secondDerivL`,
  `IntervalH2.hasDerivWithinAt_evalContL`, `IntervalH2.ofContinuousFTC`,
  `IntervalH2.ofContinuousFTC_projIcc`.
* Cutoff potential and causal kernel invariance: `cutoffPotential`,
  `isLocallySummablePotential_cutoffPotential`, `isL2PotentialOn_cutoffPotential`,
  `qCLM_cutoffPotential_eq_of_mem`, characteristic congruence lemmas (`vZeroOp_congr`,
  `vIterOp_congr`, `vOp_congr`, `vtOp_congr`, `vtXi_congr`, `vtEta_congr`, `vXiEta_congr`,
  `vtXiXi_congr`, `vtEtaEta_congr`), and physical congruence/cutoff lemmas (`wZeroOp_congr`,
  `wtOp_congr`, `wOp_congr`, `wtT_congr`, `wtX_congr`, `wHatOp_congr`, `wtTT_congr`,
  `wtXX_congr`, and `*_cutoffPotential`).

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 5,
  Theorem 3 (`\label{theorem isomorphism}`, lines 691--744).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Reflection Operators $Y^T$ on $L^2((0, T); \mathbb{C}^n)$ and $\mathcal{H}^2$ -/

/-- Reflection `x ↦ T - x` preserves restricted Lebesgue measure on `Ioo 0 T`. -/
theorem measurePreserving_sub_left_Ioo (T : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ T - x)
      (volume.restrict (Ioo (0 : ℝ) T)) (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  have hpre : (fun x : ℝ ↦ T - x) ⁻¹' Ioo (0 : ℝ) T = Ioo (0 : ℝ) T := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  rwa [hpre] at hmp

private lemma sub_left_comp_sub_left_ae (T : ℝ) :
    ((fun x : ℝ ↦ T - x) ∘ fun x : ℝ ↦ T - x) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] id :=
  Filter.Eventually.of_forall fun x ↦ by simp [Function.comp_apply]

/-- Involutive reflection linear isometric equivalence $Y^T : f(\cdot) \mapsto f(T - \cdot)$ on
`IntervalL2 n T`. -/
def reflectL2LIE (n : ℕ) (T : ℝ) : IntervalL2 n T ≃ₗᵢ[ℂ] IntervalL2 n T :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_left_Ioo T)
    (measurePreserving_sub_left_Ioo T) (sub_left_comp_sub_left_ae T)

/-- Almost-everywhere evaluation of `reflectL2LIE n T` on `(0, T)`. -/
theorem coeFn_reflectL2LIE {n : ℕ} {T : ℝ} (f : IntervalL2 n T) :
    (reflectL2LIE n T f : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun x ↦ (f : ℝ → Vec n) (T - x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_left_Ioo T)
    (measurePreserving_sub_left_Ioo T) (sub_left_comp_sub_left_ae T) f

@[simp, grind =]
theorem reflectL2LIE_symm (n : ℕ) (T : ℝ) :
    (reflectL2LIE n T).symm = reflectL2LIE n T := by
  ext f : 1
  dsimp only [reflectL2LIE]
  rw [Lp.compMeasurePreservingₗᵢEquiv_symm_apply, Lp.compMeasurePreservingₗᵢEquiv_apply]

@[simp, grind =]
theorem reflectL2LIE_apply_reflectL2LIE {n : ℕ} {T : ℝ} (f : IntervalL2 n T) :
    reflectL2LIE n T (reflectL2LIE n T f) = f := by
  have h := (reflectL2LIE n T).symm_apply_apply f
  rwa [reflectL2LIE_symm] at h

/-- Weak chain rule for reflection `x ↦ T - x` on `(0, T)`. -/
theorem hasWeakLineDerivOn_comp_sub_left {n : ℕ} {T : ℝ} {u u' : ℝ → Vec n}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun x ↦ u (T - x)) (fun x ↦ -u' (T - x)) 1 := by
  let Ω : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  let D : ℝ → ℝ →L[ℝ] Vec n := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (u' x)
  have hF : TauCeti.HasWeakFDerivOn volume Ω u D := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro w
    have hw : TauCeti.HasWeakLineDerivOn volume Ω u (w • u') w := by
      simpa only [smul_eq_mul, mul_one] using h.smul_direction w
    exact hw.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by
      simp [D, ContinuousLinearMap.toSpanSingleton_apply])
  have hlip : LocallyLipschitzOn Ω (fun x : ℝ ↦ T - x) :=
    ((LipschitzWith.const T).sub LipschitzWith.id).locallyLipschitz.locallyLipschitzOn
  have hmaps : MapsTo (fun x : ℝ ↦ T - x) Ω Ω :=
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomp := (hF.comp_measurePreserving ((volume : Measure ℝ).measurePreserving_sub_left T)
    hlip hmaps).hasWeakLineDerivOn 1
  have hfderiv : ∀ x : ℝ, fderiv ℝ (fun y : ℝ ↦ T - y) x 1 = -1 := fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ T - y) (-1) x := (hasDerivAt_id' x).const_sub T
    rw [hd.hasFDerivAt.fderiv]
    simp
  refine hcomp.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [D, hfderiv x]

/-- Reflection `reflectL2LIE n T` negates the weak derivative on `(0, T)`. -/
theorem hasWeakLineDerivOn_reflectL2LIE {n : ℕ} {T : ℝ} {u u' : IntervalL2 n T}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (reflectL2LIE n T u) ((-reflectL2LIE n T u' : IntervalL2 n T)) 1 := by
  have hcomp := hasWeakLineDerivOn_comp_sub_left h
  have hu : (fun x ↦ (u : ℝ → Vec n) (T - x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      (reflectL2LIE n T u : ℝ → Vec n) := (coeFn_reflectL2LIE u).symm
  have hu' : (fun x ↦ -(u' : ℝ → Vec n) (T - x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      ((-reflectL2LIE n T u' : IntervalL2 n T) : ℝ → Vec n) := by
    filter_upwards [coeFn_reflectL2LIE u', Lp.coeFn_neg (reflectL2LIE n T u')] with x hx1 hx2
    rw [hx2, Pi.neg_apply, hx1]
  exact (hcomp.congr_ae hu).congr_ae_deriv hu'

private def reflectH2Fun (n : ℕ) (T : ℝ) (u : IntervalH2 n T) : IntervalH2 n T :=
  IntervalH2.mk
    (reflectL2LIE n T (IntervalH2.valL n T u))
    (-reflectL2LIE n T (IntervalH2.derivL n T u))
    (reflectL2LIE n T (IntervalH2.secondDerivL n T u))
    (hasWeakLineDerivOn_reflectL2LIE (IntervalH2.hasWeakLineDerivOn_first u))
    (by
      have h2 := hasWeakLineDerivOn_reflectL2LIE (IntervalH2.hasWeakLineDerivOn_second u)
      have hneg := h2.neg
      have hae1 : (-(reflectL2LIE n T (IntervalH2.derivL n T u) : ℝ → Vec n)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) T)]
          ((-reflectL2LIE n T (IntervalH2.derivL n T u) : IntervalL2 n T) : ℝ → Vec n) :=
        (Lp.coeFn_neg (reflectL2LIE n T (IntervalH2.derivL n T u))).symm
      have hae2 : (-((-reflectL2LIE n T (IntervalH2.secondDerivL n T u) : IntervalL2 n T) :
          ℝ → Vec n)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          (reflectL2LIE n T (IntervalH2.secondDerivL n T u) : ℝ → Vec n) := by
        filter_upwards [Lp.coeFn_neg (reflectL2LIE n T (IntervalH2.secondDerivL n T u))] with x hx
        change -(((-reflectL2LIE n T (IntervalH2.secondDerivL n T u) : IntervalL2 n T) :
          ℝ → Vec n) x) = _
        rw [hx, Pi.neg_apply, neg_neg]
      exact (hneg.congr_ae hae1).congr_ae_deriv hae2)

private lemma reflectH2Fun_involutive (n : ℕ) (T : ℝ) :
    Function.Involutive (reflectH2Fun n T) := fun u ↦ by
  apply IntervalH2.ext
  simp [reflectH2Fun]

private lemma norm_reflectH2Fun (n : ℕ) (T : ℝ) (u : IntervalH2 n T) :
    ‖reflectH2Fun n T u‖ = ‖u‖ := by
  have hsq : ‖reflectH2Fun n T u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [IntervalH2.norm_sq_eq, IntervalH2.norm_sq_eq]
    simp [reflectH2Fun]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Involutive reflection linear isometric equivalence $Y^T : u(\cdot) \mapsto u(T - \cdot)$ on
$\mathcal{H}^2([0, T]; \mathbb{C}^n)$. -/
def reflectH2LIE (n : ℕ) (T : ℝ) : IntervalH2 n T ≃ₗᵢ[ℂ] IntervalH2 n T where
  toFun := reflectH2Fun n T
  invFun := reflectH2Fun n T
  left_inv := reflectH2Fun_involutive n T
  right_inv := reflectH2Fun_involutive n T
  map_add' u v := by
    apply IntervalH2.ext
    simp [reflectH2Fun, map_add]
  map_smul' c u := by
    apply IntervalH2.ext
    simp [reflectH2Fun, map_smul]
  norm_map' := norm_reflectH2Fun n T

@[simp, grind =]
theorem valL_reflectH2LIE {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    IntervalH2.valL n T (reflectH2LIE n T u) = reflectL2LIE n T (IntervalH2.valL n T u) := by
  rfl

@[simp, grind =]
theorem derivL_reflectH2LIE {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    IntervalH2.derivL n T (reflectH2LIE n T u) = -reflectL2LIE n T (IntervalH2.derivL n T u) := by
  rfl

@[simp, grind =]
theorem secondDerivL_reflectH2LIE {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    IntervalH2.secondDerivL n T (reflectH2LIE n T u) =
      reflectL2LIE n T (IntervalH2.secondDerivL n T u) := by
  rfl

@[simp, grind =]
theorem reflectH2LIE_symm (n : ℕ) (T : ℝ) :
    (reflectH2LIE n T).symm = reflectH2LIE n T := by
  rfl

@[simp, grind =]
theorem reflectH2LIE_apply_reflectH2LIE {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    reflectH2LIE n T (reflectH2LIE n T u) = u :=
  reflectH2Fun_involutive n T u

/-- Reflection operator $Y^T$ on $\mathcal{H}^2([0, T]; \mathbb{C}^n)$ as a continuous linear
equivalence. -/
def reflectH2CLE (n : ℕ) (T : ℝ) : IntervalH2 n T ≃L[ℂ] IntervalH2 n T :=
  (reflectH2LIE n T).toContinuousLinearEquiv

theorem reflectH2CLE_def (n : ℕ) (T : ℝ) :
    reflectH2CLE n T = (reflectH2LIE n T).toContinuousLinearEquiv := by
  rfl

@[simp, grind =]
theorem reflectH2CLE_apply {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    reflectH2CLE n T u = reflectH2LIE n T u := by
  rfl

@[simp, grind =]
theorem reflectH2CLE_symm (n : ℕ) (T : ℝ) :
    (reflectH2CLE n T).symm = reflectH2CLE n T := by
  rfl

theorem reflectH2CLE_apply_reflectH2CLE {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    reflectH2CLE n T (reflectH2CLE n T u) = u :=
  reflectH2LIE_apply_reflectH2LIE u

/-! ### 2. Sobolev Embedding $\mathcal{H}^2([0, T]; \mathbb{C}^n) \hookrightarrow C^1$ and FTC -/

/-- For `a < b`, the natural embedding `MeasureTheory.continuousMapIccToLpL` from `C(Icc a b, E)`
into `L^2(Ioo a b; E)` is injective. -/
theorem continuousMapIccToLpL_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} (hab : a < b) :
    Function.Injective
      (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) (E := E) hab.le) := by
  intro g₁ g₂ h
  let F₁ : ℝ → E := fun s ↦ g₁ (Set.projIcc a b hab.le s)
  let F₂ : ℝ → E := fun s ↦ g₂ (Set.projIcc a b hab.le s)
  have hc₁ : Continuous F₁ := g₁.continuous.comp continuous_projIcc
  have hc₂ : Continuous F₂ := g₂.continuous.comp continuous_projIcc
  have hae : F₁ =ᵐ[volume.restrict (Ioo a b)] F₂ :=
    (MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hab.le g₁).symm.trans
      (h ▸ MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hab.le g₂)
  have hopen : EqOn F₁ F₂ (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hc₁.continuousOn hc₂.continuousOn
  have heq : EqOn F₁ F₂ (Icc a b) :=
    hopen.of_subset_closure hc₁.continuousOn hc₂.continuousOn Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  ext x
  have hx := heq x.2
  simpa only [F₁, F₂, Set.projIcc_val] using hx

/-- Interval integrals of `MeasureTheory.continuousMapIccToLpL hab g` over subintervals of
`[a, b]` coincide with those of `s ↦ g (Set.projIcc a b hab s)`. -/
theorem integral_continuousMapIccToLpL_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {a b x y : ℝ} (hab : a ≤ b) (g : C(Icc a b, E))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∫ s in x..y, (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hab g : ℝ → E) s =
      ∫ s in x..y, g (Set.projIcc a b hab s) := by
  have hIcc : (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hab g : ℝ → E) =ᵐ[
      volume.restrict (Icc a b)] fun s ↦ g (Set.projIcc a b hab s) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hab g
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hIcc] with s hs hmem
  exact hs (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy) hmem)

private lemma integral_norm_intervalL2_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : IntervalL2 n T) :
    ∫ s in Ioo (0 : ℝ) T, ‖(f : ℝ → Vec n) s‖ ≤ Real.sqrt T * ‖f‖ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hf_meas : AEStronglyMeasurable f μ := Lp.aestronglyMeasurable f
  have hcs : eLpNorm f 1 μ ≤
      eLpNorm f 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hf_meas
  have hμ_univ : μ univ = ENNReal.ofReal T := by simp [μ, Real.volume_Ioo]
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  have hrpow : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt T) := by
    rw [hμ_univ, hexp, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hT (p := 1 / 2) (by norm_num)]
  rw [hrpow] at hcs
  have hint_eq : ∫ s in Ioo (0 : ℝ) T, ‖(f : ℝ → Vec n) s‖ = (eLpNorm f 1 μ).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hf_meas, ← eLpNorm_one_eq_lintegral_eNorm hf_meas]
  have hne : eLpNorm f 2 μ * ENNReal.ofReal (Real.sqrt T) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ENNReal.ofReal_ne_top
  rw [hint_eq]
  refine (ENNReal.toReal_mono hne hcs).trans_eq ?_
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

private lemma exists_contMap_of_hasWeakLineDerivOn {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f f' : IntervalL2 n T}
    (hf : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    ∃ g : C(Icc 0 T, Vec n),
      MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le g = f ∧
      (∀ (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T),
        g ⟨y, hy⟩ - g ⟨x, hx⟩ = ∫ s in x..y, (f' : ℝ → Vec n) s) ∧
      ‖g‖ ≤ (Real.sqrt T)⁻¹ * ‖f‖ + Real.sqrt T * ‖f'‖ := by
  have hf'_int : IntegrableOn (f' : ℝ → Vec n) (Ioo 0 T) volume :=
    (Lp.memLp f').integrable one_le_two
  obtain ⟨v, hv, hae⟩ := hf.exists_continuousOn_ae_eq hf'_int
  let g : C(Icc 0 T, Vec n) :=
    ⟨(Icc 0 T).domRestrict v, continuousOn_iff_continuous_domRestrict.mp hv⟩
  have hg_lp : MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le g = f := by
    apply Lp.ext
    refine (MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT.le g).trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with s hs hs_ae
    have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    rw [Set.projIcc_of_mem hT.le hsIcc]
    exact hs_ae.symm
  have hftc : ∀ (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T),
      g ⟨y, hy⟩ - g ⟨x, hx⟩ = ∫ s in x..y, (f' : ℝ → Vec n) s :=
    fun x y hx hy ↦ (hf.integral_eq_sub hf'_int hv hae hx hy).symm
  have hnorm : ‖g‖ ≤ (Real.sqrt T)⁻¹ * ‖f‖ + Real.sqrt T * ‖f'‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hpt := hf.norm_le_setAverage_add_integral hT hf'_int hv hae x.2
    have hlen : volume.real (Ioo (0 : ℝ) T) = T := by simp [Measure.real, hT.le]
    rw [setAverage_eq, hlen, smul_eq_mul] at hpt
    have h1 := integral_norm_intervalL2_le hT.le f
    have h2 := integral_norm_intervalL2_le hT.le f'
    have hT_inv : T⁻¹ * Real.sqrt T = (Real.sqrt T)⁻¹ :=
      eq_inv_of_mul_eq_one_left
        (by rw [mul_assoc, Real.mul_self_sqrt hT.le, inv_mul_cancel₀ hT.ne'])
    calc ‖g x‖ = ‖v x.1‖ := rfl
      _ ≤ T⁻¹ * (∫ s in Ioo (0 : ℝ) T, ‖(f : ℝ → Vec n) s‖) +
            ∫ s in Ioo (0 : ℝ) T, ‖(f' : ℝ → Vec n) s‖ := hpt
      _ ≤ T⁻¹ * (Real.sqrt T * ‖f‖) + Real.sqrt T * ‖f'‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT.le)) h2
      _ = (Real.sqrt T)⁻¹ * ‖f‖ + Real.sqrt T * ‖f'‖ := by rw [← mul_assoc, hT_inv]
  exact ⟨g, hg_lp, hftc, hnorm⟩

namespace IntervalH2

private lemma norm_valL_le {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    ‖valL n T u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, sq_nonneg ‖derivL n T u‖, sq_nonneg ‖secondDerivL n T u‖,
    norm_nonneg (valL n T u), norm_nonneg u]

private lemma norm_derivL_le {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    ‖derivL n T u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, sq_nonneg ‖valL n T u‖, sq_nonneg ‖secondDerivL n T u‖,
    norm_nonneg (derivL n T u), norm_nonneg u]

private lemma norm_secondDerivL_le {n : ℕ} {T : ℝ} (u : IntervalH2 n T) :
    ‖secondDerivL n T u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, sq_nonneg ‖valL n T u‖, sq_nonneg ‖derivL n T u‖,
    norm_nonneg (secondDerivL n T u), norm_nonneg u]

private def evalContFun (n : ℕ) {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) : C(Icc 0 T, Vec n) :=
  (exists_contMap_of_hasWeakLineDerivOn hT (hasWeakLineDerivOn_first u)).choose

private lemma evalContFun_spec (n : ℕ) {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (evalContFun n hT u) = valL n T u ∧
    (∀ (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T),
      evalContFun n hT u ⟨y, hy⟩ - evalContFun n hT u ⟨x, hx⟩ =
        ∫ s in x..y, (derivL n T u : ℝ → Vec n) s) ∧
    ‖evalContFun n hT u‖ ≤
      (Real.sqrt T)⁻¹ * ‖valL n T u‖ + Real.sqrt T * ‖derivL n T u‖ :=
  (exists_contMap_of_hasWeakLineDerivOn hT (hasWeakLineDerivOn_first u)).choose_spec

private def derivContFun (n : ℕ) {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) : C(Icc 0 T, Vec n) :=
  (exists_contMap_of_hasWeakLineDerivOn hT (hasWeakLineDerivOn_second u)).choose

private lemma derivContFun_spec (n : ℕ) {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (derivContFun n hT u) = derivL n T u ∧
    (∀ (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T),
      derivContFun n hT u ⟨y, hy⟩ - derivContFun n hT u ⟨x, hx⟩ =
        ∫ s in x..y, (secondDerivL n T u : ℝ → Vec n) s) ∧
    ‖derivContFun n hT u‖ ≤
      (Real.sqrt T)⁻¹ * ‖derivL n T u‖ + Real.sqrt T * ‖secondDerivL n T u‖ :=
  (exists_contMap_of_hasWeakLineDerivOn hT (hasWeakLineDerivOn_second u)).choose_spec

/-- Continuous linear Sobolev evaluation map $\mathcal{H}^2([0, T]; \mathbb{C}^n) \to
C([0, T]; \mathbb{C}^n)$ sending $u$ to its unique continuous representative on $[0, T]$. -/
def evalContL (n : ℕ) {T : ℝ} (hT : 0 < T) : IntervalH2 n T →L[ℂ] C(Icc 0 T, Vec n) :=
  LinearMap.mkContinuous
    { toFun := evalContFun n hT
      map_add' := fun u v ↦ continuousMapIccToLpL_injective hT <| by
        rw [map_add, (evalContFun_spec n hT (u + v)).1, (evalContFun_spec n hT u).1,
          (evalContFun_spec n hT v).1, map_add]
      map_smul' := fun c u ↦ continuousMapIccToLpL_injective hT <| by
        rw [map_smul, (evalContFun_spec n hT (c • u)).1, (evalContFun_spec n hT u).1,
          map_smul, RingHom.id_apply] }
    ((Real.sqrt T)⁻¹ + Real.sqrt T)
    fun u ↦ by
      refine (evalContFun_spec n hT u).2.2.trans ?_
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (norm_valL_le u) (by positivity))
        (mul_le_mul_of_nonneg_left (norm_derivL_le u) (by positivity))

/-- Continuous linear Sobolev first-derivative map $\mathcal{H}^2([0, T]; \mathbb{C}^n) \to
C([0, T]; \mathbb{C}^n)$ sending $u$ to the unique continuous representative of $u'$ on
$[0, T]$. -/
def derivContL (n : ℕ) {T : ℝ} (hT : 0 < T) : IntervalH2 n T →L[ℂ] C(Icc 0 T, Vec n) :=
  LinearMap.mkContinuous
    { toFun := derivContFun n hT
      map_add' := fun u v ↦ continuousMapIccToLpL_injective hT <| by
        rw [map_add, (derivContFun_spec n hT (u + v)).1, (derivContFun_spec n hT u).1,
          (derivContFun_spec n hT v).1, map_add]
      map_smul' := fun c u ↦ continuousMapIccToLpL_injective hT <| by
        rw [map_smul, (derivContFun_spec n hT (c • u)).1, (derivContFun_spec n hT u).1,
          map_smul, RingHom.id_apply] }
    ((Real.sqrt T)⁻¹ + Real.sqrt T)
    fun u ↦ by
      refine (derivContFun_spec n hT u).2.2.trans ?_
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (norm_derivL_le u) (by positivity))
        (mul_le_mul_of_nonneg_left (norm_secondDerivL_le u) (by positivity))

@[simp, grind =]
theorem continuousMapIccToLpL_evalContL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (evalContL n hT u) = valL n T u :=
  (evalContFun_spec n hT u).1

@[simp, grind =]
theorem continuousMapIccToLpL_derivContL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le (derivContL n hT u) = derivL n T u :=
  (derivContFun_spec n hT u).1

theorem coeFn_valL_ae_eq_evalContL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    (valL n T u : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s ↦ evalContL n hT u (Set.projIcc 0 T hT.le s) := by
  rw [← continuousMapIccToLpL_evalContL hT u]
  exact MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT.le (evalContL n hT u)

theorem coeFn_derivL_ae_eq_derivContL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    (derivL n T u : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s ↦ derivContL n hT u (Set.projIcc 0 T hT.le s) := by
  rw [← continuousMapIccToLpL_derivContL hT u]
  exact MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT.le (derivContL n hT u)

theorem norm_evalContL_apply_le {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    ‖evalContL n hT u‖ ≤
      (Real.sqrt T)⁻¹ * ‖valL n T u‖ + Real.sqrt T * ‖derivL n T u‖ :=
  (evalContFun_spec n hT u).2.2

theorem norm_derivContL_apply_le {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T) :
    ‖derivContL n hT u‖ ≤
      (Real.sqrt T)⁻¹ * ‖derivL n T u‖ + Real.sqrt T * ‖secondDerivL n T u‖ :=
  (derivContFun_spec n hT u).2.2

theorem norm_evalContL_le {n : ℕ} {T : ℝ} (hT : 0 < T) :
    ‖evalContL n hT‖ ≤ (Real.sqrt T)⁻¹ + Real.sqrt T :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_derivContL_le {n : ℕ} {T : ℝ} (hT : 0 < T) :
    ‖derivContL n hT‖ ≤ (Real.sqrt T)⁻¹ + Real.sqrt T :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Fundamental theorem of calculus on `[0, T]` relating `evalContL` to the interval integral of
`derivL`. -/
theorem evalContL_sub_eq_integral_derivL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    evalContL n hT u ⟨y, hy⟩ - evalContL n hT u ⟨x, hx⟩ =
      ∫ s in x..y, (derivL n T u : ℝ → Vec n) s :=
  (evalContFun_spec n hT u).2.1 x y hx hy

/-- Fundamental theorem of calculus on `[0, T]` relating `evalContL` to the interval integral of
its continuous derivative representative `derivContL`. -/
theorem evalContL_sub_eq_integral_derivContL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    evalContL n hT u ⟨y, hy⟩ - evalContL n hT u ⟨x, hx⟩ =
      ∫ s in x..y, derivContL n hT u (Set.projIcc 0 T hT.le s) := by
  rw [evalContL_sub_eq_integral_derivL hT u hx hy, ← continuousMapIccToLpL_derivContL hT u]
  exact integral_continuousMapIccToLpL_eq hT.le (derivContL n hT u) hx hy

/-- Fundamental theorem of calculus on `[0, T]` relating `derivContL` to the interval integral of
`secondDerivL`. -/
theorem derivContL_sub_eq_integral_secondDerivL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    derivContL n hT u ⟨y, hy⟩ - derivContL n hT u ⟨x, hx⟩ =
      ∫ s in x..y, (secondDerivL n T u : ℝ → Vec n) s :=
  (derivContFun_spec n hT u).2.1 x y hx hy

/-- Classical differentiability within `[0, T]` of the Sobolev continuous representative
`s ↦ evalContL n hT u (Set.projIcc 0 T hT.le s)` with derivative `derivContL n hT u ⟨x, hx⟩`. -/
theorem hasDerivWithinAt_evalContL {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ evalContL n hT u (Set.projIcc 0 T hT.le s))
      (derivContL n hT u ⟨x, hx⟩) (Icc 0 T) x := by
  let f' : ℝ → Vec n := fun s ↦ derivContL n hT u (Set.projIcc 0 T hT.le s)
  have hf'_cont : Continuous f' := (derivContL n hT u).continuous.comp continuous_projIcc
  have hprim : HasDerivAt (fun y ↦ evalContL n hT u ⟨0, left_mem_Icc.mpr hT.le⟩ +
      ∫ s in (0 : ℝ)..y, f' s) (f' x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hf'_cont.intervalIntegrable 0 x)
      (hf'_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf'_cont.continuousAt).const_add
      (evalContL n hT u ⟨0, left_mem_Icc.mpr hT.le⟩)
  have hwithin := hprim.hasDerivWithinAt (s := Icc 0 T)
  have hx_val : f' x = derivContL n hT u ⟨x, hx⟩ := by
    dsimp only [f']
    rw [Set.projIcc_of_mem hT.le hx]
  rw [hx_val] at hwithin
  refine hwithin.congr (fun y hy ↦ ?_) ?_
  · rw [Set.projIcc_of_mem hT.le hy,
      ← evalContL_sub_eq_integral_derivContL hT u (left_mem_Icc.mpr hT.le) hy, add_sub_cancel]
  · rw [Set.projIcc_of_mem hT.le hx,
      ← evalContL_sub_eq_integral_derivContL hT u (left_mem_Icc.mpr hT.le) hx, add_sub_cancel]

/-- Reflection identity for `evalContL` under `reflectH2LIE`: `(Y^T u)(x) = u(T - x)` for all
`x ∈ [0, T]`. -/
@[simp, grind =]
theorem evalContL_reflectH2LIE {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T)
    (x : Icc 0 T) :
    evalContL n hT (reflectH2LIE n T u) x =
      evalContL n hT u ⟨T - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self T x.2.1⟩⟩ := by
  let revMap : C(Icc 0 T, Icc 0 T) :=
    ⟨fun y ↦ ⟨T - y.1, ⟨sub_nonneg.mpr y.2.2, sub_le_self T y.2.1⟩⟩,
      (continuous_const.sub continuous_subtype_val).subtype_mk _⟩
  suffices h : evalContL n hT (reflectH2LIE n T u) = (evalContL n hT u).comp revMap by
    exact congrArg (fun g : C(Icc 0 T, Vec n) ↦ g x) h
  apply continuousMapIccToLpL_injective hT
  rw [continuousMapIccToLpL_evalContL hT, valL_reflectH2LIE]
  apply Lp.ext
  have h1 := coeFn_reflectL2LIE (valL n T u)
  have h2 := ((measurePreserving_sub_left_Ioo T).quasiMeasurePreserving).ae_eq_comp
    (coeFn_valL_ae_eq_evalContL hT u)
  have h3 := MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT.le
    ((evalContL n hT u).comp revMap)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h1, h2, h3] with s hs hs1 hs2 hs3
  have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hTsIcc : T - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  dsimp only [Function.comp_apply] at hs2
  rw [hs1, hs2, hs3]
  simp [revMap, Set.projIcc_of_mem hT.le hsIcc, Set.projIcc_of_mem hT.le hTsIcc]

/-- Reflection identity for `derivContL` under `reflectH2LIE`: `(Y^T u)'(x) = -u'(T - x)` for all
`x ∈ [0, T]`. -/
@[simp, grind =]
theorem derivContL_reflectH2LIE {n : ℕ} {T : ℝ} (hT : 0 < T) (u : IntervalH2 n T)
    (x : Icc 0 T) :
    derivContL n hT (reflectH2LIE n T u) x =
      -derivContL n hT u ⟨T - x.1, ⟨sub_nonneg.mpr x.2.2, sub_le_self T x.2.1⟩⟩ := by
  let revMap : C(Icc 0 T, Icc 0 T) :=
    ⟨fun y ↦ ⟨T - y.1, ⟨sub_nonneg.mpr y.2.2, sub_le_self T y.2.1⟩⟩,
      (continuous_const.sub continuous_subtype_val).subtype_mk _⟩
  suffices h : derivContL n hT (reflectH2LIE n T u) = -((derivContL n hT u).comp revMap) by
    exact congrArg (fun g : C(Icc 0 T, Vec n) ↦ g x) h
  apply continuousMapIccToLpL_injective hT
  rw [continuousMapIccToLpL_derivContL hT, derivL_reflectH2LIE, map_neg]
  congr 1
  apply Lp.ext
  have h1 := coeFn_reflectL2LIE (derivL n T u)
  have h2 := ((measurePreserving_sub_left_Ioo T).quasiMeasurePreserving).ae_eq_comp
    (coeFn_derivL_ae_eq_derivContL hT u)
  have h3 := MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT.le
    ((derivContL n hT u).comp revMap)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h1, h2, h3] with s hs hs1 hs2 hs3
  have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hTsIcc : T - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  dsimp only [Function.comp_apply] at hs2
  rw [hs1, hs2, hs3]
  simp [revMap, Set.projIcc_of_mem hT.le hsIcc, Set.projIcc_of_mem hT.le hTsIcc]

/-- Converse FTC constructor for `IntervalH2 n T` from continuous `u, u' ∈ C([0, T]; ℂ^n)` and
`u'' ∈ L^2((0, T); ℂ^n)` satisfying exact integral identities from `0`. -/
def ofContinuousFTC {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u' : ℝ → Vec n) s)
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    IntervalH2 n T :=
  let uLp := MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u
  let u'Lp := MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u'
  mk uLp u'Lp u''
    (by
      have hint : IntegrableOn (u'Lp : ℝ → Vec n) (Ioo 0 T) volume :=
        (Lp.memLp u'Lp).integrable one_le_two
      refine (((TauCeti.hasWeakLineDerivOn_const (u ⟨0, left_mem_Icc.mpr hT⟩)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint)).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add _))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT u] with x hx hx_ae
      have hxIcc : x ∈ Icc 0 T := Ioo_subset_Icc_self hx
      rw [hx_ae, Set.projIcc_of_mem hT hxIcc]
      exact (eq_add_of_sub_eq' (hu x hxIcc)).symm)
    (by
      have hint : IntegrableOn (u'' : ℝ → Vec n) (Ioo 0 T) volume :=
        (Lp.memLp u'').integrable one_le_two
      refine (((TauCeti.hasWeakLineDerivOn_const (u' ⟨0, left_mem_Icc.mpr hT⟩)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint)).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add _))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT u'] with x hx hx_ae
      have hxIcc : x ∈ Icc 0 T := Ioo_subset_Icc_self hx
      rw [hx_ae, Set.projIcc_of_mem hT hxIcc]
      exact (eq_add_of_sub_eq' (hu' x hxIcc)).symm)

@[simp, grind =]
theorem valL_ofContinuousFTC {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u' : ℝ → Vec n) s)
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    valL n T (ofContinuousFTC hT u u' u'' hu hu') =
      MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u := by
  rfl

@[simp, grind =]
theorem derivL_ofContinuousFTC {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u' : ℝ → Vec n) s)
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    derivL n T (ofContinuousFTC hT u u' u'' hu hu') =
      MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u' := by
  rfl

@[simp, grind =]
theorem secondDerivL_ofContinuousFTC {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u' : ℝ → Vec n) s)
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    secondDerivL n T (ofContinuousFTC hT u u' u'' hu hu') = u'' := by
  rfl

@[simp, grind =]
theorem evalContL_ofContinuousFTC {n : ℕ} {T : ℝ} (hT : 0 < T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT.le⟩ =
        ∫ s in (0 : ℝ)..x, (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le u' : ℝ → Vec n) s)
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT.le⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    evalContL n hT (ofContinuousFTC hT.le u u' u'' hu hu') = u :=
  continuousMapIccToLpL_injective hT <| by
    rw [continuousMapIccToLpL_evalContL hT, valL_ofContinuousFTC]

@[simp, grind =]
theorem derivContL_ofContinuousFTC {n : ℕ} {T : ℝ} (hT : 0 < T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT.le⟩ =
        ∫ s in (0 : ℝ)..x, (MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT.le u' : ℝ → Vec n) s)
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT.le⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    derivContL n hT (ofContinuousFTC hT.le u u' u'' hu hu') = u' :=
  continuousMapIccToLpL_injective hT <| by
    rw [continuousMapIccToLpL_derivContL hT, derivL_ofContinuousFTC]

/-- Variant of `IntervalH2.ofContinuousFTC` with the first FTC integral expressed directly via the
metric-projection extension `s ↦ u' (Set.projIcc 0 T hT s)`. -/
def ofContinuousFTC_projIcc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, u' (Set.projIcc 0 T hT s))
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    IntervalH2 n T :=
  ofContinuousFTC hT u u' u''
    (fun x hx ↦ (hu x hx).trans
      (integral_continuousMapIccToLpL_eq hT u' (left_mem_Icc.mpr hT) hx).symm)
    hu'

@[simp, grind =]
theorem valL_ofContinuousFTC_projIcc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, u' (Set.projIcc 0 T hT s))
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    valL n T (ofContinuousFTC_projIcc hT u u' u'' hu hu') =
      MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u := by
  rfl

@[simp, grind =]
theorem derivL_ofContinuousFTC_projIcc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, u' (Set.projIcc 0 T hT s))
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    derivL n T (ofContinuousFTC_projIcc hT u u' u'' hu hu') =
      MeasureTheory.continuousMapIccToLpL (𝕜 := ℂ) hT u' := by
  rfl

@[simp, grind =]
theorem secondDerivL_ofContinuousFTC_projIcc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc 0 T, Vec n)) (u'' : IntervalL2 n T)
    (hu : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u ⟨x, hx⟩ - u ⟨0, left_mem_Icc.mpr hT⟩ =
        ∫ s in (0 : ℝ)..x, u' (Set.projIcc 0 T hT s))
    (hu' : ∀ (x : ℝ) (hx : x ∈ Icc 0 T),
      u' ⟨x, hx⟩ - u' ⟨0, left_mem_Icc.mpr hT⟩ = ∫ s in (0 : ℝ)..x, (u'' : ℝ → Vec n) s) :
    secondDerivL n T (ofContinuousFTC_projIcc hT u u' u'' hu hu') = u'' := by
  rfl

end IntervalH2

/-! ### 3. Cutoff Potential and Causal Kernel Invariance on $[0, T]$ -/

/-- Zero-extension cutoff of a matrix potential `q` outside `[0, T]`. -/
def cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) : ℝ → Mat n :=
  (Icc 0 T).indicator q

theorem cutoffPotential_def {n : ℕ} (T : ℝ) (q : ℝ → Mat n) :
    cutoffPotential T q = (Icc 0 T).indicator q := by
  rfl

@[simp, grind =]
theorem cutoffPotential_apply {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (x : ℝ) :
    cutoffPotential T q x = (Icc 0 T).indicator q x := by
  rfl

theorem cutoffPotential_of_mem {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {x : ℝ} (hx : x ∈ Icc 0 T) :
    cutoffPotential T q x = q x := by
  rw [cutoffPotential_apply, Set.indicator_of_mem hx]

theorem cutoffPotential_of_notMem {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {x : ℝ} (hx : x ∉ Icc 0 T) :
    cutoffPotential T q x = 0 := by
  rw [cutoffPotential_apply, Set.indicator_of_notMem hx]

theorem qCLM_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (x : ℝ) :
    qCLM (cutoffPotential T q) x = (Icc 0 T).indicator (qCLM q) x := by
  ext v : 1
  by_cases hx : x ∈ Icc 0 T
  · rw [Set.indicator_of_mem hx, qCLM_apply, qCLM_apply, cutoffPotential_of_mem q hx]
  · rw [Set.indicator_of_notMem hx, qCLM_apply, cutoffPotential_of_notMem q hx, map_zero]

theorem qCLM_cutoffPotential_eq_of_mem {n : ℕ} {T : ℝ} (q : ℝ → Mat n)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    qCLM (cutoffPotential T q) x = qCLM q x := by
  rw [qCLM_cutoffPotential, Set.indicator_of_mem hx]

/-- Any finite-horizon $L^2$ potential `IsL2PotentialOn T q` cuts off to a globally locally
summable potential `IsLocallySummablePotential (cutoffPotential T q)`. -/
theorem isLocallySummablePotential_cutoffPotential {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    IsLocallySummablePotential (cutoffPotential T q) := by
  rw [isLocallySummablePotential_iff]
  have hglobal : Integrable (qCLM (cutoffPotential T q)) volume := by
    have heq : qCLM (cutoffPotential T q) = (Icc 0 T).indicator (qCLM q) :=
      funext (qCLM_cutoffPotential T q)
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hq.integrableOn_Icc
  intro R _
  exact hglobal.integrableOn

/-- Cutting off `q` outside `[0, T]` preserves `IsL2PotentialOn T`. -/
theorem isL2PotentialOn_cutoffPotential {n : ℕ} {T : ℝ} {q : ℝ → Mat n}
    (hq : IsL2PotentialOn T q) :
    IsL2PotentialOn T (cutoffPotential T q) := by
  rw [isL2PotentialOn_iff] at hq ⊢
  refine hq.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (qCLM_cutoffPotential_eq_of_mem q (Ioo_subset_Icc_self hx)).symm

/-- Cutting off an almost-everywhere Hermitian potential preserves `IsHermitianPotential`. -/
theorem isHermitianPotential_cutoffPotential {n : ℕ} (T : ℝ) {q : ℝ → Mat n}
    (hq : IsHermitianPotential q) :
    IsHermitianPotential (cutoffPotential T q) := by
  rw [isHermitianPotential_iff] at hq ⊢
  filter_upwards [hq] with x hx
  by_cases hmem : x ∈ Icc 0 T
  · rwa [cutoffPotential_of_mem q hmem]
  · rw [cutoffPotential_of_notMem q hmem]
    exact Matrix.isHermitian_zero

private lemma qCLM_congr_of_eq {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) {s : ℝ} (hs : s ∈ Icc 0 T) :
    qCLM q₁ s = qCLM q₂ s := by
  ext v
  rw [qCLM_apply, qCLM_apply, hq s hs]

private lemma uIcc_mem_of_le {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ uIcc a b) : s ∈ Icc a b := by
  rwa [uIcc_of_le hab] at hs

/-- Causal invariance of `vZeroOp` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vZeroOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vZeroOp q₁ ξ η = vZeroOp q₂ ξ η := by
  rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
  rw [vZeroOp_def, vZeroOp_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' := uIcc_mem_of_le (by linarith : ξ / 2 ≤ η / 2) hs
  exact qCLM_congr_of_eq hq ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

/-- Causal invariance of all Neumann iterates `vIterOp` on `charTri (2 * T)` for potentials
agreeing on `[0, T]`. -/
theorem vIterOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) :
    ∀ (k : ℕ) {ξ η : ℝ}, (ξ, η) ∈ charTri (2 * T) → vIterOp q₁ k ξ η = vIterOp q₂ k ξ η
  | 0, _, _, hξη => vZeroOp_congr hq hξη
  | k + 1, ξ, η, hξη => by
    rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
    change vStepOp q₁ (vIterOp q₁ k) ξ η = vStepOp q₂ (vIterOp q₂ k) ξ η
    rw [vStepOp_def, vStepOp_def]
    congr 1
    refine intervalIntegral.integral_congr fun ξ₁ hξ₁ ↦ ?_
    have hξ₁' := uIcc_mem_of_le hξ hξ₁
    refine intervalIntegral.integral_congr fun η₁ hη₁ ↦ ?_
    have hη₁' := uIcc_mem_of_le hξη' hη₁
    rw [qCLM_congr_of_eq hq ⟨by linarith [hξ₁'.2, hη₁'.1], by linarith [hξ₁'.1, hη₁'.2]⟩,
      vIterOp_congr hq k ⟨hξ₁'.1, hξ₁'.2.trans hη₁'.1, hη₁'.2.trans hη⟩]

/-- Causal invariance of `vOp` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vOp q₁ ξ η = vOp q₂ ξ η := by
  rw [vOp_def, vOp_def]
  exact tsum_congr fun k ↦ vIterOp_congr hq k hξη

/-- Causal invariance of `vtOp` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vtOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtOp q₁ ξ η = vtOp q₂ ξ η := by
  rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
  rw [vtOp_def, vtOp_def, vStepOp_def, vStepOp_def]
  congr 1
  refine intervalIntegral.integral_congr fun ξ₁ hξ₁ ↦ ?_
  have hξ₁' := uIcc_mem_of_le hξ hξ₁
  refine intervalIntegral.integral_congr fun η₁ hη₁ ↦ ?_
  have hη₁' := uIcc_mem_of_le hξη' hη₁
  rw [qCLM_congr_of_eq hq ⟨by linarith [hξ₁'.2, hη₁'.1], by linarith [hξ₁'.1, hη₁'.2]⟩,
    vOp_congr hq ⟨hξ₁'.1, hξ₁'.2.trans hη₁'.1, hη₁'.2.trans hη⟩]

/-- Causal invariance of `vtXi` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vtXi_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtXi q₁ ξ η = vtXi q₂ ξ η := by
  rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
  rw [vtXi_def, vtXi_def]
  congr 2
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' := uIcc_mem_of_le (by linarith : (0 : ℝ) ≤ (η - ξ) / 2) hτ
    rw [qCLM_congr_of_eq hq ⟨hτ'.1, by linarith [hτ'.2]⟩,
      vOp_congr hq ⟨hξ, by linarith [hτ'.1], by linarith [hτ'.2]⟩]
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' := uIcc_mem_of_le (by linarith : (0 : ℝ) ≤ ξ / 2) hτ
    rw [qCLM_congr_of_eq hq ⟨hτ'.1, by linarith [hτ'.2]⟩,
      vOp_congr hq ⟨by linarith [hτ'.2], by linarith [hτ'.1], hξη'.trans hη⟩]

/-- Causal invariance of `vtEta` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vtEta_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtEta q₁ ξ η = vtEta q₂ ξ η := by
  rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
  rw [vtEta_def, vtEta_def]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' := uIcc_mem_of_le (by linarith : (η - ξ) / 2 ≤ η / 2) hτ
  rw [qCLM_congr_of_eq hq ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩,
    vOp_congr hq ⟨by linarith [hτ'.2], by linarith [hτ'.1], hη⟩]

/-- Causal invariance of `vXiEta` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vXiEta_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vXiEta q₁ ξ η = vXiEta q₂ ξ η := by
  rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
  rw [vXiEta_def, vXiEta_def, qCLM_congr_of_eq hq ⟨by linarith, by linarith⟩,
    vOp_congr hq ⟨hξ, hξη', hη⟩]

private lemma double_piece1_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ b : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξ : 0 ≤ ξ) (hb : 0 ≤ b) (hξb : ξ + 2 * b ≤ 2 * T) :
    (∫ τ in (0 : ℝ)..b, (qCLM q₁ τ).comp
      ((∫ σ in (0 : ℝ)..τ, (qCLM q₁ σ).comp (vOp q₁ ξ (ξ + 2 * σ))) -
        (∫ σ in (0 : ℝ)..(ξ / 2), (qCLM q₁ σ).comp (vOp q₁ (ξ - 2 * σ) ξ)) +
        ∫ σ in τ..(τ + ξ / 2),
          (qCLM q₁ σ).comp (vOp q₁ (ξ + 2 * τ - 2 * σ) (ξ + 2 * τ)))) =
    ∫ τ in (0 : ℝ)..b, (qCLM q₂ τ).comp
      ((∫ σ in (0 : ℝ)..τ, (qCLM q₂ σ).comp (vOp q₂ ξ (ξ + 2 * σ))) -
        (∫ σ in (0 : ℝ)..(ξ / 2), (qCLM q₂ σ).comp (vOp q₂ (ξ - 2 * σ) ξ)) +
        ∫ σ in τ..(τ + ξ / 2),
          (qCLM q₂ σ).comp (vOp q₂ (ξ + 2 * τ - 2 * σ) (ξ + 2 * τ))) := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' := uIcc_mem_of_le hb hτ
  rw [qCLM_congr_of_eq hq ⟨hτ'.1, by linarith [hτ'.2]⟩]
  congr 1; congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      have hσ' := uIcc_mem_of_le hτ'.1 hσ
      rw [qCLM_congr_of_eq hq ⟨hσ'.1, by linarith [hσ'.2, hτ'.2]⟩,
        vOp_congr hq ⟨hξ, by linarith [hσ'.1], by linarith [hσ'.2, hτ'.2]⟩]
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      have hσ' := uIcc_mem_of_le (by linarith : (0 : ℝ) ≤ ξ / 2) hσ
      rw [qCLM_congr_of_eq hq ⟨hσ'.1, by linarith [hσ'.2]⟩,
        vOp_congr hq ⟨by linarith [hσ'.2], by linarith [hσ'.1], by linarith⟩]
  · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ' := uIcc_mem_of_le (by linarith : τ ≤ τ + ξ / 2) hσ
    rw [qCLM_congr_of_eq hq ⟨by linarith [hτ'.1, hσ'.1], by linarith [hσ'.2, hτ'.2]⟩,
      vOp_congr hq ⟨by linarith [hσ'.2], by linarith [hτ'.1, hσ'.1], by linarith [hτ'.2]⟩]

private lemma double_piece2_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξ : 0 ≤ ξ) (hξT : ξ ≤ 2 * T) :
    (∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q₁ τ).comp
      ((∫ σ in (0 : ℝ)..(ξ / 2 - τ),
          (qCLM q₁ σ).comp (vOp q₁ (ξ - 2 * τ - 2 * σ) (ξ - 2 * τ))) -
        (∫ σ in (0 : ℝ)..τ, (qCLM q₁ σ).comp (vOp q₁ (ξ - 2 * τ) (ξ - 2 * τ + 2 * σ))) -
        ∫ σ in τ..(ξ / 2), (qCLM q₁ σ).comp (vOp q₁ (ξ - 2 * σ) ξ))) =
    ∫ τ in (0 : ℝ)..(ξ / 2), (qCLM q₂ τ).comp
      ((∫ σ in (0 : ℝ)..(ξ / 2 - τ),
          (qCLM q₂ σ).comp (vOp q₂ (ξ - 2 * τ - 2 * σ) (ξ - 2 * τ))) -
        (∫ σ in (0 : ℝ)..τ, (qCLM q₂ σ).comp (vOp q₂ (ξ - 2 * τ) (ξ - 2 * τ + 2 * σ))) -
        ∫ σ in τ..(ξ / 2), (qCLM q₂ σ).comp (vOp q₂ (ξ - 2 * σ) ξ)) := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' := uIcc_mem_of_le (by linarith : (0 : ℝ) ≤ ξ / 2) hτ
  rw [qCLM_congr_of_eq hq ⟨hτ'.1, by linarith [hτ'.2]⟩]
  congr 1; congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      have hσ' := uIcc_mem_of_le (by linarith [hτ'.2] : (0 : ℝ) ≤ ξ / 2 - τ) hσ
      rw [qCLM_congr_of_eq hq ⟨hσ'.1, by linarith [hσ'.2, hτ'.1]⟩,
        vOp_congr hq ⟨by linarith [hσ'.2], by linarith [hσ'.1], by linarith [hτ'.1]⟩]
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      have hσ' := uIcc_mem_of_le hτ'.1 hσ
      rw [qCLM_congr_of_eq hq ⟨hσ'.1, by linarith [hσ'.2, hτ'.2]⟩,
        vOp_congr hq ⟨by linarith [hτ'.2], by linarith [hσ'.1], by linarith [hσ'.2]⟩]
  · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ' := uIcc_mem_of_le hτ'.2 hσ
    rw [qCLM_congr_of_eq hq ⟨by linarith [hτ'.1, hσ'.1], by linarith [hσ'.2]⟩,
      vOp_congr hq ⟨by linarith [hσ'.2], by linarith [hτ'.1, hσ'.1], hξT⟩]

private lemma double_piece3_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T a η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (ha : 0 ≤ a) (haη : a ≤ η / 2) (hηT : η ≤ 2 * T) :
    (∫ τ in a..(η / 2), (qCLM q₁ τ).comp
      ((∫ σ in (0 : ℝ)..τ, (qCLM q₁ σ).comp (vOp q₁ (η - 2 * τ) (η - 2 * τ + 2 * σ))) -
        (∫ σ in (0 : ℝ)..(η / 2 - τ),
          (qCLM q₁ σ).comp (vOp q₁ (η - 2 * τ - 2 * σ) (η - 2 * τ))) +
        ∫ σ in τ..(η / 2), (qCLM q₁ σ).comp (vOp q₁ (η - 2 * σ) η))) =
    ∫ τ in a..(η / 2), (qCLM q₂ τ).comp
      ((∫ σ in (0 : ℝ)..τ, (qCLM q₂ σ).comp (vOp q₂ (η - 2 * τ) (η - 2 * τ + 2 * σ))) -
        (∫ σ in (0 : ℝ)..(η / 2 - τ),
          (qCLM q₂ σ).comp (vOp q₂ (η - 2 * τ - 2 * σ) (η - 2 * τ))) +
        ∫ σ in τ..(η / 2), (qCLM q₂ σ).comp (vOp q₂ (η - 2 * σ) η)) := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' := uIcc_mem_of_le haη hτ
  rw [qCLM_congr_of_eq hq ⟨ha.trans hτ'.1, by linarith [hτ'.2]⟩]
  congr 1; congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      have hσ' := uIcc_mem_of_le (ha.trans hτ'.1) hσ
      rw [qCLM_congr_of_eq hq ⟨hσ'.1, by linarith [hσ'.2, hτ'.2]⟩,
        vOp_congr hq ⟨by linarith [hτ'.2], by linarith [hσ'.1], by linarith [hσ'.2]⟩]
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      have hσ' := uIcc_mem_of_le (by linarith [hτ'.2] : (0 : ℝ) ≤ η / 2 - τ) hσ
      rw [qCLM_congr_of_eq hq ⟨hσ'.1, by linarith [hσ'.2, ha, hτ'.1]⟩,
        vOp_congr hq ⟨by linarith [hσ'.2], by linarith [hσ'.1], by linarith [ha, hτ'.1]⟩]
  · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ' := uIcc_mem_of_le hτ'.2 hσ
    rw [qCLM_congr_of_eq hq ⟨by linarith [ha, hτ'.1, hσ'.1], by linarith [hσ'.2]⟩,
      vOp_congr hq ⟨by linarith [hσ'.2], by linarith [ha, hτ'.1, hσ'.1], hηT⟩]

/-- Causal invariance of `vtXiXi` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vtXiXi_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtXiXi q₁ ξ η = vtXiXi q₂ ξ η := by
  rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
  rw [vtXiXi_def, vtXiXi_def,
    qCLM_congr_of_eq hq ⟨by linarith, by linarith⟩,
    vOp_congr hq ⟨hξ, hξη', hη⟩,
    qCLM_congr_of_eq hq ⟨by linarith, by linarith⟩,
    vOp_congr hq ⟨le_rfl, hξ, hξη'.trans hη⟩,
    double_piece1_congr hq hξ (by linarith) (by linarith),
    double_piece2_congr hq hξ (hξη'.trans hη)]
  congr 2; congr 1
  congr 1
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' := uIcc_mem_of_le (by linarith : (0 : ℝ) ≤ (η - ξ) / 2) hτ
    rw [qCLM_congr_of_eq hq ⟨hτ'.1, by linarith [hτ'.2]⟩,
      qCLM_congr_of_eq hq ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩]
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' := uIcc_mem_of_le (by linarith : (0 : ℝ) ≤ ξ / 2) hτ
    rw [qCLM_congr_of_eq hq ⟨hτ'.1, by linarith [hτ'.2]⟩,
      qCLM_congr_of_eq hq ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩]

/-- Causal invariance of `vtEtaEta` on `charTri (2 * T)` for potentials agreeing on `[0, T]`. -/
theorem vtEtaEta_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T ξ η : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtEtaEta q₁ ξ η = vtEtaEta q₂ ξ η := by
  rcases hξη with ⟨hξ, hξη', hη⟩; dsimp only at hξ hξη' hη
  rw [vtEtaEta_def, vtEtaEta_def,
    qCLM_congr_of_eq hq ⟨by linarith, by linarith⟩,
    vOp_congr hq ⟨hξ, hξη', hη⟩,
    qCLM_congr_of_eq hq ⟨by linarith, by linarith⟩,
    vOp_congr hq ⟨le_rfl, hξ.trans hξη', hη⟩,
    double_piece3_congr hq (by linarith) (by linarith) hη]
  congr 2; congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' := uIcc_mem_of_le (by linarith : (η - ξ) / 2 ≤ η / 2) hτ
  rw [qCLM_congr_of_eq hq ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩,
    qCLM_congr_of_eq hq ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩]

/-- Causal invariance of `wZeroOp` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wZeroOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wZeroOp q₁ x t = wZeroOp q₂ x t := by
  rw [wZeroOp_def, wZeroOp_def]
  exact vZeroOp_congr hq (spacetimeTri_mapsTo_charTri T hxt)

/-- Causal invariance of `wtOp` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wtOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wtOp q₁ x t = wtOp q₂ x t := by
  rw [wtOp_def, wtOp_def]
  exact vtOp_congr hq (spacetimeTri_mapsTo_charTri T hxt)

/-- Causal invariance of `wOp` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wOp q₁ x t = wOp q₂ x t := by
  rw [wOp_def, wOp_def]
  exact vOp_congr hq (spacetimeTri_mapsTo_charTri T hxt)

/-- Causal invariance of `wtT` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wtT_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wtT q₁ x t = wtT q₂ x t := by
  rw [wtT_def, wtT_def, vtXi_congr hq (spacetimeTri_mapsTo_charTri T hxt),
    vtEta_congr hq (spacetimeTri_mapsTo_charTri T hxt)]

/-- Causal invariance of `wtX` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wtX_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wtX q₁ x t = wtX q₂ x t := by
  rw [wtX_def, wtX_def, vtXi_congr hq (spacetimeTri_mapsTo_charTri T hxt),
    vtEta_congr hq (spacetimeTri_mapsTo_charTri T hxt)]

/-- Causal invariance of `wHatOp` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wHatOp_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wHatOp q₁ x t = wHatOp q₂ x t := by
  rcases hxt with ⟨hx, hxt', htT⟩; dsimp only at hx hxt' htT
  rw [wHatOp_def, wHatOp_def,
    double_piece1_congr hq (by linarith) hx (by linarith),
    double_piece2_congr hq (by linarith) (by linarith),
    double_piece3_congr hq hx (by linarith) (by linarith)]

/-- Causal invariance of `wtTT` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wtTT_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wtTT q₁ x t = wtTT q₂ x t := by
  have hchar := spacetimeTri_mapsTo_charTri T hxt
  rw [wtTT_def, wtTT_def, vtXiXi_congr hq hchar, vtEtaEta_congr hq hchar, vXiEta_congr hq hchar]

/-- Causal invariance of `wtXX` on `spacetimeTri T` for potentials agreeing on `[0, T]`. -/
theorem wtXX_congr {n : ℕ} {q₁ q₂ : ℝ → Mat n} {T x t : ℝ}
    (hq : ∀ s ∈ Icc 0 T, q₁ s = q₂ s) (hxt : (x, t) ∈ spacetimeTri T) :
    wtXX q₁ x t = wtXX q₂ x t := by
  rw [wtXX_def, wtXX_def, wtTT_congr hq hxt,
    qCLM_congr_of_eq hq ⟨hxt.1, hxt.2.1.trans hxt.2.2⟩, wOp_congr hq hxt]

theorem vZeroOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vZeroOp (cutoffPotential T q) ξ η = vZeroOp q ξ η :=
  vZeroOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem vIterOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (k : ℕ) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vIterOp (cutoffPotential T q) k ξ η = vIterOp q k ξ η :=
  vIterOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) k hξη

theorem vOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vOp (cutoffPotential T q) ξ η = vOp q ξ η :=
  vOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem vtOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtOp (cutoffPotential T q) ξ η = vtOp q ξ η :=
  vtOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem vtXi_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtXi (cutoffPotential T q) ξ η = vtXi q ξ η :=
  vtXi_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem vtEta_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtEta (cutoffPotential T q) ξ η = vtEta q ξ η :=
  vtEta_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem vXiEta_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vXiEta (cutoffPotential T q) ξ η = vXiEta q ξ η :=
  vXiEta_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem vtXiXi_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtXiXi (cutoffPotential T q) ξ η = vtXiXi q ξ η :=
  vtXiXi_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem vtEtaEta_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {ξ η : ℝ}
    (hξη : (ξ, η) ∈ charTri (2 * T)) :
    vtEtaEta (cutoffPotential T q) ξ η = vtEtaEta q ξ η :=
  vtEtaEta_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hξη

theorem wZeroOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wZeroOp (cutoffPotential T q) x t = wZeroOp q x t :=
  wZeroOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

theorem wtOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wtOp (cutoffPotential T q) x t = wtOp q x t :=
  wtOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

theorem wOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wOp (cutoffPotential T q) x t = wOp q x t :=
  wOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

theorem wtT_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wtT (cutoffPotential T q) x t = wtT q x t :=
  wtT_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

theorem wtX_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wtX (cutoffPotential T q) x t = wtX q x t :=
  wtX_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

theorem wHatOp_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wHatOp (cutoffPotential T q) x t = wHatOp q x t :=
  wHatOp_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

theorem wtTT_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wtTT (cutoffPotential T q) x t = wtTT q x t :=
  wtTT_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

theorem wtXX_cutoffPotential {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeTri T) :
    wtXX (cutoffPotential T q) x t = wtXX q x t :=
  wtXX_congr (fun _ hs ↦ cutoffPotential_of_mem q hs) hxt

end Papers.arxiv_2503_09397
