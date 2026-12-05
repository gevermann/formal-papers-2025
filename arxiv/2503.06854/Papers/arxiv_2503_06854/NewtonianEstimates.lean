module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "On the
   system of $2$-D elastic waves with critical space dependent damping", arXiv:2503.06854,
   https://arxiv.org/abs/2503.06854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ElasticWave.Basic
public import PaperLib.Analysis.PDE.ElasticWave.NewtonianPotential
public import PaperLib.Analysis.PDE.ElasticWave.TimeAntideriv
public import Papers.arxiv_2503_06854.MultiplierEstimates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Newtonian Potential Estimates and Log Growth Bounds (`arXiv:2503.06854`)

Auxiliary two-dimensional Newtonian potential `h(x)` solving `-Δ h = u₁ + V u₀`, far-field and
near-field gradient estimates (Lemmas 2.5–2.8), the low-frequency `L²` + damping dissipation bound
(Proposition 2.1), and the undamped logarithmic `L²` growth bound (Theorem 1.2).

## Main declarations

- `Papers.arxiv_2503_06854.newtonPotentialAux`,
  `Papers.arxiv_2503_06854.localizedNewtonGradEnergy`
- `Papers.arxiv_2503_06854.lemma_2_5`,
  `Papers.arxiv_2503_06854.lemma_2_6`,
  `Papers.arxiv_2503_06854.lemma_2_7_exact`,
  `Papers.arxiv_2503_06854.lemma_2_7`,
  `Papers.arxiv_2503_06854.lemma_2_8`
- `Papers.arxiv_2503_06854.proposition_2_1_of_half_le`,
  `Papers.arxiv_2503_06854.proposition_2_1`,
  `Papers.arxiv_2503_06854.theorem_1_2`

## Source correspondence

`Ruy-Ryo-2025-April_10.tex` (`arXiv:2503.06854`, lines 126–134,
248–398): Theorem 1.2, auxiliary Poisson potential `(2.15)`–`(2.16)`, Lemma 2.5, Lemma 2.6,
localized gradient
energy `(2.22)`, Lemma 2.7, Lemma 2.8, and
Proposition 2.1.

## Formalization Notes

In `(2.25)` and Lemma 2.7, dropping `-log(2L)` assumes `L ≥ 1/2`;
when `0 < L < 1/2`, `-log(2L) > 0`. Both the exact `log(2L + b t) - log(2L)` bound
(`lemma_2_7_exact`) and the `1 / 2 ≤ L` bound (`lemma_2_7`) are proved. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06854

open PaperLib.Elasticity Elasticity Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private def sourceTerm (V : E2 → ℝ) (u₀ u₁ : E2 → E2) (y : E2) : E2 :=
  u₁ y + V y • u₀ y

private lemma contDiff_sourceTerm {V : E2 → ℝ} (hV : ContDiff ℝ ∞ V)
    {L : ℝ} {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁) :
    ContDiff ℝ ∞ (sourceTerm V u₀ u₁) :=
  hsupp.contDiff_u₁.add (hV.smul hsupp.contDiff_u₀)

private lemma support_sourceTerm (V : E2 → ℝ) {L : ℝ} {u₀ u₁ : E2 → E2}
    (hsupp : HasInitialSupportRadius L u₀ u₁) {y : E2} (hy : L < ‖y‖) :
    sourceTerm V u₀ u₁ y = 0 := by
  simp [sourceTerm, (hsupp.vanish hy).1, (hsupp.vanish hy).2]

private lemma hasCompactSupport_sourceTerm (V : E2 → ℝ) {L : ℝ}
    {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁) :
    HasCompactSupport (sourceTerm V u₀ u₁) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L) fun y hy ↦ ?_
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact hy (support_sourceTerm V hsupp hnot)

/-- Auxiliary two-dimensional vector Newtonian potential `h(x)` defined in `(2.15)`: `h(x) =
-(2π)⁻¹ ∫ log ‖x - y‖ (u₁(y) + V(y) u₀(y)) dy`. -/
def newtonPotentialAux (V : E2 → ℝ) (u₀ u₁ : E2 → E2) : E2 → E2 :=
  planarVectorNewtonianPotential (sourceTerm V u₀ u₁)

/-- Smoothness of the auxiliary potential `h ∈ C^∞(ℝ²; ℝ²)`. -/
theorem contDiff_newtonPotentialAux {L : ℝ} {V : E2 → ℝ} (hV : ContDiff ℝ ∞ V)
    {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁) :
    ContDiff ℝ ∞ (newtonPotentialAux V u₀ u₁) :=
  contDiff_planarVectorNewtonianPotential (contDiff_sourceTerm hV hsupp)
    (hasCompactSupport_sourceTerm V hsupp)

/-- Classical Poisson identity `(2.16)`: `-Δ h(x) = u₁(x) + V(x) u₀(x)`. -/
theorem laplacian_newtonPotentialAux {L : ℝ} {V : E2 → ℝ} (hV : ContDiff ℝ ∞ V)
    {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁) (x : E2) :
    Δ (newtonPotentialAux V u₀ u₁) x = -(u₁ x + V x • u₀ x) :=
  laplacian_planarVectorNewtonianPotential
    ((contDiff_sourceTerm hV hsupp).of_le (by simp))
    (hasCompactSupport_sourceTerm V hsupp) x

/-- **Lemma 2.5.** Far-field gradient decay of the auxiliary Newtonian potential
`h(x)` for `2 * L ≤ ‖x‖`:
`‖x‖^2 * gradNormSq h x ≤ (2 / π^2) * (∫ y, ‖u₁ y + V y • u₀ y‖)^2`. -/
theorem lemma_2_5 {L : ℝ} (hL : 0 ≤ L) {V : E2 → ℝ} (hV : ContDiff ℝ ∞ V)
    {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁)
    {x : E2} (hx : 2 * L ≤ ‖x‖) :
    ‖x‖ ^ 2 * gradNormSq (newtonPotentialAux V u₀ u₁) x ≤
      (2 / Real.pi ^ 2) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := by
  rw [newtonPotentialAux, gradNormSq_def]
  exact sum_norm_grad_sq_planarVectorNewtonianPotential_le
    ((contDiff_sourceTerm hV hsupp).of_le (by simp)) hL
    (fun y ↦ support_sourceTerm V hsupp (y := y)) hx

/-- **Lemma 2.6.** Pairing `u₁ + V u₀` with the time antiderivative
`v(t, x) = ∫_0^t u(s, x) ds` via `-Δ h = u₁ + V u₀`, Green's identity, finite speed of
propagation (`supp v(t, ·) ⊆ closedBall 0 (2L + b t)`), and Cauchy–Schwarz/Young's inequality. -/
theorem lemma_2_6 {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    |∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ| ≤
      (1 / (4 * ε)) *
        (∫ x in Metric.closedBall (0 : E2) (2 * L + b * t),
          gradNormSq (newtonPotentialAux V u₀ u₁) x) +
        ε * ∫ x, gradNormSq (timeAntideriv u t) x := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let h := newtonPotentialAux V u₀ u₁
  let v := timeAntideriv u t
  let B : Set E2 := Metric.closedBall 0 (2 * L + b * t)
  have hh_cd : ContDiff ℝ ∞ h := contDiff_newtonPotentialAux hV_cd hsupp
  have hv_cd : ContDiff ℝ ∞ v :=
    contDiff_slice (contDiff_uncurry_timeAntideriv hcauchy.toSolution.contDiff) t
  have hv_zero_out : ∀ x, 2 * L + b * t < ‖x‖ → v x = 0 := fun x hx ↦
    eq_zero_timeAntideriv_of_lt_norm_nonneg ha hab hV_cd.continuous hV_nonneg hcauchy
      (fun _ hy ↦ hsupp.vanish hy) ht (by linarith)
  have hv_cs : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * L + b * t))
      fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (hv_zero_out x hnot)
  have hgradv_zero_out : ∀ x, x ∉ B → gradNormSq v x = 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hev : v =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hv_zero_out y hy
    rw [gradNormSq_eq_zero_iff_fderiv (hv_cd.differentiable (by simp) x), hev.fderiv_eq]
    simp
  have hinner_eq : ∫ x, ⟪u₁ x + V x • u₀ x, v x⟫_ℝ = ∫ x in B, gradInner h v x := by
    have hpt : (fun x ↦ ⟪u₁ x + V x • u₀ x, v x⟫_ℝ) = fun x ↦ -⟪Δ h x, v x⟫_ℝ := by
      ext x
      rw [laplacian_newtonPotentialAux hV_cd hsupp x, inner_neg_left, neg_neg]
    rw [hpt, integral_neg,
      integral_inner_laplacian_eq_neg_integral_gradInner (hh_cd.of_le (by simp))
        (hv_cd.of_le (by simp)) hv_cs, neg_neg,
      ← integral_indicator measurableSet_closedBall]
    congr 1; ext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hgv := (gradNormSq_eq_zero_iff v x).mp (hgradv_zero_out x hx)
      simp [gradInner_def, hgv]
  have h_abs_int : |∫ x, ⟪u₁ x + V x • u₀ x, v x⟫_ℝ| ≤ ∫ x in B, |gradInner h v x| := by
    rw [hinner_eq]
    exact abs_integral_le_integral_abs
  have h_pt_bound : ∀ x ∈ B,
      |gradInner h v x| ≤ (1 / (4 * ε)) * gradNormSq h x + ε * gradNormSq v x := by
    intro x _
    set α := gradInner h v x
    set A := gradNormSq h x
    set G := gradNormSq v x
    have hA_nn : 0 ≤ A := gradNormSq_nonneg h x
    have hG_nn : 0 ≤ G := gradNormSq_nonneg v x
    have hcs : α ^ 2 ≤ A * G := gradInner_sq_le h v x
    set R := (1 / (4 * ε)) * A + ε * G
    have hR_nn : 0 ≤ R := by positivity
    have hsq : α ^ 2 ≤ R ^ 2 := by
      have hid : R ^ 2 - A * G = ((1 / (4 * ε)) * A - ε * G) ^ 2 := by
        dsimp only [R]; field_simp [hε.ne']; ring
      nlinarith [sq_nonneg ((1 / (4 * ε)) * A - ε * G)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hR_nn)
  have hgi_cont : Continuous (gradInner h v) := by
    have h1Top : (1 : ℕ∞ω) ≤ ∞ := by norm_num
    have heq : gradInner h v = fun x ↦
        ∑ i : Fin 2, ⟪gradient (fun y ↦ h y i) x, gradient (fun y ↦ v y i) x⟫_ℝ :=
      funext fun x ↦ gradInner_def h v x
    rw [heq]
    simp_rw [Fin.sum_univ_two]
    have hc : ∀ i : Fin 2, Continuous
        (fun x ↦ ⟪gradient (fun y ↦ h y i) x, gradient (fun y ↦ v y i) x⟫_ℝ) := fun i ↦ by
      have hhi : ContDiff ℝ 1 (fun y ↦ h y i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hh_cd).of_le h1Top
      have hvi : ContDiff ℝ 1 (fun y ↦ v y i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv_cd).of_le h1Top
      exact ((InnerProductSpace.toDual ℝ E2).symm.continuous.comp
        (hhi.continuous_fderiv one_ne_zero)).inner
        ((InnerProductSpace.toDual ℝ E2).symm.continuous.comp
          (hvi.continuous_fderiv one_ne_zero))
    exact (hc 0).add (hc 1)
  have hint_abs_B : IntegrableOn (fun x ↦ |gradInner h v x|) B :=
    hgi_cont.abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * L + b * t))
  have hint_h_B : IntegrableOn (fun x ↦ (1 / (4 * ε)) * gradNormSq h x) B :=
    (continuous_const.mul (contDiff_gradNormSq hh_cd).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * L + b * t))
  have hint_v_B : IntegrableOn (fun x ↦ ε * gradNormSq v x) B :=
    (continuous_const.mul (contDiff_gradNormSq hv_cd).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * L + b * t))
  have hint_v_all : Integrable (fun x ↦ ε * gradNormSq v x) volume := by
    refine (continuous_const.mul (contDiff_gradNormSq
      hv_cd).continuous).integrable_of_hasCompactSupport
      (hv_cs.mono' fun x hx ↦ ?_)
    by_contra hxn; apply hx
    have h0 : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
    have hgv0 : gradNormSq v x = 0 := by
      rw [gradNormSq_eq_zero_iff_fderiv (hv_cd.differentiable (by simp) x), h0.fderiv_eq]; simp
    simp [hgv0]
  have hmono_B : ∫ x in B, |gradInner h v x| ≤
      (1 / (4 * ε)) * (∫ x in B, gradNormSq h x) + ε * ∫ x in B, gradNormSq v x := by
    have h1 := setIntegral_mono_on hint_abs_B (hint_h_B.add hint_v_B) measurableSet_closedBall
      h_pt_bound
    simp only [Pi.add_apply] at h1
    rw [integral_add hint_h_B hint_v_B, integral_const_mul, integral_const_mul] at h1
    exact h1
  have hset_le : ∫ x in B, gradNormSq v x ≤ ∫ x, gradNormSq v x := by
    have hint_gv : Integrable (gradNormSq v) volume := by
      simpa [hε.ne'] using hint_v_all.const_mul ε⁻¹
    exact setIntegral_le_integral hint_gv (.of_forall fun x ↦ gradNormSq_nonneg v x)
  have hmul_le := mul_le_mul_of_nonneg_left hset_le hε.le
  dsimp only [h, v, B] at h_abs_int hmono_B hmul_le
  linarith

/-- Localized Newtonian potential gradient energy `I_h := ∫_{|x| ≤ 2L} |∇ h(x)|^2 dx`
defined in `(2.22)`. -/
def localizedNewtonGradEnergy (V : E2 → ℝ) (u₀ u₁ : E2 → E2) (L : ℝ) : ℝ :=
  ∫ x in Metric.closedBall (0 : E2) (2 * L), gradNormSq (newtonPotentialAux V u₀ u₁) x

/-- **Lemma 2.7 (exact logarithmic difference `(2.23)`–`(2.24)`).** For all `L > 0`, `b ≥ 0`,
and `t ≥ 0`:
`∫_{|x| ≤ 2L + b t} |∇ h(x)|^2 dx ≤ I_h + (4 / π) ‖u₁ + V u₀‖_{L¹}^2 (log(2L + b t) - log(2L))`. -/
theorem lemma_2_7_exact {b L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V)
    {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Metric.closedBall (0 : E2) (2 * L + b * t),
        gradNormSq (newtonPotentialAux V u₀ u₁) x ≤
      localizedNewtonGradEnergy V u₀ u₁ L +
        (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
          (Real.log (2 * L + b * t) - Real.log (2 * L)) := by
  let h := newtonPotentialAux V u₀ u₁
  let B₁ : Set E2 := Metric.closedBall 0 (2 * L)
  let A' : Set E2 := {x : E2 | 2 * L < ‖x‖ ∧ ‖x‖ ≤ 2 * L + b * t}
  let A : Set E2 := {x : E2 | 2 * L ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L + b * t}
  let B₂ : Set E2 := Metric.closedBall 0 (2 * L + b * t)
  have hh_cd : ContDiff ℝ ∞ h := contDiff_newtonPotentialAux hV_cd hsupp
  have hB₂_eq : B₂ = B₁ ∪ A' := by
    ext x
    simp only [B₂, B₁, A', Metric.mem_closedBall, dist_zero_right, mem_union, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases hle : ‖x‖ ≤ 2 * L
      · exact Or.inl hle
      · push Not at hle; exact Or.inr ⟨hle, hx⟩
    · rintro (hx | ⟨_, hx⟩)
      · nlinarith
      · exact hx
  have hdisj : Disjoint B₁ A' := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx1
    linarith [hx2.1]
  have hint_B₁ : IntegrableOn (gradNormSq h) B₁ :=
    (contDiff_gradNormSq hh_cd).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * L))
  have hint_A' : IntegrableOn (gradNormSq h) A' :=
    ((contDiff_gradNormSq hh_cd).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * L + b * t))).mono_set fun _ hx ↦
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2)
  have hsplit : ∫ x in B₂, gradNormSq h x =
      localizedNewtonGradEnergy V u₀ u₁ L + ∫ x in A', gradNormSq h x := by
    rw [hB₂_eq, setIntegral_union hdisj
      ((measurableSet_lt continuous_const.measurable continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable continuous_const.measurable))
      hint_B₁ hint_A']
    rfl
  have hA'_le : ∫ x in A', gradNormSq h x ≤ ∫ x in A, gradNormSq h x :=
    setIntegral_mono_set
      ((contDiff_gradNormSq hh_cd).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * L + b * t)) |>.mono_set fun _ hx ↦
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2))
      (.of_forall fun x ↦ gradNormSq_nonneg h x)
      (Eventually.of_forall fun _ hx ↦ ⟨hx.1.le, hx.2⟩)
  have hann := integral_annulus_grad_sq_planarVectorNewtonianPotential_le
    ((contDiff_sourceTerm hV_cd hsupp).of_le (by simp)) (R := 2 * L + b * t) hL (by nlinarith)
    (fun y ↦ support_sourceTerm (L := L) V hsupp (y := y))
  have hann' : ∫ x in A, gradNormSq h x ≤
      (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
        (Real.log (2 * L + b * t) - Real.log (2 * L)) := by
    dsimp only [h, newtonPotentialAux, A]
    simp_rw [gradNormSq_def]
    exact hann
  dsimp only [h, A] at hsplit hA'_le hann'; linarith

/-- **Lemma 2.7.** Under `1 / 2 ≤ L` (so `0 ≤ log(2L)`), dropping `-log(2L)`
gives `∫_{|x| ≤ 2L + b t} |∇ h(x)|^2 dx ≤ I_h + (4 / π) ‖u₁ + V u₀‖_{L¹}^2 log(2L + b t)`. -/
theorem lemma_2_7 {b L : ℝ} (hb : 0 ≤ b) (hL : 1 / 2 ≤ L)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V)
    {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Metric.closedBall (0 : E2) (2 * L + b * t),
        gradNormSq (newtonPotentialAux V u₀ u₁) x ≤
      localizedNewtonGradEnergy V u₀ u₁ L +
        (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t) := by
  have hexact := lemma_2_7_exact hb (by linarith) hV_cd hsupp ht
  have hlog_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  have hpref_nn : 0 ≤ (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := by positivity
  have hmul : (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
      (Real.log (2 * L + b * t) - Real.log (2 * L)) ≤
      (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t) :=
    mul_le_mul_of_nonneg_left (by linarith) hpref_nn
  linarith

/-- **Lemma 2.8.** Local near-field `L²`-gradient bound for `I_h`:
`I_h ≤ (128 * π * L^4) * M_inf^2` whenever `‖u₁(y) + V(y) u₀(y)‖ ≤ M_inf` everywhere. -/
theorem lemma_2_8 {L M_inf : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M_inf)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V)
    {u₀ u₁ : E2 → E2} (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf) :
    localizedNewtonGradEnergy V u₀ u₁ L ≤ (128 * Real.pi * L ^ 4) * M_inf ^ 2 := by
  rw [localizedNewtonGradEnergy, newtonPotentialAux]
  simp_rw [gradNormSq_def]
  exact integral_closedBall_grad_sq_planarVectorNewtonianPotential_le
    ((contDiff_sourceTerm hV_cd hsupp).of_le (by simp)) hL hM hbound
    (fun y ↦ support_sourceTerm V hsupp (y := y))

/-- Core energy inequality `(2.26)` combining `elasticEnergy_timeAntideriv_eq`,
Lemma 2.6 with `ε = a^2 / 4`, Lemma 2.7 (exact logarithmic difference), and Lemma 2.8. -/
private theorem proposition_2_1_core {a b L M_inf : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hM : 0 ≤ M_inf)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 ≤
      (∫ x, ‖u₀ x‖ ^ 2) +
        (2 / a ^ 2) * (128 * Real.pi * L ^ 4) * M_inf ^ 2 +
        (2 / a ^ 2) * ((4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
          (Real.log (2 * L + b * t) - Real.log (2 * L))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hu := hcauchy.toSolution.contDiff
  have hv_cd := contDiff_uncurry_timeAntideriv hu
  have hE_v := elasticEnergy_timeAntideriv_eq ha hab hV_cd hV_nonneg hcauchy
    (fun _ hy ↦ hsupp.vanish hy) ht
  have hv_vel : timeDeriv (timeAntideriv u) t = u t := funext (timeDeriv_timeAntideriv hu t)
  have hvt_cd := contDiff_slice hv_cd t
  have hut_cd := contDiff_slice hu t
  have hv_cs : HasCompactSupport (timeAntideriv u t) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * L + b * t))
      fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (eq_zero_timeAntideriv_of_lt_norm_nonneg ha hab hV_cd.continuous hV_nonneg hcauchy
      (fun _ hy ↦ hsupp.vanish hy) ht (by linarith))
  have hut_cs : HasCompactSupport (u t) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L + b * t))
      fun x hx ↦ ?_
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (finite_propagation_speed ha hab hV_cd.continuous hV_nonneg hcauchy hsupp ht hnot)
  have hint_vel : Integrable (fun x ↦ ‖u t x‖ ^ 2) volume :=
    (hut_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hint_grad : Integrable (fun x ↦ a ^ 2 * gradNormSq (timeAntideriv u t) x) volume := by
    refine (continuous_const.mul (contDiff_gradNormSq
      hvt_cd).continuous).integrable_of_hasCompactSupport
      (hv_cs.mono' fun x hx ↦ ?_)
    by_contra hxn; apply hx
    have h0 : timeAntideriv u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
    have hgv0 : gradNormSq (timeAntideriv u t) x = 0 := by
      rw [gradNormSq_eq_zero_iff_fderiv (hvt_cd.differentiable (by simp) x), h0.fderiv_eq]; simp
    simp [hgv0]
  have hint_div : Integrable
      (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2) volume := by
    refine (continuous_const.mul
      ((contDiff_vectorDiv hvt_cd).continuous.pow 2)).integrable_of_hasCompactSupport
      (hv_cs.mono' fun x hx ↦ ?_)
    by_contra hxn; apply hx
    have h0 : timeAntideriv u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
    have hdiv0 : vectorDiv (timeAntideriv u t) x = 0 := by
      rw [vectorDiv_eq_sum_fderiv (hvt_cd.differentiable (by simp) x)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (fun y ↦ timeAntideriv u t y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
      rw [hi.fderiv_eq]; simp
    simp [hdiv0]
  have hint_rhs2 : Integrable
      (fun x ↦ (1 / 2 : ℝ) * (a ^ 2 * gradNormSq (timeAntideriv u t) x) +
        (1 / 2 : ℝ) * ((b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2)) volume :=
    (hint_grad.const_mul _).add (hint_div.const_mul _)
  have hE_split : elasticEnergy a b (timeAntideriv u) t =
      (1 / 2 : ℝ) * (∫ x, ‖u t x‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ x, a ^ 2 * gradNormSq (timeAntideriv u t) x) +
        (1 / 2 : ℝ) * (∫ x, (b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2) := by
    rw [elasticEnergy_def, hv_vel]
    have hpt : (fun x ↦ elasticEnergyDensity a b (timeAntideriv u t) (u t) x) =
        fun x ↦ (1 / 2 : ℝ) * ‖u t x‖ ^ 2 +
          ((1 / 2 : ℝ) * (a ^ 2 * gradNormSq (timeAntideriv u t) x) +
            (1 / 2 : ℝ) * ((b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2)) := by
      ext x; rw [elasticEnergyDensity_def]; ring
    rw [hpt, integral_add (hint_vel.const_mul _) hint_rhs2,
      integral_add (hint_grad.const_mul _) (hint_div.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hdiv_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x, (b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2 := by
    have hba : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
    refine mul_nonneg (by norm_num) (integral_nonneg fun x ↦ mul_nonneg hba (sq_nonneg _))
  have h26 := lemma_2_6 ha hab hL hV_cd hV_nonneg hcauchy hsupp (ε := a ^ 2 / 4) (by positivity) ht
  have h27 := lemma_2_7_exact hb.le hL hV_cd hsupp ht
  have h28 := lemma_2_8 hL.le hM hV_cd hsupp hbound
  have hcoeff : 1 / (4 * (a ^ 2 / 4)) = 1 / a ^ 2 := by field_simp [ha.ne']
  rw [hcoeff] at h26
  have h_pair_le : ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ ≤
      (1 / a ^ 2) * ((128 * Real.pi * L ^ 4) * M_inf ^ 2 +
        (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
          (Real.log (2 * L + b * t) - Real.log (2 * L))) +
      (a ^ 2 / 4) * ∫ x, gradNormSq (timeAntideriv u t) x := by
    have h1 := (le_abs_self _).trans h26
    have h2 : (1 / a ^ 2) *
        (∫ x in Metric.closedBall (0 : E2) (2 * L + b * t),
          gradNormSq (newtonPotentialAux V u₀ u₁) x) ≤
        (1 / a ^ 2) * ((128 * Real.pi * L ^ 4) * M_inf ^ 2 +
          (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
            (Real.log (2 * L + b * t) - Real.log (2 * L))) :=
      mul_le_mul_of_nonneg_left (by linarith [h27, h28]) (by positivity)
    linarith [h1, h2]
  have hgrad_pull : (1 / 2 : ℝ) * (∫ x, a ^ 2 * gradNormSq (timeAntideriv u t) x) =
      (a ^ 2 / 2) * ∫ x, gradNormSq (timeAntideriv u t) x := by
    rw [integral_const_mul]; ring
  have hgrad_nn : 0 ≤ (a ^ 2 / 4) * ∫ x, gradNormSq (timeAntideriv u t) x :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ gradNormSq_nonneg _ x)
  have hdamp_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 := by
    refine intervalIntegral.integral_nonneg ht fun s _ ↦ integral_nonneg fun x ↦ ?_
    exact mul_nonneg (hV_nonneg x) (sq_nonneg _)
  have h_dist : (2 / a ^ 2) * ((128 * Real.pi * L ^ 4) * M_inf ^ 2 +
      (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
        (Real.log (2 * L + b * t) - Real.log (2 * L))) =
      (2 / a ^ 2) * (128 * Real.pi * L ^ 4) * M_inf ^ 2 +
        (2 / a ^ 2) * ((4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
          (Real.log (2 * L + b * t) - Real.log (2 * L))) := by ring
  rw [hE_split, hgrad_pull] at hE_v
  have h2_eq : (∫ x, ‖u t x‖ ^ 2) + a ^ 2 * (∫ x, gradNormSq (timeAntideriv u t) x) +
      (∫ x, (b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2) +
      2 * (∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) =
      (∫ x, ‖u₀ x‖ ^ 2) + 2 * ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ := by
    calc (∫ x, ‖u t x‖ ^ 2) + a ^ 2 * (∫ x, gradNormSq (timeAntideriv u t) x) +
          (∫ x, (b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2) +
          2 * (∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2)
        = 2 * (((1 / 2 : ℝ) * (∫ x, ‖u t x‖ ^ 2) +
            (a ^ 2 / 2) * (∫ x, gradNormSq (timeAntideriv u t) x) +
            (1 / 2 : ℝ) * (∫ x, (b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2)) +
            ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2) := by ring
      _ = 2 * ((1 / 2 : ℝ) * (∫ x, ‖u₀ x‖ ^ 2) +
            ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ) := by rw [hE_v]
      _ = (∫ x, ‖u₀ x‖ ^ 2) + 2 * ∫ x, ⟪u₁ x + V x • u₀ x, timeAntideriv u t x⟫_ℝ := by ring
  have h_cancel : 2 * ((a ^ 2 / 4) * ∫ x, gradNormSq (timeAntideriv u t) x) ≤
      a ^ 2 * ∫ x, gradNormSq (timeAntideriv u t) x := by linarith
  have h2_pair : 2 * ((1 / a ^ 2) * ((128 * Real.pi * L ^ 4) * M_inf ^ 2 +
      (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
        (Real.log (2 * L + b * t) - Real.log (2 * L)))) =
      (2 / a ^ 2) * ((128 * Real.pi * L ^ 4) * M_inf ^ 2 +
        (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
          (Real.log (2 * L + b * t) - Real.log (2 * L))) := by ring
  have hdiv2_nn : 0 ≤ ∫ x, (b ^ 2 - a ^ 2) * vectorDiv (timeAntideriv u t) x ^ 2 := by linarith
  linarith [h2_eq, h_pair_le, h2_pair, hdiv2_nn, h_cancel, hdamp_nn, h_dist]

/-- **Proposition 2.1 (`\label{ike12}`, global `t ≥ 0` form when `1 / 2 ≤ L`).**
There exists a constant `C > 0` depending only on `(a, L)` such that for all `t ≥ 0`,
`∫ ‖u(t, x)‖^2 dx + ∫_0^t ∫ V(x) ‖u(s, x)‖^2 dx ds ≤
  C * (‖u₀‖_{L²}^2 + M_inf^2 + ‖u₁ + V u₀‖_{L¹}^2 * log(2L + b t))`. -/
theorem proposition_2_1_of_half_le {a b L M_inf : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 1 / 2 ≤ L) (hM : 0 ≤ M_inf)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf) :
    ∃ C > 0, ∀ t ≥ 0,
      (∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 ≤
        C * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
          (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
  let C := max 1 (max ((2 / a ^ 2) * (128 * Real.pi * L ^ 4)) ((2 / a ^ 2) * (4 / Real.pi)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hcore := proposition_2_1_core ha hab (by linarith) hM hV_cd hV_nonneg hcauchy hsupp hbound ht
  have hlog_2L_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * L + b * t) := Real.log_nonneg (by nlinarith)
  have h1 : 1 ≤ C := le_max_left _ _
  have h2 : (2 / a ^ 2) * (128 * Real.pi * L ^ 4) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : (2 / a ^ 2) * (4 / Real.pi) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hu0_nn : 0 ≤ ∫ x, ‖u₀ x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hL1_nn : 0 ≤ (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := sq_nonneg _
  have hpref_nn : 0 ≤ (2 / a ^ 2) * (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := by
    positivity
  have hterm1 : ∫ x, ‖u₀ x‖ ^ 2 ≤ C * ∫ x, ‖u₀ x‖ ^ 2 := by nlinarith
  have hterm2 : (2 / a ^ 2) * (128 * Real.pi * L ^ 4) * M_inf ^ 2 ≤ C * M_inf ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hterm3 : (2 / a ^ 2) * ((4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
      (Real.log (2 * L + b * t) - Real.log (2 * L))) ≤
      C * ((∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
    calc (2 / a ^ 2) * ((4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
          (Real.log (2 * L + b * t) - Real.log (2 * L)))
        = ((2 / a ^ 2) * (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) *
            (Real.log (2 * L + b * t) - Real.log (2 * L)) := by ring
      _ ≤ ((2 / a ^ 2) * (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) *
            Real.log (2 * L + b * t) :=
          mul_le_mul_of_nonneg_left (by linarith) hpref_nn
      _ ≤ (C * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) * Real.log (2 * L + b * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hL1_nn) hlog_nn
      _ = C * ((∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by ring
  linarith

/-- **Proposition 2.1 (`\label{ike12}`, all `L > 0` for `t ≥ t₁`).** For every `L > 0`, there
exist `C > 0` and `t₁ ≥ 0` such that `(2.29)` holds for all `t ≥ t₁`. -/
theorem proposition_2_1 {a b L M_inf : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hM : 0 ≤ M_inf)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y + V y • u₀ y‖ ≤ M_inf) :
    ∃ C > 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁,
      (∫ x, ‖u t x‖ ^ 2) + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖u s x‖ ^ 2 ≤
        C * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 +
          (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let C := max 1 (max ((2 / a ^ 2) * (128 * Real.pi * L ^ 4)) ((4 / a ^ 2) * (4 / Real.pi)))
  let R₀ := max 1 (1 / (2 * L))
  let t₁ := max 0 ((R₀ - 2 * L) / b)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), t₁, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have htR : (R₀ - 2 * L) / b ≤ t := (le_max_right _ _).trans ht
  have hR_le : R₀ ≤ 2 * L + b * t := by
    have h := (div_le_iff₀ hb).mp htR; linarith
  have h1_le : 1 ≤ 2 * L + b * t := (le_max_left _ _).trans hR_le
  have hinv_le : 1 / (2 * L) ≤ 2 * L + b * t := (le_max_right _ _).trans hR_le
  have h2L_pos : 0 < 2 * L := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * L + b * t) := Real.log_nonneg h1_le
  have hneg_log : -Real.log (2 * L) ≤ Real.log (2 * L + b * t) := by
    rw [← Real.log_inv, inv_eq_one_div]
    exact Real.log_le_log (by positivity) hinv_le
  have hcore := proposition_2_1_core ha hab hL hM hV_cd hV_nonneg hcauchy hsupp hbound ht0
  have h1 : 1 ≤ C := le_max_left _ _
  have h2 : (2 / a ^ 2) * (128 * Real.pi * L ^ 4) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : (4 / a ^ 2) * (4 / Real.pi) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hu0_nn : 0 ≤ ∫ x, ‖u₀ x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hL1_nn : 0 ≤ (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := sq_nonneg _
  have hpref_nn : 0 ≤ (2 / a ^ 2) * (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 := by
    positivity
  have hterm1 : ∫ x, ‖u₀ x‖ ^ 2 ≤ C * ∫ x, ‖u₀ x‖ ^ 2 := by nlinarith
  have hterm2 : (2 / a ^ 2) * (128 * Real.pi * L ^ 4) * M_inf ^ 2 ≤ C * M_inf ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hterm3 : (2 / a ^ 2) * ((4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
      (Real.log (2 * L + b * t) - Real.log (2 * L))) ≤
      C * ((∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
    calc (2 / a ^ 2) * ((4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 *
          (Real.log (2 * L + b * t) - Real.log (2 * L)))
        = ((2 / a ^ 2) * (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) *
            (Real.log (2 * L + b * t) - Real.log (2 * L)) := by ring
      _ ≤ ((2 / a ^ 2) * (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) *
            (2 * Real.log (2 * L + b * t)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpref_nn
      _ = ((4 / a ^ 2) * (4 / Real.pi) * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) *
            Real.log (2 * L + b * t) := by ring
      _ ≤ (C * (∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2) * Real.log (2 * L + b * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hL1_nn) hlog_nn
      _ = C * ((∫ y, ‖u₁ y + V y • u₀ y‖) ^ 2 * Real.log (2 * L + b * t)) := by ring
  linarith

/-- **Theorem 1.2 (`\label{theorem-2}`, Remark 2.2 `\label{ike12-1}`).** For the undamped
two-dimensional isotropic elastic wave equation (`V = 0`) with compactly supported smooth initial
data, the squared `L²`-norm grows at most logarithmically for large time:
`∫ ‖u(t, x)‖^2 dx ≤ C * (‖u₀‖_{L²}^2 + M_inf^2 + ‖u₁‖_{L¹}^2 * log(2L + b t))` (`t ≥ t₁`). -/
theorem theorem_1_2 {a b L M_inf : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 0 < L) (hM : 0 ≤ M_inf)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b (fun _ ↦ 0) u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    (hbound : ∀ y, ‖u₁ y‖ ≤ M_inf) :
    ∃ C > 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁,
      (∫ x, ‖u t x‖ ^ 2) ≤
        C * ((∫ x, ‖u₀ x‖ ^ 2) + M_inf ^ 2 + (∫ y, ‖u₁ y‖) ^ 2 * Real.log (2 * L + b * t)) := by
  have hbound' : ∀ y, ‖u₁ y + (0 : ℝ) • u₀ y‖ ≤ M_inf := by simpa using hbound
  obtain ⟨C, hC, t₁, ht₁, hprop⟩ :=
    proposition_2_1 ha hab hL hM contDiff_const (fun _ ↦ le_rfl) hcauchy hsupp hbound'
  refine ⟨C, hC, t₁, ht₁, fun t ht ↦ ?_⟩
  have h := hprop t ht
  simp only [zero_smul, add_zero, zero_mul, integral_zero, intervalIntegral.integral_zero] at h
  exact h

end Papers.arxiv_2503_06854

end
