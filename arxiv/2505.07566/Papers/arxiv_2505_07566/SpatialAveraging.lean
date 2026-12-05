module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SpatialMixing
public import Papers.arxiv_2505_07566.Defs
public import Papers.arxiv_2505_07566.LocalStationarity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Spatial Averaging Variance Bound (`prop:quantificationvariance`)

Formalizes the spatial-averaging hypercube `spatialCube` and proves the direct four-point mixing
variance bound (`spatialAverageVariance_le`, `prop_quantificationvariance`) for
`arXiv:2505.07566` Section 4.4 under standard Lean axioms.

## Main declarations

* `spatialCube`, `spatialCube_def`, `mem_spatialCube_iff`, `isClosed_spatialCube`,
  `measurableSet_spatialCube`, `isBounded_spatialCube`, `zero_mem_spatialCube`,
  `volume_spatialCube`, `volume_real_spatialCube`: spatial-averaging hypercube $[-a/2, a/2]^d$
  API.
* `spatialAverageVariance_le`, `prop_quantificationvariance`: direct $O(\eta^{2 \alpha d})$
  ($d = 3$) $L^2(P)$ variance bound between ensemble second moment and spatial average via
  `ProbabilityTheory.spatialMixing_four_point_moment_le`.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 4.4, Proposition `\label{prop:quantificationvariance}` (`L1080--1108`).

## Formalization notes

In `prop:quantificationvariance` (`L1082`), `prop_quantificationvariance` establishes the
$O(\eta^{2 \alpha d})$ ($d = 3$) upper bound directly from Bal's four-point mixing inequality
without passing through the unsubstantiated `L1093` $O(\eta^{3/2 + 2d})$ bridge; for
$a \sim \eta c^\star / \omega_0$, `(E[|I^c(z(c))|^2])^2` is likewise $\Theta(\eta^{2 \alpha d})$
(`incoherent_second_moment_asymptotic_scale`), so this bound alone does not imply vanishing
relative variance.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open MeasureTheory Metric ProbabilityTheory Set

/-- Hypercube $[-a / 2, a / 2]^d \subseteq \mathbb{R}^d$ for spatial averaging. -/
def spatialCube (d : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ i : Fin d, z i ∈ Icc (-a / 2) (a / 2)}

/-- Unfolding identity for `spatialCube`. -/
theorem spatialCube_def (d : ℕ) (a : ℝ) :
    spatialCube d a = {z | ∀ i : Fin d, z i ∈ Icc (-a / 2) (a / 2)} := by rw [spatialCube]

/-- Membership characterization for `spatialCube`. -/
@[simp, grind =] theorem mem_spatialCube_iff {d : ℕ} {a : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ spatialCube d a ↔ ∀ i : Fin d, z i ∈ Icc (-a / 2) (a / 2) := by rw [spatialCube]; rfl

/-- `spatialCube` is closed. -/
theorem isClosed_spatialCube (d : ℕ) (a : ℝ) : IsClosed (spatialCube d a) := by
  rw [show spatialCube d a = ⋂ i : Fin d, (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) ⁻¹'
    Icc (-a / 2) (a / 2) by ext z; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `spatialCube` is measurable. -/
theorem measurableSet_spatialCube (d : ℕ) (a : ℝ) : MeasurableSet (spatialCube d a) :=
  (isClosed_spatialCube d a).measurableSet

/-- `spatialCube` is bounded. -/
theorem isBounded_spatialCube (d : ℕ) (a : ℝ) : Bornology.IsBounded (spatialCube d a) :=
  isBounded_piIcc fun _ h i ↦ h i

/-- Origin lies in `spatialCube d a` for $0 \le a$. -/
theorem zero_mem_spatialCube {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ spatialCube d a :=
  fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩

/-- Extended-real volume of `spatialCube d a` equals $\mathrm{ofReal}(a)^d$ for $a \ge 0$. -/
theorem volume_spatialCube (d : ℕ) {a : ℝ} (_ha : 0 ≤ a) :
    volume (spatialCube d a) = ENNReal.ofReal a ^ d := by
  have heq : spatialCube d a = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Icc (fun _ : Fin d ↦ -a / 2) (fun _ : Fin d ↦ a / 2) := by
    ext u; simp only [mem_spatialCube_iff, mem_preimage, mem_Icc, Pi.le_def]; exact forall_and
  rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [show a / 2 - -a / 2 = a by ring]

/-- Real volume of `spatialCube d a` equals $a^d$ for $a \ge 0$. -/
@[simp] theorem volume_real_spatialCube (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (spatialCube d a) = a ^ d := by
  rw [Measure.real, volume_spatialCube d ha, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha]

private lemma measurePreserving_sub_left_vol {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ y - x) volume volume := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ y - x) = (fun x ↦ y + x) ∘ Neg.neg by
    ext x; simp [sub_eq_add_neg]]
  exact (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume)

private lemma sq_integral_le_vol_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ (μ univ).toReal * ∫ x, f x ^ 2 ∂μ := by
  set V := (μ univ).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ V) with hV0 | hV
  · have hm : μ = 0 := Measure.measure_univ_eq_zero.mp
      (((ENNReal.toReal_eq_zero_iff _).mp hV0.symm).resolve_right (measure_ne_top μ univ))
    simp [hm]
  · have hVne : V ≠ 0 := hV.ne'
    set c := (∫ x, f x ∂μ) / V
    have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hex : (fun x ↦ (f x - c) ^ 2) = fun x ↦ f x ^ 2 - 2 * c * f x + c ^ 2 := by ext x; ring
    rw [hex, integral_add (f := fun x ↦ f x ^ 2 - 2 * c * f x) (g := fun _ ↦ c ^ 2)
        (hf2.sub (hf.const_mul _)) (integrable_const _),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const, smul_eq_mul,
      Measure.real_def] at h0
    change 0 ≤ ∫ x, f x ^ 2 ∂μ - 2 * c * ∫ x, f x ∂μ + V * c ^ 2 at h0
    have hmul : 0 ≤ V * (∫ x, f x ^ 2 ∂μ - 2 * c * ∫ x, f x ∂μ + V * c ^ 2) :=
      mul_nonneg hV.le h0
    have heq : V * (∫ x, f x ^ 2 ∂μ - 2 * c * ∫ x, f x ∂μ + V * c ^ 2) =
        V * ∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 := by
      dsimp only [c]; field_simp [hVne]; ring
    linarith

private lemma double_setIntegral_mixing_bound {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (_hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D) {φ : ℝ → ℝ}
    (_hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖x‖ / 2))) volume)
    {ε MF : ℝ} (hε : 0 < ε) (hMF : 0 ≤ MF) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_meas : Measurable g) (hg_bdd : ∀ y, ‖g y‖ ≤ MF) :
    let μD := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D
    let Ψε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sqrt (φ (‖ε⁻¹ • x‖ / 2))
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖g p.1‖ * ‖g p.2‖ * Ψε (p.1 - p.2) ∂(μD.prod μD) ≤
      ε ^ d * (∫ x : EuclideanSpace ℝ (Fin d), Real.sqrt (φ (‖x‖ / 2))) *
        ∫ y in D, ‖g y‖ ^ 2 := by
  intro μD Ψε
  let E := EuclideanSpace ℝ (Fin d)
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  have hΨ_m : Measurable fun x : E ↦ Real.sqrt (φ (‖x‖ / 2)) :=
    Real.continuous_sqrt.measurable.comp
      (hφ_anti.measurable.comp (continuous_norm.div_const 2).measurable)
  have hΨε_m : Measurable Ψε := hΨ_m.comp (measurable_const_smul ε⁻¹)
  have hΨε_int : Integrable Ψε volume :=
    (integrable_comp_smul_iff (volume : Measure E) _ (inv_ne_zero hε.ne')).mpr hφ_int
  have hΨε_eq : ∫ x : E, Ψε x = ε ^ d * ∫ x : E, Real.sqrt (φ (‖x‖ / 2)) := by
    dsimp only [Ψε]
    rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
        (fun x ↦ Real.sqrt (φ (‖x‖ / 2))) hε.le,
      show Module.finrank ℝ E = d from finrank_euclideanSpace_fin, smul_eq_mul]
  have hΨε_le : ∀ x : E, Ψε x ≤ Real.sqrt (φ 0) := fun x ↦
    Real.sqrt_le_sqrt (hφ_anti (by positivity))
  have hint : ∀ f : E × E → ℝ, Measurable f → (∀ p, ‖f p‖ ≤ MF ^ 2 * Real.sqrt (φ 0)) →
      Integrable f (μD.prod μD) := fun f hm hb ↦
    Integrable.of_bound hm.aestronglyMeasurable _ (.of_forall hb)
  have hΨ_sub : Measurable fun p : E × E ↦ Ψε (p.1 - p.2) :=
    hΨε_m.comp (measurable_fst.sub measurable_snd)
  have hf_b : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ MF → 0 ≤ b → b ≤ MF → 0 ≤ c →
      c ≤ Real.sqrt (φ 0) → ‖a * b * c‖ ≤ MF ^ 2 * Real.sqrt (φ 0) :=
    fun ha0 ha1 hb0 hb1 hc0 hc1 ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul ha1 hb1 hb0 hMF) hc1 hc0 (by positivity)).trans_eq (by ring)
  have hf1_int : Integrable (fun p : E × E ↦ ‖g p.1‖ ^ 2 * Ψε (p.1 - p.2)) (μD.prod μD) :=
    hint (fun p : E × E ↦ ‖g p.1‖ ^ 2 * Ψε (p.1 - p.2))
      (((hg_meas.comp measurable_fst).norm.pow_const 2).mul hΨ_sub) fun p ↦ by
      rw [sq]
      exact hf_b (norm_nonneg _) (hg_bdd p.1) (norm_nonneg _) (hg_bdd p.1) (Real.sqrt_nonneg _)
        (hΨε_le _)
  have hf2_int : Integrable (fun p : E × E ↦ ‖g p.2‖ ^ 2 * Ψε (p.1 - p.2)) (μD.prod μD) :=
    hint (fun p : E × E ↦ ‖g p.2‖ ^ 2 * Ψε (p.1 - p.2))
      (((hg_meas.comp measurable_snd).norm.pow_const 2).mul hΨ_sub) fun p ↦ by
      rw [sq]
      exact hf_b (norm_nonneg _) (hg_bdd p.2) (norm_nonneg _) (hg_bdd p.2) (Real.sqrt_nonneg _)
        (hΨε_le _)
  have hf0_int : Integrable (fun p : E × E ↦ ‖g p.1‖ * ‖g p.2‖ * Ψε (p.1 - p.2))
      (μD.prod μD) :=
    hint _ (((hg_meas.comp measurable_fst).norm.mul (hg_meas.comp measurable_snd).norm).mul
      hΨ_sub) fun p ↦
      hf_b (norm_nonneg _) (hg_bdd p.1) (norm_nonneg _) (hg_bdd p.2) (Real.sqrt_nonneg _)
        (hΨε_le _)
  have hg2_int :
      Integrable (fun y ↦ ‖g y‖ ^ 2 * (ε ^ d * ∫ x : E, Real.sqrt (φ (‖x‖ / 2)))) μD :=
    (Integrable.of_bound (hg_meas.norm.pow_const 2).aestronglyMeasurable (MF ^ 2)
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hg_bdd y) 2)).mul_const _
  have hstep : ∫ p : E × E, ‖g p.1‖ * ‖g p.2‖ * Ψε (p.1 - p.2) ∂(μD.prod μD) ≤
      2⁻¹ * (∫ p : E × E, ‖g p.1‖ ^ 2 * Ψε (p.1 - p.2) ∂(μD.prod μD)) +
      2⁻¹ * (∫ p : E × E, ‖g p.2‖ ^ 2 * Ψε (p.1 - p.2) ∂(μD.prod μD)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf1_int.const_mul _) (hf2_int.const_mul _)]
    refine integral_mono hf0_int ((hf1_int.const_mul _).add (hf2_int.const_mul _)) fun p ↦ ?_
    nlinarith [sq_nonneg (‖g p.1‖ - ‖g p.2‖), Real.sqrt_nonneg (φ (‖ε⁻¹ • (p.1 - p.2)‖ / 2))]
  have h1 : ∫ p : E × E, ‖g p.1‖ ^ 2 * Ψε (p.1 - p.2) ∂(μD.prod μD) ≤
      (ε ^ d * ∫ x : E, Real.sqrt (φ (‖x‖ / 2))) * ∫ y in D, ‖g y‖ ^ 2 := by
    rw [integral_prod (fun p : E × E ↦ ‖g p.1‖ ^ 2 * Ψε (p.1 - p.2)) hf1_int]
    calc ∫ a, ∫ b, ‖g a‖ ^ 2 * Ψε (a - b) ∂μD ∂μD
        = ∫ a, ‖g a‖ ^ 2 * ∫ b, Ψε (a - b) ∂μD ∂μD :=
          integral_congr_ae (.of_forall fun a ↦ integral_const_mul _ _)
      _ ≤ ∫ a, ‖g a‖ ^ 2 * (ε ^ d * ∫ x : E, Real.sqrt (φ (‖x‖ / 2))) ∂μD := integral_mono
          (hf1_int.integral_prod_left.congr
            (.of_forall fun a ↦ by dsimp only; exact integral_const_mul _ _))
          hg2_int fun a ↦ mul_le_mul_of_nonneg_left (by
            dsimp only [μD]
            exact (setIntegral_le_integral (μ := volume) (s := D)
              (((measurePreserving_sub_left_vol a).integrable_comp_emb
                (Homeomorph.subLeft a).measurableEmbedding).mpr hΨε_int)
              (.of_forall fun _ ↦ Real.sqrt_nonneg _)).trans_eq
              ((integral_sub_left_eq_self Ψε volume a).trans hΨε_eq)) (sq_nonneg _)
      _ = _ := by rw [integral_mul_const, mul_comm]
  have h2 : ∫ p : E × E, ‖g p.2‖ ^ 2 * Ψε (p.1 - p.2) ∂(μD.prod μD) ≤
      (ε ^ d * ∫ x : E, Real.sqrt (φ (‖x‖ / 2))) * ∫ y in D, ‖g y‖ ^ 2 := by
    rw [integral_prod_symm (fun p : E × E ↦ ‖g p.2‖ ^ 2 * Ψε (p.1 - p.2)) hf2_int]
    calc ∫ b, ∫ a, ‖g b‖ ^ 2 * Ψε (a - b) ∂μD ∂μD
        = ∫ b, ‖g b‖ ^ 2 * ∫ a, Ψε (a - b) ∂μD ∂μD :=
          integral_congr_ae (.of_forall fun b ↦ integral_const_mul _ _)
      _ ≤ ∫ b, ‖g b‖ ^ 2 * (ε ^ d * ∫ x : E, Real.sqrt (φ (‖x‖ / 2))) ∂μD := integral_mono
          (hf2_int.integral_prod_right.congr
            (.of_forall fun b ↦ by dsimp only; exact integral_const_mul _ _))
          hg2_int fun b ↦ mul_le_mul_of_nonneg_left (by
            dsimp only [μD]
            exact (setIntegral_le_integral (μ := volume) (s := D)
              (((measurePreserving_sub_right volume b).integrable_comp_emb
                (Homeomorph.subRight b).measurableEmbedding).mpr hΨε_int)
              (.of_forall fun _ ↦ Real.sqrt_nonneg _)).trans_eq
              ((integral_sub_right_eq_self Ψε b).trans hΨε_eq)) (sq_nonneg _)
      _ = _ := by rw [integral_mul_const, mul_comm]
  linarith

private lemma second_moment_integral_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hq_joint : Measurable (Function.uncurry q)) (hq_mean : ∀ x, ∫ ϖ, q x ϖ ∂P = 0)
    (hq_bdd : ∀ x ϖ, |q x ϖ| ≤ M) {φ : ℝ → ℝ} (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hmix : IsSpatialAlphaMixing q P φ)
    (hφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖x‖ / 2))) volume)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {ε MF : ℝ} (hε : 0 < ε) (hMF : 0 ≤ MF) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_meas : Measurable g) (hg_bdd : ∀ y, ‖g y‖ ≤ MF) :
    ∫ ϖ, ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 2 ∂P ≤
      2 * M ^ 2 * ε ^ d * (∫ x : EuclideanSpace ℝ (Fin d), Real.sqrt (φ (‖x‖ / 2))) *
        ∫ y in D, ‖g y‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μD := (volume : Measure E).restrict D; let ν := μD.prod μD
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  let H : (E × E) × Ω → ℂ := fun p ↦ (g p.1.1 * starRingEnd ℂ (g p.1.2)) *
    ((q (ε⁻¹ • p.1.1) p.2 * q (ε⁻¹ • p.1.2) p.2 : ℝ) : ℂ)
  have hH_m : Measurable H := (((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
    (Complex.continuous_conj.measurable.comp
      (hg_meas.comp (measurable_snd.comp measurable_fst)))).mul
    (Complex.continuous_ofReal.measurable.comp ((hq_joint.comp (((measurable_const_smul ε⁻¹).comp
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul (hq_joint.comp
      (((measurable_const_smul ε⁻¹).comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd)))))
  have hH_int : Integrable H (ν.prod P) := Integrable.of_bound hH_m.aestronglyMeasurable
    (MF ^ 2 * M ^ 2) (.of_forall fun p ↦ by
      dsimp only [H]
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, sq, sq]
      exact mul_le_mul (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hMF)
        (mul_le_mul (hq_bdd _ _) (hq_bdd _ _) (abs_nonneg _) hM) (by positivity) (by positivity))
  have hI_eq : ∀ ϖ : Ω, ((‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 2 : ℝ) : ℂ) =
      ∫ p, H (p, ϖ) ∂ν := fun ϖ ↦ by
    let f : E → ℂ := fun y ↦ (q (ε⁻¹ • y) ϖ : ℂ) * g y
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← integral_conj,
      ← integral_prod_mul f (fun y ↦ starRingEnd ℂ (f y))]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [H, f, map_mul, Complex.conj_ofReal]; push_cast; ring
  have h_ofReal : ((∫ ϖ, ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ p, ∫ ϖ, H (p, ϖ) ∂P ∂ν := by
    rw [show ((∫ ϖ, ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ϖ, ((‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 2 : ℝ) : ℂ) ∂P from by
        simpa only [RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (𝕜 := ℂ)).symm,
      integral_congr_ae (.of_forall hI_eq), ← integral_prod_symm H hH_int, integral_prod H hH_int]
  rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← Complex.norm_real, h_ofReal]
  have hmix_pw : ∀ p : E × E, ‖∫ ϖ, H (p, ϖ) ∂P‖ ≤ 2 * M ^ 2 *
      (‖g p.1‖ * ‖g p.2‖ * Real.sqrt (φ (‖ε⁻¹ • (p.1 - p.2)‖ / 2))) := fun p ↦ by
    have heq : (fun ϖ ↦ H (p, ϖ)) = fun ϖ ↦ (g p.1 * starRingEnd ℂ (g p.2)) *
        ((q (ε⁻¹ • p.1) ϖ * q (ε⁻¹ • p.2) ϖ : ℝ) : ℂ) := rfl
    rw [heq, integral_const_mul, show (∫ ϖ, ((q (ε⁻¹ • p.1) ϖ * q (ε⁻¹ • p.2) ϖ : ℝ) : ℂ) ∂P) =
      ((∫ ϖ, q (ε⁻¹ • p.1) ϖ * q (ε⁻¹ • p.2) ϖ ∂P : ℝ) : ℂ) from integral_ofReal, norm_mul,
      norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hcov := abs_cov_le_sqrt_of_isSpatialAlphaMixing
      (fun x ↦ hq_joint.comp (measurable_const.prodMk measurable_id)) hq_mean hq_bdd hφ_nn
      hφ_anti hmix (ε⁻¹ • p.1) (ε⁻¹ • p.2)
    rw [dist_eq_norm, ← smul_sub] at hcov
    exact (mul_le_mul_of_nonneg_left hcov (by positivity)).trans_eq (by ring)
  have hΨε_m : Measurable fun p : E × E ↦
      ‖g p.1‖ * ‖g p.2‖ * Real.sqrt (φ (‖ε⁻¹ • (p.1 - p.2)‖ / 2)) :=
    ((hg_meas.comp measurable_fst).norm.mul (hg_meas.comp measurable_snd).norm).mul
      (Real.continuous_sqrt.measurable.comp (hφ_anti.measurable.comp ((continuous_norm.comp
        ((continuous_const_smul ε⁻¹).comp (continuous_fst.sub continuous_snd))).div_const
        2).measurable))
  have hΨε_int : Integrable (fun p : E × E ↦ ‖g p.1‖ * ‖g p.2‖ *
      Real.sqrt (φ (‖ε⁻¹ • (p.1 - p.2)‖ / 2))) ν := Integrable.of_bound hΨε_m.aestronglyMeasurable
    (MF ^ 2 * Real.sqrt (φ 0)) (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hMF)
        (Real.sqrt_le_sqrt (hφ_anti (by positivity))) (Real.sqrt_nonneg _) (by positivity)).trans_eq
        (by ring))
  calc ‖∫ p, ∫ ϖ, H (p, ϖ) ∂P ∂ν‖ ≤ ∫ p, ‖∫ ϖ, H (p, ϖ) ∂P‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ p, 2 * M ^ 2 * (‖g p.1‖ * ‖g p.2‖ * Real.sqrt (φ (‖ε⁻¹ • (p.1 - p.2)‖ / 2))) ∂ν :=
        integral_mono (hH_int.integral_prod_left.norm) (hΨε_int.const_mul _) hmix_pw
    _ = 2 * M ^ 2 * ∫ p, ‖g p.1‖ * ‖g p.2‖ * Real.sqrt (φ (‖ε⁻¹ • (p.1 - p.2)‖ / 2)) ∂ν :=
        integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (double_setIntegral_mixing_bound hD_meas hD_bdd hφ_nn
        hφ_anti hφ_int hε hMF hg_meas hg_bdd) (by positivity)).trans_eq (by ring)

private lemma four_point_integral_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hq_joint : Measurable (Function.uncurry q)) (hq_mean : ∀ x, ∫ ϖ, q x ϖ ∂P = 0)
    (hq_bdd : ∀ x ϖ, |q x ϖ| ≤ M) {φ : ℝ → ℝ} (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hmix : IsSpatialAlphaMixing q P φ)
    (hφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖x‖ / 2))) volume)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {ε MF : ℝ} (hε : 0 < ε) (hMF : 0 ≤ MF) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_meas : Measurable g) (hg_bdd : ∀ y, ‖g y‖ ≤ MF) :
    ∫ ϖ, ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 4 ∂P ≤
      24 * M ^ 4 * ε ^ (2 * d) * (∫ x : EuclideanSpace ℝ (Fin d), Real.sqrt (φ (‖x‖ / 2))) ^ 2 *
        (∫ y in D, ‖g y‖ ^ 2) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μD := (volume : Measure E).restrict D; let ν := μD.prod μD
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  let H4 : ((E × E) × (E × E)) × Ω → ℂ := fun p ↦
    (g p.1.1.1 * starRingEnd ℂ (g p.1.1.2) * (g p.1.2.1 * starRingEnd ℂ (g p.1.2.2))) *
      ((q (ε⁻¹ • p.1.1.1) p.2 * q (ε⁻¹ • p.1.1.2) p.2 *
        q (ε⁻¹ • p.1.2.1) p.2 * q (ε⁻¹ • p.1.2.2) p.2 : ℝ) : ℂ)
  have hqm : ∀ f : ((E × E) × (E × E)) × Ω → E, Measurable f →
      Measurable fun p ↦ q (ε⁻¹ • f p) p.2 := fun f hf ↦
    hq_joint.comp (((measurable_const_smul ε⁻¹).comp hf).prodMk measurable_snd)
  have hH4_m : Measurable H4 :=
    ((((hg_meas.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp (hg_meas.comp (measurable_snd.comp
        (measurable_fst.comp measurable_fst))))).mul ((hg_meas.comp (measurable_fst.comp
      (measurable_snd.comp measurable_fst))).mul (Complex.continuous_conj.measurable.comp
        (hg_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).mul
      (Complex.continuous_ofReal.measurable.comp ((((hqm _ (measurable_fst.comp
        (measurable_fst.comp measurable_fst))).mul (hqm _ (measurable_snd.comp
        (measurable_fst.comp measurable_fst)))).mul (hqm _ (measurable_fst.comp
        (measurable_snd.comp measurable_fst)))).mul (hqm _ (measurable_snd.comp
        (measurable_snd.comp measurable_fst))))))
  have hH4_int : Integrable H4 ((ν.prod ν).prod P) := Integrable.of_bound hH4_m.aestronglyMeasurable
    (MF ^ 4 * M ^ 4) (.of_forall fun p ↦ by
      dsimp only [H4]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hG : ‖g p.1.1.1 * starRingEnd ℂ (g p.1.1.2) * (g p.1.2.1 * starRingEnd ℂ (g p.1.2.2))‖ ≤
          MF ^ 4 := by
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
        exact (mul_le_mul (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hMF)
          (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hMF) (by positivity)
          (by positivity)).trans_eq (by ring)
      have hQ : |q (ε⁻¹ • p.1.1.1) p.2 * q (ε⁻¹ • p.1.1.2) p.2 * q (ε⁻¹ • p.1.2.1) p.2 *
          q (ε⁻¹ • p.1.2.2) p.2| ≤ M ^ 4 := by
        rw [abs_mul, abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul (mul_le_mul (hq_bdd _ _) (hq_bdd _ _) (abs_nonneg _) hM)
          (hq_bdd _ _) (abs_nonneg _) (by positivity)) (hq_bdd _ _) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      exact mul_le_mul hG hQ (abs_nonneg _) (by positivity))
  have hI_eq : ∀ ϖ : Ω, ((‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 4 : ℝ) : ℂ) =
      ∫ w, H4 (w, ϖ) ∂(ν.prod ν) := fun ϖ ↦ by
    let f : E → ℂ := fun y ↦ (q (ε⁻¹ • y) ϖ : ℂ) * g y
    have h2 : ((‖∫ y in D, f y‖ ^ 2 : ℝ) : ℂ) = ∫ p, f p.1 * starRingEnd ℂ (f p.2) ∂ν := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← integral_conj,
        ← integral_prod_mul f (fun y ↦ starRingEnd ℂ (f y))]
    rw [show ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 4 = (‖∫ y in D, f y‖ ^ 2) ^ 2 by ring,
      Complex.ofReal_pow, sq, h2,
      ← integral_prod_mul (fun p : E × E ↦ f p.1 * starRingEnd ℂ (f p.2))
        (fun p : E × E ↦ f p.1 * starRingEnd ℂ (f p.2))]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [H4, f, map_mul, Complex.conj_ofReal]; push_cast; ring
  have h_ofReal : ((∫ ϖ, ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 4 ∂P : ℝ) : ℂ) =
      ∫ w, ∫ ϖ, H4 (w, ϖ) ∂P ∂(ν.prod ν) := by
    rw [show ((∫ ϖ, ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 4 ∂P : ℝ) : ℂ) =
      ∫ ϖ, ((‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * g y‖ ^ 4 : ℝ) : ℂ) ∂P from by
        simpa only [RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (𝕜 := ℂ)).symm,
      integral_congr_ae (.of_forall hI_eq), ← integral_prod_symm H4 hH4_int,
      integral_prod H4 hH4_int]
  rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4),
    ← Complex.norm_real, h_ofReal]
  let Ψε : E → ℝ := fun x ↦ Real.sqrt (φ (‖ε⁻¹ • x‖ / 2))
  let K : E × E → ℝ := fun p ↦ ‖g p.1‖ * ‖g p.2‖ * Ψε (p.1 - p.2)
  have hK_m : Measurable K :=
    ((hg_meas.comp measurable_fst).norm.mul (hg_meas.comp measurable_snd).norm).mul
      (Real.continuous_sqrt.measurable.comp (hφ_anti.measurable.comp ((continuous_norm.comp
        ((continuous_const_smul ε⁻¹).comp (continuous_fst.sub continuous_snd))).div_const
        2).measurable))
  have hK_b : ∀ p : E × E, ‖K p‖ ≤ MF ^ 2 * Real.sqrt (φ 0) := fun p ↦ by
    dsimp only [K]; rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hMF)
      (Real.sqrt_le_sqrt (hφ_anti (by positivity))) (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hK_int : Integrable K ν := Integrable.of_bound hK_m.aestronglyMeasurable _ (.of_forall hK_b)
  let T1 : (E × E) × (E × E) → ℝ := fun w ↦ K (w.1.1, w.1.2) * K (w.2.1, w.2.2)
  let T2 : (E × E) × (E × E) → ℝ := fun w ↦ K (w.1.1, w.2.1) * K (w.1.2, w.2.2)
  let T3 : (E × E) × (E × E) → ℝ := fun w ↦ K (w.1.1, w.2.2) * K (w.1.2, w.2.1)
  have hT_int : ∀ {T : (E × E) × (E × E) → ℝ}, (∀ w, ∃ a b, T w = K a * K b) →
      Measurable T → Integrable T (ν.prod ν) := fun hT hm ↦
    Integrable.of_bound hm.aestronglyMeasurable ((MF ^ 2 * Real.sqrt (φ 0)) ^ 2)
      (.of_forall fun w ↦ by
        rcases hT w with ⟨a, b, hw⟩; rw [hw, norm_mul, sq]
        exact mul_le_mul (hK_b a) (hK_b b) (norm_nonneg _) (by positivity))
  have hT1_int : Integrable T1 (ν.prod ν) := hT_int (fun w ↦ ⟨_, _, rfl⟩)
    ((hK_m.comp measurable_fst).mul (hK_m.comp measurable_snd))
  have hT2_int : Integrable T2 (ν.prod ν) := hT_int (fun w ↦ ⟨_, _, rfl⟩)
    ((hK_m.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul (hK_m.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  have hT3_int : Integrable T3 (ν.prod ν) := hT_int (fun w ↦ ⟨_, _, rfl⟩)
    ((hK_m.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))).mul (hK_m.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))
  have hmix_pw : ∀ w : (E × E) × (E × E),
      ‖∫ ϖ, H4 (w, ϖ) ∂P‖ ≤ 8 * M ^ 4 * (T1 w + T2 w + T3 w) := fun w ↦ by
    have heq : (fun ϖ ↦ H4 (w, ϖ)) = fun ϖ ↦ (g w.1.1 * starRingEnd ℂ (g w.1.2) *
        (g w.2.1 * starRingEnd ℂ (g w.2.2))) * ((q (ε⁻¹ • w.1.1) ϖ * q (ε⁻¹ • w.1.2) ϖ *
        q (ε⁻¹ • w.2.1) ϖ * q (ε⁻¹ • w.2.2) ϖ : ℝ) : ℂ) := rfl
    rw [heq, integral_const_mul, show (∫ ϖ, ((q (ε⁻¹ • w.1.1) ϖ * q (ε⁻¹ • w.1.2) ϖ *
        q (ε⁻¹ • w.2.1) ϖ * q (ε⁻¹ • w.2.2) ϖ : ℝ) : ℂ) ∂P) = ((∫ ϖ, q (ε⁻¹ • w.1.1) ϖ *
        q (ε⁻¹ • w.1.2) ϖ * q (ε⁻¹ • w.2.1) ϖ * q (ε⁻¹ • w.2.2) ϖ ∂P : ℝ) : ℂ) from integral_ofReal,
      norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs]
    have h4 := spatialMixing_four_point_moment_le (fun x ↦ hq_joint.comp (measurable_const.prodMk
      measurable_id)) hq_mean hq_bdd hφ_nn hφ_anti hmix (ε⁻¹ • w.1.1) (ε⁻¹ • w.1.2)
      (ε⁻¹ • w.2.1) (ε⁻¹ • w.2.2)
    simp_rw [dist_eq_norm, ← smul_sub] at h4
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by
      simp only [T1, T2, T3, K, Ψε]; ring)
  have hT1_eq : ∫ w, T1 w ∂(ν.prod ν) = (∫ p, K p ∂ν) ^ 2 := by
    rw [show T1 = fun w ↦ K w.1 * K w.2 from rfl, integral_prod_mul K K, sq]
  have hT2_eq : ∫ w, T2 w ∂(ν.prod ν) = (∫ p, K p ∂ν) ^ 2 := by
    rw [integral_prod _ hT2_int]
    have hinner : ∀ w₁ : E × E, ∫ w₂, T2 (w₁, w₂) ∂ν =
        (∫ y₁, K (w₁.1, y₁) ∂μD) * (∫ y₂, K (w₁.2, y₂) ∂μD) := fun w₁ ↦ by
      dsimp only [ν]; exact integral_prod_mul (fun y₁ ↦ K (w₁.1, y₁)) (fun y₂ ↦ K (w₁.2, y₂))
    simp_rw [hinner]
    dsimp only [ν]
    rw [integral_prod_mul (fun x₁ ↦ ∫ y₁, K (x₁, y₁) ∂μD) (fun x₂ ↦ ∫ y₂, K (x₂, y₂) ∂μD),
      ← integral_prod K hK_int, ← sq]
  have hT3_eq : ∫ w, T3 w ∂(ν.prod ν) = (∫ p, K p ∂ν) ^ 2 := by
    rw [integral_prod _ hT3_int]
    have hinner : ∀ w₁ : E × E, ∫ w₂, T3 (w₁, w₂) ∂ν =
        (∫ y₂, K (w₁.1, y₂) ∂μD) * (∫ y₁, K (w₁.2, y₁) ∂μD) := fun w₁ ↦ by
      dsimp only [ν]
      rw [show (fun w₂ : E × E ↦ T3 (w₁, w₂)) = fun w₂ ↦ K (w₁.2, w₂.1) * K (w₁.1, w₂.2) from
        funext fun _ ↦ mul_comm _ _,
        integral_prod_mul (fun y₁ ↦ K (w₁.2, y₁)) (fun y₂ ↦ K (w₁.1, y₂)), mul_comm]
    simp_rw [hinner]
    dsimp only [ν]
    rw [integral_prod_mul (fun x₁ ↦ ∫ y₁, K (x₁, y₁) ∂μD) (fun x₂ ↦ ∫ y₂, K (x₂, y₂) ∂μD),
      ← integral_prod K hK_int, ← sq]
  have hK_le := double_setIntegral_mixing_bound hD_meas hD_bdd hφ_nn hφ_anti hφ_int hε hMF hg_meas
    hg_bdd
  calc ‖∫ w, ∫ ϖ, H4 (w, ϖ) ∂P ∂(ν.prod ν)‖
      ≤ ∫ w, ‖∫ ϖ, H4 (w, ϖ) ∂P‖ ∂(ν.prod ν) := norm_integral_le_integral_norm _
    _ ≤ ∫ w, 8 * M ^ 4 * (T1 w + T2 w + T3 w) ∂(ν.prod ν) := integral_mono
        hH4_int.integral_prod_left.norm ((hT1_int.add hT2_int).add hT3_int |>.const_mul _) hmix_pw
    _ = 8 * M ^ 4 * ((∫ w, T1 w ∂(ν.prod ν)) + (∫ w, T2 w ∂(ν.prod ν)) +
          ∫ w, T3 w ∂(ν.prod ν)) := by
        rw [integral_const_mul,
          integral_add (f := fun w ↦ T1 w + T2 w) (g := T3) (hT1_int.add hT2_int) hT3_int,
          integral_add (f := T1) (g := T2) hT1_int hT2_int]
    _ = 24 * M ^ 4 * (∫ p, K p ∂ν) ^ 2 := by rw [hT1_eq, hT2_eq, hT3_eq]; ring
    _ ≤ 24 * M ^ 4 * (ε ^ d * (∫ x : E, Real.sqrt (φ (‖x‖ / 2))) * ∫ y in D, ‖g y‖ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ ↦ by
          dsimp only [K]; positivity) hK_le 2) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm d 2]; ring

private lemma aesm_trunc_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∃ g : α → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ C) ∧ f =ᵐ[μ] g := by
  let f0 : α → ℂ := hf.mk f
  let g : α → ℂ := fun x ↦ if ‖f0 x‖ ≤ C then f0 x else 0
  refine ⟨g, Measurable.ite
      (measurableSet_le hf.stronglyMeasurable_mk.measurable.norm measurable_const)
      hf.stronglyMeasurable_mk.measurable measurable_const,
    fun x ↦ by dsimp only [g]; split_ifs <;> simp [*], ?_⟩
  filter_upwards [hf.ae_eq_mk, hb] with x hx hbx
  change f x = f0 x at hx; simp [g, ← hx, hbx]

/-- **Spatial-averaging variance bound (`prop:quantificationvariance`, general $L^2$ form)**:
for any jointly measurable centered $M$-bounded $\alpha$-mixing field with
$\sqrt{\varphi(\|\cdot\|/2)} \in L^1(\mathbb{R}^d)$, bounded measurable domain $D$, and bounded
measurable kernel $F(z + \Delta z, y)$ on `spatialCube d a ×ˢ D`, the $L^2(P)$ variance
between the ensemble second moment $\mathbb{E}[|I(z)|^2]$ and the spatial average over
`spatialCube d a` is bounded by $28 M^4 \varepsilon^{2d} \|\sqrt{\varphi(\|\cdot\|/2)}\|_{L^1}^2
(\sup_{\Delta z \in \square_a} \int_D |F(z + \Delta z, y)|^2)^2$. -/
theorem spatialAverageVariance_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {nStar M : ℝ}
    (hn_joint : Measurable (Function.uncurry n))
    (hn_mean : ∀ x, ∫ ϖ, n x ϖ ∂P = nStar)
    (hn_bdd : ∀ x ϖ, |n x ϖ - nStar| ≤ M)
    {φ : ℝ → ℝ} (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hmix : IsSpatialAlphaMixing (fun x ϖ ↦ n x ϖ - nStar) P φ)
    (hφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖x‖ / 2))) volume)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {z : EuclideanSpace ℝ (Fin d)} {a ε M_F S_F : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hFz_aesm : AEStronglyMeasurable (F z) (volume.restrict D))
    (hF_aesm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F (z + p.1) p.2) ((volume.restrict (spatialCube d a)).prod (volume.restrict D)))
    (hF_bdd : ∀ Δz ∈ spatialCube d a, ∀ y ∈ D, ‖F (z + Δz) y‖ ≤ M_F)
    (hSF : ∀ Δz ∈ spatialCube d a, ∫ y in D, ‖F (z + Δz) y‖ ^ 2 ≤ S_F) :
    let I : EuclideanSpace ℝ (Fin d) → Ω → ℂ := fun z' ϖ ↦
      ∫ y in D, ((rescaledField ε n y ϖ - nStar : ℝ) : ℂ) * F z' y
    ∫ ϖ, ((∫ ϖ', ‖I z ϖ'‖ ^ 2 ∂P) -
        (volume.real (spatialCube d a))⁻¹ * ∫ Δz in spatialCube d a, ‖I (z + Δz) ϖ‖ ^ 2) ^ 2 ∂P ≤
      28 * M ^ 4 * ε ^ (2 * d) * (∫ x : EuclideanSpace ℝ (Fin d), Real.sqrt (φ (‖x‖ / 2))) ^ 2 *
        S_F ^ 2 := by
  intro I
  let E := EuclideanSpace ℝ (Fin d)
  let q : E → Ω → ℝ := fun x ϖ ↦ n x ϖ - nStar
  let μD := (volume : Measure E).restrict D
  let μBox := (volume : Measure E).restrict (spatialCube d a)
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  have _ : IsFiniteMeasure μBox := isFiniteMeasure_restrict.mpr
    (isBounded_spatialCube d a).measure_lt_top.ne
  have _ : Nonempty Ω := Measure.nonempty_of_neZero P
  have hM : 0 ≤ M := (abs_nonneg _).trans (hn_bdd 0 (Classical.arbitrary Ω))
  have hq_joint : Measurable (Function.uncurry q) := hn_joint.sub measurable_const
  have hq_mean : ∀ x, ∫ ϖ, q x ϖ ∂P = 0 := fun x ↦ by
    have hn_int : Integrable (n x) P := Integrable.of_bound
      (hn_joint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (M + |nStar|)
      (.of_forall fun ϖ ↦ by
        rw [Real.norm_eq_abs]
        calc |n x ϖ| = |(n x ϖ - nStar) + nStar| := by ring_nf
          _ ≤ |n x ϖ - nStar| + |nStar| := abs_add_le _ _
          _ ≤ M + |nStar| := add_le_add (hn_bdd x ϖ) le_rfl)
    simp only [q, integral_sub hn_int (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, hn_mean x, sub_self]
  let MF := max M_F 0
  have hMF : 0 ≤ MF := le_max_right _ _
  obtain ⟨Fz1, hFz1_m, hFz1_b, hFz_ae⟩ := aesm_trunc_bound hMF hFz_aesm
    ((ae_restrict_mem hD_meas).mono fun y hy ↦ by
      have hy0 : ‖F z y‖ ≤ M_F := by
        simpa only [add_zero] using hF_bdd 0 (zero_mem_spatialCube ha.le) y hy
      exact hy0.trans (le_max_left _ _))
  obtain ⟨F1, hF1_m, hF1_b, hF_ae⟩ := aesm_trunc_bound hMF hF_aesm (by
    have hae_m : ∀ᵐ p : E × E ∂(μBox.prod μD), p ∈ spatialCube d a ×ˢ D := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem ((measurableSet_spatialCube d a).prod hD_meas)
    exact hae_m.mono fun p hp ↦ (hF_bdd p.1 hp.1 p.2 hp.2).trans (le_max_left _ _))
  have hSFz : ∫ y in D, ‖Fz1 y‖ ^ 2 ≤ S_F := by
    have hFz_sq : (fun y ↦ ‖Fz1 y‖ ^ 2) =ᵐ[μD] fun y ↦ ‖F z y‖ ^ 2 :=
      hFz_ae.symm.mono fun _ h ↦ by dsimp only; rw [h]
    rw [integral_congr_ae hFz_sq]
    simpa only [add_zero] using hSF 0 (zero_mem_spatialCube ha.le)
  have hF_ae_slice := Measure.ae_ae_of_ae_prod hF_ae
  let I1 : E → Ω → ℝ := fun Δz ϖ ↦ ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * F1 (Δz, y)‖ ^ 2
  have hI1_sm : StronglyMeasurable (Function.uncurry I1) := by
    have hg_sm : StronglyMeasurable fun p : (E × Ω) × E ↦
        (q (ε⁻¹ • p.2) p.1.2 : ℂ) * F1 (p.1.1, p.2) :=
      ((Complex.continuous_ofReal.measurable.comp (hq_joint.comp (((measurable_const_smul ε⁻¹).comp
        measurable_snd).prodMk (measurable_snd.comp measurable_fst)))).mul (hF1_m.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    exact hg_sm.integral_prod_right'.norm.pow 2
  have hI1_b : ∀ Δz ϖ, ‖I1 Δz ϖ‖ ≤ (volume.real D * M * MF) ^ 2 := fun Δz ϖ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * F1 (Δz, y)‖ ≤ volume.real D * M * MF :=
      (norm_setIntegral_le_of_norm_le_const hD_bdd.measure_lt_top fun y _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hn_bdd _ _) (hF1_b _) (norm_nonneg _) hM).trans_eq (by ring)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  let V := volume.real (spatialCube d a)
  have hV_pos : 0 < V := by rw [show V = a ^ d from volume_real_spatialCube d ha.le]; positivity
  let A : ℝ := ∫ ϖ', ‖I z ϖ'‖ ^ 2 ∂P
  let B : Ω → ℝ := fun ϖ ↦ V⁻¹ * ∫ Δz in spatialCube d a, ‖I (z + Δz) ϖ‖ ^ 2
  have hB_eq : ∀ ϖ, B ϖ = V⁻¹ * ∫ Δz, I1 Δz ϖ ∂μBox := fun ϖ ↦ by
    dsimp only [B]; congr 1
    refine integral_congr_ae (hF_ae_slice.mono fun Δz hΔz ↦ ?_)
    dsimp only [I, I1]; congr 2
    refine integral_congr_ae (hΔz.mono fun y hy ↦ ?_); simp [rescaledField_apply, q, hy]
  have hB_sm : StronglyMeasurable B := by
    rw [show B = fun ϖ ↦ V⁻¹ * ∫ Δz, I1 Δz ϖ ∂μBox from funext hB_eq]
    exact stronglyMeasurable_const.mul hI1_sm.integral_prod_left'
  have hB_b : ∀ ϖ, ‖B ϖ‖ ≤ (volume.real D * M * MF) ^ 2 := fun ϖ ↦ by
    rw [hB_eq ϖ, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hV_pos.le)
      (integral_nonneg fun _ ↦ sq_nonneg _))]
    have h1 : ‖∫ Δz, I1 Δz ϖ ∂μBox‖ ≤ V * (volume.real D * M * MF) ^ 2 :=
      (norm_setIntegral_le_of_norm_le_const (μ := volume) (isBounded_spatialCube d a).measure_lt_top
        (fun Δz _ ↦ hI1_b Δz ϖ)).trans_eq (mul_comm _ _)
    calc V⁻¹ * ∫ Δz, I1 Δz ϖ ∂μBox
        ≤ V⁻¹ * ‖∫ Δz, I1 Δz ϖ ∂μBox‖ :=
          mul_le_mul_of_nonneg_left (Real.le_norm_self _) (inv_nonneg.mpr hV_pos.le)
      _ ≤ V⁻¹ * (V * (volume.real D * M * MF) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hV_pos.le)
      _ = _ := by field_simp [hV_pos.ne']
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : ∀ ϖ, 0 ≤ B ϖ := fun ϖ ↦ mul_nonneg (inv_nonneg.mpr hV_pos.le)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hA_le : A ≤ 2 * M ^ 2 * ε ^ d * (∫ x : E, Real.sqrt (φ (‖x‖ / 2))) * S_F := by
    have hAe : A = ∫ ϖ', ‖∫ y in D, (q (ε⁻¹ • y) ϖ' : ℂ) * Fz1 y‖ ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ϖ' ↦ by
        dsimp only [I]; congr 2
        refine integral_congr_ae (hFz_ae.mono fun y hy ↦ ?_); simp [rescaledField_apply, q, hy])
    rw [hAe]
    exact (second_moment_integral_bound hM hq_joint hq_mean (fun x ϖ ↦ hn_bdd x ϖ) hφ_nn hφ_anti
      hmix hφ_int hD_meas hD_bdd hε hMF hFz1_m hFz1_b).trans
      (mul_le_mul_of_nonneg_left hSFz (by positivity))
  have hA2_le : A ^ 2 ≤ 4 * M ^ 4 * ε ^ (2 * d) *
      (∫ x : E, Real.sqrt (φ (‖x‖ / 2))) ^ 2 * S_F ^ 2 :=
    (pow_le_pow_left₀ hA_nn hA_le 2).trans_eq (by
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
        show (ε ^ d) ^ 2 = ε ^ (2 * d) by rw [← pow_mul, mul_comm d 2]]; ring)
  have hB2_int_pw : ∀ ϖ, (B ϖ) ^ 2 ≤ V⁻¹ * ∫ Δz, (I1 Δz ϖ) ^ 2 ∂μBox := fun ϖ ↦ by
    rw [hB_eq ϖ, mul_pow]
    have hcs := sq_integral_le_vol_mul_integral_sq (μ := μBox)
      (Integrable.of_bound
        (hI1_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        _ (.of_forall fun Δz ↦ hI1_b Δz ϖ))
      (Integrable.of_bound
        ((hI1_sm.comp_measurable
          (measurable_id.prodMk measurable_const)).pow 2).aestronglyMeasurable
        (((volume.real D * M * MF) ^ 2) ^ 2) (.of_forall fun Δz ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (sq_nonneg _)
            ((Real.le_norm_self (I1 Δz ϖ)).trans (hI1_b Δz ϖ)) 2))
    rw [Measure.restrict_apply_univ] at hcs
    change (∫ Δz, I1 Δz ϖ ∂μBox) ^ 2 ≤ V * ∫ Δz, (I1 Δz ϖ) ^ 2 ∂μBox at hcs
    calc (V⁻¹) ^ 2 * (∫ Δz, I1 Δz ϖ ∂μBox) ^ 2 ≤ (V⁻¹) ^ 2 * (V * ∫ Δz, (I1 Δz ϖ) ^ 2 ∂μBox) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = V⁻¹ * ∫ Δz, (I1 Δz ϖ) ^ 2 ∂μBox := by field_simp [hV_pos.ne']
  have hI1_sq_int : Integrable (fun p : E × Ω ↦ (I1 p.1 p.2) ^ 2) (μBox.prod P) :=
    Integrable.of_bound (hI1_sm.pow 2).aestronglyMeasurable (((volume.real D * M * MF) ^ 2) ^ 2)
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (sq_nonneg _)
          ((Real.le_norm_self (I1 p.1 p.2)).trans (hI1_b p.1 p.2)) 2)
  have hB_sq_int : Integrable (fun ϖ ↦ (B ϖ) ^ 2) P :=
    Integrable.of_bound (hB_sm.pow 2).aestronglyMeasurable (((volume.real D * M * MF) ^ 2) ^ 2)
      (.of_forall fun ϖ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hB_nn ϖ) ((Real.le_norm_self (B ϖ)).trans (hB_b ϖ)) 2)
  have hB2_le : ∫ ϖ, (B ϖ) ^ 2 ∂P ≤ 24 * M ^ 4 * ε ^ (2 * d) *
      (∫ x : E, Real.sqrt (φ (‖x‖ / 2))) ^ 2 * S_F ^ 2 := by
    have hswap : ∫ ϖ, (V⁻¹ * ∫ Δz, (I1 Δz ϖ) ^ 2 ∂μBox) ∂P =
        V⁻¹ * ∫ Δz, (∫ ϖ, (I1 Δz ϖ) ^ 2 ∂P) ∂μBox := by
      rw [integral_const_mul, ← integral_prod_symm _ hI1_sq_int, integral_prod _ hI1_sq_int]
    have h4_slice : ∀ᵐ Δz ∂μBox, ∫ ϖ, (I1 Δz ϖ) ^ 2 ∂P ≤ 24 * M ^ 4 * ε ^ (2 * d) *
        (∫ x : E, Real.sqrt (φ (‖x‖ / 2))) ^ 2 * S_F ^ 2 := by
      filter_upwards [ae_restrict_mem (measurableSet_spatialCube d a), hF_ae_slice] with Δz hΔz hFsl
      have heq_I : ∫ ϖ, (I1 Δz ϖ) ^ 2 ∂P =
          ∫ ϖ, ‖∫ y in D, (q (ε⁻¹ • y) ϖ : ℂ) * F1 (Δz, y)‖ ^ 4 ∂P :=
        integral_congr_ae (.of_forall fun ϖ ↦ by dsimp only [I1]; ring)
      have hS_sl : ∫ y in D, ‖F1 (Δz, y)‖ ^ 2 ≤ S_F := by
        have hF_sq : (fun y ↦ ‖F1 (Δz, y)‖ ^ 2) =ᵐ[μD] fun y ↦ ‖F (z + Δz) y‖ ^ 2 :=
          hFsl.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]
        rw [integral_congr_ae hF_sq]; exact hSF Δz hΔz
      have h0_nn : 0 ≤ ∫ y in D, ‖F1 (Δz, y)‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      rw [heq_I]
      exact (four_point_integral_bound hM hq_joint hq_mean (fun x ϖ ↦ hn_bdd x ϖ) hφ_nn hφ_anti
        hmix hφ_int hD_meas hD_bdd hε hMF (hF1_m.comp (measurable_const.prodMk measurable_id))
        (fun y ↦ hF1_b (Δz, y))).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ h0_nn hS_sl 2) (by positivity))
    calc ∫ ϖ, (B ϖ) ^ 2 ∂P ≤ ∫ ϖ, V⁻¹ * ∫ Δz, (I1 Δz ϖ) ^ 2 ∂μBox ∂P :=
          integral_mono hB_sq_int ((hI1_sq_int.integral_prod_right).const_mul _) hB2_int_pw
      _ = V⁻¹ * ∫ Δz, (∫ ϖ, (I1 Δz ϖ) ^ 2 ∂P) ∂μBox := hswap
      _ ≤ V⁻¹ * ∫ _Δz, 24 * M ^ 4 * ε ^ (2 * d) * (∫ x : E, Real.sqrt (φ (‖x‖ / 2))) ^ 2 *
            S_F ^ 2 ∂μBox := mul_le_mul_of_nonneg_left (integral_mono_ae
          hI1_sq_int.integral_prod_left (integrable_const _) h4_slice) (inv_nonneg.mpr hV_pos.le)
      _ = _ := by
          dsimp only [μBox]
          rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul,
            ← Measure.real_def, ← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
  have hAB_int : Integrable (fun ϖ ↦ (A - B ϖ) ^ 2) P :=
    Integrable.of_bound ((stronglyMeasurable_const.sub hB_sm).pow 2).aestronglyMeasurable
      ((A + (volume.real D * M * MF) ^ 2) ^ 2) (.of_forall fun ϖ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hab : |A - B ϖ| ≤ A + (volume.real D * M * MF) ^ 2 :=
          (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hA_nn]) (hB_b ϖ))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2)
  have hpw_le : ∀ ϖ, (A - B ϖ) ^ 2 ≤ A ^ 2 + (B ϖ) ^ 2 := fun ϖ ↦ by
    nlinarith [mul_nonneg hA_nn (hB_nn ϖ)]
  calc ∫ ϖ, (A - B ϖ) ^ 2 ∂P ≤ ∫ ϖ, (A ^ 2 + (B ϖ) ^ 2) ∂P :=
        integral_mono hAB_int ((integrable_const _).add hB_sq_int) hpw_le
    _ = A ^ 2 + ∫ ϖ, (B ϖ) ^ 2 ∂P := by
        rw [integral_add (integrable_const _) hB_sq_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
    _ ≤ _ := by linarith

/-- **Proposition `prop:quantificationvariance` (direct Bal 4-point bound)**: specializes
`spatialAverageVariance_le` to $d = 3$, $\varepsilon = \eta^\alpha$, $F = F^c$, and the
travel-time probing curve $z(c) = \psi_c^\eta(s_0, t_0)$ when $a / 2 < c t_0$ and $D \subseteq
\{y^\parallel \ge y_{\min} > 0\}$. This establishes the $O(\eta^{2 \alpha d})$ ($d = 3$) upper
bound directly without `L1093`'s faulty $O(\eta^{3/2 + 2d})$ bridge. -/
theorem prop_quantificationvariance {c cStar ℓ0 wMax yMin α η a t0 : ℝ}
    (_hc : 0 < c) (_hcStar : 0 < cStar) (hℓ0 : 0 ≤ ℓ0) (hwMax : 0 ≤ wMax) (hyMin : 0 < yMin)
    (hη : 0 < η) (ha : 0 < a) (ha_lt : a / 2 < c * t0)
    (s0 : EuclideanSpace ℝ (Fin 2)) {B0set : Set ℝ} (hB0 : B0set ⊆ Icc 0 wMax)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) (hD_ax : ∀ y ∈ D, yMin ≤ axialCoord y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {nStar M : ℝ}
    (hn_joint : Measurable (Function.uncurry n)) (hn_mean : ∀ x, ∫ ϖ, n x ϖ ∂P = nStar)
    (hn_bdd : ∀ x ϖ, |n x ϖ - nStar| ≤ M) {φ : ℝ → ℝ} (hφ_nn : ∀ r, 0 ≤ φ r)
    (hφ_anti : Antitone φ) (hmix : IsSpatialAlphaMixing (fun x ϖ ↦ n x ϖ - nStar) P φ)
    (hφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (φ (‖x‖ / 2))) volume) :
    let ℓ := Real.sqrt η * ℓ0
    let Bset := (fun w ↦ w / η) '' B0set
    let z := probingCurve η s0 t0 c
    let F := pointSpreadFunction3D ℓ Bset cStar c
    let I : EuclideanSpace ℝ (Fin 3) → Ω → ℂ := fun z' ϖ ↦
      ∫ y in D, ((rescaledField (η ^ α) n y ϖ - nStar : ℝ) : ℂ) * F z' y
    let S_F := sSup ((fun Δz ↦ ∫ y in D, ‖F (z + Δz) y‖ ^ 2) '' spatialCube 3 a)
    ∫ ϖ, ((∫ ϖ', ‖I z ϖ'‖ ^ 2 ∂P) -
        (volume.real (spatialCube 3 a))⁻¹ * ∫ Δz in spatialCube 3 a, ‖I (z + Δz) ϖ‖ ^ 2) ^ 2 ∂P ≤
      28 * M ^ 4 * η ^ (2 * α * 3) *
        (∫ x : EuclideanSpace ℝ (Fin 3), Real.sqrt (φ (‖x‖ / 2))) ^ 2 * S_F ^ 2 := by
  intro ℓ Bset z F I S_F
  let zMin' := c * t0 - a / 2
  have hzMin' : 0 < zMin' := sub_pos.mpr ha_lt
  have hBset_sub : Bset ⊆ Icc 0 (wMax / η) := fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸
    ⟨div_nonneg (hB0 hw).1 hη.le, div_le_div_of_nonneg_right (hB0 hw).2 hη.le⟩
  have hF_cont := continuousOn_pointSpreadFunction3D_prod ℓ
    ((Metric.isBounded_Icc 0 (wMax / η)).subset hBset_sub) cStar c
  have hax_cube : ∀ Δz ∈ spatialCube 3 a, zMin' ≤ axialCoord (z + Δz) := fun Δz hΔz ↦ by
    have hlast := (mem_spatialCube_iff.mp hΔz (Fin.last 2)).1
    rw [axialCoord_add, axialCoord_probingCurve, axialCoord_apply]
    change -a / 2 ≤ Δz (Fin.last 2) at hlast
    dsimp only [zMin']; linarith
  have hFz_cont : ContinuousOn (F z) D := hF_cont.comp (Continuous.continuousOn
    (continuous_const.prodMk continuous_id)) fun y hy ↦
    ⟨hzMin'.trans_le (by simpa only [add_zero] using hax_cube 0 (zero_mem_spatialCube ha.le)),
      hyMin.trans_le (hD_ax y hy)⟩
  have hF_prod_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      F (z + p.1) p.2) (spatialCube 3 a ×ˢ D) :=
    hF_cont.comp
      (Continuous.continuousOn ((continuous_const.add continuous_fst).prodMk continuous_snd))
      fun p hp ↦ ⟨hzMin'.trans_le (hax_cube p.1 hp.1), hyMin.trans_le (hD_ax p.2 hp.2)⟩
  have hF_aesm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      F (z + p.1) p.2) ((volume.restrict (spatialCube 3 a)).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hF_prod_cont.aestronglyMeasurable ((measurableSet_spatialCube 3 a).prod hD_meas)
  let M_F := (wMax / η) ^ 3 * (4 * ℓ ^ 2 * (4 * Real.pi * zMin')⁻¹ * (4 * Real.pi * yMin)⁻¹) ^ 2
  have hF_bdd : ∀ Δz ∈ spatialCube 3 a, ∀ y ∈ D, ‖F (z + Δz) y‖ ≤ M_F := fun Δz hΔz y hy ↦
    norm_pointSpreadFunction3D_le_of_axial (mul_nonneg (Real.sqrt_nonneg _) hℓ0)
      (div_nonneg hwMax hη.le) hBset_sub hzMin' hyMin cStar c (hax_cube Δz hΔz) (hD_ax y hy)
  have hbdd_above : BddAbove ((fun Δz ↦ ∫ y in D, ‖F (z + Δz) y‖ ^ 2) '' spatialCube 3 a) := by
    refine ⟨volume.real D * M_F ^ 2, ?_⟩
    rintro _ ⟨Δz, hΔz, rfl⟩
    refine (le_trans (Real.le_norm_self _) (norm_setIntegral_le_of_norm_le_const
      hD_bdd.measure_lt_top (C := M_F ^ 2) fun y hy ↦ ?_)).trans_eq (by ring)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF_bdd Δz hΔz y hy) 2
  have hSF : ∀ Δz ∈ spatialCube 3 a, ∫ y in D, ‖F (z + Δz) y‖ ^ 2 ≤ S_F := fun Δz hΔz ↦
    le_csSup hbdd_above ⟨Δz, hΔz, rfl⟩
  have hvar := spatialAverageVariance_le hn_joint hn_mean hn_bdd hφ_nn hφ_anti hmix hφ_int hD_meas
    hD_bdd ha (Real.rpow_pos_of_pos hη α) (hFz_cont.aestronglyMeasurable hD_meas) hF_aesm hF_bdd hSF
  rwa [show (η ^ α) ^ (2 * 3) = η ^ (2 * α * 3) by
    rw [← Real.rpow_natCast (η ^ α), ← Real.rpow_mul hη.le]; congr 1; push_cast; ring] at hvar

end Papers.arxiv_2505_07566

end
