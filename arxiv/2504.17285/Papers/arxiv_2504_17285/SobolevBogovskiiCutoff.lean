module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.EnergyIdentity
public import Papers.arxiv_2504_17285.IntegralEstimates

import PaperLib.Analysis.StokesOseenExterior.BogovskiiExtend
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.Embedding

/-!
# Sobolev and Bogovskii Cut-Off Estimates on Spherical Shells

This module formalizes the cut-off Sobolev embedding (`\eqref{ine3.3}`, lines 577–584) and the
uniform Bogovskii cut-off divergence lift (`\eqref{ine2.1}`–`\eqref{ine2.2}`, lines 390–406) of
Dong–Zhang (`arXiv:2504.17285v1`):

1. **Sobolev `H¹₀(B_t) ↪ L⁶(B_t)` cut-off estimate (`\eqref{ine3.3}`)**: bounding the `L⁶` norms of
   `u η`, `v η`, `(θ - \overline{θ}_R) η` via
   `TauCeti.norm_testFunctionLp_le_mul_norm_gradientTestFunctionLp`.
2. **Uniform Bogovskii cut-off field (`\eqref{ine2.1}`–`\eqref{ine2.2}`)**: constructing a single
   smooth compactly supported field `w` solving `div w = u · ∇(η²)` on
   `B_t \ \overline{B}_{2t/3}` with uniform `W^{1,q}` constants `C_bog q` for all `1 < q`.

## Main declarations

* `Papers.«arxiv-2504.17285».sobolev_cutoff_l6_bound`: Sobolev `L⁶` cut-off bound
  (`\eqref{ine3.3}`).
* `Papers.«arxiv-2504.17285».exists_bogovskii_cutoff_field_all_q`: uniform Bogovskii cut-off field
  across all exponents `1 < q` (`\eqref{ine2.1}`–`\eqref{ine2.2}`).

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 2,
  `\eqref{ine2.1}`–`\eqref{ine2.2}` (lines 390–406), and Section 3, `\eqref{ine3.3}`
  (lines 577–584).

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Pointwise Topology

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## Private Calculus and `L^p` Helpers -/

private def partialCoord (j : Fin 3) (f : Euc3 → ℝ) (x : Euc3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

private lemma contDiff_fderiv_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc3 → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)

private lemma contDiff_gradient_infty {f : Euc3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  hf.gradient_right (m := (∞ : ℕ∞ω)) (by simp)

private lemma contDiff_partialCoord_infty (j : Fin 3) {f : Euc3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialCoord j f) :=
  (contDiff_fderiv_infty hf).clm_apply contDiff_const

private lemma contDiff_coord_vec {u : Euc3 → Euc3} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (fun y : Euc3 ↦ u y i) :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞) (i := i)).comp hu

private lemma hasCompactSupport_partialCoord {f : Euc3 → ℝ} (hcf : HasCompactSupport f)
    (j : Fin 3) : HasCompactSupport (partialCoord j f) :=
  HasCompactSupport.of_support_subset_isCompact hcf.isCompact fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hnot
    exact hx (by simp [partialCoord, fderiv_of_notMem_tsupport ℝ hnot])

private lemma tsupport_smul_subset_left {f : Euc3 → ℝ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : Euc3 → F) :
    tsupport (fun x ↦ f x • g x) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ subset_tsupport f fun h0 ↦ hx (by simp [h0]))
    (isClosed_tsupport f)

private lemma tsupport_mul_subset_right (f g : Euc3 → ℝ) :
    tsupport (fun x ↦ f x * g x) ⊆ tsupport g :=
  closure_minimal (fun _ hx ↦ subset_tsupport g fun h0 ↦ hx (by simp [h0]))
    (isClosed_tsupport g)

private lemma integrable_of_cd0_cs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc3 → F} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    Integrable f volume :=
  hf.continuous.integrable_of_hasCompactSupport hcf

private lemma continuous_integrableOn_ball {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (t : ℝ) :
    IntegrableOn f (Metric.ball 0 t) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).mono_set
    ball_subset_closedBall

private lemma continuous_integrableOn_annulus {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (r₁ r₂ : ℝ) :
    IntegrableOn f (annulusSet r₁ r₂) volume :=
  (continuous_integrableOn_ball hf r₂).mono_set Set.sdiff_subset

private lemma integral_ball_mono_of_continuous {f g : Euc3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) (hfg : ∀ x, f x ≤ g x) :
    (∫ x in Metric.ball 0 t, f x) ≤ ∫ x in Metric.ball 0 t, g x :=
  integral_mono_ae (continuous_integrableOn_ball hf t) (continuous_integrableOn_ball hg t)
    (Filter.Eventually.of_forall hfg)

private lemma integral_fin3_sum {E : Set Euc3} {f : Fin 3 → Euc3 → ℝ}
    (hf : ∀ i, IntegrableOn (f i) E volume) :
    (∫ x in E, ∑ i : Fin 3, f i x) = ∑ i : Fin 3, ∫ x in E, f i x := by
  simp_rw [Fin.sum_univ_three]
  rw [integral_add (f := fun x ↦ f 0 x + f 1 x) (g := f 2) ((hf 0).add (hf 1)) (hf 2),
    integral_add (f := f 0) (g := f 1) (hf 0) (hf 1)]

private lemma memLp_of_continuous_subset {F : Type} [NormedAddCommGroup F] {h : Euc3 → F}
    (hc : Continuous h) {E : Set Euc3} (hE_meas : MeasurableSet E) {r : ℝ}
    (hE : E ⊆ Metric.ball 0 r) (p : ℝ≥0∞) : MemLp h p (volume.restrict E) := by
  have hfin : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hE).trans_lt measure_ball_lt_top).ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc3) |r|).exists_bound_of_continuousOn
    hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable.restrict M ?_
  filter_upwards [ae_restrict_mem hE_meas] with x hx
  have hxb : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hE hx
  exact hM x (by simpa [Metric.mem_closedBall, dist_zero_right] using hxb.le.trans (le_abs_self r))

private lemma lpNorm_two_sq_eq_integral_of_memLp {F : Type} [NormedAddCommGroup F] {h : Euc3 → F}
    {μ : Measure Euc3} (hm : MemLp h 2 μ) :
    lpNorm h 2 μ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂μ := by
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private lemma lpNorm_two_sq_eq_setIntegral {F : Type} [NormedAddCommGroup F] (h : Euc3 → F)
    (hc : Continuous h) {E : Set Euc3} (hE_meas : MeasurableSet E) {r : ℝ}
    (hE : E ⊆ Metric.ball 0 r) :
    lpNorm h 2 (volume.restrict E) ^ 2 = ∫ x in E, ‖h x‖ ^ 2 :=
  lpNorm_two_sq_eq_integral_of_memLp (memLp_of_continuous_subset hc hE_meas hE 2)

private lemma lpNorm_six_sq_eq_setIntegral {F : Type} [NormedAddCommGroup F] (h : Euc3 → F)
    {E : Set Euc3} (hm : MemLp h 6 (volume.restrict E)) :
    lpNorm h 6 (volume.restrict E) ^ 2 = (∫ x in E, ‖h x‖ ^ 6) ^ (1 / 3 : ℝ) := by
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  norm_num

private lemma partialCoord_mul {f g : Euc3 → ℝ} {x : Euc3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialCoord j (fun y ↦ f y * g y) x =
      partialCoord j f x * g x + f x * partialCoord j g x := by
  change fderiv ℝ (f * g) x (EuclideanSpace.single j 1) = _
  rw [fderiv_mul hf hg]; simp [partialCoord]; ring

private lemma gradient_apply_eq_partialCoord (f : Euc3 → ℝ) (x : Euc3) (j : Fin 3) :
    gradient f x j = partialCoord j f x := by
  have h1 := EuclideanSpace.inner_single_right j (1 : ℝ) (gradient f x)
  simp only [one_mul, starRingEnd_apply, star_trivial] at h1
  rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]; rfl

private lemma lpNorm_comp_smul_eq {F : Type*} [NormedAddCommGroup F]
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (E : Set Euc3) (h : Euc3 → F) :
    lpNorm (fun x : Euc3 ↦ h (R • x)) (ENNReal.ofReal q) (volume.restrict E) =
      R ^ (-(3 : ℝ) / q) * lpNorm h (ENNReal.ofReal q) (volume.restrict (R • E)) := by
  let Φ : Euc3 → Euc3 := fun x ↦ R • x
  have hpre : Φ ⁻¹' (R • E) = E := Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective Euc3 hR.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  have he : MeasurableEmbedding Φ := measurableEmbedding_const_smul₀ hR.ne'
  have hc_pos : 0 < R ^ (3 : ℕ) := pow_pos hR 3
  have hmap_rest : (volume.restrict E).map Φ =
      ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) • volume.restrict (R • E) := by
    nth_rw 1 [← hpre]
    rw [← he.restrict_map, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
  set p_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hscale : (ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) ^ (1 / p_enn).toReal).toReal =
      R ^ (-(3 : ℝ) / q) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc_pos), ENNReal.toReal_ofReal (by positivity),
      Real.inv_rpow hc_pos.le, ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le,
      ← Real.rpow_neg hR.le]
    congr 1; ring
  rw [lpNorm, lpNorm]
  change (eLpNorm (h ∘ Φ) p_enn (volume.restrict E)).toReal = _
  rw [← he.eLpNorm_map_measure, hmap_rest,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne',
    smul_eq_mul, ENNReal.toReal_mul, hscale]

/-! ## Sobolev Cut-Off `H¹₀(B_t) ↪ L⁶(B_t)` Bound (`\eqref{ine3.3}`) -/

private lemma scalar_sobolev_ball_sq {t : ℝ} {f : Euc3 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ Metric.ball 0 t) :
    lpNorm f 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
      (max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1) ^ 2 *
        lpNorm (gradient f) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
  let Ω : Opens Euc3 := ⟨Metric.ball 0 t, Metric.isOpen_ball⟩
  let φ : 𝓓(Ω, ℝ) := ⟨f, hf_cd, hf_cs, hf_supp⟩
  have hnt6 : (6 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hnt3 : (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hnt2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hexp : (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Euc3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    change (6 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hnt6, hnt3⟩) hnt2,
      ENNReal.toReal_add hnt6 hnt3, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num
  have hsob := TauCeti.norm_testFunctionLp_le_mul_norm_gradientTestFunctionLp
    (mu := (volume : Measure Euc3)) (Omega := Ω) (p := 2) (pstar := 6) (by norm_num) hexp φ
  rw [TauCeti.norm_testFunctionLp, TauCeti.norm_gradientTestFunctionLp] at hsob
  have hle : lpNorm f 6 (volume.restrict (Metric.ball 0 t)) ≤
      max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1 *
        lpNorm (gradient f) 2 (volume.restrict (Metric.ball 0 t)) := by
    calc lpNorm f 6 (volume.restrict (Metric.ball 0 t))
        = (eLpNorm (φ : Euc3 → ℝ) 6 (volume.restrict Ω)).toReal := rfl
      _ ≤ SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal *
            (eLpNorm (fun x ↦ gradient (φ : Euc3 → ℝ) x) 2 (volume.restrict Ω)).toReal := hsob
      _ ≤ max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1 *
            lpNorm (gradient f) 2 (volume.restrict (Metric.ball 0 t)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg
  calc lpNorm f 6 (volume.restrict (Metric.ball 0 t)) ^ 2
      ≤ (max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1 *
          lpNorm (gradient f) 2 (volume.restrict (Metric.ball 0 t))) ^ 2 :=
        pow_le_pow_left₀ lpNorm_nonneg hle 2
    _ = (max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1) ^ 2 *
          lpNorm (gradient f) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by ring

private lemma vec_sobolev_ball_sq {t : ℝ} {g : Euc3 → Euc3}
    (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_supp : tsupport g ⊆ Metric.ball 0 t) :
    lpNorm g 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
      9 * (max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1) ^ 2 *
        lpNorm (fderiv ℝ g) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
  let C_sob := max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1
  have hg_mem6 : MemLp g 6 (volume.restrict (Metric.ball 0 t)) :=
    (hg_cd.continuous.memLp_of_hasCompactSupport hg_cs).restrict _
  have hg_coord_cd (i : Fin 3) := contDiff_coord_vec hg_cd i
  have hg_coord_cs (i : Fin 3) : HasCompactSupport (fun x : Euc3 ↦ g x i) :=
    HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z i) hg_cs rfl
  have hg_coord_supp (i : Fin 3) : tsupport (fun x : Euc3 ↦ g x i) ⊆ Metric.ball 0 t :=
    (closure_minimal (fun x hx ↦ subset_tsupport g (by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by simp [h0])))
      (isClosed_tsupport g)).trans hg_supp
  have hpt6 (x : Euc3) : ‖g x‖ ^ 6 ≤ 9 * ∑ i : Fin 3, ‖g x i‖ ^ 6 := by
    have hsq : ‖g x‖ ^ 2 = ∑ i : Fin 3, (g x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    have hp6 : ‖g x‖ ^ 6 = (‖g x‖ ^ 2) ^ 3 := by ring
    rw [hp6, hsq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, show ∀ y : ℝ, |y| ^ 6 = (y ^ 2) ^ 3 by
      intro y; rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs]]
    set a := g x 0 ^ 2; set b := g x 1 ^ 2; set c := g x 2 ^ 2
    have ha : 0 ≤ a := sq_nonneg _; have hb : 0 ≤ b := sq_nonneg _; have hc : 0 ≤ c := sq_nonneg _
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
      mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)),
      mul_nonneg (add_nonneg hb hc) (sq_nonneg (b - c)),
      mul_nonneg (add_nonneg hc ha) (sq_nonneg (c - a))]
  have h_int_6 : (∫ x in Metric.ball 0 t, ‖g x‖ ^ 6) ≤
      9 * ∑ i : Fin 3, ∫ x in Metric.ball 0 t, ‖g x i‖ ^ 6 := by
    have hint_gi (i : Fin 3) : IntegrableOn (fun x : Euc3 ↦ ‖g x i‖ ^ 6) (Metric.ball 0 t) volume :=
      continuous_integrableOn_ball ((hg_coord_cd i).continuous.norm.pow 6) t
    rw [← integral_fin3_sum hint_gi, ← integral_const_mul]
    simp_rw [Fin.sum_univ_three]
    exact integral_ball_mono_of_continuous
      (f := fun x ↦ ‖g x‖ ^ 6)
      (g := fun x ↦ 9 * (‖g x 0‖ ^ 6 + ‖g x 1‖ ^ 6 + ‖g x 2‖ ^ 6))
      (hg_cd.continuous.norm.pow 6)
      ((continuous_const (y := (9 : ℝ))).mul ((((hg_coord_cd 0).continuous.norm.pow 6).add
        ((hg_coord_cd 1).continuous.norm.pow 6)).add ((hg_coord_cd 2).continuous.norm.pow 6)))
      t fun x ↦ by simpa [Fin.sum_univ_three] using hpt6 x
  have h_rpow_sum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      (a + b + c) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ) := by
    have hnn : 0 ≤ a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ) := by positivity
    have hcub : a + b + c ≤ (a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ)) ^ 3 := by
      have hr3 (y : ℝ) (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hy]; norm_num
      set x := a ^ (1 / 3 : ℝ); set y := b ^ (1 / 3 : ℝ); set z := c ^ (1 / 3 : ℝ)
      have hx : 0 ≤ x := Real.rpow_nonneg ha _; have hy : 0 ≤ y := Real.rpow_nonneg hb _
      have hz : 0 ≤ z := Real.rpow_nonneg hc _
      rw [← hr3 a ha, ← hr3 b hb, ← hr3 c hc]
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, mul_nonneg hx hy, mul_nonneg hy hz,
        mul_nonneg hz hx]
    calc (a + b + c) ^ (1 / 3 : ℝ)
        ≤ ((a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ)) ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hcub (by norm_num)
      _ = a ^ (1 / 3 : ℝ) + b ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num
  have h9_rpow : (9 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
    calc (9 : ℝ) ^ (1 / 3 : ℝ) ≤ ((3 : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 3 := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_sum_lp6 : lpNorm g 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
      3 * ∑ i : Fin 3, lpNorm (fun x : Euc3 ↦ g x i) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
    have hgi_mem (i : Fin 3) :
        MemLp (fun x : Euc3 ↦ g x i) 6 (volume.restrict (Metric.ball 0 t)) :=
      ((hg_coord_cd i).continuous.memLp_of_hasCompactSupport (hg_coord_cs i)).restrict _
    rw [lpNorm_six_sq_eq_setIntegral g hg_mem6]
    simp_rw [lpNorm_six_sq_eq_setIntegral _ (hgi_mem _)]
    calc (∫ x in Metric.ball 0 t, ‖g x‖ ^ 6) ^ (1 / 3 : ℝ)
        ≤ (9 * ∑ i : Fin 3, ∫ x in Metric.ball 0 t, ‖g x i‖ ^ 6) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) h_int_6
            (by norm_num)
      _ = (9 : ℝ) ^ (1 / 3 : ℝ) *
            (∑ i : Fin 3, ∫ x in Metric.ball 0 t, ‖g x i‖ ^ 6) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num)
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      _ ≤ 3 * ∑ i : Fin 3, (∫ x in Metric.ball 0 t, ‖g x i‖ ^ 6) ^ (1 / 3 : ℝ) := by
          refine mul_le_mul h9_rpow ?_
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
              integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) _) (by norm_num)
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          exact h_rpow_sum _ _ _
            (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
            (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
            (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have h_grad_sum :
      (∑ i : Fin 3, lpNorm (gradient (fun x : Euc3 ↦ g x i)) 2
          (volume.restrict (Metric.ball 0 t)) ^ 2) ≤
        3 * lpNorm (fderiv ℝ g) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
    have hgi_c (i : Fin 3) : Continuous (gradient (fun y : Euc3 ↦ g y i)) :=
      (contDiff_gradient_infty (hg_coord_cd i)).continuous
    have hgi_int (i : Fin 3) :
        IntegrableOn (fun x : Euc3 ↦ ‖gradient (fun y : Euc3 ↦ g y i) x‖ ^ 2)
          (Metric.ball 0 t) volume :=
      continuous_integrableOn_ball ((hgi_c i).norm.pow 2) t
    simp_rw [lpNorm_two_sq_eq_setIntegral _ (hgi_c _) Metric.isOpen_ball.measurableSet Subset.rfl]
    rw [lpNorm_two_sq_eq_setIntegral (fderiv ℝ g) (contDiff_fderiv_infty hg_cd).continuous
        Metric.isOpen_ball.measurableSet Subset.rfl,
      ← integral_const_mul, ← integral_fin3_sum hgi_int]
    simp_rw [Fin.sum_univ_three]
    refine integral_ball_mono_of_continuous
      (f := fun x ↦ (‖gradient (fun y ↦ g y 0) x‖ ^ 2 + ‖gradient (fun y ↦ g y 1) x‖ ^ 2) +
        ‖gradient (fun y ↦ g y 2) x‖ ^ 2)
      (g := fun x ↦ 3 * ‖fderiv ℝ g x‖ ^ 2)
      ((((hgi_c 0).norm.pow 2).add ((hgi_c 1).norm.pow 2)).add ((hgi_c 2).norm.pow 2))
      ((continuous_const (y := (3 : ℝ))).mul
        ((contDiff_fderiv_infty hg_cd).continuous.norm.pow 2)) t fun x ↦ ?_
    have hpt_grad : ∑ i : Fin 3, ‖gradient (fun y ↦ g y i) x‖ ^ 2 =
        frobNormSq (fderiv ℝ g x) := by
      rw [frobNormSq_eq_sum_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcg : fderiv ℝ (fun y ↦ g y i) x =
          (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ g x) :=
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (g x) i).comp x
          (hg_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [gradient_apply_eq_partialCoord, Real.norm_eq_abs, sq_abs]
      simp [partialCoord, hcg]
    calc (‖gradient (fun y ↦ g y 0) x‖ ^ 2 + ‖gradient (fun y ↦ g y 1) x‖ ^ 2) +
          ‖gradient (fun y ↦ g y 2) x‖ ^ 2
        = ∑ i : Fin 3, ‖gradient (fun y ↦ g y i) x‖ ^ 2 := by rw [Fin.sum_univ_three]
      _ = frobNormSq (fderiv ℝ g x) := hpt_grad
      _ ≤ 3 * ‖fderiv ℝ g x‖ ^ 2 := frobNormSq_le_three_mul_opNorm_sq (fderiv ℝ g x)
  have h_each_sob : (∑ i : Fin 3, lpNorm (fun x : Euc3 ↦ g x i) 6
      (volume.restrict (Metric.ball 0 t)) ^ 2) ≤
      C_sob ^ 2 * ∑ i : Fin 3, lpNorm (gradient (fun x : Euc3 ↦ g x i)) 2
        (volume.restrict (Metric.ball 0 t)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      scalar_sobolev_ball_sq (hg_coord_cd i) (hg_coord_cs i) (hg_coord_supp i)
  calc lpNorm g 6 (volume.restrict (Metric.ball 0 t)) ^ 2
      ≤ 3 * ∑ i : Fin 3, lpNorm (fun x : Euc3 ↦ g x i) 6
          (volume.restrict (Metric.ball 0 t)) ^ 2 := h_sum_lp6
    _ ≤ 3 * (C_sob ^ 2 * ∑ i : Fin 3, lpNorm (gradient (fun x : Euc3 ↦ g x i)) 2
          (volume.restrict (Metric.ball 0 t)) ^ 2) :=
        mul_le_mul_of_nonneg_left h_each_sob (by norm_num)
    _ ≤ 3 * (C_sob ^ 2 * (3 * lpNorm (fderiv ℝ g) 2
          (volume.restrict (Metric.ball 0 t)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_grad_sum (sq_nonneg _)) (by norm_num)
    _ = 9 * (max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1) ^ 2
          * lpNorm (fderiv ℝ g) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
        dsimp [C_sob]; ring

private lemma integral_ball_two_sum_le {t : ℝ} {f g1 g2 : Euc3 → ℝ}
    (hf : Continuous f) (hg1 : Continuous g1) (hg2 : Continuous g2)
    (hpt : ∀ x, f x ^ 2 ≤ 2 * g1 x ^ 2 + 2 * g2 x ^ 2) :
    (∫ x in Metric.ball 0 t, f x ^ 2) ≤
      2 * ((∫ x in Metric.ball 0 t, g1 x ^ 2) + (∫ x in Metric.ball 0 t, g2 x ^ 2)) := by
  have hi1 := continuous_integrableOn_ball (hg1.pow 2) t
  have hi2 := continuous_integrableOn_ball (hg2.pow 2) t
  calc (∫ x in Metric.ball 0 t, f x ^ 2)
      ≤ ∫ x in Metric.ball 0 t, (2 * g1 x ^ 2 + 2 * g2 x ^ 2) :=
        integral_ball_mono_of_continuous (f := fun x ↦ f x ^ 2)
          (g := fun x ↦ 2 * g1 x ^ 2 + 2 * g2 x ^ 2) (hf.pow 2)
          (((continuous_const (y := (2 : ℝ))).mul (hg1.pow 2)).add
            ((continuous_const (y := (2 : ℝ))).mul (hg2.pow 2))) t hpt
    _ = 2 * ((∫ x in Metric.ball 0 t, g1 x ^ 2) + (∫ x in Metric.ball 0 t, g2 x ^ 2)) := by
        rw [integral_add (f := fun x ↦ 2 * g1 x ^ 2) (g := fun x ↦ 2 * g2 x ^ 2)
          (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]; ring

/-- Sobolev `H¹₀(B_t) ↪ L⁶(B_t)` cut-off bound (`\eqref{ine3.3}`, lines 577–584 of `main.tex`),
derived via `TauCeti.norm_testFunctionLp_le_mul_norm_gradientTestFunctionLp`. -/
theorem sobolev_cutoff_l6_bound :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ {R t : ℝ}
        {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
        {η : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 0 < t →
        ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ContDiff ℝ ∞ θ →
        ContDiff ℝ ∞ η → tsupport η ⊆ Metric.ball 0 t →
        lpNorm (fun x ↦ η x • u x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
          lpNorm (fun x ↦ η x • v x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
          lpNorm (fun x ↦ (θ x - thetaMean R θ) * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
          C_S * (lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ η x • gradient θ x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ outerProd (u x) (gradient η x)) 2
              (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ outerProd (v x) (gradient η x)) 2
              (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ (θ x - thetaMean R θ) • gradient η x) 2
              (volume.restrict (Metric.ball 0 t)) ^ 2) := by
  let C_sob : ℝ :=
    (max (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3) (2 : ENNReal).toReal) 1 : ℝ≥0)
  refine ⟨18 * C_sob ^ 2 + 1, by positivity, fun {R t u v θ η} _hR _ht hu hv hθ hη hη_supp ↦ ?_⟩
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
      ((subset_tsupport η).trans (hη_supp.trans ball_subset_closedBall))
  have hgη_c : Continuous (gradient η) := (contDiff_gradient_infty hη).continuous
  have hvec_prod (w : Euc3 → Euc3) (hw : ContDiff ℝ ∞ w) :
      lpNorm (fun x ↦ η x • w x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
        18 * C_sob ^ 2 *
          (lpNorm (fun x ↦ η x • fderiv ℝ w x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ outerProd (w x) (gradient η x)) 2
              (volume.restrict (Metric.ball 0 t)) ^ 2) := by
    have hsob := vec_sobolev_ball_sq (hη.smul hw) hη_cs.smul_right
      ((tsupport_smul_subset_left w).trans hη_supp)
    have hfw_c : Continuous (fderiv ℝ w) := (contDiff_fderiv_infty hw).continuous
    have hfd_c : Continuous (fderiv ℝ (fun x ↦ η x • w x)) :=
      (contDiff_fderiv_infty (hη.smul hw)).continuous
    have hout_c : Continuous (fun x ↦ outerProd (w x) (gradient η x)) :=
      ((ContinuousLinearMap.smulRightL ℝ Euc3 Euc3).isBoundedBilinearMap.continuous).comp
        (((innerSL ℝ).continuous.comp hgη_c).prodMk hw.continuous)
    change lpNorm (fun x ↦ η x • w x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
      9 * C_sob ^ 2 *
        lpNorm (fderiv ℝ (fun x ↦ η x • w x)) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 at hsob
    rw [lpNorm_two_sq_eq_setIntegral _ hfd_c Metric.isOpen_ball.measurableSet Subset.rfl] at hsob
    rw [lpNorm_two_sq_eq_setIntegral (fun x ↦ η x • fderiv ℝ w x) (hη.continuous.smul hfw_c)
        Metric.isOpen_ball.measurableSet Subset.rfl,
      lpNorm_two_sq_eq_setIntegral (fun x ↦ outerProd (w x) (gradient η x)) hout_c
        Metric.isOpen_ball.measurableSet Subset.rfl]
    have hint_le := integral_ball_two_sum_le (t := t) hfd_c.norm
      (hη.continuous.smul hfw_c).norm hout_c.norm fun x ↦ by
        have hfd : fderiv ℝ (fun y ↦ η y • w y) x =
            η x • fderiv ℝ w x + outerProd (w x) (gradient η x) := by
          rw [fderiv_fun_smul (hη.differentiable (by simp) x) (hw.differentiable (by simp) x)]
          congr 1; ext h
          simp [outerProd_apply, gradient, InnerProductSpace.toDual_symm_apply, mul_comm]
        have htri : ‖fderiv ℝ (fun y ↦ η y • w y) x‖ ≤
            ‖η x • fderiv ℝ w x‖ + ‖outerProd (w x) (gradient η x)‖ := by
          rw [hfd]; exact norm_add_le _ _
        calc ‖fderiv ℝ (fun y ↦ η y • w y) x‖ ^ 2
            ≤ (‖η x • fderiv ℝ w x‖ + ‖outerProd (w x) (gradient η x)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ 2 * ‖η x • fderiv ℝ w x‖ ^ 2 + 2 * ‖outerProd (w x) (gradient η x)‖ ^ 2 := by
              nlinarith [sq_nonneg (‖η x • fderiv ℝ w x‖ - ‖outerProd (w x) (gradient η x)‖)]
    calc lpNorm (fun x ↦ η x • w x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2
        ≤ 9 * C_sob ^ 2 * ∫ x in Metric.ball 0 t, ‖fderiv ℝ (fun y ↦ η y • w y) x‖ ^ 2 := hsob
      _ ≤ 9 * C_sob ^ 2 * (2 * ((∫ x in Metric.ball 0 t, ‖η x • fderiv ℝ w x‖ ^ 2) +
            ∫ x in Metric.ball 0 t, ‖outerProd (w x) (gradient η x)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 18 * C_sob ^ 2 * ((∫ x in Metric.ball 0 t, ‖η x • fderiv ℝ w x‖ ^ 2) +
            ∫ x in Metric.ball 0 t, ‖outerProd (w x) (gradient η x)‖ ^ 2) := by ring
  let ϑ : Euc3 → ℝ := fun x ↦ θ x - thetaMean R θ
  have hϑ_cd : ContDiff ℝ ∞ ϑ := hθ.sub contDiff_const
  have hsob_ϑ := scalar_sobolev_ball_sq (hϑ_cd.mul hη) hη_cs.mul_left
    ((tsupport_mul_subset_right ϑ η).trans hη_supp)
  have hgθ_c : Continuous (gradient θ) := (contDiff_gradient_infty hθ).continuous
  have hgϑη_c : Continuous (gradient (fun x ↦ ϑ x * η x)) :=
    (contDiff_gradient_infty (hϑ_cd.mul hη)).continuous
  change lpNorm (fun x ↦ ϑ x * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
    C_sob ^ 2 * lpNorm (gradient (fun x ↦ ϑ x * η x)) 2
      (volume.restrict (Metric.ball 0 t)) ^ 2 at hsob_ϑ
  rw [lpNorm_two_sq_eq_setIntegral _ hgϑη_c Metric.isOpen_ball.measurableSet Subset.rfl] at hsob_ϑ
  rw [lpNorm_two_sq_eq_setIntegral (fun x ↦ η x • gradient θ x) (hη.continuous.smul hgθ_c)
      Metric.isOpen_ball.measurableSet Subset.rfl,
    lpNorm_two_sq_eq_setIntegral (fun x ↦ ϑ x • gradient η x) (hϑ_cd.continuous.smul hgη_c)
      Metric.isOpen_ball.measurableSet Subset.rfl]
  have hint_ϑ := integral_ball_two_sum_le (t := t) hgϑη_c.norm
    (hη.continuous.smul hgθ_c).norm (hϑ_cd.continuous.smul hgη_c).norm fun x ↦ by
      have hgr : gradient (fun y ↦ ϑ y * η y) x = η x • gradient θ x + ϑ x • gradient η x := by
        ext j; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          gradient_apply_eq_partialCoord, gradient_apply_eq_partialCoord,
          gradient_apply_eq_partialCoord,
          partialCoord_mul (hϑ_cd.differentiable (by simp) x) (hη.differentiable (by simp) x) j,
          smul_eq_mul, smul_eq_mul]
        have hθj : partialCoord j ϑ x = partialCoord j θ x := by
          change fderiv ℝ (θ - fun _ ↦ thetaMean R θ) x (EuclideanSpace.single j 1) = _
          rw [fderiv_sub (hθ.differentiable (by simp) x) (differentiableAt_const _)]
          simp [partialCoord]
        rw [hθj]; ring
      have htri : ‖gradient (fun y ↦ ϑ y * η y) x‖ ≤
          ‖η x • gradient θ x‖ + ‖ϑ x • gradient η x‖ := by
        rw [hgr]; exact norm_add_le _ _
      calc ‖gradient (fun y ↦ ϑ y * η y) x‖ ^ 2
          ≤ (‖η x • gradient θ x‖ + ‖ϑ x • gradient η x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * ‖η x • gradient θ x‖ ^ 2 + 2 * ‖ϑ x • gradient η x‖ ^ 2 := by
            nlinarith [sq_nonneg (‖η x • gradient θ x‖ - ‖ϑ x • gradient η x‖)]
  have hθ_bd : lpNorm (fun x ↦ ϑ x * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤
      2 * C_sob ^ 2 * ((∫ x in Metric.ball 0 t, ‖η x • gradient θ x‖ ^ 2) +
        ∫ x in Metric.ball 0 t, ‖ϑ x • gradient η x‖ ^ 2) := by
    calc lpNorm (fun x ↦ ϑ x * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2
        ≤ C_sob ^ 2 * ∫ x in Metric.ball 0 t, ‖gradient (fun y ↦ ϑ y * η y) x‖ ^ 2 := hsob_ϑ
      _ ≤ C_sob ^ 2 * (2 * ((∫ x in Metric.ball 0 t, ‖η x • gradient θ x‖ ^ 2) +
            ∫ x in Metric.ball 0 t, ‖ϑ x • gradient η x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_ϑ (sq_nonneg _)
      _ = 2 * C_sob ^ 2 * ((∫ x in Metric.ball 0 t, ‖η x • gradient θ x‖ ^ 2) +
            ∫ x in Metric.ball 0 t, ‖ϑ x • gradient η x‖ ^ 2) := by ring
  have hu_bd := hvec_prod u hu
  have hv_bd := hvec_prod v hv
  have hc1 : 18 * C_sob ^ 2 ≤ 18 * C_sob ^ 2 + 1 := by linarith
  have hc2 : 2 * C_sob ^ 2 ≤ 18 * C_sob ^ 2 + 1 := by nlinarith [sq_nonneg C_sob]
  have hnn1 : 0 ≤ lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ outerProd (u x) (gradient η x)) 2
        (volume.restrict (Metric.ball 0 t)) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnn2 : 0 ≤ lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ outerProd (v x) (gradient η x)) 2
        (volume.restrict (Metric.ball 0 t)) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnn3 : 0 ≤ (∫ x in Metric.ball 0 t, ‖η x • gradient θ x‖ ^ 2) +
      ∫ x in Metric.ball 0 t, ‖ϑ x • gradient η x‖ ^ 2 :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  change lpNorm (fun x ↦ η x • u x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ η x • v x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
      lpNorm (fun x ↦ ϑ x * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 ≤ _
  calc lpNorm (fun x ↦ η x • u x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
        lpNorm (fun x ↦ η x • v x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
        lpNorm (fun x ↦ ϑ x * η x) 6 (volume.restrict (Metric.ball 0 t)) ^ 2
      ≤ 18 * C_sob ^ 2 *
            (lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
              lpNorm (fun x ↦ outerProd (u x) (gradient η x)) 2
                (volume.restrict (Metric.ball 0 t)) ^ 2) +
          18 * C_sob ^ 2 *
            (lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
              lpNorm (fun x ↦ outerProd (v x) (gradient η x)) 2
                (volume.restrict (Metric.ball 0 t)) ^ 2) +
          2 * C_sob ^ 2 * ((∫ x in Metric.ball 0 t, ‖η x • gradient θ x‖ ^ 2) +
            ∫ x in Metric.ball 0 t, ‖ϑ x • gradient η x‖ ^ 2) := by
        linarith [hu_bd, hv_bd, hθ_bd]
    _ ≤ (18 * C_sob ^ 2 + 1) *
            (lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
              lpNorm (fun x ↦ outerProd (u x) (gradient η x)) 2
                (volume.restrict (Metric.ball 0 t)) ^ 2) +
          (18 * C_sob ^ 2 + 1) *
            (lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
              lpNorm (fun x ↦ outerProd (v x) (gradient η x)) 2
                (volume.restrict (Metric.ball 0 t)) ^ 2) +
          (18 * C_sob ^ 2 + 1) * ((∫ x in Metric.ball 0 t, ‖η x • gradient θ x‖ ^ 2) +
            ∫ x in Metric.ball 0 t, ‖ϑ x • gradient η x‖ ^ 2) := by
        gcongr
    _ = (18 * C_sob ^ 2 + 1) *
          (lpNorm (fun x ↦ η x • fderiv ℝ u x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ η x • fderiv ℝ v x) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            (∫ x in Metric.ball 0 t, ‖η x • gradient θ x‖ ^ 2) +
            lpNorm (fun x ↦ outerProd (u x) (gradient η x)) 2
              (volume.restrict (Metric.ball 0 t)) ^ 2 +
            lpNorm (fun x ↦ outerProd (v x) (gradient η x)) 2
              (volume.restrict (Metric.ball 0 t)) ^ 2 +
            ∫ x in Metric.ball 0 t, ‖ϑ x • gradient η x‖ ^ 2) := by ring

/-! ## Uniform Bogovskii Cut-Off Field (`\eqref{ine2.1}`–`\eqref{ine2.2}`) -/

private lemma continuous_classicalGradVec3C {Φ : Euc3 → EuclideanSpace ℂ (Fin 3)}
    (hΦ : ContDiff ℝ ∞ Φ) : Continuous (TauCeti.PDE.classicalGradVec3C Φ) := by
  have heq : TauCeti.PDE.classicalGradVec3C Φ = fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
      (partialDerivReal p.2 (fun y ↦ (Φ y p.1).re) x : ℂ) +
        Complex.I * (partialDerivReal p.2 (fun y ↦ (Φ y p.1).im) x : ℂ) :=
    funext (TauCeti.PDE.classicalGradVec3C_def Φ)
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 × Fin 3 ↦ ℂ)).symm.continuous.comp
    (continuous_pi fun p ↦ ?_)
  have hre := (contDiff_partialCoord_infty p.2 (Complex.reCLM.contDiff.comp
    ((contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞) (i := p.1)).comp hΦ))).continuous
  have him := (contDiff_partialCoord_infty p.2 (Complex.imCLM.contDiff.comp
    ((contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞) (i := p.1)).comp hΦ))).continuous
  have hre' : Continuous (partialDerivReal p.2 fun y ↦ (Φ y p.1).re) := by
    convert hre using 1; ext x; exact partialDerivReal_apply _ _ _
  have him' : Continuous (partialDerivReal p.2 fun y ↦ (Φ y p.1).im) := by
    convert him using 1; ext x; exact partialDerivReal_apply _ _ _
  exact (Complex.continuous_ofReal.comp hre').add
    ((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp him'))

private lemma norm_fderiv_realPart_le_classicalGradVec3C
    {Φ : Euc3 → EuclideanSpace ℂ (Fin 3)} (hΦ : ContDiff ℝ ∞ Φ) (x : Euc3) :
    ‖fderiv ℝ (fun y : Euc3 ↦
      (WithLp.toLp 2 fun j : Fin 3 ↦ (Φ y j).re : Euc3)) x‖ ≤
      ‖TauCeti.PDE.classicalGradVec3C Φ x‖ := by
  let v₁ : Euc3 → Euc3 := fun y ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (Φ y j).re
  have hv₁_cd : ContDiff ℝ ∞ v₁ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ Complex.reCLM.contDiff.comp ?_)
    exact (contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞) (i := j)).comp hΦ
  have hsq : ‖fderiv ℝ v₁ x‖ ^ 2 ≤ ‖TauCeti.PDE.classicalGradVec3C Φ x‖ ^ 2 := by
    refine (opNorm_sq_le_frobNormSq (fderiv ℝ v₁ x)).trans ?_
    rw [frobNormSq_eq_sum_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hcg : fderiv ℝ (fun y ↦ v₁ y i) x =
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ v₁ x) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (v₁ x) i).comp x
        (hv₁_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    have hentry : fderiv ℝ v₁ x (EuclideanSpace.single j 1) i =
        (TauCeti.PDE.classicalGradVec3C Φ x (i, j)).re := by
      have hpc : fderiv ℝ v₁ x (EuclideanSpace.single j 1) i =
          partialCoord j (fun y ↦ v₁ y i) x := by
        simp [partialCoord, hcg]
      rw [hpc, TauCeti.PDE.classicalGradVec3C_apply, partialDerivReal_apply]
      simp [partialCoord, v₁]
    rw [hentry]
    set z : ℂ := TauCeti.PDE.classicalGradVec3C Φ x (i, j)
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Uniform Bogovskii cut-off field (`\eqref{ine2.1}`–`\eqref{ine2.2}`, lines 390–406 of
`main.tex`): constructs a single smooth compactly supported solenoidal-correction vector field `w`
with `div w = u · ∇(η²)` on `B_t \ \overline{B}_{2t/3}` and a uniform constant `C_bog q > 0`
independent of `R, s, t, u, η` for every `1 < q`. -/
theorem exists_bogovskii_cutoff_field_all_q {C_η : ℝ} (hC_η : 0 < C_η) :
    ∃ (C_bog : ℝ → ℝ), (∀ {q : ℝ}, 1 < q → 0 < C_bog q) ∧
    ∀ {R s t : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
      {η : EuclideanSpace ℝ (Fin 3) → ℝ},
      0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
      ContDiff ℝ ∞ u → (∀ x, divVec u x = 0) →
      ContDiff ℝ ∞ η → (∀ x ∈ Metric.closedBall 0 s, η x = 1) →
      tsupport η ⊆ Metric.ball 0 t →
      (∀ x, ‖gradient (fun y ↦ (η y) ^ 2) x‖ ≤ C_η / (t - s)) →
      ∃ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ Metric.ball 0 t \ Metric.closedBall 0 (2 * t / 3) ∧
        (∀ x, divVec w x = ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ) ∧
        ∀ {q : ℝ}, 1 < q →
          lpNorm (fderiv ℝ w) (ENNReal.ofReal q)
            (volume.restrict (annulusSet (2 * t / 3) t)) ≤
            (C_bog q / (t - s)) *
              lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
  obtain ⟨d⟩ := TauCeti.PDE.exists_annularStarCover
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
  let C_ext : ℝ → ℝ := fun q ↦
    if hq : 1 < q then
      (d.exists_bogovskiiAnnExt (by norm_num : (0 : ℝ) < 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1) hq).choose
    else 1
  have hC_ext_pos : ∀ {q : ℝ}, 1 < q → 0 < C_ext q := fun {q} hq ↦ by
    simp only [C_ext, hq, ↓reduceDIte]
    exact (d.exists_bogovskiiAnnExt (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1) hq).choose_spec.choose_spec.1
  let C_bog : ℝ → ℝ := fun q ↦ C_ext q * C_η + 1
  refine ⟨C_bog, fun {q} hq ↦ by have := hC_ext_pos hq; positivity,
    fun {R s t u η} _hR hs hst _ht hu_cd hu_div hη_cd hη_one hη_supp hη_grad ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < s := by linarith
  have h2t3_lt_s : 2 * t / 3 < s := by linarith
  let A₁ : Set Euc3 := TauCeti.PDE.sphericalShell 3 (2 / 3) 1
  have hA₁_eq : A₁ = Metric.ball 0 1 \ Metric.closedBall 0 (2 / 3) := by
    ext x; simp [A₁, TauCeti.PDE.mem_sphericalShell, and_comm]
  let A : Set Euc3 := Metric.ball 0 t \ Metric.closedBall 0 (2 * t / 3)
  have htA₁ : t • A₁ = A := by
    ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', hA₁_eq]
    simp only [A, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_lt_iff₀ ht_pos, mul_one,
      and_comm]
    rw [inv_mul_le_iff₀ ht_pos, show t * (2 / 3) = 2 * t / 3 by ring]
  let f : Euc3 → ℝ := fun x ↦ ⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ
  have hη2_cd : ContDiff ℝ ∞ (fun y : Euc3 ↦ (η y) ^ 2) := hη_cd.pow 2
  have hf_cd : ContDiff ℝ ∞ f := hu_cd.inner ℝ (contDiff_gradient_infty hη2_cd)
  have hf_supp : tsupport f ⊆ A := by
    have hsub : tsupport f ⊆ tsupport η \ Metric.ball 0 s := by
      refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport η).sdiff Metric.isOpen_ball)
      rw [Function.mem_support] at hx
      refine ⟨?_, ?_⟩
      · by_contra hnot
        have hev : (fun y : Euc3 ↦ (η y) ^ 2) =ᶠ[𝓝 x] 0 :=
          Filter.eventuallyEq_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hnot)
            fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
        have hg0 : gradient (fun y ↦ (η y) ^ 2) x = 0 := by
          rw [gradient, hev.fderiv_eq, Pi.zero_def, fderiv_const_apply, map_zero]
        dsimp only [f] at hx; rw [hg0, inner_zero_right] at hx; exact hx rfl
      · intro hball
        have hev : (fun y : Euc3 ↦ (η y) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hball)
            fun y hy ↦ by rw [hη_one y (ball_subset_closedBall hy)]; norm_num
        have hg0 : gradient (fun y ↦ (η y) ^ 2) x = 0 := by
          rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
        dsimp only [f] at hx; rw [hg0, inner_zero_right] at hx; exact hx rfl
    refine hsub.trans fun x ⟨hx1, hx2⟩ ↦ ⟨hη_supp hx1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx2
    rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith
  have hf_mean : ∫ x in A, f x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf_supp hm)]
    have h_div_prod : ∀ x : Euc3, divVec (fun y : Euc3 ↦ (η y) ^ 2 • u y) x = f x := fun x ↦ by
      rw [divVec_smul_fun (hη2_cd.differentiable (by simp) x)
          (hu_cd.differentiable (by simp) x),
        hu_div x, mul_zero, add_zero, real_inner_comm]
    have h_vec_cd : ContDiff ℝ ∞ (fun y : Euc3 ↦ (η y) ^ 2 • u y) := hη2_cd.smul hu_cd
    have hη_cs : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
        ((subset_tsupport η).trans (hη_supp.trans ball_subset_closedBall))
    have h_vec_cs : HasCompactSupport (fun y : Euc3 ↦ (η y) ^ 2 • u y) := hη_cs.mul_left.smul_right
    have hint_j (j : Fin 3) :
        Integrable (partialCoord j (fun z : Euc3 ↦ ((η z) ^ 2 • u z) j)) volume :=
      integrable_of_cd0_cs (contDiff_partialCoord_infty j (contDiff_coord_vec h_vec_cd j))
        (hasCompactSupport_partialCoord
          (HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z j) h_vec_cs rfl) j)
    have hzero_j (j : Fin 3) :
        (∫ x : Euc3, partialCoord j (fun z : Euc3 ↦ ((η z) ^ 2 • u z) j) x) = 0 :=
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        ((contDiff_coord_vec h_vec_cd j).of_le (by simp))
        (HasCompactSupport.comp_left (g := fun z : Euc3 ↦ z j) h_vec_cs rfl) _
    have h_sum_eq : ∀ x : Euc3, f x =
        (partialCoord 0 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 0) x +
          partialCoord 1 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 1) x) +
        partialCoord 2 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 2) x := fun x ↦ by
      rw [← h_div_prod x, divVec_eq_sum_single (h_vec_cd.differentiable (by simp) x),
        Fin.sum_univ_three]
      simp only [partialCoord]
    simp_rw [h_sum_eq]
    rw [integral_add (f := fun x ↦ partialCoord 0 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 0) x +
          partialCoord 1 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 1) x)
        (g := partialCoord 2 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 2))
        ((hint_j 0).add (hint_j 1)) (hint_j 2),
      integral_add (f := partialCoord 0 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 0))
        (g := partialCoord 1 (fun z : Euc3 ↦ ((η z) ^ 2 • u z) 1))
        (hint_j 0) (hint_j 1),
      hzero_j 0, hzero_j 1, hzero_j 2, add_zero, add_zero]
  let g : Euc3 → ℝ := fun x ↦ t * f (t • x)
  have hpre : (fun x : Euc3 ↦ t • x) ⁻¹' A = A₁ := by
    rw [← htA₁]; ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective Euc3 ht_pos.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  have hg_cd : ContDiff ℝ ∞ g := contDiff_const.mul (hf_cd.comp (contDiff_id.const_smul t))
  have hg_supp : tsupport g ⊆ A₁ := by
    have hts : tsupport g ⊆ (fun x : Euc3 ↦ t • x) ⁻¹' tsupport f :=
      closure_minimal (fun x hx ↦ subset_tsupport f fun h0 ↦ hx (by simp [g, h0]))
        ((isClosed_tsupport f).preimage (continuous_const_smul t))
    exact hts.trans ((Set.preimage_mono hf_supp).trans hpre.subset)
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      ((subset_tsupport g).trans
        (hg_supp.trans (by rw [hA₁_eq]; exact sdiff_subset.trans ball_subset_closedBall)))
  let hC : Euc3 → ℂ := fun x ↦ (g x : ℂ)
  have hhC_cd : ContDiff ℝ ∞ hC := Complex.ofRealCLM.contDiff.comp hg_cd
  have hhC_ind : A₁.indicator hC = hC := by
    ext x
    by_cases hx : x ∈ A₁
    · exact Set.indicator_of_mem hx hC
    · rw [Set.indicator_of_notMem hx]
      simp [hC, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg_supp hm)]
  have hhC_re : IsSmoothCompactSupportedOn A₁ (fun x ↦ (hC x).re) := ⟨hg_cs, hg_cd, hg_supp⟩
  have hhC_im : IsSmoothCompactSupportedOn A₁ (fun x ↦ (hC x).im) := by
    have him0 : (fun x ↦ (hC x).im) = 0 := by ext x; simp [hC]
    rw [him0]
    exact ⟨HasCompactSupport.zero, contDiff_const, by rw [tsupport_zero]; exact empty_subset _⟩
  have hhC_mean : TauCeti.PDE.IsZeroMeanOn A₁ hC := by
    have hg_int : Integrable g (volume.restrict A₁) :=
      (hg_cd.continuous.integrable_of_hasCompactSupport hg_cs).integrableOn
    refine ⟨Complex.ofRealCLM.integrable_comp hg_int, ?_⟩
    change ∫ x in A₁, Complex.ofRealCLM (g x) = 0
    rw [Complex.ofRealCLM.integral_comp_comm hg_int]
    have he : MeasurableEmbedding (fun x : Euc3 ↦ t • x) :=
      measurableEmbedding_const_smul₀ ht_pos.ne'
    have hc_pos : 0 < t ^ (3 : ℕ) := pow_pos ht_pos 3
    have hmap : (volume.restrict A₁).map (fun x : Euc3 ↦ t • x) =
        ENNReal.ofReal ((t ^ (3 : ℕ))⁻¹) • volume.restrict A := by
      nth_rw 1 [← hpre, ← he.restrict_map, Measure.map_addHaar_smul volume ht_pos.ne',
        finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
    have hint0 : (∫ x in A₁, g x) = 0 := by
      rw [show (∫ x in A₁, g x) = t * ∫ x in A₁, f (t • x) from integral_const_mul t _,
        ← he.integral_map, hmap, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), smul_eq_mul, hf_mean]; ring
    rw [hint0, map_zero]
  obtain ⟨_, B₂, _, _, hlift₂, hsmooth₂, _⟩ := d.exists_bogovskiiAnnExt
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hB₂_eq, htest₂⟩ := hsmooth₂ hC hhC_re hhC_im hhC_mean
  let v₁ : Euc3 → Euc3 := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (d.bogovskiiAnnCl hC x j).re
  have hv₁_coord (j : Fin 3) : IsSmoothCompactSupportedOn A₁ (fun x ↦ v₁ x j) := by
    have hj := (htest₂ j).1; rw [hB₂_eq] at hj; exact hj
  have hv₁_cd : ContDiff ℝ ∞ v₁ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ (hv₁_coord j).2.1)
  have hv₁_tsupp : tsupport v₁ ⊆ A₁ := by
    have hsub : tsupport v₁ ⊆ ⋃ j : Fin 3, tsupport (fun x ↦ v₁ x j) :=
      closure_minimal (fun x hx ↦ by
        rw [Function.mem_support] at hx
        have hj : ∃ j : Fin 3, v₁ x j ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (by ext j; exact hall j)
        rcases hj with ⟨j, hxj⟩; exact mem_iUnion.mpr ⟨j, subset_tsupport _ hxj⟩)
        (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _)
    exact hsub.trans (iUnion_subset fun j ↦ (hv₁_coord j).2.2)
  have hbogCl_cd : ContDiff ℝ ∞ (d.bogovskiiAnnCl hC) := d.contDiff_bogovskiiAnnCl hhC_cd
  have hgradCl_c : Continuous (TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC)) :=
    continuous_classicalGradVec3C hbogCl_cd
  have hDBh_ae_of_approx {q : ℝ} (hp_ne : ENNReal.ofReal q ≠ 0)
      {DBh : Euc3 → TauCeti.PDE.Mat3C}
      (hDBh_mem : MemLp DBh (ENNReal.ofReal q) (volume.restrict A₁))
      (happrox : Tendsto (fun _ : ℕ ↦
        eLpNorm (DBh - TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC))
          (ENNReal.ofReal q) (volume.restrict A₁)) atTop (𝓝 0)) :
      DBh =ᵐ[volume.restrict A₁] TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC) := by
    have he0 : eLpNorm (DBh - TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC))
        (ENNReal.ofReal q) (volume.restrict A₁) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := eLpNorm
        (DBh - TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC))
        (ENNReal.ofReal q) (volume.restrict A₁))) happrox
    have hmeas : AEStronglyMeasurable
        (DBh - TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC)) (volume.restrict A₁) :=
      hDBh_mem.aestronglyMeasurable.sub hgradCl_c.aestronglyMeasurable.restrict
    have hsub0 :
        (DBh - TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC)) =ᵐ[volume.restrict A₁] 0 :=
      (eLpNorm_eq_zero_iff hp_ne).mp he0
    filter_upwards [hsub0] with x hx
    exact sub_eq_zero.mp hx
  have hv₁_div : ∀ x, divVec v₁ x = g x := by
    have hhC_mem2 : MemLp hC (ENNReal.ofReal 2) (volume.restrict A₁) :=
      (hhC_cd.continuous.memLp_of_hasCompactSupport
        (hg_cs.comp_left Complex.ofReal_zero)).restrict A₁
    obtain ⟨_, DBh, _, hdiv_ae, _, hDBh_mem, _, happrox₂⟩ := hlift₂ hC hhC_mean hhC_mem2
    have h0 : Tendsto (fun _ : ℕ ↦
        eLpNorm (A₁.indicator hC - hC) (ENNReal.ofReal 2) volume) atTop (𝓝 0) := by
      simp [hhC_ind]
    have hDBh_ae := hDBh_ae_of_approx (by norm_num) hDBh_mem
      ((happrox₂ (fun _ ↦ hC) (fun _ ↦ hhC_cd) h0).2)
    have hdiv_ae_real : (fun x ↦ divVec v₁ x) =ᵐ[volume.restrict A₁] g := by
      filter_upwards [hdiv_ae, hDBh_ae] with x hx hDB
      rw [hDB] at hx
      have hre := congrArg Complex.re hx
      rw [Complex.ofReal_re, TauCeti.PDE.divOfGrad_def, Fin.sum_univ_three,
        Complex.add_re, Complex.add_re] at hre
      rw [divVec_eq_sum_single (hv₁_cd.differentiable (by simp) x), Fin.sum_univ_three]
      have hpd (j : Fin 3) : fderiv ℝ (fun y ↦ v₁ y j) x (EuclideanSpace.single j 1) =
          (TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC) x (j, j)).re := by
        rw [TauCeti.PDE.classicalGradVec3C_apply, partialDerivReal_apply]; simp [v₁]
      rw [hpd 0, hpd 1, hpd 2]; exact hre
    have hdiv_c : Continuous (fun x ↦ divVec v₁ x) := by
      have heq : (fun x ↦ divVec v₁ x) =
          fun x ↦ (partialCoord 0 (fun y ↦ v₁ y 0) x + partialCoord 1 (fun y ↦ v₁ y 1) x) +
            partialCoord 2 (fun y ↦ v₁ y 2) x := funext fun x ↦ by
        rw [divVec_eq_sum_single (hv₁_cd.differentiable (by simp) x), Fin.sum_univ_three]
        simp only [partialCoord]
      rw [heq]
      exact (((contDiff_partialCoord_infty 0 (contDiff_coord_vec hv₁_cd 0)).continuous.add
        (contDiff_partialCoord_infty 1 (contDiff_coord_vec hv₁_cd 1)).continuous).add
        (contDiff_partialCoord_infty 2 (contDiff_coord_vec hv₁_cd 2)).continuous)
    have heq_on : EqOn (fun x ↦ divVec v₁ x) g A₁ :=
      Measure.eqOn_open_of_ae_eq hdiv_ae_real (TauCeti.PDE.isOpen_sphericalShell 3 (2 / 3) 1)
        hdiv_c.continuousOn hg_cd.continuous.continuousOn
    intro x
    by_cases hx : x ∈ A₁
    · exact heq_on hx
    · have h2 : x ∉ tsupport g := fun hm ↦ hx (hg_supp hm)
      have hdiv0 : divVec v₁ x = 0 := by
        rw [divVec_eq_sum_single (hv₁_cd.differentiable (by simp) x)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h1 : x ∉ tsupport (fun y ↦ v₁ y j) := fun hm ↦ hx ((hv₁_coord j).2.2 hm)
        rw [fderiv_of_notMem_tsupport ℝ h1]; simp
      rw [hdiv0, image_eq_zero_of_notMem_tsupport h2]
  let w : Euc3 → Euc3 := fun y ↦ v₁ (t⁻¹ • y)
  have hw_cd : ContDiff ℝ ∞ w := hv₁_cd.comp (contDiff_id.const_smul t⁻¹)
  have hw_tsupp : tsupport w ⊆ A := by
    have hts : tsupport w ⊆ (fun y : Euc3 ↦ t⁻¹ • y) ⁻¹' tsupport v₁ :=
      closure_minimal (fun _ hy ↦ subset_tsupport v₁ hy)
        ((isClosed_tsupport v₁).preimage (continuous_const_smul t⁻¹))
    rw [← htA₁]
    exact hts.trans fun y hy ↦ ⟨t⁻¹ • y, hv₁_tsupp hy, smul_inv_smul₀ ht_pos.ne' y⟩
  have hw_cs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
      ((subset_tsupport w).trans (hw_tsupp.trans (sdiff_subset.trans ball_subset_closedBall)))
  have hw_fderiv : ∀ y : Euc3, fderiv ℝ w y = t⁻¹ • fderiv ℝ v₁ (t⁻¹ • y) := fun y ↦ by
    have h1 : HasFDerivAt (fun z : Euc3 ↦ t⁻¹ • z) (t⁻¹ • ContinuousLinearMap.id ℝ Euc3) y :=
      (hasFDerivAt_id y).const_smul t⁻¹
    have h2 : HasFDerivAt v₁ (fderiv ℝ v₁ (t⁻¹ • y)) (t⁻¹ • y) :=
      (hv₁_cd.differentiable (by simp) _).hasFDerivAt
    have hcomp := h2.comp y h1
    have hderiv :
        fderiv ℝ w y = (fderiv ℝ v₁ (t⁻¹ • y)).comp (t⁻¹ • ContinuousLinearMap.id ℝ Euc3) :=
      hcomp.fderiv
    rw [hderiv]
    ext z
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  have hw_div : ∀ y, divVec w y = f y := fun y ↦ by
    have hwd := hw_cd.differentiable (by simp) y
    have hvd := hv₁_cd.differentiable (by simp) (t⁻¹ • y)
    have hv_r := hv₁_div (t⁻¹ • y)
    rw [divVec_eq_sum_single hvd] at hv_r
    rw [divVec_eq_sum_single hwd]
    have hc (j : Fin 3) :
        fderiv ℝ (fun z ↦ w z j) y (EuclideanSpace.single j 1) =
          t⁻¹ * fderiv ℝ (fun z ↦ v₁ z j) (t⁻¹ • y) (EuclideanSpace.single j 1) := by
      have hcw : fderiv ℝ (fun z ↦ w z j) y =
          (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j).comp (fderiv ℝ w y) :=
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (w y) j).comp y hwd.hasFDerivAt).fderiv
      have hcv : fderiv ℝ (fun z ↦ v₁ z j) (t⁻¹ • y) =
          (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j).comp (fderiv ℝ v₁ (t⁻¹ • y)) :=
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (v₁ (t⁻¹ • y)) j).comp (t⁻¹ • y)
          hvd.hasFDerivAt).fderiv
      rw [hcw, hw_fderiv y, hcv]; simp [smul_eq_mul]
    simp_rw [hc, ← Finset.mul_sum, hv_r]
    dsimp only [g]; rw [smul_inv_smul₀ ht_pos.ne' y, inv_mul_cancel_left₀ ht_pos.ne']
  refine ⟨w, hw_cd, hw_cs, hw_tsupp, hw_div, fun {q} hq ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  let hex := d.exists_bogovskiiAnnExt (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1) hq
  have hC_ext_eq : C_ext q = hex.choose := by simp only [C_ext, hq, ↓reduceDIte]
  obtain ⟨B_q, _, _, hlift_q, _, _⟩ := hex.choose_spec
  have hhC_memq : MemLp hC (ENNReal.ofReal q) (volume.restrict A₁) :=
    (hhC_cd.continuous.memLp_of_hasCompactSupport
      (hg_cs.comp_left Complex.ofReal_zero)).restrict A₁
  obtain ⟨_, DBh_q, _, _, _, hDBhq_mem, hbd_q, happrox_q⟩ := hlift_q hC hhC_mean hhC_memq
  have h0_q : Tendsto (fun _ : ℕ ↦
      eLpNorm (A₁.indicator hC - hC) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    simp [hhC_ind]
  have hDBhq_ae := hDBh_ae_of_approx hp_ne hDBhq_mem
    ((happrox_q (fun _ ↦ hC) (fun _ ↦ hhC_cd) h0_q).2)
  have hrest_A : volume.restrict (annulusSet (2 * t / 3) t) = volume.restrict A :=
    Measure.restrict_congr_set (annulusSet_ae_eq_ball_diff_closedBall (2 * t / 3) t)
  have hinvA : t⁻¹ • A = A₁ := by
    rw [← htA₁, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  have hdw_scale : lpNorm (fderiv ℝ w) (ENNReal.ofReal q) (volume.restrict A) =
      t⁻¹ * t ^ ((3 : ℝ) / q) * lpNorm (fderiv ℝ v₁) (ENNReal.ofReal q) (volume.restrict A₁) := by
    rw [show fderiv ℝ w = fun y : Euc3 ↦ t⁻¹ • fderiv ℝ v₁ (t⁻¹ • y) from funext hw_fderiv]
    change lpNorm ((t⁻¹ : ℝ) • fun y : Euc3 ↦ fderiv ℝ v₁ (t⁻¹ • y))
      (ENNReal.ofReal q) (volume.restrict A) = _
    rw [lpNorm_const_smul]
    change ‖t⁻¹‖ * lpNorm (fun y : Euc3 ↦ fderiv ℝ v₁ (t⁻¹ • y))
      (ENNReal.ofReal q) (volume.restrict A) = _
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
      lpNorm_comp_smul_eq (inv_pos.mpr ht_pos) hq0 A (fderiv ℝ v₁), hinvA,
      Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_div, neg_neg, mul_assoc]
  have hv₁_le_grad : lpNorm (fderiv ℝ v₁) (ENNReal.ofReal q) (volume.restrict A₁) ≤
      lpNorm (TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC)) (ENNReal.ofReal q)
        (volume.restrict A₁) := by
    have hcl_mem := hDBhq_mem.ae_eq hDBhq_ae
    refine ENNReal.toReal_mono hcl_mem.eLpNorm_lt_top.ne
      (eLpNorm_mono (contDiff_fderiv_infty hv₁_cd).continuous.aestronglyMeasurable.restrict
        (norm_fderiv_realPart_le_classicalGradVec3C hbogCl_cd))
  have hgrad_le_hC : lpNorm (TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC))
      (ENNReal.ofReal q) (volume.restrict A₁) ≤
      C_ext q * lpNorm hC (ENNReal.ofReal q) (volume.restrict A₁) := by
    have hlp_eq : lpNorm (TauCeti.PDE.classicalGradVec3C (d.bogovskiiAnnCl hC))
        (ENNReal.ofReal q) (volume.restrict A₁) =
        lpNorm DBh_q (ENNReal.ofReal q) (volume.restrict A₁) := by
      rw [lpNorm, lpNorm, eLpNorm_congr_ae hDBhq_ae]
    rw [hlp_eq, hC_ext_eq]
    exact (le_add_of_nonneg_left lpNorm_nonneg).trans hbd_q
  have hhC_scale : lpNorm hC (ENNReal.ofReal q) (volume.restrict A₁) =
      t * t ^ (-(3 : ℝ) / q) * lpNorm f (ENNReal.ofReal q) (volume.restrict A) := by
    have hlp_g : lpNorm hC (ENNReal.ofReal q) (volume.restrict A₁) =
        lpNorm g (ENNReal.ofReal q) (volume.restrict A₁) := by
      rw [lpNorm, lpNorm]; congr 1
      exact eLpNorm_congr_norm_ae hhC_cd.continuous.aestronglyMeasurable.restrict
        hg_cd.continuous.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun x ↦ Complex.norm_real (g x))
    rw [hlp_g]
    change lpNorm ((t : ℝ) • fun x : Euc3 ↦ f (t • x)) (ENNReal.ofReal q) (volume.restrict A₁) = _
    rw [lpNorm_const_smul]
    change ‖t‖ * lpNorm (fun x : Euc3 ↦ f (t • x)) (ENNReal.ofReal q) (volume.restrict A₁) = _
    rw [Real.norm_of_nonneg ht_pos.le, lpNorm_comp_smul_eq ht_pos hq0 A₁ f, htA₁, mul_assoc]
  have hf_le : lpNorm f (ENNReal.ofReal q) (volume.restrict A) ≤
      (C_η / (t - s)) * lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
    let g_dom : Euc3 → Euc3 := (annulusSet s t).indicator (fun y ↦ (C_η / (t - s)) • u y)
    have hc_nn : 0 ≤ C_η / (t - s) := div_nonneg hC_η.le (sub_nonneg.mpr hst.le)
    have hpt : ∀ x : Euc3, ‖f x‖ ≤ ‖g_dom x‖ := fun x ↦ by
      by_cases hx : x ∈ annulusSet s t
      · dsimp only [g_dom]
        rw [Set.indicator_of_mem hx, norm_smul, Real.norm_of_nonneg hc_nn, Real.norm_eq_abs]
        calc |⟪u x, gradient (fun y ↦ (η y) ^ 2) x⟫_ℝ|
            ≤ ‖u x‖ * ‖gradient (fun y ↦ (η y) ^ 2) x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u x‖ * (C_η / (t - s)) :=
              mul_le_mul_of_nonneg_left (hη_grad x) (norm_nonneg _)
          _ = (C_η / (t - s)) * ‖u x‖ := mul_comm _ _
      · dsimp only [g_dom]
        rw [Set.indicator_of_notMem hx, norm_zero]
        have hf0 : f x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hm; have hmem := hf_supp hm; apply hx
          refine ⟨hmem.1, fun hball ↦ ?_⟩
          have hev_f : f =ᶠ[𝓝 x] 0 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
            have hev_y : (fun z : Euc3 ↦ (η z) ^ 2) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
              rw [hη_one z (ball_subset_closedBall hz)]; norm_num
            have hg_y : gradient (fun z : Euc3 ↦ (η z) ^ 2) y = 0 := by
              rw [gradient, hev_y.fderiv_eq, fderiv_const_apply, map_zero]
            dsimp only [f]; rw [hg_y, inner_zero_right]; rfl
          exact notMem_tsupport_iff_eventuallyEq.mpr hev_f hm
        simp [hf0]
    have hmem_u := memLp_of_continuous_subset hu_cd.continuous (measurableSet_annulusSet s t)
      (Set.sdiff_subset (s := Metric.ball 0 t) (t := Metric.ball 0 s)) (ENNReal.ofReal q)
    have h1 : eLpNorm f (ENNReal.ofReal q) (volume.restrict A) ≤
        eLpNorm g_dom (ENNReal.ofReal q) (volume.restrict A) :=
      eLpNorm_mono hf_cd.continuous.aestronglyMeasurable.restrict hpt
    have h2 : eLpNorm g_dom (ENNReal.ofReal q) (volume.restrict A) ≤
        eLpNorm g_dom (ENNReal.ofReal q) volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    have h3 : eLpNorm g_dom (ENNReal.ofReal q) volume =
        ENNReal.ofReal (C_η / (t - s)) *
          eLpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by
      dsimp only [g_dom]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_annulusSet s t).nullMeasurableSet,
        show (fun y : Euc3 ↦ (C_η / (t - s)) • u y) = (C_η / (t - s)) • u by rfl,
        eLpNorm_const_smul, Real.eNorm_of_nonneg hc_nn]
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_u.eLpNorm_lt_top.ne)
      ((h1.trans h2).trans_eq h3)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn] at htr
  have hcancel : (t⁻¹ * t ^ ((3 : ℝ) / q)) * (t * t ^ (-(3 : ℝ) / q)) = 1 := by
    have h0 : (3 : ℝ) / q + -(3 : ℝ) / q = 0 := by ring
    calc (t⁻¹ * t ^ ((3 : ℝ) / q)) * (t * t ^ (-(3 : ℝ) / q))
        = (t⁻¹ * t) * (t ^ ((3 : ℝ) / q) * t ^ (-(3 : ℝ) / q)) := by ring
      _ = 1 * t ^ ((3 : ℝ) / q + -(3 : ℝ) / q) := by
          rw [inv_mul_cancel₀ ht_pos.ne', ← Real.rpow_add ht_pos]
      _ = 1 := by rw [h0, Real.rpow_zero, mul_one]
  have hsub_pos : 0 < t - s := sub_pos.mpr hst
  have hlp_u_nn : 0 ≤ lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) :=
    lpNorm_nonneg
  rw [hrest_A, hdw_scale]
  calc t⁻¹ * t ^ ((3 : ℝ) / q) * lpNorm (fderiv ℝ v₁) (ENNReal.ofReal q) (volume.restrict A₁)
      ≤ t⁻¹ * t ^ ((3 : ℝ) / q) *
          (C_ext q * (t * t ^ (-(3 : ℝ) / q) *
            lpNorm f (ENNReal.ofReal q) (volume.restrict A))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hhC_scale]; exact hv₁_le_grad.trans hgrad_le_hC
    _ = C_ext q * ((t⁻¹ * t ^ ((3 : ℝ) / q)) * (t * t ^ (-(3 : ℝ) / q))) *
          lpNorm f (ENNReal.ofReal q) (volume.restrict A) := by ring
    _ = C_ext q * lpNorm f (ENNReal.ofReal q) (volume.restrict A) := by rw [hcancel, mul_one]
    _ ≤ C_ext q * ((C_η / (t - s)) *
          lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t))) :=
        mul_le_mul_of_nonneg_left hf_le (hC_ext_pos hq).le
    _ = (C_ext q * C_η / (t - s)) *
          lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) := by ring
    _ ≤ (C_bog q / (t - s)) *
          lpNorm u (ENNReal.ofReal q) (volume.restrict (annulusSet s t)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by dsimp only [C_bog]; linarith) hsub_pos.le) hlp_u_nn


end Papers.arxiv_2504_17285

end
end
