module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00133.MeanFieldLimit
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Wasserstein Compactness, Equicontinuity, and Arzelà–Ascoli Subsequence Extraction

Compact-box probability-measure compactness, equivalence of narrow and `W_p` (`1 ≤ p < ∞`)
convergence on compact boxes, the Benamou–Brenier `W_p`-Lipschitz bound for continuity equations,
and Arzelà–Ascoli subsequence extraction for asymptotically Lipschitz curves, supporting Section 4.3
(`thm:stability_ste` Step 2 and constraint preservation, `main.tex` lines 788–802, 931–935) and
Appendix A.4 (`thm:mf`) of `arXiv:2509.00133v1`. All results use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open TauCeti (wassersteinEDist HasFiniteMoment IsCoupling IsContinuityEquation WassersteinSpace)
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2509_00133

/-! ### Compact boxes and probability measures supported in them -/

/-- The coordinate-supremum compact box `{w | ‖w‖_∞ ≤ M_★}` in `EuclideanSpace ℝ (Fin m)`. -/
def boxSet (m : ℕ) (Mstar : ℝ) : Set (EuclideanSpace ℝ (Fin m)) := {w | vecMaxNorm w ≤ Mstar}
theorem boxSet_def (m : ℕ) (Mstar : ℝ) :
    boxSet m Mstar = {w : EuclideanSpace ℝ (Fin m) | vecMaxNorm w ≤ Mstar} := by rfl
@[simp] theorem mem_boxSet_iff {m : ℕ} {Mstar : ℝ} {w : EuclideanSpace ℝ (Fin m)} :
    w ∈ boxSet m Mstar ↔ vecMaxNorm w ≤ Mstar := by rfl
theorem isClosed_boxSet (m : ℕ) (Mstar : ℝ) : IsClosed (boxSet m Mstar) :=
  isClosed_le (lipschitzWith_vecMaxNorm m).continuous continuous_const
theorem norm_le_of_mem_boxSet {m : ℕ} {Mstar : ℝ} {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ boxSet m Mstar) : ‖w‖ ≤ √(m : ℝ) * Mstar :=
  (norm_le_sqrt_mul_vecMaxNorm w).trans (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _))
theorem isBounded_boxSet (m : ℕ) (Mstar : ℝ) : Bornology.IsBounded (boxSet m Mstar) :=
  (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mpr
    ⟨√(m : ℝ) * max Mstar 0, fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_of_mem_boxSet hw).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _))⟩
theorem isCompact_boxSet (m : ℕ) (Mstar : ℝ) : IsCompact (boxSet m Mstar) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boxSet m Mstar) (isBounded_boxSet m Mstar)
theorem measurableSet_boxSet (m : ℕ) (Mstar : ℝ) : MeasurableSet (boxSet m Mstar) :=
  (isClosed_boxSet m Mstar).measurableSet

/-- Probability measures on `EuclideanSpace ℝ (Fin m)` supported in `boxSet m Mstar`. -/
def compactBoxMeasures (m : ℕ) (Mstar : ℝ) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) :=
  {μ | μ.toMeasure (boxSet m Mstar)ᶜ = 0}
theorem compactBoxMeasures_def (m : ℕ) (Mstar : ℝ) :
    compactBoxMeasures m Mstar =
      {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) | μ.toMeasure (boxSet m Mstar)ᶜ = 0} := by
  rfl
@[simp] theorem mem_compactBoxMeasures_iff {m : ℕ} {Mstar : ℝ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))} :
    μ ∈ compactBoxMeasures m Mstar ↔ μ.toMeasure (boxSet m Mstar)ᶜ = 0 := by rfl

/-- Compactness of `compactBoxMeasures m Mstar` in the narrow (`ProbabilityMeasure`) topology. -/
theorem isCompact_compactBoxMeasures (m : ℕ) (Mstar : ℝ) :
    IsCompact (compactBoxMeasures m Mstar) := by
  have hclosed : IsClosed (Set.range (ProbabilityMeasure.toFiniteMeasure :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) → _)) := by
    rw [ProbabilityMeasure.range_toFiniteMeasure]
    exact isClosed_eq FiniteMeasure.continuous_mass continuous_const
  have hpre : ProbabilityMeasure.toFiniteMeasure ⁻¹'
      {μ : FiniteMeasure (EuclideanSpace ℝ (Fin m)) | μ.mass ≤ 1 ∧ μ (boxSet m Mstar)ᶜ = 0} =
      compactBoxMeasures m Mstar := by
    ext μ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ProbabilityMeasure.mass_toFiniteMeasure,
      le_rfl, true_and, ProbabilityMeasure.coeFn_toFiniteMeasure, ProbabilityMeasure.coeFn_def,
      ENNReal.toNNReal_eq_zero_iff, measure_ne_top, or_false, mem_compactBoxMeasures_iff]
  rw [← hpre]
  exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding _).toIsInducing.isCompact_preimage hclosed
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact (1 : ℝ≥0) (isCompact_boxSet m Mstar))

section CompactBox

variable {m : ℕ} {Mstar : ℝ} {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}

theorem ae_mem_boxSet_of_mem_compactBoxMeasures (hμ : μ ∈ compactBoxMeasures m Mstar) :
    ∀ᵐ w ∂μ.toMeasure, w ∈ boxSet m Mstar := ae_iff.mpr hμ
theorem nonneg_of_mem_compactBoxMeasures (hμ : μ ∈ compactBoxMeasures m Mstar) : 0 ≤ Mstar := by
  by_contra hlt; push Not at hlt
  have hempty : boxSet m Mstar = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
    not_lt_of_ge ((vecMaxNorm_nonneg w).trans hw) hlt
  simp [mem_compactBoxMeasures_iff, hempty] at hμ
theorem hasFiniteMoment_of_mem_compactBoxMeasures {p : ℝ≥0∞}
    (hμ : μ ∈ compactBoxMeasures m Mstar) : HasFiniteMoment p μ.toMeasure :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isBounded_boxSet m Mstar)
    (ae_mem_boxSet_of_mem_compactBoxMeasures hμ)

/-- Uniform second-moment bound `∫ ‖w‖² dμ ≤ (√m M_★)²` on `compactBoxMeasures m Mstar`
(`main.tex` line 796). -/
theorem integral_norm_sq_le_of_mem_compactBoxMeasures (hμ : μ ∈ compactBoxMeasures m Mstar) :
    ∫ w, ‖w‖ ^ 2 ∂μ.toMeasure ≤ (√(m : ℝ) * Mstar) ^ 2 := by
  have hle : ∀ᵐ w ∂μ.toMeasure, ‖w‖ ^ 2 ≤ (√(m : ℝ) * Mstar) ^ 2 :=
    (ae_mem_boxSet_of_mem_compactBoxMeasures hμ).mono fun w hw ↦
      pow_le_pow_left₀ (norm_nonneg w) (norm_le_of_mem_boxSet hw) 2
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2) μ.toMeasure :=
    Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable ((√(m : ℝ) * Mstar) ^ 2) <|
      hle.mono fun w hw ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  exact (integral_mono_ae hint (integrable_const _) hle).trans_eq (by simp)

private lemma ae_dist_le_of_isCoupling (hμ : μ ∈ compactBoxMeasures m Mstar)
    (hν : ν ∈ compactBoxMeasures m Mstar)
    {π : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))}
    (hπ : IsCoupling π μ.toMeasure ν.toMeasure) :
    ∀ᵐ z ∂π, dist z.1 z.2 ≤ 2 * √(m : ℝ) * Mstar := by
  have h1 : ∀ᵐ z ∂π, z.1 ∈ boxSet m Mstar := ae_iff.mpr <| by
    change π (Prod.fst ⁻¹' (boxSet m Mstar)ᶜ) = 0
    rw [← Measure.map_apply measurable_fst (measurableSet_boxSet m Mstar).compl, ← Measure.fst,
      hπ.fst_eq]; exact hμ
  have h2 : ∀ᵐ z ∂π, z.2 ∈ boxSet m Mstar := ae_iff.mpr <| by
    change π (Prod.snd ⁻¹' (boxSet m Mstar)ᶜ) = 0
    rw [← Measure.map_apply measurable_snd (measurableSet_boxSet m Mstar).compl, ← Measure.snd,
      hπ.snd_eq]; exact hν
  filter_upwards [h1, h2] with z hz1 hz2
  rw [dist_eq_norm]; linarith [norm_sub_le z.1 z.2, norm_le_of_mem_boxSet hz1,
    norm_le_of_mem_boxSet hz2]

/-- Uniform `p`-Wasserstein diameter bound `W_p(μ, ν) ≤ 2 √m M_★` on `compactBoxMeasures`. -/
theorem wassersteinEDist_le_of_mem_compactBoxMeasures (hμ : μ ∈ compactBoxMeasures m Mstar)
    (hν : ν ∈ compactBoxMeasures m Mstar) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    wassersteinEDist p μ.toMeasure ν.toMeasure ≤ ENNReal.ofReal (2 * √(m : ℝ) * Mstar) := by
  let π := μ.toMeasure.prod ν.toMeasure
  have hπ : IsCoupling π μ.toMeasure ν.toMeasure := TauCeti.isCoupling_prod μ.toMeasure ν.toMeasure
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine (TauCeti.wassersteinEDist_le hπ p).trans <| (eLpNorm_mono_eNorm_ae
    (continuous_edist.comp_aestronglyMeasurable₂ continuous_fst.aestronglyMeasurable
      continuous_snd.aestronglyMeasurable) (g := fun _ ↦ ENNReal.ofReal (2 * √(m : ℝ) * Mstar))
    ((ae_dist_le_of_isCoupling hμ hν hπ).mono fun z hz ↦ by
      simpa [edist_dist] using ENNReal.ofReal_le_ofReal hz)).trans ?_
  rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero π)]; simp

private lemma wassersteinEDist_ne_top_of_mem (hμ : μ ∈ compactBoxMeasures m Mstar)
    (hν : ν ∈ compactBoxMeasures m Mstar) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    wassersteinEDist p μ.toMeasure ν.toMeasure ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_le_of_mem_compactBoxMeasures hμ hν hp0)

private lemma wassersteinEDist_toReal_triangle
    {μ₁ μ₂ μ₃ μ₄ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (h₁ : μ₁ ∈ compactBoxMeasures m Mstar) (h₂ : μ₂ ∈ compactBoxMeasures m Mstar)
    (h₃ : μ₃ ∈ compactBoxMeasures m Mstar) (h₄ : μ₄ ∈ compactBoxMeasures m Mstar)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (wassersteinEDist p μ₁.toMeasure μ₄.toMeasure).toReal ≤
      (wassersteinEDist p μ₁.toMeasure μ₂.toMeasure).toReal +
      (wassersteinEDist p μ₂.toMeasure μ₃.toMeasure).toReal +
      (wassersteinEDist p μ₃.toMeasure μ₄.toMeasure).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hne1 := wassersteinEDist_ne_top_of_mem h₁ h₂ hp0
  have hne2 := wassersteinEDist_ne_top_of_mem h₂ h₃ hp0
  have hne3 := wassersteinEDist_ne_top_of_mem h₃ h₄ hp0
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, ENNReal.add_ne_top.mpr ⟨hne2, hne3⟩⟩)
    ((TauCeti.wassersteinEDist_triangle measurable_edist hp μ₁.toMeasure μ₂.toMeasure
      μ₄.toMeasure).trans (add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist
        hp μ₂.toMeasure μ₃.toMeasure μ₄.toMeasure)))
  rw [ENNReal.toReal_add hne1 (ENNReal.add_ne_top.mpr ⟨hne2, hne3⟩),
    ENNReal.toReal_add hne2 hne3] at h; linarith

/-! ### Equivalence of narrow and `W_p` convergence on compact boxes -/

private lemma integrableOn_Ioc_of_antitone_unit {f : ℝ → ℝ} (hanti : Antitone f)
    (hnn : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ 1) (a b : ℝ) : IntegrableOn f (Ioc a b) :=
  Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    hanti.measurable.aestronglyMeasurable <| Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn u)]; exact hle u

/-- Quantitative control of `W_1` by the Lévy–Prokhorov distance on `compactBoxMeasures`: if
`d_LP(μ, ν) < ε`, then `W_1(μ, ν) ≤ (1 + 2 √m M_★) ε`. -/
theorem wassersteinEDist_one_le_of_levyProkhorovEDist_lt (hμ : μ ∈ compactBoxMeasures m Mstar)
    (hν : ν ∈ compactBoxMeasures m Mstar) {ε : ℝ} (hε : 0 < ε)
    (hLP : levyProkhorovEDist μ.toMeasure ν.toMeasure < ENNReal.ofReal ε) :
    wassersteinEDist 1 μ.toMeasure ν.toMeasure ≤
      ENNReal.ofReal ((1 + 2 * √(m : ℝ) * Mstar) * ε) := by
  let R : ℝ := √(m : ℝ) * Mstar
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (nonneg_of_mem_compactBoxMeasures hμ)
  have hW1_eq : wassersteinEDist 1 μ.toMeasure ν.toMeasure =
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * R)))
        μ.toMeasure ν.toMeasure := by
    rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    refine TauCeti.transportCost_congr fun π hπ ↦
      (ae_dist_le_of_isCoupling hμ hν hπ).mono fun z hz ↦ ?_
    dsimp only; rw [edist_dist, min_eq_left (by simpa [R, mul_assoc] using hz)]
  obtain ⟨f, hf_lip, hf_bd, hf_eq⟩ :=
    TauCeti.exists_lipschitzWith_norm_le_integral_sub_integral_eq_transportCost_truncated_dist
      (μ := μ.toMeasure) (ν := ν.toMeasure) hR (by simp)
  rw [hW1_eq, ← hf_eq]
  have hf_abs : ∀ w, -R ≤ f w ∧ f w ≤ R := fun w ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using hf_bd w)
  let g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun w ↦ f w + R, hf_lip.continuous.add continuous_const⟩ (2 * R) fun x y ↦ by
      rw [Real.dist_eq]; dsimp; exact abs_le.mpr
        ⟨by linarith [(hf_abs x).1, (hf_abs y).2], by linarith [(hf_abs x).2, (hf_abs y).1]⟩
  have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ by dsimp [g]; linarith [(hf_abs w).1]
  have hg_norm : ‖g‖ ≤ 2 * R := (BoundedContinuousFunction.norm_le (by positivity)).mpr fun w ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn w)]; dsimp [g]; linarith [(hf_abs w).2]
  have hg_add : ∀ ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      ∫ w, g w ∂ρ.toMeasure = (∫ w, f w ∂ρ.toMeasure) + R := fun ρ ↦ by
    have hint := Integrable.of_bound hf_lip.continuous.aestronglyMeasurable R
      (Eventually.of_forall hf_bd) (μ := ρ.toMeasure)
    change ∫ w, (f w + R) ∂ρ.toMeasure = _
    rw [integral_add hint (integrable_const R), integral_const, probReal_univ, one_smul]
  have hstep1 := BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt
    μ.toMeasure ν.toMeasure hε hLP g (Eventually.of_forall hg_nn)
  let φ : ℝ → ℝ := fun u ↦ ν.toMeasure.real {a | u ≤ g a}
  have hφ_anti : Antitone φ := fun _ _ hle ↦ measureReal_mono fun _ ha ↦ hle.trans ha
  have hφ_le1 : ∀ u, φ u ≤ 1 := fun u ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hφ_int := integrableOn_Ioc_of_antitone_unit hφ_anti (fun _ ↦ measureReal_nonneg) hφ_le1
  have hchain : ∫ t in Ioc 0 ‖g‖, ν.toMeasure.real (Metric.thickening ε {a | t ≤ g a}) ≤
      ε + ∫ w, g w ∂ν.toMeasure := by
    have hhead : ∫ u in Ioc (-ε) 0, φ u ≤ ε := by
      simpa [Real.volume_real_Ioc_of_le (neg_nonpos.mpr hε.le)] using setIntegral_mono
        (hφ_int (-ε) 0) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hφ_le1
    calc ∫ t in Ioc 0 ‖g‖, ν.toMeasure.real (Metric.thickening ε {a | t ≤ g a})
        ≤ ∫ t in Ioc 0 ‖g‖, φ (t - ε) := setIntegral_mono
          (integrableOn_Ioc_of_antitone_unit (fun _ _ hle ↦ measureReal_mono <|
            Metric.thickening_subset_of_subset ε fun _ ha ↦ hle.trans ha)
            (fun _ ↦ measureReal_nonneg)
            (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ) 0 ‖g‖)
          (integrableOn_Ioc_of_antitone_unit (fun _ _ hle ↦ hφ_anti (sub_le_sub_right hle ε))
            (fun _ ↦ measureReal_nonneg) (fun _ ↦ hφ_le1 _) 0 ‖g‖)
          fun t ↦ measureReal_mono fun x hx ↦ by
            obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
            have ha' : t ≤ g a := ha; have h1 := hf_lip.dist_le_mul a x
            rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at h1
            have hsub : g a - g x ≤ dist x a := (le_abs_self _).trans (by simpa [g] using h1)
            change t - ε ≤ g x; linarith
      _ = ∫ u in Ioc (-ε) (‖g‖ - ε), φ u := by
          rw [← intervalIntegral.integral_of_le (norm_nonneg g),
            intervalIntegral.integral_comp_sub_right φ ε, zero_sub,
            intervalIntegral.integral_of_le (by linarith [norm_nonneg g])]
      _ ≤ ∫ u in Ioc (-ε) 0 ∪ Ioc 0 ‖g‖, φ u :=
          setIntegral_mono_set ((hφ_int (-ε) 0).union (hφ_int 0 ‖g‖))
            (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun u hu ↦
              (le_or_gt u 0).imp (fun h0 ↦ ⟨hu.1, h0⟩) (fun h0 ↦ ⟨h0, hu.2.trans (by linarith)⟩))
      _ = (∫ u in Ioc (-ε) 0, φ u) + ∫ u in Ioc 0 ‖g‖, φ u :=
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hφ_int (-ε) 0) (hφ_int 0 ‖g‖)
      _ ≤ ε + ∫ w, g w ∂ν.toMeasure := by
          rw [← BoundedContinuousFunction.integral_eq_integral_meas_le g ν.toMeasure
            (Eventually.of_forall hg_nn)]; linarith
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul : ε * ‖g‖ ≤ ε * (2 * R) := mul_le_mul_of_nonneg_left hg_norm hε.le
  dsimp [R] at hmul; linarith [hg_add μ, hg_add ν]

/-- Comparison `W_p(μ, ν)^p ≤ (2 √m M_★)^{p - 1} W_1(μ, ν)` for `1 ≤ p < ∞` on
`compactBoxMeasures m Mstar`. -/
theorem wassersteinEDist_rpow_le_mul_wassersteinEDist_one (hμ : μ ∈ compactBoxMeasures m Mstar)
    (hν : ν ∈ compactBoxMeasures m Mstar) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    wassersteinEDist p μ.toMeasure ν.toMeasure ^ p.toReal ≤
      ENNReal.ofReal (2 * √(m : ℝ) * Mstar) ^ (p.toReal - 1) *
        wassersteinEDist 1 μ.toMeasure ν.toMeasure := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top μ.toMeasure ν.toMeasure
    ⟨μ.toMeasure.prod ν.toMeasure, TauCeti.isCoupling_prod _ _⟩
  have hW1_eq : ∫⁻ z, edist z.1 z.2 ∂π = wassersteinEDist 1 μ.toMeasure ν.toMeasure := by
    rw [← hπ_opt, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]; simp
  calc wassersteinEDist p μ.toMeasure ν.toMeasure ^ p.toReal
      ≤ ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π :=
        TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp_top hπ
    _ ≤ ∫⁻ z, ENNReal.ofReal (2 * √(m : ℝ) * Mstar) ^ (p.toReal - 1) * edist z.1 z.2 ∂π := by
        refine lintegral_mono_ae ((ae_dist_le_of_isCoupling hμ hν hπ).mono fun z hz ↦ ?_)
        have hed : edist z.1 z.2 ≤ ENNReal.ofReal (2 * √(m : ℝ) * Mstar) := by
          simpa [edist_dist] using ENNReal.ofReal_le_ofReal hz
        conv_lhs =>
          rw [show p.toReal = (p.toReal - 1) + 1 by ring,
            ENNReal.rpow_add_of_nonneg (p.toReal - 1) 1 (sub_nonneg.mpr hp1) zero_le_one,
            ENNReal.rpow_one]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hed (sub_nonneg.mpr hp1)) bot_le
    _ = ENNReal.ofReal (2 * √(m : ℝ) * Mstar) ^ (p.toReal - 1) *
          wassersteinEDist 1 μ.toMeasure ν.toMeasure := by
        rw [lintegral_const_mul _ measurable_edist, hW1_eq]

/-- Narrow convergence in `compactBoxMeasures m Mstar` implies `W_1` convergence. -/
theorem tendsto_wassersteinEDist_one_of_tendsto_probabilityMeasure {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμs : ∀ i, μs i ∈ compactBoxMeasures m Mstar) (hμ : μ ∈ compactBoxMeasures m Mstar)
    (htend : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ wassersteinEDist 1 (μs i).toMeasure μ.toMeasure) l (𝓝 0) := by
  have hM : 0 ≤ Mstar := nonneg_of_mem_compactBoxMeasures hμ
  let C : ℝ := 1 + 2 * √(m : ℝ) * Mstar; have hC : 0 < C := by positivity
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (C * r) ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1, one_pos, by simp [htop]⟩
    · refine ⟨ε.toReal / (2 * C), div_pos (ENNReal.toReal_pos hε.ne' htop) (by positivity), ?_⟩
      rw [show C * (ε.toReal / (2 * C)) = ε.toReal / 2 by field_simp [hC.ne']]
      exact (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
        (ENNReal.ofReal_toReal htop)
  filter_upwards [Metric.tendsto_nhds.mp
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp htend)
    r hr0] with i hi
  have hLP_lt : levyProkhorovEDist (μs i).toMeasure μ.toMeasure < ENNReal.ofReal r := by
    rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist] at hi
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hi
  exact (wassersteinEDist_one_le_of_levyProkhorovEDist_lt (hμs i) hμ hr0 hLP_lt).trans hrε

/-- Narrow convergence in `compactBoxMeasures m Mstar` implies `W_p` convergence (`1 ≤ p < ∞`). -/
theorem tendsto_wassersteinEDist_of_tendsto_probabilityMeasure {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμs : ∀ i, μs i ∈ compactBoxMeasures m Mstar) (hμ : μ ∈ compactBoxMeasures m Mstar)
    (htend : Tendsto μs l (𝓝 μ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun i ↦ wassersteinEDist p (μs i).toMeasure μ.toMeasure) l (𝓝 0) := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  let K : ℝ≥0∞ := ENNReal.ofReal (2 * √(m : ℝ) * Mstar) ^ (p.toReal - 1)
  have hmul : Tendsto (fun i ↦ K * wassersteinEDist 1 (μs i).toMeasure μ.toMeasure) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (tendsto_wassersteinEDist_one_of_tendsto_probabilityMeasure hμs hμ htend)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) ENNReal.ofReal_ne_top))
  have hupper : Tendsto
      (fun i ↦ (K * wassersteinEDist 1 (μs i).toMeasure μ.toMeasure) ^ p.toReal⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)] using
      (ENNReal.continuous_rpow_const (y := p.toReal⁻¹)).continuousAt.tendsto.comp hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
    fun i ↦ ?_
  have hpow := ENNReal.rpow_le_rpow
    (wassersteinEDist_rpow_le_mul_wassersteinEDist_one (hμs i) hμ hp hp_top)
    (inv_nonneg.mpr hp_pos.le)
  rwa [ENNReal.rpow_rpow_inv hp_pos.ne'] at hpow

/-- Conversely, `W_p` convergence (`1 ≤ p`) implies narrow convergence in `ProbabilityMeasure`. -/
theorem tendsto_probabilityMeasure_of_tendsto_wassersteinEDist {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (htend : Tendsto (fun i ↦ wassersteinEDist p (μs i).toMeasure μ.toMeasure) l (𝓝 0)) :
    Tendsto μs l (𝓝 μ) := by
  refine LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp <|
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ : 0 < ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  filter_upwards [htend.eventually (gt_mem_nhds hδ)] with i hi
  rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist hp hi)).trans_lt
    (by simpa [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε)

/-! ### Narrow-limit integral convergence and layer-mean conservation -/

/-- Narrow convergence inside `compactBoxMeasures m Mstar` preserves integrals of arbitrary
continuous functions `φ : EuclideanSpace ℝ (Fin m) → ℝ`. -/
theorem tendsto_integral_of_continuous_of_mem_compactBoxMeasures {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμs : ∀ i, μs i ∈ compactBoxMeasures m Mstar) (hμ : μ ∈ compactBoxMeasures m Mstar)
    (htend : Tendsto μs l (𝓝 μ)) {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Continuous φ) :
    Tendsto (fun i ↦ ∫ w, φ w ∂(μs i).toMeasure) l (𝓝 (∫ w, φ w ∂μ.toMeasure)) := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_boxSet m Mstar).exists_bound_of_continuousOn hφ.continuousOn
  let B : ℝ := max B₀ 0; have hB : 0 ≤ B := le_max_right B₀ 0
  let ψ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun w ↦ max (-B) (min B (φ w)), continuous_const.max (continuous_const.min hφ)⟩ (2 * B)
    fun x y ↦ by
      have hbd : ∀ w, -B ≤ max (-B) (min B (φ w)) ∧ max (-B) (min B (φ w)) ≤ B := fun w ↦
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      rw [Real.dist_eq]; dsimp
      exact abs_le.mpr ⟨by linarith [(hbd x).1, (hbd y).2], by linarith [(hbd x).2, (hbd y).1]⟩
  have hagree : ∀ {ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))},
      ρ ∈ compactBoxMeasures m Mstar → ∫ w, φ w ∂ρ.toMeasure = ∫ w, ψ w ∂ρ.toMeasure := fun hρ ↦
    integral_congr_ae <| (ae_mem_boxSet_of_mem_compactBoxMeasures hρ).mono fun w hw ↦ by
      have h0 : |φ w| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ w hw
      have hle := abs_le.mp (h0.trans (le_max_left B₀ 0))
      change φ w = max (-B) (min B (φ w)); rw [min_eq_right hle.2, max_eq_right hle.1]
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend ψ
  simp_rw [hagree (hμs _), hagree hμ]; exact hlim

/-- Conservation of the layer-mean integral `∫ rowMean m w dμ(w) = c` under narrow convergence
in `compactBoxMeasures m Mstar` (`main.tex` lines 931–935). -/
theorem integral_rowMean_eq_const_of_tendsto {c : ℝ}
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμs : ∀ k, μs k ∈ compactBoxMeasures m Mstar) (hμ : μ ∈ compactBoxMeasures m Mstar)
    (htend : Tendsto μs atTop (𝓝 μ))
    (hmean : ∀ k, ∫ w, rowMean m w ∂(μs k).toMeasure = c) :
    ∫ w, rowMean m w ∂μ.toMeasure = c :=
  tendsto_nhds_unique
    (tendsto_integral_of_continuous_of_mem_compactBoxMeasures hμs hμ htend (rowMean m).continuous)
    (by simp_rw [hmean]; exact tendsto_const_nhds)

end CompactBox

/-! ### Benamou–Brenier `W_p` Lipschitz bound for continuity equations -/

/-- Benamou–Brenier `W_p`-Lipschitz estimate (`1 ≤ p < ∞`, in particular `p ∈ {1, 2}`): along a
narrowly continuous curve of probability measures solving `IsContinuityEquation` on `[a, b]`
with velocity bounded a.e. by `M_v ≥ 0`, `W_p(ν(s), ν(t)) ≤ M_v |t - s|` for all `s, t ∈ [a, b]`. -/
theorem wassersteinEDist_le_of_isContinuityEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → ProbabilityMeasure E} {v : ℝ → E → E} {a b Mv : ℝ} (hMv : 0 ≤ Mv)
    (hcont : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (hcurve : ContinuousOn ν (Icc a b))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂(ν t : Measure E), ‖v t x‖ ≤ Mv)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    wassersteinEDist p (ν s : Measure E) (ν t : Measure E) ≤ ENNReal.ofReal (Mv * |t - s|) := by
  have hle_ordered : ∀ {u w : ℝ}, u ∈ Icc a b → w ∈ Icc a b → u ≤ w →
      wassersteinEDist p (ν u : Measure E) (ν w : Measure E) ≤ ENNReal.ofReal (Mv * (w - u)) := by
    intro u w hu hw huw
    rcases huw.eq_or_lt with rfl | hlt
    · simp
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    let νF : ℝ → FiniteMeasure E := fun r ↦ (ν r).toFiniteMeasure
    have : IsProbabilityMeasure (νF u : Measure E) :=
      inferInstanceAs (IsProbabilityMeasure (ν u : Measure E))
    have hbb := (hcont.mono hu.1 hw.2).wassersteinEDist_rpow_le (ν := νF)
      (((ProbabilityMeasure.toFiniteMeasure_isEmbedding E).continuous.comp_continuousOn hcurve).mono
        (Icc_subset_Icc hu.1 hw.2)) huw hp hp_top
    have hv_sub : ∀ᵐ r ∂volume.restrict (Ioo u w), ∀ᵐ x ∂(ν r : Measure E), ‖v r x‖ ≤ Mv :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hu.1 hw.2) le_rfl) hv
    have haction : ∫⁻ r in Ioo u w, ∫⁻ x, ‖v r x‖ₑ ^ p.toReal ∂(νF r : Measure E) ≤
        ENNReal.ofReal Mv ^ p.toReal * ENNReal.ofReal (w - u) := by
      calc ∫⁻ r in Ioo u w, ∫⁻ x, ‖v r x‖ₑ ^ p.toReal ∂(νF r : Measure E)
          ≤ ∫⁻ _ in Ioo u w, ENNReal.ofReal Mv ^ p.toReal ∂volume := by
            refine lintegral_mono_ae (hv_sub.mono fun r hr ↦ ?_)
            have hprob : IsProbabilityMeasure (νF r : Measure E) :=
              inferInstanceAs (IsProbabilityMeasure (ν r : Measure E))
            calc ∫⁻ x, ‖v r x‖ₑ ^ p.toReal ∂(νF r : Measure E)
                ≤ ∫⁻ _, ENNReal.ofReal Mv ^ p.toReal ∂(νF r : Measure E) :=
                  lintegral_mono_ae (hr.mono fun _ hx ↦
                    ENNReal.rpow_le_rpow
                      (by simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hx) hp_pos.le)
              _ = ENNReal.ofReal Mv ^ p.toReal := by simp
        _ = ENNReal.ofReal Mv ^ p.toReal * ENNReal.ofReal (w - u) := by
            simp [Real.volume_Ioo]
    have hw_sub : 0 < w - u := sub_pos.mpr hlt
    have hrpow_le : wassersteinEDist p (ν u : Measure E) (ν w : Measure E) ^ p.toReal ≤
        ENNReal.ofReal (Mv * (w - u)) ^ p.toReal := by
      calc wassersteinEDist p (ν u : Measure E) (ν w : Measure E) ^ p.toReal
          ≤ ENNReal.ofReal ((w - u) ^ (p.toReal - 1)) *
              (ENNReal.ofReal Mv ^ p.toReal * ENNReal.ofReal (w - u)) :=
            hbb.trans (mul_le_mul_of_nonneg_left haction bot_le)
        _ = ENNReal.ofReal (Mv ^ p.toReal) * ENNReal.ofReal ((w - u) ^ p.toReal) := by
            rw [← mul_left_comm, ← ENNReal.ofReal_rpow_of_nonneg hMv hp_pos.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hw_sub.le _)]
            congr 2; simpa using (by rw [← Real.rpow_add hw_sub]; ring_nf :
              (w - u) ^ (p.toReal - 1) * (w - u) ^ (1 : ℝ) = (w - u) ^ p.toReal)
        _ = ENNReal.ofReal (Mv * (w - u)) ^ p.toReal := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hMv _), ← Real.mul_rpow hMv hw_sub.le,
              ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hMv hw_sub.le) hp_pos.le]
    have hinv := ENNReal.rpow_le_rpow hrpow_le (inv_nonneg.mpr hp_pos.le)
    rwa [ENNReal.rpow_rpow_inv hp_pos.ne', ENNReal.rpow_rpow_inv hp_pos.ne'] at hinv
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hle_ordered hs ht hst
  · rw [TauCeti.wassersteinEDist_comm measurable_edist, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle_ordered ht hs hts

/-! ### Arzelà–Ascoli subsequence extraction on `[0, T]` -/

/-- Upgrade uniform `W_1` convergence on `Icc 0 T` inside `compactBoxMeasures` to uniform `W_p`
convergence (`1 ≤ p < ∞`). -/
theorem tendsto_uniformly_wassersteinEDist_of_tendsto_uniformly_one {m : ℕ} {Mstar T : ℝ}
    {μs : ℕ → ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμs : ∀ k, ∀ t ∈ Icc 0 T, μs k t ∈ compactBoxMeasures m Mstar)
    (hμ : ∀ t ∈ Icc 0 T, μ t ∈ compactBoxMeasures m Mstar)
    (hunif : ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure).toReal < ε)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (wassersteinEDist p (μs k t).toMeasure (μ t).toMeasure).toReal < ε := by
  intro ε hε
  rcases (Icc (0 : ℝ) T).eq_empty_or_nonempty with hempty | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ _ t ht ↦ absurd (hempty ▸ ht) (Set.notMem_empty t)⟩
  have hM : 0 ≤ Mstar := nonneg_of_mem_compactBoxMeasures (hμ t₀ ht₀)
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  let D : ℝ := max (2 * √(m : ℝ) * Mstar) 1; have hD_pos : 0 < D := by positivity
  obtain ⟨N₀, hN₀⟩ := hunif (ε ^ p.toReal / (2 * D ^ (p.toReal - 1))) (by positivity)
  refine ⟨N₀, fun k hk t ht ↦ (Real.rpow_lt_rpow_iff ENNReal.toReal_nonneg hε.le hp_pos).mp ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) ENNReal.ofReal_ne_top)
    (wassersteinEDist_ne_top_of_mem (hμs k t ht) (hμ t ht) one_ne_zero))
    (wassersteinEDist_rpow_le_mul_wassersteinEDist_one (hμs k t ht) (hμ t ht) hp hp_top)
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity)] at h1
  have hD_ge := Real.rpow_le_rpow (by positivity) (le_max_left (2 * √(m : ℝ) * Mstar) 1)
    (sub_nonneg.mpr hp1)
  have hDp : D ^ (p.toReal - 1) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  calc (wassersteinEDist p (μs k t).toMeasure (μ t).toMeasure).toReal ^ p.toReal
      ≤ D ^ (p.toReal - 1) * (wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure).toReal :=
        h1.trans (mul_le_mul_of_nonneg_right hD_ge ENNReal.toReal_nonneg)
    _ < D ^ (p.toReal - 1) * (ε ^ p.toReal / (2 * D ^ (p.toReal - 1))) :=
        mul_lt_mul_of_pos_left (hN₀ k hk t ht) (Real.rpow_pos_of_pos hD_pos _)
    _ = ε ^ p.toReal / 2 := by field_simp [hDp]
    _ < ε ^ p.toReal := half_lt_self (Real.rpow_pos_of_pos hε _)

/-- Upgrade uniform `W_1` convergence on `Icc 0 T` to uniform Lévy–Prokhorov convergence. -/
theorem tendsto_uniformly_levyProkhorovDist_of_tendsto_uniformly_one {m : ℕ} {T : ℝ}
    {μs : ℕ → ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hunif : ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure).toReal < ε)
    (hfin : ∀ k, ∀ t ∈ Icc 0 T, wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure ≠ ∞) :
    ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      levyProkhorovDist (μs k t).toMeasure (μ t).toMeasure < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hunif ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
  refine ⟨N₀, fun k hk t ht ↦ ?_⟩
  have hW1_lt : wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure <
      ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul (half_pos hε).le, ← sq, ← ENNReal.ofReal_toReal (hfin k t ht)]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (half_pos hε))).mpr (hN₀ k hk t ht)
  rw [levyProkhorovDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist le_rfl
      hW1_lt)).trans_lt (by simpa [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε)

private lemma seqCompact_pi_compactBoxMeasures {L : ℕ} {m : Fin L → ℕ} {Mstar : ℝ}
    {w : ℕ → ∀ ℓ : Fin L, WassersteinSpace 1 (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hw : ∀ n ℓ, (w n ℓ : ProbabilityMeasure _) ∈ compactBoxMeasures (m ℓ) Mstar) :
    ∃ (y : ∀ ℓ : Fin L, WassersteinSpace 1 (EuclideanSpace ℝ (Fin (m ℓ)))) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Tendsto (w ∘ ψ) atTop (𝓝 y) := by
  obtain ⟨yP, hyP, ψ, hψ, htendP⟩ :=
    (isCompact_univ_pi fun ℓ : Fin L ↦ isCompact_compactBoxMeasures (m ℓ) Mstar).tendsto_subseq
      (x := fun n ℓ ↦ (w n ℓ : ProbabilityMeasure _)) (fun n ℓ _ ↦ hw n ℓ)
  refine ⟨fun ℓ ↦ WassersteinSpace.mk (yP ℓ)
    (hasFiniteMoment_of_mem_compactBoxMeasures (hyP ℓ trivial)), ψ, hψ,
    tendsto_pi_nhds.mpr fun ℓ ↦ EMetric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hW1 := tendsto_wassersteinEDist_one_of_tendsto_probabilityMeasure
    (fun n ↦ hw (ψ n) ℓ) (hyP ℓ trivial) ((tendsto_pi_nhds.mp htendP) ℓ)
  filter_upwards [hW1.eventually (gt_mem_nhds hε)] with n hn
  simpa only [Function.comp_def, WassersteinSpace.edist_def, WassersteinSpace.coe_mk] using hn

private lemma exists_subseq_pointwise_compactBoxMeasures {L : ℕ} {m : Fin L → ℕ}
    {Mstar T Mgrad : ℝ} (hT : 0 ≤ T)
    (μs : ℕ → ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))))
    (hsupp : ∀ N ℓ, ∀ t ∈ Icc 0 T, μs N ℓ t ∈ compactBoxMeasures (m ℓ) Mstar)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hlip : ∀ N ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs N ℓ t).toMeasure (μs N ℓ s).toMeasure).toReal ≤
        Mgrad * |t - s| + η N) :
    ∃ (φ : ℕ → ℕ) (μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))),
      StrictMono φ ∧ (∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) ∧
      (∀ ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        wassersteinEDist 1 (μ ℓ t).toMeasure (μ ℓ s).toMeasure ≤
          ENNReal.ofReal (Mgrad * |t - s|)) ∧
      (∀ ℓ, ∀ t ∈ Icc 0 T, ∀ ε > 0, ∃ N₁, ∀ k ≥ N₁,
        (wassersteinEDist 1 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε) := by
  let v : ℕ → Icc (0 : ℝ) T → ∀ ℓ : Fin L, WassersteinSpace 1 (EuclideanSpace ℝ (Fin (m ℓ))) :=
    fun N t ℓ ↦ WassersteinSpace.mk (μs N ℓ t.1)
      (hasFiniteMoment_of_mem_compactBoxMeasures (hsupp N ℓ t.1 t.2))
  have hvω : ∀ s t : Icc (0 : ℝ) T,
      limsup (fun k ↦ edist (v k s) (v k t)) atTop ≤ ENNReal.ofReal (Mgrad * |t.1 - s.1|) := by
    intro s t
    have hbound : ∀ k, edist (v k s) (v k t) ≤ ENNReal.ofReal (Mgrad * |t.1 - s.1| + η k) := by
      intro k; rw [edist_pi_def]
      refine Finset.sup_le fun ℓ _ ↦ ?_
      rw [WassersteinSpace.edist_def, WassersteinSpace.coe_mk, WassersteinSpace.coe_mk,
        TauCeti.wassersteinEDist_comm measurable_edist, ← ENNReal.ofReal_toReal
        (wassersteinEDist_ne_top_of_mem (hsupp k ℓ t.1 t.2) (hsupp k ℓ s.1 s.2) one_ne_zero)]
      exact ENNReal.ofReal_le_ofReal (hlip k ℓ s.1 s.2 t.1 t.2)
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal (Mgrad * |t.1 - s.1| + η k)) atTop
        (𝓝 (ENNReal.ofReal (Mgrad * |t.1 - s.1|))) := by
      simpa only [Function.comp_def, add_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add hη)
    exact (limsup_le_limsup (Eventually.of_forall hbound)).trans hlim.limsup_eq.le
  obtain ⟨φ, hφ, u, hu_tend, hu_lip⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le
    (fun _ _ _ _ ha hb ↦
      (continuous_edist.continuousAt.tendsto.comp (ha.prodMk_nhds hb)).liminf_eq.symm.le)
    (K := fun _ ↦ {x | ∀ ℓ, (x ℓ : ProbabilityMeasure _) ∈ compactBoxMeasures (m ℓ) Mstar})
    (fun k t ℓ ↦ by simpa only [v, WassersteinSpace.coe_mk] using hsupp k ℓ t.1 t.2)
    (fun _ _ hw ↦ seqCompact_pi_compactBoxMeasures hw) hvω fun t ↦ by
      have h1 : Continuous fun s : Icc (0 : ℝ) T ↦ ENNReal.ofReal (Mgrad * |s.1 - t.1|) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (h1.continuousAt (x := t)).tendsto
  let μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))) :=
    fun ℓ t ↦ (u (Set.projIcc 0 T hT t) ℓ : ProbabilityMeasure _)
  have hμ_eq : ∀ ℓ (t : Icc (0 : ℝ) T), μ ℓ t.1 = (u t ℓ : ProbabilityMeasure _) := fun ℓ t ↦ by
    dsimp only [μ]; rw [Set.projIcc_val]
  refine ⟨φ, μ, hφ, fun ℓ t ht ↦ ?_, fun ℓ s hs t ht ↦ ?_, fun ℓ t ht ε hε ↦ ?_⟩
  · have hpt_prob : Tendsto (fun k ↦ μs (φ k) ℓ t) atTop (𝓝 (μ ℓ t)) := by
      rw [hμ_eq ℓ ⟨t, ht⟩]
      simpa only [Function.comp_def, v, WassersteinSpace.coe_mk] using
        WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp
          ((tendsto_pi_nhds.mp (hu_tend ⟨t, ht⟩)) ℓ)
    exact (isCompact_compactBoxMeasures (m ℓ) Mstar).isClosed.mem_of_tendsto hpt_prob
      (Eventually.of_forall fun k ↦ hsupp (φ k) ℓ t ht)
  · have h1 := hu_lip ⟨s, hs⟩ ⟨t, ht⟩; rw [edist_pi_def] at h1
    have h2 := (Finset.le_sup (Finset.mem_univ ℓ)).trans h1
    rw [WassersteinSpace.edist_def, TauCeti.wassersteinEDist_comm measurable_edist] at h2
    simpa only [hμ_eq ℓ ⟨s, hs⟩, hμ_eq ℓ ⟨t, ht⟩] using h2
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp <|
      Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp (hu_tend ⟨t, ht⟩)) ℓ) ε hε
    exact ⟨N₁, fun k hk ↦ by
      simpa only [WassersteinSpace.dist_def, hμ_eq ℓ ⟨t, ht⟩, v, WassersteinSpace.coe_mk] using
        hN₁ k hk⟩

private lemma uniform_W1_of_pointwise_compactBoxMeasures {m : ℕ} {Mstar T Mgrad : ℝ}
    (hMgrad : 0 ≤ Mgrad)
    {μs : ℕ → ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hsupp : ∀ k, ∀ t ∈ Icc 0 T, μs k t ∈ compactBoxMeasures m Mstar)
    (hμ_supp : ∀ t ∈ Icc 0 T, μ t ∈ compactBoxMeasures m Mstar)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hlip : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs k t).toMeasure (μs k s).toMeasure).toReal ≤ Mgrad * |t - s| + η k)
    (hμ_lip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      wassersteinEDist 1 (μ t).toMeasure (μ s).toMeasure ≤ ENNReal.ofReal (Mgrad * |t - s|))
    (hpt : ∀ t ∈ Icc 0 T, ∀ ε > 0, ∃ N₁, ∀ k ≥ N₁,
      (wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure).toReal < ε) :
    ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure).toReal < ε := by
  intro ε hε
  let δ : ℝ := ε / (6 * (Mgrad + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b :=
    T)).elim_finite_subcover_image
    (fun (s : ℝ) _ ↦ Metric.isOpen_ball) (fun t ht ↦ Set.mem_biUnion ht (Metric.mem_ball_self hδ))
  let Fs : Finset ℝ := hFfin.toFinset
  choose N_pt hN_pt using fun s (hsFs : s ∈ Fs) ↦
    hpt s (hFsub (hFfin.mem_toFinset.mp hsFs)) (ε / 3) (by linarith)
  obtain ⟨Nη, hNη⟩ :=
    Filter.eventually_atTop.mp (hη.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
  refine ⟨max Nη (Fs.attach.sup fun s ↦ N_pt s.1 s.2), fun k hk t ht ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hFcov ht)
  have hsFs : s ∈ Fs := hFfin.mem_toFinset.mpr hsF; have hs : s ∈ Icc (0 : ℝ) T := hFsub hsF
  have hts_abs : |t - s| < δ := by simpa [Real.dist_eq] using hts
  have hks := hN_pt s hsFs k ((Finset.le_sup (f := fun x : {x // x ∈ Fs} ↦ N_pt x.1 x.2)
    (Finset.mem_attach Fs ⟨s, hsFs⟩)).trans ((le_max_right _ _).trans hk))
  have htri := wassersteinEDist_toReal_triangle (hsupp k t ht) (hsupp k s hs)
    (hμ_supp s hs) (hμ_supp t ht) (p := 1) le_rfl
  have h3 : (wassersteinEDist 1 (μ s).toMeasure (μ t).toMeasure).toReal ≤ Mgrad * |t - s| := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    simpa [ENNReal.toReal_ofReal (mul_nonneg hMgrad (abs_nonneg _))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ_lip s hs t ht)
  have hMδ : 2 * Mgrad * δ < ε / 3 := by
    have hpos : 0 < Mgrad + 1 := by linarith
    rw [show 2 * Mgrad * δ =
      (ε / 3) * (Mgrad / (Mgrad + 1)) by dsimp [δ]; field_simp [hpos.ne']; ring]
    nlinarith [(div_lt_one hpos).mpr (by linarith : Mgrad < Mgrad + 1)]
  linarith [hlip k s hs t ht, hNη k ((le_max_left _ _).trans hk),
    mul_le_mul_of_nonneg_left hts_abs.le (by positivity : 0 ≤ 2 * Mgrad)]

/-- Multi-layer Arzelà–Ascoli subsequence extraction on `[0, T]` for sequences of measure curves
in `compactBoxMeasures` satisfying `W_1(μs N ℓ t, μs N ℓ s) ≤ M_grad |t - s| + η N` (`η → 0`). -/
theorem exists_subseq_tendsto_uniformly_compactBoxMeasures {L : ℕ} {m : Fin L → ℕ}
    {Mstar T Mgrad : ℝ} (hT : 0 ≤ T) (hMgrad : 0 ≤ Mgrad)
    (μs : ℕ → ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))))
    (hsupp : ∀ N ℓ, ∀ t ∈ Icc 0 T, μs N ℓ t ∈ compactBoxMeasures (m ℓ) Mstar)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hlip : ∀ N ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs N ℓ t).toMeasure (μs N ℓ s).toMeasure).toReal ≤
        Mgrad * |t - s| + η N) :
    ∃ (φ : ℕ → ℕ) (μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))),
      StrictMono φ ∧ (∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) ∧
      (∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T)) ∧
      (∀ ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        wassersteinEDist 1 (μ ℓ t).toMeasure (μ ℓ s).toMeasure ≤
          ENNReal.ofReal (Mgrad * |t - s|)) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
        (wassersteinEDist 1 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
        (wassersteinEDist 2 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
        levyProkhorovDist (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure < ε) := by
  obtain ⟨φ, μ, hφ, hμ_supp, hμ_lip, hpt⟩ :=
    exists_subseq_pointwise_compactBoxMeasures hT μs hsupp hη hlip
  have hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T) := fun ℓ s hs ↦ by
    refine tendsto_probabilityMeasure_of_tendsto_wassersteinEDist (p := 1) le_rfl <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ ↦
          Mgrad * |t - s|)).continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht; exact hμ_lip ℓ s hs t ht
  have hunif_W1 : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε :=
    fun ℓ ↦ uniform_W1_of_pointwise_compactBoxMeasures hMgrad
      (fun k t ht ↦ hsupp (φ k) ℓ t ht) (hμ_supp ℓ) (hη.comp hφ.tendsto_atTop)
      (fun k s hs t ht ↦ hlip (φ k) ℓ s hs t ht) (hμ_lip ℓ) (hpt ℓ)
  exact ⟨φ, μ, hφ, hμ_supp, hμ_cont, hμ_lip, hunif_W1,
    fun ℓ ↦ tendsto_uniformly_wassersteinEDist_of_tendsto_uniformly_one
      (fun k t ht ↦ hsupp (φ k) ℓ t ht) (hμ_supp ℓ) (hunif_W1 ℓ) (by norm_num) (by simp),
    fun ℓ ↦ tendsto_uniformly_levyProkhorovDist_of_tendsto_uniformly_one (hunif_W1 ℓ)
      (fun k t ht ↦ wassersteinEDist_ne_top_of_mem (hsupp (φ k) ℓ t ht) (hμ_supp ℓ t ht)
        one_ne_zero)⟩

/-- Theorem 4.1 Step 2 and layer-mean conservation (`thm:stability_ste`, `main.tex` lines
788–802, 931–935): subsequence extraction for smooth continuity-equation solutions with uniform
velocity bound `C_unif` and conserved layer means `c ℓ`. -/
theorem exists_ste_subsequence_limit {L : ℕ} {m : Fin L → ℕ}
    {Mstar T Cunif : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ Cunif)
    (μs : ℕ → ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))))
    (v : ℕ → ∀ ℓ : Fin L, ℝ → EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ)))
    (c : Fin L → ℝ)
    (hcont : ∀ k ℓ, IsContinuityEquation (fun t ↦ (μs k ℓ t).toMeasure) (v k ℓ) 0 T)
    (hcurve : ∀ k ℓ, ContinuousOn (μs k ℓ) (Icc 0 T))
    (hv : ∀ k ℓ, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ w ∂(μs k ℓ t).toMeasure, ‖v k ℓ t w‖ ≤ Cunif)
    (hsupp : ∀ k ℓ, ∀ t ∈ Icc 0 T, μs k ℓ t ∈ compactBoxMeasures (m ℓ) Mstar)
    (hmean : ∀ k ℓ, ∀ t ∈ Icc 0 T, ∫ w, rowMean (m ℓ) w ∂(μs k ℓ t).toMeasure = c ℓ) :
    ∃ (φ : ℕ → ℕ) (μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))),
      StrictMono φ ∧ (∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) ∧
      (∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T)) ∧
      (∀ ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        wassersteinEDist 2 (μ ℓ t).toMeasure (μ ℓ s).toMeasure ≤
          ENNReal.ofReal (Cunif * |t - s|)) ∧
      (∀ ℓ, ∀ t ∈ Icc 0 T, ∫ w, rowMean (m ℓ) w ∂(μ ℓ t).toMeasure = c ℓ) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
        (wassersteinEDist 1 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
        (wassersteinEDist 2 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
        levyProkhorovDist (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure < ε) := by
  have hW1_lip : ∀ k ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (wassersteinEDist 1 (μs k ℓ t).toMeasure (μs k ℓ s).toMeasure).toReal ≤
        Cunif * |t - s| + 0 := fun k ℓ s hs t ht ↦ by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      wassersteinEDist_le_of_isContinuityEquation hC (hcont k ℓ) (hcurve k ℓ) (hv k ℓ)
        le_rfl ENNReal.one_ne_top ht hs
    rw [ENNReal.toReal_ofReal (mul_nonneg hC (abs_nonneg _)), abs_sub_comm] at h1; linarith
  obtain ⟨φ, μ, hφ, hμ_supp, hμ_cont, _, hunif_W1, hunif_W2, hunif_LP⟩ :=
    exists_subseq_tendsto_uniformly_compactBoxMeasures hT hC μs hsupp tendsto_const_nhds hW1_lip
  refine ⟨φ, μ, hφ, hμ_supp, hμ_cont, fun ℓ s hs t ht ↦ ?_, fun ℓ t ht ↦ ?_,
    hunif_W1, hunif_W2, hunif_LP⟩
  · rw [← ENNReal.ofReal_toReal (wassersteinEDist_ne_top_of_mem
      (hμ_supp ℓ t ht) (hμ_supp ℓ s hs) (by norm_num))]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨N₀, hN₀⟩ := hunif_W2 ℓ (ε / 2) (half_pos hε)
    have htri := wassersteinEDist_toReal_triangle (hμ_supp ℓ t ht) (hsupp (φ N₀) ℓ t ht)
      (hsupp (φ N₀) ℓ s hs) (hμ_supp ℓ s hs) (p := 2) (by norm_num)
    rw [TauCeti.wassersteinEDist_comm measurable_edist 2 (μ ℓ t).toMeasure
      (μs (φ N₀) ℓ t).toMeasure] at htri
    have hbb_r := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      wassersteinEDist_le_of_isContinuityEquation hC (hcont (φ N₀) ℓ) (hcurve (φ N₀) ℓ)
        (hv (φ N₀) ℓ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp) ht hs
    rw [ENNReal.toReal_ofReal (mul_nonneg hC (abs_nonneg _)), abs_sub_comm] at hbb_r
    linarith [hN₀ N₀ le_rfl t ht, hN₀ N₀ le_rfl s hs]
  · refine integral_rowMean_eq_const_of_tendsto (fun k ↦ hsupp (φ k) ℓ t ht) (hμ_supp ℓ t ht)
      (tendsto_probabilityMeasure_of_tendsto_wassersteinEDist le_rfl ?_)
      (fun k ↦ hmean (φ k) ℓ t ht)
    rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    by_cases htop : ε = ∞
    · exact Eventually.of_forall fun _ ↦ by simp [htop]
    · obtain ⟨N₀, hN₀⟩ := hunif_W1 ℓ ε.toReal (ENNReal.toReal_pos hε.ne' htop)
      refine Filter.eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩
      rw [← ENNReal.ofReal_toReal (wassersteinEDist_ne_top_of_mem
        (hsupp (φ k) ℓ t ht) (hμ_supp ℓ t ht) one_ne_zero), ← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal (hN₀ k hk t ht).le

end Papers.arxiv_2509_00133
