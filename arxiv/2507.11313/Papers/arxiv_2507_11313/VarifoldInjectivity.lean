module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11313.OrientedVarifold
import PaperLib.Analysis.PositiveDefinite.Universal
import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Injectivity of the Oriented Varifold Embedding

This module proves the injectivity claim of Section 3 of Maignant, Conrad, and von Tycowicz
(*Tree inference with varifold distances*, arXiv:2507.11313v1): for positive Gaussian kernel
scales $\sigma_x, \sigma_t > 0$, the separable Gaussian product kernel is universal on every
compact subset of $\mathbb{R}^n \times \mathbb{R}^n$, so $d_{W^\ast}(\gamma_1, \gamma_2) = 0$
implies equality of the Radon varifold functionals on all continuous test functions and hence
equality of both the geometric traces $\gamma_1([a_1, b_1]) = \gamma_2([a_2, b_2])$ and the
oriented unit tangent fields $\vec{t}_1 = \vec{t}_2$.
-/

open MeasureTheory Set Filter Topology

public section

namespace Papers.arxiv_2507_11313

variable {n : ℕ}

private noncomputable def curveClamp (γ : SmoothRegularCurve n) (s : ℝ) : ℝ :=
  max γ.a (min γ.b s)

private theorem curveClamp_mem_Icc (γ : SmoothRegularCurve n) (s : ℝ) :
    curveClamp γ s ∈ Set.Icc γ.a γ.b := by
  unfold curveClamp
  exact ⟨le_max_left _ _, max_le γ.hab (min_le_left _ _)⟩

private theorem curveClamp_eq_of_mem_Icc (γ : SmoothRegularCurve n) {s : ℝ}
    (hs : s ∈ Set.Icc γ.a γ.b) : curveClamp γ s = s := by
  unfold curveClamp
  rw [min_eq_right hs.2, max_eq_right hs.1]

private theorem continuous_curveClamp (γ : SmoothRegularCurve n) : Continuous (curveClamp γ) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem eq_zero_of_intervalIntegral_eq_zero_of_continuousOn {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ f s)
    (hint : (∫ s in a..b, f s) = 0) : ∀ s ∈ Set.Icc a b, f s = 0 := by
  by_contra h
  push Not at h
  obtain ⟨s₀, hs₀, hne⟩ := h
  have hpos : 0 < f s₀ := lt_of_le_of_ne (hf_nonneg s₀ hs₀) hne.symm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont s₀ hs₀ (f s₀ / 2) (by linarith)
  let l : ℝ := max a (s₀ - δ / 2)
  let r : ℝ := min b (s₀ + δ / 2)
  have hlr : l < r := by
    simp only [l, r, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hs₀.2]⟩, ⟨by linarith [hs₀.1], by linarith⟩⟩
  have hal : a ≤ l := le_max_left _ _
  have hrb : r ≤ b := min_le_left _ _
  have hsub_ge : (∫ s in l..r, f s) ≥ (r - l) * (f s₀ / 2) := by
    have hmono : (∫ _ in l..r, f s₀ / 2) ≤ ∫ s in l..r, f s := by
      refine intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const
        ((hf_cont.mono (Set.Icc_subset_Icc hal hrb)).intervalIntegrable_of_Icc hlr.le)
        (fun s hs ↦ ?_)
      have hs_Icc : s ∈ Set.Icc a b := ⟨hal.trans hs.1, hs.2.trans hrb⟩
      have hdist : dist s s₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : s₀ - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
        have h2 : s ≤ s₀ + δ / 2 := hs.2.trans (min_le_right _ _)
        constructor <;> linarith
      have hfs := hδ s hs_Icc hdist
      rw [Real.dist_eq, abs_lt] at hfs
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hint_sub : ∀ p q : ℝ, p ∈ Set.Icc a b → q ∈ Set.Icc a b →
      IntervalIntegrable f volume p q :=
    fun p q hp hq ↦ (hf_cont.mono (Set.uIcc_subset_Icc hp hq)).intervalIntegrable
  have hl_mem : l ∈ Set.Icc a b := ⟨hal, hlr.le.trans hrb⟩
  have hr_mem : r ∈ Set.Icc a b := ⟨hal.trans hlr.le, hrb⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub a l ⟨le_rfl, hab.le⟩ hl_mem) (hint_sub l r hl_mem hr_mem)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub a r ⟨le_rfl, hab.le⟩ hr_mem) (hint_sub r b hr_mem ⟨hab.le, le_rfl⟩)
  have h_al : 0 ≤ ∫ s in a..l, f s :=
    intervalIntegral.integral_nonneg hal (fun s hs ↦ hf_nonneg s ⟨hs.1, hs.2.trans hl_mem.2⟩)
  have h_rb : 0 ≤ ∫ s in r..b, f s :=
    intervalIntegral.integral_nonneg hrb (fun s hs ↦ hf_nonneg s ⟨hr_mem.1.trans hs.1, hs.2⟩)
  have hpos_int : 0 < (r - l) * (f s₀ / 2) := mul_pos (sub_pos.mpr hlr) (by linarith)
  linarith

/-- Universality of the separable Gaussian product kernel implies that two smooth regular curves
with equal RKHS varifold elements define the exact same Radon functional on **all** continuous test
functions $\omega : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. -/
theorem orientedVarifold_eq_of_varifoldElem_eq {σx σt : ℝ} (hσx : 0 < σx) (hσt : 0 < σt)
    {γ₁ γ₂ : SmoothRegularCurve n} (heq : varifoldElem σx σt γ₁ = varifoldElem σx σt γ₂)
    {ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hω : Continuous ω) :
    γ₁.orientedVarifold ω = γ₂.orientedVarifold ω := by
  let Kx : Set (EuclideanSpace ℝ (Fin n)) := γ₁.imageSet ∪ γ₂.imageSet
  let Kt : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hKx : IsCompact Kx := γ₁.isCompact_imageSet.union γ₂.isCompact_imageSet
  have hKt : IsCompact Kt := isCompact_closedBall 0 1
  have : CompactSpace Kx := isCompact_iff_compactSpace.mp hKx
  have : CompactSpace Kt := isCompact_iff_compactSpace.mp hKt
  let φ₁ : ℝ → Kx × Kt := fun s ↦
    (⟨γ₁.toFun (curveClamp γ₁ s),
        Or.inl (γ₁.toFun_mem_imageSet (curveClamp_mem_Icc γ₁ s))⟩,
     ⟨γ₁.unitTangentAtParam (curveClamp γ₁ s), by
        simp [Kt, γ₁.norm_unitTangentAtParam (curveClamp_mem_Icc γ₁ s)]⟩)
  let φ₂ : ℝ → Kx × Kt := fun s ↦
    (⟨γ₂.toFun (curveClamp γ₂ s),
        Or.inr (γ₂.toFun_mem_imageSet (curveClamp_mem_Icc γ₂ s))⟩,
     ⟨γ₂.unitTangentAtParam (curveClamp γ₂ s), by
        simp [Kt, γ₂.norm_unitTangentAtParam (curveClamp_mem_Icc γ₂ s)]⟩)
  have hφ₁_cont : Continuous φ₁ := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact γ₁.continuous_toFun.comp (continuous_curveClamp γ₁)
    · exact γ₁.continuousOn_unitTangentAtParam.comp_continuous (continuous_curveClamp γ₁)
        (curveClamp_mem_Icc γ₁)
  have hφ₂_cont : Continuous φ₂ := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact γ₂.continuous_toFun.comp (continuous_curveClamp γ₂)
    · exact γ₂.continuousOn_unitTangentAtParam.comp_continuous (continuous_curveClamp γ₂)
        (curveClamp_mem_Icc γ₂)
  let ν₁ : Measure ℝ :=
    (volume.restrict (Set.Ioc γ₁.a γ₁.b)).withDensity (fun s ↦ ENNReal.ofReal (γ₁.speed s))
  let ν₂ : Measure ℝ :=
    (volume.restrict (Set.Ioc γ₂.a γ₂.b)).withDensity (fun s ↦ ENNReal.ofReal (γ₂.speed s))
  let _ : MeasurableSpace (Kx × Kt) := borel (Kx × Kt)
  have : BorelSpace (Kx × Kt) := ⟨rfl⟩
  let μ₁ : Measure (Kx × Kt) := ν₁.map φ₁
  let μ₂ : Measure (Kx × Kt) := ν₂.map φ₂
  have hfin_ν : ∀ γ : SmoothRegularCurve n,
      IsFiniteMeasure ((volume.restrict (Set.Ioc γ.a γ.b)).withDensity
        (fun s ↦ ENNReal.ofReal (γ.speed s))) := by
    intro γ
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    obtain ⟨_, M, _, _, hM⟩ := γ.exists_speed_bounds
    calc
      ∫⁻ s in Set.Ioc γ.a γ.b, ENNReal.ofReal (γ.speed s)
        ≤ ∫⁻ _ in Set.Ioc γ.a γ.b, ENNReal.ofReal M := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
          exact Eventually.of_forall (fun s hs ↦
            ENNReal.ofReal_le_ofReal (hM s ⟨hs.1.le, hs.2⟩).2)
      _ = ENNReal.ofReal M * volume (Set.Ioc γ.a γ.b) := by
          rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioc])
  have : IsFiniteMeasure ν₁ := hfin_ν γ₁
  have : IsFiniteMeasure ν₂ := hfin_ν γ₂
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map ν₁ φ₁
  have : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map ν₂ φ₂
  have hint_eq : ∀ (f : Kx × Kt → ℝ), Continuous f →
      (∫ p, f p ∂μ₁ =
          ∫ s in γ₁.a..γ₁.b, f (φ₁ s) * γ₁.speed s) ∧
      (∫ p, f p ∂μ₂ =
          ∫ s in γ₂.a..γ₂.b, f (φ₂ s) * γ₂.speed s) := by
    intro f hf
    have hstep : ∀ (γ : SmoothRegularCurve n) (φ : ℝ → Kx × Kt) (hφ : Continuous φ),
        (∫ p, f p ∂(((volume.restrict (Set.Ioc γ.a γ.b)).withDensity
            (fun s ↦ ENNReal.ofReal (γ.speed s))).map φ)) =
          ∫ s in γ.a..γ.b, f (φ s) * γ.speed s := by
      intro γ φ hφ
      rw [integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable]
      rw [integral_withDensity_eq_integral_toReal_smul
        (γ.continuous_speed.measurable.ennreal_ofReal)
        (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
      rw [intervalIntegral.integral_of_le γ.hab]
      refine setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ ?_)
      rw [ENNReal.toReal_ofReal (γ.speed_nonneg s), smul_eq_mul, mul_comm]
    exact ⟨hstep γ₁ φ₁ hφ₁_cont, hstep γ₂ φ₂ hφ₂_cont⟩
  let kK : (Kx × Kt) → (Kx × Kt) → ℝ := fun p q ↦
    Real.exp (-(1 / σx ^ 2) * ‖(p.1 : EuclideanSpace ℝ (Fin n)) - (q.1 : _)‖ ^ 2) *
      Real.exp (-(1 / σt ^ 2) * ‖(p.2 : EuclideanSpace ℝ (Fin n)) - (q.2 : _)‖ ^ 2)
  have hkK_univ : TauCeti.IsUniversalKernel kK :=
    (TauCeti.isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact hKx
      (by positivity : (0 : ℝ) < 1 / σx ^ 2)).prod
      (TauCeti.isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact hKt
        (by positivity : (0 : ℝ) < 1 / σt ^ 2))
  have hμ_eq : μ₁ = μ₂ := by
    refine hkK_univ.ext_of_forall_integral_eq (fun q ↦ ?_)
    have hcont_q : Continuous (fun p : Kx × Kt ↦ kK q p) := by
      have h1 : Continuous (fun p : Kx × Kt ↦
          Real.exp (-(1 / σx ^ 2) *
            ‖(q.1 : EuclideanSpace ℝ (Fin n)) - (p.1 : _)‖ ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).norm).pow 2))
      have h2 : Continuous (fun p : Kx × Kt ↦
          Real.exp (-(1 / σt ^ 2) *
            ‖(q.2 : EuclideanSpace ℝ (Fin n)) - (p.2 : _)‖ ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).norm).pow 2))
      exact h1.mul h2
    have ⟨h1, h2⟩ := hint_eq (fun p ↦ kK q p) hcont_q
    rw [h1, h2]
    have hval := congrArg (fun g : VarifoldRKHS n σx σt ↦
      g ((q.1 : EuclideanSpace ℝ (Fin n)), (q.2 : EuclideanSpace ℝ (Fin n)))) heq
    rw [varifoldElem_apply, varifoldElem_apply] at hval
    have hc1 : (∫ s in γ₁.a..γ₁.b, kK q (φ₁ s) * γ₁.speed s) =
        ∫ s in γ₁.a..γ₁.b,
          varifoldKernel σx σt (γ₁.toFun s, γ₁.unitTangentAtParam s)
            ((q.1 : EuclideanSpace ℝ (Fin n)), (q.2 : EuclideanSpace ℝ (Fin n))) *
            γ₁.speed s := by
      refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
      rw [Set.uIcc_of_le γ₁.hab] at hs
      have hcl := curveClamp_eq_of_mem_Icc γ₁ hs
      simp only [kK, φ₁, hcl, varifoldKernel_apply, gaussianKernel_def, norm_sub_rev]
    have hc2 : (∫ s in γ₂.a..γ₂.b, kK q (φ₂ s) * γ₂.speed s) =
        ∫ s in γ₂.a..γ₂.b,
          varifoldKernel σx σt (γ₂.toFun s, γ₂.unitTangentAtParam s)
            ((q.1 : EuclideanSpace ℝ (Fin n)), (q.2 : EuclideanSpace ℝ (Fin n))) *
            γ₂.speed s := by
      refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
      rw [Set.uIcc_of_le γ₂.hab] at hs
      have hcl := curveClamp_eq_of_mem_Icc γ₂ hs
      simp only [kK, φ₂, hcl, varifoldKernel_apply, gaussianKernel_def, norm_sub_rev]
    rw [hc1, hc2, hval]
  let fω : Kx × Kt → ℝ := fun p ↦
    ω ((p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n)))
  have hfω_cont : Continuous fω :=
    hω.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have ⟨h1, h2⟩ := hint_eq fω hfω_cont
  have h12 : (∫ s in γ₁.a..γ₁.b, fω (φ₁ s) * γ₁.speed s) =
      ∫ s in γ₂.a..γ₂.b, fω (φ₂ s) * γ₂.speed s := by
    rw [← h1, ← h2, hμ_eq]
  rw [SmoothRegularCurve.orientedVarifold_def, SmoothRegularCurve.orientedVarifold_def]
  have hr1 : (∫ s in γ₁.a..γ₁.b, ω (γ₁.toFun s, γ₁.unitTangentAtParam s) * γ₁.speed s) =
      ∫ s in γ₁.a..γ₁.b, fω (φ₁ s) * γ₁.speed s := by
    refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
    rw [Set.uIcc_of_le γ₁.hab] at hs
    simp only [fω, φ₁, curveClamp_eq_of_mem_Icc γ₁ hs]
  have hr2 : (∫ s in γ₂.a..γ₂.b, ω (γ₂.toFun s, γ₂.unitTangentAtParam s) * γ₂.speed s) =
      ∫ s in γ₂.a..γ₂.b, fω (φ₂ s) * γ₂.speed s := by
    refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
    rw [Set.uIcc_of_le γ₂.hab] at hs
    simp only [fω, φ₂, curveClamp_eq_of_mem_Icc γ₂ hs]
  rw [hr1, hr2, h12]

/-- Injectivity of the oriented varifold representation $X \mapsto \mu_X$ (Section 3): for
positive kernel scales $\sigma_x, \sigma_t > 0$ and non-degenerate smooth regular curves
$\gamma_1, \gamma_2$, if $d_{W^\ast}(\gamma_1, \gamma_2) = 0$ then $\gamma_1$ and $\gamma_2$ have
the exact same geometric trace and the exact same unit oriented tangent vector at every point. -/
theorem imageSet_and_unitTangent_eq_of_varifoldDist_eq_zero {σx σt : ℝ}
    (hσx : 0 < σx) (hσt : 0 < σt) {γ₁ γ₂ : SmoothRegularCurve n}
    (h₁ : γ₁.a < γ₁.b) (h₂ : γ₂.a < γ₂.b)
    (hdist : varifoldDist σx σt γ₁ γ₂ = 0) :
    γ₁.imageSet = γ₂.imageSet ∧ ∀ x ∈ γ₁.imageSet, γ₁.unitTangent x = γ₂.unitTangent x := by
  have helem : varifoldElem σx σt γ₁ = varifoldElem σx σt γ₂ :=
    (varifoldDist_eq_zero_iff_varifoldElem_eq σx σt γ₁ γ₂).mp hdist
  have hsubset : ∀ (α β : SmoothRegularCurve n),
      α.a < α.b → varifoldElem σx σt α = varifoldElem σx σt β →
      ∀ s ∈ Set.Icc α.a α.b,
        ∃ u ∈ Set.Icc β.a β.b,
          α.toFun s = β.toFun u ∧ α.unitTangentAtParam s = β.unitTangentAtParam u := by
    intro α β hα hαβ s hs
    let Sβ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      (fun u ↦ (β.toFun u, β.unitTangentAtParam u)) '' Set.Icc β.a β.b
    have hSβ_compact : IsCompact Sβ :=
      isCompact_Icc.image_of_continuousOn
        (β.continuous_toFun.continuousOn.prodMk β.continuousOn_unitTangentAtParam)
    have hSβ_nonempty : Sβ.Nonempty :=
      ⟨(β.toFun β.a, β.unitTangentAtParam β.a), ⟨β.a, β.left_mem_Icc, rfl⟩⟩
    let ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ Metric.infDist p Sβ
    have hω_cont : Continuous ω := Metric.continuous_infDist_pt Sβ
    have hβ_zero : β.orientedVarifold ω = 0 := by
      rw [SmoothRegularCurve.orientedVarifold_def]
      have hcongr : (∫ u in β.a..β.b,
          ω (β.toFun u, β.unitTangentAtParam u) * β.speed u) = ∫ _ in β.a..β.b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr (fun u hu ↦ ?_)
        rw [Set.uIcc_of_le β.hab] at hu
        have hmem : (β.toFun u, β.unitTangentAtParam u) ∈ Sβ := ⟨u, hu, rfl⟩
        simp [ω, Metric.infDist_zero_of_mem hmem]
      rw [hcongr, intervalIntegral.integral_zero]
    have hα_zero : α.orientedVarifold ω = 0 := by
      rw [orientedVarifold_eq_of_varifoldElem_eq hσx hσt hαβ hω_cont, hβ_zero]
    rw [SmoothRegularCurve.orientedVarifold_def] at hα_zero
    have hzero := eq_zero_of_intervalIntegral_eq_zero_of_continuousOn hα
      (α.continuousOn_orientedVarifold_integrand hω_cont)
      (fun r _ ↦ mul_nonneg Metric.infDist_nonneg (α.speed_nonneg r))
      hα_zero s hs
    have hinf_zero : Metric.infDist (α.toFun s, α.unitTangentAtParam s) Sβ = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (α.speed_ne_zero hs)
    have hmem : (α.toFun s, α.unitTangentAtParam s) ∈ Sβ :=
      (hSβ_compact.isClosed.mem_iff_infDist_zero hSβ_nonempty).mpr hinf_zero
    obtain ⟨u, hu, hpair⟩ := hmem
    exact ⟨u, hu, (Prod.mk.inj hpair).1.symm, (Prod.mk.inj hpair).2.symm⟩
  have h12 := hsubset γ₁ γ₂ h₁ helem
  have h21 := hsubset γ₂ γ₁ h₂ helem.symm
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    rw [SmoothRegularCurve.imageSet_def] at hx ⊢
    rcases hx with ⟨s, hs, rfl⟩
    obtain ⟨u, hu, hxy, _⟩ := h12 s hs
    exact ⟨u, hu, hxy.symm⟩
  · intro x hx
    rw [SmoothRegularCurve.imageSet_def] at hx ⊢
    rcases hx with ⟨u, hu, rfl⟩
    obtain ⟨s, hs, hxy, _⟩ := h21 u hu
    exact ⟨s, hs, hxy.symm⟩
  · intro x hx
    rw [SmoothRegularCurve.imageSet_def] at hx
    rcases hx with ⟨s, hs, rfl⟩
    obtain ⟨u, hu, hxy, htan⟩ := h12 s hs
    rw [γ₁.unitTangent_toFun hs, hxy, γ₂.unitTangent_toFun hu, htan]

end Papers.arxiv_2507_11313
