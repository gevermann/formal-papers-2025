module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.PlanarJacobian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Single Projection Operator Continuity and Fubini–Jacobian Identity (`arxiv-2510.07480`)

Continuity bounds in $L^\infty_c(R)$ and $L^2(R)$, bundled linear and continuous $L^2$ operators
(`evalLinearMap` and `toLp2`), the Fubini–Jacobian master identity, and $L^1_{\mathrm{loc}}$
annihilator vanishing for `SingleProjectionOperator`, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal InnerProductSpace
  BoundedContinuousFunction

namespace SingleProjectionOperator

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : SingleProjectionOperator Ω)

private noncomputable def integrand2D (f : 𝓓(Ω, ℝ)) (p : ℝ × ℝ) : ℝ :=
  P.curve.source.indicator (fun q ↦ f (P.curve q) * P.weight q) p

private lemma measurable_indicator_weight : Measurable (P.curve.source.indicator P.weight) := by
  refine measurable_of_restrict_of_restrict_compl P.curve.open_source.measurableSet ?_ ?_
  · have heq : P.curve.source.domRestrict (P.curve.source.indicator P.weight) =
        P.curve.source.domRestrict P.weight := by ext ⟨p, hp⟩; simp [indicator_of_mem hp]
    rw [heq]; exact P.weight_measurable
  · have heq : P.curve.sourceᶜ.domRestrict (P.curve.source.indicator P.weight) = 0 := by
      ext ⟨p, hp⟩; simp [indicator_of_notMem hp]
    rw [heq]; exact measurable_const

private lemma measurable_integrand2D (f : 𝓓(Ω, ℝ)) : Measurable (P.integrand2D f) := by
  refine measurable_of_restrict_of_restrict_compl P.curve.open_source.measurableSet ?_ ?_
  · have heq : P.curve.source.domRestrict (P.integrand2D f) =
        fun p : P.curve.source ↦ f (P.curve p.1) * P.curve.source.domRestrict P.weight p := by
      ext ⟨p, hp⟩; simp [integrand2D, indicator_of_mem hp]
    rw [heq]
    exact (f.continuous.comp P.curve.continuousOn_toFun.domRestrict).measurable.mul
      P.weight_measurable
  · have heq : P.curve.sourceᶜ.domRestrict (P.integrand2D f) = 0 := by
      ext ⟨p, hp⟩; simp [integrand2D, indicator_of_notMem hp]
    rw [heq]; exact measurable_const

private lemma integrand2D_slice_eq (f : 𝓓(Ω, ℝ)) (r t : ℝ) :
    P.integrand2D f (r, t) =
      (P.raySlice r).indicator (fun s ↦ f (P.curve (r, s)) * P.weight (r, s)) t := by
  by_cases hp : (r, t) ∈ P.curve.source
  · simp [integrand2D, indicator_of_mem hp, indicator_of_mem (P.mem_raySlice_iff.mpr hp)]
  · simp [integrand2D, indicator_of_notMem hp,
      indicator_of_notMem (mt P.mem_raySlice_iff.mp hp)]

private lemma eval_eq_integral_integrand2D (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    P.eval f r = ∫ t : ℝ, P.integrand2D f (r, t) := by
  simp_rw [P.integrand2D_slice_eq, integral_indicator (P.isOpen_raySlice r).measurableSet,
    P.eval_apply]

private lemma integrand2D_eq_zero_of_notMem_image_tsupport (f : 𝓓(Ω, ℝ)) {p : ℝ × ℝ}
    (hr : p.1 ∉ P.rayInv '' tsupport f) : P.integrand2D f p = 0 := by
  by_cases hp : p ∈ P.curve.source
  · simp only [integrand2D, indicator_of_mem hp]
    rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hr ⟨P.curve p, hts, P.rayInv_curve hp⟩,
      zero_mul]
  · simp [integrand2D, indicator_of_notMem hp]

private def sndSource : Set ℝ := Prod.snd '' P.curve.source

private lemma isBounded_sndSource : Bornology.IsBounded P.sndSource :=
  LipschitzWith.prod_snd.isBounded_image P.source_isBounded

private lemma measureReal_sndSource_pos : 0 < volume.real P.sndSource :=
  ENNReal.toReal_pos ((isOpenMap_snd _ P.curve.open_source).measure_pos volume
    (P.nonempty_source.image Prod.snd)).ne' P.isBounded_sndSource.measure_lt_top.ne

private lemma measureReal_raySlice_le (r : ℝ) :
    volume.real (P.raySlice r) ≤ volume.real P.sndSource :=
  ENNReal.toReal_mono P.isBounded_sndSource.measure_lt_top.ne
    (measure_mono fun t ht ↦ ⟨(r, t), P.mem_raySlice_iff.mp ht, rfl⟩)

private lemma integrable_source_indicator_mul {K : Set ℝ} {V : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hVK : Integrable (K.indicator V) volume)
    (hg_meas : Measurable (P.curve.source.indicator g))
    (hg_bdd : ∀ p ∈ P.curve.source, |g p| ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦ P.curve.source.indicator g p * K.indicator V p.1) volume := by
  have hS₂_int : Integrable ((closure P.sndSource).indicator (fun _ : ℝ ↦ M)) volume :=
    (integrable_indicator_iff isClosed_closure.measurableSet).mpr
      (integrableOn_const P.isBounded_sndSource.isCompact_closure.measure_lt_top.ne)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖K.indicator V p.1‖ *
      (closure P.sndSource).indicator (fun _ : ℝ ↦ M) p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hVK.norm.mul_prod hS₂_int
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ P.curve.source.indicator g p * K.indicator V p.1) volume := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K.indicator V p.1) volume := by
      rw [Measure.volume_eq_prod]; exact hVK.aestronglyMeasurable.comp_fst
    exact hg_meas.aestronglyMeasurable.mul h1
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p ∈ P.curve.source
  · have hp2 : p.2 ∈ closure P.sndSource := subset_closure ⟨p, hp, rfl⟩
    simp only [indicator_of_mem hp, indicator_of_mem hp2, Real.norm_eq_abs, abs_mul]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hg_bdd p hp) (abs_nonneg _)
  · simp only [indicator_of_notMem hp, zero_mul, norm_zero]
    by_cases hp2 : p.2 ∈ closure P.sndSource
    · simp only [indicator_of_mem hp2, Real.norm_eq_abs]; exact mul_nonneg (abs_nonneg _) hM
    · simp [indicator_of_notMem hp2]

private lemma memLp_raySlice_top (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    MemLp (fun t ↦ f (P.curve (r, t)) * P.weight (r, t)) ⊤ (volume.restrict (P.raySlice r)) := by
  obtain ⟨_, C, hc, _, hw⟩ := P.weight_bounds
  have hmeas : Measurable fun t : ℝ ↦ P.integrand2D f (r, t) :=
    (P.measurable_integrand2D f).comp (measurable_const.prodMk measurable_id)
  refine memLp_top_of_bound ?_ (‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖ * C)
    ((ae_restrict_iff' (P.isOpen_raySlice r).measurableSet).mpr (ae_of_all _ fun t ht ↦ ?_))
  · refine hmeas.aestronglyMeasurable.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (P.isOpen_raySlice r).measurableSet]
    exact ae_of_all _ fun t ht ↦ (P.integrand2D_slice_eq f r t).trans (indicator_of_mem ht _)
  · have hrt : (r, t) ∈ P.curve.source := P.mem_raySlice_iff.mp ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ).norm_coe_le_norm _)
      (by rw [abs_of_pos (lt_of_lt_of_le hc (hw _ hrt).1)]; exact (hw _ hrt).2)
      (abs_nonneg _) (norm_nonneg _)

/-- For every $f \in \mathcal{D}(\Omega, \mathbb{R})$ and $r \in \mathbb{R}$, the curve integrand
$t \mapsto f(\gamma(r, t))\,w(r, t)$ is integrable on $T(r)$. -/
theorem integrableOn_raySlice (f : 𝓓(Ω, ℝ)) (r : ℝ) :
    IntegrableOn (fun t ↦ f (P.curve (r, t)) * P.weight (r, t)) (P.raySlice r) volume := by
  have : IsFiniteMeasure (volume.restrict (P.raySlice r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact P.measure_raySlice_lt_top r⟩
  exact (P.memLp_raySlice_top f r).integrable le_top

/-- Zero test function evaluates to zero under `P.eval`. -/
@[simp] theorem eval_zero : P.eval 0 = 0 := by ext r; simp

/-- Additivity of single-projection evaluation `P.eval` on test functions. -/
theorem eval_add (f g : 𝓓(Ω, ℝ)) : P.eval (f + g) = P.eval f + P.eval g := by
  ext r; simp only [P.eval_apply, Pi.add_apply, FunLike.coe_add, add_mul]
  exact integral_add (P.integrableOn_raySlice f r) (P.integrableOn_raySlice g r)

/-- Real scalar homogeneity of single-projection evaluation `P.eval` on test functions. -/
theorem eval_smul (c : ℝ) (f : 𝓓(Ω, ℝ)) : P.eval (c • f) = c • P.eval f := by
  ext r; simp only [P.eval_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- Negation compatibility of single-projection evaluation `P.eval` on test functions. -/
theorem eval_neg (f : 𝓓(Ω, ℝ)) : P.eval (-f) = -P.eval f := by
  rw [← neg_one_smul ℝ f, P.eval_smul, neg_one_smul]

/-- Subtraction compatibility of single-projection evaluation `P.eval` on test functions. -/
theorem eval_sub (f g : 𝓓(Ω, ℝ)) : P.eval (f - g) = P.eval f - P.eval g := by
  rw [sub_eq_add_neg, P.eval_add, P.eval_neg, sub_eq_add_neg]

/-- Bundled $\mathbb{R}$-linear single projection operator $\mathcal{D}(\Omega, \mathbb{R}) \to
(\mathbb{R} \to \mathbb{R})$. -/
noncomputable def evalLinearMap : 𝓓(Ω, ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := P.eval
  map_add' := P.eval_add
  map_smul' c f := by simp [P.eval_smul]

lemma evalLinearMap_def : (P.evalLinearMap : 𝓓(Ω, ℝ) → ℝ → ℝ) = P.eval := by
  unfold evalLinearMap; rfl

@[simp, grind =] theorem evalLinearMap_apply (f : 𝓓(Ω, ℝ)) : P.evalLinearMap f = P.eval f := by
  rw [evalLinearMap_def]

/-- `P.eval f` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_eval (f : 𝓓(Ω, ℝ)) : Measurable (P.eval f) := by
  rw [funext (P.eval_eq_integral_integrand2D f)]
  exact (P.measurable_integrand2D f).stronglyMeasurable.integral_prod_right'.measurable

/-- `P.eval f` is almost everywhere strongly measurable with respect to any measure on
$\mathbb{R}$. -/
theorem aestronglyMeasurable_eval (f : 𝓓(Ω, ℝ)) {μ : Measure ℝ} :
    AEStronglyMeasurable (P.eval f) μ := (P.measurable_eval f).aestronglyMeasurable

/-- The support of `P.eval f` is contained in the compact set $\rho(\mathrm{tsupport}\,f)$. -/
theorem support_eval_subset_image_rayInv_tsupport (f : 𝓓(Ω, ℝ)) :
    Function.support (P.eval f) ⊆ P.rayInv '' tsupport f := by
  intro r hr; by_contra hnot; apply hr
  rw [P.eval_eq_integral_integrand2D,
    show (fun t : ℝ ↦ P.integrand2D f (r, t)) = 0 from
      funext fun t ↦ P.integrand2D_eq_zero_of_notMem_image_tsupport f hnot,
    Pi.zero_def, integral_zero]

/-- Compactness of $\rho(\mathrm{tsupport}\,f)$ inside $R$. -/
theorem isCompact_image_rayInv_tsupport (f : 𝓓(Ω, ℝ)) : IsCompact (P.rayInv '' tsupport f) :=
  f.hasCompactSupport.isCompact.image_of_continuousOn
    (P.contDiffOn_rayInv.continuousOn.mono f.tsupport_subset)

/-- $\rho(\mathrm{tsupport}\,f)$ is contained in the ray domain $R$. -/
theorem image_rayInv_tsupport_subset_rayDomain (f : 𝓓(Ω, ℝ)) :
    P.rayInv '' tsupport f ⊆ P.rayDomain := by
  rw [← P.image_rayInv_eq_rayDomain]; exact image_mono f.tsupport_subset

/-- The topological support `tsupport (P.eval f)` is contained in $R$. -/
theorem tsupport_eval_subset_rayDomain (f : 𝓓(Ω, ℝ)) : tsupport (P.eval f) ⊆ P.rayDomain :=
  (closure_minimal (P.support_eval_subset_image_rayInv_tsupport f)
    (P.isCompact_image_rayInv_tsupport f).isClosed).trans
    (P.image_rayInv_tsupport_subset_rayDomain f)

/-- `P.eval f` has compact support in $\mathbb{R}$. -/
theorem hasCompactSupport_eval (f : 𝓓(Ω, ℝ)) : HasCompactSupport (P.eval f) :=
  HasCompactSupport.of_support_subset_isCompact (P.isCompact_image_rayInv_tsupport f)
    (P.support_eval_subset_image_rayInv_tsupport f)

/-- Explicit compact subset $K \subseteq R$ containing `Function.support (P.eval f)`. -/
theorem exists_isCompact_subset_rayDomain_support_eval_subset (f : 𝓓(Ω, ℝ)) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ P.rayDomain ∧ Function.support (P.eval f) ⊆ K :=
  ⟨P.rayInv '' tsupport f, P.isCompact_image_rayInv_tsupport f,
    P.image_rayInv_tsupport_subset_rayDomain f, P.support_eval_subset_image_rayInv_tsupport f⟩

/-- Uniform sup-norm bound $|[\mathcal{P} f](r)| \le C_0 \|f\|_\infty$ independent of $f$ and
$r$. -/
theorem exists_abs_eval_le :
    ∃ C₀ > 0, ∀ (f : 𝓓(Ω, ℝ)) (r : ℝ),
      |P.eval f r| ≤ C₀ * ‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖ := by
  obtain ⟨c, C, hc, hC, hw⟩ := P.weight_bounds
  have hC_pos : 0 < C := lt_trans hc hC
  refine ⟨C * volume.real P.sndSource, mul_pos hC_pos P.measureReal_sndSource_pos, fun f r ↦ ?_⟩
  rw [P.eval_apply, ← Real.norm_eq_abs]
  calc
    ‖∫ t in P.raySlice r, f (P.curve (r, t)) * P.weight (r, t)‖
        ≤ (‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖ * C) * volume.real (P.raySlice r) := by
          refine norm_setIntegral_le_of_norm_le_const (P.measure_raySlice_lt_top r) fun t ht ↦ ?_
          have hrt : (r, t) ∈ P.curve.source := P.mem_raySlice_iff.mp ht
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ).norm_coe_le_norm _)
            (by rw [abs_of_pos (lt_of_lt_of_le hc (hw _ hrt).1)]; exact (hw _ hrt).2)
            (abs_nonneg _) (norm_nonneg _)
    _ ≤ (‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖ * C) * volume.real P.sndSource :=
          mul_le_mul_of_nonneg_left (P.measureReal_raySlice_le r)
            (mul_nonneg (norm_nonneg _) hC_pos.le)
    _ = (C * volume.real P.sndSource) * ‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖ := by ring

/-- `P.eval f` belongs to $L^\infty(R)$ (`MemLp (P.eval f) ⊤ (volume.restrict P.rayDomain)`). -/
theorem memLp_eval_top (f : 𝓓(Ω, ℝ)) : MemLp (P.eval f) ⊤ (volume.restrict P.rayDomain) := by
  obtain ⟨C₀, _, hC₀⟩ := P.exists_abs_eval_le
  refine memLp_top_of_bound (P.aestronglyMeasurable_eval f)
    (C₀ * ‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖) (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_eq_abs]; exact hC₀ f r

/-- `P.eval f` belongs to $L^\infty_c(R)$ (`MemLInfCompact (P.eval f) P.rayDomain`). -/
theorem memLInfCompact_eval (f : 𝓓(Ω, ℝ)) : MemLInfCompact (P.eval f) P.rayDomain :=
  (memLInfCompact_iff _ _).mpr
    ⟨P.memLp_eval_top f, P.hasCompactSupport_eval f, P.tsupport_eval_subset_rayDomain f⟩

/-- Since $R$ has finite measure, `P.eval f` belongs to $L^p(R)$ for every $p \in [0, \infty]$. -/
theorem memLp_eval (f : 𝓓(Ω, ℝ)) (p : ℝ≥0∞) : MemLp (P.eval f) p (volume.restrict P.rayDomain) :=
  (P.memLp_eval_top f).mono_exponent le_top

/-- `P.eval f` is square-integrable on $R$ (`MemLp (P.eval f) 2 (volume.restrict P.rayDomain)`). -/
theorem memLp_eval_two (f : 𝓓(Ω, ℝ)) : MemLp (P.eval f) 2 (volume.restrict P.rayDomain) :=
  P.memLp_eval f 2

private lemma sq_integral_le_measureReal_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℝ} (hg : MemLp g 2 ν) :
    (∫ t, g t ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ t, (g t) ^ 2 ∂ν := by
  let u : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp _
  let v : Lp ℝ 2 ν := hg.toLp g
  have hinner : ⟪u, v⟫_ℝ = ∫ t, g t ∂ν := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hg.coeFn_toLp] with t hu hv
    change u t = 1 at hu; change v t = g t at hv
    simp [RCLike.inner_apply, hu, hv]
  have hu_sq : ‖u‖ ^ 2 = ν.real Set.univ := by rw [MemLp.norm_toLp_sq]; simp
  have hv_sq : ‖v‖ ^ 2 = ∫ t, (g t) ^ 2 ∂ν := by
    rw [MemLp.norm_toLp_sq]; simp_rw [Real.norm_eq_abs, sq_abs]
  calc
    (∫ t, g t ∂ν) ^ 2 = |⟪u, v⟫_ℝ| ^ 2 := by rw [hinner, sq_abs]
    _ ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
    _ = ν.real Set.univ * ∫ t, (g t) ^ 2 ∂ν := by rw [mul_pow, hu_sq, hv_sq]

/-- Explicit integral $L^2$ continuity bound
$\int_R ([\mathcal{P} f](r))^2\,dr \le c^2 \int_\Omega (f(x))^2\,dx$ for all
$f \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem exists_integral_eval_sq_le :
    ∃ c > 0, ∀ f : 𝓓(Ω, ℝ),
      ∫ r in P.rayDomain, (P.eval f r) ^ 2 ≤
        c ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (f x) ^ 2 := by
  obtain ⟨c_w, C_w, hc_w, hC_w, hw⟩ := P.weight_bounds
  obtain ⟨M_inv, hMinv_pos, hMinv⟩ := P.invJacDet_bdd
  have hS₂_pos : 0 < volume.real P.sndSource := P.measureReal_sndSource_pos
  have hCw_pos : 0 < C_w := lt_trans hc_w hC_w
  let Kconst : ℝ := volume.real P.sndSource * (M_inv * C_w ^ 2)
  have hK_pos : 0 < Kconst := by positivity
  refine ⟨Real.sqrt Kconst, Real.sqrt_pos.mpr hK_pos, fun f ↦ ?_⟩
  rw [Real.sq_sqrt hK_pos.le]
  have h2d_int : Integrable (fun p : ℝ × ℝ ↦ (P.integrand2D f p) ^ 2) volume := by
    have hind_eq : (fun p : ℝ × ℝ ↦ (P.integrand2D f p) ^ 2) =
        fun p ↦ P.curve.source.indicator (fun q ↦ (f (P.curve q) * P.weight q) ^ 2) p *
          P.rayDomain.indicator (fun _ ↦ (1 : ℝ)) p.1 := by
      ext p; by_cases hp : p ∈ P.curve.source
      · simp [integrand2D, indicator_of_mem hp, indicator_of_mem (P.mem_source_iff.mp hp).1]
      · simp [integrand2D, indicator_of_notMem hp]
    rw [hind_eq]
    have hR_int : Integrable (P.rayDomain.indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
      (integrable_indicator_iff P.isOpen_rayDomain.measurableSet).mpr
        (integrableOn_const P.measure_rayDomain_lt_top.ne)
    have hg_meas : Measurable (P.curve.source.indicator
        (fun q ↦ (f (P.curve q) * P.weight q) ^ 2)) := by
      have heq : P.curve.source.indicator (fun q ↦ (f (P.curve q) * P.weight q) ^ 2) =
          fun p ↦ (P.integrand2D f p) ^ 2 := by
        ext p; by_cases hp : p ∈ P.curve.source <;> simp [integrand2D, hp]
      rw [heq]; exact (P.measurable_integrand2D f).pow_const 2
    refine P.integrable_source_indicator_mul
      (sq_nonneg (‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖ * C_w)) hR_int hg_meas fun p hp ↦ ?_
    rw [abs_pow]
    have hle : |f (P.curve p) * P.weight p| ≤ ‖(f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)‖ * C_w := by
      rw [abs_mul]
      exact mul_le_mul ((f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ).norm_coe_le_norm _)
        (by rw [abs_of_pos (lt_of_lt_of_le hc_w (hw _ hp).1)]; exact (hw _ hp).2)
        (abs_nonneg _) (norm_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hpointwise : ∀ r : ℝ, (P.eval f r) ^ 2 ≤
      volume.real P.sndSource * ∫ t : ℝ, (P.integrand2D f (r, t)) ^ 2 := fun r ↦ by
    have : IsFiniteMeasure (volume.restrict (P.raySlice r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact P.measure_raySlice_lt_top r⟩
    have hcs := sq_integral_le_measureReal_mul_integral_sq
      ((P.memLp_raySlice_top f r).mono_exponent le_top)
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def] at hcs
    have hsq_eq : ∫ t in P.raySlice r, (f (P.curve (r, t)) * P.weight (r, t)) ^ 2 =
        ∫ t : ℝ, (P.integrand2D f (r, t)) ^ 2 := by
      rw [← integral_indicator (P.isOpen_raySlice r).measurableSet]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ P.raySlice r <;> simp [P.integrand2D_slice_eq, ht]
    rw [P.eval_apply]
    exact hcs.trans (hsq_eq ▸ mul_le_mul_of_nonneg_right (P.measureReal_raySlice_le r)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hint_rhs : Integrable (fun r : ℝ ↦ volume.real P.sndSource *
      ∫ t : ℝ, (P.integrand2D f (r, t)) ^ 2) volume := by
    have h2d' := h2d_int; rw [Measure.volume_eq_prod] at h2d'
    exact h2d'.integral_prod_left.const_mul _
  have hlhs_dom : IntegrableOn
      (fun x ↦ |planarInvJacDet P.curve.symm x| * (f x * P.spatialWeight x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have hsrc : IntegrableOn (fun p ↦ (f (P.curve p) * P.weight p) ^ 2) P.curve.source volume :=
      h2d_int.integrableOn.congr_fun (fun p hp ↦ by simp [integrand2D, indicator_of_mem hp])
        P.curve.open_source.measurableSet
    rw [← P.symm_image_domain_eq_source,
      integrableOn_image_iff_planarInvJacDet Ω.isOpen.measurableSet
        (fun x hx ↦ P.differentiableAt_curve_symm hx) P.injOn_symm] at hsrc
    exact hsrc.congr_fun
      (fun x hx ↦ by simp [smul_eq_mul, P.curve.right_inv (P.target_eq.symm ▸ hx)])
      Ω.isOpen.measurableSet
  have hf_sq_int : IntegrableOn (fun x ↦ (f x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    ((f.continuous.pow 2).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left (zero_pow two_ne_zero))).integrableOn
  calc
    ∫ r in P.rayDomain, (P.eval f r) ^ 2
        ≤ ∫ r in P.rayDomain, volume.real P.sndSource * ∫ t : ℝ, (P.integrand2D f (r, t)) ^ 2 :=
          setIntegral_mono (P.memLp_eval_two f).integrable_sq hint_rhs.integrableOn hpointwise
    _ ≤ ∫ r : ℝ, volume.real P.sndSource * ∫ t : ℝ, (P.integrand2D f (r, t)) ^ 2 :=
          setIntegral_le_integral hint_rhs
            (ae_of_all _ fun _ ↦ mul_nonneg hS₂_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
    _ = volume.real P.sndSource * ∫ p : ℝ × ℝ, (P.integrand2D f p) ^ 2 := by
          rw [integral_const_mul, Measure.volume_eq_prod,
            integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    _ = volume.real P.sndSource * ∫ p in P.curve.source, (f (P.curve p) * P.weight p) ^ 2 := by
          congr 1; rw [← integral_indicator P.curve.open_source.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          by_cases hp : p ∈ P.curve.source <;> simp [integrand2D, hp]
    _ = volume.real P.sndSource * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          |planarInvJacDet P.curve.symm x| * (f x * P.spatialWeight x) ^ 2 := by
          congr 1; rw [← P.symm_image_domain_eq_source,
            integral_image_eq_planarInvJacDet Ω.isOpen.measurableSet
              (fun x hx ↦ P.differentiableAt_curve_symm hx) P.injOn_symm]
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
          simp [smul_eq_mul, P.curve.right_inv (P.target_eq.symm ▸ hx)]
    _ ≤ volume.real P.sndSource * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (M_inv * C_w ^ 2) * (f x) ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hlhs_dom (hf_sq_int.const_mul _) Ω.isOpen.measurableSet
              fun x hx ↦ ?_) hS₂_pos.le
          have hw_x := hw (P.curve.symm x) (P.symm_mapsTo_source hx)
          have hw_sq : (P.spatialWeight x) ^ 2 ≤ C_w ^ 2 := by
            rw [P.spatialWeight_apply]
            exact pow_le_pow_left₀ (lt_of_lt_of_le hc_w hw_x.1).le hw_x.2 2
          calc
            |planarInvJacDet P.curve.symm x| * (f x * P.spatialWeight x) ^ 2
                = (|planarInvJacDet P.curve.symm x| * (P.spatialWeight x) ^ 2) * (f x) ^ 2 := by
                  ring
            _ ≤ (M_inv * C_w ^ 2) * (f x) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (hMinv x hx) hw_sq (sq_nonneg _) hMinv_pos.le) (sq_nonneg _)
    _ = Kconst * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (f x) ^ 2 := by
          rw [integral_const_mul, ← mul_assoc]

private lemma exists_norm_toLp_eval_le :
    ∃ c > 0, ∀ f : 𝓓(Ω, ℝ),
      ‖(P.memLp_eval_two f).toLp (P.eval f)‖ ≤
        c * ‖TestFunction.ambientToLp 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) f‖ := by
  obtain ⟨c, hc, hbound⟩ := P.exists_integral_eval_sq_le
  refine ⟨c, hc, fun f ↦ ?_⟩
  have hsq : ‖(P.memLp_eval_two f).toLp (P.eval f)‖ ^ 2 ≤
      (c * ‖TestFunction.ambientToLp 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) f‖) ^ 2 := by
    rw [mul_pow, MemLp.norm_toLp_sq, TestFunction.norm_ambientToLp_sq]
    simp_rw [Real.norm_eq_abs, sq_abs]; exact hbound f
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp hsq

/-- Bundled continuous $\mathbb{R}$-linear operator $\mathcal{D}(\Omega, \mathbb{R}) \to
L^2(R)$ sending $f$ to the $L^2(R)$ equivalence class of `P.eval f`. -/
noncomputable def toLp2 : 𝓓(Ω, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict P.rayDomain) :=
  let L : 𝓓(Ω, ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict P.rayDomain) :=
    { toFun f := (P.memLp_eval_two f).toLp (P.eval f)
      map_add' f g := by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (.of_eq (P.eval_add f g))
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (P.eval_smul c f)) }
  ⟨L, by
    obtain ⟨c, hc, hbound⟩ := exists_norm_toLp_eval_le P
    let A : 𝓓(Ω, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      TestFunction.ambientToLp 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hA : ContinuousAt A 0 := A.continuous.continuousAt
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds] at hA
    filter_upwards [hA (ε / c) (div_pos hε hc)] with f hf
    rw [dist_zero_right] at hf ⊢
    exact (hbound f).trans_lt ((lt_div_iff₀' hc).mp hf)⟩

lemma toLp2_def (f : 𝓓(Ω, ℝ)) : P.toLp2 f = (P.memLp_eval_two f).toLp (P.eval f) := by
  unfold toLp2; rfl

@[simp, grind =] theorem toLp2_apply (f : 𝓓(Ω, ℝ)) :
    P.toLp2 f = (P.memLp_eval_two f).toLp (P.eval f) := by
  rw [toLp2_def]

/-- `P.toLp2 f` agrees almost everywhere on $R$ with `P.eval f`. -/
theorem coeFn_toLp2 (f : 𝓓(Ω, ℝ)) : P.toLp2 f =ᵐ[volume.restrict P.rayDomain] P.eval f :=
  (P.memLp_eval_two f).coeFn_toLp

/-- Squared $L^2(R)$ norm of `P.toLp2 f` equals $\int_R ([\mathcal{P} f](r))^2\,dr$. -/
theorem norm_toLp2_sq (f : 𝓓(Ω, ℝ)) :
    ‖P.toLp2 f‖ ^ 2 = ∫ r in P.rayDomain, (P.eval f r) ^ 2 := by
  rw [P.toLp2_apply, MemLp.norm_toLp_sq]; simp_rw [Real.norm_eq_abs, sq_abs]

/-- $L^2$ continuity bound $\|\mathcal{P} f\|_{L^2(R)} \le c\,\|f\|_{L^2(\Omega)}$ for all
$f \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem exists_norm_toLp2_le :
    ∃ c > 0, ∀ f : 𝓓(Ω, ℝ),
      ‖P.toLp2 f‖ ≤
        c * ‖TestFunction.ambientToLp 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) f‖ :=
  exists_norm_toLp_eval_le P

private lemma integrableOn_mul_of_support_subset
    {R K : Set ℝ} {g V : ℝ → ℝ} (hK : IsCompact K) (hKR : K ⊆ R)
    (hg : MemLp g ⊤ (volume.restrict R)) (hsupp : Function.support g ⊆ K)
    (hV : LocallyIntegrableOn V R volume) : IntegrableOn (fun r ↦ g r * V r) R volume := by
  have hprodK : IntegrableOn (fun r ↦ g r * V r) K volume :=
    (hV.integrableOn_compact_subset hKR hK).smul_of_top_right
      (hg.mono_measure (Measure.restrict_mono hKR le_rfl))
  exact ((integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left g V).trans hsupp)).mp hprodK).integrableOn

/-- For $V \in L^1_{\mathrm{loc}}(R)$ and $f \in \mathcal{D}(\Omega, \mathbb{R})$, the product
$r \mapsto [\mathcal{P} f](r)\,V(r)$ is integrable on $R$. -/
theorem integrableOn_eval_mul {V : ℝ → ℝ} (hV : LocallyIntegrableOn V P.rayDomain volume)
    (f : 𝓓(Ω, ℝ)) : IntegrableOn (fun r ↦ P.eval f r * V r) P.rayDomain volume :=
  integrableOn_mul_of_support_subset (P.isCompact_image_rayInv_tsupport f)
    (P.image_rayInv_tsupport_subset_rayDomain f) (P.memLp_eval_top f)
    (P.support_eval_subset_image_rayInv_tsupport f) hV

/-- For $V \in L^1_{\mathrm{loc}}(R)$, the weighted spatial pullback
$x \mapsto V(\rho(x))\,\widetilde{w}(x)\,|\det(d\gamma^{-1}/dx)(x)|$ belongs to
$L^1_{\mathrm{loc}}(\Omega)$. -/
theorem locallyIntegrableOn_pullback {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V P.rayDomain volume) : LocallyIntegrableOn
      (fun x ↦ V (P.rayInv x) * P.spatialWeight x * |planarInvJacDet P.curve.symm x|)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro L hLΩ hL_comp
  let K : Set ℝ := P.rayInv '' L
  have hK_comp : IsCompact K :=
    hL_comp.image_of_continuousOn (P.contDiffOn_rayInv.continuousOn.mono hLΩ)
  have hKR : K ⊆ P.rayDomain := by rw [← P.image_rayInv_eq_rayDomain]; exact image_mono hLΩ
  have hVK : Integrable (K.indicator V) volume :=
    (integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
      (hV.integrableOn_compact_subset hKR hK_comp)
  obtain ⟨c_w, C_w, hc_w, hC_w, hw⟩ := P.weight_bounds
  have hint_big := P.integrable_source_indicator_mul (lt_trans hc_w hC_w).le hVK
    P.measurable_indicator_weight fun p hp ↦ by
      rw [abs_of_pos (lt_of_lt_of_le hc_w (hw p hp).1)]; exact (hw p hp).2
  have himg_comp : IsCompact (P.curve.symm '' L) :=
    hL_comp.image_of_continuousOn ((P.target_eq ▸ P.curve.continuousOn_invFun).mono hLΩ)
  have h2d_on : IntegrableOn (fun p : ℝ × ℝ ↦ V p.1 * P.weight p) (P.curve.symm '' L) volume := by
    refine hint_big.integrableOn.congr_fun (fun p hp ↦ ?_) himg_comp.isClosed.measurableSet
    obtain ⟨x, hxL, rfl⟩ := hp
    have hx_src : P.curve.symm x ∈ P.curve.source := P.symm_mapsTo_source (hLΩ hxL)
    have hxK : (P.curve.symm x).1 ∈ K := ⟨x, hxL, P.rayInv_apply x⟩
    simp [indicator_of_mem hxK, indicator_of_mem hx_src, mul_comm]
  rw [integrableOn_image_iff_planarInvJacDet hL_comp.isClosed.measurableSet
    (fun x hx ↦ P.differentiableAt_curve_symm (hLΩ hx)) (P.injOn_symm.mono hLΩ)] at h2d_on
  refine h2d_on.congr_fun (fun x _ ↦ ?_) hL_comp.isClosed.measurableSet
  simp only [smul_eq_mul, P.rayInv_apply, P.spatialWeight_apply]; ring

/-- **Fubini–Jacobian Master Identity**: for every $V \in L^1_{\mathrm{loc}}(R)$ and
$f \in \mathcal{D}(\Omega, \mathbb{R})$,
$$\int_R [\mathcal{P} f](r)\,V(r)\,dr =
  \int_\Omega f(x)\,V(\rho(x))\,\widetilde{w}(x)\,\left|\det\frac{d\gamma^{-1}}{dx}(x)\right|\,dx.$$
-/
theorem integral_eval_mul_eq {V : ℝ → ℝ} (hV : LocallyIntegrableOn V P.rayDomain volume)
    (f : 𝓓(Ω, ℝ)) : ∫ r in P.rayDomain, P.eval f r * V r =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        f x * (V (P.rayInv x) * P.spatialWeight x * |planarInvJacDet P.curve.symm x|) := by
  let K : Set ℝ := P.rayInv '' tsupport f
  have hK_comp : IsCompact K := P.isCompact_image_rayInv_tsupport f
  have hVK : Integrable (K.indicator V) volume :=
    (integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
      (hV.integrableOn_compact_subset (P.image_rayInv_tsupport_subset_rayDomain f) hK_comp)
  obtain ⟨c_w, C_w, hc_w, hC_w, hw⟩ := P.weight_bounds
  let H : ℝ × ℝ → ℝ := fun p ↦ P.integrand2D f p * K.indicator V p.1
  have hH_int : Integrable H volume := P.integrable_source_indicator_mul
    (mul_nonneg (norm_nonneg _) (lt_trans hc_w hC_w).le) hVK (P.measurable_integrand2D f)
    fun p hp ↦ by
      rw [abs_mul]
      exact mul_le_mul ((f : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ).norm_coe_le_norm _)
        (by rw [abs_of_pos (lt_of_lt_of_le hc_w (hw p hp).1)]; exact (hw p hp).2)
        (abs_nonneg _) (norm_nonneg _)
  have hH_eq_raw : ∀ p : ℝ × ℝ, H p = P.integrand2D f p * V p.1 := fun p ↦ by
    by_cases hpK : p.1 ∈ K
    · simp [H, indicator_of_mem hpK]
    · simp [H, P.integrand2D_eq_zero_of_notMem_image_tsupport f hpK]
  calc
    ∫ r in P.rayDomain, P.eval f r * V r = ∫ r : ℝ, P.eval f r * V r :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
            rw [P.eval_eq_zero_of_notMem_rayDomain f hr, zero_mul]
    _ = ∫ r : ℝ, ∫ t : ℝ, H (r, t) := by
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          simp_rw [hH_eq_raw, integral_mul_const, ← P.eval_eq_integral_integrand2D]
    _ = ∫ p : ℝ × ℝ, H p := by
          rw [Measure.volume_eq_prod, ← integral_prod H (by rwa [← Measure.volume_eq_prod])]
    _ = ∫ p in P.curve.source, f (P.curve p) * P.weight p * V p.1 := by
          simp_rw [hH_eq_raw]; rw [← integral_indicator P.curve.open_source.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          by_cases hp : p ∈ P.curve.source <;> simp [integrand2D, hp]
    _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          f x * (V (P.rayInv x) * P.spatialWeight x * |planarInvJacDet P.curve.symm x|) := by
          rw [← P.symm_image_domain_eq_source,
            integral_image_eq_planarInvJacDet Ω.isOpen.measurableSet
              (fun x hx ↦ P.differentiableAt_curve_symm hx) P.injOn_symm]
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
          simp only [smul_eq_mul, P.curve.right_inv (P.target_eq.symm ▸ hx),
            P.spatialWeight_apply, P.rayInv_apply]; ring

/-- **Single-projection $L^1_{\mathrm{loc}}$-annihilator vanishing**: if
$V \in L^1_{\mathrm{loc}}(R)$ satisfies $\int_R [\mathcal{P} f](r)\,V(r)\,dr = 0$ for every
$f \in \mathcal{D}(\Omega, \mathbb{R})$, then $V = 0$ almost everywhere on $R$. -/
theorem ae_eq_zero_of_forall_integral_eval_mul_eq_zero {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V P.rayDomain volume)
    (h0 : ∀ f : 𝓓(Ω, ℝ), ∫ r in P.rayDomain, P.eval f r * V r = 0) :
    V =ᵐ[volume.restrict P.rayDomain] 0 := by
  let W : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ V (P.rayInv x) * P.spatialWeight x * |planarInvJacDet P.curve.symm x|
  have hW_zero : ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → W x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (P.locallyIntegrableOn_pullback hV) fun g hg_diff hg_supp hg_sub ↦ ?_
    let f : 𝓓(Ω, ℝ) := ⟨g, hg_diff, hg_supp, hg_sub⟩
    have hcompl : ∫ x, g x • W x = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), f x * W x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _)) fun x hx ↦ ?_]
      · rfl
      · have hfx : f x = 0 := f.zero_on_compl hx
        change f x * W x = 0; rw [hfx, zero_mul]
    rw [hcompl, ← P.integral_eval_mul_eq hV f, h0 f]
  have hpull : (fun x ↦ V (P.rayInv x)) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hW_zero] with x hx hxΩ
    have hpos : P.spatialWeight x * |planarInvJacDet P.curve.symm x| ≠ 0 :=
      (mul_pos (P.spatialWeight_pos hxΩ) (P.abs_planarInvJacDet_pos hxΩ)).ne'
    have hWx := hx hxΩ; dsimp only [W] at hWx; rw [mul_assoc] at hWx
    exact (mul_eq_zero.mp hWx).resolve_right hpos
  exact (P.pullback_ae_eq_zero_iff hV.aestronglyMeasurable).mp hpull

end SingleProjectionOperator

end Papers.arxiv_2510_07480
