module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08562.MetricGeometry
public import Papers.arxiv_2508_08562.TalagrandSmallBall

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.CondVar
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Small-Ball Lower Bound (Proposition 3.1(i)) and Disproof of Assumption 2.2

Formalizes Proposition 3.1(i) (`\label{prop.weak.SD}`, `\eqref{eqn.small.ball.lower.bound}`) on
$0 < \varepsilon < \min(r, \varepsilon_0)$ (`prop_weak_SD_part_i`), and refutes Assumption 2.2
(`CriticalSphericalFieldAssumption`, `Final_Paper.tex:216-234`,
`arXiv:2508.08562v1`) via two-point conditional variance
(`not_hasCriticalStrongLocalNondeterminism`, `not_criticalSphericalFieldAssumption`; see
`Papers/arxiv_2508_08562/README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### Part A: Small-Ball Lower Bound (Proposition 3.1(i)) -/

private def sphereAxisPoint (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) : Sphere2 :=
  ⟨WithLp.toLp 2 ![s, 0, c], by
    rw [mem_sphere_zero_iff_norm]
    have : ‖(WithLp.toLp 2 ![s, 0, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hsc]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![s, 0, c] : EuclideanSpace ℝ (Fin 3))]⟩

private lemma inner_sphereAxisPoint (s₁ c₁ s₂ c₂ : ℝ) (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1)
    (h₂ : s₂ ^ 2 + c₂ ^ 2 = 1) :
    @inner ℝ _ _ (sphereAxisPoint s₁ c₁ h₁).1 (sphereAxisPoint s₂ c₂ h₂).1 = s₁ * s₂ + c₁ * c₂ := by
  simp only [sphereAxisPoint, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    RCLike.inner_apply, conj_trivial]; ring

private lemma gaussian_reindex {K Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (v : K → Sphere2)
    (F : Finset K) [DecidableEq F] :
    ∃ S : Matrix F F ℝ, P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T (v i.1) ω)) =
      ProbabilityTheory.multivariateGaussian 0 S := by
  classical
  obtain ⟨S', hS'⟩ := hT.centered_gaussian (F.image v)
  let f : F → F.image v := fun i ↦ ⟨v i.1, Finset.mem_image_of_mem v i.2⟩
  let g : EuclideanSpace ℝ (F.image v) → EuclideanSpace ℝ F :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ x (f i))
  have hΦ' : Measurable (fun ω ↦ WithLp.toLp 2 (fun j : F.image v ↦ T j.1 ω)) :=
    (EuclideanSpace.equiv _ ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ hT.measurable j.1)
  have hg : Continuous g := (EuclideanSpace.equiv F ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (continuous_apply (f i)).comp (EuclideanSpace.equiv _ ℝ).continuous)
  have h0 : (WithLp.toLp 2 fun _ : F ↦ (0 : ℝ)) = 0 := by ext i; rfl
  rw [show (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T (v i.1) ω)) =
      g ∘ (fun ω ↦ WithLp.toLp 2 (fun j : F.image v ↦ T j.1 ω)) from rfl,
    ← Measure.map_map hg.measurable hΦ', hS']
  by_cases hpsd : S'.PosSemidef
  · exact ⟨S'.submatrix f f, by simpa [g, h0] using
      TauCeti.Probability.map_comp_multivariateGaussian (0 : EuclideanSpace ℝ _) hpsd f⟩
  · refine ⟨0, ?_⟩
    rw [multivariateGaussian_of_not_posSemidef _ hpsd, Measure.map_dirac' hg.measurable]
    simp [g, multivariateGaussian, CFC.sqrt_zero, Measure.map_const, h0]

private lemma rho_le_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : rho t ≤ Real.sqrt t := by
  have hlog : |Real.log t| ≤ t⁻¹ := by
    rw [abs_of_neg (Real.log_neg ht0 ht1), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)).trans (by linarith)
  rw [rho_of_pos ht0]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) ht0.le).trans_eq ?_
  rw [Real.sqrt_inv]; have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  field_simp [(Real.sqrt_pos.mpr ht0).ne']; linarith

private lemma continuous_of_dist_eq_canonicalMetric
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (g : X → Sphere2) (hg : Continuous g) (φ : X → Y) (v : Y → Sphere2)
    (hvf : ∀ a, v (φ a) = g a) (hdist : ∀ a b, dist a b = canonicalMetric P T (v a) (v b)) :
    Continuous φ := by
  obtain ⟨D, hD, ε₁, hε₁, hequiv⟩ := canonicalMetric_equiv_rho hT hC
  rw [continuous_iff_continuousAt]; intro a; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  set η : ℝ := min (ε₁ / 2) ((ε / (2 * Real.sqrt D)) ^ 2)
  have hcont_d : Continuous (fun b : X ↦ geodesicDist (g b) (g a)) := by
    rw [show (fun b : X ↦ geodesicDist (g b) (g a)) = fun b ↦ Metric.sphericalDist (g b) (g a)
      from funext fun b ↦ by rw [geodesicDist_def, Metric.sphericalDist_def]]
    exact Metric.continuous_sphericalDist.comp (hg.prodMk continuous_const)
  filter_upwards [(isOpen_lt hcont_d continuous_const).mem_nhds
    (show geodesicDist (g a) (g a) < η by
      rw [geodesicDist_self]; exact lt_min (by linarith [hε₁.1]) (sq_pos_of_pos (by positivity)))]
    with b hb
  rw [hdist, hvf b, hvf a]
  rcases eq_or_lt_of_le (geodesicDist_nonneg (g b) (g a)) with h0 | hpos
  · rw [geodesicDist_eq_zero.mp h0.symm, canonicalMetric_self]; exact hε
  · have hlt1 : geodesicDist (g b) (g a) ≤ ε₁ :=
      hb.le.trans ((min_le_left _ _).trans (by linarith [hε₁.1]))
    have hsq := (hequiv (g b) (g a) hlt1).2
    have hcanon : canonicalMetric P T (g b) (g a) ≤ Real.sqrt D * rho (geodesicDist (g b) (g a)) :=
      by have : (Real.sqrt D * rho (geodesicDist (g b) (g a))) ^ 2 =
          D * rho (geodesicDist (g b) (g a)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
         nlinarith [canonicalMetric_nonneg P T (g b) (g a),
           mul_nonneg hsD.le (rho_nonneg (geodesicDist (g b) (g a)))]
    have hs_lt : Real.sqrt (geodesicDist (g b) (g a)) < ε / (2 * Real.sqrt D) := by
      have := lt_of_lt_of_le hb (min_le_right _ _)
      have : 0 ≤ ε / (2 * Real.sqrt D) := by positivity
      nlinarith [Real.sqrt_nonneg (geodesicDist (g b) (g a)),
        Real.sq_sqrt (geodesicDist_nonneg (g b) (g a))]
    calc canonicalMetric P T (g b) (g a)
        ≤ Real.sqrt D * Real.sqrt (geodesicDist (g b) (g a)) := hcanon.trans
          (mul_le_mul_of_nonneg_left (rho_le_sqrt hpos (lt_of_le_of_lt hlt1 hε₁.2)) hsD.le)
      _ < Real.sqrt D * (ε / (2 * Real.sqrt D)) := mul_lt_mul_of_pos_left hs_lt hsD
      _ < ε := by rw [show Real.sqrt D * (ε / (2 * Real.sqrt D)) = ε / 2 by
          field_simp [hsD.ne']]; linarith

private lemma ballSup_lt_of_dense_bound
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] (φ : X → Y) (v : Y → Sphere2)
    (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ)
    (hvg_cont : Continuous (fun a : X ↦ v (φ a))) {x : Sphere2} {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hcover : ∀ y ∈ closedGeodesicBall x r, ∃ a : X, v (φ a) = y)
    {D_raw D₀ : Set Y} (hD_sub : D_raw ⊆ D₀) (hD_dense : Dense D_raw)
    {ω : Ω} (hω : ∀ d ∈ D₀, |T (v d) ω - T x ω| ≤ ε / 2) : ballSup T x r ω < ε := by
  let V : Set X := {a : X | |T (v (φ a)) ω - T x ω| ≤ ε / 2}
  have hφV_cl : IsClosed (φ '' V) := ((isClosed_le (((hT.continuous_paths ω).comp hvg_cont).sub
    continuous_const).abs continuous_const).isCompact.image_of_continuousOn
      hφ_cont.continuousOn).isClosed
  have h_univ : φ '' V = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
    have hsub : closure D_raw ⊆ closure (φ '' V) := closure_mono fun d hd ↦ by
      obtain ⟨a, rfl⟩ := hφ_surj d; exact ⟨a, hω (φ a) (hD_sub hd), rfl⟩
    rw [hD_dense.closure_eq, hφV_cl.closure_eq] at hsub; exact hsub (Set.mem_univ y)
  rw [ballSup_eq_closedGeodesicBall T x hr ω (hT.continuous_paths ω)]
  refine lt_of_le_of_lt (b := ε / 2)
    (csSup_le ⟨|T x ω - T x ω|, ⟨x, by simp [hr.le], rfl⟩⟩ ?_) (by linarith)
  rintro _ ⟨y, hy, rfl⟩; obtain ⟨a, rfl⟩ := hcover y hy
  obtain ⟨a', ha'V, hfa'⟩ := (h_univ ▸ Set.mem_univ (φ a) : φ a ∈ φ '' V)
  simpa [V, congrArg v hfa'] using ha'V

private lemma half_lt_psi {r u : ℝ} (hu0 : 0 < u) (hur : u < r) (hu_half : u < 1 / 2) :
    1 / 2 < psi r u := by
  have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have h2 := Real.log_lt_log hu0 hu_half; rw [one_div, Real.log_inv] at h2
  have hlog : (1 / 2 : ℝ) < |Real.log u| := by
    rw [abs_of_neg (Real.log_neg hu0 (by linarith))]; norm_num at h1; linarith
  have hrat : 1 ≤ r ^ 2 / u ^ 2 := (one_le_div (sq_pos_of_pos hu0)).mpr (by nlinarith)
  rw [psi_eq_mul, show r ^ 2 * |Real.log u| / u ^ 2 = (r ^ 2 / u ^ 2) * |Real.log u| by ring]
  exact hlog.trans_le ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hrat (abs_nonneg _)))

private lemma encard_biUnion_finset_le {α β : Type*} (F : Finset α) (f : α → Set β) :
    (⋃ y ∈ F, f y).encard ≤ ∑ y ∈ F, (f y).encard := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private lemma coveringNumber_ne_top_of_compact {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {u : ℝ} (hu : 0 < u) : Metric.coveringNumber (Real.toNNReal u) (Set.univ : Set Y) ≠ ⊤ := by
  obtain ⟨F, hF_fin, hF_cov⟩ :=
    Metric.totallyBounded_iff.mp (CompactSpace.isCompact_univ (X := Y)).totallyBounded u hu
  refine ne_top_of_le_ne_top (Set.Finite.encard_lt_top hF_fin).ne
    (Metric.IsCover.coveringNumber_le_encard (Set.subset_univ _) fun y _ ↦ ?_)
  obtain ⟨c, hcF, hyc⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ y))
  refine ⟨c, hcF, ?_⟩; dsimp
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal u hu.le]
  exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hyc).le

private lemma psi_le_psi_div {r₁ r₀ u M : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₀)
    (hu0 : 0 < u) (hu : u < 1 / 2) (hM : 1 ≤ M) : psi r₁ u ≤ psi r₀ (u / M) := by
  have hM_pos : 0 < M := by linarith
  have hv_lt : u / M < 1 / 2 := (div_lt_iff₀ hM_pos).mpr (by nlinarith)
  have hlog : |Real.log u| ≤ |Real.log (u / M)| := by
    rw [abs_of_neg (Real.log_neg hu0 (by linarith)),
      abs_of_neg (Real.log_neg (div_pos hu0 hM_pos) (by linarith))]
    linarith [Real.log_le_log (div_pos hu0 hM_pos) (div_le_self hu0.le hM)]
  have hdiv : r₁ / u ≤ r₀ / (u / M) := (div_le_div_of_nonneg_right hrr hu0.le).trans
    (div_le_div_of_nonneg_left (by linarith) (div_pos hu0 hM_pos) (div_le_self hu0.le hM))
  rw [psi_eq_mul, psi_eq_mul,
    show r₁ ^ 2 * |Real.log u| / u ^ 2 = (r₁ / u) ^ 2 * |Real.log u| by ring,
    show r₀ ^ 2 * |Real.log (u / M)| / (u / M) ^ 2 =
      (r₀ / (u / M)) ^ 2 * |Real.log (u / M)| by ring]
  exact mul_le_mul (by nlinarith [div_nonneg hr₁.le hu0.le]) hlog (abs_nonneg _) (sq_nonneg _)

private lemma four_log2_mul_sq_le_psi {r₀ v : ℝ} (hv0 : 0 < v) (hv : v < 1 / 2) :
    4 * Real.log 2 * r₀ ^ 2 ≤ psi r₀ v := by
  have hlog : Real.log 2 < |Real.log v| := by
    have h1 := Real.log_lt_log hv0 hv; rw [one_div, Real.log_inv] at h1
    rw [abs_of_neg (Real.log_neg hv0 (by linarith))]; linarith
  have hden : 4 < (v ^ 2)⁻¹ := (by norm_num : (4 : ℝ) = (1 / 4 : ℝ)⁻¹) ▸
    (inv_lt_inv₀ (by norm_num) (sq_pos_of_pos hv0)).mpr (by nlinarith)
  rw [psi_eq_mul, div_eq_mul_inv]
  calc 4 * Real.log 2 * r₀ ^ 2 = (Real.log 2 * r₀ ^ 2) * 4 := by ring
    _ ≤ (r₀ ^ 2 * |Real.log v|) * (v ^ 2)⁻¹ :=
        mul_le_mul (by nlinarith [sq_nonneg r₀]) hden.le (by norm_num) (by positivity)

private lemma psi_div_le_mul_psi {r₀ r ε M : ℝ} (hr₀ : 0 < r₀) (hrr₀ : r₀ ≤ r)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (hM : 1 ≤ M) :
    psi r₀ (ε / M) ≤ M ^ 2 * (1 + Real.log M / Real.log 2) * psi r ε := by
  have hM_pos : 0 < M := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε_neg : Real.log ε < 0 := Real.log_neg hε0 (by linarith)
  have hlog_ε : Real.log 2 < |Real.log ε| := by
    have := Real.log_lt_log hε0 hε_half; rw [one_div, Real.log_inv] at this
    rw [abs_of_neg hε_neg]; linarith
  have habs_div : |Real.log (ε / M)| = |Real.log ε| + Real.log M := by
    rw [abs_of_neg (Real.log_neg (div_pos hε0 hM_pos) ((div_lt_one hM_pos).mpr (by linarith))),
      Real.log_div hε0.ne' hM_pos.ne', abs_of_neg hε_neg]; ring
  have hlog_le : |Real.log (ε / M)| ≤ (1 + Real.log M / Real.log 2) * |Real.log ε| := by
    have hlogM := Real.log_nonneg hM
    have : Real.log M ≤ (Real.log M / Real.log 2) * |Real.log ε| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
    linarith
  rw [psi_eq_mul, psi_eq_mul,
    show r₀ ^ 2 * |Real.log (ε / M)| / (ε / M) ^ 2 =
      M ^ 2 * (r₀ ^ 2 / ε ^ 2) * |Real.log (ε / M)| by field_simp [hε0.ne', hM_pos.ne'],
    show M ^ 2 * (1 + Real.log M / Real.log 2) * (r ^ 2 * |Real.log ε| / ε ^ 2) =
      M ^ 2 * (r ^ 2 / ε ^ 2) * ((1 + Real.log M / Real.log 2) * |Real.log ε|) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by nlinarith) (sq_nonneg ε)) (sq_nonneg M)) hlog_le (abs_nonneg _) (by positivity)

private structure CanonSphere where
  val : Sphere2

private lemma sphere_canonical_metricSpace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) :
    ∃ (m_S : MetricSpace CanonSphere) (M_diam : ℝ),
      (∀ a b : CanonSphere, @dist _ m_S.toDist a b = canonicalMetric P T a.val b.val) ∧
      @CompactSpace CanonSphere m_S.toUniformSpace.toTopologicalSpace ∧ 1 ≤ M_diam ∧
      (∀ a b : CanonSphere, @dist _ m_S.toDist a b ≤ M_diam / 2) ∧ (∃ D_sph : Set CanonSphere,
        D_sph.Countable ∧ @Dense CanonSphere m_S.toUniformSpace.toTopologicalSpace D_sph) := by
  let pm : PseudoMetricSpace CanonSphere :=
    { dist := fun a b ↦ canonicalMetric P T a.val b.val
      dist_self := fun a ↦ canonicalMetric_self P T a.val
      dist_comm := fun a b ↦ canonicalMetric_symm P T a.val b.val
      dist_triangle := fun a b c ↦ canonicalMetric_triangle hT a.val b.val c.val
      edist_dist := fun a b ↦
        (ENNReal.ofReal_eq_coe_nnreal (canonicalMetric_nonneg P T a.val b.val)).symm }
  obtain ⟨c, hc, hC_b⟩ := hC
  have hC1_pos : 0 < C 1 := by
    have h1 := (hC_b 1 le_rfl).1; simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact lt_of_lt_of_le (inv_pos.mpr (by linarith)) h1
  let w : ℕ → ℝ := fun ℓ ↦ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))
  let term : Sphere2 → Sphere2 → ℕ → ℝ := fun a b ℓ ↦ C (ℓ + 1) *
    ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
    (1 - (Polynomial.legendre (ℓ + 1)).eval (Real.cos (geodesicDist a b)))
  have hterm_nn (a b : Sphere2) (ℓ : ℕ) : 0 ≤ term a b ℓ := mul_nonneg
    (mul_nonneg (hT.spectrum_nonneg _) (by positivity))
    (Polynomial.one_sub_legendre_cos_nonneg (ℓ + 1) (geodesicDist a b))
  have hterm_le (a b : Sphere2) (ℓ : ℕ) : term a b ℓ ≤ 4 * w (ℓ + 1) := by
    have hP := (abs_le.mp (Polynomial.abs_legendre_eval_le_one (ℓ + 1)
      ⟨Real.neg_one_le_cos (geodesicDist a b), Real.cos_le_one _⟩)).1
    have hw_nn : 0 ≤ w (ℓ + 1) := mul_nonneg (hT.spectrum_nonneg _) (by positivity)
    rw [show term a b ℓ = 2 * w (ℓ + 1) *
      (1 - (Polynomial.legendre (ℓ + 1)).eval (Real.cos (geodesicDist a b))) by
        dsimp [term, w]; ring]
    nlinarith
  have hsumm_w1 : Summable (fun ℓ : ℕ ↦ 4 * w (ℓ + 1)) :=
    ((summable_nat_add_iff 1).mpr hT.spectrum_summable).mul_left 4
  have hsumm_term (a b : Sphere2) : Summable (term a b) :=
    Summable.of_nonneg_of_le (hterm_nn a b) (hterm_le a b) hsumm_w1
  let m_S : MetricSpace CanonSphere := @MetricSpace.ofT0PseudoMetricSpace CanonSphere pm
    ⟨fun {a b} hab ↦ by
      rw [@inseparable_iff CanonSphere pm] at hab; by_contra hne
      have hpos : 0 < geodesicDist a.val b.val := lt_of_le_of_ne (geodesicDist_nonneg _ _)
        fun h ↦ hne (by cases a; cases b; cases (geodesicDist_eq_zero.mp h.symm); rfl)
      have hcos : Real.cos (geodesicDist a.val b.val) < 1 :=
        Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (geodesicDist_le_pi _ _) hpos
      have hle := (hsumm_term a.val b.val).le_tsum 0 fun ℓ _ ↦ hterm_nn a.val b.val ℓ
      rw [← hT.canonicalMetric_sq_eq a.val b.val, show canonicalMetric P T a.val b.val = 0 from hab,
        zero_pow two_ne_zero] at hle
      have hterm0 : 0 < term a.val b.val 0 := by
        dsimp [term]
        simp only [Nat.cast_one, Polynomial.legendre_one, Polynomial.eval_X]
        exact mul_pos (mul_pos hC1_pos (by positivity)) (by linarith)
      linarith⟩
  let _ : MetricSpace CanonSphere := m_S; let φ : Sphere2 → CanonSphere := CanonSphere.mk
  have hφ_cont : Continuous φ := continuous_of_dist_eq_canonicalMetric hT ⟨c, hc, hC_b⟩ id
    continuous_id φ CanonSphere.val (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have : CompactSpace Sphere2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let σ2 : ℝ := ∑' ℓ : ℕ, w ℓ
  have hσ2_nn : 0 ≤ σ2 := tsum_nonneg fun ℓ ↦ mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity)
  let M_diam : ℝ := max 1 (8 * Real.sqrt σ2 + 4)
  have hdiam_S (a b : CanonSphere) : dist a b ≤ M_diam / 2 := by
    have hw0 : 0 ≤ w 0 := mul_nonneg (hT.spectrum_nonneg 0) (by positivity)
    have hsq_le : canonicalMetric P T a.val b.val ^ 2 ≤ 4 * σ2 := by
      rw [hT.canonicalMetric_sq_eq a.val b.val]
      calc ∑' ℓ : ℕ, term a.val b.val ℓ ≤ ∑' ℓ : ℕ, 4 * w (ℓ + 1) :=
            (hsumm_term a.val b.val).tsum_le_tsum (hterm_le a.val b.val) hsumm_w1
        _ = 4 * ∑' ℓ : ℕ, w (ℓ + 1) := tsum_mul_left
        _ ≤ 4 * (w 0 + ∑' ℓ : ℕ, w (ℓ + 1)) := by linarith
        _ = 4 * σ2 := by rw [← hT.spectrum_summable.tsum_eq_zero_add]
    have h4 : (2 * Real.sqrt σ2) ^ 2 = 4 * σ2 := by rw [mul_pow, Real.sq_sqrt hσ2_nn]; ring
    have hcanon : canonicalMetric P T a.val b.val ≤ 2 * Real.sqrt σ2 :=
      by nlinarith [canonicalMetric_nonneg P T a.val b.val, Real.sqrt_nonneg σ2]
    exact hcanon.trans (by linarith [le_max_right 1 (8 * Real.sqrt σ2 + 4), Real.sqrt_nonneg σ2])
  obtain ⟨D_std, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Sphere2
  refine ⟨m_S, M_diam, fun _ _ ↦ rfl, ⟨?_⟩, le_max_left _ _, hdiam_S,
    ⟨φ '' D_std, hD_count.image φ, ?_⟩⟩
  · rw [show (Set.univ : Set CanonSphere) = φ '' Set.univ by
      ext a; exact ⟨fun _ ↦ ⟨a.val, trivial, rfl⟩, fun _ ↦ trivial⟩]
    exact isCompact_univ.image hφ_cont
  · rw [dense_iff_inter_open]; rintro U hUo ⟨a, ha⟩
    obtain ⟨d, hd⟩ := dense_iff_inter_open.mp hD_dense (φ ⁻¹' U) (hUo.preimage hφ_cont) ⟨a.val, ha⟩
    exact ⟨φ d, hd.1, ⟨d, hd.2, rfl⟩⟩

/-- **Proposition 3.1(i)** (`\label{prop.weak.SD}`, `\eqref{eqn.small.ball.lower.bound}`):
if $T$ is an isotropic centered spherical Gaussian field satisfying the critical $\ell^{-4}$
power spectrum decay condition, then there exist $A_1 > 0$ and $\varepsilon_0 \in (0, 1/2)$ such
that for all $x \in \mathbb{S}^2$, $\varepsilon \in (0, \varepsilon_0)$, and $r > \varepsilon$,
$\mathbb{P}(M_r(x) < \varepsilon) \ge \exp(-A_1 \psi(r, \varepsilon))$. -/
theorem prop_weak_SD_part_i
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C) :
    ∃ A₁ > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ (x : Sphere2) {r ε : ℝ},
      ε ∈ Set.Ioo 0 ε₀ → ε < r →
      Real.exp (-A₁ * psi r ε) ≤ P.real {ω | ballSup T x r ω < ε} := by
  classical
  obtain ⟨k, hk_pos, hTal⟩ :=
    lemma_talagrand_smallBall.{0, _} (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 8)
  obtain ⟨r₀, ε₀, δ, C_cov, hr₀, hε₀, hC_cov, hδ, hcov⟩ :=
    exists_canonicalMetric_covering_bound hT hC
  have hsmall : ∀ (x : Sphere2) {r ε : ℝ}, r ∈ Set.Ioo 0 r₀ → ε ∈ Set.Ioo 0 ε₀ → ε < r →
      Real.exp (-(8 * k * max C_cov 2) * psi r ε) ≤ P.real {ω | ballSup T x r ω < ε} := by
    intro x r ε hr hε hεr
    obtain ⟨m, hdist, hcomp, ⟨D_raw, hD_count, hD_dense⟩, hdiam, hcov_b⟩ := hcov x hr
    let _ : MetricSpace (CanonicalMetricBall P T x r) := m
    set δ₁ : ℝ := max (δ r) (min r ε₀); have hδr := hδ r hr
    let Ψ₁ : ℝ → ℝ := fun u ↦ max C_cov 2 * psi r u
    have hΨ₁_cov (u : ℝ) (hu : u ∈ Set.Ioo 0 δ₁) : ((Metric.coveringNumber (Real.toNNReal u)
        (Set.univ : Set (CanonicalMetricBall P T x r))).toNat : ℝ) ≤ Ψ₁ u := by
      have hpsi_nn : 0 ≤ psi r u := by rw [psi_eq_mul]; positivity
      by_cases hu_lt : u < δ r
      · exact (hcov_b u ⟨hu.1, hu_lt⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpsi_nn)
      · push Not at hu_lt
        have hu_min : u < min r ε₀ := (lt_max_iff.mp hu.2).resolve_left (not_lt.mpr hu_lt)
        have hediam : Metric.ediam (Set.univ : Set (CanonicalMetricBall P T x r)) ≤
            (Real.toNNReal u : ℝ≥0∞) := Metric.ediam_le fun a _ b _ ↦ by
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal u hu.1.le]
          exact ENNReal.ofReal_le_ofReal ((hdiam a b).trans hu_lt)
        have hcov1 : (Metric.coveringNumber (Real.toNNReal u)
            (Set.univ : Set (CanonicalMetricBall P T x r))).toNat ≤ 1 :=
          ENat.toNat_le_of_le_natCast
            (by simpa using Metric.coveringNumber_le_one_of_ediam_le hediam)
        have hpsi_ge := half_lt_psi hu.1 (lt_of_lt_of_le hu_min (min_le_left _ _))
          (lt_of_lt_of_le hu_min ((min_le_right _ _).trans hε₀.2.le))
        exact (Nat.cast_le.mpr hcov1).trans (by
          simp only [Nat.cast_one]; dsimp [Ψ₁]
          linarith [mul_le_mul_of_nonneg_right (le_max_right C_cov 2) hpsi_nn])
    let ctr := CanonicalMetricBall.center P T x hr.1.le
    have : Nonempty (CanonicalMetricBall P T x r) := ⟨ctr⟩
    have htal_res := hTal (X := fun (y : CanonicalMetricBall P T x r) (ω : Ω) ↦ T y.val ω)
      (fun y ↦ hT.measurable y.val) (gaussian_reindex hT CanonicalMetricBall.val)
      (fun s t ↦ by rw [hdist s t, canonicalMetric_sq]) (lt_of_lt_of_le hδr.1 (le_max_left _ _))
      (fun s t ↦ (hdiam s t).trans (le_max_left _ _)) (hD_count.insert ctr) hΨ₁_cov
      (fun u hu ↦ psi_doubling_bounds (by positivity) r ⟨hu.1, lt_trans hu.2
        (max_lt (lt_of_le_of_lt hδr.2 hε₀.2) (lt_of_le_of_lt (min_le_right _ _) hε₀.2))⟩)
      (u := ε / 2) ⟨by linarith [hε.1],
        lt_of_lt_of_le (lt_min (by linarith [hε.1, hεr]) (by linarith [hε.2])) (le_max_right _ _)⟩
    have hΨ₁_le : Ψ₁ (ε / 2) ≤ 8 * max C_cov 2 * psi r ε := by
      simpa [Ψ₁, mul_assoc] using
        (psi_doubling_bounds (by positivity : 0 < max C_cov 2) r ⟨hε.1, lt_trans hε.2 hε₀.2⟩).2
    have hsubset : {ω | ∀ s ∈ insert ctr D_raw, ∀ t ∈ insert ctr D_raw,
        |T s.val ω - T t.val ω| ≤ ε / 2} ⊆ {ω | ballSup T x r ω < ε} := fun ω hω ↦ by
      have : CompactSpace (closedGeodesicBall x r) :=
        isCompact_iff_compactSpace.mp (isCompact_closedGeodesicBall x r)
      exact ballSup_lt_of_dense_bound hT (fun y : closedGeodesicBall x r ↦
          (⟨y.1, y.2⟩ : CanonicalMetricBall P T x r)) CanonicalMetricBall.val
        (continuous_of_dist_eq_canonicalMetric hT hC Subtype.val continuous_subtype_val _
          CanonicalMetricBall.val (fun _ ↦ rfl) hdist)
        (fun a ↦ ⟨⟨a.val, a.mem⟩, rfl⟩) continuous_subtype_val hr.1 hε.1
        (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) (Set.subset_insert ctr D_raw) hD_dense
        (fun d hd ↦ hω d hd ctr (Set.mem_insert ctr D_raw))
    exact (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hΨ₁_le hk_pos.le])).trans
      (htal_res.trans (measureReal_mono hsubset))
  have hlarge : ∃ A_large > 0, ∀ (x : Sphere2) {r ε : ℝ}, r₀ ≤ r → ε ∈ Set.Ioo 0 ε₀ →
      Real.exp (-A_large * psi r ε) ≤ P.real {ω | ballSup T x r ω < ε} := by
    obtain ⟨m_S, M_diam, hdist_S, hcomp_S, hM_ge1, hdiam_S, ⟨D_sph, hD_count, hD_dense⟩⟩ :=
      sphere_canonical_metricSpace hT hC
    let _ : MetricSpace CanonSphere := m_S; have hM_pos : 0 < M_diam := by linarith
    set r₁ : ℝ := r₀ / 2
    have hr₁_mem : r₁ ∈ Set.Ioo (0 : ℝ) r₀ := ⟨div_pos hr₀.1 zero_lt_two, half_lt_self hr₀.1⟩
    have : CompactSpace Sphere2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨F, hF_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set Sphere2)).elim_finite_subcover
      (fun y : Sphere2 ↦ geodesicBall y r₁) (fun y ↦ isOpen_geodesicBall y r₁)
      fun z _ ↦ Set.mem_iUnion.mpr ⟨z, by simp [hr₁_mem.1]⟩
    have hF_mem (z : Sphere2) : ∃ y ∈ F, z ∈ closedGeodesicBall y r₁ := by
      obtain ⟨y, hyF, hyz⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ z))
      exact ⟨y, hyF, mem_closedGeodesicBall.mpr (le_of_lt (mem_geodesicBall.mp hyz))⟩
    have hF_pos : 0 < (F.card : ℝ) := by
      obtain ⟨y, hyF, _⟩ := hF_mem (sphereAxisPoint 0 1 (by norm_num))
      exact_mod_cast Finset.card_pos.mpr ⟨y, hyF⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    set C_sph : ℝ := max ((F.card : ℝ) * C_cov) ((F.card : ℝ) / (4 * Real.log 2 * r₀ ^ 2))
    have hC_sph_pos : 0 < C_sph := lt_of_lt_of_le (mul_pos hF_pos hC_cov) (le_max_left _ _)
    let Ψ_sph : ℝ → ℝ := fun u ↦ C_sph * psi r₀ (u / M_diam)
    have hΨ_cov : ∀ u ∈ Set.Ioo 0 (M_diam / 2), ((Metric.coveringNumber (Real.toNNReal u)
        (Set.univ : Set CanonSphere)).toNat : ℝ) ≤ Ψ_sph u := fun u hu ↦ by
      have hv_mem : u / M_diam ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        ⟨div_pos hu.1 hM_pos, (div_lt_iff₀ hM_pos).mpr (by linarith [hu.2])⟩
      by_cases hu_lt : u < δ r₁
      · choose m_y hdist_y _ _ _ hcov_y using fun y : Sphere2 ↦ hcov y hr₁_mem
        let C_y : Sphere2 → Set CanonSphere := fun y ↦
          (fun a : CanonicalMetricBall P T y r₁ ↦ (⟨a.val⟩ : CanonSphere)) ''
            @Metric.minimalCover _ (m_y y).toPseudoEMetricSpace (Real.toNNReal u) Set.univ
        let N_y (y : Sphere2) := @Metric.coveringNumber (CanonicalMetricBall P T y r₁)
          (m_y y).toPseudoEMetricSpace (Real.toNNReal u) Set.univ
        have hne_top (y : Sphere2) : N_y y ≠ ⊤ :=
          let _ := m_y y; coveringNumber_ne_top_of_compact hu.1
        have hC_cov : Metric.IsCover (Real.toNNReal u) (Set.univ : Set CanonSphere)
            (⋃ y ∈ F, C_y y) := fun z _ ↦ by
          obtain ⟨y, hyF, hyz⟩ := hF_mem z.val; let _ := m_y y
          obtain ⟨c, hc_mem, hc_ed⟩ :=
            Metric.isCover_minimalCover (hne_top y) (Set.mem_univ ⟨z.val, hyz⟩)
          refine ⟨⟨c.val⟩, Set.mem_biUnion hyF ⟨c, hc_mem, rfl⟩, ?_⟩
          dsimp at hc_ed ⊢; rwa [edist_dist, hdist_S, ← hdist_y y ⟨z.val, hyz⟩ c, ← edist_dist]
        have h2 : (⋃ y ∈ F, C_y y).encard ≤ ∑ y ∈ F, N_y y :=
          (encard_biUnion_finset_le F C_y).trans (Finset.sum_le_sum fun y _ ↦ by
            let _ := m_y y
            exact (Set.encard_image_le _ _).trans_eq (Metric.encard_minimalCover (hne_top y)))
        have h3 : ∑ y ∈ F, N_y y = ((∑ y ∈ F, (N_y y).toNat : ℕ) : ℕ∞) := by
          push_cast; exact Finset.sum_congr rfl fun y _ ↦ (ENat.natCast_toNat (hne_top y)).symm
        have hreal_le : ((Metric.coveringNumber (Real.toNNReal u)
            (Set.univ : Set CanonSphere)).toNat : ℝ) ≤ (F.card : ℝ) * C_cov * psi r₁ u :=
          (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast (((Metric.IsCover.coveringNumber_le_encard
            (Set.subset_univ _) hC_cov).trans h2).trans_eq h3))).trans <| by
            push_cast; exact (Finset.sum_le_sum fun y _ ↦ hcov_y y u ⟨hu.1, hu_lt⟩).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
        exact hreal_le.trans (mul_le_mul (le_max_left _ _) (psi_le_psi_div hr₁_mem.1
          hr₁_mem.2.le hu.1 (lt_of_lt_of_le hu_lt ((hδ r₁ hr₁_mem).2.trans hε₀.2.le)) hM_ge1)
          (by rw [psi_eq_mul]; positivity) hC_sph_pos.le)
      · push Not at hu_lt
        have hF_cover : Metric.IsCover (Real.toNNReal u) (Set.univ : Set CanonSphere)
            ((fun y ↦ (⟨y⟩ : CanonSphere)) '' (F : Set Sphere2)) := fun z _ ↦ by
          obtain ⟨y, hyF, hyz⟩ := hF_mem z.val
          obtain ⟨_, hdist_y, _, _, hdiam_y, _⟩ := hcov y hr₁_mem
          refine ⟨⟨y⟩, ⟨y, Finset.mem_coe.mpr hyF, rfl⟩, ?_⟩
          dsimp; rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal u hu.1.le]
          have hd := hdiam_y ⟨z.val, hyz⟩ (CanonicalMetricBall.center P T y hr₁_mem.1.le)
          rw [hdist_y] at hd
          exact ENNReal.ofReal_le_ofReal (by simpa [hdist_S] using hd.trans hu_lt)
        have hcov_F : (Metric.coveringNumber (Real.toNNReal u)
            (Set.univ : Set CanonSphere)).toNat ≤ F.card := ENat.toNat_le_of_le_natCast (by
          simpa using (Metric.IsCover.coveringNumber_le_encard (Set.subset_univ _) hF_cover).trans
            (Set.encard_image_le _ _))
        have hne : 4 * Real.log 2 * r₀ ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero four_ne_zero hlog2_pos.ne') (pow_ne_zero 2 hr₀.1.ne')
        exact (by exact_mod_cast hcov_F : _ ≤ (F.card : ℝ)).trans <|
          (div_mul_cancel₀ (F.card : ℝ) hne).symm.trans_le <|
            mul_le_mul (le_max_right _ _) (four_log2_mul_sq_le_psi hv_mem.1 hv_mem.2)
              (mul_nonneg (mul_nonneg (by norm_num) hlog2_pos.le) (sq_nonneg r₀)) hC_sph_pos.le
    set A_large : ℝ := 8 * k * C_sph * M_diam ^ 2 * (1 + Real.log M_diam / Real.log 2)
    have hlog_div : 0 ≤ Real.log M_diam / Real.log 2 :=
      div_nonneg (Real.log_nonneg hM_ge1) hlog2_pos.le
    have hA_pos : 0 < A_large := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hk_pos)
      hC_sph_pos) (sq_pos_of_pos hM_pos)) (by linarith)
    refine ⟨A_large, hA_pos, fun x {r ε} hrr₀ hε ↦ ?_⟩
    have : Nonempty CanonSphere := ⟨⟨x⟩⟩
    have hTal_res := hTal (X := fun (y : CanonSphere) (ω : Ω) ↦ T y.val ω)
      (fun y ↦ hT.measurable y.val) (gaussian_reindex hT CanonSphere.val)
      (fun s t ↦ by rw [hdist_S s t, canonicalMetric_sq]) (by positivity) hdiam_S
      (hD_count.insert ⟨x⟩) hΨ_cov (fun u hu ↦ by
        simpa [Ψ_sph, div_div, mul_comm M_diam 2] using psi_doubling_bounds hC_sph_pos r₀
          ⟨div_pos hu.1 hM_pos, (div_lt_iff₀ hM_pos).mpr (by linarith [hu.2])⟩)
      (u := ε / 2) ⟨by linarith [hε.1], by linarith [hε.2, hε₀.2, hM_ge1]⟩
    have hΨ_eps : Ψ_sph (ε / 2) ≤ 8 * Ψ_sph ε := by
      simpa [Ψ_sph, div_div, mul_comm M_diam 2] using (psi_doubling_bounds hC_sph_pos r₀
        ⟨div_pos hε.1 hM_pos, (div_lt_iff₀ hM_pos).mpr (by linarith [hε.2, hε₀.2, hM_ge1])⟩).2
    have hpsi_cmp := psi_div_le_mul_psi hr₀.1 hrr₀ hε.1 (hε.2.trans hε₀.2) hM_ge1
    have hexp_le : Real.exp (-A_large * psi r ε) ≤ Real.exp (-k * Ψ_sph (ε / 2)) :=
      Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_left hΨ_eps hk_pos.le
        have h2 : k * (8 * (C_sph * psi r₀ (ε / M_diam))) ≤ A_large * psi r ε :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            hpsi_cmp hC_sph_pos.le) (by norm_num)) hk_pos.le).trans_eq (by dsimp [A_large]; ring)
        linarith)
    have hsubset : {ω | ∀ s ∈ insert (⟨x⟩ : CanonSphere) D_sph,
        ∀ t ∈ insert (⟨x⟩ : CanonSphere) D_sph, |T s.val ω - T t.val ω| ≤ ε / 2} ⊆
        {ω | ballSup T x r ω < ε} := fun ω hω ↦
      ballSup_lt_of_dense_bound hT CanonSphere.mk CanonSphere.val
        (continuous_of_dist_eq_canonicalMetric hT hC id continuous_id CanonSphere.mk CanonSphere.val
          (fun _ ↦ rfl) hdist_S)
        (fun a ↦ ⟨a.val, rfl⟩) continuous_id (lt_of_lt_of_le hr₀.1 hrr₀) hε.1
        (fun y _ ↦ ⟨y, rfl⟩) (Set.subset_insert ⟨x⟩ D_sph) hD_dense
        (fun d hd ↦ hω d hd ⟨x⟩ (Set.mem_insert ⟨x⟩ D_sph))
    exact hexp_le.trans (hTal_res.trans (measureReal_mono hsubset))
  obtain ⟨A_large, _, hlarge⟩ := hlarge
  refine ⟨max (8 * k * max C_cov 2) A_large, by positivity, ε₀, hε₀, fun x r ε hε hεr ↦ ?_⟩
  have hpsi_nn : 0 ≤ psi r ε := by rw [psi_eq_mul]; positivity
  by_cases hr_lt : r < r₀
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _))
      hpsi_nn)).trans (hsmall x ⟨hε.1.trans hεr, hr_lt⟩ hε hεr)
  · push Not at hr_lt
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _))
      hpsi_nn)).trans (hlarge x hr_lt hε)

/-! ### Part B: Disproof of Assumption 2.2 -/

private lemma measurable_comap_pi_eval {Ω : Type*} {n : ℕ} (f : Fin n → Ω → ℝ) (k : Fin n) :
    @Measurable Ω ℝ (MeasurableSpace.comap (fun ω i ↦ f i ω) inferInstance) _ (f k) :=
  let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω i ↦ f i ω) inferInstance
  (@continuous_apply (Fin n) (fun _ ↦ ℝ) _ k).measurable.comp (measurable_iff_comap_le.mpr le_rfl)

private lemma condVar_le_integral_sub_sq
    {Ω : Type*} {m₀ m : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY_sm : StronglyMeasurable[m] Y) (hY : MemLp Y 2 P) :
    ∫ ω, ProbabilityTheory.condVar m X P ω ∂P ≤ ∫ ω, (X ω - Y ω) ^ 2 ∂P := by
  have : SigmaFinite (P.trim hm) :=
    (@MeasureTheory.isFiniteMeasure_trim Ω m m₀ P hm inferInstance).toSigmaFinite
  have hcL2 : MemLp (P[X | m]) 2 P := hX.condExp one_le_two
  have hsq : Integrable (fun ω ↦ (X ω - (P[X | m]) ω) ^ 2) P := (hX.sub hcL2).integrable_sq
  have hset := ProbabilityTheory.setIntegral_condVar (s := Set.univ) hsq MeasurableSet.univ
  simp only [Measure.restrict_univ] at hset; rw [hset]
  let Z : Ω → ℝ := P[X | m] - Y; have hZL2 : MemLp Z 2 P := hcL2.sub hY
  have hXZ : Integrable (fun ω ↦ X ω * Z ω) P := hX.integrable_mul hZL2
  have hcZ : Integrable (fun ω ↦ (P[X | m]) ω * Z ω) P := hcL2.integrable_mul hZL2
  have hpull : P[(fun ω ↦ X ω * Z ω) | m] =ᵐ[P] fun ω ↦ (P[X | m]) ω * Z ω :=
    MeasureTheory.condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_condExp.sub hY_sm) hXZ (hX.integrable one_le_two)
  have horth : ∫ ω, (X ω - (P[X | m]) ω) * Z ω ∂P = 0 := by
    rw [show (fun ω ↦ (X ω - (P[X | m]) ω) * Z ω) = fun ω ↦ X ω * Z ω - (P[X | m]) ω * Z ω
          from funext fun _ ↦ by ring,
      integral_sub hXZ hcZ, ← MeasureTheory.integral_condExp hm, integral_congr_ae hpull, sub_self]
  have hmid : Integrable (fun ω ↦ 2 * ((X ω - (P[X | m]) ω) * Z ω)) P :=
    ((hXZ.sub hcZ).congr (.of_forall fun _ ↦ by dsimp; ring)).const_mul 2
  have h12 : Integrable
      (fun ω ↦ (X ω - (P[X | m]) ω) ^ 2 + 2 * ((X ω - (P[X | m]) ω) * Z ω)) P := hsq.add hmid
  rw [show (fun ω ↦ (X ω - Y ω) ^ 2) = fun ω ↦
      ((X ω - (P[X | m]) ω) ^ 2 + 2 * ((X ω - (P[X | m]) ω) * Z ω)) + Z ω ^ 2
        from funext fun _ ↦ by dsimp [Z]; ring,
    integral_add h12 hZL2.integrable_sq, integral_add hsq hmid, integral_const_mul, horth,
    mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma deriv_legendrePoly_eval_one (ℓ : ℕ) :
    deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  have hode := Polynomial.legendre_eval_ode ℓ 1
  simp only [one_pow, sub_self, zero_mul, mul_one, zero_sub, Polynomial.legendre_eval_one] at hode
  linarith

private lemma abs_one_sub_legendrePoly_sub_linear_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    |1 - (Polynomial.legendre ℓ).eval t - ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - t)| ≤
      (ℓ : ℝ) ^ 4 * (1 - t) ^ 2 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt; · rw [Polynomial.legendre_eval_one]; simp
  have hd_leg : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (Polynomial.legendre ℓ).eval u)
      (deriv (fun u : ℝ ↦ (Polynomial.legendre ℓ).eval u) s) s := fun s ↦ by
    rw [Polynomial.deriv_legendre_eval_eq]
    exact (Polynomial.legendre ℓ).hasDerivAt s
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)
    (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) hlt
    (Polynomial.legendre ℓ).differentiable.continuous.continuousOn
    (fun s _ ↦ hd_leg s)
  have hfn_d : deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) =
      fun s : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval s :=
    funext (Polynomial.deriv_legendre_eval_eq ℓ)
  have hdiff_d : Differentiable ℝ (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) := by
    rw [hfn_d]
    exact (Polynomial.derivative (Polynomial.legendre ℓ)).differentiable
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope
    (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s))
    (deriv (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s))) hξ.2
    hdiff_d.continuous.continuousOn
    (fun s _ ↦ (hdiff_d s).hasDerivAt)
  have hd2 :=
    Polynomial.abs_secondDeriv_legendre_eval_le (ℓ := ℓ) ⟨by linarith [ht.1, hξ.1, hη.1], hη.2.le⟩
  rw [Polynomial.legendre_eval_one] at hslope1
  have h1 := (div_eq_iff (by linarith)).mp hslope1.symm
  have h2 := (div_eq_iff (by linarith [hξ.2])).mp hslope2.symm
  rw [show 1 - (Polynomial.legendre ℓ).eval t - ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - t) =
      -(deriv (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) η * (1 - ξ) * (1 - t)) by
      rw [← deriv_legendrePoly_eval_one ℓ]; linear_combination h1 - (1 - t) * h2,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith [hξ.2] : 0 ≤ 1 - ξ),
    abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  nlinarith [mul_le_mul hd2 (by linarith [hξ.1] : 1 - ξ ≤ 1 - t) (by linarith [hξ.2])
    (by positivity), (by linarith : 0 ≤ 1 - t)]

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  nlinarith [Real.abs_sin_le_abs (x := θ / 2), sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2),
    abs_nonneg (Real.sin (θ / 2))]

private lemma Q_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (δ : ℝ) :
    let Q := 3 / 2 - 2 * (Polynomial.legendre ℓ).eval (Real.cos δ) +
      (1 / 2) * (Polynomial.legendre ℓ).eval (Real.cos (2 * δ))
    |Q| ≤ 3 * (ℓ : ℝ) ^ 4 * δ ^ 4 ∧ |Q| ≤ 4 := by
  intro Q
  have hc1 : Real.cos δ ∈ Set.Icc (-1) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hc2 : Real.cos (2 * δ) ∈ Set.Icc (-1) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  refine ⟨?_, ?_⟩
  · let r1 := (1 - (Polynomial.legendre ℓ).eval (Real.cos δ)) -
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - Real.cos δ)
    let r2 := (1 - (Polynomial.legendre ℓ).eval (Real.cos (2 * δ))) -
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - Real.cos (2 * δ))
    have hQ_eq : Q = ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - Real.cos δ) ^ 2 +
        (2 * r1 + -(1 / 2) * r2) := by
      have : 2 * (1 - Real.cos δ) - (1 / 2) * (1 - Real.cos (2 * δ)) = (1 - Real.cos δ) ^ 2 := by
        rw [Real.cos_two_mul]; ring
      rw [← this]; dsimp [Q, r1, r2]; ring
    have hc1_le : (1 - Real.cos δ) ^ 2 ≤ δ ^ 4 / 4 := by
      nlinarith [one_sub_cos_le_half_sq δ, sub_nonneg.mpr (Real.cos_le_one δ)]
    have hc2_le : (1 - Real.cos (2 * δ)) ^ 2 ≤ 4 * δ ^ 4 := by
      nlinarith [one_sub_cos_le_half_sq (2 * δ), sub_nonneg.mpr (Real.cos_le_one (2 * δ))]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hℓ_sq : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    have hℓ4 : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 4 := by nlinarith [sq_nonneg (ℓ : ℝ)]
    have hr1 : |r1| ≤ (ℓ : ℝ) ^ 4 * (δ ^ 4 / 4) :=
      (abs_one_sub_legendrePoly_sub_linear_le hc1).trans
        (mul_le_mul_of_nonneg_left hc1_le (by positivity))
    have hr2 : |r2| ≤ (ℓ : ℝ) ^ 4 * (4 * δ ^ 4) :=
      (abs_one_sub_legendrePoly_sub_linear_le hc2).trans
        (mul_le_mul_of_nonneg_left hc2_le (by positivity))
    have htri := (hQ_eq ▸ abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (by positivity)])
      ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos zero_lt_two])
        (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]))))
    nlinarith [mul_le_mul (hℓ_sq.trans hℓ4) hc1_le (sq_nonneg _) (by positivity),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) 4, pow_nonneg (sq_nonneg δ) 2]
  · have h1 := abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hc1)
    have h2 := abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hc2)
    exact abs_le.mpr ⟨by dsimp [Q]; linarith, by dsimp [Q]; linarith⟩

private lemma summable_succ_rpow_neg_three :
    Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ)) :=
  (summable_nat_add_iff 1).mpr (((Real.summable_nat_rpow_inv (p := 3)).mpr (by norm_num)).congr
    fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) 3).symm)

private lemma tsum_tail_rpow_neg_three_le {N : ℕ} (hN : 3 ≤ N) :
    (∑' m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) ≤ (N : ℝ) ^ (-2 : ℝ) := by
  let f : ℕ → ℝ := fun m ↦ ((N + m : ℕ) : ℝ) ^ (-2 : ℝ) - ((N + 1 + m : ℕ) : ℝ) ^ (-2 : ℝ)
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ sub_nonneg.mpr <|
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : N + m ≤ N + 1 + m))
      (by norm_num)
  have htend : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, f m) atTop (𝓝 ((N : ℝ) ^ (-2 : ℝ))) := by
    simp_rw [fun M ↦ show ∑ m ∈ Finset.range M, f m = (N : ℝ) ^ (-2 : ℝ) - ((N + M : ℕ) : ℝ) ^
      (-2 : ℝ) by simpa [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Finset.sum_range_sub' (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) ^ (-2 : ℝ)) M]
    have h1 : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (N : ℝ)
        tendsto_natCast_atTop_atTop)).congr fun M ↦ by simp [Nat.cast_add]
    simpa [Real.rpow_neg (Nat.cast_nonneg _), inv_pow] using tendsto_const_nhds.sub (h1.pow 2)
  have hsum_f := (hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mpr htend
  have hle_pt (m : ℕ) : ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ) ≤ f m := by
    set a : ℝ := ((N + m : ℕ) : ℝ); set b : ℝ := ((N + 1 + m : ℕ) : ℝ)
    have ha3 : (3 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (by omega : 3 ≤ N + m)
    have hb_eq : b = a + 1 := by simp only [a, b]; push_cast; ring
    have hnum_pos : 0 < (a + 1) ^ 2 - a ^ 2 := by nlinarith
    simp only [f]; rw [show b ^ (-3 : ℝ) = (b ^ 3)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num,
      show a ^ (-2 : ℝ) = (a ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num,
      show b ^ (-2 : ℝ) = (b ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num, hb_eq,
      inv_sub_inv (by positivity) (by positivity),
      inv_le_comm₀ (by positivity) (div_pos hnum_pos (by positivity)), inv_div,
      div_le_iff₀ hnum_pos]
    nlinarith [sq_nonneg a]
  exact (((((summable_nat_add_iff N).mpr summable_succ_rpow_neg_three).congr
    fun m ↦ by congr 2; omega).tsum_le_tsum hle_pt hsum_f.summable).trans_eq hsum_f.tsum_eq)

private lemma integral_sub_midpoint_sq_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (δ : ℝ) (hsin_cos : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1) :
    let x₀ := sphereAxisPoint 0 1 (by norm_num)
    let x₁ := sphereAxisPoint (Real.sin δ) (Real.cos δ) hsin_cos
    let x₂ := sphereAxisPoint (-Real.sin δ) (Real.cos δ) (by simp [hsin_cos])
    ∫ ω, (T x₀ ω - (1 / 2 : ℝ) * (T x₁ ω + T x₂ ω)) ^ 2 ∂P =
      ∑' ℓ : ℕ, C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) *
        (3 / 2 - 2 * (Polynomial.legendre (ℓ + 1)).eval (Real.cos δ) +
          (1 / 2) * (Polynomial.legendre (ℓ + 1)).eval (Real.cos (2 * δ))) := by
  intro x₀ x₁ x₂
  have mi (a b : Sphere2) : Integrable (fun ω ↦ T a ω * T b ω) P :=
    (hT.memLp_two a).integrable_mul (hT.memLp_two b)
  have is12 : Integrable (fun ω ↦ T x₁ ω * T x₁ ω + T x₂ ω * T x₂ ω) P := (mi x₁ x₁).add (mi x₂ x₂)
  have is212 : Integrable (fun ω ↦ 2 * (T x₁ ω * T x₂ ω)) P := (mi x₁ x₂).const_mul 2
  have is_mid : Integrable
      (fun ω ↦ T x₁ ω * T x₁ ω + T x₂ ω * T x₂ ω + 2 * (T x₁ ω * T x₂ ω)) P := is12.add is212
  have is_rhs : Integrable (fun ω ↦ (1 / 4 : ℝ) *
      (T x₁ ω * T x₁ ω + T x₂ ω * T x₂ ω + 2 * (T x₁ ω * T x₂ ω))) P := is_mid.const_mul _
  have is_lhs : Integrable (fun ω ↦ T x₀ ω * T x₀ ω + (1 / 4 : ℝ) *
      (T x₁ ω * T x₁ ω + T x₂ ω * T x₂ ω + 2 * (T x₁ ω * T x₂ ω))) P := (mi x₀ x₀).add is_rhs
  have is_012 : Integrable (fun ω ↦ T x₀ ω * T x₁ ω + T x₀ ω * T x₂ ω) P :=
    (mi x₀ x₁).add (mi x₀ x₂)
  have hexp : ∫ ω, (T x₀ ω - (1 / 2 : ℝ) * (T x₁ ω + T x₂ ω)) ^ 2 ∂P =
      (∫ ω, T x₀ ω * T x₀ ω ∂P) + (1 / 4 : ℝ) * ((∫ ω, T x₁ ω * T x₁ ω ∂P) +
        (∫ ω, T x₂ ω * T x₂ ω ∂P) + 2 * (∫ ω, T x₁ ω * T x₂ ω ∂P)) -
        ((∫ ω, T x₀ ω * T x₁ ω ∂P) + (∫ ω, T x₀ ω * T x₂ ω ∂P)) := by
    rw [show (fun ω ↦ (T x₀ ω - (1 / 2 : ℝ) * (T x₁ ω + T x₂ ω)) ^ 2) = fun ω ↦
        (T x₀ ω * T x₀ ω + (1 / 4 : ℝ) * (T x₁ ω * T x₁ ω + T x₂ ω * T x₂ ω +
          2 * (T x₁ ω * T x₂ ω))) - (T x₀ ω * T x₁ ω + T x₀ ω * T x₂ ω) from funext fun ω ↦ by ring,
      integral_sub is_lhs is_012, integral_add (mi x₀ x₀) is_rhs, integral_const_mul,
      integral_add is12 is212, integral_add (mi x₁ x₁) (mi x₂ x₂), integral_const_mul,
      integral_add (mi x₀ x₁) (mi x₀ x₂)]
  let w : ℕ → ℝ := fun ℓ ↦ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))
  have hsumm_P (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      Summable (fun ℓ : ℕ ↦ w ℓ * (Polynomial.legendre ℓ).eval t) :=
    Summable.of_norm_bounded hT.spectrum_summable fun ℓ ↦ by
      have hw0 : 0 ≤ w ℓ := mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
      exact mul_le_of_le_one_right hw0 (Polynomial.abs_legendre_eval_le_one ℓ ht)
  rw [hexp, hT.covariance_eq x₀ x₀, hT.covariance_eq x₁ x₁, hT.covariance_eq x₂ x₂,
    hT.covariance_eq x₁ x₂, hT.covariance_eq x₀ x₁, hT.covariance_eq x₀ x₂,
    show @inner ℝ _ _ x₀.1 x₀.1 = 1 by rw [inner_sphereAxisPoint]; ring,
    show @inner ℝ _ _ x₁.1 x₁.1 = 1 by rw [inner_sphereAxisPoint]; linarith,
    show @inner ℝ _ _ x₂.1 x₂.1 = 1 by rw [inner_sphereAxisPoint]; linarith,
    show @inner ℝ _ _ x₁.1 x₂.1 = Real.cos (2 * δ) by
      rw [inner_sphereAxisPoint, Real.cos_two_mul]; linarith,
    show @inner ℝ _ _ x₀.1 x₁.1 = Real.cos δ by rw [inner_sphereAxisPoint]; ring,
    show @inner ℝ _ _ x₀.1 x₂.1 = Real.cos δ by rw [inner_sphereAxisPoint]; ring]
  simp only [Polynomial.legendre_eval_one, mul_one]
  have hs1 := hT.spectrum_summable.hasSum
  have hc1 := (hsumm_P (Real.cos δ) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).hasSum
  have hc2 := (hsumm_P (Real.cos (2 * δ)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).hasSum
  have hsum_all :=
    (hs1.add (((hs1.add hs1).add (hc2.mul_left 2)).mul_left (1 / 4))).sub (hc1.add hc1)
  let full : ℕ → ℝ := fun ℓ ↦ w ℓ * (3 / 2 - 2 * (Polynomial.legendre ℓ).eval (Real.cos δ) +
    (1 / 2) * (Polynomial.legendre ℓ).eval (Real.cos (2 * δ)))
  rw [show (fun ℓ : ℕ ↦ (w ℓ + (1 / 4 : ℝ) *
      (w ℓ + w ℓ + 2 * (w ℓ * (Polynomial.legendre ℓ).eval (Real.cos (2 * δ))))) -
      (w ℓ * (Polynomial.legendre ℓ).eval (Real.cos δ) +
        w ℓ * (Polynomial.legendre ℓ).eval (Real.cos δ))) =
      full from funext fun ℓ ↦ by dsimp [full]; ring] at hsum_all
  rw [← hsum_all.tsum_eq, hsum_all.summable.tsum_eq_zero_add,
    show full 0 = 0 by simp [full]; norm_num, zero_add]

/-- Failure of critical strong local nondeterminism (`\eqref{eqn.bound.variance.1}`) whenever
the angular power spectrum satisfies $C_\ell \le c \ell^{-4}$ for all $\ell \ge 1$. -/
theorem not_hasCriticalStrongLocalNondeterminism_of_spectrum_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (hC_ub : ∃ c ≥ (1 : ℝ), ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ)) :
    ¬ HasCriticalStrongLocalNondeterminism P T := by
  intro ⟨c₂, hc₂, ε₀, hε₀, hSLND⟩; obtain ⟨c, hc1, hC_le⟩ := hC_ub
  have hc_pos : 0 < c := by linarith
  set δ : ℝ := min (ε₀ / 3) (min (1 / 5) (Real.exp (-(20 * c / c₂ + 1))))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (Real.exp_pos _))
  have hδ_q : δ < 1 / 4 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hsc : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  let x₀ := sphereAxisPoint 0 1 (by norm_num)
  let x₁ := sphereAxisPoint (Real.sin δ) (Real.cos δ) hsc
  let x₂ := sphereAxisPoint (-Real.sin δ) (Real.cos δ) (by simp [hsc])
  let x : Fin 2 → Sphere2 := ![x₁, x₂]
  have hd (s : ℝ) (hs : s ^ 2 + Real.cos δ ^ 2 = 1) :
      geodesicDist x₀ (sphereAxisPoint s (Real.cos δ) hs) = δ := by
    rw [geodesicDist_def, inner_sphereAxisPoint, zero_mul, zero_add, one_mul]
    exact Real.arccos_cos hδ_pos.le (by linarith [Real.two_le_pi])
  have hd1 : geodesicDist x₀ x₁ = δ := hd _ hsc
  have hd2 : geodesicDist x₀ x₂ = δ := hd _ _
  have hinf_d :
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ geodesicDist x₀ (x k)) = δ :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq hd1)
      (Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> [exact hd1.ge; exact hd2.ge])
  have hinf_rho : Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin 2 ↦ rho (geodesicDist x₀ (x k)) ^ 2) = rho δ ^ 2 :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by simp [x, hd1]))
      (Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> simp [x, hd1, hd2])
  have hae := hSLND 2 (by omega) x₀ x
    (by rw [hinf_d]; exact (min_le_left _ _).trans (by linarith))
  simp only [hinf_rho] at hae
  have hvar_lb : c₂ * rho δ ^ 2 ≤ ∫ ω, ProbabilityTheory.condVar
      (MeasurableSpace.comap (fun ω' (k : Fin 2) ↦ T (x k) ω') inferInstance) (T x₀) P ω ∂P := by
    simpa using integral_mono_ae (integrable_const _) ProbabilityTheory.integrable_condVar hae
  have hY_sm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω' (k : Fin 2) ↦ T (x k) ω') inferInstance]
      (fun ω ↦ (1 / 2 : ℝ) * (T x₁ ω + T x₂ ω)) :=
    ((measurable_comap_pi_eval (fun k ω ↦ T (x k) ω) 0).add
      (measurable_comap_pi_eval (fun k ω ↦ T (x k) ω) 1) |>.const_mul _).stronglyMeasurable
  have hvar_ub := (condVar_le_integral_sub_sq (Measurable.comap_le (measurable_pi_iff.mpr
      fun k : Fin 2 ↦ hT.measurable (x k))) (hT.memLp_two x₀) hY_sm
    (((hT.memLp_two x₁).add (hT.memLp_two x₂)).const_mul _)).trans_eq
    (integral_sub_midpoint_sq_eq hT δ hsc)
  let Q : ℕ → ℝ := fun ℓ ↦ 3 / 2 - 2 * (Polynomial.legendre ℓ).eval (Real.cos δ) +
    (1 / 2) * (Polynomial.legendre ℓ).eval (Real.cos (2 * δ))
  let term : ℕ → ℝ :=
    fun ℓ ↦ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) * Q (ℓ + 1)
  have hw_le (ℓ : ℕ) : C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) ≤
      c * ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
    set k : ℝ := ((ℓ + 1 : ℕ) : ℝ)
    have hfac : (2 * k + 1) / (4 * Real.pi) ≤ k := by
      have hk1 : (1 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le ℓ)
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
    calc C (ℓ + 1) * ((2 * k + 1) / (4 * Real.pi)) ≤ (c * k ^ (-4 : ℝ)) * k :=
          mul_le_mul (hC_le (ℓ + 1) (by omega)) hfac (by positivity) (by positivity)
      _ = c * (k ^ (-4 : ℝ) * k ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = c * k ^ (-3 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
  have hterm_norm (ℓ : ℕ) : ‖term ℓ‖ ≤ 4 * c * ((ℓ + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
    have hw0 : 0 ≤ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) :=
      mul_nonneg (hT.spectrum_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]; dsimp [term]; rw [abs_mul, abs_of_nonneg hw0]
    exact (mul_le_mul (hw_le ℓ) (Q_bounds (by omega : 1 ≤ ℓ + 1) δ).2 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hsumm_term : Summable term :=
    Summable.of_norm_bounded (summable_succ_rpow_neg_three.const_smul (4 * c)) hterm_norm
  set N : ℕ := ⌊δ⁻¹⌋₊
  have hN_le : (N : ℝ) ≤ δ⁻¹ := Nat.floor_le (inv_nonneg.mpr hδ_pos.le)
  have hlt_N1 : δ⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one δ⁻¹
  have hN_ge4 : 4 ≤ N := Nat.le_floor ((by norm_num : (4 : ℝ) ≤ (1 / 4)⁻¹).trans
    ((inv_le_inv₀ (by norm_num) hδ_pos).mpr hδ_q.le))
  have hhead_le : ∑ ℓ ∈ Finset.range N, term ℓ ≤ 3 * c * δ ^ 2 := by
    have hterm_h : ∀ ℓ ∈ Finset.range N, term ℓ ≤ 3 * c * (N : ℝ) * δ ^ 4 := fun ℓ hℓ ↦ by
      have hw0 : 0 ≤ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi)) :=
        mul_nonneg (hT.spectrum_nonneg _) (by positivity)
      set k : ℝ := ((ℓ + 1 : ℕ) : ℝ)
      have hk_le : k ≤ (N : ℝ) := by
        dsimp [k]; exact_mod_cast (by have := Finset.mem_range.mp hℓ; omega : ℓ + 1 ≤ N)
      have hpow : k ^ (-3 : ℝ) * k ^ 4 = k := by
        rw [show k ^ (4 : ℕ) = k ^ (4 : ℝ) by norm_cast, ← Real.rpow_add (by positivity)]
        norm_num
      calc term ℓ ≤ |term ℓ| := le_abs_self _
        _ = C (ℓ + 1) * ((2 * k + 1) / (4 * Real.pi)) * |Q (ℓ + 1)| := by
            dsimp [term]; rw [abs_mul, abs_of_nonneg hw0]
        _ ≤ (c * k ^ (-3 : ℝ)) * (3 * k ^ 4 * δ ^ 4) := mul_le_mul (hw_le ℓ)
            (Q_bounds (by omega : 1 ≤ ℓ + 1) δ).1 (abs_nonneg _) (by positivity)
        _ = 3 * c * (k ^ (-3 : ℝ) * k ^ 4) * δ ^ 4 := by ring
        _ ≤ 3 * c * (N : ℝ) * δ ^ 4 := by rw [hpow]; gcongr
    have hNδ : (N : ℝ) * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hN_le hδ_pos.le).trans_eq (inv_mul_cancel₀ hδ_pos.ne')
    have hsq : ((N : ℝ) * δ) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hδ_pos.le]
    calc ∑ ℓ ∈ Finset.range N, term ℓ ≤ ∑ _ ∈ Finset.range N, 3 * c * (N : ℝ) * δ ^ 4 :=
          Finset.sum_le_sum hterm_h
      _ = 3 * c * ((N : ℝ) * δ) ^ 2 * δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 3 * c * 1 * δ ^ 2 := by gcongr
      _ = 3 * c * δ ^ 2 := by ring
  have htail_le : ∑' m : ℕ, term (m + N) ≤ 16 * c * δ ^ 2 := by
    have hrhs_s : Summable (fun m : ℕ ↦ 4 * c * ((N + 1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) :=
      ((summable_nat_add_iff N).mpr summable_succ_rpow_neg_three).const_smul (4 * c) |>.congr
        fun m ↦ by simp only [smul_eq_mul]; rw [show m + N + 1 = N + 1 + m by omega]
    have h1 := ((summable_nat_add_iff N).mpr hsumm_term).tsum_le_tsum (fun m ↦ by
      have h := (le_abs_self (term (m + N))).trans (hterm_norm (m + N))
      simpa [show m + N + 1 = N + 1 + m by omega] using h) hrhs_s
    rw [tsum_mul_left] at h1
    have hN1 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
    have hN_inv : (N : ℝ)⁻¹ ≤ 2 * δ :=
      inv_le_of_inv_le₀ (by positivity) (by linarith [show (2 * δ)⁻¹ = δ⁻¹ / 2 by ring])
    have hN_rpow : (N : ℝ) ^ (-2 : ℝ) ≤ 4 * δ ^ 2 := by
      rw [Real.rpow_neg (Nat.cast_nonneg N), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← inv_pow]
      nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
    nlinarith [mul_le_mul_of_nonneg_left ((tsum_tail_rpow_neg_three_le (by omega)).trans hN_rpow)
      (by positivity : 0 ≤ 4 * c)]
  have hsum_ub : ∑' ℓ : ℕ, term ℓ ≤ 19 * c * δ ^ 2 := by
    rw [← hsumm_term.sum_add_tsum_nat_add N]; linarith
  have hlog_δ : 20 * c / c₂ + 1 ≤ |Real.log δ| := by
    have h1 := Real.log_le_log hδ_pos ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.log_exp] at h1; rw [abs_of_neg (Real.log_neg hδ_pos (by linarith))]; linarith
  have hcontra : (20 * c + c₂) * δ ^ 2 ≤ c₂ * rho δ ^ 2 := by
    rw [rho_of_pos hδ_pos, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_left hlog_δ (mul_nonneg hc₂.le (sq_nonneg δ))
    have heq : c₂ * δ ^ 2 * (20 * c / c₂ + 1) = (20 * c + c₂) * δ ^ 2 := by field_simp [hc₂.ne']
    nlinarith
  nlinarith [hvar_lb.trans (hvar_ub.trans hsum_ub), sq_pos_of_pos hδ_pos]

/-- Failure of critical strong local nondeterminism (`\eqref{eqn.bound.variance.1}`) for any
isotropic spherical Gaussian field satisfying the critical $\ell^{-4}$ power spectrum condition. -/
theorem not_hasCriticalStrongLocalNondeterminism
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C) :
    ¬ HasCriticalStrongLocalNondeterminism P T := by
  obtain ⟨c, hc, hC_b⟩ := hC
  exact not_hasCriticalStrongLocalNondeterminism_of_spectrum_le hT ⟨c, hc, fun ℓ hℓ ↦ (hC_b ℓ hℓ).2⟩

/-- **Refutation of Assumption 2.2** (`\label{thm.non.determ.1}`, `Final_Paper.tex:216-234`):
no isotropic spherical Gaussian random field can simultaneously satisfy both the critical
$\ell^{-4}$ angular power spectrum decay condition and critical strong local nondeterminism. -/
theorem not_criticalSphericalFieldAssumption
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} : ¬ CriticalSphericalFieldAssumption P T C :=
  fun h ↦ not_hasCriticalStrongLocalNondeterminism h.toIsotropicSphericalGaussianField
    h.critical_power_spectrum h.strong_local_nondeterminism

end Papers.arxiv_2508_08562
