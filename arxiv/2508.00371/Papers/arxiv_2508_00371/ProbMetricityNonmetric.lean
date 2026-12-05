module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00371.ProbMetricityOne

/-!
# Non-Metricity of the $\alpha$-Connections on $\mathrm{Prob}(M)$ for $\alpha \notin \{-1, 0, 1\}$

Curvature-skewness obstruction, conformal rigidity ($G = h\,G^{\mathrm{FR}}$), covariant
differentiation of the conformal factor, three-bump non-existence proof for
$\alpha \notin \{-1, 0, 1\}$, and the full metricity dichotomy of $\overline{\nabla}^{(\alpha)}$
on $\mathrm{Prob}(M)$, formalized under standard Lean axioms for `arXiv:2508.00371v1`
(`alpha_v2.tex`, Theorem 4.2).

Main declarations:
- `probCurvature_skew_of_isProbMetricCompatible`: skew-symmetry of $R^{(\alpha)}(a, b)$ with
  respect to any metric $G$ compatible with $\overline{\nabla}^{(\alpha)}$.
- `not_isProbMetricCompatible_probAlphaConn`, `not_isProbLeviCivita_probAlphaConn`:
  non-existence of a compatible Riemannian metric (hence of a Riemannian metric with Levi-Civita
  connection $\overline{\nabla}^{(\alpha)}$) for $\alpha \notin \{-1, 0, 1\}$.
- `alpha_metric_witnesses`: explicit Riemannian metric witnesses on $\mathrm{Prob}(M)$ for
  $\alpha \in \{-1, 0, 1\}$.
- `alpha_nonmetric_compatible_iff`, `alpha_nonmetric_iff`: Theorem 4.2 metricity dichotomy.

Source correspondence (`arXiv:2508.00371v1`, `alpha_v2.tex`):
- `\label{thm:alpha_nonmetric}` -> `probCurvature_skew_of_isProbMetricCompatible`,
  `not_isProbMetricCompatible_probAlphaConn`, `not_isProbLeviCivita_probAlphaConn`,
  `alpha_metric_witnesses`, `alpha_nonmetric_compatible_iff`, `alpha_nonmetric_iff`.

Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

private lemma probRiemannianMetric_add_right [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsProbRiemannianMetric o G) (μ : ProbabilityDensity o)
    (a b₁ b₂ : SmoothForm I M ℝ k) :
    G μ a (b₁ + b₂) = G μ a b₁ + G μ a b₂ := by
  rw [hG.symm, hG.add_left, hG.symm μ a b₁, hG.symm μ a b₂]

private lemma hasSmoothFormDerivAt_const [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (b : SmoothForm I M ℝ k) (t₀ : ℝ) :
    HasSmoothFormDerivAt (fun _ : ℝ ↦ b) 0 t₀ :=
  (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ _ _).mpr fun x ↦ by
    simpa only [smoothTopFormRatio_zero, ContMDiffMap.coe_zero, Pi.zero_apply] using
      hasDerivAt_const t₀ (smoothTopFormRatio o b lam x)

private lemma probRiemannianMetric_sub_left [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsProbRiemannianMetric o G) (μ : ProbabilityDensity o)
    (a₁ a₂ b : SmoothForm I M ℝ k) :
    G μ (a₁ - a₂) b = G μ a₁ b - G μ a₂ b := by
  have hneg : G μ (-a₂) b = -G μ a₂ b := by
    rw [← neg_one_smul ℝ a₂, hG.smul_left, neg_one_mul]
  rw [sub_eq_add_neg, hG.add_left, hneg, ← sub_eq_add_neg]

private lemma probRiemannianMetric_zero_left [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsProbRiemannianMetric o G) (μ : ProbabilityDensity o) (b : SmoothForm I M ℝ k) :
    G μ 0 b = 0 := by
  have h := hG.smul_left μ 0 0 b
  simpa using h

private lemma exists_nonzero_probTangent [NeZero k] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [Nonempty M] (o : TauCeti.Manifold.Orientation I M (Fin k)) :
    ∃ e₀ : SmoothForm I M ℝ k, IsProbTangent o e₀ ∧ e₀ ≠ 0 := by
  obtain ⟨μ⟩ := exists_probabilityDensity o
  obtain ⟨η, hη_nonneg, hη_pos, hη_disj⟩ := exists_disjoint_pos_smoothBumps o 2
  obtain ⟨x₀, hx₀⟩ := hη_pos 0
  obtain ⟨x₁, hx₁⟩ := hη_pos 1
  have hx₀_zero : η 1 x₀ = 0 :=
    (mul_eq_zero.mp (hη_disj (by decide : (0 : Fin 2) ≠ 1) x₀)).resolve_left hx₀.ne'
  let m₀ := integralTopForm o (SmoothForm.funSMulₗ (η 0) μ.toSmoothForm).1
  let m₁ := integralTopForm o (SmoothForm.funSMulₗ (η 1) μ.toSmoothForm).1
  have hm₀ : 0 < m₀ :=
    integralTopForm_funSMulₗ_pos μ.isPositive (hη_nonneg 0) (x₀ := x₀) hx₀
  have hm₁ : 0 < m₁ :=
    integralTopForm_funSMulₗ_pos μ.isPositive (hη_nonneg 1) (x₀ := x₁) hx₁
  let e₀ : SmoothForm I M ℝ k :=
    SmoothForm.funSMulₗ (m₀⁻¹ • η 0 - m₁⁻¹ • η 1) μ.toSmoothForm
  refine ⟨e₀, ?_, ?_⟩
  · rw [isProbTangent_iff]
    dsimp only [e₀]
    rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul,
      integralTopForm_funSMulₗ_smul]
    change m₀⁻¹ * m₀ - m₁⁻¹ * m₁ = 0
    rw [inv_mul_cancel₀ hm₀.ne', inv_mul_cancel₀ hm₁.ne', sub_self]
  · intro hz
    have hr := congrArg (fun u ↦ smoothTopFormRatio o u μ.toPositiveDensity x₀) hz
    rw [smoothTopFormRatio_funSMulₗ, smoothTopFormRatio_zero] at hr
    change m₀⁻¹ * η 0 x₀ - m₁⁻¹ * η 1 x₀ = 0 at hr
    rw [hx₀_zero, mul_zero, sub_zero] at hr
    exact (mul_pos (inv_pos.mpr hm₀) hx₀).ne' hr

private lemma exists_two_disjoint_pos_smoothBumps_tsupport_subset [NeZero k]
    [BoundarylessManifold I M] [T2Space M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ∃ ψ₁ ψ₂ : C^∞⟮I, M; ℝ⟯,
      (∀ x, 0 ≤ ψ₁ x) ∧ (∀ x, 0 ≤ ψ₂ x) ∧
      (∃ x₁, 0 < ψ₁ x₁) ∧ (∃ x₂, 0 < ψ₂ x₂) ∧
      _root_.tsupport (ψ₁ : M → ℝ) ⊆ U ∧ _root_.tsupport (ψ₂ : M → ℝ) ⊆ U ∧
      (∀ x, ψ₁ x * ψ₂ x = 0) := by
  set e := extChartAt I p
  have he_target : e.target ∈ 𝓝 (e p) :=
    mem_interior_iff_mem_nhds.1
      ((I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint)
  have he_pre : e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    (continuousAt_extChartAt_symm p).preimage_mem_nhds
      (by rw [e.left_inv (mem_extChartAt_source p)]; exact hU.mem_nhds hp)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem he_target he_pre)
  have hcard : Module.finrank ℝ E = k := by simpa [Fintype.card_fin] using o.card_eq.symm
  let B := Module.finBasisOfFinrankEq ℝ E hcard
  let v : E := (‖B 0‖)⁻¹ • B 0
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (B.ne_zero 0))]
  let δ : ℝ := r / 12
  have hδ : 0 < δ := by positivity
  let c₁ : E := e p
  let c₂ : E := e p + (3 * δ) • v
  have hc₁_ball : ball c₁ δ ⊆ e.target ∩ e.symm ⁻¹' U := by
    refine Subset.trans (fun y hy ↦ ?_) hr_sub
    exact (mem_ball.mp hy).trans (by dsimp only [δ]; linarith)
  have hc₂_ball : ball c₂ δ ⊆ e.target ∩ e.symm ⁻¹' U := by
    refine Subset.trans (fun y hy ↦ ?_) hr_sub
    have hc₂_dist : dist c₂ (e p) = 3 * δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hv,
        mul_one]
    have htri := dist_triangle y c₂ (e p)
    have hyc := mem_ball.mp hy
    dsimp only [δ] at *
    exact mem_ball.mpr (by linarith)
  let V₁ : Set M := e.source ∩ e ⁻¹' ball c₁ δ
  let V₂ : Set M := e.source ∩ e ⁻¹' ball c₂ δ
  have hV₁_open : IsOpen V₁ := isOpen_extChartAt_preimage' p isOpen_ball
  have hV₂_open : IsOpen V₂ := isOpen_extChartAt_preimage' p isOpen_ball
  have hV₁_sub : V₁ ⊆ U := fun x hx ↦ by
    have hmem : e.symm (e x) ∈ U := (hc₁_ball hx.2).2
    rwa [e.left_inv hx.1] at hmem
  have hV₂_sub : V₂ ⊆ U := fun x hx ↦ by
    have hmem : e.symm (e x) ∈ U := (hc₂_ball hx.2).2
    rwa [e.left_inv hx.1] at hmem
  have hp₁ : e.symm c₁ ∈ V₁ := by
    have hct : c₁ ∈ e.target := (hc₁_ball (mem_ball_self hδ)).1
    exact ⟨e.map_target hct, by rw [mem_preimage, e.right_inv hct]; exact mem_ball_self hδ⟩
  have hp₂ : e.symm c₂ ∈ V₂ := by
    have hct : c₂ ∈ e.target := (hc₂_ball (mem_ball_self hδ)).1
    exact ⟨e.map_target hct, by rw [mem_preimage, e.right_inv hct]; exact mem_ball_self hδ⟩
  obtain ⟨ψ₁, hψ₁_nn, hψ₁_pos, hψ₁_supp⟩ :=
    exists_pos_smoothBump_tsupport_subset (I := I) hV₁_open hp₁
  obtain ⟨ψ₂, hψ₂_nn, hψ₂_pos, hψ₂_supp⟩ :=
    exists_pos_smoothBump_tsupport_subset (I := I) hV₂_open hp₂
  refine ⟨ψ₁, ψ₂, hψ₁_nn, hψ₂_nn, ⟨e.symm c₁, hψ₁_pos⟩, ⟨e.symm c₂, hψ₂_pos⟩,
    hψ₁_supp.trans hV₁_sub, hψ₂_supp.trans hV₂_sub, fun x ↦ ?_⟩
  by_contra hmul
  rcases mul_ne_zero_iff.mp hmul with ⟨hx₁, hx₂⟩
  have h1 : x ∈ V₁ := hψ₁_supp (subset_tsupport _ hx₁)
  have h2 : x ∈ V₂ := hψ₂_supp (subset_tsupport _ hx₂)
  have hd_lt : dist c₁ c₂ < 2 * δ := by
    have htri := dist_triangle c₁ (e x) c₂
    rw [dist_comm c₁ (e x)] at htri
    linarith [mem_ball.mp h1.2, mem_ball.mp h2.2]
  have hd_eq : dist c₁ c₂ = 3 * δ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hv, mul_one]
  linarith

end Helpers

section CurvatureAndConformal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Skew-symmetry of the curvature of $\overline{\nabla}^{(\alpha)}$ with respect to any
compatible Riemannian metric on $\mathrm{Prob}(M)$: $G_\mu(R^{(\alpha)}(a, b)c, c) = 0$. -/
theorem probCurvature_skew_of_isProbMetricCompatible [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsProbRiemannianMetric o G) {α : ℝ}
    (hMC : IsProbMetricCompatible o G (probAlphaConn o α))
    (μ₀ : ProbabilityDensity o) {a₀ b₀ c₀ : SmoothForm I M ℝ k}
    (ha₀ : IsProbTangent o a₀) (hb₀ : IsProbTangent o b₀) (hc₀ : IsProbTangent o c₀) :
    let a : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ a₀
    let b : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ b₀
    let c : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ c₀
    G μ₀ (probCurvature o (probAlphaConn o α) a b c
      (isSmoothProbVecField_const o a₀ ha₀).isProbTangent
      (isSmoothProbVecField_const o b₀ hb₀).isProbTangent
      (fun ν ↦ isProbTangent_probLieBracket o
        (isSmoothProbVecField_const o a₀ ha₀) (isSmoothProbVecField_const o b₀ hb₀) ν) μ₀)
      c₀ = 0 := by
  intro a b c
  have ha : IsSmoothProbVecField o a := isSmoothProbVecField_const o a₀ ha₀
  have hb : IsSmoothProbVecField o b := isSmoothProbVecField_const o b₀ hb₀
  have hc : IsSmoothProbVecField o c := isSmoothProbVecField_const o c₀ hc₀
  let F : ℝ × ℝ → ℝ := fun p ↦ G (probPlane o μ₀ a₀ b₀ ha₀ hb₀ p.1 p.2) c₀ c₀
  have hF_cd : ContDiffAt ℝ ∞ F (0, 0) :=
    hG.contDiffAt_plane μ₀ a₀ b₀ ha₀ hb₀ c c hc hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_isPositiveTopForm_add_two o μ₀.toPositiveDensity a₀ b₀)
  let g₁ : ℝ → ℝ := fun t ↦
    2 * G (probRay o μ₀ b₀ hb₀ t)
      (probAlphaConn o α a c ha.isProbTangent (probRay o μ₀ b₀ hb₀ t)) c₀
  let g₂ : ℝ → ℝ := fun s ↦
    2 * G (probRay o μ₀ a₀ ha₀ s)
      (probAlphaConn o α b c hb.isProbTangent (probRay o μ₀ a₀ ha₀ s)) c₀
  have hg₁ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ F (s, t)) (g₁ t) 0 := by
    have ht_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ((0 : ℝ), t) ∈ ball (0 : ℝ × ℝ) δ :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
    filter_upwards [ht_ev] with t ht
    let μt := probRay o μ₀ b₀ hb₀ t
    have htb_pos : IsPositiveTopForm o (μ₀.toSmoothForm + t • b₀) := by
      simpa only [zero_smul, add_zero] using hball (mem_ball.mp ht)
    have hμt_form : μt.toSmoothForm = μ₀.toSmoothForm + t • b₀ := by
      change (probRay o μ₀ b₀ hb₀ t).toPositiveDensity.toSmoothForm = _
      rw [toPositiveDensity_probRay, densRay_of_isPositiveTopForm o _ _ _ htb_pos]
    have hev_eq : (fun s ↦ F (s, t)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ G (probRay o μt a₀ ha₀ s) c₀ c₀ := by
      have hs_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (s, t) ∈ ball (0 : ℝ × ℝ) δ :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (isOpen_ball.mem_nhds ht)
      filter_upwards [hs_ev] with s hs
      have hst_pos : IsPositiveTopForm o (μ₀.toSmoothForm + s • a₀ + t • b₀) :=
        hball (mem_ball.mp hs)
      have hsa_pos : IsPositiveTopForm o (μt.toSmoothForm + s • a₀) := by
        rwa [hμt_form, add_right_comm]
      have hplane_eq : probPlane o μ₀ a₀ b₀ ha₀ hb₀ s t = probRay o μt a₀ ha₀ s := by
        apply ProbabilityDensity.ext
        change (probPlane o μ₀ a₀ b₀ ha₀ hb₀ s t).toPositiveDensity.toSmoothForm =
          (probRay o μt a₀ ha₀ s).toPositiveDensity.toSmoothForm
        rw [toPositiveDensity_probPlane, toPositiveDensity_probRay,
          densPlane_of_isPositiveTopForm o _ _ _ _ _ hst_pos,
          densRay_of_isPositiveTopForm o _ _ _ hsa_pos]
        dsimp only
        rw [hμt_form, add_right_comm]
      dsimp only [F]
      rw [hplane_eq]
    have hd := (isProbMetricCompatible_def _ _ _).mp hMC a c c ha hc hc μt
    have hd2 : HasDerivAt (fun s ↦ G (probRay o μt a₀ ha₀ s) c₀ c₀) (g₁ t) 0 := by
      refine hd.congr_deriv ?_
      dsimp only [g₁, μt]
      rw [hG.symm μt c₀ (probAlphaConn o α a c ha.isProbTangent μt)]
      ring
    exact hd2.congr_of_eventuallyEq hev_eq
  have hg₂ : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ F (s, t)) (g₂ s) 0 := by
    have hs_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (s, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) δ :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
    filter_upwards [hs_ev] with s hs
    let μs := probRay o μ₀ a₀ ha₀ s
    have hsa_pos : IsPositiveTopForm o (μ₀.toSmoothForm + s • a₀) := by
      simpa only [zero_smul, add_zero] using hball (mem_ball.mp hs)
    have hμs_form : μs.toSmoothForm = μ₀.toSmoothForm + s • a₀ := by
      change (probRay o μ₀ a₀ ha₀ s).toPositiveDensity.toSmoothForm = _
      rw [toPositiveDensity_probRay, densRay_of_isPositiveTopForm o _ _ _ hsa_pos]
    have hev_eq : (fun t ↦ F (s, t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ G (probRay o μs b₀ hb₀ t) c₀ c₀ := by
      have ht_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (s, t) ∈ ball (0 : ℝ × ℝ) δ :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (isOpen_ball.mem_nhds hs)
      filter_upwards [ht_ev] with t ht
      have hst_pos : IsPositiveTopForm o (μ₀.toSmoothForm + s • a₀ + t • b₀) :=
        hball (mem_ball.mp ht)
      have htb_pos : IsPositiveTopForm o (μs.toSmoothForm + t • b₀) := by
        rwa [hμs_form]
      have hplane_eq : probPlane o μ₀ a₀ b₀ ha₀ hb₀ s t = probRay o μs b₀ hb₀ t := by
        apply ProbabilityDensity.ext
        change (probPlane o μ₀ a₀ b₀ ha₀ hb₀ s t).toPositiveDensity.toSmoothForm =
          (probRay o μs b₀ hb₀ t).toPositiveDensity.toSmoothForm
        rw [toPositiveDensity_probPlane, toPositiveDensity_probRay,
          densPlane_of_isPositiveTopForm o _ _ _ _ _ hst_pos,
          densRay_of_isPositiveTopForm o _ _ _ htb_pos]
        dsimp only
        rw [hμs_form]
      dsimp only [F]
      rw [hplane_eq]
    have hd := (isProbMetricCompatible_def _ _ _).mp hMC b c c hb hc hc μs
    have hd2 : HasDerivAt (fun t ↦ G (probRay o μs b₀ hb₀ t) c₀ c₀) (g₂ s) 0 := by
      refine hd.congr_deriv ?_
      dsimp only [g₂, μs]
      rw [hG.symm μs c₀ (probAlphaConn o α b c hb.isProbTangent μs)]
      ring
    exact hd2.congr_of_eventuallyEq hev_eq
  have hd_a : IsSmoothProbVecField o (probAlphaConn o α a c ha.isProbTangent) :=
    isSmoothProbVecField_probAlphaConn α ha hc
  have hd_b : IsSmoothProbVecField o (probAlphaConn o α b c hb.isProbTangent) :=
    isSmoothProbVecField_probAlphaConn α hb hc
  have hc₁ : HasDerivAt g₁
      (2 * (G μ₀ (probAlphaConn o α b (probAlphaConn o α a c ha.isProbTangent) hb.isProbTangent
          μ₀) c₀ +
        G μ₀ (probAlphaConn o α a c ha.isProbTangent μ₀)
          (probAlphaConn o α b c hb.isProbTangent μ₀))) 0 :=
    ((isProbMetricCompatible_def _ _ _).mp hMC b (probAlphaConn o α a c ha.isProbTangent) c
      hb hd_a hc μ₀).const_mul 2
  have hc₂ : HasDerivAt g₂
      (2 * (G μ₀ (probAlphaConn o α a (probAlphaConn o α b c hb.isProbTangent) ha.isProbTangent
          μ₀) c₀ +
        G μ₀ (probAlphaConn o α b c hb.isProbTangent μ₀)
          (probAlphaConn o α a c ha.isProbTangent μ₀))) 0 :=
    ((isProbMetricCompatible_def _ _ _).mp hMC a (probAlphaConn o α b c hb.isProbTangent) c
      ha hd_b hc μ₀).const_mul 2
  have hmix := mixed_partial_eq_of_contDiffAt hF_cd hg₁ hg₂ hc₁ hc₂
  rw [hG.symm μ₀ (probAlphaConn o α b c hb.isProbTangent μ₀)
    (probAlphaConn o α a c ha.isProbTangent μ₀)] at hmix
  have hdiff : G μ₀ (probAlphaConn o α a (probAlphaConn o α b c hb.isProbTangent)
      ha.isProbTangent μ₀) c₀ -
      G μ₀ (probAlphaConn o α b (probAlphaConn o α a c ha.isProbTangent)
        hb.isProbTangent μ₀) c₀ = 0 := by
    linarith
  have hbr_zero : probLieBracket o a b ha.isProbTangent hb.isProbTangent μ₀ = 0 := by
    rw [probLieBracket_def, probDirDeriv_const, probDirDeriv_const, sub_self]
  have hconn_br : probAlphaConn o α (probLieBracket o a b ha.isProbTangent hb.isProbTangent) c
      (fun ν ↦ isProbTangent_probLieBracket o ha hb ν) μ₀ = 0 := by
    rw [probAlphaConn_def, probDirDeriv_const, hbr_zero, smoothTopFormRatio_zero,
      fisherRaoMetric_zero_left, zero_smul, sub_zero, show SmoothForm.funSMulₗ
        (0 : C^∞⟮I, M; ℝ⟯) (c μ₀) = 0 from by
        ext x v; rw [funSMulₗ_apply, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul]; rfl,
      smul_zero, sub_self]
  rw [probCurvature_def, probRiemannianMetric_sub_left hG, probRiemannianMetric_sub_left hG,
    hconn_br, probRiemannianMetric_zero_left hG, sub_zero]
  exact hdiff

private lemma exists_conformal_factor_of_isProbMetricCompatible [NeZero k] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsProbRiemannianMetric o G) {α : ℝ} (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (hMC : IsProbMetricCompatible o G (probAlphaConn o α)) :
    ∃ h : ProbabilityDensity o → ℝ,
      (∀ μ, 0 < h μ) ∧
      (∀ μ u v, IsProbTangent o u → IsProbTangent o v →
        G μ u v = h μ * fisherRaoMetric o μ.toPositiveDensity u v) ∧
      (∀ (μ₀ : ProbabilityDensity o) (a₀ : SmoothForm I M ℝ k) (ha₀ : IsProbTangent o a₀),
        ∃ dh : ℝ, HasDerivAt (fun t ↦ h (probRay o μ₀ a₀ ha₀ t)) dh 0) := by
  obtain ⟨e₀, he₀_tan, he₀_ne⟩ := exists_nonzero_probTangent o
  let h : ProbabilityDensity o → ℝ :=
    fun μ ↦ G μ e₀ e₀ / fisherRaoMetric o μ.toPositiveDensity e₀ e₀
  have hcurv_eq (μ : ProbabilityDensity o) {a₀ b₀ c₀ : SmoothForm I M ℝ k}
      (ha₀ : IsProbTangent o a₀) (hb₀ : IsProbTangent o b₀) (hc₀ : IsProbTangent o c₀) :
      fisherRaoMetric o μ.toPositiveDensity b₀ c₀ * G μ a₀ c₀ =
        fisherRaoMetric o μ.toPositiveDensity a₀ c₀ * G μ b₀ c₀ := by
    let a : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ a₀
    let b : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ b₀
    let c : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ c₀
    have ha : IsSmoothProbVecField o a := isSmoothProbVecField_const o a₀ ha₀
    have hb : IsSmoothProbVecField o b := isSmoothProbVecField_const o b₀ hb₀
    have hc : IsSmoothProbVecField o c := isSmoothProbVecField_const o c₀ hc₀
    have hskew := probCurvature_skew_of_isProbMetricCompatible o hG hMC μ ha₀ hb₀ hc₀
    dsimp only at hskew
    rw [probCurvature_probAlphaConn o α ha hb hc μ, hG.smul_left,
      probRiemannianMetric_sub_left hG, hG.smul_left, hG.smul_left] at hskew
    have hc₁ : (1 - α ^ 2) / 4 ≠ 0 := by
      have hsq : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
      rw [ne_eq, div_eq_zero_iff, hsq, mul_eq_zero]
      rintro ((h1 | hm1) | h4)
      · exact hα1 (by linarith)
      · exact hαm1 (by linarith)
      · norm_num at h4
    have hsub : fisherRaoMetric o μ.toPositiveDensity b₀ c₀ * G μ a₀ c₀ -
        fisherRaoMetric o μ.toPositiveDensity a₀ c₀ * G μ b₀ c₀ = 0 :=
      (mul_eq_zero.mp hskew).resolve_left hc₁
    exact sub_eq_zero.mp hsub
  have he₀_fr_pos (μ : ProbabilityDensity o) :
      0 < fisherRaoMetric o μ.toPositiveDensity e₀ e₀ :=
    fisherRaoMetric_self_pos o μ.toPositiveDensity he₀_ne
  have h_pos (μ : ProbabilityDensity o) : 0 < h μ :=
    div_pos (hG.pos_def μ e₀ he₀_tan he₀_ne) (he₀_fr_pos μ)
  have h_e₀ (μ : ProbabilityDensity o) {u : SmoothForm I M ℝ k} (hu : IsProbTangent o u) :
      G μ u e₀ = h μ * fisherRaoMetric o μ.toPositiveDensity u e₀ := by
    have h1 := hcurv_eq μ hu he₀_tan he₀_tan
    dsimp only [h]
    rw [div_mul_eq_mul_div, eq_div_iff (he₀_fr_pos μ).ne']
    linarith
  have h_e₀_left (μ : ProbabilityDensity o) {u : SmoothForm I M ℝ k} (hu : IsProbTangent o u) :
      G μ e₀ u = h μ * fisherRaoMetric o μ.toPositiveDensity e₀ u := by
    rw [hG.symm, fisherRaoMetric_symm, h_e₀ μ hu]
  have h_conformal (μ : ProbabilityDensity o) (u v : SmoothForm I M ℝ k)
      (hu : IsProbTangent o u) (hv : IsProbTangent o v) :
      G μ u v = h μ * fisherRaoMetric o μ.toPositiveDensity u v := by
    by_cases hev : fisherRaoMetric o μ.toPositiveDensity e₀ v = 0
    · have hv' : IsProbTangent o (v + e₀) :=
        (mem_probTangentSubmodule o _).mp ((probTangentSubmodule o).add_mem
          ((mem_probTangentSubmodule o _).mpr hv)
          ((mem_probTangentSubmodule o _).mpr he₀_tan))
      have hev' : fisherRaoMetric o μ.toPositiveDensity e₀ (v + e₀) ≠ 0 := by
        rw [fisherRaoMetric_add_right, hev, zero_add]
        exact (he₀_fr_pos μ).ne'
      have h1 := hcurv_eq μ hu he₀_tan hv'
      rw [h_e₀_left μ hv'] at h1
      have h2 : fisherRaoMetric o μ.toPositiveDensity e₀ (v + e₀) * G μ u (v + e₀) =
          fisherRaoMetric o μ.toPositiveDensity e₀ (v + e₀) *
            (h μ * fisherRaoMetric o μ.toPositiveDensity u (v + e₀)) := by
        linarith
      have h3 := mul_left_cancel₀ hev' h2
      rw [probRiemannianMetric_add_right hG, fisherRaoMetric_add_right, h_e₀ μ hu] at h3
      linarith
    · have h1 := hcurv_eq μ hu he₀_tan hv
      rw [h_e₀_left μ hv] at h1
      have h2 : fisherRaoMetric o μ.toPositiveDensity e₀ v * G μ u v =
          fisherRaoMetric o μ.toPositiveDensity e₀ v *
            (h μ * fisherRaoMetric o μ.toPositiveDensity u v) := by
        linarith
      exact mul_left_cancel₀ hev h2
  refine ⟨h, h_pos, h_conformal, fun μ₀ a₀ ha₀ ↦ ?_⟩
  let a : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ a₀
  let e : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ e₀
  have ha : IsSmoothProbVecField o a := isSmoothProbVecField_const o a₀ ha₀
  have he : IsSmoothProbVecField o e := isSmoothProbVecField_const o e₀ he₀_tan
  have hdG := (isProbMetricCompatible_def _ _ _).mp hMC a e e ha he he μ₀
  have hμ_fam : IsSmoothDensFamilyAt o
      (fun t ↦ (probRay o μ₀ a₀ ha₀ t).toPositiveDensity) 0 :=
    isSmoothDensFamilyAt_probRay o μ₀ a₀ ha₀
  have he_fam : IsSmoothFormFamilyAt o (fun _ : ℝ ↦ e₀) 0 :=
    isSmoothFormFamilyAt_const o μ₀.toPositiveDensity e₀ 0
  have hμ_d : HasSmoothFormDerivAt
      (fun t ↦ (probRay o μ₀ a₀ ha₀ t).toPositiveDensity.toSmoothForm) a₀ 0 := by
    have heq : (fun t ↦ (probRay o μ₀ a₀ ha₀ t).toPositiveDensity.toSmoothForm) =
        fun t ↦ (densRay o μ₀.toPositiveDensity a₀ t).toSmoothForm := by
      ext t x v; rw [toPositiveDensity_probRay]
    rw [heq]
    exact (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀.toPositiveDensity _ _ _).mpr
      ((hasDensDirDerivAt_iff_smoothTopFormRatio o μ₀.toPositiveDensity _ _ _ _).mp
        (hasDensDirDerivAt_toSmoothForm o μ₀.toPositiveDensity a₀))
  have he_d : HasSmoothFormDerivAt (fun _ : ℝ ↦ e₀) 0 0 :=
    hasSmoothFormDerivAt_const o μ₀.toPositiveDensity e₀ 0
  have hdFR := hasDerivAt_fisherRaoMetric o hμ_fam he_fam he_fam hμ_d he_d he_d
  exact ⟨_, hdG.div hdFR (by simpa only [probRay_zero] using (he₀_fr_pos μ₀).ne')⟩

private lemma conformal_deriv_identity [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsProbRiemannianMetric o G) {α : ℝ}
    (hMC : IsProbMetricCompatible o G (probAlphaConn o α))
    {h : ProbabilityDensity o → ℝ}
    (hconf : ∀ μ u v, IsProbTangent o u → IsProbTangent o v →
      G μ u v = h μ * fisherRaoMetric o μ.toPositiveDensity u v)
    (μ₀ : ProbabilityDensity o) {a₀ b₀ c₀ : SmoothForm I M ℝ k}
    (ha₀ : IsProbTangent o a₀) (hb₀ : IsProbTangent o b₀) (hc₀ : IsProbTangent o c₀)
    {dh : ℝ} (hdh : HasDerivAt (fun t ↦ h (probRay o μ₀ a₀ ha₀ t)) dh 0) :
    dh * fisherRaoMetric o μ₀.toPositiveDensity b₀ c₀ +
      α * h μ₀ * integralTopForm o (SmoothForm.funSMulₗ
        (smoothTopFormRatio o a₀ μ₀.toPositiveDensity *
          smoothTopFormRatio o b₀ μ₀.toPositiveDensity *
          smoothTopFormRatio o c₀ μ₀.toPositiveDensity) μ₀.toSmoothForm).1 = 0 := by
  let a : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ a₀
  let b : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ b₀
  let c : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ c₀
  have ha : IsSmoothProbVecField o a := isSmoothProbVecField_const o a₀ ha₀
  have hb : IsSmoothProbVecField o b := isSmoothProbVecField_const o b₀ hb₀
  have hc : IsSmoothProbVecField o c := isSmoothProbVecField_const o c₀ hc₀
  have hmc_at := (isProbMetricCompatible_def _ _ _).mp hMC a b c ha hb hc μ₀
  have hμ_fam : IsSmoothDensFamilyAt o
      (fun t ↦ (probRay o μ₀ a₀ ha₀ t).toPositiveDensity) 0 :=
    isSmoothDensFamilyAt_probRay o μ₀ a₀ ha₀
  have hb_fam : IsSmoothFormFamilyAt o (fun _ : ℝ ↦ b₀) 0 :=
    isSmoothFormFamilyAt_const o μ₀.toPositiveDensity b₀ 0
  have hc_fam : IsSmoothFormFamilyAt o (fun _ : ℝ ↦ c₀) 0 :=
    isSmoothFormFamilyAt_const o μ₀.toPositiveDensity c₀ 0
  have hμ_d : HasSmoothFormDerivAt
      (fun t ↦ (probRay o μ₀ a₀ ha₀ t).toPositiveDensity.toSmoothForm) a₀ 0 := by
    have heq : (fun t ↦ (probRay o μ₀ a₀ ha₀ t).toPositiveDensity.toSmoothForm) =
        fun t ↦ (densRay o μ₀.toPositiveDensity a₀ t).toSmoothForm := by
      ext t x v; rw [toPositiveDensity_probRay]
    rw [heq]
    exact (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀.toPositiveDensity _ _ _).mpr
      ((hasDensDirDerivAt_iff_smoothTopFormRatio o μ₀.toPositiveDensity _ _ _ _).mp
        (hasDensDirDerivAt_toSmoothForm o μ₀.toPositiveDensity a₀))
  have hb_d : HasSmoothFormDerivAt (fun _ : ℝ ↦ b₀) 0 0 :=
    hasSmoothFormDerivAt_const o μ₀.toPositiveDensity b₀ 0
  have hc_d : HasSmoothFormDerivAt (fun _ : ℝ ↦ c₀) 0 0 :=
    hasSmoothFormDerivAt_const o μ₀.toPositiveDensity c₀ 0
  have hdFR := hasDerivAt_fisherRaoMetric o hμ_fam hb_fam hc_fam hμ_d hb_d hc_d
  have hmul := hdh.fun_mul hdFR
  have heq_curve : (fun t ↦ h (probRay o μ₀ a₀ ha₀ t) *
      fisherRaoMetric o (probRay o μ₀ a₀ ha₀ t).toPositiveDensity b₀ c₀) =
      fun t ↦ G (probRay o μ₀ a₀ ha₀ t) (b (probRay o μ₀ a₀ ha₀ t))
        (c (probRay o μ₀ a₀ ha₀ t)) := by
    funext t
    exact (hconf (probRay o μ₀ a₀ ha₀ t) b₀ c₀ hb₀ hc₀).symm
  rw [heq_curve] at hmul
  have heq_d := hmul.unique hmc_at
  set T : ℝ := integralTopForm o (SmoothForm.funSMulₗ
    (smoothTopFormRatio o a₀ μ₀.toPositiveDensity *
      smoothTopFormRatio o b₀ μ₀.toPositiveDensity *
      smoothTopFormRatio o c₀ μ₀.toPositiveDensity) μ₀.toSmoothForm).1
  have hint_eq : integralTopForm o (SmoothForm.funSMulₗ
      (smoothTopFormRatio o b₀ μ₀.toPositiveDensity *
        smoothTopFormRatio o c₀ μ₀.toPositiveDensity) a₀).1 = T := by
    refine congrArg (fun f : SmoothForm I M ℝ k ↦ integralTopForm o f.1) ?_
    ext x v
    rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
    have ha_x := DFunLike.congr_fun
      (smoothTopFormRatio_smul_apply o a₀ μ₀.toPositiveDensity x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at ha_x
    rw [← ha_x]
    ring
  have hfr_conn (d₁ d₂ : SmoothForm I M ℝ k) (hd₁ : IsProbTangent o d₁) (hd₂ : IsProbTangent o d₂)
      (h₁_eq : SmoothForm.funSMulₗ (smoothTopFormRatio o a₀ μ₀.toPositiveDensity *
        smoothTopFormRatio o d₁ μ₀.toPositiveDensity *
        smoothTopFormRatio o d₂ μ₀.toPositiveDensity) μ₀.toSmoothForm =
        SmoothForm.funSMulₗ (smoothTopFormRatio o a₀ μ₀.toPositiveDensity *
          smoothTopFormRatio o b₀ μ₀.toPositiveDensity *
          smoothTopFormRatio o c₀ μ₀.toPositiveDensity) μ₀.toSmoothForm) :
      G μ₀ (probAlphaConn o α a (fun _ ↦ d₁) ha.isProbTangent μ₀) d₂ =
        -((1 + α) / 2) * h μ₀ * T := by
    have htan := isProbTangent_probAlphaConn o α ha.isProbTangent
      (isSmoothProbVecField_const o d₁ hd₁) μ₀
    rw [hconf μ₀ _ _ htan hd₂, probAlphaConn_def, probDirDeriv_const, zero_sub,
      fisherRaoMetric_neg_left, fisherRaoMetric_smul_left, fisherRaoMetric_sub_left,
      fisherRaoMetric_smul_left, fisherRaoMetric_probTangent_right o μ₀.toPositiveDensity hd₂,
      mul_zero, sub_zero]
    have hfr_val : fisherRaoMetric o μ₀.toPositiveDensity
        (SmoothForm.funSMulₗ (smoothTopFormRatio o a₀ μ₀.toPositiveDensity) d₁) d₂ = T := by
      rw [fisherRaoMetric_def, smoothTopFormRatio_funSMulₗ_left]
      exact congrArg (fun f : SmoothForm I M ℝ k ↦ integralTopForm o f.1) h₁_eq
    dsimp only [a]
    rw [hfr_val]
    ring
  have hterm1 := hfr_conn b₀ c₀ hb₀ hc₀ rfl
  have hterm2 :
      G μ₀ b₀ (probAlphaConn o α a c ha.isProbTangent μ₀) = -((1 + α) / 2) * h μ₀ * T := by
    rw [hG.symm]
    exact hfr_conn c₀ b₀ hc₀ hb₀ (by
      ext x v
      simp only [funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
      ring)
  rw [probRay_zero, fisherRaoMetric_zero_left, fisherRaoMetric_zero_right, zero_add, zero_sub,
    hint_eq, hterm1, hterm2] at heq_d
  linarith

end CurvatureAndConformal

section MainNonmetricity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- For $\alpha \notin \{-1, 0, 1\}$, there is no Riemannian metric on $\mathrm{Prob}(M)$
compatible with $\overline{\nabla}^{(\alpha)}$. -/
theorem not_isProbMetricCompatible_probAlphaConn [NeZero k] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ}
    (hm1 : α ≠ -1) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    ¬ ∃ G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ,
      IsProbRiemannianMetric o G ∧ IsProbMetricCompatible o G (probAlphaConn o α) := by
  rintro ⟨G, hG, hMC⟩
  obtain ⟨h, hh_pos, hconf, hderiv⟩ :=
    exists_conformal_factor_of_isProbMetricCompatible o hG h1 hm1 hMC
  obtain ⟨μ₀⟩ := exists_probabilityDensity o
  have hdh_zero (a₀ : SmoothForm I M ℝ k) (ha₀ : IsProbTangent o a₀) (hne : a₀ ≠ 0) :
      ∀ {dh : ℝ}, HasDerivAt (fun t ↦ h (probRay o μ₀ a₀ ha₀ t)) dh 0 → dh = 0 := by
    intro dh hdh
    set r := smoothTopFormRatio o a₀ μ₀.toPositiveDensity
    have hr_ne : ∃ z : M, r z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne ((smoothTopFormRatio_eq_zero_iff o a₀ μ₀.toPositiveDensity).mp
        (by ext x; exact hall x))
    have hpos_pt : ∃ p₁ : M, 0 < r p₁ := by
      by_contra hall; push Not at hall
      obtain ⟨z, hz⟩ := hr_ne
      have hnn : ∀ x, 0 ≤ (-r) x := fun x ↦ by
        rw [ContMDiffMap.coe_neg, Pi.neg_apply]; linarith [hall x]
      have hz_pos : 0 < (-r) z := by
        rw [ContMDiffMap.coe_neg, Pi.neg_apply]
        exact neg_pos.mpr (lt_of_le_of_ne (hall z) hz)
      have hint := integralTopForm_funSMulₗ_pos μ₀.isPositive hnn hz_pos
      have h0_int : integralTopForm o (SmoothForm.funSMulₗ (-r) μ₀.toSmoothForm).1 = 0 := by
        have hneg : SmoothForm.funSMulₗ (-r) μ₀.toSmoothForm = -a₀ := by
          ext x v
          rw [funSMulₗ_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
            ContinuousAlternatingMap.neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
          have hsm := DFunLike.congr_fun
            (smoothTopFormRatio_smul_apply o a₀ μ₀.toPositiveDensity x) v
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hsm
          change (-r x) * μ₀.toSmoothForm.1 x v = _
          rw [← hsm, neg_mul]
        rw [hneg, SmoothForm.neg_toRoughForm, ← neg_one_smul ℝ a₀.1, integralTopForm_smul,
          (isProbTangent_iff o a₀).mp ha₀, mul_zero]
      linarith
    have hneg_pt : ∃ p₂ : M, r p₂ < 0 := by
      by_contra hall; push Not at hall
      obtain ⟨z, hz⟩ := hr_ne
      have hnn : ∀ x, 0 ≤ r x := hall
      have hz_pos : 0 < r z := lt_of_le_of_ne (hnn z) hz.symm
      have hint := integralTopForm_funSMulₗ_pos μ₀.isPositive hnn hz_pos
      have h0_int : integralTopForm o (SmoothForm.funSMulₗ r μ₀.toSmoothForm).1 = 0 := by
        dsimp only [r]
        rw [funSMulₗ_smoothTopFormRatio]
        exact (isProbTangent_iff o a₀).mp ha₀
      linarith
    obtain ⟨p₁, hp₁⟩ := hpos_pt
    obtain ⟨p₂, hp₂⟩ := hneg_pt
    let Upos : Set M := {x | 0 < r x}
    let Uneg : Set M := {x | r x < 0}
    have hUpos_open : IsOpen Upos := isOpen_lt continuous_const (map_continuous r)
    have hUneg_open : IsOpen Uneg := isOpen_lt (map_continuous r) continuous_const
    obtain ⟨ψ₁, ψ₂, hψ₁_nn, hψ₂_nn, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hψ₁_sub, hψ₂_sub, hψ₁₂⟩ :=
      exists_two_disjoint_pos_smoothBumps_tsupport_subset o hUpos_open hp₁
    obtain ⟨ψ₃, hψ₃_nn, hψ₃_pos, hψ₃_sub⟩ :=
      exists_pos_smoothBump_tsupport_subset (I := I) hUneg_open hp₂
    let m₁ := integralTopForm o (SmoothForm.funSMulₗ ψ₁ μ₀.toSmoothForm).1
    let m₂ := integralTopForm o (SmoothForm.funSMulₗ ψ₂ μ₀.toSmoothForm).1
    let m₃ := integralTopForm o (SmoothForm.funSMulₗ ψ₃ μ₀.toSmoothForm).1
    have hm₁ : 0 < m₁ := integralTopForm_funSMulₗ_pos μ₀.isPositive hψ₁_nn hx₁
    have hm₂ : 0 < m₂ := integralTopForm_funSMulₗ_pos μ₀.isPositive hψ₂_nn hx₂
    have hm₃ : 0 < m₃ := integralTopForm_funSMulₗ_pos μ₀.isPositive hψ₃_nn hψ₃_pos
    let χ₁ : C^∞⟮I, M; ℝ⟯ := m₁⁻¹ • ψ₁
    let χ₂ : C^∞⟮I, M; ℝ⟯ := m₂⁻¹ • ψ₂
    let χ₃ : C^∞⟮I, M; ℝ⟯ := m₃⁻¹ • ψ₃
    have hχ₁_int : integralTopForm o (SmoothForm.funSMulₗ χ₁ μ₀.toSmoothForm).1 = 1 := by
      dsimp only [χ₁]; rw [integralTopForm_funSMulₗ_smul]; exact inv_mul_cancel₀ hm₁.ne'
    have hχ₂_int : integralTopForm o (SmoothForm.funSMulₗ χ₂ μ₀.toSmoothForm).1 = 1 := by
      dsimp only [χ₂]; rw [integralTopForm_funSMulₗ_smul]; exact inv_mul_cancel₀ hm₂.ne'
    have hχ₃_int : integralTopForm o (SmoothForm.funSMulₗ χ₃ μ₀.toSmoothForm).1 = 1 := by
      dsimp only [χ₃]; rw [integralTopForm_funSMulₗ_smul]; exact inv_mul_cancel₀ hm₃.ne'
    have hχ₁_nn (x : M) : 0 ≤ χ₁ x := mul_nonneg (inv_nonneg.mpr hm₁.le) (hψ₁_nn x)
    have hχ₃_nn (x : M) : 0 ≤ χ₃ x := mul_nonneg (inv_nonneg.mpr hm₃.le) (hψ₃_nn x)
    have hχ₁_x₁ : 0 < χ₁ x₁ := mul_pos (inv_pos.mpr hm₁) hx₁
    have hχ₃_p₂ : 0 < χ₃ p₂ := mul_pos (inv_pos.mpr hm₃) hψ₃_pos
    have hχ₁₂ (x : M) : χ₁ x * χ₂ x = 0 := by
      change (m₁⁻¹ * ψ₁ x) * (m₂⁻¹ * ψ₂ x) = 0
      rw [show (m₁⁻¹ * ψ₁ x) * (m₂⁻¹ * ψ₂ x) = (m₁⁻¹ * m₂⁻¹) * (ψ₁ x * ψ₂ x) by ring,
        hψ₁₂ x, mul_zero]
    have hχ₁₃ (x : M) : χ₁ x * χ₃ x = 0 := by
      by_cases h1 : ψ₁ x = 0
      · change (m₁⁻¹ * ψ₁ x) * (m₃⁻¹ * ψ₃ x) = 0; rw [h1, mul_zero, zero_mul]
      · by_cases h3 : ψ₃ x = 0
        · change (m₁⁻¹ * ψ₁ x) * (m₃⁻¹ * ψ₃ x) = 0; rw [h3, mul_zero, mul_zero]
        · have hup : 0 < r x := hψ₁_sub (subset_tsupport _ h1)
          have hun : r x < 0 := hψ₃_sub (subset_tsupport _ h3)
          exact absurd hup (not_lt.mpr hun.le)
    have hχ₂₃ (x : M) : χ₂ x * χ₃ x = 0 := by
      by_cases h2 : ψ₂ x = 0
      · change (m₂⁻¹ * ψ₂ x) * (m₃⁻¹ * ψ₃ x) = 0; rw [h2, mul_zero, zero_mul]
      · by_cases h3 : ψ₃ x = 0
        · change (m₂⁻¹ * ψ₂ x) * (m₃⁻¹ * ψ₃ x) = 0; rw [h3, mul_zero, mul_zero]
        · have hup : 0 < r x := hψ₂_sub (subset_tsupport _ h2)
          have hun : r x < 0 := hψ₃_sub (subset_tsupport _ h3)
          exact absurd hup (not_lt.mpr hun.le)
    let A₁ := integralTopForm o (SmoothForm.funSMulₗ (r * χ₁ * χ₁) μ₀.toSmoothForm).1
    let A₃ := integralTopForm o (SmoothForm.funSMulₗ (r * χ₃ * χ₃) μ₀.toSmoothForm).1
    let N₁ := integralTopForm o (SmoothForm.funSMulₗ (χ₁ * χ₁) μ₀.toSmoothForm).1
    let N₃ := integralTopForm o (SmoothForm.funSMulₗ (χ₃ * χ₃) μ₀.toSmoothForm).1
    have hA₁_pos : 0 < A₁ := by
      refine integralTopForm_funSMulₗ_pos μ₀.isPositive (fun x ↦ ?_) (x₀ := x₁) ?_
      · simp only [ContMDiffMap.coe_mul, Pi.mul_apply]
        by_cases h1 : ψ₁ x = 0
        · have hc : χ₁ x = 0 := by change m₁⁻¹ * ψ₁ x = 0; rw [h1, mul_zero]
          simp [hc]
        · have hup : 0 < r x := hψ₁_sub (subset_tsupport _ h1)
          rw [mul_assoc]
          exact mul_nonneg hup.le (mul_self_nonneg _)
      · simp only [ContMDiffMap.coe_mul, Pi.mul_apply]
        have h1 : ψ₁ x₁ ≠ 0 := hx₁.ne'
        have hup : 0 < r x₁ := hψ₁_sub (subset_tsupport _ h1)
        exact mul_pos (mul_pos hup hχ₁_x₁) hχ₁_x₁
    have hA₃_neg : A₃ < 0 := by
      have hneg_pos :
          0 < integralTopForm o (SmoothForm.funSMulₗ (-(r * χ₃ * χ₃)) μ₀.toSmoothForm).1 := by
        refine integralTopForm_funSMulₗ_pos μ₀.isPositive (fun x ↦ ?_) (x₀ := p₂) ?_
        · simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.neg_apply, Pi.mul_apply]
          by_cases h3 : ψ₃ x = 0
          · have hc : χ₃ x = 0 := by change m₃⁻¹ * ψ₃ x = 0; rw [h3, mul_zero]
            simp [hc]
          · have hun : r x < 0 := hψ₃_sub (subset_tsupport _ h3)
            rw [mul_assoc, ← neg_mul]
            exact mul_nonneg (neg_pos.mpr hun).le (mul_self_nonneg _)
        · simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.neg_apply, Pi.mul_apply]
          have h3 : ψ₃ p₂ ≠ 0 := hψ₃_pos.ne'
          have hun : r p₂ < 0 := hψ₃_sub (subset_tsupport _ h3)
          rw [mul_assoc, ← neg_mul]
          exact mul_pos (neg_pos.mpr hun) (mul_self_pos.mpr hχ₃_p₂.ne')
      have heq_neg : integralTopForm o (SmoothForm.funSMulₗ (-(r * χ₃ * χ₃)) μ₀.toSmoothForm).1 =
          -A₃ := by
        have hsm : (-(r * χ₃ * χ₃)) = (-1 : ℝ) • (r * χ₃ * χ₃) := by
          ext x; simp
        rw [hsm, integralTopForm_funSMulₗ_smul]
        change (-1 : ℝ) * A₃ = -A₃
        ring
      linarith
    have hN₁_pos : 0 < N₁ :=
      integralTopForm_funSMulₗ_pos μ₀.isPositive (fun x ↦ mul_self_nonneg _) (mul_pos hχ₁_x₁ hχ₁_x₁)
    have hN₃_pos : 0 < N₃ :=
      integralTopForm_funSMulₗ_pos μ₀.isPositive (fun x ↦ mul_self_nonneg _) (mul_pos hχ₃_p₂ hχ₃_p₂)
    let s : ℝ := -A₃ / A₁
    have hs_pos : 0 < s := div_pos (neg_pos.mpr hA₃_neg) hA₁_pos
    let b₀ : SmoothForm I M ℝ k := SmoothForm.funSMulₗ (χ₁ - χ₃) μ₀.toSmoothForm
    let c₀ : SmoothForm I M ℝ k :=
      SmoothForm.funSMulₗ (s • χ₁ + (1 - s) • χ₂ - χ₃) μ₀.toSmoothForm
    have hb₀ : IsProbTangent o b₀ := by
      rw [isProbTangent_iff]
      dsimp only [b₀]
      rw [integralTopForm_funSMulₗ_sub, hχ₁_int, hχ₃_int, sub_self]
    have hc₀ : IsProbTangent o c₀ := by
      rw [isProbTangent_iff]
      dsimp only [c₀]
      rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_add,
        integralTopForm_funSMulₗ_smul o s χ₁, integralTopForm_funSMulₗ_smul o (1 - s) χ₂,
        hχ₁_int, hχ₂_int, hχ₃_int]
      ring
    have hbc_prod : (χ₁ - χ₃) * (s • χ₁ + (1 - s) • χ₂ - χ₃) = s • (χ₁ * χ₁) + χ₃ * χ₃ := by
      ext x
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (1 - s) * hχ₁₂ x - (1 + s) * hχ₁₃ x - (1 - s) * hχ₂₃ x
    have hFR_pos : 0 < fisherRaoMetric o μ₀.toPositiveDensity b₀ c₀ := by
      rw [fisherRaoMetric_def]
      dsimp only [b₀, c₀]
      rw [smoothTopFormRatio_funSMulₗ, smoothTopFormRatio_funSMulₗ, hbc_prod,
        integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul]
      exact add_pos (mul_pos hs_pos hN₁_pos) hN₃_pos
    have hT_zero : integralTopForm o (SmoothForm.funSMulₗ
        (r * smoothTopFormRatio o b₀ μ₀.toPositiveDensity *
          smoothTopFormRatio o c₀ μ₀.toPositiveDensity) μ₀.toSmoothForm).1 = 0 := by
      dsimp only [b₀, c₀]
      rw [smoothTopFormRatio_funSMulₗ, smoothTopFormRatio_funSMulₗ, mul_assoc, hbc_prod]
      have hdist : r * (s • (χ₁ * χ₁) + χ₃ * χ₃) = s • (r * χ₁ * χ₁) + r * χ₃ * χ₃ := by
        ext x
        simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
          Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdist, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul]
      change s * A₁ + A₃ = 0
      dsimp only [s]
      field_simp [hA₁_pos.ne']
      ring
    have hid := conformal_deriv_identity o hG hMC hconf μ₀ ha₀ hb₀ hc₀ hdh
    rw [hT_zero, mul_zero, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_right hFR_pos.ne'
  obtain ⟨η, hη_nn, hη_pos, hη_disj⟩ := exists_disjoint_pos_smoothBumps o 3
  obtain ⟨x₀, hx₀⟩ := hη_pos 0
  let m : Fin 3 → ℝ := fun i ↦ integralTopForm o (SmoothForm.funSMulₗ (η i) μ₀.toSmoothForm).1
  have hm_pos (i : Fin 3) : 0 < m i := by
    obtain ⟨xi, hxi⟩ := hη_pos i
    exact integralTopForm_funSMulₗ_pos μ₀.isPositive (hη_nn i) hxi
  let φ : Fin 3 → C^∞⟮I, M; ℝ⟯ := fun i ↦ (m i)⁻¹ • η i
  have hφ_int (i : Fin 3) :
      integralTopForm o (SmoothForm.funSMulₗ (φ i) μ₀.toSmoothForm).1 = 1 := by
    dsimp only [φ]
    rw [integralTopForm_funSMulₗ_smul]
    exact inv_mul_cancel₀ (hm_pos i).ne'
  have hφ_nn (i : Fin 3) (x : M) : 0 ≤ φ i x :=
    mul_nonneg (inv_nonneg.mpr (hm_pos i).le) (hη_nn i x)
  have hφ_x₀ : 0 < φ 0 x₀ := mul_pos (inv_pos.mpr (hm_pos 0)) hx₀
  have hφ_disj {i j : Fin 3} (hij : i ≠ j) (x : M) : φ i x * φ j x = 0 := by
    change ((m i)⁻¹ * η i x) * ((m j)⁻¹ * η j x) = 0
    rw [show ((m i)⁻¹ * η i x) * ((m j)⁻¹ * η j x) =
      ((m i)⁻¹ * (m j)⁻¹) * (η i x * η j x) by ring, hη_disj hij x, mul_zero]
  have hφ₁_x₀ : φ 1 x₀ = 0 :=
    (mul_eq_zero.mp (hφ_disj (by decide : (0 : Fin 3) ≠ 1) x₀)).resolve_left hφ_x₀.ne'
  let a₀ : SmoothForm I M ℝ k := SmoothForm.funSMulₗ (φ 0 - φ 1) μ₀.toSmoothForm
  let c₀ : SmoothForm I M ℝ k :=
    SmoothForm.funSMulₗ (φ 0 + φ 1 - (2 : ℝ) • φ 2) μ₀.toSmoothForm
  have ha₀ : IsProbTangent o a₀ := by
    rw [isProbTangent_iff]
    dsimp only [a₀]
    rw [integralTopForm_funSMulₗ_sub, hφ_int 0, hφ_int 1, sub_self]
  have hc₀ : IsProbTangent o c₀ := by
    rw [isProbTangent_iff]
    dsimp only [c₀]
    rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_add,
      integralTopForm_funSMulₗ_smul o (2 : ℝ) (φ 2), hφ_int 0, hφ_int 1, hφ_int 2]
    ring
  have ha₀_ne : a₀ ≠ 0 := by
    intro hz
    have hr := congrArg (fun u ↦ smoothTopFormRatio o u μ₀.toPositiveDensity x₀) hz
    rw [smoothTopFormRatio_funSMulₗ, smoothTopFormRatio_zero] at hr
    change φ 0 x₀ - φ 1 x₀ = 0 at hr
    rw [hφ₁_x₀, sub_zero] at hr
    exact hφ_x₀.ne' hr
  obtain ⟨dh, hdh⟩ := hderiv μ₀ a₀ ha₀
  have hdh0 : dh = 0 := hdh_zero a₀ ha₀ ha₀_ne hdh
  have htriple : (φ 0 - φ 1) * (φ 0 - φ 1) * (φ 0 + φ 1 - (2 : ℝ) • φ 2) =
      φ 0 * φ 0 * φ 0 + φ 1 * φ 1 * φ 1 := by
    ext x
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have h01 := hφ_disj (by decide : (0 : Fin 3) ≠ 1) x
    have h02 := hφ_disj (by decide : (0 : Fin 3) ≠ 2) x
    have h12 := hφ_disj (by decide : (1 : Fin 3) ≠ 2) x
    linear_combination (4 * φ 2 x - φ 0 x - φ 1 x) * h01 - 2 * φ 0 x * h02 - 2 * φ 1 x * h12
  have hT_pos : 0 < integralTopForm o (SmoothForm.funSMulₗ
      (smoothTopFormRatio o a₀ μ₀.toPositiveDensity *
        smoothTopFormRatio o a₀ μ₀.toPositiveDensity *
        smoothTopFormRatio o c₀ μ₀.toPositiveDensity) μ₀.toSmoothForm).1 := by
    dsimp only [a₀, c₀]
    rw [smoothTopFormRatio_funSMulₗ, smoothTopFormRatio_funSMulₗ, htriple]
    refine integralTopForm_funSMulₗ_pos μ₀.isPositive (fun x ↦ ?_) (x₀ := x₀) ?_
    · simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
      exact add_nonneg (mul_nonneg (mul_nonneg (hφ_nn 0 x) (hφ_nn 0 x)) (hφ_nn 0 x))
        (mul_nonneg (mul_nonneg (hφ_nn 1 x) (hφ_nn 1 x)) (hφ_nn 1 x))
    · simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
      have h0 : 0 < φ 0 x₀ * φ 0 x₀ * φ 0 x₀ := mul_pos (mul_pos hφ_x₀ hφ_x₀) hφ_x₀
      have h1_nonneg : 0 ≤ φ 1 x₀ * φ 1 x₀ * φ 1 x₀ :=
        mul_nonneg (mul_nonneg (hφ_nn 1 x₀) (hφ_nn 1 x₀)) (hφ_nn 1 x₀)
      linarith
  have hid := conformal_deriv_identity o hG hMC hconf μ₀ ha₀ ha₀ hc₀ hdh
  rw [hdh0, zero_mul, zero_add] at hid
  have hprod : α * h μ₀ = 0 := (mul_eq_zero.mp hid).resolve_right hT_pos.ne'
  exact h0 ((mul_eq_zero.mp hprod).resolve_right (hh_pos μ₀).ne')

/-- For $\alpha \notin \{-1, 0, 1\}$, $\overline{\nabla}^{(\alpha)}$ is a non-metric affine
connection on $\mathrm{Prob}(M)$: it is not the Levi-Civita connection of any Riemannian metric. -/
theorem not_isProbLeviCivita_probAlphaConn [NeZero k] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ}
    (hm1 : α ≠ -1) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    ¬ ∃ G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ,
      IsProbRiemannianMetric o G ∧ IsProbLeviCivita o G (probAlphaConn o α) := by
  rintro ⟨G, hG, hLC⟩
  exact not_isProbMetricCompatible_probAlphaConn o hm1 h0 h1
    ⟨G, hG, ((isProbLeviCivita_def _ _ _).mp hLC).2.2⟩

/-- Explicit Riemannian metric witnesses on $\mathrm{Prob}(M)$ whose Levi-Civita connection is
$\overline{\nabla}^{(\alpha)}$ for $\alpha \in \{-1, 0, 1\}$:
the restricted $\alpha$-Fisher–Rao metric for $\alpha \in \{-1, 0\}$ and $\tilde{G}^1$ for
$\alpha = 1$. -/
theorem alpha_metric_witnesses [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o) :
    (IsProbRiemannianMetric o (fun μ a b ↦
        alphaFisherRaoMetric o (-1) lam.toPositiveDensity μ.toPositiveDensity a b) ∧
      IsProbLeviCivita o (fun μ a b ↦
        alphaFisherRaoMetric o (-1) lam.toPositiveDensity μ.toPositiveDensity a b)
        (probAlphaConn o (-1))) ∧
    (IsProbRiemannianMetric o (fun μ a b ↦
        alphaFisherRaoMetric o 0 lam.toPositiveDensity μ.toPositiveDensity a b) ∧
      IsProbLeviCivita o (fun μ a b ↦
        alphaFisherRaoMetric o 0 lam.toPositiveDensity μ.toPositiveDensity a b)
        (probAlphaConn o 0)) ∧
    (IsProbRiemannianMetric o (probTildeG1Metric o lam) ∧
      IsProbLeviCivita o (probTildeG1Metric o lam) (probAlphaConn o 1)) :=
  ⟨⟨isProbRiemannianMetric_alphaFisherRao o (-1) lam.toPositiveDensity,
    isProbLeviCivita_probAlphaConn_neg_one o lam.toPositiveDensity⟩,
   ⟨isProbRiemannianMetric_alphaFisherRao o 0 lam.toPositiveDensity,
    isProbLeviCivita_probAlphaConn_zero o lam.toPositiveDensity⟩,
   ⟨isProbRiemannianMetric_probTildeG1Metric o lam,
    isProbLeviCivita_probTildeG1Metric_probAlphaConn_one o lam⟩⟩

/-- Metric-compatibility dichotomy on $\mathrm{Prob}(M)$: there exists a Riemannian metric on
$\mathrm{Prob}(M)$ compatible with $\overline{\nabla}^{(\alpha)}$ if and only if
$\alpha \in \{-1, 0, 1\}$. -/
theorem alpha_nonmetric_compatible_iff [NeZero k] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) :
    (∃ G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ,
      IsProbRiemannianMetric o G ∧ IsProbMetricCompatible o G (probAlphaConn o α)) ↔
      α = -1 ∨ α = 0 ∨ α = 1 := by
  constructor
  · intro hex
    by_contra hnot
    push Not at hnot
    exact not_isProbMetricCompatible_probAlphaConn o hnot.1 hnot.2.1 hnot.2.2 hex
  · intro hα
    obtain ⟨lam⟩ := exists_probabilityDensity o
    have hw := alpha_metric_witnesses o lam
    rcases hα with rfl | rfl | rfl
    · exact ⟨_, hw.1.1, ((isProbLeviCivita_def _ _ _).mp hw.1.2).2.2⟩
    · exact ⟨_, hw.2.1.1, ((isProbLeviCivita_def _ _ _).mp hw.2.1.2).2.2⟩
    · exact ⟨_, hw.2.2.1, ((isProbLeviCivita_def _ _ _).mp hw.2.2.2).2.2⟩

/-- Main theorem (Theorem 4.2 of `arXiv:2508.00371v1`): the $\alpha$-connection
$\overline{\nabla}^{(\alpha)}$ on $\mathrm{Prob}(M)$ is the Levi-Civita connection of a
Riemannian metric if and only if $\alpha \in \{-1, 0, 1\}$. -/
theorem alpha_nonmetric_iff [NeZero k] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) :
    (∃ G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ,
      IsProbRiemannianMetric o G ∧ IsProbLeviCivita o G (probAlphaConn o α)) ↔
      α = -1 ∨ α = 0 ∨ α = 1 := by
  constructor
  · intro ⟨G, hG, hLC⟩
    exact (alpha_nonmetric_compatible_iff o α).mp
      ⟨G, hG, ((isProbLeviCivita_def _ _ _).mp hLC).2.2⟩
  · intro hα
    obtain ⟨lam⟩ := exists_probabilityDensity o
    have hw := alpha_metric_witnesses o lam
    rcases hα with rfl | rfl | rfl
    · exact ⟨_, hw.1⟩
    · exact ⟨_, hw.2.1⟩
    · exact ⟨_, hw.2.2⟩

end MainNonmetricity

end Papers.arxiv_2508_00371

end
