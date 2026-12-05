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

public import PaperLib.Geometry.Manifold.FisherRao
public import PaperLib.Geometry.Manifold.PositiveDensity
public import Papers.arxiv_2508_00371.ProbCurvatureVecFields

/-!
# Induced $\alpha$-Fisher–Rao Connection and Curvature on $\mathrm{Prob}(M)$

The $G^\alpha$-orthogonal projection and induced Levi-Civita connection
$\tilde{\nabla}^{(\alpha)}$ of the restricted $\alpha$-Fisher–Rao metric on $\mathrm{Prob}(M)$,
Koszul uniqueness, and the Riemann curvature tensor $R^{(\alpha)}$ of
$\overline{\nabla}^{(\alpha)}$ on $\mathrm{Prob}(M)$, formalized under standard Lean axioms for
`arXiv:2508.00371v1` (`alpha_v2.tex`, Section 4.1).

Main declarations:
- `probOrthProjAlpha`, `alphaFisherRaoMetric_orthComplement_iff`: $G^\alpha$-orthogonal
  projection and orthogonal complement of $T_\mu \mathrm{Prob}(M)$.
- `probInducedAlphaFRConn`, `isProbLeviCivita_probInducedAlphaFRConn`,
  `probInducedAlphaFRConn_eq_probAlphaConn_iff`: induced Levi-Civita connection of $G^\alpha$
  on $\mathrm{Prob}(M)$ and its coincidence with $\overline{\nabla}^{(\alpha)}$ iff
  $\alpha \in \{0, -1\}$.
- `densCurvature_densAlphaConn`, `probCurvature_probAlphaConn`: flatness of $\nabla^{(\alpha)}$
  on $\mathrm{Dens}_+(M)$ and the curvature formula for $\overline{\nabla}^{(\alpha)}$ on
  $\mathrm{Prob}(M)$.

Source correspondence (`arXiv:2508.00371v1`, `alpha_v2.tex`):
- `\label{thm:geo_alphaFR_prob}` -> `probInducedAlphaFRConn`,
  `isProbLeviCivita_probInducedAlphaFRConn`, `probInducedAlphaFRConn_eq_probAlphaConn_iff`
- `\label{prop:alpha-curvature}` -> `probCurvature_probAlphaConn`,
  `probCurvature_probAlphaConn_pm_one`, `probCurvature_probAlphaConn_neg`,
  `fisherRaoMetric_probCurvature_zero_eq_quarter`

Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section AlphaFisherRaoAndInducedConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_add_apply (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A + B).1 x v = A.1 x v + B.1 x v := by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_smul_apply (r : ℝ) (A : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (r • A).1 x v = r * A.1 x v := by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_sub_apply (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A - B).1 x v = A.1 x v - B.1 x v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B, smoothForm_add_apply, smoothForm_smul_apply]
  ring

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_zero_apply (x : M) (v : Fin k → TangentSpace I x) :
    (0 : SmoothForm I M ℝ k).1 x v = 0 :=
  rfl

private lemma hasSmoothFormDerivAt_of_hasDensDirDerivAt [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o b μ a w) :
    HasSmoothFormDerivAt (fun t ↦ b (densRay o μ a t)) w 0 :=
  (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ _ _ _).mpr
    ((hasDensDirDerivAt_iff_smoothTopFormRatio o μ _ _ _ _).mp h)

private lemma funSMulₗ_ratio_comm [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (A B : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (smoothTopFormRatio o A μ) B =
      SmoothForm.funSMulₗ (smoothTopFormRatio o B μ) A := by
  ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply]
  have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o A μ x) v
  have hb := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o B μ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at ha hb
  rw [← hb, ← ha]
  ring

private lemma integralTopForm_funSMulₗ_ratio [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (A B : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ (smoothTopFormRatio o A μ) B).1 =
      fisherRaoMetric o μ A B := by
  rw [fisherRaoMetric_def]
  congr 1; ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]
  have hb := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o B μ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hb
  rw [hb]

private lemma integralTopForm_funSMulₗ_ratio_triple [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (A B C : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ
      (smoothTopFormRatio o A μ * smoothTopFormRatio o B μ) C).1 =
      fisherRaoMetric o μ A (SmoothForm.funSMulₗ (smoothTopFormRatio o B μ) C) := by
  rw [fisherRaoMetric_def]
  congr 1; ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
    Pi.mul_apply, Pi.mul_apply, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul,
    Pi.mul_apply]
  have hc := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o C μ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hc
  rw [← hc]
  ring

/-- Time derivative of the $\alpha$-Fisher–Rao metric along smooth density and form curves. -/
theorem hasDerivAt_alphaFisherRaoMetric [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {μ : ℝ → PositiveDensity o} {A B : ℝ → SmoothForm I M ℝ k}
    {μ' A' B' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ_fam : IsSmoothDensFamilyAt o μ t₀)
    (hA_fam : IsSmoothFormFamilyAt o A t₀) (hB_fam : IsSmoothFormFamilyAt o B t₀)
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) (hB : HasSmoothFormDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ alphaFisherRaoMetric o α lam (μ t) (A t) (B t))
      (alphaFisherRaoMetric o α lam (μ t₀) A' (B t₀) +
        alphaFisherRaoMetric o α lam (μ t₀) (A t₀) B' -
        (α + 1) * alphaFisherRaoMetric o α lam (μ t₀)
          (SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀)) (A t₀)) (B t₀))
      t₀ := by
  let C : ℝ → SmoothForm I M ℝ k :=
    fun t ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A t) lam) (B t)
  have hC_fam : IsSmoothFormFamilyAt o C t₀ :=
    hA_fam.funSMulₗ_ratio_mul hB_fam ((isSmoothDensFamilyAt_def o _ t₀).mpr
      (isSmoothFormFamilyAt_const o lam lam.toSmoothForm t₀))
  have hC_d : HasSmoothFormDerivAt C
      (SmoothForm.funSMulₗ (smoothTopFormRatio o A' lam) (B t₀) +
        SmoothForm.funSMulₗ (smoothTopFormRatio o (A t₀) lam) B') t₀ := by
    have hlam_d : HasSmoothFormDerivAt (fun _ : ℝ ↦ lam.toSmoothForm) 0 t₀ := by
      rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam]
      intro x
      simpa [smoothTopFormRatio_self, smoothTopFormRatio_zero] using hasDerivAt_const t₀ (1 : ℝ)
    have hr := hasSmoothFormDerivAt_funSMulₗ_ratio o (μ := fun _ ↦ lam) hlam_d hA hB
    have hsub0 :
        SmoothForm.funSMulₗ (smoothTopFormRatio o A' lam) (B t₀) +
          SmoothForm.funSMulₗ (smoothTopFormRatio o (A t₀) lam) B' -
          SmoothForm.funSMulₗ
            (smoothTopFormRatio o (A t₀) lam * smoothTopFormRatio o (B t₀) lam) 0 =
        SmoothForm.funSMulₗ (smoothTopFormRatio o A' lam) (B t₀) +
          SmoothForm.funSMulₗ (smoothTopFormRatio o (A t₀) lam) B' := by
      ext x v
      rw [smoothForm_sub_apply, funSMulₗ_apply, smoothForm_zero_apply, mul_zero, sub_zero]
    rwa [hsub0] at hr
  have hfam := hμ_fam.funSMulₗ_rpow_ratio hC_fam lam (-α - 1)
  have hd_form := hasSmoothFormDerivAt_rpow_ratio o lam (-α - 1) hμ hC_d
  have heq : (fun t ↦ alphaFisherRaoMetric o α lam (μ t) (A t) (B t)) =
      fun t ↦ integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o (μ t).toSmoothForm lam)
          (fun x ↦ smoothTopFormRatio_pos o (μ t) lam x) (-α - 1)) (C t)).1 := by
    ext t
    rw [alphaFisherRaoMetric_def]
    congr 1; ext x v
    simp only [C, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply, mul_assoc]
    have hbv := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (B t) lam x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hbv
    rw [hbv]
  rw [heq]
  refine (hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt hfam hd_form).congr_deriv ?_
  let r₀ := smoothRpow (smoothTopFormRatio o (μ t₀).toSmoothForm lam)
    (fun x ↦ smoothTopFormRatio_pos o (μ t₀) lam x) (-α - 1)
  let h1 := SmoothForm.funSMulₗ r₀
    (SmoothForm.funSMulₗ (smoothTopFormRatio o A' lam) (B t₀))
  let h2 := SmoothForm.funSMulₗ r₀
    (SmoothForm.funSMulₗ (smoothTopFormRatio o (A t₀) lam) B')
  let h3 := SmoothForm.funSMulₗ r₀
    (SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀)) (C t₀))
  have hsplit : SmoothForm.funSMulₗ r₀
      ((-α - 1) • SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀)) (C t₀) +
        (SmoothForm.funSMulₗ (smoothTopFormRatio o A' lam) (B t₀) +
          SmoothForm.funSMulₗ (smoothTopFormRatio o (A t₀) lam) B')) =
      (-α - 1) • h3 + (h1 + h2) := by
    ext x w
    simp only [smoothForm_add_apply, smoothForm_smul_apply, funSMulₗ_apply, h1, h2, h3]
    ring
  rw [hsplit, SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (((-α - 1) • h3).isSmoothForm.of_le (by simp))
      ((h1 + h2).isSmoothForm.of_le (by simp)),
    SmoothForm.smul_toRoughForm, integralTopForm_smul, SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (h1.isSmoothForm.of_le (by simp))
      (h2.isSmoothForm.of_le (by simp))]
  have hs (X Y : SmoothForm I M ℝ k) :
      integralTopForm o (SmoothForm.funSMulₗ r₀
        (SmoothForm.funSMulₗ (smoothTopFormRatio o X lam) Y)).1 =
        alphaFisherRaoMetric o α lam (μ t₀) X Y := by
    rw [alphaFisherRaoMetric_def]
    congr 1; ext x w
    simp only [r₀, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply, mul_assoc]
    have hyv := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o Y lam x) w
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hyv
    rw [hyv]
  have hs3 : integralTopForm o h3.1 =
      alphaFisherRaoMetric o α lam (μ t₀)
        (SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀)) (A t₀)) (B t₀) := by
    rw [alphaFisherRaoMetric_def]
    congr 1; ext x w
    have hy := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (B t₀) lam x) w
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hy
    simp only [h3, C, funSMulₗ_apply, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul,
      Pi.mul_apply, r₀]
    rw [← hy]
    ring
  have h1' : integralTopForm o h1.1 = alphaFisherRaoMetric o α lam (μ t₀) A' (B t₀) := hs A' (B t₀)
  have h2' : integralTopForm o h2.1 = alphaFisherRaoMetric o α lam (μ t₀) (A t₀) B' := hs (A t₀) B'
  rw [h1', h2', hs3]
  ring

/-- The $\alpha$-connection `densAlphaConn o α` is metric compatible with `alphaFisherRaoMetric`. -/
theorem isDensMetricCompatible_densAlphaConn [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    IsDensMetricCompatible o (alphaFisherRaoMetric o α lam) (densAlphaConn o α) := by
  rw [isDensMetricCompatible_def]
  intro a b c ha hb hc μ
  have hray : IsSmoothDensFamilyAt o (densRay o μ (a μ)) 0 :=
    (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ (a μ))
  have hd := hasDerivAt_alphaFisherRaoMetric o α lam hray (hb.smooth_comp _ 0 hray)
    (hc.smooth_comp _ 0 hray)
    (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ (a μ)))
    (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hb.hasDensDirDerivAt μ (a μ)))
    (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hc.hasDensDirDerivAt μ (a μ)))
  refine hd.congr_deriv ?_
  rw [densRay_zero, densAlphaConn_def, densAlphaConn_def]
  have hneg (X Y : SmoothForm I M ℝ k) :
      alphaFisherRaoMetric o α lam μ (-X) Y = -alphaFisherRaoMetric o α lam μ X Y := by
    rw [← neg_one_smul ℝ X, alphaFisherRaoMetric_smul_left, neg_one_mul]
  have hneg_r (X Y : SmoothForm I M ℝ k) :
      alphaFisherRaoMetric o α lam μ X (-Y) = -alphaFisherRaoMetric o α lam μ X Y := by
    rw [alphaFisherRaoMetric_symm, hneg, alphaFisherRaoMetric_symm]
  have hcomm : alphaFisherRaoMetric o α lam μ (b μ)
      (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ) (c μ)) =
      alphaFisherRaoMetric o α lam μ
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ) (b μ)) (c μ) := by
    rw [alphaFisherRaoMetric_def, alphaFisherRaoMetric_def]
    refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
    simp only [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply]
    ring
  simp_rw [sub_eq_add_neg]
  rw [alphaFisherRaoMetric_add_left, alphaFisherRaoMetric_add_right, hneg, hneg_r,
    alphaFisherRaoMetric_smul_left, alphaFisherRaoMetric_smul_right, hcomm]
  ring

/-- The $G^\alpha_\mu$-orthogonal projection onto $T_\mu \mathrm{Prob}(M)$, mapping
$w \mapsto w - \frac{\int_M w}{\int_M (\mu/\lambda)^{\alpha+1}\lambda}
(\mu/\lambda)^{\alpha+1}\lambda$. -/
def probOrthProjAlpha [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (w : SmoothForm I M ℝ k) : SmoothForm I M ℝ k :=
  let wα : SmoothForm I M ℝ k := SmoothForm.funSMulₗ
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm
  w - (integralTopForm o w.1 / integralTopForm o wα.1) • wα

theorem probOrthProjAlpha_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (w : SmoothForm I M ℝ k) :
    probOrthProjAlpha o α lam μ w =
      let wα : SmoothForm I M ℝ k := SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm
      w - (integralTopForm o w.1 / integralTopForm o wα.1) • wα := (rfl)

private lemma integralTopForm_rpow_alpha_pos [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o) :
    0 < integralTopForm o (SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm).1 := by
  refine integralTopForm_funSMulₗ_pos lam.isPositive (fun x ↦ ?_)
    (x₀ := Classical.arbitrary M) ?_
  · rw [smoothRpow_apply]
    exact (Real.rpow_pos_of_pos (smoothTopFormRatio_pos o μ lam x) (α + 1)).le
  · rw [smoothRpow_apply]
    exact Real.rpow_pos_of_pos (smoothTopFormRatio_pos o μ lam _) (α + 1)

/-- The $G^\alpha$-orthogonal projection always lands in $T_\mu \mathrm{Prob}(M)$. -/
theorem isProbTangent_probOrthProjAlpha [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (w : SmoothForm I M ℝ k) : IsProbTangent o (probOrthProjAlpha o α lam μ w) := by
  rw [probOrthProjAlpha_def, isProbTangent_iff]
  set wα := SmoothForm.funSMulₗ
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm
  have hpos : integralTopForm o wα.1 ≠ 0 := (integralTopForm_rpow_alpha_pos o α lam μ).ne'
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ((integralTopForm o w.1 / integralTopForm o wα.1) • wα),
    SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (w.isSmoothForm.of_le (by simp))
      (((-1 : ℝ) • ((integralTopForm o w.1 / integralTopForm o wα.1) • wα)).isSmoothForm.of_le
        (by simp)),
    SmoothForm.smul_toRoughForm, integralTopForm_smul, SmoothForm.smul_toRoughForm,
    integralTopForm_smul]
  field_simp [hpos]
  ring

theorem probOrthProjAlpha_of_isProbTangent [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) {w : SmoothForm I M ℝ k} (hw : IsProbTangent o w) :
    probOrthProjAlpha o α lam μ w = w := by
  rw [probOrthProjAlpha_def, (isProbTangent_iff o w).mp hw]
  dsimp only
  rw [zero_div, zero_smul, sub_zero]

/-- Any scalar multiple of $(\mu/\lambda)^{\alpha+1}\lambda$ is $G^\alpha_\mu$-orthogonal to
$T_\mu \mathrm{Prob}(M)$. -/
theorem alphaFisherRaoMetric_rpow_orth [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (C : ℝ) {δ : SmoothForm I M ℝ k}
    (hδ : IsProbTangent o δ) :
    alphaFisherRaoMetric o α lam μ
      (C • SmoothForm.funSMulₗ (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm) δ = 0 := by
  rw [alphaFisherRaoMetric_smul_left, alphaFisherRaoMetric_def]
  have heq : integralTopForm o (SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ lam) (-α - 1) *
        smoothTopFormRatio o (SmoothForm.funSMulₗ
          (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
            (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm) lam *
        smoothTopFormRatio o δ lam) lam.toSmoothForm).1 = integralTopForm o δ.1 := by
    have hfun : SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) (-α - 1) *
          smoothTopFormRatio o (SmoothForm.funSMulₗ
            (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
              (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm) lam *
          smoothTopFormRatio o δ lam) lam.toSmoothForm = δ := by
      ext x v
      rw [funSMulₗ_apply]
      simp only [smoothTopFormRatio_funSMulₗ, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]
      have hpos := smoothTopFormRatio_pos o μ lam x
      have hr : (smoothTopFormRatio o μ.toSmoothForm lam x) ^ (-α - 1) *
          (smoothTopFormRatio o μ.toSmoothForm lam x) ^ (α + 1) = 1 := by
        rw [← Real.rpow_add hpos]
        have h0 : (-α - 1) + (α + 1) = 0 := by ring
        rw [h0, Real.rpow_zero]
      have hd := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o δ lam x) v
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hd
      rw [hr, one_mul, hd]
    rw [hfun]
  rw [heq, (isProbTangent_iff o δ).mp hδ, mul_zero]

/-- Orthogonality of the projection residual $w - P_\mu^\alpha(w)$ to $T_\mu \mathrm{Prob}(M)$. -/
theorem alphaFisherRaoMetric_probOrthProjAlpha_sub_eq_zero [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (w : SmoothForm I M ℝ k) {δ : SmoothForm I M ℝ k} (hδ : IsProbTangent o δ) :
    alphaFisherRaoMetric o α lam μ (w - probOrthProjAlpha o α lam μ w) δ = 0 := by
  have heq : w - probOrthProjAlpha o α lam μ w =
      (integralTopForm o w.1 / integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm).1) •
      SmoothForm.funSMulₗ (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm := by
    rw [probOrthProjAlpha_def]
    dsimp only
    rw [sub_sub_cancel]
  rw [heq]
  exact alphaFisherRaoMetric_rpow_orth o α lam μ _ hδ

/-- Characterization of the $G^\alpha_\mu$-orthogonal complement of $T_\mu \mathrm{Prob}(M)$. -/
theorem alphaFisherRaoMetric_orthComplement_iff [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    (∀ δ, IsProbTangent o δ → alphaFisherRaoMetric o α lam μ a δ = 0) ↔
      ∃ C : ℝ, a = C • SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) (α + 1)) lam.toSmoothForm := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ δ hδ ↦ hC ▸ alphaFisherRaoMetric_rpow_orth o α lam μ C hδ⟩
  have hproj : IsProbTangent o (probOrthProjAlpha o α lam μ a) :=
    isProbTangent_probOrthProjAlpha o α lam μ a
  have hdiff_orth : alphaFisherRaoMetric o α lam μ
      (probOrthProjAlpha o α lam μ a) (probOrthProjAlpha o α lam μ a) = 0 := by
    have h0 := h (probOrthProjAlpha o α lam μ a) hproj
    have h1 := alphaFisherRaoMetric_probOrthProjAlpha_sub_eq_zero o α lam μ a hproj
    have hsub : probOrthProjAlpha o α lam μ a = a - (a - probOrthProjAlpha o α lam μ a) := by
      abel
    calc alphaFisherRaoMetric o α lam μ (probOrthProjAlpha o α lam μ a)
          (probOrthProjAlpha o α lam μ a)
        = alphaFisherRaoMetric o α lam μ (a - (a - probOrthProjAlpha o α lam μ a))
            (probOrthProjAlpha o α lam μ a) := by rw [← hsub]
      _ = alphaFisherRaoMetric o α lam μ a (probOrthProjAlpha o α lam μ a) -
            alphaFisherRaoMetric o α lam μ (a - probOrthProjAlpha o α lam μ a)
              (probOrthProjAlpha o α lam μ a) := by
          rw [sub_eq_add_neg, ← neg_one_smul ℝ (a - probOrthProjAlpha o α lam μ a),
            alphaFisherRaoMetric_add_left, alphaFisherRaoMetric_smul_left]
          ring
      _ = 0 := by rw [h0, h1, sub_zero]
  have hp0 : probOrthProjAlpha o α lam μ a = 0 :=
    (alphaFisherRaoMetric_self_eq_zero_iff o α lam μ _).mp hdiff_orth
  rw [probOrthProjAlpha_def] at hp0
  exact ⟨_, sub_eq_zero.mp hp0⟩

@[simp, grind =]
theorem probOrthProjAlpha_zero [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) (μ : ProbabilityDensity o) (w : SmoothForm I M ℝ k) :
    probOrthProjAlpha o 0 lam μ.toPositiveDensity w =
      w - (integralTopForm o w.1) • μ.toSmoothForm := by
  rw [probOrthProjAlpha_def]
  have hw0 : SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ.toPositiveDensity lam) (0 + 1)) lam.toSmoothForm =
      μ.toSmoothForm := by
    ext x v
    rw [funSMulₗ_apply, smoothRpow_apply, zero_add, Real.rpow_one]
    have hm := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o μ.toSmoothForm lam x) v
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using hm
  dsimp only
  rw [hw0, μ.integral_eq_one, div_one]

/-- For $\alpha = 0$, the Fisher–Rao orthogonal projection of $\nabla^{(\alpha)}_A B$ recovers
$\overline{\nabla}^{(\alpha)}_a b$. -/
theorem probOrthProjAlpha_zero_densAlphaConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    probOrthProjAlpha o 0 lam μ.toPositiveDensity
        (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) μ.toPositiveDensity) =
      probAlphaConn o α a b ha μ := by
  rw [probOrthProjAlpha_zero, probAlphaConn_eq_densAlphaConn_add]
  have hint : integralTopForm o
      (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize)
        μ.toPositiveDensity).1 =
      -((1 + α) / 2 * fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ)) := by
    have ha_eq : a μ.toPositiveDensity.normalize = a μ := by
      rw [ProbabilityDensity.normalize_toPositiveDensity]
    have hb_eq : b μ.toPositiveDensity.normalize = b μ := by
      rw [ProbabilityDensity.normalize_toPositiveDensity]
    rw [densAlphaConn_def, ha_eq, hb_eq,
      ← probDirDeriv_eq_densDirDeriv_normalize o b μ (a μ) (ha μ)]
    let d := probDirDeriv o b μ (a μ) (ha μ)
    let q := SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ)
    have hd0 : integralTopForm o d.1 = 0 :=
      (isProbTangent_iff o _).mp (isProbTangent_probDirDeriv o hb μ (ha μ))
    have hq : integralTopForm o q.1 = fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) :=
      integralTopForm_funSMulₗ_ratio o μ.toPositiveDensity (a μ) (b μ)
    change integralTopForm o (d - ((1 + α) / 2) • q).1 = _
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (((1 + α) / 2) • q), SmoothForm.add_toRoughForm,
      integralTopForm_add_of_compactSpace o (d.isSmoothForm.of_le (by simp))
        (((-1 : ℝ) • ((1 + α) / 2) • q).isSmoothForm.of_le (by simp)),
      SmoothForm.smul_toRoughForm, integralTopForm_smul, SmoothForm.smul_toRoughForm,
      integralTopForm_smul, hd0, hq]
    ring
  rw [hint, neg_smul, sub_neg_eq_add]

/-- Induced connection $\tilde{\nabla}^{(\alpha)}$ of the $\alpha$-Fisher–Rao metric on
$\mathrm{Prob}(M)$:
$\tilde{\nabla}_a b = Db.a - \frac{\alpha+1}{2}\left(\frac{a}{\mu}b -
\frac{\int \frac{a}{\mu}\frac{b}{\mu}\mu}{\int (\mu/\lambda)^{\alpha+1}\lambda}
(\mu/\lambda)^{\alpha+1}\lambda\right)$. -/
def probInducedAlphaFRConn [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (μ : ProbabilityDensity o) :
    SmoothForm I M ℝ k :=
  probDirDeriv o b μ (a μ) (ha μ) - ((1 + α) / 2) •
    probOrthProjAlpha o α lam μ.toPositiveDensity
      (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ))

theorem probInducedAlphaFRConn_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (μ : ProbabilityDensity o) :
    probInducedAlphaFRConn o α lam a b ha μ =
      probDirDeriv o b μ (a μ) (ha μ) - ((1 + α) / 2) •
        probOrthProjAlpha o α lam μ.toPositiveDensity
          (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ)) := (rfl)

theorem probInducedAlphaFRConn_eq_formula [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (μ : ProbabilityDensity o) :
    probInducedAlphaFRConn o α lam a b ha μ =
      let wα : SmoothForm I M ℝ k := SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ.toPositiveDensity lam) (α + 1)) lam.toSmoothForm
      probDirDeriv o b μ (a μ) (ha μ) - ((1 + α) / 2) •
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ) -
          (fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) / integralTopForm o wα.1) • wα) := by
  rw [probInducedAlphaFRConn_def, probOrthProjAlpha_def,
    integralTopForm_funSMulₗ_ratio o μ.toPositiveDensity (a μ) (b μ)]

theorem probInducedAlphaFRConn_eq_probOrthProjAlpha [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    probInducedAlphaFRConn o α lam a b ha μ =
      probOrthProjAlpha o α lam μ.toPositiveDensity
        (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize)
          μ.toPositiveDensity) := by
  have ha_eq : a μ.toPositiveDensity.normalize = a μ := by
    rw [ProbabilityDensity.normalize_toPositiveDensity]
  have hb_eq : b μ.toPositiveDensity.normalize = b μ := by
    rw [ProbabilityDensity.normalize_toPositiveDensity]
  rw [probInducedAlphaFRConn_def, densAlphaConn_def, ha_eq, hb_eq,
    ← probDirDeriv_eq_densDirDeriv_normalize o b μ (a μ) (ha μ)]
  let d := probDirDeriv o b μ (a μ) (ha μ)
  let q := SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ)
  set wα := SmoothForm.funSMulₗ
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ.toPositiveDensity lam) (α + 1)) lam.toSmoothForm
  have hd0 : integralTopForm o d.1 = 0 :=
    (isProbTangent_iff o _).mp (isProbTangent_probDirDeriv o hb μ (ha μ))
  change d - ((1 + α) / 2) • probOrthProjAlpha o α lam μ.toPositiveDensity q =
    probOrthProjAlpha o α lam μ.toPositiveDensity (d - ((1 + α) / 2) • q)
  rw [probOrthProjAlpha_def, probOrthProjAlpha_def,
    sub_eq_add_neg d (((1 + α) / 2) • q), ← neg_one_smul ℝ (((1 + α) / 2) • q),
    SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (d.isSmoothForm.of_le (by simp))
      (((-1 : ℝ) • ((1 + α) / 2) • q).isSmoothForm.of_le (by simp)),
    SmoothForm.smul_toRoughForm, integralTopForm_smul, SmoothForm.smul_toRoughForm,
    integralTopForm_smul, hd0, zero_add]
  ext x v
  simp only [smoothForm_add_apply, smoothForm_sub_apply, smoothForm_smul_apply]
  ring

theorem isProbTangent_probInducedAlphaFRConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    IsProbTangent o (probInducedAlphaFRConn o α lam a b ha μ) := by
  rw [probInducedAlphaFRConn_eq_probOrthProjAlpha o α lam ha hb μ]
  exact isProbTangent_probOrthProjAlpha o α lam μ.toPositiveDensity _

/-- Restriction of the $\alpha$-Fisher–Rao metric to $\mathrm{Prob}(M)$ is a Riemannian metric. -/
theorem isProbRiemannianMetric_alphaFisherRao [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    IsProbRiemannianMetric o
      (fun μ a b ↦ alphaFisherRaoMetric o α lam μ.toPositiveDensity a b) where
  symm μ := alphaFisherRaoMetric_symm o α lam μ.toPositiveDensity
  add_left μ := alphaFisherRaoMetric_add_left o α lam μ.toPositiveDensity
  smul_left μ := alphaFisherRaoMetric_smul_left o α lam μ.toPositiveDensity
  pos_def μ _ _ ha := alphaFisherRaoMetric_self_pos o α lam μ.toPositiveDensity ha
  contDiffAt_plane μ a b ha hb u v hu hv := by
    have hpl : IsSmoothDensFamilyAt o
        (fun p : ℝ × ℝ ↦ (probPlane o μ a b ha hb p.1 p.2).toPositiveDensity) (0, 0) :=
      isSmoothDensFamilyAt_probPlane o μ a b ha hb
    have hu_fam : IsSmoothFormFamilyAt o
        (fun p : ℝ × ℝ ↦ u (probPlane o μ a b ha hb p.1 p.2)) (0, 0) := by
      have heq : (fun p : ℝ × ℝ ↦ u (probPlane o μ a b ha hb p.1 p.2)) =
          fun p ↦ u (probPlane o μ a b ha hb p.1 p.2).toPositiveDensity.normalize := by
        ext p x w; rw [ProbabilityDensity.normalize_toPositiveDensity]
      rw [heq]
      exact hu.smooth_normalize.smooth_comp _ (0, 0) hpl
    have hv_fam : IsSmoothFormFamilyAt o
        (fun p : ℝ × ℝ ↦ v (probPlane o μ a b ha hb p.1 p.2)) (0, 0) := by
      have heq : (fun p : ℝ × ℝ ↦ v (probPlane o μ a b ha hb p.1 p.2)) =
          fun p ↦ v (probPlane o μ a b ha hb p.1 p.2).toPositiveDensity.normalize := by
        ext p x w; rw [ProbabilityDensity.normalize_toPositiveDensity]
      rw [heq]
      exact hv.smooth_normalize.smooth_comp _ (0, 0) hpl
    exact hpl.contDiffAt_alphaFisherRaoMetric α lam hu_fam hv_fam

theorem isProbTorsionFree_probInducedAlphaFRConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    IsProbTorsionFree o (probInducedAlphaFRConn o α lam) := by
  rw [isProbTorsionFree_def]
  intro a b ha hb μ
  rw [probInducedAlphaFRConn_def, probInducedAlphaFRConn_def, probLieBracket_def,
    funSMulₗ_ratio_comm o μ.toPositiveDensity (a μ) (b μ)]
  abel

theorem isProbMetricCompatible_probInducedAlphaFRConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    IsProbMetricCompatible o (fun μ a b ↦ alphaFisherRaoMetric o α lam μ.toPositiveDensity a b)
      (probInducedAlphaFRConn o α lam) := by
  rw [isProbMetricCompatible_def]
  intro a b c ha hb hc μ
  have hcompat :=
    (isDensMetricCompatible_def _ _ _).mp (isDensMetricCompatible_densAlphaConn o α lam)
      (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) (fun ν ↦ c ν.normalize)
      ha.smooth_normalize hb.smooth_normalize hc.smooth_normalize μ.toPositiveDensity
  have hcurve : (fun t ↦ alphaFisherRaoMetric o α lam
      (densRay o μ.toPositiveDensity (a μ) t) (b (densRay o μ.toPositiveDensity (a μ) t).normalize)
      (c (densRay o μ.toPositiveDensity (a μ) t).normalize)) =
      fun t ↦ alphaFisherRaoMetric o α lam
        (probRay o μ (a μ) (ha.isProbTangent μ) t).toPositiveDensity
        (b (probRay o μ (a μ) (ha.isProbTangent μ) t))
        (c (probRay o μ (a μ) (ha.isProbTangent μ) t)) := by
    ext t
    rw [toPositiveDensity_probRay o μ (a μ) (ha.isProbTangent μ) t,
      normalize_densRay_prob o μ (a μ) (ha.isProbTangent μ) t]
  have hcompat' : HasDerivAt
      (fun t ↦ alphaFisherRaoMetric o α lam (densRay o μ.toPositiveDensity (a μ) t)
        (b (densRay o μ.toPositiveDensity (a μ) t).normalize)
        (c (densRay o μ.toPositiveDensity (a μ) t).normalize))
      (alphaFisherRaoMetric o α lam μ.toPositiveDensity
          (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) μ.toPositiveDensity)
          (c μ) +
        alphaFisherRaoMetric o α lam μ.toPositiveDensity (b μ)
          (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ c ν.normalize)
            μ.toPositiveDensity)) 0 := by
    simpa only [ProbabilityDensity.normalize_toPositiveDensity] using hcompat
  rw [hcurve] at hcompat'
  refine hcompat'.congr_deriv ?_
  have hb_orth := alphaFisherRaoMetric_probOrthProjAlpha_sub_eq_zero o α lam μ.toPositiveDensity
    (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) μ.toPositiveDensity)
    (hc.isProbTangent μ)
  have hc_orth := alphaFisherRaoMetric_probOrthProjAlpha_sub_eq_zero o α lam μ.toPositiveDensity
    (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ c ν.normalize) μ.toPositiveDensity)
    (hb.isProbTangent μ)
  rw [← probInducedAlphaFRConn_eq_probOrthProjAlpha o α lam ha.isProbTangent hb μ] at hb_orth
  rw [← probInducedAlphaFRConn_eq_probOrthProjAlpha o α lam ha.isProbTangent hc μ] at hc_orth
  have hb_eq : alphaFisherRaoMetric o α lam μ.toPositiveDensity
      (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) μ.toPositiveDensity)
      (c μ) =
      alphaFisherRaoMetric o α lam μ.toPositiveDensity
        (probInducedAlphaFRConn o α lam a b ha.isProbTangent μ) (c μ) := by
    have hadd : densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize)
        μ.toPositiveDensity =
        (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ b ν.normalize) μ.toPositiveDensity -
          probInducedAlphaFRConn o α lam a b ha.isProbTangent μ) +
        probInducedAlphaFRConn o α lam a b ha.isProbTangent μ := by abel
    rw [hadd, alphaFisherRaoMetric_add_left, hb_orth, zero_add]
  have hc_eq : alphaFisherRaoMetric o α lam μ.toPositiveDensity (b μ)
      (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ c ν.normalize) μ.toPositiveDensity) =
      alphaFisherRaoMetric o α lam μ.toPositiveDensity (b μ)
        (probInducedAlphaFRConn o α lam a c ha.isProbTangent μ) := by
    have hadd : densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ c ν.normalize)
        μ.toPositiveDensity =
        (densAlphaConn o α (fun ν ↦ a ν.normalize) (fun ν ↦ c ν.normalize) μ.toPositiveDensity -
          probInducedAlphaFRConn o α lam a c ha.isProbTangent μ) +
        probInducedAlphaFRConn o α lam a c ha.isProbTangent μ := by abel
    rw [hadd, alphaFisherRaoMetric_add_right, alphaFisherRaoMetric_symm o α lam _ (b μ),
      hc_orth, zero_add, alphaFisherRaoMetric_symm]
  rw [hb_eq, hc_eq]

/-- `probInducedAlphaFRConn o α lam` is the Levi-Civita connection of the restricted
$\alpha$-Fisher–Rao metric on $\mathrm{Prob}(M)$. -/
theorem isProbLeviCivita_probInducedAlphaFRConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    IsProbLeviCivita o (fun μ a b ↦ alphaFisherRaoMetric o α lam μ.toPositiveDensity a b)
      (probInducedAlphaFRConn o α lam) :=
  (isProbLeviCivita_def _ _ _).mpr
    ⟨fun _ _ ha hb μ ↦ isProbTangent_probInducedAlphaFRConn o α lam ha.isProbTangent hb μ,
      isProbTorsionFree_probInducedAlphaFRConn o α lam,
      isProbMetricCompatible_probInducedAlphaFRConn o α lam⟩

/-- Koszul uniqueness of the Levi-Civita connection for any Riemannian metric on
$\mathrm{Prob}(M)$. -/
theorem IsProbLeviCivita.unique [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsProbRiemannianMetric o G)
    {nabla₁ nabla₂ : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k}
    (h₁ : IsProbLeviCivita o G nabla₁) (h₂ : IsProbLeviCivita o G nabla₂)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    nabla₁ a b ha.isProbTangent μ = nabla₂ a b ha.isProbTangent μ := by
  rw [isProbLeviCivita_def, isProbTorsionFree_def, isProbMetricCompatible_def] at h₁ h₂
  let D (x y : ProbabilityDensity o → SmoothForm I M ℝ k)
      (hx : IsSmoothProbVecField o x) (_hy : IsSmoothProbVecField o y) : SmoothForm I M ℝ k :=
    nabla₁ x y hx.isProbTangent μ - nabla₂ x y hx.isProbTangent μ
  have hD_tan (x y : ProbabilityDensity o → SmoothForm I M ℝ k)
      (hx : IsSmoothProbVecField o x) (hy : IsSmoothProbVecField o y) :
      IsProbTangent o (D x y hx hy) :=
    (mem_probTangentSubmodule o _).mp ((probTangentSubmodule o).sub_mem
      ((mem_probTangentSubmodule o _).mpr (h₁.1 x y hx hy μ))
      ((mem_probTangentSubmodule o _).mpr (h₂.1 x y hx hy μ)))
  have hD_symm (x y : ProbabilityDensity o → SmoothForm I M ℝ k)
      (hx : IsSmoothProbVecField o x) (hy : IsSmoothProbVecField o y) :
      D x y hx hy = D y x hy hx := by
    have ht1 := h₁.2.1 x y hx hy μ
    have ht2 := h₂.2.1 x y hx hy μ
    have hdiff : nabla₁ x y hx.isProbTangent μ - nabla₁ y x hy.isProbTangent μ =
        nabla₂ x y hx.isProbTangent μ - nabla₂ y x hy.isProbTangent μ := ht1.trans ht2.symm
    change nabla₁ x y hx.isProbTangent μ - nabla₂ x y hx.isProbTangent μ =
      nabla₁ y x hy.isProbTangent μ - nabla₂ y x hy.isProbTangent μ
    rw [sub_eq_iff_eq_add] at hdiff ⊢
    rw [hdiff]
    abel
  have G_sub_left (μ₀ : ProbabilityDensity o) (u v w : SmoothForm I M ℝ k) :
      G μ₀ (u - v) w = G μ₀ u w - G μ₀ v w := by
    have hneg : G μ₀ (-v) w = -G μ₀ v w := by simpa using hG.smul_left μ₀ (-1) v w
    rw [sub_eq_add_neg, hG.add_left, hneg, sub_eq_add_neg]
  have G_sub_right (μ₀ : ProbabilityDensity o) (u v w : SmoothForm I M ℝ k) :
      G μ₀ u (v - w) = G μ₀ u v - G μ₀ u w := by
    rw [hG.symm, G_sub_left, hG.symm μ₀ u v, hG.symm μ₀ u w]
  have hcompat_eq (x y z : ProbabilityDensity o → SmoothForm I M ℝ k)
      (hx : IsSmoothProbVecField o x) (hy : IsSmoothProbVecField o y)
      (hz : IsSmoothProbVecField o z) :
      G μ (D x y hx hy) (z μ) + G μ (y μ) (D x z hx hz) = 0 := by
    have hd := (h₁.2.2 x y z hx hy hz μ).unique (h₂.2.2 x y z hx hy hz μ)
    dsimp only [D]
    rw [G_sub_left, G_sub_right]
    linarith
  let c₀ := D a b ha hb
  let c : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ c₀
  have hc : IsSmoothProbVecField o c := isSmoothProbVecField_const o c₀ (hD_tan a b ha hb)
  have he1 := hcompat_eq a b c ha hb hc
  have he2 := hcompat_eq b c a hb hc ha
  have he3 := hcompat_eq c a b hc ha hb
  rw [hD_symm a c ha hc, hG.symm μ (b μ) (D c a hc ha)] at he1
  rw [hD_symm b a hb ha, hG.symm μ (c μ) (D a b ha hb)] at he2
  rw [hD_symm c b hc hb, hG.symm μ (a μ) (D b c hb hc)] at he3
  have hcc : G μ c₀ c₀ = 0 := by
    change G μ (D a b ha hb) (c μ) = 0
    linarith
  have hc0 : c₀ = 0 := by_contra fun hne ↦ (hG.pos_def μ c₀ (hD_tan a b ha hb) hne).ne' hcc
  exact sub_eq_zero.mp hc0

theorem probInducedAlphaFRConn_eq_probAlphaConn_zero [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) :
    probInducedAlphaFRConn o 0 lam a b ha μ = probAlphaConn o 0 a b ha μ := by
  rw [probInducedAlphaFRConn_eq_probOrthProjAlpha o 0 lam ha hb μ]
  exact probOrthProjAlpha_zero_densAlphaConn o 0 lam ha hb μ

theorem probInducedAlphaFRConn_eq_probAlphaConn_neg_one [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (μ : ProbabilityDensity o) :
    probInducedAlphaFRConn o (-1) lam a b ha μ = probAlphaConn o (-1) a b ha μ := by
  rw [probInducedAlphaFRConn_def, probAlphaConn_def]
  have h0 : (1 + (-1 : ℝ)) / 2 = 0 := by ring
  simp only [h0, zero_smul, sub_zero]

/-- The induced connection $\tilde{\nabla}^{(\alpha)}$ coincides with $\overline{\nabla}^{(\alpha)}$
on $\mathrm{Prob}(M)$ if and only if $\alpha \in \{0, -1\}$. -/
theorem probInducedAlphaFRConn_eq_probAlphaConn_iff [NeZero k] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    (∀ (a b : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a),
      IsSmoothProbVecField o b → ∀ μ : ProbabilityDensity o,
        probInducedAlphaFRConn o α lam a b ha.isProbTangent μ =
          probAlphaConn o α a b ha.isProbTangent μ) ↔
      α = 0 ∨ α = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    rcases hne with ⟨hα0, hαm1⟩
    obtain ⟨η, hη_nonneg, hη_pos, hη_disj⟩ := exists_disjoint_pos_smoothBumps o 2
    obtain ⟨x₀, hx₀⟩ := hη_pos 0
    obtain ⟨x₁, hx₁⟩ := hη_pos 1
    have hx₀_zero : η 1 x₀ = 0 := by
      have hm := hη_disj (by decide : (0 : Fin 2) ≠ 1) x₀
      exact (mul_eq_zero.mp hm).resolve_left hx₀.ne'
    have hx₁_zero : η 0 x₁ = 0 := by
      have hm := hη_disj (by decide : (0 : Fin 2) ≠ 1) x₁
      exact (mul_eq_zero.mp hm).resolve_right hx₁.ne'
    let f₀ : C^∞⟮I, M; ℝ⟯ := 1 + η 0
    have hf₀_pos : ∀ x, 0 < f₀ x := fun x ↦ by
      simp only [f₀, ContMDiffMap.coe_add, ContMDiffMap.coe_one, Pi.add_apply, Pi.one_apply]
      linarith [hη_nonneg 0 x]
    let ν₀ : PositiveDensity o :=
      ⟨SmoothForm.funSMulₗ f₀ lam.toSmoothForm, lam.isPositive.funSMulₗ hf₀_pos⟩
    let μ : ProbabilityDensity o := ν₀.normalize
    let m₀ := integralTopForm o (SmoothForm.funSMulₗ (η 0) μ.toSmoothForm).1
    let m₁ := integralTopForm o (SmoothForm.funSMulₗ (η 1) μ.toSmoothForm).1
    have hm₀ : 0 < m₀ :=
      integralTopForm_funSMulₗ_pos μ.isPositive (hη_nonneg 0) (x₀ := x₀) hx₀
    have hm₁ : 0 < m₁ :=
      integralTopForm_funSMulₗ_pos μ.isPositive (hη_nonneg 1) (x₀ := x₁) hx₁
    let g : C^∞⟮I, M; ℝ⟯ := m₀⁻¹ • η 0 - m₁⁻¹ • η 1
    let v₀ : SmoothForm I M ℝ k := SmoothForm.funSMulₗ g μ.toSmoothForm
    have hv₀_tan : IsProbTangent o v₀ := by
      rw [isProbTangent_iff]
      simp only [v₀, g]
      rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul,
        integralTopForm_funSMulₗ_smul]
      change m₀⁻¹ * m₀ - m₁⁻¹ * m₁ = 0
      rw [inv_mul_cancel₀ hm₀.ne', inv_mul_cancel₀ hm₁.ne', sub_self]
    have hv₀_ne : v₀ ≠ 0 := by
      intro hz
      have hr := congrArg (fun u ↦ smoothTopFormRatio o u μ.toPositiveDensity x₀) hz
      rw [smoothTopFormRatio_funSMulₗ, smoothTopFormRatio_zero] at hr
      change m₀⁻¹ * η 0 x₀ - m₁⁻¹ * η 1 x₀ = 0 at hr
      rw [hx₀_zero, mul_zero, sub_zero] at hr
      exact (mul_pos (inv_pos.mpr hm₀) hx₀).ne' hr
    have hfr_pos : 0 < fisherRaoMetric o μ.toPositiveDensity v₀ v₀ :=
      fisherRaoMetric_self_pos o μ.toPositiveDensity hv₀_ne
    let a : ProbabilityDensity o → SmoothForm I M ℝ k := fun _ ↦ v₀
    have ha : IsSmoothProbVecField o a := isSmoothProbVecField_const o v₀ hv₀_tan
    have heq := h a a ha ha μ
    rw [probInducedAlphaFRConn_eq_formula, probAlphaConn_def] at heq
    set wα : SmoothForm I M ℝ k := SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ.toPositiveDensity lam) (α + 1)) lam.toSmoothForm
    have hcoeff : ((1 + α) / 2) *
        fisherRaoMetric o μ.toPositiveDensity v₀ v₀ ≠ 0 := by
      refine mul_ne_zero (div_ne_zero (fun h0 ↦ hαm1 (by linarith)) two_ne_zero) hfr_pos.ne'
    have hw_eq : (1 / integralTopForm o wα.1) • wα = μ.toSmoothForm := by
      have hdiff : ((1 + α) / 2) •
          (SmoothForm.funSMulₗ (smoothTopFormRatio o v₀ μ.toPositiveDensity) v₀ -
            (fisherRaoMetric o μ.toPositiveDensity v₀ v₀ / integralTopForm o wα.1) • wα) =
          ((1 + α) / 2) •
            (SmoothForm.funSMulₗ (smoothTopFormRatio o v₀ μ.toPositiveDensity) v₀ -
              fisherRaoMetric o μ.toPositiveDensity v₀ v₀ • μ.toSmoothForm) := by
        have hsub := congrArg (fun u ↦ probDirDeriv o a μ (a μ) (ha.isProbTangent μ) - u) heq
        simpa only [sub_sub_cancel] using hsub
      have hdiff2 :
          ((1 + α) / 2 * fisherRaoMetric o μ.toPositiveDensity v₀ v₀) •
            ((1 / integralTopForm o wα.1) • wα) =
          ((1 + α) / 2 * fisherRaoMetric o μ.toPositiveDensity v₀ v₀) • μ.toSmoothForm := by
        have h1 : ((1 + α) / 2) •
            (fisherRaoMetric o μ.toPositiveDensity v₀ v₀ / integralTopForm o wα.1) • wα =
            ((1 + α) / 2 * fisherRaoMetric o μ.toPositiveDensity v₀ v₀) •
              ((1 / integralTopForm o wα.1) • wα) := by
          rw [smul_smul, smul_smul]; congr 1; ring
        have h2 : ((1 + α) / 2) •
            fisherRaoMetric o μ.toPositiveDensity v₀ v₀ • μ.toSmoothForm =
            ((1 + α) / 2 * fisherRaoMetric o μ.toPositiveDensity v₀ v₀) • μ.toSmoothForm := by
          rw [smul_smul]
        rw [smul_sub, smul_sub] at hdiff
        have h3 := sub_right_inj.mp hdiff
        rwa [← h1, ← h2]
      exact smul_right_injective _ hcoeff hdiff2
    let Iα := integralTopForm o wα.1
    have hIα_pos : 0 < Iα := integralTopForm_rpow_alpha_pos o α lam μ.toPositiveDensity
    let r := smoothTopFormRatio o μ.toSmoothForm lam
    have hpow_eq (x : M) : r x ^ α = Iα := by
      have hcon := congrArg (fun u ↦ smoothTopFormRatio o u lam x) hw_eq
      rw [smoothTopFormRatio_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        smoothTopFormRatio_funSMulₗ, smoothRpow_apply] at hcon
      have hrpos : 0 < r x := smoothTopFormRatio_pos o μ.toPositiveDensity lam x
      have hdiv : (r x) ^ (α + 1) = Iα * r x := by
        calc (r x) ^ (α + 1) = Iα * ((1 / Iα) * (r x) ^ (α + 1)) := by
              rw [← mul_assoc, mul_one_div_cancel hIα_pos.ne', one_mul]
          _ = Iα * r x := by rw [hcon]
      rw [Real.rpow_add hrpos, Real.rpow_one] at hdiv
      exact mul_right_cancel₀ hrpos.ne' hdiv
    have hr_x₀_gt : r x₁ < r x₀ := by
      have heqμ : μ.toSmoothForm =
          (integralTopForm o ν₀.toSmoothForm.1)⁻¹ • ν₀.toSmoothForm :=
        PositiveDensity.toSmoothForm_normalize ν₀
      have hr_at (x : M) : r x = (integralTopForm o ν₀.toSmoothForm.1)⁻¹ * (1 + η 0 x) := by
        change smoothTopFormRatio o μ.toSmoothForm lam x = _
        rw [heqμ, smoothTopFormRatio_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          smoothTopFormRatio_funSMulₗ]
        rfl
      have hIν : 0 < (integralTopForm o ν₀.toSmoothForm.1)⁻¹ :=
        inv_pos.mpr (integralTopForm_positiveDensity_pos o ν₀)
      rw [hr_at x₁, hr_at x₀, hx₁_zero, add_zero]
      exact mul_lt_mul_of_pos_left (by linarith) hIν
    have hr_x₁_pos : 0 < r x₁ := smoothTopFormRatio_pos o μ.toPositiveDensity lam x₁
    have hpow_same : r x₁ ^ α = r x₀ ^ α := (hpow_eq x₁).trans (hpow_eq x₀).symm
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · exact (Real.rpow_lt_rpow_of_neg hr_x₁_pos hr_x₀_gt hneg).ne' hpow_same
    · exact (Real.rpow_lt_rpow hr_x₁_pos.le hr_x₀_gt hpos).ne hpow_same
  · rintro (rfl | rfl)
    · intro a b ha hb μ
      exact probInducedAlphaFRConn_eq_probAlphaConn_zero o lam ha.isProbTangent hb μ
    · intro a b ha _ μ
      exact probInducedAlphaFRConn_eq_probAlphaConn_neg_one o lam a b ha.isProbTangent μ

theorem isProbTorsionFree_probAlphaConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) :
    IsProbTorsionFree o (probAlphaConn o α) := by
  rw [isProbTorsionFree_def]
  intro a b ha hb μ
  rw [probAlphaConn_def, probAlphaConn_def, probLieBracket_def,
    funSMulₗ_ratio_comm o μ.toPositiveDensity (a μ) (b μ),
    fisherRaoMetric_symm o μ.toPositiveDensity (a μ) (b μ)]
  abel

theorem isProbLeviCivita_probAlphaConn_zero [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) :
    IsProbLeviCivita o (fun μ a b ↦ alphaFisherRaoMetric o 0 lam μ.toPositiveDensity a b)
      (probAlphaConn o 0) := by
  rw [isProbLeviCivita_def, isProbMetricCompatible_def]
  refine ⟨fun _ _ ha hb μ ↦ isProbTangent_probAlphaConn o 0 ha.isProbTangent hb μ,
    isProbTorsionFree_probAlphaConn o 0, fun a b c ha hb hc μ ↦ ?_⟩
  have hmc := ((isProbMetricCompatible_def _ _ _).mp
    ((isProbLeviCivita_def _ _ _).mp (isProbLeviCivita_probInducedAlphaFRConn o 0 lam)).2.2)
    a b c ha hb hc μ
  simpa only [probInducedAlphaFRConn_eq_probAlphaConn_zero o lam ha.isProbTangent hb μ,
    probInducedAlphaFRConn_eq_probAlphaConn_zero o lam ha.isProbTangent hc μ] using hmc

theorem isProbLeviCivita_probAlphaConn_neg_one [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) :
    IsProbLeviCivita o (fun μ a b ↦ alphaFisherRaoMetric o (-1) lam μ.toPositiveDensity a b)
      (probAlphaConn o (-1)) := by
  rw [isProbLeviCivita_def, isProbMetricCompatible_def]
  refine ⟨fun _ _ ha hb μ ↦ isProbTangent_probAlphaConn o (-1) ha.isProbTangent hb μ,
    isProbTorsionFree_probAlphaConn o (-1), fun a b c ha hb hc μ ↦ ?_⟩
  have hmc := ((isProbMetricCompatible_def _ _ _).mp
    ((isProbLeviCivita_def _ _ _).mp (isProbLeviCivita_probInducedAlphaFRConn o (-1) lam)).2.2)
    a b c ha hb hc μ
  simpa only [probInducedAlphaFRConn_eq_probAlphaConn_neg_one o lam a b ha.isProbTangent μ,
    probInducedAlphaFRConn_eq_probAlphaConn_neg_one o lam a c ha.isProbTangent μ] using hmc

end AlphaFisherRaoAndInducedConnection

section AlphaCurvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply' (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_add_apply' (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A + B).1 x v = A.1 x v + B.1 x v := by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_smul_apply' (r : ℝ) (A : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (r • A).1 x v = r * A.1 x v := by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_sub_apply' (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A - B).1 x v = A.1 x v - B.1 x v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B, smoothForm_add_apply', smoothForm_smul_apply']
  ring

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_zero_apply' (x : M) (v : Fin k → TangentSpace I x) :
    (0 : SmoothForm I M ℝ k).1 x v = 0 :=
  rfl

private lemma hasSmoothFormDerivAt_of_hasDensDirDerivAt' [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o b μ a w) :
    HasSmoothFormDerivAt (fun t ↦ b (densRay o μ a t)) w 0 :=
  (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ _ _ _).mpr
    ((hasDensDirDerivAt_iff_smoothTopFormRatio o μ _ _ _ _).mp h)

private lemma integralTopForm_funSMulₗ_ratio_triple' [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (A B C : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ
      (smoothTopFormRatio o A μ * smoothTopFormRatio o B μ) C).1 =
      fisherRaoMetric o μ A (SmoothForm.funSMulₗ (smoothTopFormRatio o B μ) C) := by
  rw [fisherRaoMetric_def]
  congr 1; ext x v
  rw [funSMulₗ_apply', funSMulₗ_apply', ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
    Pi.mul_apply, Pi.mul_apply, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul,
    Pi.mul_apply]
  have hc := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o C μ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hc
  rw [← hc]
  ring

/-- Flatness of the $\alpha$-connection $\nabla^{(\alpha)}$ on $\mathrm{Dens}_+(M)$ for all
$\alpha \in \mathbb{R}$. -/
theorem densCurvature_densAlphaConn [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    {A B C : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    (hC : IsSmoothDensVecField o C) (μ : PositiveDensity o) :
    densCurvature o (densAlphaConn o α) A B C μ = 0 := by
  let τ : ℝ := (1 + α) / 2
  have hexpand (X Y : PositiveDensity o → SmoothForm I M ℝ k)
      (hX : IsSmoothDensVecField o X) (hY : IsSmoothDensVecField o Y) :
      densAlphaConn o α X (fun ν ↦ densAlphaConn o α Y C ν) μ =
        densDirDeriv o (fun ν ↦ densDirDeriv o C ν (Y ν)) μ (X μ) -
        τ • SmoothForm.funSMulₗ (smoothTopFormRatio o (densDirDeriv o Y μ (X μ)) μ) (C μ) -
        τ • SmoothForm.funSMulₗ (smoothTopFormRatio o (Y μ) μ) (densDirDeriv o C μ (X μ)) -
        τ • SmoothForm.funSMulₗ (smoothTopFormRatio o (X μ) μ) (densDirDeriv o C μ (Y μ)) +
        (τ * (1 + τ)) • SmoothForm.funSMulₗ
          (smoothTopFormRatio o (X μ) μ * smoothTopFormRatio o (Y μ) μ) (C μ) := by
    have hfun : (fun ν ↦ densAlphaConn o α Y C ν) =
        fun ν ↦ densDirDeriv o C ν (Y ν) -
          τ • SmoothForm.funSMulₗ (smoothTopFormRatio o (Y ν) ν) (C ν) := by
      ext ν x w; rw [densAlphaConn_def]
    rw [densAlphaConn_def, hfun,
      densDirDeriv_sub_left (isSmoothDensVecField_densDirDeriv hY hC)
        ((hY.funSMulₗ_ratio_mul hC).const_smul τ),
      densDirDeriv_const_smul_left τ (hY.funSMulₗ_ratio_mul hC),
      densDirDeriv_funSMulₗ_ratio hY hC μ (X μ), densAlphaConn_def]
    ext x w
    simp only [smoothForm_add_apply', smoothForm_sub_apply', smoothForm_smul_apply',
      funSMulₗ_apply', ContMDiffMap.coe_mul, Pi.mul_apply]
    have hτ : (1 + α) / 2 = τ := rfl
    have hcx := DFunLike.congr_fun
      (congrArg (fun u : SmoothForm I M ℝ k ↦ u.1 x) (funSMulₗ_ratio_comm o μ (C μ) (X μ))) w
    simp only [funSMulₗ_apply'] at hcx
    simp only [hτ]
    linear_combination τ * (smoothTopFormRatio o (Y μ) μ x) * hcx
  rw [densCurvature_def, hexpand A B hA hB, hexpand B A hB hA, densAlphaConn_def]
  have hcomm := densDirDeriv_comm o hA hB hC μ
  have hd_sub : densDirDeriv o C μ (densDirDeriv o B μ (A μ) - densDirDeriv o A μ (B μ)) =
      densDirDeriv o C μ (densDirDeriv o B μ (A μ)) -
        densDirDeriv o C μ (densDirDeriv o A μ (B μ)) := by
    rw [sub_eq_add_neg, hC.densDirDeriv_add_right, ← neg_one_smul ℝ (densDirDeriv o A μ (B μ)),
      hC.densDirDeriv_smul_right]
    ext x w
    simp only [smoothForm_sub_apply', smoothForm_add_apply', smoothForm_smul_apply']
    ring
  rw [densLieBracket_def, hd_sub] at hcomm ⊢
  ext x w
  have hcomm_x := DFunLike.congr_fun (congrArg (fun u : SmoothForm I M ℝ k ↦ u.1 x) hcomm) w
  simp only [smoothForm_add_apply', smoothForm_sub_apply', smoothForm_smul_apply',
    smoothForm_zero_apply', funSMulₗ_apply', smoothTopFormRatio_sub, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply] at hcomm_x ⊢
  linear_combination hcomm_x

/-- Riemann curvature tensor of $\overline{\nabla}^{(\alpha)}$ on $\mathrm{Prob}(M)$:
$R^{(\alpha)}(a, b)c = \frac{1 - \alpha^2}{4}\left(G^{\mathrm{FR}}_\mu(b, c)\,a -
G^{\mathrm{FR}}_\mu(a, c)\,b\right)$. -/
theorem probCurvature_probAlphaConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    {a b c : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b)
    (hc : IsSmoothProbVecField o c) (μ : ProbabilityDensity o) :
    probCurvature o (probAlphaConn o α) a b c ha.isProbTangent hb.isProbTangent
        (fun ν ↦ isProbTangent_probLieBracket o ha hb ν) μ =
      ((1 - α ^ 2) / 4) •
        (fisherRaoMetric o μ.toPositiveDensity (b μ) (c μ) • a μ -
          fisherRaoMetric o μ.toPositiveDensity (a μ) (c μ) • b μ) := by
  let τ : ℝ := (1 + α) / 2
  let A : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ a ν.normalize
  let B : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ b ν.normalize
  let C : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ c ν.normalize
  have hA : IsSmoothDensVecField o A := ha.smooth_normalize
  have hB : IsSmoothDensVecField o B := hb.smooth_normalize
  have hC : IsSmoothDensVecField o C := hc.smooth_normalize
  have hμA : A μ.toPositiveDensity = a μ := by
    simp [A, ProbabilityDensity.normalize_toPositiveDensity]
  have hμB : B μ.toPositiveDensity = b μ := by
    simp [B, ProbabilityDensity.normalize_toPositiveDensity]
  have hμC : C μ.toPositiveDensity = c μ := by
    simp [C, ProbabilityDensity.normalize_toPositiveDensity]
  have hexpand (X Y : ProbabilityDensity o → SmoothForm I M ℝ k)
      (hX : IsSmoothProbVecField o X) (hY : IsSmoothProbVecField o Y) :
      let Xd : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ X ν.normalize
      let Yd : PositiveDensity o → SmoothForm I M ℝ k := fun ν ↦ Y ν.normalize
      probAlphaConn o α X (fun ν ↦ probAlphaConn o α Y c hY.isProbTangent ν)
          hX.isProbTangent μ =
        densAlphaConn o α Xd (fun ν ↦ densAlphaConn o α Yd C ν) μ.toPositiveDensity +
        (τ * (fisherRaoMetric o μ.toPositiveDensity (X μ)
            (densDirDeriv o C μ.toPositiveDensity (Y μ)) +
          fisherRaoMetric o μ.toPositiveDensity (densDirDeriv o Yd μ.toPositiveDensity (X μ))
            (c μ) +
          fisherRaoMetric o μ.toPositiveDensity (Y μ)
            (densDirDeriv o C μ.toPositiveDensity (X μ)))) • μ.toSmoothForm -
        (τ * (1 + τ) * fisherRaoMetric o μ.toPositiveDensity (X μ)
          (SmoothForm.funSMulₗ (smoothTopFormRatio o (Y μ) μ.toPositiveDensity) (c μ))) •
          μ.toSmoothForm +
        (τ * (1 - τ) * fisherRaoMetric o μ.toPositiveDensity (Y μ) (c μ)) • (X μ) := by
    intro Xd Yd
    let S : PositiveDensity o → SmoothForm I M ℝ k :=
      fun ν ↦ (τ * fisherRaoMetric o ν (Yd ν) (C ν)) • ν.toSmoothForm
    let U : PositiveDensity o → SmoothForm I M ℝ k :=
      fun ν ↦ densAlphaConn o α Yd C ν + S ν
    have hU_eq : ∀ ν : ProbabilityDensity o,
        U ν.toPositiveDensity = probAlphaConn o α Y c hY.isProbTangent ν := fun ν ↦ by
      dsimp only [U, S, Yd, C, τ]
      rw [probAlphaConn_eq_densAlphaConn_add o α hY.isProbTangent ν,
        ProbabilityDensity.normalize_toPositiveDensity]
    have hS_smooth : IsSmoothDensVecField o S := by
      have h := (hY.smooth_normalize.smul_fisherRaoMetric hC
        (isSmoothDensVecField_toSmoothForm o)).const_smul τ
      have hfun : (fun ν ↦ τ • fisherRaoMetric o ν (Yd ν) (C ν) • ν.toSmoothForm) = S := by
        ext ν x w
        simp only [S, smoothForm_smul_apply', mul_assoc]
      rwa [hfun] at h
    have hU_d : densDirDeriv o U μ.toPositiveDensity (X μ) =
        densDirDeriv o (fun ν ↦ densAlphaConn o α Yd C ν) μ.toPositiveDensity (X μ) +
          densDirDeriv o S μ.toPositiveDensity (X μ) := by
      dsimp only [U]
      exact densDirDeriv_add_left (isSmoothDensVecField_densAlphaConn α hY.smooth_normalize hC)
        hS_smooth μ.toPositiveDensity (X μ)
    have hX_eq : Xd μ.toPositiveDensity = X μ := by
      dsimp only [Xd]
      rw [ProbabilityDensity.normalize_toPositiveDensity]
    have hY_eq : Y μ.toPositiveDensity.normalize = Y μ :=
      congrArg Y (ProbabilityDensity.normalize_toPositiveDensity μ)
    have hYd_eq : Yd μ.toPositiveDensity = Y μ := hY_eq
    have hS_d : densDirDeriv o S μ.toPositiveDensity (X μ) =
        (τ * (fisherRaoMetric o μ.toPositiveDensity (densDirDeriv o Yd μ.toPositiveDensity (X μ))
            (c μ) +
          fisherRaoMetric o μ.toPositiveDensity (Y μ) (densDirDeriv o C μ.toPositiveDensity (X μ)) -
          fisherRaoMetric o μ.toPositiveDensity (X μ)
            (SmoothForm.funSMulₗ (smoothTopFormRatio o (Y μ) μ.toPositiveDensity) (c μ)))) •
          μ.toSmoothForm +
        (τ * fisherRaoMetric o μ.toPositiveDensity (Y μ) (c μ)) • (X μ) := by
      have hfr := hasDerivAt_fisherRaoMetric o
        ((isSmoothDensFamilyAt_def o _ 0).mpr
          (isSmoothFormFamilyAt_densRay o μ.toPositiveDensity (X μ)))
        (hY.smooth_normalize.smooth_comp _ 0
          ((isSmoothDensFamilyAt_def o _ 0).mpr
            (isSmoothFormFamilyAt_densRay o μ.toPositiveDensity (X μ))))
        (hC.smooth_comp _ 0
          ((isSmoothDensFamilyAt_def o _ 0).mpr
            (isSmoothFormFamilyAt_densRay o μ.toPositiveDensity (X μ))))
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt'
          (hasDensDirDerivAt_toSmoothForm o μ.toPositiveDensity (X μ)))
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt'
          (hY.smooth_normalize.hasDensDirDerivAt μ.toPositiveDensity (X μ)))
        (hasSmoothFormDerivAt_of_hasDensDirDerivAt'
          (hC.hasDensDirDerivAt μ.toPositiveDensity (X μ)))
      have hS_deriv := (hasSmoothFormDerivAt_of_hasDensDirDerivAt'
        (hasDensDirDerivAt_toSmoothForm o μ.toPositiveDensity (X μ))).smul_scalar
        (hfr.const_mul τ)
      have heq_s : (fun t ↦ (τ * fisherRaoMetric o (densRay o μ.toPositiveDensity (X μ) t)
          (Yd (densRay o μ.toPositiveDensity (X μ) t))
          (C (densRay o μ.toPositiveDensity (X μ) t))) •
            (densRay o μ.toPositiveDensity (X μ) t).toSmoothForm) =
          fun t ↦ S (densRay o μ.toPositiveDensity (X μ) t) := rfl
      rw [heq_s] at hS_deriv
      have hd_eq := (hasDensDirDerivAt_of_hasSmoothFormDerivAt hS_deriv).densDirDeriv_eq
      rw [hd_eq, densRay_zero, hY_eq, hμC, integralTopForm_funSMulₗ_ratio_triple']
      have hfr_triple : fisherRaoMetric o μ.toPositiveDensity (Y μ)
          (SmoothForm.funSMulₗ (smoothTopFormRatio o (c μ) μ.toPositiveDensity) (X μ)) =
          fisherRaoMetric o μ.toPositiveDensity (X μ)
            (SmoothForm.funSMulₗ (smoothTopFormRatio o (Y μ) μ.toPositiveDensity) (c μ)) := by
        rw [← integralTopForm_funSMulₗ_ratio_triple', ← integralTopForm_funSMulₗ_ratio_triple']
        congr 2; ext x w
        rw [funSMulₗ_apply', funSMulₗ_apply', ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
          Pi.mul_apply, Pi.mul_apply]
        have hcx := DFunLike.congr_fun
          (congrArg (fun u : SmoothForm I M ℝ k ↦ u.1 x)
            (funSMulₗ_ratio_comm o μ.toPositiveDensity (c μ) (X μ))) w
        simp only [funSMulₗ_apply'] at hcx
        linear_combination (smoothTopFormRatio o (Y μ) μ.toPositiveDensity x) * hcx
      rw [hfr_triple]
    rw [probAlphaConn_def, probDirDeriv_eq_densDirDeriv_of_eq o hU_eq μ (hX.isProbTangent μ),
      hU_d, hS_d, densAlphaConn_def, densAlphaConn_def]
    have hfr_U : fisherRaoMetric o μ.toPositiveDensity (X μ) (U μ.toPositiveDensity) =
        fisherRaoMetric o μ.toPositiveDensity (X μ)
          (densDirDeriv o C μ.toPositiveDensity (Y μ)) -
          τ * fisherRaoMetric o μ.toPositiveDensity (X μ)
            (SmoothForm.funSMulₗ (smoothTopFormRatio o (Y μ) μ.toPositiveDensity) (c μ)) := by
      simp only [U, S, densAlphaConn_def, hμC]
      rw [hYd_eq]
      have hneg (Z : SmoothForm I M ℝ k) :
          fisherRaoMetric o μ.toPositiveDensity (X μ) (-Z) =
            -fisherRaoMetric o μ.toPositiveDensity (X μ) Z := by
        rw [← neg_one_smul ℝ Z, fisherRaoMetric_smul_right, neg_one_mul]
      rw [fisherRaoMetric_add_right, sub_eq_add_neg, fisherRaoMetric_add_right, hneg,
        fisherRaoMetric_smul_right, fisherRaoMetric_smul_right,
        fisherRaoMetric_probTangent_left o μ.toPositiveDensity (hX.isProbTangent μ),
        mul_zero, add_zero]
      ring
    rw [← hU_eq μ, hfr_U, hX_eq]
    have hSX : SmoothForm.funSMulₗ (smoothTopFormRatio o (X μ) μ.toPositiveDensity)
        (U μ.toPositiveDensity) =
        SmoothForm.funSMulₗ (smoothTopFormRatio o (X μ) μ.toPositiveDensity)
          (densAlphaConn o α Yd C μ.toPositiveDensity) +
        (τ * fisherRaoMetric o μ.toPositiveDensity (Y μ) (c μ)) • (X μ) := by
      ext x w
      simp only [U, S, hμC, smoothForm_add_apply', smoothForm_smul_apply', funSMulₗ_apply']
      rw [hYd_eq]
      have hx := DFunLike.congr_fun
        (smoothTopFormRatio_smul_apply o (X μ) μ.toPositiveDensity x) w
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hx
      rw [← hx]
      ring
    have hYd_conn : densAlphaConn o α Yd C μ.toPositiveDensity =
        densDirDeriv o C μ.toPositiveDensity (Yd μ.toPositiveDensity) -
          ((1 + α) / 2) • SmoothForm.funSMulₗ
            (smoothTopFormRatio o (Yd μ.toPositiveDensity) μ.toPositiveDensity)
            (C μ.toPositiveDensity) :=
      densAlphaConn_def o α Yd C μ.toPositiveDensity
    rw [hSX, hYd_conn, hYd_eq, hμC]
    ext x w
    simp only [smoothForm_add_apply', smoothForm_sub_apply', smoothForm_smul_apply']
    have htau : (1 + α) / 2 = τ := rfl
    rw [htau]
    ring
  rw [probCurvature_def, hexpand a b ha hb, hexpand b a hb ha, probAlphaConn_def]
  have hflat := densCurvature_densAlphaConn o α hA hB hC μ.toPositiveDensity
  rw [densCurvature_def] at hflat
  have hflat_eq : densAlphaConn o α A (fun ν ↦ densAlphaConn o α B C ν) μ.toPositiveDensity -
      densAlphaConn o α B (fun ν ↦ densAlphaConn o α A C ν) μ.toPositiveDensity -
      densAlphaConn o α (densLieBracket o A B) C μ.toPositiveDensity = 0 := hflat
  have hbracket_fr : fisherRaoMetric o μ.toPositiveDensity
      (probLieBracket o a b ha.isProbTangent hb.isProbTangent μ) (c μ) =
      fisherRaoMetric o μ.toPositiveDensity (densDirDeriv o B μ.toPositiveDensity (a μ)) (c μ) -
        fisherRaoMetric o μ.toPositiveDensity
          (densDirDeriv o A μ.toPositiveDensity (b μ)) (c μ) := by
    rw [probLieBracket_eq_densLieBracket, densLieBracket_def,
      ProbabilityDensity.normalize_toPositiveDensity, fisherRaoMetric_sub_left]
  have htriple_symm :
      fisherRaoMetric o μ.toPositiveDensity (a μ)
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (b μ) μ.toPositiveDensity) (c μ)) =
      fisherRaoMetric o μ.toPositiveDensity (b μ)
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (c μ)) := by
    rw [← integralTopForm_funSMulₗ_ratio_triple', ← integralTopForm_funSMulₗ_ratio_triple']
    refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply]; ring
  have hAB_simp :
      probDirDeriv o c μ (probLieBracket o a b ha.isProbTangent hb.isProbTangent μ)
          (isProbTangent_probLieBracket o ha hb μ) -
        ((1 + α) / 2) • (SmoothForm.funSMulₗ (smoothTopFormRatio o
            (probLieBracket o a b ha.isProbTangent hb.isProbTangent μ) μ.toPositiveDensity)
          (c μ) -
          fisherRaoMetric o μ.toPositiveDensity
            (probLieBracket o a b ha.isProbTangent hb.isProbTangent μ) (c μ) • μ.toSmoothForm) =
      densAlphaConn o α (densLieBracket o A B) C μ.toPositiveDensity +
        (τ * (fisherRaoMetric o μ.toPositiveDensity
            (densDirDeriv o B μ.toPositiveDensity (a μ)) (c μ) -
          fisherRaoMetric o μ.toPositiveDensity
            (densDirDeriv o A μ.toPositiveDensity (b μ)) (c μ))) • μ.toSmoothForm := by
    rw [hbracket_fr, probDirDeriv_eq_densDirDeriv_normalize, probLieBracket_eq_densLieBracket,
      densAlphaConn_def, hμC]
    change densDirDeriv o C μ.toPositiveDensity (densLieBracket o A B μ.toPositiveDensity) -
        ((1 + α) / 2) • (SmoothForm.funSMulₗ (smoothTopFormRatio o
            (densLieBracket o A B μ.toPositiveDensity) μ.toPositiveDensity) (c μ) -
          (fisherRaoMetric o μ.toPositiveDensity
              (densDirDeriv o B μ.toPositiveDensity (a μ)) (c μ) -
            fisherRaoMetric o μ.toPositiveDensity
              (densDirDeriv o A μ.toPositiveDensity (b μ)) (c μ)) • μ.toSmoothForm) = _
    ext x w
    simp only [smoothForm_add_apply', smoothForm_sub_apply', smoothForm_smul_apply', τ]
    ring
  rw [hAB_simp]
  have htau_id : τ * (1 - τ) = (1 - α ^ 2) / 4 := by
    dsimp only [τ]; ring
  ext x w
  have hflat_x := DFunLike.congr_fun (congrArg (fun u : SmoothForm I M ℝ k ↦ u.1 x) hflat_eq) w
  simp only [smoothForm_sub_apply', smoothForm_zero_apply'] at hflat_x
  simp only [smoothForm_add_apply', smoothForm_sub_apply', smoothForm_smul_apply']
  rw [htriple_symm, ← htau_id]
  linear_combination hflat_x

/-- Flatness of $\overline{\nabla}^{(\pm 1)}$ on $\mathrm{Prob}(M)$. -/
theorem probCurvature_probAlphaConn_pm_one [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α = 1 ∨ α = -1)
    {a b c : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b)
    (hc : IsSmoothProbVecField o c) (μ : ProbabilityDensity o) :
    probCurvature o (probAlphaConn o α) a b c ha.isProbTangent hb.isProbTangent
        (fun ν ↦ isProbTangent_probLieBracket o ha hb ν) μ = 0 := by
  rw [probCurvature_probAlphaConn o α ha hb hc μ]
  have h0 : (1 - α ^ 2) / 4 = 0 := by rcases hα with rfl | rfl <;> norm_num
  rw [h0, zero_smul]

/-- Duality invariance $R^{(-\alpha)} = R^{(\alpha)}$ on $\mathrm{Prob}(M)$. -/
theorem probCurvature_probAlphaConn_neg [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    {a b c : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b)
    (hc : IsSmoothProbVecField o c) (μ : ProbabilityDensity o) :
    probCurvature o (probAlphaConn o (-α)) a b c ha.isProbTangent hb.isProbTangent
        (fun ν ↦ isProbTangent_probLieBracket o ha hb ν) μ =
      probCurvature o (probAlphaConn o α) a b c ha.isProbTangent hb.isProbTangent
        (fun ν ↦ isProbTangent_probLieBracket o ha hb ν) μ := by
  rw [probCurvature_probAlphaConn o (-α) ha hb hc μ,
    probCurvature_probAlphaConn o α ha hb hc μ, neg_sq]

/-- Constant sectional curvature $1/4$ of the Fisher–Rao connection $\overline{\nabla}^{(0)}$ on
$\mathrm{Prob}(M)$, evaluated on any $G^{\mathrm{FR}}$-orthonormal pair $(a, b)$ at $\mu$. -/
theorem fisherRaoMetric_probCurvature_zero_eq_quarter [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothProbVecField o a) (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o)
    (haa : fisherRaoMetric o μ.toPositiveDensity (a μ) (a μ) = 1)
    (hbb : fisherRaoMetric o μ.toPositiveDensity (b μ) (b μ) = 1)
    (hab : fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) = 0) :
    fisherRaoMetric o μ.toPositiveDensity
        (probCurvature o (probAlphaConn o 0) a b b ha.isProbTangent hb.isProbTangent
          (fun ν ↦ isProbTangent_probLieBracket o ha hb ν) μ) (a μ) = 1 / 4 := by
  rw [probCurvature_probAlphaConn o 0 ha hb hb μ, hbb, hab, one_smul, zero_smul, sub_zero,
    fisherRaoMetric_smul_left, haa]
  norm_num

end AlphaCurvature

end Papers.arxiv_2508_00371
