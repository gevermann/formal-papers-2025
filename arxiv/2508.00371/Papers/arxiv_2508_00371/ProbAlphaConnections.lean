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
public import Papers.arxiv_2508_00371.PositiveDensitiesGeodesics
public import Papers.arxiv_2508_00371.ProbCurvature

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Properties of the Amari–Čencov $\alpha$-Connections on $\mathrm{Prob}(M)$ (`arXiv:2508.00371`)

Formalization of **Lemma 2.5** (`alpha_v2.tex`, lines 330–345) and **Remark 2.6**
(`alpha_v2.tex`, lines 347–349) under standard Lean axioms:

1. **Lemma 2.5**:
   - **(a)** `probAlphaConn_mpushforward`: $\mathrm{Diff}_+(M)$-invariance via `probVecPushforward`.
   - **(b)** `probAlphaConn_torsionFree`: torsion-freeness of $\overline{\nabla}^{(\alpha)}$.
   - **(c)** `hasDerivAt_fisherRaoMetric_probAlphaConn_dual`, `probAlphaConn_zero_leviCivita`:
     $(\overline{\nabla}^{(\alpha)}, \overline{\nabla}^{(-\alpha)})$-duality w.r.t.
     $G^{\mathrm{FR}}$ and Levi-Civita characterization at $\alpha = 0$.
   - **(d)** `hasDerivAt_alphaDivergence_prob_nu`, `hasDerivAt_alphaDivVarNu_prob_mu`,
     `hasDerivAt_alphaDivVarMuNu_prob`, `eguchi_probAlphaConn_of_alphaDivergence`: Eguchi
     third-variation relation for $D^{(\alpha)}|_{\mathrm{Prob}(M)^2}$ ($\alpha \in (-1, 1)$).
   - **(e)** `probOrthProjZero_densAlphaConn_eq_probAlphaConn`: $G^{\mathrm{FR}}$-orthogonal
     projection characterization from $\mathrm{Dens}_+(M)$ to $\mathrm{Prob}(M)$.
2. **Remark 2.6**:
   - $\alpha = 0$: `lpFisherRaoFinsler_zero_sq_eq_fisherRaoMetric` and Finsler conservation along
     $\overline{\nabla}^{(0)}$-geodesics (`lpFisherRaoFinsler_zero_const_of_isProbAlphaGeodesic`).
   - $\alpha = 1/2$ ($p = 4$): `not_const_lpFisherRaoFinsler_probAlphaGeodesic_addCircle` gives an
     explicit $\overline{\nabla}^{(1/2)}$-geodesic on `AddCircle (1 : ℝ)` starting at
     `addCircleProbDensity` with $\frac{d}{dt}\big|_{t=0} F_4(\dot\mu(t))^4 = 9/4 \ne 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section ProbConnProperties

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma normalize_mpushforward [NeZero k] [CompactSpace M] [Nonempty M]
    {o : Manifold.Orientation I M (Fin k)} (ν : PositiveDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) :
    (ν.mpushforward φ hφ).normalize = ν.normalize.mpushforward φ hφ := ProbabilityDensity.ext <| by
  rw [ProbabilityDensity.toSmoothForm_mpushforward _ φ hφ, PositiveDensity.toSmoothForm_normalize,
    PositiveDensity.toSmoothForm_normalize, PositiveDensity.toSmoothForm_mpushforward,
    integralTopForm_mpushforward o φ hφ, Manifold.mpushforward_smul]

/-- Pushforward of a vector field on $\mathrm{Prob}(M)$ under an orientation-preserving
diffeomorphism $\varphi \in \mathrm{Diff}_+(M)$:
$(\varphi_* a)(\mu) = \varphi_*(a(\varphi_*^{-1}\mu))$. -/
def probVecPushforward (o : Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (a : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o) :
    SmoothForm I M ℝ k := Manifold.mpushforward φ (a (μ.mpushforward φ⁻¹ (hφ.symm (by simp))))

theorem probVecPushforward_def (o : Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (a : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o) :
    probVecPushforward o φ hφ a μ =
      Manifold.mpushforward φ (a (μ.mpushforward φ⁻¹ (hφ.symm (by simp)))) := (rfl)

@[simp, grind =] theorem probVecPushforward_mpushforward (o : Manifold.Orientation I M (Fin k))
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (a : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o) :
    probVecPushforward o φ hφ a (μ.mpushforward φ hφ) = Manifold.mpushforward φ (a μ) := by
  rw [probVecPushforward_def, show (μ.mpushforward φ hφ).mpushforward φ⁻¹ (hφ.symm (by simp)) = μ
    from ProbabilityDensity.ext (by simp)]

theorem isProbTangent_probVecPushforward (o : Manifold.Orientation I M (Fin k))
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    {a : ProbabilityDensity o → SmoothForm I M ℝ k} (ha : ∀ ν, IsProbTangent o (a ν)) :
    ∀ μ, IsProbTangent o (probVecPushforward o φ hφ a μ) := fun _ ↦ (ha _).mpushforward hφ

/-- **Lemma 2.5(a):** $\mathrm{Diff}_+(M)$-invariance of $\overline{\nabla}^{(\alpha)}$ on
$\mathrm{Prob}(M)$. -/
theorem probAlphaConn_mpushforward [NeZero k] [CompactSpace M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (μ : ProbabilityDensity o) :
    probAlphaConn o α (probVecPushforward o φ hφ a) (probVecPushforward o φ hφ b)
      (isProbTangent_probVecPushforward o φ hφ ha) (μ.mpushforward φ hφ) =
      Manifold.mpushforward φ (probAlphaConn o α a b ha μ) := by
  have hpush (v : ProbabilityDensity o → SmoothForm I M ℝ k) :
      (fun ν : PositiveDensity o ↦ probVecPushforward o φ hφ v ν.normalize) =
        densVecPushforward o φ hφ (fun ν ↦ v ν.normalize) := funext fun ν ↦ by
    rw [probVecPushforward_def, densVecPushforward_def, normalize_mpushforward]
  rw [probAlphaConn_eq_densAlphaConn_add, probAlphaConn_eq_densAlphaConn_add,
    ProbabilityDensity.toPositiveDensity_mpushforward, hpush a, hpush b, densAlphaConn_mpushforward,
    probVecPushforward_mpushforward, probVecPushforward_mpushforward, fisherRaoMetric_mpushforward,
    PositiveDensity.toSmoothForm_mpushforward, ← Manifold.mpushforward_smul,
    ← Manifold.mpushforward_add]

/-- **Lemma 2.5(b):** $\overline{\nabla}^{(\alpha)}$ is torsion-free on $\mathrm{Prob}(M)$ for all
$\alpha \in \mathbb{R}$. -/
theorem probAlphaConn_torsionFree [NeZero k] [CompactSpace M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) :
    IsProbTorsionFree o (probAlphaConn o α) := isProbTorsionFree_probAlphaConn o α

/-- **Lemma 2.5(c):** duality of $(\overline{\nabla}^{(\alpha)}, \overline{\nabla}^{(-\alpha)})$
with respect to the Fisher–Rao metric on $\mathrm{Prob}(M)$. -/
theorem hasDerivAt_fisherRaoMetric_probAlphaConn_dual [NeZero k] [CompactSpace M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    {a b c : ProbabilityDensity o → SmoothForm I M ℝ k} (ha : IsSmoothProbVecField o a)
    (hb : IsSmoothProbVecField o b) (hc : ∀ ν, IsProbTangent o (c ν)) (μ : ProbabilityDensity o) :
    HasDerivAt (fun t ↦ fisherRaoMetric o (probRay o μ (c μ) (hc μ) t).toPositiveDensity
        (a (probRay o μ (c μ) (hc μ) t)) (b (probRay o μ (c μ) (hc μ) t)))
      (fisherRaoMetric o μ.toPositiveDensity (probAlphaConn o α c a hc μ) (b μ) +
        fisherRaoMetric o μ.toPositiveDensity (a μ) (probAlphaConn o (-α) c b hc μ)) 0 := by
  refine ((hasDerivAt_fisherRaoMetric_densAlphaConn_dual o α ha.smooth_normalize hb.smooth_normalize
    μ.toPositiveDensity (c := fun ν ↦ c ν.normalize)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      simp only [ProbabilityDensity.normalize_toPositiveDensity, toPositiveDensity_probRay,
        normalize_densRay_prob o μ (c μ) (hc μ) t])).congr_deriv ?_
  simp only [ProbabilityDensity.normalize_toPositiveDensity, probAlphaConn_eq_densAlphaConn_add,
    fisherRaoMetric_add_left, fisherRaoMetric_smul_left, fisherRaoMetric_add_right,
    fisherRaoMetric_smul_right, fisherRaoMetric_probTangent_right o _ (hb.isProbTangent μ),
    fisherRaoMetric_probTangent_left o _ (ha.isProbTangent μ), mul_zero, add_zero]

/-- **Lemma 2.5(c):** at $\alpha = 0$, $\overline{\nabla}^{(0)}$ is self-dual and hence the
Levi-Civita connection of `fisherRaoMetric` on $\mathrm{Prob}(M)$. -/
theorem probAlphaConn_zero_leviCivita [NeZero k] [CompactSpace M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) : IsProbLeviCivita o
      (fun μ a b ↦ fisherRaoMetric o μ.toPositiveDensity a b) (probAlphaConn o 0) := by
  rw [isProbLeviCivita_def, isProbMetricCompatible_def]
  refine ⟨fun _ _ ha hb μ ↦ isProbTangent_probAlphaConn o 0 ha.isProbTangent hb μ,
    isProbTorsionFree_probAlphaConn o 0, fun a b c ha hb hc μ ↦ ?_⟩
  simpa only [alphaFisherRaoMetric_zero] using ((isProbMetricCompatible_def _ _ _).mp
    ((isProbLeviCivita_def _ _ _).mp (isProbLeviCivita_probAlphaConn_zero o
      μ.toPositiveDensity)).2.2) a b c ha hb hc μ

/-- **Lemma 2.5(d), first variation:** $\partial_\nu D^{(\alpha)}(\mu \,\|\, \nu)[c]$ along a
probability ray `probRay`. -/
theorem hasDerivAt_alphaDivergence_prob_nu [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam : PositiveDensity o) (μ ν : ProbabilityDensity o) {c : SmoothForm I M ℝ k}
    (hc : IsProbTangent o c) : HasDerivAt (fun t ↦ alphaDivergence o α lam μ.toPositiveDensity
      (probRay o ν c hc t).toPositiveDensity)
      (alphaDivVarNu o α lam μ.toPositiveDensity ν.toPositiveDensity c) 0 := by
  simpa only [toPositiveDensity_probRay] using
    hasDerivAt_alphaDivergence_nu o hα lam μ.toPositiveDensity ν.toPositiveDensity c

/-- **Lemma 2.5(d), second variation:** mixed derivative
$\partial_\mu(\partial_\nu D^{(\alpha)}(\mu \,\|\, \nu)[c])[b]$ along `probRay`. -/
theorem hasDerivAt_alphaDivVarNu_prob_mu [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam : PositiveDensity o) (μ ν : ProbabilityDensity o) {b : SmoothForm I M ℝ k}
    (hb : IsProbTangent o b) (c : SmoothForm I M ℝ k) : HasDerivAt (fun s ↦ alphaDivVarNu o α lam
      (probRay o μ b hb s).toPositiveDensity ν.toPositiveDensity c)
      (alphaDivVarMuNu o α lam μ.toPositiveDensity ν.toPositiveDensity b c) 0 := by
  simpa only [toPositiveDensity_probRay] using
    hasDerivAt_alphaDivVarNu_mu o hα lam μ.toPositiveDensity ν.toPositiveDensity b c

/-- **Lemma 2.5(d), third variation (Eguchi relation):** differentiating the mixed second
variation of $D^{(\alpha)}$ along `probRay` recovers
$-G^{\mathrm{FR}}_\mu(\overline{\nabla}^{(\alpha)}_a b, c)$. -/
theorem hasDerivAt_alphaDivVarMuNu_prob [NeZero k] [CompactSpace M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (μ : ProbabilityDensity o) (a b c : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ ν, IsProbTangent o (a ν)) (hb : IsSmoothProbVecField o b)
    (hc : ∀ ν, IsProbTangent o (c ν)) : HasDerivAt (fun t ↦ alphaDivVarMuNu o α lam
      (probRay o μ (a μ) (ha μ) t).toPositiveDensity μ.toPositiveDensity
      (b (probRay o μ (a μ) (ha μ) t)) (c μ))
      (-fisherRaoMetric o μ.toPositiveDensity (probAlphaConn o α a b ha μ) (c μ)) 0 := by
  refine ((hasDerivAt_alphaDivVarMuNu_diag o α lam μ.toPositiveDensity (fun ν ↦ a ν.normalize)
    (fun ν ↦ b ν.normalize) (fun ν ↦ c ν.normalize) hb.smooth_normalize).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      simp only [ProbabilityDensity.normalize_toPositiveDensity, toPositiveDensity_probRay,
        normalize_densRay_prob o μ (a μ) (ha μ) t])).congr_deriv ?_
  simp only [ProbabilityDensity.normalize_toPositiveDensity, probAlphaConn_eq_densAlphaConn_add,
    fisherRaoMetric_add_left, fisherRaoMetric_smul_left,
    fisherRaoMetric_probTangent_right o _ (hc μ), mul_zero, add_zero]

/-- **Lemma 2.5(d):** full Eguchi interpretation of $\overline{\nabla}^{(\alpha)}$ via the
restriction of `alphaDivergence` to $\mathrm{Prob}(M)$ for $\alpha \in (-1, 1)$. -/
theorem eguchi_probAlphaConn_of_alphaDivergence [NeZero k] [CompactSpace M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam : PositiveDensity o) (μ : ProbabilityDensity o)
    (a b c : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a)
    (hb : IsSmoothProbVecField o b) (hc : IsSmoothProbVecField o c) :
    HasDerivAt (fun t ↦ alphaDivergence o α lam μ.toPositiveDensity
        (probRay o μ (c μ) (hc.isProbTangent μ) t).toPositiveDensity)
      (alphaDivVarNu o α lam μ.toPositiveDensity μ.toPositiveDensity (c μ)) 0 ∧
    HasDerivAt (fun s ↦ alphaDivVarNu o α lam
        (probRay o μ (b μ) (hb.isProbTangent μ) s).toPositiveDensity μ.toPositiveDensity (c μ))
      (alphaDivVarMuNu o α lam μ.toPositiveDensity μ.toPositiveDensity (b μ) (c μ)) 0 ∧
    HasDerivAt (fun t ↦ alphaDivVarMuNu o α lam
        (probRay o μ (a μ) (ha.isProbTangent μ) t).toPositiveDensity μ.toPositiveDensity
        (b (probRay o μ (a μ) (ha.isProbTangent μ) t)) (c μ))
      (-fisherRaoMetric o μ.toPositiveDensity
        (probAlphaConn o α a b ha.isProbTangent μ) (c μ)) 0 :=
  ⟨hasDerivAt_alphaDivergence_prob_nu o hα lam μ μ (hc.isProbTangent μ),
   hasDerivAt_alphaDivVarNu_prob_mu o hα lam μ μ (hb.isProbTangent μ) (c μ),
   hasDerivAt_alphaDivVarMuNu_prob o α lam μ a b c ha.isProbTangent hb hc.isProbTangent⟩

/-- **Lemma 2.5(e):** $\overline{\nabla}^{(\alpha)}$ is the $G^{\mathrm{FR}}$-orthogonal
projection of $\nabla^{(\alpha)}$ onto $\mathrm{Prob}(M)$. -/
theorem probOrthProjZero_densAlphaConn_eq_probAlphaConn [NeZero k] [CompactSpace M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {a b : ProbabilityDensity o → SmoothForm I M ℝ k} (ha : ∀ ν, IsProbTangent o (a ν))
    (hb : IsSmoothProbVecField o b) (μ : ProbabilityDensity o) :
    probOrthProjAlpha o 0 lam μ.toPositiveDensity (densAlphaConn o α (fun ν ↦ a ν.normalize)
      (fun ν ↦ b ν.normalize) μ.toPositiveDensity) = probAlphaConn o α a b ha μ :=
  probOrthProjAlpha_zero_densAlphaConn o α lam ha hb μ

end ProbConnProperties

section Remark26ZeroCase

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- **Remark 2.6 ($\alpha = 0$):** the $L^2$-Fisher–Rao Finsler norm squared coincides with
`fisherRaoMetric o μ a a`. -/
theorem lpFisherRaoFinsler_zero_sq_eq_fisherRaoMetric [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    (lpFisherRaoFinsler o 0 μ a) ^ 2 = fisherRaoMetric o μ a a := by
  let r := smoothTopFormRatio o a μ
  rw [lpFisherRaoFinsler_def, fisherRaoMetric_def, show integralTopForm o (fun x ↦
      |r x| ^ (2 / (1 - (0 : ℝ))) • μ.toSmoothForm.1 x) = integralTopForm o (SmoothForm.funSMulₗ
      (r * r) μ.toSmoothForm).1 from by congr 1; ext x v; rw [SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
      show (2 : ℝ) / (1 - 0) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]]
  have hnn : 0 ≤ integralTopForm o (SmoothForm.funSMulₗ (r * r) μ.toSmoothForm).1 :=
    fisherRaoMetric_def o μ a a ▸ fisherRaoMetric_self_nonneg o μ a
  rw [show (1 - (0 : ℝ)) / 2 = (2 : ℝ)⁻¹ by norm_num, ← Real.rpow_natCast _ 2,
    Nat.cast_ofNat, ← Real.rpow_mul hnn, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

private lemma continuousOn_integralTopForm_funSMulₗ [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    {F : ℝ → C^∞⟮I, M; ℝ⟯} {S : Set ℝ}
    (hF : ContinuousOn (fun p : ℝ × M ↦ F p.1 p.2) (S ×ˢ univ)) : ContinuousOn
      (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (F t) lam.toSmoothForm).1) S := by
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let V := integralTopForm o lam.toSmoothForm.1
  have hV : 0 ≤ V := integralTopForm_nonneg o fun x b hb ↦
    ((isPositiveTopForm_iff o lam.toSmoothForm).mp lam.isPositive x b hb).le
  set η : ℝ := ε / (2 * (V + 1))
  have hcontS : Continuous (fun p : S × M ↦ F p.1.1 p.2) := hF.comp_continuous
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd) fun p ↦ ⟨p.1.2, trivial⟩
  have hev : ∀ᶠ t : S in 𝓝 ⟨t₀, ht₀⟩, ∀ x ∈ (univ : Set M), |F t.1 x - F t₀ x| < η :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ by
      have hsub : ContinuousAt (fun p : S × M ↦ F p.1.1 p.2 - F t₀ p.2) (⟨t₀, ht₀⟩, x) :=
        hcontS.continuousAt.sub ((map_continuous (F t₀)).comp continuous_snd).continuousAt
      have hball : ∀ᶠ y : ℝ in 𝓝 0, |y| < η := by
        filter_upwards [Metric.ball_mem_nhds 0 (div_pos hε (by positivity) : 0 < η)] with y hy
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
      rw [← sub_self (F t₀ x)] at hball; exact hsub.eventually hball
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩; rw [Real.dist_eq, ← integralTopForm_funSMulₗ_sub]
  have hle := abs_integralTopForm_funSMulₗ_le o lam (F t - F t₀) fun x ↦
    (hδ_ball (y := ⟨t, ht⟩) (by simpa only [Subtype.dist_eq] using htd) x trivial).le
  have hV' : V / (2 * (V + 1)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  linarith [hle, mul_le_mul_of_nonneg_left hV' hε.le,
    show η * V = ε * (V / (2 * (V + 1))) by dsimp only [η]; ring]

/-- **Remark 2.6 ($\alpha = 0$):** along any $\overline{\nabla}^{(0)}$-geodesic on a convex
interval $S$, the $L^2$-Fisher–Rao Finsler norm of the velocity is constant in time. -/
theorem lpFisherRaoFinsler_zero_const_of_isProbAlphaGeodesic [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {μ : ℝ → ProbabilityDensity o}
    {μ' μ'' : ℝ → SmoothForm I M ℝ k} {S : Set ℝ} (hS : Convex ℝ S)
    (hgeo : IsProbAlphaGeodesicWith o 0 μ μ' μ'' S) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S) :
    lpFisherRaoFinsler o 0 (μ t₁).toPositiveDensity (μ' t₁) =
      lpFisherRaoFinsler o 0 (μ t₀).toPositiveDensity (μ' t₀) := by
  have henergy {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
      fisherRaoMetric o (μ b).toPositiveDensity (μ' b) (μ' b) =
        fisherRaoMetric o (μ a).toPositiveDensity (μ' a) (μ' a) := by
    let lam := (μ a).toPositiveDensity
    let F : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ smoothRpow (smoothTopFormRatio o (μ t).toSmoothForm lam)
      (smoothTopFormRatio_pos o (μ t).toPositiveDensity lam) (-1) *
      smoothTopFormRatio o (μ' t) lam * smoothTopFormRatio o (μ' t) lam
    let E_fn : ℝ → ℝ := fun t ↦ fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t)
    let F' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ -(E_fn t) • smoothTopFormRatio o (μ' t) lam
    have hE_eq (t : ℝ) : E_fn t =
        integralTopForm o (SmoothForm.funSMulₗ (F t) lam.toSmoothForm).1 :=
      fisherRaoMetric_eq_integral_lam o lam (μ t).toPositiveDensity (μ' t) (μ' t)
    have hgeo' := hgeo; rw [isProbAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hgeo'
    have hj := hgeo'.1.2.2 lam
    have hF_cont : ContinuousOn (fun p : ℝ × M ↦ F p.1 p.2) (S ×ˢ univ) :=
      ((hj.1.inv₀ fun p _ ↦ (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne').mul
        hj.2.1).mul hj.2.1 |>.congr fun p _ ↦ by simp [F, smoothRpow_apply, Real.rpow_neg_one]
    have hE_cont : ContinuousOn E_fn S :=
      (continuousOn_integralTopForm_funSMulₗ o lam hF_cont).congr fun t _ ↦ hE_eq t
    have hF'_cont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (S ×ˢ univ) :=
      ((hE_cont.comp (continuousOn_fst (s := S ×ˢ (univ : Set M)))
        fun _ h ↦ h.1).neg.mul hj.2.1).congr fun _ _ ↦ by simp [F']
    have hderiv (t : ℝ) (ht : t ∈ S) (x : M) : HasDerivAt (fun s ↦ F s x) (F' t x) t := by
      have hu := smoothTopFormRatio_pos o (μ t).toPositiveDensity lam x
      have h1 := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ _ _).mp (hgeo'.1.1 t ht) x
      have h2 := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ _ _).mp (hgeo'.1.2.1 t ht) x
      have hacc : smoothTopFormRatio o (μ'' t) lam x = (1 / 2 : ℝ) * (smoothTopFormRatio o (μ' t)
          lam x ^ 2 / smoothTopFormRatio o (μ t).toSmoothForm lam x -
          E_fn t * smoothTopFormRatio o (μ t).toSmoothForm lam x) := by
        rw [hgeo'.2.2 t ht, smoothTopFormRatio_smul, smoothTopFormRatio_sub,
          smoothTopFormRatio_funSMulₗ_left, smoothTopFormRatio_smul]
        simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.smul_apply,
          Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
          smoothTopFormRatio_eq_div o (μ' t) (μ t).toPositiveDensity lam x]; ring
      rw [show (fun s ↦ F s x) = fun s ↦ (smoothTopFormRatio o (μ s).toSmoothForm lam x)⁻¹ *
          (smoothTopFormRatio o (μ' s) lam x ^ 2) from
        funext fun s ↦ by simp [F, smoothRpow_apply, Real.rpow_neg_one, sq, mul_assoc]]
      refine ((h1.fun_inv hu.ne').fun_mul (h2.fun_pow 2)).congr_deriv ?_
      simp only [F', ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat,
        Nat.reduceSub, pow_one, hacc]; field_simp [hu.ne']; ring
    have hIcc : Icc a b ⊆ S := hS.ordConnected.out ha hb
    have hderiv_E (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt E_fn 0 t :=
      ((hasDerivAt_integralTopForm_funSMulₗ o lam (U := Ioo a b) (isOpen_Ioo.mem_nhds ht)
        (fun s hs x ↦ hderiv s (hIcc (Ioo_subset_Icc_self hs)) x) (hF'_cont.mono
          (prod_mono (Ioo_subset_Icc_self.trans hIcc) Subset.rfl))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hE_eq)).congr_deriv (by
          rw [show F' t = -(E_fn t) • smoothTopFormRatio o (μ' t) lam from rfl,
            integralTopForm_funSMulₗ_smul, funSMulₗ_smoothTopFormRatio,
            (isProbTangent_iff o _).mp (hgeo'.2.1 t (hIcc (Ioo_subset_Icc_self ht))), mul_zero])
    obtain ⟨_, _, hslope⟩ :=
      exists_hasDerivAt_eq_slope E_fn (fun _ ↦ 0) hab (hE_cont.mono hIcc) hderiv_E
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne'))
  refine (sq_eq_sq₀ (lpFisherRaoFinsler_nonneg o 0 _ _) (lpFisherRaoFinsler_nonneg o 0 _ _)).mp ?_
  rw [lpFisherRaoFinsler_zero_sq_eq_fisherRaoMetric, lpFisherRaoFinsler_zero_sq_eq_fisherRaoMetric]
  rcases lt_trichotomy t₁ t₀ with hlt | rfl | hgt
  exacts [(henergy ht₁ ht₀ hlt).symm, rfl, henergy ht₀ ht₁ hgt]

end Remark26ZeroCase

section Remark26Counterexample

private lemma integralTopForm_addCircle_eq_interval' (f : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯) :
    integralTopForm (AddCircle.orientation (1 : ℝ))
      (SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toPositiveDensity.toSmoothForm).1 =
      ∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let η := SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toPositiveDensity.toSmoothForm
  rw [AddCircle.integralTopForm_eq_setIntegral (1 : ℝ) ((η.isSmoothForm.integrableTopForm
    (isClosed_tsupport _).isCompact) (Module.Basis.singleton (Fin 1) ℝ)) 0, zero_add,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let v : Fin 1 → TangentSpace 𝓘(ℝ) (t : AddCircle (1 : ℝ)) := fun _ ↦ (1 : ℝ)
  change (SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toSmoothForm).1
    (t : AddCircle (1 : ℝ)) v = _
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    Manifold.toSmoothForm_addCircleProbDensity, AddCircle.timeForm_apply, smul_eq_mul, mul_one]
private lemma integral_sin_two_pi_pow_one :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) ^ 1 = 0 := by
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ -(1 / (2 * Real.pi)) *
      Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * x) ^ 1) x := fun x _ ↦
    (((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul
      (-(1 / (2 * Real.pi)))).congr_deriv (by
      simp only [id_eq, mul_one, pow_one]; have hpi := Real.pi_ne_zero; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (((Real.continuous_sin.comp
    (continuous_const.mul continuous_id)).pow 1).intervalIntegrable 0 1)]; simp [Real.cos_two_pi]
private lemma integral_sin_two_pi_pow_succ_succ (m : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) ^ (m + 2) =
      ((m + 1 : ℝ) / (m + 2)) * ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) ^ m := by
  let F : ℝ → ℝ := fun x ↦
    (1 / (2 * Real.pi)) * (Real.sin (2 * Real.pi * x) ^ (m + 1) * Real.cos (2 * Real.pi * x))
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((m + 1 : ℝ) * Real.sin (2 * Real.pi * x) ^ m -
      (m + 2 : ℝ) * Real.sin (2 * Real.pi * x) ^ (m + 2)) x := fun x _ ↦ by
    have hd := (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hs := (Real.hasDerivAt_sin _).comp x (by simpa using hd)
    have hc := (Real.hasDerivAt_cos _).comp x (by simpa using hd)
    refine (((hs.fun_pow (m + 1)).fun_mul hc).const_mul (1 / (2 * Real.pi))).congr_deriv ?_
    have hpi := Real.pi_ne_zero
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Function.comp_apply]
    rw [pow_succ _ (m + 1)]; field_simp; ring_nf; rw [Real.cos_sq']; ring
  have hi (k : ℕ) : IntervalIntegrable (fun x ↦ Real.sin (2 * Real.pi * x) ^ k) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow k).intervalIntegrable 0 1
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((hi m).const_mul _).sub ((hi (m + 2)).const_mul _))
  rw [show F 1 - F 0 = 0 by simp [F, Real.sin_two_pi], intervalIntegral.integral_sub
    ((hi m).const_mul _) ((hi (m + 2)).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hsub
  have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hm2]; linarith
private def evalI (c₀ c₂ c₃ c₄ : ℝ) : ℝ := c₀ + c₂ - (3 / 4) * c₃ + (9 / 4) * c₄
private def evalPow4 (a b : ℝ) : ℝ := evalI (a ^ 4) (6 * a ^ 2 * b ^ 2) (4 * a * b ^ 3) (b ^ 4)
private def evalD1Pow4 (a a' b b' : ℝ) : ℝ := evalI (4 * a ^ 3 * a')
  (12 * a * a' * b ^ 2 + 12 * a ^ 2 * b * b')
  (4 * a' * b ^ 3 + 12 * a * b ^ 2 * b') (4 * b ^ 3 * b')
private def evalE16 (a a' b b' : ℝ) : ℝ := 16 * evalI (a ^ 2 * a' ^ 2)
  (b ^ 2 * a' ^ 2 + 4 * a * b * a' * b' + a ^ 2 * b' ^ 2)
  (2 * b ^ 2 * a' * b' + 2 * a * b * b' ^ 2) (b ^ 2 * b' ^ 2)
private lemma hasDerivAt_evalPow4 {A B : ℝ → ℝ} {A' B' t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ evalPow4 (A s) (B s)) (evalD1Pow4 (A t) A' (B t) B') t :=
  ((((hA.fun_pow 4).fun_add (((hA.fun_pow 2).const_mul 6).fun_mul (hB.fun_pow 2))).fun_sub
    (((hA.const_mul 4).fun_mul (hB.fun_pow 3)).const_mul (3 / 4))).fun_add
    ((hB.fun_pow 4).const_mul (9 / 4))).congr_deriv (by simp [evalD1Pow4, evalI]; ring)
private def rcPsiFun (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x)
private lemma rcPsiFun_per : Function.Periodic rcPsiFun 1 := fun t ↦ by
  simp only [rcPsiFun, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.sin_add_two_pi, show 4 * Real.pi * (t + 1) = 4 * Real.pi * t + ((2 : ℕ) : ℝ) *
      (2 * Real.pi) by push_cast; ring, Real.cos_add_nat_mul_two_pi]
private def rcPsi : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯ := ⟨rcPsiFun_per.lift, by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact ((AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl).mp ((Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)).add (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))).contMDiff⟩
private lemma rcPsi_coe (x : ℝ) : rcPsi (x : AddCircle (1 : ℝ)) = rcPsiFun x := rfl
private lemma integral_poly4_psi (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ x in (0 : ℝ)..1, (c₀ + c₁ * rcPsiFun x + c₂ * rcPsiFun x ^ 2 +
      c₃ * rcPsiFun x ^ 3 + c₄ * rcPsiFun x ^ 4) = evalI c₀ c₂ c₃ c₄ := by
  let s (x : ℝ) := Real.sin (2 * Real.pi * x); let S (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, s x ^ k
  have hstep (k : ℕ) : S (k + 2) = ((k + 1 : ℝ) / (k + 2)) * S k :=
    integral_sin_two_pi_pow_succ_succ k
  have hS0 : S 0 = 1 := by simp [S]
  have ⟨hS2, hS4, hS6, hS8⟩ : S 2 = 1 / 2 ∧ S 4 = 3 / 8 ∧ S 6 = 5 / 16 ∧ S 8 = 35 / 128 := by
    simp only [hstep, hS0]; norm_num
  have hS_odd (k : ℕ) : S (2 * k + 1) = 0 := Nat.rec integral_sin_two_pi_pow_one
    (fun k ih ↦ by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, hstep, ih, mul_zero]) k
  have hpsi (x : ℝ) : rcPsiFun x = 1 + s x - 2 * s x ^ 2 := by simp only [rcPsiFun,
    show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  let d0 := c₀ + c₁ + c₂ + c₃ + c₄; let d1 := c₁ + 2 * c₂ + 3 * c₃ + 4 * c₄
  let d2 := -2 * c₁ - 3 * c₂ - 3 * c₃ - 2 * c₄; let d3 := -4 * c₂ - 11 * c₃ - 20 * c₄
  let d4 := 4 * c₂ + 6 * c₃ + c₄; let d5 := 12 * c₃ + 40 * c₄; let d6 := -8 * c₃ - 8 * c₄
  let d7 := -32 * c₄; let d8 := 16 * c₄
  simp_rw [show ∀ x, (c₀ + c₁ * rcPsiFun x + c₂ * rcPsiFun x ^ 2 +
      c₃ * rcPsiFun x ^ 3 + c₄ * rcPsiFun x ^ 4) = d0 * s x ^ 0 + d1 * s x ^ 1 + d2 * s x ^ 2 +
      d3 * s x ^ 3 + d4 * s x ^ 4 + d5 * s x ^ 5 + d6 * s x ^ 6 + d7 * s x ^ 7 + d8 * s x ^ 8
    from fun x ↦ by rw [hpsi]; dsimp only [d0, d1, d2, d3, d4, d5, d6, d7, d8]; ring]
  have hsum (f : ℝ → ℝ) (hf : Continuous f) (j : ℕ) (cj : ℝ) :
      ∫ x in (0 : ℝ)..1, (f x + cj * s x ^ j) = (∫ x in (0 : ℝ)..1, f x) + cj * S j :=
    have hint : IntervalIntegrable (fun x ↦ cj * s x ^ j) volume 0 1 :=
      (continuous_const.mul ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).pow j)).intervalIntegrable 0 1
    by rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 1) hint,
      intervalIntegral.integral_const_mul]
  rw [hsum _ (by fun_prop) 8 d8, hsum _ (by fun_prop) 7 d7, hsum _ (by fun_prop) 6 d6,
    hsum _ (by fun_prop) 5 d5, hsum _ (by fun_prop) 4 d4, hsum _ (by fun_prop) 3 d3,
    hsum _ (by fun_prop) 2 d2, hsum _ (by fun_prop) 1 d1, intervalIntegral.integral_const_mul]
  change d0 * S 0 + d1 * S 1 + d2 * S 2 + d3 * S 3 + d4 * S 4 + d5 * S 5 + d6 * S 6 +
    d7 * S 7 + d8 * S 8 = evalI c₀ c₂ c₃ c₄
  rw [hS0, hS_odd 0, hS2, hS_odd 1, hS4, hS_odd 2, hS6, hS_odd 3, hS8]
  dsimp only [evalI, d0, d1, d2, d3, d4, d5, d6, d7, d8]; ring
private lemma integralTopForm_addCircle_eq_evalI (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (f : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯) (hf : ∀ x : ℝ, f (x : AddCircle (1 : ℝ)) =
      c₀ + c₁ * rcPsiFun x + c₂ * rcPsiFun x ^ 2 + c₃ * rcPsiFun x ^ 3 + c₄ * rcPsiFun x ^ 4) :
    integralTopForm (AddCircle.orientation (1 : ℝ))
      (SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toPositiveDensity.toSmoothForm).1 =
      evalI c₀ c₂ c₃ c₄ := by
  rw [integralTopForm_addCircle_eq_interval']; simp_rw [hf]; exact integral_poly4_psi _ _ _ _ _
private lemma integralTopForm_addCircle_pow4 (a b : ℝ) (f : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hf : ∀ x : ℝ, f (x : AddCircle (1 : ℝ)) = (a + b * rcPsiFun x) ^ 4) :
    integralTopForm (AddCircle.orientation (1 : ℝ))
      (SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toPositiveDensity.toSmoothForm).1 =
      evalPow4 a b :=
  integralTopForm_addCircle_eq_evalI (a ^ 4) (4 * a ^ 3 * b) (6 * a ^ 2 * b ^ 2)
    (4 * a * b ^ 3) (b ^ 4) f fun x ↦ by rw [hf]; ring

private def rcP (s : ℝ) : ℝ := 1 + 6 * s ^ 2 - 3 * s ^ 3 + (9 / 4) * s ^ 4
private def rcP' (s : ℝ) : ℝ := 12 * s - 9 * s ^ 2 + 9 * s ^ 3
private def rcP'' (s : ℝ) : ℝ := 12 - 18 * s + 27 * s ^ 2
private lemma rcP_pos (s : ℝ) : 0 < rcP s := by
  rw [show rcP s = 1 + 5 * s ^ 2 + (s - (3 / 2) * s ^ 2) ^ 2 by dsimp only [rcP]; ring]; positivity
private lemma rcP_deriv (s : ℝ) : HasDerivAt rcP (rcP' s) s :=
  ((((hasDerivAt_const s (1 : ℝ)).fun_add (((hasDerivAt_id s).fun_pow 2).const_mul 6)).fun_sub
    (((hasDerivAt_id s).fun_pow 3).const_mul 3)).fun_add
    (((hasDerivAt_id s).fun_pow 4).const_mul (9 / 4))).congr_deriv (by simp [rcP']; ring)
private lemma rcP'_deriv (s : ℝ) : HasDerivAt rcP' (rcP'' s) s :=
  ((((hasDerivAt_id s).const_mul 12).fun_sub (((hasDerivAt_id s).fun_pow 2).const_mul 9)).fun_add
    (((hasDerivAt_id s).fun_pow 3).const_mul 9)).congr_deriv (by simp [rcP'']; ring)
private def rcPhi' (s : ℝ) : ℝ := 4 * (rcP s) ^ (-(1 / 2 : ℝ))
private def rcPhi (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, rcPhi' x
private lemma rcPhi_strict (s : ℝ) : HasStrictDerivAt rcPhi (rcPhi' s) s :=
  (continuous_const.mul ((show Continuous rcP by
    change Continuous fun u : ℝ ↦ 1 + 6 * u ^ 2 - 3 * u ^ 3 + (9 / 4) * u ^ 4
    fun_prop).rpow_const fun u ↦ Or.inl (rcP_pos u).ne')).integral_hasStrictDerivAt 0 s
private def rcEquiv : OpenPartialHomeomorph ℝ ℝ :=
  ((rcPhi_strict 0).hasStrictFDerivAt_equiv (by simp [rcPhi', rcP])).toOpenPartialHomeomorph rcPhi
private def rcU (t : ℝ) : ℝ := rcEquiv.symm t
private def rcU' (t : ℝ) : ℝ := (1 / 4) * (rcP (rcU t)) ^ (1 / 2 : ℝ)
private def rcU'' (t : ℝ) : ℝ := (1 / 32) * rcP' (rcU t)
private def rcA (t : ℝ) : ℝ := (rcP (rcU t)) ^ (-(1 / 4 : ℝ))
private def rcA' (t : ℝ) : ℝ := -(1 / 16) * (rcP (rcU t)) ^ (-(3 / 4 : ℝ)) * rcP' (rcU t)
private def rcA'' (t : ℝ) : ℝ := -(1 / 16) * ((-(3 / 4 : ℝ)) * (rcP (rcU t)) ^ (-(7 / 4 : ℝ)) *
  (rcP' (rcU t) * rcU' t) * rcP' (rcU t) +
  (rcP (rcU t)) ^ (-(3 / 4 : ℝ)) * (rcP'' (rcU t) * rcU' t))
private def rcB (t : ℝ) : ℝ := rcU t * rcA t
private def rcB' (t : ℝ) : ℝ := rcU' t * rcA t + rcU t * rcA' t
private def rcB'' (t : ℝ) : ℝ :=
  rcU'' t * rcA t + rcU' t * rcA' t + (rcU' t * rcA' t + rcU t * rcA'' t)
private lemma rcEquiv_zero_mem_src : (0 : ℝ) ∈ rcEquiv.source :=
  ((rcPhi_strict 0).hasStrictFDerivAt_equiv
    (by simp [rcPhi', rcP])).mem_toOpenPartialHomeomorph_source
private lemma rcU_zero : rcU 0 = 0 := by
  simpa [rcU, rcEquiv, rcPhi, intervalIntegral.integral_same] using
    rcEquiv.left_inv rcEquiv_zero_mem_src
private lemma zero_mem_rcEquiv_target : (0 : ℝ) ∈ rcEquiv.target := by
  simpa [rcEquiv, rcPhi, intervalIntegral.integral_same] using
    rcEquiv.map_source rcEquiv_zero_mem_src
private lemma rcU_deriv {t : ℝ} (ht : t ∈ rcEquiv.target) : HasDerivAt rcU (rcU' t) t := by
  refine (rcEquiv.hasDerivAt_symm ht (by simp [rcPhi', (Real.rpow_pos_of_pos (rcP_pos _) _).ne'])
    (rcPhi_strict (rcU t)).hasDerivAt).congr_deriv ?_
  have hpos := rcP_pos (rcU t); dsimp only [rcPhi', rcU']
  rw [Real.rpow_neg hpos.le, mul_inv, inv_inv, mul_comm, one_div]; ring
private lemma rcU'_deriv {t : ℝ} (ht : t ∈ rcEquiv.target) : HasDerivAt rcU' (rcU'' t) t := by
  refine ((((rcP_deriv (rcU t)).comp t (rcU_deriv ht)).rpow_const (p := (1 / 2 : ℝ))
    (Or.inl (rcP_pos (rcU t)).ne')).const_mul (1 / 4)).congr_deriv ?_
  have hpos := rcP_pos (rcU t); dsimp only [Function.comp_apply, rcU', rcU'']
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le]
  field_simp [(Real.rpow_pos_of_pos hpos (1 / 2 : ℝ)).ne']; ring
private lemma rcA_pos (t : ℝ) : 0 < rcA t := Real.rpow_pos_of_pos (rcP_pos (rcU t)) _
private lemma rcA_deriv {t : ℝ} (ht : t ∈ rcEquiv.target) : HasDerivAt rcA (rcA' t) t := by
  refine (((rcP_deriv (rcU t)).comp t (rcU_deriv ht)).rpow_const (p := -(1 / 4 : ℝ))
    (Or.inl (rcP_pos (rcU t)).ne')).congr_deriv ?_
  have hr : rcP (rcU t) ^ (-(1 / 4 : ℝ) - 1) * rcP (rcU t) ^ (1 / 2 : ℝ) =
      rcP (rcU t) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add (rcP_pos _)]; congr 1; norm_num
  dsimp only [Function.comp_apply, rcA', rcU']; rw [← hr]; ring
private lemma rcA'_deriv {t : ℝ} (ht : t ∈ rcEquiv.target) : HasDerivAt rcA' (rcA'' t) t := by
  refine (((((rcP_deriv (rcU t)).comp t (rcU_deriv ht)).rpow_const (p := -(3 / 4 : ℝ))
    (Or.inl (rcP_pos (rcU t)).ne')).const_mul (-(1 / 16))).fun_mul
    ((rcP'_deriv _).comp t (rcU_deriv ht))).congr_deriv (by
      dsimp only [Function.comp_apply, rcA'']
      rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]; ring)
private lemma rcB_deriv {t : ℝ} (ht : t ∈ rcEquiv.target) : HasDerivAt rcB (rcB' t) t :=
  (rcU_deriv ht).fun_mul (rcA_deriv ht)
private lemma rcB'_deriv {t : ℝ} (ht : t ∈ rcEquiv.target) : HasDerivAt rcB' (rcB'' t) t :=
  ((rcU'_deriv ht).fun_mul (rcA_deriv ht)).fun_add ((rcU_deriv ht).fun_mul (rcA'_deriv ht))
private lemma rcNorm_poly (t : ℝ) : evalPow4 (rcA t) (rcB t) = 1 := by
  have hpos := rcP_pos (rcU t)
  rw [show evalPow4 (rcA t) (rcB t) = rcA t ^ 4 * rcP (rcU t) by
    dsimp only [evalPow4, evalI, rcB, rcP]; ring]
  dsimp only [rcA]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hpos.le,
    show -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
private lemma rcNorm1 {t : ℝ} (ht : t ∈ rcEquiv.target) :
    evalD1Pow4 (rcA t) (rcA' t) (rcB t) (rcB' t) = 0 :=
  (hasDerivAt_evalPow4 (rcA_deriv ht) (rcB_deriv ht)).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall rcNorm_poly))
private lemma rcAcc_A (t : ℝ) :
    4 * rcA'' t = -(3 / 4) * evalE16 (rcA t) (rcA' t) (rcB t) (rcB' t) * rcA t := by
  set u := rcU t; set q := rcA t; have hpos := rcP_pos u; have hqpos := rcA_pos t
  have hqp (k : ℕ) : rcP u ^ (-((k : ℝ) / 4)) = q ^ k := by
    dsimp only [q, rcA]; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hpos.le]; congr 1; ring
  have hq_inv2 : rcP u ^ (1 / 2 : ℝ) = q⁻¹ ^ 2 := by dsimp only [q, rcA]; rw [← Real.rpow_neg
    hpos.le, neg_neg, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; norm_num
  have hq3 : rcP u ^ (-(3 / 4 : ℝ)) = q ^ 3 := by convert hqp 3 using 2
  have hq7 : rcP u ^ (-(7 / 4 : ℝ)) = q ^ 7 := by convert hqp 7 using 2
  have hq4 : q ^ 4 = (rcP u)⁻¹ := by
    rw [← hqp 4]; norm_num [show -((4 : ℕ) : ℝ) / 4 = -1 by norm_num, Real.rpow_neg_one]
  rw [← sub_eq_zero]; dsimp only [rcA'', rcA', rcU', rcB, rcB', evalE16, evalI]
  simp only [show rcU t = u from rfl, show rcA t = q from rfl, hq_inv2, hq3, hq7, inv_eq_one_div]
  field_simp [hqpos.ne']; ring_nf
  rw [show q ^ 9 = q * (rcP u)⁻¹ ^ 2 by rw [show (9 : ℕ) = 1 + 4 * 2 by rfl, pow_add, pow_one,
      pow_mul, hq4], show q ^ 5 = q * (rcP u)⁻¹ by rw [pow_succ', hq4]]
  field_simp [hpos.ne']; dsimp only [rcP, rcP', rcP'']; ring
private lemma rcAcc_B (t : ℝ) :
    4 * rcB'' t = -(3 / 4) * evalE16 (rcA t) (rcA' t) (rcB t) (rcB' t) * rcB t := by
  have hpos := rcP_pos (rcU t)
  have hkill : rcU'' t * rcA t + 2 * rcU' t * rcA' t = 0 := by
    dsimp only [rcU'', rcA, rcU', rcA']
    rw [show 1 / 32 * rcP' (rcU t) * rcP (rcU t) ^ (-(1 / 4 : ℝ)) + 2 * (1 / 4 *
        rcP (rcU t) ^ (1 / 2 : ℝ)) * (-(1 / 16) * rcP (rcU t) ^ (-(3 / 4 : ℝ)) * rcP' (rcU t)) =
      (1 / 32) * rcP' (rcU t) * (rcP (rcU t) ^ (-(1 / 4 : ℝ)) -
        rcP (rcU t) ^ (1 / 2 : ℝ) * rcP (rcU t) ^ (-(3 / 4 : ℝ))) by ring,
      ← Real.rpow_add hpos, show (1 / 2 : ℝ) + -(3 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num]; ring
  rw [show rcB'' t = rcU t * rcA'' t by dsimp only [rcB'']; linarith,
    show 4 * (rcU t * rcA'' t) = rcU t * (4 * rcA'' t) by ring, rcAcc_A t]; dsimp only [rcB]; ring
private lemma rc_contOn_target : ContinuousOn rcA rcEquiv.target ∧
    ContinuousOn rcA' rcEquiv.target ∧ ContinuousOn rcA'' rcEquiv.target ∧
    ContinuousOn rcB rcEquiv.target ∧ ContinuousOn rcB' rcEquiv.target ∧
    ContinuousOn rcB'' rcEquiv.target := by
  have hc {f f' : ℝ → ℝ} (h : ∀ t ∈ rcEquiv.target, HasDerivAt f (f' t) t) :
      ContinuousOn f rcEquiv.target := fun _ ht ↦ (h _ ht).continuousAt.continuousWithinAt
  have hA := hc (fun _ ↦ rcA_deriv); have hA' := hc (fun _ ↦ rcA'_deriv)
  have hB := hc (fun _ ↦ rcB_deriv); have hB' := hc (fun _ ↦ rcB'_deriv)
  have hE : ContinuousOn (fun t ↦ evalE16 (rcA t) (rcA' t) (rcB t) (rcB' t)) rcEquiv.target :=
    by simp only [evalE16, evalI]; fun_prop (disch := assumption)
  exact ⟨hA, hA', ((continuousOn_const (c := -(3 / 16 : ℝ))).mul (hE.mul hA)).congr fun _ _ ↦ by
      dsimp only [Pi.mul_apply]; linarith [rcAcc_A ‹_›], hB, hB',
    ((continuousOn_const (c := -(3 / 16 : ℝ))).mul (hE.mul hB)).congr fun _ _ ↦ by
      dsimp only [Pi.mul_apply]; linarith [rcAcc_B ‹_›]⟩
private def rcGFun (a b : ℝ) : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯ := a • 1 + b • rcPsi
private lemma rcGFun_coe (a b x : ℝ) : rcGFun a b (x : AddCircle (1 : ℝ)) = a + b * rcPsiFun x := by
  simp [rcGFun, rcPsi_coe]
private lemma hasDerivAt_rcGFun {A B : ℝ → ℝ} {A' B' t : ℝ} (hA : HasDerivAt A A' t)
    (hB : HasDerivAt B B' t) (x : AddCircle (1 : ℝ)) :
    HasDerivAt (fun s ↦ rcGFun (A s) (B s) x) (rcGFun A' B' x) t := by
  simpa [rcGFun] using ((hA.fun_mul (hasDerivAt_const t (1 : ℝ))).fun_add
    (hB.fun_mul (hasDerivAt_const t (rcPsi x))))
private lemma continuousOn_rcGFun {A B : ℝ → ℝ} {S : Set ℝ} (hA : ContinuousOn A S)
    (hB : ContinuousOn B S) :
    ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ rcGFun (A p.1) (B p.1) p.2) (S ×ˢ univ) :=
  ((hA.comp (continuousOn_fst (s := S ×ˢ (univ : Set (AddCircle (1 : ℝ))))) fun _ h ↦ h.1).add
    ((hB.comp (continuousOn_fst (s := S ×ˢ (univ : Set (AddCircle (1 : ℝ))))) fun _ h ↦ h.1).mul
      ((map_continuous rcPsi).comp continuous_snd).continuousOn)).congr fun _ _ ↦ by simp [rcGFun]

/-- **Remark 2.6 ($\alpha \ne 0$ counterexample on `AddCircle (1 : ℝ)`):** at $\alpha = 1/2$
($p = 4$), there exists an explicit $\overline{\nabla}^{(1/2)}$-geodesic on `AddCircle (1 : ℝ)`
starting at `addCircleProbDensity` with initial velocity $(\sin(2\pi t) + \cos(4\pi t))\,dt$ along
which $\frac{d}{dt}\big|_{t=0} F_4(\dot\mu(t))^4 = \frac{9}{4} \ne 0$, so `lpFisherRaoFinsler`
is not conserved. -/
theorem not_const_lpFisherRaoFinsler_probAlphaGeodesic_addCircle :
    let o := AddCircle.orientation (1 : ℝ)
    ∃ (μ : ℝ → ProbabilityDensity o)
      (μ' μ'' : ℝ → SmoothForm 𝓘(ℝ) (AddCircle (1 : ℝ)) ℝ 1) (δ : ℝ),
      0 < δ ∧ IsProbAlphaGeodesicWith o (1 / 2) μ μ' μ'' (Ioo (-δ) δ) ∧
        μ 0 = Manifold.addCircleProbDensity ∧
        HasDerivAt (fun t ↦ (lpFisherRaoFinsler o (1 / 2) (μ t).toPositiveDensity (μ' t)) ^ 4)
          (9 / 4) 0 ∧
        ∃ t ∈ Ioo (-δ) δ,
          lpFisherRaoFinsler o (1 / 2) (μ t).toPositiveDensity (μ' t) ≠
            lpFisherRaoFinsler o (1 / 2) (μ 0).toPositiveDensity (μ' 0) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let o := AddCircle.orientation (1 : ℝ); let lam := Manifold.addCircleProbDensity.toPositiveDensity
  have hu_ev : ∀ᶠ t in 𝓝 (0 : ℝ), |rcU t| < 1 / 4 := (rcEquiv.continuousOn_invFun.continuousAt
    (rcEquiv.open_target.mem_nhds zero_mem_rcEquiv_target)).eventually (by
      rw [show rcEquiv.invFun 0 = 0 from rcU_zero]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (rcEquiv.open_target.mem_nhds zero_mem_rcEquiv_target) hu_ev)
  have hIoo_sub : Ioo (-δ) δ ⊆ rcEquiv.target := fun t ht ↦
    (hδ_ball (by simpa [Real.dist_eq, abs_lt] using ht)).1
  have hu_small : ∀ t ∈ Ioo (-δ) δ, |rcU t| < 1 / 4 := fun t ht ↦
    (hδ_ball (by simpa [Real.dist_eq, abs_lt] using ht)).2
  let g_fun (t : ℝ) := rcGFun (rcA t) (rcB t); let g'_fun (t : ℝ) := rcGFun (rcA' t) (rcB' t)
  let g''_fun (t : ℝ) := rcGFun (rcA'' t) (rcB'' t)
  have hg_pos {t : ℝ} (ht : t ∈ Ioo (-δ) δ) (x : AddCircle (1 : ℝ)) : 0 < g_fun t x := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 : |rcU t * rcPsiFun s| < 1 / 2 := by
      have hbd : |rcPsiFun s| ≤ 2 := (abs_add_le _ _).trans (by
        linarith [Real.abs_sin_le_one (2 * Real.pi * s), Real.abs_cos_le_one (4 * Real.pi * s)])
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hbd (abs_nonneg (rcU t)), hu_small t ht]
    rw [show g_fun t (s : AddCircle (1 : ℝ)) = rcA t * (1 + rcU t * rcPsiFun s) by
      dsimp only [g_fun]; rw [rcGFun_coe]; dsimp only [rcB]; ring]
    exact mul_pos (rcA_pos t) (by linarith [(abs_lt.mp h1).1])
  have hg4_int (t : ℝ) :
      integralTopForm o (SmoothForm.funSMulₗ (g_fun t ^ 4) lam.toSmoothForm).1 = 1 := by
    rw [integralTopForm_addCircle_pow4 (rcA t) (rcB t) _ fun x ↦ by simp [g_fun, rcGFun_coe],
      rcNorm_poly t]
  let μ : ℝ → ProbabilityDensity o := fun t ↦ @dite _ (t ∈ Ioo (-δ) δ) (Classical.propDecidable _)
    (fun ht ↦ ⟨⟨SmoothForm.funSMulₗ (g_fun t ^ 4) lam.toSmoothForm,
      lam.isPositive.funSMulₗ fun x ↦ pow_pos (hg_pos ht x) 4⟩, hg4_int t⟩)
    (fun _ ↦ Manifold.addCircleProbDensity)
  let μ' : ℝ → SmoothForm 𝓘(ℝ) (AddCircle (1 : ℝ)) ℝ 1 := fun t ↦
    SmoothForm.funSMulₗ ((4 : ℝ) • (g_fun t ^ 3 * g'_fun t)) lam.toSmoothForm
  let μ'' : ℝ → SmoothForm 𝓘(ℝ) (AddCircle (1 : ℝ)) ℝ 1 := fun t ↦
    SmoothForm.funSMulₗ ((12 : ℝ) • (g_fun t ^ 2 * g'_fun t ^ 2) +
      (4 : ℝ) • (g_fun t ^ 3 * g''_fun t)) lam.toSmoothForm
  have hμ_mem {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : (μ t).toSmoothForm =
      SmoothForm.funSMulₗ (g_fun t ^ 4) lam.toSmoothForm := by dsimp only [μ]; split_ifs; rfl
  have hratio {t : ℝ} (ht : t ∈ Ioo (-δ) δ) (x : AddCircle (1 : ℝ)) :
      smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity x = 4 * (g'_fun t x / g_fun t x) := by
    rw [smoothTopFormRatio_eq_div o (μ' t) (μ t).toPositiveDensity lam x, hμ_mem ht]
    simp only [μ', smoothTopFormRatio_funSMulₗ, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_pow, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    field_simp [(hg_pos ht x).ne']
  have hE_eval {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : fisherRaoMetric o (μ t).toPositiveDensity
      (μ' t) (μ' t) = evalE16 (rcA t) (rcA' t) (rcB t) (rcB' t) := by
    rw [fisherRaoMetric_eq_integral_lam o lam (μ t).toPositiveDensity (μ' t) (μ' t),
      integralTopForm_addCircle_eq_evalI (16 * (rcA t ^ 2 * rcA' t ^ 2))
        (16 * (2 * rcA t * rcB t * rcA' t ^ 2 + 2 * rcA t ^ 2 * rcA' t * rcB' t))
        (16 * (rcB t ^ 2 * rcA' t ^ 2 + 4 * rcA t * rcB t * rcA' t * rcB' t +
          rcA t ^ 2 * rcB' t ^ 2))
        (16 * (2 * rcB t ^ 2 * rcA' t * rcB' t + 2 * rcA t * rcB t * rcB' t ^ 2))
        (16 * (rcB t ^ 2 * rcB' t ^ 2)) _ fun x ↦ by
      simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow, Pi.mul_apply,
        Pi.smul_apply, Pi.pow_apply, smul_eq_mul, smoothRpow_apply, Real.rpow_neg_one, hμ_mem ht,
        μ', g_fun, g'_fun, smoothTopFormRatio_funSMulₗ, rcGFun_coe]
      field_simp [(by simpa only [g_fun, rcGFun_coe] using
        (hg_pos ht (x : AddCircle (1 : ℝ))).ne' : rcA t + rcB t * rcPsiFun x ≠ 0)]; ring]
    dsimp only [evalE16, evalI]; ring
  have hgeo : IsProbAlphaGeodesicWith o (1 / 2) μ μ' μ'' (Ioo (-δ) δ) := by
    rw [isProbAlphaGeodesicWith_def, hasDensCurveJetsOn_def]
    obtain ⟨hAc, hA'c, hA''c, hBc, hB'c, hB''c⟩ := rc_contOn_target
    have hg_p := continuousOn_rcGFun (hAc.mono hIoo_sub) (hBc.mono hIoo_sub)
    have hg'_p := continuousOn_rcGFun (hA'c.mono hIoo_sub) (hB'c.mono hIoo_sub)
    have hg''_p := continuousOn_rcGFun (hA''c.mono hIoo_sub) (hB''c.mono hIoo_sub)
    refine ⟨⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun lam₀ ↦ ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam]; intro x
      refine (((hasDerivAt_rcGFun (rcA_deriv (hIoo_sub ht)) (rcB_deriv (hIoo_sub ht)) x).fun_pow
        4).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          rw [hμ_mem hs, smoothTopFormRatio_funSMulₗ]; rfl)).congr_deriv
        (by simp [μ', smoothTopFormRatio_funSMulₗ]; ring)
    · rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam]; intro x
      rw [show (fun s ↦ smoothTopFormRatio o (μ' s) lam x) =
        fun s ↦ 4 * (g_fun s x ^ 3 * g'_fun s x) from
          funext fun s ↦ by simp [μ', smoothTopFormRatio_funSMulₗ]]
      refine ((((hasDerivAt_rcGFun (rcA_deriv (hIoo_sub ht)) (rcB_deriv (hIoo_sub ht)) x).fun_pow
        3).fun_mul (hasDerivAt_rcGFun (rcA'_deriv (hIoo_sub ht))
          (rcB'_deriv (hIoo_sub ht)) x)).const_mul 4).congr_deriv
        (by simp [μ'', smoothTopFormRatio_funSMulₗ]; ring)
    · have hc_smul (F : ℝ → C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯) (hF : ContinuousOn
          (fun p : ℝ × AddCircle (1 : ℝ) ↦ F p.1 p.2) (Ioo (-δ) δ ×ˢ univ)) : ContinuousOn
          (fun p : ℝ × AddCircle (1 : ℝ) ↦
            smoothTopFormRatio o (SmoothForm.funSMulₗ (F p.1) lam.toSmoothForm) lam₀ p.2)
          (Ioo (-δ) δ ×ˢ univ) := (hF.mul ((map_continuous
        (smoothTopFormRatio o lam.toSmoothForm lam₀)).comp continuous_snd).continuousOn).congr
        fun p _ ↦ by rw [← smoothTopFormRatio_mul_ratio o _ lam lam₀, ContMDiffMap.coe_mul,
          Pi.mul_apply, smoothTopFormRatio_funSMulₗ]; rfl
      refine ⟨(hc_smul (fun t ↦ g_fun t ^ 4) (hg_p.pow 4)).congr fun p hp ↦ by rw [hμ_mem hp.1],
        hc_smul (fun t ↦ (4 : ℝ) • (g_fun t ^ 3 * g'_fun t))
          (continuousOn_const.smul ((hg_p.pow 3).mul hg'_p)),
        hc_smul (fun t ↦ (12 : ℝ) • (g_fun t ^ 2 * g'_fun t ^ 2) +
            (4 : ℝ) • (g_fun t ^ 3 * g''_fun t))
          ((continuousOn_const.smul ((hg_p.pow 2).mul (hg'_p.pow 2))).add
            (continuousOn_const.smul ((hg_p.pow 3).mul hg''_p)))⟩
    · rw [isProbTangent_iff, integralTopForm_addCircle_eq_evalI (4 * rcA t ^ 3 * rcA' t)
        (12 * rcA t ^ 2 * rcA' t * rcB t + 4 * rcA t ^ 3 * rcB' t)
        (12 * rcA t * rcA' t * rcB t ^ 2 + 12 * rcA t ^ 2 * rcB t * rcB' t)
        (4 * rcA' t * rcB t ^ 3 + 12 * rcA t * rcB t ^ 2 * rcB' t) (4 * rcB t ^ 3 * rcB' t) _
        fun x ↦ by simp [g_fun, g'_fun, rcGFun_coe]; ring]
      exact rcNorm1 (hIoo_sub ht)
    · rw [← funSMulₗ_smoothTopFormRatio o (μ'' t) lam, ← funSMulₗ_smoothTopFormRatio o
        (((1 + (1 / 2 : ℝ)) / 2) • (SmoothForm.funSMulₗ
          (smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity) (μ' t) -
          fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) • (μ t).toSmoothForm)) lam]
      refine congrArg (fun f ↦ SmoothForm.funSMulₗ f lam.toSmoothForm) ?_; ext x
      have hacc_g : 4 * g''_fun t x = -(3 / 4) *
          fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) * g_fun t x := by
        rw [hE_eval ht]; simp only [g''_fun, g_fun, rcGFun, ContMDiffMap.coe_add,
          ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_one,
          Pi.one_apply, mul_one]; linear_combination rcAcc_A t + rcPsi x * rcAcc_B t
      have hL : smoothTopFormRatio o (μ'' t) lam x = 12 * (g_fun t x ^ 2 * g'_fun t x ^ 2) +
          4 * (g_fun t x ^ 3 * g''_fun t x) := by simp [μ'', smoothTopFormRatio_funSMulₗ]
      have hR : smoothTopFormRatio o (((1 + (1 / 2 : ℝ)) / 2) • (SmoothForm.funSMulₗ
            (smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity) (μ' t) -
            fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) • (μ t).toSmoothForm))
          lam x = ((1 + (1 / 2 : ℝ)) / 2) * (4 * (g'_fun t x / g_fun t x) *
            (4 * (g_fun t x ^ 3 * g'_fun t x)) -
            fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) * g_fun t x ^ 4) := by
        rw [smoothTopFormRatio_smul, smoothTopFormRatio_sub, smoothTopFormRatio_funSMulₗ_left,
          smoothTopFormRatio_smul]; simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_sub,
          ContMDiffMap.coe_mul, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
          hratio ht x, hμ_mem ht]; simp [μ', smoothTopFormRatio_funSMulₗ]
      rw [hL, hR, show 4 * (g_fun t x ^ 3 * g''_fun t x) = g_fun t x ^ 3 * (4 * g''_fun t x) by
        ring, hacc_g]; field_simp [(hg_pos ht x).ne']; ring
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hμ0 : μ 0 = Manifold.addCircleProbDensity := ProbabilityDensity.ext <| by
    rw [hμ_mem h0_mem, show g_fun 0 = 1 by ext x; simp [g_fun, rcGFun, rcA, rcB, rcU_zero, rcP],
      one_pow]
    ext x; simp only [SmoothForm.coe_funSMulₗ, ContMDiffMap.coe_one, Pi.one_apply, one_smul]; rfl
  let F4 : ℝ → ℝ := fun t ↦ 256 * evalPow4 (rcA' t) (rcB' t)
  have hF4_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      (lpFisherRaoFinsler o (1 / 2) (μ t).toPositiveDensity (μ' t)) ^ 4 = F4 t := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht; rw [lpFisherRaoFinsler_def]
    have heq : integralTopForm o (fun x ↦ |smoothTopFormRatio o (μ' t)
        (μ t).toPositiveDensity x| ^ (2 / (1 - (1 / 2 : ℝ))) • (μ t).toSmoothForm.1 x) =
        F4 t := by
      rw [show (fun x ↦ |smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity x| ^
            (2 / (1 - (1 / 2 : ℝ))) • (μ t).toSmoothForm.1 x) =
          (SmoothForm.funSMulₗ ((256 : ℝ) • g'_fun t ^ 4) lam.toSmoothForm).1 from
        funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
          simp only [ContinuousAlternatingMap.smul_apply, hμ_mem ht, SmoothForm.coe_funSMulₗ,
            hratio ht x, smul_eq_mul, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow, Pi.smul_apply,
            Pi.pow_apply, show (2 : ℝ) / (1 - 1 / 2) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, mul_pow, div_pow]
          field_simp [(hg_pos ht x).ne']; norm_num; ring,
        integralTopForm_addCircle_pow4 (4 * rcA' t) (4 * rcB' t) _ fun x ↦ by
          simp [g'_fun, rcGFun_coe]; ring]
      dsimp only [F4, evalPow4, evalI]; ring
    have hnn : 0 ≤ F4 t := heq ▸ integralTopForm_nonneg o fun x b hb ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _)
      (((isPositiveTopForm_iff o (μ t).toSmoothForm).mp (μ t).isPositive x b hb).le)
    rw [heq, show ((1 - (1 / 2 : ℝ)) / 2) = (4 : ℝ)⁻¹ by norm_num, ← Real.rpow_natCast _ 4,
      Nat.cast_ofNat, ← Real.rpow_mul hnn, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  have hF4_deriv : HasDerivAt (fun t ↦
      (lpFisherRaoFinsler o (1 / 2) (μ t).toPositiveDensity (μ' t)) ^ 4) (9 / 4) 0 := by
    refine (((hasDerivAt_evalPow4 (rcA'_deriv zero_mem_rcEquiv_target) (rcB'_deriv
      zero_mem_rcEquiv_target)).const_mul 256).congr_of_eventuallyEq hF4_eq).congr_deriv ?_
    dsimp only [evalD1Pow4, evalI]
    rw [show rcA' 0 = 0 by simp [rcA', rcU_zero, rcP'],
      show rcB' 0 = 1 / 4 by simp [rcB', rcU', rcA, rcA', rcU_zero, rcP, rcP'],
      show rcA'' 0 = -(3 / 16) by simp [rcA'', rcU', rcU_zero, rcP, rcP', rcP'']; norm_num,
      show rcB'' 0 = 0 by simp [rcB'', rcU'', rcA', rcA'', rcU', rcU_zero, rcP, rcP', rcP'']]
    norm_num
  refine ⟨μ, μ', μ'', δ, hδ_pos, hgeo, hμ0, hF4_deriv, ?_⟩; by_contra hconst; push Not at hconst
  have hzero := hF4_deriv.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht using by rw [hconst t ht]))
  norm_num at hzero

end Remark26Counterexample
end Papers.arxiv_2508_00371
end
