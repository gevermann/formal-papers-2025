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

public import Papers.arxiv_2508_00371.ProbCurvature

import Mathlib.Analysis.MeanInequalities
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Properties of the Amari–Čencov $\alpha$-Connections on $\mathrm{Dens}_+(M)$ (`arXiv:2508.00371`)

Properties of $\nabla^{(\alpha)}$ on $\mathrm{Dens}_+(M)$, formalized under standard Lean axioms:
$\mathrm{Diff}_+(M)$-invariance, torsion-freeness, Fisher–Rao $(\alpha, -\alpha)$-duality,
$\alpha$-divergence nonnegativity and third-variation Eguchi identity, and $L^p$-Fisher–Rao Finsler
invariance, definiteness, Minkowski triangle inequality, and $\Psi_p$-pullback on $(-1, 1)$.

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`):
  - `\label{lem:alphacon_dens}`, `\label{dens_prop1}`–`\label{dens_prop4}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section AlphaConnectionsSec

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) : (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_mul_left (f g : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (f * g) μ = SmoothForm.funSMulₗ f (SmoothForm.funSMulₗ g μ) := by
  ext x v; simp [mul_assoc]

private lemma hasSmoothFormDerivAt_of_hasDensDirDerivAt [NeZero k]
    {o : Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o b μ a w) :
    HasSmoothFormDerivAt (fun t ↦ b (densRay o μ a t)) w 0 :=
  (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ _ _ _).mpr
    ((hasDensDirDerivAt_iff_smoothTopFormRatio o μ _ _ _ _).mp h)

/-- Symmetry of Radon–Nikodym scalar multiplication `(a / μ) • b = (b / μ) • a` for top forms. -/
theorem funSMulₗ_smoothTopFormRatio_comm [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (smoothTopFormRatio o a μ) b =
      SmoothForm.funSMulₗ (smoothTopFormRatio o b μ) a := by
  conv_lhs => rw [← funSMulₗ_smoothTopFormRatio o b μ]
  rw [← funSMulₗ_mul_left, mul_comm, funSMulₗ_mul_left, funSMulₗ_smoothTopFormRatio]

/-! ### Pushforward invariance, torsion-freeness, and Fisher–Rao duality on Dens+(M) -/

private lemma hasSmoothFormDerivAt_mpushforward_iff [NeZero k]
    {o : Manifold.Orientation I M (Fin k)} (lam : PositiveDensity o) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (γ : ℝ → SmoothForm I M ℝ k)
    (γ' : SmoothForm I M ℝ k) (t₀ : ℝ) :
    HasSmoothFormDerivAt (fun t ↦ Manifold.mpushforward φ (γ t)) (Manifold.mpushforward φ γ') t₀ ↔
      HasSmoothFormDerivAt γ γ' t₀ := by
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o (lam.mpushforward φ hφ),
    hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam]
  simp_rw [smoothTopFormRatio_mpushforward o φ hφ _ lam]
  exact ⟨fun h y ↦ by simpa using h (φ y), fun h x ↦ h (φ.symm x)⟩

private lemma smoothFormDeriv_mpushforward [NeZero k] {o : Manifold.Orientation I M (Fin k)}
    (lam : PositiveDensity o) (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (γ : ℝ → SmoothForm I M ℝ k) (t₀ : ℝ) :
    smoothFormDeriv (fun t ↦ Manifold.mpushforward φ (γ t)) t₀ =
      Manifold.mpushforward φ (smoothFormDeriv γ t₀) := by
  by_cases hex : ∃ w, HasSmoothFormDerivAt γ w t₀
  · obtain ⟨w, hw⟩ := hex
    rw [hw.smoothFormDeriv_eq,
      ((hasSmoothFormDerivAt_mpushforward_iff lam φ hφ γ w t₀).mpr hw).smoothFormDeriv_eq]
  · have hex' : ¬ ∃ u, HasSmoothFormDerivAt (fun t ↦ Manifold.mpushforward φ (γ t)) u t₀ :=
      fun ⟨u, hu⟩ ↦ hex ⟨Manifold.mpushforward φ⁻¹ u,
        (hasSmoothFormDerivAt_mpushforward_iff lam φ hφ γ _ t₀).mp
          (by simpa only [Manifold.mpushforward_mpushforward_inv] using hu)⟩
    classical rw [smoothFormDeriv_def, smoothFormDeriv_def]; simp [hex, hex']

private lemma densRay_mpushforward_inv {o : Manifold.Orientation I M (Fin k)} (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (hφ_inv : Diffeomorph.IsOrientationPreserving o o φ⁻¹)
    (μ : PositiveDensity o) (v : SmoothForm I M ℝ k) (t : ℝ) :
    (densRay o (μ.mpushforward φ hφ) (Manifold.mpushforward φ v) t).mpushforward φ⁻¹ hφ_inv =
      densRay o μ v t := by
  have hiff :
      IsPositiveTopForm o ((μ.mpushforward φ hφ).toSmoothForm + t • Manifold.mpushforward φ v) ↔
        IsPositiveTopForm o (μ.toSmoothForm + t • v) := by
    rw [PositiveDensity.toSmoothForm_mpushforward, ← Manifold.mpushforward_smul,
      ← Manifold.mpushforward_add]
    exact ⟨fun hp ↦ by simpa only [Manifold.mpushforward_inv_mpushforward] using
      IsPositiveTopForm.mpushforward hp hφ_inv, fun hp ↦ hp.mpushforward hφ⟩
  classical apply PositiveDensity.ext
  rw [PositiveDensity.toSmoothForm_mpushforward, densRay_def, densRay_def]
  split_ifs with h1 h2 h2
  · simp [PositiveDensity.toSmoothForm_mpushforward, Manifold.mpushforward_add,
      Manifold.mpushforward_smul]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · simp [PositiveDensity.toSmoothForm_mpushforward]

/-- Pushforward of a vector field on $\mathrm{Dens}_+(M)$ along an orientation-preserving
diffeomorphism `φ`: $(\varphi_* a)(\mu) = \varphi_*(a(\varphi^{-1}_* \mu))$. -/
def densVecPushforward (o : Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (a : PositiveDensity o → SmoothForm I M ℝ k)
    (μ : PositiveDensity o) : SmoothForm I M ℝ k :=
  Manifold.mpushforward φ (a (μ.mpushforward φ⁻¹ (hφ.symm (by simp))))

theorem densVecPushforward_def (o : Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (a : PositiveDensity o → SmoothForm I M ℝ k)
    (μ : PositiveDensity o) : densVecPushforward o φ hφ a μ =
      Manifold.mpushforward φ (a (μ.mpushforward φ⁻¹ (hφ.symm (by simp)))) := (rfl)

@[simp, grind =] theorem densVecPushforward_mpushforward (o : Manifold.Orientation I M (Fin k))
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (a : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densVecPushforward o φ hφ a (μ.mpushforward φ hφ) = Manifold.mpushforward φ (a μ) := by
  rw [densVecPushforward_def, show (μ.mpushforward φ hφ).mpushforward φ⁻¹ (hφ.symm (by simp)) = μ
    from PositiveDensity.ext (by simp [PositiveDensity.toSmoothForm_mpushforward])]

/-- Pushforward equivariance of `densDirDeriv` under $\mathrm{Diff}_+(M)$. -/
theorem densDirDeriv_densVecPushforward [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o)
    (v : SmoothForm I M ℝ k) :
    densDirDeriv o (densVecPushforward o φ hφ b) (μ.mpushforward φ hφ)
      (Manifold.mpushforward φ v) = Manifold.mpushforward φ (densDirDeriv o b μ v) := by
  rw [densDirDeriv_def, densDirDeriv_def]
  have hfun : (fun t ↦ densVecPushforward o φ hφ b
      (densRay o (μ.mpushforward φ hφ) (Manifold.mpushforward φ v) t)) =
      fun t ↦ Manifold.mpushforward φ (b (densRay o μ v t)) := funext fun t ↦ by
    rw [densVecPushforward_def, densRay_mpushforward_inv φ hφ (hφ.symm (by simp)) μ v t]
  rw [hfun, smoothFormDeriv_mpushforward μ φ hφ]

/-- Invariance of the Amari–Čencov $\alpha$-connection $\nabla^{(\alpha)}$ on $\mathrm{Dens}_+(M)$
under the pushforward action of $\mathrm{Diff}_+(M)$. -/
theorem densAlphaConn_mpushforward [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (a b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densAlphaConn o α (densVecPushforward o φ hφ a) (densVecPushforward o φ hφ b)
      (μ.mpushforward φ hφ) = Manifold.mpushforward φ (densAlphaConn o α a b μ) := by
  rw [densAlphaConn_def, densAlphaConn_def, densVecPushforward_mpushforward,
    densVecPushforward_mpushforward, densDirDeriv_densVecPushforward,
    smoothTopFormRatio_mpushforward_eq_comp, ← Manifold.mpushforward_funSMulₗ,
    ← Manifold.mpushforward_smul, ← Manifold.mpushforward_sub]

/-- Torsion-freeness of $\nabla^{(\alpha)}$ on $\mathrm{Dens}_+(M)$ for all $\alpha$. -/
theorem isDensTorsionFree_densAlphaConn [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (α : ℝ) : IsDensTorsionFree o (densAlphaConn o α) :=
  (isDensTorsionFree_def o _).mpr fun a b _ _ μ ↦ by
    rw [densAlphaConn_def, densAlphaConn_def, densLieBracket_def,
      funSMulₗ_smoothTopFormRatio_comm o μ (a μ) (b μ)]; abel

private lemma fisherRaoMetric_eq_int_ratio [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (u w : SmoothForm I M ℝ k) :
    fisherRaoMetric o μ u w =
      integralTopForm o (SmoothForm.funSMulₗ (smoothTopFormRatio o u μ) w).1 := by
  rw [fisherRaoMetric_def, funSMulₗ_mul_left, funSMulₗ_smoothTopFormRatio]

/-- The Fisher–Rao metric is a smooth Riemannian metric on $\mathrm{Dens}_+(M)$. -/
theorem isDensRiemannianMetric_fisherRaoMetric [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) : IsDensRiemannianMetric o (fisherRaoMetric o) where
  symm := fisherRaoMetric_symm o
  add_left := fisherRaoMetric_add_left o
  smul_left := fisherRaoMetric_smul_left o
  pos_def μ _ ha := fisherRaoMetric_self_pos o μ ha
  contDiffAt_plane μ a b u v hu hv := by
    let P : ℝ × ℝ → PositiveDensity o := fun p ↦ densPlane o μ a b p.1 p.2
    have hP : IsSmoothDensFamilyAt o P (0, 0) :=
      (isSmoothDensFamilyAt_def o P (0, 0)).mpr (isSmoothFormFamilyAt_densPlane o μ a b)
    exact hP.contDiffAt_fisherRaoMetric (hu.smooth_comp P (0, 0) hP) (hv.smooth_comp P (0, 0) hP)

/-- Duality of $(\nabla^{(\alpha)}, \nabla^{(-\alpha)})$ on
$(\mathrm{Dens}_+(M), G^{\mathrm{FR}})$. -/
theorem hasDerivAt_fisherRaoMetric_densAlphaConn_dual [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    {a b c : PositiveDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothDensVecField o a) (hb : IsSmoothDensVecField o b) (μ : PositiveDensity o) :
    HasDerivAt (fun t ↦ fisherRaoMetric o (densRay o μ (c μ) t) (a (densRay o μ (c μ) t))
        (b (densRay o μ (c μ) t)))
      (fisherRaoMetric o μ (densAlphaConn o α c a μ) (b μ) +
        fisherRaoMetric o μ (a μ) (densAlphaConn o (-α) c b μ)) 0 := by
  let μt : ℝ → PositiveDensity o := densRay o μ (c μ)
  have hμ_fam : IsSmoothDensFamilyAt o μt 0 :=
    (isSmoothDensFamilyAt_def o μt 0).mpr (isSmoothFormFamilyAt_densRay o μ (c μ))
  have hμ_d : HasSmoothFormDerivAt (fun t ↦ (μt t).toSmoothForm) (c μ) 0 :=
    hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ (c μ))
  have ha_d : HasSmoothFormDerivAt (fun t ↦ a (μt t)) (densDirDeriv o a μ (c μ)) 0 :=
    hasSmoothFormDerivAt_of_hasDensDirDerivAt (ha.hasDensDirDerivAt μ (c μ))
  have hb_d : HasSmoothFormDerivAt (fun t ↦ b (μt t)) (densDirDeriv o b μ (c μ)) 0 :=
    hasSmoothFormDerivAt_of_hasDensDirDerivAt (hb.hasDensDirDerivAt μ (c μ))
  refine (hasDerivAt_fisherRaoMetric o hμ_fam (ha.smooth_comp μt 0 hμ_fam)
    (hb.smooth_comp μt 0 hμ_fam) hμ_d ha_d hb_d).congr_deriv ?_
  dsimp only [μt]; rw [densRay_zero]
  have hneg_l (u v : SmoothForm I M ℝ k) :
      fisherRaoMetric o μ (-u) v = -fisherRaoMetric o μ u v := by
    rw [← neg_one_smul ℝ u, fisherRaoMetric_smul_left, neg_one_mul]
  have hneg_r (u v : SmoothForm I M ℝ k) :
      fisherRaoMetric o μ u (-v) = -fisherRaoMetric o μ u v := by
    rw [← neg_one_smul ℝ v, fisherRaoMetric_smul_right, neg_one_mul]
  rw [densAlphaConn_def, densAlphaConn_def, sub_eq_add_neg (densDirDeriv o a μ (c μ)),
    sub_eq_add_neg (densDirDeriv o b μ (c μ)), fisherRaoMetric_add_left, fisherRaoMetric_add_right,
    hneg_l, hneg_r, fisherRaoMetric_smul_left, fisherRaoMetric_smul_right]
  have hf1 : fisherRaoMetric o μ (SmoothForm.funSMulₗ (smoothTopFormRatio o (c μ) μ) (a μ)) (b μ) =
      integralTopForm o (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ *
        smoothTopFormRatio o (b μ) μ) (c μ)).1 := by
    rw [fisherRaoMetric_def]; congr 1; ext x v
    have hc := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (c μ) μ x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hc
    rw [funSMulₗ_apply, funSMulₗ_apply, smoothTopFormRatio_funSMulₗ_left]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ← hc]; ring
  have hf2 : fisherRaoMetric o μ (a μ) (SmoothForm.funSMulₗ (smoothTopFormRatio o (c μ) μ) (b μ)) =
      integralTopForm o (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ *
        smoothTopFormRatio o (b μ) μ) (c μ)).1 := by
    rw [fisherRaoMetric_def]; congr 1; ext x v
    have hc := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (c μ) μ x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hc
    rw [funSMulₗ_apply, funSMulₗ_apply, smoothTopFormRatio_funSMulₗ_left]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ← hc]; ring
  rw [hf1, hf2]; ring

/-- Metric compatibility of $\nabla^{(0)}$ with `fisherRaoMetric` on $\mathrm{Dens}_+(M)$. -/
theorem isDensMetricCompatible_fisherRaoMetric_densAlphaConn_zero [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) :
    IsDensMetricCompatible o (fisherRaoMetric o) (densAlphaConn o 0) :=
  (isDensMetricCompatible_def o _ _).mpr fun a _ _ _ hb hc μ ↦ by
    simpa only [neg_zero] using hasDerivAt_fisherRaoMetric_densAlphaConn_dual o 0 hb hc μ (c := a)

/-- $\nabla^{(0)}$ is the Levi-Civita connection of `fisherRaoMetric` on $\mathrm{Dens}_+(M)$. -/
theorem isDensLeviCivita_fisherRaoMetric_densAlphaConn_zero [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) :
    IsDensLeviCivita o (fisherRaoMetric o) (densAlphaConn o 0) :=
  (isDensLeviCivita_def o _ _).mpr
    ⟨isDensTorsionFree_densAlphaConn o 0,
      isDensMetricCompatible_fisherRaoMetric_densAlphaConn_zero o⟩

/-! ### $\alpha$-divergence nonnegativity and third-variation Eguchi relation on $(-1, 1)$ -/

/-- Pointwise time derivative at `0` of `(densRay o μ a t / lam) ^ r`. -/
theorem hasDerivAt_smoothRpow_densRay [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k)
    (r : ℝ) (x : M) :
    HasDerivAt (fun t ↦ smoothRpow (smoothTopFormRatio o (densRay o μ a t).toSmoothForm lam)
      (smoothTopFormRatio_pos o (densRay o μ a t) lam) r x)
      (r * (smoothTopFormRatio o μ.toSmoothForm lam x) ^ (r - 1) *
        smoothTopFormRatio o a lam x) 0 := by
  simp only [smoothRpow_apply]
  have hpos : 0 < smoothTopFormRatio o (densRay o μ a 0).toSmoothForm lam x := by
    rw [densRay_zero]; exact smoothTopFormRatio_pos o μ lam x
  simpa only [densRay_zero, mul_comm (smoothTopFormRatio o a lam x), mul_assoc] using
    (hasDerivAt_smoothTopFormRatio_densRay o lam μ a x).rpow_const (Or.inl hpos.ne')

private lemma alphaDiv_eq_young [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam μ ν : PositiveDensity o) :
    alphaDivergence o α lam μ ν =
      (4 / ((1 - α) * (1 + α))) * integralTopForm o (SmoothForm.funSMulₗ
        (((1 - α) / 2) • smoothTopFormRatio o μ.toSmoothForm lam +
          ((1 + α) / 2) • smoothTopFormRatio o ν.toSmoothForm lam -
          smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
            (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) *
          smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
            (smoothTopFormRatio_pos o ν lam) ((1 + α) / 2)) lam.toSmoothForm).1 := by
  rw [alphaDivergence_def, integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_add,
    integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_smul, funSMulₗ_smoothTopFormRatio,
    funSMulₗ_smoothTopFormRatio]
  field_simp [show 1 - α ≠ 0 by linarith [hα.2], show 1 + α ≠ 0 by linarith [hα.1]]; ring

/-- Nonnegativity of $D^{(\alpha)}(\mu \,\|\, \nu) \ge 0$ for $\alpha \in (-1, 1)$. -/
theorem alphaDivergence_nonneg [NeZero k] [CompactSpace M] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) (lam μ ν : PositiveDensity o) :
    0 ≤ alphaDivergence o α lam μ ν := by
  rw [alphaDiv_eq_young o hα lam μ ν]
  refine mul_nonneg (div_pos (by positivity)
    (mul_pos (by linarith [hα.2]) (by linarith [hα.1]))).le
    (integralTopForm_funSMulₗ_nonneg lam.isPositive fun x ↦ ?_)
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    smoothRpow_apply]
  exact sub_nonneg.mpr (Real.geom_mean_le_arith_mean2_weighted (by linarith [hα.2])
    (by linarith [hα.1]) (smoothTopFormRatio_pos o μ lam x).le
    (smoothTopFormRatio_pos o ν lam x).le (by ring))

/-- Definiteness $D^{(\alpha)}(\mu \,\|\, \nu) = 0 \iff \mu = \nu$ for $\alpha \in (-1, 1)$. -/
@[simp, grind =] theorem alphaDivergence_eq_zero_iff [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam μ ν : PositiveDensity o) : alphaDivergence o α lam μ ν = 0 ↔ μ = ν := by
  have hp : 0 < (1 - α) / 2 := by linarith [hα.2]
  have hq : 0 < (1 + α) / 2 := by linarith [hα.1]
  have hc : 0 < 4 / ((1 - α) * (1 + α)) :=
    div_pos (by positivity) (mul_pos (by linarith [hα.2]) (by linarith [hα.1]))
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x, smoothTopFormRatio o μ.toSmoothForm lam x ≠
        smoothTopFormRatio o ν.toSmoothForm lam x := by
      by_contra hall; push Not at hall
      exact hne <| PositiveDensity.ext <| by
        rw [← funSMulₗ_smoothTopFormRatio o μ.toSmoothForm lam,
          ← funSMulₗ_smoothTopFormRatio o ν.toSmoothForm lam, ContMDiffMap.ext hall]
    refine (mul_pos hc (integralTopForm_funSMulₗ_pos lam.isPositive (fun x ↦ ?_)
      (x₀ := x₀) ?_)).ne' (alphaDiv_eq_young o hα lam μ ν ▸ h0) <;>
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
        ContMDiffMap.coe_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul, smoothRpow_apply]
    · exact sub_nonneg.mpr (Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
        (smoothTopFormRatio_pos o μ lam x).le (smoothTopFormRatio_pos o ν lam x).le (by ring))
    · rw [sub_pos]; exact lt_of_le_of_ne (Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
          (smoothTopFormRatio_pos o μ lam x₀).le (smoothTopFormRatio_pos o ν lam x₀).le (by ring))
        (mt (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hp hq
          (smoothTopFormRatio_pos o μ lam x₀).le (smoothTopFormRatio_pos o ν lam x₀).le
          (by ring)).mp hx₀)
  · subst h; rw [alphaDiv_eq_young o hα lam μ μ]
    have hzero := integralTopForm_funSMulₗ_congr o lam.toSmoothForm (f := ((1 - α) / 2) •
        smoothTopFormRatio o μ.toSmoothForm lam + ((1 + α) / 2) •
        smoothTopFormRatio o μ.toSmoothForm lam -
        smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) *
        smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) ((1 + α) / 2))
        (g := (0 : C^∞⟮I, M; ℝ⟯)) fun x ↦ by
      have hu := smoothTopFormRatio_pos o μ lam x
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
        ContMDiffMap.coe_mul, ContMDiffMap.coe_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.mul_apply, Pi.zero_apply, smul_eq_mul, smoothRpow_apply, ← Real.rpow_add hu]
      rw [show (1 - α) / 2 + (1 + α) / 2 = 1 by ring, Real.rpow_one]; ring
    rw [hzero, show (SmoothForm.funSMulₗ (0 : C^∞⟮I, M; ℝ⟯) lam.toSmoothForm).1 = 0 by
      ext x v; rw [funSMulₗ_apply]; simp, integralTopForm_zero, mul_zero]

/-- First variation $\partial_\nu D^{(\alpha)}(\mu \,\|\, \nu)[c]$ of `alphaDivergence`. -/
def alphaDivVarNu [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ ν : PositiveDensity o) (c : SmoothForm I M ℝ k) : ℝ :=
  (2 / (1 - α)) * integralTopForm o c.1 - (2 / (1 - α)) * integralTopForm o (SmoothForm.funSMulₗ
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) *
      smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
        (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) *
      smoothTopFormRatio o c lam) lam.toSmoothForm).1

theorem alphaDivVarNu_def [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ ν : PositiveDensity o) (c : SmoothForm I M ℝ k) : alphaDivVarNu o α lam μ ν c =
      (2 / (1 - α)) * integralTopForm o c.1 - (2 / (1 - α)) * integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
          ((1 - α) / 2) * smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
          (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) *
          smoothTopFormRatio o c lam) lam.toSmoothForm).1 := (rfl)

/-- Mixed second variation $\partial_\mu \partial_\nu D^{(\alpha)}(\mu \,\|\, \nu)[b, c]$. -/
def alphaDivVarMuNu [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ ν : PositiveDensity o) (b c : SmoothForm I M ℝ k) : ℝ :=
  -integralTopForm o (SmoothForm.funSMulₗ
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) *
      smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
        (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) *
      smoothTopFormRatio o b lam * smoothTopFormRatio o c lam) lam.toSmoothForm).1

theorem alphaDivVarMuNu_def [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ ν : PositiveDensity o) (b c : SmoothForm I M ℝ k) : alphaDivVarMuNu o α lam μ ν b c =
      -integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
          (-(1 + α) / 2) * smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
          (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) * smoothTopFormRatio o b lam *
          smoothTopFormRatio o c lam) lam.toSmoothForm).1 := (rfl)

/-- On the diagonal $\nu = \mu$, `alphaDivVarMuNu` equals $-G^{\mathrm{FR}}_\mu(b, c)$. -/
@[simp, grind =] theorem alphaDivVarMuNu_self [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (b c : SmoothForm I M ℝ k) :
    alphaDivVarMuNu o α lam μ μ b c = -fisherRaoMetric o μ b c := by
  rw [alphaDivVarMuNu_def, fisherRaoMetric_eq_integral_lam o lam μ b c]; congr 1
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
    ← Real.rpow_add (smoothTopFormRatio_pos o μ lam x),
    show -(1 + α) / 2 + (α - 1) / 2 = -1 by ring]

/-- Parametric derivative at `t = 0` of `∫_M (densRay o μ u t / lam)^r • B(densRay o μ u t)`. -/
theorem hasDerivAt_integral_rpow_densRay [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (lam μ : PositiveDensity o) (r : ℝ)
    (u : SmoothForm I M ℝ k) {B : PositiveDensity o → SmoothForm I M ℝ k}
    (hB : IsSmoothDensVecField o B) :
    HasDerivAt (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (smoothRpow
        (smoothTopFormRatio o (densRay o μ u t).toSmoothForm lam)
        (smoothTopFormRatio_pos o (densRay o μ u t) lam) r) (B (densRay o μ u t))).1)
      (integralTopForm o (SmoothForm.funSMulₗ
        (r • (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) (r - 1) *
          smoothTopFormRatio o u lam * smoothTopFormRatio o (B μ) lam) +
        smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam) r *
          smoothTopFormRatio o (densDirDeriv o B μ u) lam) lam.toSmoothForm).1) 0 := by
  have hμ_fam : IsSmoothDensFamilyAt o (densRay o μ u) 0 :=
    (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ u)
  have hB_fam : IsSmoothFormFamilyAt o (fun t ↦ B (densRay o μ u t)) 0 :=
    hB.smooth_comp (densRay o μ u) 0 hμ_fam
  have hfam := hμ_fam.funSMulₗ_rpow_ratio hB_fam lam r
  have hμ_d : HasSmoothFormDerivAt (fun t ↦ (densRay o μ u t).toSmoothForm) u 0 :=
    hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o μ u)
  have hB_d : HasSmoothFormDerivAt (fun t ↦ B (densRay o μ u t)) (densDirDeriv o B μ u) 0 :=
    hasSmoothFormDerivAt_of_hasDensDirDerivAt (hB.hasDensDirDerivAt μ u)
  refine (hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt hfam
    (hasSmoothFormDerivAt_rpow_ratio o lam r hμ_d hB_d)).congr_deriv ?_
  rw [← funSMulₗ_smoothTopFormRatio o (SmoothForm.funSMulₗ _ _) lam]
  refine integralTopForm_funSMulₗ_congr o lam.toSmoothForm fun x ↦ ?_
  have hu := smoothTopFormRatio_pos o μ lam x
  simp only [densRay_zero, smoothTopFormRatio_funSMulₗ_left, smoothTopFormRatio_add,
    smoothTopFormRatio_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, smoothRpow_apply,
    smoothTopFormRatio_eq_div o u μ lam x, Real.rpow_sub_one hu.ne']
  field_simp [hu.ne']

private lemma hasDerivAt_integral_rpow_densRay_const [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (lam μ : PositiveDensity o) (r : ℝ)
    (u : SmoothForm I M ℝ k) (g : C^∞⟮I, M; ℝ⟯) :
    HasDerivAt (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (g * smoothRpow
        (smoothTopFormRatio o (densRay o μ u t).toSmoothForm lam)
        (smoothTopFormRatio_pos o (densRay o μ u t) lam) r) lam.toSmoothForm).1)
      (r * integralTopForm o (SmoothForm.funSMulₗ (g * smoothRpow
        (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam) (r - 1) *
        smoothTopFormRatio o u lam) lam.toSmoothForm).1) 0 := by
  let B₀ := SmoothForm.funSMulₗ g lam.toSmoothForm
  have heq (t : ℝ) : SmoothForm.funSMulₗ (g * smoothRpow
      (smoothTopFormRatio o (densRay o μ u t).toSmoothForm lam)
      (smoothTopFormRatio_pos o (densRay o μ u t) lam) r) lam.toSmoothForm = SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o (densRay o μ u t).toSmoothForm lam)
        (smoothTopFormRatio_pos o (densRay o μ u t) lam) r) B₀ := by
    rw [← funSMulₗ_mul_left, mul_comm]
  simp_rw [heq]
  refine (hasDerivAt_integral_rpow_densRay o lam μ r u
    (isSmoothDensVecField_const o B₀)).congr_deriv ?_
  rw [← integralTopForm_funSMulₗ_smul]; refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [B₀, densDirDeriv_const, smoothTopFormRatio_zero, smoothTopFormRatio_funSMulₗ,
    ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, ContMDiffMap.coe_zero,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul]; ring

/-- First variation $\partial_\nu D^{(\alpha)}(\mu \,\|\, \nu)[c]$ for $\alpha \in (-1, 1)$. -/
theorem hasDerivAt_alphaDivergence_nu [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam μ ν : PositiveDensity o) (c : SmoothForm I M ℝ k) :
    HasDerivAt (fun t ↦ alphaDivergence o α lam μ (densRay o ν c t))
      (alphaDivVarNu o α lam μ ν c) 0 := by
  have h1 : 1 - α ≠ 0 := by linarith [hα.2]
  have h2 : 1 + α ≠ 0 := by linarith [hα.1]
  simp_rw [alphaDivergence_def, alphaDivVarNu_def]
  have hd_lin := hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt
    (isSmoothFormFamilyAt_densRay o ν c)
    (hasSmoothFormDerivAt_of_hasDensDirDerivAt (hasDensDirDerivAt_toSmoothForm o ν c))
  have hd_int := hasDerivAt_integral_rpow_densRay_const o lam ν ((1 + α) / 2) c
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2))
  refine (((hd_lin.const_mul (2 / (1 - α))).fun_add (hasDerivAt_const 0 _)).fun_sub
    (hd_int.const_mul (4 / ((1 - α) * (1 + α))))).congr_deriv ?_
  rw [show (1 + α) / 2 - 1 = (α - 1) / 2 by ring]; field_simp [h1, h2]; ring

/-- Second variation $\partial_\mu(\partial_\nu D^{(\alpha)}(\mu \,\|\, \nu)[c])[b]$ for
$\alpha \in (-1, 1)$. -/
theorem hasDerivAt_alphaDivVarNu_mu [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam μ ν : PositiveDensity o) (b c : SmoothForm I M ℝ k) :
    HasDerivAt (fun s ↦ alphaDivVarNu o α lam (densRay o μ b s) ν c)
      (alphaDivVarMuNu o α lam μ ν b c) 0 := by
  have h1 : 1 - α ≠ 0 := by linarith [hα.2]
  simp_rw [alphaDivVarNu_def, alphaDivVarMuNu_def]
  have hd_int := hasDerivAt_integral_rpow_densRay_const o lam μ ((1 - α) / 2) b
    (smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
      (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) * smoothTopFormRatio o c lam)
  have heq : (fun s ↦ integralTopForm o (SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
        (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) * smoothTopFormRatio o c lam *
      smoothRpow (smoothTopFormRatio o (densRay o μ b s).toSmoothForm lam)
        (smoothTopFormRatio_pos o (densRay o μ b s) lam) ((1 - α) / 2)) lam.toSmoothForm).1) =
      fun s ↦ integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o (densRay o μ b s).toSmoothForm lam)
          (smoothTopFormRatio_pos o (densRay o μ b s) lam) ((1 - α) / 2) *
        smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
          (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) *
        smoothTopFormRatio o c lam) lam.toSmoothForm).1 :=
    funext fun s ↦ integralTopForm_funSMulₗ_congr o _ fun x ↦ by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply]; ring
  rw [heq] at hd_int
  refine ((hasDerivAt_const 0 _).fun_sub (hd_int.const_mul (2 / (1 - α)))).congr_deriv ?_
  have hrew := integralTopForm_funSMulₗ_congr o lam.toSmoothForm (f := smoothRpow
    (smoothTopFormRatio o ν.toSmoothForm lam) (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) *
    smoothTopFormRatio o c lam * smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
    (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2 - 1) * smoothTopFormRatio o b lam)
    (g := smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
      (-(1 + α) / 2) * smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
      (smoothTopFormRatio_pos o ν lam) ((α - 1) / 2) * smoothTopFormRatio o b lam *
      smoothTopFormRatio o c lam) fun x ↦ by
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
      show (1 - α) / 2 - 1 = -(1 + α) / 2 by ring]; ring
  rw [hrew]; field_simp [h1]; ring

/-- Directional derivative of `ν ↦ SmoothForm.funSMulₗ f (b ν)` for a fixed function `f`. -/
theorem IsSmoothDensVecField.densDirDeriv_funSMulₗ_const [NeZero k] [CompactSpace M]
    {o : Manifold.Orientation I M (Fin k)} (f : C^∞⟮I, M; ℝ⟯)
    {b : PositiveDensity o → SmoothForm I M ℝ k} (hb : IsSmoothDensVecField o b)
    (μ : PositiveDensity o) (v : SmoothForm I M ℝ k) :
    densDirDeriv o (fun ν ↦ SmoothForm.funSMulₗ f (b ν)) μ v =
      SmoothForm.funSMulₗ f (densDirDeriv o b μ v) := by
  have hd := (hb.hasDensDirDerivAt μ v).funSMulₗ (F := fun _ ↦ f) (dF := 0)
    (fun x ↦ hasDerivAt_const 0 (f x))
  rw [show SmoothForm.funSMulₗ (0 : C^∞⟮I, M; ℝ⟯) (b μ) = 0 by
    ext x w; rw [funSMulₗ_apply]; simp, zero_add] at hd
  exact hd.densDirDeriv_eq

/-- Closure of `IsSmoothDensVecField` under multiplication by a fixed smooth function `f`. -/
theorem IsSmoothDensVecField.funSMulₗ_const [NeZero k] [CompactSpace M]
    {o : Manifold.Orientation I M (Fin k)} (f : C^∞⟮I, M; ℝ⟯)
    {b : PositiveDensity o → SmoothForm I M ℝ k} (hb : IsSmoothDensVecField o b) :
    IsSmoothDensVecField o (fun ν ↦ SmoothForm.funSMulₗ f (b ν)) where
  smooth_comp μ p₀ hμ := by
    simpa only [smoothTopFormRatio_funSMulₗ] using
      (isSmoothFormFamilyAt_const o (μ p₀) (SmoothForm.funSMulₗ f (μ p₀).toSmoothForm)
        p₀).funSMulₗ_ratio_mul (hb.smooth_comp μ p₀ hμ)
        ((isSmoothDensFamilyAt_def o _ p₀).mpr
          (isSmoothFormFamilyAt_const o (μ p₀) (μ p₀).toSmoothForm p₀))
  deriv_linear μ := ⟨fun v₁ v₂ ↦ by
      simp [hb.densDirDeriv_funSMulₗ_const f, hb.densDirDeriv_add_right],
    fun r v ↦ by simp [hb.densDirDeriv_funSMulₗ_const f, hb.densDirDeriv_smul_right]⟩
  chain_rule μ v t₀ hμ hv := by
    rw [hb.densDirDeriv_funSMulₗ_const f]
    have hd := (hb.chain_rule μ v t₀ hμ hv).funSMulₗ (F := fun _ ↦ f) (dF := 0)
      (fun x ↦ hasDerivAt_const t₀ (f x))
    simpa only [show SmoothForm.funSMulₗ (0 : C^∞⟮I, M; ℝ⟯) (b (μ t₀)) = 0 by
      ext x w; rw [funSMulₗ_apply]; simp, zero_add] using hd

/-- Third-variation Eguchi identity for $\nabla^{(\alpha)}$ on $\mathrm{Dens}_+(M)$. -/
theorem hasDerivAt_alphaDivVarMuNu_diag [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a b c : PositiveDensity o → SmoothForm I M ℝ k) (hb : IsSmoothDensVecField o b) :
    HasDerivAt (fun t ↦ alphaDivVarMuNu o α lam (densRay o μ (a μ) t) μ
        (b (densRay o μ (a μ) t)) (c μ))
      (-fisherRaoMetric o μ (densAlphaConn o α a b μ) (c μ)) 0 := by
  simp_rw [alphaDivVarMuNu_def]
  let K : C^∞⟮I, M; ℝ⟯ := smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
    (smoothTopFormRatio_pos o μ lam) ((α - 1) / 2) * smoothTopFormRatio o (c μ) lam
  have hd_int := (hasDerivAt_integral_rpow_densRay o lam μ (-(1 + α) / 2) (a μ)
    (hb.funSMulₗ_const K)).fun_neg
  have heq_int (t : ℝ) : integralTopForm o (SmoothForm.funSMulₗ (smoothRpow
      (smoothTopFormRatio o (densRay o μ (a μ) t).toSmoothForm lam)
      (smoothTopFormRatio_pos o (densRay o μ (a μ) t) lam) (-(1 + α) / 2) *
      smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
        ((α - 1) / 2) * smoothTopFormRatio o (b (densRay o μ (a μ) t)) lam *
      smoothTopFormRatio o (c μ) lam) lam.toSmoothForm).1 =
      integralTopForm o (SmoothForm.funSMulₗ (smoothRpow (smoothTopFormRatio o
        (densRay o μ (a μ) t).toSmoothForm lam) (smoothTopFormRatio_pos o (densRay o μ (a μ) t) lam)
        (-(1 + α) / 2)) (SmoothForm.funSMulₗ K (b (densRay o μ (a μ) t)))).1 := by
    congr 2; ext x v
    have hb_eq := DFunLike.congr_fun
      (smoothTopFormRatio_smul_apply o (b (densRay o μ (a μ) t)) lam x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hb_eq
    rw [funSMulₗ_apply, funSMulₗ_apply, funSMulₗ_apply, ← hb_eq]
    simp only [K, ContMDiffMap.coe_mul, Pi.mul_apply]; ring
  simp_rw [heq_int]; refine hd_int.congr_deriv ?_
  rw [fisherRaoMetric_eq_integral_lam o lam μ, neg_inj]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  have hu := smoothTopFormRatio_pos o μ lam x
  have hp1 : smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2 - 1) *
      smoothTopFormRatio o μ.toSmoothForm lam x ^ ((α - 1) / 2) =
      (smoothTopFormRatio o μ.toSmoothForm lam x ^ 2)⁻¹ := by
    rw [← Real.rpow_add hu, show -(1 + α) / 2 - 1 + (α - 1) / 2 = -((2 : ℕ) : ℝ) by norm_num; ring,
      Real.rpow_neg hu.le, Real.rpow_natCast]
  have hp2 : smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
      smoothTopFormRatio o μ.toSmoothForm lam x ^ ((α - 1) / 2) =
      (smoothTopFormRatio o μ.toSmoothForm lam x)⁻¹ := by
    rw [← Real.rpow_add hu, show -(1 + α) / 2 + (α - 1) / 2 = -1 by ring, Real.rpow_neg_one]
  simp only [K, hb.densDirDeriv_funSMulₗ_const K, densAlphaConn_def,
    smoothTopFormRatio_funSMulₗ_left, smoothTopFormRatio_sub, smoothTopFormRatio_smul,
    ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, smoothRpow_apply,
    Real.rpow_neg_one, smoothTopFormRatio_eq_div o (a μ) μ lam x]
  linear_combination (smoothTopFormRatio o (a μ) lam x * smoothTopFormRatio o (b μ) lam x *
    smoothTopFormRatio o (c μ) lam x * -(1 + α) / 2) * hp1 +
    (smoothTopFormRatio o (densDirDeriv o b μ (a μ)) lam x *
      smoothTopFormRatio o (c μ) lam x) * hp2

/-! ### $L^p$-Fisher–Rao Finsler metric and Minkowski/Chern pullback on $(-1, 1)$ -/

private lemma isSmoothForm_zero_fun_smul {g : M → ℝ} (hg : Continuous g)
    (μ : SmoothForm I M ℝ k) : IsSmoothForm I 0 (fun x ↦ g x • μ.1 x) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x B
  have hμ := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
    (μ.isSmoothForm.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞))) x B
  have hg' : ContMDiffAt I 𝓘(ℝ, ℝ) 0 g x := (contMDiff_zero_iff.mpr hg).contMDiffAt
  exact (hg'.mul hμ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [Pi.mul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul])

private lemma int_rough_add [CompactSpace M] (o : Manifold.Orientation I M (Fin k))
    {g₁ g₂ : M → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (μ : SmoothForm I M ℝ k) :
    integralTopForm o (fun x ↦ (g₁ x + g₂ x) • μ.1 x) =
      integralTopForm o (fun x ↦ g₁ x • μ.1 x) +
        integralTopForm o (fun x ↦ g₂ x • μ.1 x) := by
  have heq : (fun x ↦ (g₁ x + g₂ x) • μ.1 x) =
      (fun x ↦ g₁ x • μ.1 x) + (fun x ↦ g₂ x • μ.1 x) := by ext x v; simp [add_mul]
  rw [heq]
  exact integralTopForm_add_of_compactSpace o (isSmoothForm_zero_fun_smul hg₁ μ)
    (isSmoothForm_zero_fun_smul hg₂ μ)

private lemma int_rough_sub [CompactSpace M] (o : Manifold.Orientation I M (Fin k))
    {g₁ g₂ : M → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (μ : SmoothForm I M ℝ k) :
    integralTopForm o (fun x ↦ (g₁ x - g₂ x) • μ.1 x) =
      integralTopForm o (fun x ↦ g₁ x • μ.1 x) -
        integralTopForm o (fun x ↦ g₂ x • μ.1 x) := by
  have heq : (fun x ↦ (g₁ x - g₂ x) • μ.1 x) =
      fun x ↦ (g₁ x + (-1 * g₂ x)) • μ.1 x := by ext x v; simp [sub_eq_add_neg]
  have hsmul : (fun x ↦ (-1 * g₂ x) • μ.1 x) = (-1 : ℝ) • (fun x ↦ g₂ x • μ.1 x) := by
    ext x v; simp
  rw [heq, int_rough_add o hg₁ (g₂ := fun x ↦ -1 * g₂ x) (continuous_const.mul hg₂) μ,
    hsmul, integralTopForm_smul]; ring

private lemma integralTopForm_rough_mpushforward
    (o : Manifold.Orientation I M (Fin k)) (φ : Diff I M ∞)
    (hφ : Diffeomorph.IsOrientationPreserving o o φ) (μ : PositiveDensity o) (g : M → ℝ) :
    integralTopForm o (fun x ↦ g (φ.symm x) • (μ.mpushforward φ hφ).toSmoothForm.1 x) =
      integralTopForm o (fun x ↦ g x • μ.toSmoothForm.1 x) := by
  let α₀ : M → E [⋀^Fin k]→L[ℝ] ℝ := fun x ↦ g x • μ.toSmoothForm.1 x
  have heq : (fun x ↦ g (φ.symm x) • (μ.mpushforward φ hφ).toSmoothForm.1 x) =
      TauCeti.mpullback I I φ.symm α₀ := by
    ext x v; rw [PositiveDensity.toSmoothForm_mpushforward, ContinuousAlternatingMap.smul_apply,
      Manifold.mpushforward_apply, TauCeti.mpullback_apply, ContinuousAlternatingMap.smul_apply]
  rw [heq]
  exact φ.symm.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    (fun x ↦ hφ.symm (by simp) x)
    ((φ.symm.surjective.range_eq : range (φ.symm : M → M) = univ) ▸
      subset_univ (_root_.tsupport α₀))

/-- $\mathrm{Diff}_+(M)$-invariance of the $L^p$-Fisher–Rao Finsler norm. -/
theorem lpFisherRaoFinsler_mpushforward [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    lpFisherRaoFinsler o α (μ.mpushforward φ hφ) (Manifold.mpushforward φ a) =
      lpFisherRaoFinsler o α μ a := by
  rw [lpFisherRaoFinsler_def, lpFisherRaoFinsler_def]
  simp_rw [smoothTopFormRatio_mpushforward o φ hφ a μ]
  rw [integralTopForm_rough_mpushforward o φ hφ μ
    (fun x ↦ |smoothTopFormRatio o a μ x| ^ (2 / (1 - α)))]

/-- Nonnegativity of `lpFisherRaoFinsler`. -/
theorem lpFisherRaoFinsler_nonneg [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : 0 ≤ lpFisherRaoFinsler o α μ a := by
  rw [lpFisherRaoFinsler_def]
  exact Real.rpow_nonneg (integralTopForm_nonneg o fun x b hb ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _)
    (((isPositiveTopForm_iff o μ.toSmoothForm).mp μ.isPositive x b hb).le)) _

/-- Homogeneity of `lpFisherRaoFinsler` for $\alpha \in (-1, 1)$. -/
theorem lpFisherRaoFinsler_smul [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) (μ : PositiveDensity o) (c : ℝ) (a : SmoothForm I M ℝ k) :
    lpFisherRaoFinsler o α μ (c • a) = |c| * lpFisherRaoFinsler o α μ a := by
  have h1 : 0 < 1 - α := by linarith [hα.2]
  rw [lpFisherRaoFinsler_def, lpFisherRaoFinsler_def]
  have heq : (fun x ↦ |smoothTopFormRatio o (c • a) μ x| ^ (2 / (1 - α)) • μ.toSmoothForm.1 x) =
      (|c| ^ (2 / (1 - α))) • fun x ↦
        |smoothTopFormRatio o a μ x| ^ (2 / (1 - α)) • μ.toSmoothForm.1 x := by
    ext x v; simp [smoothTopFormRatio_smul, abs_mul, Real.mul_rpow, mul_assoc]
  rw [heq, integralTopForm_smul, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (integralTopForm_nonneg o fun x b hb ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (((isPositiveTopForm_iff o μ.toSmoothForm).mp μ.isPositive x b hb).le)),
    ← Real.rpow_mul (abs_nonneg c),
    show (2 / (1 - α)) * ((1 - α) / 2) = 1 by field_simp [h1.ne'], Real.rpow_one]

/-- Positive homogeneity of `lpFisherRaoFinsler` for `0 ≤ c` and $\alpha \in (-1, 1)$. -/
theorem lpFisherRaoFinsler_smul_of_nonneg [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) (μ : PositiveDensity o) {c : ℝ} (hc : 0 ≤ c)
    (a : SmoothForm I M ℝ k) :
    lpFisherRaoFinsler o α μ (c • a) = c * lpFisherRaoFinsler o α μ a := by
  rw [lpFisherRaoFinsler_smul o hα μ c a, abs_of_nonneg hc]

/-- Strict positivity of `lpFisherRaoFinsler` on nonzero forms for $\alpha \in (-1, 1)$. -/
theorem lpFisherRaoFinsler_pos [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (μ : PositiveDensity o) {a : SmoothForm I M ℝ k} (ha : a ≠ 0) :
    0 < lpFisherRaoFinsler o α μ a := by
  let f : C^∞⟮I, M; ℝ⟯ := smoothTopFormRatio o a μ
  obtain ⟨x₀, hx₀⟩ : ∃ x : M, f x ≠ 0 := by
    by_contra h; push Not at h
    exact ha ((smoothTopFormRatio_eq_zero_iff o a μ).mp (ContMDiffMap.ext h))
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn (map_continuous f).continuousOn
  set C : ℝ := max M₀ 1; have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  set p : ℝ := 2 / (1 - α); have hp_pos : 0 < p := div_pos zero_lt_two (by linarith [hα.2])
  let N : ℕ := Nat.ceil p + 1
  have hp_le : p ≤ (2 * N : ℕ) := by
    have hN : p ≤ (N : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
    push_cast; linarith
  let g : C^∞⟮I, M; ℝ⟯ := (C⁻¹ • f) ^ (2 * N)
  have hg_nn (x : M) : 0 ≤ g x := by
    change 0 ≤ (C⁻¹ * f x) ^ (2 * N); rw [pow_mul]; exact pow_nonneg (sq_nonneg _) N
  have hg_pos : 0 < g x₀ := by
    change 0 < (C⁻¹ * f x₀) ^ (2 * N); rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero hC_pos.ne') hx₀)) N
  have hg_le (x : M) : g x ≤ |f x| ^ p := by
    change (C⁻¹ * f x) ^ (2 * N) ≤ |f x| ^ p
    rw [pow_mul, show (C⁻¹ * f x) ^ 2 = (|f x| / C) ^ 2 by
      rw [div_eq_inv_mul, mul_pow, mul_pow, sq_abs], ← pow_mul]
    by_cases hfx : f x = 0
    · simp [hfx, show N ≠ 0 by positivity, Real.zero_rpow hp_pos.ne']
    · have hu_pos : 0 < |f x| / C := div_pos (abs_pos.mpr hfx) hC_pos
      have hf_le : |f x| / C ≤ 1 :=
        (div_le_one hC_pos).mpr ((Real.norm_eq_abs (f x) ▸ hM₀ x trivial).trans (le_max_left _ 1))
      exact (Real.rpow_natCast (|f x| / C) (2 * N) ▸
        Real.rpow_le_rpow_of_exponent_ge hu_pos hf_le hp_le).trans
        (Real.rpow_le_rpow hu_pos.le (div_le_self (abs_nonneg _) (le_max_right M₀ 1)) hp_pos.le)
  have hdiff_nn : 0 ≤ integralTopForm o (fun x ↦ (|f x| ^ p - g x) • μ.toSmoothForm.1 x) :=
    integralTopForm_nonneg o fun x b hb ↦ mul_nonneg (sub_nonneg.mpr (hg_le x))
      (((isPositiveTopForm_iff o μ.toSmoothForm).mp μ.isPositive x b hb).le)
  have hsplit : integralTopForm o (fun x ↦ (|f x| ^ p - g x) • μ.toSmoothForm.1 x) =
      integralTopForm o (fun x ↦ |f x| ^ p • μ.toSmoothForm.1 x) -
        integralTopForm o (SmoothForm.funSMulₗ g μ.toSmoothForm).1 := by
    rw [show (SmoothForm.funSMulₗ g μ.toSmoothForm).1 = fun x ↦ g x • μ.toSmoothForm.1 x by
        ext x v; rw [funSMulₗ_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul],
      int_rough_sub o ((map_continuous f).abs.rpow_const fun _ ↦ Or.inr hp_pos.le)
        (map_continuous g) μ.toSmoothForm]
  rw [lpFisherRaoFinsler_def]
  exact Real.rpow_pos_of_pos ((integralTopForm_funSMulₗ_pos μ.isPositive hg_nn hg_pos).trans_le
    (by linarith)) _

/-- Definiteness `lpFisherRaoFinsler o α μ a = 0 ↔ a = 0` for $\alpha \in (-1, 1)$. -/
@[simp, grind =] theorem lpFisherRaoFinsler_eq_zero_iff [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : lpFisherRaoFinsler o α μ a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun ha ↦ (lpFisherRaoFinsler_pos o hα μ ha).ne' h,
    fun h ↦ h ▸ by simpa using lpFisherRaoFinsler_smul o hα μ 0 0⟩

/-- Minkowski triangle inequality for `lpFisherRaoFinsler` on $\alpha \in (-1, 1)$. -/
theorem lpFisherRaoFinsler_add_le [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    lpFisherRaoFinsler o α μ (a + b) ≤
      lpFisherRaoFinsler o α μ a + lpFisherRaoFinsler o α μ b := by
  by_cases ha : a = 0
  · subst ha; simp [lpFisherRaoFinsler_nonneg]
  by_cases hb : b = 0
  · subst hb; simp [lpFisherRaoFinsler_nonneg]
  by_cases hab : a + b = 0
  · rw [hab, (lpFisherRaoFinsler_eq_zero_iff o hα μ 0).mpr rfl]
    exact add_nonneg (lpFisherRaoFinsler_nonneg o α μ a) (lpFisherRaoFinsler_nonneg o α μ b)
  set A := lpFisherRaoFinsler o α μ a
  set B := lpFisherRaoFinsler o α μ b
  set C := lpFisherRaoFinsler o α μ (a + b)
  have hA : 0 < A := lpFisherRaoFinsler_pos o hα μ ha
  have hB : 0 < B := lpFisherRaoFinsler_pos o hα μ hb
  have hC : 0 < C := lpFisherRaoFinsler_pos o hα μ hab
  have hAB : 0 < A + B := add_pos hA hB
  set p : ℝ := 2 / (1 - α)
  have h1 : 0 < 1 - α := by linarith [hα.2]
  have hp_pos : 0 < p := div_pos zero_lt_two h1
  have hp1 : 1 ≤ p := (one_le_div h1).mpr (by linarith [hα.1])
  have hp_mul : p * ((1 - α) / 2) = 1 := by simp only [p]; field_simp [h1.ne']
  have hpos_int (γ : SmoothForm I M ℝ k) :
      0 ≤ integralTopForm o (fun x ↦ |smoothTopFormRatio o γ μ x| ^ p • μ.toSmoothForm.1 x) :=
    integralTopForm_nonneg o fun x v hv ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (((isPositiveTopForm_iff o μ.toSmoothForm).mp μ.isPositive x v hv).le)
  have hIA :
      integralTopForm o (fun x ↦ |smoothTopFormRatio o a μ x| ^ p • μ.toSmoothForm.1 x) =
        A ^ p := by
    change _ = (lpFisherRaoFinsler o α μ a) ^ p
    rw [lpFisherRaoFinsler_def, ← Real.rpow_mul (hpos_int a),
      show ((1 - α) / 2) * p = 1 by rw [mul_comm, hp_mul], Real.rpow_one]
  have hIB :
      integralTopForm o (fun x ↦ |smoothTopFormRatio o b μ x| ^ p • μ.toSmoothForm.1 x) =
        B ^ p := by
    change _ = (lpFisherRaoFinsler o α μ b) ^ p
    rw [lpFisherRaoFinsler_def, ← Real.rpow_mul (hpos_int b),
      show ((1 - α) / 2) * p = 1 by rw [mul_comm, hp_mul], Real.rpow_one]
  have hIC :
      integralTopForm o (fun x ↦ |smoothTopFormRatio o (a + b) μ x| ^ p • μ.toSmoothForm.1 x) =
        C ^ p := by
    change _ = (lpFisherRaoFinsler o α μ (a + b)) ^ p
    rw [lpFisherRaoFinsler_def, ← Real.rpow_mul (hpos_int (a + b)),
      show ((1 - α) / 2) * p = 1 by rw [mul_comm, hp_mul], Real.rpow_one]
  set θ : ℝ := A / (A + B)
  have hθ0 : 0 ≤ θ := (div_pos hA hAB).le
  have h1θ : 1 - θ = B / (A + B) := by simp only [θ]; field_simp [hAB.ne']; ring
  have h1θ0 : 0 ≤ 1 - θ := by rw [h1θ]; exact (div_pos hB hAB).le
  have hpt (x : M) : (|smoothTopFormRatio o (a + b) μ x| / (A + B)) ^ p ≤
      θ * (|smoothTopFormRatio o a μ x| / A) ^ p +
        (1 - θ) * (|smoothTopFormRatio o b μ x| / B) ^ p := by
    have htri : |smoothTopFormRatio o (a + b) μ x| / (A + B) ≤
        θ * (|smoothTopFormRatio o a μ x| / A) +
          (1 - θ) * (|smoothTopFormRatio o b μ x| / B) := by
      rw [smoothTopFormRatio_add, ContMDiffMap.coe_add, Pi.add_apply, h1θ]
      simp only [θ]
      calc |smoothTopFormRatio o a μ x + smoothTopFormRatio o b μ x| / (A + B)
          ≤ (|smoothTopFormRatio o a μ x| + |smoothTopFormRatio o b μ x|) / (A + B) :=
            div_le_div_of_nonneg_right (abs_add_le _ _) hAB.le
        _ = (A / (A + B)) * (|smoothTopFormRatio o a μ x| / A) +
              (B / (A + B)) * (|smoothTopFormRatio o b μ x| / B) := by
            field_simp [hAB.ne', hA.ne', hB.ne']
    have hmono := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hAB.le) htri hp_pos.le
    have hconv : (θ * (|smoothTopFormRatio o a μ x| / A) +
        (1 - θ) * (|smoothTopFormRatio o b μ x| / B)) ^ p ≤
        θ * (|smoothTopFormRatio o a μ x| / A) ^ p +
          (1 - θ) * (|smoothTopFormRatio o b μ x| / B) ^ p :=
      (convexOn_rpow hp1).2 (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hA.le))
        (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hB.le)) hθ0 h1θ0 (by ring)
    exact hmono.trans hconv
  have h_int_nn : 0 ≤ integralTopForm o (fun x ↦
      ((θ * (|smoothTopFormRatio o a μ x| / A) ^ p +
          (1 - θ) * (|smoothTopFormRatio o b μ x| / B) ^ p) -
        (|smoothTopFormRatio o (a + b) μ x| / (A + B)) ^ p) • μ.toSmoothForm.1 x) :=
    integralTopForm_nonneg o fun x v hv ↦ mul_nonneg (sub_nonneg.mpr (hpt x))
      (((isPositiveTopForm_iff o μ.toSmoothForm).mp μ.isPositive x v hv).le)
  have hcont_c : Continuous (fun x ↦ (|smoothTopFormRatio o (a + b) μ x| / (A + B)) ^ p) :=
    ((map_continuous _).abs.div_const (A + B)).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hcont_a : Continuous (fun x ↦ θ * (|smoothTopFormRatio o a μ x| / A) ^ p) :=
    continuous_const.mul
      (((map_continuous _).abs.div_const A).rpow_const fun _ ↦ Or.inr hp_pos.le)
  have hcont_b : Continuous (fun x ↦ (1 - θ) * (|smoothTopFormRatio o b μ x| / B) ^ p) :=
    continuous_const.mul
      (((map_continuous _).abs.div_const B).rpow_const fun _ ↦ Or.inr hp_pos.le)
  have hcont_ab : Continuous (fun x ↦ θ * (|smoothTopFormRatio o a μ x| / A) ^ p +
      (1 - θ) * (|smoothTopFormRatio o b μ x| / B) ^ p) := hcont_a.add hcont_b
  rw [int_rough_sub o hcont_ab hcont_c μ.toSmoothForm,
    int_rough_add o hcont_a hcont_b μ.toSmoothForm] at h_int_nn
  have heqC : integralTopForm o
      (fun x ↦ (|smoothTopFormRatio o (a + b) μ x| / (A + B)) ^ p • μ.toSmoothForm.1 x) =
      (C / (A + B)) ^ p := by
    have hpull :
        (fun x ↦ (|smoothTopFormRatio o (a + b) μ x| / (A + B)) ^ p • μ.toSmoothForm.1 x) =
          ((A + B) ^ p)⁻¹ •
            fun x ↦ |smoothTopFormRatio o (a + b) μ x| ^ p • μ.toSmoothForm.1 x := by
      ext x v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [Real.div_rpow (abs_nonneg _) hAB.le, div_eq_inv_mul]; ring
    rw [hpull, integralTopForm_smul, hIC, Real.div_rpow hC.le hAB.le, div_eq_inv_mul]
  have heqA : integralTopForm o
      (fun x ↦ (θ * (|smoothTopFormRatio o a μ x| / A) ^ p) • μ.toSmoothForm.1 x) = θ := by
    have hpull : (fun x ↦ (θ * (|smoothTopFormRatio o a μ x| / A) ^ p) • μ.toSmoothForm.1 x) =
        (θ * (A ^ p)⁻¹) • fun x ↦ |smoothTopFormRatio o a μ x| ^ p • μ.toSmoothForm.1 x := by
      ext x v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [Real.div_rpow (abs_nonneg _) hA.le, div_eq_inv_mul]; ring
    rw [hpull, integralTopForm_smul, hIA, mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hA p).ne', mul_one]
  have heqB : integralTopForm o
      (fun x ↦ ((1 - θ) * (|smoothTopFormRatio o b μ x| / B) ^ p) • μ.toSmoothForm.1 x) =
      1 - θ := by
    have hpull :
        (fun x ↦ ((1 - θ) * (|smoothTopFormRatio o b μ x| / B) ^ p) • μ.toSmoothForm.1 x) =
          ((1 - θ) * (B ^ p)⁻¹) •
            fun x ↦ |smoothTopFormRatio o b μ x| ^ p • μ.toSmoothForm.1 x := by
      ext x v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [Real.div_rpow (abs_nonneg _) hB.le, div_eq_inv_mul]; ring
    rw [hpull, integralTopForm_smul, hIB, mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hB p).ne', mul_one]
  rw [heqC, heqA, heqB] at h_int_nn
  have hle1 : (C / (A + B)) ^ p ≤ 1 := by linarith
  have hle_div : C / (A + B) ≤ 1 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC.le hAB.le) p) hle1
      (inv_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul (div_nonneg hC.le hAB.le), mul_inv_cancel₀ hp_pos.ne',
      Real.rpow_one, Real.one_rpow] at h
  exact (div_le_one hAB).mp hle_div

/-- The $p$-root map $\Psi_p(\mu) = \frac{2}{1 - \alpha}(\mu / \lambda)^{(1 - \alpha)/2}$. -/
def densPsiMap [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) : C^∞⟮I, M; ℝ⟯ :=
  (2 / (1 - α)) • smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
    (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2)

theorem densPsiMap_def [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) : densPsiMap o α lam μ = (2 / (1 - α)) • smoothRpow
      (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) :=
  (rfl)

/-- Differential $d\Psi_p|_\mu(a) = (\mu / \lambda)^{-(1 + \alpha)/2}(a / \lambda)$ of
`densPsiMap`. -/
def densPsiDeriv [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : C^∞⟮I, M; ℝ⟯ :=
  smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
    (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) * smoothTopFormRatio o a lam

theorem densPsiDeriv_def [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densPsiDeriv o α lam μ a = smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) * smoothTopFormRatio o a lam := (rfl)

/-- Directional derivative of `densPsiMap` along `densRay` for $\alpha \ne 1$. -/
theorem hasDerivAt_densPsiMap_densRay [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1) (lam μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) (x : M) :
    HasDerivAt (fun t ↦ densPsiMap o α lam (densRay o μ a t) x)
      (densPsiDeriv o α lam μ a x) 0 := by
  simp only [densPsiMap_def, densPsiDeriv_def, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
    Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  refine ((hasDerivAt_smoothRpow_densRay o lam μ a ((1 - α) / 2) x).const_mul
    (2 / (1 - α))).congr_deriv ?_
  rw [smoothRpow_apply, show (1 - α) / 2 - 1 = -(1 + α) / 2 by ring]
  field_simp [sub_ne_zero.mpr hα.symm]

/-- Injectivity of `densPsiDeriv o α lam μ` on tangent forms `SmoothForm I M ℝ k`. -/
theorem densPsiDeriv_injective [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) : Function.Injective (densPsiDeriv o α lam μ) :=
  fun a₁ a₂ heq ↦ by
    have hrat : smoothTopFormRatio o a₁ lam = smoothTopFormRatio o a₂ lam :=
      ContMDiffMap.ext fun x ↦ mul_left_cancel₀ (smoothRpow_pos _ _ _ x).ne' <| by
        simpa only [densPsiDeriv_def, ContMDiffMap.coe_mul, Pi.mul_apply] using
          congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) heq
    rw [← funSMulₗ_smoothTopFormRatio o a₁ lam, ← funSMulₗ_smoothTopFormRatio o a₂ lam, hrat]

/-- Pullback of the $L^p(\lambda)$ norm along `densPsiMap` equals `lpFisherRaoFinsler` for
$\alpha \in (-1, 1)$. -/
theorem lpFisherRaoFinsler_eq_pullback_densPsiDeriv [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    (integralTopForm o (fun x ↦ |densPsiDeriv o α lam μ a x| ^ (2 / (1 - α)) •
      lam.toSmoothForm.1 x)) ^ ((1 - α) / 2) = lpFisherRaoFinsler o α μ a := by
  have h1 : 1 - α ≠ 0 := by linarith [hα.2]
  rw [lpFisherRaoFinsler_def]; congr 2; ext x v
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hu := smoothTopFormRatio_pos o μ lam x
  have hμlam := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o μ.toSmoothForm lam x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hμlam
  rw [densPsiDeriv_def, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
    smoothTopFormRatio_eq_div o a μ lam x, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _),
    Real.mul_rpow (Real.rpow_nonneg hu.le _) (abs_nonneg _), ← Real.rpow_mul hu.le, ← hμlam,
    abs_div, abs_of_pos hu, Real.div_rpow (abs_nonneg _) hu.le,
    show -(1 + α) / 2 * (2 / (1 - α)) = 1 - 2 / (1 - α) by field_simp [h1]; ring,
    sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one, Real.rpow_neg hu.le, div_eq_mul_inv]; ring

/-- Pulling back the flat Minkowski/Chern derivative $D$ along `densPsiDeriv` yields
`densAlphaConn o α`. -/
theorem hasDerivAt_densPsiDeriv_densAlphaConn [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a b : PositiveDensity o → SmoothForm I M ℝ k) (hb : IsSmoothDensVecField o b) (x : M) :
    HasDerivAt (fun t ↦ densPsiDeriv o α lam (densRay o μ (a μ) t) (b (densRay o μ (a μ) t)) x)
      (densPsiDeriv o α lam μ (densAlphaConn o α a b μ) x) 0 := by
  simp only [densPsiDeriv_def, ContMDiffMap.coe_mul, Pi.mul_apply]
  refine ((hasDerivAt_smoothRpow_densRay o lam μ (a μ) (-(1 + α) / 2) x).mul
    ((hasDensDirDerivAt_iff_smoothTopFormRatio o lam b μ (a μ) _).mp
      (hb.hasDensDirDerivAt μ (a μ)) x)).congr_deriv ?_
  have hu := smoothTopFormRatio_pos o μ lam x
  simp only [densRay_zero, densAlphaConn_def, smoothTopFormRatio_sub, smoothTopFormRatio_smul,
    smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_mul, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    smoothRpow_apply, smoothTopFormRatio_eq_div o (a μ) μ lam x,
    show smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2 - 1) =
      smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
        (smoothTopFormRatio o μ.toSmoothForm lam x)⁻¹ by
      rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_neg_one]]
  field_simp [hu.ne']; ring

end AlphaConnectionsSec

end Papers.arxiv_2508_00371
