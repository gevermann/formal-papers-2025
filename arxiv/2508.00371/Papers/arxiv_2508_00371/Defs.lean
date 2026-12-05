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
public import Papers.arxiv_2508_00371.Calculus

/-!
# Information-Geometric Connections, Metrics, Geodesics, and Curvature (`arXiv:2508.00371`)

Shared definitions and core algebraic properties of the Amari–Čencov $\alpha$-connections,
$\alpha$-divergences, $L^p$-Fisher–Rao Finsler norms, $\alpha$-Fisher–Rao Riemannian metrics,
geodesic equations, Levi-Civita connection predicates, and Riemann curvature tensors on
$\mathrm{Dens}_+(M)$ and $\mathrm{Prob}(M)$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00371.densAlphaConn`, `Papers.arxiv_2508_00371.probAlphaConn`,
  `Papers.arxiv_2508_00371.alphaDivergence`, `Papers.arxiv_2508_00371.lpFisherRaoFinsler`.
- `Papers.arxiv_2508_00371.alphaFisherRaoMetric`,
  `Papers.arxiv_2508_00371.alphaFisherRaoMetric_eq_integral_mu`,
  `Papers.arxiv_2508_00371.alphaFisherRaoMetric_zero`,
  `Papers.arxiv_2508_00371.alphaFisherRaoMetric_self_pos`,
  `Papers.arxiv_2508_00371.alphaFisherRaoMetric_sq_le`.
- `Papers.arxiv_2508_00371.HasDensCurveJetsOn`,
  `Papers.arxiv_2508_00371.IsDensAlphaGeodesicWith`,
  `Papers.arxiv_2508_00371.IsDensAlphaGeodesic`,
  `Papers.arxiv_2508_00371.IsProbAlphaGeodesicWith`,
  `Papers.arxiv_2508_00371.IsProbAlphaGeodesic`.
- `Papers.arxiv_2508_00371.IsDensRiemannianMetric`,
  `Papers.arxiv_2508_00371.IsDensMetricCompatible`,
  `Papers.arxiv_2508_00371.IsDensTorsionFree`,
  `Papers.arxiv_2508_00371.IsDensLeviCivita`,
  `Papers.arxiv_2508_00371.densCurvature`,
  `Papers.arxiv_2508_00371.IsProbRiemannianMetric`,
  `Papers.arxiv_2508_00371.IsProbMetricCompatible`,
  `Papers.arxiv_2508_00371.IsProbTorsionFree`,
  `Papers.arxiv_2508_00371.IsProbLeviCivita`,
  `Papers.arxiv_2508_00371.probCurvature`.

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`):
  - `\label{sec:background}`, `\eqref{alpha-dens}`,
    `\eqref{alpha-prob}`: `densAlphaConn`, `probAlphaConn`, `alphaDivergence`,
    `lpFisherRaoFinsler`.
  - `\label{sec:dens}`, `\eqref{p-Fisher--Rao}`: `alphaFisherRaoMetric`,
    `alphaFisherRaoMetric_eq_integral_mu`, `alphaFisherRaoMetric_zero`,
    `alphaFisherRaoMetric_self_pos`, `alphaFisherRaoMetric_sq_le`.
  - `\label{thm:alphaFR_connection_dens}`, `\label{prop:alpha-curvature}`: `IsDensRiemannianMetric`,
    `IsDensMetricCompatible`, `IsDensTorsionFree`, `IsDensLeviCivita`, `densCurvature`,
    `IsProbRiemannianMetric`, `IsProbMetricCompatible`, `IsProbTorsionFree`, `IsProbLeviCivita`,
    `probCurvature`, `IsDensAlphaGeodesic`, `IsProbAlphaGeodesic`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section ConnectionsAndMetrics

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-! ### Amari–Čencov $\alpha$-connections, $\alpha$-divergence, and $\alpha$-Fisher–Rao metric -/

/-- Amari–Čencov $\alpha$-connection on $\mathrm{Dens}_+(M)$:
$\nabla^{(\alpha)}_a b|_{\mu} = Db.a|_{\mu} - \frac{1+\alpha}{2}\frac{a}{\mu}b$. -/
def densAlphaConn [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (a b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    SmoothForm I M ℝ k :=
  densDirDeriv o b μ (a μ) -
    ((1 + α) / 2) • SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ) (b μ)

theorem densAlphaConn_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (a b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densAlphaConn o α a b μ = densDirDeriv o b μ (a μ) -
      ((1 + α) / 2) • SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ) (b μ) := (rfl)

/-- Amari–Čencov $\alpha$-connection on $\mathrm{Prob}(M)$:
$\overline{\nabla}^{(\alpha)}_a b|_{\mu} = Db.a|_{\mu} -
\frac{1+\alpha}{2}\left(\frac{a}{\mu}b - G^{\mathrm{FR}}_\mu(a, b)\,\mu\right)$. -/
def probAlphaConn [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (μ : ProbabilityDensity o) :
    SmoothForm I M ℝ k :=
  probDirDeriv o b μ (a μ) (ha μ) -
    ((1 + α) / 2) • (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ) -
      fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) • μ.toSmoothForm)

theorem probAlphaConn_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (μ : ProbabilityDensity o) :
    probAlphaConn o α a b ha μ = probDirDeriv o b μ (a μ) (ha μ) -
      ((1 + α) / 2) •
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (b μ) -
          fisherRaoMetric o μ.toPositiveDensity (a μ) (b μ) • μ.toSmoothForm) := (rfl)

/-- The $\alpha$-divergence $D^{(\alpha)}(\mu \,\|\, \nu)$ on $\mathrm{Dens}_+(M)$ relative to a
background positive density $\lambda$. -/
def alphaDivergence [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ ν : PositiveDensity o) : ℝ :=
  (2 / (1 - α)) * integralTopForm o ν.toSmoothForm.1 +
    (2 / (1 + α)) * integralTopForm o μ.toSmoothForm.1 -
    (4 / ((1 - α) * (1 + α))) * integralTopForm o
      (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) *
         smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
          (smoothTopFormRatio_pos o ν lam) ((1 + α) / 2))
        lam.toSmoothForm).1

theorem alphaDivergence_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ ν : PositiveDensity o) :
    alphaDivergence o α lam μ ν =
      (2 / (1 - α)) * integralTopForm o ν.toSmoothForm.1 +
        (2 / (1 + α)) * integralTopForm o μ.toSmoothForm.1 -
        (4 / ((1 - α) * (1 + α))) * integralTopForm o
          (SmoothForm.funSMulₗ
            (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
              (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) *
             smoothRpow (smoothTopFormRatio o ν.toSmoothForm lam)
              (smoothTopFormRatio_pos o ν lam) ((1 + α) / 2))
            lam.toSmoothForm).1 := (rfl)

/-- Independence of `alphaDivergence` from the background density `lam`. -/
theorem alphaDivergence_congr_lam [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam₁ lam₂ μ ν : PositiveDensity o) :
    alphaDivergence o α lam₁ μ ν = alphaDivergence o α lam₂ μ ν := by
  rw [alphaDivergence_def, alphaDivergence_def]
  congr 2; congr 1; congr 1; ext x v
  rw [funSMulₗ_apply, funSMulₗ_apply]
  have h1 : 0 < smoothTopFormRatio o μ.toSmoothForm lam₂ x := smoothTopFormRatio_pos o μ lam₂ x
  have h2 : 0 < smoothTopFormRatio o ν.toSmoothForm lam₂ x := smoothTopFormRatio_pos o ν lam₂ x
  have hr : 0 < smoothTopFormRatio o lam₁.toSmoothForm lam₂ x :=
    smoothTopFormRatio_pos o lam₁ lam₂ x
  have hlam := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o lam₁.toSmoothForm lam₂ x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hlam
  have hμ := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x)
    (smoothTopFormRatio_mul_ratio o μ.toSmoothForm lam₁ lam₂)
  have hν := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x)
    (smoothTopFormRatio_mul_ratio o ν.toSmoothForm lam₁ lam₂)
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply] at hμ hν
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]
  have hμ' : smoothTopFormRatio o μ.toSmoothForm lam₁ x =
      smoothTopFormRatio o μ.toSmoothForm lam₂ x *
        (smoothTopFormRatio o lam₁.toSmoothForm lam₂ x)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hr.ne']; exact hμ
  have hν' : smoothTopFormRatio o ν.toSmoothForm lam₁ x =
      smoothTopFormRatio o ν.toSmoothForm lam₂ x *
        (smoothTopFormRatio o lam₁.toSmoothForm lam₂ x)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hr.ne']; exact hν
  rw [hμ', hν', Real.mul_rpow h1.le (inv_nonneg.mpr hr.le), Real.mul_rpow h2.le
    (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le, Real.inv_rpow hr.le, ← hlam]
  have hpow : (smoothTopFormRatio o lam₁.toSmoothForm lam₂ x) ^ ((1 - α) / 2) *
      (smoothTopFormRatio o lam₁.toSmoothForm lam₂ x) ^ ((1 + α) / 2) =
      smoothTopFormRatio o lam₁.toSmoothForm lam₂ x := by
    rw [← Real.rpow_add hr]
    have h1 : (1 - α) / 2 + (1 + α) / 2 = 1 := by ring
    rw [h1, Real.rpow_one]
  calc _ = ((smoothTopFormRatio o μ.toSmoothForm lam₂ x) ^ ((1 - α) / 2) *
          (smoothTopFormRatio o ν.toSmoothForm lam₂ x) ^ ((1 + α) / 2)) *
        (((smoothTopFormRatio o lam₁.toSmoothForm lam₂ x) ^ ((1 - α) / 2) *
          (smoothTopFormRatio o lam₁.toSmoothForm lam₂ x) ^ ((1 + α) / 2))⁻¹ *
         smoothTopFormRatio o lam₁.toSmoothForm lam₂ x) * lam₂.toSmoothForm.1 x v := by
        rw [mul_inv]; ring
    _ = _ := by rw [hpow, inv_mul_cancel₀ hr.ne', mul_one]

/-- $L^p$-Fisher–Rao Finsler norm on $T_\mu\mathrm{Dens}_+(M)$ with $p = 2 / (1 - \alpha)$. -/
def lpFisherRaoFinsler [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : ℝ :=
  (integralTopForm o
    (fun x ↦ |smoothTopFormRatio o a μ x| ^ (2 / (1 - α)) • μ.toSmoothForm.1 x)) ^ ((1 - α) / 2)

theorem lpFisherRaoFinsler_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    lpFisherRaoFinsler o α μ a = (integralTopForm o
      (fun x ↦ |smoothTopFormRatio o a μ x| ^ (2 / (1 - α)) • μ.toSmoothForm.1 x)) ^
      ((1 - α) / 2) := (rfl)

/-- The $\alpha$-Fisher–Rao Riemannian metric $G^\alpha_\mu(a, b)$ on $\mathrm{Dens}_+(M)$ relative
to background density $\lambda$:
$G^\alpha_\mu(a, b) = \int_M (\mu/\lambda)^{-\alpha-1}(a/\lambda)(b/\lambda)\,\lambda$. -/
def alphaFisherRaoMetric [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) : ℝ :=
  integralTopForm o (SmoothForm.funSMulₗ
    (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
      (smoothTopFormRatio_pos o μ lam) (-α - 1) *
      smoothTopFormRatio o a lam * smoothTopFormRatio o b lam) lam.toSmoothForm).1

theorem alphaFisherRaoMetric_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    alphaFisherRaoMetric o α lam μ a b = integralTopForm o (SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
        (-α - 1) * smoothTopFormRatio o a lam * smoothTopFormRatio o b lam) lam.toSmoothForm).1 :=
  (rfl)

theorem alphaFisherRaoMetric_eq_integral_mu [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    alphaFisherRaoMetric o α lam μ a b = integralTopForm o (SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam) (-α) *
        smoothTopFormRatio o a μ * smoothTopFormRatio o b μ) μ.toSmoothForm).1 := by
  rw [alphaFisherRaoMetric_def]; congr 1; ext x v
  have hμpos : 0 < smoothTopFormRatio o μ.toSmoothForm lam x := smoothTopFormRatio_pos o μ lam x
  have hμlam := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o μ.toSmoothForm lam x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hμlam
  have hrpow : (smoothTopFormRatio o μ.toSmoothForm lam x) ^ (-α - 1) =
      (smoothTopFormRatio o μ.toSmoothForm lam x) ^ (-α) *
        (smoothTopFormRatio o μ.toSmoothForm lam x)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hμpos, Real.rpow_neg_one]
  rw [funSMulₗ_apply, funSMulₗ_apply]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]
  rw [hrpow, smoothTopFormRatio_eq_div o a μ lam x, smoothTopFormRatio_eq_div o b μ lam x, ← hμlam]
  field_simp [hμpos.ne']

@[simp, grind =] theorem alphaFisherRaoMetric_zero [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) : alphaFisherRaoMetric o 0 lam μ a b = fisherRaoMetric o μ a b := by
  rw [alphaFisherRaoMetric_eq_integral_mu, fisherRaoMetric_def]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_; simp

theorem alphaFisherRaoMetric_symm [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    alphaFisherRaoMetric o α lam μ a b = alphaFisherRaoMetric o α lam μ b a := by
  rw [alphaFisherRaoMetric_def, alphaFisherRaoMetric_def]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply]; ring

theorem alphaFisherRaoMetric_add_left [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a₁ a₂ b : SmoothForm I M ℝ k) : alphaFisherRaoMetric o α lam μ (a₁ + a₂) b =
      alphaFisherRaoMetric o α lam μ a₁ b + alphaFisherRaoMetric o α lam μ a₂ b := by
  rw [alphaFisherRaoMetric_def, alphaFisherRaoMetric_def, alphaFisherRaoMetric_def,
    ← integralTopForm_funSMulₗ_add]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [smoothTopFormRatio_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
    Pi.mul_apply, Pi.add_apply]; ring

theorem alphaFisherRaoMetric_add_right [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a b₁ b₂ : SmoothForm I M ℝ k) : alphaFisherRaoMetric o α lam μ a (b₁ + b₂) =
      alphaFisherRaoMetric o α lam μ a b₁ + alphaFisherRaoMetric o α lam μ a b₂ := by
  rw [alphaFisherRaoMetric_symm, alphaFisherRaoMetric_add_left,
    alphaFisherRaoMetric_symm o α lam μ b₁, alphaFisherRaoMetric_symm o α lam μ b₂]

theorem alphaFisherRaoMetric_smul_left [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (c : ℝ) (a b : SmoothForm I M ℝ k) :
    alphaFisherRaoMetric o α lam μ (c • a) b = c * alphaFisherRaoMetric o α lam μ a b := by
  rw [alphaFisherRaoMetric_def, alphaFisherRaoMetric_def, ← integralTopForm_funSMulₗ_smul]
  refine integralTopForm_funSMulₗ_congr o _ fun x ↦ ?_
  simp only [smoothTopFormRatio_smul, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
    Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem alphaFisherRaoMetric_smul_right [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (c : ℝ) (a b : SmoothForm I M ℝ k) :
    alphaFisherRaoMetric o α lam μ a (c • b) = c * alphaFisherRaoMetric o α lam μ a b := by
  rw [alphaFisherRaoMetric_symm, alphaFisherRaoMetric_smul_left, alphaFisherRaoMetric_symm]

@[simp, grind =] theorem alphaFisherRaoMetric_zero_left [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (b : SmoothForm I M ℝ k) : alphaFisherRaoMetric o α lam μ 0 b = 0 := by
  simpa using alphaFisherRaoMetric_smul_left o α lam μ 0 0 b

@[simp, grind =] theorem alphaFisherRaoMetric_zero_right [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) : alphaFisherRaoMetric o α lam μ a 0 = 0 := by
  rw [alphaFisherRaoMetric_symm, alphaFisherRaoMetric_zero_left]

theorem alphaFisherRaoMetric_self_nonneg [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    0 ≤ alphaFisherRaoMetric o α lam μ a a := by
  rw [alphaFisherRaoMetric_def]
  refine integralTopForm_funSMulₗ_nonneg lam.isPositive fun x ↦ ?_
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]; rw [mul_assoc]
  exact mul_nonneg (Real.rpow_pos_of_pos (smoothTopFormRatio_pos o μ lam x) (-α - 1)).le
    (mul_self_nonneg _)

theorem alphaFisherRaoMetric_self_pos [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    {a : SmoothForm I M ℝ k} (ha : a ≠ 0) : 0 < alphaFisherRaoMetric o α lam μ a a := by
  have hx : ∃ x : M, smoothTopFormRatio o a lam x ≠ 0 := by
    by_contra h; push Not at h
    exact ha ((smoothTopFormRatio_eq_zero_iff o a lam).mp (by ext x; exact h x))
  obtain ⟨x₀, hx₀⟩ := hx
  rw [alphaFisherRaoMetric_def]
  refine integralTopForm_funSMulₗ_pos lam.isPositive (fun x ↦ ?_) (x₀ := x₀) ?_
  · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]; rw [mul_assoc]
    exact mul_nonneg (Real.rpow_pos_of_pos (smoothTopFormRatio_pos o μ lam x) _).le
      (mul_self_nonneg _)
  · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]; rw [mul_assoc]
    exact mul_pos (Real.rpow_pos_of_pos (smoothTopFormRatio_pos o μ lam x₀) _)
      (mul_self_pos.mpr hx₀)

@[simp, grind =] theorem alphaFisherRaoMetric_self_eq_zero_iff [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) : alphaFisherRaoMetric o α lam μ a a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun ha ↦ (alphaFisherRaoMetric_self_pos o α lam μ ha).ne' h,
    fun h ↦ h ▸ alphaFisherRaoMetric_zero_left o α lam μ 0⟩

theorem eq_zero_of_forall_alphaFisherRaoMetric_eq_zero [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    {a : SmoothForm I M ℝ k} (h : ∀ c, alphaFisherRaoMetric o α lam μ a c = 0) : a = 0 :=
  (alphaFisherRaoMetric_self_eq_zero_iff o α lam μ a).mp (h a)

theorem alphaFisherRaoMetric_sq_le [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) : (alphaFisherRaoMetric o α lam μ a b) ^ 2 ≤
      alphaFisherRaoMetric o α lam μ a a * alphaFisherRaoMetric o α lam μ b b := by
  by_cases hb : b = 0
  · subst hb; simp
  · set A := alphaFisherRaoMetric o α lam μ a a; set B := alphaFisherRaoMetric o α lam μ b b
    set C := alphaFisherRaoMetric o α lam μ a b
    have hB : 0 < B := alphaFisherRaoMetric_self_pos o α lam μ hb
    let t : ℝ := -C / B
    have hnn := alphaFisherRaoMetric_self_nonneg o α lam μ (a + t • b)
    rw [alphaFisherRaoMetric_add_left, alphaFisherRaoMetric_add_right,
      alphaFisherRaoMetric_add_right, alphaFisherRaoMetric_smul_right,
      alphaFisherRaoMetric_smul_left, alphaFisherRaoMetric_smul_left,
      alphaFisherRaoMetric_smul_right, alphaFisherRaoMetric_symm o α lam μ b a] at hnn
    have hmul : 0 ≤ B * (A + t * C + (t * C + t * (t * B))) := mul_nonneg hB.le hnn
    have hid : B * (A + t * C + (t * C + t * (t * B))) = A * B - C ^ 2 := by
      dsimp only [t]; field_simp [hB.ne']; ring
    linarith

/-! ### Curve jets, geodesics, Riemannian metrics, Levi-Civita, and curvature -/

/-- Smooth velocity and acceleration jets `μ'`, `μ''` for `μ : ℝ → PositiveDensity o` on `S`. -/
def HasDensCurveJetsOn [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : ℝ → PositiveDensity o) (μ' μ'' : ℝ → SmoothForm I M ℝ k) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, HasSmoothFormDerivAt (fun s ↦ (μ s).toSmoothForm) (μ' t) t) ∧
  (∀ t ∈ S, HasSmoothFormDerivAt μ' (μ'' t) t) ∧
  ∀ lam : PositiveDensity o,
    ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ p.1).toSmoothForm lam p.2)
      (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ' p.1) lam p.2) (S ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ'' p.1) lam p.2) (S ×ˢ Set.univ)

theorem hasDensCurveJetsOn_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : ℝ → PositiveDensity o) (μ' μ'' : ℝ → SmoothForm I M ℝ k) (S : Set ℝ) :
    HasDensCurveJetsOn o μ μ' μ'' S ↔
      (∀ t ∈ S, HasSmoothFormDerivAt (fun s ↦ (μ s).toSmoothForm) (μ' t) t) ∧
      (∀ t ∈ S, HasSmoothFormDerivAt μ' (μ'' t) t) ∧
      ∀ lam : PositiveDensity o,
        ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ p.1).toSmoothForm lam p.2)
          (S ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ' p.1) lam p.2) (S ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ'' p.1) lam p.2) (S ×ˢ Set.univ) :=
  Iff.rfl

/-- Geodesic equation $\ddot\mu = \frac{1+\alpha}{2}\frac{\dot\mu}{\mu}\dot\mu$ for
`∇^{(α)}` on $\mathrm{Dens}_+(M)$ with explicit jets `μ'`, `μ''`. -/
def IsDensAlphaGeodesicWith [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : ℝ → PositiveDensity o) (μ' μ'' : ℝ → SmoothForm I M ℝ k) (S : Set ℝ) : Prop :=
  HasDensCurveJetsOn o μ μ' μ'' S ∧
  ∀ t ∈ S, μ'' t = ((1 + α) / 2) • SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) (μ t)) (μ' t)

theorem isDensAlphaGeodesicWith_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (μ : ℝ → PositiveDensity o) (μ' μ'' : ℝ → SmoothForm I M ℝ k) (S : Set ℝ) :
    IsDensAlphaGeodesicWith o α μ μ' μ'' S ↔
      HasDensCurveJetsOn o μ μ' μ'' S ∧
      ∀ t ∈ S, μ'' t =
        ((1 + α) / 2) • SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) (μ t)) (μ' t) :=
  Iff.rfl

/-- `μ : ℝ → PositiveDensity o` is a `∇^{(α)}`-geodesic on `S : Set ℝ`. -/
def IsDensAlphaGeodesic [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : ℝ → PositiveDensity o) (S : Set ℝ) : Prop :=
  ∃ μ' μ'', IsDensAlphaGeodesicWith o α μ μ' μ'' S

theorem isDensAlphaGeodesic_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : ℝ → PositiveDensity o) (S : Set ℝ) :
    IsDensAlphaGeodesic o α μ S ↔ ∃ μ' μ'', IsDensAlphaGeodesicWith o α μ μ' μ'' S := Iff.rfl

/-- Geodesic equation
$\ddot\mu = \frac{1+\alpha}{2}(\frac{\dot\mu}{\mu}\dot\mu -
G^{\mathrm{FR}}_\mu(\dot\mu, \dot\mu)\mu)$ for `overline{∇}^{(α)}` on $\mathrm{Prob}(M)$. -/
def IsProbAlphaGeodesicWith [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : ℝ → ProbabilityDensity o) (μ' μ'' : ℝ → SmoothForm I M ℝ k) (S : Set ℝ) : Prop :=
  HasDensCurveJetsOn o (fun t ↦ (μ t).toPositiveDensity) μ' μ'' S ∧
  (∀ t ∈ S, IsProbTangent o (μ' t)) ∧
  ∀ t ∈ S, μ'' t = ((1 + α) / 2) •
    (SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity) (μ' t) -
      fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) • (μ t).toSmoothForm)

theorem isProbAlphaGeodesicWith_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (α : ℝ) (μ : ℝ → ProbabilityDensity o) (μ' μ'' : ℝ → SmoothForm I M ℝ k) (S : Set ℝ) :
    IsProbAlphaGeodesicWith o α μ μ' μ'' S ↔
      HasDensCurveJetsOn o (fun t ↦ (μ t).toPositiveDensity) μ' μ'' S ∧
      (∀ t ∈ S, IsProbTangent o (μ' t)) ∧
      ∀ t ∈ S, μ'' t = ((1 + α) / 2) •
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity) (μ' t) -
          fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) • (μ t).toSmoothForm) :=
  Iff.rfl

/-- `μ : ℝ → ProbabilityDensity o` is a `overline{∇}^{(α)}`-geodesic on `S : Set ℝ`. -/
def IsProbAlphaGeodesic [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : ℝ → ProbabilityDensity o) (S : Set ℝ) : Prop :=
  ∃ μ' μ'', IsProbAlphaGeodesicWith o α μ μ' μ'' S

theorem isProbAlphaGeodesic_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (μ : ℝ → ProbabilityDensity o) (S : Set ℝ) :
    IsProbAlphaGeodesic o α μ S ↔ ∃ μ' μ'', IsProbAlphaGeodesicWith o α μ μ' μ'' S := Iff.rfl

/-- Riemannian metric predicate on $\mathrm{Dens}_+(M)$. -/
structure IsDensRiemannianMetric [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : PositiveDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ) : Prop where
  symm : ∀ μ a b, G μ a b = G μ b a
  add_left : ∀ μ a₁ a₂ b, G μ (a₁ + a₂) b = G μ a₁ b + G μ a₂ b
  smul_left : ∀ μ r a b, G μ (r • a) b = r * G μ a b
  pos_def : ∀ μ a, a ≠ 0 → 0 < G μ a a
  contDiffAt_plane : ∀ (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k)
    (u v : PositiveDensity o → SmoothForm I M ℝ k),
    IsSmoothDensVecField o u → IsSmoothDensVecField o v → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
      G (densPlane o μ a b p.1 p.2) (u (densPlane o μ a b p.1 p.2))
        (v (densPlane o μ a b p.1 p.2))) (0, 0)

/-- Metric compatibility of an affine connection with a Riemannian metric on
$\mathrm{Dens}_+(M)$. -/
def IsDensMetricCompatible [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : PositiveDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k) : Prop :=
  ∀ (a b c : PositiveDensity o → SmoothForm I M ℝ k), IsSmoothDensVecField o a →
    IsSmoothDensVecField o b → IsSmoothDensVecField o c → ∀ μ : PositiveDensity o,
      HasDerivAt (fun t ↦ G (densRay o μ (a μ) t) (b (densRay o μ (a μ) t))
        (c (densRay o μ (a μ) t))) (G μ (nabla a b μ) (c μ) + G μ (b μ) (nabla a c μ)) 0

theorem isDensMetricCompatible_def [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : PositiveDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k) :
    IsDensMetricCompatible o G nabla ↔
      ∀ (a b c : PositiveDensity o → SmoothForm I M ℝ k), IsSmoothDensVecField o a →
        IsSmoothDensVecField o b → IsSmoothDensVecField o c → ∀ μ : PositiveDensity o,
          HasDerivAt (fun t ↦ G (densRay o μ (a μ) t) (b (densRay o μ (a μ) t))
            (c (densRay o μ (a μ) t))) (G μ (nabla a b μ) (c μ) + G μ (b μ) (nabla a c μ)) 0 :=
  Iff.rfl

/-- Torsion-freeness of an affine connection on $\mathrm{Dens}_+(M)$. -/
def IsDensTorsionFree [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k) : Prop :=
  ∀ (a b : PositiveDensity o → SmoothForm I M ℝ k), IsSmoothDensVecField o a →
    IsSmoothDensVecField o b → ∀ μ : PositiveDensity o,
      nabla a b μ - nabla b a μ = densLieBracket o a b μ

theorem isDensTorsionFree_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k) :
    IsDensTorsionFree o nabla ↔
      ∀ (a b : PositiveDensity o → SmoothForm I M ℝ k), IsSmoothDensVecField o a →
        IsSmoothDensVecField o b → ∀ μ : PositiveDensity o,
          nabla a b μ - nabla b a μ = densLieBracket o a b μ :=
  Iff.rfl

/-- Levi-Civita connection predicate on $\mathrm{Dens}_+(M)$. -/
def IsDensLeviCivita [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : PositiveDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k) : Prop :=
  IsDensTorsionFree o nabla ∧ IsDensMetricCompatible o G nabla

theorem isDensLeviCivita_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : PositiveDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k) :
    IsDensLeviCivita o G nabla ↔ IsDensTorsionFree o nabla ∧ IsDensMetricCompatible o G nabla :=
  Iff.rfl

/-- Riemann curvature tensor
$R(a, b)c = \nabla_a \nabla_b c - \nabla_b \nabla_a c - \nabla_{[a, b]} c$ on
$\mathrm{Dens}_+(M)$. -/
def densCurvature (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k)
    (a b c : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    SmoothForm I M ℝ k :=
  nabla a (fun ν ↦ nabla b c ν) μ - nabla b (fun ν ↦ nabla a c ν) μ -
    nabla (densLieBracket o a b) c μ

theorem densCurvature_def (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k)
    (a b c : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densCurvature o nabla a b c μ =
      nabla a (fun ν ↦ nabla b c ν) μ - nabla b (fun ν ↦ nabla a c ν) μ -
        nabla (densLieBracket o a b) c μ := (rfl)

/-- Riemannian metric predicate on $\mathrm{Prob}(M)$. -/
structure IsProbRiemannianMetric [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ) : Prop where
  symm : ∀ μ a b, G μ a b = G μ b a
  add_left : ∀ μ a₁ a₂ b, G μ (a₁ + a₂) b = G μ a₁ b + G μ a₂ b
  smul_left : ∀ μ r a b, G μ (r • a) b = r * G μ a b
  pos_def : ∀ μ a, IsProbTangent o a → a ≠ 0 → 0 < G μ a a
  contDiffAt_plane : ∀ (μ : ProbabilityDensity o) (a b : SmoothForm I M ℝ k)
    (ha : IsProbTangent o a) (hb : IsProbTangent o b)
    (u v : ProbabilityDensity o → SmoothForm I M ℝ k),
    IsSmoothProbVecField o u → IsSmoothProbVecField o v → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
      G (probPlane o μ a b ha hb p.1 p.2) (u (probPlane o μ a b ha hb p.1 p.2))
        (v (probPlane o μ a b ha hb p.1 p.2))) (0, 0)

/-- Metric compatibility of an affine connection on $\mathrm{Prob}(M)$. -/
def IsProbMetricCompatible [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k) : Prop :=
  ∀ (a b c : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a),
    IsSmoothProbVecField o b → IsSmoothProbVecField o c → ∀ (μ : ProbabilityDensity o),
      HasDerivAt (fun t ↦ G (probRay o μ (a μ) (ha.isProbTangent μ) t)
        (b (probRay o μ (a μ) (ha.isProbTangent μ) t))
        (c (probRay o μ (a μ) (ha.isProbTangent μ) t)))
        (G μ (nabla a b ha.isProbTangent μ) (c μ) + G μ (b μ) (nabla a c ha.isProbTangent μ)) 0

theorem isProbMetricCompatible_def [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k) :
    IsProbMetricCompatible o G nabla ↔
      ∀ (a b c : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a),
        IsSmoothProbVecField o b → IsSmoothProbVecField o c → ∀ (μ : ProbabilityDensity o),
          HasDerivAt (fun t ↦ G (probRay o μ (a μ) (ha.isProbTangent μ) t)
            (b (probRay o μ (a μ) (ha.isProbTangent μ) t))
            (c (probRay o μ (a μ) (ha.isProbTangent μ) t)))
            (G μ (nabla a b ha.isProbTangent μ) (c μ) + G μ (b μ) (nabla a c ha.isProbTangent μ))
            0 :=
  Iff.rfl

/-- Torsion-freeness of an affine connection on $\mathrm{Prob}(M)$. -/
def IsProbTorsionFree [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k) : Prop :=
  ∀ (a b : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a)
    (hb : IsSmoothProbVecField o b) (μ : ProbabilityDensity o),
    nabla a b ha.isProbTangent μ - nabla b a hb.isProbTangent μ =
      probLieBracket o a b ha.isProbTangent hb.isProbTangent μ

theorem isProbTorsionFree_def [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k) :
    IsProbTorsionFree o nabla ↔
      ∀ (a b : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a)
        (hb : IsSmoothProbVecField o b) (μ : ProbabilityDensity o),
        nabla a b ha.isProbTangent μ - nabla b a hb.isProbTangent μ =
          probLieBracket o a b ha.isProbTangent hb.isProbTangent μ :=
  Iff.rfl

/-- Levi-Civita connection predicate on $\mathrm{Prob}(M)$. -/
def IsProbLeviCivita [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k) : Prop :=
  (∀ (a b : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a),
    IsSmoothProbVecField o b →
    ∀ μ : ProbabilityDensity o, IsProbTangent o (nabla a b ha.isProbTangent μ)) ∧
  IsProbTorsionFree o nabla ∧ IsProbMetricCompatible o G nabla

theorem isProbLeviCivita_def [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (G : ProbabilityDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ)
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k) :
    IsProbLeviCivita o G nabla ↔
      (∀ (a b : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : IsSmoothProbVecField o a),
        IsSmoothProbVecField o b →
        ∀ μ : ProbabilityDensity o, IsProbTangent o (nabla a b ha.isProbTangent μ)) ∧
      IsProbTorsionFree o nabla ∧ IsProbMetricCompatible o G nabla :=
  Iff.rfl

/-- Riemann curvature tensor
$R(a, b)c = \nabla_a \nabla_b c - \nabla_b \nabla_a c - \nabla_{[a, b]} c$ on $\mathrm{Prob}(M)$. -/
def probCurvature [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k)
    (a b c : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (hb : ∀ μ, IsProbTangent o (b μ))
    (hab : ∀ μ, IsProbTangent o (probLieBracket o a b ha hb μ))
    (μ : ProbabilityDensity o) : SmoothForm I M ℝ k :=
  nabla a (fun ν ↦ nabla b c hb ν) ha μ - nabla b (fun ν ↦ nabla a c ha ν) hb μ -
    nabla (probLieBracket o a b ha hb) c hab μ

theorem probCurvature_def [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (nabla : (a b : ProbabilityDensity o → SmoothForm I M ℝ k) →
      (∀ μ, IsProbTangent o (a μ)) → ProbabilityDensity o → SmoothForm I M ℝ k)
    (a b c : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (hb : ∀ μ, IsProbTangent o (b μ))
    (hab : ∀ μ, IsProbTangent o (probLieBracket o a b ha hb μ))
    (μ : ProbabilityDensity o) :
    probCurvature o nabla a b c ha hb hab μ =
      nabla a (fun ν ↦ nabla b c hb ν) ha μ - nabla b (fun ν ↦ nabla a c ha ν) hb μ -
        nabla (probLieBracket o a b ha hb) c hab μ := (rfl)

end ConnectionsAndMetrics

end Papers.arxiv_2508_00371
