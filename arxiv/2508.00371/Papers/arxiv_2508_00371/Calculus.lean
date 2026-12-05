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

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Intrinsic Fréchet Calculus and Information-Geometric Objects on Density Spaces

Shared differential-geometric definitions and intrinsic directional calculus on the Fréchet
manifolds of smooth positive densities $\mathrm{Dens}_+(M)$ and smooth probability densities
$\mathrm{Prob}(M)$ over an oriented smooth manifold $(M, o)$, formalized under standard Lean
axioms:

1. **Intrinsic ray and plane perturbations**: positivity neighborhoods
   `eventually_isPositiveTopForm_add_smul` and `eventually_isPositiveTopForm_add_two`, affine rays
   `densRay` and `probRay`, and two-parameter affine planes `densPlane` and `probPlane`.
2. **Intrinsic directional derivatives, smooth vector fields, and Lie brackets**: curve derivatives
   `HasSmoothFormDerivAt` / `smoothFormDeriv`, directional derivatives `HasDensDirDerivAt` /
   `densDirDeriv` and `HasProbDirDerivAt` / `probDirDeriv`, smooth vector field predicates
   `IsSmoothDensVecField` and `IsSmoothProbVecField`, Lie brackets `densLieBracket` and
   `probLieBracket`, and commutation of second directional derivatives.
3. **Amari–Čencov $\alpha$-connections, $\alpha$-divergence, and $\alpha$-Fisher–Rao metrics**:
   `densAlphaConn`, `probAlphaConn`, `alphaDivergence`, `lpFisherRaoFinsler`, and
   `alphaFisherRaoMetric` together with bilinearity, positive definiteness, and Cauchy–Schwarz.
4. **Geodesics, Riemannian metrics, Levi-Civita connections, and curvature**: jet bundles and
   geodesic predicates `HasDensCurveJetsOn`, `IsDensAlphaGeodesicWith`, `IsDensAlphaGeodesic`,
   `IsProbAlphaGeodesicWith`, `IsProbAlphaGeodesic`; Riemannian metric and Levi-Civita predicates
   `IsDensRiemannianMetric`, `IsDensMetricCompatible`, `IsDensTorsionFree`, `IsDensLeviCivita`,
   `IsProbRiemannianMetric`, `IsProbMetricCompatible`, `IsProbTorsionFree`, `IsProbLeviCivita`,
   Koszul uniqueness, and curvature tensors `densCurvature` and `probCurvature`.

## Main declarations

- `Papers.arxiv_2508_00371.densRay`, `Papers.arxiv_2508_00371.densPlane`,
  `Papers.arxiv_2508_00371.probRay`, `Papers.arxiv_2508_00371.probPlane`.
- `Papers.arxiv_2508_00371.HasSmoothFormDerivAt`, `Papers.arxiv_2508_00371.smoothFormDeriv`,
  `Papers.arxiv_2508_00371.HasDensDirDerivAt`, `Papers.arxiv_2508_00371.densDirDeriv`,
  `Papers.arxiv_2508_00371.HasProbDirDerivAt`, `Papers.arxiv_2508_00371.probDirDeriv`,
  `Papers.arxiv_2508_00371.IsSmoothDensVecField`,
  `Papers.arxiv_2508_00371.IsSmoothProbVecField`,
  `Papers.arxiv_2508_00371.densLieBracket`, `Papers.arxiv_2508_00371.probLieBracket`.
- `Papers.arxiv_2508_00371.densAlphaConn`, `Papers.arxiv_2508_00371.probAlphaConn`,
  `Papers.arxiv_2508_00371.alphaDivergence`, `Papers.arxiv_2508_00371.lpFisherRaoFinsler`,
  `Papers.arxiv_2508_00371.alphaFisherRaoMetric`.
- `Papers.arxiv_2508_00371.HasDensCurveJetsOn`, `Papers.arxiv_2508_00371.IsDensAlphaGeodesic`,
  `Papers.arxiv_2508_00371.IsProbAlphaGeodesic`,
  `Papers.arxiv_2508_00371.IsDensRiemannianMetric`,
  `Papers.arxiv_2508_00371.IsDensLeviCivita`, `Papers.arxiv_2508_00371.densCurvature`,
  `Papers.arxiv_2508_00371.IsProbRiemannianMetric`,
  `Papers.arxiv_2508_00371.IsProbLeviCivita`, `Papers.arxiv_2508_00371.probCurvature`.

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

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

end Helpers

section DensityCalculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-! ### Intrinsic ray and plane perturbations -/

/-- Two-parameter affine perturbations of a positive density on a compact oriented manifold remain
strictly positive for parameters near `(0, 0)`. -/
theorem eventually_isPositiveTopForm_add_two [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), IsPositiveTopForm o (μ.toSmoothForm + p.1 • a + p.2 • b) := by
  have hmem : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ x ∈ (univ : Set M),
      0 < 1 + p.1 * smoothTopFormRatio o a μ x + p.2 * smoothTopFormRatio o b μ x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have hcont : Continuous fun q : (ℝ × ℝ) × M ↦
        1 + q.1.1 * smoothTopFormRatio o a μ q.2 + q.1.2 * smoothTopFormRatio o b μ q.2 :=
      (continuous_const.add ((continuous_fst.comp continuous_fst).mul
        ((map_continuous (smoothTopFormRatio o a μ)).comp continuous_snd))).add
        ((continuous_snd.comp continuous_fst).mul
          ((map_continuous (smoothTopFormRatio o b μ)).comp continuous_snd))
    exact hcont.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hmem] with p hp
  rw [isPositiveTopForm_iff_smoothTopFormRatio_pos o _ μ]
  intro x
  simpa [smoothTopFormRatio_add, smoothTopFormRatio_smul, smoothTopFormRatio_self] using
    hp x (mem_univ x)

/-- One-parameter affine perturbations of a positive density on a compact oriented manifold remain
strictly positive for small `t`. -/
theorem eventually_isPositiveTopForm_add_smul [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    ∀ᶠ t : ℝ in 𝓝 0, IsPositiveTopForm o (μ.toSmoothForm + t • a) := by
  have hc : Continuous fun t : ℝ ↦ (t, (0 : ℝ)) := continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.eventually
    (eventually_isPositiveTopForm_add_two o μ a 0)] with t ht
  simpa using ht

/-- Intrinsic affine ray `t ↦ μ + t • a` in `PositiveDensity o`, falling back to `μ` outside the
positivity cone. -/
def densRay (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) : PositiveDensity o :=
  @dite _ (IsPositiveTopForm o (μ.toSmoothForm + t • a)) (Classical.propDecidable _)
    (fun h ↦ ⟨μ.toSmoothForm + t • a, h⟩) (fun _ ↦ μ)

theorem densRay_def (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) :
    densRay o μ a t =
      @dite _ (IsPositiveTopForm o (μ.toSmoothForm + t • a)) (Classical.propDecidable _)
        (fun h ↦ ⟨μ.toSmoothForm + t • a, h⟩) (fun _ ↦ μ) := (rfl)

theorem densRay_of_isPositiveTopForm (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) (t : ℝ)
    (h : IsPositiveTopForm o (μ.toSmoothForm + t • a)) :
    densRay o μ a t = ⟨μ.toSmoothForm + t • a, h⟩ := by
  classical simp only [densRay_def, h, ↓reduceDIte]

@[simp, grind =] theorem densRay_zero (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : densRay o μ a 0 = μ := by
  rw [densRay_of_isPositiveTopForm]; · ext x v; simp
  · simpa using μ.isPositive

@[simp, grind =] theorem densRay_zero_dir (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (t : ℝ) : densRay o μ 0 t = μ := by
  rw [densRay_of_isPositiveTopForm]; · ext x v; simp
  · simpa using μ.isPositive

/-- Near `t = 0` on a compact oriented manifold, `(densRay o μ a t).toSmoothForm` coincides with
`μ.toSmoothForm + t • a`. -/
theorem eventually_toSmoothForm_densRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    ∀ᶠ t : ℝ in 𝓝 0, (densRay o μ a t).toSmoothForm = μ.toSmoothForm + t • a := by
  filter_upwards [eventually_isPositiveTopForm_add_smul o μ a] with t ht
  rw [densRay_of_isPositiveTopForm o μ a t ht]

/-- Intrinsic two-parameter affine plane `(s, t) ↦ μ + s • a + t • b` in `PositiveDensity o`. -/
def densPlane (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) (s t : ℝ) : PositiveDensity o :=
  @dite _ (IsPositiveTopForm o (μ.toSmoothForm + s • a + t • b)) (Classical.propDecidable _)
    (fun h ↦ ⟨μ.toSmoothForm + s • a + t • b, h⟩) (fun _ ↦ μ)

theorem densPlane_def (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) (s t : ℝ) :
    densPlane o μ a b s t =
      @dite _ (IsPositiveTopForm o (μ.toSmoothForm + s • a + t • b)) (Classical.propDecidable _)
        (fun h ↦ ⟨μ.toSmoothForm + s • a + t • b, h⟩) (fun _ ↦ μ) := (rfl)

theorem densPlane_of_isPositiveTopForm (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) (s t : ℝ)
    (h : IsPositiveTopForm o (μ.toSmoothForm + s • a + t • b)) :
    densPlane o μ a b s t = ⟨μ.toSmoothForm + s • a + t • b, h⟩ := by
  classical simp only [densPlane_def, h, ↓reduceDIte]

@[simp, grind =] theorem densPlane_zero_left (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) (t : ℝ) :
    densPlane o μ a b 0 t = densRay o μ b t := by
  classical simp only [densPlane_def, densRay_def, zero_smul, add_zero]

@[simp, grind =] theorem densPlane_zero_right (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) (s : ℝ) :
    densPlane o μ a b s 0 = densRay o μ a s := by
  classical simp only [densPlane_def, densRay_def, zero_smul, add_zero]

theorem densPlane_comm (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) (s t : ℝ) :
    densPlane o μ a b s t = densPlane o μ b a t s := by
  classical
  have heq : μ.toSmoothForm + s • a + t • b = μ.toSmoothForm + t • b + s • a := by abel
  simp only [densPlane_def, heq]

/-- Near `(0, 0)` on a compact oriented manifold, `(densPlane o μ a b p.1 p.2).toSmoothForm`
coincides with `μ.toSmoothForm + p.1 • a + p.2 • b`. -/
theorem eventually_toSmoothForm_densPlane [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      (densPlane o μ a b p.1 p.2).toSmoothForm = μ.toSmoothForm + p.1 • a + p.2 • b := by
  filter_upwards [eventually_isPositiveTopForm_add_two o μ a b] with p hp
  rw [densPlane_of_isPositiveTopForm o μ a b p.1 p.2 hp]

/-- Intrinsic affine ray `t ↦ μ + t • a` in `ProbabilityDensity o` along a zero-integral tangent
form `a`. -/
def probRay [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a)
    (t : ℝ) : ProbabilityDensity o where
  toPositiveDensity := densRay o μ.toPositiveDensity a t
  integral_eq_one := by
    classical
    rw [densRay_def]
    split_ifs with h
    · rw [SmoothForm.add_toRoughForm,
        integralTopForm_add_of_compactSpace o (μ.toSmoothForm.isSmoothForm.of_le (by simp))
          ((t • a).isSmoothForm.of_le (by simp)),
        SmoothForm.smul_toRoughForm, integralTopForm_smul, μ.integral_eq_one,
        (isProbTangent_iff o a).mp ha, mul_zero, add_zero]
    · exact μ.integral_eq_one

@[simp, grind =] theorem toPositiveDensity_probRay [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (t : ℝ) :
    (probRay o μ a ha t).toPositiveDensity = densRay o μ.toPositiveDensity a t := (rfl)

@[simp, grind =] theorem probRay_zero [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) : probRay o μ a ha 0 = μ :=
  ProbabilityDensity.ext (congrArg PositiveDensity.toSmoothForm (densRay_zero o _ a))

@[simp, grind =] theorem probRay_zero_dir [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (h0 : IsProbTangent o 0) (t : ℝ) : probRay o μ 0 h0 t = μ :=
  ProbabilityDensity.ext (congrArg PositiveDensity.toSmoothForm (densRay_zero_dir o _ t))

/-- Near `t = 0`, `(probRay o μ a ha t).toSmoothForm` coincides with `μ.toSmoothForm + t • a`. -/
theorem eventually_toSmoothForm_probRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    ∀ᶠ t : ℝ in 𝓝 0, (probRay o μ a ha t).toSmoothForm = μ.toSmoothForm + t • a :=
  eventually_toSmoothForm_densRay o μ.toPositiveDensity a

/-- Intrinsic two-parameter affine plane `(s, t) ↦ μ + s • a + t • b` in `ProbabilityDensity o`. -/
def probPlane [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : ProbabilityDensity o) (a b : SmoothForm I M ℝ k)
    (ha : IsProbTangent o a) (hb : IsProbTangent o b) (s t : ℝ) : ProbabilityDensity o where
  toPositiveDensity := densPlane o μ.toPositiveDensity a b s t
  integral_eq_one := by
    classical
    rw [densPlane_def]
    split_ifs with h
    · rw [SmoothForm.add_toRoughForm,
        integralTopForm_add_of_compactSpace o
          ((μ.toSmoothForm + s • a).isSmoothForm.of_le (by simp))
          ((t • b).isSmoothForm.of_le (by simp)),
        SmoothForm.add_toRoughForm,
        integralTopForm_add_of_compactSpace o (μ.toSmoothForm.isSmoothForm.of_le (by simp))
          ((s • a).isSmoothForm.of_le (by simp)),
        SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
        integralTopForm_smul, integralTopForm_smul, μ.integral_eq_one,
        (isProbTangent_iff o a).mp ha, (isProbTangent_iff o b).mp hb,
        mul_zero, mul_zero, add_zero, add_zero]
    · exact μ.integral_eq_one

@[simp, grind =] theorem toPositiveDensity_probPlane [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a b : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (hb : IsProbTangent o b) (s t : ℝ) :
    (probPlane o μ a b ha hb s t).toPositiveDensity =
      densPlane o μ.toPositiveDensity a b s t := (rfl)

@[simp, grind =] theorem probPlane_zero_left [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a b : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (hb : IsProbTangent o b) (t : ℝ) :
    probPlane o μ a b ha hb 0 t = probRay o μ b hb t :=
  ProbabilityDensity.ext (congrArg PositiveDensity.toSmoothForm (densPlane_zero_left o _ a b t))

@[simp, grind =] theorem probPlane_zero_right [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a b : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (hb : IsProbTangent o b) (s : ℝ) :
    probPlane o μ a b ha hb s 0 = probRay o μ a ha s :=
  ProbabilityDensity.ext (congrArg PositiveDensity.toSmoothForm (densPlane_zero_right o _ a b s))

theorem probPlane_comm [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : ProbabilityDensity o) (a b : SmoothForm I M ℝ k)
    (ha : IsProbTangent o a) (hb : IsProbTangent o b) (s t : ℝ) :
    probPlane o μ a b ha hb s t = probPlane o μ b a hb ha t s :=
  ProbabilityDensity.ext (congrArg PositiveDensity.toSmoothForm (densPlane_comm o _ a b s t))

/-- Near `(0, 0)`, `(probPlane o μ a b ha hb p.1 p.2).toSmoothForm` coincides with
`μ.toSmoothForm + p.1 • a + p.2 • b`. -/
theorem eventually_toSmoothForm_probPlane [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a b : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (hb : IsProbTangent o b) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      (probPlane o μ a b ha hb p.1 p.2).toSmoothForm =
        μ.toSmoothForm + p.1 • a + p.2 • b :=
  eventually_toSmoothForm_densPlane o μ.toPositiveDensity a b

end DensityCalculus

section CurveDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-! ### Curve derivatives on $\Omega^k(M)$ -/

/-- Pointwise time derivative predicate for a curve `γ : ℝ → SmoothForm I M ℝ k` at `t₀`. -/
def HasSmoothFormDerivAt (γ : ℝ → SmoothForm I M ℝ k) (γ' : SmoothForm I M ℝ k) (t₀ : ℝ) :
    Prop :=
  ∀ (x : M) (v : Fin k → TangentSpace I x), HasDerivAt (fun t ↦ (γ t).1 x v) (γ'.1 x v) t₀

theorem HasSmoothFormDerivAt.unique {γ : ℝ → SmoothForm I M ℝ k}
    {γ₁' γ₂' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (h₁ : HasSmoothFormDerivAt γ γ₁' t₀) (h₂ : HasSmoothFormDerivAt γ γ₂' t₀) :
    γ₁' = γ₂' := by ext x v; exact (h₁ x v).unique (h₂ x v)

/-- Time derivative of a curve `γ : ℝ → SmoothForm I M ℝ k` at `t₀`, defaulting to `0` when not
differentiable. -/
def smoothFormDeriv (γ : ℝ → SmoothForm I M ℝ k) (t₀ : ℝ) : SmoothForm I M ℝ k :=
  @dite _ (∃ w, HasSmoothFormDerivAt γ w t₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

theorem smoothFormDeriv_def (γ : ℝ → SmoothForm I M ℝ k) (t₀ : ℝ) :
    smoothFormDeriv γ t₀ = @dite _ (∃ w, HasSmoothFormDerivAt γ w t₀) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

theorem HasSmoothFormDerivAt.smoothFormDeriv_eq {γ : ℝ → SmoothForm I M ℝ k}
    {γ' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (h : HasSmoothFormDerivAt γ γ' t₀) : smoothFormDeriv γ t₀ = γ' := by
  have hex : ∃ w, HasSmoothFormDerivAt γ w t₀ := ⟨γ', h⟩
  classical rw [smoothFormDeriv_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.unique h

theorem HasSmoothFormDerivAt.add {γ₁ γ₂ : ℝ → SmoothForm I M ℝ k}
    {w₁ w₂ : SmoothForm I M ℝ k} {t₀ : ℝ}
    (h₁ : HasSmoothFormDerivAt γ₁ w₁ t₀) (h₂ : HasSmoothFormDerivAt γ₂ w₂ t₀) :
    HasSmoothFormDerivAt (fun t ↦ γ₁ t + γ₂ t) (w₁ + w₂) t₀ := fun x v ↦
  (h₁ x v).fun_add (h₂ x v)

theorem HasSmoothFormDerivAt.neg {γ : ℝ → SmoothForm I M ℝ k}
    {w : SmoothForm I M ℝ k} {t₀ : ℝ} (h : HasSmoothFormDerivAt γ w t₀) :
    HasSmoothFormDerivAt (fun t ↦ -γ t) (-w) t₀ := fun x v ↦ (h x v).fun_neg

theorem HasSmoothFormDerivAt.sub {γ₁ γ₂ : ℝ → SmoothForm I M ℝ k}
    {w₁ w₂ : SmoothForm I M ℝ k} {t₀ : ℝ}
    (h₁ : HasSmoothFormDerivAt γ₁ w₁ t₀) (h₂ : HasSmoothFormDerivAt γ₂ w₂ t₀) :
    HasSmoothFormDerivAt (fun t ↦ γ₁ t - γ₂ t) (w₁ - w₂) t₀ := fun x v ↦
  (h₁ x v).fun_sub (h₂ x v)

theorem HasSmoothFormDerivAt.const_smul {γ : ℝ → SmoothForm I M ℝ k}
    {w : SmoothForm I M ℝ k} {t₀ : ℝ} (r : ℝ) (h : HasSmoothFormDerivAt γ w t₀) :
    HasSmoothFormDerivAt (fun t ↦ r • γ t) (r • w) t₀ := fun x v ↦ (h x v).const_mul r

theorem HasSmoothFormDerivAt.smul_fn {φ : ℝ → ℝ} {γ : ℝ → SmoothForm I M ℝ k}
    {w : SmoothForm I M ℝ k} {dφ t₀ : ℝ}
    (hφ : HasDerivAt φ dφ t₀) (hγ : HasSmoothFormDerivAt γ w t₀) :
    HasSmoothFormDerivAt (fun t ↦ φ t • γ t) (dφ • γ t₀ + φ t₀ • w) t₀ := fun x v ↦
  hφ.fun_mul (hγ x v : HasDerivAt (fun t ↦ ((γ t).1 x v : ℝ)) ((w.1 x v : ℝ)) t₀)

theorem HasSmoothFormDerivAt.funSMulₗ {F : ℝ → C^∞⟮I, M; ℝ⟯}
    {γ : ℝ → SmoothForm I M ℝ k} {w : SmoothForm I M ℝ k}
    {dF : C^∞⟮I, M; ℝ⟯} {t₀ : ℝ} (hF : ∀ x, HasDerivAt (fun t ↦ F t x) (dF x) t₀)
    (hγ : HasSmoothFormDerivAt γ w t₀) :
    HasSmoothFormDerivAt (fun t ↦ SmoothForm.funSMulₗ (F t) (γ t))
      (SmoothForm.funSMulₗ dF (γ t₀) + SmoothForm.funSMulₗ (F t₀) w) t₀ := fun x v ↦ by
  simp_rw [funSMulₗ_apply]
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    funSMulₗ_apply, funSMulₗ_apply]
  exact (hF x).fun_mul (hγ x v : HasDerivAt (fun t ↦ ((γ t).1 x v : ℝ)) ((w.1 x v : ℝ)) t₀)

/-- Pointwise time-derivative characterization via Radon–Nikodym ratios against any positive
density `lam`. -/
theorem hasSmoothFormDerivAt_iff_smoothTopFormRatio [FiniteDimensional ℝ E] [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (γ : ℝ → SmoothForm I M ℝ k) (γ' : SmoothForm I M ℝ k) (t₀ : ℝ) :
    HasSmoothFormDerivAt γ γ' t₀ ↔
      ∀ x : M, HasDerivAt (fun t ↦ smoothTopFormRatio o (γ t) lam x)
        (smoothTopFormRatio o γ' lam x) t₀ := by
  refine ⟨fun h x ↦ ?_, fun h x v ↦ ?_⟩
  · have hcard : Module.finrank ℝ (TangentSpace I x) = k := by
      simpa [Fintype.card_fin] using o.card_eq.symm
    let b₀ := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hcard
    let b := b₀.adjustToOrientation (o.orientationAt x)
    have hvpos : 0 < lam.toSmoothForm.1 x b :=
      (isPositiveTopForm_iff o lam.toSmoothForm).mp lam.isPositive x b
        (b₀.orientation_adjustToOrientation _)
    have hv0 : lam.toSmoothForm.1 x b ≠ 0 := hvpos.ne'
    have hratio (α : SmoothForm I M ℝ k) :
        smoothTopFormRatio o α lam x = α.1 x b / lam.toSmoothForm.1 x b := by
      have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o α lam x) (b : Fin k → _)
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at ha
      exact eq_div_of_mul_eq hv0 ha
    simpa only [hratio] using (h x b).div_const (lam.toSmoothForm.1 x b)
  · have hmul (α : SmoothForm I M ℝ k) :
        smoothTopFormRatio o α lam x * lam.toSmoothForm.1 x v = α.1 x v := by
      have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o α lam x) v
      simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using ha
    simpa only [hmul] using (h x).mul_const (lam.toSmoothForm.1 x v)

end CurveDeriv

section DirectionalCalculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-! ### Intrinsic directional derivatives on $\mathrm{Dens}_+(M)$ and $\mathrm{Prob}(M)$ -/

/-- Intrinsic directional derivative predicate for `b : PositiveDensity o → SmoothForm I M ℝ k`
at `μ` in direction `a`: `w` is the time derivative at `0` of `t ↦ b (densRay o μ a t)`. -/
def HasDensDirDerivAt (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o)
    (a w : SmoothForm I M ℝ k) : Prop :=
  ∀ (x : M) (v : Fin k → TangentSpace I x),
    HasDerivAt (fun t ↦ (b (densRay o μ a t)).1 x v) (w.1 x v) 0

theorem hasDensDirDerivAt_def (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o)
    (a w : SmoothForm I M ℝ k) :
    HasDensDirDerivAt o b μ a w ↔
      ∀ (x : M) (v : Fin k → TangentSpace I x),
        HasDerivAt (fun t ↦ (b (densRay o μ a t)).1 x v) (w.1 x v) 0 := Iff.rfl

theorem HasDensDirDerivAt.unique {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w₁ w₂ : SmoothForm I M ℝ k}
    (h₁ : HasDensDirDerivAt o b μ a w₁) (h₂ : HasDensDirDerivAt o b μ a w₂) :
    w₁ = w₂ :=
  HasSmoothFormDerivAt.unique h₁ h₂

theorem hasDensDirDerivAt_iff_smoothTopFormRatio [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o)
    (a w : SmoothForm I M ℝ k) :
    HasDensDirDerivAt o b μ a w ↔
      ∀ x : M, HasDerivAt (fun t ↦ smoothTopFormRatio o (b (densRay o μ a t)) lam x)
        (smoothTopFormRatio o w lam x) 0 :=
  hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam (fun t ↦ b (densRay o μ a t)) w 0

/-- Directional derivative $Db.a|_{\mu}$ of `b : PositiveDensity o → SmoothForm I M ℝ k` at `μ` in
direction `a`, defaulting to `0` when not differentiable. -/
def densDirDeriv (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) : SmoothForm I M ℝ k :=
  smoothFormDeriv (fun t ↦ b (densRay o μ a t)) 0

theorem densDirDeriv_def (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    densDirDeriv o b μ a = smoothFormDeriv (fun t ↦ b (densRay o μ a t)) 0 := (rfl)

theorem HasDensDirDerivAt.densDirDeriv_eq {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o b μ a w) :
    densDirDeriv o b μ a = w :=
  HasSmoothFormDerivAt.smoothFormDeriv_eq h

theorem hasDensDirDerivAt_zero_dir (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    HasDensDirDerivAt o b μ 0 0 := fun x v ↦ by
  change HasDerivAt (fun t ↦ (b (densRay o μ 0 t)).1 x v) 0 0
  simpa only [densRay_zero_dir] using hasDerivAt_const (0 : ℝ) ((b μ).1 x v)

@[simp, grind =] theorem densDirDeriv_zero_right (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densDirDeriv o b μ 0 = 0 :=
  (hasDensDirDerivAt_zero_dir o b μ).densDirDeriv_eq

theorem hasDensDirDerivAt_const (o : TauCeti.Manifold.Orientation I M (Fin k))
    (c : SmoothForm I M ℝ k) (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    HasDensDirDerivAt o (fun _ ↦ c) μ a 0 := fun _ _ ↦
  hasDerivAt_const (0 : ℝ) _

theorem densDirDeriv_const (o : TauCeti.Manifold.Orientation I M (Fin k))
    (c : SmoothForm I M ℝ k) (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densDirDeriv o (fun _ ↦ c) μ a = 0 :=
  (hasDensDirDerivAt_const o c μ a).densDirDeriv_eq

theorem hasDensDirDerivAt_toSmoothForm [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    HasDensDirDerivAt o (fun ν ↦ ν.toSmoothForm) μ a a := fun x v ↦ by
  have hev : (fun t ↦ (densRay o μ a t).toSmoothForm.1 x v) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ μ.toSmoothForm.1 x v + t * a.1 x v :=
    (eventually_toSmoothForm_densRay o μ a).mono fun t ht ↦ by dsimp only; rw [ht]; rfl
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hev)
  have hd := (hasDerivAt_const (0 : ℝ) (μ.toSmoothForm.1 x v)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (a.1 x v))
  simpa only [id_eq, zero_add, one_mul] using hd

@[simp, grind =] theorem densDirDeriv_toSmoothForm [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    densDirDeriv o (fun ν ↦ ν.toSmoothForm) μ a = a :=
  (hasDensDirDerivAt_toSmoothForm o μ a).densDirDeriv_eq

theorem hasDerivAt_smoothTopFormRatio_densRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) (x : M) :
    HasDerivAt (fun t ↦ smoothTopFormRatio o (densRay o μ a t).toSmoothForm lam x)
      (smoothTopFormRatio o a lam x) 0 :=
  (hasDensDirDerivAt_iff_smoothTopFormRatio o lam _ μ a a).mp
    (hasDensDirDerivAt_toSmoothForm o μ a) x

theorem HasDensDirDerivAt.add {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b₁ b₂ : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w₁ w₂ : SmoothForm I M ℝ k}
    (h₁ : HasDensDirDerivAt o b₁ μ a w₁) (h₂ : HasDensDirDerivAt o b₂ μ a w₂) :
    HasDensDirDerivAt o (fun ν ↦ b₁ ν + b₂ ν) μ a (w₁ + w₂) :=
  HasSmoothFormDerivAt.add h₁ h₂

theorem HasDensDirDerivAt.neg {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o b μ a w) :
    HasDensDirDerivAt o (fun ν ↦ -b ν) μ a (-w) :=
  HasSmoothFormDerivAt.neg h

theorem HasDensDirDerivAt.sub {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b₁ b₂ : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w₁ w₂ : SmoothForm I M ℝ k}
    (h₁ : HasDensDirDerivAt o b₁ μ a w₁) (h₂ : HasDensDirDerivAt o b₂ μ a w₂) :
    HasDensDirDerivAt o (fun ν ↦ b₁ ν - b₂ ν) μ a (w₁ - w₂) :=
  HasSmoothFormDerivAt.sub h₁ h₂

theorem HasDensDirDerivAt.const_smul {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (r : ℝ) (h : HasDensDirDerivAt o b μ a w) :
    HasDensDirDerivAt o (fun ν ↦ r • b ν) μ a (r • w) :=
  HasSmoothFormDerivAt.const_smul r h

theorem HasDensDirDerivAt.smul_fn {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {φ : PositiveDensity o → ℝ} {b : PositiveDensity o → SmoothForm I M ℝ k}
    {μ : PositiveDensity o} {a w : SmoothForm I M ℝ k} {dφ : ℝ}
    (hφ : HasDerivAt (fun t ↦ φ (densRay o μ a t)) dφ 0)
    (hb : HasDensDirDerivAt o b μ a w) :
    HasDensDirDerivAt o (fun ν ↦ φ ν • b ν) μ a (dφ • b μ + φ μ • w) := by
  change HasSmoothFormDerivAt (fun t ↦ φ (densRay o μ a t) • b (densRay o μ a t)) _ 0
  simpa only [densRay_zero] using HasSmoothFormDerivAt.smul_fn hφ hb

theorem HasDensDirDerivAt.funSMulₗ {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : PositiveDensity o → C^∞⟮I, M; ℝ⟯} {b : PositiveDensity o → SmoothForm I M ℝ k}
    {μ : PositiveDensity o} {a w : SmoothForm I M ℝ k} {dF : C^∞⟮I, M; ℝ⟯}
    (hF : ∀ x, HasDerivAt (fun t ↦ F (densRay o μ a t) x) (dF x) 0)
    (hb : HasDensDirDerivAt o b μ a w) :
    HasDensDirDerivAt o (fun ν ↦ SmoothForm.funSMulₗ (F ν) (b ν)) μ a
      (SmoothForm.funSMulₗ dF (b μ) + SmoothForm.funSMulₗ (F μ) w) := by
  change HasSmoothFormDerivAt
    (fun t ↦ SmoothForm.funSMulₗ (F (densRay o μ a t)) (b (densRay o μ a t))) _ 0
  simpa only [densRay_zero] using HasSmoothFormDerivAt.funSMulₗ hF hb

/-- Intrinsic directional derivative predicate on $\mathrm{Prob}(M)$ at `μ` in direction `a`. -/
def HasProbDirDerivAt [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (w : SmoothForm I M ℝ k) : Prop :=
  ∀ (x : M) (v : Fin k → TangentSpace I x),
    HasDerivAt (fun t ↦ (b (probRay o μ a ha t)).1 x v) (w.1 x v) 0

theorem hasProbDirDerivAt_def [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (w : SmoothForm I M ℝ k) :
    HasProbDirDerivAt o b μ a ha w ↔
      ∀ (x : M) (v : Fin k → TangentSpace I x),
        HasDerivAt (fun t ↦ (b (probRay o μ a ha t)).1 x v) (w.1 x v) 0 := Iff.rfl

theorem HasProbDirDerivAt.unique [CompactSpace M] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : ProbabilityDensity o → SmoothForm I M ℝ k} {μ : ProbabilityDensity o}
    {a w₁ w₂ : SmoothForm I M ℝ k} {ha : IsProbTangent o a}
    (h₁ : HasProbDirDerivAt o b μ a ha w₁) (h₂ : HasProbDirDerivAt o b μ a ha w₂) :
    w₁ = w₂ :=
  HasSmoothFormDerivAt.unique h₁ h₂

theorem hasProbDirDerivAt_iff_smoothTopFormRatio [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (w : SmoothForm I M ℝ k) :
    HasProbDirDerivAt o b μ a ha w ↔
      ∀ x : M, HasDerivAt (fun t ↦ smoothTopFormRatio o (b (probRay o μ a ha t)) lam x)
        (smoothTopFormRatio o w lam x) 0 :=
  hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam (fun t ↦ b (probRay o μ a ha t)) w 0

/-- Directional derivative $Db.a|_{\mu}$ on $\mathrm{Prob}(M)$ at `μ` in direction `a`. -/
def probDirDeriv [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) : SmoothForm I M ℝ k :=
  smoothFormDeriv (fun t ↦ b (probRay o μ a ha t)) 0

theorem probDirDeriv_def [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    probDirDeriv o b μ a ha = smoothFormDeriv (fun t ↦ b (probRay o μ a ha t)) 0 := (rfl)

theorem HasProbDirDerivAt.probDirDeriv_eq [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : ProbabilityDensity o → SmoothForm I M ℝ k} {μ : ProbabilityDensity o}
    {a w : SmoothForm I M ℝ k} {ha : IsProbTangent o a}
    (h : HasProbDirDerivAt o b μ a ha w) :
    probDirDeriv o b μ a ha = w :=
  HasSmoothFormDerivAt.smoothFormDeriv_eq h

theorem hasProbDirDerivAt_comp_toPositiveDensity_iff [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (B : PositiveDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (w : SmoothForm I M ℝ k) :
    HasProbDirDerivAt o (fun ν : ProbabilityDensity o ↦ B ν.toPositiveDensity) μ a ha w ↔
      HasDensDirDerivAt o B μ.toPositiveDensity a w := by
  simp only [HasProbDirDerivAt, HasDensDirDerivAt, toPositiveDensity_probRay]

theorem HasDensDirDerivAt.hasProbDirDerivAt [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {B : PositiveDensity o → SmoothForm I M ℝ k} {μ : ProbabilityDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o B μ.toPositiveDensity a w)
    (ha : IsProbTangent o a) :
    HasProbDirDerivAt o (fun ν : ProbabilityDensity o ↦ B ν.toPositiveDensity) μ a ha w :=
  (hasProbDirDerivAt_comp_toPositiveDensity_iff o B μ a ha w).mpr h

theorem probDirDeriv_comp_toPositiveDensity [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (B : PositiveDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    probDirDeriv o (fun ν : ProbabilityDensity o ↦ B ν.toPositiveDensity) μ a ha =
      densDirDeriv o B μ.toPositiveDensity a := by
  simp only [probDirDeriv_def, densDirDeriv_def, toPositiveDensity_probRay]

theorem hasProbDirDerivAt_zero_dir [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o) :
    HasProbDirDerivAt o b μ 0 ((mem_probTangentSubmodule o 0).mp (probTangentSubmodule o).zero_mem)
      0 := fun x v ↦ by
  change HasDerivAt (fun t ↦ (b (probRay o μ 0 _ t)).1 x v) 0 0
  simpa only [probRay_zero_dir] using hasDerivAt_const (0 : ℝ) ((b μ).1 x v)

@[simp, grind =] theorem probDirDeriv_zero_right [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o) :
    probDirDeriv o b μ 0 ((mem_probTangentSubmodule o 0).mp (probTangentSubmodule o).zero_mem) =
      0 :=
  (hasProbDirDerivAt_zero_dir o b μ).probDirDeriv_eq

theorem hasProbDirDerivAt_const [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (c : SmoothForm I M ℝ k)
    (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    HasProbDirDerivAt o (fun _ ↦ c) μ a ha 0 :=
  (hasDensDirDerivAt_const o c μ.toPositiveDensity a).hasProbDirDerivAt ha

theorem probDirDeriv_const [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (c : SmoothForm I M ℝ k)
    (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    probDirDeriv o (fun _ ↦ c) μ a ha = 0 :=
  (hasProbDirDerivAt_const o c μ a ha).probDirDeriv_eq

theorem hasProbDirDerivAt_toSmoothForm [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    HasProbDirDerivAt o (fun ν ↦ ν.toSmoothForm) μ a ha a :=
  (hasDensDirDerivAt_toSmoothForm o μ.toPositiveDensity a).hasProbDirDerivAt ha

@[simp, grind =] theorem probDirDeriv_toSmoothForm [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    probDirDeriv o (fun ν ↦ ν.toSmoothForm) μ a ha = a :=
  (hasProbDirDerivAt_toSmoothForm o μ a ha).probDirDeriv_eq

theorem HasProbDirDerivAt.add [CompactSpace M] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b₁ b₂ : ProbabilityDensity o → SmoothForm I M ℝ k} {μ : ProbabilityDensity o}
    {a w₁ w₂ : SmoothForm I M ℝ k} {ha : IsProbTangent o a}
    (h₁ : HasProbDirDerivAt o b₁ μ a ha w₁) (h₂ : HasProbDirDerivAt o b₂ μ a ha w₂) :
    HasProbDirDerivAt o (fun ν ↦ b₁ ν + b₂ ν) μ a ha (w₁ + w₂) :=
  HasSmoothFormDerivAt.add h₁ h₂

theorem HasProbDirDerivAt.neg [CompactSpace M] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : ProbabilityDensity o → SmoothForm I M ℝ k} {μ : ProbabilityDensity o}
    {a w : SmoothForm I M ℝ k} {ha : IsProbTangent o a} (h : HasProbDirDerivAt o b μ a ha w) :
    HasProbDirDerivAt o (fun ν ↦ -b ν) μ a ha (-w) :=
  HasSmoothFormDerivAt.neg h

theorem HasProbDirDerivAt.sub [CompactSpace M] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b₁ b₂ : ProbabilityDensity o → SmoothForm I M ℝ k} {μ : ProbabilityDensity o}
    {a w₁ w₂ : SmoothForm I M ℝ k} {ha : IsProbTangent o a}
    (h₁ : HasProbDirDerivAt o b₁ μ a ha w₁) (h₂ : HasProbDirDerivAt o b₂ μ a ha w₂) :
    HasProbDirDerivAt o (fun ν ↦ b₁ ν - b₂ ν) μ a ha (w₁ - w₂) :=
  HasSmoothFormDerivAt.sub h₁ h₂

theorem HasProbDirDerivAt.const_smul [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : ProbabilityDensity o → SmoothForm I M ℝ k} {μ : ProbabilityDensity o}
    {a w : SmoothForm I M ℝ k} {ha : IsProbTangent o a} (r : ℝ)
    (h : HasProbDirDerivAt o b μ a ha w) :
    HasProbDirDerivAt o (fun ν ↦ r • b ν) μ a ha (r • w) :=
  HasSmoothFormDerivAt.const_smul r h

theorem HasProbDirDerivAt.smul_fn [CompactSpace M] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {φ : ProbabilityDensity o → ℝ} {b : ProbabilityDensity o → SmoothForm I M ℝ k}
    {μ : ProbabilityDensity o} {a w : SmoothForm I M ℝ k} {ha : IsProbTangent o a} {dφ : ℝ}
    (hφ : HasDerivAt (fun t ↦ φ (probRay o μ a ha t)) dφ 0)
    (hb : HasProbDirDerivAt o b μ a ha w) :
    HasProbDirDerivAt o (fun ν ↦ φ ν • b ν) μ a ha (dφ • b μ + φ μ • w) := by
  change HasSmoothFormDerivAt (fun t ↦ φ (probRay o μ a ha t) • b (probRay o μ a ha t)) _ 0
  simpa only [probRay_zero] using HasSmoothFormDerivAt.smul_fn hφ hb

theorem HasProbDirDerivAt.funSMulₗ [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : ProbabilityDensity o → C^∞⟮I, M; ℝ⟯}
    {b : ProbabilityDensity o → SmoothForm I M ℝ k}
    {μ : ProbabilityDensity o} {a w : SmoothForm I M ℝ k} {ha : IsProbTangent o a}
    {dF : C^∞⟮I, M; ℝ⟯} (hF : ∀ x, HasDerivAt (fun t ↦ F (probRay o μ a ha t) x) (dF x) 0)
    (hb : HasProbDirDerivAt o b μ a ha w) :
    HasProbDirDerivAt o (fun ν ↦ SmoothForm.funSMulₗ (F ν) (b ν)) μ a ha
      (SmoothForm.funSMulₗ dF (b μ) + SmoothForm.funSMulₗ (F μ) w) := by
  change HasSmoothFormDerivAt
    (fun t ↦ SmoothForm.funSMulₗ (F (probRay o μ a ha t)) (b (probRay o μ a ha t))) _ 0
  simpa only [probRay_zero] using HasSmoothFormDerivAt.funSMulₗ hF hb

end DirectionalCalculus

section SmoothPlotsAndVecFields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-! ### Smooth plots, smooth vector fields, and Lie brackets -/

private lemma exists_isOpen_contDiffOn {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E' → F'} {x₀ : E'}
    (hf : ContDiffAt ℝ ∞ f x₀) (n : ℕ) :
    ∃ U : Set E', U ∈ 𝓝 x₀ ∧ IsOpen U ∧ ContDiffOn ℝ n f U := by
  obtain ⟨V, hV_nhds, hV_cd⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := _root_.mem_nhds_iff.mp hV_nhds
  exact ⟨U, hU_open.mem_nhds hU_mem, hU_open, hV_cd.mono hU_sub⟩

/-- Symmetry of mixed second directional derivatives at `(0, 0)` for a smooth scalar function on
`ℝ × ℝ`. -/
theorem mixed_partial_eq_of_contDiffAt {G : ℝ × ℝ → ℝ} (hG : ContDiffAt ℝ ∞ G (0, 0))
    {g₁ g₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hg₁ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ G (s, t)) (g₁ t) 0)
    (hg₂ : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ G (s, t)) (g₂ s) 0)
    (hc₁ : HasDerivAt g₁ c₁ 0) (hc₂ : HasDerivAt g₂ c₂ 0) :
    c₁ = c₂ := by
  have hsymm := (hG.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
  obtain ⟨U, hU_nhds, hU_open, hU_cd⟩ := exists_isOpen_contDiffOn hG 2
  have hdiffU : DifferentiableOn ℝ G U := hU_cd.differentiableOn (by simp)
  have hG1 : ∀ᶠ t in 𝓝 (0 : ℝ), g₁ t = fderiv ℝ G (0, t) (1, 0) := by
    have ht0 : ∀ᶠ t in 𝓝 (0 : ℝ), ((0 : ℝ), t) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hU_nhds
    filter_upwards [hg₁, ht0] with t hgt hmem
    have hfd : HasFDerivAt G (fderiv ℝ G (0, t)) (0, t) :=
      (hdiffU _ hmem).differentiableAt (hU_open.mem_nhds hmem) |>.hasFDerivAt
    have hline : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const t (0 : ℝ))
    have hcomp : HasDerivAt (G ∘ fun s : ℝ ↦ (s, t)) (fderiv ℝ G (0, t) (1, 0)) 0 := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
        (HasFDerivAt.comp (0 : ℝ) hfd hline).hasDerivAt
    exact hgt.unique hcomp
  have hG2 : ∀ᶠ s in 𝓝 (0 : ℝ), g₂ s = fderiv ℝ G (s, 0) (0, 1) := by
    have hs0 : ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : ℝ)) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hU_nhds
    filter_upwards [hg₂, hs0] with s hgs hmem
    have hfd : HasFDerivAt G (fderiv ℝ G (s, 0)) (s, 0) :=
      (hdiffU _ hmem).differentiableAt (hU_open.mem_nhds hmem) |>.hasFDerivAt
    have hline : HasFDerivAt (fun t : ℝ ↦ (s, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
    have hcomp : HasDerivAt (G ∘ fun t : ℝ ↦ (s, t)) (fderiv ℝ G (s, 0) (0, 1)) 0 := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
        (HasFDerivAt.comp (0 : ℝ) hfd hline).hasDerivAt
    exact hgs.unique hcomp
  have hfd_cd : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ G) (0, 0) :=
    (hU_cd.fderiv_of_isOpen hU_open (by norm_num)).contDiffAt hU_nhds
  have hd_fd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, 0)) (0, 0) :=
    (hfd_cd.differentiableAt (by simp)).hasFDerivAt
  have hd1 : HasDerivAt
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)) ∘ fderiv ℝ G ∘ fun t : ℝ ↦ ((0 : ℝ), t))
      (fderiv ℝ (fderiv ℝ G) (0, 0) (0, 1) (1, 0)) 0 := by
    have hline : HasFDerivAt (fun t : ℝ ↦ ((0 : ℝ), t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
    have h1 := hd_fd.comp_hasDerivAt (0 : ℝ) hline.hasDerivAt
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hd2 : HasDerivAt
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)) ∘ fderiv ℝ G ∘ fun s : ℝ ↦ (s, (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ G) (0, 0) (1, 0) (0, 1)) 0 := by
    let line₁ : ℝ → ℝ × ℝ := fun s ↦ (s, (0 : ℝ))
    have hd_fd' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, 0)) (line₁ 0) := hd_fd
    have hline : HasFDerivAt line₁ (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
    have h1 := hd_fd'.comp_hasDerivAt (0 : ℝ) hline.hasDerivAt
    simpa [line₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hc1' : HasDerivAt (fun t ↦ fderiv ℝ G (0, t) (1, 0)) c₁ 0 :=
    hc₁.congr_of_eventuallyEq (EventuallyEq.symm hG1)
  have hc2' : HasDerivAt (fun s ↦ fderiv ℝ G (s, 0) (0, 1)) c₂ 0 :=
    hc₂.congr_of_eventuallyEq (EventuallyEq.symm hG2)
  rw [hc1'.unique hd1, hc2'.unique hd2, hsymm.eq (1, 0) (0, 1)]

/-- A `P`-parameter family `F : P → SmoothForm I M ℝ k` on a normed space `P` is smooth near
`p₀ : P` if, for every finite order `n : ℕ`, relative to some positive density `lam`, its
Radon–Nikodym ratio agrees with a `C^n` function on an open neighborhood of
`{p₀} ×ˢ Set.univ`. -/
def IsSmoothFormFamilyAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (F : P → SmoothForm I M ℝ k) (p₀ : P) : Prop :=
  ∀ n : ℕ, ∃ (lam : PositiveDensity o) (Ω : Set (P × M)) (G : P × M → ℝ),
    IsOpen Ω ∧ ({p₀} ×ˢ (Set.univ : Set M)) ⊆ Ω ∧
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G Ω ∧
    ∀ p x, (p, x) ∈ Ω → smoothTopFormRatio o (F p) lam x = G (p, x)

theorem isSmoothFormFamilyAt_def {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (F : P → SmoothForm I M ℝ k) (p₀ : P) :
    IsSmoothFormFamilyAt o F p₀ ↔
      ∀ n : ℕ, ∃ (lam : PositiveDensity o) (Ω : Set (P × M)) (G : P × M → ℝ),
        IsOpen Ω ∧ ({p₀} ×ˢ (Set.univ : Set M)) ⊆ Ω ∧
        ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G Ω ∧
        ∀ p x, (p, x) ∈ Ω → smoothTopFormRatio o (F p) lam x = G (p, x) := Iff.rfl

/-- Reference-density independence of `IsSmoothFormFamilyAt`. -/
theorem isSmoothFormFamilyAt_of_lam {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : P → SmoothForm I M ℝ k} {p₀ : P} (hF : IsSmoothFormFamilyAt o F p₀)
    (lam' : PositiveDensity o) (n : ℕ) :
    ∃ (Ω : Set (P × M)) (G : P × M → ℝ),
      IsOpen Ω ∧ ({p₀} ×ˢ (Set.univ : Set M)) ⊆ Ω ∧
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G Ω ∧
      ∀ p x, (p, x) ∈ Ω → smoothTopFormRatio o (F p) lam' x = G (p, x) := by
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, heq⟩ := hF n
  let r : C^∞⟮I, M; ℝ⟯ := smoothTopFormRatio o lam.toSmoothForm lam'
  refine ⟨Ω, fun qx ↦ G qx * r qx.2, hΩ, hsub,
    hG.mul ((r.contMDiff.of_le (by simp)).comp contMDiff_snd).contMDiffOn, fun p x hmem ↦ ?_⟩
  have hmul := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x)
    (smoothTopFormRatio_mul_ratio o (F p) lam lam')
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply] at hmul
  rw [← hmul, heq p x hmem]

private lemma pair_formFamily_witness {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F₁ F₂ : P → SmoothForm I M ℝ k} {p₀ : P}
    (h₁ : IsSmoothFormFamilyAt o F₁ p₀) (h₂ : IsSmoothFormFamilyAt o F₂ p₀) (n : ℕ) :
    ∃ (lam : PositiveDensity o) (Ω : Set (P × M)) (G₁ G₂ : P × M → ℝ),
      IsOpen Ω ∧ ({p₀} ×ˢ (Set.univ : Set M)) ⊆ Ω ∧
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₁ Ω ∧
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₂ Ω ∧
      (∀ p x, (p, x) ∈ Ω → smoothTopFormRatio o (F₁ p) lam x = G₁ (p, x)) ∧
      (∀ p x, (p, x) ∈ Ω → smoothTopFormRatio o (F₂ p) lam x = G₂ (p, x)) := by
  obtain ⟨lam, Ω₁, G₁, hΩ₁, hsub₁, hG₁, heq₁⟩ := h₁ n
  obtain ⟨Ω₂, G₂, hΩ₂, hsub₂, hG₂, heq₂⟩ := isSmoothFormFamilyAt_of_lam h₂ lam n
  refine ⟨lam, Ω₁ ∩ Ω₂, G₁, G₂, hΩ₁.inter hΩ₂, Set.subset_inter hsub₁ hsub₂,
    hG₁.mono Set.inter_subset_left, hG₂.mono Set.inter_subset_right,
    fun p x hmem ↦ heq₁ p x hmem.1, fun p x hmem ↦ heq₂ p x hmem.2⟩

theorem isSmoothFormFamilyAt_const {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) (c : SmoothForm I M ℝ k) (p₀ : P) :
    IsSmoothFormFamilyAt o (fun _ : P ↦ c) p₀ := fun _ ↦
  ⟨lam, Set.univ, fun qx ↦ smoothTopFormRatio o c lam qx.2, isOpen_univ,
    Set.subset_univ _,
    (((smoothTopFormRatio o c lam).contMDiff.of_le (by simp)).comp contMDiff_snd).contMDiffOn,
    fun _ _ _ ↦ rfl⟩

theorem IsSmoothFormFamilyAt.precomp {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : P → SmoothForm I M ℝ k} {f : Q → P} {q₀ : Q}
    (hF : IsSmoothFormFamilyAt o F (f q₀)) (hf : ContDiffAt ℝ ∞ f q₀) :
    IsSmoothFormFamilyAt o (fun q ↦ F (f q)) q₀ := by
  intro n
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, heq⟩ := hF n
  obtain ⟨V, hV_nhds, hV_open, hV_cd⟩ := exists_isOpen_contDiffOn hf n
  let Φ : Q × M → P × M := fun qx ↦ (f qx.1, qx.2)
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Q).prod I) (𝓘(ℝ, P).prod I) n Φ (V ×ˢ Set.univ) :=
    (hV_cd.contMDiffOn.comp contMDiffOn_fst
      (fun (_ : Q × M) (h : _ ∈ V ×ˢ (Set.univ : Set M)) ↦ h.1)).prodMk contMDiffOn_snd
  refine ⟨lam, (V ×ˢ Set.univ) ∩ Φ ⁻¹' Ω, G ∘ Φ,
    hΦ_cd.continuousOn.isOpen_inter_preimage (hV_open.prod isOpen_univ) hΩ, ?_,
    hG.comp (hΦ_cd.mono Set.inter_subset_left) (fun _ h ↦ h.2),
    fun q x hmem ↦ heq (f q) x hmem.2⟩
  rintro qx ⟨hq, _⟩; obtain ⟨q, x⟩ := qx
  rw [Set.mem_singleton_iff] at hq; subst hq
  exact ⟨⟨mem_of_mem_nhds hV_nhds, trivial⟩, hsub ⟨Set.mem_singleton _, trivial⟩⟩

theorem IsSmoothFormFamilyAt.add {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F₁ F₂ : P → SmoothForm I M ℝ k} {p₀ : P}
    (h₁ : IsSmoothFormFamilyAt o F₁ p₀) (h₂ : IsSmoothFormFamilyAt o F₂ p₀) :
    IsSmoothFormFamilyAt o (fun p ↦ F₁ p + F₂ p) p₀ := by
  intro n
  obtain ⟨lam, Ω, G₁, G₂, hΩ, hsub, hG₁, hG₂, heq₁, heq₂⟩ := pair_formFamily_witness h₁ h₂ n
  refine ⟨lam, Ω, fun qx ↦ G₁ qx + G₂ qx, hΩ, hsub, hG₁.add hG₂, fun p x hmem ↦ ?_⟩
  simp only [smoothTopFormRatio_add, ContMDiffMap.coe_add, Pi.add_apply, heq₁ p x hmem,
    heq₂ p x hmem]

theorem IsSmoothFormFamilyAt.const_smul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : P → SmoothForm I M ℝ k} {p₀ : P} (r : ℝ) (hF : IsSmoothFormFamilyAt o F p₀) :
    IsSmoothFormFamilyAt o (fun p ↦ r • F p) p₀ := by
  intro n
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, heq⟩ := hF n
  refine ⟨lam, Ω, fun qx ↦ r * G qx, hΩ, hsub, contMDiffOn_const.mul hG, fun p x hmem ↦ ?_⟩
  simp only [smoothTopFormRatio_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    heq p x hmem]

theorem IsSmoothFormFamilyAt.neg {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : P → SmoothForm I M ℝ k} {p₀ : P} (hF : IsSmoothFormFamilyAt o F p₀) :
    IsSmoothFormFamilyAt o (fun p ↦ -F p) p₀ := by
  have h1 := hF.const_smul (-1 : ℝ)
  have hfun : (fun p ↦ (-1 : ℝ) • F p) = (fun p ↦ -F p) := funext fun p ↦ neg_one_smul ℝ (F p)
  rwa [hfun] at h1

theorem IsSmoothFormFamilyAt.sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F₁ F₂ : P → SmoothForm I M ℝ k} {p₀ : P}
    (h₁ : IsSmoothFormFamilyAt o F₁ p₀) (h₂ : IsSmoothFormFamilyAt o F₂ p₀) :
    IsSmoothFormFamilyAt o (fun p ↦ F₁ p - F₂ p) p₀ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsSmoothFormFamilyAt.funSMulₗ_ratio {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : P → SmoothForm I M ℝ k} {μ : P → PositiveDensity o} {p₀ : P}
    (hF : IsSmoothFormFamilyAt o F p₀)
    (hμ : IsSmoothFormFamilyAt o (fun p ↦ (μ p).toSmoothForm) p₀) :
    IsSmoothFormFamilyAt o
      (fun p ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (F p) (μ p)) (F p)) p₀ := by
  intro n
  obtain ⟨lam, Ω, G₁, G₂, hΩ, hsub, hG₁, hG₂, heq₁, heq₂⟩ := pair_formFamily_witness hF hμ n
  have hne : ∀ qx ∈ Ω, G₂ qx ≠ 0 := by
    rintro ⟨p, x⟩ hmem; rw [← heq₂ p x hmem]; exact (smoothTopFormRatio_pos o (μ p) lam x).ne'
  refine ⟨lam, Ω, fun qx ↦ G₁ qx * (G₂ qx)⁻¹ * G₁ qx, hΩ, hsub,
    (hG₁.mul (hG₂.inv₀ hne)).mul hG₁, fun p x hmem ↦ ?_⟩
  rw [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply,
    smoothTopFormRatio_eq_div o (F p) (μ p) lam x, div_eq_mul_inv, heq₁ p x hmem, heq₂ p x hmem]

theorem IsSmoothFormFamilyAt.contDiffAt_eval {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : P → SmoothForm I M ℝ k} {p₀ : P} (hF : IsSmoothFormFamilyAt o F p₀)
    (x : M) (v : Fin k → TangentSpace I x) :
    ContDiffAt ℝ ∞ (fun p ↦ (F p).1 x v) p₀ := by
  rw [contDiffAt_infty]; intro n
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, heq⟩ := hF n
  have hp₀ : (p₀, x) ∈ Ω := hsub ⟨Set.mem_singleton p₀, trivial⟩
  have hslice : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ) n (fun p ↦ G (p, x)) p₀ :=
    (hG.contMDiffAt (hΩ.mem_nhds hp₀)).comp p₀
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
  have hev : (fun p ↦ (F p).1 x v) =ᶠ[𝓝 p₀] fun p ↦ G (p, x) * lam.toSmoothForm.1 x v := by
    have hnhds : ∀ᶠ p in 𝓝 p₀, (p, x) ∈ Ω :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hΩ.mem_nhds hp₀)
    filter_upwards [hnhds] with p hmem
    have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (F p) lam x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, heq p x hmem] at ha
    exact ha.symm
  exact (hslice.contDiffAt.mul contDiffAt_const).congr_of_eventuallyEq hev

theorem isSmoothFormFamilyAt_densPlane [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a b : SmoothForm I M ℝ k) :
    IsSmoothFormFamilyAt o (fun p : ℝ × ℝ ↦ (densPlane o μ a b p.1 p.2).toSmoothForm) (0, 0) := by
  intro n
  obtain ⟨U, hU_eq, hU_open, hU_nhds⟩ :=
    _root_.eventually_nhds_iff.mp (eventually_toSmoothForm_densPlane o μ a b)
  let fa : C^∞⟮I, M; ℝ⟯ := smoothTopFormRatio o a μ
  let fb : C^∞⟮I, M; ℝ⟯ := smoothTopFormRatio o b μ
  refine ⟨μ, U ×ˢ Set.univ, fun qx ↦ 1 + qx.1.1 * fa qx.2 + qx.1.2 * fb qx.2,
    hU_open.prod isOpen_univ, ?_, ?_, fun p x hmem ↦ ?_⟩
  · rintro ⟨p, x⟩ ⟨hp, _⟩
    rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨hU_nhds, trivial⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) n (fun qx : (ℝ × ℝ) × M ↦ qx.1.1) :=
      contDiff_fst.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) n (fun qx : (ℝ × ℝ) × M ↦ qx.1.2) :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.add (h1.mul ((fa.contMDiff.of_le (by simp)).comp contMDiff_snd))).add
      (h2.mul ((fb.contMDiff.of_le (by simp)).comp contMDiff_snd))).contMDiffOn
  · change (smoothTopFormRatio o (densPlane o μ a b p.1 p.2).toSmoothForm μ) x = _
    rw [hU_eq p hmem.1, smoothTopFormRatio_add, smoothTopFormRatio_add,
      smoothTopFormRatio_self, smoothTopFormRatio_smul, smoothTopFormRatio_smul]
    simp [fa, fb]

theorem isSmoothFormFamilyAt_densRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    IsSmoothFormFamilyAt o (fun t : ℝ ↦ (densRay o μ a t).toSmoothForm) 0 := by
  have hp := (isSmoothFormFamilyAt_densPlane o μ a 0).precomp (f := fun t : ℝ ↦ (t, (0 : ℝ)))
    ((contDiffAt_id (x := (0 : ℝ))).prodMk contDiffAt_const)
  simpa only [densPlane_zero_right] using hp

/-- A `P`-parameter family `μ : P → PositiveDensity o` is smooth near `p₀` if
`p ↦ (μ p).toSmoothForm` is a smooth family of top forms near `p₀`. -/
def IsSmoothDensFamilyAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : P → PositiveDensity o) (p₀ : P) : Prop :=
  IsSmoothFormFamilyAt o (fun p ↦ (μ p).toSmoothForm) p₀

theorem isSmoothDensFamilyAt_def {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (μ : P → PositiveDensity o) (p₀ : P) :
    IsSmoothDensFamilyAt o μ p₀ ↔ IsSmoothFormFamilyAt o (fun p ↦ (μ p).toSmoothForm) p₀ := Iff.rfl

/-- Smooth vector field predicate on $\mathrm{Dens}_+(M)$: `b` sends smooth families of positive
densities to smooth families of top forms, has `ℝ`-linear directional derivatives, and obeys the
chain rule along 1-parameter smooth density curves. -/
structure IsSmoothDensVecField [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : PositiveDensity o → SmoothForm I M ℝ k) : Prop where
  smooth_comp : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (μ : P → PositiveDensity o) (p₀ : P),
    IsSmoothDensFamilyAt o μ p₀ → IsSmoothFormFamilyAt o (fun p ↦ b (μ p)) p₀
  deriv_linear : ∀ (μ : PositiveDensity o),
    (∀ a₁ a₂, densDirDeriv o b μ (a₁ + a₂) = densDirDeriv o b μ a₁ + densDirDeriv o b μ a₂) ∧
    (∀ (r : ℝ) a, densDirDeriv o b μ (r • a) = r • densDirDeriv o b μ a)
  chain_rule : ∀ (μ : ℝ → PositiveDensity o) (v : SmoothForm I M ℝ k) (t₀ : ℝ),
    IsSmoothDensFamilyAt o μ t₀ →
    HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) v t₀ →
    HasSmoothFormDerivAt (fun t ↦ b (μ t)) (densDirDeriv o b (μ t₀) v) t₀

theorem IsSmoothDensVecField.hasDensDirDerivAt [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} (hb : IsSmoothDensVecField o b)
    (μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    HasDensDirDerivAt o b μ a (densDirDeriv o b μ a) := by
  change HasSmoothFormDerivAt (fun t ↦ b (densRay o μ a t)) (densDirDeriv o b μ a) 0
  simpa only [densRay_zero] using
    hb.chain_rule (densRay o μ a) a 0 (isSmoothFormFamilyAt_densRay o μ a)
      (hasDensDirDerivAt_toSmoothForm o μ a)

theorem IsSmoothDensVecField.densDirDeriv_add_right [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} (hb : IsSmoothDensVecField o b)
    (μ : PositiveDensity o) (a₁ a₂ : SmoothForm I M ℝ k) :
    densDirDeriv o b μ (a₁ + a₂) = densDirDeriv o b μ a₁ + densDirDeriv o b μ a₂ :=
  (hb.deriv_linear μ).1 a₁ a₂

theorem IsSmoothDensVecField.densDirDeriv_smul_right [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} (hb : IsSmoothDensVecField o b)
    (μ : PositiveDensity o) (r : ℝ) (a : SmoothForm I M ℝ k) :
    densDirDeriv o b μ (r • a) = r • densDirDeriv o b μ a :=
  (hb.deriv_linear μ).2 r a

/-- Lie bracket $[a, b]_\mu = Db.a|_\mu - Da.b|_\mu$ of vector fields on $\mathrm{Dens}_+(M)$. -/
def densLieBracket (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    SmoothForm I M ℝ k :=
  densDirDeriv o b μ (a μ) - densDirDeriv o a μ (b μ)

theorem densLieBracket_def (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densLieBracket o a b μ = densDirDeriv o b μ (a μ) - densDirDeriv o a μ (b μ) := (rfl)

@[simp, grind =] theorem densLieBracket_self (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densLieBracket o a a μ = 0 := sub_self _

theorem densLieBracket_swap (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : PositiveDensity o → SmoothForm I M ℝ k) (μ : PositiveDensity o) :
    densLieBracket o b a μ = -densLieBracket o a b μ := (neg_sub _ _).symm

/-- Smooth tangent vector field predicate on $\mathrm{Prob}(M)$: values lie in
$T_\mu\mathrm{Prob}(M)$ and the normalization $\nu \mapsto b(\nu / \int_M \nu)$ is smooth on
$\mathrm{Dens}_+(M)$. -/
structure IsSmoothProbVecField [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) : Prop where
  isProbTangent : ∀ μ : ProbabilityDensity o, IsProbTangent o (b μ)
  smooth_normalize : IsSmoothDensVecField o (fun ν : PositiveDensity o ↦ b ν.normalize)

/-- Lie bracket $[a, b]_\mu = Db.a|_\mu - Da.b|_\mu$ of tangent vector fields on
$\mathrm{Prob}(M)$. -/
def probLieBracket [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (hb : ∀ μ, IsProbTangent o (b μ))
    (μ : ProbabilityDensity o) : SmoothForm I M ℝ k :=
  probDirDeriv o b μ (a μ) (ha μ) - probDirDeriv o a μ (b μ) (hb μ)

theorem probLieBracket_def [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (hb : ∀ μ, IsProbTangent o (b μ))
    (μ : ProbabilityDensity o) : probLieBracket o a b ha hb μ =
      probDirDeriv o b μ (a μ) (ha μ) - probDirDeriv o a μ (b μ) (hb μ) := (rfl)

@[simp, grind =] theorem probLieBracket_self [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a : ProbabilityDensity o → SmoothForm I M ℝ k) (ha : ∀ μ, IsProbTangent o (a μ))
    (μ : ProbabilityDensity o) : probLieBracket o a a ha ha μ = 0 := sub_self _

theorem probLieBracket_swap [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a b : ProbabilityDensity o → SmoothForm I M ℝ k)
    (ha : ∀ μ, IsProbTangent o (a μ)) (hb : ∀ μ, IsProbTangent o (b μ))
    (μ : ProbabilityDensity o) :
    probLieBracket o b a hb ha μ = -probLieBracket o a b ha hb μ := (neg_sub _ _).symm

end SmoothPlotsAndVecFields

end Papers.arxiv_2508_00371
