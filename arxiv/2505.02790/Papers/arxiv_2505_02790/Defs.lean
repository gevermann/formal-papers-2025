module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.NormalExtremal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.Regularity

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions and Carriers for Sub-Riemannian Small-Ball Diameters

This module sets up the canonical manifold, sub-Riemannian, Carnot–Carathéodory, and Hamiltonian
carriers for `arXiv:2505.02790` inside `namespace Papers.arxiv_2505_02790`:

1. `C^{1,1}` regularity predicates in charts (`IsC11On`, `IsC11FunOn`, `IsC11VectorFieldOn`)
   and `C^{1,1}` sub-Riemannian manifolds `(M, Δ, g)` (`IsC11SubRiemannian`, `subRiemNorm`,
   `subRiemENorm`, `IsHorizontalOn`, `IsHorizontal`).
2. Absolutely continuous curves on compact intervals `[a, b]` (`IsAbsContCurveOn`), `C^{1,1}`
   admissible curves, extended `ℝ≥0∞` sub-Riemannian lengths, Carnot–Carathéodory distances,
   balls, and diameters (`c11Length`, `c11EDist`, `c11Ball`, `c11Diam`, `WithC11CC`).
3. `C^0` Carnot–Carathéodory structures (`IsC0CarnotCaratheodory`, `c0Dist`), `C^0` admissible
   curves, the invariant pointwise minimal-norm control selector `minNormControlAt` /
   `c0MinControl`, extended lengths, distances, balls, and diameters (`c0Length`, `c0EDist`,
   `c0Ball`, `c0Diam`).
4. Sub-Riemannian Hamiltonian `srHamiltonian` on `TauCeti.CotangentBundle I M` and canonical
   coordinate normal extremals `IsNormalExtremalOn`.
5. Non-degenerate intended-domain non-vacuity check on `ℝ × ℝ`.

## Main declarations

- `Papers.arxiv_2505_02790.IsC11On`, `Papers.arxiv_2505_02790.IsC11FunOn`,
  `Papers.arxiv_2505_02790.IsC11VectorFieldOn`,
  `Papers.arxiv_2505_02790.IsC11SubRiemannian`.
- `Papers.arxiv_2505_02790.subRiemNorm`, `Papers.arxiv_2505_02790.subRiemENorm`,
  `Papers.arxiv_2505_02790.IsAbsContCurveOn`,
  `Papers.arxiv_2505_02790.IsC11AdmissibleCurveOn`,
  `Papers.arxiv_2505_02790.c11Length`, `Papers.arxiv_2505_02790.c11EDist`,
  `Papers.arxiv_2505_02790.c11Ball`, `Papers.arxiv_2505_02790.c11Diam`.
- `Papers.arxiv_2505_02790.IsC0CarnotCaratheodory`, `Papers.arxiv_2505_02790.c0Dist`,
  `Papers.arxiv_2505_02790.IsC0AdmissibleCurveOn`,
  `Papers.arxiv_2505_02790.minNormControlAt`, `Papers.arxiv_2505_02790.c0MinControl`,
  `Papers.arxiv_2505_02790.c0Length`, `Papers.arxiv_2505_02790.c0EDist`,
  `Papers.arxiv_2505_02790.c0Ball`, `Papers.arxiv_2505_02790.c0Diam`.
- `Papers.arxiv_2505_02790.srHamiltonian`, `Papers.arxiv_2505_02790.IsNormalExtremalOn`,
  `Papers.arxiv_2505_02790.IsNormalExtremalTrajectoryOn`.

## Source correspondence

- `QUINQUIES.tex:129-156`
- `QUINQUIES.tex:182-208` (, , `c0Length`, `c0EDist`)
- `QUINQUIES.tex:252-261`

## Formalization Notes

None in this module (see `README.md#formalization-notes` for `Theorem \ref{norm ext}`).
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Euclidean and Manifold `C^{1,1}` Regularity -/

section C11Regularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `f : E → F` is `C^{1,1}` on a set `s ⊆ E` if it is `C¹` on `s` and its Fréchet
derivative `fderiv ℝ f` is locally Lipschitz on `s`. -/
def IsC11On (f : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ 1 f s ∧ LocallyLipschitzOn s (fderiv ℝ f)

/-- Definitional unfolding of `IsC11On`. -/
theorem isC11On_def (f : E → F) (s : Set E) :
    IsC11On f s = (ContDiffOn ℝ 1 f s ∧ LocallyLipschitzOn s (fderiv ℝ f)) := by rfl

/-- Simplification characterization of `IsC11On`. -/
@[simp, grind =]
theorem isC11On_iff {f : E → F} {s : Set E} :
    IsC11On f s ↔ ContDiffOn ℝ 1 f s ∧ LocallyLipschitzOn s (fderiv ℝ f) := by rfl

/-- `IsC11On` is monotone with respect to subsets. -/
theorem IsC11On.mono {f : E → F} {s t : Set E} (hf : IsC11On f t) (hst : s ⊆ t) :
    IsC11On f s :=
  ⟨hf.1.mono hst, hf.2.mono hst⟩

/-- Every `C²` function on an open set `s ⊆ E` is `C^{1,1}` on `s`. -/
theorem isC11On_of_contDiffOn_two {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) : IsC11On f s := by
  refine ⟨hf.of_le (by norm_num), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
  have hf_all : ContDiffOn ℝ (1 : ℕ∞ω) (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hs (m := (1 : ℕ∞ω)) (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (ball x r) := hf_all.mono hball
  obtain ⟨K, t, ht, hlip⟩ := (hf1.locallyLipschitzOn (convex_ball x r))
    (Metric.mem_ball_self hr)
  have ht_nhds : t ∈ 𝓝 x := by
    rwa [← nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)]
  exact ⟨K, t, nhdsWithin_le_nhds ht_nhds, hlip⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Coordinate pullback of a vector field `X` into `E` along a chart `e : OpenPartialHomeomorph M H`
extended by `I`. -/
def chartPullbackVF (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)
    (X : (p : M) → TangentSpace I p) (z : E) : E :=
  mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z) (X ((e.extend I).symm z))

/-- Definitional formula for `chartPullbackVF`. -/
theorem chartPullbackVF_def (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)
    (X : (p : M) → TangentSpace I p) (z : E) :
    chartPullbackVF I e X z =
      mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z) (X ((e.extend I).symm z)) := by rfl

/-- Evaluation formula for `chartPullbackVF`. -/
@[simp, grind =]
theorem chartPullbackVF_apply (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)
    (X : (p : M) → TangentSpace I p) (z : E) :
    chartPullbackVF I e X z =
      mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z) (X ((e.extend I).symm z)) := by rfl

/-- On a normed space `E` with the trivial model `𝓘(ℝ, E)` and identity chart `refl E`,
`chartPullbackVF` reduces to `X`. -/
@[grind =]
theorem chartPullbackVF_refl (X : (p : E) → TangentSpace 𝓘(ℝ, E) p) (z : E) :
    chartPullbackVF 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E) X z = X z := by
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id z) (X z) = X z
  rw [mfderiv_id]
  rfl

/-- A real-valued function `f : M → ℝ` is `C^{1,1}` on `U ⊆ M` if it is `C¹` on `U` and its
chart coordinate representations have locally Lipschitz Fréchet derivatives on chart domains. -/
def IsC11FunOn (I : ModelWithCorners ℝ E H) (f : M → ℝ) (U : Set M) : Prop :=
  ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U ∧
    ∀ e ∈ atlas H M,
      LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U)
        (fderiv ℝ (f ∘ (e.extend I).symm))

/-- Definitional unfolding of `IsC11FunOn`. -/
theorem isC11FunOn_def (I : ModelWithCorners ℝ E H) (f : M → ℝ) (U : Set M) :
    IsC11FunOn I f U = (ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U ∧
      ∀ e ∈ atlas H M, LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U)
        (fderiv ℝ (f ∘ (e.extend I).symm))) := by rfl

/-- Simplification characterization of `IsC11FunOn`. -/
@[simp, grind =]
theorem isC11FunOn_iff {I : ModelWithCorners ℝ E H} {f : M → ℝ} {U : Set M} :
    IsC11FunOn I f U ↔ ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U ∧
      ∀ e ∈ atlas H M, LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U)
        (fderiv ℝ (f ∘ (e.extend I).symm)) := by rfl

/-- A vector field `X` on `M` is `C^{1,1}` on `U ⊆ M` if it is `C¹` on `U` as a section of `TM`
and its coordinate pullbacks `chartPullbackVF I e X` have locally Lipschitz Fréchet derivatives
in every chart `e ∈ atlas H M`. -/
def IsC11VectorFieldOn (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (X : (p : M) → TangentSpace I p) (U : Set M) : Prop :=
  CMDiff[U] 1 (T% X) ∧
    ∀ e ∈ atlas H M,
      LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U)
        (fderiv ℝ (chartPullbackVF I e X))

/-- Definitional unfolding of `IsC11VectorFieldOn`. -/
theorem isC11VectorFieldOn_def (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (X : (p : M) → TangentSpace I p) (U : Set M) :
    IsC11VectorFieldOn I X U = (CMDiff[U] 1 (T% X) ∧
      ∀ e ∈ atlas H M, LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U)
        (fderiv ℝ (chartPullbackVF I e X))) := by rfl

/-- Simplification characterization of `IsC11VectorFieldOn`. -/
@[simp, grind =]
theorem isC11VectorFieldOn_iff {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {X : (p : M) → TangentSpace I p} {U : Set M} :
    IsC11VectorFieldOn I X U ↔ CMDiff[U] 1 (T% X) ∧
      ∀ e ∈ atlas H M, LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U)
        (fderiv ℝ (chartPullbackVF I e X)) := by rfl

/-- `IsC11VectorFieldOn` is monotone with respect to subsets. -/
theorem IsC11VectorFieldOn.mono {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {X : (p : M) → TangentSpace I p} {U V : Set M}
    (hX : IsC11VectorFieldOn I X V) (hUV : U ⊆ V) : IsC11VectorFieldOn I X U :=
  ⟨hX.1.mono hUV, fun e he ↦ (hX.2 e he).mono (inter_subset_inter_right _ (preimage_mono hUV))⟩

/-- `IsC11FunOn` is monotone with respect to subsets. -/
theorem IsC11FunOn.mono {I : ModelWithCorners ℝ E H} {f : M → ℝ} {U V : Set M}
    (hf : IsC11FunOn I f V) (hUV : U ⊆ V) : IsC11FunOn I f U :=
  ⟨hf.1.mono hUV, fun e he ↦ (hf.2 e he).mono (inter_subset_inter_right _ (preimage_mono hUV))⟩

/-- Every `C²` function on an open subset of a smooth manifold is `C^{1,1}` on that open set. -/
theorem isC11FunOn_of_contMDiffOn_two [I.Boundaryless] [IsManifold I ∞ M]
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U) :
    IsC11FunOn I f U := by
  refine ⟨hf.of_le (by norm_num), fun e he ↦ ?_⟩
  have he_inv : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, ← I.image_eq]
    exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (f ∘ (e.extend I).symm)
      ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U) :=
    hf.comp ((he_inv.of_le (by norm_num)).mono inter_subset_left) fun z hz ↦ hz.2
  rw [contMDiffOn_iff_contDiffOn] at hcomp
  have htarg : IsOpen (e.extend I).target := by
    rw [e.extend_target, I.range_eq_univ, inter_univ]
    exact e.open_target.preimage I.continuous_symm
  have hopen : IsOpen ((e.extend I).target ∩ (e.extend I).symm ⁻¹' U) :=
    he_inv.continuousOn.isOpen_inter_preimage htarg hU
  exact (isC11On_of_contDiffOn_two hopen hcomp).2

end C11Regularity

/-! ### 2. `C^{1,1}` Sub-Riemannian Manifolds and Admissible Curves (`def_src2`, `def_admc2`) -/

section C11SubRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A vector field `X` is horizontal on `W ⊆ M` with respect to `Δ` if `X p ∈ Δ p` for all
`p ∈ W`. -/
def IsHorizontalOn (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (X : (p : M) → TangentSpace I p) (W : Set M) : Prop :=
  ∀ p ∈ W, X p ∈ Δ p

/-- A vector field `X` is globally horizontal with respect to `Δ` if `X p ∈ Δ p` everywhere. -/
def IsHorizontal (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (X : (p : M) → TangentSpace I p) : Prop :=
  ∀ p : M, X p ∈ Δ p

@[simp, grind =]
theorem isHorizontalOn_iff {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {X : (p : M) → TangentSpace I p} {W : Set M} :
    IsHorizontalOn I Δ X W ↔ ∀ p ∈ W, X p ∈ Δ p := by rfl

@[simp, grind =]
theorem isHorizontal_iff {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {X : (p : M) → TangentSpace I p} :
    IsHorizontal I Δ X ↔ ∀ p : M, X p ∈ Δ p := by rfl

/-- Definition 2.1: `(M, Δ, g)` is a `C^{1,1}` sub-Riemannian structure of
rank `m` if `g` is a fibrewise symmetric positive-definite bilinear form on `Δ` and every point
`p ∈ M` admits an open neighbourhood `U` carrying a `C^{1,1}` local frame `X₁, ..., X_m` of `Δ`
on which all metric coefficients `g(X_i, X_j)` are `C^{1,1}`. -/
structure IsC11SubRiemannian (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (m : ℕ)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) : Prop where
  /-- Symmetry of `g_p` on each fibre `Δ_p`. -/
  symm : ∀ (p : M) (u v : Δ p), g p u v = g p v u
  /-- Positive-definiteness of `g_p` on each fibre `Δ_p`. -/
  pos : ∀ (p : M) (v : Δ p), v ≠ 0 → 0 < g p v v
  /-- Around every `p : M`, `Δ` admits a `C^{1,1}` local frame `X` of rank `m` on an open
  neighbourhood `U ∋ p` such that the metric components `g(X_i, X_j)` are `C^{1,1}` on `U`. -/
  local_frame : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ X : Fin m → (y : M) → TangentSpace I y,
      IsDistributionFrameOn I 1 Δ X U ∧
      (∀ i, IsC11VectorFieldOn I (X i) U) ∧
      ∀ i j, ∃ f : M → ℝ, IsC11FunOn I f U ∧
        ∀ (y : M), y ∈ U → ∀ (hi : X i y ∈ Δ y) (hj : X j y ∈ Δ y),
          f y = g y ⟨X i y, hi⟩ ⟨X j y, hj⟩

/-- The sub-Riemannian norm `|v|_p := √(g_p(v, v))` for `v ∈ Δ_p`. -/
def subRiemNorm {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) (v : Δ p) : ℝ :=
  Real.sqrt (g p v v)

/-- Definitional formula for `subRiemNorm`. -/
theorem subRiemNorm_def {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) (v : Δ p) :
    subRiemNorm g p v = Real.sqrt (g p v v) := by rfl

/-- Evaluation formula for `subRiemNorm`. -/
@[simp, grind =]
theorem subRiemNorm_apply {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) (v : Δ p) :
    subRiemNorm g p v = Real.sqrt (g p v v) := by rfl

theorem subRiemNorm_nonneg {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) (v : Δ p) :
    0 ≤ subRiemNorm g p v := Real.sqrt_nonneg _

theorem subRiemNorm_sq [IsManifold I 1 M] {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {m : ℕ}
    (hg : IsC11SubRiemannian I m Δ g) (p : M) (v : Δ p) :
    (subRiemNorm g p v) ^ 2 = g p v v := by
  refine Real.sq_sqrt ?_
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hg.pos p v hv).le

/-- Extended sub-Riemannian norm of any tangent vector `v : TangentSpace I p`, equal to
`ENNReal.ofReal |v|_p` when `v ∈ Δ p` and `⊤` when `v ∉ Δ p` (guarding non-horizontal velocities
against spurious finite length). -/
def subRiemENorm (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) (v : TangentSpace I p) : ℝ≥0∞ := by
  classical
  exact if hv : v ∈ Δ p then ENNReal.ofReal (subRiemNorm g p ⟨v, hv⟩) else ⊤

/-- Definitional formula for `subRiemENorm`. -/
theorem subRiemENorm_def (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) (v : TangentSpace I p) :
    subRiemENorm Δ g p v = by
      classical exact if hv : v ∈ Δ p then ENNReal.ofReal (subRiemNorm g p ⟨v, hv⟩) else ⊤ := by
  rfl

@[simp, grind =]
theorem subRiemENorm_of_mem {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {p : M} {v : TangentSpace I p} (hv : v ∈ Δ p) :
    subRiemENorm Δ g p v = ENNReal.ofReal (subRiemNorm g p ⟨v, hv⟩) := by
  classical
  unfold subRiemENorm
  split_ifs
  rfl

/-- Extended sub-Riemannian norm vanishes at zero. -/
theorem subRiemENorm_zero (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) :
    subRiemENorm Δ g p 0 = 0 := by
  rw [subRiemENorm_of_mem (Submodule.zero_mem (Δ p)), subRiemNorm_apply]
  have h0 : g p ⟨0, Submodule.zero_mem (Δ p)⟩ ⟨0, Submodule.zero_mem (Δ p)⟩ = 0 := by
    change g p 0 0 = 0
    simp
  rw [h0, Real.sqrt_zero, ENNReal.ofReal_zero]

/-- A curve `γ : ℝ → M` is absolutely continuous on `[a, b]` (`a ≤ b`) if it is continuous on
`Icc a b` and its representation `(e.extend I) ∘ γ` in every smooth chart `e ∈ atlas H M` is
`AbsolutelyContinuousOnInterval` on every subinterval mapped into `e.source`. -/
structure IsAbsContCurveOn (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- Left endpoint does not exceed right endpoint. -/
  le : a ≤ b
  /-- Continuity on `[a, b]`. -/
  continuousOn : ContinuousOn γ (Icc a b)
  /-- Chartwise absolute continuity on compact subintervals mapped into a chart source. -/
  chart_absCont : ∀ e ∈ atlas H M, ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b →
    MapsTo γ (Icc c d) e.source →
    AbsolutelyContinuousOnInterval ((e.extend I) ∘ γ) c d

/-- Definition 2.2: an absolutely continuous curve `γ : [a, b] → M` is
`C^{1,1}`-admissible if `γ` is differentiable with horizontal velocity `γ'(t) ∈ Δ_{γ(t)}` for
a.e. `t ∈ [a, b]`. -/
structure IsC11AdmissibleCurveOn (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- Underlying absolutely continuous curve on `[a, b]`. -/
  absCont : IsAbsContCurveOn I γ a b
  /-- Almost-everywhere manifold differentiability and horizontality on `[a, b]`. -/
  ae_horizontal : ∀ᵐ t ∂volume.restrict (Icc a b),
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocity I γ t ∈ Δ (γ t)

/-- `γ` is a `C^{1,1}`-admissible curve joining `p` and `q` on `[a, b]`. -/
def IsC11AdmissibleCurveJoining (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (γ : ℝ → M) (a b : ℝ) (p q : M) : Prop :=
  IsC11AdmissibleCurveOn I Δ γ a b ∧ γ a = p ∧ γ b = q

@[simp, grind =]
theorem isC11AdmissibleCurveJoining_iff {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {γ : ℝ → M} {a b : ℝ} {p q : M} :
    IsC11AdmissibleCurveJoining I Δ γ a b p q ↔
      IsC11AdmissibleCurveOn I Δ γ a b ∧ γ a = p ∧ γ b = q := by rfl

/-- Sub-Riemannian length `L(γ) := ∫⁻_{t ∈ [a, b]} |γ'(t)|_{γ(t)} dt ∈ ℝ≥0∞` of `γ` on `[a, b]`
(`def_admc2`). -/
def c11Length (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ)
    (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, subRiemENorm Δ g (γ t) (curveVelocity I γ t)

/-- Definitional formula for `c11Length`. -/
theorem c11Length_def (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ)
    (γ : ℝ → M) (a b : ℝ) :
    c11Length I Δ g γ a b =
      ∫⁻ t in Icc a b, subRiemENorm Δ g (γ t) (curveVelocity I γ t) := by rfl

/-- Carnot–Carathéodory extended distance `d(p, q) ∈ ℝ≥0∞` for `(M, Δ, g)` (`def_admc2`), with
`⨅ ∅ = ⊤`. -/
def c11EDist (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p q : M) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (b : ℝ) (γ : ℝ → M) (_ : IsC11AdmissibleCurveJoining I Δ γ a b p q),
    c11Length I Δ g γ a b

/-- Definitional formula for `c11EDist`. -/
theorem c11EDist_def (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p q : M) :
    c11EDist I Δ g p q = ⨅ (a : ℝ) (b : ℝ) (γ : ℝ → M)
      (_ : IsC11AdmissibleCurveJoining I Δ γ a b p q), c11Length I Δ g γ a b := by rfl

/-- Open Carnot–Carathéodory ball `B(q, r) := {x : M | d(q, x) < ENNReal.ofReal r}`. -/
def c11Ball (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (q : M) (r : ℝ) : Set M :=
  {x : M | c11EDist I Δ g q x < ENNReal.ofReal r}

@[simp, grind =]
theorem mem_c11Ball {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {q x : M} {r : ℝ} :
    x ∈ c11Ball I Δ g q r ↔ c11EDist I Δ g q x < ENNReal.ofReal r := by rfl

/-- Extended diameter `diam(S) ∈ ℝ≥0∞` of `S ⊆ M` with respect to `c11EDist`. -/
def c11Diam (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (S : Set M) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, c11EDist I Δ g x y

theorem c11Diam_def (I : ModelWithCorners ℝ E H)
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (S : Set M) :
    c11Diam I Δ g S = ⨆ x ∈ S, ⨆ y ∈ S, c11EDist I Δ g x y := by rfl

end C11SubRiemannian

/-! ### 3. `C^0` Carnot–Carathéodory Spaces and Minimal-Norm Selector (`def_CCC0`, `def_admC0`) -/

section C0CarnotCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Definition 3.1: a family `X : Fin m → (p : M) → TangentSpace I p` defines
a `C^0` Carnot–Carathéodory structure on `M` if each `X i` is a continuous vector field and at every
point `p : M` at least one `X i p` is nonzero. -/
structure IsC0CarnotCaratheodory (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) : Prop where
  /-- Continuity of each generating vector field as a section of `TM`. -/
  continuous : ∀ i : Fin m, Continuous (fun p : M ↦ (TotalSpace.mk' E p (X i p) :
    TangentBundle I M))
  /-- Nondegeneracy: at every point `p`, some horizontal generator `X i p` is nonzero. -/
  exists_ne_zero : ∀ p : M, ∃ i : Fin m, X i p ≠ 0

/-- The `C^0` horizontal subspace `Δ_p := span {X_1(p), ..., X_m(p)}` (`def_CCC0`). -/
def c0Dist (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p : M) : Submodule ℝ (TangentSpace I p) :=
  Submodule.span ℝ (Set.range (X · p))

theorem c0Dist_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p : M) :
    c0Dist I X p = Submodule.span ℝ (Set.range (X · p)) := by rfl

theorem apply_mem_c0Dist {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) (p : M) (i : Fin m) :
    X i p ∈ c0Dist I X p := Submodule.subset_span ⟨i, rfl⟩

theorem c0Dist_ne_bot [IsManifold I 1 M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : IsC0CarnotCaratheodory I X) (p : M) : c0Dist I X p ≠ ⊥ := by
  obtain ⟨i, hi⟩ := hX.exists_ne_zero p
  intro hbot
  have hmem : X i p ∈ c0Dist I X p := apply_mem_c0Dist X p i
  rw [hbot, Submodule.mem_bot] at hmem
  exact hi hmem

/-- Evaluation linear map `u ↦ ∑ j, u j • X j p` from `EuclideanSpace ℝ (Fin m)` into `T_p M`. -/
def controlEval (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p : M) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] TangentSpace I p where
  toFun u := ∑ j : Fin m, u j • X j p
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

@[simp, grind =]
theorem controlEval_apply (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p : M) (u : EuclideanSpace ℝ (Fin m)) :
    controlEval I X p u = ∑ j : Fin m, u j • X j p := by rfl

theorem range_controlEval {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) (p : M) :
    LinearMap.range (controlEval I X p) = c0Dist I X p := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [controlEval_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (apply_mem_c0Dist X p j)
  · rw [c0Dist_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨EuclideanSpace.single i 1, ?_⟩
    classical
    simp [controlEval_apply, PiLp.single_apply]

/-- Pointwise canonical minimal-norm control selector: returns the unique element of minimal
Euclidean norm in `{u : EuclideanSpace ℝ (Fin m) | ∑ j, u j • X j p = v}` when `v ∈ c0Dist I X p`,
and `0` otherwise. -/
def minNormControlAt (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p : M) (v : TangentSpace I p) :
    EuclideanSpace ℝ (Fin m) := by
  classical
  exact if hv : v ∈ c0Dist I X p then
    let u₁ : EuclideanSpace ℝ (Fin m) := ((range_controlEval X p ▸ hv :
      v ∈ LinearMap.range (controlEval I X p))).choose
    (LinearMap.ker (controlEval I X p))ᗮ.starProjection u₁
  else 0

/-- Definitional unfolding of `minNormControlAt`. -/
theorem minNormControlAt_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p : M) (v : TangentSpace I p) :
    minNormControlAt I X p v = by
      classical
      exact if hv : v ∈ c0Dist I X p then
        let u₁ : EuclideanSpace ℝ (Fin m) := ((range_controlEval X p ▸ hv :
          v ∈ LinearMap.range (controlEval I X p))).choose
        (LinearMap.ker (controlEval I X p))ᗮ.starProjection u₁
      else 0 := by rfl

/-- Off-subspace evaluation of `minNormControlAt`: returns `0` when `v ∉ c0Dist I X p`. -/
theorem minNormControlAt_of_not_mem {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p)
    {p : M} {v : TangentSpace I p} (hv : v ∉ c0Dist I X p) :
    minNormControlAt I X p v = 0 := by
  classical
  unfold minNormControlAt
  split_ifs
  rfl

/-- Horizontal evaluation of `minNormControlAt`: returns the orthogonal projection onto `(ker A)ᗮ`
of any witnessing preimage when `v ∈ c0Dist I X p`. -/
theorem minNormControlAt_of_mem {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p)
    {p : M} {v : TangentSpace I p} (hv : v ∈ c0Dist I X p) :
    minNormControlAt I X p v =
      (LinearMap.ker (controlEval I X p))ᗮ.starProjection
        ((range_controlEval X p ▸ hv : v ∈ LinearMap.range (controlEval I X p))).choose := by
  classical
  unfold minNormControlAt
  split_ifs
  rfl

/-- Definition 3.2: an absolutely continuous curve `γ : [a, b] → M` is
`C^0`-admissible if `γ` is differentiable a.e. on `[a, b]` and there exists a measurable control
`h : ℝ → EuclideanSpace ℝ (Fin m)` representing `γ'(t) = ∑ j, h j t • X j (γ t)` a.e. -/
structure IsC0AdmissibleCurveOn (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- Underlying absolutely continuous curve on `[a, b]`. -/
  absCont : IsAbsContCurveOn I γ a b
  /-- Almost-everywhere manifold differentiability and measurable horizontal control. -/
  exists_control : ∃ h : ℝ → EuclideanSpace ℝ (Fin m),
    Measurable h ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocity I γ t = controlEval I X (γ t) (h t)

/-- `γ` is a `C^0`-admissible curve joining `p` and `q` on `[a, b]`. -/
def IsC0AdmissibleCurveJoining (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (γ : ℝ → M) (a b : ℝ) (p q : M) : Prop :=
  IsC0AdmissibleCurveOn I X γ a b ∧ γ a = p ∧ γ b = q

@[simp, grind =]
theorem isC0AdmissibleCurveJoining_iff {m : ℕ}
    {X : Fin m → (p : M) → TangentSpace I p} {γ : ℝ → M} {a b : ℝ} {p q : M} :
    IsC0AdmissibleCurveJoining I X γ a b p q ↔
      IsC0AdmissibleCurveOn I X γ a b ∧ γ a = p ∧ γ b = q := by rfl

/-- Canonical minimal-norm control `h_γ(t) ∈ EuclideanSpace ℝ (Fin m)` along `γ` (ABB Lemma 3.68).
-/
def c0MinControl (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (γ : ℝ → M) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  minNormControlAt I X (γ t) (curveVelocity I γ t)

theorem c0MinControl_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (γ : ℝ → M) (t : ℝ) :
    c0MinControl I X γ t = minNormControlAt I X (γ t) (curveVelocity I γ t) := by rfl

/-- `C^0` Carnot–Carathéodory length `L(γ) := ∫⁻_{t ∈ [a, b]} ‖h_γ(t)‖ₑ dt ∈ ℝ≥0∞`
(`QUINQUIES.tex:199-201`). -/
def c0Length (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ‖c0MinControl I X γ t‖ₑ

theorem c0Length_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (γ : ℝ → M) (a b : ℝ) :
    c0Length I X γ a b = ∫⁻ t in Icc a b, ‖c0MinControl I X γ t‖ₑ := by rfl

/-- `C^0` Carnot–Carathéodory extended distance `d(p, q) ∈ ℝ≥0∞` (`QUINQUIES.tex:204-207`). -/
def c0EDist (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p q : M) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (b : ℝ) (γ : ℝ → M) (_ : IsC0AdmissibleCurveJoining I X γ a b p q),
    c0Length I X γ a b

theorem c0EDist_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (p q : M) :
    c0EDist I X p q = ⨅ (a : ℝ) (b : ℝ) (γ : ℝ → M)
      (_ : IsC0AdmissibleCurveJoining I X γ a b p q), c0Length I X γ a b := by rfl

/-- Open `C^0` Carnot–Carathéodory ball `B(q, r) := {x : M | d(q, x) < ENNReal.ofReal r}`. -/
def c0Ball (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (q : M) (r : ℝ) : Set M :=
  {x : M | c0EDist I X q x < ENNReal.ofReal r}

@[simp, grind =]
theorem mem_c0Ball {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {q x : M} {r : ℝ} :
    x ∈ c0Ball I X q r ↔ c0EDist I X q x < ENNReal.ofReal r := by rfl

/-- Extended `C^0` diameter `diam(S) ∈ ℝ≥0∞` of `S ⊆ M`. -/
def c0Diam (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (S : Set M) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, c0EDist I X x y

theorem c0Diam_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (S : Set M) :
    c0Diam I X S = ⨆ x ∈ S, ⨆ y ∈ S, c0EDist I X x y := by rfl

end C0CarnotCaratheodory

/-! ### 4. Sub-Riemannian Hamiltonian and Normal Extremals (`Ham syst`) -/

section NormalExtremals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The sub-Riemannian Hamiltonian `H(q, λ) := (1 / 2) * ∑ i, ⟨λ, X_i(q)⟩^2` on `T^* M`
(`QUINQUIES.tex:253`). -/
def srHamiltonian (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (z : CotangentBundle I M) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, (z.2 (X i z.proj)) ^ 2

theorem srHamiltonian_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (z : CotangentBundle I M) :
    srHamiltonian I X z = (1 / 2 : ℝ) * ∑ i : Fin m, (z.2 (X i z.proj)) ^ 2 := by rfl

@[simp, grind =]
theorem srHamiltonian_apply (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (q : M) (lam : TangentSpace I q →L[ℝ] ℝ) :
    srHamiltonian I X (TotalSpace.mk' (E →L[ℝ] ℝ) q lam) =
      (1 / 2 : ℝ) * ∑ i : Fin m, (lam (X i q)) ^ 2 := by rfl

/-- Canonical cotangent chart representation of a curve `γ : ℝ → CotangentBundle I M` in a chart
`e : OpenPartialHomeomorph M H`, returning `(x, p) : (ℝ → E) × (ℝ → E →L[ℝ] ℝ)` where
`x t = (e.extend I) (γ t).proj` and `p t = (γ t).2 ∘L mfderiv 𝓘(ℝ, E) I (e.extend I).symm (x t)`.
-/
def cotangentChartCurve (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)
    (γ : ℝ → CotangentBundle I M) : (ℝ → E) × (ℝ → E →L[ℝ] ℝ) :=
  (fun t ↦ (e.extend I) (γ t).proj,
   fun t ↦ (γ t).2.comp (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (γ t).proj)))

/-- Definitional formula for `cotangentChartCurve`. -/
theorem cotangentChartCurve_def (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)
    (γ : ℝ → CotangentBundle I M) :
    cotangentChartCurve I e γ =
      (fun t ↦ (e.extend I) (γ t).proj,
       fun t ↦ (γ t).2.comp
         (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (γ t).proj))) := by rfl

/-- Base component of `cotangentChartCurve`. -/
@[simp, grind =]
theorem cotangentChartCurve_fst (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)
    (γ : ℝ → CotangentBundle I M) (t : ℝ) :
    (cotangentChartCurve I e γ).1 t = (e.extend I) (γ t).proj := by rfl

/-- Covector component of `cotangentChartCurve`. -/
@[simp, grind =]
theorem cotangentChartCurve_snd (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)
    (γ : ℝ → CotangentBundle I M) (t : ℝ) :
    (cotangentChartCurve I e γ).2 t =
      (γ t).2.comp (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (γ t).proj)) := by rfl

/-- A curve `(q, λ) : [a, b] → T^* M` is a normal extremal on `[a, b]` if in
every smooth chart `e ∈ atlas H M`, on every subinterval `[c, d] ⊆ [a, b]` mapped by `q` into
`e.source`, its canonical cotangent chart coordinates satisfy Hamilton's equations
`IsNormalSubRiemannianExtremalOn`. -/
def IsNormalExtremalOn (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p)
    (γ : ℝ → CotangentBundle I M) (a b : ℝ) : Prop :=
  a ≤ b ∧ ∀ e ∈ atlas H M, ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b →
    MapsTo (fun t ↦ (γ t).proj) (Icc c d) e.source →
    let xp := cotangentChartCurve I e γ
    TauCeti.IsNormalSubRiemannianExtremalOn (fun i ↦ chartPullbackVF I e (X i))
      xp.1 xp.2 (Icc c d)

/-- Definitional unfolding of `IsNormalExtremalOn`. -/
theorem isNormalExtremalOn_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p)
    (γ : ℝ → CotangentBundle I M) (a b : ℝ) :
    IsNormalExtremalOn I X γ a b =
      (a ≤ b ∧ ∀ e ∈ atlas H M, ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b →
        MapsTo (fun t ↦ (γ t).proj) (Icc c d) e.source →
        let xp := cotangentChartCurve I e γ
        TauCeti.IsNormalSubRiemannianExtremalOn (fun i ↦ chartPullbackVF I e (X i))
          xp.1 xp.2 (Icc c d)) := by rfl

/-- Simplification characterization of `IsNormalExtremalOn`. -/
@[simp, grind =]
theorem isNormalExtremalOn_iff {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → CotangentBundle I M} {a b : ℝ} :
    IsNormalExtremalOn I X γ a b ↔
      (a ≤ b ∧ ∀ e ∈ atlas H M, ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b →
        MapsTo (fun t ↦ (γ t).proj) (Icc c d) e.source →
        let xp := cotangentChartCurve I e γ
        TauCeti.IsNormalSubRiemannianExtremalOn (fun i ↦ chartPullbackVF I e (X i))
          xp.1 xp.2 (Icc c d)) := by rfl

/-- `q : ℝ → M` is a normal extremal trajectory on `[a, b]` if it lifts to a normal extremal
`γ : ℝ → T^* M`. -/
def IsNormalExtremalTrajectoryOn (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (q : ℝ → M) (a b : ℝ) : Prop :=
  ∃ γ : ℝ → CotangentBundle I M, (∀ t ∈ Icc a b, (γ t).proj = q t) ∧ IsNormalExtremalOn I X γ a b

/-- Definitional unfolding of `IsNormalExtremalTrajectoryOn`. -/
theorem isNormalExtremalTrajectoryOn_def (I : ModelWithCorners ℝ E H) {m : ℕ}
    (X : Fin m → (p : M) → TangentSpace I p) (q : ℝ → M) (a b : ℝ) :
    IsNormalExtremalTrajectoryOn I X q a b =
      (∃ γ : ℝ → CotangentBundle I M,
        (∀ t ∈ Icc a b, (γ t).proj = q t) ∧ IsNormalExtremalOn I X γ a b) := by rfl

/-- Simplification characterization of `IsNormalExtremalTrajectoryOn`. -/
@[simp, grind =]
theorem isNormalExtremalTrajectoryOn_iff {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {q : ℝ → M} {a b : ℝ} :
    IsNormalExtremalTrajectoryOn I X q a b ↔
      ∃ γ : ℝ → CotangentBundle I M,
        (∀ t ∈ Icc a b, (γ t).proj = q t) ∧ IsNormalExtremalOn I X γ a b := by rfl

end NormalExtremals

/-! ### 5. Non-Vacuity Witnesses on `ℝ × ℝ` -/

section NonVacuity

private def planarHorizX : Fin 1 → (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  fun _ _ ↦ ((1 : ℝ), (0 : ℝ))

private def planarHorizDist (p : ℝ × ℝ) : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}

private def planarHorizMetric (p : ℝ × ℝ) :
    planarHorizDist p →ₗ[ℝ] planarHorizDist p →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ u.1.1 * v.1.1
      map_add' := fun v₁ v₂ ↦ by
        change u.1.1 * (v₁.1.1 + v₂.1.1) = u.1.1 * v₁.1.1 + u.1.1 * v₂.1.1
        ring
      map_smul' := fun c v ↦ by
        change u.1.1 * (c * v.1.1) = c * (u.1.1 * v.1.1)
        ring }
  map_add' u₁ u₂ := by
    ext v
    change (u₁.1.1 + u₂.1.1) * v.1.1 = u₁.1.1 * v.1.1 + u₂.1.1 * v.1.1
    ring
  map_smul' c u := by
    ext v
    change (c * u.1.1) * v.1.1 = c * (u.1.1 * v.1.1)
    ring

/-- Non-vacuity witness for `IsC11SubRiemannian` and `IsC0CarnotCaratheodory`: the rank-1
horizontal line distribution on `ℝ × ℝ` (`Δ_p = span {(1, 0)}`, proper subspace `Δ_p ≠ ⊤`). -/
theorem exists_c11_and_c0_nonvacuity_witness :
    ∃ (Δ : (p : ℝ × ℝ) → Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
      (g : (p : ℝ × ℝ) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ)
      (X : Fin 1 → (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p),
      IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 1 Δ g ∧
      IsC0CarnotCaratheodory 𝓘(ℝ, ℝ × ℝ) X ∧
      (∀ p : ℝ × ℝ, Δ p ≠ ⊤) := by
  refine ⟨planarHorizDist, planarHorizMetric, planarHorizX, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p u v; exact mul_comm u.1.1 v.1.1
  · intro p v hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
    have hc0 : c ≠ 0 := by
      intro h
      apply hv
      apply Subtype.ext
      change (v.1 : ℝ × ℝ) = (0, 0)
      rw [← hc, h]
      change (0 * (1 : ℝ), 0 * (0 : ℝ)) = (0, 0)
      norm_num
    have hv1 : v.1.1 = c := by
      rw [← hc]
      change c * 1 = c
      ring
    change 0 < v.1.1 * v.1.1
    rw [hv1]
    exact mul_self_pos.mpr hc0
  · intro p
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, planarHorizX, ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const,
        fun {x} _ ↦ ?_, fun {x} _ ↦ ?_⟩
      · refine LinearIndependent.of_subsingleton 0 fun h0 ↦ ?_
        have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h0
        norm_num at h1
      · dsimp only [planarHorizDist, planarHorizX]
        congr 1
        ext w
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    · intro i
      refine ⟨contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const, fun e he ↦ ?_⟩
      obtain rfl : e = OpenPartialHomeomorph.refl (ℝ × ℝ) := by simpa using he
      have hcp : chartPullbackVF 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ))
          (planarHorizX i) = fun _ ↦ ((1 : ℝ), (0 : ℝ)) := by
        funext z; exact chartPullbackVF_refl (planarHorizX i) z
      have hfd : fderiv ℝ (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))) = 0 := by
        funext z; exact (hasFDerivAt_const _ z).fderiv
      rw [hcp, hfd]
      exact fun x _ ↦ ⟨0, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by simp⟩
    · intro i j
      refine ⟨fun _ ↦ 1, ⟨contMDiffOn_const, fun e he ↦ ?_⟩, fun y _ _ _ ↦ ?_⟩
      · obtain rfl : e = OpenPartialHomeomorph.refl (ℝ × ℝ) := by simpa using he
        have hcomp : (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∘ ((OpenPartialHomeomorph.refl (ℝ × ℝ)).extend
            𝓘(ℝ, ℝ × ℝ)).symm = fun _ ↦ (1 : ℝ) := rfl
        have hfd : fderiv ℝ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = 0 := by
          funext z; exact (hasFDerivAt_const _ z).fderiv
        rw [hcomp, hfd]
        exact fun x _ ↦ ⟨0, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by simp⟩
      · simp [planarHorizMetric, planarHorizX]
  · intro i
    exact ((contMDiffOn_vectorSpace_iff_contDiffOn (n := 1)).mpr contDiffOn_const).continuousOn
      |> continuousOn_univ.mp
  · intro p
    refine ⟨0, fun h ↦ ?_⟩
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at h1
  · intro p htop
    let v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := ((0 : ℝ), (1 : ℝ))
    have hmem : v ∈ planarHorizDist p := htop ▸ Submodule.mem_top
    dsimp only [planarHorizDist] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hs := congrArg Prod.snd hc
    change c * 0 = 1 at hs
    linarith

end NonVacuity

end Papers.arxiv_2505_02790
