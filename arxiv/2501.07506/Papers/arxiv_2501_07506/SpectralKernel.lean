module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Manzoni, "On the solution of the
   harmonic-divgrad PDEs system", arXiv:2501.07506 (v2), https://arxiv.org/abs/2501.07506, DOI:
   https://doi.org/10.1007/s10958-026-08676-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2501_07506.CounterexamplesAndSharpness
public import Papers.arxiv_2501_07506.FourthOrderElimination

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

/-!
# Spectral Kernel Trivialization of the Fourth-Order Operator `L` on Spheres

This module formalizes Lemma 3.1 (`\label{Lem1}`, `main.tex:236–267`) of Federico Manzoni,
*"On the solution of the harmonic-divgrad PDEs system"* (`arXiv:2501.07506v2`), under standard
Lean axioms:

1. **Spherical-harmonic eigenvalue index and spectral resonance locus `𝕁`**:
   - `sphereLaplacianEig d ℓ := ℓ (ℓ + d - 1)` (`μ_ℓ`, `main.tex:242`).
   - `fourthOrderCharPoly K d k₁ k₂ lam := lam² + (\bar{k}_2 - k₁ + 4) lam - k₁ \bar{k}_2`
     (`p(λ)`, `main.tex:255`).
   - `excludedResonanceSet K d` (`𝕁 ⊆ ℝ⁺ × ℝ⁺`, `main.tex:240`): pairs `(k₁, k₂) ∈ ℝ⁺ × ℝ⁺`
     satisfying `k₂ = K (d - 1) - K μ_ℓ + 4 K μ_ℓ / (k₁ + K μ_ℓ)` for some `ℓ : ℕ`, proved
     equivalent to `∃ ℓ, fourthOrderCharPoly K d k₁ k₂ (-K * μ_ℓ) = 0`
     (`mem_excludedResonanceSet_iff_exists_charPoly_eq_zero`).
2. **Action of `L` on spherical harmonics**:
   `fourthOrderOp_sphericalHarmonic` proves `L Y = p(-K μ_ℓ) Y` on `S^{d+1}(1 / √K)` for every
   `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ` (`main.tex:255`).
3. **Lemma 3.1 (kernel triviality and exact equivalence)**:
   - `eq_zero_of_fourthOrderOp_eq_zero`: for every `d : ℕ`, `K > 0`, and
     `(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁`, every smooth `u` on `S^{d+1}(1 / √K)` with `L u = 0` vanishes
     identically — proved via Green's symmetry of `laplaceBeltrami` against every spherical
     harmonic `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ` together with
     Stone–Weierstrass uniform density
     (`MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule`).
   - `exists_nonzero_fourthOrderOp_eq_zero_of_mem_excludedResonanceSet` and
     `ker_fourthOrderOp_eq_zero_iff_notMem_excludedResonanceSet`: exact iff characterization
     `Ker(L) = {0} ↔ (k₁, k₂) ∉ 𝕁` (`main.tex:266`), using positivity of the spherical-harmonic
     dimension `finrank (sphericalHarmonicSubmodule (Fin (d + 2)) ℓ) > 0`.
4. **Resonance locus witnesses**:
   `l1_branch_mem_excludedResonanceSet`, `celestial_two_one_mem_excludedResonanceSet`
   (`(2, 1) ∈ 𝕁` for `K = 1, d = 2`), and `subthreshold_ten_two_notMem_excludedResonanceSet`
   (`(10, 2) ∉ 𝕁` for `K = 1, d = 2`, illustrating the non-resonant sub-threshold regime
   `0 < k₂ < 4 - K`).

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`):
  - Lemma 3.1 (`main.tex:236–267`, `\label{Lem1}`): `sphereLaplacianEig`, `fourthOrderCharPoly`,
    `excludedResonanceSet`, `fourthOrderCharPoly_neg_mul_eq_zero_iff`,
    `mem_excludedResonanceSet_iff_exists_charPoly_eq_zero`, `fourthOrderOp_sphericalHarmonic`,
    `eq_zero_of_fourthOrderOp_eq_zero`,
    `exists_nonzero_fourthOrderOp_eq_zero_of_mem_excludedResonanceSet`,
    `ker_fourthOrderOp_eq_zero_iff_notMem_excludedResonanceSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative Function Manifold MeasureTheory Metric Module Set TauCeti
  TauCeti.Manifold
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

local instance instFactFinrankEuclideanSpaceSuccTwoSpectral (d : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### 1. Eigenvalue Index, Characteristic Polynomial, and Resonance Locus `𝕁` -/

section ResonanceLocus

/-- Unit `d`-sphere Laplace–Beltrami eigenvalue magnitude `μ_ℓ := ℓ (ℓ + d - 1)` from Lemma 3.1
of `arXiv:2501.07506v2`. -/
def sphereLaplacianEig (d ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)

/-- Definitional unfolding of `sphereLaplacianEig`. -/
theorem sphereLaplacianEig_def (d ℓ : ℕ) :
    sphereLaplacianEig d ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by
  rfl

/-- Nonnegativity of `sphereLaplacianEig d ℓ` for all `d, ℓ : ℕ`. -/
theorem sphereLaplacianEig_nonneg (d ℓ : ℕ) : 0 ≤ sphereLaplacianEig d ℓ := by
  rw [sphereLaplacianEig_def]
  cases ℓ with
  | zero => simp
  | succ m =>
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    push_cast
    nlinarith

/-- Characteristic polynomial `p(λ) := λ² + (\bar{k}_2 - k₁ + 4) λ - k₁ \bar{k}_2` of the
fourth-order operator `L` on a `d`-dimensional sphere of sectional curvature `K`
(`main.tex:255`), where `\bar{k}_2 = shiftedParam K d k₂ = K (d - 1) - k₂`. -/
def fourthOrderCharPoly (K : ℝ) (d : ℕ) (k₁ k₂ lam : ℝ) : ℝ :=
  lam ^ 2 + (shiftedParam K d k₂ - k₁ + 4) * lam - k₁ * shiftedParam K d k₂

/-- Definitional unfolding of `fourthOrderCharPoly`. -/
theorem fourthOrderCharPoly_def (K : ℝ) (d : ℕ) (k₁ k₂ lam : ℝ) :
    fourthOrderCharPoly K d k₁ k₂ lam =
      lam ^ 2 + (shiftedParam K d k₂ - k₁ + 4) * lam - k₁ * shiftedParam K d k₂ := by
  rfl

/-- The countable spectral resonance locus `𝕁 ⊆ ℝ⁺ × ℝ⁺` from Lemma 3.1 (`main.tex:240`):
`𝕁 = {(k₁, k₂) ∈ ℝ⁺ × ℝ⁺ | ∃ ℓ : ℕ, k₂ = K (d - 1) - K μ_ℓ + 4 K μ_ℓ / (k₁ + K μ_ℓ)}`. -/
def excludedResonanceSet (K : ℝ) (d : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ ∃ ℓ : ℕ,
    p.2 = K * ((d : ℝ) - 1) - K * sphereLaplacianEig d ℓ +
      4 * K * sphereLaplacianEig d ℓ / (p.1 + K * sphereLaplacianEig d ℓ)}

/-- Definitional unfolding of `excludedResonanceSet`. -/
theorem excludedResonanceSet_def (K : ℝ) (d : ℕ) :
    excludedResonanceSet K d =
      {p | 0 < p.1 ∧ 0 < p.2 ∧ ∃ ℓ : ℕ,
        p.2 = K * ((d : ℝ) - 1) - K * sphereLaplacianEig d ℓ +
          4 * K * sphereLaplacianEig d ℓ / (p.1 + K * sphereLaplacianEig d ℓ)} := by
  rfl

/-- Membership characterization for `excludedResonanceSet K d`. -/
theorem mem_excludedResonanceSet_iff {K : ℝ} {d : ℕ} {k₁ k₂ : ℝ} :
    (k₁, k₂) ∈ excludedResonanceSet K d ↔
      0 < k₁ ∧ 0 < k₂ ∧ ∃ ℓ : ℕ,
        k₂ = K * ((d : ℝ) - 1) - K * sphereLaplacianEig d ℓ +
          4 * K * sphereLaplacianEig d ℓ / (k₁ + K * sphereLaplacianEig d ℓ) :=
  Iff.rfl

/-- Algebraic root characterization of `fourthOrderCharPoly` at `λ = -K μ_ℓ` (`main.tex:259–265`):
for `K > 0` and `k₁ > 0`, `k₁ + K μ_ℓ > 0` and `p(-K μ_ℓ) = 0` holds if and only if
`k₂ = K (d - 1) - K μ_ℓ + 4 K μ_ℓ / (k₁ + K μ_ℓ)`. -/
theorem fourthOrderCharPoly_neg_mul_eq_zero_iff {K : ℝ} (hK : 0 < K) (d ℓ : ℕ)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) :
    fourthOrderCharPoly K d k₁ k₂ (-K * sphereLaplacianEig d ℓ) = 0 ↔
      k₂ = K * ((d : ℝ) - 1) - K * sphereLaplacianEig d ℓ +
        4 * K * sphereLaplacianEig d ℓ / (k₁ + K * sphereLaplacianEig d ℓ) := by
  set μ : ℝ := sphereLaplacianEig d ℓ
  have hden : 0 < k₁ + K * μ := by
    linarith [mul_nonneg hK.le (sphereLaplacianEig_nonneg d ℓ)]
  have hden_ne : k₁ + K * μ ≠ 0 := hden.ne'
  have hfac : fourthOrderCharPoly K d k₁ k₂ (-K * μ) =
      (k₁ + K * μ) *
        (k₂ - (K * ((d : ℝ) - 1) - K * μ + 4 * K * μ / (k₁ + K * μ))) := by
    rw [fourthOrderCharPoly_def, shiftedParam_eq]
    field_simp [hden_ne]
    ring
  rw [hfac, mul_eq_zero, or_iff_right hden_ne, sub_eq_zero]

/-- For `(k₁, k₂) ∈ ℝ⁺ × ℝ⁺` and `K > 0`, membership `(k₁, k₂) ∈ excludedResonanceSet K d` holds
if and only if `fourthOrderCharPoly K d k₁ k₂ (-K μ_ℓ) = 0` for some `ℓ : ℕ`. -/
theorem mem_excludedResonanceSet_iff_exists_charPoly_eq_zero {K : ℝ} (hK : 0 < K) (d : ℕ)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (k₁, k₂) ∈ excludedResonanceSet K d ↔
      ∃ ℓ : ℕ, fourthOrderCharPoly K d k₁ k₂ (-K * sphereLaplacianEig d ℓ) = 0 := by
  rw [mem_excludedResonanceSet_iff]
  refine ⟨fun ⟨_, _, ℓ, hℓ⟩ ↦ ⟨ℓ, (fourthOrderCharPoly_neg_mul_eq_zero_iff hK d ℓ hk₁).mpr hℓ⟩,
    fun ⟨ℓ, hℓ⟩ ↦ ⟨hk₁, hk₂, ℓ, (fourthOrderCharPoly_neg_mul_eq_zero_iff hK d ℓ hk₁).mp hℓ⟩⟩

end ResonanceLocus

/-! ### 2. Scaling of `fourthOrderOp` and Action on Spherical Harmonics -/

section FourthOrderSphereAction

private theorem laplaceBeltrami_laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric
    (d : ℕ) {K : ℝ} (hK : 0 < K)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ v)
    (z : WithMetric (sphereCurvatureMetric d hK)) :
    laplaceBeltrami (𝓡 (d + 1))
        (laplaceBeltrami (𝓡 (d + 1)) (v ∘ WithMetric.ofWithMetric)) z =
      K ^ 2 * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) z.ofWithMetric := by
  let _ : IsManifold (𝓡 (d + 1)) 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hΔv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡 (d + 1)) v) :=
    contMDiff_laplaceBeltrami (I := 𝓡 (d + 1)) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hv
  have hKΔv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (fun p ↦ K * laplaceBeltrami (𝓡 (d + 1)) v p) :=
    contMDiff_const.mul hΔv
  have hfn : laplaceBeltrami (𝓡 (d + 1)) (v ∘ WithMetric.ofWithMetric) =
      (fun p ↦ K * laplaceBeltrami (𝓡 (d + 1)) v p) ∘
        (WithMetric.ofWithMetric : WithMetric (sphereCurvatureMetric d hK) → _) :=
    funext fun w ↦ laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric d hK hv w
  rw [hfn, laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric d hK hKΔv z,
    show (fun p ↦ K * laplaceBeltrami (𝓡 (d + 1)) v p) = K • laplaceBeltrami (𝓡 (d + 1)) v from
      rfl,
    laplaceBeltrami_smul (𝓡 (d + 1)) K (hΔv.of_le (by simp)) z.ofWithMetric]
  ring

/-- **Transfer of `fourthOrderOp` from `S^{d+1}(1 / √K)` to the unit sphere `S^{d+1}`**:
for any smooth `v` on the unit `(d + 1)`-sphere, `fourthOrderOp` of `v ∘ ofWithMetric` on
`WithMetric (sphereCurvatureMetric d hK)` equals
`K² Δ² v + (\bar{k}_2 - k₁ + 4) K Δ v - k₁ \bar{k}_2 v` evaluated at `z.ofWithMetric`. -/
theorem fourthOrderOp_comp_ofWithMetric_sphereCurvatureMetric (d : ℕ) {K : ℝ} (hK : 0 < K)
    (k₁ k₂ : ℝ) {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ v)
    (z : WithMetric (sphereCurvatureMetric d hK)) :
    fourthOrderOp (𝓡 (d + 1)) K k₁ k₂ (v ∘ WithMetric.ofWithMetric) z =
      K ^ 2 * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) z.ofWithMetric +
        (shiftedParam K (d + 1) k₂ - k₁ + 4) * K *
          laplaceBeltrami (𝓡 (d + 1)) v z.ofWithMetric -
        k₁ * shiftedParam K (d + 1) k₂ * v z.ofWithMetric := by
  rw [fourthOrderOp_def,
    laplaceBeltrami_laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric d hK hv z,
    laplaceBeltrami_comp_ofWithMetric_sphereCurvatureMetric d hK hv z,
    finrank_euclideanSpace_fin, Function.comp_apply]
  ring

/-- **Action of `L` on spherical harmonics (`main.tex:255`)**:
every degree-`ℓ` spherical harmonic `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ`
transferred to `WithMetric (sphereCurvatureMetric d hK)` is an eigenfunction of `fourthOrderOp`
with eigenvalue `fourthOrderCharPoly K (d + 1) k₁ k₂ (-K * sphereLaplacianEig (d + 1) ℓ)`. -/
theorem fourthOrderOp_sphericalHarmonic (d ℓ : ℕ) {K : ℝ} (hK : 0 < K) (k₁ k₂ : ℝ)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ)
    (z : WithMetric (sphereCurvatureMetric d hK)) :
    fourthOrderOp (𝓡 (d + 1)) K k₁ k₂ ((Y : _ → ℝ) ∘ WithMetric.ofWithMetric) z =
      fourthOrderCharPoly K (d + 1) k₁ k₂ (-K * sphereLaplacianEig (d + 1) ℓ) *
        Y z.ofWithMetric := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let _ : IsManifold (𝓡 (d + 1)) 2 S := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : S ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hYsm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (Y : S → ℝ) :=
    MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY
  have hΔY : ∀ p : S, laplaceBeltrami (𝓡 (d + 1)) (Y : S → ℝ) p =
      -(sphereLaplacianEig (d + 1) ℓ) * Y p := fun p ↦ by
    simpa [sphereLaplacianEig_def] using
      MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule (n := d + 1) hY p
  have hΔY_fn : laplaceBeltrami (𝓡 (d + 1)) (Y : S → ℝ) =
      (-(sphereLaplacianEig (d + 1) ℓ)) • (Y : S → ℝ) := funext hΔY
  have hΔ2Y : laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) (Y : S → ℝ))
      z.ofWithMetric = sphereLaplacianEig (d + 1) ℓ ^ 2 * Y z.ofWithMetric := by
    rw [hΔY_fn, laplaceBeltrami_smul (𝓡 (d + 1)) _ (hYsm.of_le (by simp)), hΔY]
    ring
  rw [fourthOrderOp_comp_ofWithMetric_sphereCurvatureMetric d hK k₁ k₂ hYsm z,
    hΔ2Y, hΔY, fourthOrderCharPoly_def]
  ring

end FourthOrderSphereAction

/-! ### 3. Lemma 3.1: Kernel Trivialization and Exact Equivalence on `S^{d+1}(1 / √K)` -/

section KernelTrivialization

private theorem integral_mul_eq_zero_of_fourthOrder_unitSphere
    (d : ℕ) {K : ℝ} (hK : 0 < K) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hJ : (k₁, k₂) ∉ excludedResonanceSet K (d + 1))
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ v)
    (hLv : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      K ^ 2 * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p +
        (shiftedParam K (d + 1) k₂ - k₁ + 4) * K * laplaceBeltrami (𝓡 (d + 1)) v p -
        k₁ * shiftedParam K (d + 1) k₂ * v p = 0)
    (ℓ : ℕ) {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
    let _ : MeasurableSpace S := borel S
    let _ : BorelSpace S := ⟨rfl⟩
    ∫ p : S, (Y : S → ℝ) p * v p ∂riemannianVolume (𝓡 (d + 1)) S = 0 := by
  intro S _ _
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : S ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 (d + 1)) (n := ∞)
  let _ : IsManifold (𝓡 (d + 1)) 2 S := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : S ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hYsm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (Y : S → ℝ) :=
    MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY
  have hΔv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡 (d + 1)) v) :=
    contMDiff_laplaceBeltrami (I := 𝓡 (d + 1)) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hv
  have hΔ2v : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞
      (laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v)) :=
    contMDiff_laplaceBeltrami (I := 𝓡 (d + 1)) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hΔv
  set μ : ℝ := sphereLaplacianEig (d + 1) ℓ
  have hΔY : ∀ p : S, laplaceBeltrami (𝓡 (d + 1)) (Y : S → ℝ) p = -μ * Y p := fun p ↦ by
    simpa [μ, sphereLaplacianEig_def] using
      MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule (n := d + 1) hY p
  have hgreen1 :
      ∫ p : S, (Y : S → ℝ) p * laplaceBeltrami (𝓡 (d + 1)) v p ∂riemannianVolume (𝓡 (d + 1)) S =
        -μ * ∫ p : S, (Y : S → ℝ) p * v p ∂riemannianVolume (𝓡 (d + 1)) S := by
    rw [integral_mul_laplaceBeltrami_right_eq_left (hYsm.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) (hv.of_le (by simp))]
    rw [show (fun p : S ↦ laplaceBeltrami (𝓡 (d + 1)) (Y : S → ℝ) p * v p) =
        fun p : S ↦ (-μ) * ((Y : S → ℝ) p * v p) from funext fun p ↦ by rw [hΔY p]; ring,
      integral_const_mul]
  have hgreen2 :
      ∫ p : S, (Y : S → ℝ) p *
          laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p
          ∂riemannianVolume (𝓡 (d + 1)) S =
        μ ^ 2 * ∫ p : S, (Y : S → ℝ) p * v p ∂riemannianVolume (𝓡 (d + 1)) S := by
    rw [integral_mul_laplaceBeltrami_right_eq_left (hYsm.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) (hΔv.of_le (by simp))]
    rw [show (fun p : S ↦ laplaceBeltrami (𝓡 (d + 1)) (Y : S → ℝ) p *
          laplaceBeltrami (𝓡 (d + 1)) v p) =
        fun p : S ↦ (-μ) * ((Y : S → ℝ) p * laplaceBeltrami (𝓡 (d + 1)) v p) from
        funext fun p ↦ by rw [hΔY p]; ring,
      integral_const_mul, hgreen1]
    ring
  have hint (w : S → ℝ) (hw : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ w) :
      Integrable (fun p : S ↦ (Y : S → ℝ) p * w p) (riemannianVolume (𝓡 (d + 1)) S) :=
    (hYsm.continuous.mul hw.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set c₁ : ℝ := (shiftedParam K (d + 1) k₂ - k₁ + 4) * K
  set c₀ : ℝ := k₁ * shiftedParam K (d + 1) k₂
  have hzero_fn : (fun p : S ↦ (Y : S → ℝ) p *
      (K ^ 2 * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p +
        c₁ * laplaceBeltrami (𝓡 (d + 1)) v p - c₀ * v p)) = fun _ ↦ (0 : ℝ) :=
    funext fun p ↦ by rw [hLv p, mul_zero]
  have hint_zero : ∫ p : S, (Y : S → ℝ) p *
      (K ^ 2 * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p +
        c₁ * laplaceBeltrami (𝓡 (d + 1)) v p - c₀ * v p)
      ∂riemannianVolume (𝓡 (d + 1)) S = 0 := by
    rw [hzero_fn, integral_zero]
  have hsplit : (fun p : S ↦ (Y : S → ℝ) p *
      (K ^ 2 * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p +
        c₁ * laplaceBeltrami (𝓡 (d + 1)) v p - c₀ * v p)) =
      fun p : S ↦
        (K ^ 2 * ((Y : S → ℝ) p * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p) +
          c₁ * ((Y : S → ℝ) p * laplaceBeltrami (𝓡 (d + 1)) v p)) -
          c₀ * ((Y : S → ℝ) p * v p) :=
    funext fun p ↦ by ring
  have hint12 : Integrable (fun p : S ↦
      K ^ 2 * ((Y : S → ℝ) p * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p) +
        c₁ * ((Y : S → ℝ) p * laplaceBeltrami (𝓡 (d + 1)) v p))
      (riemannianVolume (𝓡 (d + 1)) S) :=
    ((hint _ hΔ2v).const_mul (K ^ 2)).add ((hint _ hΔv).const_mul c₁)
  rw [hsplit, integral_sub hint12 ((hint _ hv).const_mul c₀),
    integral_add ((hint _ hΔ2v).const_mul (K ^ 2)) ((hint _ hΔv).const_mul c₁),
    integral_const_mul, integral_const_mul, integral_const_mul, hgreen2, hgreen1] at hint_zero
  have hpoly_eq : fourthOrderCharPoly K (d + 1) k₁ k₂ (-K * μ) *
      ∫ p : S, (Y : S → ℝ) p * v p ∂riemannianVolume (𝓡 (d + 1)) S = 0 := by
    rw [fourthOrderCharPoly_def]
    dsimp only [c₁, c₀] at hint_zero
    linarith
  have hpoly_ne : fourthOrderCharPoly K (d + 1) k₁ k₂ (-K * μ) ≠ 0 := fun h0 ↦
    hJ ((mem_excludedResonanceSet_iff_exists_charPoly_eq_zero hK (d + 1) hk₁ hk₂).mpr ⟨ℓ, h0⟩)
  exact (mul_eq_zero.mp hpoly_eq).resolve_left hpoly_ne

private theorem eq_zero_of_forall_sphericalHarmonic_integral_eq_zero (d : ℕ)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ}
    (hv : Continuous v)
    (horth : ∀ (ℓ : ℕ) (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, ℝ)),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ →
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
      let _ : MeasurableSpace S := borel S
      let _ : BorelSpace S := ⟨rfl⟩
      ∫ p : S, (Y : S → ℝ) p * v p ∂riemannianVolume (𝓡 (d + 1)) S = 0) :
    v = 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let _ : MeasurableSpace S := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : S ↦ TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 (d + 1)) (n := ∞)
  let V : Measure S := riemannianVolume (𝓡 (d + 1)) S
  have hint_mul (g : C(S, ℝ)) : Integrable (fun p : S ↦ g p * v p) V :=
    (g.continuous.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Korth : Submodule ℝ C(S, ℝ) :=
    { carrier := {g : C(S, ℝ) | ∫ p : S, g p * v p ∂V = 0}
      add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change ∫ p : S, (g₁ p + g₂ p) * v p ∂V = 0
        rw [show (fun p : S ↦ (g₁ p + g₂ p) * v p) = fun p : S ↦ g₁ p * v p + g₂ p * v p from
            funext fun p ↦ add_mul _ _ _,
          integral_add (hint_mul g₁) (hint_mul g₂), h₁, h₂, add_zero]
      zero_mem' := by
        change ∫ p : S, (0 : ℝ) * v p ∂V = 0
        simp
      smul_mem' := fun c {g} hg ↦ by
        change ∫ p : S, (c * g p) * v p ∂V = 0
        rw [show (fun p : S ↦ (c * g p) * v p) = fun p : S ↦ c * (g p * v p) from
            funext fun p ↦ mul_assoc _ _ _,
          integral_const_mul, hg, mul_zero] }
  have hiSup_le : (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ) ≤ Korth :=
    iSup_le fun ℓ Y hY ↦ horth ℓ Y hY
  let vC : C(S, ℝ) := ⟨v, hv⟩
  have hM_nn : 0 ≤ ∫ p : S, |v p| ∂V := integral_nonneg fun _ ↦ abs_nonneg _
  have hint_abs : Integrable (fun p : S ↦ |v p|) V :=
    hv.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sq : Integrable (fun p : S ↦ v p ^ 2) V :=
    (hv.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq_le_zero : ∫ p : S, v p ^ 2 ∂V ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hM1_pos : 0 < (∫ p : S, |v p| ∂V) + 1 := by linarith
    set δ : ℝ := ε / ((∫ p : S, |v p| ∂V) + 1)
    have hδ_pos : 0 < δ := div_pos hε hM1_pos
    have hvC_mem : vC ∈ closure
        ((⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ : Submodule ℝ _) :
          Set C(S, ℝ)) := by
      rw [← Submodule.topologicalClosure_coe,
        MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule]
      trivial
    obtain ⟨g, hg_mem, hdist⟩ := Metric.mem_closure_iff.mp hvC_mem δ hδ_pos
    have hg0 : ∫ p : S, g p * v p ∂V = 0 := hiSup_le hg_mem
    have hpt (p : S) : (v p - g p) * v p ≤ δ * |v p| := by
      have hvg : |v p - g p| ≤ δ := by
        have hnorm : ‖(vC - g) p‖ ≤ ‖vC - g‖ := ContinuousMap.norm_coe_le_norm (vC - g) p
        rw [dist_eq_norm] at hdist
        simpa [vC, Real.norm_eq_abs] using hnorm.trans hdist.le
      calc (v p - g p) * v p ≤ |(v p - g p) * v p| := le_abs_self _
        _ = |v p - g p| * |v p| := abs_mul _ _
        _ ≤ δ * |v p| := mul_le_mul_of_nonneg_right hvg (abs_nonneg _)
    have hsub_eq : ∫ p : S, v p ^ 2 ∂V = ∫ p : S, (v p - g p) * v p ∂V := by
      rw [show (fun p : S ↦ (v p - g p) * v p) = fun p : S ↦ v p ^ 2 - g p * v p from
          funext fun p ↦ by ring,
        integral_sub hint_sq (hint_mul g), hg0, sub_zero]
    have hbound : ∫ p : S, v p ^ 2 ∂V ≤ δ * ∫ p : S, |v p| ∂V := by
      rw [hsub_eq, ← integral_const_mul]
      exact integral_mono ((hint_sq.sub (hint_mul g)).congr (Filter.Eventually.of_forall fun p ↦ by
        change v p ^ 2 - g p * v p = (v p - g p) * v p; ring)) (hint_abs.const_mul δ) hpt
    have hδε : δ * ∫ p : S, |v p| ∂V ≤ ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hM1_pos]
      nlinarith
    exact hbound.trans hδε
  have hsq_eq_zero : ∫ p : S, v p ^ 2 ∂V = 0 :=
    le_antisymm hsq_le_zero (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae : (fun p : S ↦ v p ^ 2) =ᵐ[V] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hsq_eq_zero
  have hpt0 : (fun p : S ↦ v p ^ 2) = 0 := ((hv.pow 2).ae_eq_iff_eq V continuous_zero).mp hae
  funext p
  exact sq_eq_zero_iff.mp (congrFun hpt0 p)

/-- **Lemma 3.1 (Kernel Trivialization of `L`, `main.tex:236–267`)**:
For every dimension `d + 1 ≥ 1` (`d : ℕ`), sectional curvature `K > 0`, and non-resonant parameters
`(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁`, every smooth function `u` on the round `(d + 1)`-sphere
`WithMetric (sphereCurvatureMetric d hK)` satisfying `fourthOrderOp (𝓡 (d + 1)) K k₁ k₂ u = 0`
vanishes identically (`u = 0`). -/
theorem eq_zero_of_fourthOrderOp_eq_zero (d : ℕ) {K : ℝ} (hK : 0 < K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hJ : (k₁, k₂) ∉ excludedResonanceSet K (d + 1))
    {u : WithMetric (sphereCurvatureMetric d hK) → ℝ}
    (hu : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ u)
    (hLu : ∀ z, fourthOrderOp (𝓡 (d + 1)) K k₁ k₂ u z = 0) : u = 0 := by
  let gS := sphereCurvatureMetric d hK
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ :=
    u ∘ WithMetric.toWithMetric gS
  have hv : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ v := hu.comp WithMetric.contMDiff_toWithMetric
  have huv : v ∘ WithMetric.ofWithMetric = u := by
    funext z
    simp [v]
  have hLv : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      K ^ 2 * laplaceBeltrami (𝓡 (d + 1)) (laplaceBeltrami (𝓡 (d + 1)) v) p +
        (shiftedParam K (d + 1) k₂ - k₁ + 4) * K * laplaceBeltrami (𝓡 (d + 1)) v p -
        k₁ * shiftedParam K (d + 1) k₂ * v p = 0 := fun p ↦ by
    have htr := fourthOrderOp_comp_ofWithMetric_sphereCurvatureMetric d hK k₁ k₂ hv
      (WithMetric.toWithMetric gS p)
    rw [huv, hLu, WithMetric.ofWithMetric_toWithMetric] at htr
    exact htr.symm
  have hv0 : v = 0 := eq_zero_of_forall_sphericalHarmonic_integral_eq_zero d hv.continuous
    fun ℓ Y hY ↦ integral_mul_eq_zero_of_fourthOrder_unitSphere d hK hk₁ hk₂ hJ hv hLv ℓ hY
  rw [← huv, hv0]
  rfl

private theorem multichoose_pos_of_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < n.multichoose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.multichoose_succ_succ]
    exact Nat.add_pos_right _ ih

private theorem multichoose_lt_add_two {n : ℕ} (hn : 2 ≤ n) (e : ℕ) :
    n.multichoose e < n.multichoose (e + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (m + 2).multichoose (e + 2) =
      (m + 1).multichoose (e + 2) + (m + 2).multichoose (e + 1) :=
    Nat.multichoose_succ_succ (m + 1) (e + 1)
  have h2 : (m + 2).multichoose (e + 1) =
      (m + 1).multichoose (e + 1) + (m + 2).multichoose e :=
    Nat.multichoose_succ_succ (m + 1) e
  have hpos : 0 < (m + 1).multichoose (e + 1) := multichoose_pos_of_pos (by omega) (e + 1)
  omega

/-- Every spherical-harmonic degree subspace on `S^{d+1} ⊂ ℝ^{d+2}` has strictly positive
dimension. -/
theorem finrank_sphericalHarmonicSubmodule_pos (d ℓ : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) ℓ) := by
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule]
  match ℓ with
  | 0 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]
    exact multichoose_pos_of_pos (by omega) 0
  | 1 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]
    exact multichoose_pos_of_pos (by omega) 1
  | e + 2 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two e, Fintype.card_fin]
    have hlt := multichoose_lt_add_two (n := d + 2) (by omega) e
    omega

/-- **Converse of Lemma 3.1 (`main.tex:266`)**:
Whenever `(k₁, k₂) ∈ excludedResonanceSet K (d + 1)` (`K > 0`), there exists a nonzero smooth
eigenfunction `u` in the kernel of `fourthOrderOp (𝓡 (d + 1)) K k₁ k₂` on
`WithMetric (sphereCurvatureMetric d hK)`. -/
theorem exists_nonzero_fourthOrderOp_eq_zero_of_mem_excludedResonanceSet
    (d : ℕ) {K : ℝ} (hK : 0 < K) {k₁ k₂ : ℝ}
    (hJ : (k₁, k₂) ∈ excludedResonanceSet K (d + 1)) :
    ∃ u : WithMetric (sphereCurvatureMetric d hK) → ℝ,
      ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ u ∧
        (∀ z, fourthOrderOp (𝓡 (d + 1)) K k₁ k₂ u z = 0) ∧ u ≠ 0 := by
  obtain ⟨hk₁, hk₂, _⟩ := (mem_excludedResonanceSet_iff).mp hJ
  obtain ⟨ℓ, hℓ⟩ :=
    (mem_excludedResonanceSet_iff_exists_charPoly_eq_zero hK (d + 1) hk₁ hk₂).mp hJ
  obtain ⟨⟨Y, hYmem⟩, hYne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (finrank_sphericalHarmonicSubmodule_pos d ℓ)
  refine ⟨(Y : _ → ℝ) ∘ WithMetric.ofWithMetric,
    (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hYmem).comp
      WithMetric.contMDiff_ofWithMetric,
    fun z ↦ ?_, ?_⟩
  · rw [fourthOrderOp_sphericalHarmonic d ℓ hK k₁ k₂ hYmem z, hℓ, zero_mul]
  · intro hu0
    apply hYne
    ext p
    have hp := congrFun hu0 (WithMetric.toWithMetric (sphereCurvatureMetric d hK) p)
    simpa only [Function.comp_apply, WithMetric.ofWithMetric_toWithMetric, Pi.zero_apply,
      Submodule.coe_zero, ContinuousMap.coe_zero] using hp

/-- **Exact equivalence of Lemma 3.1 (`main.tex:266`)**:
For `K > 0` and `(k₁, k₂) ∈ ℝ⁺ × ℝ⁺`, the smooth kernel of `fourthOrderOp (𝓡 (d + 1)) K k₁ k₂`
on `S^{d+1}(1 / √K)` is trivial if and only if `(k₁, k₂) ∉ excludedResonanceSet K (d + 1)`. -/
theorem ker_fourthOrderOp_eq_zero_iff_notMem_excludedResonanceSet
    (d : ℕ) {K : ℝ} (hK : 0 < K) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (∀ u : WithMetric (sphereCurvatureMetric d hK) → ℝ,
       ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ u →
       (∀ z, fourthOrderOp (𝓡 (d + 1)) K k₁ k₂ u z = 0) → u = 0) ↔
      (k₁, k₂) ∉ excludedResonanceSet K (d + 1) := by
  refine ⟨fun hker hJ ↦ ?_, fun hJ u hu hLu ↦
    eq_zero_of_fourthOrderOp_eq_zero d hK hk₁ hk₂ hJ hu hLu⟩
  obtain ⟨u, hu, hLu, hune⟩ :=
    exists_nonzero_fourthOrderOp_eq_zero_of_mem_excludedResonanceSet d hK hJ
  exact hune (hker u hu hLu)

end KernelTrivialization

/-! ### 4. Concrete Spectral Resonance and Sub-Threshold Non-Resonance Witnesses -/

section ResonanceWitnesses

/-- The `ℓ = 1` gradient-ansatz curve `k₁ = (d + 1) K (4 - K - k₂) / (K + k₂)` from
`CounterexamplesAndSharpness.lean` lies on the `ℓ = 1` branch of `excludedResonanceSet K (d + 1)`
whenever `0 < K`, `0 < k₂`, and `K + k₂ < 4`. -/
theorem l1_branch_mem_excludedResonanceSet (d : ℕ) {K k₂ : ℝ} (hK : 0 < K) (hk₂ : 0 < k₂)
    (hlt : K + k₂ < 4) :
    ((((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂)), k₂) ∈ excludedResonanceSet K (d + 1) := by
  have hKk₂ : 0 < K + k₂ := add_pos hK hk₂
  have hd_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hk₁_pos : 0 < ((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂) :=
    div_pos (mul_pos (mul_pos hd_pos hK) (by linarith)) hKk₂
  refine ⟨hk₁_pos, hk₂, 1, ?_⟩
  rw [sphereLaplacianEig_def]
  have hμ : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) - 1) = (d + 1 : ℝ) := by
    push_cast; ring
  rw [hμ]
  have hne1 : K + k₂ ≠ 0 := hKk₂.ne'
  have hne2 : ((d + 1 : ℝ) * K * (4 - K - k₂)) / (K + k₂) + K * (d + 1 : ℝ) ≠ 0 := by
    positivity
  field_simp [hne1, hne2]
  push_cast
  ring

/-- On the unit celestial 2-sphere (`K = 1, d = 2`), `(k₁, k₂) = (2, 1)` lies on the `ℓ = 1`
branch of `excludedResonanceSet 1 2`. -/
theorem celestial_two_one_mem_excludedResonanceSet :
    ((2 : ℝ), (1 : ℝ)) ∈ excludedResonanceSet 1 2 := by
  refine ⟨by norm_num, by norm_num, 1, ?_⟩
  rw [sphereLaplacianEig_def]
  norm_num

/-- On the unit celestial 2-sphere (`K = 1, d = 2`), `(k₁, k₂) = (10, 2)` belongs to the valid
non-resonant domain `(ℝ⁺ × ℝ⁺) \ 𝕁` while sitting strictly below the `4 ≤ K + k₂` Bochner
threshold (`1 + 2 = 3 < 4`). -/
theorem subthreshold_ten_two_notMem_excludedResonanceSet :
    ((10 : ℝ), (2 : ℝ)) ∉ excludedResonanceSet 1 2 := by
  rintro ⟨_, _, ℓ, hℓ⟩
  rw [sphereLaplacianEig_def] at hℓ
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ) with rfl | rfl | h2
  · norm_num at hℓ
  · norm_num at hℓ
  · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h2
    set μ : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + ((2 : ℕ) : ℝ) - 1)
    have hμ6 : 6 ≤ μ := by
      dsimp only [μ]
      push_cast
      nlinarith
    have hden : 0 < (10 : ℝ) + 1 * μ := by linarith
    have hfrac : 4 * 1 * μ / (10 + 1 * μ) < 4 := (div_lt_iff₀ hden).mpr (by linarith)
    linarith

end ResonanceWitnesses

end Papers.arxiv_2501_07506

end
