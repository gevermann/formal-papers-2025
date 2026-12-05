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

public import Papers.arxiv_2501_07506.CounterexamplesAndSharpness
public import Papers.arxiv_2501_07506.SpectralKernel
public import Papers.arxiv_2501_07506.VectorFieldBochner

import PaperLib.Geometry.Riemannian.BonnetMyers
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Trivialization of the Harmonic–Divgrad PDE System on Spheres and Positive Space Forms

This module establishes the headline trivialization theorems of Section 3.1 of Federico Manzoni,
*"On the solution of the harmonic-divgrad PDEs system"* (`arXiv:2501.07506v2`), under standard
Lean axioms, together with supplementary Bochner–Yano energy results:

1. **Theorem 3.1 — Trivialization on `S^d` (`trivialization_of_sphereCurvatureMetric`)**:
   On the canonical round `(d + 1)`-sphere `S^{d+1}(1 / √K)` (`d : ℕ`, `K > 0`), for every
   non-resonant parameter pair `(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁` (`excludedResonanceSet K (d + 1)`),
   every smooth solution `(f, X)` of `IsRiemannianHarmonicDivGradSolution` vanishes identically
   (`f = 0 ∧ X = 0`) — proved directly by combining Proposition 3.1
   (`fourthOrder_sub_divergence_eq`), Lemma 3.1 (`eq_zero_of_fourthOrderOp_eq_zero`), and the
   post-identification energy argument (`eq_zero_of_scalar_eq_divergence`).
2. **Theorem 3.2 — Trivialization on positive-curvature space forms
   (`trivialization_of_positive_spaceForm`, `trivialization_of_positive_spaceForm_finrank`,
   `trivialization_of_positive_spaceForm_pseudo`)**:
   On any connected, boundaryless `d`-dimensional (`2 ≤ d`) space form `(M, g)` of constant
   sectional curvature `K > 0`, for every `(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁` (`excludedResonanceSet K d`),
   `(f = 0, X = 0)` is the unique smooth solution — proved along the Killing–Hopf lifting and
   covering-descent architecture (`main.tex:398–463`).
3. **Supplementary Bochner–Yano energy trivialization (`4 ≤ K + k₂`) and `k₁ = 0` classification**:
   - `trivialization_of_sphereCurvatureMetric_of_four_le` and
     `trivialization_of_positive_spaceForm_via_bonnetMyers`: independent Bonnet–Myers / Bochner
     proof of `f = 0 ∧ X = 0` whenever `0 < k₁` and `4 ≤ K + k₂` (requiring neither connectedness,
     `0 < k₂`, nor `(k₁, k₂) ∉ 𝕁`).
   - `const_and_vec_eq_zero_of_positive_spaceForm_k₁_zero`: when `k₁ = 0` and `4 < K + k₂`, every
     smooth solution on a connected positive-curvature space form has `X = 0` and constant `f`.
4. **Concrete joint non-vacuity witnesses**:
   - `nonvacuity_celestial_sphere_subthreshold`: unit 2-sphere `S²` (`K = 1, d = 2`) at the
     sub-threshold non-resonant point `(k₁, k₂) = (10, 2) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁` (`K + k₂ = 3 < 4`).
   - `nonvacuity_celestial_sphere_curvature_five` and `nonvacuity_celestial_sphere_curvature_four`:
     supplementary Bochner witnesses at `k₂ = 0` on `S²(1 / √5)` and `S²(1 / 2)`.

## Main declarations

- `Papers.«arxiv-2501.07506».trivialization_of_sphereCurvatureMetric`
- `Papers.«arxiv-2501.07506».trivialization_of_positive_spaceForm_finrank`
- `Papers.«arxiv-2501.07506».trivialization_of_positive_spaceForm`
- `Papers.«arxiv-2501.07506».trivialization_of_positive_spaceForm_pseudo`
- `Papers.«arxiv-2501.07506».trivialization_of_sphereCurvatureMetric_of_four_le`
- `Papers.«arxiv-2501.07506».trivialization_of_positive_spaceForm_via_bonnetMyers`
- `Papers.«arxiv-2501.07506».const_and_vec_eq_zero_of_positive_spaceForm_k₁_zero`
- `Papers.«arxiv-2501.07506».nonvacuity_celestial_sphere_subthreshold`
- `Papers.«arxiv-2501.07506».nonvacuity_celestial_sphere_curvature_five`
- `Papers.«arxiv-2501.07506».nonvacuity_celestial_sphere_curvature_four`

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`):
  - Theorem 3.1 (`main.tex:289–393`, `\label{trivsys}`):
    `trivialization_of_sphereCurvatureMetric`.
  - Theorem 3.2 (`main.tex:395–463`, `\label{trivsysext}`):
    `trivialization_of_positive_spaceForm`, `trivialization_of_positive_spaceForm_finrank`,
    `trivialization_of_positive_spaceForm_pseudo`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative Function Manifold Metric Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

universe u

section SphereAndSpaceFormTrivialization

/-- **Theorem 3.1 (Trivialization on `S^{d+1}`, `main.tex:289–393`)**:
For every `d : ℕ` (dimension `d + 1 ≥ 1`), sectional curvature `K > 0`, and non-resonant parameters
`(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁` (`0 < k₁`, `0 < k₂`, `(k₁, k₂) ∉ excludedResonanceSet K (d + 1)`),
every smooth solution `(f, X)` of `IsRiemannianHarmonicDivGradSolution` on the round
`(d + 1)`-sphere `WithMetric (sphereCurvatureMetric d hK)` vanishes (`f = 0 ∧ X = 0`). -/
theorem trivialization_of_sphereCurvatureMetric
    (d : ℕ) {K : ℝ} (hK : 0 < K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hJ : (k₁, k₂) ∉ excludedResonanceSet K (d + 1))
    {f : WithMetric (sphereCurvatureMetric d hK) → ℝ}
    {X : Π p : WithMetric (sphereCurvatureMetric d hK), TangentSpace (𝓡 (d + 1)) p} :
    let _ : T2Space (WithMetric (sphereCurvatureMetric d hK)) :=
      (WithMetric.homeomorph (sphereCurvatureMetric d hK)).isEmbedding.t2Space
    IsRiemannianHarmonicDivGradSolution (𝓡 (d + 1)) k₁ k₂ f X →
      f = 0 ∧ X = 0 := by
  intro _ hsol
  let gS := sphereCurvatureMetric d hK
  let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature d hK
  have _ : CompactSpace (WithMetric gS) := (WithMetric.homeomorph gS).symm.compactSpace
  have hSF : IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K :=
    isSpaceForm_sphereRoundMetricOfRadius d hK
  have hdiv_sm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (divergence (𝓡 (d + 1)) X) :=
    contMDiff_divergence (I := 𝓡 (d + 1)) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      hsol.contMDiff_vec
  have hsub_zero : (fun z ↦ f z - divergence (𝓡 (d + 1)) X z) = 0 :=
    eq_zero_of_fourthOrderOp_eq_zero d hK hk₁ hk₂ hJ (hsol.contMDiff_scalar.sub hdiv_sm)
      (hsol.fourthOrder_sub_divergence_eq hSF.hasConstantSectionalCurvature)
  have heq : ∀ z, f z = divergence (𝓡 (d + 1)) X z := fun z ↦
    sub_eq_zero.mp (congrFun hsub_zero z)
  exact hsol.eq_zero_of_scalar_eq_divergence (K := K) hk₁.le hk₂.le (Or.inl hk₂) heq

/-- **Theorem 3.2 (Trivialization on positive-curvature space forms, `finrank = d + 1` form)**:
Let `(M, g)` be a connected, boundaryless `(d + 1)`-dimensional (`1 ≤ d`, so dimension `≥ 2`) space
form of constant sectional curvature `K > 0`. For every `(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁`
(`excludedResonanceSet K (d + 1)`), `(f = 0, X = 0)` is the unique smooth solution of
`IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X`, proved via the Killing–Hopf universal Riemannian
covering `proj : S^{d+1}(1 / √K) → M` (`main.tex:398–463`). -/
theorem trivialization_of_positive_spaceForm_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {K : ℝ} (hK : 0 < K) (hM : IsSpaceForm I M K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hJ : (k₁, k₂) ∉ excludedResonanceSet K (d + 1))
    {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    f = 0 ∧ X = 0 := by
  obtain ⟨M', _, _, _, _, _, _, _, _, _, proj, -, hsurj, hloc, -, ⟨Φ⟩⟩ :=
    killingHopf_pos hd hdim hK hM
  let gS := sphereCurvatureMetric d hK
  let _ : T2Space (WithMetric gS) := (WithMetric.homeomorph gS).isEmbedding.t2Space
  let Φ' : RiemannianIsometry (𝓡 (d + 1)) I (WithMetric gS) M' := Φ
  have hsol_M' : IsRiemannianHarmonicDivGradSolution I k₁ k₂ (f ∘ proj) (mpullback I I proj X) :=
    hsol.pullback_of_isLocalRiemannianIsometry hloc
  have hsol_S : IsRiemannianHarmonicDivGradSolution (𝓡 (d + 1)) k₁ k₂
      ((f ∘ proj) ∘ Φ') (mpullback (𝓡 (d + 1)) I Φ' (mpullback I I proj X)) :=
    hsol_M'.pullback_of_isLocalRiemannianIsometry Φ'.isLocalRiemannianIsometry
  obtain ⟨hfS, hXS⟩ := trivialization_of_sphereCurvatureMetric d hK hk₁ hk₂ hJ hsol_S
  obtain ⟨hfM', hXM'⟩ := IsRiemannianHarmonicDivGradSolution.eq_zero_of_surjective
    Φ'.isLocalRiemannianIsometry Φ'.surjective hfS hXS
  exact IsRiemannianHarmonicDivGradSolution.eq_zero_of_surjective hloc hsurj hfM' hXM'

/-- **Theorem 3.2 (Trivialization on a `d`-dimensional positive-curvature space form,
`main.tex:395–463`)**:
Let `(M, g)` be a connected, boundaryless `d`-dimensional (`2 ≤ d`) space form of constant
sectional curvature `K > 0`, and let `(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁` (`excludedResonanceSet K d`).
Then the harmonic–divgrad PDE system admits only the trivial smooth solution `f = 0` and
`X = 0`. -/
theorem trivialization_of_positive_spaceForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 2 ≤ d) (hdim : Module.finrank ℝ E = d)
    {K : ℝ} (hK : 0 < K) (hM : IsSpaceForm I M K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hJ : (k₁, k₂) ∉ excludedResonanceSet K d)
    {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    f = 0 ∧ X = 0 := by
  have hd' : 1 ≤ d - 1 := by omega
  have hdim' : Module.finrank ℝ E = (d - 1) + 1 := by omega
  have hJ' : (k₁, k₂) ∉ excludedResonanceSet K ((d - 1) + 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using hJ
  exact trivialization_of_positive_spaceForm_finrank hd' hdim' hK hM hk₁ hk₂ hJ' hsol

/-- **Theorem 3.2 for the pseudo-Riemannian harmonic–divgrad system (`IsHarmonicDivGradSolution`)**:
On a connected, boundaryless `d`-dimensional (`2 ≤ d`) positive-curvature space form `(M, g)` with
its bundled Riemannian metric `ofRiemannianBundle I M` and Levi-Civita connection
`leviCivitaConnection I M`, if `(k₁, k₂) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁`, then every solution of
`IsHarmonicDivGradSolution` satisfies `f = 0 ∧ X = 0`. -/
theorem trivialization_of_positive_spaceForm_pseudo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 2 ≤ d) (hdim : Module.finrank ℝ E = d)
    {K : ℝ} (hK : 0 < K) (hM : IsSpaceForm I M K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hJ : (k₁, k₂) ∉ excludedResonanceSet K d)
    {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsHarmonicDivGradSolution (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      (leviCivitaConnection I M) k₁ k₂ f X) :
    f = 0 ∧ X = 0 :=
  trivialization_of_positive_spaceForm hd hdim hK hM hk₁ hk₂ hJ
    ((isHarmonicDivGradSolution_ofRiemannianBundle_iff k₁ k₂ f X).mp hsol)

end SphereAndSpaceFormTrivialization

/-! ### Supplementary Bochner–Yano Energy Trivialization (`4 ≤ K + k₂`) and `k₁ = 0` Regime -/

section BochnerEnergySupplementary

private theorem ricciTensor_ge_of_hasConstantSectionalCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {K : ℝ} (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K)
    (x : M) (v : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x v v := by
  have hRic :=
    (hK.hasSectionalCurvatureAt x).ricciTensor_eq (torsion_leviCivitaConnection_eq_zero I)
  have hv : (leviCivitaConnection I M).ricciTensor x v v =
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 := by
    simpa [TauCeti.finrank_tangentSpace, real_inner_self_eq_norm_sq] using
      LinearMap.congr_fun (LinearMap.congr_fun hRic v) v
  exact hv.ge

/-- **Supplementary Bochner–Yano sphere trivialization (`4 ≤ K + k₂`)**:
On `S^{d+1}(1 / √K)` (`1 ≤ d`, `0 < K`), whenever `0 < k₁` and `4 ≤ K + k₂`, every smooth solution
vanishes identically (`f = 0 ∧ X = 0`) without requiring `0 < k₂` or `(k₁, k₂) ∉ 𝕁`. -/
theorem trivialization_of_sphereCurvatureMetric_of_four_le
    {d : ℕ} (hd : 1 ≤ d) {K : ℝ} (hK : 0 < K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hKk₂ : 4 ≤ K + k₂)
    {f : WithMetric (sphereCurvatureMetric d hK) → ℝ}
    {X : Π p : WithMetric (sphereCurvatureMetric d hK), TangentSpace (𝓡 (d + 1)) p} :
    let _ : T2Space (WithMetric (sphereCurvatureMetric d hK)) :=
      (WithMetric.homeomorph (sphereCurvatureMetric d hK)).isEmbedding.t2Space
    IsRiemannianHarmonicDivGradSolution (𝓡 (d + 1)) k₁ k₂ f X →
      f = 0 ∧ X = 0 := by
  intro _ hsol
  let gS := sphereCurvatureMetric d hK
  let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature d hK
  have hSF : IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K :=
    isSpaceForm_sphereRoundMetricOfRadius d hK
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact hsol.eq_zero_of_ricci_ge hdim
    (ricciTensor_ge_of_hasConstantSectionalCurvature hSF.hasConstantSectionalCurvature)
    hk₁ (by linarith)

/-- **Supplementary intrinsic trivialization via Bonnet–Myers (`4 ≤ K + k₂`)**:
Every complete `d`-dimensional (`2 ≤ d`) Riemannian manifold of constant sectional curvature
`K > 0` (without assuming connectedness, `0 < k₂`, or `(k₁, k₂) ∉ 𝕁`) is compact by
Bonnet–Myers, so the Ricci-bounded master $L^2$ energy inequality forces `f = 0 ∧ X = 0` whenever
`0 < k₁` and `4 ≤ K + k₂`. -/
theorem trivialization_of_positive_spaceForm_via_bonnetMyers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 2 ≤ d) (hdim : Module.finrank ℝ E = d)
    {K : ℝ} (hK : 0 < K) (hM : IsSpaceForm I M K)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hKk₂ : 4 ≤ K + k₂)
    {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) :
    f = 0 ∧ X = 0 := by
  have _ : IsRiemannianManifold I M := hM.isRiemannianManifold
  have _ : CompleteSpace M := hM.completeSpace
  have hdim2 : 2 ≤ Module.finrank ℝ E := by omega
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : CompactSpace M :=
    (TauCeti.Manifold.compactSpace_of_completeSpace_of_sectionalCurvature_ge hdim2 hK
      fun x u v huv ↦
        ((hM.hasConstantSectionalCurvature.hasSectionalCurvatureAt x).sectionalCurvature_eq
          u v huv).ge).1
  exact hsol.eq_zero_of_ricci_ge hdim2
    (ricciTensor_ge_of_hasConstantSectionalCurvature hM.hasConstantSectionalCurvature)
    hk₁ (by linarith)

/-- **Supplementary classification of `k₁ = 0` solutions when `4 < K + k₂`**:
On a connected, boundaryless `d`-dimensional (`2 ≤ d`) space form `(M, g)` of constant sectional
curvature `K > 0` with `4 < K + k₂`, every smooth solution `(f, X)` at `k₁ = 0` satisfies `X = 0`
and has constant scalar component `f` (`∃ c : ℝ, f = fun _ ↦ c`), matching
`isRiemannianHarmonicDivGradSolution_const_zero`. -/
theorem const_and_vec_eq_zero_of_positive_spaceForm_k₁_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 2 ≤ d) (hdim : Module.finrank ℝ E = d)
    {K : ℝ} (hK : 0 < K) (hM : IsSpaceForm I M K)
    {k₂ : ℝ} (hKk₂ : 4 < K + k₂)
    {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I 0 k₂ f X) :
    (∃ c : ℝ, f = fun _ ↦ c) ∧ X = 0 := by
  have _ : IsRiemannianManifold I M := hM.isRiemannianManifold
  have _ : CompleteSpace M := hM.completeSpace
  have hdim2 : 2 ≤ Module.finrank ℝ E := by omega
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : CompactSpace M :=
    (TauCeti.Manifold.compactSpace_of_completeSpace_of_sectionalCurvature_ge hdim2 hK
      fun x u v huv ↦
        ((hM.hasConstantSectionalCurvature.hasSectionalCurvatureAt x).sectionalCurvature_eq
          u v huv).ge).1
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨hX0, hgrad0⟩ := hsol.vec_eq_zero_and_mgradient_eq_zero_of_ricci_ge hdim2
    (ricciTensor_ge_of_hasConstantSectionalCurvature hM.hasConstantSectionalCurvature)
    le_rfl (by linarith)
  have hlap0 : ∀ x : M, laplaceBeltrami I f x = 0 := fun x ↦ by
    rw [laplaceBeltrami_def, hgrad0, divergence_zero]
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  refine ⟨⟨f x₀, funext fun x ↦ ?_⟩, hX0⟩
  exact TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero
    (hsol.contMDiff_scalar.of_le (by simp)) hlap0 x x₀

/-- **Joint intended-domain non-vacuity witness on unit `S²` in the sub-threshold regime**:
On `M = WithMetric (sphereCurvatureMetric 1 one_pos)` (`d = 2`, `K = 1 > 0`) at
`(k₁, k₂) = (10, 2) ∈ (ℝ⁺ × ℝ⁺) \ 𝕁` (where `K + k₂ = 3 < 4`), all hypotheses of Theorems 3.1
and 3.2 hold simultaneously, `(0, 0)` solves the system, and every smooth solution satisfies
`f = 0 ∧ X = 0`. -/
theorem nonvacuity_celestial_sphere_subthreshold :
    let hK : (0 : ℝ) < 1 := one_pos
    let gS := sphereCurvatureMetric 1 hK
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature 1 hK
    let _ : T2Space (WithMetric gS) := (WithMetric.homeomorph gS).isEmbedding.t2Space
    let _ : ConnectedSpace (WithMetric gS) := connectedSpace_sphereCurvatureMetric 1 hK
    IsSpaceForm (𝓡 2) (WithMetric gS) 1 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      ((10 : ℝ), (2 : ℝ)) ∉ excludedResonanceSet 1 2 ∧
      IsRiemannianHarmonicDivGradSolution (𝓡 2) (M := WithMetric gS) 10 2 0 0 ∧
      ∀ (f : WithMetric gS → ℝ) (X : Π p : WithMetric gS, TangentSpace (𝓡 2) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 2) 10 2 f X → f = 0 ∧ X = 0 := by
  intro hK gS _ _ _
  have hSF : IsSpaceForm (𝓡 2) (WithMetric gS) 1 := isSpaceForm_sphereRoundMetricOfRadius 1 hK
  refine ⟨hSF, finrank_euclideanSpace_fin, subthreshold_ten_two_notMem_excludedResonanceSet,
    isRiemannianHarmonicDivGradSolution_zero 10 2, fun f X hsol ↦ ?_⟩
  exact trivialization_of_positive_spaceForm (d := 2) (k₁ := 10) (k₂ := 2) (by norm_num)
    finrank_euclideanSpace_fin hK hSF (by norm_num) (by norm_num)
    subthreshold_ten_two_notMem_excludedResonanceSet hsol

/-- **Supplementary Bochner non-vacuity witness on `S²(1 / √5)` (`k₂ = 0`)**:
With `d = 2`, `K = 5 > 0`, `k₁ = 1 > 0`, `k₂ = 0` (`K + k₂ = 5 ≥ 4`), every smooth solution
satisfies `f = 0 ∧ X = 0`. -/
theorem nonvacuity_celestial_sphere_curvature_five (hK : (0 : ℝ) < 5 := by norm_num) :
    let gS := sphereCurvatureMetric 1 hK
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature 1 hK
    let _ : T2Space (WithMetric gS) := (WithMetric.homeomorph gS).isEmbedding.t2Space
    let _ : ConnectedSpace (WithMetric gS) := connectedSpace_sphereCurvatureMetric 1 hK
    IsSpaceForm (𝓡 2) (WithMetric gS) 5 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      IsRiemannianHarmonicDivGradSolution (𝓡 2) (M := WithMetric gS) 1 0 0 0 ∧
      ∀ (f : WithMetric gS → ℝ) (X : Π p : WithMetric gS, TangentSpace (𝓡 2) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 2) 1 0 f X → f = 0 ∧ X = 0 := by
  intro gS _ _ _
  have hSF : IsSpaceForm (𝓡 2) (WithMetric gS) 5 := isSpaceForm_sphereRoundMetricOfRadius 1 hK
  refine ⟨hSF, finrank_euclideanSpace_fin, isRiemannianHarmonicDivGradSolution_zero 1 0,
    fun f X hsol ↦ ?_⟩
  exact trivialization_of_positive_spaceForm_via_bonnetMyers (d := 2) (k₁ := 1) (k₂ := 0)
    (by norm_num) finrank_euclideanSpace_fin hK hSF (by norm_num) (by norm_num) hsol

/-- **Supplementary Bochner borderline non-vacuity witness at `K + k₂ = 4` on `S²(1 / 2)`**:
With `d = 2`, `K = 4`, `k₁ = 1 > 0`, and `k₂ = 0` (`K + k₂ = 4`), every smooth solution still
satisfies `f = 0 ∧ X = 0`. -/
theorem nonvacuity_celestial_sphere_curvature_four (hK : (0 : ℝ) < 4 := by norm_num) :
    let gS := sphereCurvatureMetric 1 hK
    let _ : MetricSpace (WithMetric gS) := metricSpaceSphereCurvature 1 hK
    let _ : T2Space (WithMetric gS) := (WithMetric.homeomorph gS).isEmbedding.t2Space
    let _ : ConnectedSpace (WithMetric gS) := connectedSpace_sphereCurvatureMetric 1 hK
    IsSpaceForm (𝓡 2) (WithMetric gS) 4 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      IsRiemannianHarmonicDivGradSolution (𝓡 2) (M := WithMetric gS) 1 0 0 0 ∧
      ∀ (f : WithMetric gS → ℝ) (X : Π p : WithMetric gS, TangentSpace (𝓡 2) p),
        IsRiemannianHarmonicDivGradSolution (𝓡 2) 1 0 f X → f = 0 ∧ X = 0 := by
  intro gS _ _ _
  have hSF : IsSpaceForm (𝓡 2) (WithMetric gS) 4 := isSpaceForm_sphereRoundMetricOfRadius 1 hK
  refine ⟨hSF, finrank_euclideanSpace_fin, isRiemannianHarmonicDivGradSolution_zero 1 0,
    fun f X hsol ↦ ?_⟩
  exact trivialization_of_positive_spaceForm_via_bonnetMyers (d := 2) (k₁ := 1) (k₂ := 0)
    (by norm_num) finrank_euclideanSpace_fin hK hSF (by norm_num) (by norm_num) hsol

end BochnerEnergySupplementary

end Papers.arxiv_2501_07506

end
