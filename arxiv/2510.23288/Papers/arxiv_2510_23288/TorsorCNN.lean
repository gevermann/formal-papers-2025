module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiyuan Li, Shreya Arya, Robert Ghrist,
   "Learning from Frustration: Torsor CNNs on Graphs", arXiv:2510.23288 (v1),
   https://arxiv.org/abs/2510.23288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.RepresentationTheory.Intertwining
public import Papers.arxiv_2510_23288.FeatureFields

/-!
# Torsor Convolutional Layers and Equivariant Nonlinearities

Formalization in Lean 4 under standard Lean axioms of Section 4.2 and Appendix B.3 of Li, Arya, and
Ghrist (`arXiv:2510.23288v1`): $G$-equivariant linear intertwiners
(`Representation.IsIntertwiningMap`, `Representation.IntertwiningMap`), weighted Torsor Convolution
Layers $\Phi : F_{\mathrm{in}}^V \to F_{\mathrm{out}}^V$ on locally finite graphs, preservation of
global sections (feature-synchronized assignments), gauge equivariance under local gauge
transformations $\gamma : V \to G$, and equivariant nonlinear activation layers (pointwise
activations for `Representation.leftRegular`, norm-based and unit-norm activations for orthogonal
representations, tensor-product nonlinearities, and gated nonlinearities).

## Main declarations

* **Intertwiners and edge weights**:
  `Papers.arxiv_2510_23288.isIntertwiningMap_trivial`,
  `Papers.arxiv_2510_23288.EdgeWeight`,
  `Papers.arxiv_2510_23288.EdgeWeight.unit`,
  `Papers.arxiv_2510_23288.neighborDart`,
  `Papers.arxiv_2510_23288.vertexWeightSum`,
  `Papers.arxiv_2510_23288.vertexWeightSum_eq_zero_iff_isIsolated`.
* **Torsor convolution layer (`def:torsor_conv_layer`, `prop:gauge-eq-tor`)**:
  `Papers.arxiv_2510_23288.torsorConvApply`,
  `Papers.arxiv_2510_23288.torsorConvLayer`,
  `Papers.arxiv_2510_23288.torsorConvLayer_of_isIsolated`,
  `Papers.arxiv_2510_23288.torsorConvLayer_of_isFeatureSynchronized`,
  `Papers.arxiv_2510_23288.torsorConvLayer_preserves_sync`,
  `Papers.arxiv_2510_23288.torsorConvLayer_intertwiningMap_preserves_sync`,
  `Papers.arxiv_2510_23288.torsorConvLayer_gaugeEquivariant`,
  `Papers.arxiv_2510_23288.torsorConvLayer_intertwiningMap_gaugeEquivariant`.
* **Equivariant nonlinearities**:
  `Papers.arxiv_2510_23288.IsEquivariantNonlinearity`,
  `Papers.arxiv_2510_23288.isEquivariantNonlinearity_def`,
  `Papers.arxiv_2510_23288.torsorConvNonlinear_gaugeEquivariant`,
  `Papers.arxiv_2510_23288.torsorConvNonlinear_preserves_sync`,
  `Papers.arxiv_2510_23288.pointwiseActivationLeftRegular`,
  `Papers.arxiv_2510_23288.pointwiseActivationLeftRegular_isEquivariant`,
  `Papers.arxiv_2510_23288.reluLeftRegular_isEquivariant`,
  `Papers.arxiv_2510_23288.normBasedActivation`,
  `Papers.arxiv_2510_23288.normBasedActivation_isEquivariant`,
  `Papers.arxiv_2510_23288.unitNormActivation`,
  `Papers.arxiv_2510_23288.unitNormActivation_zero`,
  `Papers.arxiv_2510_23288.norm_unitNormActivation`,
  `Papers.arxiv_2510_23288.unitNormActivation_isEquivariant`,
  `Papers.arxiv_2510_23288.tensorSquareActivation`,
  `Papers.arxiv_2510_23288.tensorSquareActivation_isEquivariant`,
  `Papers.arxiv_2510_23288.tensorProductActivation_isEquivariant`,
  `Papers.arxiv_2510_23288.gatedActivation`,
  `Papers.arxiv_2510_23288.gatedActivation_isEquivariant`.
* **Non-vacuity witness**:
  `Papers.arxiv_2510_23288.torsorConvLayer_witness_nontrivial`.

## Source correspondence

* Daiyuan Li, Shreya Arya, Robert Ghrist, "Learning from Frustration: Torsor CNNs on Graphs",
  arXiv:2510.23288 (v1):
  - Torsor Convolution Layer (`def:torsor_conv_layer`, Section 4.2).
  - Global sections preserved (Remark following `def:torsor_conv_layer`, Section 4.2).
  - Gauge equivariance of Torsor Convolution Layers (`prop:gauge-eq-tor`, `app:proof of cnn layer`).
  - Equivariant nonlinearities for regular, orthogonal, tensor-product, and gated
    representations (Remark on equivariant nonlinearities, Section 4.2).

## Formalization notes

None.
-/

public section

universe u x y z₁ z₂ z₃

open scoped Sym2 TensorProduct
open PaperLib

namespace Papers.arxiv_2510_23288

/-! ### Representation Intertwiners and Edge Weights -/

section IntertwinerAndWeights

/-- Every `k`-linear map `K : F_in →ₗ[k] F_out` is a `G`-equivariant intertwining map between
the trivial representations on `F_in` and `F_out`. -/
theorem isIntertwiningMap_trivial
    {k : Type y} {G : Type x} {F_in : Type z₁} {F_out : Type z₂}
    [Semiring k] [Monoid G] [AddCommMonoid F_in] [Module k F_in]
    [AddCommMonoid F_out] [Module k F_out]
    (K : F_in →ₗ[k] F_out) :
    Representation.IsIntertwiningMap
      (Representation.trivial k G F_in) (Representation.trivial k G F_out) K :=
  ⟨fun _ _ ↦ rfl⟩

/-- An edge weight assignment `w : X.Dart → k` on a simple graph `X`, assigning weight
`w ⟨(u, v), h⟩` to each oriented adjacency `(u, v)`. -/
@[nolint defsWithUnderscore]
abbrev EdgeWeight {V : Type u} (X : SimpleGraph V) (k : Type y) : Type _ :=
  X.Dart → k

namespace EdgeWeight

/-- Default unit edge weights `w_{uv} ≡ 1`. -/
@[expose, nolint defsWithUnderscore]
def unit {V : Type u} (X : SimpleGraph V) (k : Type y) [One k] : EdgeWeight X k :=
  fun _ ↦ 1

@[simp]
theorem unit_apply {V : Type u} (X : SimpleGraph V) (k : Type y) [One k] (d : X.Dart) :
    unit X k d = 1 :=
  rfl

end EdgeWeight

/-- The incoming dart `(u, v)` for a neighbor `u ∈ X.neighborFinset v`. -/
@[expose, nolint defsWithUnderscore]
def neighborDart {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    (v : V) (u : X.neighborFinset v) : X.Dart :=
  ⟨(u.1, v), ((X.mem_neighborFinset v u.1).mp u.2).symm⟩

@[simp]
theorem neighborDart_fst {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    (v : V) (u : X.neighborFinset v) :
    (neighborDart X v u).fst = u.1 :=
  rfl

@[simp]
theorem neighborDart_snd {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    (v : V) (u : X.neighborFinset v) :
    (neighborDart X v u).snd = v :=
  rfl

/-- The normalization sum $c_v := \sum_{u \sim v} w_{uv}$ at a vertex `v : V` in a locally
finite simple graph `X`. -/
@[expose, nolint defsWithUnderscore]
def vertexWeightSum {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    {k : Type y} [AddCommMonoid k] (w : EdgeWeight X k) (v : V) : k :=
  ∑ u ∈ (X.neighborFinset v).attach, w (neighborDart X v u)

/-- Definitional characterization of `vertexWeightSum`. -/
theorem vertexWeightSum_def {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    {k : Type y} [AddCommMonoid k] (w : EdgeWeight X k) (v : V) :
    vertexWeightSum X w v = ∑ u ∈ (X.neighborFinset v).attach, w (neighborDart X v u) :=
  rfl

/-- At an isolated vertex `v`, the normalization weight sum `vertexWeightSum X w v` vanishes. -/
theorem vertexWeightSum_eq_zero_of_isIsolated {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    {k : Type y} [AddCommMonoid k] (w : EdgeWeight X k) {v : V} (hv : X.IsIsolated v) :
    vertexWeightSum X w v = 0 :=
  Finset.sum_eq_zero fun u _ ↦ False.elim (hv u.1 ((X.mem_neighborFinset v u.1).mp u.2))

/-- For strictly positive edge weights on a locally finite graph, the normalization sum at a
non-isolated vertex is strictly positive. -/
theorem vertexWeightSum_pos_of_not_isIsolated {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    {k : Type y} [AddCommMonoid k] [PartialOrder k] [IsOrderedCancelAddMonoid k]
    (w : EdgeWeight X k) (hw : ∀ d : X.Dart, 0 < w d)
    {v : V} (hv : ¬ X.IsIsolated v) :
    0 < vertexWeightSum X w v := by
  rw [vertexWeightSum_def]
  refine Finset.sum_pos (fun u _ ↦ hw (neighborDart X v u)) ?_
  rw [Finset.attach_nonempty_iff]
  simp [hv]

/-- For strictly positive edge weights, `c_v = 0` holds if and only if `v` is isolated. -/
theorem vertexWeightSum_eq_zero_iff_isIsolated {V : Type u} (X : SimpleGraph V) [X.LocallyFinite]
    {k : Type y} [AddCommMonoid k] [PartialOrder k] [IsOrderedCancelAddMonoid k]
    (w : EdgeWeight X k) (hw : ∀ d : X.Dart, 0 < w d) (v : V) :
    vertexWeightSum X w v = 0 ↔ X.IsIsolated v := by
  refine ⟨fun hcv ↦ ?_, vertexWeightSum_eq_zero_of_isIsolated X w⟩
  by_contra hnot
  exact (vertexWeightSum_pos_of_not_isIsolated X w hw hnot).ne' hcv

end IntertwinerAndWeights

/-! ### Torsor Convolutional Layer -/

section TorsorConv

variable {V : Type u} {X : SimpleGraph V} [X.LocallyFinite]
  {k : Type y} [Field k] {G : Type x} [Group G]
  {F_in : Type z₁} [AddCommGroup F_in] [Module k F_in]
  {F_out : Type z₂} [AddCommGroup F_out] [Module k F_out]

/-- Pointwise evaluation of a Torsor Convolution Layer at vertex `v`:
for $c_v = \sum_{u \sim v} w_{uv} \ne 0$,
$$(\Phi f_{\mathrm{in}})(v) = c_v^{-1} \sum_{u \sim v} w_{uv}\,
  K(\rho_{\mathrm{in}}(\psi_{uv})^{-1} f_{\mathrm{in}}(u)),$$
and for $c_v = 0$ (isolated `v`), $(\Phi f_{\mathrm{in}})(v) = K(f_{\mathrm{in}}(v))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def torsorConvApply
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (f_in : V → F_in) (v : V) : F_out := by
  classical
  let cv : k := vertexWeightSum X w v
  exact if cv = 0 then K (f_in v)
  else cv⁻¹ • ∑ u ∈ (X.neighborFinset v).attach,
    let d : X.Dart := neighborDart X v u
    w d • K (ρ_in (ψ d)⁻¹ (f_in u.1))

/-- Definitional characterization of `torsorConvApply`. -/
theorem torsorConvApply_def
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (f_in : V → F_in) (v : V) :
    torsorConvApply ρ_in ψ K w f_in v =
      @ite _ (vertexWeightSum X w v = 0) (Classical.propDecidable _)
        (K (f_in v))
        ((vertexWeightSum X w v)⁻¹ • ∑ u ∈ (X.neighborFinset v).attach,
          let d : X.Dart := neighborDart X v u
          w d • K (ρ_in (ψ d)⁻¹ (f_in u.1))) :=
  rfl

/-- The Torsor Convolution Layer as a `k`-linear map `(V → F_in) →ₗ[k] (V → F_out)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def torsorConvLayer
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k) :
    (V → F_in) →ₗ[k] (V → F_out) where
  toFun := torsorConvApply ρ_in ψ K w
  map_add' f₁ f₂ := by
    classical
    ext v
    simp only [torsorConvApply, Pi.add_apply]
    split_ifs with hcv
    · simp
    · simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    ext v
    simp only [torsorConvApply, Pi.smul_apply, RingHom.id_apply]
    split_ifs with hcv
    · simp
    · simp only [map_smul, smul_comm _ c, ← Finset.smul_sum]

@[simp]
theorem torsorConvLayer_apply
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (f_in : V → F_in) (v : V) :
    torsorConvLayer ρ_in ψ K w f_in v = torsorConvApply ρ_in ψ K w f_in v :=
  rfl

/-- At an isolated vertex `v`, the Torsor Convolution Layer evaluates to `K (f_in v)`. -/
theorem torsorConvLayer_of_isIsolated
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    (f_in : V → F_in) {v : V} (hv : X.IsIsolated v) :
    torsorConvLayer ρ_in ψ K w f_in v = K (f_in v) := by
  classical
  simp [torsorConvLayer_apply, torsorConvApply, vertexWeightSum_eq_zero_of_isIsolated X w hv]

/-- On any feature-synchronized input `f_in` (`IsFeatureSynchronized ρ_in ψ f_in`), the Torsor
Convolution Layer acts pointwise by `K`: `(torsorConvLayer ρ_in ψ K w f_in) v = K (f_in v)`. -/
theorem torsorConvLayer_of_isFeatureSynchronized
    (ρ_in : Representation k G F_in) (ψ : X.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (w : EdgeWeight X k)
    {f_in : V → F_in} (hf : IsFeatureSynchronized ρ_in ψ f_in) (v : V) :
    torsorConvLayer ρ_in ψ K w f_in v = K (f_in v) := by
  classical
  simp only [torsorConvLayer_apply, torsorConvApply]
  split_ifs with hcv
  · rfl
  · have hterm : ∀ u ∈ (X.neighborFinset v).attach,
        w (neighborDart X v u) • K (ρ_in (ψ (neighborDart X v u))⁻¹ (f_in u.1)) =
        w (neighborDart X v u) • K (f_in v) := by
      intro u _
      let d : X.Dart := neighborDart X v u
      have hd : f_in u.1 = ρ_in (ψ d) (f_in v) := hf d
      change w d • K (ρ_in (ψ d)⁻¹ (f_in u.1)) = w d • K (f_in v)
      rw [hd, Representation.inv_self_apply]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    change (vertexWeightSum X w v)⁻¹ • (vertexWeightSum X w v • K (f_in v)) = K (f_in v)
    rw [inv_smul_smul₀ hcv]

/-- A Torsor Convolution Layer parameterized by a `G`-equivariant intertwining map `K` preserves
feature synchronization (and hence global sections of associated vector sheaves). -/
theorem torsorConvLayer_preserves_sync
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    {f_in : V → F_in} (hf : IsFeatureSynchronized ρ_in ψ f_in) :
    IsFeatureSynchronized ρ_out ψ (torsorConvLayer ρ_in ψ K w f_in) := by
  intro d
  rw [torsorConvLayer_of_isFeatureSynchronized ρ_in ψ K w hf d.fst,
    torsorConvLayer_of_isFeatureSynchronized ρ_in ψ K w hf d.snd,
    hf d, hK.isIntertwining (ψ d) (f_in d.snd)]

/-- Bundled `Representation.IntertwiningMap` version of `torsorConvLayer_preserves_sync`. -/
theorem torsorConvLayer_intertwiningMap_preserves_sync
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : ρ_in.IntertwiningMap ρ_out) (w : EdgeWeight X k)
    {f_in : V → F_in} (hf : IsFeatureSynchronized ρ_in ψ f_in) :
    IsFeatureSynchronized ρ_out ψ (torsorConvLayer ρ_in ψ K.toLinearMap w f_in) :=
  torsorConvLayer_preserves_sync ρ_in ρ_out ψ K.toLinearMap ⟨K.isIntertwining⟩ w hf

/-- **Gauge Equivariance of Torsor Convolution Layers (`prop:gauge-eq-tor`)**:
Under any local gauge transformation `γ : V → G`, transforming `ψ ↦ ψ.gaugeTransform γ` and
`f_in ↦ gaugeTransformFeature ρ_in γ f_in` transforms the layer output by
`gaugeTransformFeature ρ_out γ`. -/
theorem torsorConvLayer_gaugeEquivariant
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    (γ : V → G) (f_in : V → F_in) :
    torsorConvLayer ρ_in (ψ.gaugeTransform γ) K w (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (torsorConvLayer ρ_in ψ K w f_in) := by
  classical
  ext v
  simp only [torsorConvLayer_apply, torsorConvApply, gaugeTransformFeature_apply]
  split_ifs with hcv
  · exact hK.isIntertwining (γ v)⁻¹ (f_in v)
  · have hterm : ∀ u ∈ (X.neighborFinset v).attach,
        w (neighborDart X v u) •
          K (ρ_in ((ψ.gaugeTransform γ) (neighborDart X v u))⁻¹ (ρ_in (γ u.1)⁻¹ (f_in u.1))) =
        ρ_out (γ v)⁻¹ (w (neighborDart X v u) •
          K (ρ_in (ψ (neighborDart X v u))⁻¹ (f_in u.1))) := by
      intro u _
      let d : X.Dart := neighborDart X v u
      have hinv : ((ψ.gaugeTransform γ) d)⁻¹ = (γ v)⁻¹ * (ψ d)⁻¹ * γ u.1 := by
        simp [d, SimpleGraph.EdgePotential.gaugeTransform_apply, mul_inv_rev, mul_assoc]
      change w d • K (ρ_in ((ψ.gaugeTransform γ) d)⁻¹ (ρ_in (γ u.1)⁻¹ (f_in u.1))) =
        ρ_out (γ v)⁻¹ (w d • K (ρ_in (ψ d)⁻¹ (f_in u.1)))
      rw [hinv, map_mul, map_mul]
      simp only [mul_apply_eq_comp, Representation.self_inv_apply]
      rw [hK.isIntertwining (γ v)⁻¹, map_smul]
    rw [Finset.sum_congr rfl hterm, ← map_sum, map_smul]

/-- Bundled `Representation.IntertwiningMap` version of `torsorConvLayer_gaugeEquivariant`. -/
theorem torsorConvLayer_intertwiningMap_gaugeEquivariant
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : ρ_in.IntertwiningMap ρ_out) (w : EdgeWeight X k)
    (γ : V → G) (f_in : V → F_in) :
    torsorConvLayer ρ_in (ψ.gaugeTransform γ) K.toLinearMap w
        (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (torsorConvLayer ρ_in ψ K.toLinearMap w f_in) :=
  torsorConvLayer_gaugeEquivariant ρ_in ρ_out ψ K.toLinearMap ⟨K.isIntertwining⟩ w γ f_in

end TorsorConv

/-! ### Equivariant Nonlinearities -/

section Nonlinearities

/-- A nonlinear activation map `σ : F → F` is `G`-equivariant for `ρ` if
`σ (ρ g w) = ρ g (σ w)` for all `g : G` and `w : F`. -/
@[expose, nolint defsWithUnderscore]
def IsEquivariantNonlinearity
    {k : Type y} {G : Type x} {F : Type z₁}
    [Semiring k] [Monoid G] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (σ : F → F) : Prop :=
  ∀ (g : G) (w : F), σ (ρ g w) = ρ g (σ w)

/-- Definitional characterization of `IsEquivariantNonlinearity`. -/
theorem isEquivariantNonlinearity_def
    {k : Type y} {G : Type x} {F : Type z₁}
    [Semiring k] [Monoid G] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (σ : F → F) :
    IsEquivariantNonlinearity ρ σ ↔ ∀ (g : G) (w : F), σ (ρ g w) = ρ g (σ w) :=
  Iff.rfl

/-- Post-composing a Torsor Convolution Layer with a `G`-equivariant nonlinearity preserves
gauge equivariance. -/
theorem torsorConvNonlinear_gaugeEquivariant
    {V : Type u} {X : SimpleGraph V} [X.LocallyFinite]
    {k : Type y} [Field k] {G : Type x} [Group G]
    {F_in : Type z₁} [AddCommGroup F_in] [Module k F_in]
    {F_out : Type z₂} [AddCommGroup F_out] [Module k F_out]
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    (σ : F_out → F_out) (hσ : IsEquivariantNonlinearity ρ_out σ)
    (γ : V → G) (f_in : V → F_in) (v : V) :
    σ (torsorConvLayer ρ_in (ψ.gaugeTransform γ) K w (gaugeTransformFeature ρ_in γ f_in) v) =
      gaugeTransformFeature ρ_out γ (fun u ↦ σ (torsorConvLayer ρ_in ψ K w f_in u)) v := by
  rw [torsorConvLayer_gaugeEquivariant ρ_in ρ_out ψ K hK w γ f_in]
  exact hσ (γ v)⁻¹ _

/-- Post-composing a Torsor Convolution Layer with a `G`-equivariant nonlinearity preserves
feature synchronization. -/
theorem torsorConvNonlinear_preserves_sync
    {V : Type u} {X : SimpleGraph V} [X.LocallyFinite]
    {k : Type y} [Field k] {G : Type x} [Group G]
    {F_in : Type z₁} [AddCommGroup F_in] [Module k F_in]
    {F_out : Type z₂} [AddCommGroup F_out] [Module k F_out]
    (ρ_in : Representation k G F_in) (ρ_out : Representation k G F_out)
    (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    (σ : F_out → F_out) (hσ : IsEquivariantNonlinearity ρ_out σ)
    {f_in : V → F_in} (hf : IsFeatureSynchronized ρ_in ψ f_in) :
    IsFeatureSynchronized ρ_out ψ (fun v ↦ σ (torsorConvLayer ρ_in ψ K w f_in v)) := by
  intro d
  dsimp only
  rw [torsorConvLayer_preserves_sync ρ_in ρ_out ψ K hK w hf d, hσ]

/-- Pointwise activation `f ↦ (h ↦ act (f.coeff h))` on the group algebra `MonoidAlgebra k G`
for any scalar nonlinearity `act : k → k` with `act 0 = 0` (such as ReLU). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pointwiseActivationLeftRegular
    {k : Type y} {G : Type x} [Semiring k] (act : k → k) (hact0 : act 0 = 0)
    (f : MonoidAlgebra k G) : MonoidAlgebra k G :=
  MonoidAlgebra.ofCoeff (f.coeff.mapRange act hact0)

@[simp]
theorem pointwiseActivationLeftRegular_coeff
    {k : Type y} {G : Type x} [Semiring k] (act : k → k) (hact0 : act 0 = 0)
    (f : MonoidAlgebra k G) (h : G) :
    (pointwiseActivationLeftRegular act hact0 f).coeff h = act (f.coeff h) :=
  rfl

/-- For Mathlib's canonical left regular representation `Representation.leftRegular k G` on
`MonoidAlgebra k G`, any pointwise activation fixing `0` is `G`-equivariant. -/
theorem pointwiseActivationLeftRegular_isEquivariant
    {k : Type y} {G : Type x} [Semiring k] [Group G] (act : k → k) (hact0 : act 0 = 0) :
    IsEquivariantNonlinearity (Representation.leftRegular k G)
      (pointwiseActivationLeftRegular act hact0) := by
  intro g f
  ext h
  simp only [pointwiseActivationLeftRegular_coeff, Representation.leftRegular,
    Representation.coeff_ofMulAction, smul_eq_mul]

/-- The pointwise ReLU activation `t ↦ max 0 t` on `MonoidAlgebra ℝ G` is `G`-equivariant
for `Representation.leftRegular ℝ G`. -/
theorem reluLeftRegular_isEquivariant {G : Type x} [Group G] :
    IsEquivariantNonlinearity (Representation.leftRegular ℝ G)
      (pointwiseActivationLeftRegular (fun t : ℝ ↦ max 0 t) (max_self 0)) :=
  pointwiseActivationLeftRegular_isEquivariant _ _

/-- Norm-based activation `w ↦ act ‖w‖ • w` on a seminormed `ℝ`-vector space `F`. -/
@[expose, nolint defsWithUnderscore]
def normBasedActivation {F : Type z₁} [SeminormedAddCommGroup F] [Module ℝ F]
    (act : ℝ → ℝ) (w : F) : F :=
  act ‖w‖ • w

/-- Definitional characterization of `normBasedActivation`. -/
theorem normBasedActivation_def {F : Type z₁} [SeminormedAddCommGroup F] [Module ℝ F]
    (act : ℝ → ℝ) (w : F) : normBasedActivation act w = act ‖w‖ • w := rfl

/-- Every norm-based activation `w ↦ act ‖w‖ • w` is `G`-equivariant for any isometric
representation `ρ`. -/
theorem normBasedActivation_isEquivariant
    {G : Type x} {F : Type z₁} [Monoid G] [SeminormedAddCommGroup F] [Module ℝ F]
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (act : ℝ → ℝ) :
    IsEquivariantNonlinearity ρ (normBasedActivation act) := by
  intro g w
  simp [normBasedActivation, hiso g w, map_smul]

/-- Unit-norm activation $w \mapsto \sigma(\|w\|)\,\frac{w}{\|w\|}$ (returning `0` at `w = 0`)
on a seminormed `ℝ`-vector space `F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitNormActivation {F : Type z₁} [SeminormedAddCommGroup F] [Module ℝ F]
    (act : ℝ → ℝ) (w : F) : F :=
  act ‖w‖ • (‖w‖⁻¹ • w)

/-- Definitional characterization of `unitNormActivation`. -/
theorem unitNormActivation_def {F : Type z₁} [SeminormedAddCommGroup F] [Module ℝ F]
    (act : ℝ → ℝ) (w : F) : unitNormActivation act w = act ‖w‖ • (‖w‖⁻¹ • w) := rfl

@[simp]
theorem unitNormActivation_zero {F : Type z₁} [SeminormedAddCommGroup F] [Module ℝ F]
    (act : ℝ → ℝ) :
    unitNormActivation act (0 : F) = 0 := by
  simp [unitNormActivation]

/-- For nonzero `w`, `unitNormActivation act w` has norm `|act ‖w‖|`. -/
theorem norm_unitNormActivation {F : Type z₁} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (act : ℝ → ℝ) {w : F} (hw : w ≠ 0) :
    ‖unitNormActivation act w‖ = |act ‖w‖| := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  simp [unitNormActivation, norm_smul, inv_mul_cancel₀ hnorm]

/-- Every unit-norm activation $w \mapsto \sigma(\|w\|)\,\frac{w}{\|w\|}$ is `G`-equivariant for
any isometric representation `ρ`. -/
theorem unitNormActivation_isEquivariant
    {G : Type x} {F : Type z₁} [Monoid G] [SeminormedAddCommGroup F] [Module ℝ F]
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (act : ℝ → ℝ) :
    IsEquivariantNonlinearity ρ (unitNormActivation act) := by
  intro g w
  simp [unitNormActivation, hiso g w, map_smul]

/-- Tensor-square nonlinearity `w ↦ w ⊗ₜ[k] w` into the tensor square `F ⊗[k] F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tensorSquareActivation {k : Type y} {F : Type z₁}
    [CommSemiring k] [AddCommMonoid F] [Module k F] (w : F) : F ⊗[k] F :=
  w ⊗ₜ[k] w

/-- Definitional characterization of `tensorSquareActivation`. -/
theorem tensorSquareActivation_def {k : Type y} {F : Type z₁}
    [CommSemiring k] [AddCommMonoid F] [Module k F] (w : F) :
    tensorSquareActivation (k := k) w = w ⊗ₜ[k] w := rfl

/-- `tensorSquareActivation` intertwines `ρ` with `ρ.tprod ρ`. -/
theorem tensorSquareActivation_isEquivariant
    {k : Type y} {G : Type x} {F : Type z₁}
    [CommSemiring k] [Monoid G] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (g : G) (w : F) :
    tensorSquareActivation (ρ g w) = (ρ.tprod ρ) g (tensorSquareActivation w) := by
  simp [tensorSquareActivation, Representation.tprod_apply]

/-- Composing `tensorSquareActivation` with any intertwining map
`K : (ρ.tprod ρ).IntertwiningMap ρ_out` yields a `G`-equivariant tensor-product nonlinearity
`F → F_out`. -/
theorem tensorProductActivation_isEquivariant
    {k : Type y} {G : Type x} {F : Type z₁} {F_out : Type z₃}
    [CommSemiring k] [Monoid G] [AddCommMonoid F] [Module k F]
    [AddCommMonoid F_out] [Module k F_out]
    (ρ : Representation k G F) (ρ_out : Representation k G F_out)
    (K : (ρ.tprod ρ).IntertwiningMap ρ_out) (g : G) (w : F) :
    K (tensorSquareActivation (ρ g w)) = ρ_out g (K (tensorSquareActivation w)) := by
  rw [tensorSquareActivation_isEquivariant, K.isIntertwining]

/-- Gated activation `(s, w) ↦ act s • w` where a scalar field `s : k` modulates a vector
feature `w : F`. -/
@[expose, nolint defsWithUnderscore]
def gatedActivation {k : Type y} {F : Type z₁} [Semiring k] [AddCommMonoid F] [Module k F]
    (act : k → k) (p : k × F) : F :=
  act p.1 • p.2

/-- Definitional characterization of `gatedActivation`. -/
theorem gatedActivation_def {k : Type y} {F : Type z₁} [Semiring k] [AddCommMonoid F] [Module k F]
    (act : k → k) (p : k × F) : gatedActivation act p = act p.1 • p.2 := rfl

/-- Every gated activation `(s, w) ↦ act s • w` is `G`-equivariant for the product
representation `(Representation.trivial k G k).prod ρ` acting on `k × F` and `ρ` acting on `F`. -/
theorem gatedActivation_isEquivariant
    {k : Type y} {G : Type x} {F : Type z₁}
    [Semiring k] [Monoid G] [AddCommMonoid F] [Module k F]
    (ρ : Representation k G F) (act : k → k) (g : G) (p : k × F) :
    gatedActivation act (((Representation.trivial k G k).prod ρ) g p) =
      ρ g (gatedActivation act p) := by
  simp [gatedActivation, map_smul]

end Nonlinearities

/-! ### Non-Vacuity Witness on $\mathrm{SO}(2)$ -/

section Witness

/-- Unconditional non-vacuity witness on `completeGraph (Fin 3)` with `PlanarRotationGroup`,
`planarWitnessPotential`, `planarWitnessOrthogonalRep`, a nontrivial intertwiner `K`, a nonzero
synchronized input `f_in`, and a nontrivial gauge transformation `γ ≠ 1`: the output is nonzero,
preserves feature synchronization, and satisfies nontrivial gauge equivariance. -/
theorem torsorConvLayer_witness_nontrivial :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (f_in : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (γ : Fin 3 → PlanarRotationGroup),
      K ≠ 0 ∧
      Representation.IsIntertwiningMap
        planarWitnessOrthogonalRep planarWitnessOrthogonalRep K ∧
      f_in ≠ 0 ∧
      IsFeatureSynchronized planarWitnessOrthogonalRep planarWitnessPotential f_in ∧
      torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K
        (EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ) f_in ≠ 0 ∧
      IsFeatureSynchronized planarWitnessOrthogonalRep planarWitnessPotential
        (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K
          (EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ) f_in) ∧
      γ ≠ 1 ∧
      torsorConvLayer planarWitnessOrthogonalRep
          (planarWitnessPotential.gaugeTransform γ) K
          (EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ)
          (gaugeTransformFeature planarWitnessOrthogonalRep γ f_in) =
        gaugeTransformFeature planarWitnessOrthogonalRep γ
          (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K
            (EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ) f_in) ∧
      gaugeTransformFeature planarWitnessOrthogonalRep γ
          (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K
            (EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ) f_in) ≠
        torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K
          (EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ) f_in := by
  let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • LinearMap.id
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let f_in : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ planarWitnessOrthogonalRep (planarRotation (planarWitnessAngles v)) w₀
  let w : EdgeWeight (SimpleGraph.completeGraph (Fin 3)) ℝ :=
    EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ
  let γ : Fin 3 → PlanarRotationGroup :=
    fun v ↦ if v = 0 then planarRotation Real.pi else 1
  have hK_ne : K ≠ 0 := by
    intro h
    have h0 : (K w₀).ofLp 0 = 0 := by
      simp [h]
    simp [K, w₀] at h0
  have hK : Representation.IsIntertwiningMap
      planarWitnessOrthogonalRep planarWitnessOrthogonalRep K :=
    ⟨fun g x ↦ by simp [K, map_smul]⟩
  have hf_sync : IsFeatureSynchronized planarWitnessOrthogonalRep planarWitnessPotential f_in :=
    isFeatureSynchronized_of_groupSynchronized planarWitnessOrthogonalRep
      (planarRotationPotential_isGroupSynchronized _ _) w₀
  have hf_ne : f_in ≠ 0 := by
    intro h
    have h0 : (f_in 0).ofLp 0 = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) (congrFun h 0)
    simp [f_in, w₀] at h0
  have hout_sync : IsFeatureSynchronized planarWitnessOrthogonalRep planarWitnessPotential
      (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in) :=
    torsorConvLayer_preserves_sync planarWitnessOrthogonalRep planarWitnessOrthogonalRep
      planarWitnessPotential K hK w hf_sync
  have hout0 :
      (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in 0).ofLp 0 =
        2 := by
    rw [torsorConvLayer_of_isFeatureSynchronized planarWitnessOrthogonalRep planarWitnessPotential
      K w hf_sync 0]
    simp [K, f_in, w₀]
  have hout_ne :
      torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in ≠ 0 := by
    intro h
    have h0 :
        (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in 0).ofLp 0 =
          0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) (congrFun h 0)
    linarith
  have hγ : γ ≠ 1 := by
    intro h
    have h0 : γ 0 = 1 := congrFun h 0
    simp only [γ, ↓reduceIte] at h0
    exact Matrix.SpecialOrthogonalGroup.so2Rotation_pi_ne_one h0
  have hgauge := torsorConvLayer_gaugeEquivariant planarWitnessOrthogonalRep
    planarWitnessOrthogonalRep planarWitnessPotential K hK w γ f_in
  have hdiff :
      gaugeTransformFeature planarWitnessOrthogonalRep γ
          (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in) ≠
        torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in := by
    intro heq
    have h0 :
        (gaugeTransformFeature planarWitnessOrthogonalRep γ
            (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in) 0).ofLp
            0 =
          (torsorConvLayer planarWitnessOrthogonalRep planarWitnessPotential K w f_in 0).ofLp
            0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) (congrFun heq 0)
    rw [gaugeTransformFeature_apply, torsorConvLayer_of_isFeatureSynchronized
      planarWitnessOrthogonalRep planarWitnessPotential K w hf_sync 0] at h0
    simp only [γ, ↓reduceIte, ← planarRotation_neg, f_in, planarWitnessAngles_zero,
      planarRotation_zero, K, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, PiLp.smul_apply, smul_eq_mul, soOrthogonalRep_apply,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, planarRotation_apply_zero_zero, planarRotation_apply_zero_one] at h0
    simp [w₀] at h0
    norm_num at h0
  exact ⟨K, f_in, γ, hK_ne, hK, hf_ne, hf_sync, hout_ne, hout_sync, hγ, hgauge, hdiff⟩

end Witness

end Papers.arxiv_2510_23288
