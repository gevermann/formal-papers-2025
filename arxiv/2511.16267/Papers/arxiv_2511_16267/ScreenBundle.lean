module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, "On the invariant trajectories
   of lightlike paths near central potential singularities in semi-Riemannian manifolds of index
   2", arXiv:2511.16267, https://arxiv.org/abs/2511.16267. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.Real

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Null Curves, Screen Bundles, and Null Transversal Frames

Formalization of Section 2 (Preliminaries, first part) of Fatma Almaz's manuscript
*Some discussions on null helices in 3D semi-Riemannian manifold* (`arXiv:2511.16267`, also
indexed on arXiv as *On the invariant trajectories of lightlike paths near central potential
singularities in semi-Riemannian manifolds of index 2*).

We bridge the paper's null orthogonal subspace $T_P\gamma^\perp$ to the general lightlike
hyperplane, screen subspace, and lightlike transversal machinery in
`PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface`, and develop the manifold-theoretic
foundations of null curves in a smooth semi-Riemannian manifold `(M, g)`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`):

* The null orthogonal subspace $T_P\gamma^\perp$ (`nullPerp`) as a lightlike hyperplane
  (`LinearMap.BilinForm.IsLightlikeHyperplane`) and screen subspaces $S(T_P\gamma^\perp)$
  complementary to $T_P\gamma = \mathbb{R}\zeta_P$ inside $T_P\gamma^\perp$
  (`LinearMap.BilinForm.IsScreenSubspace`).
* Orthogonal decomposition $T_P M = S(T_P\gamma^\perp) \perp S(T_P\gamma^\perp)^\perp$ (Eq. 2.1)
  and **Proposition 2.1**: any screen subspace of a null curve in a semi-Riemannian manifold of
  index $q \ge 1$ is nondegenerate of index $q - 1$.
* **Theorem 2.1**: existence and uniqueness of the null transversal vector field $N$ (spanning
  the unique rank-`1` null transversal subbundle $E$) satisfying $g(\zeta, N) = 1$, $g(N, N) = 0$,
  and $g(N, X) = 0$ for all $X \in S(T\gamma^\perp)$ (Eq. 2.2), yielding the splitting
  $TM|_{\gamma} = (T\gamma \oplus E) \perp S(T\gamma^\perp)$.
* Higher-dimensional null Frenet frames $\{\zeta, N, W_1, \dots, W_m\}$ and Frenet equations in
  $(m + 2)$-dimensional semi-Riemannian manifolds of index `2` (Eqs. 2.3–2.4).

## Main declarations

* `Papers.arxiv_2511_16267.nullPerp`, `Papers.arxiv_2511_16267.finrank_nullPerp_add_one`,
  `Papers.arxiv_2511_16267.orthogonal_nullPerp_eq_span`,
  `Papers.arxiv_2511_16267.isLightlikeHyperplane_nullPerp`,
  `Papers.arxiv_2511_16267.isScreenSubspace_nullPerp_iff`.
* `Papers.arxiv_2511_16267.IsNullCurve`, `Papers.arxiv_2511_16267.IsScreenSubspaceAt`,
  `Papers.arxiv_2511_16267.nondegenerate_screenSubspaceAt`,
  `Papers.arxiv_2511_16267.isCompl_screenSubspaceAt_orthogonal`,
  `Papers.arxiv_2511_16267.sigNeg_screenSubspaceAt_eq_sub_one` (Proposition 2.1).
* `Papers.arxiv_2511_16267.existsUnique_nullTransversalAt`,
  `Papers.arxiv_2511_16267.existsUnique_nullTransversalLineAt`,
  `Papers.arxiv_2511_16267.isCompl_nullPlane_screenSubspaceAt`,
  `Papers.arxiv_2511_16267.nullTransversalAlong`,
  `Papers.arxiv_2511_16267.nullTransversalAlong_spec`,
  `Papers.arxiv_2511_16267.eq_nullTransversalAlong` (Theorem 2.1).
* `Papers.arxiv_2511_16267.IsHigherNullFrenetFrameAt`,
  `Papers.arxiv_2511_16267.HasHigherNullFrenetEquations` (Eqs. 2.3–2.4).

## Source correspondence

* `Special_Curves_in_Lightlike_Cone_5-Space.tex`
  (`arXiv:2511.16267`):
  - Section 2, Eq. (2.1) (lines 168–200): `nullPerp`, `isLightlikeHyperplane_nullPerp`,
    `isScreenSubspace_nullPerp_iff`, `IsScreenSubspaceAt`, `isCompl_screenSubspaceAt_orthogonal`.
  - Section 2, Proposition 2.1 (lines 207–211): `nondegenerate_screenSubspaceAt`,
    `sigNeg_screenSubspaceAt_eq_sub_one`.
  - Section 2, Theorem 2.1, Eq. (2.2) (lines 213–231): `existsUnique_nullTransversalAt`,
    `existsUnique_nullTransversalLineAt`, `isCompl_nullPlane_screenSubspaceAt`,
    `nullTransversalAlong`, `nullTransversalAlong_spec`, `eq_nullTransversalAlong`.
  - Section 2, Eqs. (2.3)–(2.4) (lines 233–272): `IsHigherNullFrenetFrameAt`,
    `HasHigherNullFrenetEquations`.

## Formalization notes

None.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold QuadraticForm Set TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2511_16267

/-! ### 1. Linear Algebra of Null Orthogonal Subspaces and Screen Bridges -/

section BilinearScreen

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The orthogonal subspace `ζᗮ = {w ∈ V | B w ζ = 0}` of a vector `ζ` with respect to a
bilinear form `B`. -/
def nullPerp (B : LinearMap.BilinForm ℝ V) (ζ : V) : Submodule ℝ V where
  carrier := {w : V | B w ζ = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change B (u + v) ζ = 0
    rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change B (c • u) ζ = 0
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hu, mul_zero]

/-- Definitional unfolding of `nullPerp`. -/
theorem nullPerp_def (B : LinearMap.BilinForm ℝ V) (ζ : V) :
    nullPerp B ζ = {w : V | B w ζ = 0} := rfl

/-- Membership characterization in `nullPerp B ζ`. -/
@[simp, grind =]
theorem mem_nullPerp_iff (B : LinearMap.BilinForm ℝ V) (ζ w : V) :
    w ∈ nullPerp B ζ ↔ B w ζ = 0 := Iff.rfl

variable [FiniteDimensional ℝ V]

private lemma finrank_range_eq_one_of_ne_zero (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    Module.finrank ℝ (LinearMap.range φ) = 1 := by
  have hle : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range φ)
  have hpos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
    rw [Module.finrank_pos_iff]
    obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφ (LinearMap.ext hall)
    exact ⟨⟨0, Submodule.zero_mem _⟩, ⟨φ w, LinearMap.mem_range_self φ w⟩,
      fun h ↦ hw (congr_arg Subtype.val h).symm⟩
  omega

/-- For a nondegenerate bilinear form `B` and nonzero `ζ`, `nullPerp B ζ` has codimension `1`. -/
theorem finrank_nullPerp_add_one {B : LinearMap.BilinForm ℝ V} (hnd : B.Nondegenerate)
    {ζ : V} (hζ : ζ ≠ 0) :
    Module.finrank ℝ (nullPerp B ζ) + 1 = Module.finrank ℝ V := by
  have hker : LinearMap.ker (B.flip ζ) = nullPerp B ζ := by
    ext w
    simp [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
  have hne : B.flip ζ ≠ 0 := fun h0 ↦ hζ (hnd.2 ζ fun w ↦ DFunLike.congr_fun h0 w)
  have hrk := finrank_range_eq_one_of_ne_zero (B.flip ζ) hne
  have h := LinearMap.finrank_range_add_finrank_ker (B.flip ζ)
  rw [hrk, hker, add_comm] at h
  exact h

/-- For a symmetric nondegenerate bilinear form `B`, the `B`-orthogonal complement of
`nullPerp B ζ` is the line spanned by `ζ`. -/
theorem orthogonal_nullPerp_eq_span {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (ζ : V) :
    B.orthogonal (nullPerp B ζ) = Submodule.span ℝ {ζ} := by
  have horth : B.orthogonal (Submodule.span ℝ {ζ}) = nullPerp B ζ := by
    ext w
    rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_nullPerp_iff]
    refine ⟨fun h ↦ (hB.eq w ζ).trans (h ζ (Submodule.mem_span_singleton_self ζ)),
      fun hw n hn ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp hn with ⟨c, rfl⟩
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hB.eq ζ w, hw, mul_zero]
  rw [← horth]
  exact B.orthogonal_orthogonal hnd hB.isRefl (Submodule.span ℝ {ζ})

/-- For a symmetric nondegenerate bilinear form `B` and a nonzero null vector `ζ`, `nullPerp B ζ`
is a lightlike hyperplane. -/
theorem isLightlikeHyperplane_nullPerp {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {ζ : V} (hζ : ζ ≠ 0) (hζ_null : B ζ ζ = 0) :
    B.IsLightlikeHyperplane (nullPerp B ζ) := by
  refine (LinearMap.BilinForm.isLightlikeHyperplane_iff B (nullPerp B ζ)).mpr
    ⟨hB, hnd, finrank_nullPerp_add_one hnd hζ, ?_⟩
  rw [orthogonal_nullPerp_eq_span hB hnd ζ]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hζ_null)

/-- For a symmetric nondegenerate bilinear form `B` and a nonzero null vector `ζ`, `S` is a
screen subspace for `nullPerp B ζ` if and only if `S ≤ nullPerp B ζ` and
`nullPerp B ζ = (ℝ ∙ ζ) ⊕ S`. -/
theorem isScreenSubspace_nullPerp_iff {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {ζ : V} (hζ : ζ ≠ 0) (hζ_null : B ζ ζ = 0) (S : Submodule ℝ V) :
    B.IsScreenSubspace (nullPerp B ζ) S ↔
      S ≤ nullPerp B ζ ∧ Submodule.span ℝ {ζ} ⊓ S = ⊥ ∧
        Submodule.span ℝ {ζ} ⊔ S = nullPerp B ζ := by
  rw [LinearMap.BilinForm.isScreenSubspace_iff, orthogonal_nullPerp_eq_span hB hnd ζ,
    disjoint_iff, inf_comm S (Submodule.span ℝ {ζ}), sup_comm S (Submodule.span ℝ {ζ})]
  exact and_iff_right (isLightlikeHyperplane_nullPerp hB hnd hζ hζ_null)

end BilinearScreen

/-! ### 2. Manifold-Level Null Curves, Screen Distributions, and Higher Null Frenet Frames -/

section ManifoldNullCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A curve `γ : ℝ → M` is a regular smooth *null curve* with respect to `g` if `γ` is `C^∞`,
its velocity `ζ t = curveVelocity I γ t` is nowhere zero, and `g (γ t) (ζ t) (ζ t) = 0` for all
`t : ℝ`. -/
def IsNullCurve (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
    ∀ t : ℝ, curveVelocity I γ t ≠ 0 ∧
      g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 0

/-- Definitional unfolding of `IsNullCurve`. -/
theorem isNullCurve_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (γ : ℝ → M) :
    IsNullCurve g γ =
      (ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
        ∀ t : ℝ, curveVelocity I γ t ≠ 0 ∧
          g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 0) := rfl

/-- Equivalence unfolding `IsNullCurve`. -/
@[simp, grind =]
theorem isNullCurve_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (γ : ℝ → M) :
    IsNullCurve g γ ↔
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
        ∀ t : ℝ, curveVelocity I γ t ≠ 0 ∧
          g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 0 := Iff.rfl

/-- A submodule `S ≤ TangentSpace I (γ t)` is a *screen subspace* along `γ` at parameter `t`
if it is a screen subspace for the null hyperplane `nullPerp (g (γ t)).toBilinForm (γ'(t))` in
the sense of `LinearMap.BilinForm.IsScreenSubspace`. -/
def IsScreenSubspaceAt (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (γ : ℝ → M) (t : ℝ)
    (S : Submodule ℝ (TangentSpace I (γ t))) : Prop :=
  (g (γ t)).toBilinForm.IsScreenSubspace
    (nullPerp (g (γ t)).toBilinForm (curveVelocity I γ t)) S

/-- Definitional unfolding of `IsScreenSubspaceAt`. -/
theorem isScreenSubspaceAt_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (t : ℝ) (S : Submodule ℝ (TangentSpace I (γ t))) :
    IsScreenSubspaceAt g γ t S =
      (g (γ t)).toBilinForm.IsScreenSubspace
        (nullPerp (g (γ t)).toBilinForm (curveVelocity I γ t)) S := rfl

/-- The metric restricts to a nondegenerate bilinear form on any screen subspace `S` along `γ` at
`t`. -/
theorem nondegenerate_screenSubspaceAt {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (t : ℝ)
    {S : Submodule ℝ (TangentSpace I (γ t))} (hS : IsScreenSubspaceAt g γ t S) :
    ((g (γ t)).toBilinForm.restrict S).Nondegenerate :=
  LinearMap.BilinForm.IsScreenSubspace.nondegenerate_restrict_screen hS

/-- **Equation (2.4)**: A frame `{ζ, N, W₁, …, Wₘ}` along a curve `γ` in an `(m + 2)`-dimensional
semi-Riemannian manifold `(M, g)` is a *higher-dimensional null Frenet frame* at `t` with
causal signs `ε : Fin m → ℝ` (`ε i = ±1`) if `ζ = γ'(t)` and `N` form a dual null pair
(`g(ζ, ζ) = g(N, N) = 0`, `g(ζ, N) = 1`) orthogonal to the orthonormal screen basis
`{W₁, …, Wₘ}` (`g(Wᵢ, Wⱼ) = δᵢⱼ εᵢ`). -/
def IsHigherNullFrenetFrameAt {m : ℕ} (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N : ∀ t, TangentSpace I (γ t)) (W : Fin m → ∀ t, TangentSpace I (γ t))
    (ε : Fin m → ℝ) (t : ℝ) : Prop :=
  let ζ := curveVelocity I γ t
  g (γ t) ζ ζ = 0 ∧ g (γ t) (N t) (N t) = 0 ∧ g (γ t) ζ (N t) = 1 ∧
    (∀ i, g (γ t) ζ (W i t) = 0) ∧ (∀ i, g (γ t) (N t) (W i t) = 0) ∧
    (∀ i, ε i = 1 ∨ ε i = -1) ∧
    (∀ i j, g (γ t) (W i t) (W j t) = if i = j then ε i else 0)

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- **Proposition 2.1 / Equation (2.1) (manifold splitting)**: Any screen subspace `S` along `γ`
at `t` induces the orthogonal direct-sum decomposition `T_{γ(t)} M = S ⊕ Sᗮ`, with
`g`-orthogonality between `S` and `Sᗮ`. -/
theorem isCompl_screenSubspaceAt_orthogonal
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (t : ℝ)
    {S : Submodule ℝ (TangentSpace I (γ t))} (hS : IsScreenSubspaceAt g γ t S) :
    IsCompl S ((g (γ t)).toBilinForm.orthogonal S) ∧
      ∀ u ∈ S, ∀ v ∈ (g (γ t)).toBilinForm.orthogonal S, g (γ t) u v = 0 :=
  ⟨LinearMap.BilinForm.IsScreenSubspace.isCompl_screen_orthogonal hS,
    fun u hu _ hv ↦ LinearMap.BilinForm.mem_orthogonal_iff.mp hv u hu⟩

/-- **Proposition 2.1 (manifold statement)**: In a semi-Riemannian manifold `(M, g)` of index
`q = (g.signature (γ t)).2 ≥ 1`, any screen subspace `S` along `γ` at `t` is nondegenerate of
index `q - 1`. -/
theorem sigNeg_screenSubspaceAt_eq_sub_one {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (t : ℝ)
    {S : Submodule ℝ (TangentSpace I (γ t))} (hS : IsScreenSubspaceAt g γ t S) :
    sigNeg (((g (γ t)).toBilinForm).restrict S).toQuadraticMap =
      (g.signature (γ t)).2 - 1 := by
  rw [g.signature_snd (γ t),
    LinearMap.BilinForm.IsScreenSubspace.sigNeg_toQuadraticMap hS]
  omega

/-- **Theorem 2.1 (manifold statement)**: At every parameter `t` along a null curve `γ` with screen
subspace `S`, there exists a unique null transversal tangent vector `N ∈ TangentSpace I (γ t)`
satisfying `g(ζ, N) = 1`, `g(N, N) = 0`, and `∀ X ∈ S, g(N, X) = 0`. -/
theorem existsUnique_nullTransversalAt {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (hγ : IsNullCurve g γ) (t : ℝ)
    {S : Submodule ℝ (TangentSpace I (γ t))} (hS : IsScreenSubspaceAt g γ t S) :
    ∃! N : TangentSpace I (γ t),
      g (γ t) (curveVelocity I γ t) N = 1 ∧ g (γ t) N N = 0 ∧
        ∀ X ∈ S, g (γ t) N X = 0 :=
  LinearMap.BilinForm.IsScreenSubspace.existsUnique_lightlikeTransversalVec hS
    (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hw ↦ hw) (hγ.2 t).1

/-- Along a null curve `γ` at `t`, there is a unique one-dimensional null subspace in the
orthogonal complement of `S` complementary to the tangent line `ℝ ∙ γ'(t)`. -/
theorem existsUnique_nullTransversalLineAt {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (hγ : IsNullCurve g γ) (t : ℝ)
    {S : Submodule ℝ (TangentSpace I (γ t))} (hS : IsScreenSubspaceAt g γ t S) :
    ∃! L : Submodule ℝ (TangentSpace I (γ t)),
      Module.finrank ℝ L = 1 ∧ L ≤ (g (γ t)).toBilinForm.orthogonal S ∧
        (∀ v ∈ L, g (γ t) v v = 0) ∧ Submodule.span ℝ {curveVelocity I γ t} ⊓ L = ⊥ := by
  set B := (g (γ t)).toBilinForm
  set ζ := curveVelocity I γ t
  set H := nullPerp B ζ
  have hζ_ne : ζ ≠ 0 := (hγ.2 t).1
  have hζ_null : B ζ ζ = 0 := (hγ.2 t).2
  have hζ_mem : ζ ∈ B.orthogonal H :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hw ↦ hw
  set N := LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec hS ζ
  obtain ⟨hζN, hNN, _⟩ : B ζ N = 1 ∧ B N N = 0 ∧ ∀ z ∈ S, B N z = 0 :=
    LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec_spec hS hζ_mem hζ_ne
  have hN_ne : N ≠ 0 :=
    LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec_ne_zero hS hζ_mem hζ_ne
  have htr_eq : B.lightlikeTransversalSubspace H S = Submodule.span ℝ {N} :=
    LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalSubspace_eq_span hS hζ_mem hζ_ne
  have horth_eq : Submodule.span ℝ {ζ} = B.orthogonal H :=
    (orthogonal_nullPerp_eq_span (g.symm (γ t)) (g.nondegenerate (γ t)) ζ).symm
  refine ⟨B.lightlikeTransversalSubspace H S, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact LinearMap.BilinForm.IsScreenSubspace.finrank_lightlikeTransversalSubspace hS
  · exact le_sup_right.trans_eq
      (LinearMap.BilinForm.IsScreenSubspace.sup_normal_transversal_eq_orthogonal_screen hS)
  · intro v hv
    rw [htr_eq] at hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    change B (c • N) (c • N) = 0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hNN, mul_zero]
  · rw [horth_eq]
    exact (LinearMap.BilinForm.IsScreenSubspace.disjoint_normal_transversal hS).eq_bot
  · rintro L ⟨hLdim, hLorth, hLnull, hLinf⟩
    have hLne : L ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hLdim; omega
    obtain ⟨w, hwL, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    have hsup : Submodule.span ℝ {ζ} ⊔ Submodule.span ℝ {N} = B.orthogonal S := by
      rw [horth_eq, ← htr_eq]
      exact LinearMap.BilinForm.IsScreenSubspace.sup_normal_transversal_eq_orthogonal_screen hS
    have hw_mem : w ∈ Submodule.span ℝ {ζ} ⊔ Submodule.span ℝ {N} := by
      rw [hsup]; exact hLorth hwL
    rcases Submodule.mem_sup.mp hw_mem with ⟨x, hx, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    have hb : b ≠ 0 := by
      intro hb0
      have hmem : a • ζ + b • N ∈ Submodule.span ℝ {ζ} ⊓ L :=
        ⟨by simp [hb0, Submodule.smul_mem, Submodule.mem_span_singleton_self], hwL⟩
      rw [hLinf, Submodule.mem_bot] at hmem
      exact hw0 hmem
    have hww := hLnull (a • ζ + b • N) hwL
    have hNζ : B N ζ = 1 := ((g.symm (γ t)).eq N ζ).trans hζN
    change B (a • ζ + b • N) (a • ζ + b • N) = 0 at hww
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hww
    rw [hζ_null, hNN, hζN, hNζ] at hww
    have ha : a = 0 := (mul_eq_zero.mp (by linarith : a * b = 0)).resolve_right hb
    have hN_mem : N ∈ L := by
      have h1 := L.smul_mem b⁻¹ hwL
      simpa [ha, inv_smul_smul₀ hb] using h1
    rw [htr_eq]
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hN_mem))
      (by rw [finrank_span_singleton hN_ne, hLdim])).symm

/-- Along a null curve `γ` at `t`, the tangent space splits as the orthogonal direct sum of the
null plane spanned by `γ'(t)` and its unique null transversal vector with `S`. -/
theorem isCompl_nullPlane_screenSubspaceAt {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (hγ : IsNullCurve g γ) (t : ℝ)
    {S : Submodule ℝ (TangentSpace I (γ t))} (hS : IsScreenSubspaceAt g γ t S) :
    IsCompl (Submodule.span ℝ {curveVelocity I γ t} ⊔
      Submodule.span ℝ
        {LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec hS
          (curveVelocity I γ t)}) S ∧
      ∀ v ∈ Submodule.span ℝ {curveVelocity I γ t} ⊔
        Submodule.span ℝ
          {LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec hS
            (curveVelocity I γ t)},
        ∀ s ∈ S, g (γ t) v s = 0 := by
  let B := (g (γ t)).toBilinForm
  let ζ := curveVelocity I γ t
  have hζ_mem : ζ ∈ B.orthogonal (nullPerp B ζ) :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hw ↦ hw
  have hsup : Submodule.span ℝ {ζ} ⊔
      Submodule.span ℝ {LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec hS ζ} =
      B.orthogonal S := by
    rw [← orthogonal_nullPerp_eq_span (g.symm (γ t)) (g.nondegenerate (γ t)) ζ,
      ← LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalSubspace_eq_span
        hS hζ_mem (hγ.2 t).1]
    exact LinearMap.BilinForm.IsScreenSubspace.sup_normal_transversal_eq_orthogonal_screen hS
  rw [hsup]
  refine ⟨(LinearMap.BilinForm.IsScreenSubspace.isCompl_screen_orthogonal hS).symm,
    fun v hv s hs ↦ ?_⟩
  exact (g.apply_comm (γ t) v s).trans (LinearMap.BilinForm.mem_orthogonal_iff.mp hv s hs)

/-- The unique null transversal vector field `N(t) ∈ TangentSpace I (γ t)` along a curve `γ`
with screen distribution `S`. -/
def nullTransversalAlong {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M}
    {S : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} (hS : ∀ t : ℝ, IsScreenSubspaceAt g γ t (S t))
    (t : ℝ) : TangentSpace I (γ t) :=
  LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec (hS t) (curveVelocity I γ t)

/-- Pointwise specification of `nullTransversalAlong` (Eq. 2.2). -/
theorem nullTransversalAlong_spec {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (hγ : IsNullCurve g γ)
    {S : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} (hS : ∀ t : ℝ, IsScreenSubspaceAt g γ t (S t))
    (t : ℝ) :
    let N := nullTransversalAlong hS t
    g (γ t) (curveVelocity I γ t) N = 1 ∧ g (γ t) N N = 0 ∧ ∀ X ∈ S t, g (γ t) N X = 0 :=
  LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec_spec (hS t)
    (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hw ↦ hw) (hγ.2 t).1

/-- Uniqueness characterization of `nullTransversalAlong`. -/
theorem eq_nullTransversalAlong {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (hγ : IsNullCurve g γ)
    {S : ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t))} (hS : ∀ t : ℝ, IsScreenSubspaceAt g γ t (S t))
    (t : ℝ) {N : TangentSpace I (γ t)}
    (hN1 : g (γ t) (curveVelocity I γ t) N = 1) (hN2 : g (γ t) N N = 0)
    (hN3 : ∀ X ∈ S t, g (γ t) N X = 0) :
    N = nullTransversalAlong hS t :=
  LinearMap.BilinForm.IsScreenSubspace.eq_lightlikeTransversalVec_of_spec (hS t)
    (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hw ↦ hw) (hγ.2 t).1 hN1 hN2 hN3

/-- **Equation (2.3)**: A higher-dimensional null Frenet frame `{ζ, N, W₁, …, Wₘ}` satisfies the
generalized null Frenet equations in an `(m + 2)`-dimensional semi-Riemannian manifold of index `2`
with curvature functions `h : ℝ → ℝ` and `k : Fin (2 * m) → ℝ → ℝ` (`m ≥ 2`). -/
def HasHigherNullFrenetEquations {m : ℕ} (hm : 2 ≤ m)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N : ∀ t, TangentSpace I (γ t)) (W : Fin m → ∀ t, TangentSpace I (γ t))
    (ε : Fin m → ℝ) (h : ℝ → ℝ) (k : Fin (2 * m) → ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    let ζ := curveVelocity I γ
    alongCurve cov γ ζ t = h t • ζ t + k ⟨0, by omega⟩ t • W ⟨0, by omega⟩ t ∧
    alongCurve cov γ N t = (-h t) • N t + k ⟨1, by omega⟩ t • W ⟨0, by omega⟩ t +
      k ⟨2, by omega⟩ t • W ⟨1, by omega⟩ t ∧
    ε ⟨0, by omega⟩ • alongCurve cov γ (W ⟨0, by omega⟩) t =
      (-k ⟨1, by omega⟩ t) • ζ t + (-k ⟨0, by omega⟩ t) • N t +
        k ⟨3, by omega⟩ t • W ⟨1, by omega⟩ t +
        (if h2 : 2 < m then k ⟨4, by omega⟩ t • W ⟨2, h2⟩ t else 0) ∧
    ε ⟨1, by omega⟩ • alongCurve cov γ (W ⟨1, by omega⟩) t =
      (-k ⟨2, by omega⟩ t) • ζ t + (-k ⟨3, by omega⟩ t) • W ⟨0, by omega⟩ t +
        (if h2 : 2 < m then k ⟨5, by omega⟩ t • W ⟨2, h2⟩ t else 0) +
        (if h3 : 3 < m then k ⟨6, by omega⟩ t • W ⟨3, h3⟩ t else 0) ∧
    (∀ (i : ℕ) (hi2 : 2 ≤ i) (him : i + 1 < m),
      ε ⟨i, by omega⟩ • alongCurve cov γ (W ⟨i, by omega⟩) t =
        (-k ⟨2 * i, by omega⟩ t) • W ⟨i - 2, by omega⟩ t +
          (-k ⟨2 * i + 1, by omega⟩ t) • W ⟨i - 1, by omega⟩ t +
          k ⟨2 * i + 3, by omega⟩ t • W ⟨i + 1, him⟩ t +
          (if hi2' : i + 2 < m then k ⟨2 * i + 4, by omega⟩ t • W ⟨i + 2, hi2'⟩ t else 0)) ∧
    (∀ (hm3 : 3 ≤ m),
      ε ⟨m - 1, by omega⟩ • alongCurve cov γ (W ⟨m - 1, by omega⟩) t =
        (-k ⟨2 * m - 2, by omega⟩ t) • W ⟨m - 3, by omega⟩ t +
          (-k ⟨2 * m - 1, by omega⟩ t) • W ⟨m - 2, by omega⟩ t)

/-- Definitional unfolding of `HasHigherNullFrenetEquations`. -/
theorem hasHigherNullFrenetEquations_def {m : ℕ} (hm : 2 ≤ m)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N : ∀ t, TangentSpace I (γ t)) (W : Fin m → ∀ t, TangentSpace I (γ t))
    (ε : Fin m → ℝ) (h : ℝ → ℝ) (k : Fin (2 * m) → ℝ → ℝ) :
    HasHigherNullFrenetEquations hm cov γ N W ε h k =
      (∀ t : ℝ,
        let ζ := curveVelocity I γ
        alongCurve cov γ ζ t = h t • ζ t + k ⟨0, by omega⟩ t • W ⟨0, by omega⟩ t ∧
        alongCurve cov γ N t = (-h t) • N t + k ⟨1, by omega⟩ t • W ⟨0, by omega⟩ t +
          k ⟨2, by omega⟩ t • W ⟨1, by omega⟩ t ∧
        ε ⟨0, by omega⟩ • alongCurve cov γ (W ⟨0, by omega⟩) t =
          (-k ⟨1, by omega⟩ t) • ζ t + (-k ⟨0, by omega⟩ t) • N t +
            k ⟨3, by omega⟩ t • W ⟨1, by omega⟩ t +
            (if h2 : 2 < m then k ⟨4, by omega⟩ t • W ⟨2, h2⟩ t else 0) ∧
        ε ⟨1, by omega⟩ • alongCurve cov γ (W ⟨1, by omega⟩) t =
          (-k ⟨2, by omega⟩ t) • ζ t + (-k ⟨3, by omega⟩ t) • W ⟨0, by omega⟩ t +
            (if h2 : 2 < m then k ⟨5, by omega⟩ t • W ⟨2, h2⟩ t else 0) +
            (if h3 : 3 < m then k ⟨6, by omega⟩ t • W ⟨3, h3⟩ t else 0) ∧
        (∀ (i : ℕ) (hi2 : 2 ≤ i) (him : i + 1 < m),
          ε ⟨i, by omega⟩ • alongCurve cov γ (W ⟨i, by omega⟩) t =
            (-k ⟨2 * i, by omega⟩ t) • W ⟨i - 2, by omega⟩ t +
              (-k ⟨2 * i + 1, by omega⟩ t) • W ⟨i - 1, by omega⟩ t +
              k ⟨2 * i + 3, by omega⟩ t • W ⟨i + 1, him⟩ t +
              (if hi2' : i + 2 < m then k ⟨2 * i + 4, by omega⟩ t • W ⟨i + 2, hi2'⟩ t else 0)) ∧
        (∀ (hm3 : 3 ≤ m),
          ε ⟨m - 1, by omega⟩ • alongCurve cov γ (W ⟨m - 1, by omega⟩) t =
            (-k ⟨2 * m - 2, by omega⟩ t) • W ⟨m - 3, by omega⟩ t +
              (-k ⟨2 * m - 1, by omega⟩ t) • W ⟨m - 2, by omega⟩ t)) := rfl

/-- Equivalence unfolding `HasHigherNullFrenetEquations`. -/
@[simp, grind =]
theorem hasHigherNullFrenetEquations_iff {m : ℕ} (hm : 2 ≤ m)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N : ∀ t, TangentSpace I (γ t)) (W : Fin m → ∀ t, TangentSpace I (γ t))
    (ε : Fin m → ℝ) (h : ℝ → ℝ) (k : Fin (2 * m) → ℝ → ℝ) :
    HasHigherNullFrenetEquations hm cov γ N W ε h k ↔
      ∀ t : ℝ,
        let ζ := curveVelocity I γ
        alongCurve cov γ ζ t = h t • ζ t + k ⟨0, by omega⟩ t • W ⟨0, by omega⟩ t ∧
        alongCurve cov γ N t = (-h t) • N t + k ⟨1, by omega⟩ t • W ⟨0, by omega⟩ t +
          k ⟨2, by omega⟩ t • W ⟨1, by omega⟩ t ∧
        ε ⟨0, by omega⟩ • alongCurve cov γ (W ⟨0, by omega⟩) t =
          (-k ⟨1, by omega⟩ t) • ζ t + (-k ⟨0, by omega⟩ t) • N t +
            k ⟨3, by omega⟩ t • W ⟨1, by omega⟩ t +
            (if h2 : 2 < m then k ⟨4, by omega⟩ t • W ⟨2, h2⟩ t else 0) ∧
        ε ⟨1, by omega⟩ • alongCurve cov γ (W ⟨1, by omega⟩) t =
          (-k ⟨2, by omega⟩ t) • ζ t + (-k ⟨3, by omega⟩ t) • W ⟨0, by omega⟩ t +
            (if h2 : 2 < m then k ⟨5, by omega⟩ t • W ⟨2, h2⟩ t else 0) +
            (if h3 : 3 < m then k ⟨6, by omega⟩ t • W ⟨3, h3⟩ t else 0) ∧
        (∀ (i : ℕ) (hi2 : 2 ≤ i) (him : i + 1 < m),
          ε ⟨i, by omega⟩ • alongCurve cov γ (W ⟨i, by omega⟩) t =
            (-k ⟨2 * i, by omega⟩ t) • W ⟨i - 2, by omega⟩ t +
              (-k ⟨2 * i + 1, by omega⟩ t) • W ⟨i - 1, by omega⟩ t +
              k ⟨2 * i + 3, by omega⟩ t • W ⟨i + 1, him⟩ t +
              (if hi2' : i + 2 < m then k ⟨2 * i + 4, by omega⟩ t • W ⟨i + 2, hi2'⟩ t else 0)) ∧
        (∀ (hm3 : 3 ≤ m),
          ε ⟨m - 1, by omega⟩ • alongCurve cov γ (W ⟨m - 1, by omega⟩) t =
            (-k ⟨2 * m - 2, by omega⟩ t) • W ⟨m - 3, by omega⟩ t +
              (-k ⟨2 * m - 1, by omega⟩ t) • W ⟨m - 2, by omega⟩ t) := Iff.rfl

end FiniteDim

end ManifoldNullCurves

end Papers.arxiv_2511_16267
