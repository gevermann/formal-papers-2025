module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Laplace Mermoud, "Attraction of the
   core and the cohesion flow", arXiv:2507.02918, https://arxiv.org/abs/2507.02918v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2507_02918.CohesionFlow

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.OmegaLimit


/-!
# Lie Derivatives, Strict Lyapunov Functions, and Attraction of the Core

This module formalizes the Lyapunov stability and global attractor theory for `arXiv:2507.02918v1`
("Attraction of the core and the cohesion flow" by Dylan Laplace Mermoud):

- **Lie derivatives and $\omega$-limit sets**: the Lie derivative `lieDeriv f g x = ⟪∇ g x, f x⟫`,
  differentiation along Lipschitz flows, and the $\omega$-limit set
  `omegaLimitSet ϕ x = ⋂ t : ℝ, closure (Flow.forwardOrbit ϕ (ϕ t x))` (including its cluster-point
  equivalence, closedness, invariance, and orbit constancy).
- **Attractors, realms of attraction, and strict Lyapunov functions**: Auslander–Bhatia–Seibert
  attractors (`IsAttractor`), realms of attraction (`realmOfAttraction`), global and minimal global
  attractors (`IsGlobalAttractor`, `IsMinimalGlobalAttractor`), and strict Lyapunov functions
  (`IsStrictLyapunovOn`, `IsStrictLyapunov`).
- **Dissatisfaction as a strict Lyapunov function**: `lieDeriv_dissatisfaction` proving
  $\mathcal{L}_\varphi \vartheta(x) = -\lVert \varphi(x) \rVert^2$ and
  `isStrictLyapunov_dissatisfaction` establishing that $\vartheta$ is a strict Lyapunov function for
  $\varphi$ at $C(v)$ on $X$ for balanced normalized games.
- **Lyapunov characterization and global attraction of the core**: the sufficiency direction
  `isGlobalAttractor_of_isStrictLyapunov` showing that any compact invariant set admitting a
  uniformly unbounded strict Lyapunov function is a global attractor, and the main theorem
  (`isGlobalAttractor_coreSet`, `isMinimalGlobalAttractor_coreSet`,
  `eq_coreSet_of_isGlobalAttractor`, `not_isAttractor_of_ssubset_coreSet`) establishing that for any
  balanced normalized game, $C(v)$ is the unique minimal global attractor (and unique invariant
  attractor) of `cohesionFlow v`, with no strict subset of $C(v)$ an attractor.

## Main declarations

- `lieDeriv`, `lieDeriv_def`, `lieDeriv_apply`, `hasDerivAt_comp_of_hasGradientAt`,
  `hasDerivAt_comp_flow_of_contDiff`.
- `omegaLimitSet`, `omegaLimitSet_def`, `omegaLimitSet_eq_setOf_mapClusterPt`,
  `omegaLimitSet_eq_omegaLimit`, `isClosed_omegaLimitSet`, `isInvariant_omegaLimitSet`,
  `omegaLimitSet_eq_singleton_of_fixed`.
- `IsAttractor`, `realmOfAttraction`, `mem_realmOfAttraction_iff`, `IsGlobalAttractor`,
  `IsMinimalGlobalAttractor`, `IsStrictLyapunovOn`, `IsStrictLyapunov`,
  `isStrictLyapunovOn_univ_iff`.
- `lieDeriv_dissatisfaction`, `isStrictLyapunov_dissatisfaction`.
- `isGlobalAttractor_of_isStrictLyapunov`, `isGlobalAttractor_coreSet`,
  `coreSet_subset_of_isGlobalAttractor`, `isMinimalGlobalAttractor_coreSet`,
  `eq_coreSet_of_isMinimalGlobalAttractor`, `eq_coreSet_of_isGlobalAttractor`,
  `not_isAttractor_of_ssubset_coreSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.02918v1`):
- Section 2.2: forward semi-orbits $\gamma_x^+$, $\omega$-limit sets
  $\Lambda^+(x)$, Auslander–Bhatia–Seibert attractors (Definition 2), realms of attraction, and
  global attractors.
- Section 4: Lie derivative $\mathcal{L}_f g$, strict Lyapunov functions, and
  `\label{th: main-theorem}`.
- Appendix C: sufficiency direction of
  `\label{th: characterization-global-attractor}` and proof of `\label{th: main-theorem}`.

## Formalization Notes

- In Section 2.2, $\Lambda^+(x)$ is printed without topological closures as
  $\bigcap_{t \in \mathbb{R}} \gamma^+_{\gamma_x(t)}$. We formalize the standard topological
  closure $\bigcap_{t \in \mathbb{R}} \overline{\gamma^+_{\gamma_x(t)}}$ in `omegaLimitSet`, with
  the unclosed counterexample on a 2-player zero game in `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Gradient NNReal ContDiff

namespace Papers.arxiv_2507_02918

section LieDerivativeAndOmegaLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Lie derivative `ℒ_f g(x) = ⟪∇ g x, f x⟫` of a scalar field `g : E → ℝ` along a vector
field `f : E → E`. -/
noncomputable def lieDeriv (f : E → E) (g : E → ℝ) (x : E) : ℝ :=
  ⟪∇ g x, f x⟫_ℝ

/-- Definitional equality for `lieDeriv`. -/
lemma lieDeriv_def (f : E → E) (g : E → ℝ) (x : E) :
    lieDeriv f g x = ⟪∇ g x, f x⟫_ℝ := rfl

@[simp, grind =]
lemma lieDeriv_apply (f : E → E) (g : E → ℝ) (x : E) :
    lieDeriv f g x = ⟪∇ g x, f x⟫_ℝ := rfl

/-- Chain rule along a differentiable curve `γ`: if `g` has gradient `g'` at `γ t` and `γ` has
derivative `v'` at `t`, then `s ↦ g (γ s)` has derivative `⟪g', v'⟫` at `t`. -/
theorem hasDerivAt_comp_of_hasGradientAt {g : E → ℝ} {γ : ℝ → E} {g' v' : E} {t : ℝ}
    (hg : HasGradientAt g g' (γ t)) (hγ : HasDerivAt γ v' t) :
    HasDerivAt (fun s ↦ g (γ s)) ⟪g', v'⟫_ℝ t := by
  have hc : HasDerivAt (g ∘ γ) ((InnerProductSpace.toDual ℝ E g') v') t :=
    hg.hasFDerivAt.comp_hasDerivAt t hγ
  rw [InnerProductSpace.toDual_apply_apply] at hc
  exact hc

/-- Chain rule along the flow of a globally Lipschitz vector field `f` when `g` has gradient `g'`
at `Φ t x`. -/
theorem hasDerivAt_comp_flow_of_hasGradientAt {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {g : E → ℝ} {g' : E} {x : E} {t : ℝ}
    (hg : HasGradientAt g g' (TauCeti.flowOfLipschitz f hf t x)) :
    HasDerivAt (fun s ↦ g (TauCeti.flowOfLipschitz f hf s x))
      ⟪g', f (TauCeti.flowOfLipschitz f hf t x)⟫_ℝ t :=
  hasDerivAt_comp_of_hasGradientAt hg (TauCeti.hasDerivAt_flowOfLipschitz hf x t)

/-- Chain rule along the flow of a globally Lipschitz vector field `f` for a `C¹` scalar field
`g : E → ℝ`: `d/dt g(Φ(t, x)) = ℒ_f g(Φ(t, x))`. -/
theorem hasDerivAt_comp_flow_of_contDiff {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ g (TauCeti.flowOfLipschitz f hf s x))
      (lieDeriv f g (TauCeti.flowOfLipschitz f hf t x)) t := by
  have hdiff : DifferentiableAt ℝ g (TauCeti.flowOfLipschitz f hf t x) :=
    (hg.differentiable one_ne_zero).differentiableAt
  exact hasDerivAt_comp_flow_of_hasGradientAt hf hdiff.hasGradientAt

end LieDerivativeAndOmegaLimit

section OmegaLimitSet

variable {X : Type*} [TopologicalSpace X]

private lemma eq_of_mapClusterPt_of_tendsto [T2Space X] {α : Type*} {F : Filter α}
    {u : α → X} {z y : X} (hz : MapClusterPt z F u) (htend : Tendsto u F (𝓝 y)) :
    z = y := by
  by_contra hne
  exact hz.ne (eq_bot_iff.mpr ((inf_le_inf_left (𝓝 z) htend).trans
    (disjoint_nhds_nhds.mpr hne).le_bot))

/-- The `ω`-limit set `Λ⁺(x) = ⋂ t : ℝ, closure (forwardOrbit ϕ (ϕ t x))` of an orbit of a
continuous-time flow `ϕ` on `X`. -/
def omegaLimitSet (ϕ : Flow ℝ X) (x : X) : Set X :=
  ⋂ t : ℝ, closure (Flow.forwardOrbit ϕ (ϕ t x))

/-- Definitional equality for `omegaLimitSet`. -/
lemma omegaLimitSet_def (ϕ : Flow ℝ X) (x : X) :
    omegaLimitSet ϕ x = ⋂ t : ℝ, closure (Flow.forwardOrbit ϕ (ϕ t x)) := rfl

lemma forwardOrbit_apply_eq_image_Ici (ϕ : Flow ℝ X) (t : ℝ) (x : X) :
    Flow.forwardOrbit ϕ (ϕ t x) = (fun u ↦ ϕ u x) '' Set.Ici t := by
  ext z
  rw [Flow.forwardOrbit_eq_range_nonneg]
  simp only [Set.mem_range, Subtype.exists, Set.mem_Ici, Set.mem_image]
  refine ⟨fun ⟨s, hs, hsz⟩ ↦ ⟨s + t, le_add_of_nonneg_left hs, ?_⟩,
    fun ⟨u, hu, huz⟩ ↦ ⟨u - t, sub_nonneg.mpr hu, ?_⟩⟩
  · simpa [ϕ.map_add] using hsz
  · rw [← ϕ.map_add, sub_add_cancel]
    exact huz

/-- Cluster-point characterization: `y ∈ Λ⁺(x)` if and only if `y` is a cluster point of
`t ↦ ϕ t x` as `t → +∞`. -/
theorem omegaLimitSet_eq_setOf_mapClusterPt (ϕ : Flow ℝ X) (x : X) :
    omegaLimitSet ϕ x = {y : X | MapClusterPt y atTop (fun t ↦ ϕ t x)} := by
  rw [TauCeti.setOf_mapClusterPt_atTop_eq_iInter (fun t ↦ ϕ t x) 0]
  ext y
  simp only [omegaLimitSet_def, forwardOrbit_apply_eq_image_Ici, Set.mem_iInter]
  refine ⟨fun h T ↦ h (T : ℝ), fun h t ↦ ?_⟩
  have hle : Set.Ici (max t 0) ⊆ Set.Ici t := Set.Ici_subset_Ici.mpr (le_max_left t 0)
  exact closure_mono (Set.image_mono hle) (h ⟨max t 0, le_max_right t 0⟩)

/-- Equivalence between `omegaLimitSet ϕ x` and Mathlib's `omegaLimit atTop ϕ {x}`. -/
theorem omegaLimitSet_eq_omegaLimit (ϕ : Flow ℝ X) (x : X) :
    omegaLimitSet ϕ x = omegaLimit atTop ϕ {x} := by
  ext y
  rw [omegaLimitSet_eq_setOf_mapClusterPt, Set.mem_ofPred_eq,
    mem_omegaLimit_singleton_iff_mapClusterPt]

/-- Every `ω`-limit set `Λ⁺(x)` is closed in `X`. -/
theorem isClosed_omegaLimitSet (ϕ : Flow ℝ X) (x : X) :
    IsClosed (omegaLimitSet ϕ x) :=
  isClosed_iInter fun _ ↦ isClosed_closure

/-- Every `ω`-limit set `Λ⁺(x)` is invariant under the flow `ϕ`. -/
theorem isInvariant_omegaLimitSet (ϕ : Flow ℝ X) (x : X) :
    IsInvariant ϕ (omegaLimitSet ϕ x) := by
  intro s y hy
  rw [omegaLimitSet_eq_setOf_mapClusterPt] at hy ⊢
  exact Flow.mapClusterPt_atTop_flow hy s

/-- Shifting the starting point along an orbit does not change its `ω`-limit set:
`Λ⁺(ϕ s x) = Λ⁺(x)`. -/
@[simp]
theorem omegaLimitSet_apply (ϕ : Flow ℝ X) (s : ℝ) (x : X) :
    omegaLimitSet ϕ (ϕ s x) = omegaLimitSet ϕ x := by
  ext y
  simp only [omegaLimitSet_def, forwardOrbit_apply_eq_image_Ici, Set.mem_iInter]
  constructor
  · intro h t
    have himg : ((fun u ↦ ϕ u (ϕ s x)) '' Set.Ici (t - s)) = (fun u ↦ ϕ u x) '' Set.Ici t := by
      ext z
      simp only [Set.mem_image, Set.mem_Ici, ← ϕ.map_add]
      refine ⟨fun ⟨u, hu, huz⟩ ↦ ⟨u + s, by linarith, huz⟩,
        fun ⟨w, hw, hwz⟩ ↦ ⟨w - s, by linarith, by simpa [sub_add_cancel] using hwz⟩⟩
    rw [← himg]
    exact h (t - s)
  · intro h t
    have himg : ((fun u ↦ ϕ u (ϕ s x)) '' Set.Ici t) = (fun u ↦ ϕ u x) '' Set.Ici (t + s) := by
      ext z
      simp only [Set.mem_image, Set.mem_Ici, ← ϕ.map_add]
      refine ⟨fun ⟨u, hu, huz⟩ ↦ ⟨u + s, by linarith, huz⟩,
        fun ⟨w, hw, hwz⟩ ↦ ⟨w - s, by linarith, by simpa [sub_add_cancel] using hwz⟩⟩
    rw [himg]
    exact h (t + s)

/-- If the tail `{ϕ t x | t ≥ a}` maps into a closed set `K`, then `Λ⁺(x) ⊆ K`. -/
theorem omegaLimitSet_subset_of_mapsTo_isClosed {ϕ : Flow ℝ X} {x : X} {K : Set X} {a : ℝ}
    (hK : IsClosed K) (hmaps : Set.MapsTo (fun t ↦ ϕ t x) (Set.Ici a) K) :
    omegaLimitSet ϕ x ⊆ K := by
  intro y hy
  rw [omegaLimitSet_def, Set.mem_iInter] at hy
  have hya := hy a
  rw [forwardOrbit_apply_eq_image_Ici] at hya
  exact closure_minimal hmaps.image_subset hK hya

/-- If the tail `{ϕ t x | t ≥ a}` maps into a compact set `K`, then `Λ⁺(x)` is nonempty. -/
theorem nonempty_omegaLimitSet_of_mapsTo_isCompact {ϕ : Flow ℝ X} {x : X} {K : Set X} {a : ℝ}
    (hK : IsCompact K) (hmaps : Set.MapsTo (fun t ↦ ϕ t x) (Set.Ici a) K) :
    (omegaLimitSet ϕ x).Nonempty := by
  have hev : ∀ᶠ t in atTop, ϕ t x ∈ K := (eventually_ge_atTop a).mono fun t ht ↦ hmaps ht
  obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hev)
  exact ⟨y, (omegaLimitSet_eq_setOf_mapClusterPt ϕ x).symm ▸ hy⟩

/-- If an orbit `t ↦ ϕ t x` converges to `y` as `t → +∞` in a Hausdorff space, then
`Λ⁺(x) = {y}`. -/
theorem omegaLimitSet_eq_singleton_of_tendsto [T2Space X] {ϕ : Flow ℝ X} {x y : X}
    (htend : Tendsto (fun t ↦ ϕ t x) atTop (𝓝 y)) :
    omegaLimitSet ϕ x = {y} := by
  ext z
  rw [omegaLimitSet_eq_setOf_mapClusterPt, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun hz ↦ eq_of_mapClusterPt_of_tendsto hz htend, fun h ↦ h ▸ htend.mapClusterPt⟩

/-- The `ω`-limit set of any fixed point `x` (`∀ t, ϕ t x = x`) is `{x}`. -/
theorem omegaLimitSet_eq_singleton_of_fixed [T2Space X] {ϕ : Flow ℝ X} {x : X}
    (hfix : ∀ t : ℝ, ϕ t x = x) :
    omegaLimitSet ϕ x = {x} :=
  omegaLimitSet_eq_singleton_of_tendsto (tendsto_const_nhds.congr fun t ↦ (hfix t).symm)

end OmegaLimitSet

section AttractorsAndRealms

variable {E : Type*} [PseudoMetricSpace E]

/-- An asymptotically Lyapunov stable attractor of a continuous-time flow `ϕ` on `E`
(Auslander–Bhatia–Seibert): a nonempty compact invariant subset `Y ⊆ E` that is Lyapunov stable
and uniformly attracts a metric neighborhood `Metric.thickening δ Y` in the sense that every point
in `Metric.thickening δ Y` has nonempty `ω`-limit set contained in `Y`. -/
def IsAttractor (ϕ : Flow ℝ E) (Y : Set E) : Prop :=
  Y.Nonempty ∧
    IsCompact Y ∧
    IsInvariant ϕ Y ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.thickening δ Y,
      Flow.forwardOrbit ϕ x ⊆ Metric.thickening ε Y) ∧
    (∃ δ > 0, ∀ x ∈ Metric.thickening δ Y,
      (omegaLimitSet ϕ x).Nonempty ∧ omegaLimitSet ϕ x ⊆ Y)

/-- Definitional equality for `IsAttractor`. -/
lemma isAttractor_def (ϕ : Flow ℝ E) (Y : Set E) :
    IsAttractor ϕ Y =
      (Y.Nonempty ∧
        IsCompact Y ∧
        IsInvariant ϕ Y ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.thickening δ Y,
          Flow.forwardOrbit ϕ x ⊆ Metric.thickening ε Y) ∧
        (∃ δ > 0, ∀ x ∈ Metric.thickening δ Y,
          (omegaLimitSet ϕ x).Nonempty ∧ omegaLimitSet ϕ x ⊆ Y)) := rfl

/-- The realm of attraction of `Y ⊆ E` under a flow `ϕ`: the union of all orbits whose `ω`-limit
sets are nonempty and contained in `Y`. -/
def realmOfAttraction (ϕ : Flow ℝ E) (Y : Set E) : Set E :=
  ⋃ (x : E) (_ : (omegaLimitSet ϕ x).Nonempty ∧ omegaLimitSet ϕ x ⊆ Y), Flow.orbit ϕ x

/-- Definitional equality for `realmOfAttraction`. -/
lemma realmOfAttraction_def (ϕ : Flow ℝ E) (Y : Set E) :
    realmOfAttraction ϕ Y =
      ⋃ (x : E) (_ : (omegaLimitSet ϕ x).Nonempty ∧ omegaLimitSet ϕ x ⊆ Y), Flow.orbit ϕ x := rfl

@[simp, grind =]
theorem mem_realmOfAttraction_iff (ϕ : Flow ℝ E) (Y : Set E) (z : E) :
    z ∈ realmOfAttraction ϕ Y ↔ (omegaLimitSet ϕ z).Nonempty ∧ omegaLimitSet ϕ z ⊆ Y := by
  simp only [realmOfAttraction_def, Set.mem_iUnion, Flow.mem_orbit_iff]
  constructor
  · rintro ⟨x, hx, s, rfl⟩
    rwa [omegaLimitSet_apply]
  · intro hz
    exact ⟨z, hz, 0, ϕ.map_zero_apply z⟩

/-- Set-comprehension representation of `realmOfAttraction`. -/
theorem realmOfAttraction_eq_setOf (ϕ : Flow ℝ E) (Y : Set E) :
    realmOfAttraction ϕ Y = {x : E | (omegaLimitSet ϕ x).Nonempty ∧ omegaLimitSet ϕ x ⊆ Y} := by
  ext x
  exact mem_realmOfAttraction_iff ϕ Y x

/-- A global attractor of a flow `ϕ`: an attractor whose realm of attraction is the entire space. -/
def IsGlobalAttractor (ϕ : Flow ℝ E) (Y : Set E) : Prop :=
  IsAttractor ϕ Y ∧ realmOfAttraction ϕ Y = Set.univ

/-- Definitional equality for `IsGlobalAttractor`. -/
lemma isGlobalAttractor_def (ϕ : Flow ℝ E) (Y : Set E) :
    IsGlobalAttractor ϕ Y = (IsAttractor ϕ Y ∧ realmOfAttraction ϕ Y = Set.univ) := rfl

/-- A minimal global attractor of a flow `ϕ`: a global attractor contained in every global
attractor of `ϕ`. -/
def IsMinimalGlobalAttractor (ϕ : Flow ℝ E) (Y : Set E) : Prop :=
  IsGlobalAttractor ϕ Y ∧ ∀ Z : Set E, IsGlobalAttractor ϕ Z → Y ⊆ Z

/-- Definitional equality for `IsMinimalGlobalAttractor`. -/
lemma isMinimalGlobalAttractor_def (ϕ : Flow ℝ E) (Y : Set E) :
    IsMinimalGlobalAttractor ϕ Y =
      (IsGlobalAttractor ϕ Y ∧ ∀ Z : Set E, IsGlobalAttractor ϕ Z → Y ⊆ Z) := rfl

end AttractorsAndRealms

section StrictLyapunovDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A strict Lyapunov function `V : H → ℝ` for a vector field `f` at a set `Y` on a domain
`E ⊇ Y`: `V` is `C¹` on `E`, vanishes on `Y`, is strictly positive on `E \ Y`, and has strictly
negative Lie derivative `ℒ_f V < 0` on `E \ Y`. -/
def IsStrictLyapunovOn (f : H → H) (Y E : Set H) (V : H → ℝ) : Prop :=
  Y ⊆ E ∧
    ContDiffOn ℝ 1 V E ∧
    (∀ y ∈ Y, V y = 0) ∧
    (∀ x ∈ E \ Y, 0 < V x) ∧
    (∀ x ∈ E \ Y, lieDeriv f V x < 0)

/-- Definitional equality for `IsStrictLyapunovOn`. -/
lemma isStrictLyapunovOn_def (f : H → H) (Y E : Set H) (V : H → ℝ) :
    IsStrictLyapunovOn f Y E V =
      (Y ⊆ E ∧
        ContDiffOn ℝ 1 V E ∧
        (∀ y ∈ Y, V y = 0) ∧
        (∀ x ∈ E \ Y, 0 < V x) ∧
        (∀ x ∈ E \ Y, lieDeriv f V x < 0)) := rfl

/-- A global strict Lyapunov function `V : H → ℝ` for a vector field `f` at a set `Y` defined on
the whole ambient space `H`. -/
def IsStrictLyapunov (f : H → H) (Y : Set H) (V : H → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧
    (∀ y ∈ Y, V y = 0) ∧
    (∀ x ∉ Y, 0 < V x) ∧
    (∀ x ∉ Y, lieDeriv f V x < 0)

/-- Definitional equality for `IsStrictLyapunov`. -/
lemma isStrictLyapunov_def (f : H → H) (Y : Set H) (V : H → ℝ) :
    IsStrictLyapunov f Y V =
      (ContDiff ℝ 1 V ∧
        (∀ y ∈ Y, V y = 0) ∧
        (∀ x ∉ Y, 0 < V x) ∧
        (∀ x ∉ Y, lieDeriv f V x < 0)) := rfl

@[simp, grind =]
theorem isStrictLyapunovOn_univ_iff (f : H → H) (Y : Set H) (V : H → ℝ) :
    IsStrictLyapunovOn f Y Set.univ V ↔ IsStrictLyapunov f Y V := by
  simp [isStrictLyapunovOn_def, isStrictLyapunov_def, contDiffOn_univ]

end StrictLyapunovDefinitions

section DissatisfactionLyapunov

variable {N : Type*} [Fintype N] [Nonempty N]

/-- Exact formula for the Lie derivative of the dissatisfaction field `ϑ` along the cohesion vector
field `φ`: `ℒ_φ ϑ(x) = -‖φ(x)‖^2`. -/
theorem lieDeriv_dissatisfaction (v : Coalition N → ℝ) (x : Preimputation N) :
    lieDeriv (cohesionField v) (dissatisfaction v) x = -‖cohesionField v x‖ ^ 2 := by
  rw [lieDeriv_def, gradient_dissatisfaction, inner_neg_left, real_inner_self_eq_norm_sq]

/-- The dissatisfaction scalar field `ϑ` is a global strict Lyapunov function for the cohesion
vector field `φ` at the core `C(v)` on `Preimputation N` whenever `(N, v)` is a balanced game
normalized by `v(N) = 0`. -/
theorem isStrictLyapunov_dissatisfaction {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0) :
    IsStrictLyapunov (cohesionField v) (coreSet v) (dissatisfaction v) := by
  refine ⟨contDiff_dissatisfaction v,
    fun y hy ↦ (mem_coreSet_iff_dissatisfaction_eq_zero v y).mp hy,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact lt_of_le_of_ne (dissatisfaction_nonneg v x)
      (Ne.symm (mt (mem_coreSet_iff_dissatisfaction_eq_zero v x).mpr hx))
  · rw [lieDeriv_dissatisfaction]
    have hne : cohesionField v x ≠ 0 :=
      mt (mem_coreSet_iff_cohesionField_eq_zero hv hvN x).mpr hx
    have hnorm : 0 < ‖cohesionField v x‖ := norm_pos_iff.mpr hne
    linarith [sq_pos_of_pos hnorm]

end DissatisfactionLyapunov

section LyapunovSufficiency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H]

/-- Any compact invariant set `M ⊆ H` for a globally Lipschitz vector field `f` that admits a
globally defined uniformly unbounded strict Lyapunov function `V` is a global attractor of the
flow generated by `f`. -/
theorem isGlobalAttractor_of_isStrictLyapunov {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    {M : Set H} (hM_comp : IsCompact M)
    (hM_inv : IsInvariant (TauCeti.flowOfLipschitz f hf) M)
    {V : H → ℝ} (hV_lyap : IsStrictLyapunov f M V)
    (hV_unb : ∀ α > 0, ∃ K_set : Set H, IsCompact K_set ∧ ∀ x ∉ K_set, α ≤ V x) :
    IsGlobalAttractor (TauCeti.flowOfLipschitz f hf) M := by
  set Φ := TauCeti.flowOfLipschitz f hf
  have hV_cont : Continuous V := hV_lyap.1.continuous
  have hV_nonneg : ∀ x : H, 0 ≤ V x := fun x ↦ by
    by_cases hx : x ∈ M
    · exact (hV_lyap.2.1 x hx).ge
    · exact (hV_lyap.2.2.1 x hx).le
  have hlie_nonpos : ∀ x : H, lieDeriv f V x ≤ 0 := fun x ↦ by
    by_cases hx : x ∈ M
    · have hconst : (fun s : ℝ ↦ V (Φ s x)) = fun _ ↦ (0 : ℝ) := by
        ext s
        exact hV_lyap.2.1 (Φ s x) (hM_inv s hx)
      have hd1 : HasDerivAt (fun s : ℝ ↦ V (Φ s x)) (lieDeriv f V x) 0 := by
        simpa [Φ] using hasDerivAt_comp_flow_of_contDiff hf hV_lyap.1 x 0
      have hd2 : HasDerivAt (fun s : ℝ ↦ V (Φ s x)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall (congrFun hconst))
      exact (hd1.unique hd2).le
    · exact (hV_lyap.2.2.2 x hx).le
  have hV_anti : ∀ x : H, Antitone (fun t : ℝ ↦ V (Φ t x)) := fun x ↦
    antitone_of_deriv_nonpos
      (fun t ↦ (hasDerivAt_comp_flow_of_contDiff hf hV_lyap.1 x t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_comp_flow_of_contDiff hf hV_lyap.1 x t).deriv]
        exact hlie_nonpos (Φ t x)
  have hM_ne : M.Nonempty := by
    by_cases h0 : (0 : H) ∈ M
    · exact ⟨0, h0⟩
    · have h0_pos : 0 < V 0 := hV_lyap.2.2.1 0 h0
      obtain ⟨K_set, hK_comp, hK_unb⟩ := hV_unb (V 0 + 1) (by linarith)
      have h0K : (0 : H) ∈ K_set := by
        by_contra hnot
        have := hK_unb 0 hnot
        linarith
      obtain ⟨x₀, -, hx₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ hV_cont.continuousOn
      have hx₀_le : V x₀ ≤ V 0 := hx₀_min h0K
      have hx₀_global : IsLocalMin V x₀ := by
        refine Filter.Eventually.of_forall fun z ↦ ?_
        by_cases hz : z ∈ K_set
        · exact hx₀_min hz
        · have hz_ge := hK_unb z hz
          linarith
      have hfderiv : fderiv ℝ V x₀ = 0 := hx₀_global.fderiv_eq_zero
      have hgrad : ∇ V x₀ = 0 := by
        rw [gradient, hfderiv, map_zero]
      have hlie0 : lieDeriv f V x₀ = 0 := by
        rw [lieDeriv_def, hgrad, inner_zero_left]
      by_contra hempty
      have hx₀_not : x₀ ∉ M := fun hm ↦ hempty ⟨x₀, hm⟩
      linarith [hV_lyap.2.2.2 x₀ hx₀_not]
  have hcthick_comp : ∀ r : ℝ, IsCompact (Metric.cthickening r M) := fun r ↦
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hM_comp.isBounded.cthickening
  have hstab : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.thickening δ M,
      Flow.forwardOrbit Φ x ⊆ Metric.thickening ε M := by
    intro ε hε
    let A : Set H := Metric.cthickening ε M \ Metric.thickening (ε / 2) M
    have hA_comp : IsCompact A := (hcthick_comp ε).diff Metric.isOpen_thickening
    have hA_pos : ∀ z ∈ A, 0 < V z := fun z hz ↦ by
      refine hV_lyap.2.2.1 z fun hzM ↦ ?_
      have hmem : z ∈ Metric.thickening (ε / 2) M :=
        (Metric.mem_thickening_iff_infDist_lt hM_ne).mpr (by
          rw [Metric.infDist_zero_of_mem hzM]
          positivity)
      exact hz.2 hmem
    obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ z ∈ A, m ≤ V z := by
      by_cases hA_ne : A.Nonempty
      · obtain ⟨z₀, hz₀, hz₀_min⟩ := hA_comp.exists_isMinOn hA_ne hV_cont.continuousOn
        exact ⟨V z₀, hA_pos z₀ hz₀, fun z hz ↦ hz₀_min hz⟩
      · exact ⟨1, zero_lt_one, fun z hz ↦ absurd ⟨z, hz⟩ hA_ne⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hM_comp.exists_thickening_subset_open
      (isOpen_lt hV_cont continuous_const)
      fun y hy ↦ by simp only [Set.mem_ofPred_eq, hV_lyap.2.1 y hy]; exact hm_pos
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (by positivity), fun x hx z hz ↦ ?_⟩
    rw [Flow.forwardOrbit_eq_range_nonneg] at hz
    obtain ⟨⟨t, ht⟩, rfl⟩ := hz
    rw [Metric.mem_thickening_iff_infDist_lt hM_ne] at hx ⊢
    by_contra hge
    push Not at hge
    have hg_cont : ContinuousOn (fun s : ℝ ↦ Metric.infDist (Φ s x) M) (Set.Icc 0 t) :=
      ((Metric.continuous_infDist_pt M).comp
        (Φ.continuous continuous_id continuous_const)).continuousOn
    have hg0 : Metric.infDist (Φ 0 x) M ≤ ε := by
      rw [Φ.map_zero_apply]
      exact hx.le.trans ((min_le_right _ _).trans (by linarith))
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht hg_cont ⟨hg0, hge⟩
    dsimp only at hgs
    obtain ⟨y, hyM, hyd⟩ := hM_comp.exists_infDist_eq_dist hM_ne (Φ s x)
    have hsA : Φ s x ∈ A := by
      refine ⟨Metric.mem_cthickening_of_dist_le (Φ s x) y ε M hyM (by linarith), ?_⟩
      rw [Metric.mem_thickening_iff_infDist_lt hM_ne]
      linarith
    have hVs_ge : m ≤ V (Φ s x) := hm_le (Φ s x) hsA
    have hVs_le : V (Φ s x) ≤ V x := by simpa [Φ] using hV_anti x hs.1
    have hVx_lt : V x < m := hδ₁_sub ((Metric.mem_thickening_iff_infDist_lt hM_ne).mpr
      (hx.trans_le (min_le_left _ _)))
    linarith
  have hattr : ∀ x : H, (omegaLimitSet Φ x).Nonempty ∧ omegaLimitSet Φ x ⊆ M := by
    intro x
    obtain ⟨K_set, hK_comp, hK_unb⟩ := hV_unb (V x + 1) (by linarith [hV_nonneg x])
    have hmaps : Set.MapsTo (fun t ↦ Φ t x) (Set.Ici 0) K_set := fun t ht ↦ by
      by_contra hnot
      have hge := hK_unb (Φ t x) hnot
      have hle : V (Φ t x) ≤ V (Φ 0 x) := hV_anti x ht
      rw [Φ.map_zero_apply] at hle
      linarith
    refine ⟨nonempty_omegaLimitSet_of_mapsTo_isCompact hK_comp hmaps, fun z hz ↦ ?_⟩
    by_contra hzM
    have hlie_neg : lieDeriv f V z < 0 := hV_lyap.2.2.2 z hzM
    have hderiv0 : HasDerivAt (fun s : ℝ ↦ V (Φ s z)) (lieDeriv f V z) 0 := by
      simpa [Φ] using hasDerivAt_comp_flow_of_contDiff hf hV_lyap.1 z 0
    have htend_slope : Tendsto (fun s : ℝ ↦ (s - 0)⁻¹ • (V (Φ s z) - V (Φ 0 z)))
        (𝓝[≠] 0) (𝓝 (lieDeriv f V z)) := hderiv0.tendsto_slope
    have hslope_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s - 0)⁻¹ * (V (Φ s z) - V z) < 0 := by
      have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 (lieDeriv f V z) := Iio_mem_nhds hlie_neg
      have hle_filt : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 :=
        nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt hs
      filter_upwards [(htend_slope.mono_left hle_filt) hmem] with s hs
      simpa [Φ] using hs
    obtain ⟨s₀, hs₀_neg, hs₀_pos⟩ := (hslope_neg.and self_mem_nhdsWithin).exists
    have hs₀_gt : (0 : ℝ) < s₀ := hs₀_pos
    have hVs₀_lt : V (Φ s₀ z) < V z := by
      have hsub : V (Φ s₀ z) - V z < 0 := by
        by_contra hge
        push Not at hge
        have hnonneg : 0 ≤ (s₀ - 0)⁻¹ * (V (Φ s₀ z) - V z) :=
          mul_nonneg (inv_nonneg.mpr (by linarith)) hge
        linarith
      linarith
    have hs₀z_mem : Φ s₀ z ∈ omegaLimitSet Φ x := isInvariant_omegaLimitSet Φ x s₀ hz
    rw [omegaLimitSet_eq_setOf_mapClusterPt] at hz hs₀z_mem
    have hclust1 : MapClusterPt (V z) atTop (fun t ↦ V (Φ t x)) :=
      MapClusterPt.continuousAt_comp hV_cont.continuousAt hz
    have hclust2 : MapClusterPt (V (Φ s₀ z)) atTop (fun t ↦ V (Φ t x)) :=
      MapClusterPt.continuousAt_comp hV_cont.continuousAt hs₀z_mem
    have htendV : Tendsto (fun t ↦ V (Φ t x)) atTop (𝓝 (⨅ t : ℝ, V (Φ t x))) :=
      tendsto_atTop_ciInf (hV_anti x) ⟨0, Set.forall_mem_range.mpr fun t ↦ hV_nonneg (Φ t x)⟩
    have heq1 : V z = ⨅ t : ℝ, V (Φ t x) := eq_of_mapClusterPt_of_tendsto hclust1 htendV
    have heq2 : V (Φ s₀ z) = ⨅ t : ℝ, V (Φ t x) :=
      eq_of_mapClusterPt_of_tendsto hclust2 htendV
    linarith
  obtain ⟨δ, hδ_pos, _⟩ := hstab 1 zero_lt_one
  refine ⟨⟨hM_ne, hM_comp, hM_inv, hstab, ⟨δ, hδ_pos, fun x _ ↦ hattr x⟩⟩, ?_⟩
  ext x
  simp [hattr x]

end LyapunovSufficiency

section CoreAttractionMainTheorems

variable {N : Type*} [Fintype N] [Nonempty N]

/-- For any balanced cooperative TU game `(N, v)` normalized by `v(N) = 0`, the core `C(v)` is
a global attractor of the cohesion flow `Φ`. -/
theorem isGlobalAttractor_coreSet {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0) :
    IsGlobalAttractor (cohesionFlow v) (coreSet v) := by
  refine isGlobalAttractor_of_isStrictLyapunov (lipschitzWith_cohesionField v)
    (isCompact_coreSet v) (isInvariant_coreSet_cohesionFlow v)
    (isStrictLyapunov_dissatisfaction hv hvN) fun α hα ↦ ?_
  obtain ⟨K_set, -, hK_comp, hK_unb⟩ := isUniformlyUnboundedOn_dissatisfaction v α hα
  exact ⟨K_set, hK_comp, fun x hx ↦ hK_unb x ⟨Set.mem_univ x, hx⟩⟩

/-- Every global attractor of `cohesionFlow v` contains the core `C(v)`. -/
theorem coreSet_subset_of_isGlobalAttractor {v : Coalition N → ℝ} {Z : Set (Preimputation N)}
    (hZ : IsGlobalAttractor (cohesionFlow v) Z) :
    coreSet v ⊆ Z := by
  intro x hx
  have hmem : x ∈ realmOfAttraction (cohesionFlow v) Z := by
    rw [hZ.2]
    exact Set.mem_univ x
  rw [mem_realmOfAttraction_iff] at hmem
  have hω : omegaLimitSet (cohesionFlow v) x = {x} :=
    omegaLimitSet_eq_singleton_of_fixed (forall_cohesionFlow_eq_self_of_mem_coreSet hx)
  rw [hω, Set.singleton_subset_iff] at hmem
  exact hmem.2

/-- For any balanced cooperative TU game `(N, v)` normalized by `v(N) = 0`, the core `C(v)` is a
minimal global attractor of the cohesion flow `Φ`. -/
theorem isMinimalGlobalAttractor_coreSet {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0) :
    IsMinimalGlobalAttractor (cohesionFlow v) (coreSet v) :=
  ⟨isGlobalAttractor_coreSet hv hvN, fun _ hZ ↦ coreSet_subset_of_isGlobalAttractor hZ⟩

/-- Uniqueness of the minimal global attractor: for any balanced normalized game `(N, v)`, every
minimal global attractor of `cohesionFlow v` coincides with `C(v)`. -/
theorem eq_coreSet_of_isMinimalGlobalAttractor {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0)
    {Z : Set (Preimputation N)} (hZ : IsMinimalGlobalAttractor (cohesionFlow v) Z) :
    Z = coreSet v :=
  Set.Subset.antisymm (hZ.2 (coreSet v) (isGlobalAttractor_coreSet hv hvN))
    (coreSet_subset_of_isGlobalAttractor hZ.1)

/-- For any balanced normalized game `(N, v)`, every compact invariant subset `Y ⊆ X` of
`cohesionFlow v` is contained in the core `C(v)`. -/
theorem subset_coreSet_of_isCompact_isInvariant {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0)
    {Y : Set (Preimputation N)} (hY_comp : IsCompact Y)
    (hY_inv : IsInvariant (cohesionFlow v) Y) :
    Y ⊆ coreSet v := by
  intro y hy
  by_contra hy_not
  have hVy_pos : 0 < dissatisfaction v y :=
    lt_of_le_of_ne (dissatisfaction_nonneg v y)
      (Ne.symm (mt (mem_coreSet_iff_dissatisfaction_eq_zero v y).mpr hy_not))
  let u : ℝ → Preimputation N := fun s ↦ cohesionFlow v (-s) y
  have hu_mem : ∀ s : ℝ, u s ∈ Y := fun s ↦ hY_inv (-s) hy
  have hev : ∀ᶠ s in atTop, u s ∈ Y := Eventually.of_forall hu_mem
  obtain ⟨z, -, hz_clust⟩ := hY_comp.exists_mapClusterPt (tendsto_principal.mpr hev)
  let f : ℝ → ℝ := fun s ↦ dissatisfaction v (u s)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (‖cohesionField v (u s)‖ ^ 2) s := fun s ↦ by
    have h1 : HasDerivAt
        (fun t ↦ dissatisfaction v (TauCeti.flowOfLipschitz (cohesionField v)
          (lipschitzWith_cohesionField v) t y))
        (lieDeriv (cohesionField v) (dissatisfaction v) (cohesionFlow v (-s) y)) (-s) := by
      rw [← cohesionFlow_def]
      exact hasDerivAt_comp_flow_of_contDiff (lipschitzWith_cohesionField v)
        (contDiff_dissatisfaction v) y (-s)
    have h2 : HasDerivAt (fun r : ℝ ↦ -r) (-1) s := (hasDerivAt_id s).neg
    have hcomp := h1.scomp s h2
    rw [lieDeriv_dissatisfaction] at hcomp
    convert hcomp using 1
    · ext r
      simp [f, u, cohesionFlow_def]
    · ring
  have hf_mono : Monotone f :=
    monotone_of_deriv_nonneg (fun s ↦ (hf_deriv s).differentiableAt) fun s ↦ by
      rw [(hf_deriv s).deriv]
      exact sq_nonneg _
  have hbdd : BddAbove (Set.range f) := by
    obtain ⟨M_val, hM_val⟩ := (hY_comp.image (continuous_dissatisfaction v)).bddAbove
    exact ⟨M_val, fun r ⟨s, hrs⟩ ↦ hrs ▸ hM_val (Set.mem_image_of_mem _ (hu_mem s))⟩
  let L : ℝ := ⨆ s : ℝ, f s
  have htend : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciSup hf_mono hbdd
  have hL_pos : 0 < L := by
    have hf0_le : f 0 ≤ L := le_ciSup hbdd 0
    have hf0_eq : f 0 = dissatisfaction v y := by simp [f, u]
    linarith
  have hflow_L : ∀ τ : ℝ, dissatisfaction v (cohesionFlow v τ z) = L := fun τ ↦ by
    have hshift : Tendsto (fun s : ℝ ↦ s - τ) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-τ) tendsto_id
    have hclust_shift : MapClusterPt (cohesionFlow v τ z) atTop
        (fun s ↦ cohesionFlow v τ (u s)) :=
      MapClusterPt.continuousAt_comp
        ((cohesionFlow v).continuous_toFun τ).continuousAt hz_clust
    have hu_shift : (fun s ↦ cohesionFlow v τ (u s)) = fun s ↦ u (s - τ) := by
      ext s
      simp only [u, ← (cohesionFlow v).map_add]
      rw [show τ + -s = -(s - τ) by ring]
    rw [hu_shift] at hclust_shift
    have hclust_f_shift : MapClusterPt (dissatisfaction v (cohesionFlow v τ z)) atTop
        (fun s ↦ f (s - τ)) :=
      MapClusterPt.continuousAt_comp
        (continuous_dissatisfaction v).continuousAt hclust_shift
    have htend_shift : Tendsto (fun s ↦ f (s - τ)) atTop (𝓝 L) := htend.comp hshift
    exact eq_of_mapClusterPt_of_tendsto hclust_f_shift htend_shift
  have hconst_z : (fun τ : ℝ ↦ dissatisfaction v (cohesionFlow v τ z)) = fun _ ↦ L :=
    funext hflow_L
  have hd1 : HasDerivAt (fun τ : ℝ ↦ dissatisfaction v (cohesionFlow v τ z))
      (lieDeriv (cohesionField v) (dissatisfaction v) z) 0 := by
    simpa [cohesionFlow_def] using hasDerivAt_comp_flow_of_contDiff
      (lipschitzWith_cohesionField v) (contDiff_dissatisfaction v) z 0
  have hd2 : HasDerivAt (fun τ : ℝ ↦ dissatisfaction v (cohesionFlow v τ z)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) L).congr_of_eventuallyEq (.of_forall (congrFun hconst_z))
  have hlie0 : lieDeriv (cohesionField v) (dissatisfaction v) z = 0 := hd1.unique hd2
  rw [lieDeriv_dissatisfaction, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hlie0
  have hz_core : z ∈ coreSet v := (mem_coreSet_iff_cohesionField_eq_zero hv hvN z).mpr hlie0
  have hz_diss0 : dissatisfaction v z = 0 :=
    (mem_coreSet_iff_dissatisfaction_eq_zero v z).mp hz_core
  have hz_L : dissatisfaction v z = L := by simpa using hflow_L 0
  linarith

private lemma coreSet_subset_of_isAttractor_of_subset (v : Coalition N → ℝ)
    {Y : Set (Preimputation N)} (hY_attr : IsAttractor (cohesionFlow v) Y)
    (hsub : Y ⊆ coreSet v) :
    coreSet v ⊆ Y := by
  intro z hz_core
  by_contra hzY
  obtain ⟨y₀, hy₀⟩ := hY_attr.1
  let p : ℝ → Preimputation N := fun θ ↦ (1 - θ) • y₀ + θ • z
  have hp_cont : Continuous p := by fun_prop
  have hp_mem_core : ∀ θ ∈ Set.Icc (0 : ℝ) 1, p θ ∈ coreSet v := fun θ hθ ↦
    convex_coreSet v (hsub hy₀) hz_core (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  let S : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | p θ ∈ Y}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hY_attr.2.1.isClosed.preimage hp_cont)
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [p] using hy₀⟩
  have hS_bdd : BddAbove S := ⟨1, fun θ hθ ↦ hθ.1.2⟩
  let θ₀ : ℝ := sSup S
  have hθ₀_mem : θ₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hθ₀_lt : θ₀ < 1 := by
    refine lt_of_le_of_ne hθ₀_mem.1.2 fun h1 ↦ hzY ?_
    have hmem1 := h1 ▸ hθ₀_mem.2
    simpa [p] using hmem1
  obtain ⟨δ, hδ_pos, hδ_attr⟩ := hY_attr.2.2.2.2
  let d : ℝ := ‖z - y₀‖ + 1
  have hd_pos : 0 < d := by positivity
  let θ₁ : ℝ := min 1 (θ₀ + δ / (2 * d))
  have hθ₁_gt : θ₀ < θ₁ := lt_min hθ₀_lt (by linarith [div_pos hδ_pos (by positivity : 0 < 2 * d)])
  have hθ₁_le : θ₁ ≤ 1 := min_le_left 1 _
  have hθ₁_notS : θ₁ ∉ S := fun h ↦ not_lt.mpr (le_csSup hS_bdd h) hθ₁_gt
  have hθ₁_notY : p θ₁ ∉ Y := fun h ↦ hθ₁_notS ⟨⟨by linarith [hθ₀_mem.1.1], hθ₁_le⟩, h⟩
  have hdist : dist (p θ₁) (p θ₀) < δ := by
    rw [dist_eq_norm]
    have hdiff : p θ₁ - p θ₀ = (θ₁ - θ₀) • (z - y₀) := by
      simp only [p]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ₁_gt.le)]
    have hsub_le : θ₁ - θ₀ ≤ δ / (2 * d) := by
      have : θ₁ ≤ θ₀ + δ / (2 * d) := min_le_right 1 _
      linarith
    have hnorm_lt : ‖z - y₀‖ < d := by linarith
    calc
      (θ₁ - θ₀) * ‖z - y₀‖ ≤ (δ / (2 * d)) * d := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ_pos
  have hthick : p θ₁ ∈ Metric.thickening δ Y :=
    (Metric.mem_thickening_iff_infDist_lt hY_attr.1).mpr
      (lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hθ₀_mem.2) hdist)
  have hpθ₁_core : p θ₁ ∈ coreSet v :=
    hp_mem_core θ₁ ⟨by linarith [hθ₀_mem.1.1], hθ₁_le⟩
  have hω : omegaLimitSet (cohesionFlow v) (p θ₁) = {p θ₁} :=
    omegaLimitSet_eq_singleton_of_fixed (forall_cohesionFlow_eq_self_of_mem_coreSet hpθ₁_core)
  have hsubY := (hδ_attr (p θ₁) hthick).2
  rw [hω, Set.singleton_subset_iff] at hsubY
  exact hθ₁_notY hsubY

/-- Under the flow-invariance condition (`IsInvariant (cohesionFlow v) Y`), any attractor `Y`
(local or global) of `cohesionFlow v` for a balanced normalized game equals `C(v)`. -/
theorem eq_coreSet_of_isAttractor {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0)
    {Y : Set (Preimputation N)} (hY : IsAttractor (cohesionFlow v) Y) :
    Y = coreSet v := by
  have hsub : Y ⊆ coreSet v := subset_coreSet_of_isCompact_isInvariant hv hvN hY.2.1 hY.2.2.1
  exact Set.Subset.antisymm hsub (coreSet_subset_of_isAttractor_of_subset v hY hsub)

/-- Uniqueness of the global attractor: for any balanced normalized game `(N, v)`, `C(v)` is the
unique global attractor of `cohesionFlow v`. -/
theorem eq_coreSet_of_isGlobalAttractor {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0)
    {Z : Set (Preimputation N)} (hZ : IsGlobalAttractor (cohesionFlow v) Z) :
    Z = coreSet v :=
  eq_coreSet_of_isAttractor hv hvN hZ.1

/-- No strict subset `Y ⊂ C(v)` of the core can be an attractor of `cohesionFlow v`. -/
theorem not_isAttractor_of_ssubset_coreSet (v : Coalition N → ℝ)
    {Y : Set (Preimputation N)} (hY : Y ⊂ coreSet v) :
    ¬ IsAttractor (cohesionFlow v) Y := by
  intro hY_attr
  obtain ⟨z, hz_core, hzY⟩ := Set.exists_of_ssubset hY
  exact hzY (coreSet_subset_of_isAttractor_of_subset v hY_attr hY.subset hz_core)

end CoreAttractionMainTheorems

end Papers.arxiv_2507_02918
