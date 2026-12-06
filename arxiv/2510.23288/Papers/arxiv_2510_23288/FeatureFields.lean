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

public import PaperLib.Combinatorics.SimpleGraph.NetworkTorsor.AssociatedSheaf
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2510_23288.Synchronization

/-!
# Associated Vector Sheaves, Feature Fields, and Frustration Functional

Formalization in Lean 4 under standard Lean axioms of Section 4.1 and Appendices B.1–B.2 of Li,
Arya, and Ghrist (`arXiv:2510.23288v1`): the associated vector sheaf $\mathcal{E} = \mathcal{P}^\psi
\times_\rho F$, feature fields $\Gamma(X, \mathcal{E})$, the gauge-covariant canonical $k$-linear
equivalence between feature fields and feature-synchronized vertex assignments, and the
gauge-invariant frustration functional $\eta_F(f; X, \psi)$ characterizing global sections.

## Main declarations

* **Associated vector sheaves and feature fields**:
  `Papers.arxiv_2510_23288.associatedVectorSheaf`,
  `Papers.arxiv_2510_23288.potentialStalkOne`,
  `Papers.arxiv_2510_23288.featureFieldEquivSync`,
  `Papers.arxiv_2510_23288.gaugeTransformFeature_section_comm`.
* **Graph volume and frustration functional**:
  `Papers.arxiv_2510_23288.graphVolume`,
  `Papers.arxiv_2510_23288.graphVolume_eq_two_mul_card_edges`,
  `Papers.arxiv_2510_23288.edgeResidualSq`,
  `Papers.arxiv_2510_23288.frustrationFunctional`,
  `Papers.arxiv_2510_23288.frustrationFunctional_nonneg`,
  `Papers.arxiv_2510_23288.frustrationFunctional_eq_zero_iff`,
  `Papers.arxiv_2510_23288.frustrationFunctional_eq_zero_iff_exists_section`,
  `Papers.arxiv_2510_23288.frustrationFunctional_gaugeInvariant`.
* **Orthogonal representations and non-vacuity witnesses**:
  `Papers.arxiv_2510_23288.soOrthogonalRep`,
  `Papers.arxiv_2510_23288.soOrthogonalRep_apply`,
  `Papers.arxiv_2510_23288.soOrthogonalRep_isometry`,
  `Papers.arxiv_2510_23288.planarWitnessOrthogonalRep`,
  `Papers.arxiv_2510_23288.planarWitnessOrthogonalRep_isometry`,
  `Papers.arxiv_2510_23288.frustrationFunctional_witness_zero`,
  `Papers.arxiv_2510_23288.frustrationFunctional_witness_pos`,
  `Papers.arxiv_2510_23288.exists_frustrationFunctional_witness_zero`,
  `Papers.arxiv_2510_23288.exists_frustrationFunctional_witness_pos`,
  `Papers.arxiv_2510_23288.exists_associatedVectorSheaf_nontrivial_section`.

## Source correspondence

* Daiyuan Li, Shreya Arya, Robert Ghrist, "Learning from Frustration: Torsor CNNs on Graphs",
  arXiv:2510.23288 (v1):
  - Associated vector sheaf $\mathcal{E} = \mathcal{P}^\psi \times_\rho F$ and feature fields
    (`def:assoc-sheaf`, Section 4.1).
  - Canonical correspondence between feature fields $\Gamma(X, \mathcal{E})$ and feature
    synchronization solutions and its gauge invariance (`prop:sections-equals-sync`,
    `app:proof of prop_sections`).
  - Normalized frustration functional $\eta_F(f; X, \psi)$, zero-frustration characterization of
    global sections, and gauge invariance (`cor:frustration`, `app:proof of frustration`).

## Formalization notes

None.
-/

public section

universe u x y z

open scoped RightActions Sym2 PaperLib.MulOpposite
open PaperLib

namespace Papers.arxiv_2510_23288

/-! ### Associated Vector Sheaves and Feature Fields -/

section FeatureFields

variable {V : Type u} {X : SimpleGraph V} {k : Type y} {G : Type x} {F : Type z}
  [CommRing k] [Group G] [AddCommGroup F] [Module k F]

/-- The associated vector sheaf `E = P^ψ ×_ρ F` induced by an edge potential `ψ` and a linear
representation `ρ : Representation k G F`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev associatedVectorSheaf
    (ψ : X.EdgePotential G) (ρ : Representation k G F) : X.NetworkSheaf :=
  ψ.networkTorsor.associatedSheaf ρ

/-- The identity element `1 : G` viewed in the vertex stalk `ψ.networkTorsor.vertexStalk v`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def potentialStalkOne (ψ : X.EdgePotential G) (v : V) :
    ψ.networkTorsor.vertexStalk v :=
  (1 : G)

/-- In the identity gauge (`1 : G` at each vertex), a global section `σ` of `associatedVectorSheaf
ψ ρ` is represented by a feature-synchronized function `f : V → F` via `σ.val v = mk 1 (f v)`.
This yields a canonical `k`-linear equivalence `(associatedVectorSheaf ψ ρ).Section ≃ₗ[k]
FeatureSyncSubmodule ρ ψ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def featureFieldEquivSync
    (ψ : X.EdgePotential G) (ρ : Representation k G F) :
    (associatedVectorSheaf ψ ρ).Section ≃ₗ[k] FeatureSyncSubmodule ρ ψ where
  toFun σ :=
    { val := fun v ↦
        Representation.AssociatedFiber.pointEquiv ρ (potentialStalkOne ψ v) (σ.val v)
      property := fun d ↦ by
        let e : X.edgeSet := ⟨d.edge, d.edge_mem⟩
        have hu : d.fst ∈ (e : Sym2 V) := Sym2.mem_mk_left d.fst d.snd
        have hv : d.snd ∈ (e : Sym2 V) := Sym2.mem_mk_right d.fst d.snd
        obtain ⟨pu, wu, hpu⟩ := Representation.AssociatedFiber.exists_mk (σ.val d.fst)
        obtain ⟨pv, wv, hpv⟩ := Representation.AssociatedFiber.exists_mk (σ.val d.snd)
        let gu : G := pu
        let gv : G := pv
        have hcomp := σ.isCompatible e hu hv
        rw [hpu, hpv] at hcomp
        change Representation.AssociatedFiber.mk (ψ.networkTorsor.res d.fst e hu pu) wu =
          Representation.AssociatedFiber.mk (ψ.networkTorsor.res d.snd e hv pv) wv at hcomp
        rw [Representation.AssociatedFiber.mk_eq_mk] at hcomp
        have hdiff : rightTorsorDiff (ψ.networkTorsor.res d.fst e hu gu)
            (ψ.networkTorsor.res d.snd e hv gv) = gu⁻¹ * ψ d * gv :=
          SimpleGraph.EdgePotential.networkTorsor_res_rightTorsorDiff_of_adj ψ d.adj e hu hv gu gv
        dsimp only
        rw [hpu, hpv, Representation.AssociatedFiber.pointEquiv_mk,
          Representation.AssociatedFiber.pointEquiv_mk]
        have hpu1 : rightTorsorDiff (potentialStalkOne ψ d.fst) pu = gu := by
          change rightTorsorDiff (1 : G) gu = gu
          simp
        have hpv1 : rightTorsorDiff (potentialStalkOne ψ d.snd) pv = gv := by
          change rightTorsorDiff (1 : G) gv = gv
          simp
        rw [hpu1, hpv1, hcomp, hdiff, map_mul, map_mul]
        simp [mul_apply_eq_comp, Representation.self_inv_apply] }
  invFun f :=
    { val := fun v ↦ Representation.AssociatedFiber.mk (potentialStalkOne ψ v) (f.1 v)
      isCompatible' := fun e u v hu hv ↦ by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : X.Adj a b := he
          simp only [Sym2.mem_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · rfl
          · have hadj : X.Adj u v := hab
            change Representation.AssociatedFiber.mk
                (ψ.networkTorsor.res u ⟨s(u, v), he⟩ hu (1 : G)) (f.1 u) =
              Representation.AssociatedFiber.mk
                (ψ.networkTorsor.res v ⟨s(u, v), he⟩ hv (1 : G)) (f.1 v)
            rw [Representation.AssociatedFiber.mk_eq_mk]
            have hdiff := SimpleGraph.EdgePotential.networkTorsor_res_rightTorsorDiff_of_adj
              ψ hadj ⟨s(u, v), he⟩ hu hv (1 : G) (1 : G)
            rw [inv_one, one_mul, mul_one] at hdiff
            change f.1 u = ρ (rightTorsorDiff
              (ψ.networkTorsor.res u ⟨s(u, v), he⟩ hu (1 : G))
              (ψ.networkTorsor.res v ⟨s(u, v), he⟩ hv (1 : G))) (f.1 v)
            rw [hdiff]
            exact f.2 ⟨(u, v), hadj⟩
          · have hadj : X.Adj v u := hab
            change Representation.AssociatedFiber.mk
                (ψ.networkTorsor.res u ⟨s(v, u), he⟩ hu (1 : G)) (f.1 u) =
              Representation.AssociatedFiber.mk
                (ψ.networkTorsor.res v ⟨s(v, u), he⟩ hv (1 : G)) (f.1 v)
            rw [Representation.AssociatedFiber.mk_eq_mk]
            have hdiff := SimpleGraph.EdgePotential.networkTorsor_res_rightTorsorDiff_of_adj
              ψ hadj ⟨s(v, u), he⟩ hv hu (1 : G) (1 : G)
            rw [inv_one, one_mul, mul_one, ← rightTorsorDiff_symm] at hdiff
            change f.1 u = ρ (rightTorsorDiff
              (ψ.networkTorsor.res u ⟨s(v, u), he⟩ hu (1 : G))
              (ψ.networkTorsor.res v ⟨s(v, u), he⟩ hv (1 : G))) (f.1 v)
            rw [← inv_inv (rightTorsorDiff _ _), hdiff]
            exact ((Representation.inv_apply_eq_iff ρ).mpr (f.2 ⟨(v, u), hadj⟩)).symm
          · rfl }
  map_add' σ₁ σ₂ := by
    ext v
    simp
  map_smul' c σ := by
    ext v
    simp
  left_inv σ := by
    ext v
    obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (σ.val v)
    change Representation.AssociatedFiber.mk (potentialStalkOne ψ v)
      (Representation.AssociatedFiber.pointEquiv ρ (potentialStalkOne ψ v) (σ.val v)) = σ.val v
    rw [hp]
    simp [← Representation.AssociatedFiber.mk_rightAction]
  right_inv f := by
    ext v
    simp

@[simp]
theorem featureFieldEquivSync_apply_val
    (ψ : X.EdgePotential G) (ρ : Representation k G F)
    (σ : (associatedVectorSheaf ψ ρ).Section) (v : V) :
    (featureFieldEquivSync ψ ρ σ).1 v =
      Representation.AssociatedFiber.pointEquiv ρ (potentialStalkOne ψ v) (σ.val v) :=
  rfl

@[simp]
theorem featureFieldEquivSync_symm_apply_val
    (ψ : X.EdgePotential G) (ρ : Representation k G F)
    (f : FeatureSyncSubmodule ρ ψ) (v : V) :
    ((featureFieldEquivSync ψ ρ).symm f).val v =
      Representation.AssociatedFiber.mk (potentialStalkOne ψ v) (f.1 v) :=
  rfl

/-- Under a gauge transformation `γ : V → G`, the isomorphism of associated vector sheaves
induced by `ψ.gaugeEquivNetworkTorsorIso γ` corresponds in the identity gauge to
`gaugeTransformFeature ρ γ`. -/
theorem gaugeTransformFeature_section_comm
    (ψ : X.EdgePotential G) (ρ : Representation k G F) (γ : V → G)
    (σ : (associatedVectorSheaf ψ ρ).Section) (v : V) :
    (featureFieldEquivSync (ψ.gaugeTransform γ) ρ
      (ψ.networkTorsor.associatedSheafSectionEquiv (ψ.gaugeTransform γ).networkTorsor ρ
        (ψ.gaugeEquivNetworkTorsorIso γ) σ)).1 v =
      gaugeTransformFeature ρ γ (featureFieldEquivSync ψ ρ σ).1 v := by
  obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (σ.val v)
  let g : G := p
  simp only [featureFieldEquivSync_apply_val,
    SimpleGraph.NetworkTorsor.associatedSheafSectionEquiv_apply_val,
    gaugeTransformFeature_apply, hp, Representation.AssociatedFiber.map_mk,
    Representation.AssociatedFiber.pointEquiv_mk]
  have hdiff1 : rightTorsorDiff (potentialStalkOne (ψ.gaugeTransform γ) v)
      ((ψ.gaugeEquivNetworkTorsorIso γ).equivV v p) = (γ v)⁻¹ * g := by
    change rightTorsorDiff (1 : G) ((γ v)⁻¹ * g) = (γ v)⁻¹ * g
    simp
  have hdiff2 : rightTorsorDiff (potentialStalkOne ψ v) p = g := by
    change rightTorsorDiff (1 : G) g = g
    simp
  rw [hdiff1, hdiff2, map_mul]
  rfl

end FeatureFields

/-! ### Normalized Frustration Functional -/

section Residual

variable {V : Type u} {X : SimpleGraph V} {G : Type x} {F : Type z}
  [Group G] [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Symmetry of the squared edge residual `‖f u - ρ (ψ_{uv}) (f v)‖ ^ 2` under reversing an
adjacent pair `(u, v)` when `ρ` acts by linear isometries. -/
theorem edgeResidualSq_adj_symm
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) {u v : V} (h : X.Adj u v) :
    ‖f u - ρ (ψ ⟨(u, v), h⟩) (f v)‖ ^ 2 = ‖f v - ρ (ψ ⟨(v, u), h.symm⟩) (f u)‖ ^ 2 := by
  let d : X.Dart := ⟨(u, v), h⟩
  have hsymm : ψ ⟨(v, u), h.symm⟩ = (ψ d)⁻¹ := ψ.symm_eq_inv d
  change ‖f u - ρ (ψ d) (f v)‖ ^ 2 = ‖f v - ρ (ψ ⟨(v, u), h.symm⟩) (f u)‖ ^ 2
  rw [hsymm]
  have hnorm : ‖ρ (ψ d) (f v - ρ (ψ d)⁻¹ (f u))‖ = ‖f v - ρ (ψ d)⁻¹ (f u)‖ :=
    hiso (ψ d) _
  rw [map_sub, Representation.self_inv_apply, norm_sub_rev] at hnorm
  rw [hnorm]

/-- Orientation-independent squared residual `‖f u - ρ (ψ_{uv}) (f v)‖ ^ 2` on an undirected
edge `e : X.edgeSet` for an isometric representation `ρ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeResidualSq
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) (e : X.edgeSet) : ℝ := by
  classical
  exact Sym2.lift ⟨fun u v ↦ if h : X.Adj u v then ‖f u - ρ (ψ ⟨(u, v), h⟩) (f v)‖ ^ 2 else 0,
    fun u v ↦ by
      by_cases h : X.Adj u v
      · simp only [h, h.symm, ↓reduceDIte]
        exact edgeResidualSq_adj_symm ρ hiso ψ f h
      · have h' : ¬ X.Adj v u := fun hvu ↦ h hvu.symm
        simp [h, h']⟩ e.1

@[simp]
theorem edgeResidualSq_mk
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) {u v : V} (h : X.Adj u v) :
    edgeResidualSq ρ hiso ψ f ⟨s(u, v), h⟩ =
      ‖f u - ρ (ψ ⟨(u, v), h⟩) (f v)‖ ^ 2 := by
  classical
  simp [edgeResidualSq, h]

theorem edgeResidualSq_nonneg
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) (e : X.edgeSet) :
    0 ≤ edgeResidualSq ρ hiso ψ f e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeResidualSq_mk ρ hiso ψ f he]
    exact sq_nonneg _

theorem edgeResidualSq_gaugeInvariant
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (γ : V → G) (f : V → F) (e : X.edgeSet) :
    edgeResidualSq ρ hiso (ψ.gaugeTransform γ) (gaugeTransformFeature ρ γ f) e =
      edgeResidualSq ρ hiso ψ f e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeResidualSq_mk ρ hiso _ _ he, edgeResidualSq_mk ρ hiso _ _ he]
    have hres : gaugeTransformFeature ρ γ f u -
        ρ ((ψ.gaugeTransform γ) ⟨(u, v), he⟩) (gaugeTransformFeature ρ γ f v) =
          ρ (γ u)⁻¹ (f u - ρ (ψ ⟨(u, v), he⟩) (f v)) := by
      simp only [gaugeTransformFeature_apply, SimpleGraph.EdgePotential.gaugeTransform_apply]
      rw [map_sub, map_mul, map_mul]
      simp [mul_apply_eq_comp, Representation.self_inv_apply]
    rw [hres, hiso (γ u)⁻¹]

end Residual

section Frustration

variable {V : Type u} [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj]

/-- The volume $\mathrm{vol}(X) := \sum_{v \in V} \deg(v)$ of a finite simple graph `X`. -/
@[expose, nolint defsWithUnderscore]
def graphVolume : ℕ :=
  ∑ v : V, X.degree v

/-- Definitional characterization of `graphVolume`. -/
theorem graphVolume_def : graphVolume X = ∑ v : V, X.degree v := rfl

/-- Handshaking identity $\mathrm{vol}(X) = 2 |E(X)|$. -/
theorem graphVolume_eq_two_mul_card_edges :
    graphVolume X = 2 * X.edgeFinset.card :=
  X.sum_degrees_eq_twice_card_edges

variable {X} {G : Type x} {F : Type z}
  [Group G] [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normalized frustration functional
$$\eta_F(f; X, \psi) := \frac{1}{\mathrm{vol}(X)}
  \sum_{\{u,v\} \in E} \|f_u - \rho(\psi_{uv}) f_v\|^2$$
measuring how far a vertex feature assignment `f : V → F` deviates from being a global section
of the associated vector sheaf. -/
@[expose, nolint defsWithUnderscore]
noncomputable def frustrationFunctional
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) : ℝ :=
  (1 / (graphVolume X : ℝ)) * ∑ e : X.edgeSet, edgeResidualSq ρ hiso ψ f e

/-- Definitional characterization of `frustrationFunctional`. -/
theorem frustrationFunctional_def
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) :
    frustrationFunctional ρ hiso ψ f =
      (1 / (graphVolume X : ℝ)) * ∑ e : X.edgeSet, edgeResidualSq ρ hiso ψ f e :=
  rfl

/-- The frustration functional is always nonnegative. -/
theorem frustrationFunctional_nonneg
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) :
    0 ≤ frustrationFunctional ρ hiso ψ f := by
  unfold frustrationFunctional
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun e _ ↦ edgeResidualSq_nonneg ρ hiso ψ f e

/-- Gauge invariance of the frustration functional: transforming `ψ` and `f` by any gauge
transformation `γ : V → G` leaves `η_F(f; X, ψ)` unchanged. -/
theorem frustrationFunctional_gaugeInvariant
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (γ : V → G) (f : V → F) :
    frustrationFunctional ρ hiso (ψ.gaugeTransform γ) (gaugeTransformFeature ρ γ f) =
      frustrationFunctional ρ hiso ψ f := by
  unfold frustrationFunctional
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ edgeResidualSq_gaugeInvariant ρ hiso ψ γ f e

end Frustration

section FrustrationZero

variable {V : Type u} [Fintype V] {X : SimpleGraph V} [DecidableRel X.Adj]
  {G : Type x} {F : Type z} [Group G] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Zero-frustration characterization of global sections: on any finite simple graph `X` with
normed feature space `F` (`NormedAddCommGroup F`), `η_F(f; X, ψ) = 0` if and only if `f` is
feature-synchronized (equivalently, represents a global section of `associatedVectorSheaf ψ ρ`). -/
theorem frustrationFunctional_eq_zero_iff
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) :
    frustrationFunctional ρ hiso ψ f = 0 ↔ IsFeatureSynchronized ρ ψ f := by
  by_cases hE : IsEmpty X.edgeSet
  · have hempty : X.edgeFinset = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
        hE.false ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    have hvol : graphVolume X = 0 := by
      rw [graphVolume_eq_two_mul_card_edges, hempty]
      simp
    have hsync : IsFeatureSynchronized ρ ψ f := fun d ↦
      False.elim (hE.false ⟨d.edge, d.edge_mem⟩)
    simp only [frustrationFunctional, hvol, Nat.cast_zero, div_zero, zero_mul, true_iff]
    exact hsync
  · rw [not_isEmpty_iff] at hE
    obtain ⟨e₀⟩ := hE
    have hcard : 0 < X.edgeFinset.card :=
      Finset.card_pos.mpr ⟨e₀.1, SimpleGraph.mem_edgeFinset.mpr e₀.2⟩
    have hvol_pos : (0 : ℝ) < (graphVolume X : ℝ) := by
      rw [graphVolume_eq_two_mul_card_edges]
      positivity
    unfold frustrationFunctional
    rw [mul_eq_zero, div_eq_zero_iff]
    simp only [one_ne_zero, false_or, hvol_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ edgeResidualSq_nonneg ρ hiso ψ f e),
      Finset.mem_univ, forall_true_left]
    refine ⟨fun hsum d ↦ ?_, fun hsync e ↦ ?_⟩
    · rcases d with ⟨⟨u, v⟩, hadj⟩
      have he := hsum ⟨s(u, v), hadj⟩
      rw [edgeResidualSq_mk ρ hiso ψ f hadj, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at he
      exact he
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeResidualSq_mk ρ hiso ψ f he, hsync ⟨(u, v), he⟩]
        simp

/-- Literal global-section characterization (`cor:frustration`): on any finite simple graph `X`
with normed feature space `F`, `η_F(f; X, ψ) = 0` if and only if `f` represents a global section
`σ` of `associatedVectorSheaf ψ ρ` in the identity gauge (`σ.val v = mk 1 (f v)`). -/
theorem frustrationFunctional_eq_zero_iff_exists_section
    (ρ : Representation ℝ G F) (hiso : ∀ (g : G) (w : F), ‖ρ g w‖ = ‖w‖)
    (ψ : X.EdgePotential G) (f : V → F) :
    frustrationFunctional ρ hiso ψ f = 0 ↔
      ∃ σ : (associatedVectorSheaf ψ ρ).Section,
        ∀ v : V, σ.val v = Representation.AssociatedFiber.mk (potentialStalkOne ψ v) (f v) := by
  rw [frustrationFunctional_eq_zero_iff]
  refine ⟨fun hf ↦ ⟨(featureFieldEquivSync ψ ρ).symm ⟨f, hf⟩, fun v ↦ rfl⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  have heq : (featureFieldEquivSync ψ ρ σ).1 = f := by
    ext v
    rw [featureFieldEquivSync_apply_val, hσ v]
    exact (Representation.AssociatedFiber.pointEquiv ρ (potentialStalkOne ψ v)).apply_symm_apply
      (f v)
  exact heq ▸ (featureFieldEquivSync ψ ρ σ).2

end FrustrationZero

/-! ### Non-Vacuity Witnesses on $\mathrm{SO}(2)$ -/

section Witness

/-- The canonical orthogonal representation of $\mathrm{SO}(d)$ on `EuclideanSpace ℝ (Fin d)`
induced by `Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def soOrthogonalRep (d : ℕ) :
    Representation ℝ (Matrix.specialOrthogonalGroup (Fin d) ℝ) (EuclideanSpace ℝ (Fin d)) where
  toFun g := (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (d := d) g).toLinearMap
  map_one' := by
    ext x
    simp
  map_mul' g₁ g₂ := by
    ext x
    simp

/-- Action of `soOrthogonalRep d g` on `w : EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem soOrthogonalRep_apply (d : ℕ) (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    soOrthogonalRep d g w = Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g w :=
  rfl

/-- Every element of $\mathrm{SO}(d)$ acts by a linear isometry in `soOrthogonalRep d`. -/
theorem soOrthogonalRep_isometry (d : ℕ) (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖soOrthogonalRep d g w‖ = ‖w‖ :=
  (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g).norm_map w

/-- The standard orthogonal representation of `PlanarRotationGroup` ($\mathrm{SO}(2)$) on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev planarWitnessOrthogonalRep :
    Representation ℝ PlanarRotationGroup (EuclideanSpace ℝ (Fin 2)) :=
  soOrthogonalRep 2

/-- `planarWitnessOrthogonalRep` acts by linear isometries on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarWitnessOrthogonalRep_isometry
    (g : PlanarRotationGroup) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖planarWitnessOrthogonalRep g w‖ = ‖w‖ :=
  soOrthogonalRep_isometry 2 g w

/-- For `planarWitnessPotential` on `completeGraph (Fin 3)`, a synchronized feature field has
frustration equal to `0`. -/
theorem frustrationFunctional_witness_zero (w : EuclideanSpace ℝ (Fin 2)) :
    frustrationFunctional planarWitnessOrthogonalRep planarWitnessOrthogonalRep_isometry
      planarWitnessPotential
      (fun v ↦ planarWitnessOrthogonalRep (planarRotation (planarWitnessAngles v)) w) = 0 := by
  rw [frustrationFunctional_eq_zero_iff]
  exact isFeatureSynchronized_of_groupSynchronized planarWitnessOrthogonalRep
    (planarRotationPotential_isGroupSynchronized _ _) w

/-- For `planarWitnessPotential` on `completeGraph (Fin 3)`, a nonzero constant assignment on
vertices has strictly positive frustration (`0 < η_F`). -/
theorem frustrationFunctional_witness_pos
    (w : EuclideanSpace ℝ (Fin 2)) (hw : w ≠ 0) :
    0 < frustrationFunctional planarWitnessOrthogonalRep planarWitnessOrthogonalRep_isometry
      planarWitnessPotential (fun _ ↦ w) := by
  refine lt_of_le_of_ne (frustrationFunctional_nonneg _ _ _ _) (Ne.symm ?_)
  intro hzero
  rw [frustrationFunctional_eq_zero_iff] at hzero
  let d : (SimpleGraph.completeGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
  have hd := hzero d
  have h1 : (planarWitnessOrthogonalRep (planarWitnessPotential d) w).ofLp 0 = w.ofLp 0 ∧
      (planarWitnessOrthogonalRep (planarWitnessPotential d) w).ofLp 1 = w.ofLp 1 :=
    ⟨congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hd.symm,
     congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hd.symm⟩
  rw [soOrthogonalRep_apply, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply] at h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planarWitnessPotential_apply,
    planarRotation_apply_zero_zero, planarRotation_apply_zero_one,
    planarRotation_apply_one_zero, planarRotation_apply_one_one,
    planarWitnessAngles_zero, planarWitnessAngles_one, d] at h1
  norm_num [Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlin : Real.sqrt 3 * w.ofLp 1 = w.ofLp 0 := by linarith [h1.1]
  rw [← hlin] at h1
  have hw1 : w.ofLp 1 = 0 := by nlinarith [h1.2, hsq3]
  have hw0 : w.ofLp 0 = 0 := by rw [← hlin, hw1, mul_zero]
  apply hw
  ext i
  fin_cases i
  · exact hw0
  · exact hw1

/-- Unconditional non-vacuity witness of a nonzero synchronized feature field on
`completeGraph (Fin 3)` with vanishing frustration functional (`η_F = 0`). -/
theorem exists_frustrationFunctional_witness_zero :
    ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
      f ≠ 0 ∧
      IsFeatureSynchronized planarWitnessOrthogonalRep planarWitnessPotential f ∧
      frustrationFunctional planarWitnessOrthogonalRep planarWitnessOrthogonalRep_isometry
        planarWitnessPotential f = 0 := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ planarWitnessOrthogonalRep (planarRotation (planarWitnessAngles v)) w₀
  refine ⟨f, ?_, isFeatureSynchronized_of_groupSynchronized planarWitnessOrthogonalRep
    (planarRotationPotential_isGroupSynchronized _ _) w₀, frustrationFunctional_witness_zero w₀⟩
  intro hf0
  have h00 : (f 0).ofLp 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0)
    (congrFun hf0 0)
  simp [f, w₀] at h00

/-- Unconditional non-vacuity witness of a feature field on `completeGraph (Fin 3)` with
strictly positive frustration (`0 < η_F`) and nontrivial gauge invariance. -/
theorem exists_frustrationFunctional_witness_pos :
    ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
      0 < frustrationFunctional planarWitnessOrthogonalRep planarWitnessOrthogonalRep_isometry
        planarWitnessPotential f ∧
      ∃ γ : Fin 3 → PlanarRotationGroup,
        γ ≠ 1 ∧
        frustrationFunctional planarWitnessOrthogonalRep planarWitnessOrthogonalRep_isometry
          (planarWitnessPotential.gaugeTransform γ)
          (gaugeTransformFeature planarWitnessOrthogonalRep γ f) =
          frustrationFunctional planarWitnessOrthogonalRep planarWitnessOrthogonalRep_isometry
            planarWitnessPotential f := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hw₀ : w₀ ≠ 0 := by
    intro h
    have h0 : w₀.ofLp 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    simp [w₀] at h0
  let γ : Fin 3 → PlanarRotationGroup :=
    fun v ↦ if v = 0 then planarRotation Real.pi else 1
  have hγ : γ ≠ 1 := by
    intro h
    have h0 : γ 0 = 1 := congrFun h 0
    simp only [γ, ↓reduceIte] at h0
    exact Matrix.SpecialOrthogonalGroup.so2Rotation_pi_ne_one h0
  exact ⟨fun _ ↦ w₀, frustrationFunctional_witness_pos w₀ hw₀, γ, hγ,
    frustrationFunctional_gaugeInvariant planarWitnessOrthogonalRep
      planarWitnessOrthogonalRep_isometry planarWitnessPotential γ (fun _ ↦ w₀)⟩

/-- Unconditional non-vacuity witness of a nonzero global section of
`associatedVectorSheaf planarWitnessPotential planarWitnessOrthogonalRep`, witnessing
`featureFieldEquivSync` and `gaugeTransformFeature_section_comm` for a nontrivial gauge `γ ≠ 1`. -/
theorem exists_associatedVectorSheaf_nontrivial_section :
    ∃ σ : (associatedVectorSheaf planarWitnessPotential planarWitnessOrthogonalRep).Section,
      σ ≠ 0 ∧
      (featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep σ).1 ≠ 0 ∧
      IsFeatureSynchronized planarWitnessOrthogonalRep planarWitnessPotential
        (featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep σ).1 ∧
      ∃ γ : Fin 3 → PlanarRotationGroup,
        γ ≠ 1 ∧
        (∀ v : Fin 3,
          (featureFieldEquivSync (planarWitnessPotential.gaugeTransform γ)
            planarWitnessOrthogonalRep
            (planarWitnessPotential.networkTorsor.associatedSheafSectionEquiv
              (planarWitnessPotential.gaugeTransform γ).networkTorsor
              planarWitnessOrthogonalRep
              (planarWitnessPotential.gaugeEquivNetworkTorsorIso γ) σ)).1 v =
          gaugeTransformFeature planarWitnessOrthogonalRep γ
            (featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep σ).1 v) ∧
        gaugeTransformFeature planarWitnessOrthogonalRep γ
          (featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep σ).1 ≠
          (featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep σ).1 := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let f₀ : FeatureSyncSubmodule planarWitnessOrthogonalRep planarWitnessPotential :=
    ⟨fun v ↦ planarWitnessOrthogonalRep (planarRotation (planarWitnessAngles v)) w₀,
      isFeatureSynchronized_of_groupSynchronized planarWitnessOrthogonalRep
        (planarRotationPotential_isGroupSynchronized _ _) w₀⟩
  let σ : (associatedVectorSheaf planarWitnessPotential planarWitnessOrthogonalRep).Section :=
    (featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep).symm f₀
  have hsync_eq :
      featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep σ = f₀ :=
    (featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep).apply_symm_apply f₀
  have hf₀_ne : f₀.1 ≠ 0 := by
    intro h
    have h0 : (f₀.1 0).ofLp 0 = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) (congrFun h 0)
    simp [f₀, w₀] at h0
  have hσ_ne : σ ≠ 0 := by
    intro hσ0
    apply hf₀_ne
    have hmap : featureFieldEquivSync planarWitnessPotential planarWitnessOrthogonalRep σ = 0 := by
      rw [hσ0, map_zero]
    rw [hsync_eq] at hmap
    exact congrArg Subtype.val hmap
  let γ : Fin 3 → PlanarRotationGroup :=
    fun v ↦ if v = 0 then planarRotation Real.pi else 1
  have hγ : γ ≠ 1 := by
    intro h
    have h0 : γ 0 = 1 := congrFun h 0
    simp only [γ, ↓reduceIte] at h0
    exact Matrix.SpecialOrthogonalGroup.so2Rotation_pi_ne_one h0
  refine ⟨σ, hσ_ne, ?_, (featureFieldEquivSync _ _ σ).2, γ, hγ,
    fun v ↦ gaugeTransformFeature_section_comm planarWitnessPotential planarWitnessOrthogonalRep
      γ σ v, ?_⟩
  · rw [hsync_eq]
    exact hf₀_ne
  · rw [hsync_eq]
    intro heq
    have h0 :
        (gaugeTransformFeature planarWitnessOrthogonalRep γ f₀.1 0).ofLp 0 =
          (f₀.1 0).ofLp 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) (congrFun heq 0)
    simp only [gaugeTransformFeature_apply, γ, ↓reduceIte, ← planarRotation_neg, f₀,
      planarWitnessAngles_zero, planarRotation_zero, map_one,
      soOrthogonalRep_apply, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, planarRotation_apply_zero_zero,
      planarRotation_apply_zero_one] at h0
    simp [w₀] at h0
    norm_num at h0

end Witness

end Papers.arxiv_2510_23288
