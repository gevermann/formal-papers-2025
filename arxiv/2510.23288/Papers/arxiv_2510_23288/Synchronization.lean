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

public import PaperLib.Combinatorics.SimpleGraph.NetworkTorsor.Defs
public import PaperLib.Combinatorics.SimpleGraph.NetworkTorsor.Potential
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Group Synchronization, Network Torsors, and Gauge Equivalence

Formalization in Lean 4 under standard Lean axioms of the discrete geometric foundations for
Torsor CNNs on graphs: group synchronization and cycle holonomy consistency of antisymmetric edge
potentials, planar rotation synchronization with structure group $\mathrm{SO}(2)$ and its
$(-\pi, \pi]$ angle parameterization, feature synchronization and gauge transformations for linear
group representations, network sheaves and network $G$-torsors (both orientation-free and
oriented) induced by edge potentials, morphisms and isomorphisms of network $G$-torsors, and gauge
transformations classifying potential network $G$-torsors up to isomorphism.

## Main declarations

* **Group synchronization and holonomy**: `IsGroupSynchronized`, `isGroupSynchronized_def`,
  `isGroupSynchronized_iff_adj`, `isGroupSynchronized_symm_edge`, `IsConsistentPotential`,
  `isConsistentPotential_def`, `walkPotential`, `walkPotential_append`, `walkPotential_reverse`,
  `walkPotential_eq_of_isGroupSynchronized`, `isConsistentPotential_iff_forall_closedWalk_eq_one`,
  `isConsistentPotential_iff_forall_isCycle_eq_one`.
* **Planar rotation synchronization ($\mathrm{SO}(2)$)**: `PlanarRotationGroup`, `planarRotation`,
  `planarRotation_add`, `planarRotation_neg`, `planarRotation_zero`,
  `existsUnique_planarRotation_Ioc`, `planarRotationIocEquiv`, `planarRotationPotential`,
  `planarRotationPotential_isConsistent`, `planarWitnessAngles`, `planarWitnessPotential`,
  `planarWitnessPotential_ne_one`, `planarWitnessPotential_isConsistent`,
  `planarFrustratedPotential`, `planarFrustratedPotential_not_isConsistent`,
  `planarFrustratedPotential_isEmpty_section`.
* **Feature synchronization and gauge transformations**: `IsFeatureSynchronized`,
  `isFeatureSynchronized_def`, `isFeatureSynchronized_iff_adj`, `isFeatureSynchronized_symm_edge`,
  `FeatureSyncSubmodule`, `isFeatureSynchronized_of_groupSynchronized`, `gaugeTransformFeature`,
  `gaugeTransformFeature_apply`, `gaugeTransformFeature_one`, `gaugeTransformFeature_mul`,
  `gaugeTransformFeature_isFeatureSynchronized`, `planarStandardRep`,
  `planarWitnessFeature_nontrivial`.
* **Network $G$-torsors and gauge equivalence**: `rightGTorsor_existsUnique`,
  `NetworkTorsorHom`, `NetworkTorsorIso`, `networkTorsorFromPotential_isNetworkGTorsor`,
  `orientedNetworkTorsor`, `orientedNetworkTorsor_isNetworkGTorsor`, `orientedNetworkTorsorIso`,
  `potentialTorsorSectionEquivSync`, `IsGaugeEquivalent`, `isGaugeEquivalent_equivalence`,
  `isConsistentPotential_iff_isGaugeEquivalent_one`, `gaugeEquivalent_nonempty_torsorIso`,
  `nonempty_torsorIso_iff_isGaugeEquivalent`, `planarWitnessGaugeEquiv_nontrivial`.

## Source correspondence

* Daiyuan Li, Shreya Arya, Robert Ghrist, "Learning from Frustration: Torsor CNNs on Graphs",
  arXiv:2510.23288 (v1):
  - Group synchronization, cycle holonomy consistency, $\mathrm{SO}(2)$ planar rotation
    synchronization with $(-\pi, \pi]$ angle correspondence, and feature synchronization
    (`sec:sync`, `def:group-sync`, `def:feature-sync`).
  - Network sheaves, global sections, right $G$-torsors, oriented and orientation-free network
    $G$-torsors from edge potentials (`sec:sheaves`, `sec:torsors`,
    `def:network-torsor-from-potential`, `app:network-torsor`).
  - Gauge transformations on edge potentials and features, gauge equivalence, morphisms and
    isomorphisms of network torsors (`sec:gauge`, `app:network-torsor`).

## Formalization notes

None.
-/

public section

universe u x y z

open scoped RightActions Sym2
open PaperLib

namespace Papers.arxiv_2510_23288

/-! ### Group Synchronization -/

section GroupSync

variable {V : Type u} {X : SimpleGraph V} {G : Type x} [Group G]

/-- A vertex assignment `g : V → G` is group-synchronized with respect to an edge potential `ψ`
if `g d.fst = ψ d * g d.snd` for every dart `d : X.Dart`. -/
@[expose, nolint defsWithUnderscore]
def IsGroupSynchronized (ψ : X.EdgePotential G) (g : V → G) : Prop :=
  ∀ d : X.Dart, g d.fst = ψ d * g d.snd

/-- Definitional characterization of `IsGroupSynchronized`. -/
theorem isGroupSynchronized_def (ψ : X.EdgePotential G) (g : V → G) :
    IsGroupSynchronized ψ g ↔ ∀ d : X.Dart, g d.fst = ψ d * g d.snd := Iff.rfl

/-- Equivalence between `IsGroupSynchronized` and `SimpleGraph.EdgePotential.IsSyncSolution`. -/
theorem isGroupSynchronized_iff_isSyncSolution (ψ : X.EdgePotential G) (g : V → G) :
    IsGroupSynchronized ψ g ↔ ψ.IsSyncSolution g :=
  (SimpleGraph.EdgePotential.isSyncSolution_def ψ g).symm

/-- Characterization of group synchronization in terms of ordered adjacent pairs. -/
@[simp]
theorem isGroupSynchronized_iff_adj (ψ : X.EdgePotential G) (g : V → G) :
    IsGroupSynchronized ψ g ↔ ∀ {u v : V} (h : X.Adj u v), g u = ψ ⟨(u, v), h⟩ * g v :=
  (isGroupSynchronized_iff_isSyncSolution ψ g).trans
    (SimpleGraph.EdgePotential.isSyncSolution_iff_adj ψ g)

/-- Orientation independence of the group synchronization equation along an undirected edge:
`g u = ψ_{uv} * g v` if and only if `g v = ψ_{vu} * g u`. -/
theorem isGroupSynchronized_symm_edge (ψ : X.EdgePotential G) (g : V → G) {u v : V}
    (h : X.Adj u v) :
    g u = ψ ⟨(u, v), h⟩ * g v ↔ g v = ψ ⟨(v, u), h.symm⟩ * g u := by
  let d : X.Dart := ⟨(u, v), h⟩
  have hsymm : ψ ⟨(v, u), h.symm⟩ = (ψ d)⁻¹ := ψ.symm_eq_inv d
  change g u = ψ d * g v ↔ g v = ψ ⟨(v, u), h.symm⟩ * g u
  rw [hsymm, eq_comm (a := g v), inv_mul_eq_iff_eq_mul]

/-- An edge potential `ψ` is consistent if it admits at least one group-synchronized vertex
assignment `g : V → G`. -/
@[expose, nolint defsWithUnderscore]
def IsConsistentPotential (ψ : X.EdgePotential G) : Prop :=
  ∃ g : V → G, IsGroupSynchronized ψ g

/-- Definitional characterization of `IsConsistentPotential`. -/
theorem isConsistentPotential_def (ψ : X.EdgePotential G) :
    IsConsistentPotential ψ ↔ ∃ g : V → G, IsGroupSynchronized ψ g := Iff.rfl

/-- Equivalence between `IsConsistentPotential` and `SimpleGraph.EdgePotential.IsConsistent`. -/
theorem isConsistentPotential_iff_isConsistent (ψ : X.EdgePotential G) :
    IsConsistentPotential ψ ↔ ψ.IsConsistent :=
  (exists_congr (isGroupSynchronized_iff_isSyncSolution ψ)).trans
    (SimpleGraph.EdgePotential.isConsistent_def ψ).symm

end GroupSync

/-! ### Walk and Cycle Holonomy -/

section WalkHolonomy

section

variable {V : Type u} {X : SimpleGraph V} {G : Type x} [Group G]

/-- Ordered product of edge potential values along a graph walk `p : X.Walk u v`. -/
@[expose, nolint defsWithUnderscore]
def walkPotential (ψ : X.EdgePotential G) : ∀ {u v : V}, X.Walk u v → G
  | _, _, .nil => 1
  | u, _, .cons h p => ψ ⟨(u, _), h⟩ * walkPotential ψ p

@[simp] theorem walkPotential_nil (ψ : X.EdgePotential G) (v : V) :
    walkPotential ψ (.nil : X.Walk v v) = 1 := rfl

@[simp] theorem walkPotential_cons (ψ : X.EdgePotential G) {u v w : V} (h : X.Adj u v)
    (p : X.Walk v w) : walkPotential ψ (.cons h p) = ψ ⟨(u, v), h⟩ * walkPotential ψ p := rfl

@[simp] theorem walkPotential_copy (ψ : X.EdgePotential G) {u v u' v' : V} (p : X.Walk u v)
    (hu : u = u') (hv : v = v') : walkPotential ψ (p.copy hu hv) = walkPotential ψ p := by
  subst hu hv; rfl

/-- Walk potential is multiplicative under walk concatenation. -/
theorem walkPotential_append (ψ : X.EdgePotential G) {u v w : V} (p : X.Walk u v)
    (q : X.Walk v w) : walkPotential ψ (p.append q) = walkPotential ψ p * walkPotential ψ q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [SimpleGraph.Walk.cons_append, ih, mul_assoc]

/-- Reversing a walk inverts its walk potential. -/
theorem walkPotential_reverse (ψ : X.EdgePotential G) {u v : V} (p : X.Walk u v) :
    walkPotential ψ p.reverse = (walkPotential ψ p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have hsymm : ψ ⟨(v, u), h.symm⟩ = (ψ ⟨(u, v), h⟩)⁻¹ := ψ.symm_eq_inv ⟨(u, v), h⟩
    rw [SimpleGraph.Walk.reverse_cons, walkPotential_append, ih, walkPotential_cons,
      walkPotential_nil, mul_one, hsymm, walkPotential_cons, mul_inv_rev]

/-- Along any walk `p : X.Walk u v`, a group-synchronized assignment `g` satisfies
`g u = walkPotential ψ p * g v`. -/
theorem walkPotential_eq_of_isGroupSynchronized {ψ : X.EdgePotential G} {g : V → G}
    (hg : IsGroupSynchronized ψ g) {u v : V} (p : X.Walk u v) :
    g u = walkPotential ψ p * g v := by
  induction p with
  | nil => simp
  | @cons u v w h p ih => rw [walkPotential_cons, mul_assoc, ← ih]; exact hg ⟨(u, v), h⟩

/-- An edge potential is consistent if and only if the holonomy around every closed walk is
the group identity. -/
theorem isConsistentPotential_iff_forall_closedWalk_eq_one (ψ : X.EdgePotential G) :
    IsConsistentPotential ψ ↔ ∀ (v : V) (p : X.Walk v v), walkPotential ψ p = 1 := by
  refine ⟨fun ⟨g, hg⟩ v p ↦ ?_, fun hclosed ↦ ?_⟩
  · have h := walkPotential_eq_of_isGroupSynchronized hg p
    exact mul_right_cancel (h.symm.trans (one_mul (g v)).symm)
  · classical
    have hrep : ∀ c : X.ConnectedComponent, ∃ v : V, c = X.connectedComponentMk v :=
      fun c ↦ SimpleGraph.ConnectedComponent.exists.mp ⟨c, rfl⟩
    let rep : X.ConnectedComponent → V := fun c ↦ Classical.choose (hrep c)
    have hreach : ∀ v : V, X.Reachable v (rep (X.connectedComponentMk v)) := fun v ↦
      SimpleGraph.ConnectedComponent.eq.mp (Classical.choose_spec (hrep (X.connectedComponentMk v)))
    let p_to : ∀ v : V, X.Walk v (rep (X.connectedComponentMk v)) :=
      fun v ↦ Classical.choice (hreach v)
    refine ⟨fun v ↦ walkPotential ψ (p_to v), fun d ↦ ?_⟩
    rcases d with ⟨⟨u, v⟩, h⟩
    have hc : X.connectedComponentMk u = X.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr h.reachable
    let qv : X.Walk v (rep (X.connectedComponentMk u)) :=
      (p_to v).copy rfl (congrArg rep hc.symm)
    have hloop := hclosed u ((SimpleGraph.Walk.cons h qv).append (p_to u).reverse)
    rw [walkPotential_append, walkPotential_cons, walkPotential_copy, walkPotential_reverse]
      at hloop
    exact (mul_inv_eq_one.mp hloop).symm

end

private theorem isCycle_of_cons_isPath_cons_cons {V : Type u} {X : SimpleGraph V}
    {u v w z : V} (h₁ : X.Adj u v) (h₂ : X.Adj v w) (h₃ : X.Adj w z) (q'' : X.Walk z u)
    (hqpath : (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ q'')).IsPath) :
    (SimpleGraph.Walk.cons h₁
      (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ q''))).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨hqpath, fun hmem ↦ ?_⟩
  have h := hqpath.support_nodup
  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at h
  rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
  rcases hmem with heq | hmem'
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨huv, _⟩ | ⟨huw, _⟩
    · exact X.ne_of_adj h₁ huv
    · exact h.2.1 (huw ▸ q''.end_mem_support)
  · have hv := SimpleGraph.Walk.snd_mem_support_of_mem_edges (SimpleGraph.Walk.cons h₃ q'') hmem'
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    exact hv.elim h.1.1 h.1.2

private theorem exists_closed_subwalk_of_not_nodup_support
    {V : Type u} {X : SimpleGraph V} {a b : V} (q : X.Walk a b)
    (hnodup : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : X.Walk a z) (q₂ : X.Walk z z) (q₃ : X.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih (fun hr ↦ hnodup ⟨hxr, hr⟩)
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

/-- **Cycle holonomy characterization of consistency**: an edge potential is consistent if and
only if the ordered product of edge potentials around every simple cycle is `1`. -/
theorem isConsistentPotential_iff_forall_isCycle_eq_one
    {V : Type u} {X : SimpleGraph V} {G : Type x} [Group G] (ψ : X.EdgePotential G) :
    IsConsistentPotential ψ ↔
      ∀ (v : V) (p : X.Walk v v), p.IsCycle → walkPotential ψ p = 1 := by
  rw [isConsistentPotential_iff_forall_closedWalk_eq_one]
  refine ⟨fun hclosed v p _ ↦ hclosed v p, fun hcyc v p ↦ ?_⟩
  suffices hlen : ∀ n : ℕ, ∀ (u : V) (w : X.Walk u u), w.length = n → walkPotential ψ w = 1 from
    hlen p.length v p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hwlen
    cases w with
    | nil => simp
    | @cons _ x _ h₁ q =>
      by_cases hnodup : q.support.Nodup
      · have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' hnodup
        cases q with
        | nil => exact absurd rfl (X.ne_of_adj h₁)
        | @cons _ y _ h₂ q' =>
          cases q' with
          | nil =>
            simp only [walkPotential_cons, walkPotential_nil, mul_one]
            exact ψ.mul_symm_self ⟨(u, x), h₁⟩
          | @cons _ z _ h₃ q'' =>
            exact hcyc u _ (isCycle_of_cons_isPath_cons_cons h₁ h₂ h₃ q'' hqpath)
      · obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ :=
          exists_closed_subwalk_of_not_nodup_support q hnodup
        let w' : X.Walk u u := SimpleGraph.Walk.cons h₁ (q₁.append q₃)
        have hw'pos : 0 < w'.length := by simp [w']
        have hsum : w'.length + q₂.length = n := by
          subst hwlen; simp only [w', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]
          omega
        have hq₂ : walkPotential ψ q₂ = 1 := ih q₂.length (by omega) z q₂ rfl
        have hw' : walkPotential ψ w' = 1 := ih w'.length (by omega) u w' rfl
        rw [walkPotential_cons, walkPotential_append, walkPotential_append, hq₂, one_mul]
        simpa [w', walkPotential_append] using hw'

end WalkHolonomy

/-! ### Planar Rotation Synchronization -/

section PlanarRotation

/-- The planar special orthogonal group $\mathrm{SO}(2) = \mathrm{SO}(2, \mathbb{R})$. -/
@[nolint defsWithUnderscore]
abbrev PlanarRotationGroup : Type := Matrix.specialOrthogonalGroup (Fin 2) ℝ

/-- The planar rotation by angle `θ` as an element of `PlanarRotationGroup`, delegating to
`Matrix.SpecialOrthogonalGroup.so2Rotation`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev planarRotation (θ : ℝ) : PlanarRotationGroup :=
  Matrix.SpecialOrthogonalGroup.so2Rotation θ

@[simp] theorem planarRotation_apply_zero_zero (θ : ℝ) :
    ((planarRotation θ : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.cos θ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_zero θ
@[simp] theorem planarRotation_apply_zero_one (θ : ℝ) :
    ((planarRotation θ : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -Real.sin θ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_one θ
@[simp] theorem planarRotation_apply_one_zero (θ : ℝ) :
    ((planarRotation θ : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = Real.sin θ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_zero θ
@[simp] theorem planarRotation_apply_one_one (θ : ℝ) :
    ((planarRotation θ : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.cos θ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_one θ

/-- Composition of planar rotations adds their rotation angles. -/
theorem planarRotation_add (θ₁ θ₂ : ℝ) :
    planarRotation (θ₁ + θ₂) = planarRotation θ₁ * planarRotation θ₂ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_add θ₁ θ₂

/-- Planar rotation by angle `0` is the identity element of `PlanarRotationGroup`. -/
theorem planarRotation_zero : planarRotation 0 = 1 :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_zero

/-- Negating the rotation angle inverts the planar rotation. -/
theorem planarRotation_neg (θ : ℝ) : planarRotation (-θ) = (planarRotation θ)⁻¹ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_neg θ

/-- Subtracting rotation angles multiplies on the right by the inverse rotation. -/
theorem planarRotation_sub (θ₁ θ₂ : ℝ) :
    planarRotation (θ₁ - θ₂) = planarRotation θ₁ * (planarRotation θ₂)⁻¹ :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_sub θ₁ θ₂

/-- Planar rotation is $2\pi$-periodic in the angle parameter. -/
theorem planarRotation_periodic : Function.Periodic planarRotation (2 * Real.pi) :=
  Matrix.SpecialOrthogonalGroup.so2Rotation_periodic

/-- Every element of `PlanarRotationGroup` arises from a unique angle in `Set.Ioc (-Real.pi)
Real.pi`. -/
theorem existsUnique_planarRotation_Ioc (g : PlanarRotationGroup) :
    ∃! θ : ℝ, θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ planarRotation θ = g := by
  obtain ⟨γ, ⟨hγ_mem, hγ_eq⟩, hγ_uniq⟩ :=
    Matrix.SpecialOrthogonalGroup.existsUnique_so2Rotation_Ico g
  have huniq_ge : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, 0 ≤ θ → planarRotation θ = g → θ = γ :=
    fun θ hmem h0 hθ ↦ hγ_uniq θ ⟨⟨h0, by linarith [hmem.2, Real.pi_pos]⟩, hθ⟩
  have huniq_lt : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, θ < 0 → planarRotation θ = g →
      θ + 2 * Real.pi = γ := fun θ hmem _ hθ ↦
    hγ_uniq (θ + 2 * Real.pi)
      ⟨⟨by linarith [hmem.1], by linarith⟩, (planarRotation_periodic θ).trans hθ⟩
  rcases le_or_gt γ Real.pi with hle | hgt
  · refine ⟨γ, ⟨⟨by linarith [hγ_mem.1, Real.pi_pos], hle⟩, hγ_eq⟩, ?_⟩
    rintro θ ⟨hmem, hθ⟩
    by_cases h0 : 0 ≤ θ
    · exact huniq_ge θ hmem h0 hθ
    · linarith [hmem.1, hle, huniq_lt θ hmem (lt_of_not_ge h0) hθ]
  · refine ⟨γ - 2 * Real.pi, ⟨⟨by linarith, by linarith [hγ_mem.2]⟩, ?_⟩, ?_⟩
    · have hper := (planarRotation_periodic (γ - 2 * Real.pi)).symm
      rw [sub_add_cancel] at hper; exact hper.trans hγ_eq
    · rintro θ ⟨hmem, hθ⟩
      by_cases h0 : 0 ≤ θ
      · linarith [huniq_ge θ hmem h0 hθ, hmem.2]
      · linarith [huniq_lt θ hmem (lt_of_not_ge h0) hθ]

/-- Bijection between angles in `Set.Ioc (-Real.pi) Real.pi` and `PlanarRotationGroup`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def planarRotationIocEquiv : Set.Ioc (-Real.pi) Real.pi ≃ PlanarRotationGroup :=
  Equiv.ofBijective (fun θ ↦ planarRotation θ.1)
    ⟨fun θ₁ θ₂ h ↦ by
      obtain ⟨_, _, huniq⟩ := existsUnique_planarRotation_Ioc (planarRotation θ₁.1)
      exact Subtype.ext ((huniq θ₁.1 ⟨θ₁.2, rfl⟩).trans (huniq θ₂.1 ⟨θ₂.2, h.symm⟩).symm),
     fun g ↦ by
      obtain ⟨θ, ⟨hmem, heq⟩, _⟩ := existsUnique_planarRotation_Ioc g
      exact ⟨⟨θ, hmem⟩, heq⟩⟩

@[simp] theorem planarRotationIocEquiv_apply (θ : Set.Ioc (-Real.pi) Real.pi) :
    planarRotationIocEquiv θ = planarRotation θ.1 := rfl
@[simp] theorem planarRotation_planarRotationIocEquiv_symm (g : PlanarRotationGroup) :
    planarRotation (planarRotationIocEquiv.symm g).1 = g :=
  planarRotationIocEquiv.apply_symm_apply g

/-- The $\mathrm{SO}(2)$ edge potential induced by vertex angles `θ : V → ℝ`, assigning to
each dart from `u` to `v` the relative rotation `planarRotation (θ u - θ v)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def planarRotationPotential {V : Type u} (X : SimpleGraph V) (θ : V → ℝ) :
    X.EdgePotential PlanarRotationGroup where
  toFun d := planarRotation (θ d.fst - θ d.snd)
  symm_eq_inv' d := by simp [← planarRotation_neg]

@[simp] theorem planarRotationPotential_apply {V : Type u} (X : SimpleGraph V) (θ : V → ℝ)
    (d : X.Dart) : planarRotationPotential X θ d = planarRotation (θ d.fst - θ d.snd) := rfl

/-- The vertex rotation assignment `v ↦ planarRotation (θ v)` is group-synchronized with
`planarRotationPotential X θ`. -/
theorem planarRotationPotential_isGroupSynchronized {V : Type u} (X : SimpleGraph V) (θ : V → ℝ) :
    IsGroupSynchronized (planarRotationPotential X θ) (fun v ↦ planarRotation (θ v)) := by
  intro d; simp [← planarRotation_add]

/-- Every `planarRotationPotential X θ` is consistent. -/
theorem planarRotationPotential_isConsistent {V : Type u} (X : SimpleGraph V) (θ : V → ℝ) :
    IsConsistentPotential (planarRotationPotential X θ) :=
  ⟨fun v ↦ planarRotation (θ v), planarRotationPotential_isGroupSynchronized X θ⟩

/-- Concrete angle assignment on `Fin 3` with angles `0`, `π / 3`, and `π / 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def planarWitnessAngles : Fin 3 → ℝ
  | 0 => 0
  | 1 => Real.pi / 3
  | 2 => Real.pi / 2

@[simp] theorem planarWitnessAngles_zero : planarWitnessAngles 0 = 0 := rfl
@[simp] theorem planarWitnessAngles_one : planarWitnessAngles 1 = Real.pi / 3 := rfl
@[simp] theorem planarWitnessAngles_two : planarWitnessAngles 2 = Real.pi / 2 := rfl

/-- Concrete non-degenerate $\mathrm{SO}(2)$ edge potential on `completeGraph (Fin 3)` induced
by the angles `0`, `π / 3`, and `π / 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def planarWitnessPotential :
    (SimpleGraph.completeGraph (Fin 3)).EdgePotential PlanarRotationGroup :=
  planarRotationPotential (SimpleGraph.completeGraph (Fin 3)) planarWitnessAngles

@[simp]
theorem planarWitnessPotential_apply (d : (SimpleGraph.completeGraph (Fin 3)).Dart) :
    planarWitnessPotential d =
      planarRotation (planarWitnessAngles d.fst - planarWitnessAngles d.snd) := rfl

/-- The concrete $\mathrm{SO}(2)$ witness edge potential is nontrivial (`≠ 1`). -/
theorem planarWitnessPotential_ne_one : planarWitnessPotential ≠ 1 := by
  intro h
  let d : (SimpleGraph.completeGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
  have h01 : ((planarWitnessPotential d : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (((1 : (SimpleGraph.completeGraph (Fin 3)).EdgePotential PlanarRotationGroup) d :
        PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
    congrArg (fun φ ↦ ((φ d : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  rw [planarWitnessPotential_apply, planarWitnessAngles_zero, planarWitnessAngles_one,
    zero_sub, planarRotation_apply_zero_zero, Real.cos_neg, Real.cos_pi_div_three] at h01
  norm_num at h01

/-- The concrete $\mathrm{SO}(2)$ witness edge potential on `completeGraph (Fin 3)` is
consistent. -/
theorem planarWitnessPotential_isConsistent : IsConsistentPotential planarWitnessPotential :=
  planarRotationPotential_isConsistent (SimpleGraph.completeGraph (Fin 3)) planarWitnessAngles

/-- Concrete frustrated $\mathrm{SO}(2)$ edge potential on `completeGraph (Fin 3)` assigning
rotation angle `π / 3` around the oriented 3-cycle `0 → 1 → 2 → 0`, yielding total cycle
holonomy `planarRotation Real.pi ≠ 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def planarFrustratedPotential :
    (SimpleGraph.completeGraph (Fin 3)).EdgePotential PlanarRotationGroup :=
  let angle (u v : Fin 3) : ℝ :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then Real.pi / 3
    else if (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2) then -(Real.pi / 3)
    else 0
  SimpleGraph.EdgePotential.ofAdj
    (fun {u v} _ ↦ planarRotation (angle u v))
    (fun {u v} _ ↦ by
      have hneg : angle v u = -angle u v := by
        fin_cases u <;> fin_cases v <;> simp [angle]
      rw [hneg, planarRotation_neg])

/-- The frustrated $\mathrm{SO}(2)$ edge potential on `completeGraph (Fin 3)` is not
consistent. -/
theorem planarFrustratedPotential_not_isConsistent :
    ¬ IsConsistentPotential planarFrustratedPotential := by
  rw [isConsistentPotential_iff_forall_closedWalk_eq_one]
  intro hclosed
  let c : (SimpleGraph.completeGraph (Fin 3)).Walk 0 0 :=
    SimpleGraph.Walk.cons (v := (1 : Fin 3)) (by decide)
      (SimpleGraph.Walk.cons (v :=
        (2 : Fin 3)) (by decide) (SimpleGraph.Walk.cons (by decide) .nil))
  have hc := hclosed 0 c
  have hval : walkPotential planarFrustratedPotential c = planarRotation Real.pi := by
    simp only [c, walkPotential_cons, walkPotential_nil, mul_one, planarFrustratedPotential,
      SimpleGraph.EdgePotential.ofAdj_apply]
    norm_num; rw [← planarRotation_add, ← planarRotation_add]; ring_nf
  rw [hval] at hc
  exact Matrix.SpecialOrthogonalGroup.so2Rotation_pi_ne_one hc

/-- The network $\mathrm{SO}(2)$-torsor induced by `planarFrustratedPotential` has no global
sections. -/
theorem planarFrustratedPotential_isEmpty_section :
    IsEmpty planarFrustratedPotential.networkTorsor.Section := by
  rw [← not_nonempty_iff, SimpleGraph.EdgePotential.nonempty_section_networkTorsor_iff,
    ← isConsistentPotential_iff_isConsistent]
  exact planarFrustratedPotential_not_isConsistent

end PlanarRotation

/-! ### Feature Synchronization -/

section FeatureSync

section

variable {V : Type u} {X : SimpleGraph V} {k : Type y} {G : Type x} {F : Type z}
  [Semiring k] [Group G] [AddCommMonoid F] [Module k F]

/-- Given a linear representation `ρ : Representation k G F` and an edge potential `ψ`,
a feature assignment `f : V → F` is feature-synchronized if `f d.fst = ρ (ψ d) (f d.snd)`
for every dart `d : X.Dart`. -/
@[expose, nolint defsWithUnderscore]
def IsFeatureSynchronized (ρ : Representation k G F) (ψ : X.EdgePotential G) (f : V → F) : Prop :=
  ∀ d : X.Dart, f d.fst = ρ (ψ d) (f d.snd)

/-- Definitional characterization of `IsFeatureSynchronized`. -/
theorem isFeatureSynchronized_def (ρ : Representation k G F) (ψ : X.EdgePotential G) (f : V → F) :
    IsFeatureSynchronized ρ ψ f ↔ ∀ d : X.Dart, f d.fst = ρ (ψ d) (f d.snd) := Iff.rfl

/-- Characterization of feature synchronization in terms of ordered adjacent pairs. -/
@[simp] theorem isFeatureSynchronized_iff_adj (ρ : Representation k G F) (ψ : X.EdgePotential G)
    (f : V → F) :
    IsFeatureSynchronized ρ ψ f ↔
      ∀ {u v : V} (h : X.Adj u v), f u = ρ (ψ ⟨(u, v), h⟩) (f v) := by
  refine ⟨fun hf u v h ↦ hf ⟨(u, v), h⟩, fun hadj d ↦ ?_⟩
  rcases d with ⟨⟨u, v⟩, h⟩; exact hadj h

/-- Orientation independence of the feature synchronization equation along an undirected edge:
`f u = ρ (ψ_{uv}) (f v)` if and only if `f v = ρ (ψ_{vu}) (f u)`. -/
theorem isFeatureSynchronized_symm_edge (ρ : Representation k G F) (ψ : X.EdgePotential G)
    (f : V → F) {u v : V} (h : X.Adj u v) :
    f u = ρ (ψ ⟨(u, v), h⟩) (f v) ↔ f v = ρ (ψ ⟨(v, u), h.symm⟩) (f u) := by
  let d : X.Dart := ⟨(u, v), h⟩
  have hsymm : ψ ⟨(v, u), h.symm⟩ = (ψ d)⁻¹ := ψ.symm_eq_inv d
  change f u = ρ (ψ d) (f v) ↔ f v = ρ (ψ ⟨(v, u), h.symm⟩) (f u)
  rw [hsymm, eq_comm (a := f v), Representation.inv_apply_eq_iff]

/-- The `k`-submodule of `V → F` consisting of all feature-synchronized vertex assignments
for `(ρ, ψ)`. -/
@[expose, nolint defsWithUnderscore]
def FeatureSyncSubmodule (ρ : Representation k G F) (ψ : X.EdgePotential G) :
    Submodule k (V → F) where
  carrier := {f : V → F | IsFeatureSynchronized ρ ψ f}
  add_mem' {f₁ f₂} hf₁ hf₂ d := by
    simp only [Set.mem_ofPred_eq, isFeatureSynchronized_def] at hf₁ hf₂ ⊢
    simp [hf₁ d, hf₂ d, map_add]
  zero_mem' d := by simp
  smul_mem' c {f} hf d := by
    simp only [Set.mem_ofPred_eq, isFeatureSynchronized_def] at hf ⊢
    simp [hf d, map_smul]

@[simp] theorem mem_featureSyncSubmodule (ρ : Representation k G F) (ψ : X.EdgePotential G)
    (f : V → F) :
    f ∈ FeatureSyncSubmodule ρ ψ ↔ IsFeatureSynchronized ρ ψ f := Iff.rfl

/-- Transporting any vector `w : F` along a group-synchronized assignment `g : V → G`
yields a feature-synchronized assignment `v ↦ ρ (g v) w`. -/
theorem isFeatureSynchronized_of_groupSynchronized (ρ : Representation k G F)
    {ψ : X.EdgePotential G} {g : V → G} (hg : IsGroupSynchronized ψ g) (w : F) :
    IsFeatureSynchronized ρ ψ (fun v ↦ ρ (g v) w) := by
  intro d; dsimp only; rw [hg d, map_mul]; rfl

end

section GaugeTransformFeature

variable {V : Type u} {X : SimpleGraph V} {k : Type y} {G : Type x} {F : Type z}
  [CommRing k] [Group G] [AddCommGroup F] [Module k F]

/-- Gauge transformation of vertex features `f : V → F` by `γ : V → G`, sending `v` to
`ρ (γ v)⁻¹ (f v)`. -/
@[expose, nolint defsWithUnderscore]
def gaugeTransformFeature (ρ : Representation k G F) (γ : V → G) (f : V → F) : V → F :=
  fun v ↦ ρ (γ v)⁻¹ (f v)

@[simp] theorem gaugeTransformFeature_apply (ρ : Representation k G F) (γ : V → G) (f : V → F)
    (v : V) : gaugeTransformFeature ρ γ f v = ρ (γ v)⁻¹ (f v) := rfl

@[simp] theorem gaugeTransformFeature_one (ρ : Representation k G F) (f : V → F) :
    gaugeTransformFeature ρ 1 f = f := by ext v; simp

theorem gaugeTransformFeature_mul (ρ : Representation k G F) (γ₁ γ₂ : V → G) (f : V → F) :
    gaugeTransformFeature ρ γ₂ (gaugeTransformFeature ρ γ₁ f) =
      gaugeTransformFeature ρ (γ₁ * γ₂) f := by ext v; simp [mul_inv_rev, map_mul]

/-- Gauge covariance of feature synchronization: if `f` is feature-synchronized with respect to
`ψ`, then `gaugeTransformFeature ρ γ f` is feature-synchronized with respect to
`ψ.gaugeTransform γ`. -/
theorem gaugeTransformFeature_isFeatureSynchronized (ρ : Representation k G F)
    (ψ : X.EdgePotential G) (γ : V → G) {f : V → F} (hf : IsFeatureSynchronized ρ ψ f) :
    IsFeatureSynchronized ρ (ψ.gaugeTransform γ) (gaugeTransformFeature ρ γ f) := by
  intro d
  simp only [gaugeTransformFeature_apply, SimpleGraph.EdgePotential.gaugeTransform_apply]
  rw [hf d, map_mul, map_mul]; simp [mul_apply_eq_comp, Representation.self_inv_apply]

end GaugeTransformFeature

/-- The standard defining representation of `PlanarRotationGroup` ($\mathrm{SO}(2)$) on
`Fin 2 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def planarStandardRep : Representation ℝ PlanarRotationGroup (Fin 2 → ℝ) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℝ)
  map_one' := by ext x i; simp
  map_mul' g₁ g₂ := by ext x i; simp

@[simp] theorem planarStandardRep_apply (g : PlanarRotationGroup) (x : Fin 2 → ℝ) :
    planarStandardRep g x = Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) ℝ) x := rfl

/-- Concrete nontrivial (`≠ 0`) feature-synchronized assignment for `planarStandardRep` and
`planarWitnessPotential` on `completeGraph (Fin 3)`. -/
theorem planarWitnessFeature_nontrivial :
    ∃ f : Fin 3 → Fin 2 → ℝ,
      f ≠ 0 ∧ IsFeatureSynchronized planarStandardRep planarWitnessPotential f := by
  let w : Fin 2 → ℝ := ![1, 0]
  let f : Fin 3 → Fin 2 → ℝ :=
    fun v ↦ planarStandardRep (planarRotation (planarWitnessAngles v)) w
  refine ⟨f, ?_, isFeatureSynchronized_of_groupSynchronized planarStandardRep
    (planarRotationPotential_isGroupSynchronized _ _) w⟩
  intro hf0
  have h00 : f 0 0 = 0 := congrFun (congrFun hf0 0) 0
  simp [f, planarStandardRep, w, planarWitnessAngles] at h00

end FeatureSync

/-! ### Network $G$-Torsors and Gauge Equivalence -/

section NetworkTorsors

/-- In a right `G`-torsor `P` (`Torsor Gᵐᵒᵖ P`), for any two points `p, q : P` there exists a
unique `g : G` satisfying `p <• g = q`. -/
theorem rightGTorsor_existsUnique {G P : Type*} [Group G] [Torsor Gᵐᵒᵖ P] (p q : P) :
    ∃! g : G, p <• g = q := existsUnique_rightAction_eq p q

section

variable {V : Type u} {X : SimpleGraph V} {G : Type x} [Group G]

/-- Morphisms of network `G`-torsors over a graph `X` (`SimpleGraph.NetworkTorsor.Hom`). -/
@[nolint defsWithUnderscore]
abbrev NetworkTorsorHom (P₁ P₂ : X.NetworkTorsor G) : Type _ := SimpleGraph.NetworkTorsor.Hom P₁ P₂

/-- Isomorphisms of network `G`-torsors over a graph `X` (`SimpleGraph.NetworkTorsor.Iso`). -/
@[nolint defsWithUnderscore]
abbrev NetworkTorsorIso (P₁ P₂ : X.NetworkTorsor G) : Type _ := SimpleGraph.NetworkTorsor.Iso P₁ P₂

/-- Explicit verification that `ψ.networkTorsor` satisfies the network `G`-torsor conditions:
every vertex stalk and edge stalk is a right `G`-torsor (nonempty with simply transitive right
`G`-action), and every restriction map is right `G`-equivariant. -/
theorem networkTorsorFromPotential_isNetworkGTorsor (ψ : X.EdgePotential G) :
    (∀ v : V, Nonempty (ψ.networkTorsor.vertexStalk v) ∧
      ∀ p q : ψ.networkTorsor.vertexStalk v, ∃! g : G, p <• g = q) ∧
    (∀ e : X.edgeSet, Nonempty (ψ.networkTorsor.edgeStalk e) ∧
      ∀ p q : ψ.networkTorsor.edgeStalk e, ∃! g : G, p <• g = q) ∧
    (∀ (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V)) (p : ψ.networkTorsor.vertexStalk v)
      (g : G), ψ.networkTorsor.res v e hv (p <• g) = ψ.networkTorsor.res v e hv p <• g) :=
  ⟨fun _ ↦ ⟨inferInstance, fun p q ↦ rightGTorsor_existsUnique p q⟩,
   fun _ ↦ ⟨inferInstance, fun p q ↦ rightGTorsor_existsUnique p q⟩,
   fun v e hv p g ↦ ψ.networkTorsor.res_rightAction v e hv p g⟩

/-- Oriented network `G`-torsor `ψ.orientedNetworkTorsor o` induced by an edge potential `ψ`
and a choice of edge orientation `o : X.DartOrientation` (`def:network-torsor-from-potential`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev orientedNetworkTorsor (ψ : X.EdgePotential G) (o : X.DartOrientation) :
    X.NetworkTorsor G := ψ.orientedNetworkTorsor o

/-- Verification that `orientedNetworkTorsor ψ o` satisfies the network `G`-torsor conditions. -/
theorem orientedNetworkTorsor_isNetworkGTorsor (ψ : X.EdgePotential G) (o : X.DartOrientation) :
    (∀ v : V, Nonempty ((orientedNetworkTorsor ψ o).vertexStalk v) ∧
      ∀ p q : (orientedNetworkTorsor ψ o).vertexStalk v, ∃! g : G, p <• g = q) ∧
    (∀ e : X.edgeSet, Nonempty ((orientedNetworkTorsor ψ o).edgeStalk e) ∧
      ∀ p q : (orientedNetworkTorsor ψ o).edgeStalk e, ∃! g : G, p <• g = q) ∧
    (∀ (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V))
      (p : (orientedNetworkTorsor ψ o).vertexStalk v) (g : G),
      (orientedNetworkTorsor ψ o).res v e hv (p <• g) =
        (orientedNetworkTorsor ψ o).res v e hv p <• g) :=
  ⟨fun _ ↦ ⟨inferInstance, fun p q ↦ rightGTorsor_existsUnique p q⟩,
   fun _ ↦ ⟨inferInstance, fun p q ↦ rightGTorsor_existsUnique p q⟩,
   fun v e hv p g ↦ (orientedNetworkTorsor ψ o).res_rightAction v e hv p g⟩

/-- Canonical isomorphism between `orientedNetworkTorsor ψ o` and `ψ.networkTorsor`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def orientedNetworkTorsorIso (ψ : X.EdgePotential G) (o : X.DartOrientation) :
    NetworkTorsorIso (orientedNetworkTorsor ψ o) ψ.networkTorsor := ψ.orientedNetworkTorsorIso o

/-- Definitional characterization of `orientedNetworkTorsorIso`. -/
theorem orientedNetworkTorsorIso_def (ψ : X.EdgePotential G) (o : X.DartOrientation) :
    orientedNetworkTorsorIso ψ o = ψ.orientedNetworkTorsorIso o := rfl

/-- Canonical bijection between global sections of `ψ.networkTorsor` and group-synchronized
assignments for `ψ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def potentialTorsorSectionEquivSync (ψ : X.EdgePotential G) :
    ψ.networkTorsor.Section ≃ {g : V → G // IsGroupSynchronized ψ g} :=
  ψ.networkTorsorSectionEquivSync.trans
    (Equiv.subtypeEquivRight fun g ↦ (isGroupSynchronized_iff_isSyncSolution ψ g).symm)

@[simp] theorem potentialTorsorSectionEquivSync_apply (ψ : X.EdgePotential G)
    (s : ψ.networkTorsor.Section) (v : V) :
    (potentialTorsorSectionEquivSync ψ s).1 v = s.val v :=
  SimpleGraph.EdgePotential.networkTorsorSectionEquivSync_apply ψ s v
@[simp] theorem potentialTorsorSectionEquivSync_symm_apply (ψ : X.EdgePotential G)
    (g : {g : V → G // IsGroupSynchronized ψ g}) (v : V) :
    ((potentialTorsorSectionEquivSync ψ).symm g).val v = g.1 v :=
  SimpleGraph.EdgePotential.networkTorsorSectionEquivSync_symm_apply ψ g v

/-- Two edge potentials `ψ₁` and `ψ₂` on `X` are gauge-equivalent if there exists `γ : V → G`
relating them via `ψ₂ = ψ₁.gaugeTransform γ`. -/
@[expose, nolint defsWithUnderscore]
def IsGaugeEquivalent (ψ₁ ψ₂ : X.EdgePotential G) : Prop := ∃ γ : V → G, ψ₂ = ψ₁.gaugeTransform γ
/-- Definitional characterization of `IsGaugeEquivalent`. -/
theorem isGaugeEquivalent_def (ψ₁ ψ₂ : X.EdgePotential G) :
    IsGaugeEquivalent ψ₁ ψ₂ ↔ ∃ γ : V → G, ψ₂ = ψ₁.gaugeTransform γ := Iff.rfl
/-- Equivalence between `IsGaugeEquivalent` and `SimpleGraph.EdgePotential.IsGaugeEquiv`. -/
theorem isGaugeEquivalent_iff_isGaugeEquiv (ψ₁ ψ₂ : X.EdgePotential G) :
    IsGaugeEquivalent ψ₁ ψ₂ ↔ ψ₁.IsGaugeEquiv ψ₂ :=
  (SimpleGraph.EdgePotential.isGaugeEquiv_def ψ₁ ψ₂).symm
/-- Gauge equivalence of edge potentials is an equivalence relation. -/
theorem isGaugeEquivalent_equivalence : Equivalence (IsGaugeEquivalent (X := X) (G := G)) :=
  SimpleGraph.EdgePotential.isGaugeEquiv_equivalence
/-- An edge potential is consistent iff it is gauge-equivalent to the trivial potential `1`. -/
theorem isConsistentPotential_iff_isGaugeEquivalent_one (ψ : X.EdgePotential G) :
    IsConsistentPotential ψ ↔ IsGaugeEquivalent ψ 1 :=
  (isConsistentPotential_iff_isConsistent ψ).trans
    ((SimpleGraph.EdgePotential.isConsistent_iff_isGaugeEquiv_one ψ).trans
      (isGaugeEquivalent_iff_isGaugeEquiv ψ 1).symm)
/-- Gauge-equivalent edge potentials induce isomorphic network `G`-torsors. -/
theorem gaugeEquivalent_nonempty_torsorIso {ψ₁ ψ₂ : X.EdgePotential G}
    (h : IsGaugeEquivalent ψ₁ ψ₂) : Nonempty (ψ₁.networkTorsor.Iso ψ₂.networkTorsor) := by
  rcases h with ⟨γ, rfl⟩; exact ⟨ψ₁.gaugeEquivNetworkTorsorIso γ⟩
/-- Two edge potentials induce isomorphic network `G`-torsors iff they are gauge-equivalent. -/
theorem nonempty_torsorIso_iff_isGaugeEquivalent (ψ₁ ψ₂ : X.EdgePotential G) :
    Nonempty (ψ₁.networkTorsor.Iso ψ₂.networkTorsor) ↔ IsGaugeEquivalent ψ₁ ψ₂ :=
  (SimpleGraph.EdgePotential.nonempty_iso_iff_isGaugeEquiv ψ₁ ψ₂).trans
    (isGaugeEquivalent_iff_isGaugeEquiv ψ₁ ψ₂).symm

end

/-- Concrete nontrivial witness of gauge equivalence and network torsor isomorphism between two
distinct nontrivial $\mathrm{SO}(2)$ edge potentials on `completeGraph (Fin 3)`. -/
theorem planarWitnessGaugeEquiv_nontrivial :
    ∃ ψ₁ ψ₂ : (SimpleGraph.completeGraph (Fin 3)).EdgePotential PlanarRotationGroup,
      ψ₁ ≠ ψ₂ ∧ ψ₁ ≠ 1 ∧ ψ₂ ≠ 1 ∧
        IsGaugeEquivalent ψ₁ ψ₂ ∧ Nonempty (ψ₁.networkTorsor.Iso ψ₂.networkTorsor) := by
  let γ : Fin 3 → PlanarRotationGroup := fun v ↦ planarRotation (if v = 0 then Real.pi / 6 else 0)
  let ψ₁ := planarWitnessPotential
  let ψ₂ := ψ₁.gaugeTransform γ
  refine ⟨ψ₁, ψ₂, ?_, planarWitnessPotential_ne_one, ?_, ⟨γ, rfl⟩,
    gaugeEquivalent_nonempty_torsorIso ⟨γ, rfl⟩⟩
  · intro h
    let d : (SimpleGraph.completeGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
    have h01 := congrArg (fun φ ↦ ((φ d : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    have hψ₁ : ψ₁ d = planarRotation (-(Real.pi / 3)) := by
      rw [planarWitnessPotential_apply, planarWitnessAngles_zero, planarWitnessAngles_one]; ring_nf
    have hψ₂ : ψ₂ d = planarRotation (-(Real.pi / 2)) := by
      rw [SimpleGraph.EdgePotential.gaugeTransform_apply, hψ₁]
      change (planarRotation (Real.pi / 6))⁻¹ * planarRotation (-(Real.pi / 3)) *
          planarRotation 0 = planarRotation (-(Real.pi / 2))
      rw [planarRotation_zero, mul_one, ← planarRotation_neg, ← planarRotation_add]; ring_nf
    rw [hψ₁, hψ₂, planarRotation_apply_zero_zero, planarRotation_apply_zero_zero,
      Real.cos_neg, Real.cos_neg, Real.cos_pi_div_three, Real.cos_pi_div_two] at h01
    norm_num at h01
  · intro h
    let d : (SimpleGraph.completeGraph (Fin 3)).Dart := ⟨(1, 2), by decide⟩
    have h01 := congrArg (fun φ ↦ ((φ d : PlanarRotationGroup) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    have hψ₂ : ψ₂ d = planarRotation (-(Real.pi / 6)) := by
      rw [SimpleGraph.EdgePotential.gaugeTransform_apply, planarWitnessPotential_apply,
        planarWitnessAngles_one, planarWitnessAngles_two]
      change (planarRotation 0)⁻¹ * planarRotation (Real.pi / 3 - Real.pi / 2) *
          planarRotation 0 = planarRotation (-(Real.pi / 6))
      rw [planarRotation_zero, inv_one, one_mul, mul_one]; ring_nf
    rw [hψ₂, planarRotation_apply_zero_zero, Real.cos_neg, Real.cos_pi_div_six] at h01
    simp only [SimpleGraph.EdgePotential.one_apply, OneMemClass.coe_one, Matrix.one_apply_eq]
      at h01
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith

end NetworkTorsors

end Papers.arxiv_2510_23288
