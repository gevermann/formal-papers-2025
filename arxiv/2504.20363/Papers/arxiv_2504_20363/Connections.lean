module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20363.Torsors
public import Papers.arxiv_2504_20363.SimplicialRealization
public import PaperLib.Topology.Homotopy.HomotopyPushoutSquare

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Logic.Relation

/-!
# Bundles, Connections, Flatness, Local Trivializations, and Gauge Transformations

This module formalizes cellular bundles, connections, flatness structures, the extension
characterization (Lemma 4.3), principal circle 0-bundles, 1-connections, face holonomy, flatness
and 2-connections on simplicial complexes, the local-trivialization prism coherence of Section 4.2,
and the automorphism (gauge) bundle and based gauge transformations of Appendix Definition A.1,
using standard Lean axioms.

## Source correspondence (`arXiv:2504.20363`)
- Section 4.1 (Definitions 4.1–4.2, Lemma 4.3): `CellularBundle`, `CellularConnection`,
  `CellFlatness`, `exists_cellularConnection_iff_forall_cellFlatness`, `CircleZeroBundle`,
  `CircleOneConnection`, `faceHolonomy`, `faceHolonomyCircle`, `CircleFlatness`,
  `CircleTwoConnection`, `exists_circleTwoConnection_iff_forall_flatness`,
  `circleFlatness_nonempty_of_faceHolonomy`.
- Section 4.2: `localTrivV2`, `localTrivV3`, `localTriv_back_top`, `localTriv_back_bot`,
  `localTriv_left_path`, `localTriv_front_path`, `localTriv_front_eq_of_flat_eq_one`,
  `transport_cycle_v3_eq_id_of_flat_eq_one`, `localTriv_prism_coherence`.
- Appendix (Definition A.1): `AutomorphismBundle`, `GaugeTransformation`,
  `BasedGaugeTransformation`, `basedGaugeTransformation_eq_one_of_reachable`,
  `subsingleton_basedGaugeTransformation_of_connected`, `GaugeTransformation.actVectorVal`,
  `GaugeTransformation.actConnection`, `GaugeTransformation.equivStabilizer`,
  `GaugeTransformation.faceHolonomy_actConnection`.
-/

namespace Papers.arxiv_2504_20363

public section

open scoped unitInterval Topology

universe u v w

/-! ### Section 4.1: General Cellular Bundles, Connections, Flatness, and Lemma 4.3 -/

section CellularConnections

/-- A `k`-bundle on an `n`-step cellular tower `T` with classifying target space `U`. -/
abbrev CellularBundle {n : ℕ} (T : CellularTower.{u} n) (U : Type w) [TopologicalSpace U]
    (k : Fin (n + 1)) : Type (max u w) :=
  C(T.space k, U)

/-- A connection extending `fPrev : C(X, U)` across a cellular attachment step `step`. -/
structure CellularConnection {X : Type u} [TopologicalSpace X] (step : CellularStep.{u, v} X)
    {U : Type w} [TopologicalSpace U] (fPrev : C(X, U)) : Type (max u v w) where
  /-- The extended classifying map on the attached space `step.next`. -/
  toFun : C(step.next, U)
  /-- Compatibility with the canonical inclusion `X → step.next`. -/
  comp_incl : toFun.comp (HomotopyPushout.inl step.attach ContinuousMap.fst) = fPrev

/-- Evaluation of a `CellularConnection` along the left pushout inclusion. -/
@[simp] theorem CellularConnection.apply_inl {X : Type u} [TopologicalSpace X]
    {step : CellularStep.{u, v} X} {U : Type w} [TopologicalSpace U] {fPrev : C(X, U)}
    (conn : CellularConnection step fPrev) (x : X) :
    conn.toFun (HomotopyPushout.inl step.attach ContinuousMap.fst x) = fPrev x :=
  DFunLike.congr_fun conn.comp_incl x

/-- A flatness structure on a cell `c : step.Cells`: a hub value in `U` together with a homotopy
contracting the restriction of `fPrev` along the boundary of `c` to that hub value. -/
structure CellFlatness {X : Type u} [TopologicalSpace X] (step : CellularStep.{u, v} X)
    {U : Type w} [TopologicalSpace U] (fPrev : C(X, U)) (c : step.Cells) : Type (max v w) where
  /-- The value assigned to the hub of cell `c`. -/
  hubVal : U
  /-- Homotopy filling the attaching restriction on `{c} × step.Bdry` to `hubVal`. -/
  filler :
    (fPrev.comp (step.attach.comp ⟨fun b ↦ (c, b), continuous_const.prodMk continuous_id⟩)).Homotopy
      (ContinuousMap.const step.Bdry hubVal)

/-- Evaluation of a `CellFlatness` filler at `t = 0`. -/
theorem CellFlatness.filler_zero {X : Type u} [TopologicalSpace X]
    {step : CellularStep.{u, v} X} {U : Type w} [TopologicalSpace U] {fPrev : C(X, U)}
    {c : step.Cells} (flat : CellFlatness step fPrev c) (b : step.Bdry) :
    flat.filler (0, b) = fPrev (step.attach (c, b)) := flat.filler.apply_zero b

/-- Evaluation of a `CellFlatness` filler at `t = 1`. -/
theorem CellFlatness.filler_one {X : Type u} [TopologicalSpace X]
    {step : CellularStep.{u, v} X} {U : Type w} [TopologicalSpace U] {fPrev : C(X, U)}
    {c : step.Cells} (flat : CellFlatness step fPrev c) (b : step.Bdry) :
    flat.filler (1, b) = flat.hubVal := flat.filler.apply_one b

private theorem continuous_prod_of_discrete_left {C : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace C] [DiscreteTopology C] [TopologicalSpace Y] [TopologicalSpace Z]
    {g : C × Y → Z} (hg : ∀ c : C, Continuous (fun y : Y ↦ g (c, y))) : Continuous g := by
  rw [continuous_def]
  intro s hs
  have hpre : g ⁻¹' s = ⋃ c : C, ({c} : Set C) ×ˢ ((fun y : Y ↦ g (c, y)) ⁻¹' s) := by
    ext ⟨c, y⟩; simp
  rw [hpre]
  exact isOpen_iUnion fun c ↦ (isOpen_discrete {c}).prod ((hg c).isOpen_preimage s hs)

/-- **Lemma 4.3 (`lem:extend_faces`)**: A cellular connection extending `fPrev` across `step` exists
if and only if every attached cell admits a flatness structure. -/
theorem exists_cellularConnection_iff_forall_cellFlatness {X : Type u} [TopologicalSpace X]
    (step : CellularStep.{u, v} X)
    {U : Type w} [TopologicalSpace U] (fPrev : C(X, U)) :
    Nonempty (CellularConnection step fPrev) ↔
      ∀ c : step.Cells, Nonempty (CellFlatness step fPrev c) := by
  constructor
  · rintro ⟨conn⟩ c
    let H := HomotopyPushout.compCommHomotopy conn.toFun
    refine ⟨⟨conn.toFun (HomotopyPushout.inr step.attach ContinuousMap.fst c),
      { toFun := fun p ↦ H (p.1, (c, p.2))
        continuous_toFun :=
          H.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
        map_zero_left := fun b ↦ by
          change conn.toFun (HomotopyPushout.mkCyl step.attach ContinuousMap.fst (0, (c, b))) =
            fPrev (step.attach (c, b))
          rw [HomotopyPushout.mkCyl_zero, conn.apply_inl]
        map_one_left := fun b ↦ by
          change conn.toFun (HomotopyPushout.mkCyl step.attach ContinuousMap.fst (1, (c, b))) =
            conn.toFun (HomotopyPushout.inr step.attach ContinuousMap.fst c)
          rw [HomotopyPushout.mkCyl_one]; rfl }⟩⟩
  · intro h
    let flat : ∀ c : step.Cells, CellFlatness step fPrev c := fun c ↦ Classical.choice (h c)
    let hubMap : C(step.Cells, U) := ⟨fun c ↦ (flat c).hubVal, continuous_of_discreteTopology⟩
    have hcontPair :
        Continuous (fun q : step.Cells × (I × step.Bdry) ↦ (flat q.1).filler q.2) :=
      continuous_prod_of_discrete_left fun c ↦ (flat c).filler.continuous
    have hcontH :
        Continuous (fun p : I × (step.Cells × step.Bdry) ↦ (flat p.2.1).filler (p.1, p.2.2)) :=
      hcontPair.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
    let H : (fPrev.comp step.attach).Homotopy (hubMap.comp ContinuousMap.fst) :=
      { toFun := fun p ↦ (flat p.2.1).filler (p.1, p.2.2)
        continuous_toFun := hcontH
        map_zero_left := fun p ↦ (flat p.1).filler_zero p.2
        map_one_left := fun p ↦ (flat p.1).filler_one p.2 }
    exact ⟨⟨HomotopyPushout.desc fPrev hubMap H, HomotopyPushout.desc_comp_inl fPrev hubMap H⟩⟩

end CellularConnections

/-! ### Principal Circle Bundles, 1-Connections, Holonomy, Flatness, and 2-Connections -/

section CircleBundles

variable {ι : Type u}

private theorem circleTorsorEquiv_eq_symm_of_comp {T₁ : Type u} {T₂ : Type v}
    [TopologicalSpace T₁] [TopologicalSpace T₂] [TopCircleTorsor T₁] [TopCircleTorsor T₂]
    (f : CircleTorsorEquiv T₁ T₂) (g : CircleTorsorEquiv T₂ T₁) (h : ∀ y, f (g y) = y) :
    g = f.symm := by
  ext y
  exact EquivLike.injective f ((h y).trans (f.apply_symm_apply y).symm)

/-- A principal circle 0-bundle on an abstract simplicial complex `K` assigns a topological
`Circle`-torsor fiber to every vertex. -/
structure CircleZeroBundle (K : AbstractSimplicialComplex ι) : Type (max u (v + 1)) where
  /-- Underlying fiber type at each vertex. -/
  fiber : ι → Type v
  /-- Topology on each vertex fiber. -/
  top : ∀ v : ι, TopologicalSpace (fiber v)
  /-- Principal `Circle`-torsor structure on each vertex fiber. -/
  torsor : ∀ v : ι, TopCircleTorsor (fiber v)

/-- The fiber of a `CircleZeroBundle` at vertex `v`, wrapped under a named type head so typeclass
instances are local and non-orphan. -/
@[expose] def CircleZeroBundle.Fiber {K : AbstractSimplicialComplex ι}
    (B₀ : CircleZeroBundle.{u, v} K) (v : ι) : Type v :=
  B₀.fiber v

instance instTopologicalSpaceCircleZeroBundleFiber {K : AbstractSimplicialComplex ι}
    (B₀ : CircleZeroBundle.{u, v} K) (v : ι) : TopologicalSpace (B₀.Fiber v) :=
  B₀.top v

instance instTopCircleTorsorCircleZeroBundleFiber {K : AbstractSimplicialComplex ι}
    (B₀ : CircleZeroBundle.{u, v} K) (v : ι) : TopCircleTorsor (B₀.Fiber v) :=
  B₀.torsor v

/-- Construct a `CircleZeroBundle` from a family of topological `Circle`-torsors. -/
@[expose] def CircleZeroBundle.ofFiber (K : AbstractSimplicialComplex ι) (T : ι → Type v)
    [instT : ∀ v : ι, TopologicalSpace (T v)] [instC : ∀ v : ι, TopCircleTorsor (T v)] :
    CircleZeroBundle.{u, v} K where
  fiber := T
  top := instT
  torsor := instC

/-- Canonical `Circle`-torsor equivalence identifying `(CircleZeroBundle.ofFiber K T).Fiber v`
with `T v`. -/
def CircleZeroBundle.ofFiberEquiv (K : AbstractSimplicialComplex ι) (T : ι → Type v)
    [∀ v : ι, TopologicalSpace (T v)] [∀ v : ι, TopCircleTorsor (T v)] (v : ι) :
    CircleTorsorEquiv ((CircleZeroBundle.ofFiber K T).Fiber v) (T v) where
  toHomeomorph := Homeomorph.refl (T v)
  map_smul' _ _ := rfl

/-- The trivial principal circle 0-bundle over `K` with fiber `Circle` at every vertex. -/
noncomputable def CircleZeroBundle.trivial (K : AbstractSimplicialComplex ι) :
    CircleZeroBundle.{u, 0} K :=
  CircleZeroBundle.ofFiber K (fun _ ↦ Circle)

/-- Canonical trivialization of each vertex fiber of `CircleZeroBundle.trivial K`. -/
noncomputable def CircleZeroBundle.trivialEquiv (K : AbstractSimplicialComplex ι) (v : ι) :
    CircleTorsorEquiv ((CircleZeroBundle.trivial K).Fiber v) Circle :=
  CircleZeroBundle.ofFiberEquiv K (fun _ ↦ Circle) v

/-- A 1-connection on a principal circle 0-bundle `B₀`: an equivariant parallel-transport
homeomorphism along every directed edge compatible with edge reversal. -/
@[ext] structure CircleOneConnection {K : AbstractSimplicialComplex ι}
    (B₀ : CircleZeroBundle.{u, v} K) : Type (max u v) where
  /-- Parallel transport along a directed edge `e`. -/
  transport : ∀ e : DirEdge K, CircleTorsorEquiv (B₀.Fiber e.src) (B₀.Fiber e.dst)
  /-- Transport along the reversed edge is the inverse of transport. -/
  transport_symm : ∀ e : DirEdge K, transport e.symm = (transport e).symm

section CircleOneConnectionAPI

variable {K : AbstractSimplicialComplex ι} {B₀ : CircleZeroBundle.{u, v} K}

/-- Pointwise evaluation of `CircleOneConnection.transport_symm`. -/
@[simp] theorem CircleOneConnection.transport_symm_apply (B₁ : CircleOneConnection B₀)
    (e : DirEdge K) (y : B₀.Fiber e.dst) : B₁.transport e.symm y = (B₁.transport e).symm y :=
  DFunLike.congr_fun (B₁.transport_symm e) y

/-- Transporting backward then forward along a directed edge is the identity. -/
theorem CircleOneConnection.transport_apply_symm (B₁ : CircleOneConnection B₀) (e : DirEdge K)
    (y : B₀.Fiber e.dst) : B₁.transport e (B₁.transport e.symm y) = y := by
  rw [B₁.transport_symm_apply]; exact (B₁.transport e).apply_symm_apply y

/-- Transporting forward then backward along a directed edge is the identity. -/
theorem CircleOneConnection.transport_symm_comp_apply (B₁ : CircleOneConnection B₀) (e : DirEdge K)
    (x : B₀.Fiber e.src) : B₁.transport e.symm (B₁.transport e x) = x := by
  rw [B₁.transport_symm_apply]; exact (B₁.transport e).symm_apply_apply x

/-- The trivial 1-connection on `CircleZeroBundle.trivial K`, transporting identically along every
directed edge. -/
noncomputable def CircleOneConnection.trivial (K : AbstractSimplicialComplex ι) :
    CircleOneConnection (CircleZeroBundle.trivial K) where
  transport e :=
    (CircleZeroBundle.trivialEquiv K e.src).trans (CircleZeroBundle.trivialEquiv K e.dst).symm
  transport_symm e :=
    circleTorsorEquiv_eq_symm_of_comp
      ((CircleZeroBundle.trivialEquiv K e.src).trans (CircleZeroBundle.trivialEquiv K e.dst).symm)
      ((CircleZeroBundle.trivialEquiv K e.symm.src).trans
        (CircleZeroBundle.trivialEquiv K e.symm.dst).symm) fun y ↦
      let ts := CircleZeroBundle.trivialEquiv K e.src
      let td := CircleZeroBundle.trivialEquiv K e.dst
      have h1 : (td.trans ts.symm) y = ts.symm (td y) := CircleTorsorEquiv.trans_apply td ts.symm y
      have h2 : (ts.trans td.symm) (ts.symm (td y)) = td.symm (ts (ts.symm (td y))) :=
        CircleTorsorEquiv.trans_apply ts td.symm (ts.symm (td y))
      have h3 : ts (ts.symm (td y)) = td y := ts.apply_symm_apply (td y)
      have h4 : td.symm (td y) = y := td.symm_apply_apply y
      (congrArg (ts.trans td.symm) h1).trans (h2.trans ((congrArg td.symm h3).trans h4))

end CircleOneConnectionAPI

section HolonomyAndFlatness

variable {K : AbstractSimplicialComplex ι} {B₀ : CircleZeroBundle.{u, v} K}
variable {O : ComplexOrientation K}

/-- The holonomy automorphism around the positively oriented boundary of a pointed 2-face `F`. -/
def faceHolonomy (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) (B₀.Fiber (P.baseVertex F)) :=
  ((B₁.transport (P.edge12 F)).trans (B₁.transport (P.edge23 F))).trans
    (B₁.transport (P.edge31 F))

/-- Definitional formula for `faceHolonomy`. -/
theorem faceHolonomy_def (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    faceHolonomy B₁ P F =
      ((B₁.transport (P.edge12 F)).trans (B₁.transport (P.edge23 F))).trans
        (B₁.transport (P.edge31 F)) := by rfl

/-- Pointwise evaluation of `faceHolonomy`. -/
@[simp] theorem faceHolonomy_apply (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (x : B₀.Fiber (P.baseVertex F)) :
    faceHolonomy B₁ P F x =
      B₁.transport (P.edge31 F)
        (B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) x)) :=
  (CircleTorsorEquiv.trans_apply
    ((B₁.transport (P.edge12 F)).trans (B₁.transport (P.edge23 F)))
    (B₁.transport (P.edge31 F)) x).trans
    (congrArg (B₁.transport (P.edge31 F))
      (CircleTorsorEquiv.trans_apply (B₁.transport (P.edge12 F)) (B₁.transport (P.edge23 F)) x))

/-- The `Circle`-valued holonomy around a pointed 2-face `F`, via `autToCircle`. -/
noncomputable def faceHolonomyCircle (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : Circle :=
  autToCircle (faceHolonomy B₁ P F)

/-- Evaluation of `faceHolonomyCircle` in terms of `autToCircle` and `faceHolonomy`. -/
@[simp] theorem faceHolonomyCircle_def (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    faceHolonomyCircle B₁ P F = autToCircle (faceHolonomy B₁ P F) := by rfl

/-- A flatness structure for a circle 1-connection `B₁` on a pointed 2-face `F`: a path in the
automorphism group of the base fiber from `1` to `faceHolonomy B₁ P F`. -/
abbrev CircleFlatness (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : Type v :=
  Path (1 : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) (B₀.Fiber (P.baseVertex F)))
    (faceHolonomy B₁ P F)

/-- Project a `CircleFlatness` path to a path in `Circle` from `1` to `faceHolonomyCircle`. -/
noncomputable def CircleFlatness.toCircle {B₁ : CircleOneConnection B₀}
    {P : PointedOrientedFaces K O} {F : SimplexFaces K 2}
    (flat : CircleFlatness B₁ P F) : Path (1 : Circle) (faceHolonomyCircle B₁ P F) :=
  (flat.map autToCircle.continuous).cast (map_one autToCircle).symm rfl

/-- Evaluation of `CircleFlatness.toCircle`. -/
@[simp] theorem CircleFlatness.toCircle_apply {B₁ : CircleOneConnection B₀}
    {P : PointedOrientedFaces K O} {F : SimplexFaces K 2}
    (flat : CircleFlatness B₁ P F) (t : I) :
    flat.toCircle t = autToCircle (flat t) := by rfl

/-- A 2-connection on a principal circle 1-connection `B₁` assigns a flatness structure to every
oriented 2-face. -/
structure CircleTwoConnection (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O) :
    Type (max u v) where
  /-- Flatness structure on each 2-face `F`. -/
  flat : ∀ F : SimplexFaces K 2, CircleFlatness B₁ P F

/-- **Lemma 4.3 (principal circle version)**: A circle 2-connection extending `B₁` exists if and
only if every 2-face admits a flatness structure. -/
theorem exists_circleTwoConnection_iff_forall_flatness (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) :
    Nonempty (CircleTwoConnection B₁ P) ↔
      ∀ F : SimplexFaces K 2, Nonempty (CircleFlatness B₁ P F) :=
  ⟨fun ⟨B₂⟩ F ↦ ⟨B₂.flat F⟩, fun h ↦ ⟨⟨fun F ↦ Classical.choice (h F)⟩⟩⟩

/-- Every single 2-face admits a flatness structure because `Circle` is path-connected (different
choices correspond to different integer winding numbers). -/
theorem circleFlatness_nonempty_of_faceHolonomy (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) :
    Nonempty (CircleFlatness B₁ P F) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (faceHolonomyCircle B₁ P F)
  let γ : Path (1 : Circle) (faceHolonomyCircle B₁ P F) :=
    { toFun := fun t ↦ Circle.exp ((t : ℝ) * θ)
      continuous_toFun := Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)
      source' := by simp
      target' := by simpa using hθ }
  exact ⟨(γ.map autToCircle.symm.continuous).cast (map_one autToCircle.symm).symm
    (autToCircle.symm_apply_apply (faceHolonomy B₁ P F)).symm⟩

/-- Every principal circle 1-connection on an oriented simplicial complex admits a 2-connection. -/
theorem exists_circleTwoConnection (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) : Nonempty (CircleTwoConnection B₁ P) :=
  (exists_circleTwoConnection_iff_forall_flatness B₁ P).mpr
    (circleFlatness_nonempty_of_faceHolonomy B₁ P)

end HolonomyAndFlatness

end CircleBundles

/-! ### Section 4.2: Flat Connections as Local Trivializations -/

section LocalTrivializations

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {B₀ : CircleZeroBundle.{u, v} K}
variable {O : ComplexOrientation K}

/-- Local trivialization at the second vertex `v₂ = (P.edge12 F).dst` of face `F`, induced from
the base trivialization `τ₁` via backward transport `T_{ij}`. -/
noncomputable def localTrivV2 (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle) :
    CircleTorsorEquiv (B₀.Fiber (P.edge12 F).dst) Circle :=
  (B₁.transport (P.edge12 F)).symm.trans τ₁

/-- Definitional formula for `localTrivV2`. -/
theorem localTrivV2_def (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle) :
    localTrivV2 B₁ P F τ₁ = (B₁.transport (P.edge12 F)).symm.trans τ₁ := by rfl

/-- Pointwise evaluation of `localTrivV2`. -/
@[simp] theorem localTrivV2_apply (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (y : B₀.Fiber (P.edge12 F).dst) :
    localTrivV2 B₁ P F τ₁ y = τ₁ ((B₁.transport (P.edge12 F)).symm y) :=
  CircleTorsorEquiv.trans_apply (B₁.transport (P.edge12 F)).symm τ₁ y

/-- Local trivialization at the third vertex `v₃ = (P.edge23 F).dst` of face `F`, induced from
the base trivialization `τ₁` via backward transport `T_{ij} ∘ T_{jk}`. -/
noncomputable def localTrivV3 (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle) :
    CircleTorsorEquiv (B₀.Fiber (P.edge23 F).dst) Circle :=
  ((B₁.transport (P.edge23 F)).symm.trans (B₁.transport (P.edge12 F)).symm).trans τ₁

/-- Definitional formula for `localTrivV3`. -/
theorem localTrivV3_def (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle) :
    localTrivV3 B₁ P F τ₁ =
      ((B₁.transport (P.edge23 F)).symm.trans (B₁.transport (P.edge12 F)).symm).trans τ₁ := by rfl

/-- Pointwise evaluation of `localTrivV3`. -/
@[simp] theorem localTrivV3_apply (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (z : B₀.Fiber (P.edge23 F).dst) :
    localTrivV3 B₁ P F τ₁ z =
      τ₁ ((B₁.transport (P.edge12 F)).symm ((B₁.transport (P.edge23 F)).symm z)) :=
  (CircleTorsorEquiv.trans_apply
    ((B₁.transport (P.edge23 F)).symm.trans (B₁.transport (P.edge12 F)).symm) τ₁ z).trans
    (congrArg τ₁ (CircleTorsorEquiv.trans_apply
      (B₁.transport (P.edge23 F)).symm (B₁.transport (P.edge12 F)).symm z))

/-- Top square of the back face of the local-trivialization prism commutes strictly. -/
theorem localTriv_back_top (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (x : B₀.Fiber (P.baseVertex F)) :
    localTrivV2 B₁ P F τ₁ (B₁.transport (P.edge12 F) x) = τ₁ x := by
  rw [localTrivV2_apply]; exact congrArg τ₁ ((B₁.transport (P.edge12 F)).symm_apply_apply x)

/-- Bottom square of the back face of the local-trivialization prism commutes strictly. -/
theorem localTriv_back_bot (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (y : B₀.Fiber (P.edge12 F).dst) :
    localTrivV3 B₁ P F τ₁ (B₁.transport (P.edge23 F) y) = localTrivV2 B₁ P F τ₁ y := by
  rw [localTrivV3_apply, localTrivV2_apply]
  exact congrArg (fun u ↦ τ₁ ((B₁.transport (P.edge12 F)).symm u))
    ((B₁.transport (P.edge23 F)).symm_apply_apply y)

private theorem faceHolonomy_inv_apply (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (x : B₀.Fiber (P.baseVertex F)) :
    (faceHolonomy B₁ P F)⁻¹ x =
      (B₁.transport (P.edge12 F)).symm
        ((B₁.transport (P.edge23 F)).symm (B₁.transport (P.edge31 F).symm x)) := by
  let rhs : B₀.Fiber (P.baseVertex F) :=
    (B₁.transport (P.edge12 F)).symm
      ((B₁.transport (P.edge23 F)).symm (B₁.transport (P.edge31 F).symm x))
  have hlhs : faceHolonomy B₁ P F ((faceHolonomy B₁ P F)⁻¹ x) = x := by
    rw [CircleTorsorEquiv.inv_apply]; exact (faceHolonomy B₁ P F).apply_symm_apply x
  have hrhs : faceHolonomy B₁ P F rhs = x := by
    rw [faceHolonomy_apply]
    have h12 : B₁.transport (P.edge12 F) rhs =
        (B₁.transport (P.edge23 F)).symm (B₁.transport (P.edge31 F).symm x) :=
      (B₁.transport (P.edge12 F)).apply_symm_apply _
    have h23 : B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) rhs) =
        B₁.transport (P.edge31 F).symm x := by
      rw [h12]; exact (B₁.transport (P.edge23 F)).apply_symm_apply _
    rw [h23]; exact B₁.transport_apply_symm (P.edge31 F) x
  exact EquivLike.injective (faceHolonomy B₁ P F) (hlhs.trans hrhs.symm)

private theorem transport23_transport12_holonomy_inv (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) (x : B₀.Fiber (P.baseVertex F)) :
    B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) ((faceHolonomy B₁ P F)⁻¹ x)) =
      B₁.transport (P.edge31 F).symm x := by
  rw [faceHolonomy_inv_apply]
  have h12 :
      B₁.transport (P.edge12 F)
        ((B₁.transport (P.edge12 F)).symm
          ((B₁.transport (P.edge23 F)).symm (B₁.transport (P.edge31 F).symm x))) =
        (B₁.transport (P.edge23 F)).symm (B₁.transport (P.edge31 F).symm x) :=
    (B₁.transport (P.edge12 F)).apply_symm_apply _
  rw [h12]; exact (B₁.transport (P.edge23 F)).apply_symm_apply _

/-- Left-triangle filler path in the fiber over `v₃`, connecting the composite `T_{kj} ∘ T_{ji}`
to the direct edge transport `T_{ki}` via the flatness path `flat`. -/
noncomputable def localTriv_left_path (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (flat : CircleFlatness B₁ P F) (x : B₀.Fiber (P.baseVertex F)) :
    Path (X := B₀.Fiber (P.edge23 F).dst)
      (B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) x))
      (B₁.transport (P.edge31 F).symm x) where
  toFun t := B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) ((flat t)⁻¹ x))
  continuous_toFun := by
    have heval : Continuous (fun t : I ↦ (flat t)⁻¹ x) :=
      ((evalHomeomorph x).continuous.comp (continuous_inv.comp flat.continuous)).congr
        fun t ↦ evalHomeomorph_apply x (flat t)⁻¹
    exact (B₁.transport (P.edge23 F)).continuous.comp
      ((B₁.transport (P.edge12 F)).continuous.comp heval)
  source' := by simp
  target' := by simpa using transport23_transport12_holonomy_inv B₁ P F x

/-- Pointwise evaluation of `localTriv_left_path`. -/
@[simp] theorem localTriv_left_path_apply (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) (flat : CircleFlatness B₁ P F)
    (x : B₀.Fiber (P.baseVertex F)) (t : I) :
    (localTriv_left_path B₁ P F flat x).toFun t =
      B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) ((flat t)⁻¹ x)) := by rfl

/-- Front outer-square filler path in `Circle` connecting `τ₁ x` to
`localTrivV3 B₁ P F τ₁ (B₁.transport (P.edge31 F).symm x)`, induced by `flat`. -/
noncomputable def localTriv_front_path (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (flat : CircleFlatness B₁ P F)
    (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (x : B₀.Fiber (P.baseVertex F)) :
    Path (τ₁ x) (localTrivV3 B₁ P F τ₁ (B₁.transport (P.edge31 F).symm x)) where
  toFun t := τ₁ ((flat t)⁻¹ x)
  continuous_toFun := by
    have heval : Continuous (fun t : I ↦ (flat t)⁻¹ x) :=
      ((evalHomeomorph x).continuous.comp (continuous_inv.comp flat.continuous)).congr
        fun t ↦ evalHomeomorph_apply x (flat t)⁻¹
    exact τ₁.continuous.comp heval
  source' := by simp
  target' := by
    rw [flat.target, faceHolonomy_inv_apply]
    exact (localTrivV3_apply B₁ P F τ₁ (B₁.transport (P.edge31 F).symm x)).symm

/-- Pointwise evaluation of `localTriv_front_path`. -/
@[simp] theorem localTriv_front_path_apply (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) (flat : CircleFlatness B₁ P F)
    (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (x : B₀.Fiber (P.baseVertex F)) (t : I) :
    (localTriv_front_path B₁ P F flat τ₁ x) t = τ₁ ((flat t)⁻¹ x) := by rfl

/-- Strict commutativity of the front outer square when the holonomy around `F` is trivial:
`T_{ij} ∘ T_{jk} ∘ T_{ki} = id` on `T_i`, so `localTrivV3 (T_{ki} x) = τ₁ x`. -/
theorem localTriv_front_eq_of_flat_eq_one (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2)
    (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (hflat : faceHolonomy B₁ P F = 1) (x : B₀.Fiber (P.baseVertex F)) :
    localTrivV3 B₁ P F τ₁ (B₁.transport (P.edge31 F).symm x) = τ₁ x := by
  have h1 :
      localTrivV3 B₁ P F τ₁ (B₁.transport (P.edge31 F).symm x) =
        τ₁ ((faceHolonomy B₁ P F)⁻¹ x) := by
    rw [faceHolonomy_inv_apply]
    exact localTrivV3_apply B₁ P F τ₁ (B₁.transport (P.edge31 F).symm x)
  rw [h1, hflat, inv_one, CircleTorsorEquiv.one_apply]

/-- Equivalent strict flatness identity on the fiber over `v₃`: `T_{ki} ∘ T_{ij} ∘ T_{jk} = id`. -/
theorem transport_cycle_v3_eq_id_of_flat_eq_one (B₁ : CircleOneConnection B₀)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2)
    (hflat : faceHolonomy B₁ P F = 1) (z : B₀.Fiber (P.edge23 F).dst) :
    B₁.transport (P.edge31 F).symm
      ((B₁.transport (P.edge12 F)).symm ((B₁.transport (P.edge23 F)).symm z)) = z := by
  let x : B₀.Fiber (P.baseVertex F) :=
    (B₁.transport (P.edge12 F)).symm ((B₁.transport (P.edge23 F)).symm z)
  have h1 : faceHolonomy B₁ P F x = x := by rw [hflat, CircleTorsorEquiv.one_apply]
  have h12 : B₁.transport (P.edge12 F) x = (B₁.transport (P.edge23 F)).symm z :=
    (B₁.transport (P.edge12 F)).apply_symm_apply _
  have h23 : B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) x) = z := by
    rw [h12]; exact (B₁.transport (P.edge23 F)).apply_symm_apply z
  have h2 : B₁.transport (P.edge31 F) z = x := by rw [faceHolonomy_apply, h23] at h1; exact h1
  exact (congrArg (B₁.transport (P.edge31 F).symm) h2.symm).trans
    (B₁.transport_symm_comp_apply (P.edge31 F) z)

/-- Exact path identity underlying the 3-cell prism filler: transporting the left-triangle filler
through `localTrivV3` (and identifying its source via the strict back face) equals the front
outer-square filler path on the nose. -/
theorem localTriv_left_map_eq_front (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (flat : CircleFlatness B₁ P F)
    (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (x : B₀.Fiber (P.baseVertex F)) :
    ((localTriv_left_path B₁ P F flat x).map (localTrivV3 B₁ P F τ₁).continuous).cast
      ((localTriv_back_bot B₁ P F τ₁ (B₁.transport (P.edge12 F) x)).trans
        (localTriv_back_top B₁ P F τ₁ x)).symm rfl =
      localTriv_front_path B₁ P F flat τ₁ x := by
  apply Path.ext
  funext t
  change localTrivV3 B₁ P F τ₁ ((localTriv_left_path B₁ P F flat x).toFun t) =
    (localTriv_front_path B₁ P F flat τ₁ x) t
  rw [localTriv_left_path_apply, localTriv_back_bot, localTriv_back_top, localTriv_front_path_apply]

/-- **Section 4.2 prism 3-cell coherence**: concatenating the trivial back-face composite with the
left-triangle flatness filler is path-homotopic (rel endpoints) to the front-face filler
concatenated with the trivial right-triangle filler. -/
theorem localTriv_prism_coherence (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (flat : CircleFlatness B₁ P F)
    (τ₁ : CircleTorsorEquiv (B₀.Fiber (P.baseVertex F)) Circle)
    (x : B₀.Fiber (P.baseVertex F)) :
    ((Path.refl (τ₁ x)).trans
      (((localTriv_left_path B₁ P F flat x).map (localTrivV3 B₁ P F τ₁).continuous).cast
        ((localTriv_back_bot B₁ P F τ₁ (B₁.transport (P.edge12 F) x)).trans
          (localTriv_back_top B₁ P F τ₁ x)).symm rfl)).Homotopic
      ((localTriv_front_path B₁ P F flat τ₁ x).trans (Path.refl _)) := by
  rw [localTriv_left_map_eq_front]
  exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _).symm

end LocalTrivializations

/-! ### Appendix Definition A.1: Automorphism / Gauge Bundle and Gauge Transformations -/

section GaugeTransformations

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

/-- **Appendix Definition A.1 (`sec:automorphisms`)**: The automorphism (gauge) bundle
`Aut P = Σ v, (T_v ≃ T_v)` of a principal circle 0-bundle `B₀`. -/
abbrev AutomorphismBundle (B₀ : CircleZeroBundle.{u, v} K) : Type (max u v) :=
  Σ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v)

/-- A gauge transformation of a principal circle 1-connection `B₁`: a vertex-wise fiber
automorphism commuting with parallel transport along every directed edge. -/
@[ext] structure GaugeTransformation {B₀ : CircleZeroBundle.{u, v} K}
    (B₁ : CircleOneConnection B₀) : Type (max u v) where
  /-- Fiber automorphism at each vertex. -/
  toFun : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v)
  /-- Equivariance with respect to parallel transport along every directed edge. -/
  comm_transport : ∀ (e : DirEdge K) (x : B₀.Fiber e.src),
    B₁.transport e (toFun e.src x) = toFun e.dst (B₁.transport e x)

section GaugeTransformationAPI

variable {B₀ : CircleZeroBundle.{u, v} K} {B₁ : CircleOneConnection B₀}

/-- Along any directed edge, a gauge transformation has the same `Circle`-rotation element at both
endpoints. -/
theorem GaugeTransformation.autToCircle_eq_of_dirEdge (g : GaugeTransformation B₁)
    (e : DirEdge K) : autToCircle (g.toFun e.dst) = autToCircle (g.toFun e.src) := by
  obtain ⟨x⟩ := _root_.Torsor.nonempty (G := Circle) (P := B₀.Fiber e.src)
  rw [autToCircle_apply (g.toFun e.dst) (B₁.transport e x),
    autToCircle_apply (g.toFun e.src) x, ← g.comm_transport e x, (B₁.transport e).map_sdiv]

instance instCommGroupGaugeTransformation : CommGroup (GaugeTransformation B₁) where
  one := { toFun := fun _ ↦ 1, comm_transport := fun _ _ ↦ by simp }
  mul g₁ g₂ :=
    { toFun := fun v ↦ g₁.toFun v * g₂.toFun v
      comm_transport := fun e x ↦ by
        simp only [CircleTorsorEquiv.mul_apply]
        rw [g₁.comm_transport, g₂.comm_transport] }
  inv g :=
    { toFun := fun v ↦ (g.toFun v)⁻¹
      comm_transport := fun e x ↦ by
        apply EquivLike.injective (g.toFun e.dst)
        rw [← g.comm_transport, CircleTorsorEquiv.inv_apply, CircleTorsorEquiv.inv_apply,
          CircleTorsorEquiv.apply_symm_apply, CircleTorsorEquiv.apply_symm_apply] }
  mul_assoc g₁ g₂ g₃ :=
    GaugeTransformation.ext (funext fun v ↦ mul_assoc (g₁.toFun v) (g₂.toFun v) (g₃.toFun v))
  one_mul g := GaugeTransformation.ext (funext fun v ↦ one_mul (g.toFun v))
  mul_one g := GaugeTransformation.ext (funext fun v ↦ mul_one (g.toFun v))
  inv_mul_cancel g := GaugeTransformation.ext (funext fun v ↦ inv_mul_cancel (g.toFun v))
  mul_comm g₁ g₂ := GaugeTransformation.ext (funext fun v ↦ mul_comm (g₁.toFun v) (g₂.toFun v))

/-- Vertex-wise evaluation of the identity gauge transformation. -/
@[simp] theorem GaugeTransformation.one_toFun (v : ι) :
    (1 : GaugeTransformation B₁).toFun v = 1 := by rfl

/-- Vertex-wise evaluation of the product of two gauge transformations. -/
@[simp] theorem GaugeTransformation.mul_toFun (g₁ g₂ : GaugeTransformation B₁) (v : ι) :
    (g₁ * g₂).toFun v = g₁.toFun v * g₂.toFun v := by rfl

/-- Vertex-wise evaluation of the inverse of a gauge transformation. -/
@[simp] theorem GaugeTransformation.inv_toFun (g : GaugeTransformation B₁) (v : ι) :
    g⁻¹.toFun v = (g.toFun v)⁻¹ := by rfl

/-- Action of a section `φ` of `AutomorphismBundle B₀` on a fiberwise vector/section `s`. -/
def GaugeTransformation.actVectorVal
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (s : ∀ v : ι, B₀.Fiber v) (v : ι) : B₀.Fiber v :=
  φ v (s v)

/-- Evaluation of `GaugeTransformation.actVectorVal`. -/
@[simp] theorem GaugeTransformation.actVectorVal_apply
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (s : ∀ v : ι, B₀.Fiber v) (v : ι) :
    GaugeTransformation.actVectorVal φ s v = φ v (s v) := by rfl

/-- Action of a section `φ` of `AutomorphismBundle B₀` on a 1-connection `B₁` by conjugation:
`(φ · B₁).transport e = φ e.dst ∘ B₁.transport e ∘ (φ e.src)⁻¹`. -/
def GaugeTransformation.actConnection
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (B₁ : CircleOneConnection B₀) : CircleOneConnection B₀ where
  transport e := ((φ e.src).symm.trans (B₁.transport e)).trans (φ e.dst)
  transport_symm e :=
    circleTorsorEquiv_eq_symm_of_comp
      (((φ e.src).symm.trans (B₁.transport e)).trans (φ e.dst))
      (((φ e.symm.src).symm.trans (B₁.transport e.symm)).trans (φ e.symm.dst)) fun y ↦ by
        let t := ((φ e.src).symm.trans (B₁.transport e)).trans (φ e.dst)
        have h1 :
            (((φ e.dst).symm.trans (B₁.transport e.symm)).trans (φ e.src)) y =
              φ e.src (B₁.transport e.symm ((φ e.dst).symm y)) :=
          (CircleTorsorEquiv.trans_apply ((φ e.dst).symm.trans (B₁.transport e.symm))
            (φ e.src) y).trans
            (congrArg (φ e.src)
              (CircleTorsorEquiv.trans_apply (φ e.dst).symm (B₁.transport e.symm) y))
        have h2 : t (φ e.src (B₁.transport e.symm ((φ e.dst).symm y))) =
            φ e.dst (B₁.transport e ((φ e.src).symm
              (φ e.src (B₁.transport e.symm ((φ e.dst).symm y))))) :=
          (CircleTorsorEquiv.trans_apply ((φ e.src).symm.trans (B₁.transport e))
            (φ e.dst) _).trans
            (congrArg (φ e.dst)
              (CircleTorsorEquiv.trans_apply (φ e.src).symm (B₁.transport e) _))
        have h3 : (φ e.src).symm (φ e.src (B₁.transport e.symm ((φ e.dst).symm y))) =
            B₁.transport e.symm ((φ e.dst).symm y) := (φ e.src).symm_apply_apply _
        have h4 : B₁.transport e (B₁.transport e.symm ((φ e.dst).symm y)) = (φ e.dst).symm y :=
          B₁.transport_apply_symm e ((φ e.dst).symm y)
        have h5 : φ e.dst ((φ e.dst).symm y) = y := (φ e.dst).apply_symm_apply y
        exact (congrArg t h1).trans (h2.trans
          ((congrArg (fun u ↦ φ e.dst (B₁.transport e u)) h3).trans
            ((congrArg (φ e.dst) h4).trans h5)))

/-- Pointwise evaluation of `GaugeTransformation.actConnection`. -/
@[simp] theorem GaugeTransformation.actConnection_transport_apply
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (B₁ : CircleOneConnection B₀) (e : DirEdge K) (x : B₀.Fiber e.src) :
    (GaugeTransformation.actConnection φ B₁).transport e x =
      φ e.dst (B₁.transport e ((φ e.src).symm x)) :=
  (CircleTorsorEquiv.trans_apply ((φ e.src).symm.trans (B₁.transport e)) (φ e.dst) x).trans
    (congrArg (φ e.dst) (CircleTorsorEquiv.trans_apply (φ e.src).symm (B₁.transport e) x))

/-- The identity section acts trivially on any 1-connection. -/
@[simp] theorem GaugeTransformation.actConnection_one (B₁ : CircleOneConnection B₀) :
    GaugeTransformation.actConnection (fun _ ↦ 1) B₁ = B₁ := by
  ext e x
  rw [actConnection_transport_apply, ← CircleTorsorEquiv.inv_apply, inv_one,
    CircleTorsorEquiv.one_apply, CircleTorsorEquiv.one_apply]

/-- The conjugation action of `AutomorphismBundle` sections on 1-connections is associative. -/
theorem GaugeTransformation.actConnection_mul
    (φ₁ φ₂ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (B₁ : CircleOneConnection B₀) :
    GaugeTransformation.actConnection (fun v ↦ φ₁ v * φ₂ v) B₁ =
      GaugeTransformation.actConnection φ₁ (GaugeTransformation.actConnection φ₂ B₁) := by
  ext e x
  rw [actConnection_transport_apply, actConnection_transport_apply, actConnection_transport_apply,
    CircleTorsorEquiv.mul_apply, ← CircleTorsorEquiv.inv_apply, mul_inv_rev,
    CircleTorsorEquiv.mul_apply, CircleTorsorEquiv.inv_apply, CircleTorsorEquiv.inv_apply]

/-- Equivariance of parallel transport under simultaneous gauge action on connections and
fiberwise sections. -/
theorem GaugeTransformation.actConnection_actVectorVal
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (B₁ : CircleOneConnection B₀) (s : ∀ v : ι, B₀.Fiber v) (e : DirEdge K) :
    (GaugeTransformation.actConnection φ B₁).transport e
        (GaugeTransformation.actVectorVal φ s e.src) =
      φ e.dst (B₁.transport e (s e.src)) := by simp

/-- A vertex-wise automorphism family stabilizes `B₁` under `actConnection` if and only if it
commutes with parallel transport along every directed edge. -/
theorem GaugeTransformation.actConnection_eq_self_iff
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (B₁ : CircleOneConnection B₀) :
    GaugeTransformation.actConnection φ B₁ = B₁ ↔
      ∀ (e : DirEdge K) (x : B₀.Fiber e.src),
        B₁.transport e (φ e.src x) = φ e.dst (B₁.transport e x) := by
  constructor
  · intro h e x
    have he := congrArg (fun C ↦ C.transport e (φ e.src x)) h
    simpa using he.symm
  · intro h
    ext e x
    rw [actConnection_transport_apply, ← h e ((φ e.src).symm x),
      CircleTorsorEquiv.apply_symm_apply]

/-- `GaugeTransformation B₁` is canonically equivalent to the stabilizer of `B₁` under the
conjugation action of vertex-wise fiber automorphisms. -/
def GaugeTransformation.equivStabilizer (B₁ : CircleOneConnection B₀) :
    GaugeTransformation B₁ ≃
      {φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v) //
        GaugeTransformation.actConnection φ B₁ = B₁} where
  toFun g :=
    ⟨g.toFun, (GaugeTransformation.actConnection_eq_self_iff g.toFun B₁).mpr g.comm_transport⟩
  invFun s := ⟨s.1, (GaugeTransformation.actConnection_eq_self_iff s.1 B₁).mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Gauge invariance of face holonomy in abelian (`Circle`) gauge theory: conjugating `B₁` by any
vertex-wise automorphism family `φ` preserves `faceHolonomy`. -/
@[simp] theorem GaugeTransformation.faceHolonomy_actConnection {O : ComplexOrientation K}
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) :
    faceHolonomy (GaugeTransformation.actConnection φ B₁) P F = faceHolonomy B₁ P F := by
  ext x
  let C := GaugeTransformation.actConnection φ B₁
  have h12 : C.transport (P.edge12 F) x =
      φ (P.edge12 F).dst (B₁.transport (P.edge12 F) ((φ (P.baseVertex F)).symm x)) :=
    actConnection_transport_apply φ B₁ (P.edge12 F) x
  have h23a : C.transport (P.edge23 F) (C.transport (P.edge12 F) x) =
      φ (P.edge23 F).dst (B₁.transport (P.edge23 F)
        ((φ (P.edge23 F).src).symm (C.transport (P.edge12 F) x))) :=
    actConnection_transport_apply φ B₁ (P.edge23 F) (C.transport (P.edge12 F) x)
  have h23 : C.transport (P.edge23 F) (C.transport (P.edge12 F) x) =
      φ (P.edge23 F).dst (B₁.transport (P.edge23 F)
        (B₁.transport (P.edge12 F) ((φ (P.baseVertex F)).symm x))) :=
    h23a.trans (congrArg (fun u ↦ φ (P.edge23 F).dst (B₁.transport (P.edge23 F) u))
      ((congrArg (φ (P.edge12 F).dst).symm h12).trans
        ((φ (P.edge12 F).dst).symm_apply_apply _)))
  have h31a : C.transport (P.edge31 F) (C.transport (P.edge23 F) (C.transport (P.edge12 F) x)) =
      φ (P.baseVertex F) (B₁.transport (P.edge31 F)
        ((φ (P.edge31 F).src).symm (C.transport (P.edge23 F) (C.transport (P.edge12 F) x)))) :=
    actConnection_transport_apply φ B₁ (P.edge31 F) _
  have h31 : faceHolonomy C P F x =
      (φ (P.baseVertex F) * faceHolonomy B₁ P F * (φ (P.baseVertex F))⁻¹) x := by
    have hstep : faceHolonomy C P F x =
        φ (P.baseVertex F) (B₁.transport (P.edge31 F)
          (B₁.transport (P.edge23 F) (B₁.transport (P.edge12 F) ((φ (P.baseVertex F)).symm x)))) :=
      (faceHolonomy_apply C P F x).trans (h31a.trans
        (congrArg (fun u ↦ φ (P.baseVertex F) (B₁.transport (P.edge31 F) u))
          ((congrArg (φ (P.edge23 F).dst).symm h23).trans
            ((φ (P.edge23 F).dst).symm_apply_apply _))))
    rw [hstep, CircleTorsorEquiv.mul_apply, CircleTorsorEquiv.mul_apply,
      CircleTorsorEquiv.inv_apply, faceHolonomy_apply]
  rw [h31, mul_comm (φ (P.baseVertex F)), mul_assoc, mul_inv_cancel, mul_one]

/-- Gauge invariance of `Circle`-valued face holonomy under `actConnection`. -/
theorem GaugeTransformation.faceHolonomyCircle_actConnection {O : ComplexOrientation K}
    (φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v))
    (B₁ : CircleOneConnection B₀) (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) :
    faceHolonomyCircle (GaugeTransformation.actConnection φ B₁) P F =
      faceHolonomyCircle B₁ P F := by simp

end GaugeTransformationAPI

/-- **Appendix Definition A.1**: A based gauge transformation of `B₁` at basepoint vertex `v₀` is a
gauge transformation acting as the identity on the fiber over `v₀`. -/
@[ext] structure BasedGaugeTransformation {B₀ : CircleZeroBundle.{u, v} K}
    (B₁ : CircleOneConnection B₀) (v₀ : ι) : Type (max u v) extends
    GaugeTransformation B₁ where
  /-- The gauge transformation is the identity at the base vertex `v₀`. -/
  map_base : toFun v₀ = 1

section BasedGaugeTransformationAPI

variable {B₀ : CircleZeroBundle.{u, v} K} {B₁ : CircleOneConnection B₀} {v₀ : ι}

instance instCommGroupBasedGaugeTransformation :
    CommGroup (BasedGaugeTransformation B₁ v₀) where
  one := { toGaugeTransformation := 1, map_base := rfl }
  mul g₁ g₂ :=
    { toGaugeTransformation := g₁.toGaugeTransformation * g₂.toGaugeTransformation
      map_base := by simp [g₁.map_base, g₂.map_base] }
  inv g :=
    { toGaugeTransformation := g.toGaugeTransformation⁻¹
      map_base := by simp [g.map_base] }
  mul_assoc g₁ g₂ g₃ :=
    BasedGaugeTransformation.ext (funext fun v ↦ mul_assoc (g₁.toFun v) (g₂.toFun v) (g₃.toFun v))
  one_mul g := BasedGaugeTransformation.ext (funext fun v ↦ one_mul (g.toFun v))
  mul_one g := BasedGaugeTransformation.ext (funext fun v ↦ mul_one (g.toFun v))
  inv_mul_cancel g := BasedGaugeTransformation.ext (funext fun v ↦ inv_mul_cancel (g.toFun v))
  mul_comm g₁ g₂ :=
    BasedGaugeTransformation.ext (funext fun v ↦ mul_comm (g₁.toFun v) (g₂.toFun v))

/-- Evaluation of the identity based gauge transformation at any vertex. -/
@[simp] theorem BasedGaugeTransformation.one_toFun (v : ι) :
    (1 : BasedGaugeTransformation B₁ v₀).toFun v = 1 := by rfl

/-- Evaluation of the product of two based gauge transformations at any vertex. -/
@[simp] theorem BasedGaugeTransformation.mul_toFun (g₁ g₂ : BasedGaugeTransformation B₁ v₀)
    (v : ι) : (g₁ * g₂).toFun v = g₁.toFun v * g₂.toFun v := by rfl

/-- Evaluation of the inverse of a based gauge transformation at any vertex. -/
@[simp] theorem BasedGaugeTransformation.inv_toFun (g : BasedGaugeTransformation B₁ v₀) (v : ι) :
    g⁻¹.toFun v = (g.toFun v)⁻¹ := by rfl

/-- A based gauge transformation at `v₀` is trivial at every vertex `v` reachable from `v₀` by a
finite chain of directed edges in the 1-skeleton of `K`. -/
theorem basedGaugeTransformation_eq_one_of_reachable (g : BasedGaugeTransformation B₁ v₀) {v : ι}
    (hreach : Relation.ReflTransGen
      (fun u w ↦ Nonempty {e : DirEdge K // e.src = u ∧ e.dst = w}) v₀ v) :
    g.toFun v = 1 := by
  induction hreach with
  | refl => exact g.map_base
  | @tail u w _ hstep ih =>
    rcases hstep with ⟨⟨e, rfl, rfl⟩⟩
    ext y
    have hcomm := g.comm_transport e ((B₁.transport e).symm y)
    rw [ih, CircleTorsorEquiv.one_apply, CircleTorsorEquiv.apply_symm_apply] at hcomm
    rw [CircleTorsorEquiv.one_apply]
    exact hcomm.symm

/-- On a connected 1-skeleton, the group of based gauge transformations of any 1-connection is
trivial (a subsingleton), witnessing freeness of the based gauge action on connections. -/
theorem subsingleton_basedGaugeTransformation_of_connected
    (hconn : ∀ v : ι, Relation.ReflTransGen
      (fun u w ↦ Nonempty {e : DirEdge K // e.src = u ∧ e.dst = w}) v₀ v) :
    Subsingleton (BasedGaugeTransformation B₁ v₀) := by
  refine ⟨fun g₁ g₂ ↦ ?_⟩
  ext v x
  rw [basedGaugeTransformation_eq_one_of_reachable g₁ (hconn v),
    basedGaugeTransformation_eq_one_of_reachable g₂ (hconn v)]

/-- Freeness of the conjugation action of based vertex-wise gauge transformations on 1-connections
over a connected 1-skeleton: if `φ` fixes `B₁` and `φ v₀ = 1`, then `φ = 1`. -/
theorem actConnection_eq_self_imp_eq_one_of_connected
    {φ : ∀ v : ι, CircleTorsorEquiv (B₀.Fiber v) (B₀.Fiber v)}
    (hconn : ∀ v : ι, Relation.ReflTransGen
      (fun u w ↦ Nonempty {e : DirEdge K // e.src = u ∧ e.dst = w}) v₀ v)
    (hstab : GaugeTransformation.actConnection φ B₁ = B₁) (hbase : φ v₀ = 1) :
    ∀ v : ι, φ v = 1 := fun v ↦
  basedGaugeTransformation_eq_one_of_reachable
    ⟨⟨φ, (GaugeTransformation.actConnection_eq_self_iff φ B₁).mp hstab⟩, hbase⟩ (hconn v)

end BasedGaugeTransformationAPI

end GaugeTransformations

end

end Papers.arxiv_2504_20363
