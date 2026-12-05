module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.GraphComponents
public import PaperLib.Dynamics.SymbolicDynamics.RightClosing
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Hyperspace Dynamical Systems and Trimmed Subset Covers

This module formalizes §4.1 and the first half of §4.2 (through Corollary `\label{17-11-25}`) of
Klaus Thomsen, *On the future cover of a sofic shift* (`arXiv:2512.01368`), under standard Lean
axioms.

## Main declarations

* Hyperspace dynamical systems (`§4.1`): `phiSharp`, `fiberCompactsSet` (`X^π`),
  `FiberCompacts`, `fiberCompactsShift`, `piSharp`, `fiberEquiv`, and `lemma_25_06_25ax`.
* Trimmed subset graphs and conjugacies (`§4.2`): `RawSubsetVertex`, `RawSubsetEdge`,
  `rawSubsetGraph`, `subsetGraph` (`H''`), `subsetConjugacy` (`κ`), `lemma_23_06_25dyx`,
  `subsetLiftEquiv`, and `cor_17_11_25`.
-/

public section
noncomputable section
open Function Set Topology TopologicalSpace
open SymbolicDynamics.FullShift
universe u v w
namespace Papers.arxiv_2512_01368

/-! ### 1. Hyperspace dynamical systems (`§4.1`, Lemma `\label{25-06-25ax}`) -/

section HyperspaceDynamics
section BasicHyperspace
variable {X : Type*} [TopologicalSpace X]

/-- Homeomorphism `φ^#` on `NonemptyCompacts X` induced by `φ : X ≃ₜ X`. -/
def phiSharp (φ : X ≃ₜ X) : NonemptyCompacts X ≃ₜ NonemptyCompacts X :=
  NonemptyCompacts.mapHomeomorph φ

theorem phiSharp_def (φ : X ≃ₜ X) : phiSharp φ = NonemptyCompacts.mapHomeomorph φ := by rfl
@[simp, grind =] theorem coe_phiSharp_apply (φ : X ≃ₜ X) (K : NonemptyCompacts X) :
    (phiSharp φ K : Set X) = φ '' (K : Set X) := by rfl
@[simp, grind =] theorem phiSharp_symm (φ : X ≃ₜ X) :
    (phiSharp φ).symm = phiSharp φ.symm := by rfl

/-- The hyperspace subset `X^π ⊆ X^#` of nonempty compact subsets in a single `π`-fiber. -/
def fiberCompactsSet {Y : Type*} (π : X → Y) : Set (NonemptyCompacts X) :=
  {K | ∀ x ∈ K, ∀ y ∈ K, π x = π y}

theorem fiberCompactsSet_def {Y : Type*} (π : X → Y) :
    fiberCompactsSet π = {K : NonemptyCompacts X | ∀ x ∈ K, ∀ y ∈ K, π x = π y} := by rfl
@[simp, grind =] theorem mem_fiberCompactsSet_iff {Y : Type*} {π : X → Y}
    {K : NonemptyCompacts X} : K ∈ fiberCompactsSet π ↔ ∀ x ∈ K, ∀ y ∈ K, π x = π y := by rfl

/-- `X^π` is closed in `NonemptyCompacts X` when `π : X → Y` is continuous into Hausdorff `Y`. -/
theorem isClosed_fiberCompactsSet {Y : Type*} [TopologicalSpace Y] [T2Space Y] {π : X → Y}
    (hπ : Continuous π) : IsClosed (fiberCompactsSet π) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro K hK
  simp only [mem_compl_iff, mem_fiberCompactsSet_iff, not_forall] at hK
  obtain ⟨x, hx, y, hy, hne⟩ := hK; obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  refine ⟨NonemptyCompacts.vietorisLower (π ⁻¹' U) ∩ NonemptyCompacts.vietorisLower (π ⁻¹' V),
    fun K' ⟨⟨x', hx', hx'U⟩, ⟨y', hy', hy'V⟩⟩ hK' ↦
      Set.disjoint_left.mp hUV hx'U ((hK' x' hx' y' hy').symm ▸ hy'V),
    (NonemptyCompacts.isOpen_vietorisLower (hU.preimage hπ)).inter
      (NonemptyCompacts.isOpen_vietorisLower (hV.preimage hπ)), ⟨⟨x, hx, hxU⟩, ⟨y, hy, hyV⟩⟩⟩

/-- `phiSharp φ` maps `X^π` into itself when `π ∘ φ = φ' ∘ π`. -/
theorem mapsTo_phiSharp_fiberCompactsSet {Y : Type*} (φ : X ≃ₜ X) (φ' : Y → Y) {π : X → Y}
    (hcomm : ∀ x, π (φ x) = φ' (π x)) :
    MapsTo (phiSharp φ) (fiberCompactsSet π) (fiberCompactsSet π) := fun _ hK ↦ by
  rw [mem_fiberCompactsSet_iff] at hK ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [hcomm x, hcomm y, hK x hx y hy]

/-- `(phiSharp φ).symm` maps `X^π` into itself when `π ∘ φ = φ' ∘ π` and `φ' : Y ≃ₜ Y`. -/
theorem mapsTo_phiSharp_symm_fiberCompactsSet {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ X)
    (φ' : Y ≃ₜ Y) {π : X → Y} (hcomm : ∀ x, π (φ x) = φ' (π x)) :
    MapsTo (phiSharp φ).symm (fiberCompactsSet π) (fiberCompactsSet π) :=
  mapsTo_phiSharp_fiberCompactsSet φ.symm φ'.symm fun x ↦ φ'.injective <| by
    rw [φ'.apply_symm_apply, ← hcomm (φ.symm x), φ.apply_symm_apply]

/-- The subspace `X^π` of nonempty compact subsets contained in a single `π`-fiber. -/
abbrev FiberCompacts {Y : Type*} (π : X → Y) : Type _ :=
  {K : NonemptyCompacts X // K ∈ fiberCompactsSet π}

/-- `FiberCompacts π` is compact when `X` is compact, `Y` is Hausdorff, and `π` is continuous. -/
theorem compactSpace_fiberCompacts {Y : Type*} [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ : Continuous π) : CompactSpace (FiberCompacts π) :=
  have : CompactSpace (NonemptyCompacts X) := NonemptyCompacts.compactSpace_iff.mpr inferInstance
  isCompact_iff_compactSpace.mp (isClosed_fiberCompactsSet hπ).isCompact

/-- `FiberCompacts π` is Hausdorff whenever `X` is Hausdorff. -/
theorem t2Space_fiberCompacts {Y : Type*} [T2Space X] (π : X → Y) : T2Space (FiberCompacts π) :=
  have : T2Space (NonemptyCompacts X) := NonemptyCompacts.t2Space_iff.mpr inferInstance
  inferInstance

/-- On a metric space `X`, the metric distance on `FiberCompacts π` is the Hausdorff distance. -/
theorem fiberCompacts_dist_eq {X' Y : Type*} [MetricSpace X'] (π : X' → Y)
    (K L : FiberCompacts π) : dist K L = Metric.hausdorffDist (K.1 : Set X') L.1 :=
  NonemptyCompacts.dist_eq

/-- Induced homeomorphism `φ^# : X^π ≃ₜ X^π` when `π ∘ φ = φ' ∘ π`. -/
def fiberCompactsShift {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ X) (φ' : Y ≃ₜ Y) (π : X → Y)
    (hcomm : ∀ x, π (φ x) = φ' (π x)) : FiberCompacts π ≃ₜ FiberCompacts π where
  toFun K := ⟨phiSharp φ K.1, mapsTo_phiSharp_fiberCompactsSet φ φ' hcomm K.2⟩
  invFun K := ⟨(phiSharp φ).symm K.1, mapsTo_phiSharp_symm_fiberCompactsSet φ φ' hcomm K.2⟩
  left_inv K := Subtype.ext ((phiSharp φ).symm_apply_apply K.1)
  right_inv K := Subtype.ext ((phiSharp φ).apply_symm_apply K.1)
  continuous_toFun := ((phiSharp φ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((phiSharp φ).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem fiberCompactsShift_def {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ X) (φ' : Y ≃ₜ Y)
    (π : X → Y) (hcomm : ∀ x, π (φ x) = φ' (π x)) :
    (fiberCompactsShift φ φ' π hcomm : FiberCompacts π → FiberCompacts π) =
      fun K ↦ ⟨phiSharp φ K.1, mapsTo_phiSharp_fiberCompactsSet φ φ' hcomm K.2⟩ := by rfl
@[simp, grind =] theorem coe_fiberCompactsShift_apply {Y : Type*} [TopologicalSpace Y]
    (φ : X ≃ₜ X) (φ' : Y ≃ₜ Y) (π : X → Y) (hcomm : ∀ x, π (φ x) = φ' (π x))
    (K : FiberCompacts π) : (fiberCompactsShift φ φ' π hcomm K).1 = phiSharp φ K.1 := by rfl
@[simp, grind =] theorem coe_fiberCompactsShift_symm_apply {Y : Type*} [TopologicalSpace Y]
    (φ : X ≃ₜ X) (φ' : Y ≃ₜ Y) (π : X → Y) (hcomm : ∀ x, π (φ x) = φ' (π x))
    (K : FiberCompacts π) :
    ((fiberCompactsShift φ φ' π hcomm).symm K).1 = (phiSharp φ).symm K.1 := by rfl

/-- The induced factor map `π^# : X^π → Y` sending each fiber compact set to its common value. -/
def piSharp {Y : Type*} (π : X → Y) (K : FiberCompacts π) : Y := π K.1.nonempty.some
theorem piSharp_def {Y : Type*} (π : X → Y) (K : FiberCompacts π) :
    piSharp π K = π K.1.nonempty.some := by rfl
theorem piSharp_eq_of_mem {Y : Type*} {π : X → Y} {K : FiberCompacts π} {x : X}
    (hx : x ∈ (K.1 : Set X)) : piSharp π K = π x := K.2 _ K.1.nonempty.some_mem _ hx

/-- `piSharp π` is continuous whenever `π` is continuous. -/
theorem continuous_piSharp {Y : Type*} [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π) :
    Continuous (piSharp π) := by
  rw [continuous_def]; intro U hU
  have hpre : piSharp π ⁻¹' U = Subtype.val ⁻¹' NonemptyCompacts.vietorisUpper (π ⁻¹' U) := by
    ext K; simp only [mem_preimage, NonemptyCompacts.mem_vietorisUpper_iff]
    exact ⟨fun hK x hx ↦ show π x ∈ U from (piSharp_eq_of_mem hx) ▸ hK,
      fun h ↦ h K.1.nonempty.some_mem⟩
  exact hpre ▸ (NonemptyCompacts.isOpen_vietorisUpper (hU.preimage hπ)).preimage
    continuous_subtype_val

/-- `piSharp π` intertwines `fiberCompactsShift` with `φ'`. -/
theorem piSharp_fiberCompactsShift {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ X) (φ' : Y ≃ₜ Y)
    (π : X → Y) (hcomm : ∀ x, π (φ x) = φ' (π x)) (K : FiberCompacts π) :
    piSharp π (fiberCompactsShift φ φ' π hcomm K) = φ' (piSharp π K) := by
  have hx := K.1.nonempty.some_mem
  rw [piSharp_eq_of_mem (show φ K.1.nonempty.some ∈ ((fiberCompactsShift φ φ' π hcomm K).1 : Set X)
    from ⟨_, hx, rfl⟩), hcomm, piSharp_eq_of_mem hx]

/-- `piSharp π` is surjective whenever `π` is surjective. -/
theorem surjective_piSharp {Y : Type*} {π : X → Y} (hπ : Function.Surjective π) :
    Function.Surjective (piSharp π) := fun y ↦ by
  obtain ⟨x, rfl⟩ := hπ y
  refine ⟨⟨({x} : NonemptyCompacts X), fun _ ha _ hb ↦ ?_⟩,
    piSharp_eq_of_mem (by rw [NonemptyCompacts.coe_singleton]; exact mem_singleton x)⟩
  rw [← SetLike.mem_coe, NonemptyCompacts.coe_singleton, mem_singleton_iff] at ha hb; rw [ha, hb]
end BasicHyperspace

/-- Induced homeomorphism `X^π ≃ₜ (X')^{π'}` from `ψ' : X ≃ₜ X'` and `ψ : Y ≃ₜ Z` with
`ψ ∘ π = π' ∘ ψ'`. -/
def fiberEquiv {X X' Y Z : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [TopologicalSpace Z] (π : X → Y) (π' : X' → Z) (ψ' : X ≃ₜ X') (ψ : Y ≃ₜ Z)
    (hdiag : ∀ x, ψ (π x) = π' (ψ' x)) : FiberCompacts π ≃ₜ FiberCompacts π' where
  toFun K := ⟨NonemptyCompacts.mapHomeomorph ψ' K.1, by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [← hdiag x, ← hdiag y, K.2 x hx y hy]⟩
  invFun K' := ⟨(NonemptyCompacts.mapHomeomorph ψ').symm K'.1, by
    rintro _ ⟨x', hx', rfl⟩ _ ⟨y', hy', rfl⟩; apply ψ.injective
    rw [hdiag (ψ'.symm x'), hdiag (ψ'.symm y'), ψ'.apply_symm_apply, ψ'.apply_symm_apply]
    exact K'.2 x' hx' y' hy'⟩
  left_inv K := Subtype.ext ((NonemptyCompacts.mapHomeomorph ψ').symm_apply_apply K.1)
  right_inv K' := Subtype.ext ((NonemptyCompacts.mapHomeomorph ψ').apply_symm_apply K'.1)
  continuous_toFun :=
    ((NonemptyCompacts.mapHomeomorph ψ').continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((NonemptyCompacts.mapHomeomorph ψ').symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem fiberEquiv_def {X X' Y Z : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Z] (π : X → Y) (π' : X' → Z) (ψ' : X ≃ₜ X')
    (ψ : Y ≃ₜ Z) (hdiag : ∀ x, ψ (π x) = π' (ψ' x)) (K : FiberCompacts π) :
    (fiberEquiv π π' ψ' ψ hdiag K).1 = NonemptyCompacts.mapHomeomorph ψ' K.1 := by rfl
@[simp, grind =] theorem coe_fiberEquiv_apply {X X' Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z] (π : X → Y) (π' : X' → Z)
    (ψ' : X ≃ₜ X') (ψ : Y ≃ₜ Z) (hdiag : ∀ x, ψ (π x) = π' (ψ' x)) (K : FiberCompacts π) :
    (fiberEquiv π π' ψ' ψ hdiag K).1 = NonemptyCompacts.mapHomeomorph ψ' K.1 := by rfl
@[simp, grind =] theorem coe_fiberEquiv_symm_apply {X X' Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z] (π : X → Y) (π' : X' → Z)
    (ψ' : X ≃ₜ X') (ψ : Y ≃ₜ Z) (hdiag : ∀ x, ψ (π x) = π' (ψ' x)) (K' : FiberCompacts π') :
    ((fiberEquiv π π' ψ' ψ hdiag).symm K').1 =
      (NonemptyCompacts.mapHomeomorph ψ').symm K'.1 := by rfl

/-- **Lemma 4.1** of Thomsen: `fiberEquiv` conjugates the induced
hyperspace shifts and intertwines `ψ ∘ π^# = π'^# ∘ ψ'^#`. -/
theorem lemma_25_06_25ax {X X' Y Z : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Z] (φ : X ≃ₜ X) (φ' : X' ≃ₜ X') (μ : Y ≃ₜ Y)
    (μ' : Z ≃ₜ Z) (π : X → Y) (π' : X' → Z) (ψ' : X ≃ₜ X') (ψ : Y ≃ₜ Z)
    (hπ_comm : ∀ x, π (φ x) = μ (π x)) (hπ'_comm : ∀ x', π' (φ' x') = μ' (π' x'))
    (hψ' : ∀ x, ψ' (φ x) = φ' (ψ' x)) (hdiag : ∀ x, ψ (π x) = π' (ψ' x)) :
    (∀ K : FiberCompacts π,
      fiberEquiv π π' ψ' ψ hdiag (fiberCompactsShift φ μ π hπ_comm K) =
        fiberCompactsShift φ' μ' π' hπ'_comm (fiberEquiv π π' ψ' ψ hdiag K)) ∧
      (∀ K : FiberCompacts π,
        ψ (piSharp π K) = piSharp π' (fiberEquiv π π' ψ' ψ hdiag K)) := by
  refine ⟨fun K ↦ Subtype.ext <| NonemptyCompacts.ext ?_, fun K ↦ ?_⟩
  · change ψ' '' (φ '' (K.1 : Set X)) = φ' '' (ψ' '' (K.1 : Set X))
    ext x'; simp only [mem_image, exists_exists_and_eq_and]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [hψ' x]
  · have hx := K.1.nonempty.some_mem
    rw [piSharp_eq_of_mem hx, piSharp_eq_of_mem (show ψ' K.1.nonempty.some ∈
      ((fiberEquiv π π' ψ' ψ hdiag K).1 : Set X') from ⟨_, hx, rfl⟩), hdiag]
end HyperspaceDynamics

/-! ### 2. Subset graphs and conjugacy `κ` (`§4.2`, Lem. `\label{23-06-25dyx}`,
Cor. `\label{17-11-25}`) -/

section SubsetGraphDef
/-- Vertex type of the untrimmed subset graph: nonempty subsets of `V`. -/
abbrev RawSubsetVertex (V : Type u) : Type u := {F : Set V // F.Nonempty}

/-- Directed edge of `rawSubsetGraph H`: source subset `F ⊆ {H.src e | H.label e = a}` and `a`. -/
@[ext] structure RawSubsetEdge {V : Type u} {E : Type v} {A : Type w}
    (H : LabeledGraph V E A) : Type (max u w) where
  /-- Source nonempty subset of `V`. -/
  src : RawSubsetVertex V
  /-- Edge label in `A`. -/
  label : A
  /-- Every vertex in `src` admits an outgoing `label`-edge in `H`. -/
  hasOut : src.1 ⊆ {v : V | ∃ e : E, H.src e = v ∧ H.label e = label}

instance instTopologicalSpaceRawSubsetEdge {V : Type u} {E : Type v} {A : Type w}
    (H : LabeledGraph V E A) : TopologicalSpace (RawSubsetEdge H) := ⊥
instance instDiscreteTopologyRawSubsetEdge {V : Type u} {E : Type v} {A : Type w}
    (H : LabeledGraph V E A) : DiscreteTopology (RawSubsetEdge H) := ⟨rfl⟩
instance instFiniteRawSubsetEdge {V : Type u} {E : Type v} {A : Type w} [Finite V] [Finite E]
    (H : LabeledGraph V E A) : Finite (RawSubsetEdge H) :=
  Finite.of_injective (fun e : RawSubsetEdge H ↦ (e.src, (⟨e.label,
      let ⟨_, hv⟩ := e.src.2; let ⟨h, _, hl⟩ := e.hasOut hv; ⟨h, hl⟩⟩ : Set.range H.label)))
    fun _ _ h ↦ let ⟨hs, hl⟩ := Prod.mk.inj h; RawSubsetEdge.ext hs (congrArg Subtype.val hl)

section GraphProps
variable {V : Type u} {E : Type v} {A : Type w} (H : LabeledGraph V E A)

/-- The untrimmed subset graph of a labeled graph `(H, L_H)`. -/
def rawSubsetGraph : LabeledGraph (RawSubsetVertex V) (RawSubsetEdge H) A where
  src e := e.src
  tgt e := ⟨{w : V | ∃ h : E, H.src h ∈ e.src.1 ∧ H.label h = e.label ∧ H.tgt h = w},
    let ⟨_v, hv⟩ := e.src.2; let ⟨h, hs, hl⟩ := e.hasOut hv; ⟨H.tgt h, h, hs ▸ hv, hl, rfl⟩⟩
  label e := e.label

theorem rawSubsetGraph_def : rawSubsetGraph H =
    ⟨fun e ↦ e.src, fun e ↦ ⟨{w : V | ∃ h : E, H.src h ∈ e.src.1 ∧ H.label h = e.label ∧
      H.tgt h = w}, let ⟨_v, hv⟩ := e.src.2; let ⟨h, hs, hl⟩ := e.hasOut hv
      ⟨H.tgt h, h, hs ▸ hv, hl, rfl⟩⟩, fun e ↦ e.label⟩ := by rfl
@[simp, grind =] theorem rawSubsetGraph_src (e : RawSubsetEdge H) :
    (rawSubsetGraph H).src e = e.src := by rfl
@[simp, grind =] theorem coe_rawSubsetGraph_tgt (e : RawSubsetEdge H) :
    ((rawSubsetGraph H).tgt e).1 =
      {w : V | ∃ h : E, H.src h ∈ e.src.1 ∧ H.label h = e.label ∧ H.tgt h = w} := by rfl
@[simp, grind =] theorem rawSubsetGraph_label (e : RawSubsetEdge H) :
    (rawSubsetGraph H).label e = e.label := by rfl

/-- `rawSubsetGraph H` is always right-resolving. -/
theorem rawSubsetGraph_isRightResolving : (rawSubsetGraph H).IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr fun _ _ hs hl ↦ RawSubsetEdge.ext hs hl

/-- The trimmed subset graph `(H'', L_{H''})` of `(H, L_H)`. -/
def subsetGraph : LabeledGraph
    {v : RawSubsetVertex V //
      ∃ x ∈ (rawSubsetGraph H).edgeShift, (rawSubsetGraph H).src (x 0) = v}
    {e : RawSubsetEdge H // ∃ x ∈ (rawSubsetGraph H).edgeShift, x 0 = e} A :=
  (rawSubsetGraph H).trim

theorem subsetGraph_def : subsetGraph H = (rawSubsetGraph H).trim := by rfl
@[simp, grind =] theorem coe_subsetGraph_src (e) : ((subsetGraph H).src e).1 = e.1.src := by
  rw [subsetGraph_def, LabeledGraph.coe_trim_src, rawSubsetGraph_src]
@[simp, grind =] theorem coe_subsetGraph_tgt (e) : ((subsetGraph H).tgt e).1.1 =
    {w : V | ∃ h : E, H.src h ∈ e.1.src.1 ∧ H.label h = e.1.label ∧ H.tgt h = w} := by
  rw [subsetGraph_def, LabeledGraph.coe_trim_tgt, coe_rawSubsetGraph_tgt]
@[simp, grind =] theorem subsetGraph_label (e) : (subsetGraph H).label e = e.1.label := by
  rw [subsetGraph_def, LabeledGraph.trim_label, rawSubsetGraph_label]

/-- `subsetGraph H` is always essential. -/
theorem subsetGraph_isEssential : (subsetGraph H).IsEssential := (rawSubsetGraph H).trim_isEssential

/-- `subsetGraph H` is always right-resolving. -/
theorem subsetGraph_isRightResolving : (subsetGraph H).IsRightResolving :=
  (rawSubsetGraph_isRightResolving H).trim
end GraphProps
end SubsetGraphDef

section SubsetConjugacy
private def outEdge {V E A : Type*} {H : LabeledGraph V E A} (e : RawSubsetEdge H) {v : V}
    (hv : v ∈ e.src.1) : E := Classical.choose (e.hasOut hv)
private lemma outEdge_src {V E A : Type*} {H : LabeledGraph V E A} (e : RawSubsetEdge H) {v : V}
    (hv : v ∈ e.src.1) : H.src (outEdge e hv) = v := (Classical.choose_spec (e.hasOut hv)).1
private lemma outEdge_label {V E A : Type*} {H : LabeledGraph V E A} (e : RawSubsetEdge H) {v : V}
    (hv : v ∈ e.src.1) : H.label (outEdge e hv) = e.label :=
  (Classical.choose_spec (e.hasOut hv)).2
private lemma outEdge_eq_of {V E A : Type*} {H : LabeledGraph V E A} (hH : H.IsRightResolving)
    (e : RawSubsetEdge H) {v : V} (hv : v ∈ e.src.1) {h : E}
    (hs : H.src h = v) (hl : H.label h = e.label) : h = outEdge e hv :=
  LabeledGraph.isRightResolving_iff.mp hH h (outEdge e hv)
    (hs.trans (outEdge_src e hv).symm) (hl.trans (outEdge_label e hv).symm)

private lemma outEdge_tgt_mem_next {V E A : Type*} {H : LabeledGraph V E A}
    {x : (rawSubsetGraph H).edgeShift} (i : ℤ) {v : V} (hv : v ∈ (x.1 i).src.1) :
    H.tgt (outEdge (x.1 i) hv) ∈ (x.1 (i + 1)).src.1 := by
  have hs := congrArg Subtype.val (LabeledGraph.mem_edgeShift_iff.mp x.2 i)
  rw [coe_rawSubsetGraph_tgt, rawSubsetGraph_src] at hs; rw [← hs]
  exact ⟨outEdge (x.1 i) hv, (outEdge_src _ _).symm ▸ hv, outEdge_label _ _, rfl⟩

/-- Forward vertex transition map along edge `i` of a subset-graph ray. -/
def subsetStepFn {V E A : Type*} {H : LabeledGraph V E A} (x : (rawSubsetGraph H).edgeShift)
    (i : ℤ) (v : (x.1 i).src.1) : (x.1 (i + 1)).src.1 :=
  ⟨H.tgt (outEdge (x.1 i) v.2), outEdge_tgt_mem_next i v.2⟩

theorem subsetStepFn_def {V E A : Type*} {H : LabeledGraph V E A}
    (x : (rawSubsetGraph H).edgeShift) (i : ℤ) (v : (x.1 i).src.1) :
    (subsetStepFn x i v).1 = H.tgt (Classical.choose ((x.1 i).hasOut v.2)) := by rfl

theorem subsetStepFn_surjective {V E A : Type*} {H : LabeledGraph V E A} (hH : H.IsRightResolving)
    (x : (rawSubsetGraph H).edgeShift) (i : ℤ) : Surjective (subsetStepFn x i) := by
  rintro ⟨w, hw⟩
  have hs := congrArg Subtype.val (LabeledGraph.mem_edgeShift_iff.mp x.2 i)
  rw [coe_rawSubsetGraph_tgt, rawSubsetGraph_src] at hs; rw [← hs] at hw
  obtain ⟨h, hh_src, hh_lbl, rfl⟩ := hw
  exact ⟨⟨H.src h, hh_src⟩,
    Subtype.ext <| congrArg H.tgt (outEdge_eq_of hH (x.1 i) hh_src rfl hh_lbl).symm⟩

section RawKappaMap
variable {V E A : Type*} [Finite E] [TopologicalSpace E] [DiscreteTopology E]
  [TopologicalSpace A] [T2Space A]

private def rawKappa {H : LabeledGraph V E A} (hH : H.IsRightResolving)
    (K : FiberCompacts H.labelMap) : (rawSubsetGraph H).edgeShift :=
  have hklbl : ∀ {k} (_ : k ∈ (K.1 : Set H.edgeShift)) (i : ℤ),
      H.label (k.1 i) = (piSharp H.labelMap K).1 i := fun hk i ↦ by
    have h := congrFun (congrArg Subtype.val (piSharp_eq_of_mem hk).symm) i
    rwa [LabeledGraph.coe_labelMap_apply] at h
  ⟨fun i ↦ ⟨⟨{v : V | ∃ k ∈ (K.1 : Set H.edgeShift), H.src (k.1 i) = v},
      ⟨_, _, K.1.nonempty.some_mem, rfl⟩⟩, (piSharp H.labelMap K).1 i,
      fun _ ⟨k, hk, hkv⟩ ↦ ⟨k.1 i, hkv, hklbl hk i⟩⟩,
    LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ Subtype.ext <| by
      ext w; simp only [coe_rawSubsetGraph_tgt, rawSubsetGraph_src, Set.mem_ofPred_eq]
      refine ⟨?_, fun ⟨k, hk, hw⟩ ↦
        ⟨k.1 i, ⟨k, hk, rfl⟩, hklbl hk i, hw ▸ LabeledGraph.mem_edgeShift_iff.mp k.2 i⟩⟩
      rintro ⟨h, ⟨k, hk, hs⟩, hl, rfl⟩
      exact ⟨k, hk, (LabeledGraph.isRightResolving_iff.mp hH h (k.1 i) hs.symm
        (hl.trans (hklbl hk i).symm)) ▸ (LabeledGraph.mem_edgeShift_iff.mp k.2 i).symm⟩⟩

private lemma continuous_rawKappa {H : LabeledGraph V E A} (hH : H.IsRightResolving) :
    Continuous (rawKappa hH) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ continuous_discrete_rng.mpr fun e ↦ isOpen_iff_mem_nhds.mpr
    fun K₀ hK₀ ↦ ?_
  let ev : H.edgeShift → E := fun k ↦ k.1 i
  have hev : Continuous ev := (continuous_apply i).comp continuous_subtype_val
  let S₀ := NonemptyCompacts.map ev hev K₀.1
  have _ : Finite (S₀ : Set E) := S₀.isCompact.finite_of_discrete.to_subtype
  have hS₀_open : IsOpen ({S₀} : Set (NonemptyCompacts E)) := by
    rw [show ({S₀} : Set (NonemptyCompacts E)) = NonemptyCompacts.vietorisUpper (S₀ : Set E) ∩
        ⋂ x : (S₀ : Set E), NonemptyCompacts.vietorisLower ({x.1} : Set E) by
      ext T; simp only [mem_singleton_iff, mem_inter_iff, NonemptyCompacts.mem_vietorisUpper_iff,
        mem_iInter, NonemptyCompacts.mem_vietorisLower_iff, inter_singleton_nonempty]
      exact ⟨by rintro rfl; exact ⟨Subset.rfl, fun x ↦ x.2⟩,
        fun ⟨hs, hm⟩ ↦ NonemptyCompacts.ext (Subset.antisymm hs fun x hx ↦ hm ⟨x, hx⟩)⟩]
    exact (NonemptyCompacts.isOpen_vietorisUpper (isOpen_discrete _)).inter
      (isOpen_iInter_of_finite fun _ ↦ NonemptyCompacts.isOpen_vietorisLower (isOpen_discrete _))
  refine mem_nhds_iff.mpr ⟨(fun K : FiberCompacts H.labelMap ↦
      NonemptyCompacts.map ev hev K.1) ⁻¹' {S₀}, fun K hKU ↦ ?_,
    hS₀_open.preimage (hev.nonemptyCompacts_map.comp continuous_subtype_val), rfl⟩
  have hS : ev '' (K.1 : Set H.edgeShift) = ev '' (K₀.1 : Set H.edgeShift) :=
    congrArg SetLike.coe hKU
  refine mem_preimage.mpr
    (mem_singleton_iff.mpr ((RawSubsetEdge.ext (Subtype.ext ?_) ?_).trans hK₀))
  · ext v; exact ⟨fun ⟨k, hk, hv⟩ ↦ let ⟨k₀, hk₀, h⟩ := show ev k ∈ ev '' _ from hS ▸ ⟨k, hk, rfl⟩
        ⟨k₀, hk₀, congrArg H.src h ▸ hv⟩,
      fun ⟨k₀, hk₀, hv⟩ ↦ let ⟨k, hk, h⟩ := show ev k₀ ∈ ev '' _ from hS.symm ▸ ⟨k₀, hk₀, rfl⟩
        ⟨k, hk, congrArg H.src h ▸ hv⟩⟩
  · obtain ⟨k₀, hk₀⟩ := K₀.1.nonempty
    obtain ⟨k, hk, h⟩ := show ev k₀ ∈ ev '' (K.1 : Set H.edgeShift) from hS.symm ▸ ⟨k₀, hk₀, rfl⟩
    have h1 := congrFun (congrArg Subtype.val (piSharp_eq_of_mem hk)) i
    have h2 := congrFun (congrArg Subtype.val (piSharp_eq_of_mem hk₀)) i
    rw [LabeledGraph.coe_labelMap_apply] at h1 h2
    exact h1.trans ((congrArg H.label h).trans h2.symm)

private lemma rawKappa_injective [Finite V] {H : LabeledGraph V E A} (hH : H.IsRightResolving) :
    Injective (rawKappa hH) := fun K₁ K₂ heq ↦ by
  have hsub : ∀ {A₁ B₁ : FiberCompacts H.labelMap}, rawKappa hH A₁ = rawKappa hH B₁ →
      (A₁.1 : Set H.edgeShift) ⊆ (B₁.1 : Set H.edgeShift) := fun {A₁ B₁} hAB k hk ↦ by
    let y := piSharp H.labelMap B₁
    have hk_lbl : H.labelMap k = y := (piSharp_eq_of_mem hk).symm.trans <| Subtype.ext <|
      funext fun i ↦ congrArg (fun x ↦ (x.1 i).label) hAB
    choose f hfB hfsrc using fun n : ℕ ↦ show ∃ k' ∈ (B₁.1 : Set H.edgeShift),
        H.src (k'.1 (-(n : ℤ))) = H.src (k.1 (-(n : ℤ))) from by
      have hmem : H.src (k.1 (-(n : ℤ))) ∈ ((rawKappa hH A₁).1 (-(n : ℤ))).src.1 := ⟨k, hk, rfl⟩
      rwa [congrArg (fun x ↦ (x.1 (-(n : ℤ))).src.1) hAB] at hmem
    have _ : Finite (B₁.1 : Set H.edgeShift) :=
      ((hH.finite_preimage_labelMap y).subset fun k' hk' ↦ (piSharp_eq_of_mem hk').symm).to_subtype
    obtain ⟨⟨k', hk'B⟩, hinf⟩ :=
      Finite.exists_infinite_fiber fun n : ℕ ↦ (⟨f n, hfB n⟩ : (B₁.1 : Set H.edgeShift))
    have hlbl_eq (j : ℤ) : H.label (k.1 j) = H.label (k'.1 j) := by
      simpa [LabeledGraph.coe_labelMap_apply] using congrFun
        (congrArg Subtype.val (hk_lbl.trans (piSharp_eq_of_mem hk'B))) j
    have hk_eq : k = k' := Subtype.ext <| funext fun j ↦ by
      obtain ⟨n, hn_mem, _⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.mp hinf) j.natAbs
      have hfn : f n = k' := congrArg Subtype.val (mem_singleton_iff.mp (mem_preimage.mp hn_mem))
      have hrec (d : ℕ) : H.src (k.1 (-(n : ℤ) + d)) = H.src (k'.1 (-(n : ℤ) + d)) := by
        induction d with
        | zero => simpa [hfn] using (hfsrc n).symm
        | succ m ih =>
          have he := LabeledGraph.isRightResolving_iff.mp hH _ _ ih (hlbl_eq _)
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← LabeledGraph.mem_edgeShift_iff.mp k.2,
            ← LabeledGraph.mem_edgeShift_iff.mp k'.2, he]
      have hs := hrec (j - -(n : ℤ)).toNat
      rw [show -(n : ℤ) + ((j - -(n : ℤ)).toNat : ℤ) = j by omega] at hs
      exact LabeledGraph.isRightResolving_iff.mp hH _ _ hs (hlbl_eq j)
    exact hk_eq ▸ hk'B
  exact Subtype.ext (NonemptyCompacts.ext (Subset.antisymm (hsub heq) (hsub heq.symm)))
end RawKappaMap

private def fwdStep {V E A : Type*} {H : LabeledGraph V E A} (x : (rawSubsetGraph H).edgeShift)
    (i : ℤ) (w : V) : V := by
  classical exact if h : w ∈ (x.1 i).src.1 then H.tgt (outEdge (x.1 i) h) else w

private def bwdStepV {V E A : Type*} {H : LabeledGraph V E A} (hH : H.IsRightResolving)
    (x : (rawSubsetGraph H).edgeShift) (j : ℤ) (w : V) : V := by
  classical exact if hw : w ∈ (x.1 (j + 1)).src.1 then
    (Classical.choose (subsetStepFn_surjective hH x j ⟨w, hw⟩)).1 else w

private lemma bwdStepV_spec {V E A : Type*} {H : LabeledGraph V E A} (hH : H.IsRightResolving)
    (x : (rawSubsetGraph H).edgeShift) (j : ℤ) {w : V} (hw : w ∈ (x.1 (j + 1)).src.1) :
    ∃ hmem : bwdStepV hH x j w ∈ (x.1 j).src.1, H.tgt (outEdge (x.1 j) hmem) = w := by
  classical
  have h1 : bwdStepV hH x j w =
      (Classical.choose (subsetStepFn_surjective hH x j ⟨w, hw⟩)).1 := by
    simp [bwdStepV, hw]
  let u := Classical.choose (subsetStepFn_surjective hH x j ⟨w, hw⟩)
  refine ⟨h1 ▸ u.2, (congrArg H.tgt (outEdge_eq_of hH (x.1 j) u.2
    (h := outEdge (x.1 j) (h1 ▸ u.2)) ((outEdge_src _ _).trans h1)
    (outEdge_label _ _))).trans (congrArg Subtype.val
      (Classical.choose_spec (subsetStepFn_surjective hH x j ⟨w, hw⟩)))⟩

private lemma exists_ray_through {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {H : LabeledGraph V E A} (hH : H.IsRightResolving) (x : (rawSubsetGraph H).edgeShift)
    (i₀ : ℤ) {w₀ : V} (hw₀ : w₀ ∈ (x.1 i₀).src.1) :
    ∃ k : H.edgeShift, H.src (k.1 i₀) = w₀ ∧
      (∀ i : ℤ, H.src (k.1 i) ∈ (x.1 i).src.1) ∧ (∀ i : ℤ, H.label (k.1 i) = (x.1 i).label) := by
  classical
  let fwd : ℕ → V := Nat.rec w₀ fun m u ↦ fwdStep x (i₀ + m) u
  let bwd : ℕ → V := Nat.rec w₀ fun m u ↦ bwdStepV hH x (i₀ - (m + 1 : ℕ)) u
  have hfwd (n : ℕ) : fwd n ∈ (x.1 (i₀ + n)).src.1 := by
    induction n with
    | zero => simpa [fwd] using hw₀
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      change fwdStep x (i₀ + m) (fwd m) ∈ _; simp only [fwdStep, ih, ↓reduceDIte]
      exact outEdge_tgt_mem_next _ ih
  have hbwd (n : ℕ) : bwd n ∈ (x.1 (i₀ - n)).src.1 := by
    induction n with
    | zero => simpa [bwd] using hw₀
    | succ m ih =>
      have hm : bwd m ∈ (x.1 (i₀ - (m + 1 : ℕ) + 1)).src.1 := by
        rwa [show i₀ - (m + 1 : ℕ) + 1 = i₀ - m by omega]
      exact (bwdStepV_spec hH x (i₀ - (m + 1 : ℕ)) hm).1
  let v : ℤ → V := fun i ↦ if i₀ ≤ i then fwd (i - i₀).toNat else bwd (i₀ - i).toNat
  have hv_mem (i : ℤ) : v i ∈ (x.1 i).src.1 := by
    dsimp only [v]; split_ifs with hi
    · have h := hfwd (i - i₀).toNat; rwa [show i₀ + (i - i₀).toNat = i by omega] at h
    · have h := hbwd (i₀ - i).toNat; rwa [show i₀ - (i₀ - i).toNat = i by omega] at h
  refine ⟨⟨fun i ↦ outEdge (x.1 i) (hv_mem i), LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ ?_⟩,
    (outEdge_src _ (hv_mem i₀)).trans (by simp [v, fwd]),
    fun i ↦ by rw [outEdge_src]; exact hv_mem i, fun i ↦ outEdge_label _ (hv_mem i)⟩
  rw [outEdge_src]; by_cases hi : i₀ ≤ i
  · have hv1 : v (i + 1) = fwdStep x i (v i) := by
      simp only [v, hi, ↓reduceIte, show i₀ ≤ i + 1 by omega,
        show (i + 1 - i₀).toNat = (i - i₀).toNat + 1 by omega]
      change fwdStep x (i₀ + (i - i₀).toNat) (fwd (i - i₀).toNat) = _
      rw [show i₀ + (i - i₀).toNat = i by omega]
    rw [hv1]; simp only [fwdStep, hv_mem i, ↓reduceDIte]
  · let n := (i₀ - (i + 1)).toNat
    have hb : bwd n ∈ (x.1 (i + 1)).src.1 := by
      have h := hbwd n; rwa [show i₀ - n = i + 1 by dsimp [n]; omega] at h
    obtain ⟨hmem, htgt⟩ := bwdStepV_spec hH x i hb
    have hvi : v i = bwdStepV hH x i (bwd n) := by
      simp only [v, hi, ↓reduceIte, show (i₀ - i).toNat = n + 1 by omega]
      change bwdStepV hH x (i₀ - (n + 1 : ℕ)) (bwd n) = _
      rw [show i₀ - (n + 1 : ℕ) = i by dsimp [n]; omega]
    have hvi1 : v (i + 1) = bwd n := by
      by_cases hi1 : i + 1 = i₀
      · have hn0 : n = 0 := by dsimp [n]; omega
        simp [v, hi1, hn0, bwd, fwd]
      · simp [v, show ¬ i₀ ≤ i + 1 by omega, n]
    rw [outEdge_eq_of hH (x.1 i) hmem ((outEdge_src (x.1 i) (hv_mem i)).trans hvi)
      (outEdge_label _ _), htgt, hvi1]

variable {V E A : Type*} [Finite V] [Finite E] [TopologicalSpace E] [DiscreteTopology E]
  [TopologicalSpace A] [T2Space A]

private lemma rawKappa_surjective {H : LabeledGraph V E A} (hH : H.IsRightResolving) :
    Surjective (rawKappa hH) := fun x ↦ by
  let S : Set H.edgeShift :=
    {k | (∀ i : ℤ, H.src (k.1 i) ∈ (x.1 i).src.1) ∧ (∀ i : ℤ, H.label (k.1 i) = (x.1 i).label)}
  obtain ⟨w₀, hw₀⟩ := (x.1 0).src.2; obtain ⟨k₀, _, hk₀⟩ := exists_ray_through hH x 0 hw₀
  have hS_fin : S.Finite := (hH.finite_preimage_labelMap (H.labelMap k₀)).subset fun k hk ↦
    Subtype.ext <| funext fun i ↦ by
      rw [LabeledGraph.coe_labelMap_apply, LabeledGraph.coe_labelMap_apply, hk.2 i, (hk₀.2 i).symm]
  let K : FiberCompacts H.labelMap :=
    ⟨⟨⟨S, hS_fin.isCompact⟩, ⟨k₀, hk₀⟩⟩, fun _ hk₁ _ hk₂ ↦ Subtype.ext <| funext fun i ↦ by
      rw [LabeledGraph.coe_labelMap_apply, LabeledGraph.coe_labelMap_apply, hk₁.2 i, hk₂.2 i]⟩
  refine ⟨K, Subtype.ext <| funext fun i ↦ RawSubsetEdge.ext (Subtype.ext ?_) ?_⟩
  · ext w; exact ⟨fun ⟨k, hk, hkw⟩ ↦ hkw ▸ hk.1 i,
      fun hw ↦ let ⟨k, hkw, hk⟩ := exists_ray_through hH x i hw; ⟨k, hk, hkw⟩⟩
  · change (piSharp H.labelMap K).1 i = (x.1 i).label
    rw [congrFun (congrArg Subtype.val (piSharp_eq_of_mem (show k₀ ∈ S from hk₀))) i,
      LabeledGraph.coe_labelMap_apply, hk₀.2 i]

private def rawKappaHomeo {H : LabeledGraph V E A} (hH : H.IsRightResolving) :
    FiberCompacts H.labelMap ≃ₜ (rawSubsetGraph H).edgeShift :=
  have : CompactSpace (FiberCompacts H.labelMap) :=
    compactSpace_fiberCompacts H.isFactorMap_labelMap.1.1
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (rawKappa hH) ⟨rawKappa_injective hH, rawKappa_surjective hH⟩)
    (continuous_rawKappa hH)

/-- The shift homeomorphism `restrictShift k` on a subshift `X`. -/
def shiftHomeomorph {B : Type*} [TopologicalSpace B] (X : Subshift B ℤ) (k : ℤ) : X ≃ₜ X where
  toFun := X.restrictShift k; invFun := X.restrictShift (-k)
  left_inv x := by rw [← X.restrictShift_add]; simp
  right_inv x := by rw [← X.restrictShift_add]; simp
  continuous_toFun := X.continuous_restrictShift k
  continuous_invFun := X.continuous_restrictShift (-k)

theorem shiftHomeomorph_def {B : Type*} [TopologicalSpace B] (X : Subshift B ℤ) (k : ℤ) :
    (shiftHomeomorph X k : X → X) = X.restrictShift k := by rfl
@[simp, grind =] theorem shiftHomeomorph_apply {B : Type*} [TopologicalSpace B]
    (X : Subshift B ℤ) (k : ℤ) (x : X) : shiftHomeomorph X k x = X.restrictShift k x := by rfl
@[simp, grind =] theorem shiftHomeomorph_symm_apply {B : Type*} [TopologicalSpace B]
    (X : Subshift B ℤ) (k : ℤ) (x : X) :
    (shiftHomeomorph X k).symm x = X.restrictShift (-k) x := by rfl

/-- `H.labelMap` intertwines `shiftHomeomorph` on `H.edgeShift` and `H.presentedShift`. -/
theorem labelMap_shiftHomeomorph {V' E' A' : Type*} [Finite E'] [TopologicalSpace E']
    [DiscreteTopology E'] [TopologicalSpace A'] [T2Space A'] (H : LabeledGraph V' E' A') (k : ℤ)
    (x : H.edgeShift) : H.labelMap (shiftHomeomorph H.edgeShift k x) =
      shiftHomeomorph H.presentedShift k (H.labelMap x) := by
  rw [shiftHomeomorph_apply, shiftHomeomorph_apply, (H.isFactorMap_labelMap.1.2 k x).symm]

/-- A subshift conjugacy intertwines `shiftHomeomorph`. -/
theorem equiv_shiftHomeomorph {B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]
    {X₁ : Subshift B₁ ℤ} {X₂ : Subshift B₂ ℤ} (e : SubshiftEquiv X₁ X₂) (k : ℤ) (x : X₁) :
    e.toHomeomorph (shiftHomeomorph X₁ k x) = shiftHomeomorph X₂ k (e.toHomeomorph x) := by
  rw [shiftHomeomorph_apply, shiftHomeomorph_apply]; exact e.map_restrictShift k x

/-- **Lemma 4.2 — Conjugacy `κ`**: for right-resolving finite `H`,
`subsetConjugacy H hH : FiberCompacts H.labelMap ≃ₜ (subsetGraph H).edgeShift` is the canonical
topological conjugacy from `(X_H^{L_H}, σ^#)` to `(X_{H''}, σ)`. -/
def subsetConjugacy (H : LabeledGraph V E A) (hH : H.IsRightResolving) :
    FiberCompacts H.labelMap ≃ₜ (subsetGraph H).edgeShift :=
  (rawKappaHomeo hH).trans (rawSubsetGraph H).trimEdgeEquiv.symm.toHomeomorph

private lemma coe_subsetConjugacy_apply {H : LabeledGraph V E A} (hH : H.IsRightResolving)
    (K : FiberCompacts H.labelMap) (i : ℤ) :
    ((subsetConjugacy H hH K).1 i).1 = (rawKappa hH K).1 i := by
  change (((rawSubsetGraph H).trimEdgeEquiv.symm (rawKappaHomeo hH K)).1 i).1 = _
  rw [LabeledGraph.coe_trimEdgeEquiv_symm_apply]; rfl

theorem subsetConjugacy_def (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (K : FiberCompacts H.labelMap) :
    ((subsetGraph H).labelMap (subsetConjugacy H hH K) : ℤ → A) =
        ((piSharp H.labelMap K).1 : ℤ → A) ∧
      ∀ i : ℤ, ((subsetGraph H).src ((subsetConjugacy H hH K).1 i)).1.1 =
        {v : V | ∃ k ∈ (K.1 : Set H.edgeShift), H.src (k.1 i) = v} := by
  refine ⟨funext fun i ↦ ?_, fun i ↦ by rw [coe_subsetGraph_src, coe_subsetConjugacy_apply]; rfl⟩
  rw [LabeledGraph.coe_labelMap_apply, subsetGraph_label, coe_subsetConjugacy_apply]; rfl

theorem coe_subsetConjugacy_src (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (K : FiberCompacts H.labelMap) (i : ℤ) :
    ((subsetGraph H).src ((subsetConjugacy H hH K).1 i)).1.1 =
      {v : V | ∃ k ∈ (K.1 : Set H.edgeShift), H.src (k.1 i) = v} :=
  (subsetConjugacy_def H hH K).2 i

theorem coe_subsetConjugacy_labelMap (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (K : FiberCompacts H.labelMap) :
    ((subsetGraph H).labelMap (subsetConjugacy H hH K) : ℤ → A) =
      ((piSharp H.labelMap K).1 : ℤ → A) :=
  (subsetConjugacy_def H hH K).1

/-- `subsetConjugacy` intertwines `fiberCompactsShift` with `restrictShift` for every `k : ℤ`. -/
theorem subsetConjugacy_shift (H : LabeledGraph V E A) (hH : H.IsRightResolving) (k : ℤ)
    (K : FiberCompacts H.labelMap) :
    subsetConjugacy H hH (fiberCompactsShift (shiftHomeomorph H.edgeShift k)
        (shiftHomeomorph H.presentedShift k) H.labelMap (labelMap_shiftHomeomorph H k) K) =
      (subsetGraph H).edgeShift.restrictShift k (subsetConjugacy H hH K) := by
  let K' := fiberCompactsShift (shiftHomeomorph H.edgeShift k)
    (shiftHomeomorph H.presentedShift k) H.labelMap (labelMap_shiftHomeomorph H k) K
  refine Subtype.ext (funext fun i ↦ Subtype.ext (RawSubsetEdge.ext (Subtype.ext ?_) ?_))
  · ext v; have hs1 := coe_subsetConjugacy_src H hH K' i
    have hs2 := coe_subsetConjugacy_src H hH K (k + i)
    simp only [Subshift.coe_restrictShift, shift_apply, ← coe_subsetGraph_src (H := H)]
      at hs1 hs2 ⊢
    rw [hs1, hs2]
    simp only [K', coe_fiberCompactsShift_apply, coe_phiSharp_apply, Set.mem_ofPred_eq, mem_image,
      shiftHomeomorph_apply]
    exact ⟨fun ⟨_, ⟨x₀, hx₀, rfl⟩, hx⟩ ↦ ⟨x₀, hx₀, by simpa using hx⟩,
      fun ⟨x₀, hx₀, hx⟩ ↦ ⟨H.edgeShift.restrictShift k x₀, ⟨x₀, hx₀, rfl⟩, by simpa using hx⟩⟩
  · have hl1 := congrFun (coe_subsetConjugacy_labelMap H hH K') i
    have hl2 := congrFun (coe_subsetConjugacy_labelMap H hH K) (k + i)
    rw [LabeledGraph.coe_labelMap_apply, subsetGraph_label] at hl1 hl2
    change ((subsetConjugacy H hH K').1 i).1.label =
      (((subsetGraph H).edgeShift.restrictShift k (subsetConjugacy H hH K)).1 i).1.label
    rw [hl1, piSharp_fiberCompactsShift, shiftHomeomorph_apply, Subshift.coe_restrictShift,
      shift_apply, ← hl2]; rfl

/-- Trimmed subset graph `subsetGraph H` presents the exact same sofic shift as `H`. -/
@[simp] theorem subsetGraph_presentedShift (H : LabeledGraph V E A) (hH : H.IsRightResolving) :
    (subsetGraph H).presentedShift = H.presentedShift := by
  ext y; rw [LabeledGraph.mem_presentedShift_iff, LabeledGraph.mem_presentedShift_iff]; constructor
  · rintro ⟨x, hx, rfl⟩; let K := (subsetConjugacy H hH).symm ⟨x, hx⟩
    have hK_lbl : ((subsetGraph H).labelMap ⟨x, hx⟩ : ℤ → A) = (piSharp H.labelMap K).1 := by
      have h0 := coe_subsetConjugacy_labelMap H hH K; rwa [Homeomorph.apply_symm_apply] at h0
    refine ⟨K.1.nonempty.some.1, K.1.nonempty.some.2, ?_⟩
    have hk := congrArg Subtype.val (piSharp_eq_of_mem K.1.nonempty.some_mem).symm
    rw [← LabeledGraph.coe_labelMap H _, hk, ← hK_lbl, LabeledGraph.coe_labelMap]
  · rintro ⟨k, hk, rfl⟩
    let K : FiberCompacts H.labelMap :=
      ⟨({⟨k, hk⟩} : NonemptyCompacts H.edgeShift), fun _ ha _ hb ↦ by
        rw [← SetLike.mem_coe, NonemptyCompacts.coe_singleton, mem_singleton_iff] at ha hb
        rw [ha, hb]⟩
    refine ⟨(subsetConjugacy H hH K).1, (subsetConjugacy H hH K).2, ?_⟩
    have hm : (⟨k, hk⟩ : H.edgeShift) ∈ (K.1 : Set H.edgeShift) := by
      change (⟨k, hk⟩ : H.edgeShift) ∈ (({⟨k, hk⟩} : NonemptyCompacts H.edgeShift) : Set _)
      rw [NonemptyCompacts.coe_singleton]; exact mem_singleton _
    have h1 := coe_subsetConjugacy_labelMap H hH K
    have h2 : ((piSharp H.labelMap K).1 : ℤ → A) = oneBlockCode H.label k := by
      simpa [LabeledGraph.coe_labelMap] using congrArg Subtype.val (piSharp_eq_of_mem hm)
    rw [LabeledGraph.coe_labelMap] at h1; exact h1.trans h2

/-- Label map `(subsetGraph H).edgeShift → H.presentedShift`. -/
def subsetLabelMap (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (x : (subsetGraph H).edgeShift) : H.presentedShift :=
  ⟨((subsetGraph H).labelMap x).1,
    (subsetGraph_presentedShift H hH).le ((subsetGraph H).labelMap x).2⟩

theorem subsetLabelMap_def (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (x : (subsetGraph H).edgeShift) :
    (subsetLabelMap H hH x : ℤ → A) = ((subsetGraph H).labelMap x : ℤ → A) := by rfl
@[simp, grind =] theorem coe_subsetLabelMap (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (x : (subsetGraph H).edgeShift) :
    (subsetLabelMap H hH x : ℤ → A) = oneBlockCode (subsetGraph H).label x.1 := by
  rw [subsetLabelMap_def, LabeledGraph.coe_labelMap]
@[simp, grind =] theorem subsetLabelMap_subsetConjugacy (H : LabeledGraph V E A)
    (hH : H.IsRightResolving) (K : FiberCompacts H.labelMap) :
    subsetLabelMap H hH (subsetConjugacy H hH K) = piSharp H.labelMap K :=
  Subtype.ext ((subsetLabelMap_def H hH _).trans (coe_subsetConjugacy_labelMap H hH K))

/-- `subsetLabelMap` is a factor map `(subsetGraph H).edgeShift → H.presentedShift`. -/
theorem isFactorMap_subsetLabelMap (H : LabeledGraph V E A) (hH : H.IsRightResolving) :
    (subsetGraph H).edgeShift.IsFactorMap H.presentedShift (subsetLabelMap H hH) := by
  refine ⟨⟨?_, fun k x ↦ Subtype.ext ?_⟩, fun y ↦ ?_⟩
  · rw [continuous_induced_rng, show (Subtype.val ∘ subsetLabelMap H hH) =
        fun x : (subsetGraph H).edgeShift ↦ oneBlockCode (subsetGraph H).label x.1 from
      funext (coe_subsetLabelMap H hH)]
    exact (continuous_oneBlockCode_of_discrete (subsetGraph H).label).comp continuous_subtype_val
  · rw [subsetLabelMap_def, Subshift.coe_restrictShift, subsetLabelMap_def,
      LabeledGraph.coe_labelMap, LabeledGraph.coe_labelMap]
    exact oneBlockCode_shift (subsetGraph H).label k x.1
  · obtain ⟨x, hx⟩ := (subsetGraph H).isFactorMap_labelMap.2
      ⟨y.1, (subsetGraph_presentedShift H hH).ge y.2⟩
    exact ⟨x, Subtype.ext ((subsetLabelMap_def H hH x).trans (congrArg Subtype.val hx))⟩

/-- `subsetLabelMap` is right-closing. -/
theorem isRightClosing_subsetLabelMap (H : LabeledGraph V E A) (hH : H.IsRightResolving) :
    (subsetGraph H).edgeShift.IsRightClosing H.presentedShift (subsetLabelMap H hH) :=
  (subsetGraph_isRightResolving H).isRightClosing_of_oneBlockCode (coe_subsetLabelMap H hH)

/-- **Lemma 4.2** of Thomsen: `subsetConjugacy H hH` is a conjugacy
`(X_H^{L_H}, σ^#) ≃ₜ (X_{H''}, σ)` such that `L_{H''} ∘ κ = L_H^#`. -/
theorem lemma_23_06_25dyx (H : LabeledGraph V E A) (hH : H.IsRightResolving) :
    (∀ K : FiberCompacts H.labelMap,
      subsetConjugacy H hH (fiberCompactsShift (shiftHomeomorph H.edgeShift 1)
          (shiftHomeomorph H.presentedShift 1) H.labelMap (labelMap_shiftHomeomorph H 1) K) =
        (subsetGraph H).edgeShift.restrictShift 1 (subsetConjugacy H hH K)) ∧
      (∀ K : FiberCompacts H.labelMap,
        subsetLabelMap H hH (subsetConjugacy H hH K) = piSharp H.labelMap K) :=
  ⟨subsetConjugacy_shift H hH 1, subsetLabelMap_subsetConjugacy H hH⟩
end SubsetConjugacy

section CorollaryLift
variable {V₁ E₁ V₂ E₂ A₁ A₂ : Type*} [Finite V₁] [Finite E₁] [TopologicalSpace E₁]
  [DiscreteTopology E₁] [TopologicalSpace A₁] [T2Space A₁] [Finite V₂] [Finite E₂]
  [TopologicalSpace E₂] [DiscreteTopology E₂] [TopologicalSpace A₂] [T2Space A₂]
  (G : LabeledGraph V₁ E₁ A₁) (H : LabeledGraph V₂ E₂ A₂)
  (hG : G.IsRightResolving) (hH : H.IsRightResolving)
  (ψ : SubshiftEquiv G.presentedShift H.presentedShift) (φ : SubshiftEquiv G.edgeShift H.edgeShift)
  (hcomm : ∀ x, ψ (G.labelMap x) = H.labelMap (φ x))
include hG hH ψ φ hcomm

/-- Induced conjugacy `φ'' : X_{G''} ≃ X_{H''}` lifting `φ : X_G ≃ X_H` and `ψ : Y ≃ Z`. -/
def subsetLiftEquiv : SubshiftEquiv (subsetGraph G).edgeShift (subsetGraph H).edgeShift :=
  let χ : (subsetGraph G).edgeShift ≃ₜ (subsetGraph H).edgeShift :=
    (subsetConjugacy G hG).symm.trans
      ((fiberEquiv G.labelMap H.labelMap φ.toHomeomorph ψ.toHomeomorph hcomm).trans
        (subsetConjugacy H hH))
  SubshiftEquiv.ofEquiv χ.toEquiv χ.continuous χ.symm.continuous fun k x ↦ by
    dsimp only [χ, Homeomorph.trans_apply, Homeomorph.coe_toEquiv, EquivLike.coe_coe]
    have hκ₁ : (subsetConjugacy G hG).symm ((subsetGraph G).edgeShift.restrictShift k x) =
        fiberCompactsShift (shiftHomeomorph G.edgeShift k) (shiftHomeomorph G.presentedShift k)
          G.labelMap (labelMap_shiftHomeomorph G k) ((subsetConjugacy G hG).symm x) :=
      (subsetConjugacy G hG).injective <| by
        rw [(subsetConjugacy G hG).apply_symm_apply, subsetConjugacy_shift,
          (subsetConjugacy G hG).apply_symm_apply]
    rw [hκ₁, (lemma_25_06_25ax (shiftHomeomorph G.edgeShift k) (shiftHomeomorph H.edgeShift k)
      (shiftHomeomorph G.presentedShift k) (shiftHomeomorph H.presentedShift k)
      G.labelMap H.labelMap φ.toHomeomorph ψ.toHomeomorph (labelMap_shiftHomeomorph G k)
      (labelMap_shiftHomeomorph H k) (equiv_shiftHomeomorph φ k) hcomm).1, subsetConjugacy_shift]

theorem subsetLiftEquiv_def (x : (subsetGraph G).edgeShift) :
    subsetLiftEquiv G H hG hH ψ φ hcomm x = subsetConjugacy H hH
      (fiberEquiv G.labelMap H.labelMap φ.toHomeomorph ψ.toHomeomorph hcomm
        ((subsetConjugacy G hG).symm x)) := by rfl

@[simp, grind =] theorem subsetLiftEquiv_symm_apply (z : (subsetGraph H).edgeShift) :
    (subsetLiftEquiv G H hG hH ψ φ hcomm).symm z = subsetConjugacy G hG
      ((fiberEquiv G.labelMap H.labelMap φ.toHomeomorph ψ.toHomeomorph hcomm).symm
        ((subsetConjugacy H hH).symm z)) := by rfl

/-- **Corollary 4.3** of Thomsen: `subsetLiftEquiv` is a conjugacy
`X_{G''} ≃ X_{H''}` intertwining `L_{G''}` and `L_{H''}` over `ψ`. -/
theorem cor_17_11_25 (x : (subsetGraph G).edgeShift) :
    subsetLabelMap H hH (subsetLiftEquiv G H hG hH ψ φ hcomm x) = ψ (subsetLabelMap G hG x) := by
  rw [subsetLiftEquiv_def, subsetLabelMap_subsetConjugacy]
  have hpi := (lemma_25_06_25ax (shiftHomeomorph G.edgeShift 1) (shiftHomeomorph H.edgeShift 1)
    (shiftHomeomorph G.presentedShift 1) (shiftHomeomorph H.presentedShift 1)
    G.labelMap H.labelMap φ.toHomeomorph ψ.toHomeomorph (labelMap_shiftHomeomorph G 1)
    (labelMap_shiftHomeomorph H 1) (equiv_shiftHomeomorph φ 1) hcomm).2
    ((subsetConjugacy G hG).symm x)
  rw [← hpi, ← subsetLabelMap_subsetConjugacy G hG ((subsetConjugacy G hG).symm x),
    (subsetConjugacy G hG).apply_symm_apply]; rfl
end CorollaryLift

end Papers.arxiv_2512_01368
