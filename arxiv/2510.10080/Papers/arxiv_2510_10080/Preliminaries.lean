module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Kim, "Metric Topologies on Multiset
   Spaces as Topological Monoids and Their Group Completion", arXiv:2510.10080 (v1),
   https://arxiv.org/abs/2510.10080v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Constructions.Sym.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sequences

import TauCeti.Topology.Sym.Cons

/-!
# Topological Preliminaries, Direct Limit Topologies, and Pointed Multiset Monoids

This module formalizes Section 2 of Donghan Kim, *Metric Topologies on Multiset Spaces as
Topological Monoids and Their Group Completion* (`arXiv:2510.10080v1`) in Lean with standard
axioms, together with the algebraic and topological API for pointed multisets and the infinite
symmetric product $\mathrm{SP}(X)$ required across Sections 3–5.

## Main declarations

- `compactSpace_iff_seqCompactSpace`, `isCompact_iff_isSeqCompact`: equivalence of compactness and
  sequential compactness on metrizable spaces (wrapping Mathlib's
  `_root_.compactSpace_iff_seqCompactSpace` and `_root_.isCompact_iff_isSeqCompact`).
- `IsKSpace`, `isKSpace_def`, `isKSpace_iff`, `isKSpace_iff_isClosed`,
  `isKSpace_iff_eq_finalTopology_compact`, `isKSpace_iff_quotient_sigma_compact`,
  `isKSpace_iff_quotient_weaklyLocallyCompact`, `isKSpace_iff_compactlyGeneratedSpace`,
  `metrizableSpace_isKSpace`, `metrizableSpace_compactlyGeneratedSpace`: compactly generated spaces
  ($k$-spaces) without separation assumptions, all four equivalent characterizations, agreement
  with `CompactlyGeneratedSpace` on Hausdorff spaces, and compact generation of metrizable spaces.
- `directLimitTopologyOfMaps`, `isOpen_directLimitTopologyOfMaps_iff`,
  `directLimitTopologyOfMaps_le_iff`, `continuous_directLimitTopologyOfMaps_dom_iff`,
  `directLimitTopology`, `isOpen_directLimitTopology_iff`, `directLimitTopology_le_iff`: direct
  limit topologies and open-intersection characterizations.
- `symPad`, `symPad_ofFn_snoc`, `isClosedEmbedding_symPad`, `symPadIter`, `coe_symPadIter`,
  `symPadIter_ofFn`, `isClosedEmbedding_symPadIter`: basepoint stabilization on `Sym X n`.
- `symDirectLimitSetoid`, `PointedMultiset`, `inclSym`, `reducedMultiset`, `multiplicity`,
  `nonBaseCount`, `reducedSym`, `ofPoint`, `pointedMultisetEquivFinsupp`: pointed multiset monoid,
  reduced representatives, cancellative addition, and isomorphism with `{e}ᶜ →₀ ℕ`.
- `infiniteSymProdTopology`, `InfiniteSymProd`, `InfiniteSymProd.ofSym`,
  `InfiniteSymProd.basepoint`, `InfiniteSymProd.isOpen_iff`, `InfiniteSymProd.isClosed_iff`,
  `InfiniteSymProd.continuous_iff`, `InfiniteSymProd.isClosedEmbedding_ofSym`: the infinite
  symmetric product $\mathrm{SP}(X)$ with the direct limit topology.

## Source correspondence

- Section 2.1, unlabelled lemma (line 382): `compactSpace_iff_seqCompactSpace`,
  `isCompact_iff_isSeqCompact` (via `_root_.compactSpace_iff_seqCompactSpace`,
  `_root_.isCompact_iff_isSeqCompact`).
- Section 2.1, Definition 2.2 (lines 390–407): `IsKSpace`, `isKSpace_iff`, `isKSpace_iff_isClosed`,
  `isKSpace_iff_eq_finalTopology_compact`, `isKSpace_iff_quotient_sigma_compact`,
  `isKSpace_iff_quotient_weaklyLocallyCompact`, `isKSpace_iff_compactlyGeneratedSpace`.
- Section 2.1, Proposition 2.3 (`\label{prop:metrizable_is_compactly_generated}`, line 409):
  `metrizableSpace_isKSpace`, `metrizableSpace_compactlyGeneratedSpace`.
- Section 2.2, Proposition 2.4 (`\label{prop:dl-open-iff-intersections}`, line 459):
  `directLimitTopology`, `directLimitTopology_le_iff`, `isOpen_directLimitTopology_iff`,
  `directLimitTopologyOfMaps`, `isOpen_directLimitTopologyOfMaps_iff`.
- Section 2.2, infinite symmetric product (lines 502–536): `symPad`, `symPadIter`,
  `PointedMultiset`, `inclSym`, `iUnion_range_inclSym_pos`, `infiniteSymProdTopology`,
  `InfiniteSymProd`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

open Topology

namespace Papers.arxiv_2510_10080

/-! ### Basic topological properties and compactly generated ($k$-)spaces -/

/-- On a metrizable space, compactness is equivalent to sequential compactness. -/
theorem compactSpace_iff_seqCompactSpace {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] : CompactSpace X ↔ SeqCompactSpace X :=
  _root_.compactSpace_iff_seqCompactSpace

/-- In a metrizable space, a subset is compact if and only if it is sequentially compact. -/
theorem isCompact_iff_isSeqCompact {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {s : Set X} : IsCompact s ↔ IsSeqCompact s :=
  _root_.isCompact_iff_isSeqCompact

/-- A topological space `X` is a *$k$-space* (compactly generated without assuming Hausdorffness)
if `A : Set X` is open in `X` iff its trace on every compact `K : Set X` is open in `K`. -/
def IsKSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsOpen A ↔ ∀ K : Set X, IsCompact K → IsOpen ((Subtype.val : K → X) ⁻¹' A)

/-- Definitional unfolding of `IsKSpace`. -/
theorem isKSpace_def (X : Type u) [TopologicalSpace X] :
    IsKSpace X =
      (∀ A : Set X, IsOpen A ↔ ∀ K : Set X, IsCompact K → IsOpen ((Subtype.val : K → X) ⁻¹' A)) :=
  rfl

/-- Unfolding characterization of `IsKSpace` via open intersections with compact subspaces. -/
@[simp, grind =]
theorem isKSpace_iff {X : Type u} [TopologicalSpace X] :
    IsKSpace X ↔
      ∀ A : Set X, IsOpen A ↔ ∀ K : Set X, IsCompact K → IsOpen ((Subtype.val : K → X) ⁻¹' A) :=
  Iff.rfl

/-- `IsKSpace` agrees with `CompactlyCoherentSpace`. -/
theorem isKSpace_iff_compactlyCoherentSpace {X : Type u} [TopologicalSpace X] :
    IsKSpace X ↔ CompactlyCoherentSpace X :=
  ⟨fun h ↦ CompactlyCoherentSpace.of_isOpen fun A hA ↦ (h A).mpr hA,
    fun _ _ ↦ CompactlyCoherentSpace.isOpen_iff⟩

/-- Closed-set coherence characterization of `IsKSpace`. -/
theorem isKSpace_iff_isClosed {X : Type u} [TopologicalSpace X] :
    IsKSpace X ↔
      ∀ A : Set X,
        IsClosed A ↔ ∀ K : Set X, IsCompact K → IsClosed ((Subtype.val : K → X) ⁻¹' A) := by
  rw [isKSpace_iff_compactlyCoherentSpace]
  exact ⟨fun _ A ↦ CompactlyCoherentSpace.isClosed_iff A,
    fun h ↦ CompactlyCoherentSpace.of_isClosed fun A hA ↦ (h A).mpr hA⟩

/-- On a `$k$-space`, `f : X → Y` is continuous iff it is continuous on every compact `K : Set X`.
-/
theorem IsKSpace.continuous_iff {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsKSpace X) {f : X → Y} :
    Continuous f ↔ ∀ K : Set X, IsCompact K → ContinuousOn f K :=
  (isKSpace_iff_compactlyCoherentSpace.mp hX).isCoherentWith.continuous_iff

/-- Final-topology characterization of `IsKSpace` with respect to all continuous maps from compact
spaces into `X`. -/
theorem isKSpace_iff_eq_finalTopology_compact {X : Type u} [t : TopologicalSpace X] :
    IsKSpace X ↔
      t = ⨆ (K : Type u) (tK : TopologicalSpace K) (_ : @CompactSpace K tK)
        (f : @ContinuousMap K X tK t), TopologicalSpace.coinduced f.toFun tK := by
  rw [isKSpace_iff_compactlyCoherentSpace, TopologicalSpace.ext_iff]
  simp only [_root_.isOpen_iSup_iff, isOpen_coinduced]
  refine ⟨fun _ A ↦ ⟨fun hA K tK _ f ↦ @IsOpen.preimage K X tK t f.toFun f.continuous_toFun A hA,
    fun hA ↦ (CompactlyCoherentSpace.isOpen_iff_forall_compactSpace A).mpr
      fun K tK hK f hf ↦ hA K tK hK (@ContinuousMap.mk K X tK t f hf)⟩, fun h ↦ ?_⟩
  refine CompactlyCoherentSpace.of_isOpen_forall_compactSpace fun A hA ↦ (h A).mpr ?_
  exact fun K tK hK f ↦ @hA K tK hK f.toFun f.continuous_toFun

private theorem weaklyLocallyCompact_sigma {ι : Type u} {K : ι → Type v}
    [∀ i, TopologicalSpace (K i)] [∀ i, CompactSpace (K i)] :
    WeaklyLocallyCompactSpace (Σ i, K i) where
  exists_compact_mem_nhds p :=
    ⟨Set.range (Sigma.mk p.1), isCompact_range continuous_sigmaMk,
      IsOpen.mem_nhds Topology.IsOpenEmbedding.sigmaMk.isOpen_range ⟨p.2, rfl⟩⟩

private theorem compactlyCoherentSpace_of_isQuotientMap {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] [CompactlyCoherentSpace Y] {q : Y → X}
    (hq : Topology.IsQuotientMap q) : CompactlyCoherentSpace X := by
  refine CompactlyCoherentSpace.of_isOpen fun A hA ↦ ?_
  rw [← hq.isCoinducing.isOpen_preimage, CompactlyCoherentSpace.isOpen_iff]
  intro L hL
  let r : L → q '' L := fun y ↦ ⟨q y.1, y.1, y.2, rfl⟩
  have hr : Continuous r :=
    (hq.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ ⟨y.1, y.2, rfl⟩
  exact (hA (q '' L) (hL.image hq.continuous)).preimage hr

/-- Quotient-of-coproduct characterization of `IsKSpace`: `X` is a topological quotient of a
disjoint union of compact spaces. -/
theorem isKSpace_iff_quotient_sigma_compact {X : Type u} [t : TopologicalSpace X] :
    IsKSpace X ↔
      ∃ (ι : Type u) (K : ι → Type u) (tK : ∀ i, TopologicalSpace (K i)),
        (∀ i, @CompactSpace (K i) (tK i)) ∧
          ∃ q : @Sigma ι K → X,
            @Topology.IsQuotientMap (@Sigma ι K) X (@instTopologicalSpaceSigma ι K tK) t q := by
  constructor
  · intro hX
    refine ⟨{K : Set X // IsCompact K}, fun i ↦ ↥i.1, fun _ ↦ inferInstance,
      fun i ↦ isCompact_iff_compactSpace.mp i.2, fun p ↦ p.2.1,
      ⟨⟨TopologicalSpace.ext_iff.mpr fun A ↦ ?_⟩,
        fun x ↦ ⟨⟨⟨{x}, isCompact_singleton⟩, ⟨x, rfl⟩⟩, rfl⟩⟩⟩
    rw [isOpen_coinduced, isOpen_sigma_iff]
    exact ⟨fun hA i ↦ ((isKSpace_iff.mp hX A).mp hA) i.1 i.2,
      fun hA ↦ (isKSpace_iff.mp hX A).mpr fun S hS ↦ hA ⟨S, hS⟩⟩
  · rintro ⟨ι, K, tK, hK, q, hq⟩
    let _ : ∀ i, TopologicalSpace (K i) := tK
    have _ : ∀ i, CompactSpace (K i) := hK
    have _ : WeaklyLocallyCompactSpace (Σ i, K i) := weaklyLocallyCompact_sigma
    exact isKSpace_iff_compactlyCoherentSpace.mpr (compactlyCoherentSpace_of_isQuotientMap hq)

/-- Locally-compact-quotient characterization of `IsKSpace`: `X` is a topological quotient of a
weakly locally compact space. -/
theorem isKSpace_iff_quotient_weaklyLocallyCompact {X : Type u} [t : TopologicalSpace X] :
    IsKSpace X ↔
      ∃ (Y : Type u) (tY : TopologicalSpace Y),
        @WeaklyLocallyCompactSpace Y tY ∧
          ∃ q : Y → X, @Topology.IsQuotientMap Y X tY t q := by
  constructor
  · intro hX
    obtain ⟨ι, K, tK, hK, q, hq⟩ := isKSpace_iff_quotient_sigma_compact.mp hX
    let _ : ∀ i, TopologicalSpace (K i) := tK
    have _ : ∀ i, CompactSpace (K i) := hK
    exact ⟨Σ i, K i, @instTopologicalSpaceSigma ι K tK, weaklyLocallyCompact_sigma, q, hq⟩
  · rintro ⟨Y, tY, hY, q, hq⟩
    let _ : TopologicalSpace Y := tY
    have _ : WeaklyLocallyCompactSpace Y := hY
    exact isKSpace_iff_compactlyCoherentSpace.mpr (compactlyCoherentSpace_of_isQuotientMap hq)

/-- On a Hausdorff space, `IsKSpace` is equivalent to `CompactlyGeneratedSpace`. -/
theorem isKSpace_iff_compactlyGeneratedSpace {X : Type u} [TopologicalSpace X] [T2Space X] :
    IsKSpace X ↔ CompactlyGeneratedSpace X :=
  isKSpace_iff_compactlyCoherentSpace.trans ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- Every metrizable topological space is a `$k$-space` (`IsKSpace`). -/
theorem metrizableSpace_isKSpace {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] : IsKSpace X :=
  isKSpace_iff_compactlyCoherentSpace.mpr inferInstance

/-- Every metrizable topological space is compactly generated (`CompactlyGeneratedSpace`). -/
theorem metrizableSpace_compactlyGeneratedSpace {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] : CompactlyGeneratedSpace X :=
  inferInstance

/-! ### Direct limit topologies -/

/-- Final (direct limit) topology on `X` coinduced by an indexed family of maps `f i : Y i → X`. -/
@[instance_reducible]
def directLimitTopologyOfMaps {ι X : Type*} (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, Y i → X) : TopologicalSpace X :=
  ⨆ i, TopologicalSpace.coinduced (f i) inferInstance

/-- Definitional unfolding of `directLimitTopologyOfMaps`. -/
theorem directLimitTopologyOfMaps_def {ι X : Type*} (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, Y i → X) :
    directLimitTopologyOfMaps Y f = ⨆ i, TopologicalSpace.coinduced (f i) inferInstance :=
  rfl

/-- `U : Set X` is open in `directLimitTopologyOfMaps Y f` iff `(f i) ⁻¹' U` is open for all `i`. -/
theorem isOpen_directLimitTopologyOfMaps_iff {ι X : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {f : ∀ i, Y i → X} {U : Set X} :
    @IsOpen X (directLimitTopologyOfMaps Y f) U ↔ ∀ i, IsOpen ((f i) ⁻¹' U) := by
  rw [directLimitTopologyOfMaps, _root_.isOpen_iSup_iff]
  rfl

/-- `C : Set X` is closed in `directLimitTopologyOfMaps Y f` iff `(f i) ⁻¹' C` is closed for all
`i`. -/
theorem isClosed_directLimitTopologyOfMaps_iff {ι X : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {f : ∀ i, Y i → X} {C : Set X} :
    @IsClosed X (directLimitTopologyOfMaps Y f) C ↔ ∀ i, IsClosed ((f i) ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_directLimitTopologyOfMaps_iff, Set.preimage_compl]

/-- Each structure map `f i : Y i → X` is continuous into `directLimitTopologyOfMaps Y f`. -/
theorem continuous_into_directLimitTopologyOfMaps {ι X : Type*} (Y : ι → Type*)
    [tY : ∀ i, TopologicalSpace (Y i)] (f : ∀ i, Y i → X) (i : ι) :
    @Continuous (Y i) X (tY i) (directLimitTopologyOfMaps Y f) (f i) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun j ↦ TopologicalSpace.coinduced (f j) (tY j)) i)

/-- `directLimitTopologyOfMaps Y f` is the finest topology on `X` making every `f i` continuous. -/
theorem directLimitTopologyOfMaps_le_iff {ι X : Type*} (Y : ι → Type*)
    [tY : ∀ i, TopologicalSpace (Y i)] (f : ∀ i, Y i → X) (τ : TopologicalSpace X) :
    directLimitTopologyOfMaps Y f ≤ τ ↔ ∀ i, @Continuous (Y i) X (tY i) τ (f i) := by
  rw [directLimitTopologyOfMaps, iSup_le_iff]
  exact forall_congr' fun _ ↦ continuous_iff_coinduced_le.symm

/-- Universal property for maps out of `directLimitTopologyOfMaps Y f`. -/
theorem continuous_directLimitTopologyOfMaps_dom_iff {ι X Z : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [tZ : TopologicalSpace Z] {f : ∀ i, Y i → X} {g : X → Z} :
    @Continuous X Z (directLimitTopologyOfMaps Y f) tZ g ↔ ∀ i, Continuous (g ∘ f i) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- Direct limit topology on `X` determined by a sequence of subsets `S : ℕ → Set X` with topologies
`tS : ∀ n, TopologicalSpace (S n)`. -/
@[instance_reducible]
def directLimitTopology {X : Type*} (S : ℕ → Set X) (tS : ∀ n, TopologicalSpace (S n)) :
    TopologicalSpace X :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (Subtype.val : S n → X) (tS n)

/-- Definitional unfolding of `directLimitTopology`. -/
theorem directLimitTopology_def {X : Type*} (S : ℕ → Set X) (tS : ∀ n, TopologicalSpace (S n)) :
    directLimitTopology S tS =
      ⨆ n : ℕ, TopologicalSpace.coinduced (Subtype.val : S n → X) (tS n) :=
  rfl

/-- Each inclusion `Subtype.val : S n → X` is continuous into `directLimitTopology S tS`. -/
theorem continuous_subtypeVal_directLimitTopology {X : Type*} (S : ℕ → Set X)
    (tS : ∀ n, TopologicalSpace (S n)) (n : ℕ) :
    @Continuous (S n) X (tS n) (directLimitTopology S tS) Subtype.val :=
  @continuous_into_directLimitTopologyOfMaps ℕ X (fun k ↦ S k) tS (fun _ ↦ Subtype.val) n

/-- `directLimitTopology S tS` is the finest topology `τ` on `X` making every `Subtype.val`
continuous. -/
theorem directLimitTopology_le_iff {X : Type*} (S : ℕ → Set X)
    (tS : ∀ n, TopologicalSpace (S n)) (τ : TopologicalSpace X) :
    directLimitTopology S tS ≤ τ ↔ ∀ n : ℕ, @Continuous (S n) X (tS n) τ Subtype.val :=
  @directLimitTopologyOfMaps_le_iff ℕ X (fun n ↦ S n) tS (fun _ ↦ Subtype.val) τ

/-- `U : Set X` is open in `directLimitTopology S tS` iff `(Subtype.val : S n → X) ⁻¹' U` is open in
`(S n, tS n)` for every `n : ℕ`. -/
theorem isOpen_directLimitTopology_iff {X : Type*} {S : ℕ → Set X}
    {tS : ∀ n, TopologicalSpace (S n)} {U : Set X} :
    @IsOpen X (directLimitTopology S tS) U ↔
      ∀ n : ℕ, @IsOpen (S n) (tS n) ((Subtype.val : S n → X) ⁻¹' U) :=
  @isOpen_directLimitTopologyOfMaps_iff ℕ X (fun n ↦ S n) tS (fun _ ↦ Subtype.val) U

/-- `C : Set X` is closed in `directLimitTopology S tS` iff `(Subtype.val : S n → X) ⁻¹' C` is
closed in `(S n, tS n)` for every `n : ℕ`. -/
theorem isClosed_directLimitTopology_iff {X : Type*} {S : ℕ → Set X}
    {tS : ∀ n, TopologicalSpace (S n)} {C : Set X} :
    @IsClosed X (directLimitTopology S tS) C ↔
      ∀ n : ℕ, @IsClosed (S n) (tS n) ((Subtype.val : S n → X) ⁻¹' C) :=
  @isClosed_directLimitTopologyOfMaps_iff ℕ X (fun n ↦ S n) tS (fun _ ↦ Subtype.val) C

/-- Universal property for maps out of `directLimitTopology S tS`. -/
theorem continuous_directLimitTopology_dom_iff {X Z : Type*} {S : ℕ → Set X}
    {tS : ∀ n, TopologicalSpace (S n)} [tZ : TopologicalSpace Z] {g : X → Z} :
    @Continuous X Z (directLimitTopology S tS) tZ g ↔
      ∀ n : ℕ, @Continuous (S n) Z (tS n) tZ (g ∘ Subtype.val) :=
  @continuous_directLimitTopologyOfMaps_dom_iff ℕ X Z (fun n ↦ S n) tS tZ (fun _ ↦ Subtype.val) g

/-! ### Basepoint stabilization on symmetric powers -/

/-- Basepoint stabilization `Sym X n → Sym X (n + 1)` adjoining a copy of `e`. -/
def symPad {X : Type*} (e : X) {n : ℕ} (s : Sym X n) : Sym X (n + 1) := e ::ₛ s

/-- Definitional unfolding of `symPad`. -/
theorem symPad_def {X : Type*} (e : X) {n : ℕ} :
    (symPad e : Sym X n → Sym X (n + 1)) = Sym.cons e := rfl

/-- Applying `symPad e` adjoins `e` via `Sym.cons`. -/
@[simp, grind =]
theorem symPad_apply {X : Type*} (e : X) {n : ℕ} (s : Sym X n) : symPad e s = e ::ₛ s := rfl

/-- Appending `e` at the end of an ordered `n`-tuple induces `symPad e` on `Sym X n`. -/
theorem symPad_ofFn_snoc {X : Type*} (e : X) {n : ℕ} (f : Fin n → X) :
    Sym.ofFn (Fin.snoc f e) = symPad e (Sym.ofFn f) := by
  apply Sym.coe_injective
  rw [Sym.coe_ofFn, List.ofFn_succ', Fin.snoc_last]
  have hcast : (fun i : Fin n ↦ (Fin.snoc f e : Fin (n + 1) → X) (Fin.castSucc i)) = f :=
    funext fun i ↦ by simp
  rw [hcast, List.concat_eq_append, ← Multiset.coe_add, add_comm, symPad_apply, Sym.coe_cons,
    ← Multiset.singleton_add, Sym.coe_ofFn]
  rfl

/-- Basepoint stabilization `symPad e : Sym X n → Sym X (n + 1)` is injective. -/
theorem symPad_injective {X : Type*} (e : X) (n : ℕ) :
    Function.Injective (symPad e : Sym X n → Sym X (n + 1)) :=
  fun s t h ↦ (Sym.cons_inj_right e s t).mp h

/-- Basepoint stabilization `symPad e : Sym X n → Sym X (n + 1)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_symPad {X : Type*} [TopologicalSpace X] (e : X) {n : ℕ} :
    Continuous (symPad e : Sym X n → Sym X (n + 1)) :=
  Sym.continuous_cons e

/-- Over a `T₁` space `X`, `symPad e : Sym X n → Sym X (n + 1)` is a closed embedding. -/
theorem isClosedEmbedding_symPad {X : Type*} [TopologicalSpace X] [T1Space X] (e : X) {n : ℕ} :
    Topology.IsClosedEmbedding (symPad e : Sym X n → Sym X (n + 1)) :=
  Sym.isClosedEmbedding_cons e

/-- Iterated basepoint padding `Sym X m → Sym X N` for `h : m ≤ N`, adding `N - m` copies of `e`. -/
def symPadIter {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (s : Sym X m) : Sym X N :=
  Sym.cast (Nat.add_sub_of_le h) (s.append (Sym.replicate (N - m) e))

/-- Definitional unfolding of `symPadIter`. -/
theorem symPadIter_def {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (s : Sym X m) :
    symPadIter e h s = Sym.cast (Nat.add_sub_of_le h) (s.append (Sym.replicate (N - m) e)) := rfl

/-- The underlying multiset of `symPadIter e h s` adds `N - m` copies of `e` to `s`. -/
@[simp, grind =]
theorem coe_symPadIter {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (s : Sym X m) :
    (symPadIter e h s : Multiset X) = (s : Multiset X) + Multiset.replicate (N - m) e := by
  rw [symPadIter, Sym.coe_cast, Sym.coe_append, Sym.coe_replicate]

/-- Padding `s : Sym X m` to the same length `m` returns `s`. -/
@[simp, grind =]
theorem symPadIter_rfl {X : Type*} (e : X) {m : ℕ} (h : m ≤ m) (s : Sym X m) :
    symPadIter e h s = s :=
  Sym.coe_injective (by simp)

/-- Padding to `N + 1` equals applying `symPad e` after padding to `N`. -/
theorem symPadIter_succ {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (s : Sym X m) :
    symPadIter e (Nat.le_succ_of_le h) s = symPad e (symPadIter e h s) := by
  apply Sym.coe_injective
  rw [coe_symPadIter, Nat.succ_sub h, Multiset.replicate_succ, symPad_apply, Sym.coe_cons,
    coe_symPadIter, ← Multiset.singleton_add, ← Multiset.singleton_add]
  ac_rfl

/-- Padding `symPad e s` to length `N` agrees with padding `s` directly to length `N`. -/
theorem symPadIter_symPad {X : Type*} (e : X) {m N : ℕ} (h : m + 1 ≤ N) (s : Sym X m) :
    symPadIter e h (symPad e s) = symPadIter e (Nat.le_of_succ_le h) s := by
  apply Sym.coe_injective
  have hsub : N - m = 1 + (N - (m + 1)) := by omega
  rw [coe_symPadIter, symPad_apply, Sym.coe_cons, coe_symPadIter, hsub, Multiset.replicate_add,
    Multiset.replicate_one, ← Multiset.singleton_add]
  ac_rfl

/-- Iterated basepoint padding is functorial under composition of inequalities `k ≤ m ≤ N`. -/
theorem symPadIter_trans {X : Type*} (e : X) {k m N : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ N)
    (s : Sym X k) : symPadIter e h₂ (symPadIter e h₁ s) = symPadIter e (h₁.trans h₂) s := by
  apply Sym.coe_injective
  have hsub : (m - k) + (N - m) = N - k := by omega
  rw [coe_symPadIter, coe_symPadIter, coe_symPadIter, add_assoc, ← Multiset.replicate_add, hsub]

/-- Iterated basepoint padding `symPadIter e h : Sym X m → Sym X N` is injective. -/
theorem symPadIter_injective {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) :
    Function.Injective (symPadIter e h : Sym X m → Sym X N) := fun _ _ hst ↦ by
  have hcoe := congrArg (fun u : Sym X N ↦ (u : Multiset X)) hst
  simp only [coe_symPadIter, add_left_inj] at hcoe
  exact Sym.coe_injective hcoe

private theorem cast_ofFn_eq {X : Type*} {M N : ℕ} (hMN : M = N) (g : Fin M → X) :
    Sym.cast hMN (Sym.ofFn g) = Sym.ofFn (g ∘ Fin.cast hMN.symm) := by subst hMN; rfl

/-- On an ordered `m`-tuple `f : Fin m → X`, `symPadIter e h (Sym.ofFn f)` is represented by the
padded `N`-tuple sending `i < m` to `f ⟨i, hi⟩` and `i ≥ m` to `e`. -/
theorem symPadIter_ofFn {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (f : Fin m → X) :
    symPadIter e h (Sym.ofFn f) =
      Sym.ofFn (fun i : Fin N ↦ if hi : (i : ℕ) < m then f ⟨i, hi⟩ else e) := by
  let padFn : Fin (N - m) → X := fun _ ↦ e
  rw [symPadIter, PaperLib.Sym.replicate_eq_ofFn, ← Sym.ofFn_fin_append, cast_ofFn_eq]
  congr 1; funext i; simp only [Function.comp_apply]
  split_ifs with hi
  · have hcast : Fin.cast (Nat.add_sub_of_le h).symm i = Fin.castAdd (N - m) ⟨i.1, hi⟩ := by
      ext; rfl
    rw [hcast, Fin.append_left]
  · let k : Fin (N - m) := ⟨(i : ℕ) - m, by omega⟩
    have hcast : Fin.cast (Nat.add_sub_of_le h).symm i = Fin.natAdd m k := by
      ext; simp only [Fin.val_cast, Fin.val_natAdd, k]; omega
    rw [hcast, Fin.append_right]

/-- Iterated basepoint padding `symPadIter e h : Sym X m → Sym X N` is continuous. -/
@[continuity, fun_prop]
theorem continuous_symPadIter {X : Type*} [TopologicalSpace X] (e : X) {m N : ℕ} (h : m ≤ N) :
    Continuous (symPadIter e h : Sym X m → Sym X N) := by
  have hc : Continuous (fun _ : Sym X m ↦ Sym.replicate (N - m) e) := continuous_const
  have heq : (symPadIter e h : Sym X m → Sym X N) =
      ⇑(PaperLib.Sym.castHomeomorph (Nat.add_sub_of_le h)) ∘
        (fun p : Sym X m × Sym X (N - m) ↦ p.1.append p.2) ∘
        (fun s : Sym X m ↦ (id s, Sym.replicate (N - m) e)) := by
    funext s
    dsimp only [Function.comp_apply, id_eq]
    rw [symPadIter_def, PaperLib.Sym.castHomeomorph_apply]
  rw [heq]
  exact (PaperLib.Sym.castHomeomorph (Nat.add_sub_of_le h)).continuous.comp
    (Sym.continuous_append.comp (continuous_id.prodMk hc))

/-- Over a `T₁` space `X`, `symPadIter e h : Sym X m → Sym X N` is a closed embedding. -/
theorem isClosedEmbedding_symPadIter {X : Type*} [TopologicalSpace X] [T1Space X] (e : X)
    {m N : ℕ} (h : m ≤ N) : Topology.IsClosedEmbedding (symPadIter e h : Sym X m → Sym X N) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    have hid : (symPadIter e (Nat.le_add_right m 0) : Sym X m → Sym X (m + 0)) = id :=
      funext (symPadIter_rfl e (Nat.le_add_right m 0))
    exact hid ▸ Topology.IsClosedEmbedding.id
  | succ d ih =>
    have hstep : (symPadIter e (Nat.le_add_right m (d + 1)) : Sym X m → Sym X (m + (d + 1))) =
        (symPad e : Sym X (m + d) → Sym X (m + d + 1)) ∘ symPadIter e (Nat.le_add_right m d) :=
      funext (symPadIter_succ e (Nat.le_add_right m d))
    exact hstep ▸ (isClosedEmbedding_symPad e).comp (ih (Nat.le_add_right m d))

/-- Off the basepoint `e`, `symPadIter e h s` preserves element multiplicities. -/
theorem count_coe_symPadIter_of_ne {X : Type*} [DecidableEq X] (e : X) {x : X} (hx : x ≠ e)
    {m N : ℕ} (h : m ≤ N) (s : Sym X m) :
    Multiset.count x (symPadIter e h s : Multiset X) = Multiset.count x (s : Multiset X) := by
  rw [coe_symPadIter, Multiset.count_add, Multiset.count_replicate, ite_eq_right hx.symm, add_zero]

private theorem filter_ne_symPadIter {X : Type*} [DecidableEq X] (e : X) {m N : ℕ} (h : m ≤ N)
    (s : Sym X m) :
    (symPadIter e h s : Multiset X).filter (· ≠ e) = (s : Multiset X).filter (· ≠ e) := by
  have hrep : (Multiset.replicate (N - m) e).filter (· ≠ e) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ha hne ↦ hne (Multiset.eq_of_mem_replicate ha)
  rw [coe_symPadIter, Multiset.filter_add, hrep, add_zero]

private theorem eq_filter_ne_add_replicate {X : Type*} [DecidableEq X] (e : X) (M : Multiset X) :
    M = M.filter (· ≠ e) + Multiset.replicate (Multiset.count e M) e := by
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hx : x = e
  · subst hx; simp
  · rw [ite_eq_left hx, ite_eq_right (Ne.symm hx), add_zero]

/-- Two unordered tuples agree after basepoint padding to `N` iff their off-`e` filters agree. -/
theorem symPadIter_eq_symPadIter_iff_filter {X : Type*} [DecidableEq X] (e : X)
    {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) {s : Sym X m} {t : Sym X n} :
    symPadIter e hm s = symPadIter e hn t ↔
      (s : Multiset X).filter (· ≠ e) = (t : Multiset X).filter (· ≠ e) := by
  refine ⟨fun h ↦ ?_, fun hfilt ↦ Sym.coe_injective ?_⟩
  · simpa only [filter_ne_symPadIter] using
      congrArg (fun u : Sym X N ↦ (u : Multiset X).filter (· ≠ e)) h
  · let M₁ : Multiset X := (symPadIter e hm s : Multiset X)
    let M₂ : Multiset X := (symPadIter e hn t : Multiset X)
    have hM₁ : M₁.filter (· ≠ e) = (s : Multiset X).filter (· ≠ e) := filter_ne_symPadIter e hm s
    have hM₂ : M₂.filter (· ≠ e) = (t : Multiset X).filter (· ≠ e) := filter_ne_symPadIter e hn t
    have hcard₁ : M₁.card = (M₁.filter (· ≠ e)).card + Multiset.count e M₁ := by
      conv_lhs => rw [eq_filter_ne_add_replicate e M₁]
      rw [Multiset.card_add, Multiset.card_replicate]
    have hcard₂ : M₂.card = (M₂.filter (· ≠ e)).card + Multiset.count e M₂ := by
      conv_lhs => rw [eq_filter_ne_add_replicate e M₂]
      rw [Multiset.card_add, Multiset.card_replicate]
    have hc : Multiset.count e M₁ = Multiset.count e M₂ := by
      have hc₁ : M₁.card = N := (symPadIter e hm s).2
      have hc₂ : M₂.card = N := (symPadIter e hn t).2
      have hfc : (M₁.filter (· ≠ e)).card = (M₂.filter (· ≠ e)).card := by rw [hM₁, hM₂, hfilt]
      omega
    calc
      M₁ = M₁.filter (· ≠ e) + Multiset.replicate (Multiset.count e M₁) e :=
        eq_filter_ne_add_replicate e M₁
      _ = M₂.filter (· ≠ e) + Multiset.replicate (Multiset.count e M₂) e := by
        rw [hM₁, hM₂, hfilt, hc]
      _ = M₂ := (eq_filter_ne_add_replicate e M₂).symm

/-- Two unordered tuples agree after basepoint padding to `N` iff their counts agree off `e`. -/
theorem symPadIter_eq_symPadIter_iff_count {X : Type*} [DecidableEq X] (e : X)
    {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) {s : Sym X m} {t : Sym X n} :
    symPadIter e hm s = symPadIter e hn t ↔
      ∀ x ≠ e, Multiset.count x (s : Multiset X) = Multiset.count x (t : Multiset X) := by
  rw [symPadIter_eq_symPadIter_iff_filter]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Multiset.ext.mpr fun x ↦ ?_⟩
  · simpa only [Multiset.count_filter, ite_eq_left hx] using congrArg (Multiset.count x) h
  · simp only [Multiset.count_filter]; split_ifs with hx <;> [exact h x hx; rfl]

/-! ### Direct-limit pointed multiset monoid -/

/-- Direct-limit equivalence relation on `Σ n : ℕ, Sym X n` identifying tuples equal after padding.
-/
def symDirectLimitSetoid (X : Type*) (e : X) : Setoid (Σ n : ℕ, Sym X n) where
  r p q := symPadIter e (Nat.le_add_right p.1 q.1) p.2 = symPadIter e (Nat.le_add_left q.1 p.1) q.2
  iseqv := by
    classical
    exact ⟨fun _ ↦ (symPadIter_eq_symPadIter_iff_filter e _ _).mpr rfl,
      fun hpq ↦ (symPadIter_eq_symPadIter_iff_filter e _ _).mpr
        ((symPadIter_eq_symPadIter_iff_filter e _ _).mp hpq).symm,
      fun hpq hqr ↦ (symPadIter_eq_symPadIter_iff_filter e _ _).mpr
        (((symPadIter_eq_symPadIter_iff_filter e _ _).mp hpq).trans
          ((symPadIter_eq_symPadIter_iff_filter e _ _).mp hqr))⟩

/-- Definitional unfolding of the relation of `symDirectLimitSetoid`. -/
theorem symDirectLimitSetoid_rel_iff {X : Type*} (e : X) {p q : Σ n : ℕ, Sym X n} :
    (symDirectLimitSetoid X e).r p q ↔
      symPadIter e (Nat.le_add_right p.1 q.1) p.2 =
        symPadIter e (Nat.le_add_left q.1 p.1) q.2 := Iff.rfl

/-- Pointed multiset carrier over `(X, e)` as the colimit of `Sym X n` along `symPad e`. -/
def PointedMultiset (X : Type*) (e : X) : Type _ := Quotient (symDirectLimitSetoid X e)

/-- Definitional unfolding of `PointedMultiset`. -/
theorem PointedMultiset_def (X : Type*) (e : X) :
    PointedMultiset X e = Quotient (symDirectLimitSetoid X e) := rfl

/-- Canonical inclusion `Sym X n → PointedMultiset X e`. -/
def inclSym {X : Type*} (e : X) (n : ℕ) (s : Sym X n) : PointedMultiset X e :=
  Quotient.mk (symDirectLimitSetoid X e) ⟨n, s⟩

/-- Definitional unfolding of `inclSym`. -/
theorem inclSym_def {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    inclSym e n s = Quotient.mk (symDirectLimitSetoid X e) ⟨n, s⟩ := rfl

/-- `inclSym e m s = inclSym e n t` iff `s` and `t` agree after padding to `m + n`. -/
theorem inclSym_eq_inclSym_iff_add {X : Type*} {e : X} {m n : ℕ} {s : Sym X m} {t : Sym X n} :
    inclSym e m s = inclSym e n t ↔
      symPadIter e (Nat.le_add_right m n) s = symPadIter e (Nat.le_add_left n m) t :=
  Quotient.eq (r := symDirectLimitSetoid X e)

/-- `inclSym e m s = inclSym e n t` iff `s` and `t` agree after padding to every `N ≥ m, n`. -/
theorem inclSym_eq_inclSym_iff {X : Type*} {e : X} {m n : ℕ} {s : Sym X m} {t : Sym X n} :
    inclSym e m s = inclSym e n t ↔
      ∀ N (hm : m ≤ N) (hn : n ≤ N), symPadIter e hm s = symPadIter e hn t := by
  classical
  rw [inclSym_eq_inclSym_iff_add, symPadIter_eq_symPadIter_iff_filter]
  exact ⟨fun h _ hm hn ↦ (symPadIter_eq_symPadIter_iff_filter e hm hn).mpr h, fun h ↦
    (symPadIter_eq_symPadIter_iff_filter e (Nat.le_add_right m n) (Nat.le_add_left n m)).mp
      (h (m + n) (Nat.le_add_right m n) (Nat.le_add_left n m))⟩

/-- Every canonical inclusion `inclSym e n : Sym X n → PointedMultiset X e` is injective. -/
theorem inclSym_injective {X : Type*} (e : X) (n : ℕ) :
    Function.Injective (inclSym e n) := fun _ _ h ↦ by
  simpa only [symPadIter_rfl] using (inclSym_eq_inclSym_iff.mp h) n (le_refl n) (le_refl n)

/-- Adjoining `e` via `Sym.cons` leaves the pointed multiset unchanged. -/
@[simp, grind =]
theorem inclSym_cons_base {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    inclSym e (n + 1) (e ::ₛ s) = inclSym e n s :=
  inclSym_eq_inclSym_iff.mpr fun _ hm _ ↦ symPadIter_symPad e hm s

/-- Basepoint stabilization `symPad e` commutes with `inclSym`. -/
@[grind =]
theorem inclSym_symPad {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    inclSym e (n + 1) (symPad e s) = inclSym e n s := inclSym_cons_base e n s

/-- Iterated basepoint padding `symPadIter e h` commutes with `inclSym`. -/
@[simp, grind =]
theorem inclSym_symPadIter {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (s : Sym X m) :
    inclSym e N (symPadIter e h s) = inclSym e m s :=
  inclSym_eq_inclSym_iff.mpr fun _ hN _ ↦ symPadIter_trans e h hN s

/-- Every element of `PointedMultiset X e` lies in `Set.range (inclSym e n)` for some `n : ℕ`. -/
theorem exists_inclSym {X : Type*} {e : X} (u : PointedMultiset X e) :
    ∃ (n : ℕ) (s : Sym X n), inclSym e n s = u :=
  Quotient.inductionOn u fun p ↦ ⟨p.1, p.2, rfl⟩

/-- The images `Set.range (inclSym e n)` form an increasing sequence of subsets. -/
theorem range_inclSym_mono {X : Type*} (e : X) :
    Monotone (fun n : ℕ ↦ Set.range (inclSym e n)) := by
  rintro m n hmn _ ⟨s, rfl⟩
  exact ⟨symPadIter e hmn s, inclSym_symPadIter e hmn s⟩

/-- `PointedMultiset X e` is the union of `Set.range (inclSym e (n + 1))` over `n : ℕ`. -/
theorem iUnion_range_inclSym_pos {X : Type*} (e : X) :
    (⋃ n : ℕ, Set.range (inclSym e (n + 1))) = Set.univ := by
  refine Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨n, s, rfl⟩ := exists_inclSym u
  rcases n with _ | k
  · exact ⟨0, symPad e s, inclSym_symPad e 0 s⟩
  · exact ⟨k, s, rfl⟩

/-! ### Multiplicity, reduced representative, and monoid structure -/

/-- Canonical basepoint-free multiset underlying `u : PointedMultiset X e`. -/
noncomputable def reducedMultiset {X : Type*} {e : X} (u : PointedMultiset X e) : Multiset X :=
  Quotient.liftOn u
    (fun p ↦ @Multiset.filter X (· ≠ e)
      (fun x ↦ @instDecidableNot _ (Classical.decEq X x e)) (p.2 : Multiset X))
    fun p q hpq ↦
      @symPadIter_eq_symPadIter_iff_filter X (Classical.decEq X) e p.1 q.1 (p.1 + q.1)
        (Nat.le_add_right p.1 q.1) (Nat.le_add_left q.1 p.1) p.2 q.2 |>.mp hpq

/-- On `inclSym e n s`, `reducedMultiset` filters out all occurrences of `e`. -/
@[simp, grind =]
theorem reducedMultiset_inclSym {X : Type*} [DecidableEq X] {e : X} (n : ℕ) (s : Sym X n) :
    reducedMultiset (inclSym e n s) = (s : Multiset X).filter (· ≠ e) := by
  let dp : DecidablePred (· ≠ e) := fun x ↦ @instDecidableNot _ (Classical.decEq X x e)
  change @Multiset.filter X (· ≠ e) dp (s : Multiset X) = _
  congr 1

/-- Multiplicity of `x : X` in `u : PointedMultiset X e` (`0` at `e`, count of `x` off `e`). -/
noncomputable def multiplicity {X : Type*} {e : X} (u : PointedMultiset X e) (x : X) : ℕ :=
  @Multiset.count X (Classical.decEq X) x (reducedMultiset u)

/-- Definitional unfolding of `multiplicity`. -/
theorem multiplicity_def {X : Type*} {e : X} (u : PointedMultiset X e) (x : X) :
    multiplicity u x = @Multiset.count X (Classical.decEq X) x (reducedMultiset u) := rfl

/-- The multiplicity of the basepoint `e` in `u : PointedMultiset X e` is `0`. -/
@[simp, grind =]
theorem multiplicity_base {X : Type*} {e : X} (u : PointedMultiset X e) :
    multiplicity u e = 0 := by
  classical
  obtain ⟨n, s, rfl⟩ := exists_inclSym u
  rw [multiplicity, Subsingleton.elim (Classical.decEq X) inferInstance, reducedMultiset_inclSym,
    Multiset.count_filter, ite_eq_right (not_not.mpr rfl)]

/-- At `x ≠ e`, the multiplicity of `x` in `inclSym e n s` equals its multiset count in `s`. -/
@[simp, grind =]
theorem multiplicity_inclSym_of_ne {X : Type*} [inst : DecidableEq X] {e x : X} (hx : x ≠ e)
    (n : ℕ) (s : Sym X n) :
    multiplicity (inclSym e n s) x = Multiset.count x (s : Multiset X) := by
  rw [multiplicity, Subsingleton.elim (Classical.decEq X) inst, reducedMultiset_inclSym,
    Multiset.count_filter, ite_eq_left hx]

/-- Extensionality for `PointedMultiset X e` via multiplicities away from `e`. -/
theorem PointedMultiset.ext_multiplicity {X : Type*} {e : X} {u v : PointedMultiset X e}
    (h : ∀ x ≠ e, multiplicity u x = multiplicity v x) : u = v := by
  classical
  obtain ⟨m, s, rfl⟩ := exists_inclSym u; obtain ⟨n, t, rfl⟩ := exists_inclSym v
  rw [inclSym_eq_inclSym_iff_add, symPadIter_eq_symPadIter_iff_count]
  exact fun x hx ↦ by simpa only [multiplicity_inclSym_of_ne hx] using h x hx

/-- Total number of non-basepoint entries of `u : PointedMultiset X e`. -/
noncomputable def nonBaseCount {X : Type*} {e : X} (u : PointedMultiset X e) : ℕ :=
  Multiset.card (reducedMultiset u)

/-- Canonical reduced symmetric-power representative of `u : PointedMultiset X e` with no `e`. -/
noncomputable def reducedSym {X : Type*} {e : X} (u : PointedMultiset X e) :
    Sym X (nonBaseCount u) := Sym.mk (reducedMultiset u) rfl

/-- Every entry of `reducedSym u` is distinct from `e`. -/
theorem forall_mem_reducedSym_ne {X : Type*} {e : X} {u : PointedMultiset X e} :
    ∀ x ∈ reducedSym u, x ≠ e := by
  classical
  obtain ⟨n, s, rfl⟩ := exists_inclSym u
  intro x hx
  have hmem : x ∈ reducedMultiset (inclSym e n s) := Sym.mem_coe.mpr hx
  rw [reducedMultiset_inclSym, Multiset.mem_filter] at hmem
  exact hmem.2

/-- Including `reducedSym u` into `PointedMultiset X e` recovers `u`. -/
@[simp, grind =]
theorem inclSym_reducedSym {X : Type*} {e : X} (u : PointedMultiset X e) :
    inclSym e (nonBaseCount u) (reducedSym u) = u := by
  classical
  obtain ⟨n, s, rfl⟩ := exists_inclSym u
  apply PointedMultiset.ext_multiplicity
  intro x hx
  rw [multiplicity_inclSym_of_ne hx, multiplicity_inclSym_of_ne hx]
  change Multiset.count x (reducedMultiset (inclSym e n s)) = Multiset.count x (s : Multiset X)
  rw [reducedMultiset_inclSym, Multiset.count_filter, ite_eq_left hx]

/-- If `s : Sym X n` contains no copy of `e`, then `nonBaseCount (inclSym e n s) = n`. -/
@[simp, grind =]
theorem nonBaseCount_inclSym_of_forall_ne {X : Type*} {e : X} {n : ℕ} {s : Sym X n}
    (hs : ∀ x ∈ s, x ≠ e) : nonBaseCount (inclSym e n s) = n := by
  classical
  rw [nonBaseCount, reducedMultiset_inclSym,
    Multiset.filter_eq_self.mpr fun x hx ↦ hs x (Sym.mem_coe.mp hx)]
  exact s.2

/-- `u ∈ Set.range (inclSym e n)` if and only if `nonBaseCount u ≤ n`. -/
theorem mem_range_inclSym_iff {X : Type*} {e : X} {u : PointedMultiset X e} {n : ℕ} :
    u ∈ Set.range (inclSym e n) ↔ nonBaseCount u ≤ n := by
  classical
  refine ⟨?_, fun h ↦ ⟨symPadIter e h (reducedSym u),
    (inclSym_symPadIter e h (reducedSym u)).trans (inclSym_reducedSym u)⟩⟩
  rintro ⟨s, rfl⟩
  rw [nonBaseCount, reducedMultiset_inclSym]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq s.2

/-- Zero pointed multiset `[e]` in `PointedMultiset X e`. -/
instance instZeroPointedMultiset {X : Type*} {e : X} : Zero (PointedMultiset X e) where
  zero := inclSym e 0 Sym.nil

/-- Addition of pointed multisets induced by `Sym.append`. -/
instance instAddPointedMultiset {X : Type*} {e : X} : Add (PointedMultiset X e) where
  add u v := Quotient.liftOn₂ u v (fun p q ↦ inclSym e (p.1 + q.1) (p.2.append q.2))
    fun p₁ q₁ p₂ q₂ hp hq ↦ by
      classical
      apply PointedMultiset.ext_multiplicity
      intro x hx
      have hp' := (symPadIter_eq_symPadIter_iff_count e _ _).mp hp x hx
      have hq' := (symPadIter_eq_symPadIter_iff_count e _ _).mp hq x hx
      simp only [multiplicity_inclSym_of_ne hx, Sym.coe_append, Multiset.count_add, hp', hq']

/-- Additive commutative monoid structure on `PointedMultiset X e` induced by `Sym.append`. -/
instance instAddCommMonoidPointedMultiset {X : Type*} {e : X} :
    AddCommMonoid (PointedMultiset X e) where
  zero := 0
  add := (· + ·)
  add_assoc u v w := by
    classical
    obtain ⟨m, s, rfl⟩ := exists_inclSym u
    obtain ⟨n, t, rfl⟩ := exists_inclSym v
    obtain ⟨k, r, rfl⟩ := exists_inclSym w
    apply PointedMultiset.ext_multiplicity; intro x hx
    change multiplicity (inclSym e (m + n + k) ((s.append t).append r)) x =
      multiplicity (inclSym e (m + (n + k)) (s.append (t.append r))) x
    simp only [multiplicity_inclSym_of_ne hx, Sym.coe_append, Multiset.count_add, add_assoc]
  zero_add u := by
    classical
    obtain ⟨n, s, rfl⟩ := exists_inclSym u
    apply PointedMultiset.ext_multiplicity; intro x hx
    change multiplicity (inclSym e (0 + n) (Sym.nil.append s)) x = multiplicity (inclSym e n s) x
    simp only [multiplicity_inclSym_of_ne hx, Sym.coe_append, Sym.coe_nil, zero_add]
  add_zero u := by
    classical
    obtain ⟨n, s, rfl⟩ := exists_inclSym u
    apply PointedMultiset.ext_multiplicity; intro x hx
    change multiplicity (inclSym e (n + 0) (s.append Sym.nil)) x = multiplicity (inclSym e n s) x
    simp only [multiplicity_inclSym_of_ne hx, Sym.coe_append, Sym.coe_nil, add_zero]
  add_comm u v := by
    classical
    obtain ⟨m, s, rfl⟩ := exists_inclSym u; obtain ⟨n, t, rfl⟩ := exists_inclSym v
    apply PointedMultiset.ext_multiplicity; intro x hx
    change multiplicity (inclSym e (m + n) (s.append t)) x =
      multiplicity (inclSym e (n + m) (t.append s)) x
    simp only [multiplicity_inclSym_of_ne hx, Sym.coe_append, Multiset.count_add, add_comm]
  nsmul := nsmulRec

/-- Adding two included symmetric-power elements concatenates them via `Sym.append`. -/
@[simp, grind =]
theorem inclSym_add {X : Type*} (e : X) (m n : ℕ) (s : Sym X m) (t : Sym X n) :
    inclSym e m s + inclSym e n t = inclSym e (m + n) (s.append t) := rfl

/-- Any `0`-tuple maps to `0` in `PointedMultiset X e`. -/
@[simp, grind =]
theorem inclSym_zero {X : Type*} (e : X) (s : Sym X 0) : inclSym e 0 s = 0 := by
  rw [Sym.eq_nil_of_card_zero s]; rfl

/-- Replicating `e` `n` times produces `0` in `PointedMultiset X e`. -/
@[simp, grind =]
theorem inclSym_replicate_base {X : Type*} (e : X) (n : ℕ) :
    inclSym e n (Sym.replicate n e) = 0 := by
  induction n with
  | zero => exact inclSym_zero e _
  | succ _ ih => rw [Sym.replicate_succ, inclSym_cons_base, ih]

/-- The zero pointed multiset has multiplicity `0` everywhere. -/
@[simp, grind =]
theorem multiplicity_zero {X : Type*} {e : X} (x : X) :
    multiplicity (0 : PointedMultiset X e) x = 0 := by
  classical
  by_cases hx : x = e
  · exact hx ▸ multiplicity_base 0
  · change multiplicity (inclSym e 0 Sym.nil) x = 0
    rw [multiplicity_inclSym_of_ne hx, Sym.coe_nil, Multiset.count_zero]

/-- Multiplicity is additive across `PointedMultiset X e`. -/
@[simp, grind =]
theorem multiplicity_add {X : Type*} {e : X} (u v : PointedMultiset X e) (x : X) :
    multiplicity (u + v) x = multiplicity u x + multiplicity v x := by
  classical
  by_cases hx : x = e
  · subst hx; simp only [multiplicity_base, add_zero]
  · obtain ⟨m, s, rfl⟩ := exists_inclSym u; obtain ⟨n, t, rfl⟩ := exists_inclSym v
    rw [inclSym_add, multiplicity_inclSym_of_ne hx, multiplicity_inclSym_of_ne hx,
      multiplicity_inclSym_of_ne hx, Sym.coe_append, Multiset.count_add]

/-- The zero pointed multiset has `0` non-basepoint entries. -/
@[simp, grind =]
theorem nonBaseCount_zero {X : Type*} {e : X} :
    nonBaseCount (0 : PointedMultiset X e) = 0 := by
  classical
  change nonBaseCount (inclSym e 0 Sym.nil) = 0
  rw [nonBaseCount, reducedMultiset_inclSym, Sym.coe_nil, Multiset.filter_zero, Multiset.card_zero]

/-- `nonBaseCount` is additive across `PointedMultiset X e`. -/
@[simp, grind =]
theorem nonBaseCount_add {X : Type*} {e : X} (u v : PointedMultiset X e) :
    nonBaseCount (u + v) = nonBaseCount u + nonBaseCount v := by
  classical
  obtain ⟨m, s, rfl⟩ := exists_inclSym u; obtain ⟨n, t, rfl⟩ := exists_inclSym v
  rw [inclSym_add, nonBaseCount, nonBaseCount, nonBaseCount, reducedMultiset_inclSym,
    reducedMultiset_inclSym, reducedMultiset_inclSym, Sym.coe_append, Multiset.filter_add,
    Multiset.card_add]

/-- Addition on `PointedMultiset X e` is cancellative. -/
instance instIsCancelAddPointedMultiset {X : Type*} {e : X} :
    IsCancelAdd (PointedMultiset X e) where
  add_left_cancel _ _ _ huv := PointedMultiset.ext_multiplicity fun x _ ↦
    Nat.add_left_cancel (by simpa only [multiplicity_add] using congrArg (multiplicity · x) huv)
  add_right_cancel _ _ _ huv := PointedMultiset.ext_multiplicity fun x _ ↦
    Nat.add_right_cancel (by simpa only [multiplicity_add] using congrArg (multiplicity · x) huv)

/-- Canonical singleton embedding `x ↦ [x]` of `X` into `PointedMultiset X e`. -/
def ofPoint {X : Type*} (e : X) (x : X) : PointedMultiset X e :=
  inclSym e 1 (Sym.replicate 1 x)

/-- Definitional unfolding of `ofPoint`. -/
theorem ofPoint_def {X : Type*} (e : X) (x : X) :
    ofPoint e x = inclSym e 1 (Sym.replicate 1 x) := rfl

/-- `ofPoint e` sends the basepoint `e` to `0`. -/
@[simp, grind =]
theorem ofPoint_base {X : Type*} (e : X) : ofPoint e e = 0 := inclSym_replicate_base e 1

/-- `ofPoint e : X → PointedMultiset X e` is injective. -/
theorem ofPoint_injective {X : Type*} (e : X) : Function.Injective (ofPoint e) :=
  (inclSym_injective e 1).comp (Sym.replicate_right_injective one_ne_zero)

/-- At `x ≠ e`, `ofPoint e x` has multiplicity `1` at `x`. -/
@[simp, grind =]
theorem multiplicity_ofPoint_self {X : Type*} {e x : X} (hx : x ≠ e) :
    multiplicity (ofPoint e x) x = 1 := by
  classical
  rw [ofPoint, multiplicity_inclSym_of_ne hx, Sym.coe_replicate, Multiset.count_replicate_self]

/-- At `y ≠ x`, `ofPoint e x` has multiplicity `0` at `y`. -/
@[simp, grind =]
theorem multiplicity_ofPoint_of_ne {X : Type*} {e x y : X} (hy : y ≠ x) :
    multiplicity (ofPoint e x) y = 0 := by
  classical
  by_cases hye : y = e
  · exact hye ▸ multiplicity_base _
  · rw [ofPoint, multiplicity_inclSym_of_ne hye, Sym.coe_replicate, Multiset.count_replicate,
      ite_eq_right hy.symm]

/-- Canonical additive monoid isomorphism identifying `PointedMultiset X e` with finitely supported
multiplicity functions `↥({e}ᶜ : Set X) →₀ ℕ` away from `e`. -/
noncomputable def pointedMultisetEquivFinsupp (X : Type*) (e : X) :
    PointedMultiset X e ≃+ (↥({e}ᶜ : Set X) →₀ ℕ) where
  toFun u := Finsupp.comapDomain Subtype.val
    (@Multiset.toFinsupp X (Classical.decEq X) (reducedMultiset u))
    (fun _ _ _ _ h ↦ Subtype.ext h)
  invFun f := inclSym e (Multiset.card (f.toMultiset.map Subtype.val))
    (Sym.mk (f.toMultiset.map Subtype.val) rfl)
  left_inv u := by
    classical
    apply PointedMultiset.ext_multiplicity; intro x hx
    let y : ↥({e}ᶜ : Set X) := ⟨x, hx⟩
    rw [multiplicity_inclSym_of_ne hx]
    dsimp only
    rw [Sym.coe_mk, Multiset.count_map_eq_count' Subtype.val _ Subtype.coe_injective y,
      Finsupp.count_toMultiset]
    rfl
  right_inv f := by
    classical
    ext y
    change multiplicity (inclSym e _ (Sym.mk (f.toMultiset.map Subtype.val) rfl)) y.1 = f y
    rw [multiplicity_inclSym_of_ne y.2]
    change Multiset.count y.1 (f.toMultiset.map Subtype.val) = f y
    rw [Multiset.count_map_eq_count' Subtype.val _ Subtype.coe_injective y,
      Finsupp.count_toMultiset]
  map_add' u v := Finsupp.ext fun y ↦ multiplicity_add u v y.1

/-- Evaluating `pointedMultisetEquivFinsupp X e u` at `y : ↥({e}ᶜ : Set X)` gives
`multiplicity u y.1`. -/
@[simp, grind =]
theorem pointedMultisetEquivFinsupp_apply {X : Type*} {e : X} (u : PointedMultiset X e)
    (y : ↥({e}ᶜ : Set X)) : pointedMultisetEquivFinsupp X e u y = multiplicity u y.1 := rfl

/-- At `x ≠ e`, the multiplicity of `(pointedMultisetEquivFinsupp X e).symm f` at `x` is
`f ⟨x, hx⟩`. -/
@[simp, grind =]
theorem multiplicity_pointedMultisetEquivFinsupp_symm_of_ne {X : Type*} {e : X}
    (f : ↥({e}ᶜ : Set X) →₀ ℕ) {x : X} (hx : x ≠ e) :
    multiplicity ((pointedMultisetEquivFinsupp X e).symm f) x = f ⟨x, hx⟩ := by
  have h := pointedMultisetEquivFinsupp_apply ((pointedMultisetEquivFinsupp X e).symm f) ⟨x, hx⟩
  rwa [AddEquiv.apply_symm_apply, eq_comm] at h

/-- `pointedMultisetEquivFinsupp` sends `ofPoint e x` (`x ≠ e`) to `Finsupp.single ⟨x, hx⟩ 1`. -/
@[simp, grind =]
theorem pointedMultisetEquivFinsupp_ofPoint_of_ne {X : Type*} {e x : X} (hx : x ≠ e) :
    pointedMultisetEquivFinsupp X e (ofPoint e x) = Finsupp.single ⟨x, hx⟩ 1 := by
  classical
  ext y
  rw [pointedMultisetEquivFinsupp_apply, Finsupp.single_apply]
  by_cases hyx : y = ⟨x, hx⟩
  · subst hyx; simp [multiplicity_ofPoint_self hx]
  · rw [multiplicity_ofPoint_of_ne (fun h ↦ hyx (Subtype.ext h)), ite_eq_right (Ne.symm hyx)]

/-- `(pointedMultisetEquivFinsupp X e).symm` sends `Finsupp.single y 1` to `ofPoint e y.1`. -/
@[simp, grind =]
theorem pointedMultisetEquivFinsupp_symm_single {X : Type*} {e : X} (y : ↥({e}ᶜ : Set X)) :
    (pointedMultisetEquivFinsupp X e).symm (Finsupp.single y 1) = ofPoint e y.1 :=
  (pointedMultisetEquivFinsupp X e).injective <| by
    rw [AddEquiv.apply_symm_apply, pointedMultisetEquivFinsupp_ofPoint_of_ne y.2]

/-! ### Topological infinite symmetric product $\mathrm{SP}(X)$ -/

/-- Direct-limit topology on `PointedMultiset X e` coinduced by `inclSym e n : Sym X n → _`. -/
@[instance_reducible]
def infiniteSymProdTopology (X : Type*) [TopologicalSpace X] (e : X) :
    TopologicalSpace (PointedMultiset X e) :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (inclSym e n) inferInstance

/-- Definitional unfolding of `infiniteSymProdTopology`. -/
theorem infiniteSymProdTopology_def (X : Type*) [TopologicalSpace X] (e : X) :
    infiniteSymProdTopology X e =
      ⨆ n : ℕ, TopologicalSpace.coinduced (inclSym e n) inferInstance := rfl

/-- `U` is open in `infiniteSymProdTopology X e` iff `inclSym e n ⁻¹' U` is open for all `n : ℕ`. -/
theorem isOpen_infiniteSymProdTopology_iff {X : Type*} [TopologicalSpace X] {e : X}
    {U : Set (PointedMultiset X e)} :
    @IsOpen (PointedMultiset X e) (infiniteSymProdTopology X e) U ↔
      ∀ n : ℕ, IsOpen (inclSym e n ⁻¹' U) := by
  rw [infiniteSymProdTopology, _root_.isOpen_iSup_iff]; rfl

/-- `C` is closed in `infiniteSymProdTopology X e` iff `inclSym e n ⁻¹' C` is closed for all `n`. -/
theorem isClosed_infiniteSymProdTopology_iff {X : Type*} [TopologicalSpace X] {e : X}
    {C : Set (PointedMultiset X e)} :
    @IsClosed (PointedMultiset X e) (infiniteSymProdTopology X e) C ↔
      ∀ n : ℕ, IsClosed (inclSym e n ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_infiniteSymProdTopology_iff, Set.preimage_compl]

private theorem coinduced_inclSym_mono {X : Type*} [TopologicalSpace X] (e : X) :
    Monotone (fun n : ℕ ↦ TopologicalSpace.coinduced (inclSym e n) inferInstance) := by
  intro m n hmn; dsimp only
  have hcomp : inclSym e m = inclSym e n ∘ symPadIter e hmn :=
    funext fun s ↦ (inclSym_symPadIter e hmn s).symm
  rw [hcomp, ← _root_.coinduced_compose]
  exact _root_.coinduced_mono
    (continuous_iff_coinduced_le.mp (continuous_symPadIter e hmn))

/-- Starting the direct limit at `n = 1` (`Sym X (n + 1)`) gives the same topology
`infiniteSymProdTopology X e`. -/
theorem infiniteSymProdTopology_eq_iSup_succ (X : Type*) [TopologicalSpace X] (e : X) :
    infiniteSymProdTopology X e =
      ⨆ n : ℕ, TopologicalSpace.coinduced (inclSym e (n + 1)) inferInstance := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦
    le_iSup (fun m : ℕ ↦ TopologicalSpace.coinduced (inclSym e m) inferInstance) (n + 1))
  rcases n with _ | k
  · exact (coinduced_inclSym_mono e (Nat.zero_le 1)).trans
      (le_iSup (fun k : ℕ ↦ TopologicalSpace.coinduced (inclSym e (k + 1)) inferInstance) 0)
  · exact le_iSup (fun m : ℕ ↦ TopologicalSpace.coinduced (inclSym e (m + 1)) inferInstance) k

/-- The Dold–Thom infinite symmetric product $\mathrm{SP}(X)$ of a pointed space `(X, e)`,
equipped with the direct-limit topology of `Sym X n`. -/
@[ext]
structure InfiniteSymProd (X : Type*) (e : X) where
  /-- The underlying pointed multiset in `PointedMultiset X e`. -/
  val : PointedMultiset X e

namespace InfiniteSymProd

/-- Additive commutative monoid structure on `InfiniteSymProd X e`. -/
instance instAddCommMonoid {X : Type*} {e : X} : AddCommMonoid (InfiniteSymProd X e) where
  zero := ⟨0⟩
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := InfiniteSymProd.ext (add_assoc u.val v.val w.val)
  zero_add u := InfiniteSymProd.ext (zero_add u.val)
  add_zero u := InfiniteSymProd.ext (add_zero u.val)
  add_comm u v := InfiniteSymProd.ext (add_comm u.val v.val)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := InfiniteSymProd.ext (zero_nsmul u.val)
  nsmul_succ n u := InfiniteSymProd.ext (succ_nsmul u.val n)

/-- Cancellative addition on `InfiniteSymProd X e`. -/
instance instIsCancelAdd {X : Type*} {e : X} : IsCancelAdd (InfiniteSymProd X e) where
  add_left_cancel _ _ _ h := InfiniteSymProd.ext (add_left_cancel (congrArg val h))
  add_right_cancel _ _ _ h := InfiniteSymProd.ext (add_right_cancel (congrArg val h))

/-- `(0 : InfiniteSymProd X e).val = 0`. -/
@[simp, grind =]
theorem val_zero {X : Type*} {e : X} : (0 : InfiniteSymProd X e).val = 0 := rfl

/-- `(u + v).val = u.val + v.val`. -/
@[simp, grind =]
theorem val_add {X : Type*} {e : X} (u v : InfiniteSymProd X e) : (u + v).val = u.val + v.val := rfl

/-- Canonical map `Sym X n → InfiniteSymProd X e`. -/
def ofSym {X : Type*} (e : X) (n : ℕ) (s : Sym X n) : InfiniteSymProd X e := ⟨inclSym e n s⟩

/-- Definitional unfolding of `InfiniteSymProd.ofSym`. -/
theorem ofSym_def {X : Type*} (e : X) (n : ℕ) (s : Sym X n) : ofSym e n s = ⟨inclSym e n s⟩ := rfl

/-- `(ofSym e n s).val = inclSym e n s`. -/
@[simp, grind =]
theorem val_ofSym {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    (ofSym e n s).val = inclSym e n s := rfl

/-- Every `ofSym e n : Sym X n → InfiniteSymProd X e` is injective. -/
theorem ofSym_injective {X : Type*} (e : X) (n : ℕ) : Function.Injective (ofSym e n) :=
  fun _ _ h ↦ inclSym_injective e n (congrArg val h)

/-- Adjoining `e` via `Sym.cons` leaves `ofSym` unchanged. -/
@[simp, grind =]
theorem ofSym_cons_base {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    ofSym e (n + 1) (e ::ₛ s) = ofSym e n s := InfiniteSymProd.ext (inclSym_cons_base e n s)

/-- Basepoint stabilization `symPad e` commutes with `ofSym`. -/
@[grind =]
theorem ofSym_symPad {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    ofSym e (n + 1) (symPad e s) = ofSym e n s := InfiniteSymProd.ext (inclSym_symPad e n s)

/-- Iterated basepoint padding `symPadIter e h` commutes with `ofSym`. -/
@[simp, grind =]
theorem ofSym_symPadIter {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (s : Sym X m) :
    ofSym e N (symPadIter e h s) = ofSym e m s := InfiniteSymProd.ext (inclSym_symPadIter e h s)

/-- Adding two `ofSym` elements concatenates them via `Sym.append`. -/
@[simp, grind =]
theorem ofSym_add {X : Type*} (e : X) (m n : ℕ) (s : Sym X m) (t : Sym X n) :
    ofSym e m s + ofSym e n t = ofSym e (m + n) (s.append t) := rfl

/-- The basepoint `[e]` of `InfiniteSymProd X e`. -/
def basepoint {X : Type*} {e : X} : InfiniteSymProd X e := ⟨0⟩

/-- Definitional unfolding of `InfiniteSymProd.basepoint`. -/
theorem basepoint_def {X : Type*} {e : X} : (basepoint : InfiniteSymProd X e) = ⟨0⟩ := rfl

/-- `(basepoint : InfiniteSymProd X e).val = 0`. -/
@[simp, grind =]
theorem val_basepoint {X : Type*} {e : X} : (basepoint : InfiniteSymProd X e).val = 0 := rfl

/-- `InfiniteSymProd.basepoint` coincides with `0`. -/
theorem basepoint_eq_zero {X : Type*} {e : X} : (basepoint : InfiniteSymProd X e) = 0 := rfl

/-- Replicating `e` `n` times in `Sym X n` maps to `InfiniteSymProd.basepoint`. -/
@[simp, grind =]
theorem ofSym_replicate_base {X : Type*} (e : X) (n : ℕ) :
    ofSym e n (Sym.replicate n e) = basepoint := InfiniteSymProd.ext (inclSym_replicate_base e n)

/-- Every element of `InfiniteSymProd X e` lies in `Set.range (ofSym e n)` for some `n : ℕ`. -/
theorem exists_ofSym {X : Type*} {e : X} (u : InfiniteSymProd X e) :
    ∃ (n : ℕ) (s : Sym X n), ofSym e n s = u :=
  let ⟨n, s, hs⟩ := exists_inclSym u.val; ⟨n, s, InfiniteSymProd.ext hs⟩

/-- `InfiniteSymProd X e` is the union of `Set.range (ofSym e (n + 1))` over `n : ℕ`. -/
theorem iUnion_range_ofSym_pos {X : Type*} (e : X) :
    (⋃ n : ℕ, Set.range (ofSym e (n + 1))) = Set.univ := by
  refine Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨n, s, rfl⟩ := exists_ofSym u
  rcases n with _ | k
  · exact ⟨0, symPad e s, ofSym_symPad e 0 s⟩
  · exact ⟨k, s, rfl⟩

/-- Direct-limit topology on `InfiniteSymProd X e`, transferred from `infiniteSymProdTopology X e`.
-/
instance instTopologicalSpace {X : Type*} [TopologicalSpace X] {e : X} :
    TopologicalSpace (InfiniteSymProd X e) :=
  TopologicalSpace.induced val (infiniteSymProdTopology X e)

/-- `U` is open in `InfiniteSymProd X e` iff `ofSym e n ⁻¹' U` is open in `Sym X n` for all `n`. -/
@[grind =]
theorem isOpen_iff {X : Type*} [TopologicalSpace X] {e : X} {U : Set (InfiniteSymProd X e)} :
    IsOpen U ↔ ∀ n : ℕ, IsOpen (ofSym e n ⁻¹' U) := by
  refine ⟨fun ⟨V, hV, hVU⟩ n ↦ hVU ▸ isOpen_infiniteSymProdTopology_iff.mp hV n, fun hU ↦ ?_⟩
  exact ⟨mk ⁻¹' U, isOpen_infiniteSymProdTopology_iff.mpr hU, Set.ext fun ⟨_⟩ ↦ Iff.rfl⟩

/-- `C` is closed in `InfiniteSymProd X e` iff `ofSym e n ⁻¹' C` is closed in `Sym X n` for all `n`.
-/
@[grind =]
theorem isClosed_iff {X : Type*} [TopologicalSpace X] {e : X} {C : Set (InfiniteSymProd X e)} :
    IsClosed C ↔ ∀ n : ℕ, IsClosed (ofSym e n ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

/-- Each canonical map `ofSym e n : Sym X n → InfiniteSymProd X e` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofSym {X : Type*} [TopologicalSpace X] (e : X) (n : ℕ) :
    Continuous (ofSym e n) :=
  continuous_def.mpr fun _ hU ↦ isOpen_iff.mp hU n

/-- Universal property of `InfiniteSymProd X e`: `f : InfiniteSymProd X e → Y` is continuous iff
`f ∘ ofSym e n` is continuous for every `n : ℕ`. -/
theorem continuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : X}
    {f : InfiniteSymProd X e → Y} :
    Continuous f ↔ ∀ n : ℕ, Continuous (f ∘ ofSym e n) :=
  ⟨fun hf n ↦ hf.comp (continuous_ofSym e n),
    fun hf ↦ continuous_def.mpr fun _ hU ↦ isOpen_iff.mpr fun n ↦ hU.preimage (hf n)⟩

/-- Over a `T₁` space `X`, each `ofSym e n : Sym X n → InfiniteSymProd X e` is a closed embedding.
-/
theorem isClosedEmbedding_ofSym {X : Type*} [TopologicalSpace X] [T1Space X] (e : X) (n : ℕ) :
    Topology.IsClosedEmbedding (ofSym e n) := by
  refine .of_continuous_injective_isClosedMap (continuous_ofSym e n) (ofSym_injective e n) ?_
  intro C hC; rw [isClosed_iff]; intro k
  rcases le_total n k with hnk | hkn
  · have hpre : ofSym e k ⁻¹' (ofSym e n '' C) = symPadIter e hnk '' C := by
      ext t
      refine ⟨fun ⟨s, hs, hst⟩ ↦ ?_,
        fun ⟨s, hs, hst⟩ ↦ ⟨s, hs, hst ▸ (ofSym_symPadIter e hnk s).symm⟩⟩
      exact ⟨s, hs, ofSym_injective e k ((ofSym_symPadIter e hnk s).trans hst)⟩
    exact hpre ▸ (isClosedEmbedding_symPadIter e hnk).isClosedMap C hC
  · have hpre : ofSym e k ⁻¹' (ofSym e n '' C) = symPadIter e hkn ⁻¹' C := by
      ext t
      refine ⟨?_, fun ht ↦ ⟨symPadIter e hkn t, ht, ofSym_symPadIter e hkn t⟩⟩
      rintro ⟨s, hs, hst⟩
      change symPadIter e hkn t ∈ C
      rwa [ofSym_injective e n ((ofSym_symPadIter e hkn t).trans hst.symm)]
    exact hpre ▸ hC.preimage (continuous_symPadIter e hkn)

end InfiniteSymProd

end Papers.arxiv_2510_10080
