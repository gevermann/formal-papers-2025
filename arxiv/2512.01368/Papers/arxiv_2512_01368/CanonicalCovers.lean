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

public import Papers.arxiv_2512_01368.TerminalComponent
public import Papers.arxiv_2512_01368.MinimalCovers
public import Papers.arxiv_2512_01368.SubsetCanonicity
public import Papers.arxiv_2512_01368.RegularityExamples

/-!
# Strongly Canonical Future and Fischer Covers (§4.2)

Formalization of §4.2 Theorems `\label{20-01-26m}` (`(\mathbb{K}'(Y), L_{\mathbb{K}'(Y)})`)
and `\label{20-01-26n}` (`(\mathbb{F}'(Y), L_{\mathbb{F}'(Y)})`), together with general
terminal-component and minimal-right-resolving variants and even-shift non-vacuity witnesses,
from Klaus Thomsen, *On the future cover of a sofic shift* (`arXiv:2512.01368` `v4`), under
standard Lean axioms.

## Main declarations

* **Future canonical cover (`\mathbb{K}'(Y)`)**: `futureCanonicalGraph`, `futureCanonicalLabelMap`,
  `futureCanonicalConjugacy`, `thm_20_01_26m`, and its uniqueness and
  functoriality API.
* **Fischer canonical cover (`\mathbb{F}'(Y)`)**: `fischerTerminalComponent`, `fischerCoverGraph`,
  `fischerCanonicalGraph`, `fischerCanonicalLabelMap`, `fischerCanonicalConjugacy`,
  `thm_20_01_26n`, `thm_20_01_26n_of_terminal`, and
  `thm_20_01_26n_of_minimal`.
* **Concrete non-vacuity witnesses**: `thm_20_01_26m_evenZeroShift_witness`,
  `thm_20_01_26n_evenZeroShift_witness`, and `thm_20_01_26n_of_minimal_evenZeroShift_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Function Set SymbolicDynamics.FullShift
open scoped Topology

universe u v u' v'

/-! ### 1. Subshift equality transport helpers -/

section SubshiftTransport

private def castSubshiftElem {A : Type*} [TopologicalSpace A] {S T : Subshift A ℤ}
    (h : S = T) (x : S) : T :=
  ⟨x.1, h ▸ x.2⟩

private theorem castSubshiftElem_apply {A : Type*} [TopologicalSpace A] {S T : Subshift A ℤ}
    (h : S = T) (x : S) : (castSubshiftElem h x : ℤ → A) = x.1 :=
  rfl

private theorem castSubshiftElem_symm {A : Type*} [TopologicalSpace A] {S T : Subshift A ℤ}
    (h : S = T) (x : S) : castSubshiftElem h.symm (castSubshiftElem h x) = x :=
  Subtype.ext rfl

private def subshiftEquivOfEq {A : Type*} [TopologicalSpace A] {S T : Subshift A ℤ}
    (h : S = T) : SubshiftEquiv S T :=
  SubshiftEquiv.ofEquiv
    ⟨castSubshiftElem h, castSubshiftElem h.symm,
      castSubshiftElem_symm h, castSubshiftElem_symm h.symm⟩
    (continuous_subtype_val.subtype_mk _)
    (continuous_subtype_val.subtype_mk _)
    fun _ _ ↦ Subtype.ext rfl

private def subshiftEquivConj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S Y : Subshift A ℤ} {T Z : Subshift B ℤ}
    (hS : S = Y) (hT : T = Z) (ψ : SubshiftEquiv Y Z) : SubshiftEquiv S T :=
  (subshiftEquivOfEq hS).trans (ψ.trans (subshiftEquivOfEq hT.symm))

private theorem coe_subshiftEquivConj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S Y : Subshift A ℤ} {T Z : Subshift B ℤ}
    (hS : S = Y) (hT : T = Z) (ψ : SubshiftEquiv Y Z) (s : S) :
    (subshiftEquivConj hS hT ψ s : ℤ → B) = (ψ (castSubshiftElem hS s) : ℤ → B) :=
  rfl

private theorem castSubshiftElem_subshiftEquivConj {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {S Y : Subshift A ℤ} {T Z : Subshift B ℤ}
    (hS : S = Y) (hT : T = Z) (ψ : SubshiftEquiv Y Z) (s : S) :
    castSubshiftElem hT (subshiftEquivConj hS hT ψ s) = ψ (castSubshiftElem hS s) :=
  Subtype.ext rfl

end SubshiftTransport

/-! ### 2. Future canonical cover `(\mathbb{K}'(Y),
  L_{\mathbb{K}'(Y)})` (`Thm. \label{20-01-26m}`) -/

section FutureCanonicalCover

/-- The future canonical cover `\mathbb{K}'(Y) := \mathbb{K}(Y)'` of a sofic shift `Y`. -/
abbrev futureCanonicalGraph {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :=
  canonicalSubsetGraph (futureCoverGraph (Y : Set (ℤ → A)))
    (futureCoverGraph_isRightResolving (Y : Set (ℤ → A)))

/-- `futureCanonicalGraph Y` is right-resolving. -/
theorem futureCanonicalGraph_isRightResolving {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (futureCanonicalGraph Y).IsRightResolving :=
  canonicalSubsetGraph_isRightResolving _ _

/-- `futureCanonicalGraph Y` is essential. -/
theorem futureCanonicalGraph_isEssential {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (futureCanonicalGraph Y).IsEssential :=
  canonicalSubsetGraph_isEssential _ _

/-- `futureCanonicalGraph Y` presents `Y`. -/
theorem futureCanonicalGraph_presentedShift {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (futureCanonicalGraph Y).presentedShift = Y :=
  (canonicalSubsetGraph_presentedShift _ _).trans (lemma_04_09_25f Y)

/-- Canonical factor map `L_{\mathbb{K}'(Y)} : X_{\mathbb{K}'(Y)} → Y`. -/
def futureCanonicalLabelMap {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (futureCanonicalGraph Y).edgeShift) : Y :=
  castSubshiftElem (lemma_04_09_25f Y)
    (canonicalLabelMap (futureCoverGraph (Y : Set (ℤ → A)))
      (futureCoverGraph_isRightResolving _) x)

theorem futureCanonicalLabelMap_def {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (futureCanonicalGraph Y).edgeShift) :
    (futureCanonicalLabelMap Y x : ℤ → A) =
      (canonicalLabelMap (futureCoverGraph (Y : Set (ℤ → A)))
        (futureCoverGraph_isRightResolving _) x : ℤ → A) := by
  rfl

@[simp, grind =] theorem coe_futureCanonicalLabelMap {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (futureCanonicalGraph Y).edgeShift) :
    (futureCanonicalLabelMap Y x : ℤ → A) =
      oneBlockCode (futureCanonicalGraph Y).label x.1 := by
  rw [futureCanonicalLabelMap_def, coe_canonicalLabelMap]

/-- `futureCanonicalLabelMap Y` is a factor map `X_{\mathbb{K}'(Y)} → Y`. -/
theorem isFactorMap_futureCanonicalLabelMap {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (futureCanonicalGraph Y).edgeShift.IsFactorMap Y (futureCanonicalLabelMap Y) :=
  (subshiftEquivOfEq (lemma_04_09_25f Y)).isFactorMap.comp
    (isFactorMap_canonicalLabelMap (futureCoverGraph (Y : Set (ℤ → A)))
      (futureCoverGraph_isRightResolving _))

/-- `futureCanonicalLabelMap Y` is right-closing. -/
theorem isRightClosing_futureCanonicalLabelMap {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : Subshift A ℤ)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (futureCanonicalGraph Y).edgeShift.IsRightClosing Y (futureCanonicalLabelMap Y) :=
  (futureCanonicalGraph_isRightResolving Y).isRightClosing_of_oneBlockCode
    (coe_futureCanonicalLabelMap Y)

private theorem futureCoverConjugacy_comm_presentedShift {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z)
    (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) :
    subshiftEquivConj (lemma_04_09_25f Y) (lemma_04_09_25f Z) ψ
        ((futureCoverGraph (Y : Set (ℤ → A))).labelMap x) =
      (futureCoverGraph (Z : Set (ℤ → B))).labelMap (futureCoverConjugacy hY hZ ψ x) := by
  refine Subtype.ext ?_
  rw [coe_subshiftEquivConj]
  have hY_lbl : castSubshiftElem (lemma_04_09_25f Y)
      ((futureCoverGraph (Y : Set (ℤ → A))).labelMap x) = futureCoverLabelMap Y x :=
    Subtype.ext (coe_futureCoverLabelMap_eq_labelMap Y x)
  rw [hY_lbl, ← futureCoverLabelMap_futureCoverConjugacy hY hZ ψ x]
  exact (coe_futureCoverLabelMap_eq_labelMap Z (futureCoverConjugacy hY hZ ψ x)).symm

/-- The canonical conjugacy `\psi_{\mathbb{K}'} : X_{\mathbb{K}'(Y)} ≃ X_{\mathbb{K}'(Z)}`
lifting `ψ : Y ≃ Z`. -/
def futureCanonicalConjugacy {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z) :
    SubshiftEquiv (futureCanonicalGraph Y).edgeShift (futureCanonicalGraph Z).edgeShift :=
  canonicalLiftEquiv (futureCoverGraph (Y : Set (ℤ → A))) (futureCoverGraph (Z : Set (ℤ → B)))
    (futureCoverGraph_isRightResolving _) (futureCoverGraph_isRightResolving _)
    (subshiftEquivConj (lemma_04_09_25f Y) (lemma_04_09_25f Z) ψ)
    (futureCoverConjugacy hY hZ ψ)
    (futureCoverConjugacy_comm_presentedShift hY hZ ψ)

@[simp, grind =] theorem futureCanonicalLabelMap_futureCanonicalConjugacy
    {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z) (x : (futureCanonicalGraph Y).edgeShift) :
    futureCanonicalLabelMap Z (futureCanonicalConjugacy hY hZ ψ x) =
      ψ (futureCanonicalLabelMap Y x) := by
  refine Subtype.ext ?_
  change (canonicalLabelMap (futureCoverGraph (Z : Set (ℤ → B)))
    (futureCoverGraph_isRightResolving _) (futureCanonicalConjugacy hY hZ ψ x) : ℤ → B) = _
  rw [futureCanonicalConjugacy, canonicalLabelMap_canonicalLiftEquiv, coe_subshiftEquivConj]
  rfl

/-- **Theorem 4.7**: every topological conjugacy `ψ : Y ≃ Z` between sofic
shifts lifts uniquely to a conjugacy `\psi_{\mathbb{K}'} : X_{\mathbb{K}'(Y)} ≃
X_{\mathbb{K}'(Z)}` making `L_{\mathbb{K}'(Z)} \circ \psi_{\mathbb{K}'} = \psi \circ
L_{\mathbb{K}'(Y)}` commute. -/
theorem thm_20_01_26m {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic) (ψ : SubshiftEquiv Y Z) :
    let _ := finite_futureCoverVertex hY
    let _ := finite_futureCoverVertex hZ
    ∃! ψK' : SubshiftEquiv (futureCanonicalGraph Y).edgeShift (futureCanonicalGraph Z).edgeShift,
      ∀ x : (futureCanonicalGraph Y).edgeShift,
        futureCanonicalLabelMap Z (ψK' x) = ψ (futureCanonicalLabelMap Y x) := by
  intro _ _
  let ψ' := subshiftEquivConj (lemma_04_09_25f Y) (lemma_04_09_25f Z) ψ
  obtain ⟨_, _, huniq⟩ := thm_31_10_25hx
    (futureCoverGraph (Y : Set (ℤ → A))) (futureCoverGraph (Z : Set (ℤ → B)))
    (futureCoverGraph_isRightResolving _) (futureCoverGraph_isRightResolving _)
    ψ' (futureCoverConjugacy hY hZ ψ) (futureCoverConjugacy_comm_presentedShift hY hZ ψ)
  refine ⟨futureCanonicalConjugacy hY hZ ψ,
    futureCanonicalLabelMap_futureCanonicalConjugacy hY hZ ψ, fun lam hlam ↦ ?_⟩
  have hlam' : ∀ x : (futureCanonicalGraph Y).edgeShift,
      canonicalLabelMap (futureCoverGraph (Z : Set (ℤ → B)))
          (futureCoverGraph_isRightResolving _) (lam x) =
        ψ' (canonicalLabelMap (futureCoverGraph (Y : Set (ℤ → A)))
          (futureCoverGraph_isRightResolving _) x) := fun x ↦ by
    refine Subtype.ext ?_
    have h1 := congrArg Subtype.val (hlam x)
    rw [coe_subshiftEquivConj]
    exact h1
  exact (huniq lam hlam').trans
    (huniq (futureCanonicalConjugacy hY hZ ψ) fun x ↦ by
      refine Subtype.ext ?_
      have h1 := congrArg Subtype.val
        (futureCanonicalLabelMap_futureCanonicalConjugacy hY hZ ψ x)
      rw [coe_subshiftEquivConj]
      exact h1).symm

/-- Uniqueness characterization of `futureCanonicalConjugacy`. -/
theorem futureCanonicalConjugacy_unique {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z)
    (ψK' : SubshiftEquiv (futureCanonicalGraph Y).edgeShift (futureCanonicalGraph Z).edgeShift)
    (hcomm : ∀ x : (futureCanonicalGraph Y).edgeShift,
      futureCanonicalLabelMap Z (ψK' x) = ψ (futureCanonicalLabelMap Y x)) :
    ψK' = futureCanonicalConjugacy hY hZ ψ := by
  obtain ⟨_, _, huniq⟩ := thm_20_01_26m hY hZ ψ
  exact (huniq ψK' hcomm).trans
    (huniq _ (futureCanonicalLabelMap_futureCanonicalConjugacy hY hZ ψ)).symm

/-- Functoriality on identity conjugacies: `(id_Y)_{\mathbb{K}'} = id`. -/
@[simp] theorem futureCanonicalConjugacy_refl {A : Type u}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    futureCanonicalConjugacy hY hY (SubshiftEquiv.refl Y) =
      SubshiftEquiv.refl (futureCanonicalGraph Y).edgeShift :=
  (futureCanonicalConjugacy_unique hY hY (SubshiftEquiv.refl Y)
    (SubshiftEquiv.refl _) fun _ ↦ rfl).symm

/-- Functoriality on inverses: `(ψ⁻¹)_{\mathbb{K}'} = (ψ_{\mathbb{K}'})⁻¹`. -/
@[simp] theorem futureCanonicalConjugacy_symm {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z) :
    futureCanonicalConjugacy hZ hY ψ.symm = (futureCanonicalConjugacy hY hZ ψ).symm := by
  symm
  refine futureCanonicalConjugacy_unique hZ hY ψ.symm
    (futureCanonicalConjugacy hY hZ ψ).symm fun z ↦ ?_
  apply EquivLike.injective ψ
  rw [ψ.apply_symm_apply, ← futureCanonicalLabelMap_futureCanonicalConjugacy hY hZ ψ,
    (futureCanonicalConjugacy hY hZ ψ).apply_symm_apply]

/-- Functoriality on composition: `(φ ∘ ψ)_{\mathbb{K}'} = φ_{\mathbb{K}'} ∘ ψ_{\mathbb{K}'}`. -/
theorem futureCanonicalConjugacy_trans {A : Type u} {B : Type v} {C : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ} {W : Subshift C ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic) (hW : W.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    [Finite (FutureCoverVertex (W : Set (ℤ → C)))]
    (ψ : SubshiftEquiv Y Z) (φ : SubshiftEquiv Z W) :
    futureCanonicalConjugacy hY hW (ψ.trans φ) =
      (futureCanonicalConjugacy hY hZ ψ).trans (futureCanonicalConjugacy hZ hW φ) := by
  symm
  refine futureCanonicalConjugacy_unique hY hW (ψ.trans φ)
    ((futureCanonicalConjugacy hY hZ ψ).trans (futureCanonicalConjugacy hZ hW φ)) fun x ↦ ?_
  simp [SubshiftEquiv.trans_apply]

end FutureCanonicalCover

/-! ### 3. Fischer canonical cover `(\mathbb{F}'(Y),
  L_{\mathbb{F}'(Y)})` (`Thm. \label{20-01-26n}`) -/

section FischerCanonicalCover

/-- The unique terminal component of `\mathbb{K}(Y)` for an irreducible sofic shift `Y`. -/
def fischerTerminalComponent {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible) :
    (futureCoverGraph (Y : Set (ℤ → A))).Component :=
  let _ := finite_futureCoverVertex hY
  Classical.choose (prop_29_09_25bx.{u, 0, 0} hY hY_irr).1.exists

/-- `fischerTerminalComponent hY hY_irr` is a terminal component of `\mathbb{K}(Y)`. -/
theorem fischerTerminalComponent_isTerminalComponent {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) :
    (futureCoverGraph (Y : Set (ℤ → A))).IsTerminalComponent
      (fischerTerminalComponent hY hY_irr) :=
  let _ := finite_futureCoverVertex hY
  Classical.choose_spec (prop_29_09_25bx.{u, 0, 0} hY hY_irr).1.exists

/-- The Fischer cover `\mathbb{F}(Y) := \mathbb{K}(Y)_C` of an irreducible sofic shift `Y`. -/
abbrev fischerCoverGraph {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible) :=
  (futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph (fischerTerminalComponent hY hY_irr)

/-- `fischerCoverGraph hY hY_irr` presents `Y`. -/
theorem fischerCoverGraph_presentedShift {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (fischerCoverGraph hY hY_irr).presentedShift = Y :=
  ((prop_29_09_25bx.{u, 0, 0} hY hY_irr).2 (fischerTerminalComponent hY hY_irr)
    (fischerTerminalComponent_isTerminalComponent hY hY_irr)).1

/-- `fischerCoverGraph hY hY_irr` is a minimal right-resolving presentation of `Y`. -/
theorem fischerCoverGraph_isMinimalRightResolvingPresentation {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) :
    let _ := finite_futureCoverVertex hY
    IsMinimalRightResolvingPresentation (fischerCoverGraph hY hY_irr) Y := by
  intro _
  exact ((prop_29_09_25bx.{u, 0, 0} hY hY_irr).2 (fischerTerminalComponent hY hY_irr)
    (fischerTerminalComponent_isTerminalComponent hY hY_irr)).2.1

/-- `fischerCoverGraph hY hY_irr` is right-resolving. -/
theorem fischerCoverGraph_isRightResolving {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) :
    (fischerCoverGraph hY hY_irr).IsRightResolving :=
  (futureCoverGraph_isRightResolving _).componentSubgraph _

/-- The Fischer canonical cover `\mathbb{F}'(Y) := \mathbb{F}(Y)'` of an irreducible sofic
shift `Y`. -/
abbrev fischerCanonicalGraph {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :=
  canonicalSubsetGraph (fischerCoverGraph hY hY_irr) (fischerCoverGraph_isRightResolving hY hY_irr)

/-- `fischerCanonicalGraph hY hY_irr` is right-resolving. -/
theorem fischerCanonicalGraph_isRightResolving {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (fischerCanonicalGraph hY hY_irr).IsRightResolving :=
  canonicalSubsetGraph_isRightResolving _ _

/-- `fischerCanonicalGraph hY hY_irr` is essential. -/
theorem fischerCanonicalGraph_isEssential {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (fischerCanonicalGraph hY hY_irr).IsEssential :=
  canonicalSubsetGraph_isEssential _ _

/-- `fischerCanonicalGraph hY hY_irr` presents `Y`. -/
theorem fischerCanonicalGraph_presentedShift {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (fischerCanonicalGraph hY hY_irr).presentedShift = Y :=
  (canonicalSubsetGraph_presentedShift _ _).trans (fischerCoverGraph_presentedShift hY hY_irr)

/-- Canonical factor map `L_{\mathbb{F}'(Y)} : X_{\mathbb{F}'(Y)} → Y`. -/
def fischerCanonicalLabelMap {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (fischerCanonicalGraph hY hY_irr).edgeShift) : Y :=
  castSubshiftElem (fischerCoverGraph_presentedShift hY hY_irr)
    (canonicalLabelMap (fischerCoverGraph hY hY_irr)
      (fischerCoverGraph_isRightResolving hY hY_irr) x)

theorem fischerCanonicalLabelMap_def {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (fischerCanonicalGraph hY hY_irr).edgeShift) :
    (fischerCanonicalLabelMap hY hY_irr x : ℤ → A) =
      (canonicalLabelMap (fischerCoverGraph hY hY_irr)
        (fischerCoverGraph_isRightResolving hY hY_irr) x : ℤ → A) := by
  rfl

@[simp, grind =] theorem coe_fischerCanonicalLabelMap {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (x : (fischerCanonicalGraph hY hY_irr).edgeShift) :
    (fischerCanonicalLabelMap hY hY_irr x : ℤ → A) =
      oneBlockCode (fischerCanonicalGraph hY hY_irr).label x.1 := by
  rw [fischerCanonicalLabelMap_def, coe_canonicalLabelMap]

/-- `fischerCanonicalLabelMap hY hY_irr` is a factor map `X_{\mathbb{F}'(Y)} → Y`. -/
theorem isFactorMap_fischerCanonicalLabelMap {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (fischerCanonicalGraph hY hY_irr).edgeShift.IsFactorMap Y
      (fischerCanonicalLabelMap hY hY_irr) :=
  (subshiftEquivOfEq (fischerCoverGraph_presentedShift hY hY_irr)).isFactorMap.comp
    (isFactorMap_canonicalLabelMap (fischerCoverGraph hY hY_irr)
      (fischerCoverGraph_isRightResolving hY hY_irr))

/-- `fischerCanonicalLabelMap hY hY_irr` is right-closing. -/
theorem isRightClosing_fischerCanonicalLabelMap {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    (hY_irr : Y.IsIrreducible) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (fischerCanonicalGraph hY hY_irr).edgeShift.IsRightClosing Y
      (fischerCanonicalLabelMap hY hY_irr) :=
  (fischerCanonicalGraph_isRightResolving hY hY_irr).isRightClosing_of_oneBlockCode
    (coe_fischerCanonicalLabelMap hY hY_irr)

/-- **Theorem 4.8 (`\label{20-01-26n}`, general minimal right-resolving cover form)**:
for any minimal right-resolving presentations `(G, L_G)` of `Y` and `(H, L_H)` of `Z`, every
topological conjugacy `ψ : Y ≃ Z` lifts uniquely to a conjugacy `φ' : X_{G'} ≃ X_{H'}`
intertwining the canonical label maps. -/
theorem thm_20_01_26n_of_minimal {V₁ : Type u} {E₁ : Type v} {A : Type*}
    {V₂ : Type u'} {E₂ : Type v'} {B : Type*}
    [Finite V₁] [Finite E₁] [TopologicalSpace E₁] [DiscreteTopology E₁]
    [Finite V₂] [Finite E₂] [TopologicalSpace E₂] [DiscreteTopology E₂]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    {G : LabeledGraph V₁ E₁ A} {H : LabeledGraph V₂ E₂ B}
    (hG : IsMinimalRightResolvingPresentation G Y)
    (hH : IsMinimalRightResolvingPresentation H Z)
    (ψ : SubshiftEquiv Y Z) :
    let hG_rr := (isMinimalRightResolvingPresentation_iff.mp hG).2.1
    let hH_rr := (isMinimalRightResolvingPresentation_iff.mp hH).2.1
    ∃! φ' : SubshiftEquiv
        (canonicalSubsetGraph G hG_rr).edgeShift
        (canonicalSubsetGraph H hH_rr).edgeShift,
      ∀ x : (canonicalSubsetGraph G hG_rr).edgeShift,
        (⟨(canonicalLabelMap H hH_rr (φ' x)).1,
            (isMinimalRightResolvingPresentation_iff.mp hH).2.2.2 ▸
              (canonicalLabelMap H hH_rr (φ' x)).2⟩ : Z) =
          ψ ⟨(canonicalLabelMap G hG_rr x).1,
            (isMinimalRightResolvingPresentation_iff.mp hG).2.2.2 ▸
              (canonicalLabelMap G hG_rr x).2⟩ := by
  intro hG_rr hH_rr
  have hG_eq : G.presentedShift = Y := (isMinimalRightResolvingPresentation_iff.mp hG).2.2.2
  have hH_eq : H.presentedShift = Z := (isMinimalRightResolvingPresentation_iff.mp hH).2.2.2
  obtain ⟨φ, hφ_comm, _⟩ := cor_30_09_25b hG hH ψ
  let ψ' := subshiftEquivConj hG_eq hH_eq ψ
  have hcomm' : ∀ x : G.edgeShift, ψ' (G.labelMap x) = H.labelMap (φ x) := fun x ↦ by
    refine Subtype.ext ?_
    rw [coe_subshiftEquivConj]
    exact (congrArg Subtype.val (hφ_comm x)).symm
  obtain ⟨φ', hφ', huniq⟩ := thm_31_10_25hx G H hG_rr hH_rr ψ' φ hcomm'
  refine ⟨φ', fun x ↦ Subtype.ext ?_, fun lam hlam ↦ huniq lam fun x ↦ ?_⟩
  · have h1 := congrArg Subtype.val (hφ' x)
    rwa [coe_subshiftEquivConj] at h1
  · refine Subtype.ext ?_
    rw [coe_subshiftEquivConj]
    exact congrArg Subtype.val (hlam x)

/-- **Theorem 4.8 (`\label{20-01-26n}`, arbitrary terminal-component form)**: for any terminal
components `C` of `\mathbb{K}(Y)` and `C'` of `\mathbb{K}(Z)`, every topological conjugacy
`ψ : Y ≃ Z` lifts uniquely to a conjugacy `X_{(\mathbb{K}(Y)_C)'} ≃ X_{(\mathbb{K}(Z)_{C'})'}`
intertwining the canonical label maps. -/
theorem thm_20_01_26n_of_terminal {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    (ψ : SubshiftEquiv Y Z)
    {C : (futureCoverGraph (Y : Set (ℤ → A))).Component}
    (hC : (futureCoverGraph (Y : Set (ℤ → A))).IsTerminalComponent C)
    {C' : (futureCoverGraph (Z : Set (ℤ → B))).Component}
    (hC' : (futureCoverGraph (Z : Set (ℤ → B))).IsTerminalComponent C') :
    let _ := finite_futureCoverVertex hY
    let _ := finite_futureCoverVertex hZ
    let GY := (futureCoverGraph (Y : Set (ℤ → A))).componentSubgraph C
    let GZ := (futureCoverGraph (Z : Set (ℤ → B))).componentSubgraph C'
    let hGY := (futureCoverGraph_isRightResolving _).componentSubgraph C
    let hGZ := (futureCoverGraph_isRightResolving _).componentSubgraph C'
    ∃! ψF' : SubshiftEquiv (canonicalSubsetGraph GY hGY).edgeShift
        (canonicalSubsetGraph GZ hGZ).edgeShift,
      ∀ x : (canonicalSubsetGraph GY hGY).edgeShift,
        (⟨(canonicalLabelMap GZ hGZ (ψF' x)).1,
            Eq.mp (congrArg (fun S : Subshift B ℤ ↦
                (canonicalLabelMap GZ hGZ (ψF' x)).1 ∈ S)
              ((prop_29_09_25bx.{v, 0, 0} hZ hZ_irr).2 C' hC').1)
              (canonicalLabelMap GZ hGZ (ψF' x)).2⟩ : Z) =
          ψ ⟨(canonicalLabelMap GY hGY x).1,
            Eq.mp (congrArg (fun S : Subshift A ℤ ↦
                (canonicalLabelMap GY hGY x).1 ∈ S)
              ((prop_29_09_25bx.{u, 0, 0} hY hY_irr).2 C hC).1)
              (canonicalLabelMap GY hGY x).2⟩ := by
  intro _ _
  exact thm_20_01_26n_of_minimal
    ((prop_29_09_25bx.{u, 0, 0} hY hY_irr).2 C hC).2.1
    ((prop_29_09_25bx.{v, 0, 0} hZ hZ_irr).2 C' hC').2.1
    ψ

/-- **Theorem 4.8**: every topological conjugacy `ψ : Y ≃ Z` between
irreducible sofic shifts lifts uniquely to a conjugacy
`\psi_{\mathbb{F}'} : X_{\mathbb{F}'(Y)} ≃ X_{\mathbb{F}'(Z)}` making
`L_{\mathbb{F}'(Z)} \circ \psi_{\mathbb{F}'} = \psi \circ L_{\mathbb{F}'(Y)}` commute. -/
theorem thm_20_01_26n {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    (ψ : SubshiftEquiv Y Z) :
    let _ := finite_futureCoverVertex hY
    let _ := finite_futureCoverVertex hZ
    ∃! ψF' : SubshiftEquiv
        (fischerCanonicalGraph hY hY_irr).edgeShift
        (fischerCanonicalGraph hZ hZ_irr).edgeShift,
      ∀ x : (fischerCanonicalGraph hY hY_irr).edgeShift,
        fischerCanonicalLabelMap hZ hZ_irr (ψF' x) =
          ψ (fischerCanonicalLabelMap hY hY_irr x) := by
  intro _ _
  exact thm_20_01_26n_of_terminal hY hY_irr hZ hZ_irr ψ
    (fischerTerminalComponent_isTerminalComponent hY hY_irr)
    (fischerTerminalComponent_isTerminalComponent hZ hZ_irr)

/-- The canonical conjugacy `\psi_{\mathbb{F}'} : X_{\mathbb{F}'(Y)} ≃ X_{\mathbb{F}'(Z)}`
lifting `ψ : Y ≃ Z` for irreducible sofic shifts. -/
def fischerCanonicalConjugacy {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z) :
    SubshiftEquiv
      (fischerCanonicalGraph hY hY_irr).edgeShift
      (fischerCanonicalGraph hZ hZ_irr).edgeShift :=
  let ψF := Classical.choose (cor_30_09_25bx hY hY_irr hZ hZ_irr ψ
    (fischerTerminalComponent_isTerminalComponent hY hY_irr)
    (fischerTerminalComponent_isTerminalComponent hZ hZ_irr))
  let hψF := (Classical.choose_spec (cor_30_09_25bx hY hY_irr hZ hZ_irr ψ
    (fischerTerminalComponent_isTerminalComponent hY hY_irr)
    (fischerTerminalComponent_isTerminalComponent hZ hZ_irr))).1
  let ψ' := subshiftEquivConj
    (fischerCoverGraph_presentedShift hY hY_irr)
    (fischerCoverGraph_presentedShift hZ hZ_irr) ψ
  canonicalLiftEquiv (fischerCoverGraph hY hY_irr) (fischerCoverGraph hZ hZ_irr)
    (fischerCoverGraph_isRightResolving hY hY_irr)
    (fischerCoverGraph_isRightResolving hZ hZ_irr)
    ψ' ψF fun x ↦ Subtype.ext (by
      rw [coe_subshiftEquivConj]
      exact (congrArg Subtype.val (hψF x)).symm)

@[simp, grind =] theorem fischerCanonicalLabelMap_fischerCanonicalConjugacy
    {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z)
    (x : (fischerCanonicalGraph hY hY_irr).edgeShift) :
    fischerCanonicalLabelMap hZ hZ_irr (fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ x) =
      ψ (fischerCanonicalLabelMap hY hY_irr x) := by
  refine Subtype.ext ?_
  change (canonicalLabelMap (fischerCoverGraph hZ hZ_irr)
    (fischerCoverGraph_isRightResolving hZ hZ_irr)
    (fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ x) : ℤ → B) = _
  rw [fischerCanonicalConjugacy, canonicalLabelMap_canonicalLiftEquiv, coe_subshiftEquivConj]
  rfl

/-- Uniqueness characterization of `fischerCanonicalConjugacy`. -/
theorem fischerCanonicalConjugacy_unique {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z)
    (ψF' : SubshiftEquiv
      (fischerCanonicalGraph hY hY_irr).edgeShift
      (fischerCanonicalGraph hZ hZ_irr).edgeShift)
    (hcomm : ∀ x : (fischerCanonicalGraph hY hY_irr).edgeShift,
      fischerCanonicalLabelMap hZ hZ_irr (ψF' x) = ψ (fischerCanonicalLabelMap hY hY_irr x)) :
    ψF' = fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ := by
  obtain ⟨_, _, huniq⟩ := thm_20_01_26n hY hY_irr hZ hZ_irr ψ
  exact (huniq ψF' hcomm).trans
    (huniq _ (fischerCanonicalLabelMap_fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ)).symm

/-- Functoriality on identity conjugacies: `(id_Y)_{\mathbb{F}'} = id`. -/
@[simp] theorem fischerCanonicalConjugacy_refl {A : Type u}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    fischerCanonicalConjugacy hY hY_irr hY hY_irr (SubshiftEquiv.refl Y) =
      SubshiftEquiv.refl (fischerCanonicalGraph hY hY_irr).edgeShift :=
  (fischerCanonicalConjugacy_unique hY hY_irr hY hY_irr (SubshiftEquiv.refl Y)
    (SubshiftEquiv.refl _) fun _ ↦ rfl).symm

/-- Functoriality on inverses: `(ψ⁻¹)_{\mathbb{F}'} = (ψ_{\mathbb{F}'})⁻¹`. -/
@[simp] theorem fischerCanonicalConjugacy_symm {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z) :
    fischerCanonicalConjugacy hZ hZ_irr hY hY_irr ψ.symm =
      (fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ).symm := by
  symm
  refine fischerCanonicalConjugacy_unique hZ hZ_irr hY hY_irr ψ.symm
    (fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ).symm fun z ↦ ?_
  apply EquivLike.injective ψ
  rw [ψ.apply_symm_apply,
    ← fischerCanonicalLabelMap_fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ,
    (fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ).apply_symm_apply]

/-- Functoriality on composition: `(φ ∘ ψ)_{\mathbb{F}'} = φ_{\mathbb{F}'} ∘ ψ_{\mathbb{F}'}`. -/
theorem fischerCanonicalConjugacy_trans {A : Type u} {B : Type v} {C : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ} {W : Subshift C ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    (hW : W.IsSofic) (hW_irr : W.IsIrreducible)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    [Finite (FutureCoverVertex (W : Set (ℤ → C)))]
    (ψ : SubshiftEquiv Y Z) (φ : SubshiftEquiv Z W) :
    fischerCanonicalConjugacy hY hY_irr hW hW_irr (ψ.trans φ) =
      (fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ).trans
        (fischerCanonicalConjugacy hZ hZ_irr hW hW_irr φ) := by
  symm
  refine fischerCanonicalConjugacy_unique hY hY_irr hW hW_irr (ψ.trans φ)
    ((fischerCanonicalConjugacy hY hY_irr hZ hZ_irr ψ).trans
      (fischerCanonicalConjugacy hZ hZ_irr hW hW_irr φ)) fun x ↦ ?_
  simp [SubshiftEquiv.trans_apply]

end FischerCanonicalCover

/-! ### 4. Concrete even-shift non-vacuity witnesses -/

section EvenShiftWitnesses

private theorem evenZeroShift_presentedShift_nonempty :
    Nonempty evenZeroShiftGraph.presentedShift :=
  let e₀ : evenZeroShiftGraph.edgeShift :=
    ⟨fun _ ↦ 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp⟩
  ⟨evenZeroShiftGraph.labelMap e₀⟩

private theorem evenShift_presentedShift_nonempty :
    Nonempty evenShiftGraph.presentedShift :=
  let ⟨y₀⟩ := evenZeroShift_presentedShift_nonempty
  ⟨evenZeroShiftEquiv y₀⟩

/-- Non-vacuity witness for `thm_20_01_26m` on the even shift conjugacy
`evenZeroShiftEquiv : evenZeroShiftGraph.presentedShift ≃ evenShiftGraph.presentedShift`. -/
theorem thm_20_01_26m_evenZeroShift_witness :
    let hY := evenZeroShiftGraph.presentedShift_isSofic
    let hZ := evenShiftGraph.presentedShift_isSofic
    let _ := finite_futureCoverVertex hY
    let _ := finite_futureCoverVertex hZ
    Nonempty (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift ∧
    Nonempty (futureCanonicalGraph evenShiftGraph.presentedShift).edgeShift ∧
    ∃! ψK' : SubshiftEquiv
        (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift
        (futureCanonicalGraph evenShiftGraph.presentedShift).edgeShift,
      ∀ x : (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift,
        futureCanonicalLabelMap evenShiftGraph.presentedShift (ψK' x) =
          evenZeroShiftEquiv (futureCanonicalLabelMap evenZeroShiftGraph.presentedShift x) := by
  intro hY hZ _ _
  obtain ⟨y₀⟩ := evenZeroShift_presentedShift_nonempty
  obtain ⟨z₀⟩ := evenShift_presentedShift_nonempty
  obtain ⟨xY, _⟩ := (isFactorMap_futureCanonicalLabelMap evenZeroShiftGraph.presentedShift).2 y₀
  obtain ⟨xZ, _⟩ := (isFactorMap_futureCanonicalLabelMap evenShiftGraph.presentedShift).2 z₀
  exact ⟨⟨xY⟩, ⟨xZ⟩, thm_20_01_26m hY hZ evenZeroShiftEquiv⟩

private theorem thm_20_01_26n_nonempty_witness {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hY_irr : Y.IsIrreducible)
    (hZ : Z.IsSofic) (hZ_irr : Z.IsIrreducible)
    (hY_ne : Nonempty Y) (ψ : SubshiftEquiv Y Z) :
    let _ := finite_futureCoverVertex hY
    let _ := finite_futureCoverVertex hZ
    Nonempty (fischerCanonicalGraph hY hY_irr).edgeShift ∧
    Nonempty (fischerCanonicalGraph hZ hZ_irr).edgeShift ∧
    ∃! ψF' : SubshiftEquiv
        (fischerCanonicalGraph hY hY_irr).edgeShift
        (fischerCanonicalGraph hZ hZ_irr).edgeShift,
      ∀ x : (fischerCanonicalGraph hY hY_irr).edgeShift,
        fischerCanonicalLabelMap hZ hZ_irr (ψF' x) =
          ψ (fischerCanonicalLabelMap hY hY_irr x) := by
  intro _ _
  obtain ⟨y₀⟩ := hY_ne
  obtain ⟨xY, _⟩ := (isFactorMap_fischerCanonicalLabelMap hY hY_irr).2 y₀
  obtain ⟨xZ, _⟩ := (isFactorMap_fischerCanonicalLabelMap hZ hZ_irr).2 (ψ y₀)
  exact ⟨⟨xY⟩, ⟨xZ⟩, thm_20_01_26n hY hY_irr hZ hZ_irr ψ⟩

/-- Non-vacuity witness for `thm_20_01_26n` on the even shift conjugacy
`evenZeroShiftEquiv : evenZeroShiftGraph.presentedShift ≃ evenShiftGraph.presentedShift`. -/
theorem thm_20_01_26n_evenZeroShift_witness :
    let _ := finite_futureCoverVertex evenZeroShiftGraph.presentedShift_isSofic
    let _ := finite_futureCoverVertex evenShiftGraph.presentedShift_isSofic
    Nonempty (fischerCanonicalGraph evenZeroShiftGraph.presentedShift_isSofic
      evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift).edgeShift ∧
    Nonempty (fischerCanonicalGraph evenShiftGraph.presentedShift_isSofic
      evenShiftGraph_isStronglyConnected.isIrreducible_presentedShift).edgeShift ∧
    ∃! ψF' : SubshiftEquiv
        (fischerCanonicalGraph evenZeroShiftGraph.presentedShift_isSofic
          evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift).edgeShift
        (fischerCanonicalGraph evenShiftGraph.presentedShift_isSofic
          evenShiftGraph_isStronglyConnected.isIrreducible_presentedShift).edgeShift,
      ∀ x : (fischerCanonicalGraph evenZeroShiftGraph.presentedShift_isSofic
          evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift).edgeShift,
        fischerCanonicalLabelMap evenShiftGraph.presentedShift_isSofic
            evenShiftGraph_isStronglyConnected.isIrreducible_presentedShift (ψF' x) =
          evenZeroShiftEquiv (fischerCanonicalLabelMap evenZeroShiftGraph.presentedShift_isSofic
            evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift x) :=
  thm_20_01_26n_nonempty_witness _ _ _ _ evenZeroShift_presentedShift_nonempty evenZeroShiftEquiv

/-- Non-vacuity witness for `thm_20_01_26n_of_minimal` on the minimal right-resolving even-shift
presentations `evenZeroShiftGraph` and `evenShiftGraph`. -/
theorem thm_20_01_26n_of_minimal_evenZeroShift_witness :
    Nonempty (canonicalSubsetGraph evenZeroShiftGraph
      evenZeroShiftGraph_isRightResolving).edgeShift ∧
    Nonempty (canonicalSubsetGraph evenShiftGraph
      (isMinimalRightResolvingPresentation_iff.mp
        evenShiftGraph_isMinimalRightResolvingPresentation).2.1).edgeShift ∧
    ∃! φ' : SubshiftEquiv
        (canonicalSubsetGraph evenZeroShiftGraph
          evenZeroShiftGraph_isRightResolving).edgeShift
        (canonicalSubsetGraph evenShiftGraph
          (isMinimalRightResolvingPresentation_iff.mp
            evenShiftGraph_isMinimalRightResolvingPresentation).2.1).edgeShift,
      ∀ x : (canonicalSubsetGraph evenZeroShiftGraph
          evenZeroShiftGraph_isRightResolving).edgeShift,
        canonicalLabelMap evenShiftGraph
            (isMinimalRightResolvingPresentation_iff.mp
              evenShiftGraph_isMinimalRightResolvingPresentation).2.1 (φ' x) =
          evenZeroShiftEquiv (canonicalLabelMap evenZeroShiftGraph
            evenZeroShiftGraph_isRightResolving x) := by
  obtain ⟨y₀⟩ := evenZeroShift_presentedShift_nonempty
  obtain ⟨z₀⟩ := evenShift_presentedShift_nonempty
  obtain ⟨xY, _⟩ := (isFactorMap_canonicalLabelMap evenZeroShiftGraph
    evenZeroShiftGraph_isRightResolving).2 y₀
  obtain ⟨xZ, _⟩ := (isFactorMap_canonicalLabelMap evenShiftGraph
    (isMinimalRightResolvingPresentation_iff.mp
      evenShiftGraph_isMinimalRightResolvingPresentation).2.1).2 z₀
  exact ⟨⟨xY⟩, ⟨xZ⟩, thm_20_01_26n_of_minimal
    evenZeroShiftGraph_isMinimalRightResolvingPresentation
    evenShiftGraph_isMinimalRightResolvingPresentation evenZeroShiftEquiv⟩

end EvenShiftWitnesses

end Papers.arxiv_2512_01368
