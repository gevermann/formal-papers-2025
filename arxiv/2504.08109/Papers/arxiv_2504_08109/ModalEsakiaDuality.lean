module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Menchón, Ricardo O. Rodriguez,
   "Twist-structures isomorphic to modal Nelson lattices", arXiv:2504.08109,
   https://arxiv.org/abs/2504.08109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08109.ModalHeyting
public import PaperLib.Logic.NonClassical.EsakiaDuality
public import PaperLib.Logic.NonClassical.EsakiaCategory
public import Mathlib.CategoryTheory.Equivalence

/-!
# Topological Duality for Modal Heyting Algebras

Formalizes Section 6.1 (`\label{sec6}`, Figure 3 `\label{fig3}`) of Paula Menchón and Ricardo O.
Rodriguez, *Twist-structures isomorphic to modal Nelson lattices* (`arXiv:2504.08109`,
`articuloversionfinal__1_.tex`, lines 1008–1216): `etaBox`, `etaDiamond`, `ModalEsakiaSpace`,
`sigmaModalEquiv`, `evalModalEsakiaIso`, `ModalEsakiaHom`, `ModalHeytingCat`, `ModalEsakiaCat`,
`functorJ`, `functorG`,
`fig3_left_comm`, `fig3_right_comm`, and `modalEsakiaDuality`.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_08109

open CategoryTheory
open scoped EsakiaIso

/-! ### Clopen Up-Sets, Clopen Down-Sets, and Neighbourhood Operators -/

/-- Family $\mathcal{U}(X)$ of clopen upper subsets of an ordered topological space $X$. -/
def clopenUpSets (X : Type*) [Preorder X] [TopologicalSpace X] : Set (Set X) :=
  {U | IsClopen U ∧ IsUpperSet U}
/-- Family $\mathcal{D}(X)$ of clopen lower subsets of an ordered topological space $X$. -/
def clopenDownSets (X : Type*) [Preorder X] [TopologicalSpace X] : Set (Set X) :=
  {D | IsClopen D ∧ IsLowerSet D}

section ClopenFamilies
variable {X : Type*} [Preorder X] [TopologicalSpace X]
theorem clopenUpSets_def : clopenUpSets X = {U | IsClopen U ∧ IsUpperSet U} := by rfl
@[simp, grind =] theorem mem_clopenUpSets_iff {U : Set X} :
    U ∈ clopenUpSets X ↔ IsClopen U ∧ IsUpperSet U := by rfl
theorem coe_mem_clopenUpSets (U : ClopenUpperSet X) : (U : Set X) ∈ clopenUpSets X :=
  ⟨U.isClopen, U.upper⟩
theorem clopenDownSets_def : clopenDownSets X = {D | IsClopen D ∧ IsLowerSet D} := by rfl
@[simp, grind =] theorem mem_clopenDownSets_iff {D : Set X} :
    D ∈ clopenDownSets X ↔ IsClopen D ∧ IsLowerSet D := by rfl
theorem mem_clopenDownSets_iff_compl_mem_clopenUpSets {D : Set X} :
    D ∈ clopenDownSets X ↔ Dᶜ ∈ clopenUpSets X := by
  rw [mem_clopenDownSets_iff, mem_clopenUpSets_iff, isClopen_compl_iff, isUpperSet_compl]
theorem compl_mem_clopenDownSets_iff_mem_clopenUpSets {U : Set X} :
    Uᶜ ∈ clopenDownSets X ↔ U ∈ clopenUpSets X := by
  rw [mem_clopenDownSets_iff, mem_clopenUpSets_iff, isClopen_compl_iff, isLowerSet_compl]
end ClopenFamilies

private theorem preimage_mem_clopenUpSets {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] {f : X → Y} (hc : Continuous f) (hm : Monotone f)
    {U : Set Y} (hU : U ∈ clopenUpSets Y) : f ⁻¹' U ∈ clopenUpSets X :=
  ⟨(mem_clopenUpSets_iff.mp hU).1.preimage hc, (mem_clopenUpSets_iff.mp hU).2.preimage hm⟩

section SpectrumClopen
variable {H : Type*} [HeytingAlgebra H]
theorem heytingSpectrum_basicOpen_injective :
    Function.Injective (HeytingSpectrum.basicOpen (H := H)) :=
  fun _ _ hab ↦ HeytingSpectrum.toClopenUpperSet_injective (SetLike.coe_injective hab)
theorem basicOpen_mem_clopenUpSets (a : H) :
    HeytingSpectrum.basicOpen a ∈ clopenUpSets (HeytingSpectrum H) :=
  ⟨HeytingSpectrum.isClopen_basicOpen a, HeytingSpectrum.isUpperSet_basicOpen a⟩
theorem mem_clopenUpSets_heytingSpectrum_iff {U : Set (HeytingSpectrum H)} :
    U ∈ clopenUpSets (HeytingSpectrum H) ↔ ∃ a : H, U = HeytingSpectrum.basicOpen a :=
  ⟨fun hU ↦ let ⟨hc, hu⟩ := mem_clopenUpSets_iff.mp hU
    ⟨_, (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm (.ofIsClopen U hc hu)).symm⟩,
   fun ⟨_, ha⟩ ↦ ha ▸ basicOpen_mem_clopenUpSets _⟩
theorem mem_clopenDownSets_heytingSpectrum_iff {D : Set (HeytingSpectrum H)} :
    D ∈ clopenDownSets (HeytingSpectrum H) ↔ ∃ a : H, D = (HeytingSpectrum.basicOpen a)ᶜ := by
  rw [mem_clopenDownSets_iff_compl_mem_clopenUpSets, mem_clopenUpSets_heytingSpectrum_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, compl_inj_iff.mp (ha.trans (compl_compl _).symm)⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, compl_compl]⟩⟩
end SpectrumClopen

/-- Necessity set operator $\square_{\eta_1}(U) = \{x \in X \mid U \in \eta_1(x)\}$. -/
def boxOfNeigh {X : Type*} (η₁ : X → Set (Set X)) (U : Set X) : Set X := {x : X | U ∈ η₁ x}
@[simp, grind =] theorem mem_boxOfNeigh_iff {X : Type*} {η₁ : X → Set (Set X)} {U : Set X}
    {x : X} : x ∈ boxOfNeigh η₁ U ↔ U ∈ η₁ x := Iff.rfl
/-- Possibility set operator $\Diamond_{\eta_2}(U) = \{x \in X \mid U^c \notin \eta_2(x)\}$. -/
def diamondOfNeigh {X : Type*} (η₂ : X → Set (Set X)) (U : Set X) : Set X := {x : X | Uᶜ ∉ η₂ x}
@[simp, grind =] theorem mem_diamondOfNeigh_iff {X : Type*} {η₂ : X → Set (Set X)} {U : Set X}
    {x : X} : x ∈ diamondOfNeigh η₂ U ↔ Uᶜ ∉ η₂ x := Iff.rfl

/-! ### Modal Esakia Spaces, Spectral Neighbourhoods, and Dual Constructions -/

/-- Modal Esakia space (ME-space): Esakia space with $\eta_1, \eta_2$ valued in
$\mathcal{U}(X), \mathcal{D}(X)$ preserving $\mathcal{U}(X)$ and
$\downarrow U \cup V^c \in \eta_2(x)$. -/
class ModalEsakiaSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] where
  /-- Necessity neighbourhood function $\eta_1 : X \to \mathcal{P}(\mathcal{P}(X))$. -/
  eta₁ : X → Set (Set X)
  /-- Possibility neighbourhood function $\eta_2 : X \to \mathcal{P}(\mathcal{P}(X))$. -/
  eta₂ : X → Set (Set X)
  /-- Every neighbourhood in $\eta_1(x)$ is a clopen upper set. -/
  eta₁_subset : ∀ x : X, eta₁ x ⊆ clopenUpSets X
  /-- Every neighbourhood in $\eta_2(x)$ is a clopen lower set. -/
  eta₂_subset : ∀ x : X, eta₂ x ⊆ clopenDownSets X
  /-- Induced necessity $\square_{\eta_1}(U)$ preserves clopen upper sets. -/
  box_clopenUp : ∀ {U : Set X}, U ∈ clopenUpSets X → boxOfNeigh eta₁ U ∈ clopenUpSets X
  /-- Induced possibility $\Diamond_{\eta_2}(U)$ preserves clopen upper sets. -/
  diamond_clopenUp : ∀ {U : Set X}, U ∈ clopenUpSets X → diamondOfNeigh eta₂ U ∈ clopenUpSets X
  /-- Compatibility: $U \in \eta_1(x) \implies \downarrow U \cup V^c \in \eta_2(x)$. -/
  eta_compat : ∀ {x : X} {U V : Set X},
    U ∈ clopenUpSets X → V ∈ clopenUpSets X → U ∈ eta₁ x → (lowerClosure U : Set X) ∪ Vᶜ ∈ eta₂ x

/-- Necessity neighbourhood function $\eta_\square(P) = \{\sigma_H(a) \mid \square a \in P\}$. -/
def etaBox (H : Type*) [ModalHeytingAlgebra H] (P : HeytingSpectrum H) :
    Set (Set (HeytingSpectrum H)) :=
  {U | ∃ a : H, ModalHeytingAlgebra.box a ∈ P ∧ U = HeytingSpectrum.basicOpen a}
/-- Possibility neighbourhood function $\eta_\Diamond(P)$ on `HeytingSpectrum H`. -/
noncomputable def etaDiamond (H : Type*) [ModalHeytingAlgebra H] (P : HeytingSpectrum H) :
    Set (Set (HeytingSpectrum H)) := clopenDownSets (HeytingSpectrum H) \
  {D | ∃ a : H, ModalHeytingAlgebra.diamond a ∈ P ∧ D = (HeytingSpectrum.basicOpen a)ᶜ}

section SpectralDuality
variable {H : Type*} [ModalHeytingAlgebra H]
@[simp, grind =] theorem mem_etaBox_iff {P : HeytingSpectrum H} {U : Set (HeytingSpectrum H)} :
    U ∈ etaBox H P ↔ ∃ a : H, ModalHeytingAlgebra.box a ∈ P ∧ U = HeytingSpectrum.basicOpen a :=
  by rfl
theorem basicOpen_mem_etaBox_iff {P : HeytingSpectrum H} {a : H} :
    HeytingSpectrum.basicOpen a ∈ etaBox H P ↔ ModalHeytingAlgebra.box a ∈ P :=
  ⟨fun h ↦ let ⟨_, hb, hab⟩ := mem_etaBox_iff.mp h; heytingSpectrum_basicOpen_injective hab ▸ hb,
   fun ha ↦ mem_etaBox_iff.mpr ⟨a, ha, rfl⟩⟩
@[simp, grind =] theorem mem_etaDiamond_iff {P : HeytingSpectrum H}
    {D : Set (HeytingSpectrum H)} : D ∈ etaDiamond H P ↔ D ∈ clopenDownSets (HeytingSpectrum H) ∧
      ¬ ∃ a : H, ModalHeytingAlgebra.diamond a ∈ P ∧ D = (HeytingSpectrum.basicOpen a)ᶜ := by rfl
theorem compl_basicOpen_mem_etaDiamond_iff {P : HeytingSpectrum H} {a : H} :
    (HeytingSpectrum.basicOpen a)ᶜ ∈ etaDiamond H P ↔ ModalHeytingAlgebra.diamond a ∉ P := by
  rw [mem_etaDiamond_iff]
  refine ⟨fun ⟨_, hn⟩ ha ↦ hn ⟨a, ha, rfl⟩, fun hna ↦
    ⟨compl_mem_clopenDownSets_iff_mem_clopenUpSets.mpr (basicOpen_mem_clopenUpSets a),
      fun ⟨_, hb, hab⟩ ↦ hna (heytingSpectrum_basicOpen_injective (compl_inj_iff.mp hab) ▸ hb)⟩⟩
/-- For every $a \in H$, $\sigma_H(\square a) = \square_{\eta_\square}(\sigma_H(a))$. -/
theorem basicOpen_box_eq_boxOfNeigh (a : H) : HeytingSpectrum.basicOpen
    (ModalHeytingAlgebra.box a) = boxOfNeigh (etaBox H) (HeytingSpectrum.basicOpen a) := by
  ext P; rw [HeytingSpectrum.mem_basicOpen_iff, mem_boxOfNeigh_iff, basicOpen_mem_etaBox_iff]
/-- For every $a \in H$, $\sigma_H(\Diamond a) = \Diamond_{\eta_\Diamond}(\sigma_H(a))$. -/
theorem basicOpen_diamond_eq_diamondOfNeigh (a : H) : HeytingSpectrum.basicOpen
    (ModalHeytingAlgebra.diamond a) =
      diamondOfNeigh (etaDiamond H) (HeytingSpectrum.basicOpen a) := by
  ext P; rw [HeytingSpectrum.mem_basicOpen_iff, mem_diamondOfNeigh_iff,
    compl_basicOpen_mem_etaDiamond_iff, Classical.not_not]
/-- Compatibility between $\eta_\square$ and $\eta_\Diamond$ on clopen upper sets. -/
theorem propeta {P : HeytingSpectrum H} {U V : Set (HeytingSpectrum H)}
    (hU : U ∈ clopenUpSets (HeytingSpectrum H)) (hV : V ∈ clopenUpSets (HeytingSpectrum H))
    (hUP : U ∈ etaBox H P) :
    (lowerClosure U : Set (HeytingSpectrum H)) ∪ Vᶜ ∈ etaDiamond H P := by
  obtain ⟨hUcl, _⟩ := mem_clopenUpSets_iff.mp hU
  obtain ⟨hVcl, hVup⟩ := mem_clopenUpSets_iff.mp hV
  refine mem_etaDiamond_iff.mpr ⟨mem_clopenDownSets_iff.mpr
    ⟨(EsakiaSpace.isClopen_lowerClosure_of_isClopen hUcl).union hVcl.compl,
     (lowerClosure U).lower.union (isLowerSet_compl.mpr hVup)⟩, ?_⟩
  rintro ⟨b, hdbP, heq⟩; obtain ⟨a, hbaP, rfl⟩ := mem_etaBox_iff.mp hUP
  have hc := congrArg Compl.compl heq
  rw [Set.compl_union, (by simp : HeytingSpectrum.basicOpen a = HeytingSpectrum.basicOpen a \
      HeytingSpectrum.basicOpen (⊥ : H)), HeytingSpectrum.lowerClosure_basicOpen_sdiff,
    compl_compl, himp_bot, compl_compl, compl_compl] at hc
  exact P.bot_notMem ((ModalHeytingAlgebra.box_inf_diamond_eq_bot (disjoint_iff.mp
    (le_compl_iff_disjoint_left.mp (HeytingSpectrum.toClopenUpperSet_le_iff.mp fun _ hQ ↦
      (hc ▸ Set.inter_subset_left) hQ)))) ▸ HeytingSpectrum.inf_mem_iff.mpr ⟨hbaP, hdbP⟩)
/-- Bundled `ClopenUpperSet` version of `propeta`. -/
theorem propeta_clopenUpperSet {P : HeytingSpectrum H} (U V : ClopenUpperSet (HeytingSpectrum H))
    (hUP : (U : Set (HeytingSpectrum H)) ∈ etaBox H P) :
    (lowerClosure (U : Set (HeytingSpectrum H)) : Set _) ∪ (V : Set _)ᶜ ∈ etaDiamond H P :=
  propeta (coe_mem_clopenUpSets U) (coe_mem_clopenUpSets V) hUP
variable (H) in
/-- Canonical modal Esakia space structure on `HeytingSpectrum H`. -/
noncomputable instance instModalEsakiaSpaceHeytingSpectrum :
    ModalEsakiaSpace (HeytingSpectrum H) where
  eta₁ := etaBox H; eta₂ := etaDiamond H
  eta₁_subset _ _ hU := let ⟨_, _, h⟩ := mem_etaBox_iff.mp hU; h ▸ basicOpen_mem_clopenUpSets _
  eta₂_subset _ _ hD := (mem_etaDiamond_iff.mp hD).1
  box_clopenUp hU := let ⟨a, ha⟩ := mem_clopenUpSets_heytingSpectrum_iff.mp hU
    ha ▸ basicOpen_box_eq_boxOfNeigh a ▸ basicOpen_mem_clopenUpSets _
  diamond_clopenUp hU := let ⟨a, ha⟩ := mem_clopenUpSets_heytingSpectrum_iff.mp hU
    ha ▸ basicOpen_diamond_eq_diamondOfNeigh a ▸ basicOpen_mem_clopenUpSets _
  eta_compat := propeta
variable (H) in
/-- Verification that `HeytingSpectrum H` satisfies all modal Esakia space axioms. -/
theorem heytingSpectrum_modalEsakiaSpace :
    (∀ P : HeytingSpectrum H, etaBox H P ⊆ clopenUpSets (HeytingSpectrum H) ∧
      etaDiamond H P ⊆ clopenDownSets (HeytingSpectrum H)) ∧
    (∀ U ∈ clopenUpSets (HeytingSpectrum H),
      boxOfNeigh (etaBox H) U ∈ clopenUpSets (HeytingSpectrum H) ∧
      diamondOfNeigh (etaDiamond H) U ∈ clopenUpSets (HeytingSpectrum H)) ∧
    (∀ (P : HeytingSpectrum H) {U V : Set (HeytingSpectrum H)},
      U ∈ clopenUpSets (HeytingSpectrum H) → V ∈ clopenUpSets (HeytingSpectrum H) →
      U ∈ etaBox H P → (lowerClosure U : Set (HeytingSpectrum H)) ∪ Vᶜ ∈ etaDiamond H P) :=
  ⟨fun P ↦ ⟨ModalEsakiaSpace.eta₁_subset P, ModalEsakiaSpace.eta₂_subset P⟩,
   fun _ hU ↦ ⟨ModalEsakiaSpace.box_clopenUp hU, ModalEsakiaSpace.diamond_clopenUp hU⟩,
   fun _ _ _ hU hV hUP ↦ ModalEsakiaSpace.eta_compat hU hV hUP⟩
end SpectralDuality

private theorem basicOpen_eq_image_eval {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] (U : ClopenUpperSet X) :
    HeytingSpectrum.basicOpen U = EsakiaSpace.evalSpectrum '' (U : Set X) := by
  ext P; obtain ⟨_, rfl⟩ := EsakiaSpace.evalSpectrum_surjective (X := X) P
  simp [EsakiaSpace.evalSpectrum_injective.eq_iff]
private theorem compl_basicOpen_eq_image_eval {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] (U : ClopenUpperSet X) :
    (HeytingSpectrum.basicOpen U)ᶜ = EsakiaSpace.evalSpectrum '' (U : Set X)ᶜ := by
  rw [basicOpen_eq_image_eval, Set.image_compl_eq (EsakiaSpace.evalSpectrum_bijective (X := X))]

section DualAlgebraAndEval
variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
  [ModalEsakiaSpace X]
/-- Necessity operator $\square_{\eta_1}$ on `ClopenUpperSet X`. -/
def clopenBox (U : ClopenUpperSet X) : ClopenUpperSet X :=
  have h := mem_clopenUpSets_iff.mp (ModalEsakiaSpace.box_clopenUp (coe_mem_clopenUpSets U))
  ClopenUpperSet.ofIsClopen (boxOfNeigh ModalEsakiaSpace.eta₁ U) h.1 h.2
@[simp, grind =] theorem mem_clopenBox_iff {U : ClopenUpperSet X} {x : X} :
    x ∈ clopenBox U ↔ (U : Set X) ∈ ModalEsakiaSpace.eta₁ x := by rw [← SetLike.mem_coe]; rfl
/-- Possibility operator $\Diamond_{\eta_2}$ on `ClopenUpperSet X`. -/
def clopenDiamond (U : ClopenUpperSet X) : ClopenUpperSet X :=
  have h := mem_clopenUpSets_iff.mp (ModalEsakiaSpace.diamond_clopenUp (coe_mem_clopenUpSets U))
  ClopenUpperSet.ofIsClopen (diamondOfNeigh ModalEsakiaSpace.eta₂ U) h.1 h.2
@[simp, grind =] theorem mem_clopenDiamond_iff {U : ClopenUpperSet X} {x : X} :
    x ∈ clopenDiamond U ↔ (U : Set X)ᶜ ∉ ModalEsakiaSpace.eta₂ x := by rw [← SetLike.mem_coe]; rfl
/-- Disjoint clopen upper sets in a modal Esakia space have disjoint modal images. -/
theorem clopenBox_inf_clopenDiamond_eq_bot {U V : ClopenUpperSet X} (hUV : U ⊓ V = ⊥) :
    clopenBox U ⊓ clopenDiamond V = ⊥ := SetLike.ext fun x ↦ by
  rw [ClopenUpperSet.mem_inf_iff, mem_clopenBox_iff, mem_clopenDiamond_iff]
  refine ⟨fun ⟨hxU, hxV⟩ ↦ False.elim ?_, fun h ↦ False.elim (ClopenUpperSet.notMem_bot x h)⟩
  have hsub : (lowerClosure (U : Set X) : Set X) ⊆ (V : Set X)ᶜ := fun _ hz hzV ↦
    let ⟨u, huU, hzu⟩ := mem_lowerClosure.mp hz
    ClopenUpperSet.notMem_bot u (hUV ▸ ClopenUpperSet.mem_inf_iff.mpr ⟨huU, V.upper hzu hzV⟩)
  exact hxV ((Set.union_eq_self_of_subset_left hsub) ▸
    ModalEsakiaSpace.eta_compat (coe_mem_clopenUpSets U) (coe_mem_clopenUpSets V) hxU)
variable (X) in
/-- Canonical modal Heyting algebra structure on `ClopenUpperSet X`. -/
instance instModalHeytingAlgebraClopenUpperSet : ModalHeytingAlgebra (ClopenUpperSet X) where
  toHeytingAlgebra := ClopenUpperSet.instHeytingAlgebra; box := clopenBox
  diamond := clopenDiamond
  box_inf_diamond_compl_inf_eq_bot := (modalHeyting_eq_iff_quasiEq clopenBox clopenDiamond).mpr
    fun _ _ ↦ clopenBox_inf_clopenDiamond_eq_bot
@[simp, grind =] theorem clopenUpperSet_box_apply (U : ClopenUpperSet X) :
    ModalHeytingAlgebra.box U = clopenBox U := by rfl
@[simp, grind =] theorem clopenUpperSet_diamond_apply (U : ClopenUpperSet X) :
    ModalHeytingAlgebra.diamond U = clopenDiamond U := by rfl
/-- $\eta_{\square_{\eta_1}}(\epsilon_X(x)) = \{\epsilon_X[U] \mid U \in \eta_1(x)\}$. -/
theorem etaBox_evalSpectrum (x : X) :
    etaBox (ClopenUpperSet X) (EsakiaSpace.evalSpectrum x) =
      (Set.image (EsakiaSpace.evalSpectrum (X := X))) '' ModalEsakiaSpace.eta₁ x := by
  ext Z; rw [mem_etaBox_iff, Set.mem_image]
  refine ⟨fun ⟨U, hU, hZ⟩ ↦ ⟨U, by simpa [EsakiaSpace.mem_evalSpectrum_iff] using hU,
      (hZ.trans (basicOpen_eq_image_eval U)).symm⟩, fun ⟨S, hS, hZ⟩ ↦ ?_⟩
  obtain ⟨hScl, hSup⟩ := mem_clopenUpSets_iff.mp (ModalEsakiaSpace.eta₁_subset x hS)
  exact ⟨.ofIsClopen S hScl hSup, by simpa [EsakiaSpace.mem_evalSpectrum_iff] using hS,
    hZ.symm.trans (basicOpen_eq_image_eval (.ofIsClopen S hScl hSup)).symm⟩
/-- $\eta_{\Diamond_{\eta_2}}(\epsilon_X(x)) = \{\epsilon_X[D] \mid D \in \eta_2(x)\}$. -/
theorem etaDiamond_evalSpectrum (x : X) :
    etaDiamond (ClopenUpperSet X) (EsakiaSpace.evalSpectrum x) =
      (Set.image (EsakiaSpace.evalSpectrum (X := X))) '' ModalEsakiaSpace.eta₂ x := by
  ext Z; refine ⟨fun hZ ↦ ?_, fun ⟨D, hD, hZ⟩ ↦ ?_⟩
  · obtain ⟨U, rfl⟩ := mem_clopenDownSets_heytingSpectrum_iff.mp (mem_etaDiamond_iff.mp hZ).1
    exact ⟨(U : Set X)ᶜ, Classical.not_not.mp fun hc ↦ (mem_etaDiamond_iff.mp hZ).2
      ⟨U, by simpa [EsakiaSpace.mem_evalSpectrum_iff] using hc, rfl⟩,
      (compl_basicOpen_eq_image_eval U).symm⟩
  · obtain ⟨hDcl, hDup⟩ := mem_clopenUpSets_iff.mp
      (mem_clopenDownSets_iff_compl_mem_clopenUpSets.mp (ModalEsakiaSpace.eta₂_subset x hD))
    let U := ClopenUpperSet.ofIsClopen Dᶜ hDcl hDup; have hUD : (U : Set X)ᶜ = D := compl_compl D
    rw [← hZ, ← hUD, ← compl_basicOpen_eq_image_eval U, compl_basicOpen_mem_etaDiamond_iff]
    simpa [EsakiaSpace.mem_evalSpectrum_iff, hUD] using hD
/-- $V \in \eta_{\square_{\eta_1}}(\epsilon_X(x)) \iff \epsilon_X^{-1}[V] \in \eta_1(x)$. -/
theorem mem_etaBox_evalSpectrum_iff (x : X) {V : Set (HeytingSpectrum (ClopenUpperSet X))} :
    V ∈ etaBox (ClopenUpperSet X) (EsakiaSpace.evalSpectrum x) ↔
      EsakiaSpace.evalSpectrum ⁻¹' V ∈ ModalEsakiaSpace.eta₁ x := etaBox_evalSpectrum x ▸
  ⟨fun ⟨_, h, e⟩ ↦ (e ▸ Set.preimage_image_eq _ EsakiaSpace.evalSpectrum_injective).symm ▸ h,
   fun h ↦ ⟨_, h, Set.image_preimage_eq V EsakiaSpace.evalSpectrum_surjective⟩⟩
/-- Preimage equivalence for $\eta_{\Diamond_{\eta_2}}(\epsilon_X(x))$ on complements. -/
theorem compl_mem_etaDiamond_evalSpectrum_iff (x : X)
    {V : Set (HeytingSpectrum (ClopenUpperSet X))} :
    Vᶜ ∈ etaDiamond (ClopenUpperSet X) (EsakiaSpace.evalSpectrum x) ↔
      (EsakiaSpace.evalSpectrum ⁻¹' V)ᶜ ∈ ModalEsakiaSpace.eta₂ x := by
  rw [etaDiamond_evalSpectrum, ← Set.preimage_compl]
  exact ⟨fun ⟨_, h, e⟩ ↦ (e ▸ Set.preimage_image_eq _
      EsakiaSpace.evalSpectrum_injective).symm ▸ h,
    fun h ↦ ⟨_, h, Set.image_preimage_eq Vᶜ EsakiaSpace.evalSpectrum_surjective⟩⟩
end DualAlgebraAndEval

/-- Modal Heyting algebra isomorphism $\sigma_H : H \xrightarrow{\sim} \mathcal{U}(X(H))$. -/
noncomputable def sigmaModalEquiv (H : Type*) [ModalHeytingAlgebra H] :
    ModalHeytingEquiv H (ClopenUpperSet (HeytingSpectrum H)) where
  toRelIso := HeytingSpectrum.clopenUpperSetEquiv H
  map_box' a := SetLike.coe_injective <| by
    rw [clopenUpperSet_box_apply]; change (HeytingSpectrum.clopenUpperSetEquiv H _ : Set _) =
      boxOfNeigh (etaBox H) _; simp [basicOpen_box_eq_boxOfNeigh]
  map_diamond' a := SetLike.coe_injective <| by
    rw [clopenUpperSet_diamond_apply]; change (HeytingSpectrum.clopenUpperSetEquiv H _ : Set _) =
      diamondOfNeigh (etaDiamond H) _; simp [basicOpen_diamond_eq_diamondOfNeigh]
@[simp, grind =] theorem coe_sigmaModalEquiv_apply {H : Type*} [ModalHeytingAlgebra H] (a : H) :
    (sigmaModalEquiv H a : Set (HeytingSpectrum H)) = HeytingSpectrum.basicOpen a :=
  HeytingSpectrum.coe_clopenUpperSetEquiv_apply a
@[simp, grind =] theorem mem_sigmaModalEquiv_iff {H : Type*} [ModalHeytingAlgebra H] {a : H}
    {P : HeytingSpectrum H} : P ∈ sigmaModalEquiv H a ↔ a ∈ P :=
  HeytingSpectrum.mem_clopenUpperSetEquiv_iff

/-! ### Modal Esakia Morphisms, Isomorphisms, and Contravariant Functoriality -/

/-- Bundled ME-morphism between modal Esakia spaces. -/
structure ModalEsakiaHom (X₁ X₂ : Type*) [PartialOrder X₁] [TopologicalSpace X₁]
    [CompactSpace X₁] [EsakiaSpace X₁] [ModalEsakiaSpace X₁] [PartialOrder X₂]
    [TopologicalSpace X₂] [CompactSpace X₂] [EsakiaSpace X₂] [ModalEsakiaSpace X₂]
    extends EsakiaHom X₁ X₂ where
  /-- Preimage condition for necessity neighbourhoods $\eta_1$. -/
  mem_eta₁_iff : ∀ (x : X₁) {U : Set X₂}, U ∈ clopenUpSets X₂ →
    (U ∈ ModalEsakiaSpace.eta₁ (toFun x) ↔ toFun ⁻¹' U ∈ ModalEsakiaSpace.eta₁ x)
  /-- Preimage condition for possibility neighbourhoods $\eta_2$. -/
  compl_mem_eta₂_iff : ∀ (x : X₁) {U : Set X₂}, U ∈ clopenUpSets X₂ →
    (Uᶜ ∈ ModalEsakiaSpace.eta₂ (toFun x) ↔ (toFun ⁻¹' U)ᶜ ∈ ModalEsakiaSpace.eta₂ x)

namespace ModalEsakiaHom
variable {X₁ X₂ X₃ : Type*} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
  [EsakiaSpace X₁] [ModalEsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂] [CompactSpace X₂]
  [EsakiaSpace X₂] [ModalEsakiaSpace X₂] [PartialOrder X₃] [TopologicalSpace X₃] [CompactSpace X₃]
  [EsakiaSpace X₃] [ModalEsakiaSpace X₃]
instance instFunLike : FunLike (ModalEsakiaHom X₁ X₂) X₁ X₂ where
  coe f := f.toEsakiaHom
  coe_injective := DFunLike.coe_injective.comp fun | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr
instance instEsakiaHomClass : EsakiaHomClass (ModalEsakiaHom X₁ X₂) X₁ X₂ where
  map_monotone f := f.monotone'; map_continuous f := f.continuous_toFun
  exists_map_eq_of_map_le f := f.exists_map_eq_of_map_le'
@[ext] theorem ext {f g : ModalEsakiaHom X₁ X₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
variable (X₁) in
/-- Identity ME-morphism on a modal Esakia space. -/
protected def id : ModalEsakiaHom X₁ X₁ :=
  ⟨EsakiaHom.id X₁, fun _ {_} _ ↦ Iff.rfl, fun _ {_} _ ↦ Iff.rfl⟩
@[simp, grind =] theorem id_apply (x : X₁) : ModalEsakiaHom.id X₁ x = x := by rfl
/-- Composition of ME-morphisms is an ME-morphism. -/
def comp (g : ModalEsakiaHom X₂ X₃) (f : ModalEsakiaHom X₁ X₂) : ModalEsakiaHom X₁ X₃ where
  toEsakiaHom := g.toEsakiaHom.comp f.toEsakiaHom
  mem_eta₁_iff x {_} hU := (g.mem_eta₁_iff (f x) hU).trans
    (f.mem_eta₁_iff x (preimage_mem_clopenUpSets g.continuous_toFun g.monotone' hU))
  compl_mem_eta₂_iff x {_} hU := (g.compl_mem_eta₂_iff (f x) hU).trans
    (f.compl_mem_eta₂_iff x (preimage_mem_clopenUpSets g.continuous_toFun g.monotone' hU))
@[simp, grind =] theorem comp_apply (g : ModalEsakiaHom X₂ X₃) (f : ModalEsakiaHom X₁ X₂)
    (x : X₁) : g.comp f x = g (f x) := by rfl
/-- Contravariant modal Heyting homomorphism $h(f) = f^{-1}[-]$. -/
def toModalHeytingHom (f : ModalEsakiaHom X₁ X₂) :
    ModalHeytingHom (ClopenUpperSet X₂) (ClopenUpperSet X₁) where
  toHeytingHom := f.toEsakiaHom.comapHeytingHom
  map_box' U := SetLike.ext fun x ↦ by
    simpa [EsakiaHom.coe_comapHeytingHom] using f.mem_eta₁_iff x (coe_mem_clopenUpSets U)
  map_diamond' U := SetLike.ext fun x ↦ by
    simpa [EsakiaHom.coe_comapHeytingHom] using
      not_congr (f.compl_mem_eta₂_iff x (coe_mem_clopenUpSets U))
@[simp, grind =] theorem mem_toModalHeytingHom_iff {f : ModalEsakiaHom X₁ X₂}
    {U : ClopenUpperSet X₂} {x : X₁} : x ∈ f.toModalHeytingHom U ↔ f x ∈ U := Iff.rfl
@[simp] theorem toModalHeytingHom_id : (ModalEsakiaHom.id X₁).toModalHeytingHom =
    ModalHeytingHom.id (ClopenUpperSet X₁) := by ext _ _; simp
@[simp] theorem toModalHeytingHom_comp (g : ModalEsakiaHom X₂ X₃) (f : ModalEsakiaHom X₁ X₂) :
    (g.comp f).toModalHeytingHom = f.toModalHeytingHom.comp g.toModalHeytingHom := by
  ext _ _; simp
end ModalEsakiaHom

/-- Bundled isomorphism (ME-homeomorphism) between modal Esakia spaces. -/
structure ModalEsakiaIso (X₁ X₂ : Type*) [PartialOrder X₁] [TopologicalSpace X₁]
    [CompactSpace X₁] [EsakiaSpace X₁] [ModalEsakiaSpace X₁] [PartialOrder X₂]
    [TopologicalSpace X₂] [CompactSpace X₂] [EsakiaSpace X₂] [ModalEsakiaSpace X₂]
    extends X₁ ≃ₑ X₂ where
  /-- Preimage condition for necessity neighbourhoods $\eta_1$. -/
  mem_eta₁_iff : ∀ (x : X₁) {U : Set X₂}, U ∈ clopenUpSets X₂ →
    (U ∈ ModalEsakiaSpace.eta₁ (toFun x) ↔ toFun ⁻¹' U ∈ ModalEsakiaSpace.eta₁ x)
  /-- Preimage condition for possibility neighbourhoods $\eta_2$. -/
  compl_mem_eta₂_iff : ∀ (x : X₁) {U : Set X₂}, U ∈ clopenUpSets X₂ →
    (Uᶜ ∈ ModalEsakiaSpace.eta₂ (toFun x) ↔ (toFun ⁻¹' U)ᶜ ∈ ModalEsakiaSpace.eta₂ x)

namespace ModalEsakiaIso
variable {X₁ X₂ X₃ : Type*} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
  [EsakiaSpace X₁] [ModalEsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂] [CompactSpace X₂]
  [EsakiaSpace X₂] [ModalEsakiaSpace X₂] [PartialOrder X₃] [TopologicalSpace X₃] [CompactSpace X₃]
  [EsakiaSpace X₃] [ModalEsakiaSpace X₃]
instance instEquivLike : EquivLike (ModalEsakiaIso X₁ X₂) X₁ X₂ where
  coe e := e.toEsakiaIso; inv e := e.toEsakiaIso.symm; left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' | ⟨_, _, _⟩, ⟨_, _, _⟩, h, _ => by congr; exact DFunLike.coe_injective h
instance instOrderIsoClass : OrderIsoClass (ModalEsakiaIso X₁ X₂) X₁ X₂ where
  map_le_map_iff e _ _ := e.map_rel_iff'
@[ext] theorem ext {e₁ e₂ : ModalEsakiaIso X₁ X₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying `ModalEsakiaHom` of a `ModalEsakiaIso`. -/
def toModalEsakiaHom (e : ModalEsakiaIso X₁ X₂) : ModalEsakiaHom X₁ X₂ :=
  ⟨e.toEsakiaIso.toEsakiaHom, e.mem_eta₁_iff, e.compl_mem_eta₂_iff⟩
@[simp, grind =] theorem toModalEsakiaHom_apply (e : ModalEsakiaIso X₁ X₂) (x : X₁) :
    e.toModalEsakiaHom x = e x := EsakiaIso.toEsakiaHom_apply e.toEsakiaIso x
variable (X₁) in
/-- Identity ME-homeomorphism on a modal Esakia space. -/
protected def refl : ModalEsakiaIso X₁ X₁ :=
  ⟨EsakiaIso.refl X₁, fun _ {_} _ ↦ Iff.rfl, fun _ {_} _ ↦ Iff.rfl⟩
private theorem symm_eta_aux (e : ModalEsakiaIso X₁ X₂) (y : X₂) {V : Set X₁}
    (hV : V ∈ clopenUpSets X₁) : e.toEsakiaIso.symm.toFun ⁻¹' V ∈ clopenUpSets X₂ ∧
      e.toFun (e.toEsakiaIso.symm y) = y ∧ e.toFun ⁻¹' (e.toEsakiaIso.symm.toFun ⁻¹' V) = V :=
  ⟨preimage_mem_clopenUpSets e.toEsakiaIso.symm.continuous_toFun
     (fun _ _ h ↦ e.toEsakiaIso.symm.map_le_map_iff.mpr h) hV, e.right_inv y,
   by ext x; change e.invFun (e.toFun x) ∈ V ↔ x ∈ V; rw [e.left_inv]⟩
/-- Inverse of an ME-homeomorphism. -/
protected def symm (e : ModalEsakiaIso X₁ X₂) : ModalEsakiaIso X₂ X₁ where
  toEsakiaIso := e.toEsakiaIso.symm
  mem_eta₁_iff y {_} hV := let ⟨hp, hy, hs⟩ := symm_eta_aux e y hV
    (hy ▸ hs ▸ e.mem_eta₁_iff (e.toEsakiaIso.symm y) hp).symm
  compl_mem_eta₂_iff y {_} hV := let ⟨hp, hy, hs⟩ := symm_eta_aux e y hV
    (hy ▸ hs ▸ e.compl_mem_eta₂_iff (e.toEsakiaIso.symm y) hp).symm
@[simp, grind =] theorem symm_apply_apply (e : ModalEsakiaIso X₁ X₂) (x : X₁) :
    e.symm (e x) = x := e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : ModalEsakiaIso X₁ X₂) (y : X₂) :
    e (e.symm y) = y := e.right_inv y
/-- Transitive composition of ME-homeomorphisms. -/
protected def trans (e₁ : ModalEsakiaIso X₁ X₂) (e₂ : ModalEsakiaIso X₂ X₃) :
    ModalEsakiaIso X₁ X₃ := ⟨e₁.toEsakiaIso.trans e₂.toEsakiaIso,
  (e₂.toModalEsakiaHom.comp e₁.toModalEsakiaHom).mem_eta₁_iff,
  (e₂.toModalEsakiaHom.comp e₁.toModalEsakiaHom).compl_mem_eta₂_iff⟩
end ModalEsakiaIso

/-- Spatial modal Esakia duality $\epsilon_X : X \xrightarrow{\sim} X(\mathcal{U}(X))$. -/
noncomputable def evalModalEsakiaIso (X : Type*) [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] [ModalEsakiaSpace X] :
    ModalEsakiaIso X (HeytingSpectrum (ClopenUpperSet X)) where
  toEsakiaIso := EsakiaSpace.evalEsakiaIso X
  mem_eta₁_iff x {_} _ := by
    change _ ∈ etaBox _ (EsakiaSpace.evalEsakiaIso X x) ↔
      EsakiaSpace.evalEsakiaIso X ⁻¹' _ ∈ ModalEsakiaSpace.eta₁ x
    rw [show ⇑(EsakiaSpace.evalEsakiaIso X) = EsakiaSpace.evalSpectrum from
      funext (EsakiaSpace.evalEsakiaIso_apply X)]; exact mem_etaBox_evalSpectrum_iff x
  compl_mem_eta₂_iff x {_} _ := by
    change _ᶜ ∈ etaDiamond _ (EsakiaSpace.evalEsakiaIso X x) ↔
      (EsakiaSpace.evalEsakiaIso X ⁻¹' _)ᶜ ∈ ModalEsakiaSpace.eta₂ x
    rw [show ⇑(EsakiaSpace.evalEsakiaIso X) = EsakiaSpace.evalSpectrum from
      funext (EsakiaSpace.evalEsakiaIso_apply X)]; exact compl_mem_etaDiamond_evalSpectrum_iff x
@[simp, grind =] theorem evalModalEsakiaIso_apply {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] [ModalEsakiaSpace X] (x : X) :
    evalModalEsakiaIso X x = EsakiaSpace.evalSpectrum x := EsakiaSpace.evalEsakiaIso_apply X x

section SpectralPullback
variable {H₁ H₂ H₃ : Type*} [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
  [ModalHeytingAlgebra H₃]
/-- Contravariant ME-morphism $X(h) = h^{-1}[-] : X(H_2) \to X(H_1)$ for $h : H_1 \to H_2$. -/
def ModalHeytingHom.toModalEsakiaHom (h : ModalHeytingHom H₁ H₂) :
    ModalEsakiaHom (HeytingSpectrum H₂) (HeytingSpectrum H₁) where
  toEsakiaHom := HeytingSpectrum.comap h.toHeytingHom
  mem_eta₁_iff P {_} hU := by
    obtain ⟨a, rfl⟩ := mem_clopenUpSets_heytingSpectrum_iff.mp hU
    change _ ∈ etaBox H₁ (HeytingSpectrum.comap h.toHeytingHom P) ↔ _ ∈ etaBox H₂ P
    rw [show (HeytingSpectrum.comap h.toHeytingHom).toFun = HeytingSpectrum.comap h.toHeytingHom
        from rfl, HeytingSpectrum.preimage_basicOpen_comap, basicOpen_mem_etaBox_iff,
      basicOpen_mem_etaBox_iff, HeytingSpectrum.mem_comap_iff, h.toHeytingHom_apply,
      h.toHeytingHom_apply, h.map_box]
  compl_mem_eta₂_iff P {_} hU := by
    obtain ⟨a, rfl⟩ := mem_clopenUpSets_heytingSpectrum_iff.mp hU
    change _ ∈ etaDiamond H₁ (HeytingSpectrum.comap h.toHeytingHom P) ↔ _ ∈ etaDiamond H₂ P
    rw [show (HeytingSpectrum.comap h.toHeytingHom).toFun = HeytingSpectrum.comap h.toHeytingHom
        from rfl, HeytingSpectrum.preimage_basicOpen_comap, compl_basicOpen_mem_etaDiamond_iff,
      compl_basicOpen_mem_etaDiamond_iff, HeytingSpectrum.mem_comap_iff, h.toHeytingHom_apply,
      h.toHeytingHom_apply, h.map_diamond]
@[simp, grind =] theorem ModalHeytingHom.mem_toModalEsakiaHom_iff {h : ModalHeytingHom H₁ H₂}
    {P : HeytingSpectrum H₂} {a : H₁} : a ∈ h.toModalEsakiaHom P ↔ h a ∈ P := Iff.rfl
@[simp] theorem ModalHeytingHom.toModalEsakiaHom_id : (ModalHeytingHom.id H₁).toModalEsakiaHom =
    ModalEsakiaHom.id (HeytingSpectrum H₁) := by ext _ _; simp
@[simp] theorem ModalHeytingHom.toModalEsakiaHom_comp (g : ModalHeytingHom H₂ H₃)
    (f : ModalHeytingHom H₁ H₂) :
    (g.comp f).toModalEsakiaHom = f.toModalEsakiaHom.comp g.toModalEsakiaHom := by ext _ _; simp
end SpectralPullback
/-! ### Categories $\mathbb{MH}$ and $\mathbb{ME}$, Functors, and Categorical Dual Equivalence -/
universe u
/-- Bundled category $\mathbb{MH}$ of modal Heyting algebras and modal Heyting homomorphisms. -/
structure ModalHeytingCat where
  /-- Underlying modal Heyting algebra carrier. -/
  carrier : Type u
  /-- Modal Heyting algebra instance on `carrier`. -/
  [instModalHeytingAlgebra : ModalHeytingAlgebra carrier]
attribute [local instance] ModalHeytingCat.instModalHeytingAlgebra
namespace ModalHeytingCat
instance instCoeSort : CoeSort ModalHeytingCat.{u} (Type u) := ⟨ModalHeytingCat.carrier⟩
attribute [coe] ModalHeytingCat.carrier
/-- Bundle a modal Heyting algebra as an object of `ModalHeytingCat.{u}`. -/
abbrev of (H : Type u) [ModalHeytingAlgebra H] : ModalHeytingCat.{u} := ⟨H⟩
/-- Morphisms in `ModalHeytingCat.{u}`. -/
@[ext] structure Hom (M₁ M₂ : ModalHeytingCat.{u}) where
  /-- Underlying modal Heyting homomorphism. -/
  hom' : ModalHeytingHom M₁ M₂
instance instCategory : Category ModalHeytingCat.{u} where
  Hom M₁ M₂ := Hom M₁ M₂; id M := ⟨ModalHeytingHom.id M⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (ModalHeytingHom.comp_id _)
  comp_id _ := Hom.ext (ModalHeytingHom.id_comp _)
  assoc f g h := Hom.ext (ModalHeytingHom.comp_assoc h.hom' g.hom' f.hom').symm
instance instConcreteCategory : ConcreteCategory ModalHeytingCat.{u} (ModalHeytingHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk; hom_ofHom _ := rfl; ofHom_hom _ := rfl
  id_apply _ := ModalHeytingHom.id_apply _; comp_apply _ _ _ := ModalHeytingHom.comp_apply _ _ _
/-- Underlying `ModalHeytingHom` of a morphism in `ModalHeytingCat.{u}`. -/
abbrev Hom.hom {M₁ M₂ : ModalHeytingCat.{u}} (f : Hom M₁ M₂) : ModalHeytingHom M₁ M₂ := f.hom'
/-- Bundle a `ModalHeytingHom` as a morphism in `ModalHeytingCat.{u}`. -/
abbrev ofHom {H₁ H₂ : Type u} [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
    (f : ModalHeytingHom H₁ H₂) : of H₁ ⟶ of H₂ := Hom.mk f
@[ext] theorem hom_ext {M₁ M₂ : ModalHeytingCat.{u}} {f g : M₁ ⟶ M₂} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf
/-- Construct a categorical isomorphism in `ModalHeytingCat.{u}` from a `ModalHeytingEquiv`. -/
def Iso.mk {M₁ M₂ : ModalHeytingCat.{u}} (e : ModalHeytingEquiv M₁ M₂) : M₁ ≅ M₂ where
  hom := ofHom e.toModalHeytingHom; inv := ofHom e.symm.toModalHeytingHom
  hom_inv_id := hom_ext (ModalHeytingHom.ext fun x ↦ by
    change (e.symm.toModalHeytingHom.comp e.toModalHeytingHom) x = ModalHeytingHom.id M₁ x; simp)
  inv_hom_id := hom_ext (ModalHeytingHom.ext fun y ↦ by
    change (e.toModalHeytingHom.comp e.symm.toModalHeytingHom) y = ModalHeytingHom.id M₂ y; simp)
end ModalHeytingCat
/-- Bundled category $\mathbb{ME}$ of modal Esakia spaces and ME-morphisms. -/
structure ModalEsakiaCat where
  /-- Underlying modal Esakia space carrier. -/
  carrier : Type u
  /-- Partial order instance on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- Topological space instance on `carrier`. -/
  [instTopSpace : TopologicalSpace carrier]
  [instCompactSpace : CompactSpace carrier]
  [instEsakiaSpace : EsakiaSpace carrier]
  /-- Modal Esakia space instance on `carrier`. -/
  [instModalEsakiaSpace : ModalEsakiaSpace carrier]
attribute [local instance] ModalEsakiaCat.instPartialOrder ModalEsakiaCat.instTopSpace
  ModalEsakiaCat.instCompactSpace ModalEsakiaCat.instEsakiaSpace
  ModalEsakiaCat.instModalEsakiaSpace
namespace ModalEsakiaCat
instance instCoeSort : CoeSort ModalEsakiaCat.{u} (Type u) := ⟨ModalEsakiaCat.carrier⟩
attribute [coe] ModalEsakiaCat.carrier
/-- Bundle a modal Esakia space as an object of `ModalEsakiaCat.{u}`. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] [ModalEsakiaSpace X] : ModalEsakiaCat.{u} := ⟨X⟩
/-- Morphisms in `ModalEsakiaCat.{u}`. -/
@[ext] structure Hom (X₁ X₂ : ModalEsakiaCat.{u}) where
  /-- Underlying ME-morphism. -/
  hom' : ModalEsakiaHom X₁ X₂
instance instCategory : Category ModalEsakiaCat.{u} where
  Hom X₁ X₂ := Hom X₁ X₂; id X := ⟨ModalEsakiaHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (by ext _; rfl); comp_id _ := Hom.ext (by ext _; rfl)
  assoc _ _ _ := Hom.ext (by ext _; rfl)
instance instConcreteCategory : ConcreteCategory ModalEsakiaCat.{u} (ModalEsakiaHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk; hom_ofHom _ := rfl; ofHom_hom _ := rfl
  id_apply _ := ModalEsakiaHom.id_apply _; comp_apply _ _ _ := ModalEsakiaHom.comp_apply _ _ _
/-- Underlying `ModalEsakiaHom` of a morphism in `ModalEsakiaCat.{u}`. -/
abbrev Hom.hom {X₁ X₂ : ModalEsakiaCat.{u}} (f : Hom X₁ X₂) : ModalEsakiaHom X₁ X₂ := f.hom'
/-- Bundle a `ModalEsakiaHom` as a morphism in `ModalEsakiaCat.{u}`. -/
abbrev ofHom {X₁ X₂ : Type u} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
    [EsakiaSpace X₁] [ModalEsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂]
    [CompactSpace X₂] [EsakiaSpace X₂] [ModalEsakiaSpace X₂] (f : ModalEsakiaHom X₁ X₂) :
    of X₁ ⟶ of X₂ := Hom.mk f
@[ext] theorem hom_ext {X₁ X₂ : ModalEsakiaCat.{u}} {f g : X₁ ⟶ X₂} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf
/-- Construct a categorical isomorphism in `ModalEsakiaCat.{u}` from a `ModalEsakiaIso`. -/
def Iso.mk {X₁ X₂ : ModalEsakiaCat.{u}} (e : ModalEsakiaIso X₁ X₂) : X₁ ≅ X₂ where
  hom := ofHom e.toModalEsakiaHom; inv := ofHom e.symm.toModalEsakiaHom
  hom_inv_id := hom_ext (ModalEsakiaHom.ext fun x ↦ by
    change e.symm.toModalEsakiaHom (e.toModalEsakiaHom x) = ModalEsakiaHom.id X₁ x; simp)
  inv_hom_id := hom_ext (ModalEsakiaHom.ext fun y ↦ by
    change e.toModalEsakiaHom (e.symm.toModalEsakiaHom y) = ModalEsakiaHom.id X₂ y; simp)
end ModalEsakiaCat

/-- Prime-filter functor $\mathbf{J} : \mathbb{MH}^{\mathrm{op}} \to \mathbb{ME}$. -/
@[expose] noncomputable def functorJ : ModalHeytingCat.{u}ᵒᵖ ⥤ ModalEsakiaCat.{u} where
  obj M := ModalEsakiaCat.of (HeytingSpectrum M.unop)
  map h := ModalEsakiaCat.ofHom h.unop.hom.toModalEsakiaHom
  map_id _ := ModalEsakiaCat.hom_ext ModalHeytingHom.toModalEsakiaHom_id
  map_comp _ _ := ModalEsakiaCat.hom_ext (ModalHeytingHom.toModalEsakiaHom_comp _ _)
/-- Clopen-upset functor $\mathbf{G} : \mathbb{ME} \to \mathbb{MH}^{\mathrm{op}}$. -/
@[expose] def functorG : ModalEsakiaCat.{u} ⥤ ModalHeytingCat.{u}ᵒᵖ where
  obj X := Opposite.op (ModalHeytingCat.of (ClopenUpperSet X))
  map f := (ModalHeytingCat.ofHom f.hom.toModalHeytingHom).op
  map_id _ := Quiver.Hom.unop_inj (ModalHeytingCat.hom_ext ModalEsakiaHom.toModalHeytingHom_id)
  map_comp f g := Quiver.Hom.unop_inj
    (ModalHeytingCat.hom_ext (ModalEsakiaHom.toModalHeytingHom_comp g.hom f.hom))
/-- Opposite-domain form $\mathbf{G} : \mathbb{ME}^{\mathrm{op}} \to \mathbb{MH}$. -/
@[expose] def functorGOp : ModalEsakiaCat.{u}ᵒᵖ ⥤ ModalHeytingCat.{u} where
  obj X := ModalHeytingCat.of (ClopenUpperSet X.unop)
  map f := ModalHeytingCat.ofHom f.unop.hom.toModalHeytingHom
  map_id _ := ModalHeytingCat.hom_ext ModalEsakiaHom.toModalHeytingHom_id
  map_comp _ _ := ModalHeytingCat.hom_ext (ModalEsakiaHom.toModalHeytingHom_comp _ _)
/-- Opposite-codomain form $\mathbf{J} : \mathbb{MH} \to \mathbb{ME}^{\mathrm{op}}$. -/
@[expose] noncomputable def functorJOp : ModalHeytingCat.{u} ⥤ ModalEsakiaCat.{u}ᵒᵖ where
  obj M := Opposite.op (ModalEsakiaCat.of (HeytingSpectrum M))
  map h := (ModalEsakiaCat.ofHom h.hom.toModalEsakiaHom).op
  map_id _ := Quiver.Hom.unop_inj (ModalEsakiaCat.hom_ext ModalHeytingHom.toModalEsakiaHom_id)
  map_comp f g := Quiver.Hom.unop_inj
    (ModalEsakiaCat.hom_ext (ModalHeytingHom.toModalEsakiaHom_comp g.hom f.hom))

/-- Left Figure 3: $\sigma_{H_2} \circ h = \mathbf{G}(\mathbf{J}(h)) \circ \sigma_{H_1}$. -/
theorem fig3_left_hom_comm {H₁ H₂ : Type*} [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
    (h : ModalHeytingHom H₁ H₂) : (sigmaModalEquiv H₂).toModalHeytingHom.comp h =
      h.toModalEsakiaHom.toModalHeytingHom.comp (sigmaModalEquiv H₁).toModalHeytingHom :=
  ModalHeytingHom.ext fun _ ↦ SetLike.ext fun _ ↦ by simp
/-- Categorical commutativity of the left diagram in `ModalHeytingCat.{u}`. -/
theorem fig3_left_comm {M₁ M₂ : ModalHeytingCat.{u}} (h : M₁ ⟶ M₂) :
    h ≫ (ModalHeytingCat.Iso.mk (sigmaModalEquiv M₂)).hom =
      (ModalHeytingCat.Iso.mk (sigmaModalEquiv M₁)).hom ≫ (functorJOp ⋙ functorGOp).map h :=
  ModalHeytingCat.hom_ext (fig3_left_hom_comm h.hom)
/-- Right Figure 3: $\epsilon_{X_2} \circ f = \mathbf{J}(\mathbf{G}(f)) \circ \epsilon_{X_1}$. -/
theorem fig3_right_hom_comm {X₁ X₂ : Type*} [PartialOrder X₁] [TopologicalSpace X₁]
    [CompactSpace X₁] [EsakiaSpace X₁] [ModalEsakiaSpace X₁] [PartialOrder X₂]
    [TopologicalSpace X₂] [CompactSpace X₂] [EsakiaSpace X₂] [ModalEsakiaSpace X₂]
    (f : ModalEsakiaHom X₁ X₂) : (evalModalEsakiaIso X₂).toModalEsakiaHom.comp f =
      f.toModalHeytingHom.toModalEsakiaHom.comp (evalModalEsakiaIso X₁).toModalEsakiaHom :=
  ModalEsakiaHom.ext fun _ ↦ HeytingSpectrum.ext fun _ ↦ by simp
/-- Categorical commutativity of the right diagram in `ModalEsakiaCat.{u}`. -/
theorem fig3_right_comm {X₁ X₂ : ModalEsakiaCat.{u}} (f : X₁ ⟶ X₂) :
    f ≫ (ModalEsakiaCat.Iso.mk (evalModalEsakiaIso X₂)).hom =
      (ModalEsakiaCat.Iso.mk (evalModalEsakiaIso X₁)).hom ≫ (functorG ⋙ functorJ).map f :=
  ModalEsakiaCat.hom_ext (fig3_right_hom_comm f.hom)
/-- Categorical dual equivalence $\mathbb{MH}^{\mathrm{op}} \simeq \mathbb{ME}$. -/
noncomputable def modalEsakiaDuality : ModalHeytingCat.{u}ᵒᵖ ≌ ModalEsakiaCat.{u} :=
  CategoryTheory.Equivalence.mk functorJ functorG
    (NatIso.ofComponents (fun M ↦ (ModalHeytingCat.Iso.mk (sigmaModalEquiv M.unop.carrier)).op)
      (fun h ↦ Quiver.Hom.unop_inj (fig3_left_comm h.unop).symm)).symm
    (NatIso.ofComponents (fun X ↦ ModalEsakiaCat.Iso.mk (evalModalEsakiaIso X.carrier))
      (fun f ↦ fig3_right_comm f)).symm
/-- Symmetric dual equivalence $\mathbb{ME}^{\mathrm{op}} \simeq \mathbb{MH}$. -/
noncomputable def modalEsakiaDualitySymm : ModalEsakiaCat.{u}ᵒᵖ ≌ ModalHeytingCat.{u} :=
  CategoryTheory.Equivalence.mk functorGOp functorJOp
    (NatIso.ofComponents (fun X ↦ (ModalEsakiaCat.Iso.mk (evalModalEsakiaIso X.unop.carrier)).op)
      (fun f ↦ Quiver.Hom.unop_inj (fig3_right_comm f.unop).symm)).symm
    (NatIso.ofComponents (fun M ↦ ModalHeytingCat.Iso.mk (sigmaModalEquiv M.carrier))
      (fun h ↦ fig3_left_comm h)).symm

/-! ### Non-Vacuity Witness on the Five-Element Non-Monotone Modal Heyting Algebra -/

/-- The dual space `ModalEsakiaCat.of (HeytingSpectrum Fig1Heyting)` is nontrivial with
non-monotone `clopenBox` and `clopenDiamond`. -/
theorem heytingSpectrum_fig1Heyting_nontrivial_nonmonotone :
    Nontrivial (ModalEsakiaCat.of (HeytingSpectrum Fig1Heyting)) ∧
      ¬ Monotone (clopenBox (X := HeytingSpectrum Fig1Heyting)) ∧
      ¬ Monotone (clopenDiamond (X := HeytingSpectrum Fig1Heyting)) := by
  let σ := sigmaModalEquiv Fig1Heyting; refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P₁, hP₁, _, hc₁⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
      (show ¬ Fig1Heyting.a ≤ .c by decide)
    obtain ⟨P₂, hP₂, hc₂, _⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
      (show ¬ Fig1Heyting.c ≤ .a by decide)
    exact ⟨⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, fun h ↦ hc₁ (HeytingSpectrum.mem_mk_iff.mp
      ((congrArg (Fig1Heyting.c ∈ ·) h) ▸ hc₂))⟩⟩
  · intro hm; apply fig1Box_not_monotone; intro x y hxy
    simpa [← Fig1Heyting.box_eq_fig1Box, ← OrderIsoClass.map_le_map_iff σ, σ.map_box] using
      hm ((OrderIsoClass.map_le_map_iff σ).mpr hxy)
  · intro hm; apply fig1Diamond_not_monotone; intro x y hxy
    simpa [← Fig1Heyting.diamond_eq_fig1Diamond, ← OrderIsoClass.map_le_map_iff σ, σ.map_diamond]
      using hm ((OrderIsoClass.map_le_map_iff σ).mpr hxy)
end Papers.arxiv_2504_08109
