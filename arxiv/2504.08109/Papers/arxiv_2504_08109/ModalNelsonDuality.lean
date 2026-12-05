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

public import Papers.arxiv_2504_08109.TwistEquivalence
public import Papers.arxiv_2504_08109.ModalEsakiaDuality
public import Mathlib.Order.PrimeSeparator
public import Mathlib.CategoryTheory.Equivalence

/-!
# Topological Duality for Modal Nelson Lattices

Formalizes Section 6.2 of Paula Menchón and Ricardo O. Rodriguez, *Twist-structures isomorphic to
modal Nelson lattices* (`arXiv:2504.08109`, `articuloversionfinal__1_.tex`, lines 1217–1311):
maximal prime filters and `filterClosed` ($\mathcal{C}(F)$), `ModalNelsonEsakiaSpace`
(`\label{F*}`, MNE-spaces), `heytingSpectrumModalNelsonEsakia`,
`idempotentSpectrumModalNelsonEsakia`, `distinguishedFilter` ($F_C$),
`evalSpectrum_image_distinguished` ($\epsilon_X[C] = \mathcal{C}(F_C)$), `ModalNelsonEsakiaHom`,
`ModalNelsonEsakiaIso`, `evalModalNelsonEsakiaIso`, `ModalNelsonEsakiaCat` ($\mathbb{MNE}$),
functors `functorL` ($\mathbf{L}$) and `functorK` ($\mathbf{K}$), `twistMneDuality`
($\mathbb{TW}^{\mathrm{op}} \simeq \mathbb{MNE}$), and `modalNelsonEsakiaDuality`
($\mathbb{MN}^{\mathrm{op}} \simeq \mathbb{MNE}$).

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_08109

open CategoryTheory Order
open Order.NelsonLattice (IdempotentHeyting canonicalBooleanFilter)
open ModalHeytingAlgebra (box diamond)
open scoped EsakiaIso

attribute [local instance] ModalHeytingCat.instModalHeytingAlgebra
attribute [local instance] ModalEsakiaCat.instPartialOrder ModalEsakiaCat.instTopSpace
attribute [local instance] ModalNelsonCat.str
attribute [local instance] ModalTwistCat.str
universe u

/-! ### Maximal Prime Filters, Closed Subsets $\mathcal{C}(F)$, and Separation -/

section FilterClosed
variable {H : Type*} [HeytingAlgebra H]

/-- For every prime filter $P \in X(H)$ of a Heyting algebra $H$, $D(H) \subseteq P$ holds if and
only if $P$ is maximal in $\langle X(H), \subseteq \rangle$. -/
theorem denseFilter_le_iff_isMax (P : HeytingSpectrum H) :
    Order.denseFilter H ≤ P.toPFilter ↔ IsMax P := by
  refine ⟨fun hP Q hPQ a haQ ↦ ?_, fun hmax d hd ↦ ?_⟩
  · have hd : a ⊔ aᶜ ∈ Order.denseFilter H :=
      Order.mem_denseFilter_iff.mpr (by rw [compl_sup, inf_comm, compl_inf_self])
    rcases HeytingSpectrum.sup_mem_iff.mp (hP hd) with haP | hacP
    · exact haP
    · exact False.elim (Q.bot_notMem (@inf_compl_eq_bot H _ a ▸
        HeytingSpectrum.inf_mem_iff.mpr ⟨haQ, hPQ hacP⟩))
  · have hbot : d ⇨ (⊥ : H) ∉ P := by
      rw [himp_bot, Order.mem_denseFilter_iff.mp hd]; exact P.bot_notMem
    obtain ⟨Q, hPQ, hdQ, _⟩ := (HeytingSpectrum.himp_notMem_iff P d ⊥).mp hbot
    exact hmax hPQ hdQ

/-- Closed set $\mathcal{C}(F) = \{P \in X(H) \mid F \subseteq P\}$ associated to a Boolean filter
$F$ of a Heyting algebra $H$. -/
def filterClosed (F : Order.BooleanFilter H) : Set (HeytingSpectrum H) :=
  { P : HeytingSpectrum H | (F : Set H) ⊆ P }

theorem filterClosed_def (F : Order.BooleanFilter H) :
    filterClosed F = { P : HeytingSpectrum H | (F : Set H) ⊆ P } := by rfl
@[simp, grind =] theorem mem_filterClosed_iff {F : Order.BooleanFilter H}
    {P : HeytingSpectrum H} : P ∈ filterClosed F ↔ ∀ a ∈ F, a ∈ P := Iff.rfl

/-- $\mathcal{C}(F)$ is an intersection of basic clopen sets $\sigma_H(a)$ for $a \in F$. -/
theorem filterClosed_eq_iInter (F : Order.BooleanFilter H) :
    filterClosed F = ⋂ a : { a : H // a ∈ F }, HeytingSpectrum.basicOpen a.1 := by
  ext P; simp only [mem_filterClosed_iff, Set.mem_iInter, HeytingSpectrum.mem_basicOpen_iff,
    Subtype.forall]

/-- $\mathcal{C}(F)$ is a closed subset of the Priestley topology on `HeytingSpectrum H`. -/
theorem isClosed_filterClosed (F : Order.BooleanFilter H) : IsClosed (filterClosed F) :=
  filterClosed_eq_iInter F ▸ isClosed_iInter fun a ↦
    (HeytingSpectrum.isClopen_basicOpen a.1).isClosed

/-- Every prime filter in $\mathcal{C}(F)$ is maximal because $D(H) \subseteq F \subseteq P$. -/
theorem filterClosed_subset_isMax (F : Order.BooleanFilter H) :
    filterClosed F ⊆ { P : HeytingSpectrum H | IsMax P } := fun P hP ↦
  (denseFilter_le_iff_isMax P).mp fun _ hd ↦
    hP (F.mem_of_compl_eq_bot (Order.mem_denseFilter_iff.mp hd))

/-- A Boolean filter element $a \in H$ lies in $F$ iff $\mathcal{C}(F) \subseteq \sigma_H(a)$,
proved via prime separation (`DistribLattice.prime_ideal_of_disjoint_filter_ideal`). -/
theorem filterClosed_subset_basicOpen_iff (F : Order.BooleanFilter H) (a : H) :
    filterClosed F ⊆ HeytingSpectrum.basicOpen a ↔ a ∈ F := by
  refine ⟨fun hsub ↦ ?_, fun ha P hP ↦ hP ha⟩
  by_contra haF
  have hdisj : Disjoint (F.toPFilter : Set H) (Order.Ideal.principal a : Set H) :=
    Set.disjoint_left.mpr fun z hzF hza ↦
      haF (F.mem_of_le (Order.Ideal.mem_principal.mp hza) hzF)
  obtain ⟨J, hJ, haJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  have hQF : (⟨hJ.toPrimePair.F, hJ.toPrimePair.F_isPrime⟩ : HeytingSpectrum H) ∈
      filterClosed F := fun x hxF ↦ by
    change x ∈ (hJ.toPrimePair.F : Set H); rw [← hJ.toPrimePair.compl_I_eq_F]
    exact Set.disjoint_left.mp hFJ hxF
  have haQ : a ∈ (hJ.toPrimePair.F : Set H) := hsub hQF
  rw [← hJ.toPrimePair.compl_I_eq_F] at haQ; exact haQ (haJ Order.Ideal.mem_principal_self)

end FilterClosed

/-! ### Modal Nelson Esakia Spaces and Spectral Realizations -/

/-- Modal Nelson–Esakia space (`MNE`-space): a modal Esakia space equipped with a
closed set `distinguished` ($C$) of maximal points satisfying condition `(F*)`. -/
class ModalNelsonEsakiaSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] extends ModalEsakiaSpace X where
  /-- Distinguished closed subset $C \subseteq \max(X)$. -/
  distinguished : Set X
  /-- Closedness of the distinguished subset $C$. -/
  isClosed_distinguished : IsClosed distinguished
  /-- Maximality inclusion $C \subseteq \max(X)$. -/
  distinguished_subset_max : distinguished ⊆ { x : X | IsMax x }
  /-- Compatibility `(F*)`: $C \subseteq U \cup V$ and $U \cap V = \emptyset$ imply
  $C \subseteq \square_{\eta_1} U \cup \Diamond_{\eta_2} V$. -/
  twist_compat : ∀ {U V : ClopenUpperSet X},
    distinguished ⊆ (U : Set X) ∪ V → U ⊓ V = ⊥ →
      distinguished ⊆ (clopenBox U : Set X) ∪ clopenDiamond V

theorem ModalNelsonEsakiaSpace.isMax_of_mem_distinguished {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] [ModalNelsonEsakiaSpace X]
    {x : X} (hx : x ∈ ModalNelsonEsakiaSpace.distinguished) : IsMax x :=
  ModalNelsonEsakiaSpace.distinguished_subset_max hx

/-- Proposition (L1231–1237): For any modal Heyting algebra $H$ and Boolean filter $F$ satisfying
condition `(F)`, $\langle X(H), \tau_H, \subseteq, \eta_\square, \eta_\Diamond, \mathcal{C}(F)
\rangle$ is an `MNE`-space. -/
@[expose, instance_reducible]
noncomputable def heytingSpectrumModalNelsonEsakia {H : Type*} [ModalHeytingAlgebra H]
    {F : Order.BooleanFilter H} (hF : IsModalTwistFilter F) :
    ModalNelsonEsakiaSpace (HeytingSpectrum H) where
  toModalEsakiaSpace := inferInstance
  distinguished := filterClosed F
  isClosed_distinguished := isClosed_filterClosed F
  distinguished_subset_max := filterClosed_subset_isMax F
  twist_compat {U V} hsub hdisj := by
    let a : H := (sigmaModalEquiv H).symm U; let b : H := (sigmaModalEquiv H).symm V
    have hUa : sigmaModalEquiv H a = U := (sigmaModalEquiv H).apply_symm_apply U
    have hVb : sigmaModalEquiv H b = V := (sigmaModalEquiv H).apply_symm_apply V
    have hab_mem : a ⊔ b ∈ F := (filterClosed_subset_basicOpen_iff F _).mp fun P hP ↦ by
      rw [HeytingSpectrum.mem_basicOpen_iff, HeytingSpectrum.sup_mem_iff]
      rcases hsub hP with hxU | hxV
      · exact Or.inl (mem_sigmaModalEquiv_iff.mp (hUa ▸ hxU))
      · exact Or.inr (mem_sigmaModalEquiv_iff.mp (hVb ▸ hxV))
    have hab_bot : a ⊓ b = ⊥ :=
      EquivLike.injective (sigmaModalEquiv H) (by rw [map_inf, hUa, hVb, hdisj, map_bot])
    have hbd : box a ⊔ diamond b ∈ F := (isModalTwistFilter_iff F).mp hF a b hab_bot hab_mem
    intro P hP; rcases HeytingSpectrum.sup_mem_iff.mp (hP hbd) with hba | hdb
    · left; have hm : P ∈ sigmaModalEquiv H (box a) := mem_sigmaModalEquiv_iff.mpr hba
      rwa [(sigmaModalEquiv H).map_box a, hUa, clopenUpperSet_box_apply] at hm
    · right; have hm : P ∈ sigmaModalEquiv H (diamond b) := mem_sigmaModalEquiv_iff.mpr hdb
      rwa [(sigmaModalEquiv H).map_diamond b, hVb, clopenUpperSet_diamond_apply] at hm

@[simp] theorem heytingSpectrumModalNelsonEsakia_toModalEsakiaSpace {H : Type*}
    [ModalHeytingAlgebra H] {F : Order.BooleanFilter H} (hF : IsModalTwistFilter F) :
    (heytingSpectrumModalNelsonEsakia hF).toModalEsakiaSpace =
      instModalEsakiaSpaceHeytingSpectrum H := by rfl
@[simp] theorem heytingSpectrumModalNelsonEsakia_distinguished {H : Type*}
    [ModalHeytingAlgebra H] {F : Order.BooleanFilter H} (hF : IsModalTwistFilter F) :
    @ModalNelsonEsakiaSpace.distinguished (HeytingSpectrum H) _ _ _ _
      (heytingSpectrumModalNelsonEsakia hF) = filterClosed F := by rfl

/-- Corollary `\label{asMEN-space}` (L1239–1241): Dual `MNE`-space associated to a modal Nelson
lattice `A` via its skeleton modal Heyting algebra `IdempotentHeyting A` and canonical Boolean
filter $F^*$. -/
@[expose, instance_reducible]
noncomputable def idempotentSpectrumModalNelsonEsakia (A : Type*) [ModalNelsonLattice A] :
    ModalNelsonEsakiaSpace (HeytingSpectrum (IdempotentHeyting A)) :=
  heytingSpectrumModalNelsonEsakia (isModalTwistFilter_canonicalBooleanFilter A)
@[simp] theorem idempotentSpectrumModalNelsonEsakia_distinguished (A : Type*)
    [ModalNelsonLattice A] :
    @ModalNelsonEsakiaSpace.distinguished (HeytingSpectrum (IdempotentHeyting A)) _ _ _ _
      (idempotentSpectrumModalNelsonEsakia A) = filterClosed (canonicalBooleanFilter A) := by rfl

/-! ### Dual Twist Pair $(\mathcal{U}(X), F_C)$ and $\epsilon_X[C] = \mathcal{C}(F_C)$ -/

section SpaceExplicit
variable (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
  [ModalNelsonEsakiaSpace X]

/-- Dual Boolean filter $F_C = \{U \in \mathcal{U}(X) \mid C \subseteq U\}$ associated to an
`MNE`-space `X` (Proposition L1246–1251). -/
def distinguishedFilter : Order.BooleanFilter (ClopenUpperSet X) where
  toPFilter := (Order.IsPFilter.of_def
    (F := { U : ClopenUpperSet X | ModalNelsonEsakiaSpace.distinguished ⊆ (U : Set X) })
    ⟨⊤, fun _ _ ↦ ClopenUpperSet.mem_top _⟩
    (fun U hU V hV ↦ ⟨U ⊓ V, Set.subset_inter hU hV, inf_le_left, inf_le_right⟩)
    (fun hUV hU _ hx ↦ hUV (hU hx))).toPFilter
  isBoolean' := Order.isBooleanFilter_iff.mpr fun U hUc x hxC ↦ by
    have hlow : (lowerClosure (U : Set X) : Set X) = Set.univ := by
      have hbot : ((Uᶜ : ClopenUpperSet X) : Set X) = ∅ := by rw [hUc, ClopenUpperSet.coe_bot]
      rw [ClopenUpperSet.coe_compl] at hbot; exact Set.compl_empty_iff.mp hbot
    obtain ⟨u, huU, hxu⟩ := mem_lowerClosure.mp (hlow ▸ Set.mem_univ x)
    exact ((ModalNelsonEsakiaSpace.isMax_of_mem_distinguished hxC).eq_of_le hxu) ▸ huU

theorem distinguishedFilter_def :
    (distinguishedFilter X : Set (ClopenUpperSet X)) =
      { U : ClopenUpperSet X | ModalNelsonEsakiaSpace.distinguished ⊆ (U : Set X) } := by rfl

/-- Proposition (L1246–1251): For every `MNE`-space `X`, `distinguishedFilter X` satisfies
condition `(F)`, so $(\mathcal{U}(X), F_C) \in \mathbb{TW}$. -/
theorem isModalTwistFilter_distinguishedFilter : IsModalTwistFilter (distinguishedFilter X) := by
  rw [isModalTwistFilter_iff]; intro U V hUV hsup
  have hcomp := ModalNelsonEsakiaSpace.twist_compat hsup hUV
  rwa [← clopenUpperSet_box_apply U, ← clopenUpperSet_diamond_apply V] at hcomp

/-- Theorem (L1258–1266): Spatial evaluation $\epsilon_X$ maps $C$ onto $\mathcal{C}(F_C)$. -/
theorem evalSpectrum_image_distinguished :
    EsakiaSpace.evalSpectrum '' (ModalNelsonEsakiaSpace.distinguished : Set X) =
      filterClosed (distinguishedFilter X) := by
  ext P; refine ⟨fun ⟨x, hxC, h⟩ U hU ↦ h ▸ hU hxC, fun hP ↦ ?_⟩
  rw [mem_filterClosed_iff] at hP
  obtain ⟨x, rfl⟩ := EsakiaSpace.evalSpectrum_surjective (X := X) P
  refine ⟨x, ?_, rfl⟩; by_contra hxC
  have hsep : ∀ c : ModalNelsonEsakiaSpace.distinguished,
      ∃ U : ClopenUpperSet X, c.1 ∈ U ∧ x ∉ U := fun c ↦ by
    have hnotle : ¬ c.1 ≤ x := fun hcx ↦
      hxC ((ModalNelsonEsakiaSpace.isMax_of_mem_distinguished c.2).eq_of_le hcx ▸ c.2)
    obtain ⟨S, hScl, hSup, hcS, hxS⟩ := exists_isClopen_upper_of_not_le hnotle
    exact ⟨ClopenUpperSet.ofIsClopen S hScl hSup, hcS, hxS⟩
  choose U hU_mem hU_notMem using hsep
  obtain ⟨s, hs⟩ := ModalNelsonEsakiaSpace.isClosed_distinguished.isCompact.elim_finite_subcover
    (fun c : ModalNelsonEsakiaSpace.distinguished ↦ (U c : Set X))
    (fun c ↦ (U c).isClopen.isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hU_mem ⟨y, hy⟩⟩)
  have hW_mem : s.sup U ∈ distinguishedFilter X := fun y hy ↦ by
    obtain ⟨c, hcs, hyc⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨c, hcs, hyc⟩
  obtain ⟨c, _, hxc⟩ := ClopenUpperSet.mem_finsetSup_iff.mp (hP (s.sup U) hW_mem)
  exact hU_notMem c hxc

end SpaceExplicit

@[simp, grind =] theorem mem_distinguishedFilter_iff {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] [ModalNelsonEsakiaSpace X]
    {U : ClopenUpperSet X} :
    U ∈ distinguishedFilter X ↔ ModalNelsonEsakiaSpace.distinguished ⊆ (U : Set X) := Iff.rfl

/-! ### MNE-Morphisms, MNE-Isomorphisms, and Functorial Propositions -/

/-- Definition (L1268–1271): An `MNE`-morphism between `MNE`-spaces is an `ME`-morphism sending
the distinguished subset $C_1$ into $C_2$. -/
structure ModalNelsonEsakiaHom (X₁ X₂ : Type*) [PartialOrder X₁] [TopologicalSpace X₁]
    [CompactSpace X₁] [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] [PartialOrder X₂]
    [TopologicalSpace X₂] [CompactSpace X₂] [EsakiaSpace X₂] [ModalNelsonEsakiaSpace X₂]
    extends ModalEsakiaHom X₁ X₂ where
  /-- Preservation of distinguished closed subsets $f[C_1] \subseteq C_2$. -/
  map_distinguished' :
    (toModalEsakiaHom : X₁ → X₂) '' ModalNelsonEsakiaSpace.distinguished ⊆
      ModalNelsonEsakiaSpace.distinguished

namespace ModalNelsonEsakiaHom
variable {X₁ X₂ X₃ : Type*} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
  [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂]
  [CompactSpace X₂] [EsakiaSpace X₂] [ModalNelsonEsakiaSpace X₂] [PartialOrder X₃]
  [TopologicalSpace X₃] [CompactSpace X₃] [EsakiaSpace X₃] [ModalNelsonEsakiaSpace X₃]
theorem toModalEsakiaHom_injective :
    Function.Injective (toModalEsakiaHom : ModalNelsonEsakiaHom X₁ X₂ → ModalEsakiaHom X₁ X₂)
  | ⟨_, _⟩, ⟨_, _⟩, h => by congr
instance instFunLike : FunLike (ModalNelsonEsakiaHom X₁ X₂) X₁ X₂ where
  coe f := f.toModalEsakiaHom
  coe_injective := DFunLike.coe_injective.comp toModalEsakiaHom_injective
instance instEsakiaHomClass : EsakiaHomClass (ModalNelsonEsakiaHom X₁ X₂) X₁ X₂ where
  map_monotone f := f.monotone'; map_continuous f := f.continuous_toFun
  exists_map_eq_of_map_le f := f.exists_map_eq_of_map_le'
@[ext] theorem ext {f g : ModalNelsonEsakiaHom X₁ X₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem coe_toModalEsakiaHom (f : ModalNelsonEsakiaHom X₁ X₂) :
    ⇑f.toModalEsakiaHom = f := by rfl
@[simp, grind =] theorem toModalEsakiaHom_apply (f : ModalNelsonEsakiaHom X₁ X₂) (x : X₁) :
    f.toModalEsakiaHom x = f x := by rfl
theorem map_distinguished (f : ModalNelsonEsakiaHom X₁ X₂) :
    f '' ModalNelsonEsakiaSpace.distinguished ⊆ ModalNelsonEsakiaSpace.distinguished :=
  f.map_distinguished'
theorem map_mem_distinguished (f : ModalNelsonEsakiaHom X₁ X₂) {x : X₁}
    (hx : x ∈ ModalNelsonEsakiaSpace.distinguished) :
    f x ∈ ModalNelsonEsakiaSpace.distinguished := f.map_distinguished ⟨x, hx, rfl⟩
variable (X₁) in
/-- Identity `MNE`-morphism on an `MNE`-space. -/
protected def id : ModalNelsonEsakiaHom X₁ X₁ where
  toModalEsakiaHom := ModalEsakiaHom.id X₁
  map_distinguished' := by rintro _ ⟨x, hx, rfl⟩; simpa [ModalEsakiaHom.id_apply] using hx
@[simp, grind =] theorem id_apply (x : X₁) : ModalNelsonEsakiaHom.id X₁ x = x :=
  ModalEsakiaHom.id_apply x
@[simp] theorem toModalEsakiaHom_id :
    (ModalNelsonEsakiaHom.id X₁).toModalEsakiaHom = ModalEsakiaHom.id X₁ := by rfl
/-- Composition of `MNE`-morphisms is an `MNE`-morphism. -/
def comp (g : ModalNelsonEsakiaHom X₂ X₃) (f : ModalNelsonEsakiaHom X₁ X₂) :
    ModalNelsonEsakiaHom X₁ X₃ where
  toModalEsakiaHom := g.toModalEsakiaHom.comp f.toModalEsakiaHom
  map_distinguished' := by
    rintro _ ⟨x, hx, rfl⟩; rw [ModalEsakiaHom.comp_apply]
    exact g.map_mem_distinguished (f.map_mem_distinguished hx)
@[simp, grind =] theorem comp_apply (g : ModalNelsonEsakiaHom X₂ X₃)
    (f : ModalNelsonEsakiaHom X₁ X₂) (x : X₁) : g.comp f x = g (f x) :=
  ModalEsakiaHom.comp_apply g.toModalEsakiaHom f.toModalEsakiaHom x
@[simp] theorem toModalEsakiaHom_comp (g : ModalNelsonEsakiaHom X₂ X₃)
    (f : ModalNelsonEsakiaHom X₁ X₂) :
    (g.comp f).toModalEsakiaHom = g.toModalEsakiaHom.comp f.toModalEsakiaHom := by rfl
/-- Proposition (L1280–1282): Pulling back along an `MNE`-morphism $f : X_1 \to X_2$ maps
$F_{C_2}$ into $F_{C_1}$. -/
theorem distinguishedFilter_le_comap (f : ModalNelsonEsakiaHom X₁ X₂) :
    distinguishedFilter X₂ ≤
      (distinguishedFilter X₁).comap f.toModalEsakiaHom.toModalHeytingHom.toHeytingHom := by
  intro U hU; rw [Order.BooleanFilter.mem_comap, mem_distinguishedFilter_iff]; intro x hx
  rw [SetLike.mem_coe, ModalHeytingHom.toHeytingHom_apply,
    ModalEsakiaHom.mem_toModalHeytingHom_iff]
  exact (mem_distinguishedFilter_iff.mp hU) (f.map_mem_distinguished hx)
end ModalNelsonEsakiaHom

/-- Bundled `MNE`-homeomorphism between modal Nelson–Esakia spaces. -/
structure ModalNelsonEsakiaIso (X₁ X₂ : Type*) [PartialOrder X₁] [TopologicalSpace X₁]
    [CompactSpace X₁] [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] [PartialOrder X₂]
    [TopologicalSpace X₂] [CompactSpace X₂] [EsakiaSpace X₂] [ModalNelsonEsakiaSpace X₂]
    extends ModalEsakiaIso X₁ X₂ where
  /-- Exact preservation of distinguished closed subsets $e[C_1] = C_2$. -/
  map_distinguished' :
    (toModalEsakiaIso : X₁ → X₂) '' ModalNelsonEsakiaSpace.distinguished =
      ModalNelsonEsakiaSpace.distinguished

namespace ModalNelsonEsakiaIso
variable {X₁ X₂ X₃ : Type*} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
  [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂]
  [CompactSpace X₂] [EsakiaSpace X₂] [ModalNelsonEsakiaSpace X₂] [PartialOrder X₃]
  [TopologicalSpace X₃] [CompactSpace X₃] [EsakiaSpace X₃] [ModalNelsonEsakiaSpace X₃]
theorem toModalEsakiaIso_injective :
    Function.Injective (toModalEsakiaIso : ModalNelsonEsakiaIso X₁ X₂ → ModalEsakiaIso X₁ X₂)
  | ⟨_, _⟩, ⟨_, _⟩, h => by congr
instance instEquivLike : EquivLike (ModalNelsonEsakiaIso X₁ X₂) X₁ X₂ where
  coe e := e.toModalEsakiaIso; inv e := e.toModalEsakiaIso.symm
  left_inv e x := e.toModalEsakiaIso.symm_apply_apply x
  right_inv e y := e.toModalEsakiaIso.apply_symm_apply y
  coe_injective' _ _ h _ := toModalEsakiaIso_injective (DFunLike.coe_injective h)
instance instOrderIsoClass : OrderIsoClass (ModalNelsonEsakiaIso X₁ X₂) X₁ X₂ where
  map_le_map_iff e _ _ := OrderIsoClass.map_le_map_iff e.toModalEsakiaIso
@[ext] theorem ext {e₁ e₂ : ModalNelsonEsakiaIso X₁ X₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying `ModalNelsonEsakiaHom` of a `ModalNelsonEsakiaIso`. -/
def toModalNelsonEsakiaHom (e : ModalNelsonEsakiaIso X₁ X₂) : ModalNelsonEsakiaHom X₁ X₂ where
  toModalEsakiaHom := e.toModalEsakiaIso.toModalEsakiaHom
  map_distinguished' := by
    have hcoe : (e.toModalEsakiaIso.toModalEsakiaHom : X₁ → X₂) = e.toModalEsakiaIso :=
      funext (ModalEsakiaIso.toModalEsakiaHom_apply e.toModalEsakiaIso)
    rw [hcoe]; exact e.map_distinguished'.subset
@[simp, grind =] theorem toModalNelsonEsakiaHom_apply (e : ModalNelsonEsakiaIso X₁ X₂)
    (x : X₁) : e.toModalNelsonEsakiaHom x = e x :=
  ModalEsakiaIso.toModalEsakiaHom_apply e.toModalEsakiaIso x
@[simp] theorem toModalEsakiaHom_toModalNelsonEsakiaHom (e : ModalNelsonEsakiaIso X₁ X₂) :
    e.toModalNelsonEsakiaHom.toModalEsakiaHom = e.toModalEsakiaIso.toModalEsakiaHom := by rfl
variable (X₁) in
/-- Identity `MNE`-homeomorphism on an `MNE`-space. -/
protected def refl : ModalNelsonEsakiaIso X₁ X₁ where
  toEsakiaIso := EsakiaIso.refl X₁; mem_eta₁_iff _ {_} _ := Iff.rfl
  compl_mem_eta₂_iff _ {_} _ := Iff.rfl; map_distinguished' := Set.image_id _
/-- Inverse of an `MNE`-homeomorphism. -/
protected def symm (e : ModalNelsonEsakiaIso X₁ X₂) : ModalNelsonEsakiaIso X₂ X₁ where
  toModalEsakiaIso := e.toModalEsakiaIso.symm
  map_distinguished' := by
    ext x; refine ⟨?_, fun hx ↦ ⟨e x, e.map_distinguished' ▸ ⟨x, hx, rfl⟩,
      ModalEsakiaIso.symm_apply_apply e.toModalEsakiaIso x⟩⟩
    rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := e.map_distinguished'.symm ▸ hy
    rwa [ModalEsakiaIso.symm_apply_apply]
@[simp, grind =] theorem symm_apply_apply (e : ModalNelsonEsakiaIso X₁ X₂) (x : X₁) :
    e.symm (e x) = x := ModalEsakiaIso.symm_apply_apply e.toModalEsakiaIso x
@[simp, grind =] theorem apply_symm_apply (e : ModalNelsonEsakiaIso X₁ X₂) (y : X₂) :
    e (e.symm y) = y := ModalEsakiaIso.apply_symm_apply e.toModalEsakiaIso y
end ModalNelsonEsakiaIso

/-- Spatial `MNE`-homeomorphism $\epsilon_X : X \xrightarrow{\sim} X(\mathcal{U}(X))$
(Theorem L1258–1266). -/
noncomputable def evalModalNelsonEsakiaIso (X : Type*) [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] [ModalNelsonEsakiaSpace X] :
    @ModalNelsonEsakiaIso X (HeytingSpectrum (ClopenUpperSet X)) _ _ _ _ _ _ _ _ _
      (heytingSpectrumModalNelsonEsakia (isModalTwistFilter_distinguishedFilter X)) :=
  @ModalNelsonEsakiaIso.mk X (HeytingSpectrum (ClopenUpperSet X)) _ _ _ _ _ _ _ _ _
    (heytingSpectrumModalNelsonEsakia (isModalTwistFilter_distinguishedFilter X))
    (evalModalEsakiaIso X) <| by
      have hfn : (evalModalEsakiaIso X : X → HeytingSpectrum (ClopenUpperSet X)) =
          EsakiaSpace.evalSpectrum := funext (evalModalEsakiaIso_apply (X := X))
      rw [hfn, heytingSpectrumModalNelsonEsakia_distinguished]
      exact evalSpectrum_image_distinguished X

@[simp, grind =] theorem evalModalNelsonEsakiaIso_apply {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] [ModalNelsonEsakiaSpace X] (x : X) :
    evalModalNelsonEsakiaIso X x = EsakiaSpace.evalSpectrum x := evalModalEsakiaIso_apply x

/-- Proposition (L1273–1275): A morphism $h : (\mathbf{M}_1, F_1) \to (\mathbf{M}_2, F_2)$ in
$\mathbb{TW}$ induces an `MNE`-morphism $X(h) = h^{-1}[-] : X(H_2) \to X(H_1)$. -/
noncomputable def ModalTwistCat.Hom.toModalNelsonEsakiaHom {P₁ P₂ : ModalTwistCat.{u}}
    (h : P₁ ⟶ P₂) :
    @ModalNelsonEsakiaHom (HeytingSpectrum P₂) (HeytingSpectrum P₁) _ _ _ _
      (heytingSpectrumModalNelsonEsakia P₂.isModalTwist) _ _ _ _
      (heytingSpectrumModalNelsonEsakia P₁.isModalTwist) :=
  @ModalNelsonEsakiaHom.mk (HeytingSpectrum P₂) (HeytingSpectrum P₁) _ _ _ _
    (heytingSpectrumModalNelsonEsakia P₂.isModalTwist) _ _ _ _
    (heytingSpectrumModalNelsonEsakia P₁.isModalTwist) h.hom.toModalEsakiaHom <| by
      rintro _ ⟨P, hP, rfl⟩; rw [heytingSpectrumModalNelsonEsakia_distinguished] at hP ⊢
      intro a ha; change a ∈ h.hom.toModalEsakiaHom P
      rw [ModalHeytingHom.mem_toModalEsakiaHom_iff]; exact hP (h.map_mem ha)

@[simp, grind =] theorem ModalTwistCat.Hom.mem_toModalNelsonEsakiaHom_iff
    {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) {P : HeytingSpectrum P₂} {a : P₁} :
    a ∈ h.toModalNelsonEsakiaHom P ↔ h.hom a ∈ P := ModalHeytingHom.mem_toModalEsakiaHom_iff
@[simp] theorem ModalTwistCat.Hom.toModalNelsonEsakiaHom_id (P : ModalTwistCat.{u}) :
    let _ := heytingSpectrumModalNelsonEsakia P.isModalTwist
    (𝟙 P : P ⟶ P).toModalNelsonEsakiaHom = ModalNelsonEsakiaHom.id (HeytingSpectrum P) := by
  let _ := heytingSpectrumModalNelsonEsakia P.isModalTwist
  refine ModalNelsonEsakiaHom.ext fun Q ↦ ?_
  change (𝟙 P : P ⟶ P).hom.toModalEsakiaHom Q = ModalEsakiaHom.id (HeytingSpectrum P) Q
  rw [ModalTwistCat.hom_id, ModalHeytingHom.toModalEsakiaHom_id]
@[simp] theorem ModalTwistCat.Hom.toModalNelsonEsakiaHom_comp {P₁ P₂ P₃ : ModalTwistCat.{u}}
    (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) :
    let _ := heytingSpectrumModalNelsonEsakia P₁.isModalTwist
    let _ := heytingSpectrumModalNelsonEsakia P₂.isModalTwist
    let _ := heytingSpectrumModalNelsonEsakia P₃.isModalTwist
    (f ≫ g).toModalNelsonEsakiaHom = f.toModalNelsonEsakiaHom.comp g.toModalNelsonEsakiaHom := by
  let _ := heytingSpectrumModalNelsonEsakia P₁.isModalTwist
  let _ := heytingSpectrumModalNelsonEsakia P₂.isModalTwist
  let _ := heytingSpectrumModalNelsonEsakia P₃.isModalTwist
  refine ModalNelsonEsakiaHom.ext fun Q ↦ ?_
  change (f ≫ g).hom.toModalEsakiaHom Q = (f.hom.toModalEsakiaHom.comp g.hom.toModalEsakiaHom) Q
  rw [ModalTwistCat.hom_comp, ModalHeytingHom.toModalEsakiaHom_comp]

section ToModalTwistHom
variable {X₁ X₂ X₃ : Type u} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
  [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂]
  [CompactSpace X₂] [EsakiaSpace X₂] [ModalNelsonEsakiaSpace X₂] [PartialOrder X₃]
  [TopologicalSpace X₃] [CompactSpace X₃] [EsakiaSpace X₃] [ModalNelsonEsakiaSpace X₃]
/-- Contravariant morphism $K(f) : (\mathcal{U}(X_2), F_{C_2}) \to (\mathcal{U}(X_1), F_{C_1})$
in `ModalTwistCat.{u}` induced by an `MNE`-morphism $f : X_1 \to X_2$. -/
def ModalNelsonEsakiaHom.toModalTwistHom (f : ModalNelsonEsakiaHom X₁ X₂) :
    ModalTwistCat.of (ClopenUpperSet X₂) (distinguishedFilter X₂)
        (isModalTwistFilter_distinguishedFilter X₂) ⟶
      ModalTwistCat.of (ClopenUpperSet X₁) (distinguishedFilter X₁)
        (isModalTwistFilter_distinguishedFilter X₁) :=
  ModalTwistCat.ofHom f.toModalEsakiaHom.toModalHeytingHom f.distinguishedFilter_le_comap
@[simp] theorem ModalNelsonEsakiaHom.toModalTwistHom_hom (f : ModalNelsonEsakiaHom X₁ X₂) :
    f.toModalTwistHom.hom = f.toModalEsakiaHom.toModalHeytingHom := by rfl
@[simp] theorem ModalNelsonEsakiaHom.toModalTwistHom_comp (g : ModalNelsonEsakiaHom X₂ X₃)
    (f : ModalNelsonEsakiaHom X₁ X₂) :
    (g.comp f).toModalTwistHom = g.toModalTwistHom ≫ f.toModalTwistHom :=
  ModalTwistCat.hom_ext (ModalEsakiaHom.toModalHeytingHom_comp _ _)
end ToModalTwistHom

@[simp] theorem ModalNelsonEsakiaHom.toModalTwistHom_id (X₁ : Type u) [PartialOrder X₁]
    [TopologicalSpace X₁] [CompactSpace X₁] [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] :
    (ModalNelsonEsakiaHom.id X₁).toModalTwistHom =
      𝟙 (ModalTwistCat.of (ClopenUpperSet X₁) (distinguishedFilter X₁)
        (isModalTwistFilter_distinguishedFilter X₁)) :=
  ModalTwistCat.hom_ext ModalEsakiaHom.toModalHeytingHom_id

/-- Proposition (L1288–1295): For $(\mathbf{M}, F) \in \mathbb{TW}$, $\sigma_H$ satisfies
$a \in F \iff \sigma_H(a) \in F_{\mathcal{C}(F)}$. -/
theorem sigmaModalEquiv_mem_distinguishedFilter_iff (P : ModalTwistCat.{u}) (a : P) :
    a ∈ P.filter ↔ sigmaModalEquiv P a ∈ @distinguishedFilter (HeytingSpectrum P) _ _ _ _
        (heytingSpectrumModalNelsonEsakia P.isModalTwist) := by
  let _ := heytingSpectrumModalNelsonEsakia P.isModalTwist
  rw [mem_distinguishedFilter_iff, heytingSpectrumModalNelsonEsakia_distinguished,
    coe_sigmaModalEquiv_apply, filterClosed_subset_basicOpen_iff]

/-- Set-image form of Proposition (L1288–1295): $\sigma_H[F] = F_{\mathcal{C}(F)}$. -/
theorem sigmaModalEquiv_image_filter (P : ModalTwistCat.{u}) :
    sigmaModalEquiv P '' (P.filter : Set P) = (@distinguishedFilter (HeytingSpectrum P) _ _ _ _
        (heytingSpectrumModalNelsonEsakia P.isModalTwist) :
        Set (ClopenUpperSet (HeytingSpectrum P))) := by
  let _ := heytingSpectrumModalNelsonEsakia P.isModalTwist
  ext U; refine ⟨?_, fun hU ↦ ⟨(sigmaModalEquiv P).symm U, ?_,
    (sigmaModalEquiv P).apply_symm_apply U⟩⟩
  · rintro ⟨a, ha, rfl⟩; exact (sigmaModalEquiv_mem_distinguishedFilter_iff P a).mp ha
  · exact (sigmaModalEquiv_mem_distinguishedFilter_iff P ((sigmaModalEquiv P).symm U)).mpr
      (by simpa [(sigmaModalEquiv P).apply_symm_apply] using hU)

/-! ### Category $\mathbb{MNE}$, Functors $\mathbf{L}, \mathbf{K}$, and Dual Equivalences -/

/-- Bundled category $\mathbb{MNE}$ of modal Nelson–Esakia spaces and `MNE`-morphisms. -/
structure ModalNelsonEsakiaCat where
  /-- Underlying `MNE`-space carrier. -/
  carrier : Type u
  /-- Partial order instance on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- Topological space instance on `carrier`. -/
  [instTopSpace : TopologicalSpace carrier]
  [instCompactSpace : CompactSpace carrier]
  [instEsakiaSpace : EsakiaSpace carrier]
  /-- Modal Nelson–Esakia space instance on `carrier`. -/
  [instModalNelsonEsakia : ModalNelsonEsakiaSpace carrier]
attribute [local instance] ModalNelsonEsakiaCat.instPartialOrder ModalNelsonEsakiaCat.instTopSpace
  ModalNelsonEsakiaCat.instCompactSpace ModalNelsonEsakiaCat.instEsakiaSpace
  ModalNelsonEsakiaCat.instModalNelsonEsakia
namespace ModalNelsonEsakiaCat
instance instCoeSort : CoeSort ModalNelsonEsakiaCat.{u} (Type u) := ⟨ModalNelsonEsakiaCat.carrier⟩
attribute [coe] ModalNelsonEsakiaCat.carrier
/-- Bundle a modal Nelson–Esakia space as an object of `ModalNelsonEsakiaCat.{u}`. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] [ModalNelsonEsakiaSpace X] : ModalNelsonEsakiaCat.{u} := ⟨X⟩
/-- Morphisms in `ModalNelsonEsakiaCat.{u}`. -/
@[ext] structure Hom (X₁ X₂ : ModalNelsonEsakiaCat.{u}) where
  /-- Underlying `MNE`-morphism. -/
  hom' : ModalNelsonEsakiaHom X₁ X₂
instance instCategory : Category ModalNelsonEsakiaCat.{u} where
  Hom X₁ X₂ := Hom X₁ X₂; id X := ⟨ModalNelsonEsakiaHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (ModalNelsonEsakiaHom.ext fun _ ↦ by simp)
  comp_id _ := Hom.ext (ModalNelsonEsakiaHom.ext fun _ ↦ by simp)
  assoc _ _ _ := Hom.ext (ModalNelsonEsakiaHom.ext fun _ ↦ by simp)
instance instConcreteCategory :
    ConcreteCategory ModalNelsonEsakiaCat.{u} (ModalNelsonEsakiaHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk; hom_ofHom _ := rfl; ofHom_hom _ := rfl
  id_apply _ := ModalNelsonEsakiaHom.id_apply _
  comp_apply _ _ _ := ModalNelsonEsakiaHom.comp_apply _ _ _
/-- Underlying `ModalNelsonEsakiaHom` of a morphism in `ModalNelsonEsakiaCat.{u}`. -/
abbrev Hom.hom {X₁ X₂ : ModalNelsonEsakiaCat.{u}} (f : Hom X₁ X₂) :
    ModalNelsonEsakiaHom X₁ X₂ := f.hom'
/-- Bundle a `ModalNelsonEsakiaHom` as a morphism in `ModalNelsonEsakiaCat.{u}`. -/
abbrev ofHom {X₁ X₂ : Type u} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
    [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂]
    [CompactSpace X₂] [EsakiaSpace X₂] [ModalNelsonEsakiaSpace X₂]
    (f : ModalNelsonEsakiaHom X₁ X₂) : of X₁ ⟶ of X₂ := Hom.mk f
@[ext] theorem hom_ext {X₁ X₂ : ModalNelsonEsakiaCat.{u}} {f g : X₁ ⟶ X₂} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf
@[simp] theorem hom_id (X : ModalNelsonEsakiaCat.{u}) :
    (𝟙 X : X ⟶ X).hom = ModalNelsonEsakiaHom.id X := by rfl
@[simp] theorem hom_comp {X₁ X₂ X₃ : ModalNelsonEsakiaCat.{u}} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl
@[simp] theorem hom_ofHom {X₁ X₂ : Type u} [PartialOrder X₁] [TopologicalSpace X₁]
    [CompactSpace X₁] [EsakiaSpace X₁] [ModalNelsonEsakiaSpace X₁] [PartialOrder X₂]
    [TopologicalSpace X₂] [CompactSpace X₂] [EsakiaSpace X₂] [ModalNelsonEsakiaSpace X₂]
    (f : ModalNelsonEsakiaHom X₁ X₂) : (ofHom f).hom = f := by rfl
/-- Construct an isomorphism in `ModalNelsonEsakiaCat.{u}` from a `ModalNelsonEsakiaIso`. -/
def Iso.mk {X₁ X₂ : ModalNelsonEsakiaCat.{u}} (e : ModalNelsonEsakiaIso X₁ X₂) : X₁ ≅ X₂ where
  hom := ofHom e.toModalNelsonEsakiaHom; inv := ofHom e.symm.toModalNelsonEsakiaHom
  hom_inv_id := hom_ext (ModalNelsonEsakiaHom.ext fun _ ↦ by simp)
  inv_hom_id := hom_ext (ModalNelsonEsakiaHom.ext fun _ ↦ by simp)
@[simp] theorem Iso.mk_hom {X₁ X₂ : ModalNelsonEsakiaCat.{u}} (e : ModalNelsonEsakiaIso X₁ X₂) :
    (Iso.mk e).hom.hom = e.toModalNelsonEsakiaHom := by rfl
@[simp] theorem Iso.mk_inv {X₁ X₂ : ModalNelsonEsakiaCat.{u}} (e : ModalNelsonEsakiaIso X₁ X₂) :
    (Iso.mk e).inv.hom = e.symm.toModalNelsonEsakiaHom := by rfl
end ModalNelsonEsakiaCat

/-- Contravariant functor $\mathbf{L} : \mathbb{TW}^{\mathrm{op}} \to \mathbb{MNE}$ sending
$(\mathbf{M}, F)$ to $\langle X(H), \tau_H, \subseteq, \eta_\square, \eta_\Diamond,
\mathcal{C}(F) \rangle$. -/
@[expose] noncomputable def functorL : ModalTwistCat.{u}ᵒᵖ ⥤ ModalNelsonEsakiaCat.{u} where
  obj P := @ModalNelsonEsakiaCat.of (HeytingSpectrum P.unop) _ _ _ _
    (heytingSpectrumModalNelsonEsakia P.unop.isModalTwist)
  map h := ModalNelsonEsakiaCat.Hom.mk h.unop.toModalNelsonEsakiaHom
  map_id P := ModalNelsonEsakiaCat.hom_ext (ModalTwistCat.Hom.toModalNelsonEsakiaHom_id P.unop)
  map_comp _ _ := ModalNelsonEsakiaCat.hom_ext
    (ModalTwistCat.Hom.toModalNelsonEsakiaHom_comp _ _)
theorem functorL_obj (P : ModalTwistCat.{u}ᵒᵖ) :
    functorL.obj P = @ModalNelsonEsakiaCat.of (HeytingSpectrum P.unop) _ _ _ _
      (heytingSpectrumModalNelsonEsakia P.unop.isModalTwist) := by rfl
theorem functorL_map {P₁ P₂ : ModalTwistCat.{u}ᵒᵖ} (h : P₁ ⟶ P₂) :
    functorL.map h = ModalNelsonEsakiaCat.Hom.mk h.unop.toModalNelsonEsakiaHom := by rfl

/-- Contravariant functor $\mathbf{K} : \mathbb{MNE} \to \mathbb{TW}^{\mathrm{op}}$ sending
$\mathcal{X}$ to $(\langle \mathcal{U}(X), \square_{\eta_1}, \Diamond_{\eta_2} \rangle, F_C)$. -/
@[expose] def functorK : ModalNelsonEsakiaCat.{u} ⥤ ModalTwistCat.{u}ᵒᵖ where
  obj X := Opposite.op (ModalTwistCat.of (ClopenUpperSet X) (distinguishedFilter X)
    (isModalTwistFilter_distinguishedFilter X))
  map f := f.hom.toModalTwistHom.op
  map_id X := Quiver.Hom.unop_inj (ModalNelsonEsakiaHom.toModalTwistHom_id X)
  map_comp f g := Quiver.Hom.unop_inj (ModalNelsonEsakiaHom.toModalTwistHom_comp g.hom f.hom)
theorem functorK_obj (X : ModalNelsonEsakiaCat.{u}) :
    functorK.obj X = Opposite.op (ModalTwistCat.of (ClopenUpperSet X) (distinguishedFilter X)
      (isModalTwistFilter_distinguishedFilter X)) := by rfl
theorem functorK_map {X₁ X₂ : ModalNelsonEsakiaCat.{u}} (f : X₁ ⟶ X₂) :
    functorK.map f = f.hom.toModalTwistHom.op := by rfl

/-- Opposite-domain form $\mathbf{K} : \mathbb{MNE}^{\mathrm{op}} \to \mathbb{TW}$. -/
@[expose] def functorKOp : ModalNelsonEsakiaCat.{u}ᵒᵖ ⥤ ModalTwistCat.{u} where
  obj X := ModalTwistCat.of (ClopenUpperSet X.unop) (distinguishedFilter X.unop)
    (isModalTwistFilter_distinguishedFilter X.unop)
  map f := f.unop.hom.toModalTwistHom
  map_id X := ModalNelsonEsakiaHom.toModalTwistHom_id X.unop
  map_comp f g := ModalNelsonEsakiaHom.toModalTwistHom_comp f.unop.hom g.unop.hom

/-- Opposite-codomain form $\mathbf{L} : \mathbb{TW} \to \mathbb{MNE}^{\mathrm{op}}$. -/
@[expose] noncomputable def functorLOp : ModalTwistCat.{u} ⥤ ModalNelsonEsakiaCat.{u}ᵒᵖ where
  obj P := Opposite.op (functorL.obj (.op P))
  map h := (functorL.map h.op).op
  map_id P := Quiver.Hom.unop_inj (functorL.map_id (.op P))
  map_comp f g := Quiver.Hom.unop_inj (functorL.map_comp g.op f.op)

private noncomputable def sigmaTwistIso (P : ModalTwistCat.{u}) :
    P ≅ functorKOp.obj (functorLOp.obj P) :=
  ModalTwistCat.Iso.mk (sigmaModalEquiv P) (sigmaModalEquiv_mem_distinguishedFilter_iff P)
private theorem eq_of_clopenUpperSet_eq {P : ModalTwistCat.{u}}
    {x y : ↑(functorKOp.obj (functorLOp.obj P))}
    (h : @Eq (ClopenUpperSet (HeytingSpectrum P)) x y) : x = y := h
private theorem sigmaTwistIso_hom_apply (P : ModalTwistCat.{u}) (a : P) :
    @Eq (ClopenUpperSet (HeytingSpectrum P)) ((sigmaTwistIso P).hom.hom a)
      (sigmaModalEquiv P a) :=
  (DFunLike.congr_fun (ModalTwistCat.Iso.mk_hom (P₂ := functorKOp.obj (functorLOp.obj P))
    (sigmaModalEquiv P) (sigmaModalEquiv_mem_distinguishedFilter_iff P)) a).trans
    (ModalHeytingEquiv.toModalHeytingHom_apply _ a)
private theorem functorLKOp_map_hom_apply {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂)
    (b : ↑(functorKOp.obj (functorLOp.obj P₁))) :
    @Eq (ClopenUpperSet (HeytingSpectrum P₂)) (((functorLOp ⋙ functorKOp).map h).hom b)
      (h.hom.toModalEsakiaHom.toModalHeytingHom b) := rfl
private theorem sigmaTwistIso_comm {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) :
    h ≫ (sigmaTwistIso P₂).hom = (sigmaTwistIso P₁).hom ≫ (functorLOp ⋙ functorKOp).map h := by
  refine ModalTwistCat.hom_ext (ModalHeytingHom.ext fun a ↦ eq_of_clopenUpperSet_eq ?_)
  rw [ModalTwistCat.hom_comp, ModalTwistCat.hom_comp, ModalHeytingHom.comp_apply,
    ModalHeytingHom.comp_apply, functorLKOp_map_hom_apply, sigmaTwistIso_hom_apply,
    sigmaTwistIso_hom_apply]
  have h' := DFunLike.congr_fun (fig3_left_hom_comm h.hom) a
  simpa [ModalHeytingHom.comp_apply, ModalHeytingEquiv.toModalHeytingHom_apply] using h'

private noncomputable def evalMneCatIso (X : ModalNelsonEsakiaCat.{u}) :
    X ≅ (functorK ⋙ functorL).obj X :=
  ModalNelsonEsakiaCat.Iso.mk (evalModalNelsonEsakiaIso X)
private theorem eq_of_heytingSpectrum_eq {X : ModalNelsonEsakiaCat.{u}}
    {x y : ↑((functorK ⋙ functorL).obj X)}
    (h : @Eq (HeytingSpectrum (ClopenUpperSet X)) x y) : x = y := h
private theorem evalMneCatIso_hom_apply (X : ModalNelsonEsakiaCat.{u}) (x : X) :
    @Eq (HeytingSpectrum (ClopenUpperSet X)) ((evalMneCatIso X).hom.hom x)
      (EsakiaSpace.evalSpectrum x) :=
  (DFunLike.congr_fun (ModalNelsonEsakiaCat.Iso.mk_hom (X₂ := (functorK ⋙ functorL).obj X)
    (evalModalNelsonEsakiaIso X)) x).trans
    ((ModalNelsonEsakiaIso.toModalNelsonEsakiaHom_apply _ x).trans
      (evalModalNelsonEsakiaIso_apply x))
private theorem functorKL_map_hom_apply {X₁ X₂ : ModalNelsonEsakiaCat.{u}} (f : X₁ ⟶ X₂)
    (Q : ↑((functorK ⋙ functorL).obj X₁)) :
    @Eq (HeytingSpectrum (ClopenUpperSet X₂)) (((functorK ⋙ functorL).map f).hom Q)
      (f.hom.toModalEsakiaHom.toModalHeytingHom.toModalEsakiaHom Q) := by
  let Q' : HeytingSpectrum (ClopenUpperSet X₁) := Q
  refine HeytingSpectrum.ext fun (U : ClopenUpperSet X₂) ↦ ?_
  change U ∈ f.hom.toModalTwistHom.toModalNelsonEsakiaHom Q' ↔
    U ∈ f.hom.toModalEsakiaHom.toModalHeytingHom.toModalEsakiaHom Q'
  rw [ModalTwistCat.Hom.mem_toModalNelsonEsakiaHom_iff,
    ModalNelsonEsakiaHom.toModalTwistHom_hom, ModalHeytingHom.mem_toModalEsakiaHom_iff]
private theorem evalMneIso_comm {X₁ X₂ : ModalNelsonEsakiaCat.{u}} (f : X₁ ⟶ X₂) :
    f ≫ (evalMneCatIso X₂).hom = (evalMneCatIso X₁).hom ≫ (functorK ⋙ functorL).map f := by
  refine ModalNelsonEsakiaCat.hom_ext
    (ModalNelsonEsakiaHom.ext fun x ↦ eq_of_heytingSpectrum_eq ?_)
  rw [ModalNelsonEsakiaCat.hom_comp, ModalNelsonEsakiaCat.hom_comp,
    ModalNelsonEsakiaHom.comp_apply, ModalNelsonEsakiaHom.comp_apply,
    functorKL_map_hom_apply, evalMneCatIso_hom_apply, evalMneCatIso_hom_apply]
  have h := DFunLike.congr_fun (fig3_right_hom_comm f.hom.toModalEsakiaHom) x
  simpa [ModalEsakiaHom.comp_apply, evalModalEsakiaIso_apply] using h

/-- Theorem (L1303–1305): Categorical dual equivalence $\mathbb{TW}^{\mathrm{op}} \simeq
\mathbb{MNE}$. -/
noncomputable def twistMneDuality : ModalTwistCat.{u}ᵒᵖ ≌ ModalNelsonEsakiaCat.{u} :=
  CategoryTheory.Equivalence.mk functorL functorK
    (NatIso.ofComponents (fun P ↦ (sigmaTwistIso P.unop).op)
      (fun h ↦ Quiver.Hom.unop_inj (sigmaTwistIso_comm h.unop).symm)).symm
    (NatIso.ofComponents (fun X ↦ evalMneCatIso X) (fun f ↦ evalMneIso_comm f)).symm
theorem twistMneDuality_functor : twistMneDuality.{u}.functor = functorL := by rfl
theorem twistMneDuality_inverse : twistMneDuality.{u}.inverse = functorK := by rfl

/-- Symmetric form $\mathbb{MNE}^{\mathrm{op}} \simeq \mathbb{TW}$. -/
noncomputable def mneTwistDuality : ModalNelsonEsakiaCat.{u}ᵒᵖ ≌ ModalTwistCat.{u} :=
  CategoryTheory.Equivalence.mk functorKOp functorLOp
    (NatIso.ofComponents (fun X ↦ (evalMneCatIso X.unop).op)
      (fun f ↦ Quiver.Hom.unop_inj (evalMneIso_comm f.unop).symm)).symm
    (NatIso.ofComponents (fun P ↦ sigmaTwistIso P) (fun h ↦ sigmaTwistIso_comm h)).symm
theorem mneTwistDuality_functor : mneTwistDuality.{u}.functor = functorKOp := by rfl
theorem mneTwistDuality_inverse : mneTwistDuality.{u}.inverse = functorLOp := by rfl

/-- Corollary (L1308–1310): Topological duality $\mathbb{MN}^{\mathrm{op}} \simeq \mathbb{MNE}$
via $\mathbf{L} \circ \mathbf{F}$ and $\mathbf{K} \circ \mathbf{E}^{\mathrm{op}}$. -/
noncomputable def modalNelsonEsakiaDuality :
    ModalNelsonCat.{u}ᵒᵖ ≌ ModalNelsonEsakiaCat.{u} :=
  nelsonTwistEquivalence.op.trans twistMneDuality
theorem modalNelsonEsakiaDuality_functor :
    modalNelsonEsakiaDuality.{u}.functor = functorF.op ⋙ functorL := by rfl
theorem modalNelsonEsakiaDuality_inverse :
    modalNelsonEsakiaDuality.{u}.inverse = functorK ⋙ functorE.op := by rfl

/-- Symmetric form $\mathbb{MNE}^{\mathrm{op}} \simeq \mathbb{MN}$ via
$\mathbf{E} \circ \mathbf{K}$ and $\mathbf{L}^{\mathrm{op}} \circ \mathbf{F}$. -/
noncomputable def mneNelsonDuality : ModalNelsonEsakiaCat.{u}ᵒᵖ ≌ ModalNelsonCat.{u} :=
  mneTwistDuality.trans nelsonTwistEquivalence.symm
theorem mneNelsonDuality_functor : mneNelsonDuality.{u}.functor = functorKOp ⋙ functorE := by rfl
theorem mneNelsonDuality_inverse : mneNelsonDuality.{u}.inverse = functorF ⋙ functorLOp := by rfl

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `Fig2Nelson`: `(functorF.op ⋙ functorL).obj (.op (ModalNelsonCat.of
Fig2Nelson))` is nontrivial with non-monotone `clopenBox` and `clopenDiamond`, empty
`distinguished` subset (as `Fig2Nelson` is centered), and recovers `ModalNelsonCat.of Fig2Nelson`
along `functorKOp ⋙ functorE`. -/
theorem fig2Nelson_modalNelsonEsakia_witness :
    let N₀ : ModalNelsonCat.{0} := ModalNelsonCat.of Fig2Nelson
    let X₀ : ModalNelsonEsakiaCat.{0} := (functorF.op ⋙ functorL).obj (.op N₀)
    Nontrivial X₀ ∧ ¬ Monotone (clopenBox (X := X₀)) ∧ ¬ Monotone (clopenDiamond (X := X₀)) ∧
      ModalNelsonEsakiaSpace.distinguished (X := X₀) = ∅ ∧
      Nonempty ((functorKOp ⋙ functorE).obj (.op X₀) ≅ N₀) := by
  dsimp only
  let N₀ : ModalNelsonCat.{0} := ModalNelsonCat.of Fig2Nelson
  let X₀ : ModalNelsonEsakiaCat.{0} := (functorF.op ⋙ functorL).obj (.op N₀)
  let e : ModalHeytingEquiv Fig1Heyting (functorF.obj N₀) :=
    canonicalTwistHeytingEquiv (isModalTwistFilter_full Fig1Heyting)
  let τ : ModalHeytingEquiv Fig1Heyting (ClopenUpperSet X₀) :=
    e.trans (sigmaModalEquiv (functorF.obj N₀))
  refine ⟨?_, ?_, ?_, ?_,
    ⟨functorE.mapIso (sigmaTwistIso (functorF.obj N₀)).symm ≪≫ (alphaIso N₀).symm⟩⟩
  · change Nontrivial (HeytingSpectrum (functorF.obj N₀))
    obtain ⟨P₁, hP₁, _, hc₁⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
      (by rw [OrderIsoClass.map_le_map_iff e]; decide : ¬ e Fig1Heyting.a ≤ e Fig1Heyting.c)
    obtain ⟨P₂, hP₂, hc₂, _⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
      (by rw [OrderIsoClass.map_le_map_iff e]; decide : ¬ e Fig1Heyting.c ≤ e Fig1Heyting.a)
    exact ⟨⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, fun h ↦ hc₁
      (congrArg (fun Q : HeytingSpectrum (functorF.obj N₀) ↦ e Fig1Heyting.c ∈ Q) h ▸ hc₂)⟩⟩
  · intro hm; apply fig1Box_not_monotone; intro x y hxy
    have hle := hm ((OrderIsoClass.map_le_map_iff τ).mpr hxy)
    rw [← clopenUpperSet_box_apply, ← clopenUpperSet_box_apply, ← τ.map_box, ← τ.map_box,
      OrderIsoClass.map_le_map_iff τ] at hle; exact hle
  · intro hm; apply fig1Diamond_not_monotone; intro x y hxy
    have hle := hm ((OrderIsoClass.map_le_map_iff τ).mpr hxy)
    rw [← clopenUpperSet_diamond_apply, ← clopenUpperSet_diamond_apply,
      ← τ.map_diamond, ← τ.map_diamond, OrderIsoClass.map_le_map_iff τ] at hle; exact hle
  · ext P; simp only [Set.mem_empty_iff_false, iff_false]; intro hP
    have hbot : (⊥ : IdempotentHeyting Fig2Nelson) ∈ canonicalBooleanFilter Fig2Nelson := by
      rw [Order.NelsonLattice.mem_canonicalBooleanFilter_iff,
        Order.NelsonLattice.mem_canonicalFilter_iff]
      refine ⟨fig2n5, ?_⟩; rw [fig2n5_fixed_points.1, sup_idem]
      have hsq : fig2n5 ^ 2 = (⊥ : Fig2Nelson) := le_bot_iff.mp <| calc
        fig2n5 ^ 2 = fig2n5 ^ 2 * fig2n5 ^ 2 := by rw [← sq, Order.NelsonLattice.sq_idem]
        _ = fig2n5 ^ 2 * (Order.FLewAlgebra.sneg fig2n5) ^ 2 := by rw [fig2n5_fixed_points.1]
        _ ≤ fig2n5 * Order.FLewAlgebra.sneg fig2n5 :=
          ResiduatedLattice.mul_mono (Order.FLewAlgebra.sq_le_self _)
            (Order.FLewAlgebra.sq_le_self _)
        _ = ⊥ := Order.FLewAlgebra.mul_sneg_le_bot fig2n5
      rw [hsq, Order.NelsonLattice.IdempotentHeyting.val_bot]
    exact HeytingSpectrum.bot_notMem P (hP hbot)

/-- Non-vacuity witness with nonempty `distinguished = {P | IsMax P}` of cardinality 2 on the
dual `MNE`-space of the 4-element dead-end modal Heyting algebra `Bool × Bool` with its dense
Boolean filter. -/
theorem boolProd_modalNelsonEsakia_witness :
    ∃ (P₀ : ModalTwistCat.{0}) (P₁ P₂ : functorL.obj (.op P₀)),
      (P₀ : Type) = (Bool × Bool) ∧ P₁ ≠ P₂ ∧
      ModalNelsonEsakiaSpace.distinguished (X := functorL.obj (.op P₀)) = {P₁, P₂} ∧
      ModalNelsonEsakiaSpace.distinguished (X := functorL.obj (.op P₀)) =
        {P : functorL.obj (.op P₀) | IsMax P} ∧
      Nonempty (functorL.obj (.op P₀) ≅
        (functorF.op ⋙ functorL).obj (.op (functorE.obj P₀))) := by
  let _ : ModalHeytingAlgebra (Bool × Bool) :=
    { box := fun _ ↦ ⊤, diamond := fun _ ↦ ⊥,
      box_inf_diamond_compl_inf_eq_bot := fun _ _ ↦ inf_bot_eq ⊤ }
  have hF : IsModalTwistFilter (⊥ : Order.BooleanFilter (Bool × Bool)) :=
    (isModalTwistFilter_iff _).mpr fun _ _ _ _ ↦ by
      change ⊤ ⊔ ⊥ ∈ _; rw [top_sup_eq]; exact Order.BooleanFilter.top_mem _
  let P₀ : ModalTwistCat.{0} :=
    ModalTwistCat.of (Bool × Bool) (⊥ : Order.BooleanFilter (Bool × Bool)) hF
  let X₀ : ModalNelsonEsakiaCat.{0} := functorL.obj (.op P₀)
  have hdist : ModalNelsonEsakiaSpace.distinguished (X := X₀) =
      filterClosed (⊥ : Order.BooleanFilter (Bool × Bool)) := rfl
  obtain ⟨F₁, hF₁, h1t, h1f⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
    (show ¬ (true, false) ≤ (false, true) by decide)
  obtain ⟨F₂, hF₂, h2f, h2t⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le
    (show ¬ (false, true) ≤ (true, false) by decide)
  let P₁ : X₀ := (⟨F₁, hF₁⟩ : HeytingSpectrum (Bool × Bool))
  let P₂ : X₀ := (⟨F₂, hF₂⟩ : HeytingSpectrum (Bool × Bool))
  refine ⟨P₀, P₁, P₂, rfl, fun h ↦ h1f (congrArg (fun Q : HeytingSpectrum (Bool × Bool) ↦
    (false, true) ∈ Q) h ▸ h2f), ?_, ?_,
    ⟨functorL.mapIso (nelsonTwistEquivalence.counitIso.app P₀).op⟩⟩
  · rw [hdist]; ext P; rw [mem_filterClosed_iff]; refine ⟨fun _ ↦ ?_, fun _ a ha ↦ ?_⟩
    · have huniq : ∀ Q R : HeytingSpectrum (Bool × Bool),
          ((true, false) ∈ Q ↔ (true, false) ∈ R) →
          ((false, true) ∈ Q ↔ (false, true) ∈ R) → Q = R := fun Q R htf hft ↦ by
        ext ⟨_ | _, _ | _⟩
        · exact ⟨fun h ↦ False.elim (Q.bot_notMem h), fun h ↦ False.elim (R.bot_notMem h)⟩
        · exact hft
        · exact htf
        · exact ⟨fun _ ↦ R.top_mem, fun _ ↦ Q.top_mem⟩
      rcases HeytingSpectrum.sup_mem_iff.mp
          (show ((true, false) ⊔ (false, true) : Bool × Bool) ∈ P from P.top_mem) with h1 | h2
      · left; exact huniq P P₁ ⟨fun _ ↦ h1t, fun _ ↦ h1⟩
          ⟨fun h ↦ False.elim (P.bot_notMem (HeytingSpectrum.inf_mem_iff.mpr ⟨h1, h⟩)),
            fun h ↦ absurd h h1f⟩
      · right; exact huniq P P₂
          ⟨fun h ↦ False.elim (P.bot_notMem (HeytingSpectrum.inf_mem_iff.mpr ⟨h, h2⟩)),
            fun h ↦ absurd h h2t⟩ ⟨fun _ ↦ h2f, fun _ ↦ h2⟩
    · change a ∈ (⊥ : Order.BooleanFilter (Bool × Bool)) at ha
      rw [Order.BooleanFilter.mem_bot] at ha
      exact ((compl_compl a).symm.trans (by rw [ha, compl_bot])) ▸ P.top_mem
  · rw [hdist]; ext P; rw [mem_filterClosed_iff]
    change (∀ a ∈ (⊥ : Order.BooleanFilter (Bool × Bool)), a ∈ P) ↔ IsMax P
    rw [← denseFilter_le_iff_isMax P]
    exact ⟨fun h d hd ↦ h d (Order.BooleanFilter.mem_bot.mpr (Order.mem_denseFilter_iff.mp hd)),
      fun h d hd ↦ h (Order.mem_denseFilter_iff.mpr (Order.BooleanFilter.mem_bot.mp hd))⟩

end Papers.arxiv_2504_08109
