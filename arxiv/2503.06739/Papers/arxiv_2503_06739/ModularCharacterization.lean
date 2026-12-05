module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, Luca
   Mesiti, "$\mu$-elements: An extension of essential elements", arXiv:2503.06739 (v1),
   https://arxiv.org/abs/2503.06739v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MultiplicativeLattice.Noether
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2503_06739.Defs

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Topological and Modular Characterizations of $\mu$-Elements and $\mu$-Closedness

This module formalizes the second half of Section 5 of Caviglia, Goswami, and Mesiti,
*$\mu$-elements: An extension of essential elements* (`arXiv:2503.06739v1`), establishing the
complete characterizations of $\mu$-elements and $\mu$-closedness in frames of open sets, power
sets, and arbitrary modular quantales and modular lattices under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_06739.isEssentialElement_opens_iff_dense`,
  `Papers.arxiv_2503_06739.isIrreducibleElement_opens_iff_isPreirreducible`,
  `Papers.arxiv_2503_06739.isMuElement_opens_iff_dense_or_isPreirreducible`,
  `Papers.arxiv_2503_06739.isMuElement_opens_iff_dense_or_isIrreducible`: characterization of
  essential, irreducible, and $\mu$-elements in `TopologicalSpace.Opens X`.
- `Papers.arxiv_2503_06739.isMuElement_set_iff`: characterization of $\mu$-elements in the power
  set `Set X` as `∅`, `Set.univ`, and singletons via the discrete topology.
- `Papers.arxiv_2503_06739.IsAtom.isIrreducibleElement`,
  `Papers.arxiv_2503_06739.IsIrreducibleElement.isMuElement`,
  `Papers.arxiv_2503_06739.isIrreducibleElement_and_not_infIrred_singleton_fin3`,
  `Papers.arxiv_2503_06739.infIrred_and_not_isIrreducibleElement_pair_fin3`: properties of
  irreducible elements and concrete separation from meet-irreducible (`InfIrred`) elements.
- `Papers.arxiv_2503_06739.isMuElement_iff_isEssentialElement_or_isIrreducibleElement`,
  `Papers.arxiv_2503_06739.isMuElementDown_iff_isEssentialDown_or_isIrreducibleElement`: main
  characterization of $\mu$-elements in modular lattices and modular quantales.
- `Papers.arxiv_2503_06739.isIrreducibleElement_toDual_Iic_iff`,
  `Papers.arxiv_2503_06739.exists_disjoint_ideals_le_span_quotient_pid`,
  `Papers.arxiv_2503_06739.not_isIrreducibleElement_span_quotient_pid`: explicit ideal witnesses
  and irreducibility characterization for quotient rings of principal ideal domains.
- `Papers.arxiv_2503_06739.isMuElement_socle_iff_isEssentialElement_of_exists_ne_isAtom`,
  `Papers.arxiv_2503_06739.isEssentialElement_socle_of_isAtomic`,
  `Papers.arxiv_2503_06739.isEssentialElement_sSup_iff_maximal_sSupIndep`,
  `Papers.arxiv_2503_06739.isMuElement_sSup_iff_of_sSupIndep`,
  `Papers.arxiv_2503_06739.isMuElement_sSup_iff_of_nonempty_sSupIndep`: socle and independent
  subset characterizations in modular complete lattices.
- `Papers.arxiv_2503_06739.isMuClosed_iff_isEssentiallyClosed_and_not_isIrreducibleElement`,
  `Papers.arxiv_2503_06739.IsEssentiallyClosed.of_Iic`,
  `Papers.arxiv_2503_06739.IsMuClosed.of_Iic`: characterization of $\mu$-closedness and
  transitivity of essential closedness and $\mu$-closedness across downsets in modular lattices.

## Source correspondence

Corresponds to `muel.tex` (`arXiv:2503.06739v1`), Section 5
(`\label{chmu}`, lines 581--674):
- Theorem `\label{theorcharactopens}` (lines 581--594): `isEssentialElement_opens_iff_dense`,
  `isIrreducibleElement_opens_iff_isPreirreducible`,
  `isMuElement_opens_iff_dense_or_isPreirreducible`,
  `isMuElement_opens_iff_dense_or_isIrreducible`, `isMuElement_opens_iff_of_ne_bot`.
- Corollary 5.7 (lines 598--604): `isMuElement_set_iff`.
- Definition `\label{defirreducible}` (5.1) & Remarks 5.8 and 5.10 (lines 608--615, 629--631):
  `OrderIso.isIrreducibleElement_iff`, `isIrreducibleElement_bot`, `IsIrreducibleElement.of_le`,
  `isIrreducibleElement_coe_Iic_iff`, `IsAtom.isIrreducibleElement`,
  `IsIrreducibleElement.isMuElement`, `isIrreducibleElement_and_not_infIrred_singleton_fin3`,
  `infIrred_and_not_isIrreducibleElement_pair_fin3`.
- Theorem `\label{theorcharact}` (lines 619--627):
  `isMuElement_iff_isEssentialElement_or_isIrreducibleElement`,
  `isMuElementDown_iff_isEssentialDown_or_isIrreducibleElement`.
- Remark 5.11 (lines 633--636): `isIrreducibleElement_toDual_Iic_iff`,
  `isMuElement_toDual_Iic_iff_of_modular`, `exists_disjoint_ideals_le_span_quotient_pid`,
  `not_isIrreducibleElement_span_quotient_pid`.
- Remark 5.12 (lines 638--641): `socle_eq_bot_of_not_exists_isAtom`, `socle_eq_of_unique_isAtom`,
  `isIrreducibleElement_socle_of_subsingleton_isAtom`,
  `not_isIrreducibleElement_socle_of_exists_ne_isAtom`,
  `isMuElement_socle_iff_isEssentialElement_of_exists_ne_isAtom`,
  `isEssentialElement_socle_of_isAtomic`, `isMuElement_socle_of_isAtomic`.
- Remark 5.13 (lines 645--647): `isEssentialElement_sSup_iff_maximal_sSupIndep`,
  `not_isIrreducibleElement_sSup_of_sSupIndep`, `isMuElement_sSup_iff_of_sSupIndep`,
  `isMuElement_sSup_iff_of_nonempty_sSupIndep`.
- Theorem `\label{charmuclosed}` (lines 649--663): `isEssentiallyClosed_top`, `isMuClosed_top`,
  `isMuClosed_iff_isEssentiallyClosed_and_not_isIrreducibleElement`, `isMuClosed_iff_eq_top_or`.
- Corollary 5.15 (lines 667--673): `IsEssentiallyClosed.of_Iic`, `IsMuClosed.of_Iic`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_06739

/-! ### Open Sets of a Topological Space and Power Sets -/

private lemma opens_ne_bot_iff {X : Type*} [TopologicalSpace X] {U : TopologicalSpace.Opens X} :
    U ≠ ⊥ ↔ (U : Set X).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ne_eq, TopologicalSpace.Opens.coe_eq_empty]

private lemma inf_inf_self_left {L : Type*} [SemilatticeInf L] (a b c : L) :
    a ⊓ (b ⊓ c) = (a ⊓ b) ⊓ (a ⊓ c) :=
  le_antisymm (le_inf (inf_le_inf_left a inf_le_left) (inf_le_inf_left a inf_le_right))
    (le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))

/-- An open subset $U \in \mathrm{Open}(X)$ is an essential element of the frame of open subsets
if and only if $U$ is dense in $X$. -/
theorem isEssentialElement_opens_iff_dense {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} :
    IsEssentialElement U ↔ Dense (U : Set X) := by
  rw [isEssentialElement_iff, dense_iff_inter_open]
  constructor
  · intro hU V hV hVne
    have hinf := (opens_ne_bot_iff.mp (hU ⟨V, hV⟩ (opens_ne_bot_iff.mpr hVne)))
    rwa [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_mk, Set.inter_comm] at hinf
  · intro hU V hVne
    rw [opens_ne_bot_iff, TopologicalSpace.Opens.coe_inf, Set.inter_comm]
    exact hU V.1 V.2 (opens_ne_bot_iff.mp hVne)

/-- An open subset $U \in \mathrm{Open}(X)$ is an irreducible element of the frame of open subsets
if and only if $U$ is preirreducible as a subset of $X$ (allowing the empty open set). -/
theorem isIrreducibleElement_opens_iff_isPreirreducible {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} :
    IsIrreducibleElement U ↔ IsPreirreducible (U : Set X) := by
  rw [isIrreducibleElement_iff]
  constructor
  · intro hU u v hu hv hUu hUv
    let V : TopologicalSpace.Opens X := U ⊓ ⟨u, hu⟩
    let W : TopologicalSpace.Opens X := U ⊓ ⟨v, hv⟩
    have hVne : V ≠ ⊥ := opens_ne_bot_iff.mpr (by simpa [V] using hUu)
    have hWne : W ≠ ⊥ := opens_ne_bot_iff.mpr (by simpa [W] using hUv)
    obtain ⟨x, hx⟩ := (opens_ne_bot_iff (U := V ⊓ W)).mp fun hbot ↦
      (hU V W inf_le_left inf_le_left hbot).elim hVne hWne
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_mk,
      Set.mem_inter_iff, V, W] at hx
    exact ⟨x, hx.1.1, hx.1.2, hx.2.2⟩
  · intro hU V W hVU hWU hVW
    by_contra hnot
    push Not at hnot
    have hUV : ((U : Set X) ∩ V).Nonempty := by
      rw [Set.inter_eq_self_of_subset_right hVU]
      exact opens_ne_bot_iff.mp hnot.1
    have hUW : ((U : Set X) ∩ W).Nonempty := by
      rw [Set.inter_eq_self_of_subset_right hWU]
      exact opens_ne_bot_iff.mp hnot.2
    obtain ⟨x, _, hxV, hxW⟩ := hU V.1 W.1 V.2 W.2 hUV hUW
    have hmem : x ∈ (V ⊓ W : TopologicalSpace.Opens X) := ⟨hxV, hxW⟩
    rw [hVW] at hmem
    exact hmem

/-- An open subset $U \in \mathrm{Open}(X)$ is an irreducible element if and only if $U = \bot$
or $U$ is an irreducible subset of $X$. -/
theorem isIrreducibleElement_opens_iff_eq_bot_or_isIrreducible {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} :
    IsIrreducibleElement U ↔ U = ⊥ ∨ IsIrreducible (U : Set X) := by
  rw [isIrreducibleElement_opens_iff_isPreirreducible]
  by_cases hU : U = ⊥
  · simp [hU, isPreirreducible_empty]
  · exact ⟨fun hp ↦ Or.inr ⟨opens_ne_bot_iff.mp hU, hp⟩,
      fun h ↦ (h.resolve_left hU).isPreirreducible⟩

/-- An open subset $U \in \mathrm{Open}(X)$ is a $\mu$-element in the frame of open subsets if and
only if $U$ is dense or preirreducible in $X$. -/
theorem isMuElement_opens_iff_dense_or_isPreirreducible {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} :
    IsMuElement U ↔ Dense (U : Set X) ∨ IsPreirreducible (U : Set X) := by
  constructor
  · intro hmu
    by_cases hd : Dense (U : Set X)
    · exact Or.inl hd
    · refine Or.inr (isIrreducibleElement_opens_iff_isPreirreducible.mp ?_)
      have hness : ¬ IsEssentialElement U := mt isEssentialElement_opens_iff_dense.mp hd
      rw [isEssentialElement_iff] at hness
      push Not at hness
      obtain ⟨Z, hZne, hUZ⟩ := hness
      rw [isIrreducibleElement_iff]
      intro V W hVU hWU hVW
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hVne, hWne⟩
      have hUVZ : U ⊓ (V ⊔ Z) = V := by
        rw [inf_sup_left, inf_eq_right.mpr hVU, hUZ, sup_bot_eq]
      have hUWZ : U ⊓ (W ⊔ Z) = W := by
        rw [inf_sup_left, inf_eq_right.mpr hWU, hUZ, sup_bot_eq]
      have hVZ_WZ : (V ⊔ Z) ⊓ (W ⊔ Z) ≠ ⊥ := fun hbot ↦
        hZne (le_bot_iff.mp ((le_inf le_sup_right le_sup_right).trans hbot.le))
      have hne := isMuElement_iff_forall_two.mp hmu (V ⊔ Z) (W ⊔ Z) hVZ_WZ
        (hUVZ.symm ▸ hVne) (hUWZ.symm ▸ hWne)
      have heq : U ⊓ ((V ⊔ Z) ⊓ (W ⊔ Z)) = V ⊓ W := by
        rw [inf_inf_self_left, hUVZ, hUWZ]
      exact hne (heq.trans hVW)
  · rintro (hd | hp)
    · exact (isEssentialElement_opens_iff_dense.mpr hd).isMuElement
    · rw [isMuElement_iff_forall_two]
      intro V W _ hUV hUW
      rw [opens_ne_bot_iff, TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_inf]
      exact hp V.1 W.1 V.2 W.2 (opens_ne_bot_iff.mp hUV) (opens_ne_bot_iff.mp hUW)

/-- Characterization of $\mu$-elements in `TopologicalSpace.Opens X` separating the empty open set
from nonempty `IsIrreducible` subsets. -/
theorem isMuElement_opens_iff_dense_or_isIrreducible {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} :
    IsMuElement U ↔ U = ⊥ ∨ Dense (U : Set X) ∨ IsIrreducible (U : Set X) := by
  rw [isMuElement_opens_iff_dense_or_isPreirreducible,
    ← isIrreducibleElement_opens_iff_isPreirreducible,
    isIrreducibleElement_opens_iff_eq_bot_or_isIrreducible]
  tauto

/-- A nonempty open subset $U \neq \bot$ in `TopologicalSpace.Opens X` is a $\mu$-element if and
only if $U$ is dense or irreducible in $X$. -/
theorem isMuElement_opens_iff_of_ne_bot {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} (hU : U ≠ ⊥) :
    IsMuElement U ↔ Dense (U : Set X) ∨ IsIrreducible (U : Set X) := by
  rw [isMuElement_opens_iff_dense_or_isIrreducible]
  exact or_iff_right hU

private def discreteOpensOrderIso (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.Opens X ≃o Set X where
  toFun U := (U : Set X)
  invFun A := ⟨A, isOpen_discrete A⟩
  left_inv _ := TopologicalSpace.Opens.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma isMuElement_set_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    {A : Set X} :
    IsMuElement A ↔ A = ∅ ∨ A = Set.univ ∨ ∃ x : X, A = {x} := by
  let U : TopologicalSpace.Opens X := ⟨A, isOpen_discrete A⟩
  have hiso : IsMuElement A ↔ IsMuElement U :=
    OrderIso.isMuElement_iff (discreteOpensOrderIso X) (x := U)
  have hd : Dense A ↔ A = Set.univ := by
    rw [dense_iff_closure_eq, (isClosed_discrete A).closure_eq]
  have hp : IsPreirreducible A ↔ A = ∅ ∨ ∃ x : X, A = {x} := by
    constructor
    · intro hpre
      rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨x, Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr ?_)
          (Set.singleton_subset_iff.mpr hx)⟩
        obtain ⟨z, _, hzy, hzx⟩ := hpre {y} {x} (isOpen_discrete _) (isOpen_discrete _)
          ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩
        exact hzy.symm.trans hzx
    · rintro (rfl | ⟨x, rfl⟩)
      · exact isPreirreducible_empty
      · exact isPreirreducible_singleton
  rw [hiso, isMuElement_opens_iff_dense_or_isPreirreducible, TopologicalSpace.Opens.coe_mk, hd,
    hp]
  tauto

/-- The $\mu$-elements of the power-set frame `Set X` are precisely `∅`, `Set.univ`, and the
singletons `{x}` (proved by viewing $X$ with the discrete topology). -/
theorem isMuElement_set_iff {X : Type*} {A : Set X} :
    IsMuElement A ↔ A = ∅ ∨ A = Set.univ ∨ ∃ x : X, A = {x} :=
  @isMuElement_set_of_discrete X ⊥ (@DiscreteTopology.mk X ⊥ rfl) A

/-! ### Irreducible Elements, Atoms, and Separation from Meet-Irreducibility -/

private lemma isIrreducibleElement_of_orderIso {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (e : L ≃o M) {x : L}
    (hx : IsIrreducibleElement (e x)) : IsIrreducibleElement x := by
  rw [isIrreducibleElement_iff] at hx ⊢
  intro y z hyx hzx hyz
  have hinf : e y ⊓ e z = ⊥ := by rw [← e.map_inf, hyz, e.map_bot]
  rcases hx (e y) (e z) (e.monotone hyx) (e.monotone hzx) hinf with hy | hz
  · exact Or.inl (e.injective (hy.trans e.map_bot.symm))
  · exact Or.inr (e.injective (hz.trans e.map_bot.symm))

/-- Order isomorphisms preserve irreducible elements. -/
theorem OrderIso.isIrreducibleElement_iff {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (e : L ≃o M) {x : L} :
    IsIrreducibleElement (e x) ↔ IsIrreducibleElement x :=
  ⟨isIrreducibleElement_of_orderIso e,
    fun hx ↦ isIrreducibleElement_of_orderIso e.symm (by simpa using hx)⟩

/-- The bottom element $\bot$ is trivially an irreducible element in every meet-semilattice with
bottom. -/
theorem isIrreducibleElement_bot {L : Type*} [SemilatticeInf L] [OrderBot L] :
    IsIrreducibleElement (⊥ : L) := by
  rw [isIrreducibleElement_iff]
  intro y _ hy _ _
  exact Or.inl (le_bot_iff.mp hy)

/-- Downward closure of irreducibility: any element below an irreducible element is itself
irreducible. -/
theorem IsIrreducibleElement.of_le {L : Type*} [SemilatticeInf L] [OrderBot L] {x y : L}
    (hx : IsIrreducibleElement x) (hyx : y ≤ x) : IsIrreducibleElement y := by
  rw [isIrreducibleElement_iff] at hx ⊢
  exact fun u v huy hvy huv ↦ hx u v (huy.trans hyx) (hvy.trans hyx) huv

/-- An element $x \le b$ is irreducible in the downset $b^\downarrow = \mathrm{Set.Iic}\ b$ if and
only if $x$ is irreducible in the ambient lattice $L$. -/
theorem isIrreducibleElement_coe_Iic_iff {L : Type*} [SemilatticeInf L] [OrderBot L] {x b : L}
    (hxb : x ≤ b) :
    IsIrreducibleElement (⟨x, hxb⟩ : Set.Iic b) ↔ IsIrreducibleElement x := by
  simp only [isIrreducibleElement_iff]
  constructor
  · intro hx y z hyx hzx hyz
    rcases hx ⟨y, hyx.trans hxb⟩ ⟨z, hzx.trans hxb⟩ hyx hzx (Subtype.ext hyz) with hy | hz
    · exact Or.inl (congrArg Subtype.val hy)
    · exact Or.inr (congrArg Subtype.val hz)
  · intro hx y z hyx hzx hyz
    rcases hx y.1 z.1 hyx hzx (congrArg Subtype.val hyz) with hy | hz
    · exact Or.inl (Subtype.ext hy)
    · exact Or.inr (Subtype.ext hz)

/-- Every atom in a meet-semilattice with bottom is an irreducible element. -/
theorem IsAtom.isIrreducibleElement {L : Type*} [SemilatticeInf L] [OrderBot L] {a : L}
    (ha : IsAtom a) : IsIrreducibleElement a := by
  rw [isIrreducibleElement_iff]
  intro y z hya hza hyz
  rcases ha.le_iff.mp hya with rfl | rfl
  · exact Or.inl rfl
  · rcases ha.le_iff.mp hza with rfl | rfl
    · exact Or.inr rfl
    · rw [inf_idem] at hyz
      exact (ha.ne_bot hyz).elim

/-- Every irreducible element in a bounded meet-semilattice is a $\mu$-element. -/
theorem IsIrreducibleElement.isMuElement {L : Type*} [SemilatticeInf L] [BoundedOrder L] {x : L}
    (hx : IsIrreducibleElement x) : IsMuElement x := by
  rw [isMuElement_iff_forall_two]
  intro y z _ hxy hxz hbot
  have heq : (x ⊓ y) ⊓ (x ⊓ z) = ⊥ := by
    calc
      (x ⊓ y) ⊓ (x ⊓ z) = x ⊓ (y ⊓ z) := by
        rw [← inf_assoc, inf_right_comm x y x, inf_idem, inf_assoc]
      _ = ⊥ := hbot
  exact (isIrreducibleElement_iff.mp hx (x ⊓ y) (x ⊓ z) inf_le_left inf_le_left heq).elim hxy hxz

/-- Concrete witness in `Set (Fin 3)` of an irreducible element (`{0}`) that is not
meet-irreducible (`InfIrred`). -/
theorem isIrreducibleElement_and_not_infIrred_singleton_fin3 :
    IsIrreducibleElement ({0} : Set (Fin 3)) ∧ ¬ InfIrred ({0} : Set (Fin 3)) := by
  refine ⟨?_, ?_⟩
  · rw [isIrreducibleElement_iff]
    intro y z hy hz hyz
    by_cases h0y : (0 : Fin 3) ∈ y
    · by_cases h0z : (0 : Fin 3) ∈ z
      · have hmem : (0 : Fin 3) ∈ y ⊓ z := ⟨h0y, h0z⟩
        rw [hyz] at hmem
        exact hmem.elim
      · refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_)
        have hi0 : i = 0 := Set.mem_singleton_iff.mp (hz hi)
        exact h0z (hi0 ▸ hi)
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_)
      have hi0 : i = 0 := Set.mem_singleton_iff.mp (hy hi)
      exact h0y (hi0 ▸ hi)
  · rw [not_infIrred]
    refine Or.inr ⟨{0, 1}, {0, 2}, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp
    · refine lt_of_le_of_ne (fun i hi ↦ by simp [Set.mem_singleton_iff.mp hi]) fun h ↦ ?_
      have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ by simp
      simp at h1
    · refine lt_of_le_of_ne (fun i hi ↦ by simp [Set.mem_singleton_iff.mp hi]) fun h ↦ ?_
      have h2 : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ by simp
      simp at h2

/-- Concrete witness in `Set (Fin 3)` of a meet-irreducible element (`{0, 1}`) that is not an
irreducible element (`IsIrreducibleElement`). -/
theorem infIrred_and_not_isIrreducibleElement_pair_fin3 :
    InfIrred ({0, 1} : Set (Fin 3)) ∧ ¬ IsIrreducibleElement ({0, 1} : Set (Fin 3)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [not_isMax_iff]
    refine ⟨Set.univ, lt_of_le_of_ne (Set.subset_univ _) fun h ↦ ?_⟩
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 2
    simp at h2
  · intro B C hBC
    have hsubB : ({0, 1} : Set (Fin 3)) ⊆ B := hBC ▸ Set.inter_subset_left
    have hsubC : ({0, 1} : Set (Fin 3)) ⊆ C := hBC ▸ Set.inter_subset_right
    by_cases h2B : (2 : Fin 3) ∈ B
    · by_cases h2C : (2 : Fin 3) ∈ C
      · have h2BC : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hBC ▸ ⟨h2B, h2C⟩
        simp at h2BC
      · refine Or.inr (Set.Subset.antisymm (fun i hi ↦ ?_) hsubC)
        fin_cases i
        · simp
        · simp
        · exact (h2C hi).elim
    · refine Or.inl (Set.Subset.antisymm (fun i hi ↦ ?_) hsubB)
      fin_cases i
      · simp
      · simp
      · exact (h2B hi).elim
  · rw [isIrreducibleElement_iff]
    push Not
    refine ⟨{0}, {1}, by simp, by simp, ?_, by simp, by simp⟩
    ext i
    fin_cases i <;> simp

/-! ### Main Characterization of $\mu$-Elements in Modular Lattices and Quantales -/

/-- In any bounded modular lattice (in particular, in any modular quantale), an element $x$ is a
$\mu$-element if and only if $x$ is either essential or irreducible. -/
theorem isMuElement_iff_isEssentialElement_or_isIrreducibleElement {L : Type*} [Lattice L]
    [BoundedOrder L] [IsModularLattice L] {x : L} :
    IsMuElement x ↔ IsEssentialElement x ∨ IsIrreducibleElement x := by
  constructor
  · intro hmu
    by_cases hess : IsEssentialElement x
    · exact Or.inl hess
    · refine Or.inr (isIrreducibleElement_iff.mpr ?_)
      rw [isEssentialElement_iff] at hess
      push Not at hess
      obtain ⟨w, hw0, hxw⟩ := hess
      intro y z hyx hzx hyz
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hy0, hz0⟩
      let y' : L := y ⊔ w
      let z' : L := z ⊔ w
      have hyz' : y' ⊓ z' ≠ ⊥ := fun hbot ↦
        hw0 (le_bot_iff.mp ((le_inf le_sup_right le_sup_right).trans hbot.le))
      have hxy' : x ⊓ y' = y := by
        rw [inf_comm, sup_inf_assoc_of_le w hyx, inf_comm w x, hxw, sup_bot_eq]
      have hxz' : x ⊓ z' = z := by
        rw [inf_comm, sup_inf_assoc_of_le w hzx, inf_comm w x, hxw, sup_bot_eq]
      have hne := isMuElement_iff_forall_two.mp hmu y' z' hyz'
        (hxy'.symm ▸ hy0) (hxz'.symm ▸ hz0)
      have heq : x ⊓ (y' ⊓ z') = y ⊓ z := by
        rw [inf_inf_self_left, hxy', hxz']
      exact hne (heq.trans hyz)
  · rintro (hess | hirr)
    · exact hess.isMuElement
    · exact hirr.isMuElement

private lemma isModularLattice_Iic {L : Type*} [Lattice L] [IsModularLattice L] (b : L) :
    IsModularLattice (Set.Iic b) where
  sup_inf_le_assoc_of_le {x} y {z} hxz :=
    show (x.1 ⊔ y.1) ⊓ z.1 ≤ x.1 ⊔ y.1 ⊓ z.1 from
      IsModularLattice.sup_inf_le_assoc_of_le y.1 hxz

/-- Relative characterization of $x \leadsto_\mu b^\downarrow$ in a modular lattice with bottom:
$x$ is a $\mu$-element in $b^\downarrow$ if and only if $x$ is essential in $b^\downarrow$ or
$x \le b$ and $x$ is irreducible. -/
theorem isMuElementDown_iff_isEssentialDown_or_isIrreducibleElement {L : Type*} [Lattice L]
    [OrderBot L] [IsModularLattice L] {x b : L} :
    IsMuElementDown x b ↔ IsEssentialDown x b ∨ (x ≤ b ∧ IsIrreducibleElement x) := by
  have hmod : IsModularLattice (Set.Iic b) := isModularLattice_Iic b
  rw [isMuElementDown_def, isEssentialDown_def]
  constructor
  · rintro ⟨hxb, hmu⟩
    rcases (@isMuElement_iff_isEssentialElement_or_isIrreducibleElement
        (Set.Iic b) _ _ hmod ⟨x, hxb⟩).mp hmu with hess | hirr
    · exact Or.inl ⟨hxb, hess⟩
    · exact Or.inr ⟨hxb, (isIrreducibleElement_coe_Iic_iff hxb).mp hirr⟩
  · rintro (⟨hxb, hess⟩ | ⟨hxb, hirr⟩)
    · exact ⟨hxb, hess.isMuElement⟩
    · exact ⟨hxb, ((isIrreducibleElement_coe_Iic_iff hxb).mpr hirr).isMuElement⟩

/-! ### Quotient Rings of Principal Ideal Domains via Modularity -/

/-- Characterization of irreducible elements in the dual exponent lattice `(Set.Iic m)ᵒᵈ`: an
exponent tuple $m' \le m$ is irreducible in `(Set.Iic m)ᵒᵈ` if and only if at most one coordinate
satisfies $m'_i < m_i$. -/
theorem isIrreducibleElement_toDual_Iic_iff {k : ℕ} {m m' : Fin k → ℕ} (hm' : m' ≤ m) :
    IsIrreducibleElement (OrderDual.toDual (⟨m', hm'⟩ : Set.Iic m)) ↔
      ∀ i j : Fin k, m' i < m i → m' j < m j → i = j := by
  classical
  rw [isIrreducibleElement_iff]
  constructor
  · intro hirr i j hi hj
    by_contra hij
    let u : Set.Iic m := ⟨fun r ↦ if r = j then m' j else m r, fun r ↦ by
      change (if r = j then m' j else m r) ≤ m r
      split_ifs with hr <;> [exact hr ▸ hm' j; exact le_rfl]⟩
    let v : Set.Iic m := ⟨fun r ↦ if r = i then m' i else m r, fun r ↦ by
      change (if r = i then m' i else m r) ≤ m r
      split_ifs with hr <;> [exact hr ▸ hm' i; exact le_rfl]⟩
    have hu_le : OrderDual.toDual u ≤ OrderDual.toDual (⟨m', hm'⟩ : Set.Iic m) := fun r ↦ by
      change m' r ≤ if r = j then m' j else m r
      split_ifs with hr <;> [exact hr ▸ le_rfl; exact hm' r]
    have hv_le : OrderDual.toDual v ≤ OrderDual.toDual (⟨m', hm'⟩ : Set.Iic m) := fun r ↦ by
      change m' r ≤ if r = i then m' i else m r
      split_ifs with hr <;> [exact hr ▸ le_rfl; exact hm' r]
    have huv_bot : OrderDual.toDual u ⊓ OrderDual.toDual v = ⊥ := by
      apply OrderDual.ofDual.injective
      apply Subtype.ext
      ext r
      change max (if r = j then m' j else m r) (if r = i then m' i else m r) = m r
      by_cases hrj : r = j
      · subst hrj
        have hji : r ≠ i := Ne.symm hij
        simp [hji, Nat.max_eq_right (le_of_lt hj)]
      · have hvr : (if r = i then m' i else m r) ≤ m r := v.2 r
        simpa [hrj] using hvr
    rcases hirr (OrderDual.toDual u) (OrderDual.toDual v) hu_le hv_le huv_bot with hu0 | hv0
    · have huj : u.1 j = m j := congrFun (congrArg Subtype.val (congrArg OrderDual.ofDual hu0)) j
      exact hj.ne (by simpa [u] using huj)
    · have hvi : v.1 i = m i := congrFun (congrArg Subtype.val (congrArg OrderDual.ofDual hv0)) i
      exact hi.ne (by simpa [v] using hvi)
  · intro hsub y z hy hz hyz
    by_cases hy0 : y = ⊥
    · exact Or.inl hy0
    · refine Or.inr ?_
      have hne_m : (OrderDual.ofDual y).1 ≠ m := fun h ↦
        hy0 (OrderDual.ofDual.injective (Subtype.ext h))
      have hex : ∃ i : Fin k, (OrderDual.ofDual y).1 i < m i := by
        by_contra hall
        push Not at hall
        exact hne_m (funext fun r ↦ le_antisymm ((OrderDual.ofDual y).2 r) (hall r))
      obtain ⟨i, hyi⟩ := hex
      have hm'i : m' i < m i := lt_of_le_of_lt (hy i) hyi
      apply OrderDual.ofDual.injective
      apply Subtype.ext
      ext r
      have hmax : max ((OrderDual.ofDual y).1 r) ((OrderDual.ofDual z).1 r) = m r :=
        congrFun (congrArg Subtype.val (congrArg OrderDual.ofDual hyz)) r
      by_cases hri : r = i
      · subst hri
        rcases max_choice ((OrderDual.ofDual y).1 r) ((OrderDual.ofDual z).1 r) with h | h
        · rw [h] at hmax
          exact (hyi.ne hmax).elim
        · rwa [h] at hmax
      · have hm'r : m' r = m r :=
          le_antisymm (hm' r) (not_lt.mp fun hlt ↦ hri (hsub r i hlt hm'i))
        have hmr_le : m r ≤ (OrderDual.ofDual z).1 r := hm'r ▸ (hz r : m' r ≤ _)
        exact le_antisymm ((OrderDual.ofDual z).2 r) hmr_le

private lemma isEssentialElement_toDual_Iic_iff_local {k : ℕ} {m m' : Fin k → ℕ}
    (hm : ∀ r, 0 < m r) (hm' : m' ≤ m) :
    IsEssentialElement (OrderDual.toDual (⟨m', hm'⟩ : Set.Iic m)) ↔
      ∀ r : Fin k, m' r < m r := by
  classical
  rw [isEssentialElement_iff]
  constructor
  · intro hess r
    by_contra hge
    have hmr : m' r = m r := le_antisymm (hm' r) (not_lt.mp hge)
    let w : Set.Iic m := ⟨fun t ↦ if t = r then 0 else m t, fun t ↦ by
      change (if t = r then 0 else m t) ≤ m t
      split_ifs <;> [exact Nat.zero_le _; exact le_rfl]⟩
    have hw0 : OrderDual.toDual w ≠ ⊥ := fun hbot ↦ by
      have hwr : w.1 r = m r :=
        congrFun (congrArg Subtype.val (congrArg OrderDual.ofDual hbot)) r
      exact (hm r).ne (by simpa [w] using hwr)
    have hinf : OrderDual.toDual (⟨m', hm'⟩ : Set.Iic m) ⊓ OrderDual.toDual w = ⊥ := by
      apply OrderDual.ofDual.injective
      apply Subtype.ext
      ext t
      change max (m' t) (if t = r then 0 else m t) = m t
      by_cases htr : t = r
      · subst htr
        simp [hmr]
      · simp [htr, Nat.max_eq_right (hm' t)]
    exact hess (OrderDual.toDual w) hw0 hinf
  · intro hlt y hy0 hinf
    apply hy0
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    ext r
    have hmax : max (m' r) ((OrderDual.ofDual y).1 r) = m r :=
      congrFun (congrArg Subtype.val (congrArg OrderDual.ofDual hinf)) r
    rcases max_choice (m' r) ((OrderDual.ofDual y).1 r) with h | h
    · rw [h] at hmax
      exact ((hlt r).ne hmax).elim
    · rwa [h] at hmax

/-- Modular-quantale proof of the exponent characterization of $\mu$-elements in `(Set.Iic m)ᵒᵈ`
by combining essentiality and irreducibility. -/
theorem isMuElement_toDual_Iic_iff_of_modular {k : ℕ} {m m' : Fin k → ℕ}
    (hm : ∀ r, 0 < m r) (hm' : m' ≤ m) :
    IsMuElement (OrderDual.toDual (⟨m', hm'⟩ : Set.Iic m)) ↔
      ¬ ∃ i j s : Fin k, i ≠ j ∧ m' i < m i ∧ m' j < m j ∧ m' s = m s := by
  have hmod : IsModularLattice (Set.Iic m)ᵒᵈ := by
    have _ : IsModularLattice (Set.Iic m) := isModularLattice_Iic m
    infer_instance
  rw [@isMuElement_iff_isEssentialElement_or_isIrreducibleElement (Set.Iic m)ᵒᵈ _ _ hmod,
    isEssentialElement_toDual_Iic_iff_local hm hm', isIrreducibleElement_toDual_Iic_iff hm']
  constructor
  · rintro (hess | hirr) ⟨i, j, s, hij, hi, hj, hs⟩
    · exact (hess s).ne hs
    · exact hij (hirr i j hi hj)
  · intro hnot
    by_cases hess : ∀ s : Fin k, m' s < m s
    · exact Or.inl hess
    · push Not at hess
      obtain ⟨s, hs⟩ := hess
      have hms : m' s = m s := le_antisymm (hm' s) hs
      refine Or.inr fun i j hi hj ↦ ?_
      by_contra hij
      exact hnot ⟨i, j, s, hij, hi, hj, hms⟩

private lemma comap_mk_span_singleton_local {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {Ideal.Quotient.mk I x}) =
      Ideal.span ({x} : Set R) ⊔ I := by
  have hmap : Ideal.span {Ideal.Quotient.mk I x} =
      Ideal.map (Ideal.Quotient.mk I) (Ideal.span ({x} : Set R)) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

private lemma isCoprime_prime_pow_of_not_associated {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {p q : R} (hp : Prime p) (hq : Prime q) (h : ¬ Associated p q)
    (a b : ℕ) : IsCoprime (p ^ a) (q ^ b) := by
  refine IsCoprime.pow ?_
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  by_contra hne
  have hle : Ideal.span ({q} : Set R) ≤ Ideal.span ({p} : Set R) :=
    le_sup_right.trans (hmax.eq_of_le hne le_sup_left).symm.le
  have hpq : p ∣ q := Ideal.span_singleton_le_span_singleton.mp hle
  exact h (hp.irreducible.associated_of_dvd hq.irreducible hpq)

private lemma not_prod_dvd_of_lt_at {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    {p : Fin k → R} (hp : ∀ r, Prime (p r))
    (hassoc : Pairwise fun r t ↦ ¬ Associated (p r) (p t)) {m u : Fin k → ℕ} {idx : Fin k}
    (hlt : u idx < m idx) :
    ¬ (∏ r, p r ^ m r) ∣ (∏ r, p r ^ u r) := by
  intro hdvd
  have hsplit₁ := (Finset.mul_prod_erase Finset.univ (fun r ↦ p r ^ m r)
    (Finset.mem_univ idx)).symm
  have hsplit₂ := (Finset.mul_prod_erase Finset.univ (fun r ↦ p r ^ u r)
    (Finset.mem_univ idx)).symm
  have hp_dvd : p idx ^ (u idx + 1) ∣ ∏ r, p r ^ u r :=
    (pow_dvd_pow (p idx) hlt).trans ((hsplit₁ ▸ dvd_mul_right _ _).trans hdvd)
  rw [hsplit₂, pow_succ] at hp_dvd
  have hp_erase : p idx ∣ ∏ r ∈ Finset.univ.erase idx, p r ^ u r :=
    (mul_dvd_mul_iff_left (pow_ne_zero (u idx) (hp idx).ne_zero)).mp hp_dvd
  obtain ⟨t, ht_mem, hpt⟩ := (hp idx).exists_mem_finset_dvd hp_erase
  exact hassoc (Finset.ne_of_mem_erase ht_mem).symm
    ((hp idx).irreducible.associated_of_dvd (hp t).irreducible ((hp idx).dvd_of_dvd_pow hpt))

/-- Explicit nonzero disjoint sub-ideals witnessing non-irreducibility of
$(p_1^{m'_1} \cdots p_k^{m'_k})$ in $R / (a)$ when two distinct prime exponents satisfy
$m'_i < m_i$ and $m'_j < m_j$. -/
theorem exists_disjoint_ideals_le_span_quotient_pid {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} {p : Fin k → R} (hp : ∀ r, Prime (p r))
    (hassoc : Pairwise fun r t ↦ ¬ Associated (p r) (p t)) {m m' : Fin k → ℕ}
    (hm' : ∀ r, m' r ≤ m r) {a : R} (ha : Associated a (∏ r, p r ^ m r))
    {i j : Fin k} (hij : i ≠ j) (hi : m' i < m i) (hj : m' j < m j) :
    let I := Ideal.span ({a} : Set R)
    let x := Ideal.span {Ideal.Quotient.mk I (∏ r, p r ^ m' r)}
    let J₁ := Ideal.span {Ideal.Quotient.mk I (∏ r, p r ^ (if r = j then m' j else m r))}
    let J₂ := Ideal.span {Ideal.Quotient.mk I (∏ r, p r ^ (if r = i then m' i else m r))}
    J₁ ≤ x ∧ J₂ ≤ x ∧ J₁ ≠ ⊥ ∧ J₂ ≠ ⊥ ∧ J₁ ⊓ J₂ = ⊥ := by
  classical
  let I : Ideal R := Ideal.span ({a} : Set R)
  let u : Fin k → ℕ := fun r ↦ if r = j then m' j else m r
  let v : Fin k → ℕ := fun r ↦ if r = i then m' i else m r
  let bu : R := ∏ r, p r ^ u r
  let bv : R := ∏ r, p r ^ v r
  let x : Ideal (R ⧸ I) := Ideal.span {Ideal.Quotient.mk I (∏ r, p r ^ m' r)}
  let J₁ : Ideal (R ⧸ I) := Ideal.span {Ideal.Quotient.mk I bu}
  let J₂ : Ideal (R ⧸ I) := Ideal.span {Ideal.Quotient.mk I bv}
  have hu_le_m : ∀ r, u r ≤ m r := fun r ↦ by
    dsimp [u]; split_ifs with hr <;> [exact hr ▸ hm' j; exact le_rfl]
  have hv_le_m : ∀ r, v r ≤ m r := fun r ↦ by
    dsimp [v]; split_ifs with hr <;> [exact hr ▸ hm' i; exact le_rfl]
  have hm'_le_u : ∀ r, m' r ≤ u r := fun r ↦ by
    dsimp [u]; split_ifs with hr <;> [exact hr ▸ le_rfl; exact hm' r]
  have hm'_le_v : ∀ r, m' r ≤ v r := fun r ↦ by
    dsimp [v]; split_ifs with hr <;> [exact hr ▸ le_rfl; exact hm' r]
  have hJ₁_le : J₁ ≤ x := Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd (Ideal.Quotient.mk I)
      (Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ pow_dvd_pow (p r) (hm'_le_u r)))
  have hJ₂_le : J₂ ≤ x := Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd (Ideal.Quotient.mk I)
      (Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ pow_dvd_pow (p r) (hm'_le_v r)))
  have hJ₁_ne : J₁ ≠ ⊥ := by
    intro hbot
    have hmem : Ideal.Quotient.mk I bu = 0 := Ideal.span_singleton_eq_bot.mp hbot
    have hdvd : a ∣ bu := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
    exact not_prod_dvd_of_lt_at hp hassoc (idx := j) (by simp [u, hj]) (ha.symm.dvd.trans hdvd)
  have hJ₂_ne : J₂ ≠ ⊥ := by
    intro hbot
    have hmem : Ideal.Quotient.mk I bv = 0 := Ideal.span_singleton_eq_bot.mp hbot
    have hdvd : a ∣ bv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
    exact not_prod_dvd_of_lt_at hp hassoc (idx := i) (by simp [v, hi]) (ha.symm.dvd.trans hdvd)
  have hJ_inf : J₁ ⊓ J₂ = ⊥ := by
    have hI_bu : I ≤ Ideal.span ({bu} : Set R) := Ideal.span_singleton_le_span_singleton.mpr
      ((Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ pow_dvd_pow (p r) (hu_le_m r)).trans
        ha.symm.dvd)
    have hI_bv : I ≤ Ideal.span ({bv} : Set R) := Ideal.span_singleton_le_span_singleton.mpr
      ((Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ pow_dvd_pow (p r) (hv_le_m r)).trans
        ha.symm.dvd)
    let K : Ideal R := Ideal.comap (Ideal.Quotient.mk I) (J₁ ⊓ J₂)
    have hK : K = Ideal.span ({bu} : Set R) ⊓ Ideal.span ({bv} : Set R) := by
      change Ideal.comap (Ideal.Quotient.mk I) J₁ ⊓ Ideal.comap (Ideal.Quotient.mk I) J₂ = _
      rw [comap_mk_span_singleton_local, comap_mk_span_singleton_local, sup_eq_left.mpr hI_bu,
        sup_eq_left.mpr hI_bv]
    let g : R := Submodule.IsPrincipal.generator K
    have hg_span : Ideal.span ({g} : Set R) = K :=
      Submodule.IsPrincipal.span_singleton_generator K
    have hbu_g : bu ∣ g := Ideal.span_singleton_le_span_singleton.mp
      (hg_span ▸ hK ▸ inf_le_left)
    have hbv_g : bv ∣ g := Ideal.span_singleton_le_span_singleton.mp
      (hg_span ▸ hK ▸ inf_le_right)
    have hprod_g : (∏ r, p r ^ m r) ∣ g := by
      refine Fintype.prod_dvd_of_coprime
        (fun r t hrt ↦ isCoprime_prime_pow_of_not_associated (hp r) (hp t) (hassoc hrt) _ _)
        (fun r ↦ ?_)
      by_cases hrj : r = j
      · subst hrj
        have hvr : v r = m r := ite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim
        exact hvr ▸ (Finset.dvd_prod_of_mem (fun t ↦ p t ^ v t) (Finset.mem_univ r)).trans hbv_g
      · have hur : u r = m r := ite_eq_right_iff.mpr fun h ↦ (hrj h).elim
        exact hur ▸ (Finset.dvd_prod_of_mem (fun t ↦ p t ^ u t) (Finset.mem_univ r)).trans hbu_g
    have hK_le_I : K ≤ I := by
      rw [← hg_span, Ideal.span_singleton_le_span_singleton]
      exact ha.dvd.trans hprod_g
    have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I)) (le_antisymm hK_le_I
      (Ideal.mk_ker (I := I) ▸ Ideal.ker_le_comap (Ideal.Quotient.mk I)))
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_quotient_self] at hmap
    exact hmap
  exact ⟨hJ₁_le, hJ₂_le, hJ₁_ne, hJ₂_ne, hJ_inf⟩

/-- Non-irreducibility of $(p_1^{m'_1} \cdots p_k^{m'_k})$ in $R / (a)$ whenever $m'_i < m_i$ and
$m'_j < m_j$ for two distinct indices $i \neq j$. -/
theorem not_isIrreducibleElement_span_quotient_pid {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} {p : Fin k → R} (hp : ∀ r, Prime (p r))
    (hassoc : Pairwise fun r t ↦ ¬ Associated (p r) (p t)) {m m' : Fin k → ℕ}
    (hm' : ∀ r, m' r ≤ m r) {a : R} (ha : Associated a (∏ r, p r ^ m r))
    {i j : Fin k} (hij : i ≠ j) (hi : m' i < m i) (hj : m' j < m j) :
    ¬ IsIrreducibleElement
      (Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (∏ r, p r ^ m' r)}) := by
  obtain ⟨hJ₁_le, hJ₂_le, hJ₁_ne, hJ₂_ne, hJ_inf⟩ :=
    exists_disjoint_ideals_le_span_quotient_pid hp hassoc hm' ha hij hi hj
  intro hirr
  exact (isIrreducibleElement_iff.mp hirr _ _ hJ₁_le hJ₂_le hJ_inf).elim hJ₁_ne hJ₂_ne

/-! ### Socle and Independent Subset Characterizations -/

/-- If a complete lattice $L$ has no atoms, then $\mathrm{Soc}(L) = \bot$ and $\mathrm{Soc}(L)$ is
a $\mu$-element. -/
theorem socle_eq_bot_of_not_exists_isAtom {L : Type*} [CompleteLattice L]
    (h : ¬ ∃ a : L, IsAtom a) :
    socle L = ⊥ ∧ IsMuElement (socle L) := by
  have hbot : socle L = ⊥ := by
    rw [socle_def]
    have hemp : {a : L | IsAtom a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ h ⟨a, ha⟩
    rw [hemp, sSup_empty]
  exact ⟨hbot, hbot ▸ isIrreducibleElement_bot.isMuElement⟩

/-- If $a$ is the unique atom of a complete lattice $L$, then $\mathrm{Soc}(L) = a$,
$\mathrm{Soc}(L)$ is irreducible, and $\mathrm{Soc}(L)$ is a $\mu$-element. -/
theorem socle_eq_of_unique_isAtom {L : Type*} [CompleteLattice L] {a : L}
    (ha : IsAtom a) (huniq : ∀ b : L, IsAtom b → b = a) :
    socle L = a ∧ IsIrreducibleElement (socle L) ∧ IsMuElement (socle L) := by
  have hsoc : socle L = a := by
    rw [socle_def]
    have hset : {b : L | IsAtom b} = {a} :=
      Set.Subset.antisymm (fun b hb ↦ Set.mem_singleton_iff.mpr (huniq b hb))
        (Set.singleton_subset_iff.mpr ha)
    rw [hset, sSup_singleton]
  have hirr : IsIrreducibleElement a := IsAtom.isIrreducibleElement ha
  exact ⟨hsoc, hsoc ▸ hirr, hsoc ▸ hirr.isMuElement⟩

/-- Whenever a complete lattice $L$ has at most one atom, $\mathrm{Soc}(L)$ is an irreducible
element and hence a $\mu$-element. -/
theorem isIrreducibleElement_socle_of_subsingleton_isAtom {L : Type*} [CompleteLattice L]
    (h : {a : L | IsAtom a}.Subsingleton) :
    IsIrreducibleElement (socle L) ∧ IsMuElement (socle L) := by
  by_cases hex : ∃ a : L, IsAtom a
  · obtain ⟨a, ha⟩ := hex
    obtain ⟨_, hirr, hmu⟩ := socle_eq_of_unique_isAtom ha fun b hb ↦ h hb ha
    exact ⟨hirr, hmu⟩
  · obtain ⟨hbot, hmu⟩ := socle_eq_bot_of_not_exists_isAtom hex
    exact ⟨hbot ▸ isIrreducibleElement_bot, hmu⟩

/-- If a complete lattice $L$ contains two distinct atoms, then $\mathrm{Soc}(L)$ is not an
irreducible element. -/
theorem not_isIrreducibleElement_socle_of_exists_ne_isAtom {L : Type*} [CompleteLattice L]
    {a b : L} (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b) :
    ¬ IsIrreducibleElement (socle L) := by
  intro hirr
  rcases isIrreducibleElement_iff.mp hirr a b (IsAtom.le_socle ha) (IsAtom.le_socle hb)
      (ha.inf_eq_bot_of_ne hb hab) with ha0 | hb0
  · exact ha.ne_bot ha0
  · exact hb.ne_bot hb0

/-- In a modular complete lattice with at least two distinct atoms, $\mathrm{Soc}(L)$ is a
$\mu$-element if and only if $\mathrm{Soc}(L)$ is essential. -/
theorem isMuElement_socle_iff_isEssentialElement_of_exists_ne_isAtom {L : Type*}
    [CompleteLattice L] [IsModularLattice L] {a b : L} (ha : IsAtom a) (hb : IsAtom b)
    (hab : a ≠ b) :
    IsMuElement (socle L) ↔ IsEssentialElement (socle L) := by
  rw [isMuElement_iff_isEssentialElement_or_isIrreducibleElement]
  exact or_iff_left (not_isIrreducibleElement_socle_of_exists_ne_isAtom ha hb hab)

/-- In any atomic complete lattice, the socle $\mathrm{Soc}(L)$ is an essential element. -/
theorem isEssentialElement_socle_of_isAtomic {L : Type*} [CompleteLattice L] [IsAtomic L] :
    IsEssentialElement (socle L) := by
  rw [isEssentialElement_iff]
  intro y hy0
  obtain ⟨a, ha, hay⟩ := (eq_bot_or_exists_atom_le y).resolve_left hy0
  exact fun hbot ↦ ha.ne_bot (le_bot_iff.mp ((le_inf (IsAtom.le_socle ha) hay).trans hbot.le))

/-- In any atomic complete lattice, the socle $\mathrm{Soc}(L)$ is a $\mu$-element. -/
theorem isMuElement_socle_of_isAtomic {L : Type*} [CompleteLattice L] [IsAtomic L] :
    IsMuElement (socle L) :=
  isEssentialElement_socle_of_isAtomic.isMuElement

/-- In a modular complete lattice, for an independent subset $M \subseteq L \setminus \{\bot\}$,
$\bigvee M$ is an essential element if and only if $M$ is a maximal independent subset of nonzero
elements. -/
theorem isEssentialElement_sSup_iff_maximal_sSupIndep {L : Type*} [CompleteLattice L]
    [IsModularLattice L] {M : Set L} (hM : sSupIndep M) (hM0 : ⊥ ∉ M) :
    IsEssentialElement (sSup M) ↔ Maximal (fun S : Set L ↦ sSupIndep S ∧ ⊥ ∉ S) M := by
  constructor
  · intro hess
    refine ⟨⟨hM, hM0⟩, fun S hS hMS x hxS ↦ ?_⟩
    by_contra hxM
    have hx0 : x ≠ ⊥ := fun h ↦ hS.2 (h ▸ hxS)
    have hsub : M ⊆ S \ {x} := fun m hm ↦ ⟨hMS hm, fun hmx ↦ hxM (hmx ▸ hm)⟩
    have hdisj : Disjoint x (sSup M) :=
      (hS.1 hxS).mono_right (sSup_le_sSup hsub)
    exact isEssentialElement_iff.mp hess x hx0 (inf_comm (sSup M) x ▸ disjoint_iff.mp hdisj)
  · intro hmax
    rw [isEssentialElement_iff]
    intro y hy0 hyM
    have hy_notMem : y ∉ M := fun hym ↦
      hy0 (le_bot_iff.mp ((le_inf (le_sSup hym) le_rfl).trans hyM.le))
    have hins_indep : sSupIndep (insert y M) := by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with hay_eq | haM
      · subst hay_eq
        have hsdiff : insert a M \ {a} = M := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1.resolve_left h.2,
            fun hz ↦ ⟨Or.inr hz, fun hza ↦ hy_notMem (hza ▸ hz)⟩⟩
        rw [hsdiff, disjoint_iff, inf_comm]
        exact hyM
      · have hay : a ≠ y := fun h ↦ hy_notMem (h ▸ haM)
        have hsdiff : insert y M \ {a} = insert y (M \ {a}) :=
          Set.insert_sdiff_of_notMem M fun h ↦ hay (Set.mem_singleton_iff.mp h).symm
        rw [hsdiff, sSup_insert, disjoint_iff]
        let r : L := sSup (M \ {a})
        have har_le : a ⊔ r ≤ sSup M :=
          sup_le (le_sSup haM) (sSup_le_sSup Set.sdiff_subset)
        have hy_ar : y ⊓ (a ⊔ r) = ⊥ :=
          le_bot_iff.mp ((inf_comm y (a ⊔ r) ▸ inf_le_inf_right y har_le).trans hyM.le)
        have hmod : (r ⊔ y) ⊓ (a ⊔ r) = r := by
          rw [sup_comm a r, sup_inf_assoc_of_le y (le_sup_left : r ≤ r ⊔ a),
            sup_comm r a, hy_ar, sup_bot_eq]
        calc
          a ⊓ (y ⊔ r) = (a ⊓ (a ⊔ r)) ⊓ (y ⊔ r) := by
            rw [inf_eq_left.mpr (le_sup_left : a ≤ a ⊔ r)]
          _ = a ⊓ ((r ⊔ y) ⊓ (a ⊔ r)) := by
            rw [inf_assoc, sup_comm y r, inf_comm (a ⊔ r) (r ⊔ y)]
          _ = a ⊓ r := by rw [hmod]
          _ = ⊥ := disjoint_iff.mp (hM haM)
    have hins_bot : ⊥ ∉ insert y M := by
      simp [hy0.symm, hM0]
    have hsub : insert y M ⊆ M :=
      hmax.le_of_ge ⟨hins_indep, hins_bot⟩ (Set.subset_insert y M)
    exact hy_notMem (hsub (Set.mem_insert y M))

/-- If an independent subset $M \subseteq L \setminus \{\bot\}$ contains at least two distinct
elements, then $\bigvee M$ is not an irreducible element. -/
theorem not_isIrreducibleElement_sSup_of_sSupIndep {L : Type*} [CompleteLattice L] {M : Set L}
    (hM : sSupIndep M) (hM0 : ⊥ ∉ M) {a b : L} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b) :
    ¬ IsIrreducibleElement (sSup M) := by
  intro hirr
  have ha0 : a ≠ ⊥ := fun h ↦ hM0 (h ▸ ha)
  have hb0 : b ≠ ⊥ := fun h ↦ hM0 (h ▸ hb)
  have hab_bot : a ⊓ b = ⊥ :=
    disjoint_iff.mp (hM.pairwiseDisjoint ha hb hab)
  exact (isIrreducibleElement_iff.mp hirr a b (le_sSup ha) (le_sSup hb) hab_bot).elim ha0 hb0

/-- In a modular complete lattice, for any independent subset $M \subseteq L \setminus \{\bot\}$,
$\bigvee M$ is a $\mu$-element if and only if $M$ is maximal independent in
$L \setminus \{\bot\}$, $M = \emptyset$, or $M = \{a\}$ for an irreducible element $a$. -/
theorem isMuElement_sSup_iff_of_sSupIndep {L : Type*} [CompleteLattice L] [IsModularLattice L]
    {M : Set L} (hM : sSupIndep M) (hM0 : ⊥ ∉ M) :
    IsMuElement (sSup M) ↔
      Maximal (fun S : Set L ↦ sSupIndep S ∧ ⊥ ∉ S) M ∨ M = ∅ ∨
        ∃ a : L, M = {a} ∧ IsIrreducibleElement a := by
  rw [isMuElement_iff_isEssentialElement_or_isIrreducibleElement,
    isEssentialElement_sSup_iff_maximal_sSupIndep hM hM0]
  constructor
  · rintro (hmax | hirr)
    · exact Or.inl hmax
    · rcases M.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨a, ?_, ?_⟩)
        · refine Set.Subset.antisymm (fun b hb ↦ Set.mem_singleton_iff.mpr ?_)
            (Set.singleton_subset_iff.mpr ha)
          by_contra hba
          exact not_isIrreducibleElement_sSup_of_sSupIndep hM hM0 ha hb (Ne.symm hba) hirr
        · exact hirr.of_le (le_sSup ha)
  · rintro (hmax | rfl | ⟨a, rfl, hirr⟩)
    · exact Or.inl hmax
    · rw [sSup_empty]
      exact Or.inr isIrreducibleElement_bot
    · rw [sSup_singleton]
      exact Or.inr hirr

/-- Specialization to a nonempty independent subset $M \subseteq L \setminus \{\bot\}$ in a
modular complete lattice: $\bigvee M$ is a $\mu$-element if and only if $M$ is maximal independent
or $M$ is a singleton consisting of an irreducible element. -/
theorem isMuElement_sSup_iff_of_nonempty_sSupIndep {L : Type*} [CompleteLattice L]
    [IsModularLattice L] {M : Set L} (hMne : M.Nonempty) (hM : sSupIndep M) (hM0 : ⊥ ∉ M) :
    IsMuElement (sSup M) ↔
      Maximal (fun S : Set L ↦ sSupIndep S ∧ ⊥ ∉ S) M ∨
        ∃ a : L, M = {a} ∧ IsIrreducibleElement a := by
  rw [isMuElement_sSup_iff_of_sSupIndep hM hM0]
  simp [hMne.ne_empty]

/-! ### Characterization and Transitivity of $\mu$-Closedness in Modular Lattices -/

private lemma isEssentiallyClosed_of_orderIso {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (e : L ≃o M) {x : L}
    (hx : IsEssentiallyClosed (e x)) : IsEssentiallyClosed x := by
  rw [isEssentiallyClosed_iff] at hx ⊢
  intro b hb
  rw [isEssentialDown_iff] at hb
  refine e.injective (hx (e b) (isEssentialDown_iff.mpr
    ⟨e.monotone hb.1, fun y hyb hy0 hbot ↦ ?_⟩))
  obtain ⟨z, rfl⟩ : ∃ z : L, e z = y := ⟨e.symm y, e.apply_symm_apply y⟩
  have hzb : z ≤ b := e.le_iff_le.mp hyb
  have hz0 : z ≠ ⊥ := fun h ↦ hy0 (h ▸ e.map_bot)
  exact hb.2 z hzb hz0 (e.injective ((e.map_inf x z).trans (hbot.trans e.map_bot.symm)))

/-- Order isomorphisms preserve essential closedness. -/
theorem OrderIso.isEssentiallyClosed_iff {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (e : L ≃o M) {x : L} :
    IsEssentiallyClosed (e x) ↔ IsEssentiallyClosed x :=
  ⟨isEssentiallyClosed_of_orderIso e,
    fun hx ↦ isEssentiallyClosed_of_orderIso e.symm (by simpa using hx)⟩

private lemma isMuClosed_of_orderIso {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (e : L ≃o M) {x : L}
    (hx : IsMuClosed (e x)) : IsMuClosed x := by
  rw [isMuClosed_iff] at hx ⊢
  intro b hb
  rw [isMuElementDown_iff_forall_two] at hb
  refine e.injective (hx (e b) (isMuElementDown_iff_forall_two.mpr
    ⟨e.monotone hb.1, fun y z hyb hzb hyz hxy hxz hbot ↦ ?_⟩))
  obtain ⟨u, rfl⟩ : ∃ u : L, e u = y := ⟨e.symm y, e.apply_symm_apply y⟩
  obtain ⟨v, rfl⟩ : ∃ v : L, e v = z := ⟨e.symm z, e.apply_symm_apply z⟩
  have hub : u ≤ b := e.le_iff_le.mp hyb
  have hvb : v ≤ b := e.le_iff_le.mp hzb
  have hne {p q : L} (h : e p ⊓ e q ≠ ⊥) : p ⊓ q ≠ ⊥ :=
    fun hpq ↦ h ((e.map_inf p q).symm.trans (hpq ▸ e.map_bot))
  exact hb.2 u v hub hvb (hne hyz) (hne hxy) (hne hxz)
    (e.injective ((e.map_inf x (u ⊓ v)).trans ((congrArg (e x ⊓ ·) (e.map_inf u v)).trans
      (hbot.trans e.map_bot.symm))))

/-- Order isomorphisms preserve $\mu$-closedness. -/
theorem OrderIso.isMuClosed_iff {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (e : L ≃o M) {x : L} :
    IsMuClosed (e x) ↔ IsMuClosed x :=
  ⟨isMuClosed_of_orderIso e,
    fun hx ↦ isMuClosed_of_orderIso e.symm (by simpa using hx)⟩

/-- The top element $\top$ is essentially closed in any bounded meet-semilattice. -/
theorem isEssentiallyClosed_top {L : Type*} [SemilatticeInf L] [BoundedOrder L] :
    IsEssentiallyClosed (⊤ : L) :=
  isEssentiallyClosed_iff.mpr fun _ hb ↦ (top_unique (isEssentialDown_iff.mp hb).1).symm

/-- The top element $\top$ is $\mu$-closed in any bounded meet-semilattice. -/
theorem isMuClosed_top {L : Type*} [SemilatticeInf L] [BoundedOrder L] :
    IsMuClosed (⊤ : L) :=
  isMuClosed_iff.mpr fun _ hb ↦ (top_unique (isMuElementDown_iff_forall_two.mp hb).1).symm

/-- In a bounded modular lattice (in particular, in any modular quantale), a proper element
$x \neq \top$ is $\mu$-closed if and only if $x$ is essentially closed and not irreducible. -/
theorem isMuClosed_iff_isEssentiallyClosed_and_not_isIrreducibleElement {L : Type*} [Lattice L]
    [BoundedOrder L] [IsModularLattice L] {x : L} (hx : x ≠ ⊤) :
    IsMuClosed x ↔ IsEssentiallyClosed x ∧ ¬ IsIrreducibleElement x := by
  constructor
  · intro hxc
    refine ⟨hxc.isEssentiallyClosed, fun hirr ↦ hx ?_⟩
    have hdown : IsMuElementDown x ⊤ :=
      (isMuElementDown_iff_isEssentialDown_or_isIrreducibleElement (x := x) (b := ⊤)).mpr
        (Or.inr ⟨le_top, hirr⟩)
    exact isMuClosed_iff.mp hxc ⊤ hdown
  · rintro ⟨hec, hnirr⟩
    rw [isMuClosed_iff]
    intro a hxa
    rcases (isMuElementDown_iff_isEssentialDown_or_isIrreducibleElement (x := x) (b := a)).mp hxa
      with hess | ⟨_, hirr⟩
    · exact isEssentiallyClosed_iff.mp hec a hess
    · exact (hnirr hirr).elim

/-- Unconditional characterization of $\mu$-closedness in a bounded modular lattice for arbitrary
$x \in L$ (including $x = \top$). -/
theorem isMuClosed_iff_eq_top_or {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {x : L} :
    IsMuClosed x ↔ x = ⊤ ∨ (IsEssentiallyClosed x ∧ ¬ IsIrreducibleElement x) := by
  by_cases hx : x = ⊤
  · subst hx
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isMuClosed_top⟩
  · rw [isMuClosed_iff_isEssentiallyClosed_and_not_isIrreducibleElement hx]
    exact (or_iff_right hx).symm

/-- Transitivity of essential closedness across downsets in any modular lattice with bottom: if
$a \le b$, $a$ is essentially closed in $b^\downarrow$, and $b$ is essentially closed in $L$, then
$a$ is essentially closed in $L$. -/
theorem IsEssentiallyClosed.of_Iic {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {a b : L} (hab : a ≤ b) (ha : IsEssentiallyClosed (⟨a, hab⟩ : Set.Iic b))
    (hb : IsEssentiallyClosed b) : IsEssentiallyClosed a := by
  rw [isEssentiallyClosed_iff]
  intro c hac
  have hac_le : a ≤ c := (isEssentialDown_iff.mp hac).1
  have habc_ess : IsEssentialDown (⟨a, hab⟩ : Set.Iic b) ⟨b ⊓ c, inf_le_left⟩ := by
    rw [isEssentialDown_iff]
    refine ⟨le_inf hab hac_le, fun y hy hy0 hbot ↦ ?_⟩
    have hyc : y.1 ≤ c := (show y.1 ≤ b ⊓ c from hy).trans inf_le_right
    have hy_ne : y.1 ≠ ⊥ := fun h ↦ hy0 (Subtype.ext h)
    exact (isEssentialDown_iff.mp hac).2 y.1 hyc hy_ne (congrArg Subtype.val hbot)
  have hbc : b ⊓ c = a :=
    (congrArg Subtype.val (isEssentiallyClosed_iff.mp ha ⟨b ⊓ c, inf_le_left⟩ habc_ess)).symm
  have hb_sup : IsEssentialDown b (b ⊔ c) := by
    rw [isEssentialDown_iff]
    refine ⟨le_sup_left, fun x hxb_c hx0 hbx ↦ ?_⟩
    have hcx : c ⊓ x = ⊥ := by
      by_contra hcx_ne
      have hacx_ne : a ⊓ (c ⊓ x) ≠ ⊥ :=
        (isEssentialDown_iff.mp hac).2 (c ⊓ x) inf_le_left hcx_ne
      have hle : a ⊓ (c ⊓ x) ≤ b ⊓ x :=
        le_inf (inf_le_left.trans hab) (inf_le_right.trans inf_le_right)
      exact hacx_ne (le_bot_iff.mp (hle.trans hbx.le))
    let b' : L := b ⊓ (c ⊔ x)
    have hab' : a ≤ b' := le_inf hab (hac_le.trans le_sup_left)
    have hb'b : b' ≤ b := inf_le_left
    have hcb' : c ⊔ b' = c ⊔ x := by
      calc
        c ⊔ b ⊓ (c ⊔ x) = (c ⊔ b) ⊓ (c ⊔ x) :=
          (sup_inf_assoc_of_le b (le_sup_left : c ≤ c ⊔ x)).symm
        _ = c ⊔ x := inf_eq_right.mpr (sup_le le_sup_left (hxb_c.trans (sup_comm b c).le))
    have hab'_ne : a ≠ b' := by
      intro heq
      have hcx_eq : c ⊔ x = c := by rw [← hcb', ← heq, sup_eq_left.mpr hac_le]
      have hxc : x ≤ c := le_sup_right.trans hcx_eq.le
      exact hx0 ((inf_eq_right.mpr hxc).symm.trans hcx)
    have hnot_ess : ¬ IsEssentialDown (⟨a, hab⟩ : Set.Iic b) ⟨b', hb'b⟩ := fun hess ↦
      hab'_ne (congrArg Subtype.val (isEssentiallyClosed_iff.mp ha ⟨b', hb'b⟩ hess))
    rw [isEssentialDown_iff] at hnot_ess
    push Not at hnot_ess
    obtain ⟨d_sub, hd_le, hd0_sub, had_sub⟩ := hnot_ess hab'
    let d : L := d_sub.1
    have hdb' : d ≤ b' := hd_le
    have hdb : d ≤ b := d_sub.2
    have hd0 : d ≠ ⊥ := fun h ↦ hd0_sub (Subtype.ext h)
    have had : a ⊓ d = ⊥ := congrArg Subtype.val had_sub
    have hdc : ¬ d ≤ c := fun hdc_le ↦
      hd0 (le_bot_iff.mp ((le_inf (hbc ▸ le_inf hdb hdc_le) le_rfl).trans had.le))
    let x' : L := (c ⊔ d) ⊓ x
    have hcd_le : c ⊔ d ≤ c ⊔ x := hcb' ▸ sup_le_sup_left hdb' c
    have hcx' : c ⊔ x' = c ⊔ d := by
      calc
        c ⊔ (c ⊔ d) ⊓ x = c ⊔ x ⊓ (c ⊔ d) := by rw [inf_comm]
        _ = (c ⊔ x) ⊓ (c ⊔ d) := (sup_inf_assoc_of_le x (le_sup_left : c ≤ c ⊔ d)).symm
        _ = c ⊔ d := inf_eq_right.mpr hcd_le
    have hx'0 : x' ≠ ⊥ := fun h ↦ by
      rw [h, sup_bot_eq] at hcx'
      exact hdc (le_sup_right.trans hcx'.symm.le)
    have hbx' : b ⊓ x' = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_left b inf_le_right).trans hbx.le)
    let p : L := (d ⊔ x') ⊓ c
    have hdp : d ⊔ p = d ⊔ x' := by
      have hdx'_dc : d ⊔ x' ≤ d ⊔ c :=
        sup_le le_sup_left (inf_le_left.trans (sup_comm c d).le)
      calc
        d ⊔ (d ⊔ x') ⊓ c = d ⊔ c ⊓ (d ⊔ x') := by rw [inf_comm]
        _ = (d ⊔ c) ⊓ (d ⊔ x') := (sup_inf_assoc_of_le c (le_sup_left : d ≤ d ⊔ x')).symm
        _ = d ⊔ x' := inf_eq_right.mpr hdx'_dc
    have hp0 : p ≠ ⊥ := fun h ↦ by
      rw [h, sup_bot_eq] at hdp
      have hx'b : x' ≤ b := (le_sup_right.trans hdp.symm.le).trans hdb
      exact hx'0 ((inf_eq_right.mpr hx'b).symm.trans hbx')
    have hap : a ⊓ p = ⊥ := by
      have hdx'b : (d ⊔ x') ⊓ b = d := by
        rw [sup_inf_assoc_of_le x' hdb, inf_comm x' b, hbx', sup_bot_eq]
      calc
        a ⊓ ((d ⊔ x') ⊓ c) = a ⊓ (d ⊔ x') := by
          rw [← inf_assoc, inf_comm a (d ⊔ x'), inf_assoc, inf_eq_left.mpr hac_le, inf_comm]
        _ = a ⊓ ((d ⊔ x') ⊓ b) := by
          rw [← inf_assoc, inf_comm a (d ⊔ x'), inf_assoc, inf_eq_left.mpr hab, inf_comm]
        _ = a ⊓ d := by rw [hdx'b]
        _ = ⊥ := had
    exact (isEssentialDown_iff.mp hac).2 p inf_le_right hp0 hap
  have hb_eq : b = b ⊔ c := isEssentiallyClosed_iff.mp hb (b ⊔ c) hb_sup
  have hcb : c ≤ b := le_sup_right.trans hb_eq.symm.le
  exact hbc.symm.trans (inf_eq_right.mpr hcb)

/-- Transitivity of $\mu$-closedness across downsets in any bounded modular lattice (in
particular, in any modular quantale): if $a \le b$, $a$ is $\mu$-closed in $b^\downarrow$, and
$b$ is $\mu$-closed in $L$, then $a$ is $\mu$-closed in $L$. -/
theorem IsMuClosed.of_Iic {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {a b : L} (hab : a ≤ b) (ha : IsMuClosed (⟨a, hab⟩ : Set.Iic b)) (hb : IsMuClosed b) :
    IsMuClosed a := by
  by_cases hab_eq : a = b
  · exact hab_eq ▸ hb
  · have ha_ne_top : (⟨a, hab⟩ : Set.Iic b) ≠ ⊤ := fun h ↦
      hab_eq (congrArg Subtype.val h)
    have ha_ne_top_L : a ≠ (⊤ : L) := fun h ↦
      hab_eq (le_antisymm hab (h ▸ le_top))
    have hmod : IsModularLattice (Set.Iic b) := isModularLattice_Iic b
    obtain ⟨ha_ec_Iic, ha_nirr_Iic⟩ :=
      (@isMuClosed_iff_isEssentiallyClosed_and_not_isIrreducibleElement
        (Set.Iic b) _ _ hmod ⟨a, hab⟩ ha_ne_top).mp ha
    have ha_ec : IsEssentiallyClosed a :=
      IsEssentiallyClosed.of_Iic hab ha_ec_Iic hb.isEssentiallyClosed
    have ha_nirr : ¬ IsIrreducibleElement a :=
      mt (isIrreducibleElement_coe_Iic_iff hab).mpr ha_nirr_Iic
    exact (isMuClosed_iff_isEssentiallyClosed_and_not_isIrreducibleElement ha_ne_top_L).mpr
      ⟨ha_ec, ha_nirr⟩

end Papers.arxiv_2503_06739
