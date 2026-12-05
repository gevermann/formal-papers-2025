module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2501_19226.Defs

/-!
# Chainmails, Connected Components, Subchainmails, and Exteriors

Theory of chainmails, combinatorial and topological chainmail instances, connected components of
posets, subchainmails, and exteriors `𝓓(Γ)`, formalizing Section 1 of *What is connectivity?* by
Jean F. Du Plessis, Zurab Janelidze, and Bernardus A. Wessels (`arXiv:2501.19226`) inside
`namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Characterizations of chainmails:** `exists_isLUB_of_isMailPath`,
  `isChainmail_iff_forall_isMail_exists_isLUB`, `IsChainmail.exists_isLUB_of_isMail`,
  `isLUB_ici_iff_image`, `isLUB_empty_ici`, `iciCompleteLattice`,
  `isChainmail_iff_forall_ici_exists_isLUB`, `isChainmail_iff_forall_ici_completeLattice`,
  `completeLatticeOfIsChainmailOrderBot`, `isChainmail_and_exists_isBot_iff_completeLattice`,
  `mailSimpleGraph`, `connected_induce_mailSimpleGraph_iff`, `comparabilitySimpleGraph`,
  `connected_induce_comparabilitySimpleGraph_iff`,
  `isChainmail_iff_forall_isOrderConnected_exists_isLUB`.
- **Combinatorial and topological chainmail instances:** `simpleGraph_connected_induce_sUnion`,
  `instIsChainmailSimpleGraphConnected`, `hypergraph_isEdgeChainConnected_sUnion`,
  `instIsChainmailHypergraphEdgeChainConnected`, `toSingletonEdgeHypergraph`,
  `isEdgeChainConnected_toSingletonEdgeHypergraph_iff`, `mailHypergraph`,
  `isEdgeChainConnected_mailHypergraph_iff`, `instIsChainmailIsConnected`,
  `instIsChainmailIsPathConnected`.
- **Connected components and maximal elements:** `posetComponentOf`, `posetComponents`,
  `maximal_isOrderConnected_iff_maximal_isMailConnected`,
  `mem_posetComponents_iff_maximal_isOrderConnected`,
  `mem_posetComponents_iff_maximal_isMailConnected`, `isOrderConnected_univ_of_mem_posetComponents`,
  `isTotallyMailDisconnected_iff_forall_isMailConnected_subsingleton`,
  `isTotallyMailDisconnected_iff_forall_isMailConnected_singleton`,
  `isMailConnected_and_isTotallyMailDisconnected_iff_singleton`,
  `pairwise_disjoint_posetComponents`, `sUnion_posetComponents`,
  `isChainmail_of_mem_posetComponents`, `exists_isGreatest_of_mem_posetComponents`,
  `setOf_exists_posetComponents_isGreatest_eq_isMax`, `isTotallyMailDisconnected_isMax`.
- **Subchainmails and exteriors:** `isSubchainmail_iff_forall_isMail_exists`,
  `isSubchainmail_iff_forall_isMail`, `isSubchainmail_sInter`, `isSubchainmail_iInter`,
  `Exterior.downSet`, `Exterior.downSet_le_downSet_iff`,
  `isSubchainmail_iff_exists_exterior_downSet`, `exteriorOrderIsoLowerSubchainmail`,
  `instCompleteLatticeExterior`, `Exterior.coe_top`, `Exterior.sSup_singleton_image_of_isMail`,
  `exterior_forall_exists_isLUB_iff_isChainmail`, `exterior_completeLattice_iff_isChainmail`.

## Source correspondence

From `main.tex`, Section 1 (`\label{secA}`, lines 174–397):
- `\label{thmB}` (line 191): `isChainmail_iff_forall_isMail_exists_isLUB`,
  `exists_isLUB_of_isMailPath`.
- Upper-set and smallest-element characterizations (lines 247–250): `isLUB_ici_iff_image`,
  `isLUB_empty_ici`, `iciCompleteLattice`, `isChainmail_iff_forall_ici_exists_isLUB`,
  `isChainmail_iff_forall_ici_completeLattice`, `completeLatticeOfIsChainmailOrderBot`,
  `isChainmail_and_exists_isBot_iff_completeLattice`.
- Poset graphs and order-connected characterization (lines 255–259): `mailSimpleGraph`,
  `connected_induce_mailSimpleGraph_iff`, `comparabilitySimpleGraph`,
  `connected_induce_comparabilitySimpleGraph_iff`,
  `isChainmail_iff_forall_isOrderConnected_exists_isLUB`.
- `\label{exaB}` (line 251): `simpleGraph_connected_induce_sUnion`,
  `instIsChainmailSimpleGraphConnected`.
- `\label{exaH}` and mail hypergraph (lines 261–268): `hypergraph_isEdgeChainConnected_sUnion`,
  `instIsChainmailHypergraphEdgeChainConnected`, `toSingletonEdgeHypergraph`,
  `isEdgeChainConnected_toSingletonEdgeHypergraph_iff`, `mailHypergraph`,
  `isEdgeChainConnected_mailHypergraph_iff`.
- `\label{exaC}` (line 269) and `\label{exaD}` (line 273): `instIsChainmailIsConnected`,
  `instIsChainmailIsPathConnected`.
- Connected components, total mail-disconnectedness, and `\label{thmL}` (lines 277–283):
  `posetComponentOf`, `posetComponents`, `maximal_isOrderConnected_iff_maximal_isMailConnected`,
  `mem_posetComponents_iff_maximal_isOrderConnected`,
  `isOrderConnected_univ_of_mem_posetComponents`,
  `isTotallyMailDisconnected_iff_forall_isMailConnected_subsingleton`,
  `isMailConnected_and_isTotallyMailDisconnected_iff_singleton`,
  `pairwise_disjoint_posetComponents`, `sUnion_posetComponents`,
  `isChainmail_of_mem_posetComponents`, `exists_isGreatest_of_mem_posetComponents`,
  `setOf_exists_posetComponents_isGreatest_eq_isMax`, `isTotallyMailDisconnected_isMax`.
- `\label{thmAA}` (line 355): `isSubchainmail_iff_forall_isMail`,
  `isSubchainmail_iff_forall_isMail_exists`, `isSubchainmail_sInter`.
- `\label{thmF}` (line 371) and `\label{corB}` (line 388): `Exterior.downSet`,
  `isSubchainmail_iff_exists_exterior_downSet`, `exteriorOrderIsoLowerSubchainmail`,
  `instCompleteLatticeExterior`, `Exterior.coe_top`, `Exterior.sSup_singleton_image_of_isMail`,
  `exterior_forall_exists_isLUB_iff_isChainmail`, `exterior_completeLattice_iff_isChainmail`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

/-! ### Mail Characterization of Chainmails -/

section MailCharacterization
variable {P : Type*} [PartialOrder P]

private lemma exists_isLUB_list_of_forall_isMail
    (hmail : ∀ ⦃M : Set P⦄, IsMail M → ∃ a : P, IsLUB M a) :
    ∀ {l : List P}, l ≠ [] → l.IsChain (fun a b ↦ IsMail ({a, b} : Set P)) →
      ∃ u : P, IsLUB {z : P | z ∈ l} u
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => ⟨x, by simp⟩
  | x :: y :: t, _, hch => by
    obtain ⟨hxy, hyt⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨u, hu⟩ := hmail hxy
    obtain ⟨v, hv⟩ := exists_isLUB_list_of_forall_isMail hmail (List.cons_ne_nil y t) hyt
    obtain ⟨a, ha⟩ := hmail (isMail_pair_iff.mpr
      ⟨y, hu.1 (Or.inr rfl), hv.1 List.mem_cons_self⟩)
    refine ⟨a, fun z hz ↦ ?_, fun b hb ↦ ha.2 ?_⟩
    · rcases List.mem_cons.mp hz with hzx | hzt
      · exact hzx ▸ (hu.1 (Or.inl rfl)).trans (ha.1 (Or.inl rfl))
      · exact (hv.1 hzt).trans (ha.1 (Or.inr rfl))
    · rintro w (hwu | hwv)
      · refine hwu ▸ hu.2 fun z hz ↦ hz.elim (fun hzx ↦ hzx ▸ hb List.mem_cons_self) fun hzy ↦
          (Set.mem_singleton_iff.mp hzy) ▸ hb (List.mem_cons_of_mem x List.mem_cons_self)
      · exact (Set.mem_singleton_iff.mp hwv) ▸ hv.2 fun z hz ↦ hb (List.mem_cons_of_mem x hz)

/-- If every mail in a poset `P` admits a least upper bound, then the set of vertices of every mail
path in `P` admits a least upper bound. -/
theorem exists_isLUB_of_isMailPath (hmail : ∀ ⦃M : Set P⦄, IsMail M → ∃ a : P, IsLUB M a)
    {M : Set P} {x y : P} {l : List P} (hl : IsMailPath M x y l) :
    ∃ u : P, IsLUB {z : P | z ∈ l} u :=
  let ⟨hne, _, _, _, hch⟩ := isMailPath_iff.mp hl
  exists_isLUB_list_of_forall_isMail hmail hne hch

/-- A poset `P` is a chainmail if and only if every mail in `P` admits a least upper bound. -/
theorem isChainmail_iff_forall_isMail_exists_isLUB :
    IsChainmail P ↔ ∀ ⦃M : Set P⦄, IsMail M → ∃ a : P, IsLUB M a := by
  rw [isChainmail_iff]
  refine ⟨fun h M hM ↦ h hM.isMailConnected, fun hmail C hC ↦ ?_⟩
  obtain ⟨⟨c, hcC⟩, hpath⟩ := isMailConnected_iff.mp hC
  let S : Set P := {u : P | ∃ d ∈ C, ∃ l : List P, IsMailPath C c d l ∧ IsLUB {z : P | z ∈ l} u}
  obtain ⟨l₀, hl₀⟩ := (mailJoinedIn_def C c c).mp (MailJoinedIn.refl hcC)
  obtain ⟨u₀, hu₀⟩ := exists_isLUB_of_isMailPath hmail hl₀
  have hS_mail : IsMail S := isMail_iff.mpr ⟨⟨u₀, c, hcC, l₀, hl₀, hu₀⟩, c,
    fun _ ⟨_, _, _, hl, hu⟩ ↦ hu.1 (List.mem_of_head? (isMailPath_iff.mp hl).2.2.1)⟩
  obtain ⟨a, ha⟩ := hmail hS_mail
  refine ⟨a, fun d hd ↦ ?_, fun b hb ↦ ha.2 fun _ ⟨_, _, _, hl, hu⟩ ↦
    hu.2 fun z hz ↦ hb ((isMailPath_iff.mp hl).2.1 z hz)⟩
  obtain ⟨l, hl⟩ := (mailJoinedIn_def C c d).mp (hpath hcC hd)
  obtain ⟨u, hu⟩ := exists_isLUB_of_isMailPath hmail hl
  exact (hu.1 (List.mem_of_getLast? (isMailPath_iff.mp hl).2.2.2.1)).trans
    (ha.1 ⟨d, hd, l, hl, hu⟩)

/-- In a chainmail `P`, every mail admits a least upper bound. -/
theorem IsChainmail.exists_isLUB_of_isMail [IsChainmail P] {M : Set P} (hM : IsMail M) :
    ∃ a : P, IsLUB M a :=
  IsChainmail.exists_isLUB_of_isMailConnected hM.isMailConnected

end MailCharacterization

/-! ### Principal Upper-Set and Least-Element Characterizations -/

section UpperSetsAndLeastElements
variable {P : Type*} [PartialOrder P]

private lemma exists_isLUB_of_completeLattice_eq {α : Type*} {po : PartialOrder α}
    (inst : CompleteLattice α) (hpo : inst.toPartialOrder = po) (S : Set α) :
    ∃ a : α, @IsLUB α po.toLE S a := by
  subst hpo
  exact ⟨@sSup α inst.toSupSet S, @isLUB_sSup α inst.toCompleteSemilatticeSup S⟩

/-- For a nonempty subset `S` of the principal upper set `Set.Ici x` in a poset `P`, an element
`a : Set.Ici x` is a least upper bound of `S` in `Set.Ici x` if and only if `(a : P)` is a least
upper bound of `(↑) '' S` in `P`. -/
theorem isLUB_ici_iff_image {x : P} {S : Set (Set.Ici x)} (hS : S.Nonempty) {a : Set.Ici x} :
    IsLUB S a ↔ IsLUB ((↑) '' S : Set P) (a : P) := by
  refine ⟨fun ha ↦ ⟨?_, fun b hb ↦ ?_⟩, fun ha ↦ ⟨fun s hs ↦ ha.1 ⟨s, hs, rfl⟩, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; exact ha.1 hs
  · obtain ⟨s₀, hs₀⟩ := hS
    exact @ha.2 ⟨b, s₀.2.trans (hb ⟨s₀, hs₀, rfl⟩)⟩ fun s hs ↦ hb ⟨s, hs, rfl⟩
  · exact ha.2 fun _ ⟨s, hs, rse⟩ ↦ rse ▸ hb hs

/-- The empty subset of `Set.Ici x` always has least upper bound `⟨x, le_rfl⟩` in `Set.Ici x`. -/
theorem isLUB_empty_ici (x : P) : IsLUB (∅ : Set (Set.Ici x)) ⟨x, le_rfl⟩ :=
  ⟨fun y (hy : y ∈ (∅ : Set (Set.Ici x))) ↦ False.elim hy, fun b _ ↦ b.2⟩

/-- In a chainmail `P`, every subset of `Set.Ici x` admits a least upper bound in `Set.Ici x`. -/
theorem exists_isLUB_ici [IsChainmail P] (x : P) (S : Set (Set.Ici x)) :
    ∃ a : Set.Ici x, IsLUB S a := by
  classical
  by_cases hS : S.Nonempty
  · have ⟨s₀, hs₀⟩ := hS
    have hmail : IsMail ((↑) '' S : Set P) := isMail_iff.mpr
      ⟨⟨s₀.1, s₀, hs₀, rfl⟩, x, fun _ ⟨s, _, rse⟩ ↦ rse ▸ s.2⟩
    obtain ⟨a, ha⟩ := IsChainmail.exists_isLUB_of_isMail hmail
    exact ⟨⟨a, s₀.2.trans (ha.1 ⟨s₀, hs₀, rfl⟩)⟩, (isLUB_ici_iff_image hS).mpr ha⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact ⟨⟨x, le_rfl⟩, isLUB_empty_ici x⟩

variable (P) in
/-- Complete-lattice structure on the principal upper set `Set.Ici x` in a chainmail `P`. -/
@[instance_reducible]
noncomputable def iciCompleteLattice [IsChainmail P] (x : P) : CompleteLattice (Set.Ici x) where
  __ := @completeLatticeOfSup (Set.Ici x) inferInstance
    ⟨fun S ↦ (exists_isLUB_ici x S).choose⟩ (fun S ↦ (exists_isLUB_ici x S).choose_spec)
  bot := ⟨x, le_rfl⟩
  bot_le b := b.2

variable (P) in
@[simp] lemma iciCompleteLattice_toPartialOrder [IsChainmail P] (x : P) :
    (iciCompleteLattice P x).toPartialOrder = (inferInstance : PartialOrder (Set.Ici x)) := rfl

variable (P) in
@[simp] lemma iciCompleteLattice_bot [IsChainmail P] (x : P) :
    (iciCompleteLattice P x).bot = ⟨x, le_rfl⟩ := rfl

/-- A poset `P` is a chainmail if and only if every subset of `Set.Ici x` has a least upper bound
in `Set.Ici x` for every `x : P`. -/
theorem isChainmail_iff_forall_ici_exists_isLUB :
    IsChainmail P ↔ ∀ (x : P) (S : Set (Set.Ici x)), ∃ a : Set.Ici x, IsLUB S a := by
  refine ⟨fun _ x S ↦ exists_isLUB_ici x S, fun h ↦ ?_⟩
  rw [isChainmail_iff_forall_isMail_exists_isLUB]
  intro M hM
  obtain ⟨⟨y₀, hy₀⟩, x, hx⟩ := isMail_iff.mp hM
  let S : Set (Set.Ici x) := (↑) ⁻¹' M
  have hS_ne : S.Nonempty := ⟨⟨y₀, hx y₀ hy₀⟩, hy₀⟩
  obtain ⟨a, ha⟩ := h x S
  have himg : ((↑) '' S : Set P) = M :=
    Set.ext fun y ↦ ⟨fun ⟨_, hs, hsy⟩ ↦ hsy ▸ hs, fun hy ↦ ⟨⟨y, hx y hy⟩, hy, rfl⟩⟩
  exact ⟨a.1, himg ▸ (isLUB_ici_iff_image hS_ne).mp ha⟩

/-- A poset `P` is a chainmail if and only if every principal upper set `Set.Ici x` is a complete
lattice under its induced partial order. -/
theorem isChainmail_iff_forall_ici_completeLattice :
    IsChainmail P ↔
      ∀ x : P, ∃ inst : CompleteLattice (Set.Ici x),
        inst.toPartialOrder = (inferInstance : PartialOrder (Set.Ici x)) := by
  rw [isChainmail_iff_forall_ici_exists_isLUB]
  refine ⟨fun h x ↦ ⟨@iciCompleteLattice P _ (isChainmail_iff_forall_ici_exists_isLUB.mpr h) x,
      rfl⟩,
    fun h x S ↦ let ⟨inst, hpo⟩ := h x; exists_isLUB_of_completeLattice_eq inst hpo S⟩

/-- In a chainmail `P` possessing a bottom element, every subset of `P` admits a least upper
bound. -/
theorem exists_isLUB_of_orderBot_isChainmail [OrderBot P] [IsChainmail P] (S : Set P) :
    ∃ a : P, IsLUB S a := by
  classical
  by_cases hS : S.Nonempty
  · exact IsChainmail.exists_isLUB_of_isMail (isMail_iff.mpr ⟨hS, ⊥, fun _ _ ↦ bot_le⟩)
  · exact (Set.not_nonempty_iff_eq_empty.mp hS) ▸ ⟨⊥, isLUB_empty⟩

variable (P) in
/-- Complete-lattice structure on a chainmail `P` equipped with a bottom element `⊥`. -/
@[instance_reducible]
noncomputable def completeLatticeOfIsChainmailOrderBot [OrderBot P] [IsChainmail P] :
    CompleteLattice P where
  __ := @completeLatticeOfSup P inferInstance
    ⟨fun S ↦ (exists_isLUB_of_orderBot_isChainmail S).choose⟩
    (fun S ↦ (exists_isLUB_of_orderBot_isChainmail S).choose_spec)
  bot := ⊥
  bot_le _ := bot_le

variable (P) in
@[simp] lemma completeLatticeOfIsChainmailOrderBot_toPartialOrder [OrderBot P] [IsChainmail P] :
    (completeLatticeOfIsChainmailOrderBot P).toPartialOrder = (inferInstance : PartialOrder P) :=
  rfl

variable (P) in
@[simp] lemma completeLatticeOfIsChainmailOrderBot_bot [OrderBot P] [IsChainmail P] :
    (completeLatticeOfIsChainmailOrderBot P).bot = (⊥ : P) := rfl

variable (P) in
@[simp] lemma completeLatticeOfIsChainmailOrderBot_toOrderBot [OrderBot P] [IsChainmail P] :
    (completeLatticeOfIsChainmailOrderBot P).toOrderBot = (inferInstance : OrderBot P) := rfl

private lemma isChainmail_and_exists_isBot_of_completeLattice_eq {α : Type*} {po : PartialOrder α}
    (inst : CompleteLattice α) (hpo : inst.toPartialOrder = po) :
    @IsChainmail α po ∧ ∃ b : α, @IsBot α po.toLE b := by
  subst hpo
  exact ⟨@instIsChainmailOfCompleteLattice α inst, inst.bot, inst.bot_le⟩

/-- A poset `P` is a chainmail possessing a least element if and only if `P` is a complete lattice
under its given partial order. -/
theorem isChainmail_and_exists_isBot_iff_completeLattice :
    (IsChainmail P ∧ ∃ b : P, IsBot b) ↔
      ∃ inst : CompleteLattice P, inst.toPartialOrder = (inferInstance : PartialOrder P) := by
  refine ⟨fun ⟨hch, b, hb⟩ ↦ ?_, fun ⟨inst, hpo⟩ ↦
    isChainmail_and_exists_isBot_of_completeLattice_eq inst hpo⟩
  let ob : OrderBot P := { bot := b, bot_le := hb }
  exact ⟨@completeLatticeOfIsChainmailOrderBot P _ ob hch, rfl⟩

end UpperSetsAndLeastElements

/-! ### Order-Connected Characterization and Associated Poset Graphs -/

private lemma connected_induce_iff_reflTransGen {α : Type*} {G : SimpleGraph α} {R : α → α → Prop}
    (hG : ∀ x y : α, G.Adj x y ↔ x ≠ y ∧ R x y) (M : Set α) :
    (G.induce M).Connected ↔
      M.Nonempty ∧ ∀ ⦃x⦄, x ∈ M → ∀ ⦃y⦄, y ∈ M →
        Relation.ReflTransGen (fun a b ↦ a ∈ M ∧ b ∈ M ∧ R a b) x y := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun ⟨hpre, ⟨v₀⟩⟩ ↦ ⟨⟨v₀.1, v₀.2⟩, fun x hx y hy ↦ ?_⟩,
    fun ⟨⟨x₀, hx₀⟩, hrt⟩ ↦ ⟨fun u w ↦ ?_, ⟨⟨x₀, hx₀⟩⟩⟩⟩
  · have h := (SimpleGraph.reachable_iff_reflTransGen (G := G.induce M) ⟨x, hx⟩ ⟨y, hy⟩).mp
      (hpre ⟨x, hx⟩ ⟨y, hy⟩)
    have liftRT : ∀ {u v : ↥M}, Relation.ReflTransGen (G.induce M).Adj u v →
        Relation.ReflTransGen (fun a b ↦ a ∈ M ∧ b ∈ M ∧ R a b) u.1 v.1 := by
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih => exact ih.tail ⟨a.2, b.2, ((hG a.1 b.1).mp hab).2⟩
    exact liftRT h
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    have toGraph : ∀ {a b : α},
        Relation.ReflTransGen (fun c d ↦ c ∈ M ∧ d ∈ M ∧ R c d) a b →
        ∀ (ha : a ∈ M) (hb : b ∈ M), Relation.ReflTransGen (G.induce M).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => exact fun _ _ ↦ Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        intro ha hd
        classical
        by_cases heq : c = d
        · subst heq; exact ih ha hd
        · exact (ih ha hcd.1).tail ((hG c d).mpr ⟨heq, hcd.2.2⟩)
    exact toGraph (hrt u.2 w.2) u.2 w.2

section OrderConnectedCharacterization
variable {P : Type*} [PartialOrder P]

/-- Adjoining a lower bound `b` of a subset `M` produces an order-connected subset `insert b M`. -/
theorem isOrderConnected_insert_of_bddBelow {M : Set P} {b : P} (hb : ∀ x ∈ M, b ≤ x) :
    IsOrderConnected (insert b M) := by
  rw [isOrderConnected_iff]
  have hbx : ∀ x ∈ insert b M, OrderJoinedIn (insert b M) b x := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with hxb | hxM
    · rw [hxb]; exact OrderJoinedIn.refl (Set.mem_insert b M)
    · refine (orderJoinedIn_def (insert b M) b x).mpr ⟨[b, x], isOrderPath_iff.mpr
        ⟨List.cons_ne_nil b [x], ?_, rfl, rfl, List.isChain_pair.mpr (Or.inl (hb x hxM))⟩⟩
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun hzb ↦ hzb ▸ Set.mem_insert b M) fun hzx ↦
        (List.mem_singleton.mp hzx) ▸ Set.mem_insert_of_mem b hxM
  exact ⟨⟨b, Set.mem_insert b M⟩, fun x hx y hy ↦ (hbx x hx).symm.trans (hbx y hy)⟩

/-- Adjoining a lower bound `b` to a nonempty subset `M` preserves least upper bounds. -/
theorem isLUB_insert_iff_of_bddBelow {M : Set P} {b a : P} (hne : M.Nonempty)
    (hb : ∀ x ∈ M, b ≤ x) : IsLUB (insert b M) a ↔ IsLUB M a := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨fun ha ↦ ⟨fun _ hx ↦ ha.1 (Set.mem_insert_of_mem b hx), fun _ hu ↦
      ha.2 (Set.forall_mem_insert.mpr ⟨(hb x₀ hx₀).trans (hu hx₀), hu⟩)⟩,
    fun ha ↦ ⟨Set.forall_mem_insert.mpr ⟨(hb x₀ hx₀).trans (ha.1 hx₀), ha.1⟩,
      fun _ hu ↦ ha.2 fun _ hx ↦ hu (Set.mem_insert_of_mem b hx)⟩⟩

/-- A poset `P` is a chainmail if and only if every order-connected subset of `P` admits a least
upper bound. -/
theorem isChainmail_iff_forall_isOrderConnected_exists_isLUB :
    IsChainmail P ↔ ∀ ⦃M : Set P⦄, IsOrderConnected M → ∃ a : P, IsLUB M a := by
  rw [isChainmail_iff_forall_isMail_exists_isLUB]
  refine ⟨fun h _ hM ↦ (isChainmail_iff_forall_isMail_exists_isLUB.mpr h)
      |>.exists_isLUB_of_isMailConnected hM.isMailConnected, fun h M hM ↦ ?_⟩
  obtain ⟨hne, b, hb⟩ := isMail_iff.mp hM
  obtain ⟨a, ha⟩ := h (isOrderConnected_insert_of_bddBelow hb)
  exact ⟨a, (isLUB_insert_iff_of_bddBelow hne hb).mp ha⟩

variable (P) in
/-- Simple graph on a poset `P` whose edges are distinct elements forming a two-element mail. -/
def mailSimpleGraph : SimpleGraph P where
  Adj x y := x ≠ y ∧ IsMail ({x, y} : Set P)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.pair_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma mailSimpleGraph_adj {x y : P} :
    (mailSimpleGraph P).Adj x y ↔ x ≠ y ∧ IsMail ({x, y} : Set P) := Iff.rfl

/-- Connected vertex subsets of `mailSimpleGraph P` coincide with mail-connected subsets of
`P`. -/
theorem connected_induce_mailSimpleGraph_iff {M : Set P} :
    ((mailSimpleGraph P).induce M).Connected ↔ IsMailConnected M := by
  rw [connected_induce_iff_reflTransGen (fun _ _ ↦ and_congr_right' isMail_pair_iff),
    isMailConnected_iff]
  exact and_congr_right fun _ ↦ forall₄_congr fun _ hx _ hy ↦
    ⟨fun h ↦ mailJoinedIn_iff_reflTransGen.mpr ⟨hx, hy, h⟩,
     fun h ↦ (mailJoinedIn_iff_reflTransGen.mp h).2.2⟩

variable (P) in
/-- Comparability simple graph on a poset `P`, with edges between distinct comparable elements. -/
def comparabilitySimpleGraph : SimpleGraph P where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma comparabilitySimpleGraph_adj {x y : P} :
    (comparabilitySimpleGraph P).Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) := Iff.rfl

/-- Connected vertex subsets of `comparabilitySimpleGraph P` coincide with order-connected
subsets of `P`. -/
theorem connected_induce_comparabilitySimpleGraph_iff {M : Set P} :
    ((comparabilitySimpleGraph P).induce M).Connected ↔ IsOrderConnected M := by
  rw [connected_induce_iff_reflTransGen (fun _ _ ↦ Iff.rfl), isOrderConnected_iff]
  exact and_congr_right fun _ ↦ forall₄_congr fun _ hx _ hy ↦
    ⟨fun h ↦ orderJoinedIn_iff_reflTransGen.mpr ⟨hx, hy, h⟩,
     fun h ↦ (orderJoinedIn_iff_reflTransGen.mp h).2.2⟩

end OrderConnectedCharacterization

/-! ### Combinatorial and Topological Chainmail Examples -/

section CombinatorialAndTopologicalChainmails
section SimpleGraphHypergraphHelpers
variable {V : Type*}

/-- The union of any nonempty family `Z` of vertex-induced connected subsets of a simple graph `G`
having nonempty intersection is connected. -/
theorem simpleGraph_connected_induce_sUnion {G : SimpleGraph V} {Z : Set (Set V)}
    (hne : Z.Nonempty) (hconn : ∀ C ∈ Z, (G.induce C).Connected) (hinter : (⋂₀ Z).Nonempty) :
    (G.induce (⋃₀ Z)).Connected := by
  obtain ⟨C₀, hC₀⟩ := hne
  obtain ⟨v, hv⟩ := hinter
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, Set.mem_sUnion.mpr ⟨C₀, hC₀, hv C₀ hC₀⟩⟩, fun ⟨w, hwU⟩ ↦ ?_⟩
  obtain ⟨C, hCZ, hwC⟩ := Set.mem_sUnion.mp hwU
  have hCU : C ⊆ ⋃₀ Z := Set.subset_sUnion_of_mem hCZ
  obtain ⟨p⟩ := (hconn C hCZ).preconnected ⟨v, hv C hCZ⟩ ⟨w, hwC⟩
  have liftWalk : ∀ {a b : ↥C}, (G.induce C).Walk a b →
      (G.induce (⋃₀ Z)).Reachable ⟨a.1, hCU a.2⟩ ⟨b.1, hCU b.2⟩ := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u x _ hadj _ ih =>
      have hadjU : (G.induce (⋃₀ Z)).Adj ⟨u.1, hCU u.2⟩ ⟨x.1, hCU x.2⟩ := hadj
      exact hadjU.reachable.trans ih
  exact liftWalk p

/-- Hypergraph associated to a simple graph `G`, with vertex set `Set.univ` and hyperedges
consisting of all singletons `{v}` and adjacent pairs `{u, v}` with `G.Adj u v`. -/
def toSingletonEdgeHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | (∃ v : V, e = {v}) ∨ ∃ u v : V, G.Adj u v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma toSingletonEdgeHypergraph_def (G : SimpleGraph V) :
    toSingletonEdgeHypergraph G =
      ⟨Set.univ, {e : Set V | (∃ v : V, e = {v}) ∨ ∃ u v : V, G.Adj u v ∧ e = {u, v}},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp, grind =] lemma vertexSet_toSingletonEdgeHypergraph (G : SimpleGraph V) :
    (toSingletonEdgeHypergraph G).vertexSet = Set.univ := rfl

@[simp, grind =] lemma mem_edgeSet_toSingletonEdgeHypergraph_iff {G : SimpleGraph V} {e : Set V} :
    e ∈ (toSingletonEdgeHypergraph G).edgeSet ↔
      (∃ v : V, e = {v}) ∨ ∃ u v : V, G.Adj u v ∧ e = {u, v} := Iff.rfl

private lemma reachable_induce_of_mem_edgeSet_toSingletonEdgeHypergraph {G : SimpleGraph V}
    {C E : Set V} (hE : E ∈ (toSingletonEdgeHypergraph G).edgeSet) (hEC : E ⊆ C)
    {x y : V} (hx : x ∈ E) (hy : y ∈ E) :
    (G.induce C).Reachable ⟨x, hEC hx⟩ ⟨y, hEC hy⟩ := by
  rcases mem_edgeSet_toSingletonEdgeHypergraph_iff.mp hE with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
  · cases Set.mem_singleton_iff.mp hx; cases Set.mem_singleton_iff.mp hy
    exact SimpleGraph.Reachable.refl _
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, SimpleGraph.Adj.reachable hadj,
      SimpleGraph.Adj.reachable hadj.symm, SimpleGraph.Reachable.refl _]

private lemma reachable_induce_of_edgeChain {G : SimpleGraph V} {C : Set V} :
    ∀ {es : List (Set V)} {E₀ Eₙ : Set V} {x y : V},
      (∀ E ∈ es, E ∈ (toSingletonEdgeHypergraph G).edgeSet ∧ E ⊆ C) →
      es.head? = some E₀ → x ∈ E₀ → es.getLast? = some Eₙ → y ∈ Eₙ →
      es.IsChain (fun A B ↦ (A ∩ B).Nonempty) →
      ∃ hxC : x ∈ C, ∃ hyC : y ∈ C, (G.induce C).Reachable ⟨x, hxC⟩ ⟨y, hyC⟩
  | [], _, _, _, _, _, hhead, _, _, _, _ => absurd hhead (by simp)
  | [E], _, _, x, y, hmem, hhead, hx, hlast, hy, _ => by
    cases Option.some.inj hhead; cases Option.some.inj hlast
    obtain ⟨hEe, hEC⟩ := hmem E List.mem_cons_self
    exact ⟨hEC hx, hEC hy, reachable_induce_of_mem_edgeSet_toSingletonEdgeHypergraph hEe hEC hx hy⟩
  | E :: F :: t, _, Eₙ, x, y, hmem, hhead, hx, hlast, hy, hch => by
    cases Option.some.inj hhead
    obtain ⟨⟨z, hzE, hzF⟩, hch'⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hEe, hEC⟩ := hmem E List.mem_cons_self
    obtain ⟨_, hyC, hzy⟩ := reachable_induce_of_edgeChain
      (fun A hA ↦ hmem A (List.mem_cons_of_mem E hA)) rfl hzF (by simpa using hlast) hy hch'
    exact ⟨hEC hx, hyC,
      (reachable_induce_of_mem_edgeSet_toSingletonEdgeHypergraph hEe hEC hx hzE).trans hzy⟩

/-- Edge-chain connectivity in `toSingletonEdgeHypergraph G` coincides with graph connectivity of
the induced subgraph `G.induce C`. -/
theorem isEdgeChainConnected_toSingletonEdgeHypergraph_iff (G : SimpleGraph V) {C : Set V} :
    IsEdgeChainConnected (toSingletonEdgeHypergraph G) C ↔ (G.induce C).Connected := by
  rw [isEdgeChainConnected_iff]
  refine ⟨fun ⟨⟨v₀, hv₀⟩, hchain⟩ ↦
      { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }, fun hconn ↦ ?_⟩
  · obtain ⟨_, -, hmem, ⟨_, hhead, hxE₀⟩, ⟨_, hlast, hyEₙ⟩, hch⟩ := hchain hx hy
    exact (reachable_induce_of_edgeChain hmem hhead hxE₀ hlast hyEₙ hch).2.2
  · obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    refine ⟨⟨v₀, hv₀⟩, fun x hx y hy ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have walkToChain : ∀ {a b : ↥C}, (G.induce C).Walk a b →
        ∃ es : List (Set V), es ≠ [] ∧
          (∀ E ∈ es, E ∈ (toSingletonEdgeHypergraph G).edgeSet ∧ E ⊆ C) ∧
          (∃ E₀, es.head? = some E₀ ∧ a.1 ∈ E₀) ∧ (∃ Eₙ, es.getLast? = some Eₙ ∧ b.1 ∈ Eₙ) ∧
          es.IsChain (fun A B ↦ (A ∩ B).Nonempty) := by
      intro a b q
      induction q with
      | @nil u =>
        exact ⟨[{u.1}], List.cons_ne_nil _ _, fun E hE ↦ (List.mem_singleton.mp hE) ▸
            ⟨Or.inl ⟨u.1, rfl⟩, Set.singleton_subset_iff.mpr u.2⟩,
          ⟨{u.1}, rfl, Set.mem_singleton u.1⟩, ⟨{u.1}, rfl, Set.mem_singleton u.1⟩,
          List.IsChain.singleton _⟩
      | @cons u w _ hadj _ ih =>
        obtain ⟨es, hes_ne, hmem, ⟨F₀, hhead, hwF₀⟩, ⟨Fₙ, hlast, hzFₙ⟩, hch⟩ := ih
        refine ⟨{u.1, w.1} :: es, List.cons_ne_nil _ _, fun E hE ↦ ?_,
          ⟨{u.1, w.1}, rfl, Or.inl rfl⟩,
          ⟨Fₙ, by rwa [List.getLast?_cons_of_ne_nil hes_ne], hzFₙ⟩, ?_⟩
        · exact (List.mem_cons.mp hE).elim
            (fun hEuw ↦ hEuw ▸ ⟨Or.inr ⟨u.1, w.1, hadj, rfl⟩, Set.pair_subset u.2 w.2⟩) (hmem E)
        · rcases es with _ | ⟨A, _⟩
          · exact absurd rfl hes_ne
          · cases Option.some.inj hhead
            exact List.isChain_cons_cons.mpr ⟨⟨w.1, Or.inr rfl, hwF₀⟩, hch⟩
    exact walkToChain p

/-- The union of any nonempty family `Z` of edge-chain connected subsets of a hypergraph `H` having
nonempty intersection is edge-chain connected. -/
theorem hypergraph_isEdgeChainConnected_sUnion {H : Hypergraph V} {Z : Set (Set V)}
    (hne : Z.Nonempty) (hconn : ∀ C ∈ Z, IsEdgeChainConnected H C) (hinter : (⋂₀ Z).Nonempty) :
    IsEdgeChainConnected H (⋃₀ Z) := by
  rw [isEdgeChainConnected_iff]
  obtain ⟨C₀, hC₀⟩ := hne; obtain ⟨v, hv⟩ := hinter
  refine ⟨⟨v, Set.mem_sUnion.mpr ⟨C₀, hC₀, hv C₀ hC₀⟩⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨C₁, hC₁, hxC₁⟩ := Set.mem_sUnion.mp hx
  obtain ⟨C₂, hC₂, hyC₂⟩ := Set.mem_sUnion.mp hy
  obtain ⟨es₁, hne₁, hmem₁, ⟨E₀, hhead₁, hxE₀⟩, ⟨_, hlast₁, hvEₘ⟩, hch₁⟩ :=
    (isEdgeChainConnected_iff.mp (hconn C₁ hC₁)).2 hxC₁ (hv C₁ hC₁)
  obtain ⟨es₂, hne₂, hmem₂, ⟨_, hhead₂, hvF₀⟩, ⟨Fₙ, hlast₂, hyFₙ⟩, hch₂⟩ :=
    (isEdgeChainConnected_iff.mp (hconn C₂ hC₂)).2 (hv C₂ hC₂) hyC₂
  refine ⟨es₁ ++ es₂, List.append_ne_nil_of_left_ne_nil hne₁ es₂, fun E hE ↦ ?_, ?_,
    ⟨Fₙ, (List.getLast?_append_of_ne_nil es₁ hne₂).trans hlast₂, hyFₙ⟩, ?_⟩
  · exact (List.mem_append.mp hE).elim
      (fun h₁ ↦ ⟨(hmem₁ E h₁).1, (hmem₁ E h₁).2.trans (Set.subset_sUnion_of_mem hC₁)⟩)
      (fun h₂ ↦ ⟨(hmem₂ E h₂).1, (hmem₂ E h₂).2.trans (Set.subset_sUnion_of_mem hC₂)⟩)
  · rcases es₁ with _ | ⟨_, _⟩; exacts [absurd rfl hne₁, ⟨E₀, hhead₁, hxE₀⟩]
  · refine hch₁.append hch₂ fun A hA B hB ↦ ?_
    cases Option.some.inj (hlast₁.symm.trans hA)
    cases Option.some.inj (hhead₂.symm.trans hB)
    exact ⟨v, hvEₘ, hvF₀⟩

end SimpleGraphHypergraphHelpers

private lemma isChainmail_subtype_of_sUnion {α : Type*} {P : Set α → Prop}
    (h_ne : ∀ ⦃C : Set α⦄, P C → C.Nonempty)
    (h_sUnion : ∀ ⦃Z : Set (Set α)⦄, Z.Nonempty → (∀ C ∈ Z, P C) → (⋂₀ Z).Nonempty → P (⋃₀ Z)) :
    IsChainmail {C : Set α // P C} := by
  rw [isChainmail_iff_forall_isMail_exists_isLUB]
  intro M hM
  obtain ⟨hne, B, hB⟩ := isMail_iff.mp hM
  obtain ⟨v, hvB⟩ := h_ne B.2
  let Z : Set (Set α) := (↑) '' M
  refine ⟨⟨⋃₀ Z, h_sUnion (hne.image Subtype.val)
      (by rintro _ ⟨C, -, rfl⟩; exact C.2)
      ⟨v, Set.mem_sInter.mpr fun _ ⟨C, hCM, hCS⟩ ↦ hCS ▸ hB C hCM hvB⟩⟩,
    fun C hCM ↦ Set.subset_sUnion_of_mem ⟨C, hCM, rfl⟩,
    fun W hW ↦ Set.sUnion_subset fun _ ⟨C, hCM, hCS⟩ ↦ hCS ▸ hW hCM⟩

/-- The poset of connected vertex subsets of a simple graph `G` is a chainmail under subset
inclusion. -/
instance instIsChainmailSimpleGraphConnected {V : Type*} (G : SimpleGraph V) :
    IsChainmail {C : Set V // (G.induce C).Connected} :=
  isChainmail_subtype_of_sUnion (fun _ hC ↦ let ⟨v⟩ := hC.nonempty; ⟨v.1, v.2⟩)
    fun _ ↦ simpleGraph_connected_induce_sUnion

/-- The poset of edge-chain connected subsets of a hypergraph `H` is a chainmail under subset
inclusion. -/
instance instIsChainmailHypergraphEdgeChainConnected {V : Type*} (H : Hypergraph V) :
    IsChainmail {C : Set V // IsEdgeChainConnected H C} :=
  isChainmail_subtype_of_sUnion (fun _ hC ↦ (isEdgeChainConnected_iff.mp hC).1)
    fun _ ↦ hypergraph_isEdgeChainConnected_sUnion

/-- Hypergraph structure on a poset `P` whose hyperedges are the mails in `P`. -/
def mailHypergraph (P : Type*) [PartialOrder P] : Hypergraph P where
  vertexSet := Set.univ
  edgeSet := {M : Set P | IsMail M}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma mailHypergraph_def (P : Type*) [PartialOrder P] :
    mailHypergraph P = ⟨Set.univ, {M : Set P | IsMail M}, fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp, grind =] lemma vertexSet_mailHypergraph (P : Type*) [PartialOrder P] :
    (mailHypergraph P).vertexSet = Set.univ := rfl

@[simp, grind =] lemma mem_edgeSet_mailHypergraph_iff {P : Type*} [PartialOrder P] {M : Set P} :
    M ∈ (mailHypergraph P).edgeSet ↔ IsMail M := Iff.rfl

private lemma mailJoinedIn_of_mem_edgeSet_mailHypergraph {P : Type*} [PartialOrder P]
    {M E : Set P} (hEe : E ∈ (mailHypergraph P).edgeSet) (hEM : E ⊆ M) {x y : P}
    (hx : x ∈ E) (hy : y ∈ E) : MailJoinedIn M x y := by
  obtain ⟨_, q, hq⟩ := isMail_iff.mp (mem_edgeSet_mailHypergraph_iff.mp hEe)
  refine (mailJoinedIn_def M x y).mpr ⟨[x, y], isMailPath_iff.mpr ⟨List.cons_ne_nil _ _, ?_,
    rfl, rfl, List.isChain_pair.mpr (isMail_pair_iff.mpr ⟨q, hq x hx, hq y hy⟩)⟩⟩
  intro z hz
  exact (List.mem_cons.mp hz).elim (fun hzx ↦ hzx ▸ hEM hx) fun hzy ↦
    (List.mem_singleton.mp hzy) ▸ hEM hy

private lemma mailJoinedIn_of_mailHypergraph_chain {P : Type*} [PartialOrder P] {M : Set P} :
    ∀ {es : List (Set P)} {E₀ Eₙ : Set P} {x y : P},
      (∀ E ∈ es, E ∈ (mailHypergraph P).edgeSet ∧ E ⊆ M) →
      es.head? = some E₀ → x ∈ E₀ → es.getLast? = some Eₙ → y ∈ Eₙ →
      es.IsChain (fun A B ↦ (A ∩ B).Nonempty) → MailJoinedIn M x y
  | [], _, _, _, _, _, hhead, _, _, _, _ => absurd hhead (by simp)
  | [E], _, _, x, y, hmem, hhead, hx, hlast, hy, _ => by
    cases Option.some.inj hhead; cases Option.some.inj hlast
    obtain ⟨hEe, hEM⟩ := hmem E List.mem_cons_self
    exact mailJoinedIn_of_mem_edgeSet_mailHypergraph hEe hEM hx hy
  | E :: F :: t, _, Eₙ, x, y, hmem, hhead, hx, hlast, hy, hch => by
    cases Option.some.inj hhead
    obtain ⟨⟨z, hzE, hzF⟩, hch'⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hEe, hEM⟩ := hmem E List.mem_cons_self
    exact (mailJoinedIn_of_mem_edgeSet_mailHypergraph hEe hEM hx hzE).trans
      (mailJoinedIn_of_mailHypergraph_chain (fun A hA ↦ hmem A (List.mem_cons_of_mem E hA))
        rfl hzF (by simpa using hlast) hy hch')

private lemma exists_mailHypergraph_chain_of_isMailPath {P : Type*} [PartialOrder P] {M : Set P} :
    ∀ {l : List P} {x y : P}, IsMailPath M x y l →
      ∃ es : List (Set P), es ≠ [] ∧ (∀ E ∈ es, E ∈ (mailHypergraph P).edgeSet ∧ E ⊆ M) ∧
        (∃ E₀, es.head? = some E₀ ∧ x ∈ E₀) ∧ (∃ Eₙ, es.getLast? = some Eₙ ∧ y ∈ Eₙ) ∧
        es.IsChain (fun A B ↦ (A ∩ B).Nonempty)
  | [], _, _, hl => absurd rfl (isMailPath_iff.mp hl).1
  | [a], _, _, hl => by
    obtain ⟨-, hmem, hhead, hlast, -⟩ := isMailPath_iff.mp hl
    cases Option.some.inj hhead; cases Option.some.inj hlast
    exact ⟨[{a}], List.cons_ne_nil _ _, fun E hE ↦ (List.mem_singleton.mp hE) ▸
        ⟨mem_edgeSet_mailHypergraph_iff.mpr (isMail_singleton a),
          Set.singleton_subset_iff.mpr (hmem a List.mem_cons_self)⟩,
      ⟨{a}, rfl, Set.mem_singleton a⟩, ⟨{a}, rfl, Set.mem_singleton a⟩, List.IsChain.singleton _⟩
  | a :: b :: t, _, y, hl => by
    obtain ⟨-, hmem, hhead, hlast, hch⟩ := isMailPath_iff.mp hl
    cases Option.some.inj hhead
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨es, hes_ne, hes_mem, ⟨F₀, hF₀, hbF₀⟩, ⟨Fₙ, hFₙ, hyFₙ⟩, hes_ch⟩ :=
      exists_mailHypergraph_chain_of_isMailPath (isMailPath_iff.mpr
        ⟨List.cons_ne_nil b t, fun z hz ↦ hmem z (List.mem_cons_of_mem a hz),
          rfl, by simpa using hlast, hbt⟩)
    refine ⟨{a, b} :: es, List.cons_ne_nil _ _, fun E hE ↦ ?_, ⟨{a, b}, rfl, Or.inl rfl⟩,
      ⟨Fₙ, by rwa [List.getLast?_cons_of_ne_nil hes_ne], hyFₙ⟩, ?_⟩
    · exact (List.mem_cons.mp hE).elim (fun hEab ↦ hEab ▸ ⟨mem_edgeSet_mailHypergraph_iff.mpr hab,
        Set.pair_subset (hmem a List.mem_cons_self)
          (hmem b (List.mem_cons_of_mem a List.mem_cons_self))⟩) (hes_mem E)
    · rcases es with _ | ⟨_, _⟩
      · exact absurd rfl hes_ne
      · cases Option.some.inj hF₀
        exact List.isChain_cons_cons.mpr ⟨⟨b, Or.inr rfl, hbF₀⟩, hes_ch⟩

/-- Edge-chain connected subsets of `mailHypergraph P` coincide with mail-connected subsets of
`P`. -/
theorem isEdgeChainConnected_mailHypergraph_iff {P : Type*} [PartialOrder P] {M : Set P} :
    IsEdgeChainConnected (mailHypergraph P) M ↔ IsMailConnected M := by
  rw [isEdgeChainConnected_iff, isMailConnected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · obtain ⟨_, -, hmem, ⟨_, hhead, hxE₀⟩, ⟨_, hlast, hyEₙ⟩, hch⟩ := h hx hy
    exact mailJoinedIn_of_mailHypergraph_chain hmem hhead hxE₀ hlast hyEₙ hch
  · obtain ⟨_, hl⟩ := (mailJoinedIn_def M x y).mp (h hx hy)
    exact exists_mailHypergraph_chain_of_isMailPath hl

/-- The poset of connected subsets of a topological space `X` is a chainmail under subset
inclusion. -/
instance instIsChainmailIsConnected {X : Type*} [TopologicalSpace X] :
    IsChainmail {C : Set X // IsConnected C} :=
  isChainmail_subtype_of_sUnion (fun _ hC ↦ hC.nonempty) fun _ ⟨C₀, hC₀⟩ hconn ⟨v, hv⟩ ↦
    ⟨⟨v, Set.mem_sUnion.mpr ⟨C₀, hC₀, hv C₀ hC₀⟩⟩,
      isPreconnected_sUnion v _ (fun C hC ↦ hv C hC) (fun C hC ↦ (hconn C hC).isPreconnected)⟩

/-- The poset of path-connected subsets of a topological space `X` is a chainmail under subset
inclusion. -/
instance instIsChainmailIsPathConnected {X : Type*} [TopologicalSpace X] :
    IsChainmail {C : Set X // IsPathConnected C} :=
  isChainmail_subtype_of_sUnion (fun _ hC ↦ hC.nonempty) fun _ ⟨C₀, hC₀⟩ hconn ⟨v, hv⟩ ↦
    ⟨v, Set.mem_sUnion.mpr ⟨C₀, hC₀, hv C₀ hC₀⟩, fun _ hy ↦
      let ⟨C, hCZ, hyC⟩ := Set.mem_sUnion.mp hy
      ((hconn C hCZ).joinedIn v (hv C hCZ) _ hyC).mono (Set.subset_sUnion_of_mem hCZ)⟩

end CombinatorialAndTopologicalChainmails

/-! ### Connected Components of Posets and Maximal Elements of Chainmails -/

section PosetComponents
variable {P : Type*} [PartialOrder P]

/-- The order-connected component of an element `x` in a poset `P`. -/
def posetComponentOf (x : P) : Set P := {y : P | OrderJoinedIn Set.univ x y}

lemma posetComponentOf_def (x : P) : posetComponentOf x = {y : P | OrderJoinedIn Set.univ x y} :=
  rfl

@[simp, grind =] lemma mem_posetComponentOf_iff {x y : P} :
    y ∈ posetComponentOf x ↔ OrderJoinedIn Set.univ x y := Iff.rfl

@[simp] lemma orderJoinedIn_univ_self (x : P) : OrderJoinedIn Set.univ x x :=
  OrderJoinedIn.refl trivial

/-- Every element belongs to its own poset component. -/
lemma mem_posetComponentOf_self (x : P) : x ∈ posetComponentOf x :=
  orderJoinedIn_univ_self x

variable (P) in
/-- The set of all connected components of a poset `P`. -/
def posetComponents : Set (Set P) := Set.range (posetComponentOf (P := P))

variable (P) in
lemma posetComponents_def : posetComponents P = Set.range (posetComponentOf (P := P)) := rfl

@[simp, grind =] lemma mem_posetComponents_iff {K : Set P} :
    K ∈ posetComponents P ↔ ∃ x : P, posetComponentOf x = K := Iff.rfl

private lemma orderJoinedIn_univ_of_comparable {a b : P} (hab : a ≤ b ∨ b ≤ a) :
    OrderJoinedIn Set.univ a b :=
  (orderJoinedIn_def Set.univ a b).mpr ⟨[a, b], isOrderPath_iff.mpr
    ⟨List.cons_ne_nil a [b], fun _ _ ↦ trivial, rfl, rfl, List.isChain_pair.mpr hab⟩⟩

/-- In the whole poset `Set.univ`, order-joinability and mail-joinability coincide. -/
theorem orderJoinedIn_univ_iff_mailJoinedIn_univ {x y : P} :
    OrderJoinedIn (Set.univ : Set P) x y ↔ MailJoinedIn (Set.univ : Set P) x y := by
  refine ⟨OrderJoinedIn.mailJoinedIn, fun h ↦ ?_⟩
  have hrt := (mailJoinedIn_iff_reflTransGen.mp h).2.2; clear h
  induction hrt with
  | refl => exact OrderJoinedIn.refl trivial
  | @tail _ _ _ hab ih =>
    obtain ⟨q, hqa, hqb⟩ := hab.2.2
    exact ih.trans ((orderJoinedIn_univ_of_comparable (Or.inr hqa)).trans
      (orderJoinedIn_univ_of_comparable (Or.inl hqb)))

private lemma mem_posetComponentOf_of_comparable {x a b : P} (ha : a ∈ posetComponentOf x)
    (hab : a ≤ b ∨ b ≤ a) : b ∈ posetComponentOf x :=
  mem_posetComponentOf_iff.mpr ((mem_posetComponentOf_iff.mp ha).trans
    (orderJoinedIn_univ_of_comparable hab))

private lemma forall_mem_posetComponentOf_of_isChain {x : P} :
    ∀ {l : List P} {u : P}, l.head? = some u → u ∈ posetComponentOf x →
      l.IsChain (fun a b ↦ a ≤ b ∨ b ≤ a) → ∀ w ∈ l, w ∈ posetComponentOf x
  | [], _, hhead, _, _, _, _ => absurd hhead (by simp)
  | [_], _, hhead, hu, _, _, hw => by
    cases Option.some.inj hhead; exact (List.mem_singleton.mp hw) ▸ hu
  | a :: b :: t, _, hhead, hu, hch, w, hw => by
    cases Option.some.inj hhead
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    exact (List.mem_cons.mp hw).elim (fun hwa ↦ hwa ▸ hu)
      (forall_mem_posetComponentOf_of_isChain rfl (mem_posetComponentOf_of_comparable hu hab) hbt w)

/-- Every component `posetComponentOf x` is order-connected. -/
theorem isOrderConnected_posetComponentOf (x : P) : IsOrderConnected (posetComponentOf x) := by
  rw [isOrderConnected_iff]
  refine ⟨⟨x, mem_posetComponentOf_self x⟩, fun y hy z hz ↦ ?_⟩
  obtain ⟨l, hl⟩ := (orderJoinedIn_def Set.univ y z).mp
    ((mem_posetComponentOf_iff.mp hy).symm.trans (mem_posetComponentOf_iff.mp hz))
  obtain ⟨hne, -, hhead, hlast, hch⟩ := isOrderPath_iff.mp hl
  exact (orderJoinedIn_def (posetComponentOf x) y z).mpr ⟨l, isOrderPath_iff.mpr
    ⟨hne, forall_mem_posetComponentOf_of_isChain hhead hy hch, hhead, hlast, hch⟩⟩

/-- Every component `posetComponentOf x` is mail-connected. -/
theorem isMailConnected_posetComponentOf (x : P) : IsMailConnected (posetComponentOf x) :=
  (isOrderConnected_posetComponentOf x).isMailConnected

/-- Every connected component `K ∈ posetComponents P` of a poset `P` is order-connected. -/
theorem isOrderConnected_of_mem_posetComponents {K : Set P} (hK : K ∈ posetComponents P) :
    IsOrderConnected K :=
  let ⟨x, hx⟩ := mem_posetComponents_iff.mp hK; hx ▸ isOrderConnected_posetComponentOf x

/-- Every connected component `K ∈ posetComponents P` of a poset `P` is mail-connected. -/
theorem isMailConnected_of_mem_posetComponents {K : Set P} (hK : K ∈ posetComponents P) :
    IsMailConnected K :=
  (isOrderConnected_of_mem_posetComponents hK).isMailConnected

/-- Each connected component `K ∈ posetComponents P` is internally order-connected as an induced
subposet `↥K`. -/
theorem isOrderConnected_univ_of_mem_posetComponents {K : Set P} (hK : K ∈ posetComponents P) :
    IsOrderConnected (Set.univ : Set ↥K) := by
  obtain ⟨⟨x₀, hx₀⟩, hpath⟩ := isOrderConnected_iff.mp (isOrderConnected_of_mem_posetComponents hK)
  rw [isOrderConnected_iff]
  refine ⟨⟨⟨x₀, hx₀⟩, trivial⟩, fun y _ z _ ↦ orderJoinedIn_iff_reflTransGen.mpr
    ⟨trivial, trivial, ?_⟩⟩
  have liftSub : ∀ {u v : P},
      Relation.ReflTransGen (fun a b ↦ a ∈ K ∧ b ∈ K ∧ (a ≤ b ∨ b ≤ a)) u v →
      ∀ (hu : u ∈ K) (hv : v ∈ K),
        Relation.ReflTransGen
          (fun a b : ↥K ↦ a ∈ (Set.univ : Set ↥K) ∧ b ∈ Set.univ ∧ (a ≤ b ∨ b ≤ a))
          ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v h
    induction h with
    | refl => exact fun _ _ ↦ Relation.ReflTransGen.refl
    | @tail _ _ _ hab ih => exact fun hu _ ↦ (ih hu hab.1).tail ⟨trivial, trivial, hab.2.2⟩
  exact liftSub (orderJoinedIn_iff_reflTransGen.mp (hpath y.2 z.2)).2.2 y.2 z.2

/-- Each connected component `K ∈ posetComponents P` is internally mail-connected as an induced
subposet `↥K`. -/
theorem isMailConnected_univ_of_mem_posetComponents {K : Set P} (hK : K ∈ posetComponents P) :
    IsMailConnected (Set.univ : Set ↥K) :=
  (isOrderConnected_univ_of_mem_posetComponents hK).isMailConnected

private lemma subset_posetComponentOf_of_isMailConnected {K : Set P} (hK : IsMailConnected K)
    {x : P} (hx : x ∈ K) : K ⊆ posetComponentOf x := fun y hy ↦ by
  rw [mem_posetComponentOf_iff, orderJoinedIn_univ_iff_mailJoinedIn_univ]
  obtain ⟨l, hl⟩ := (mailJoinedIn_def K x y).mp ((isMailConnected_iff.mp hK).2 hx hy)
  obtain ⟨hne, _, hhead, hlast, hch⟩ := isMailPath_iff.mp hl
  exact (mailJoinedIn_def Set.univ x y).mpr
    ⟨l, isMailPath_iff.mpr ⟨hne, fun _ _ ↦ trivial, hhead, hlast, hch⟩⟩

/-- A subset `K` of a poset `P` belongs to `posetComponents P` if and only if `K` is a maximal
order-connected subset of `P`. -/
theorem mem_posetComponents_iff_maximal_isOrderConnected {K : Set P} :
    K ∈ posetComponents P ↔ Maximal IsOrderConnected K := by
  rw [mem_posetComponents_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨isOrderConnected_posetComponentOf x, fun L hL hKL ↦
      subset_posetComponentOf_of_isMailConnected hL.isMailConnected
        (hKL (mem_posetComponentOf_self x))⟩, fun hK ↦ ?_⟩
  obtain ⟨x, hxK⟩ := (isOrderConnected_iff.mp hK.prop).1
  exact ⟨x, (hK.eq_of_le (isOrderConnected_posetComponentOf x)
    (subset_posetComponentOf_of_isMailConnected hK.prop.isMailConnected hxK)).symm⟩

/-- A subset `K` of a poset `P` belongs to `posetComponents P` if and only if `K` is a maximal
mail-connected subset of `P`. -/
theorem mem_posetComponents_iff_maximal_isMailConnected {K : Set P} :
    K ∈ posetComponents P ↔ Maximal IsMailConnected K := by
  rw [mem_posetComponents_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨isMailConnected_posetComponentOf x, fun L hL hKL ↦
      subset_posetComponentOf_of_isMailConnected hL (hKL (mem_posetComponentOf_self x))⟩,
    fun hK ↦ ?_⟩
  obtain ⟨x, hxK⟩ := (isMailConnected_iff.mp hK.prop).1
  exact ⟨x, (hK.eq_of_le (isMailConnected_posetComponentOf x)
    (subset_posetComponentOf_of_isMailConnected hK.prop hxK)).symm⟩

/-- Maximal order-connected subsets and maximal mail-connected subsets of a poset coincide. -/
theorem maximal_isOrderConnected_iff_maximal_isMailConnected {K : Set P} :
    Maximal IsOrderConnected K ↔ Maximal IsMailConnected K :=
  mem_posetComponents_iff_maximal_isOrderConnected.symm.trans
    mem_posetComponents_iff_maximal_isMailConnected

variable (P) in
/-- Distinct connected components of a poset `P` are disjoint. -/
theorem pairwise_disjoint_posetComponents : (posetComponents P).Pairwise Disjoint := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ hne (Set.ext fun w ↦ ?_)
  simp only [mem_posetComponentOf_iff] at hzx hzy ⊢
  exact ⟨fun hxw ↦ hzy.trans (hzx.symm.trans hxw), fun hyw ↦ hzx.trans (hzy.symm.trans hyw)⟩

variable (P) in
/-- Every poset `P` is the union of its connected components. -/
@[simp] theorem sUnion_posetComponents : ⋃₀ posetComponents P = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Set.mem_sUnion.mpr ⟨posetComponentOf x, ⟨x, rfl⟩, mem_posetComponentOf_self x⟩

/-- A subset `S` of a poset `P` is totally mail-disconnected if and only if every mail-connected
subset of `S` is a subsingleton. -/
theorem isTotallyMailDisconnected_iff_forall_isMailConnected_subsingleton {S : Set P} :
    IsTotallyMailDisconnected S ↔ ∀ ⦃M : Set P⦄, M ⊆ S → IsMailConnected M → M.Subsingleton := by
  rw [isTotallyMailDisconnected_iff]
  refine ⟨fun hS M hMS hM x hx y hy ↦ ?_, fun h x hx y hy hq ↦
    h (Set.pair_subset hx hy) (isMail_pair_iff.mpr hq).isMailConnected (Or.inl rfl) (Or.inr rfl)⟩
  have hrt := (mailJoinedIn_iff_reflTransGen.mp ((isMailConnected_iff.mp hM).2 hx hy)).2.2
  clear hx hy
  induction hrt with
  | refl => rfl
  | @tail _ _ _ hab ih => exact ih.trans (hS (hMS hab.1) (hMS hab.2.1) hab.2.2)

/-- A subset `S` of a poset `P` is totally mail-disconnected if and only if every mail-connected
subset of `S` is a singleton. -/
theorem isTotallyMailDisconnected_iff_forall_isMailConnected_singleton {S : Set P} :
    IsTotallyMailDisconnected S ↔
      ∀ ⦃M : Set P⦄, M ⊆ S → IsMailConnected M → ∃ x : P, M = {x} := by
  rw [isTotallyMailDisconnected_iff_forall_isMailConnected_subsingleton]
  refine forall₃_congr fun M _ hM ↦ ?_
  obtain ⟨x, hx⟩ := (isMailConnected_iff.mp hM).1
  exact ⟨fun hsub ↦ ⟨x, Set.Subset.antisymm (fun _ hy ↦ hsub hy hx)
      (Set.singleton_subset_iff.mpr hx)⟩, fun ⟨_, hz⟩ ↦ hz ▸ Set.subsingleton_singleton⟩

/-- A subset `S` of a poset `P` is both mail-connected and totally mail-disconnected if and only if
`S` is a singleton. -/
theorem isMailConnected_and_isTotallyMailDisconnected_iff_singleton {S : Set P} :
    (IsMailConnected S ∧ IsTotallyMailDisconnected S) ↔ ∃ x : P, S = {x} :=
  ⟨fun ⟨hconn, hdisc⟩ ↦ isTotallyMailDisconnected_iff_forall_isMailConnected_singleton.mp
    hdisc Set.Subset.rfl hconn, fun ⟨x, hx⟩ ↦ hx ▸
      ⟨isMailConnected_singleton x, isTotallyMailDisconnected_singleton x⟩⟩

end PosetComponents

/-! ### Subchainmails and Intersection Closure -/

section Subchainmails
variable {P : Type*} [PartialOrder P]

private lemma exists_isLUB_subposet_list_of_forall_isMail {S : Set P}
    (hmail : ∀ ⦃M : Set ↥S⦄, IsMail M → ∃ a ∈ S, IsLUB ((↑) '' M : Set P) a) :
    ∀ {l : List ↥S}, l ≠ [] → l.IsChain (fun a b ↦ IsMail ({a, b} : Set ↥S)) →
      ∃ u ∈ S, IsLUB ((↑) '' {z : ↥S | z ∈ l} : Set P) u
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => ⟨x.1, x.2, by simp⟩
  | x :: y :: t, _, hch => by
    obtain ⟨hxy, hyt⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨u, huS, hu⟩ := hmail hxy
    obtain ⟨v, hvS, hv⟩ :=
      exists_isLUB_subposet_list_of_forall_isMail hmail (List.cons_ne_nil y t) hyt
    have hyu : y ≤ ⟨u, huS⟩ := hu.1 ⟨y, Or.inr rfl, rfl⟩
    have hyv : y ≤ ⟨v, hvS⟩ := hv.1 ⟨y, List.mem_cons_self, rfl⟩
    obtain ⟨a, haS, ha⟩ := hmail (isMail_pair_iff.mpr ⟨y, hyu, hyv⟩)
    refine ⟨a, haS, ?_, fun b hb ↦ ha.2 ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (List.mem_cons.mp hz).elim
        (fun hzx ↦ hzx ▸ (hu.1 ⟨x, Or.inl rfl, rfl⟩).trans (ha.1 ⟨⟨u, huS⟩, Or.inl rfl, rfl⟩))
        fun hzt ↦ (hv.1 ⟨z, hzt, rfl⟩).trans (ha.1 ⟨⟨v, hvS⟩, Or.inr rfl, rfl⟩)
    · rintro _ ⟨w, hwuv, rfl⟩
      rcases hwuv with hwu | hwv
      · rw [hwu]
        refine hu.2 ?_
        rintro _ ⟨z, hzxy, rfl⟩
        exact hzxy.elim (fun hzx ↦ hzx ▸ hb ⟨x, List.mem_cons_self, rfl⟩) fun hzy ↦
          (Set.mem_singleton_iff.mp hzy) ▸ hb ⟨y, List.mem_cons_of_mem x List.mem_cons_self, rfl⟩
      · rw [Set.mem_singleton_iff.mp hwv]
        exact hv.2 fun _ ⟨z, hz, hze⟩ ↦ hze ▸ hb ⟨z, List.mem_cons_of_mem x hz, rfl⟩

/-- A subset `S` of a poset `P` is a subchainmail if and only if every mail in the induced subposet
`↥S` has a least upper bound in `P` belonging to `S`. -/
theorem isSubchainmail_iff_forall_isMail_exists {S : Set P} :
    IsSubchainmail S ↔ ∀ ⦃M : Set ↥S⦄, IsMail M → ∃ a ∈ S, IsLUB ((↑) '' M : Set P) a := by
  rw [isSubchainmail_iff]
  refine ⟨fun h _ hM ↦ h hM.isMailConnected, fun hmail M hM ↦ ?_⟩
  obtain ⟨⟨c, hcM⟩, hpath⟩ := isMailConnected_iff.mp hM
  let T : Set ↥S := {u : ↥S | ∃ d ∈ M, ∃ l : List ↥S, IsMailPath M c d l ∧
    IsLUB ((↑) '' {z : ↥S | z ∈ l} : Set P) u.1}
  obtain ⟨l₀, hl₀⟩ := (mailJoinedIn_def M c c).mp (MailJoinedIn.refl hcM)
  obtain ⟨u₀, hu₀S, hu₀⟩ := exists_isLUB_subposet_list_of_forall_isMail hmail
    (isMailPath_iff.mp hl₀).1 (isMailPath_iff.mp hl₀).2.2.2.2
  have hT_mail : IsMail T := isMail_iff.mpr ⟨⟨⟨u₀, hu₀S⟩, c, hcM, l₀, hl₀, hu₀⟩, c,
    fun _ ⟨_, _, _, hl, hu⟩ ↦ hu.1 ⟨c, List.mem_of_head? (isMailPath_iff.mp hl).2.2.1, rfl⟩⟩
  obtain ⟨a, haS, ha⟩ := hmail hT_mail
  refine ⟨a, haS, ?_, fun b hb ↦ ha.2 fun _ ⟨u, ⟨_, _, _, hl, hu⟩, hue⟩ ↦
    hue ▸ hu.2 fun _ ⟨z, hz, hze⟩ ↦ hze ▸ hb ⟨z, (isMailPath_iff.mp hl).2.1 z hz, rfl⟩⟩
  rintro _ ⟨d, hdM, rfl⟩
  obtain ⟨l, hl⟩ := (mailJoinedIn_def M c d).mp (hpath hcM hdM)
  obtain ⟨hne, -, -, hlast, hch⟩ := isMailPath_iff.mp hl
  obtain ⟨u, huS, hu⟩ := exists_isLUB_subposet_list_of_forall_isMail hmail hne hch
  exact (hu.1 ⟨d, List.mem_of_getLast? hlast, rfl⟩).trans
    (ha.1 ⟨⟨u, huS⟩, ⟨d, hdM, l, hl, hu⟩, rfl⟩)

end Subchainmails

section ChainmailComponentsAndSubchainmails
variable {Γ : Type*} [PartialOrder Γ] [IsChainmail Γ]

/-- A subposet `Γ'` of a chainmail `Γ` is a subchainmail of `Γ` if and only if `Γ'` is closed in
`Γ` under joins of mails in `↥Γ'`. -/
theorem isSubchainmail_iff_forall_isMail {Γ' : Set Γ} :
    IsSubchainmail Γ' ↔
      ∀ ⦃M : Set ↥Γ'⦄, IsMail M → ∀ ⦃a : Γ⦄, IsLUB ((↑) '' M : Set Γ) a → a ∈ Γ' := by
  rw [isSubchainmail_iff_forall_isMail_exists]
  refine ⟨fun h _ hM _ ha ↦ let ⟨_, ha'Γ, ha'⟩ := h hM; (ha.unique ha') ▸ ha'Γ, fun h M hM ↦ ?_⟩
  obtain ⟨⟨m₀, hm₀⟩, b, hb⟩ := isMail_iff.mp hM
  have hM_amb : IsMail ((↑) '' M : Set Γ) := by
    rw [isMail_iff]
    refine ⟨⟨m₀.1, m₀, hm₀, rfl⟩, b.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hb x hx
  obtain ⟨a, ha⟩ := IsChainmail.exists_isLUB_of_isMail hM_amb
  exact ⟨a, h hM ha, ha⟩

/-- Any arbitrary intersection `⋂₀ 𝓕` of subchainmails of a chainmail `Γ` is a subchainmail of
`Γ`. -/
theorem isSubchainmail_sInter {𝓕 : Set (Set Γ)} (h𝓕 : ∀ S ∈ 𝓕, IsSubchainmail S) :
    IsSubchainmail (⋂₀ 𝓕) := by
  rw [isSubchainmail_iff_forall_isMail]
  intro M hM a ha
  refine Set.mem_sInter.mpr fun S hS ↦ ?_
  obtain ⟨⟨m₀, hm₀⟩, b, hb⟩ := isMail_iff.mp hM
  let incl : ↥(⋂₀ 𝓕) → ↥S := Set.inclusion (Set.sInter_subset_of_mem hS)
  have hM_S : IsMail (incl '' M) := by
    rw [isMail_iff]
    refine ⟨⟨incl m₀, m₀, hm₀, rfl⟩, incl b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hb x hx
  have himg : ((↑) '' (incl '' M) : Set Γ) = ((↑) '' M : Set Γ) := by
    ext z; constructor
    · rintro ⟨_, ⟨w, hwM, rfl⟩, rfl⟩; exact ⟨w, hwM, rfl⟩
    · rintro ⟨w, hwM, rfl⟩; exact ⟨incl w, ⟨w, hwM, rfl⟩, rfl⟩
  exact isSubchainmail_iff_forall_isMail.mp (h𝓕 S hS) hM_S (himg ▸ ha)

/-- Any indexed intersection `⋂ i, S i` of subchainmails of a chainmail `Γ` is a subchainmail of
`Γ`. -/
theorem isSubchainmail_iInter {ι : Sort*} {S : ι → Set Γ} (hS : ∀ i, IsSubchainmail (S i)) :
    IsSubchainmail (⋂ i, S i) :=
  Set.sInter_range S ▸ isSubchainmail_sInter (by rintro _ ⟨i, rfl⟩; exact hS i)

/-- Every connected component `K ∈ posetComponents Γ` of a chainmail `Γ` is a subchainmail of
`Γ`. -/
theorem isSubchainmail_of_mem_posetComponents {K : Set Γ} (hK : K ∈ posetComponents Γ) :
    IsSubchainmail K := by
  obtain ⟨x, rfl⟩ := mem_posetComponents_iff.mp hK
  refine isSubchainmail_iff_forall_isMail.mpr fun M hM a ha ↦ ?_
  obtain ⟨⟨m₀, hm₀⟩, -⟩ := isMail_iff.mp hM
  exact mem_posetComponentOf_of_comparable m₀.2 (Or.inl (ha.1 ⟨m₀, hm₀, rfl⟩))

/-- Every connected component `K ∈ posetComponents Γ` of a chainmail `Γ` is a chainmail under the
induced partial order. -/
theorem isChainmail_of_mem_posetComponents {K : Set Γ} (hK : K ∈ posetComponents Γ) :
    IsChainmail ↥K :=
  (isSubchainmail_of_mem_posetComponents hK).isChainmail

/-- Every connected component `K ∈ posetComponents Γ` of a chainmail `Γ` has a greatest element. -/
theorem exists_isGreatest_of_mem_posetComponents {K : Set Γ} (hK : K ∈ posetComponents Γ) :
    ∃ m : Γ, IsGreatest K m := by
  obtain ⟨x, rfl⟩ := mem_posetComponents_iff.mp hK
  obtain ⟨m, hm⟩ := IsChainmail.exists_isLUB_of_isMailConnected (isMailConnected_posetComponentOf x)
  exact ⟨m, mem_posetComponentOf_of_comparable (mem_posetComponentOf_self x)
    (Or.inl (hm.1 (mem_posetComponentOf_self x))), hm.1⟩

variable (Γ) in
/-- In a chainmail `Γ`, the greatest elements of the connected components of `Γ` are precisely the
maximal elements of `Γ`. -/
theorem setOf_exists_posetComponents_isGreatest_eq_isMax :
    {m : Γ | ∃ K ∈ posetComponents Γ, IsGreatest K m} = {m : Γ | IsMax m} := by
  ext m
  refine ⟨fun ⟨_, ⟨x, rfl⟩, hmK, hmaxK⟩ _ hmb ↦
    hmaxK (mem_posetComponentOf_of_comparable hmK (Or.inl hmb)), fun hm ↦ ?_⟩
  obtain ⟨g, hgK, hmaxK⟩ := exists_isGreatest_of_mem_posetComponents (Γ := Γ) ⟨m, rfl⟩
  have hmg : m ≤ g := hmaxK (mem_posetComponentOf_self m)
  exact le_antisymm hmg (hm hmg) ▸ ⟨posetComponentOf m, ⟨m, rfl⟩, hgK, hmaxK⟩

variable (Γ) in
/-- In any chainmail `Γ`, the set of maximal elements `{m : Γ | IsMax m}` is totally
mail-disconnected. -/
theorem isTotallyMailDisconnected_isMax : IsTotallyMailDisconnected {m : Γ | IsMax m} :=
  isTotallyMailDisconnected_iff.mpr fun _ hm₁ _ hm₂ hq ↦
    let ⟨_, hu⟩ := IsChainmail.exists_isLUB_of_isMail (isMail_pair_iff.mpr hq)
    (le_antisymm (hu.1 (Or.inl rfl)) (hm₁ (hu.1 (Or.inl rfl)))).trans
      (le_antisymm (hu.1 (Or.inr rfl)) (hm₂ (hu.1 (Or.inr rfl)))).symm

end ChainmailComponentsAndSubchainmails

/-! ### Down-Sets of Exteriors, Down-Closed Subchainmails, and Completeness of `Exterior Γ` -/

namespace Exterior

section DownSetAPI
variable {Γ : Type*} [PartialOrder Γ]

/-- Downward closure in `Γ` of an element `D : Exterior Γ`. -/
def downSet (D : Exterior Γ) : Set Γ := {x : Γ | ∃ d ∈ D, x ≤ d}

lemma downSet_def (D : Exterior Γ) : D.downSet = {x : Γ | ∃ d ∈ D, x ≤ d} := rfl

@[simp, grind =] lemma mem_downSet_iff {D : Exterior Γ} {x : Γ} :
    x ∈ D.downSet ↔ ∃ d ∈ D, x ≤ d := Iff.rfl

/-- Every `D : Exterior Γ` is contained in its downward closure `D.downSet`. -/
lemma subset_downSet (D : Exterior Γ) : (D : Set Γ) ⊆ D.downSet := fun d hd ↦ ⟨d, hd, le_rfl⟩

@[simp] lemma downSet_bot : (⊥ : Exterior Γ).downSet = ∅ := by ext; simp
@[simp] lemma downSet_singleton (x : Γ) : (singleton x).downSet = Set.Iic x := by ext; simp

/-- The downward closure `D.downSet` is always a lower set in `Γ`. -/
theorem isLowerSet_downSet (D : Exterior Γ) : IsLowerSet D.downSet :=
  fun _ _ hxy ⟨d, hd, hyd⟩ ↦ ⟨d, hd, hxy.trans hyd⟩

/-- Monotonicity of `Exterior.downSet : Exterior Γ → Set Γ`. -/
theorem downSet_mono : Monotone (downSet : Exterior Γ → Set Γ) :=
  fun _ _ h _ ⟨d₁, hd₁, hxd₁⟩ ↦
    let ⟨d₂, hd₂, hd₁₂⟩ := le_iff.mp h d₁ hd₁; ⟨d₂, hd₂, hxd₁.trans hd₁₂⟩

/-- Order embedding characterization: `D₁.downSet ⊆ D₂.downSet` if and only if `D₁ ≤ D₂`. -/
@[simp, grind =] theorem downSet_le_downSet_iff {D₁ D₂ : Exterior Γ} :
    D₁.downSet ⊆ D₂.downSet ↔ D₁ ≤ D₂ :=
  ⟨fun h d₁ hd₁ ↦ h ⟨d₁, hd₁, le_rfl⟩, fun h ↦ downSet_mono h⟩

/-- Injectivity of `Exterior.downSet`. -/
theorem downSet_injective : Function.Injective (downSet : Exterior Γ → Set Γ) :=
  fun _ _ h ↦ le_antisymm (downSet_le_downSet_iff.mp h.le) (downSet_le_downSet_iff.mp h.ge)

@[simp] lemma downSet_inj {D₁ D₂ : Exterior Γ} : D₁.downSet = D₂.downSet ↔ D₁ = D₂ :=
  downSet_injective.eq_iff

/-- In any poset `Γ`, if a mail `X` admits a least upper bound `a` in `Γ`, then `singleton a` is
the least upper bound of `singleton '' X` in `Exterior Γ`. -/
theorem isLUB_singleton_image_of_isMail {X : Set Γ} (hX : IsMail X) {a : Γ} (ha : IsLUB X a) :
    IsLUB (singleton '' X) (singleton a) := by
  obtain ⟨⟨x₀, hx₀⟩, q, hq⟩ := isMail_iff.mp hX
  refine ⟨fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ singleton_le_singleton_iff.mpr (ha.1 hx), fun D hD ↦ ?_⟩
  obtain ⟨d₀, hd₀, hx₀d₀⟩ := le_iff.mp (hD ⟨x₀, hx₀, rfl⟩) x₀ (mem_singleton_iff.mpr rfl)
  have hupper : ∀ x ∈ X, x ≤ d₀ := fun x hx ↦ by
    obtain ⟨d, hd, hxd⟩ := le_iff.mp (hD ⟨x, hx, rfl⟩) x (mem_singleton_iff.mpr rfl)
    exact (D.isTotallyMailDisconnected hd hd₀
      ⟨q, (hq x hx).trans hxd, (hq x₀ hx₀).trans hx₀d₀⟩) ▸ hxd
  exact le_iff.mpr fun z hz ↦ ⟨d₀, hd₀, (mem_singleton_iff.mp hz) ▸ ha.2 hupper⟩

/-- In any poset `Γ`, if `singleton '' X` admits a least upper bound `Y` in `Exterior Γ` for a mail
`X` in `Γ`, then `Y = singleton a` where `a` is the least upper bound of `X` in `Γ`. -/
theorem exists_eq_singleton_and_isLUB_of_isMail {X : Set Γ} (hX : IsMail X) {Y : Exterior Γ}
    (hY : IsLUB (singleton '' X) Y) : ∃ a : Γ, Y = singleton a ∧ IsLUB X a := by
  obtain ⟨⟨x₀, hx₀⟩, q, hq⟩ := isMail_iff.mp hX
  obtain ⟨a, haY, hx₀a⟩ := le_iff.mp (hY.1 ⟨x₀, hx₀, rfl⟩) x₀ (mem_singleton_iff.mpr rfl)
  have hupper : ∀ x ∈ X, x ≤ a := fun x hx ↦ by
    obtain ⟨yx, hyxY, hxyx⟩ := le_iff.mp (hY.1 ⟨x, hx, rfl⟩) x (mem_singleton_iff.mpr rfl)
    exact (Y.isTotallyMailDisconnected hyxY haY
      ⟨q, (hq x hx).trans hxyx, (hq x₀ hx₀).trans hx₀a⟩) ▸ hxyx
  have hY_eq : Y = singleton a := le_antisymm
    (hY.2 fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ singleton_le_singleton_iff.mpr (hupper x hx))
    (le_iff.mpr fun _ hz ↦ ⟨a, haY, (mem_singleton_iff.mp hz).le⟩)
  exact ⟨a, hY_eq, hupper, fun b hb ↦ singleton_le_singleton_iff.mp <| hY_eq ▸
    hY.2 fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ singleton_le_singleton_iff.mpr (hb hx)⟩

end DownSetAPI

end Exterior

section MaxJoinSet
variable {Γ : Type*} [PartialOrder Γ]

/-- For any lower-set subchainmail `X` of a poset `Γ`, the set of joins in `Γ` of maximal
mail-connected subsets of `↥X` is totally mail-disconnected in `Γ`. -/
theorem isTotallyMailDisconnected_maxJoinSet {X : Set Γ} (hlow : IsLowerSet X)
    (hsub : IsSubchainmail X) :
    IsTotallyMailDisconnected
      {a : Γ | ∃ K : Set ↥X, Maximal IsMailConnected K ∧ IsLUB ((↑) '' K : Set Γ) a} := by
  rw [isTotallyMailDisconnected_iff]
  rintro a₁ ⟨K₁, hK₁, ha₁⟩ a₂ ⟨K₂, hK₂, ha₂⟩ ⟨q, hqa₁, hqa₂⟩
  obtain ⟨a₁', ha₁'X, ha₁'⟩ := isSubchainmail_iff.mp hsub hK₁.prop
  obtain ⟨a₂', ha₂'X, ha₂'⟩ := isSubchainmail_iff.mp hsub hK₂.prop
  cases ha₁.unique ha₁'; cases ha₂.unique ha₂'
  have hqX : q ∈ X := hlow hqa₁ ha₁'X
  obtain ⟨x₁, rfl⟩ := mem_posetComponents_iff.mp
    (mem_posetComponents_iff_maximal_isMailConnected.mpr hK₁)
  obtain ⟨x₂, rfl⟩ := mem_posetComponents_iff.mp
    (mem_posetComponents_iff_maximal_isMailConnected.mpr hK₂)
  have ha₁K₁ : (⟨a₁, ha₁'X⟩ : ↥X) ∈ posetComponentOf x₁ := mem_posetComponentOf_of_comparable
    (mem_posetComponentOf_self x₁) (Or.inl (ha₁.1 ⟨x₁, mem_posetComponentOf_self x₁, rfl⟩))
  have ha₂K₂ : (⟨a₂, ha₂'X⟩ : ↥X) ∈ posetComponentOf x₂ := mem_posetComponentOf_of_comparable
    (mem_posetComponentOf_self x₂) (Or.inl (ha₂.1 ⟨x₂, mem_posetComponentOf_self x₂, rfl⟩))
  have hqK₁ : (⟨q, hqX⟩ : ↥X) ∈ posetComponentOf x₁ :=
    mem_posetComponentOf_of_comparable ha₁K₁ (Or.inr hqa₁)
  have hqK₂ : (⟨q, hqX⟩ : ↥X) ∈ posetComponentOf x₂ :=
    mem_posetComponentOf_of_comparable ha₂K₂ (Or.inr hqa₂)
  have hKeq : posetComponentOf x₁ = posetComponentOf x₂ := by
    by_contra hne
    exact Set.disjoint_left.mp
      (pairwise_disjoint_posetComponents ↥X ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hne) hqK₁ hqK₂
  exact (hKeq ▸ ha₁).unique ha₂

/-- Every lower-set subchainmail `X` of a poset `Γ` coincides with the downward closure of the
exterior element formed by the joins in `Γ` of maximal mail-connected subsets of `↥X`. -/
theorem downSet_maxJoinExterior {X : Set Γ} (hlow : IsLowerSet X) (hsub : IsSubchainmail X) :
    (⟨{a : Γ | ∃ K : Set ↥X, Maximal IsMailConnected K ∧ IsLUB ((↑) '' K : Set Γ) a},
      isTotallyMailDisconnected_maxJoinSet hlow hsub⟩ : Exterior Γ).downSet = X := by
  ext y
  rw [Exterior.mem_downSet_iff]
  refine ⟨fun ⟨a, ⟨K, hK, ha⟩, hya⟩ ↦ ?_, fun hyX ↦ ?_⟩
  · obtain ⟨a', ha'X, ha'⟩ := isSubchainmail_iff.mp hsub hK.prop
    cases ha.unique ha'
    exact hlow hya ha'X
  · let y' : ↥X := ⟨y, hyX⟩
    have hmax : Maximal IsMailConnected (posetComponentOf y') :=
      mem_posetComponents_iff_maximal_isMailConnected.mp ⟨y', rfl⟩
    obtain ⟨a, -, ha⟩ := isSubchainmail_iff.mp hsub hmax.prop
    exact ⟨a, ⟨posetComponentOf y', hmax, ha⟩, ha.1 ⟨y', mem_posetComponentOf_self y', rfl⟩⟩

end MaxJoinSet

section ExteriorAndSubchainmails
variable {Γ : Type*} [PartialOrder Γ] [IsChainmail Γ]

/-- In a chainmail `Γ`, the downward closure `D.downSet` of every `D : Exterior Γ` is a
subchainmail of `Γ`. -/
theorem Exterior.isSubchainmail_downSet (D : Exterior Γ) : IsSubchainmail D.downSet := by
  rw [isSubchainmail_iff_forall_isMail]
  intro M hM a ha
  obtain ⟨-, q, hq⟩ := isMail_iff.mp hM
  obtain ⟨d₀, hd₀, hqd₀⟩ := Exterior.mem_downSet_iff.mp q.2
  refine ⟨d₀, hd₀, ha.2 ?_⟩
  rintro _ ⟨x, hxM, rfl⟩
  obtain ⟨d, hd, hxd⟩ := Exterior.mem_downSet_iff.mp x.2
  have hqx : q.1 ≤ x.1 := hq x hxM
  exact (D.isTotallyMailDisconnected hd hd₀ ⟨q.1, hqx.trans hxd, hqd₀⟩) ▸ hxd

variable (Γ) in
/-- Order isomorphism between the exterior `Exterior Γ` of a chainmail `Γ` and the poset of
down-closed subchainmails of `Γ`, mapping `D` to `D.downSet` and mapping a down-closed subchainmail
`X` to the set of joins in `Γ` of maximal mail-connected subsets of `↥X`. -/
def exteriorOrderIsoLowerSubchainmail :
    Exterior Γ ≃o {X : Set Γ // IsLowerSet X ∧ IsSubchainmail X} where
  toFun D := ⟨D.downSet, D.isLowerSet_downSet, D.isSubchainmail_downSet⟩
  invFun X := ⟨{a : Γ | ∃ K : Set ↥(X : Set Γ),
      Maximal IsMailConnected K ∧ IsLUB ((↑) '' K : Set Γ) a},
    isTotallyMailDisconnected_maxJoinSet X.2.1 X.2.2⟩
  left_inv D := Exterior.downSet_injective
    (downSet_maxJoinExterior D.isLowerSet_downSet D.isSubchainmail_downSet)
  right_inv X := Subtype.ext (downSet_maxJoinExterior X.2.1 X.2.2)
  map_rel_iff' := Exterior.downSet_le_downSet_iff

@[simp] lemma coe_exteriorOrderIsoLowerSubchainmail_apply (D : Exterior Γ) :
    ((exteriorOrderIsoLowerSubchainmail Γ D :
      {X : Set Γ // IsLowerSet X ∧ IsSubchainmail X}) : Set Γ) = D.downSet := rfl

@[simp] lemma coe_exteriorOrderIsoLowerSubchainmail_symm_apply
    (X : {X : Set Γ // IsLowerSet X ∧ IsSubchainmail X}) :
    ((exteriorOrderIsoLowerSubchainmail Γ).symm X : Set Γ) =
      {a : Γ | ∃ K : Set ↥(X : Set Γ),
        Maximal IsMailConnected K ∧ IsLUB ((↑) '' K : Set Γ) a} := rfl

/-- For a lower set `X` in a chainmail `Γ`, `X` is the downward closure of a totally
mail-disconnected subset of `Γ` if and only if `X` is a subchainmail of `Γ`. -/
theorem isSubchainmail_iff_exists_exterior_downSet {X : Set Γ} (hX : IsLowerSet X) :
    (∃ D : Exterior Γ, X = D.downSet) ↔ IsSubchainmail X :=
  ⟨fun ⟨D, hD⟩ ↦ hD ▸ D.isSubchainmail_downSet, fun hsub ↦
    ⟨(exteriorOrderIsoLowerSubchainmail Γ).symm ⟨X, hX, hsub⟩,
      (downSet_maxJoinExterior hX hsub).symm⟩⟩

/-- Greatest lower bound in `Exterior Γ` of an arbitrary family `S : Set (Exterior Γ)` when `Γ` is
a chainmail, given by pulling back `⋂ D ∈ S, D.downSet` along
`exteriorOrderIsoLowerSubchainmail Γ`. -/
theorem isGLB_exterior_iInter_downSet (S : Set (Exterior Γ)) :
    IsGLB S ((exteriorOrderIsoLowerSubchainmail Γ).symm
      ⟨⋂ D ∈ S, D.downSet, isLowerSet_iInter₂ fun D _ ↦ D.isLowerSet_downSet,
        isSubchainmail_iInter fun D ↦
          isSubchainmail_iInter fun _ ↦ D.isSubchainmail_downSet⟩) := by
  have hlow : IsLowerSet (⋂ D ∈ S, D.downSet) := isLowerSet_iInter₂ fun D _ ↦ D.isLowerSet_downSet
  have hsub : IsSubchainmail (⋂ D ∈ S, D.downSet) :=
    isSubchainmail_iInter fun D ↦ isSubchainmail_iInter fun _ ↦ D.isSubchainmail_downSet
  have hdown :
      ((exteriorOrderIsoLowerSubchainmail Γ).symm ⟨⋂ D ∈ S, D.downSet, hlow, hsub⟩).downSet =
        ⋂ D ∈ S, D.downSet := downSet_maxJoinExterior hlow hsub
  refine isGLB_iff_le_iff.mpr fun E ↦ ?_
  rw [← Exterior.downSet_le_downSet_iff, hdown, Set.subset_iInter₂_iff]
  exact forall₂_congr fun _ _ ↦ Exterior.downSet_le_downSet_iff

/-- Complete-lattice structure on `Exterior Γ` when `Γ` is a chainmail, compatible definitionally
with `Exterior`'s existing `PartialOrder` and `OrderBot`. -/
noncomputable instance instCompleteLatticeExterior : CompleteLattice (Exterior Γ) where
  __ := @completeLatticeOfInf (Exterior Γ) inferInstance
    ⟨fun S ↦ (exteriorOrderIsoLowerSubchainmail Γ).symm
      ⟨⋂ D ∈ S, D.downSet, isLowerSet_iInter₂ fun D _ ↦ D.isLowerSet_downSet,
        isSubchainmail_iInter fun D ↦ isSubchainmail_iInter fun _ ↦ D.isSubchainmail_downSet⟩⟩
    isGLB_exterior_iInter_downSet
  bot := ⊥
  bot_le _ := bot_le

@[simp] lemma instCompleteLatticeExterior_toPartialOrder :
    (instCompleteLatticeExterior : CompleteLattice (Exterior Γ)).toPartialOrder =
      (inferInstance : PartialOrder (Exterior Γ)) := rfl

@[simp] lemma instCompleteLatticeExterior_toOrderBot :
    (instCompleteLatticeExterior : CompleteLattice (Exterior Γ)).toOrderBot =
      (inferInstance : OrderBot (Exterior Γ)) := rfl

@[simp] lemma Exterior.downSet_sInf (S : Set (Exterior Γ)) :
    (sInf S).downSet = ⋂ D ∈ S, D.downSet :=
  downSet_maxJoinExterior (isLowerSet_iInter₂ fun D _ ↦ D.isLowerSet_downSet)
    (isSubchainmail_iInter fun D ↦ isSubchainmail_iInter fun _ ↦ D.isSubchainmail_downSet)

private lemma downSet_isMaxExterior :
    (⟨{m : Γ | IsMax m}, isTotallyMailDisconnected_isMax Γ⟩ : Exterior Γ).downSet = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨m, hmK, hmaxK⟩ := exists_isGreatest_of_mem_posetComponents (Γ := Γ) ⟨x, rfl⟩
  have hmMax : m ∈ {m : Γ | IsMax m} := setOf_exists_posetComponents_isGreatest_eq_isMax Γ ▸
    ⟨posetComponentOf x, ⟨x, rfl⟩, hmK, hmaxK⟩
  exact ⟨m, hmMax, hmaxK (mem_posetComponentOf_self x)⟩

/-- In a chainmail `Γ`, the downward closure of the top element `⊤ : Exterior Γ` is `Set.univ`. -/
@[simp] theorem Exterior.downSet_top : (⊤ : Exterior Γ).downSet = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _)
    (downSet_isMaxExterior (Γ := Γ) ▸ Exterior.downSet_mono le_top)

/-- In a chainmail `Γ`, the top element of `Exterior Γ` is the set of maximal elements of `Γ`. -/
@[simp] theorem Exterior.coe_top : ((⊤ : Exterior Γ) : Set Γ) = {m : Γ | IsMax m} :=
  congrArg SetLike.coe (Exterior.downSet_injective
    (Exterior.downSet_top.trans downSet_isMaxExterior.symm))

/-- In a chainmail `Γ`, the supremum in `Exterior Γ` of the singletons of a mail `X` with join `a`
equals `Exterior.singleton a`. -/
theorem Exterior.sSup_singleton_image_of_isMail {X : Set Γ} (hX : IsMail X) {a : Γ}
    (ha : IsLUB X a) : sSup (Exterior.singleton '' X) = Exterior.singleton a :=
  (Exterior.isLUB_singleton_image_of_isMail hX ha).sSup_eq

end ExteriorAndSubchainmails

section ExteriorCompleteLatticeCharacterization
variable {Γ : Type*} [PartialOrder Γ]

/-- Every subset of `Exterior Γ` admits a least upper bound in `Exterior Γ` if and only if `Γ` is a
chainmail. -/
theorem exterior_forall_exists_isLUB_iff_isChainmail :
    (∀ S : Set (Exterior Γ), ∃ D : Exterior Γ, IsLUB S D) ↔ IsChainmail Γ := by
  refine ⟨fun h ↦ isChainmail_iff_forall_isMail_exists_isLUB.mpr fun X hX ↦ ?_, fun h S ↦ ?_⟩
  · obtain ⟨Y, hY⟩ := h (Exterior.singleton '' X)
    obtain ⟨a, -, ha⟩ := Exterior.exists_eq_singleton_and_isLUB_of_isMail hX hY
    exact ⟨a, ha⟩
  · let inst := @instCompleteLatticeExterior Γ _ h
    exact ⟨@sSup (Exterior Γ) inst.toSupSet S,
      @isLUB_sSup (Exterior Γ) inst.toCompleteSemilatticeSup S⟩

/-- For a poset `Γ`, the exterior `Exterior Γ` is a complete lattice under its canonical partial
order if and only if `Γ` is a chainmail. -/
theorem exterior_completeLattice_iff_isChainmail :
    (∃ inst : CompleteLattice (Exterior Γ),
      inst.toPartialOrder = (inferInstance : PartialOrder (Exterior Γ))) ↔ IsChainmail Γ := by
  rw [← exterior_forall_exists_isLUB_iff_isChainmail]
  exact ⟨fun ⟨inst, hpo⟩ S ↦ exists_isLUB_of_completeLattice_eq inst hpo S, fun h ↦
    ⟨@instCompleteLatticeExterior Γ _ (exterior_forall_exists_isLUB_iff_isChainmail.mp h), rfl⟩⟩

end ExteriorCompleteLatticeCharacterization

end Papers.arxiv_2501_19226
