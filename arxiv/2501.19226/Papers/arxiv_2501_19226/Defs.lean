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

public import PaperLib.Order.FreeLattice.Projective
public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Foundational Definitions for Connectivity Lattices and Chainmails

Foundational definitions, order-theoretic APIs, categorical structures, and canonical finite
witness carriers for *What is connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and
Bernardus A. Wessels (`arXiv:2501.19226`), formalized in Lean under standard Lean axioms inside
`namespace Papers.arxiv_2501_19226`.

## Main declarations

- **Mails, paths, chainmails, subchainmails, and exteriors:** `IsMail`, `IsMailPath`,
  `MailJoinedIn`, `IsMailConnected`, `IsOrderPath`, `OrderJoinedIn`, `IsOrderConnected`,
  `IsChainmail`, `IsSubchainmail`, `IsTotallyMailDisconnected`, `IsTotallyMailDisconnectedIn`,
  `Exterior` (`Exterior.singleton`, `Exterior.toAmbientSet`,
  `Exterior.ofTotallyMailDisconnectedIn`).
- **Connectivity spaces, hypergraphs, Serra connections, and typical connectivity:**
  `IsCs0`, `IsCs1`, `IsCs2`, `IsCs2Prime`, `IsConnectivitySpace`, `IsEdgeChainConnected`, `IsCl0`,
  `IsCl1`, `IsCl1Prime`, `IsCl1Half`, `IsCl2`, `IsSerraConnection`, `IsTypicalConnectivity`,
  `IsSerraConnectivity`.
- **Components, kernels, connectivity adjunction, and taxonomic classes:** `connComponents`,
  `connKernel`, `connAdjLeft`, `IsPreconnectivity`, `IsConnectivity`, `IsCl3`,
  `IsKernelConnectivity`, `IsWellFoundedConnectivity`, `IsDegenerateConnectivity`,
  `IsSaturatedConnectivity`, `IsSeparatedConnectivity`, `IsAbsoluteConnectivity`, `sigmaSpan`.
- **Element-level connectivity conditions `(E1)`–`(E4)` and finite witness lattices:**
  `IsCondE1`, `IsCondE2`, `IsCondE3`, `IsAbsolutelyConnected`, `absolutelyConnectedSet`,
  `instBoundedOrderDiamondM3`, `instCompleteLatticeDiamondM3`,
  `diamondM3_instCompleteLattice_toLattice`, `instFintypePentagonN5`, `instBoundedOrderPentagonN5`,
  `instCompleteLatticePentagonN5`, `pentagonN5_instCompleteLattice_toLattice`.
- **Categories `JLat`, `Chm`, `Con`, higher connectivity, and finite witnesses:** `JLat`,
  `ChmHom`, `Chm`, `ConHom`, `Con`, `IsPosetSink`, `IsSinkOrthogonal`, `IsMulticoreflective`,
  `IsLocalJoin`, `SevenElemChainmail`, `SixElemPreconnLattice`, `SevenElemLocalJoinPoset`.

## Source correspondence

From `main.tex`:
- Section 1: `IsMail`, `IsMailPath`, `MailJoinedIn`,
  `IsMailConnected`, `IsOrderPath`, `OrderJoinedIn`, `IsOrderConnected`, `IsChainmail`,
  `IsSubchainmail`, `IsTotallyMailDisconnected`, `IsTotallyMailDisconnectedIn`, `Exterior`.
- Examples: `IsEdgeChainConnected`,
  `SevenElemChainmail`.
- Section 2: `IsCs0`, `IsCs1`, `IsCs2`,
  `IsCs2Prime`, `IsConnectivitySpace`, `IsCl0`, `IsCl1`, `IsCl1Prime`, `IsCl2`,
  `IsSerraConnection`, `IsTypicalConnectivity`, `IsSerraConnectivity`.
- Section 3: `connComponents`, `connKernel`,
  `connAdjLeft`, `IsPreconnectivity`, `IsConnectivity`, `IsCl1Half`, `IsCl3`,
  `IsKernelConnectivity`, `IsWellFoundedConnectivity`, `IsDegenerateConnectivity`,
  `IsSaturatedConnectivity`, `IsSeparatedConnectivity`, `IsAbsoluteConnectivity`, `sigmaSpan`,
  `SixElemPreconnLattice`.
- Section 4: `IsCondE1`, `IsCondE2`, `IsCondE3`, `IsAbsolutelyConnected`,
  `absolutelyConnectedSet`, `diamondM3_instCompleteLattice_toLattice`,
  `pentagonN5_instCompleteLattice_toLattice`.
- Section 5: `JLat`, `ChmHom`, `Chm`, `ConHom`, `Con`, `IsPosetSink`, `IsSinkOrthogonal`,
  `IsMulticoreflective`, `IsLocalJoin`, `SevenElemLocalJoinPoset`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped CategoryTheory

namespace Papers.arxiv_2501_19226

/-! ### Section 1: Mails, Paths, Chainmails, Subchainmails, and Exteriors -/

section RelPaths
variable {α : Type*}

private def IsRelPath (R : α → α → Prop) (M : Set α) (x y : α) (l : List α) : Prop :=
  l ≠ [] ∧ (∀ z ∈ l, z ∈ M) ∧ l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain R

private lemma isRelPath_mem_left {R : α → α → Prop} {M : Set α} {x y : α} {l : List α}
    (h : IsRelPath R M x y l) : x ∈ M := by
  rcases l with _ | ⟨a, _⟩
  · exact absurd rfl h.1
  · exact (Option.some.inj h.2.2.1) ▸ h.2.1 a List.mem_cons_self

private lemma isRelPath_mem_right {R : α → α → Prop} {M : Set α} {x y : α} {l : List α}
    (h : IsRelPath R M x y l) : y ∈ M := h.2.1 y (List.mem_of_getLast? h.2.2.2.1)

private lemma isRelPath_singleton (R : α → α → Prop) {M : Set α} {x : α} (hx : x ∈ M) :
    IsRelPath R M x x [x] :=
  ⟨List.cons_ne_nil x [], by simp [hx], rfl, rfl, List.IsChain.singleton x⟩

private lemma isRelPath_pair {R : α → α → Prop} {M : Set α} {x y : α}
    (hx : x ∈ M) (hy : y ∈ M) (hxy : R x y) : IsRelPath R M x y [x, y] :=
  ⟨List.cons_ne_nil x [y], fun z hz ↦ by
    rcases List.mem_cons.mp hz with rfl | hz'
    exacts [hx, List.mem_singleton.mp hz' ▸ hy], rfl, rfl, List.isChain_pair.mpr hxy⟩

private lemma isRelPath_reverse {R : α → α → Prop} (hsym : ∀ ⦃a b⦄, R a b → R b a)
    {M : Set α} {x y : α} {l : List α} (h : IsRelPath R M x y l) :
    IsRelPath R M y x l.reverse :=
  ⟨List.reverse_ne_nil_iff.mpr h.1, fun z hz ↦ h.2.1 z (List.mem_reverse.mp hz),
    by rw [List.head?_reverse, h.2.2.2.1], by rw [List.getLast?_reverse, h.2.2.1],
    List.isChain_reverse.mpr (h.2.2.2.2.imp fun _ _ hab ↦ hsym hab)⟩

private lemma isRelPath_append_tail {R : α → α → Prop} {M : Set α} {x y z : α} {l₁ l₂ : List α}
    (h₁ : IsRelPath R M x y l₁) (h₂ : IsRelPath R M y z l₂) :
    IsRelPath R M x z (l₁ ++ l₂.tail) := by
  rcases l₂ with _ | ⟨b, t₂⟩
  · exact absurd rfl h₂.1
  have hby : b = y := Option.some.inj h₂.2.2.1; subst hby
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 t₂, fun w hw ↦ ?_, ?_, ?_, ?_⟩
  · exact (List.mem_append.mp hw).elim (h₁.2.1 w) fun hw₂ ↦ h₂.2.1 w (List.mem_cons_of_mem b hw₂)
  · rcases l₁ with _ | ⟨a, _⟩; exacts [absurd rfl h₁.1, h₁.2.2.1]
  · rcases t₂ with _ | ⟨c, t₂'⟩
    · simp only [List.tail_cons, List.append_nil]; exact (Option.some.inj h₂.2.2.2.1) ▸ h₁.2.2.2.1
    · simp only [List.tail_cons, List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil c t₂')]
      exact h₂.2.2.2.1
  · refine h₁.2.2.2.2.append h₂.2.2.2.2.tail fun u hu _ hv ↦ ?_
    exact (Option.some.inj (h₁.2.2.2.1.symm.trans hu)).symm ▸ h₂.2.2.2.2.rel_head? hv

private lemma reflTransGen_of_isRelPath {R R' : α → α → Prop} (hR : ∀ a b, R a b ↔ R' a b)
    {M : Set α} : ∀ {l : List α} {x y : α}, IsRelPath R M x y l →
      Relation.ReflTransGen (fun a b ↦ a ∈ M ∧ b ∈ M ∧ R' a b) x y
  | [], _, _, hl => absurd rfl hl.1
  | [_], _, _, hl =>
    (Option.some.inj hl.2.2.1) ▸ (Option.some.inj hl.2.2.2.1) ▸ Relation.ReflTransGen.refl
  | a :: b :: t, x, y, hl => by
    have hax : a = x := Option.some.inj hl.2.2.1; subst hax
    have hc := List.isChain_cons_cons.mp hl.2.2.2.2
    have ht : IsRelPath R M b y (b :: t) :=
      ⟨List.cons_ne_nil b t, fun z hz ↦ hl.2.1 z (List.mem_cons_of_mem a hz), rfl, hl.2.2.2.1, hc.2⟩
    exact Relation.ReflTransGen.head ⟨hl.2.1 a List.mem_cons_self,
      hl.2.1 b (List.mem_cons_of_mem a List.mem_cons_self), (hR a b).mp hc.1⟩
      (reflTransGen_of_isRelPath hR ht)

private lemma exists_isRelPath_iff_reflTransGen {R R' : α → α → Prop}
    (hR : ∀ a b, R a b ↔ R' a b) (M : Set α) (x y : α) :
    (∃ l : List α, IsRelPath R M x y l) ↔
      x ∈ M ∧ y ∈ M ∧ Relation.ReflTransGen (fun a b ↦ a ∈ M ∧ b ∈ M ∧ R' a b) x y := by
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨isRelPath_mem_left hl, isRelPath_mem_right hl,
    reflTransGen_of_isRelPath hR hl⟩, ?_⟩
  rintro ⟨hx, -, hrt⟩
  induction hrt with
  | refl => exact ⟨[x], isRelPath_singleton R hx⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l₁, hl₁⟩ := ih
    exact ⟨l₁ ++ [b, c].tail,
      isRelPath_append_tail hl₁ (isRelPath_pair hbc.1 hbc.2.1 ((hR b c).mpr hbc.2.2))⟩
end RelPaths

section PartialOrderDefs
variable {P : Type*} [PartialOrder P]

/-- A subset `M` of a poset `P` is a *mail* when it is nonempty and bounded below in `P`. -/
def IsMail (M : Set P) : Prop := M.Nonempty ∧ BddBelow M
lemma isMail_def (M : Set P) : IsMail M ↔ M.Nonempty ∧ BddBelow M := Iff.rfl
@[simp, grind =] lemma isMail_iff {M : Set P} :
    IsMail M ↔ M.Nonempty ∧ ∃ b : P, ∀ x ∈ M, b ≤ x := by rw [isMail_def, bddBelow_def]

/-- Every singleton in a poset is a mail. -/
lemma isMail_singleton (x : P) : IsMail ({x} : Set P) :=
  ⟨Set.singleton_nonempty x, bddBelow_singleton⟩

/-- A pair `{x, y}` is a mail iff `x` and `y` share a common lower bound in `P`. -/
lemma isMail_pair_iff {x y : P} : IsMail ({x, y} : Set P) ↔ ∃ b : P, b ≤ x ∧ b ≤ y := by
  simp [isMail_iff]

/-- A nonempty list `l` of elements of `M` is a *mail path* from `x` to `y` in `M` when it starts
at `x`, ends at `y`, lies in `M`, and every consecutive pair `{a, b}` in `l` is a mail in `P`. -/
def IsMailPath (M : Set P) (x y : P) (l : List P) : Prop :=
  l ≠ [] ∧ (∀ z ∈ l, z ∈ M) ∧ l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain (fun a b ↦ IsMail ({a, b} : Set P))
@[simp, grind =] lemma isMailPath_iff {M : Set P} {x y : P} {l : List P} :
    IsMailPath M x y l ↔ l ≠ [] ∧ (∀ z ∈ l, z ∈ M) ∧ l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun a b ↦ IsMail ({a, b} : Set P)) := Iff.rfl

/-- Two elements `x` and `y` are *mail-joined* in `M` when there exists a mail path in `M` from `x`
to `y`. -/
def MailJoinedIn (M : Set P) (x y : P) : Prop := ∃ l : List P, IsMailPath M x y l
lemma mailJoinedIn_def (M : Set P) (x y : P) :
    MailJoinedIn M x y ↔ ∃ l : List P, IsMailPath M x y l := Iff.rfl

/-- Left-endpoint membership for `Order.MailJoinedIn`. -/
lemma MailJoinedIn.mem_left {M : Set P} {x y : P} (h : MailJoinedIn M x y) : x ∈ M :=
  let ⟨_, hl⟩ := h; isRelPath_mem_left hl

/-- Right-endpoint membership for `Order.MailJoinedIn`. -/
lemma MailJoinedIn.mem_right {M : Set P} {x y : P} (h : MailJoinedIn M x y) : y ∈ M :=
  let ⟨_, hl⟩ := h; isRelPath_mem_right hl

/-- Reflexivity of `Order.MailJoinedIn` on elements of `M`. -/
lemma MailJoinedIn.refl {M : Set P} {x : P} (hx : x ∈ M) : MailJoinedIn M x x :=
  ⟨[x], isRelPath_singleton _ hx⟩

/-- Symmetry of `Order.MailJoinedIn` via path reversal. -/
lemma MailJoinedIn.symm {M : Set P} {x y : P} (h : MailJoinedIn M x y) : MailJoinedIn M y x :=
  let ⟨l, hl⟩ := h; ⟨l.reverse, isRelPath_reverse (fun a b hab ↦ Set.pair_comm a b ▸ hab) hl⟩

/-- Transitivity of `Order.MailJoinedIn` via tail concatenation. -/
lemma MailJoinedIn.trans {M : Set P} {x y z : P}
    (hxy : MailJoinedIn M x y) (hyz : MailJoinedIn M y z) : MailJoinedIn M x z :=
  let ⟨l₁, hl₁⟩ := hxy; let ⟨l₂, hl₂⟩ := hyz; ⟨l₁ ++ l₂.tail, isRelPath_append_tail hl₁ hl₂⟩

/-- Equivalence between `Order.MailJoinedIn` and the reflexive-transitive closure of the two-element
mail relation restricted to `M`. -/
theorem mailJoinedIn_iff_reflTransGen {M : Set P} {x y : P} :
    MailJoinedIn M x y ↔ x ∈ M ∧ y ∈ M ∧
      Relation.ReflTransGen (fun a b ↦ a ∈ M ∧ b ∈ M ∧ ∃ q : P, q ≤ a ∧ q ≤ b) x y :=
  exists_isRelPath_iff_reflTransGen (fun _ _ ↦ isMail_pair_iff) M x y

/-- A subset `M` of a poset `P` is *mail-connected* when `M` is nonempty and any two elements of
`M` are mail-joined in `M`. -/
def IsMailConnected (M : Set P) : Prop :=
  M.Nonempty ∧ ∀ ⦃x⦄, x ∈ M → ∀ ⦃y⦄, y ∈ M → MailJoinedIn M x y
lemma isMailConnected_def (M : Set P) :
    IsMailConnected M ↔ M.Nonempty ∧ ∀ ⦃x⦄, x ∈ M → ∀ ⦃y⦄, y ∈ M → MailJoinedIn M x y := Iff.rfl
lemma isMailConnected_iff {M : Set P} :
    IsMailConnected M ↔ M.Nonempty ∧ ∀ ⦃x⦄, x ∈ M → ∀ ⦃y⦄, y ∈ M → MailJoinedIn M x y := Iff.rfl
@[simp] lemma isMailConnected_singleton (x : P) : IsMailConnected ({x} : Set P) :=
  ⟨Set.singleton_nonempty x, fun _ hu _ hv ↦ by
    rcases Set.mem_singleton_iff.mp hu with rfl; rcases Set.mem_singleton_iff.mp hv with rfl
    exact MailJoinedIn.refl (Set.mem_singleton _)⟩
@[simp] lemma not_isMailConnected_empty : ¬ IsMailConnected (∅ : Set P) :=
  fun h ↦ Set.not_nonempty_empty h.1

/-- Every mail in a poset is mail-connected. -/
theorem IsMail.isMailConnected {M : Set P} (hM : IsMail M) : IsMailConnected M :=
  let ⟨hne, b, hb⟩ := isMail_iff.mp hM
  ⟨hne, fun x hx y hy ↦ ⟨[x, y], isRelPath_pair hx hy (isMail_pair_iff.mpr ⟨b, hb x hx, hb y hy⟩)⟩⟩

/-- A nonempty list `l` of elements of `M` is an *order-comparability path* from `x` to `y` in `M`
when it starts at `x`, ends at `y`, lies in `M`, and consecutive elements are comparable. -/
def IsOrderPath (M : Set P) (x y : P) (l : List P) : Prop :=
  l ≠ [] ∧ (∀ z ∈ l, z ∈ M) ∧ l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain (fun a b ↦ a ≤ b ∨ b ≤ a)
@[simp, grind =] lemma isOrderPath_iff {M : Set P} {x y : P} {l : List P} :
    IsOrderPath M x y l ↔ l ≠ [] ∧ (∀ z ∈ l, z ∈ M) ∧ l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun a b ↦ a ≤ b ∨ b ≤ a) := Iff.rfl

/-- Every comparability path is a mail path. -/
lemma IsOrderPath.isMailPath {M : Set P} {x y : P} {l : List P} (h : IsOrderPath M x y l) :
    IsMailPath M x y l :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp fun a b hab ↦
    isMail_pair_iff.mpr <| hab.elim (fun hle ↦ ⟨a, le_rfl, hle⟩) (fun hle ↦ ⟨b, hle, le_rfl⟩)⟩

/-- Two elements `x` and `y` are *order-joined* in `M` when there exists a comparability path in
`M` from `x` to `y`. -/
def OrderJoinedIn (M : Set P) (x y : P) : Prop := ∃ l : List P, IsOrderPath M x y l
lemma orderJoinedIn_def (M : Set P) (x y : P) :
    OrderJoinedIn M x y ↔ ∃ l : List P, IsOrderPath M x y l := Iff.rfl

/-- Reflexivity of `Order.OrderJoinedIn` on elements of `M`. -/
lemma OrderJoinedIn.refl {M : Set P} {x : P} (hx : x ∈ M) : OrderJoinedIn M x x :=
  ⟨[x], isRelPath_singleton _ hx⟩

/-- Symmetry of `Order.OrderJoinedIn` via path reversal. -/
lemma OrderJoinedIn.symm {M : Set P} {x y : P} (h : OrderJoinedIn M x y) : OrderJoinedIn M y x :=
  let ⟨l, hl⟩ := h; ⟨l.reverse, isRelPath_reverse (fun _ _ ↦ Or.symm) hl⟩

/-- Transitivity of `Order.OrderJoinedIn` via tail concatenation. -/
lemma OrderJoinedIn.trans {M : Set P} {x y z : P}
    (hxy : OrderJoinedIn M x y) (hyz : OrderJoinedIn M y z) : OrderJoinedIn M x z :=
  let ⟨l₁, hl₁⟩ := hxy; let ⟨l₂, hl₂⟩ := hyz; ⟨l₁ ++ l₂.tail, isRelPath_append_tail hl₁ hl₂⟩

/-- Every order-joined pair in `M` is mail-joined in `M`. -/
lemma OrderJoinedIn.mailJoinedIn {M : Set P} {x y : P} (h : OrderJoinedIn M x y) :
    MailJoinedIn M x y := let ⟨l, hl⟩ := h; ⟨l, hl.isMailPath⟩

/-- Equivalence between `Order.OrderJoinedIn` and the reflexive-transitive closure of comparability
restricted to `M`. -/
theorem orderJoinedIn_iff_reflTransGen {M : Set P} {x y : P} :
    OrderJoinedIn M x y ↔ x ∈ M ∧ y ∈ M ∧
      Relation.ReflTransGen (fun a b ↦ a ∈ M ∧ b ∈ M ∧ (a ≤ b ∨ b ≤ a)) x y :=
  exists_isRelPath_iff_reflTransGen (fun _ _ ↦ Iff.rfl) M x y

/-- A subset `M` of a poset `P` is *order-connected* when `M` is nonempty and any two elements of
`M` are order-joined in `M`. -/
def IsOrderConnected (M : Set P) : Prop :=
  M.Nonempty ∧ ∀ ⦃x⦄, x ∈ M → ∀ ⦃y⦄, y ∈ M → OrderJoinedIn M x y
lemma isOrderConnected_iff {M : Set P} :
    IsOrderConnected M ↔ M.Nonempty ∧ ∀ ⦃x⦄, x ∈ M → ∀ ⦃y⦄, y ∈ M → OrderJoinedIn M x y := Iff.rfl
@[simp] lemma isOrderConnected_singleton (x : P) : IsOrderConnected ({x} : Set P) :=
  ⟨Set.singleton_nonempty x, fun _ hu _ hv ↦ by
    rcases Set.mem_singleton_iff.mp hu with rfl; rcases Set.mem_singleton_iff.mp hv with rfl
    exact OrderJoinedIn.refl (Set.mem_singleton _)⟩

/-- Every order-connected subset of a poset is mail-connected. -/
theorem IsOrderConnected.isMailConnected {M : Set P} (h : IsOrderConnected M) :
    IsMailConnected M := ⟨h.1, fun _ hx _ hy ↦ (h.2 hx hy).mailJoinedIn⟩
end PartialOrderDefs

/-- A partially ordered set `P` is a *chainmail* when every mail-connected subset of `P` admits a
least upper bound in `P`. -/
class IsChainmail (P : Type*) [PartialOrder P] : Prop where
  /-- Existence of a join (`IsLUB`) for every mail-connected subset of `P`. -/
  exists_isLUB_of_isMailConnected : ∀ ⦃M : Set P⦄, IsMailConnected M → ∃ a : P, IsLUB M a

/-- Characterization of the `Order.IsChainmail` typeclass. -/
lemma isChainmail_iff (P : Type*) [PartialOrder P] :
    IsChainmail P ↔ ∀ ⦃M : Set P⦄, IsMailConnected M → ∃ a : P, IsLUB M a :=
  ⟨fun h ↦ h.exists_isLUB_of_isMailConnected, fun h ↦ ⟨h⟩⟩

section ChainmailAndSubchainmail
variable {P : Type*} [PartialOrder P]

/-- Every empty poset is vacuously a chainmail. -/
instance instIsChainmailOfIsEmpty [IsEmpty P] : IsChainmail P where
  exists_isLUB_of_isMailConnected := fun _ ⟨⟨x, _⟩, _⟩ ↦ isEmptyElim x

/-- Every subsingleton poset is a chainmail. -/
instance instIsChainmailOfSubsingleton [Subsingleton P] : IsChainmail P where
  exists_isLUB_of_isMailConnected := fun _ ⟨⟨x, hx⟩, _⟩ ↦
    ⟨x, fun _ _ ↦ (Subsingleton.elim _ _).le, fun _ hb ↦ hb hx⟩

/-- A subset `S` of a poset `P` is a *subchainmail* when `S` is closed in `P` under joins of
mail-connected subsets of the induced subposet `↥S`. -/
def IsSubchainmail (S : Set P) : Prop :=
  ∀ ⦃M : Set ↥S⦄, IsMailConnected M → ∃ a ∈ S, IsLUB ((↑) '' M : Set P) a
lemma isSubchainmail_def (S : Set P) :
    IsSubchainmail S ↔ ∀ ⦃M : Set ↥S⦄, IsMailConnected M → ∃ a ∈ S, IsLUB ((↑) '' M : Set P) a :=
  Iff.rfl
lemma isSubchainmail_iff {S : Set P} :
    IsSubchainmail S ↔ ∀ ⦃M : Set ↥S⦄, IsMailConnected M → ∃ a ∈ S, IsLUB ((↑) '' M : Set P) a :=
  Iff.rfl
@[simp] lemma isSubchainmail_empty : IsSubchainmail (∅ : Set P) :=
  fun _ ⟨⟨x, _⟩, _⟩ ↦ False.elim x.2

/-- In a chainmail `P`, the whole poset `Set.univ` is a subchainmail. -/
@[simp] lemma isSubchainmail_univ [IsChainmail P] : IsSubchainmail (Set.univ : Set P) := by
  intro M ⟨⟨x, hx⟩, hpath⟩
  have hM' : IsMailConnected ((↑) '' M : Set P) := by
    refine ⟨⟨x.1, x, hx, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨l, hne, hmem, hhead, hlast, hch⟩ := hpath hu hv
    refine ⟨l.map Subtype.val, fun h ↦ hne (List.map_eq_nil_iff.mp h), ?_,
      by rw [List.head?_map, hhead]; rfl, by rw [List.getLast?_map, hlast]; rfl, ?_⟩
    · intro z hz; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; exact ⟨w, hmem w hw, rfl⟩
    · exact List.isChain_map_of_isChain Subtype.val (fun a b hab ↦
        let ⟨q, hqa, hqb⟩ := isMail_pair_iff.mp hab; isMail_pair_iff.mpr ⟨q.1, hqa, hqb⟩) hch
  obtain ⟨a, ha⟩ := IsChainmail.exists_isLUB_of_isMailConnected hM'
  exact ⟨a, trivial, ha⟩

/-- Every subchainmail of a poset `P` is a chainmail under the induced partial order. -/
theorem IsSubchainmail.isChainmail {S : Set P} (hS : IsSubchainmail S) : IsChainmail ↥S where
  exists_isLUB_of_isMailConnected := fun _ hM ↦
    let ⟨a, haS, ha⟩ := hS hM
    ⟨⟨a, haS⟩, fun x hx ↦ ha.1 ⟨x, hx, rfl⟩, fun _ hb ↦ ha.2 fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ hb hx⟩

/-- In any chainmail `P`, the subposet `↥(Set.univ : Set P)` is a chainmail. -/
instance instIsChainmailUniv [IsChainmail P] : IsChainmail ↥(Set.univ : Set P) :=
  isSubchainmail_univ.isChainmail

/-- A subset `S` of a poset `P` is *totally mail-disconnected* when no two distinct elements of `S`
share a common lower bound in `P`. -/
def IsTotallyMailDisconnected (S : Set P) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → (∃ q : P, q ≤ x ∧ q ≤ y) → x = y
lemma isTotallyMailDisconnected_iff {S : Set P} :
    IsTotallyMailDisconnected S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → (∃ q : P, q ≤ x ∧ q ≤ y) → x = y := Iff.rfl

/-- Downward subset monotonicity for `Order.IsTotallyMailDisconnected`. -/
lemma IsTotallyMailDisconnected.mono {S T : Set P}
    (hT : IsTotallyMailDisconnected T) (hST : S ⊆ T) : IsTotallyMailDisconnected S :=
  fun _ hx _ hy hq ↦ hT (hST hx) (hST hy) hq

@[simp] lemma isTotallyMailDisconnected_empty : IsTotallyMailDisconnected (∅ : Set P) :=
  fun _ hx ↦ False.elim hx
@[simp] lemma isTotallyMailDisconnected_singleton (x : P) :
    IsTotallyMailDisconnected ({x} : Set P) :=
  fun _ hx _ hy _ ↦ (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm

/-- A subset `S` is *totally mail-disconnected in `A`* when `S ⊆ A` and no two distinct elements of
`S` share a common lower bound belonging to `A`. -/
def IsTotallyMailDisconnectedIn (A S : Set P) : Prop :=
  S ⊆ A ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → (∃ q ∈ A, q ≤ x ∧ q ≤ y) → x = y
lemma isTotallyMailDisconnectedIn_iff {A S : Set P} :
    IsTotallyMailDisconnectedIn A S ↔
      S ⊆ A ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → (∃ q ∈ A, q ≤ x ∧ q ≤ y) → x = y := Iff.rfl
@[simp] lemma isTotallyMailDisconnectedIn_empty (A : Set P) : IsTotallyMailDisconnectedIn A ∅ :=
  ⟨Set.empty_subset A, fun _ hx ↦ False.elim hx⟩
@[simp, grind =] lemma isTotallyMailDisconnectedIn_univ_iff {S : Set P} :
    IsTotallyMailDisconnectedIn Set.univ S ↔ IsTotallyMailDisconnected S := by
  simp [isTotallyMailDisconnectedIn_iff, isTotallyMailDisconnected_iff]

/-- Equivalence between `IsTotallyMailDisconnectedIn A S` and total mail-disconnectedness of the
preimage of `S` in the subposet `↥A`. -/
theorem isTotallyMailDisconnectedIn_iff_preimage {A S : Set P} :
    IsTotallyMailDisconnectedIn A S ↔
      S ⊆ A ∧ IsTotallyMailDisconnected (Subtype.val ⁻¹' S : Set ↥A) :=
  ⟨fun ⟨hSA, hdis⟩ ↦ ⟨hSA, fun _ hx _ hy ⟨q, hqx, hqy⟩ ↦
      Subtype.ext (hdis hx hy ⟨q.1, q.2, hqx, hqy⟩)⟩,
   fun ⟨hSA, hsub⟩ ↦ ⟨hSA, fun x hx y hy ⟨q, hqA, hqx, hqy⟩ ↦
      congrArg Subtype.val (@hsub ⟨x, hSA hx⟩ hx ⟨y, hSA hy⟩ hy ⟨⟨q, hqA⟩, hqx, hqy⟩)⟩⟩
end ChainmailAndSubchainmail

/-- The *exterior* `𝓓(P)` of a partially ordered set `P`: the poset of totally mail-disconnected
subsets of `P`, ordered by `D₁ ≤ D₂ ↔ ∀ x ∈ D₁, ∃ y ∈ D₂, x ≤ y`. -/
@[ext]
structure Exterior (P : Type*) [PartialOrder P] where
  /-- Underlying totally mail-disconnected subset of `P`. -/
  carrier : Set P
  /-- Proof that no two distinct elements of `carrier` have a common lower bound in `P`. -/
  isTotallyMailDisconnected' : IsTotallyMailDisconnected carrier

namespace Exterior
variable {P : Type*} [PartialOrder P]

/-- Membership and coercion of `Order.Exterior P` to `Set P`. -/
instance instSetLike : SetLike (Exterior P) P where
  coe := Exterior.carrier
  coe_injective _ _ h := Exterior.ext h

@[simp] lemma coe_mk (S : Set P) (hS : IsTotallyMailDisconnected S) :
    ((⟨S, hS⟩ : Exterior P) : Set P) = S := rfl

/-- Every `D : Exterior P` is totally mail-disconnected as a subset of `P`. -/
lemma isTotallyMailDisconnected (D : Exterior P) : IsTotallyMailDisconnected (D : Set P) :=
  D.isTotallyMailDisconnected'

/-- Partial-order structure on `Order.Exterior P`: `D₁ ≤ D₂` iff every element of `D₁` lies below
some element of `D₂`. -/
instance instPartialOrder : PartialOrder (Exterior P) where
  le D₁ D₂ := ∀ x ∈ D₁, ∃ y ∈ D₂, x ≤ y
  le_refl _ x hx := ⟨x, hx, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ x hx :=
    let ⟨y, hy, hxy⟩ := h₁₂ x hx; let ⟨z, hz, hyz⟩ := h₂₃ y hy; ⟨z, hz, hxy.trans hyz⟩
  le_antisymm D₁ D₂ h₁₂ h₂₁ := SetLike.ext fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨y, hy, hxy⟩ := h₁₂ x hx; obtain ⟨z, hz, hyz⟩ := h₂₁ y hy
      exact le_antisymm hxy ((D₁.isTotallyMailDisconnected hx hz ⟨x, le_rfl, hxy.trans hyz⟩) ▸ hyz)
        ▸ hy,
     fun hx ↦ by
      obtain ⟨y, hy, hxy⟩ := h₂₁ x hx; obtain ⟨z, hz, hyz⟩ := h₁₂ y hy
      exact le_antisymm hxy ((D₂.isTotallyMailDisconnected hx hz ⟨x, le_rfl, hxy.trans hyz⟩) ▸ hyz)
        ▸ hy⟩

lemma le_iff {D₁ D₂ : Exterior P} : D₁ ≤ D₂ ↔ ∀ x ∈ D₁, ∃ y ∈ D₂, x ≤ y := Iff.rfl

/-- Bottom element `⊥ = ∅` on `Order.Exterior P`. -/
instance instOrderBot : OrderBot (Exterior P) where
  bot := ⟨∅, isTotallyMailDisconnected_empty⟩
  bot_le _ _ hx := False.elim hx

/-- `Order.Exterior P` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Exterior P) := ⟨⊥⟩
@[simp] lemma coe_bot : ((⊥ : Exterior P) : Set P) = ∅ := rfl
@[simp] lemma notMem_bot (x : P) : x ∉ (⊥ : Exterior P) := Set.notMem_empty x

/-- Principal singleton element `{x}` in `Order.Exterior P`. -/
def singleton (x : P) : Exterior P := ⟨{x}, isTotallyMailDisconnected_singleton x⟩
@[simp] lemma coe_singleton (x : P) : (singleton x : Set P) = {x} := rfl
@[simp, grind =] lemma mem_singleton_iff {x y : P} : y ∈ singleton x ↔ y = x := Iff.rfl
@[simp, grind =] lemma singleton_le_singleton_iff {x y : P} :
    singleton x ≤ singleton y ↔ x ≤ y := by simp [le_iff]

/-- Injectivity of `Exterior.singleton`. -/
lemma singleton_injective : Function.Injective (singleton : P → Exterior P) :=
  fun _ _ h ↦ le_antisymm (singleton_le_singleton_iff.mp h.le) (singleton_le_singleton_iff.mp h.ge)
@[simp] lemma singleton_inj {x y : P} : singleton x = singleton y ↔ x = y :=
  singleton_injective.eq_iff
@[simp] lemma singleton_ne_bot (x : P) : singleton x ≠ ⊥ :=
  fun h ↦ notMem_bot x (h ▸ mem_singleton_iff.mpr rfl)

/-- Image in the ambient poset `P` of an element `D : Exterior ↥A`. -/
def toAmbientSet {A : Set P} (D : Exterior ↥A) : Set P := (↑) '' (D : Set ↥A)
lemma toAmbientSet_def {A : Set P} (D : Exterior ↥A) :
    D.toAmbientSet = ((↑) '' (D : Set ↥A) : Set P) := rfl
@[simp, grind =] lemma mem_toAmbientSet_iff {A : Set P} {D : Exterior ↥A} {x : P} :
    x ∈ D.toAmbientSet ↔ ∃ hx : x ∈ A, (⟨x, hx⟩ : ↥A) ∈ D :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hx, hxD⟩ ↦ ⟨⟨x, hx⟩, hxD, rfl⟩⟩

/-- Every ambient image `D.toAmbientSet` is contained in `A`. -/
lemma toAmbientSet_subset {A : Set P} (D : Exterior ↥A) : D.toAmbientSet ⊆ A :=
  fun _ hx ↦ (mem_toAmbientSet_iff.mp hx).1

@[simp, grind =] lemma toAmbientSet_bot (A : Set P) : (⊥ : Exterior ↥A).toAmbientSet = ∅ := by
  simp [toAmbientSet_def]
@[simp, grind =] lemma toAmbientSet_singleton {A : Set P} (x : ↥A) :
    (singleton x).toAmbientSet = {(x : P)} := by simp [toAmbientSet_def]

/-- Injectivity of `Exterior.toAmbientSet`. -/
lemma toAmbientSet_injective {A : Set P} :
    Function.Injective (toAmbientSet : Exterior ↥A → Set P) :=
  fun _ _ h ↦ SetLike.ext fun ⟨x, hx⟩ ↦ by simpa [mem_toAmbientSet_iff, hx] using Set.ext_iff.mp h x
@[simp] lemma toAmbientSet_inj {A : Set P} {D₁ D₂ : Exterior ↥A} :
    D₁.toAmbientSet = D₂.toAmbientSet ↔ D₁ = D₂ := toAmbientSet_injective.eq_iff

/-- Order characterization on `Exterior ↥A` in terms of `toAmbientSet`. -/
lemma le_iff_toAmbientSet {A : Set P} {D₁ D₂ : Exterior ↥A} :
    D₁ ≤ D₂ ↔ ∀ x ∈ D₁.toAmbientSet, ∃ y ∈ D₂.toAmbientSet, x ≤ y := by
  refine ⟨fun h x hx ↦ ?_, fun h ⟨x, hxA⟩ hxD ↦ ?_⟩
  · obtain ⟨hxA, hxD⟩ := mem_toAmbientSet_iff.mp hx; obtain ⟨y, hyD, hxy⟩ := h ⟨x, hxA⟩ hxD
    exact ⟨y.1, mem_toAmbientSet_iff.mpr ⟨y.2, hyD⟩, hxy⟩
  · obtain ⟨y, hy, hxy⟩ := h x (mem_toAmbientSet_iff.mpr ⟨hxA, hxD⟩)
    obtain ⟨hyA, hyD⟩ := mem_toAmbientSet_iff.mp hy; exact ⟨⟨y, hyA⟩, hyD, hxy⟩

@[simp] lemma isTotallyMailDisconnectedIn_toAmbientSet {A : Set P} (D : Exterior ↥A) :
    IsTotallyMailDisconnectedIn A D.toAmbientSet := by
  rw [isTotallyMailDisconnectedIn_iff_preimage]
  refine ⟨D.toAmbientSet_subset, ?_⟩
  rw [toAmbientSet_def, Set.preimage_image_eq _ Subtype.val_injective]
  exact D.isTotallyMailDisconnected

/-- Bundled element of `Exterior ↥A` built from a subset `S` totally mail-disconnected in `A`. -/
def ofTotallyMailDisconnectedIn {A S : Set P} (h : IsTotallyMailDisconnectedIn A S) : Exterior ↥A :=
  ⟨Subtype.val ⁻¹' S, (isTotallyMailDisconnectedIn_iff_preimage.mp h).2⟩
@[simp, grind =] lemma mem_ofTotallyMailDisconnectedIn_iff {A S : Set P}
    (h : IsTotallyMailDisconnectedIn A S) (x : ↥A) :
    x ∈ ofTotallyMailDisconnectedIn h ↔ (x : P) ∈ S := Iff.rfl
@[simp, grind =] lemma toAmbientSet_ofTotallyMailDisconnectedIn {A S : Set P}
    (h : IsTotallyMailDisconnectedIn A S) : (ofTotallyMailDisconnectedIn h).toAmbientSet = S := by
  ext x; simp only [mem_toAmbientSet_iff, mem_ofTotallyMailDisconnectedIn_iff]
  exact ⟨fun ⟨_, hxS⟩ ↦ hxS, fun hxS ↦ ⟨h.1 hxS, hxS⟩⟩
@[simp, grind =] lemma ofTotallyMailDisconnectedIn_toAmbientSet {A : Set P} (D : Exterior ↥A) :
    ofTotallyMailDisconnectedIn D.isTotallyMailDisconnectedIn_toAmbientSet = D :=
  toAmbientSet_injective (toAmbientSet_ofTotallyMailDisconnectedIn _)
end Exterior

section SemilatticeInfBot
variable {L : Type*} [SemilatticeInf L] [OrderBot L]

/-- In a meet-semilattice with bottom `L`, a subset `S` is totally mail-disconnected in
`{x | x ≠ ⊥}` iff every element of `S` is non-bottom and `S` is pairwise disjoint. -/
@[simp, grind =] theorem isTotallyMailDisconnectedIn_ne_bot_iff {S : Set L} :
    IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S ↔ (∀ x ∈ S, x ≠ ⊥) ∧ S.Pairwise Disjoint := by
  rw [isTotallyMailDisconnectedIn_iff]
  refine and_congr Iff.rfl ⟨fun h x hx y hy hne ↦ disjoint_iff.mpr ?_,
    fun h x hx y hy ⟨q, hq, hqx, hqy⟩ ↦ ?_⟩
  · by_contra hinf; exact hne (h hx hy ⟨x ⊓ y, hinf, inf_le_left, inf_le_right⟩)
  · by_contra hne
    exact hq (le_bot_iff.mp ((le_inf hqx hqy).trans (disjoint_iff.mp (h hx hy hne)).le))
end SemilatticeInfBot

section CompleteLatticeChainmail
variable {L : Type*} [CompleteLattice L]

/-- Every complete lattice is a chainmail, witnessed by `sSup`. -/
instance instIsChainmailOfCompleteLattice : IsChainmail L where
  exists_isLUB_of_isMailConnected := fun M _ ↦ ⟨sSup M, isLUB_sSup M⟩
end CompleteLatticeChainmail

/-! ### Section 2: Connectivity Spaces, Hypergraphs, Serra Connections, and Typical Connectivity -/

section ConnectivitySpace
variable {X : Type*}

/-- Condition `(CS0)` on a family `C : Set (Set X)`: `∅ ∉ C`. -/
def IsCs0 (C : Set (Set X)) : Prop := ∅ ∉ C
@[simp, grind =] lemma isCs0_iff {C : Set (Set X)} : IsCs0 C ↔ ∅ ∉ C := Iff.rfl

/-- Condition `(CS1)` on `C : Set (Set X)`: any nonempty subfamily `Z ⊆ C` with nonempty
intersection has union `⋃₀ Z ∈ C`. -/
def IsCs1 (C : Set (Set X)) : Prop :=
  ∀ ⦃Z : Set (Set X)⦄, Z ⊆ C → Z.Nonempty → (⋂₀ Z).Nonempty → ⋃₀ Z ∈ C
lemma isCs1_iff {C : Set (Set X)} :
    IsCs1 C ↔ ∀ ⦃Z : Set (Set X)⦄, Z ⊆ C → Z.Nonempty → (⋂₀ Z).Nonempty → ⋃₀ Z ∈ C := Iff.rfl

/-- Condition `(CS2)` on `C : Set (Set X)`: every singleton `{x}` belongs to `C`. -/
def IsCs2 (C : Set (Set X)) : Prop := ∀ x : X, {x} ∈ C
lemma isCs2_iff {C : Set (Set X)} : IsCs2 C ↔ ∀ x : X, {x} ∈ C := Iff.rfl

/-- Condition `(CS2')` on `C : Set (Set X)`: every subset `Y ⊆ X` is a union of members of `C`. -/
def IsCs2Prime (C : Set (Set X)) : Prop := ∀ Y : Set X, ∃ Z ⊆ C, Y = ⋃₀ Z
lemma isCs2Prime_iff {C : Set (Set X)} : IsCs2Prime C ↔ ∀ Y : Set X, ∃ Z ⊆ C, Y = ⋃₀ Z := Iff.rfl

/-- Equivalence between `(CS2)` and `(CS2')` on `Set (Set X)`. -/
theorem isCs2_iff_isCs2Prime {C : Set (Set X)} : IsCs2 C ↔ IsCs2Prime C := by
  refine ⟨fun h Y ↦ ⟨(fun x ↦ ({x} : Set X)) '' Y, ?_, by ext; simp⟩, fun h x ↦ ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact h x
  · obtain ⟨Z, hZC, hxZ⟩ := h {x}
    obtain ⟨S, hSZ, hxS⟩ := Set.mem_sUnion.mp (hxZ ▸ Set.mem_singleton x)
    have hS_eq : S = {x} := Set.Subset.antisymm
      (fun y hy ↦ hxZ.symm ▸ Set.mem_sUnion.mpr ⟨S, hSZ, hy⟩) (Set.singleton_subset_iff.mpr hxS)
    exact hS_eq ▸ hZC hSZ

/-- A family `C : Set (Set X)` defines a *connectivity space* when `(CS0)`, `(CS1)`, and `(CS2)`
hold. -/
def IsConnectivitySpace (C : Set (Set X)) : Prop := IsCs0 C ∧ IsCs1 C ∧ IsCs2 C
lemma isConnectivitySpace_iff {C : Set (Set X)} :
    IsConnectivitySpace C ↔ IsCs0 C ∧ IsCs1 C ∧ IsCs2 C := Iff.rfl
end ConnectivitySpace

section HypergraphConnectivity
variable {V : Type*}

/-- A subset `C` of vertices in a hypergraph `H` is *edge-chain connected* when `C` is nonempty and
any two vertices `x, y ∈ C` are linked by a nonempty chain of hyperedges contained in `C` with
nonempty consecutive intersections. -/
def IsEdgeChainConnected (H : Hypergraph V) (C : Set V) : Prop :=
  C.Nonempty ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
    ∃ es : List (Set V), es ≠ [] ∧ (∀ E ∈ es, E ∈ H.edgeSet ∧ E ⊆ C) ∧
      (∃ E₀, es.head? = some E₀ ∧ x ∈ E₀) ∧ (∃ Eₙ, es.getLast? = some Eₙ ∧ y ∈ Eₙ) ∧
      es.IsChain (fun A B ↦ (A ∩ B).Nonempty)
lemma isEdgeChainConnected_iff {H : Hypergraph V} {C : Set V} :
    IsEdgeChainConnected H C ↔ C.Nonempty ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
      ∃ es : List (Set V), es ≠ [] ∧ (∀ E ∈ es, E ∈ H.edgeSet ∧ E ⊆ C) ∧
        (∃ E₀, es.head? = some E₀ ∧ x ∈ E₀) ∧ (∃ Eₙ, es.getLast? = some Eₙ ∧ y ∈ Eₙ) ∧
        es.IsChain (fun A B ↦ (A ∩ B).Nonempty) := Iff.rfl
@[simp] lemma not_isEdgeChainConnected_empty (H : Hypergraph V) : ¬ IsEdgeChainConnected H ∅ :=
  fun h ↦ Set.not_nonempty_empty h.1

/-- Every nonempty hyperedge of `H` is edge-chain connected. -/
lemma isEdgeChainConnected_of_mem_edgeSet {H : Hypergraph V} {E : Set V}
    (hE : E ∈ H.edgeSet) (hne : E.Nonempty) : IsEdgeChainConnected H E :=
  ⟨hne, fun _ hx _ hy ↦ ⟨[E], List.cons_ne_nil E [],
    fun _ hF ↦ (List.mem_singleton.mp hF).symm ▸ ⟨hE, Set.Subset.rfl⟩,
    ⟨E, rfl, hx⟩, ⟨E, rfl, hy⟩, List.IsChain.singleton E⟩⟩
end HypergraphConnectivity

section DegenerateConnectivity
variable {L : Type*}

/-- A subset `C` of `L` is the *degenerate connectivity* when `C = Set.univ`. -/
def IsDegenerateConnectivity (C : Set L) : Prop := C = Set.univ
@[simp, grind =] lemma isDegenerateConnectivity_iff {C : Set L} :
    IsDegenerateConnectivity C ↔ C = Set.univ := Iff.rfl
end DegenerateConnectivity

section LatticeConnectivityAxioms
variable {L : Type*} [CompleteLattice L]

/-- Condition `(CL0)` on a subset `C` of a complete lattice `L`: `(⊥ : L) ∈ C`. -/
def IsCl0 (C : Set L) : Prop := (⊥ : L) ∈ C
@[simp, grind =] lemma isCl0_iff {C : Set L} : IsCl0 C ↔ (⊥ : L) ∈ C := Iff.rfl

/-- Condition `(CL1)` on `C : Set L`: the supremum of every nonempty subset `X ⊆ C` bounded below
by a non-bottom element of `L` belongs to `C`. -/
def IsCl1 (C : Set L) : Prop :=
  ∀ ⦃X : Set L⦄, X ⊆ C → X.Nonempty → (∃ b : L, b ≠ ⊥ ∧ ∀ x ∈ X, b ≤ x) → sSup X ∈ C
lemma isCl1_iff {C : Set L} :
    IsCl1 C ↔
      ∀ ⦃X : Set L⦄, X ⊆ C → X.Nonempty → (∃ b : L, b ≠ ⊥ ∧ ∀ x ∈ X, b ≤ x) → sSup X ∈ C := Iff.rfl

/-- Interval-greatest condition `(CL1')` on `C : Set L`: for any `x ≤ y` with `x ≠ ⊥`, if
`[x, y] ∩ C` is nonempty then it possesses a greatest element. -/
def IsCl1Prime (C : Set L) : Prop :=
  ∀ ⦃x y : L⦄, x ≤ y → x ≠ ⊥ → (Set.Icc x y ∩ C).Nonempty → ∃ m : L, IsGreatest (Set.Icc x y ∩ C) m
lemma isCl1Prime_iff {C : Set L} :
    IsCl1Prime C ↔ ∀ ⦃x y : L⦄, x ≤ y → x ≠ ⊥ → (Set.Icc x y ∩ C).Nonempty →
      ∃ m : L, IsGreatest (Set.Icc x y ∩ C) m := Iff.rfl

/-- Well-foundedness density condition `(CL1½)` on `C : Set L`: every non-bottom element of `L` lies
above some element of `C`. -/
def IsCl1Half (C : Set L) : Prop := ∀ ⦃a : L⦄, a ≠ ⊥ → ∃ c ∈ C, c ≤ a
lemma isCl1Half_iff {C : Set L} : IsCl1Half C ↔ ∀ ⦃a : L⦄, a ≠ ⊥ → ∃ c ∈ C, c ≤ a := Iff.rfl

/-- Join-density condition `(CL2)` on `C : Set L`: every element of `L` is a supremum of a subset
of `C`. -/
def IsCl2 (C : Set L) : Prop := ∀ a : L, ∃ X ⊆ C, a = sSup X
lemma isCl2_iff {C : Set L} : IsCl2 C ↔ ∀ a : L, ∃ X ⊆ C, a = sSup X := Iff.rfl

/-- A subset `C` of a complete lattice `L` defines a *connection* in the sense of Serra when
`(CL0)`, `(CL1)`, and `(CL2)` hold. -/
def IsSerraConnection (C : Set L) : Prop := IsCl0 C ∧ IsCl1 C ∧ IsCl2 C
lemma isSerraConnection_iff {C : Set L} : IsSerraConnection C ↔ IsCl0 C ∧ IsCl1 C ∧ IsCl2 C :=
  Iff.rfl

/-- A subset `C` of a complete lattice `L` is a *typical connectivity* when `(CL1)` holds and
`⊥ ∉ C`. -/
def IsTypicalConnectivity (C : Set L) : Prop := IsCl1 C ∧ ¬ IsCl0 C
lemma isTypicalConnectivity_iff {C : Set L} : IsTypicalConnectivity C ↔ IsCl1 C ∧ ¬ IsCl0 C :=
  Iff.rfl

/-- A subset `C` of a complete lattice `L` is a *Serra connectivity* when it is a typical
connectivity satisfying `(CL2)`. -/
def IsSerraConnectivity (C : Set L) : Prop := IsTypicalConnectivity C ∧ IsCl2 C
lemma isSerraConnectivity_iff {C : Set L} :
    IsSerraConnectivity C ↔ IsTypicalConnectivity C ∧ IsCl2 C := Iff.rfl

/-! ### Section 3: Components, Kernels, Connectivity Adjunction, and Taxonomic Classes -/

/-- The set `𝓒(x)` of `C`-components of `x : L`: maximal elements of `{y ∈ C | y ≤ x}`. -/
def connComponents (C : Set L) (x : L) : Set L := {c : L | Maximal (fun y ↦ y ∈ C ∧ y ≤ x) c}
lemma connComponents_def (C : Set L) (x : L) :
    connComponents C x = {c : L | Maximal (fun y ↦ y ∈ C ∧ y ≤ x) c} := rfl
@[simp, grind =] lemma mem_connComponents_iff {C : Set L} {x c : L} :
    c ∈ connComponents C x ↔ Maximal (fun y ↦ y ∈ C ∧ y ≤ x) c := Iff.rfl

/-- Every `C`-component of `x` belongs to `C`. -/
lemma connComponents_subset (C : Set L) (x : L) : connComponents C x ⊆ C :=
  fun _ hc ↦ (mem_connComponents_iff.mp hc).prop.1

/-- Every `C`-component of `x` lies below `x`. -/
lemma connComponents_le {C : Set L} {x c : L} (hc : c ∈ connComponents C x) : c ≤ x :=
  (mem_connComponents_iff.mp hc).prop.2

@[simp] lemma connComponents_empty (x : L) : connComponents (∅ : Set L) x = ∅ := by
  ext c; simp [Maximal]

/-- The `C`-*kernel* `⋁ 𝓒(x)` of `x : L`, defined as the supremum of its `C`-components. -/
def connKernel (C : Set L) (x : L) : L := sSup (connComponents C x)
lemma connKernel_def (C : Set L) (x : L) : connKernel C x = sSup (connComponents C x) := rfl

/-- The `C`-kernel of `x` never exceeds `x`. -/
lemma connKernel_le (C : Set L) (x : L) : connKernel C x ≤ x :=
  sSup_le fun _ hc ↦ connComponents_le hc
@[simp] lemma connKernel_bot (C : Set L) : connKernel C ⊥ = ⊥ := le_bot_iff.mp (connKernel_le C ⊥)

/-- Candidate left Galois adjoint `𝓓(C) → L` mapping `D : Exterior ↥C` to `⋁ D` in `L`. -/
def connAdjLeft (C : Set L) (D : Exterior ↥C) : L := sSup D.toAmbientSet
lemma connAdjLeft_def (C : Set L) (D : Exterior ↥C) : connAdjLeft C D = sSup D.toAmbientSet := rfl
@[simp, grind =] lemma connAdjLeft_bot (C : Set L) : connAdjLeft C ⊥ = ⊥ := by
  rw [connAdjLeft_def, Exterior.toAmbientSet_bot, sSup_empty]
@[simp, grind =] lemma connAdjLeft_singleton (C : Set L) (c : ↥C) :
    connAdjLeft C (Exterior.singleton c) = (c : L) := by
  rw [connAdjLeft_def, Exterior.toAmbientSet_singleton, sSup_singleton]

/-- Monotonicity of `Order.connAdjLeft C : Exterior ↥C → L`. -/
lemma connAdjLeft_monotone (C : Set L) : Monotone (connAdjLeft C) := fun _ _ h ↦ by
  rw [connAdjLeft_def, connAdjLeft_def]
  exact sSup_le fun x hx ↦ let ⟨_, hy, hxy⟩ := Exterior.le_iff_toAmbientSet.mp h x hx
    hxy.trans (le_sSup hy)

/-- A subset `C` of a complete lattice `L` is a *preconnectivity* when `↥C` is a chainmail under
the induced partial order. -/
def IsPreconnectivity (C : Set L) : Prop := IsChainmail ↥C
lemma isPreconnectivity_iff {C : Set L} : IsPreconnectivity C ↔ IsChainmail ↥C := Iff.rfl

/-- A subset `C` of a complete lattice `L` is a *connectivity* when `C` is a subchainmail of `L`. -/
def IsConnectivity (C : Set L) : Prop := IsSubchainmail C
lemma isConnectivity_iff {C : Set L} : IsConnectivity C ↔ IsSubchainmail C := Iff.rfl

/-- Every connectivity in `L` is a preconnectivity in `L`. -/
theorem IsConnectivity.isPreconnectivity {C : Set L} (hC : IsConnectivity C) :
    IsPreconnectivity C := hC.isChainmail

/-- Separation axiom `(CL3)` on `C : Set L`: every totally mail-disconnected subset `D` of `C` is
recovered as the set of `C`-components of `⋁ D`. -/
def IsCl3 (C : Set L) : Prop :=
  ∀ D : Exterior ↥C, D.toAmbientSet = connComponents C (connAdjLeft C D)
lemma isCl3_iff {C : Set L} :
    IsCl3 C ↔ ∀ D : Exterior ↥C, D.toAmbientSet = connComponents C (connAdjLeft C D) := Iff.rfl

/-- A connectivity `C` in `L` is a *kernel connectivity* when `⊥ ∈ C` (`IsCl0 C`). -/
def IsKernelConnectivity (C : Set L) : Prop := IsConnectivity C ∧ IsCl0 C
lemma isKernelConnectivity_iff {C : Set L} : IsKernelConnectivity C ↔ IsConnectivity C ∧ IsCl0 C :=
  Iff.rfl

/-- A connectivity `C` in `L` is *well-founded* when `(CL1½)` (`IsCl1Half C`) holds. -/
def IsWellFoundedConnectivity (C : Set L) : Prop := IsConnectivity C ∧ IsCl1Half C
lemma isWellFoundedConnectivity_iff {C : Set L} :
    IsWellFoundedConnectivity C ↔ IsConnectivity C ∧ IsCl1Half C := Iff.rfl

/-- A connectivity `C` in `L` is *saturated* when `(CL2)` (`IsCl2 C`) holds. -/
def IsSaturatedConnectivity (C : Set L) : Prop := IsConnectivity C ∧ IsCl2 C
lemma isSaturatedConnectivity_iff {C : Set L} :
    IsSaturatedConnectivity C ↔ IsConnectivity C ∧ IsCl2 C := Iff.rfl

/-- A connectivity `C` in `L` is *separated* when `(CL3)` (`IsCl3 C`) holds. -/
def IsSeparatedConnectivity (C : Set L) : Prop := IsConnectivity C ∧ IsCl3 C
lemma isSeparatedConnectivity_iff {C : Set L} :
    IsSeparatedConnectivity C ↔ IsConnectivity C ∧ IsCl3 C := Iff.rfl

/-- A connectivity `C` in `L` is an *absolute connectivity* when the left Galois adjoint
`connAdjLeft C : Exterior ↥C → L` is an order isomorphism. -/
def IsAbsoluteConnectivity (C : Set L) : Prop :=
  IsConnectivity C ∧ ∃ e : Exterior ↥C ≃o L, ⇑e = connAdjLeft C
lemma isAbsoluteConnectivity_iff {C : Set L} :
    IsAbsoluteConnectivity C ↔ IsConnectivity C ∧ ∃ e : Exterior ↥C ≃o L, ⇑e = connAdjLeft C :=
  Iff.rfl

/-- Join-closure `Σ C` of `C` in `L`: the set of all suprema of subsets of `C`. -/
def sigmaSpan (C : Set L) : Set L := {x : L | ∃ S ⊆ C, x = sSup S}
lemma sigmaSpan_def (C : Set L) : sigmaSpan C = {x : L | ∃ S ⊆ C, x = sSup S} := rfl
@[simp, grind =] lemma mem_sigmaSpan_iff {C : Set L} {x : L} :
    x ∈ sigmaSpan C ↔ ∃ S ⊆ C, x = sSup S := Iff.rfl

/-- Every subset `C` is contained in `sigmaSpan C`. -/
lemma subset_sigmaSpan (C : Set L) : C ⊆ sigmaSpan C :=
  fun c hc ↦ ⟨{c}, Set.singleton_subset_iff.mpr hc, sSup_singleton.symm⟩
/-- The bottom element `⊥` always belongs to `sigmaSpan C`. -/
lemma bot_mem_sigmaSpan (C : Set L) : (⊥ : L) ∈ sigmaSpan C :=
  ⟨∅, Set.empty_subset C, sSup_empty.symm⟩

/-! ### Section 4: Conditions `(E1)`–`(E4)` and Absolutely Connected Elements -/

/-- Condition `(E1)` (disjoint binary join-primality) on `a : L`: `a ≠ ⊥`, and whenever `a ≤ x ⊔ y`
with `x ⊓ y = ⊥`, either `a ≤ x` or `a ≤ y`. -/
def IsCondE1 (a : L) : Prop := a ≠ ⊥ ∧ ∀ ⦃x y : L⦄, a ≤ x ⊔ y → x ⊓ y = ⊥ → a ≤ x ∨ a ≤ y
lemma isCondE1_iff {a : L} :
    IsCondE1 a ↔ a ≠ ⊥ ∧ ∀ ⦃x y : L⦄, a ≤ x ⊔ y → x ⊓ y = ⊥ → a ≤ x ∨ a ≤ y := Iff.rfl
@[simp] lemma not_isCondE1_bot : ¬ IsCondE1 (⊥ : L) := fun h ↦ h.1 rfl

/-- Condition `(E2)` (disjoint binary join-irreducibility) on `a : L`: `a ≠ ⊥`, and whenever
`x ⊓ y = ⊥` and `a = x ⊔ y`, either `x = a` or `y = a`. -/
def IsCondE2 (a : L) : Prop := a ≠ ⊥ ∧ ∀ ⦃x y : L⦄, x ⊓ y = ⊥ → a = x ⊔ y → x = a ∨ y = a
lemma isCondE2_iff {a : L} :
    IsCondE2 a ↔ a ≠ ⊥ ∧ ∀ ⦃x y : L⦄, x ⊓ y = ⊥ → a = x ⊔ y → x = a ∨ y = a := Iff.rfl
@[simp] lemma not_isCondE2_bot : ¬ IsCondE2 (⊥ : L) := fun h ↦ h.1 rfl

/-- Condition `(E3)` (disjoint complete join-irreducibility) on `a : L`: for every subset `S`
totally mail-disconnected in `L⁺`, `a = sSup S` implies `a ∈ S`. -/
def IsCondE3 (a : L) : Prop :=
  ∀ ⦃S : Set L⦄, IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S → a = sSup S → a ∈ S
lemma isCondE3_iff {a : L} :
    IsCondE3 a ↔
      ∀ ⦃S : Set L⦄, IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S → a = sSup S → a ∈ S := Iff.rfl
@[simp] lemma not_isCondE3_bot : ¬ IsCondE3 (⊥ : L) :=
  fun h ↦ h (isTotallyMailDisconnectedIn_empty _) sSup_empty.symm

/-- Condition `(E4)`: an element `a : L` is *absolutely connected* when for every subset `S` totally
mail-disconnected in `L⁺`, `a ≤ sSup S` implies `∃ s ∈ S, a ≤ s`. -/
def IsAbsolutelyConnected (a : L) : Prop :=
  ∀ ⦃S : Set L⦄, IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S → a ≤ sSup S → ∃ s ∈ S, a ≤ s
lemma isAbsolutelyConnected_iff {a : L} :
    IsAbsolutelyConnected a ↔
      ∀ ⦃S : Set L⦄, IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S → a ≤ sSup S →
        ∃ s ∈ S, a ≤ s := Iff.rfl
@[simp] lemma not_isAbsolutelyConnected_bot : ¬ IsAbsolutelyConnected (⊥ : L) :=
  fun h ↦ let ⟨_, hs, _⟩ := h (isTotallyMailDisconnectedIn_empty _) sSup_empty.ge; hs

/-- Every absolutely connected element is non-bottom. -/
lemma IsAbsolutelyConnected.ne_bot {a : L} (ha : IsAbsolutelyConnected a) : a ≠ ⊥ :=
  fun h ↦ not_isAbsolutelyConnected_bot (h ▸ ha)
end LatticeConnectivityAxioms

/-- The subset of all absolutely connected elements of a complete lattice `L`. -/
def absolutelyConnectedSet (L : Type*) [CompleteLattice L] : Set L :=
  {a : L | IsAbsolutelyConnected a}
lemma absolutelyConnectedSet_def (L : Type*) [CompleteLattice L] :
    absolutelyConnectedSet L = {a : L | IsAbsolutelyConnected a} := rfl

section AbsolutelyConnectedSetAPI
variable {L : Type*} [CompleteLattice L]
@[simp, grind =] lemma mem_absolutelyConnectedSet_iff {a : L} :
    a ∈ absolutelyConnectedSet L ↔ IsAbsolutelyConnected a := Iff.rfl
/-- `⊥` does not belong to `absolutelyConnectedSet L`. -/
lemma bot_notMem_absolutelyConnectedSet : (⊥ : L) ∉ absolutelyConnectedSet L :=
  not_isAbsolutelyConnected_bot
end AbsolutelyConnectedSetAPI

/-! ### Scoped CompleteLattice Instances on `Lattice.DiamondM3` and `PentagonN5` -/

section WitnessInstances

/-- Bounded-order structure on `Lattice.DiamondM3` with `⊥ = .bot` and `⊤ = .top`. -/
scoped instance instBoundedOrderDiamondM3 : BoundedOrder Lattice.DiamondM3 where
  bot := .bot; bot_le x := by cases x <;> decide
  top := .top; le_top x := by cases x <;> decide

/-- Complete-lattice structure on the five-element modular diamond lattice
`Lattice.DiamondM3`. -/
noncomputable scoped instance instCompleteLatticeDiamondM3 : CompleteLattice Lattice.DiamondM3 :=
  Fintype.toCompleteLattice Lattice.DiamondM3

/-- The underlying `Lattice` of `instCompleteLatticeDiamondM3` coincides definitionally with its
`Lattice` instance. -/
theorem diamondM3_instCompleteLattice_toLattice :
    instCompleteLatticeDiamondM3.toLattice = (inferInstance : Lattice Lattice.DiamondM3) := rfl

/-- Finite enumeration of the five elements of `PentagonN5`. -/
scoped instance instFintypePentagonN5 : Fintype PentagonN5 where
  elems := {.bot, .a, .b, .c, .top}
  complete := by rintro (_ | _ | _ | _ | _) <;> decide

/-- Decidable order relation `≤` on `PentagonN5`. -/
scoped instance instDecidableLEPentagonN5 :
    DecidableRel ((· ≤ ·) : PentagonN5 → PentagonN5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (PentagonN5.supFun x y = y))

/-- Decidable strict order relation `<` on `PentagonN5`. -/
scoped instance instDecidableLTPentagonN5 :
    DecidableRel ((· < ·) : PentagonN5 → PentagonN5 → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Bounded-order structure on `PentagonN5` with `⊥ = .bot` and `⊤ = .top`. -/
scoped instance instBoundedOrderPentagonN5 : BoundedOrder PentagonN5 where
  bot := .bot; bot_le x := by cases x <;> rfl
  top := .top; le_top x := by cases x <;> rfl

/-- Complete-lattice structure on the five-element non-modular pentagon lattice `PentagonN5`. -/
noncomputable scoped instance instCompleteLatticePentagonN5 : CompleteLattice PentagonN5 :=
  Fintype.toCompleteLattice PentagonN5

/-- The underlying `Lattice` of `instCompleteLatticePentagonN5` coincides definitionally with
`PentagonN5.instLattice`. -/
theorem pentagonN5_instCompleteLattice_toLattice :
    instCompleteLatticePentagonN5.toLattice = PentagonN5.instLattice := rfl

end WitnessInstances

/-! ### Section 5: Categories `JLat`, `Chm`, `Con` and Higher Poset Connectivity -/

section Categories
universe u

/-- Bundled object of the category `JLat` of complete lattices with arbitrary-join-preserving maps
(`sSupHom`). -/
structure JLat : Type (u + 1) where
  /-- Underlying complete-lattice carrier type. -/
  carrier : Type u
  /-- Complete-lattice typeclass instance on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]

attribute [instance] JLat.instCompleteLattice

namespace JLat
/-- Coercion of `JLat` objects to their underlying types. -/
instance instCoeSort : CoeSort JLat.{u} (Type u) := ⟨JLat.carrier⟩

/-- Bundles a complete lattice `L` as an object of `JLat`. -/
def of (L : Type u) [CompleteLattice L] : JLat.{u} := ⟨L⟩
@[simp] lemma coe_of (L : Type u) [CompleteLattice L] : (of L : Type u) = L := rfl

/-- Large-category structure on `JLat` with `Hom X Y := sSupHom X Y`. -/
instance instCategory : CategoryTheory.LargeCategory JLat.{u} where
  Hom X Y := sSupHom X Y; id X := sSupHom.id X; comp f g := g.comp f

/-- `FunLike` instance on `JLat` hom-types. -/
instance instFunLikeHom (X Y : JLat.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (sSupHom X Y) X Y)

/-- `sSupHomClass` instance on `JLat` hom-types. -/
instance instsSupHomClassHom (X Y : JLat.{u}) : sSupHomClass (X ⟶ Y) X Y :=
  inferInstanceAs (sSupHomClass (sSupHom X Y) X Y)

@[simp] lemma id_apply (X : JLat.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp] lemma comp_apply {X Y Z : JLat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
@[ext] lemma hom_ext {X Y : JLat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  sSupHom.ext h
end JLat

/-- A morphism of chainmails (or posets): a map preserving least upper bounds of mails. -/
@[ext]
structure ChmHom (α β : Type*) [PartialOrder α] [PartialOrder β] where
  /-- Underlying function of a chainmail morphism. -/
  toFun : α → β
  /-- Least upper bounds of mails in `α` map to least upper bounds in `β`. -/
  isLUB_image_of_isMail : ∀ ⦃M : Set α⦄, IsMail M → ∀ ⦃a : α⦄, IsLUB M a →
    IsLUB (toFun '' M) (toFun a)

namespace ChmHom
section HomAPI
variable {α β γ δ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ] [PartialOrder δ]

/-- `FunLike` instance on `Order.ChmHom`. -/
instance instFunLike : FunLike (ChmHom α β) α β where
  coe := ChmHom.toFun
  coe_injective _ _ h := ChmHom.ext h

@[simp] lemma toFun_eq_coe (f : ChmHom α β) : f.toFun = ⇑f := rfl
@[simp] lemma coe_mk (f : α → β) (hf) : ⇑(ChmHom.mk f hf) = f := rfl

/-- Every `ChmHom` is monotone, since `x ≤ y` makes `{x, y}` a mail with join `y`. -/
theorem monotone (f : ChmHom α β) : Monotone f := fun x y hxy ↦
  have hmail : IsMail ({x, y} : Set α) := isMail_pair_iff.mpr ⟨x, le_rfl, hxy⟩
  have hlub : IsLUB ({x, y} : Set α) y :=
    ⟨fun _ hz ↦ by rcases hz with rfl | rfl; exacts [hxy, le_rfl], fun _ hb ↦ hb (Or.inr rfl)⟩
  (f.isLUB_image_of_isMail hmail hlub).1 ⟨x, Or.inl rfl, rfl⟩

/-- `ChmHom` maps mails in `α` to mails in `β`. -/
lemma isMail_image (f : ChmHom α β) {M : Set α} (hM : IsMail M) : IsMail (f '' M) :=
  let ⟨hne, b, hb⟩ := isMail_iff.mp hM
  isMail_iff.mpr ⟨hne.image f, f b, by rintro _ ⟨x, hx, rfl⟩; exact f.monotone (hb x hx)⟩

variable (α) in
/-- Identity chainmail morphism on `α`. -/
protected def id : ChmHom α α where
  toFun := _root_.id
  isLUB_image_of_isMail := fun _ _ _ ha ↦ by simpa using ha

@[simp] lemma id_apply (x : α) : ChmHom.id α x = x := rfl

/-- Composition of chainmail morphisms. -/
def comp (g : ChmHom β γ) (f : ChmHom α β) : ChmHom α γ where
  toFun := g ∘ f
  isLUB_image_of_isMail := fun _ hM _ ha ↦ by
    rw [Set.image_comp]
    exact g.isLUB_image_of_isMail (f.isMail_image hM) (f.isLUB_image_of_isMail hM ha)

@[simp] lemma comp_apply (g : ChmHom β γ) (f : ChmHom α β) (x : α) : g.comp f x = g (f x) := rfl
@[simp] lemma comp_id (f : ChmHom α β) : f.comp (ChmHom.id α) = f := by ext; rfl
@[simp] lemma id_comp (f : ChmHom α β) : (ChmHom.id β).comp f = f := by ext; rfl

/-- Associativity of `ChmHom.comp`. -/
lemma comp_assoc (h : ChmHom γ δ) (g : ChmHom β γ) (f : ChmHom α β) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl
end HomAPI
end ChmHom

/-- Bundled object of the category `Chm` of chainmails and mail-join-preserving morphisms. -/
structure Chm : Type (u + 1) where
  /-- Underlying chainmail carrier type. -/
  carrier : Type u
  /-- Partial-order structure on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- Chainmail axiom on `carrier`. -/
  [instIsChainmail : IsChainmail carrier]

attribute [instance] Chm.instPartialOrder Chm.instIsChainmail

namespace Chm
/-- Coercion of `Chm` objects to their underlying types. -/
instance instCoeSort : CoeSort Chm.{u} (Type u) := ⟨Chm.carrier⟩

/-- Bundles a chainmail `P` as an object of `Chm`. -/
def of (P : Type u) [PartialOrder P] [IsChainmail P] : Chm.{u} := ⟨P⟩
@[simp] lemma coe_of (P : Type u) [PartialOrder P] [IsChainmail P] : (of P : Type u) = P := rfl

/-- Large-category structure on `Chm` with `Hom X Y := ChmHom X Y`. -/
instance instCategory : CategoryTheory.LargeCategory Chm.{u} where
  Hom X Y := ChmHom X Y; id X := ChmHom.id X; comp f g := g.comp f

/-- `FunLike` instance on `Chm` hom-types. -/
instance instFunLikeHom (X Y : Chm.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (ChmHom X Y) X Y)

@[simp] lemma id_apply (X : Chm.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp] lemma comp_apply {X Y Z : Chm.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
@[ext] lemma hom_ext {X Y : Chm.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ChmHom.ext (funext h)
end Chm

/-- A morphism `(L, C) → (L', C')` of connectivity lattices: an arbitrary-join-preserving map
(`sSupHom L L'`) sending `C` into `C'`. -/
@[ext]
structure ConHom {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    (C : Set L) (C' : Set L') where
  /-- Underlying `sSup`-preserving homomorphism `L → L'`. -/
  toSupHom : sSupHom L L'
  /-- Connected elements of `C` map into `C'`. -/
  mapsTo : Set.MapsTo toSupHom C C'

namespace ConHom
section HomAPI
variable {L L' L'' : Type*} [CompleteLattice L] [CompleteLattice L'] [CompleteLattice L'']
  {C : Set L} {C' : Set L'} {C'' : Set L''}

/-- `FunLike` instance on `Order.ConHom`. -/
instance instFunLike : FunLike (ConHom C C') L L' where
  coe f := ⇑f.toSupHom
  coe_injective _ _ h := ConHom.ext (DFunLike.coe_injective h)

/-- `sSupHomClass` instance on `Order.ConHom`. -/
instance instsSupHomClass : sSupHomClass (ConHom C C') L L' where
  map_sSup f := map_sSup f.toSupHom

@[simp] lemma coe_toSupHom (f : ConHom C C') : ⇑f.toSupHom = ⇑f := rfl
@[simp] lemma coe_mk (f : sSupHom L L') (hf) : ⇑(ConHom.mk (C := C) (C' := C') f hf) = ⇑f := rfl

/-- Connected elements of `C` map into `C'` under `f : ConHom C C'`. -/
lemma map_mem (f : ConHom C C') {c : L} (hc : c ∈ C) : f c ∈ C' := f.mapsTo hc

/-- Identity connectivity-lattice morphism on `(L, C)`. -/
protected def id (C : Set L) : ConHom C C where
  toSupHom := sSupHom.id L; mapsTo := Set.mapsTo_id C
@[simp] lemma id_apply (C : Set L) (x : L) : ConHom.id C x = x := rfl

/-- Composition of connectivity-lattice morphisms. -/
def comp (g : ConHom C' C'') (f : ConHom C C') : ConHom C C'' where
  toSupHom := g.toSupHom.comp f.toSupHom; mapsTo := g.mapsTo.comp f.mapsTo
@[simp] lemma comp_apply (g : ConHom C' C'') (f : ConHom C C') (x : L) : g.comp f x = g (f x) := rfl
@[simp] lemma comp_id (f : ConHom C C') : f.comp (ConHom.id C) = f := by ext; rfl
@[simp] lemma id_comp (f : ConHom C C') : (ConHom.id C').comp f = f := by ext; rfl
end HomAPI
end ConHom

/-- Bundled object of the category `Con` of connectivity lattices `(L, C)`. -/
structure Con : Type (u + 1) where
  /-- Underlying complete-lattice carrier type. -/
  carrier : Type u
  /-- Complete-lattice structure on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]
  /-- Distinguished subset of connected elements in `carrier`. -/
  conn : Set carrier
  /-- Proof that `conn` is a connectivity (`IsConnectivity conn`) in `carrier`. -/
  isConnectivity : IsConnectivity conn

attribute [instance] Con.instCompleteLattice

namespace Con
/-- Coercion of `Con` objects to their underlying complete-lattice carriers. -/
instance instCoeSort : CoeSort Con.{u} (Type u) := ⟨Con.carrier⟩

/-- Bundles a connectivity lattice `(L, C)` as an object of `Con`. -/
def of (L : Type u) [CompleteLattice L] (C : Set L) (hC : IsConnectivity C) : Con.{u} :=
  ⟨L, C, hC⟩
@[simp] lemma coe_of (L : Type u) [CompleteLattice L] (C : Set L) (hC : IsConnectivity C) :
    (of L C hC : Type u) = L := rfl
@[simp] lemma conn_of (L : Type u) [CompleteLattice L] (C : Set L) (hC : IsConnectivity C) :
    (of L C hC).conn = C := rfl

/-- Large-category structure on `Con` with `Hom X Y := ConHom X.conn Y.conn`. -/
instance instCategory : CategoryTheory.LargeCategory Con.{u} where
  Hom X Y := ConHom X.conn Y.conn; id X := ConHom.id X.conn; comp f g := g.comp f

/-- `FunLike` instance on `Con` hom-types. -/
instance instFunLikeHom (X Y : Con.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (ConHom X.conn Y.conn) X Y)

/-- `sSupHomClass` instance on `Con` hom-types. -/
instance instsSupHomClassHom (X Y : Con.{u}) : sSupHomClass (X ⟶ Y) X Y :=
  inferInstanceAs (sSupHomClass (ConHom X.conn Y.conn) X Y)

@[simp] lemma id_apply (X : Con.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp] lemma comp_apply {X Y Z : Con.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl
@[ext] lemma hom_ext {X Y : Con.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConHom.ext (sSupHom.ext h)
end Con
end Categories

section HigherConnectivity
variable {P : Type*} [PartialOrder P]

/-- A pair `(x, B)` in a poset `P` is a *sink* when every `b ∈ B` satisfies `b ≤ x`. -/
def IsPosetSink (x : P) (B : Set P) : Prop := ∀ ⦃b⦄, b ∈ B → b ≤ x
@[simp, grind =] lemma isPosetSink_iff {x : P} {B : Set P} :
    IsPosetSink x B ↔ ∀ ⦃b⦄, b ∈ B → b ≤ x := Iff.rfl

/-- An element `c : P` is *orthogonal* to `(x, B)` when `c ≤ x` iff `c ≤ b` for a unique `b ∈ B`. -/
def IsSinkOrthogonal (c x : P) (B : Set P) : Prop := c ≤ x ↔ ∃! b, b ∈ B ∧ c ≤ b
lemma isSinkOrthogonal_iff {c x : P} {B : Set P} :
    IsSinkOrthogonal c x B ↔ (c ≤ x ↔ ∃! b, b ∈ B ∧ c ≤ b) := Iff.rfl

/-- A subset `C` of a poset `P` is *multicoreflective* in `P` when every `x : P` admits a sink
`(x, B)` with `B ⊆ C` to which every `c ∈ C` is orthogonal. -/
def IsMulticoreflective (C : Set P) : Prop :=
  ∀ x : P, ∃ B : Set P, B ⊆ C ∧ IsPosetSink x B ∧ ∀ c ∈ C, IsSinkOrthogonal c x B
lemma isMulticoreflective_iff {C : Set P} :
    IsMulticoreflective C ↔
      ∀ x : P, ∃ B : Set P, B ⊆ C ∧ IsPosetSink x B ∧ ∀ c ∈ C, IsSinkOrthogonal c x B := Iff.rfl

/-- An element `x : P` is a *local join* of `X : Set P` when `x` is an upper bound of `X` and `x`
is the least upper bound of `X` inside `{u : P | u ≤ y}` for every `y ≥ x`. -/
def IsLocalJoin (X : Set P) (x : P) : Prop :=
  (∀ ⦃z⦄, z ∈ X → z ≤ x) ∧
    ∀ ⦃y : P⦄, x ≤ y → ∀ ⦃u : P⦄, u ≤ y → (∀ ⦃z⦄, z ∈ X → z ≤ u) → x ≤ u
lemma isLocalJoin_iff {X : Set P} {x : P} :
    IsLocalJoin X x ↔ (∀ ⦃z⦄, z ∈ X → z ≤ x) ∧
      ∀ ⦃y : P⦄, x ≤ y → ∀ ⦃u : P⦄, u ≤ y → (∀ ⦃z⦄, z ∈ X → z ≤ u) → x ≤ u := Iff.rfl

/-- Every global join (`IsLUB`) in a poset is a local join. -/
lemma IsLUB.isLocalJoin {X : Set P} {x : P} (h : IsLUB X x) : IsLocalJoin X x :=
  ⟨fun _ hz ↦ h.1 hz, fun _ _ _ _ hu ↦ h.2 fun _ hz ↦ hu hz⟩
end HigherConnectivity

section LocalJoinOrderTop
variable {P : Type*} [PartialOrder P] [OrderTop P]

/-- In a poset with a top element, local joins coincide with global joins (`IsLUB`). -/
theorem isLocalJoin_iff_isLUB {X : Set P} {x : P} : IsLocalJoin X x ↔ IsLUB X x :=
  ⟨fun h ↦ ⟨fun _ hz ↦ h.1 hz, fun _ hu ↦ h.2 le_top le_top fun _ hz ↦ hu hz⟩, IsLUB.isLocalJoin⟩
end LocalJoinOrderTop

/-! ### Canonical Finite Witness Carriers -/

/-- Seven-element connected chainmail witnessing non-representability by connectivity spaces and
non-distributivity of its 11-element exterior lattice (`e1 < e2 < e5 < e7`, `e1 < e3 < e5`,
`e3 < e6 < e7`, `e4 < e5`, `e4 < e6`). -/
inductive SevenElemChainmail : Type
  | e1 | e2 | e3 | e4 | e5 | e6 | e7
  deriving DecidableEq

namespace SevenElemChainmail
/-- Finite enumeration of `SevenElemChainmail`. -/
instance instFintype : Fintype SevenElemChainmail where
  elems := {.e1, .e2, .e3, .e4, .e5, .e6, .e7}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _) <;> decide

/-- `SevenElemChainmail` is nontrivial. -/
instance instNontrivial : Nontrivial SevenElemChainmail := ⟨⟨.e1, .e7, by decide⟩⟩

/-- Boolean order predicate on `SevenElemChainmail`. -/
def leBool : SevenElemChainmail → SevenElemChainmail → Bool
  | .e1, .e4 => false | .e1, _ => true
  | .e2, .e2 | .e2, .e5 | .e2, .e7 => true
  | .e3, .e3 | .e3, .e5 | .e3, .e6 | .e3, .e7 => true
  | .e4, .e4 | .e4, .e5 | .e4, .e6 | .e4, .e7 => true
  | .e5, .e5 | .e5, .e7 | .e6, .e6 | .e6, .e7 | .e7, .e7 => true
  | _, _ => false

/-- Partial-order structure on `SevenElemChainmail`. -/
instance instPartialOrder : PartialOrder SevenElemChainmail where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

lemma le_def (x y : SevenElemChainmail) : (x ≤ y) ↔ leBool x y = true := Iff.rfl

/-- Decidable order relation `≤` on `SevenElemChainmail`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : SevenElemChainmail → SevenElemChainmail → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidable strict order relation `<` on `SevenElemChainmail`. -/
instance instDecidableLT :
    DecidableRel ((· < ·) : SevenElemChainmail → SevenElemChainmail → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

@[simp] lemma card : Fintype.card SevenElemChainmail = 7 := rfl
end SevenElemChainmail

/-- Six-element complete lattice (`n1 < n2 < n3 < n5 < n6` and `n2 < n4 < n5`) whose hollow-node
subset `hollowSet = {n2, n3, n4, n6}` is a saturated preconnectivity failing `IsSubchainmail`. -/
inductive SixElemPreconnLattice : Type
  | n1 | n2 | n3 | n4 | n5 | n6
  deriving DecidableEq

namespace SixElemPreconnLattice
/-- Finite enumeration of `SixElemPreconnLattice`. -/
instance instFintype : Fintype SixElemPreconnLattice where
  elems := {.n1, .n2, .n3, .n4, .n5, .n6}
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> decide

/-- `SixElemPreconnLattice` is nontrivial. -/
instance instNontrivial : Nontrivial SixElemPreconnLattice := ⟨⟨.n1, .n6, by decide⟩⟩

/-- Binary join operation on `SixElemPreconnLattice`. -/
def supFun : SixElemPreconnLattice → SixElemPreconnLattice → SixElemPreconnLattice
  | .n1, x | x, .n1 | .n2, x | x, .n2 => x
  | .n6, _ | _, .n6 => .n6
  | .n5, _ | _, .n5 | .n3, .n4 | .n4, .n3 => .n5
  | .n3, .n3 => .n3 | .n4, .n4 => .n4

/-- Lattice structure on `SixElemPreconnLattice`. -/
instance instLattice : Lattice SixElemPreconnLattice where
  sup := supFun
  inf a b := match a, b with
    | .n6, x | x, .n6 | .n5, x | x, .n5 => x
    | .n1, _ | _, .n1 => .n1
    | .n2, _ | _, .n2 | .n3, .n4 | .n4, .n3 => .n2
    | .n3, .n3 => .n3 | .n4, .n4 => .n4
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

lemma le_def (x y : SixElemPreconnLattice) : (x ≤ y) ↔ supFun x y = y := Iff.rfl

/-- Decidable order relation `≤` on `SixElemPreconnLattice`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : SixElemPreconnLattice → SixElemPreconnLattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (supFun x y = y))

/-- Decidable strict order relation `<` on `SixElemPreconnLattice`. -/
instance instDecidableLT :
    DecidableRel ((· < ·) : SixElemPreconnLattice → SixElemPreconnLattice → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Bounded-order structure on `SixElemPreconnLattice` with `⊥ = .n1` and `⊤ = .n6`. -/
instance instBoundedOrder : BoundedOrder SixElemPreconnLattice where
  bot := .n1; bot_le x := by cases x <;> rfl
  top := .n6; le_top x := by cases x <;> rfl

/-- Complete-lattice structure on `SixElemPreconnLattice`. -/
noncomputable instance instCompleteLattice : CompleteLattice SixElemPreconnLattice :=
  Fintype.toCompleteLattice SixElemPreconnLattice

/-- Hollow-node subset `{n2, n3, n4, n6}` of `SixElemPreconnLattice`. -/
def hollowSet : Set SixElemPreconnLattice := {.n2, .n3, .n4, .n6}
lemma hollowSet_def : hollowSet = ({.n2, .n3, .n4, .n6} : Set SixElemPreconnLattice) := rfl
@[simp, grind =] lemma mem_hollowSet_iff {x : SixElemPreconnLattice} :
    x ∈ hollowSet ↔ x = .n2 ∨ x = .n3 ∨ x = .n4 ∨ x = .n6 := by simp [hollowSet_def]
end SixElemPreconnLattice

/-- Seven-element poset witnessing higher-connectivity local-join phenomena (`p0 < a1, a2`,
`a1, a2 < x1`, `a1, a2 < b1, b2`, and `b1, b2 < py`). -/
inductive SevenElemLocalJoinPoset : Type
  | p0 | a1 | a2 | x1 | b1 | b2 | py
  deriving DecidableEq

namespace SevenElemLocalJoinPoset
/-- Finite enumeration of `SevenElemLocalJoinPoset`. -/
instance instFintype : Fintype SevenElemLocalJoinPoset where
  elems := {.p0, .a1, .a2, .x1, .b1, .b2, .py}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _) <;> decide

/-- `SevenElemLocalJoinPoset` is nontrivial. -/
instance instNontrivial : Nontrivial SevenElemLocalJoinPoset := ⟨⟨.p0, .py, by decide⟩⟩

/-- Boolean order predicate on `SevenElemLocalJoinPoset`. -/
def leBool : SevenElemLocalJoinPoset → SevenElemLocalJoinPoset → Bool
  | .p0, _ => true
  | .a1, .a1 | .a1, .x1 | .a1, .b1 | .a1, .b2 | .a1, .py => true
  | .a2, .a2 | .a2, .x1 | .a2, .b1 | .a2, .b2 | .a2, .py => true
  | .x1, .x1 | .b1, .b1 | .b1, .py | .b2, .b2 | .b2, .py | .py, .py => true
  | _, _ => false

/-- Partial-order structure on `SevenElemLocalJoinPoset`. -/
instance instPartialOrder : PartialOrder SevenElemLocalJoinPoset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

lemma le_def (x y : SevenElemLocalJoinPoset) : (x ≤ y) ↔ leBool x y = true := Iff.rfl

/-- Decidable order relation `≤` on `SevenElemLocalJoinPoset`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : SevenElemLocalJoinPoset → SevenElemLocalJoinPoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidable strict order relation `<` on `SevenElemLocalJoinPoset`. -/
instance instDecidableLT :
    DecidableRel ((· < ·) : SevenElemLocalJoinPoset → SevenElemLocalJoinPoset → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Distinguished subset `subC = {p0, a1, a2, x1}` of `SevenElemLocalJoinPoset`. -/
def subC : Set SevenElemLocalJoinPoset := {.p0, .a1, .a2, .x1}
lemma subC_def : subC = ({.p0, .a1, .a2, .x1} : Set SevenElemLocalJoinPoset) := rfl
@[simp, grind =] lemma mem_subC_iff {x : SevenElemLocalJoinPoset} :
    x ∈ subC ↔ x = .p0 ∨ x = .a1 ∨ x = .a2 ∨ x = .x1 := by simp [subC_def]
end SevenElemLocalJoinPoset

end Papers.arxiv_2501_19226
