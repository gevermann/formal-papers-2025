module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Meyer, "The nature of loops in
   programming", arXiv:2504.08126, https://arxiv.org/abs/2504.08126. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Basic
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.Domain
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Relation.Termination
public import Mathlib.Logic.Relation

import Mathlib.Data.Set.Basic

/-!
# Core Definitions for Noetherian Relations and Loops

This module defines the relational framework of Bertrand Meyer, *"The nature of loops in
programming"* (`arXiv:2504.08126`), Sections 2 and 3.1–3.4, built directly on canonical
`Mathlib.Logic.Relation` and `Cslib.Foundations.Relation` primitives.

## Main definitions

- `Papers.arxiv_2504_08126.domRestrict`: domain restriction `C : r` of a relation `r` to a
  subset `C` (§2).
- `Papers.arxiv_2504_08126.IsNoetherian`: Noetherian (well-founded / terminating) relation,
  reusing `Relation.Terminating` (§3.1).
- `Papers.arxiv_2504_08126.IsNoetherianOrder`: strict order that is Noetherian (§3.2).
- `Papers.arxiv_2504_08126.IsMinimum`: minimum (normal form) of a relation, reusing
  `Relation.Normal` (§3.1).
- `Papers.arxiv_2504_08126.IsDeterministic`: partial-functional relation (§2).
- `Papers.arxiv_2504_08126.IsFinitary`: relation with finitary reflexive transitive closure
  (§3.3).
- `Papers.arxiv_2504_08126.limit`: the limit `r·` linking each state to all minima reachable
  from it under `r*` (§3.3).
- `Papers.arxiv_2504_08126.IsSeed`: subrelation `r ≤ s` having the same domain as `s` (§3.3).
- `Papers.arxiv_2504_08126.loopRel`: relational loop semantics `i ; b·` (§3.4).
- `Papers.arxiv_2504_08126.NoetherianLoop`: the four-ingredient loop specification `(X, >, i, b)`
  of §3.4.
-/

public section

namespace Papers.arxiv_2504_08126

universe u

variable {α : Type u}

/-- Domain restriction `C : r` of a relation `r` to a subset `C` of its domain (§2). -/
def domRestrict (C : Set α) (r : α → α → Prop) : α → α → Prop :=
  fun a b ↦ a ∈ C ∧ r a b

/-- Membership characterization of domain restriction `C : r`. -/
theorem domRestrict_iff {C : Set α} {r : α → α → Prop} {a b : α} :
    domRestrict C r a b ↔ a ∈ C ∧ r a b :=
  Iff.rfl

/-- Domain restriction yields a subrelation of the original relation. -/
theorem domRestrict_le (C : Set α) (r : α → α → Prop) : domRestrict C r ≤ r :=
  fun _ _ h ↦ h.2

/-- The domain of `C : r` is `C ∩ dom r`. -/
theorem dom_domRestrict (C : Set α) (r : α → α → Prop) :
    Relation.dom (domRestrict C r) = C ∩ Relation.dom r := by
  ext a
  constructor
  · rintro ⟨b, ha, hab⟩
    exact ⟨ha, b, hab⟩
  · rintro ⟨ha, b, hab⟩
    exact ⟨b, ha, hab⟩

/-- Restricting a relation to its own domain leaves it unchanged. -/
theorem domRestrict_dom (r : α → α → Prop) : domRestrict (Relation.dom r) r = r := by
  ext a b
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨b, h⟩, h⟩⟩

/-- A relation `r` is Noetherian (well-founded) if it admits no infinite descending chain
`s₀ > s₁ > ...` (§3.1). Directly reuses `Cslib`'s `Relation.Terminating`. -/
abbrev IsNoetherian (r : α → α → Prop) : Prop :=
  Relation.Terminating r

/-- A Noetherian order is an irreflexive, transitive, Noetherian relation (§3.2). -/
def IsNoetherianOrder (r : α → α → Prop) : Prop :=
  IsStrictOrder α r ∧ IsNoetherian r

/-- Unfolding characterization of `IsNoetherianOrder`. -/
theorem isNoetherianOrder_iff {r : α → α → Prop} :
    IsNoetherianOrder r ↔ IsStrictOrder α r ∧ IsNoetherian r :=
  Iff.rfl

/-- Strict-order component of a `NoetherianOrder`. -/
theorem IsNoetherianOrder.strict {r : α → α → Prop} (h : IsNoetherianOrder r) :
    IsStrictOrder α r :=
  h.1

/-- Noetherian component of a `NoetherianOrder`. -/
theorem IsNoetherianOrder.noetherian {r : α → α → Prop} (h : IsNoetherianOrder r) :
    IsNoetherian r :=
  h.2

/-- A minimum of `r` is an element not in `dom r`, equivalently `r(a) = ∅` (§3.1).
Directly reuses `Cslib`'s `Relation.Normal`. -/
abbrev IsMinimum (r : α → α → Prop) (a : α) : Prop :=
  Relation.Normal r a

/-- A relation is deterministic (a partial function) if each element has at most one successor
(§2). -/
def IsDeterministic (r : α → α → Prop) : Prop :=
  ∀ a, (Relation.successors r a).Subsingleton

/-- Characterization of determinism as functional uniqueness of successors. -/
theorem isDeterministic_iff {r : α → α → Prop} :
    IsDeterministic r ↔ ∀ a b₁ b₂, r a b₁ → r a b₂ → b₁ = b₂ :=
  ⟨fun h a _ _ h₁ h₂ ↦ h a h₁ h₂, fun h a _ h₁ _ h₂ ↦ h a _ _ h₁ h₂⟩

/-- A relation `r` is finitary (has finitary closure) if for every `a` there exists `M : ℕ`
such that `r*(a) = ⋃_{0 ≤ i ≤ M} r^i(a)` (§3.3). -/
def IsFinitary (r : α → α → Prop) : Prop :=
  ∀ a, ∃ M : ℕ, ∀ b, Relation.ReflTransGen r a b ↔ Relation.RelatesWithinSteps r a b M

/-- Characterization of `IsFinitary`. -/
theorem isFinitary_iff {r : α → α → Prop} :
    IsFinitary r ↔
      ∀ a, ∃ M : ℕ, ∀ b, Relation.ReflTransGen r a b ↔ Relation.RelatesWithinSteps r a b M :=
  Iff.rfl

/-- The limit `r·` of a relation `r`, relating `a` to every minimum `m` reachable from `a` via
`r*` (§3.3). This repairs the paper's `r^{M(a)}(a)` formula so that it is well-defined for all
Noetherian relations and captures all reachable minima even across paths of unequal length. -/
def limit (r : α → α → Prop) (a m : α) : Prop :=
  Relation.ReflTransGen r a m ∧ IsMinimum r m

/-- Characterization of the limit relation `r·`. -/
theorem limit_iff {r : α → α → Prop} {a m : α} :
    limit r a m ↔ Relation.ReflTransGen r a m ∧ IsMinimum r m :=
  Iff.rfl

/-- Every pair in `r·` lies in `r*`. -/
theorem limit_le_reflTransGen (r : α → α → Prop) : limit r ≤ Relation.ReflTransGen r :=
  fun _ _ h ↦ h.1

/-- Every element produced by `r·` is a minimum of `r`. -/
theorem limit_isMinimum {r : α → α → Prop} {a m : α} (h : limit r a m) : IsMinimum r m :=
  h.2

/-- A relation `r` is a seed of `s` if `r ⊆ s` and `dom r = dom s` (§3.3). -/
def IsSeed (r s : α → α → Prop) : Prop :=
  r ≤ s ∧ Relation.dom r = Relation.dom s

/-- Characterization of `IsSeed`. -/
theorem isSeed_iff {r s : α → α → Prop} :
    IsSeed r s ↔ r ≤ s ∧ Relation.dom r = Relation.dom s :=
  Iff.rfl

/-- Subrelation component of `IsSeed`. -/
theorem IsSeed.le {r s : α → α → Prop} (h : IsSeed r s) : r ≤ s :=
  h.1

/-- Domain-equality component of `IsSeed`. -/
theorem IsSeed.dom_eq {r s : α → α → Prop} (h : IsSeed r s) :
    Relation.dom r = Relation.dom s :=
  h.2

/-- Reflexivity of the seed relation. -/
theorem isSeed_refl (r : α → α → Prop) : IsSeed r r :=
  ⟨le_rfl, rfl⟩

/-- Transitivity of the seed relation. -/
theorem IsSeed.trans {r s t : α → α → Prop} (hrs : IsSeed r s) (hst : IsSeed s t) :
    IsSeed r t :=
  ⟨hrs.1.trans hst.1, hrs.2.trans hst.2⟩

/-- Relational semantics of a loop `i ; b·` (§3.4). -/
def loopRel (i b : α → α → Prop) : α → α → Prop :=
  Relation.Comp i (limit b)

/-- Characterization of `loopRel i b`. -/
theorem loopRel_iff {i b : α → α → Prop} {a m : α} :
    loopRel i b a m ↔ ∃ x, i a x ∧ limit b x m :=
  Iff.rfl

/-- Convert a set of pairs `R : Set (α × α)` (Meyer's set-of-pairs representation of a relation,
§2) into a curried binary relation `α → α → Prop`. -/
abbrev pairRel (R : Set (α × α)) (a b : α) : Prop :=
  (a, b) ∈ R

/-- The four-ingredient specification of a loop from §3.4: a nonempty state subset `domain` (`X`),
a Noetherian strict order `order` (`>`) supported on `domain`, an initialization `init` (`i`) with
range inside `domain`, and a body `body` (`b`) that is a seed of `order`, each represented as a
set of state pairs `Set (S × S)` following §2. -/
structure NoetherianLoop (S : Type u) where
  /-- The invariant subset `X` of the state space `S`. -/
  domain : Set S
  /-- The invariant subset `X` is nonempty. -/
  domain_nonempty : domain.Nonempty
  /-- The Noetherian strict order `>` on `X` (as a set of pairs). -/
  order : Set (S × S)
  /-- The order `>` relates only elements of `X`. -/
  order_mem : ∀ ⦃a b⦄, pairRel order a b → a ∈ domain ∧ b ∈ domain
  /-- The order `>` is a strict partial order (irreflexive and transitive). -/
  order_strict : IsStrictOrder S (pairRel order)
  /-- The order `>` is Noetherian (well-founded). -/
  order_noetherian : IsNoetherian (pairRel order)
  /-- The initialization relation `i` (as a set of pairs). -/
  init : Set (S × S)
  /-- The range of `i` is contained in `X`. -/
  init_cod : Relation.cod (pairRel init) ⊆ domain
  /-- The loop body relation `b` (as a set of pairs). -/
  body : Set (S × S)
  /-- The loop body `b` is a seed of `>`. -/
  body_seed : IsSeed (pairRel body) (pairRel order)

namespace NoetherianLoop

/-- The curried strict order relation `>` of a `NoetherianLoop`. -/
abbrev orderRel {S : Type u} (L : NoetherianLoop S) : S → S → Prop :=
  pairRel L.order

/-- The curried initialization relation `i` of a `NoetherianLoop`. -/
abbrev initRel {S : Type u} (L : NoetherianLoop S) : S → S → Prop :=
  pairRel L.init

/-- The curried loop body relation `b` of a `NoetherianLoop`. -/
abbrev bodyRel {S : Type u} (L : NoetherianLoop S) : S → S → Prop :=
  pairRel L.body

/-- The loop relation `i ; b·` defined by a `NoetherianLoop` (§3.4). -/
def rel {S : Type u} (L : NoetherianLoop S) : S → S → Prop :=
  loopRel L.initRel L.bodyRel

/-- Characterization of `NoetherianLoop.rel`. -/
theorem rel_iff {S : Type u} (L : NoetherianLoop S) {a m : S} :
    L.rel a m ↔ ∃ x, L.initRel a x ∧ limit L.bodyRel x m :=
  Iff.rfl

/-- The exit condition `C = X \ dom b` of a `NoetherianLoop`, characterizing states in `X` where
the body can no longer execute (§3.4). -/
def exitCond {S : Type u} (L : NoetherianLoop S) : Set S :=
  {x | x ∈ L.domain ∧ x ∉ Relation.dom L.bodyRel}

/-- The continuation condition `C' = dom b` of a `NoetherianLoop` (§2, §3.4). -/
def contCond {S : Type u} (L : NoetherianLoop S) : Set S :=
  Relation.dom L.bodyRel

/-- Equation lemma identifying `L.contCond` with `Relation.dom L.bodyRel`. -/
theorem contCond_eq {S : Type u} (L : NoetherianLoop S) :
    L.contCond = Relation.dom L.bodyRel := by
  rfl

/-- Characterization of `NoetherianLoop.exitCond`. -/
theorem mem_exitCond_iff {S : Type u} (L : NoetherianLoop S) {x : S} :
    x ∈ L.exitCond ↔ x ∈ L.domain ∧ IsMinimum L.bodyRel x :=
  Iff.rfl

/-- Characterization of `NoetherianLoop.contCond`. -/
theorem mem_contCond_iff {S : Type u} (L : NoetherianLoop S) {x : S} :
    x ∈ L.contCond ↔ x ∈ Relation.dom L.bodyRel :=
  Iff.rfl

/-- The loop body preserves membership in `L.domain`. -/
theorem body_mem {S : Type u} (L : NoetherianLoop S) {a b : S} (h : L.bodyRel a b) :
    a ∈ L.domain ∧ b ∈ L.domain :=
  L.order_mem (L.body_seed.1 a b h)

/-- Multi-step body execution preserves membership in `L.domain`. -/
theorem reflTransGen_body_mem {S : Type u} (L : NoetherianLoop S) {a b : S}
    (ha : a ∈ L.domain) (h : Relation.ReflTransGen L.bodyRel a b) : b ∈ L.domain := by
  induction h with
  | refl => exact ha
  | tail _ hstep _ => exact (L.body_mem hstep).2

/-- A state in `L.domain` satisfies the exit condition iff it is a minimum of `L.orderRel`. -/
theorem mem_exitCond_iff_isMinimum_order {S : Type u} (L : NoetherianLoop S) {x : S} :
    x ∈ L.exitCond ↔ x ∈ L.domain ∧ IsMinimum L.orderRel x := by
  have hdom : x ∈ Relation.dom L.bodyRel ↔ x ∈ Relation.dom L.orderRel := by
    rw [L.body_seed.2]
  have h1 : IsMinimum L.bodyRel x ↔ ∀ y, ¬ L.bodyRel x y := Relation.normal_iff L.bodyRel x
  have h2 : IsMinimum L.orderRel x ↔ ∀ y, ¬ L.orderRel x y := Relation.normal_iff L.orderRel x
  rw [mem_exitCond_iff, h1, h2]
  have hiff : (∀ y, ¬ L.bodyRel x y) ↔ (∀ y, ¬ L.orderRel x y) := by
    simpa only [Relation.mem_dom, not_exists] using not_congr hdom
  exact and_congr_right fun _ ↦ hiff

end NoetherianLoop

end Papers.arxiv_2504_08126
