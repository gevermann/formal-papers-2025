module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Jurgensen, "A Proof of the
   Schröder-Bernstein Theorem in ACL2", arXiv:2507.19008, https://arxiv.org/abs/2507.19008,
   DOI: https://doi.org/10.4204/EPTCS.423.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PeriodicPts.InjectiveFunctionalGraph
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Setoid.Partition

import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic

/-!
# Informal Chain Proof of the Schröder–Bernstein Theorem

Formalization of Section 2 ("The Informal Proof") of Grant Jurgensen, *"A Proof of the
Schröder–Bernstein Theorem in ACL2"* (`arXiv:2507.19008`). Given injective maps `f : P → Q` and
`g : Q → P`, the disjoint union $P \sqcup Q$ (`P ⊕ Q`) carries a transition map
$\tau = f \sqcup g$, the reflexive-transitive step preorder $\sqsubseteq$, chains as connected
components under forward and inverse steps, a trichotomy into cyclic chains, two-sided
non-stoppers, and one-sided $P$- or $Q$-stoppers, and the piecewise bijection $h : P \to Q$.

## Main declarations

- `Papers.arxiv_2507_19008.chainTau`, `Papers.arxiv_2507_19008.ChainStepRel`,
  `Papers.arxiv_2507_19008.ChainOrder`, `Papers.arxiv_2507_19008.chainRel`,
  `Papers.arxiv_2507_19008.chainOf`: chain step map, preorder $\sqsubseteq$, equivalence
  relation, and chains in $P \sqcup Q$.
- `Papers.arxiv_2507_19008.mem_chainOf_iff_chainOrder`,
  `Papers.arxiv_2507_19008.chainOf_eq_iff`,
  `Papers.arxiv_2507_19008.chainOf_eq_funcGraphComp`,
  `Papers.arxiv_2507_19008.isPartition_range_chainOf`: characterization of shared chains via
  $\sqsubseteq$-comparability, identification with functional graph components, and partition of
  $P \sqcup Q$.
- `Papers.arxiv_2507_19008.IsInitialElement`, `Papers.arxiv_2507_19008.IsMinimalElement`,
  `Papers.arxiv_2507_19008.isInitialElement_iff_isMinimalElement`,
  `Papers.arxiv_2507_19008.initialElement_unique`: equivalence of non-image and minimality
  characterizations of initial elements, and uniqueness of the initial element in a chain.
- `Papers.arxiv_2507_19008.IsCyclicChain`, `Papers.arxiv_2507_19008.IsInfiniteChain`,
  `Papers.arxiv_2507_19008.IsNonStopperChain`, `Papers.arxiv_2507_19008.IsStopperChain`,
  `Papers.arxiv_2507_19008.IsPStopper`, `Papers.arxiv_2507_19008.IsQStopper`,
  `Papers.arxiv_2507_19008.chain_classification`,
  `Papers.arxiv_2507_19008.chainOrder_antisymm_of_isInfiniteChain`,
  `Papers.arxiv_2507_19008.chainOrder_symm_of_isCyclicChain`: classification of chains into
  cycles, non-stoppers, $P$-stoppers, and $Q$-stoppers, and order properties on chains.
- `Papers.arxiv_2507_19008.qStoppers`, `Papers.arxiv_2507_19008.informalWitness`,
  `Papers.arxiv_2507_19008.mem_range_g_of_mem_qStoppers`,
  `Papers.arxiv_2507_19008.mem_range_f_of_notMem_qStoppers`,
  `Papers.arxiv_2507_19008.chainOf_informalWitness`,
  `Papers.arxiv_2507_19008.informalWitness_injective`,
  `Papers.arxiv_2507_19008.informalWitness_surjective`,
  `Papers.arxiv_2507_19008.informalWitness_bijective`,
  `Papers.arxiv_2507_19008.schroeder_bernstein_informal`: construction of $h : P \to Q$ and
  proof of bijectivity.

## Source correspondence

- `informal.tex` (Section 2.1, chain order & chains): `chainTau`, `ChainStepRel`, `ChainOrder`,
  `chainRel`, `chainOf`, `mem_chainOf_iff_chainOrder`, `chainOf_eq_iff`,
  `chainOf_eq_funcGraphComp`, `isPartition_range_chainOf`, `chain_classification`,
  `chainOrder_antisymm_of_isInfiniteChain`, `chainOrder_symm_of_isCyclicChain`,
  `isInitialElement_iff_isMinimalElement`
- `informal.tex` `\label{lem:inv-unique}`: `initialElement_unique`
- `informal.tex` (Section 2.2, $h$): `qStoppers`, `informalWitness`
- `informal.tex` `\label{lem:g-inv-defined}`: `mem_range_g_of_mem_qStoppers`
- `informal.tex` `\label{lem:f-inv-defined}`: `mem_range_f_of_notMem_qStoppers`
- `informal.tex` `\label{lem:chain-h}`: `chainOf_informalWitness`
- `informal.tex` `\label{lem:inj}`: `informalWitness_injective`
- `informal.tex` `\label{lem:sur}`: `informalWitness_surjective`
- `informal.tex` Theorem (Schröder–Bernstein): `informalWitness_bijective`,
  `schroeder_bernstein_informal`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19008

universe u v

section ChainOrder

variable {P : Type u} {Q : Type v}

/-- Transition map $\tau = f \sqcup g$ on the disjoint union $P \sqcup Q$ sending $p \in P$ to
$f(p) \in Q$ and $q \in Q$ to $g(q) \in P$. -/
def chainTau (f : P → Q) (g : Q → P) : P ⊕ Q → P ⊕ Q :=
  Sum.elim (Sum.inr ∘ f) (Sum.inl ∘ g)

/-- Definitional unfolding of `chainTau`. -/
lemma chainTau_def (f : P → Q) (g : Q → P) :
    chainTau f g = Sum.elim (Sum.inr ∘ f) (Sum.inl ∘ g) :=
  rfl

/-- Evaluating `chainTau` on a left element $p \in P$ gives $f(p) \in Q$. -/
@[simp, grind =]
lemma chainTau_inl (f : P → Q) (g : Q → P) (p : P) :
    chainTau f g (Sum.inl p) = Sum.inr (f p) :=
  rfl

/-- Evaluating `chainTau` on a right element $q \in Q$ gives $g(q) \in P$. -/
@[simp, grind =]
lemma chainTau_inr (f : P → Q) (g : Q → P) (q : Q) :
    chainTau f g (Sum.inr q) = Sum.inl (g q) :=
  rfl

/-- Applying `chainTau` never fixes an element of $P \sqcup Q$. -/
lemma chainTau_ne_self (f : P → Q) (g : Q → P) (x : P ⊕ Q) :
    chainTau f g x ≠ x := by
  cases x <;> simp

/-- Injectivity of `chainTau f g` when both `f` and `g` are injective. -/
lemma chainTau_injective {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (chainTau f g) := by
  intro x y hxy
  cases x <;> cases y <;> simp only [chainTau_inl, chainTau_inr] at hxy
  · exact congrArg Sum.inl (hf (Sum.inr.inj hxy))
  · cases hxy
  · cases hxy
  · exact congrArg Sum.inr (hg (Sum.inl.inj hxy))

/-- Single-step relation on $P \sqcup Q$: $p \in P$ steps to $f(p) \in Q$ and $q \in Q$ steps to
$g(q) \in P$. -/
inductive ChainStepRel (f : P → Q) (g : Q → P) : P ⊕ Q → P ⊕ Q → Prop where
  | of_left (p : P) : ChainStepRel f g (Sum.inl p) (Sum.inr (f p))
  | of_right (q : Q) : ChainStepRel f g (Sum.inr q) (Sum.inl (g q))

/-- Characterization of `ChainStepRel` via `chainTau`. -/
@[simp, grind =]
lemma chainStepRel_iff (f : P → Q) (g : Q → P) (x y : P ⊕ Q) :
    ChainStepRel f g x y ↔ chainTau f g x = y := by
  constructor
  · intro h
    cases h <;> rfl
  · intro h
    cases x with
    | inl p =>
      rw [chainTau_inl] at h
      subst h
      exact ChainStepRel.of_left p
    | inr q =>
      rw [chainTau_inr] at h
      subst h
      exact ChainStepRel.of_right q

/-- Single-step relation `ChainStepRel` is functional (right-unique). -/
lemma rightUnique_chainStepRel (f : P → Q) (g : Q → P) :
    Relator.RightUnique (ChainStepRel f g) := by
  intro x y₁ y₂ h₁ h₂
  rw [chainStepRel_iff] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Preorder $\sqsubseteq$ on $P \sqcup Q$ defined as the reflexive-transitive closure of
`ChainStepRel`. -/
def ChainOrder (f : P → Q) (g : Q → P) : P ⊕ Q → P ⊕ Q → Prop :=
  Relation.ReflTransGen (ChainStepRel f g)

/-- Definitional unfolding of `ChainOrder`. -/
lemma chainOrder_def (f : P → Q) (g : Q → P) :
    ChainOrder f g = Relation.ReflTransGen (ChainStepRel f g) :=
  rfl

/-- Reflexivity of `ChainOrder`. -/
lemma chainOrder_refl (f : P → Q) (g : Q → P) (x : P ⊕ Q) : ChainOrder f g x x :=
  Relation.ReflTransGen.refl

/-- Transitivity of `ChainOrder`. -/
lemma chainOrder_trans {f : P → Q} {g : Q → P} {x y z : P ⊕ Q}
    (hxy : ChainOrder f g x y) (hyz : ChainOrder f g y z) : ChainOrder f g x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- Characterization of `ChainOrder f g x y` via forward iteration of `chainTau f g`. -/
lemma chainOrder_iff_exists_iterate (f : P → Q) (g : Q → P) (x y : P ⊕ Q) :
    ChainOrder f g x y ↔ ∃ n : ℕ, (chainTau f g)^[n] x = y := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | @head a c hac _ ih =>
      rcases ih with ⟨n, hn⟩
      rw [chainStepRel_iff] at hac
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, hac, hn]
  · rintro ⟨n, rfl⟩
    induction n generalizing x with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine Relation.ReflTransGen.head ?_ (ih (chainTau f g x))
      rw [chainStepRel_iff]

/-- Two elements share a common ancestor in `ChainOrder` only if they are comparable. -/
lemma chainOrder_total_of_le (f : P → Q) (g : Q → P) {z x y : P ⊕ Q}
    (hzx : ChainOrder f g z x) (hzy : ChainOrder f g z y) :
    ChainOrder f g x y ∨ ChainOrder f g y x :=
  Relation.ReflTransGen.total_of_right_unique (rightUnique_chainStepRel f g) hzx hzy

/-- When `f` and `g` are injective, two elements with a common successor in `ChainOrder` are
comparable. -/
lemma chainOrder_total_of_ge {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) {x y z : P ⊕ Q}
    (hxz : ChainOrder f g x z) (hyz : ChainOrder f g y z) :
    ChainOrder f g x y ∨ ChainOrder f g y x := by
  rw [chainOrder_iff_exists_iterate] at hxz hyz
  rcases hxz with ⟨m, hm⟩
  rcases hyz with ⟨n, hn⟩
  have hτ := chainTau_injective hf hg
  rcases le_total m n with hmn | hmn
  · refine Or.inr ((chainOrder_iff_exists_iterate f g y x).mpr ⟨n - m, ?_⟩)
    apply hτ.iterate m
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn, hn, hm]
  · refine Or.inl ((chainOrder_iff_exists_iterate f g x y).mpr ⟨m - n, ?_⟩)
    apply hτ.iterate n
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn, hm, hn]

/-- Mutual reachability via forward steps and inverse steps: the equivalence closure of
`ChainStepRel`. -/
def chainRel (f : P → Q) (g : Q → P) : P ⊕ Q → P ⊕ Q → Prop :=
  Relation.EqvGen (ChainStepRel f g)

/-- Definitional unfolding of `chainRel`. -/
lemma chainRel_def (f : P → Q) (g : Q → P) :
    chainRel f g = Relation.EqvGen (ChainStepRel f g) :=
  rfl

/-- `chainRel f g` is an equivalence relation on $P \sqcup Q$. -/
lemma equivalence_chainRel (f : P → Q) (g : Q → P) : Equivalence (chainRel f g) :=
  Relation.EqvGen.is_equivalence (ChainStepRel f g)

/-- When `f` and `g` are injective, two elements are related by `chainRel` iff one precedes the
other in `ChainOrder`. -/
lemma chainRel_iff_chainOrder {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) (x y : P ⊕ Q) :
    chainRel f g x y ↔ ChainOrder f g x y ∨ ChainOrder f g y x := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inl (Relation.ReflTransGen.single hab)
    | refl a => exact Or.inl (chainOrder_refl f g a)
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ihab ihbc =>
      rcases ihab with hab | hba <;> rcases ihbc with hbc | hcb
      · exact Or.inl (chainOrder_trans hab hbc)
      · exact chainOrder_total_of_ge hf hg hab hcb
      · exact chainOrder_total_of_le f g hba hbc
      · exact Or.inr (chainOrder_trans hcb hba)
  · rintro (h | h)
    · induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)
    · refine Relation.EqvGen.symm _ _ ?_
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)

/-- The chain containing an element $x \in P \sqcup Q$. -/
def chainOf (f : P → Q) (g : Q → P) (x : P ⊕ Q) : Set (P ⊕ Q) :=
  {y | chainRel f g x y}

/-- Definitional unfolding of `chainOf`. -/
lemma chainOf_def (f : P → Q) (g : Q → P) (x : P ⊕ Q) :
    chainOf f g x = {y | chainRel f g x y} :=
  rfl

/-- Membership characterization for `chainOf`. -/
@[simp, grind =]
lemma mem_chainOf_iff (f : P → Q) (g : Q → P) (x y : P ⊕ Q) :
    y ∈ chainOf f g x ↔ chainRel f g x y :=
  Iff.rfl

/-- Every element belongs to its own chain. -/
lemma mem_chainOf_self (f : P → Q) (g : Q → P) (x : P ⊕ Q) : x ∈ chainOf f g x :=
  Relation.EqvGen.refl x

/-- Membership in `chainOf x` in terms of `ChainOrder`. -/
lemma mem_chainOf_iff_chainOrder {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) (x y : P ⊕ Q) :
    y ∈ chainOf f g x ↔ ChainOrder f g x y ∨ ChainOrder f g y x :=
  chainRel_iff_chainOrder hf hg x y

/-- When `f` and `g` are injective, `chainOf f g x = chainOf f g y` holds iff $x \sqsubseteq y$ or
$y \sqsubseteq x$. -/
theorem chainOf_eq_iff {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) (x y : P ⊕ Q) :
    chainOf f g x = chainOf f g y ↔ ChainOrder f g x y ∨ ChainOrder f g y x := by
  rw [← chainRel_iff_chainOrder hf hg x y]
  constructor
  · intro h
    have hy : y ∈ chainOf f g x := by
      rw [h]
      exact mem_chainOf_self f g y
    exact (mem_chainOf_iff f g x y).mp hy
  · intro hxy
    ext z
    simp only [mem_chainOf_iff]
    have heqv := equivalence_chainRel f g
    exact ⟨fun hxz ↦ heqv.trans (heqv.symm hxy) hxz, fun hyz ↦ heqv.trans hxy hyz⟩

/-- When `f` and `g` are injective, chains equal connected components in the functional graph of
`chainTau`. -/
theorem chainOf_eq_funcGraphComp {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) (x : P ⊕ Q) :
    chainOf f g x = Dynamics.funcGraphComp (chainTau f g) x := by
  ext y
  rw [mem_chainOf_iff_chainOrder hf hg, Dynamics.mem_funcGraphComp_iff, Dynamics.funcGraphRel_iff]
  rw [chainOrder_iff_exists_iterate, chainOrder_iff_exists_iterate]
  have hτ := chainTau_injective hf hg
  constructor
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨n, 0, rfl⟩
    · exact ⟨0, n, rfl⟩
  · rintro ⟨m, n, hmn⟩
    rcases le_total m n with hle | hle
    · refine Or.inr ⟨n - m, ?_⟩
      apply hτ.iterate m
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hmn]
    · refine Or.inl ⟨m - n, ?_⟩
      apply hτ.iterate n
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hmn]

/-- Distinct chains are disjoint, so chains partition $P \sqcup Q$. -/
lemma chainOf_eq_or_disjoint (f : P → Q) (g : Q → P) (x y : P ⊕ Q) :
    chainOf f g x = chainOf f g y ∨ Disjoint (chainOf f g x) (chainOf f g y) := by
  by_cases h : chainRel f g x y
  · left
    ext z
    have heqv := equivalence_chainRel f g
    exact ⟨fun hxz ↦ heqv.trans (heqv.symm h) hxz, fun hyz ↦ heqv.trans h hyz⟩
  · right
    rw [Set.disjoint_left]
    intro z hzx hzy
    have heqv := equivalence_chainRel f g
    exact h (heqv.trans hzx (heqv.symm hzy))

/-- The set of chains partitions $P \sqcup Q$ (`Setoid.IsPartition`). -/
theorem isPartition_range_chainOf (f : P → Q) (g : Q → P) :
    Setoid.IsPartition (Set.range (chainOf f g)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hmem : x ∈ chainOf f g x := mem_chainOf_self f g x
    rw [hx] at hmem
    exact hmem
  · intro x
    refine ⟨chainOf f g x, ⟨⟨x, rfl⟩, mem_chainOf_self f g x⟩, ?_⟩
    rintro C ⟨⟨y, rfl⟩, hyx⟩
    rcases chainOf_eq_or_disjoint f g x y with heq | hdisj
    · exact heq.symm
    · exact False.elim (Set.disjoint_left.mp hdisj (mem_chainOf_self f g x) hyx)

end ChainOrder

section InitialAndTaxonomy

variable {P : Type u} {Q : Type v}

/-- An element of $P \sqcup Q$ is initial when it lies outside the image of `chainTau`
(neither $f^{-1}$ nor $g^{-1}$ is defined on it). -/
def IsInitialElement (f : P → Q) (g : Q → P) (i : P ⊕ Q) : Prop :=
  i ∉ Set.range (chainTau f g)

/-- Definitional unfolding of `IsInitialElement`. -/
lemma isInitialElement_def (f : P → Q) (g : Q → P) (i : P ⊕ Q) :
    IsInitialElement f g i = (i ∉ Set.range (chainTau f g)) :=
  rfl

/-- Minimality characterization: $i$ is minimal for $\sqsubseteq$ when $x \sqsubseteq i$ implies
$x = i$. -/
def IsMinimalElement (f : P → Q) (g : Q → P) (i : P ⊕ Q) : Prop :=
  ∀ x : P ⊕ Q, ChainOrder f g x i → x = i

/-- Definitional unfolding of `IsMinimalElement`. -/
lemma isMinimalElement_def (f : P → Q) (g : Q → P) (i : P ⊕ Q) :
    IsMinimalElement f g i = ∀ x : P ⊕ Q, ChainOrder f g x i → x = i :=
  rfl

/-- Equivalence between non-membership in the image of $f$ or $g$ and minimality with respect
to $\sqsubseteq$. -/
theorem isInitialElement_iff_isMinimalElement (f : P → Q) (g : Q → P) (i : P ⊕ Q) :
    IsInitialElement f g i ↔ IsMinimalElement f g i := by
  constructor
  · intro hi x hx
    rw [chainOrder_iff_exists_iterate] at hx
    rcases hx with ⟨n, hn⟩
    cases n with
    | zero => exact hn
    | succ n =>
      exfalso
      apply hi
      refine ⟨(chainTau f g)^[n] x, ?_⟩
      rw [← Function.iterate_succ_apply' (chainTau f g) n x]
      exact hn
  · intro hmin ⟨x, hx⟩
    have hx_le : ChainOrder f g x i := by
      rw [chainOrder_iff_exists_iterate]
      exact ⟨1, by simpa only [Function.iterate_one] using hx⟩
    have hxi := hmin x hx_le
    rw [hxi] at hx
    exact chainTau_ne_self f g i hx

/-- Uniqueness of initial elements in a chain: when `f` and `g` are injective, any two initial
elements belonging to the same chain must be equal. -/
theorem initialElement_unique {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    {z x y : P ⊕ Q} (hx : x ∈ chainOf f g z) (hy : y ∈ chainOf f g z)
    (hx_init : IsInitialElement f g x) (hy_init : IsInitialElement f g y) :
    x = y := by
  have heqv := equivalence_chainRel f g
  have hxy : chainRel f g x y := heqv.trans (heqv.symm hx) hy
  rw [chainRel_iff_chainOrder hf hg] at hxy
  rw [isInitialElement_iff_isMinimalElement] at hx_init hy_init
  rcases hxy with hle | hle
  · exact hy_init x hle
  · exact (hx_init y hle).symm

/-- A subset $C \subseteq P \sqcup Q$ is a cyclic chain when it is a finite cycle component of
`chainTau`. -/
def IsCyclicChain (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) : Prop :=
  Dynamics.IsCycleComponent (chainTau f g) C

/-- Definitional unfolding of `IsCyclicChain`. -/
lemma isCyclicChain_def (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    IsCyclicChain f g C = Dynamics.IsCycleComponent (chainTau f g) C :=
  rfl

/-- A subset $C \subseteq P \sqcup Q$ is an infinite (non-cyclic) chain when it is a
$\mathbb{N}$-chain or $\mathbb{Z}$-chain component. -/
def IsInfiniteChain (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) : Prop :=
  Dynamics.IsNatChainComponent (chainTau f g) C ∨
    Dynamics.IsIntChainComponent (chainTau f g) C

/-- Definitional unfolding of `IsInfiniteChain`. -/
lemma isInfiniteChain_def (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    IsInfiniteChain f g C =
      (Dynamics.IsNatChainComponent (chainTau f g) C ∨
        Dynamics.IsIntChainComponent (chainTau f g) C) :=
  rfl

/-- A chain is a non-stopper when it extends infinitely in both directions (a two-sided
$\mathbb{Z}$-chain). -/
def IsNonStopperChain (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) : Prop :=
  Dynamics.IsIntChainComponent (chainTau f g) C

/-- Definitional unfolding of `IsNonStopperChain`. -/
lemma isNonStopperChain_def (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    IsNonStopperChain f g C = Dynamics.IsIntChainComponent (chainTau f g) C :=
  rfl

/-- A chain is a stopper when it is a one-sided $\mathbb{N}$-chain possessing an initial
element. -/
def IsStopperChain (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) : Prop :=
  Dynamics.IsNatChainComponent (chainTau f g) C

/-- Definitional unfolding of `IsStopperChain`. -/
lemma isStopperChain_def (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    IsStopperChain f g C = Dynamics.IsNatChainComponent (chainTau f g) C :=
  rfl

/-- A chain is a $P$-stopper when it is a stopper whose initial element lies in $P$. -/
def IsPStopper (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) : Prop :=
  IsStopperChain f g C ∧ ∃ p : P, Sum.inl p ∈ C ∧ IsInitialElement f g (Sum.inl p)

/-- Definitional unfolding of `IsPStopper`. -/
lemma isPStopper_def (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    IsPStopper f g C =
      (IsStopperChain f g C ∧ ∃ p : P, Sum.inl p ∈ C ∧ IsInitialElement f g (Sum.inl p)) :=
  rfl

/-- A chain is a $Q$-stopper when it is a stopper whose initial element lies in $Q$. -/
def IsQStopper (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) : Prop :=
  IsStopperChain f g C ∧ ∃ q : Q, Sum.inr q ∈ C ∧ IsInitialElement f g (Sum.inr q)

/-- Definitional unfolding of `IsQStopper`. -/
lemma isQStopper_def (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    IsQStopper f g C =
      (IsStopperChain f g C ∧ ∃ q : Q, Sum.inr q ∈ C ∧ IsInitialElement f g (Sum.inr q)) :=
  rfl

/-- Every stopper chain is either a $P$-stopper or a $Q$-stopper. -/
lemma isStopperChain_iff_pOrQ (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    IsStopperChain f g C ↔ IsPStopper f g C ∨ IsQStopper f g C := by
  constructor
  · intro hstop
    rcases hstop with ⟨i₀, hi₀C, hi₀_rng, hbij⟩
    cases i₀ with
    | inl p => exact Or.inl ⟨⟨Sum.inl p, hi₀C, hi₀_rng, hbij⟩, p, hi₀C, hi₀_rng⟩
    | inr q => exact Or.inr ⟨⟨Sum.inr q, hi₀C, hi₀_rng, hbij⟩, q, hi₀C, hi₀_rng⟩
  · rintro (h | h) <;> exact h.1

/-- Classification of chains for injective `f` and `g`: every chain is a cyclic chain, a
non-stopper, a $P$-stopper, or a $Q$-stopper. -/
theorem chain_classification {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) (x : P ⊕ Q) :
    IsCyclicChain f g (chainOf f g x) ∨
      IsNonStopperChain f g (chainOf f g x) ∨
      IsPStopper f g (chainOf f g x) ∨
      IsQStopper f g (chainOf f g x) := by
  rw [chainOf_eq_funcGraphComp hf hg]
  rcases Dynamics.funcGraphComp_trichotomy (chainTau_injective hf hg) x with hcyc | hnat | hint
  · exact Or.inl hcyc
  · rw [← isStopperChain_def, isStopperChain_iff_pOrQ] at hnat
    rcases hnat with hp | hq
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr hq))
  · exact Or.inr (Or.inl hint)

/-- Every acyclic (infinite) chain is countably infinite (`Countable` and `Set.Infinite`). -/
theorem isInfiniteChain_countable_and_infinite {f : P → Q} {g : Q → P} {C : Set (P ⊕ Q)}
    (h : IsInfiniteChain f g C) : Countable C ∧ C.Infinite := by
  rcases h with ⟨i₀, _, _, hbij⟩ | ⟨_, _, e, _⟩
  · have heq : C = Set.range (fun n : ℕ ↦ (chainTau f g)^[n] i₀) := by
      rw [← Set.image_univ]
      exact hbij.image_eq.symm
    have hcnt : Countable C := by
      rw [heq]
      exact (Set.countable_range _).to_subtype
    have hinf : C.Infinite := by
      rw [heq]
      exact Set.infinite_range_of_injective (fun m n hmn ↦
        hbij.injOn (Set.mem_univ m) (Set.mem_univ n) hmn)
    exact ⟨hcnt, hinf⟩
  · have hcnt : Countable C := Countable.of_equiv ℤ e
    have hinf : C.Infinite :=
      Set.infinite_coe_iff.mp (Infinite.of_surjective e.symm e.symm.surjective)
    exact ⟨hcnt, hinf⟩

/-- On an infinite (acyclic) chain, `ChainOrder` is antisymmetric and therefore a partial order. -/
theorem chainOrder_antisymm_of_isInfiniteChain {f : P → Q} {g : Q → P} {C : Set (P ⊕ Q)}
    (h : IsInfiniteChain f g C) {x y : P ⊕ Q} (hx : x ∈ C)
    (hxy : ChainOrder f g x y) (hyx : ChainOrder f g y x) : x = y := by
  rw [chainOrder_iff_exists_iterate] at hxy hyx
  rcases hxy with ⟨m, rfl⟩
  rcases hyx with ⟨n, hn⟩
  have h_noper : ¬ ∃ k : ℕ, 0 < k ∧ (chainTau f g)^[k] x = x := by
    rcases h with hnat | hint
    · exact Dynamics.not_hasPeriodicPoint_on_comp_of_isNatChain hnat x hx
    · exact hint.1 x hx
  have hmn : m + n = 0 := by
    by_contra hne
    apply h_noper
    refine ⟨m + n, Nat.pos_of_ne_zero hne, ?_⟩
    rw [Nat.add_comm, Function.iterate_add_apply, hn]
  have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_right hmn
  subst hm0
  rfl

/-- On a cyclic chain, `ChainOrder` is symmetric and therefore an equivalence relation. -/
theorem chainOrder_symm_of_isCyclicChain {f : P → Q} {g : Q → P} {C : Set (P ⊕ Q)}
    (h : IsCyclicChain f g C) {x y : P ⊕ Q} (hx : x ∈ C) (hxy : ChainOrder f g x y) :
    ChainOrder f g y x := by
  rcases h with ⟨i₀, _, k, hk0, hk_eq, hC_eq⟩
  rw [hC_eq, Set.mem_image] at hx
  rcases hx with ⟨r, _, rfl⟩
  have hx_per : (chainTau f g)^[k] ((chainTau f g)^[r.val] i₀) = (chainTau f g)^[r.val] i₀ := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hk_eq]
  have hx_mul : ∀ t : ℕ,
      (chainTau f g)^[t * k] ((chainTau f g)^[r.val] i₀) = (chainTau f g)^[r.val] i₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hx_per, ih]
  rw [chainOrder_iff_exists_iterate] at hxy ⊢
  rcases hxy with ⟨m, rfl⟩
  have hle : m ≤ m * k := Nat.le_mul_of_pos_right m hk0
  refine ⟨m * k - m, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  exact hx_mul m

end InitialAndTaxonomy

section Bijection

variable {P : Type u} {Q : Type v}

/-- The collection of all $Q$-stopper chains (`stoppers_Q`). -/
def qStoppers (f : P → Q) (g : Q → P) : Set (Set (P ⊕ Q)) :=
  {C | IsQStopper f g C}

/-- Definitional unfolding of `qStoppers`. -/
lemma qStoppers_def (f : P → Q) (g : Q → P) :
    qStoppers f g = {C | IsQStopper f g C} :=
  rfl

/-- Membership characterization for `qStoppers`. -/
@[simp, grind =]
lemma mem_qStoppers_iff (f : P → Q) (g : Q → P) (C : Set (P ⊕ Q)) :
    C ∈ qStoppers f g ↔ IsQStopper f g C :=
  Iff.rfl

/-- When `f` and `g` are injective, any element $p \in P$ whose chain lies in `qStoppers f g`
belongs to the image of $g$. -/
theorem mem_range_g_of_mem_qStoppers {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    {p : P} (hp : chainOf f g (Sum.inl p) ∈ qStoppers f g) :
    p ∈ Set.range g := by
  rw [mem_qStoppers_iff, isQStopper_def] at hp
  rcases hp with ⟨_, q₀, hq₀_mem, hq₀_init⟩
  by_contra hnot
  have hp_init : IsInitialElement f g (Sum.inl p) := by
    rintro ⟨x, hx⟩
    cases x with
    | inl p' =>
      rw [chainTau_inl] at hx
      cases hx
    | inr q' =>
      rw [chainTau_inr] at hx
      exact hnot ⟨q', Sum.inl.inj hx⟩
  have heq := initialElement_unique hf hg (mem_chainOf_self f g (Sum.inl p)) hq₀_mem
    hp_init hq₀_init
  cases heq

/-- When `f` and `g` are injective, any element $q \in Q$ whose chain does not lie in
`qStoppers f g` belongs to the image of $f$. -/
theorem mem_range_f_of_notMem_qStoppers {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    {q : Q} (hq : chainOf f g (Sum.inr q) ∉ qStoppers f g) :
    q ∈ Set.range f := by
  by_contra hnot
  have hq_init : IsInitialElement f g (Sum.inr q) := by
    rintro ⟨x, hx⟩
    cases x with
    | inl p' =>
      rw [chainTau_inl] at hx
      exact hnot ⟨p', Sum.inr.inj hx⟩
    | inr q' =>
      rw [chainTau_inr] at hx
      cases hx
  rcases chain_classification hf hg (Sum.inr q) with hcyc | hns | hp | hq_stop
  · rcases hcyc with ⟨i₀, _, k, hk0, hk_eq, hC_eq⟩
    have hq_mem : Sum.inr q ∈ chainOf f g (Sum.inr q) := mem_chainOf_self f g (Sum.inr q)
    rw [hC_eq, Set.mem_image] at hq_mem
    rcases hq_mem with ⟨r, _, hr⟩
    apply hq_init
    have hk_pred : (k - 1).succ = k := Nat.sub_add_cancel hk0
    rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
    · refine ⟨(chainTau f g)^[k - 1] i₀, ?_⟩
      rw [← Function.iterate_succ_apply' (chainTau f g) (k - 1) i₀, hk_pred, hk_eq]
      rw [hr0] at hr
      exact hr
    · refine ⟨(chainTau f g)^[r.val - 1] i₀, ?_⟩
      rw [← Function.iterate_succ_apply' (chainTau f g) (r.val - 1) i₀, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hr_pos]
      exact hr
  · rcases hns with ⟨_, hsub, _⟩
    exact hq_init (hsub (mem_chainOf_self f g (Sum.inr q)))
  · rcases hp with ⟨_, p₀, hp₀_mem, hp₀_init⟩
    have heq := initialElement_unique hf hg (mem_chainOf_self f g (Sum.inr q)) hp₀_mem
      hq_init hp₀_init
    cases heq
  · exact hq hq_stop

/-- Piecewise bijection $h : P \to Q$ sending $p \in P$ to $g^{-1}(p)$ when
$\mathrm{chain}(p) \in \mathrm{stoppers}_Q$ and to $f(p)$ otherwise. -/
noncomputable def informalWitness (f : P → Q) (g : Q → P) (p : P) : Q :=
  by
    classical
    exact if chainOf f g (Sum.inl p) ∈ qStoppers f g then
      if h : ∃ q : Q, g q = p then h.choose else f p
    else
      f p

/-- Definitional unfolding of `informalWitness`. -/
lemma informalWitness_def (f : P → Q) (g : Q → P) (p : P) :
    informalWitness f g p =
      (by
        classical
        exact if chainOf f g (Sum.inl p) ∈ qStoppers f g then
          if h : ∃ q : Q, g q = p then h.choose else f p
        else
          f p) :=
  rfl

/-- When `f` and `g` are injective, on a $Q$-stopper element $p \in P$, applying $g$ to
`informalWitness f g p` recovers $p$. -/
lemma g_informalWitness_of_mem_qStoppers {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    {p : P} (hp : chainOf f g (Sum.inl p) ∈ qStoppers f g) :
    g (informalWitness f g p) = p := by
  classical
  have hex : ∃ q : Q, g q = p := mem_range_g_of_mem_qStoppers hf hg hp
  rw [informalWitness_def]
  split_ifs
  exact hex.choose_spec

/-- Outside $Q$-stoppers, `informalWitness f g p` equals `f p`. -/
lemma informalWitness_of_notMem_qStoppers (f : P → Q) (g : Q → P)
    {p : P} (hp : chainOf f g (Sum.inl p) ∉ qStoppers f g) :
    informalWitness f g p = f p := by
  classical
  rw [informalWitness_def]
  split_ifs
  rfl

/-- When `f` and `g` are injective, for every $p \in P$, `informalWitness f g p` belongs to the
same chain as $p$. -/
theorem chainOf_informalWitness {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) (p : P) :
    chainOf f g (Sum.inr (informalWitness f g p)) = chainOf f g (Sum.inl p) := by
  by_cases hp : chainOf f g (Sum.inl p) ∈ qStoppers f g
  · have hgq : g (informalWitness f g p) = p := g_informalWitness_of_mem_qStoppers hf hg hp
    rw [chainOf_eq_iff hf hg]
    refine Or.inl ?_
    rw [chainOrder_iff_exists_iterate]
    exact ⟨1, by simp only [Function.iterate_one, chainTau_inr, hgq]⟩
  · have hfp : informalWitness f g p = f p := informalWitness_of_notMem_qStoppers f g hp
    rw [hfp, chainOf_eq_iff hf hg]
    refine Or.inr ?_
    rw [chainOrder_iff_exists_iterate]
    exact ⟨1, by simp only [Function.iterate_one, chainTau_inl]⟩

/-- Injectivity of `informalWitness f g` when `f` and `g` are injective. -/
theorem informalWitness_injective {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (informalWitness f g) := by
  intro p₀ p₁ h_eq
  by_cases h0 : chainOf f g (Sum.inr (informalWitness f g p₀)) ∈ qStoppers f g
  · have hp0 : chainOf f g (Sum.inl p₀) ∈ qStoppers f g := by
      rwa [← chainOf_informalWitness hf hg p₀]
    have hp1 : chainOf f g (Sum.inl p₁) ∈ qStoppers f g := by
      rw [← chainOf_informalWitness hf hg p₁, ← h_eq]
      exact h0
    have hg0 : g (informalWitness f g p₀) = p₀ := g_informalWitness_of_mem_qStoppers hf hg hp0
    have hg1 : g (informalWitness f g p₁) = p₁ := g_informalWitness_of_mem_qStoppers hf hg hp1
    rw [← hg0, ← hg1, h_eq]
  · have hp0 : chainOf f g (Sum.inl p₀) ∉ qStoppers f g := by
      rwa [← chainOf_informalWitness hf hg p₀]
    have hp1 : chainOf f g (Sum.inl p₁) ∉ qStoppers f g := by
      rw [← chainOf_informalWitness hf hg p₁, ← h_eq]
      exact h0
    rw [informalWitness_of_notMem_qStoppers f g hp0,
      informalWitness_of_notMem_qStoppers f g hp1] at h_eq
    exact hf h_eq

/-- Surjectivity of `informalWitness f g` when `f` and `g` are injective. -/
theorem informalWitness_surjective {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Surjective (informalWitness f g) := by
  intro q
  by_cases hq : chainOf f g (Sum.inr q) ∈ qStoppers f g
  · have hchain : chainOf f g (Sum.inl (g q)) = chainOf f g (Sum.inr q) := by
      rw [chainOf_eq_iff hf hg]
      exact Or.inr (Relation.ReflTransGen.single (ChainStepRel.of_right q))
    have hgq : chainOf f g (Sum.inl (g q)) ∈ qStoppers f g := by rwa [hchain]
    refine ⟨g q, hg ?_⟩
    exact g_informalWitness_of_mem_qStoppers hf hg hgq
  · rcases mem_range_f_of_notMem_qStoppers hf hg hq with ⟨p, hp⟩
    have hchain : chainOf f g (Sum.inl p) = chainOf f g (Sum.inr q) := by
      rw [chainOf_eq_iff hf hg]
      refine Or.inl (Relation.ReflTransGen.single ?_)
      rw [← hp]
      exact ChainStepRel.of_left p
    have hp_not : chainOf f g (Sum.inl p) ∉ qStoppers f g := by rwa [hchain]
    refine ⟨p, ?_⟩
    rw [informalWitness_of_notMem_qStoppers f g hp_not, hp]

/-- The Schröder–Bernstein theorem via König's chains: when `f` and `g` are injective,
`informalWitness f g` is a bijection from $P$ to $Q$. -/
theorem informalWitness_bijective {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Bijective (informalWitness f g) :=
  ⟨informalWitness_injective hf hg, informalWitness_surjective hf hg⟩

/-- Schröder–Bernstein theorem (existential form): given injective maps $f : P \to Q$ and
$g : Q \to P$, there exists a bijection $h : P \to Q$. -/
theorem schroeder_bernstein_informal {f : P → Q} {g : Q → P}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : P → Q, Function.Bijective h :=
  ⟨informalWitness f g, informalWitness_bijective hf hg⟩

end Bijection

end Papers.arxiv_2507_19008
