module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hue T. Nguyen, Tan D. Tran, Nguyen Long
   Giang, Canh V. Pham, "Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem",
   arXiv:2511.00869v1, https://arxiv.org/abs/2511.00869v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Definitions for the $k$-Submodular Cover Problem

This module formalizes the foundational objects from Sections 1 and 2 of
Hue T. Nguyen, Tan D. Tran, Nguyen Long Giang, and Canh V. Pham,
*Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem* (`arXiv:2511.00869v1`,
`main.tex:131–151, 251–299`):

- $k$-sets $(k+1)^V$, represented canonically via partial assignments `pos : V → Option (Fin k)`
  equivalent to $k$-tuples of pairwise disjoint subsets `(X₁, …, X_k)` of `V`;
- support sets `suppAt x i` ($X_i$), total support `supp x`, solution size `size x`, empty
  $k$-set `empty` ($\mathbf{0}$), coordinatewise containment `x ≤ y` ($\mathbf{x} \sqsubseteq
  \mathbf{y}$), meet `kInf x y` ($\mathbf{x} \sqcap \mathbf{y}$), and Ward–Živný join `kSup x y`
  ($\mathbf{x} \sqcup \mathbf{y}$);
- single-element insertion `addElem x e i` ($\mathbf{x} \sqcup (e, i)$), overwrite
  `overwrite x s` ($(\mathbf{x} \sqcup \mathbf{s}) \sqcup \mathbf{s}$), and marginal gain
  `marginalGain f x e i` ($\Delta_{(e,i)} f(\mathbf{x})$);
- $k$-submodularity, monotonicity, orthant submodularity, pairwise monotonicity, and the
  $k = 1$ bridge to `Cslib.Algorithms.Lean.Submodular.IsSubmodular`;
- the $k$-Submodular Cover ($\mathsf{kSC}$) problem (Definition 1, `main.tex:149–151`),
  optimal solution size `optSize`, and bicriteria approximation (`main.tex:296–298`).

## Main definitions

- `Papers.arxiv_2511_00869.KSet`: $k$-sets on a ground type `V`.
- `Papers.arxiv_2511_00869.IsKSubmodular`, `IsMonotoneK`, `IsOrthantSubmodular`,
  `IsPairwiseMonotone`: structural properties of functions `KSet V k → ℝ`.
- `Papers.arxiv_2511_00869.KSCInstance`: an instance $(V, f, k, T)$ of the $\mathsf{kSC}$
  problem satisfying the standing assumptions of Section 2.
- `Papers.arxiv_2511_00869.KSCInstance.IsBicriteriaApprox`: $(\delta_1, \delta_2)$-bicriteria
  approximation predicate (`main.tex:296–298`).
-/

public section

namespace Papers.arxiv_2511_00869

/-! ## $k$-Sets $(k+1)^V$ -/

/-- A **$k$-set** on a ground type `V` (`main.tex:133, 251`): canonically represented as a
position map `pos : V → Option (Fin k)`, where `pos e = some i` means `e` lies in the `i`-th
subset `X_i` and `pos e = none` means `e ∉ supp x`. This is in canonical bijection with
$k$-tuples `(X₁, …, X_k)` of pairwise disjoint subsets of `V`. -/
@[ext]
structure KSet (V : Type*) (k : ℕ) where
  /-- Position of each element: `some i` if the element is in the `i`-th component, `none` if
  outside the support (`main.tex:254`). -/
  pos : V → Option (Fin k)

namespace KSet

section Basic

variable {V : Type*} {k : ℕ}

/-- The empty $k$-set $\mathbf{0} = (\emptyset, \ldots, \emptyset)$ (`main.tex:253`). -/
@[expose] def empty : KSet V k := ⟨fun _ ↦ none⟩

instance instInhabited : Inhabited (KSet V k) := ⟨empty⟩

instance instBot : Bot (KSet V k) := ⟨empty⟩

/-- Equivalence between `KSet V k` and `V → Option (Fin k)`. -/
def equivFun : KSet V k ≃ (V → Option (Fin k)) where
  toFun x := x.pos
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [Fintype V] [DecidableEq V] : Fintype (KSet V k) :=
  Fintype.ofEquiv (V → Option (Fin k)) equivFun.symm

instance instDecidableEq [Fintype V] : DecidableEq (KSet V k) :=
  Equiv.decidableEq equivFun

@[simp]
theorem empty_pos (e : V) : (empty : KSet V k).pos e = none := rfl

@[simp]
theorem bot_pos (e : V) : (⊥ : KSet V k).pos e = none := rfl

theorem bot_eq_empty : (⊥ : KSet V k) = empty := rfl

/-- Partial order $\mathbf{x} \sqsubseteq \mathbf{y}$ (`main.tex:258`): every element in
$\mathrm{supp}(\mathbf{x})$ has the same position in $\mathbf{y}$. -/
instance instLE : LE (KSet V k) where
  le x y := ∀ e : V, ∀ i : Fin k, x.pos e = some i → y.pos e = some i

theorem le_iff {x y : KSet V k} :
    x ≤ y ↔ ∀ e : V, ∀ i : Fin k, x.pos e = some i → y.pos e = some i := by
  rfl

instance instPartialOrder : PartialOrder (KSet V k) where
  le_refl _ _ _ h := h
  le_trans _ _ _ hxy hyz e i h := hyz e i (hxy e i h)
  le_antisymm x y hxy hyx := by
    apply KSet.ext
    funext e
    cases hx : x.pos e with
    | none =>
      cases hy : y.pos e with
      | none => rfl
      | some i =>
        have h := hyx e i hy
        rw [hx] at h
        exact absurd h (by simp)
    | some i => exact (hxy e i hx).symm

instance instOrderBot : OrderBot (KSet V k) where
  bot_le _ _ _ h := absurd h (by simp [bot_pos])

/-- Meet $\mathbf{x} \sqcap \mathbf{y} = (X_1 \cap Y_1, \ldots, X_k \cap Y_k)$
(`main.tex:142, 269`). -/
def kInf (x y : KSet V k) : KSet V k :=
  ⟨fun e ↦ if x.pos e = y.pos e then x.pos e else none⟩

/-- Ward–Živný join $\mathbf{x} \sqcup \mathbf{y}$ (`main.tex:146, 270`):
element `e` receives position `i` if it has position `i` in at least one of `x, y` and no
conflicting position `j ≠ i` in the other; conflicting positions cancel to `none`. -/
def kSup (x y : KSet V k) : KSet V k :=
  ⟨fun e ↦ match x.pos e, y.pos e with
    | none, b => b
    | a, none => a
    | some i, some j => if i = j then some i else none⟩

/-- Update position of element `e` to `some i` (`x ⊔ (e, i)` when `e ∉ supp x`,
`main.tex:254`). -/
def addElem [DecidableEq V] (x : KSet V k) (e : V) (i : Fin k) : KSet V k :=
  ⟨fun u ↦ if u = e then some i else x.pos u⟩

/-- Remove element `e` from the support of `x` (setting its position to `none`). -/
def eraseElem [DecidableEq V] (x : KSet V k) (e : V) : KSet V k :=
  ⟨fun u ↦ if u = e then none else x.pos u⟩

/-- Singleton $k$-set `(e, i)` (`main.tex:256`). -/
def singleton [DecidableEq V] (e : V) (i : Fin k) : KSet V k :=
  addElem empty e i

/-- Overwrite operation $(\mathbf{x} \sqcup \mathbf{s}) \sqcup \mathbf{s}$ (`main.tex:342`):
takes `s.pos e` wherever `e ∈ supp s`, and keeps `x.pos e` elsewhere. -/
def overwrite (x s : KSet V k) : KSet V k :=
  kSup (kSup x s) s

theorem kInf_pos (x y : KSet V k) (e : V) :
    (kInf x y).pos e = if x.pos e = y.pos e then x.pos e else none := by
  rfl

theorem kSup_pos (x y : KSet V k) (e : V) :
    (kSup x y).pos e = match x.pos e, y.pos e with
      | none, b => b
      | a, none => a
      | some i, some j => if i = j then some i else none := by
  rfl

@[simp]
theorem addElem_pos_self [DecidableEq V] (x : KSet V k) (e : V) (i : Fin k) :
    (x.addElem e i).pos e = some i := by
  simp [addElem]

@[simp]
theorem addElem_pos_of_ne [DecidableEq V] (x : KSet V k) {e u : V} (h : u ≠ e) (i : Fin k) :
    (x.addElem e i).pos u = x.pos u := by
  simp [addElem, h]

@[simp]
theorem eraseElem_pos_self [DecidableEq V] (x : KSet V k) (e : V) :
    (x.eraseElem e).pos e = none := by
  simp [eraseElem]

@[simp]
theorem eraseElem_pos_of_ne [DecidableEq V] (x : KSet V k) {e u : V} (h : u ≠ e) :
    (x.eraseElem e).pos u = x.pos u := by
  simp [eraseElem, h]

theorem kInf_le_left (x y : KSet V k) : kInf x y ≤ x := by
  intro e i h
  rw [kInf_pos] at h
  split_ifs at h with hxy
  exact h

theorem kInf_le_right (x y : KSet V k) : kInf x y ≤ y := by
  intro e i h
  rw [kInf_pos] at h
  split_ifs at h with hxy
  exact hxy ▸ h

theorem kInf_comm (x y : KSet V k) : kInf x y = kInf y x := by
  apply KSet.ext
  funext e
  simp only [kInf_pos]
  by_cases h : x.pos e = y.pos e
  · simp [h]
  · simp [h, Ne.symm h]

theorem kSup_comm (x y : KSet V k) : kSup x y = kSup y x := by
  apply KSet.ext
  funext e
  simp only [kSup_pos]
  cases hx : x.pos e <;> cases hy : y.pos e
  · rfl
  · rfl
  · rfl
  · rename_i i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

@[simp]
theorem kSup_empty_right (x : KSet V k) : kSup x empty = x := by
  apply KSet.ext
  funext e
  simp only [kSup_pos, empty_pos]
  cases x.pos e <;> rfl

@[simp]
theorem kSup_empty_left (x : KSet V k) : kSup empty x = x := by
  rw [kSup_comm, kSup_empty_right]

theorem overwrite_pos (x s : KSet V k) (e : V) :
    (overwrite x s).pos e = match s.pos e with
      | some j => some j
      | none => x.pos e := by
  simp only [overwrite, kSup_pos]
  cases hx : x.pos e <;> cases hs : s.pos e
  · rfl
  · simp
  · rfl
  · rename_i i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

@[simp]
theorem overwrite_empty (x : KSet V k) : overwrite x empty = x := by
  apply KSet.ext
  funext e
  simp [overwrite_pos]

theorem le_overwrite_right (x s : KSet V k) : s ≤ overwrite x s := by
  intro e i h
  rw [overwrite_pos, h]

theorem le_addElem [DecidableEq V] {x : KSet V k} {e : V} (he : x.pos e = none) (i : Fin k) :
    x ≤ x.addElem e i := by
  intro u j hu
  by_cases hue : u = e
  · subst hue
    rw [he] at hu
    exact absurd hu (by simp)
  · rw [addElem_pos_of_ne _ hue]
    exact hu

theorem eraseElem_le [DecidableEq V] (x : KSet V k) (e : V) : x.eraseElem e ≤ x := by
  intro u j hu
  by_cases hue : u = e
  · subst hue
    rw [eraseElem_pos_self] at hu
    exact absurd hu (by simp)
  · rw [eraseElem_pos_of_ne _ hue] at hu
    exact hu

theorem addElem_eraseElem [DecidableEq V] {x : KSet V k} {e : V} {i : Fin k}
    (hx : x.pos e = some i) : (x.eraseElem e).addElem e i = x := by
  apply KSet.ext
  funext u
  by_cases hue : u = e
  · subst hue
    simp [hx]
  · simp [hue]

end Basic

/-! ### Finite supports and cardinality -/

section FiniteSupport

variable {V : Type*} [Fintype V] {k : ℕ}

/-- The $i$-th subset $\mathrm{supp}_i(\mathbf{x}) = X_i$ (`main.tex:253`). -/
def suppAt (x : KSet V k) (i : Fin k) : Finset V :=
  Finset.univ.filter fun e ↦ x.pos e = some i

/-- The total support $\mathrm{supp}(\mathbf{x}) = \bigcup_{i \in [k]} X_i$ (`main.tex:253`). -/
def supp (x : KSet V k) : Finset V :=
  Finset.univ.filter fun e ↦ (x.pos e).isSome

/-- Size of a $k$-set $|\mathbf{x}| = |\mathrm{supp}(\mathbf{x})|$ (`main.tex:150, 293`). -/
def size (x : KSet V k) : ℕ := x.supp.card

theorem size_eq_card_supp (x : KSet V k) : x.size = x.supp.card := by rfl

@[simp]
theorem mem_suppAt {x : KSet V k} {i : Fin k} {e : V} :
    e ∈ x.suppAt i ↔ x.pos e = some i := by
  simp [suppAt]

@[simp]
theorem mem_supp {x : KSet V k} {e : V} :
    e ∈ x.supp ↔ (x.pos e).isSome := by
  simp [supp]

theorem notMem_supp_iff {x : KSet V k} {e : V} :
    e ∉ x.supp ↔ x.pos e = none := by
  simp [supp, Option.isSome_iff_ne_none]

theorem mem_supp_iff_exists {x : KSet V k} {e : V} :
    e ∈ x.supp ↔ ∃ i : Fin k, x.pos e = some i := by
  simp [supp, Option.isSome_iff_exists]

theorem suppAt_pairwise_disjoint (x : KSet V k) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin k)) x.suppAt := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun e hi hj ↦ ?_
  rw [mem_suppAt] at hi hj
  exact hij (Option.some.inj (hi.symm.trans hj))

theorem supp_eq_biUnion_suppAt [DecidableEq V] (x : KSet V k) :
    x.supp = Finset.univ.biUnion x.suppAt := by
  ext e
  rw [mem_supp_iff_exists]
  simp

theorem size_eq_sum_card_suppAt (x : KSet V k) :
    x.size = ∑ i : Fin k, (x.suppAt i).card := by
  classical
  rw [size, supp_eq_biUnion_suppAt, Finset.card_biUnion]
  intro i _ j _ hij
  exact x.suppAt_pairwise_disjoint (Set.mem_univ i) (Set.mem_univ j) hij

@[simp]
theorem supp_empty : (empty : KSet V k).supp = ∅ := by
  ext e
  simp

@[simp]
theorem size_empty : (empty : KSet V k).size = 0 := by
  simp [size]

theorem size_le_card (x : KSet V k) : x.size ≤ Fintype.card V :=
  Finset.card_le_univ x.supp

theorem supp_mono {x y : KSet V k} (h : x ≤ y) : x.supp ⊆ y.supp := by
  intro e he
  rw [mem_supp_iff_exists] at he ⊢
  rcases he with ⟨i, hi⟩
  exact ⟨i, h e i hi⟩

theorem suppAt_mono {x y : KSet V k} (h : x ≤ y) (i : Fin k) :
    x.suppAt i ⊆ y.suppAt i := by
  intro e he
  rw [mem_suppAt] at he ⊢
  exact h e i he

theorem le_iff_forall_suppAt_subset {x y : KSet V k} :
    x ≤ y ↔ ∀ i : Fin k, x.suppAt i ⊆ y.suppAt i := by
  constructor
  · exact fun h i ↦ suppAt_mono h i
  · intro h e i hi
    exact mem_suppAt.mp (h i (mem_suppAt.mpr hi))

theorem suppAt_kInf [DecidableEq V] (x y : KSet V k) (i : Fin k) :
    (kInf x y).suppAt i = x.suppAt i ∩ y.suppAt i := by
  ext e
  simp only [mem_suppAt, Finset.mem_inter, kInf_pos]
  split_ifs with h
  · constructor
    · intro hx; exact ⟨hx, h ▸ hx⟩
    · intro ⟨hx, _⟩; exact hx
  · constructor
    · intro h'; exact absurd h' (by simp)
    · intro ⟨hx, hy⟩; exact absurd (hx.trans hy.symm) h

theorem suppAt_kSup [DecidableEq V] (x y : KSet V k) (i : Fin k) :
    (kSup x y).suppAt i =
      (x.suppAt i ∪ y.suppAt i) \
        (Finset.univ.filter (· ≠ i)).biUnion (fun j ↦ x.suppAt j ∪ y.suppAt j) := by
  ext e
  simp only [mem_suppAt, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, kSup_pos]
  cases hx : x.pos e <;> cases hy : y.pos e
  · simp
  · rename_i b
    simp only [Option.some.injEq, false_or, reduceCtorEq]
    constructor
    · intro hb; subst hb; refine ⟨rfl, ?_⟩; rintro ⟨j, hj, rfl⟩; exact hj rfl
    · intro ⟨hb, _⟩; exact hb
  · rename_i a
    simp only [Option.some.injEq, or_false, reduceCtorEq]
    constructor
    · intro ha; subst ha; refine ⟨rfl, ?_⟩; rintro ⟨j, hj, rfl⟩; exact hj rfl
    · intro ⟨ha, _⟩; exact ha
  · rename_i a b
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Option.some.injEq, or_self]
      constructor
      · intro ha; subst ha; refine ⟨rfl, ?_⟩; rintro ⟨j, hj, rfl⟩; exact hj rfl
      · intro ⟨ha, _⟩; exact ha
    · simp only [hab, ↓reduceIte, reduceCtorEq, false_iff, not_and, not_not]
      intro h
      rcases h with h1 | h2
      · have h1' := Option.some.inj h1; subst h1'
        exact ⟨b, Ne.symm hab, Or.inr rfl⟩
      · have h2' := Option.some.inj h2; subst h2'
        exact ⟨a, hab, Or.inl rfl⟩

@[simp]
theorem supp_addElem [DecidableEq V] (x : KSet V k) (e : V) (i : Fin k) :
    (x.addElem e i).supp = insert e x.supp := by
  ext u
  by_cases hue : u = e
  · subst hue; simp
  · simp [hue]

theorem size_addElem_of_notMem [DecidableEq V] {x : KSet V k} {e : V} (he : e ∉ x.supp)
    (i : Fin k) : (x.addElem e i).size = x.size + 1 := by
  rw [size, supp_addElem, Finset.card_insert_of_notMem he, size]

@[simp]
theorem supp_eraseElem [DecidableEq V] (x : KSet V k) (e : V) :
    (x.eraseElem e).supp = x.supp.erase e := by
  ext u
  by_cases hue : u = e
  · subst hue; simp
  · simp [hue]

theorem supp_overwrite [DecidableEq V] (x s : KSet V k) :
    (overwrite x s).supp = x.supp ∪ s.supp := by
  ext e
  simp only [mem_supp, Finset.mem_union, overwrite_pos]
  cases hs : s.pos e <;> simp

end FiniteSupport

end KSet

/-! ## $k$-Submodular Functions and Marginal Gains -/

section Functions

variable {V : Type*} {k : ℕ}

/-- Marginal gain $\Delta_{(e, i)} f(\mathbf{x}) = f(\mathbf{x} \sqcup (e, i)) - f(\mathbf{x})$
(`main.tex:277–278`). -/
def marginalGain [DecidableEq V] (f : KSet V k → ℝ) (x : KSet V k) (e : V) (i : Fin k) : ℝ :=
  f (x.addElem e i) - f x

/-- A function $f : (k+1)^V \to \mathbb{R}$ is **$k$-submodular** (`main.tex:138, 265`) if
$f(\mathbf{x}) + f(\mathbf{y}) \ge f(\mathbf{x} \sqcap \mathbf{y}) +
f(\mathbf{x} \sqcup \mathbf{y})$ for all $\mathbf{x}, \mathbf{y} \in (k+1)^V$. -/
def IsKSubmodular (f : KSet V k → ℝ) : Prop :=
  ∀ x y : KSet V k, f (KSet.kInf x y) + f (KSet.kSup x y) ≤ f x + f y

/-- A function $f : (k+1)^V \to \mathbb{R}$ is **monotone** (`main.tex:274–278`) if adding any
unassigned element `(e, i)` yields nonnegative marginal gain. -/
def IsMonotoneK [DecidableEq V] (f : KSet V k → ℝ) : Prop :=
  ∀ x : KSet V k, ∀ e : V, x.pos e = none → ∀ i : Fin k, 0 ≤ marginalGain f x e i

/-- A function $f : (k+1)^V \to \mathbb{R}$ is **orthant submodular** (`main.tex:281–285`) if
$\Delta_{(e,i)} f(\mathbf{x}) \ge \Delta_{(e,i)} f(\mathbf{y})$ whenever
$\mathbf{x} \sqsubseteq \mathbf{y}$ and $e \notin \mathrm{supp}(\mathbf{y})$. -/
def IsOrthantSubmodular [DecidableEq V] (f : KSet V k → ℝ) : Prop :=
  ∀ x y : KSet V k, x ≤ y → ∀ e : V, y.pos e = none → ∀ i : Fin k,
    marginalGain f y e i ≤ marginalGain f x e i

/-- A function $f : (k+1)^V \to \mathbb{R}$ satisfies **pairwise monotonicity**
(`main.tex:286–289`) if $\Delta_{(e,i)} f(\mathbf{x}) + \Delta_{(e,j)} f(\mathbf{x}) \ge 0$ for
all $e \notin \mathrm{supp}(\mathbf{x})$ and $i \neq j$. -/
def IsPairwiseMonotone [DecidableEq V] (f : KSet V k → ℝ) : Prop :=
  ∀ x : KSet V k, ∀ e : V, x.pos e = none → ∀ i j : Fin k, i ≠ j →
    0 ≤ marginalGain f x e i + marginalGain f x e j

theorem marginalGain_eq [DecidableEq V] (f : KSet V k → ℝ) (x : KSet V k) (e : V) (i : Fin k) :
    marginalGain f x e i = f (x.addElem e i) - f x := by
  rfl

theorem isKSubmodular_iff (f : KSet V k → ℝ) :
    IsKSubmodular f ↔
      ∀ x y : KSet V k, f (KSet.kInf x y) + f (KSet.kSup x y) ≤ f x + f y := by
  rfl

theorem isMonotoneK_iff [DecidableEq V] (f : KSet V k → ℝ) :
    IsMonotoneK f ↔
      ∀ x : KSet V k, ∀ e : V, x.pos e = none → ∀ i : Fin k, f x ≤ f (x.addElem e i) := by
  simp only [IsMonotoneK, marginalGain, sub_nonneg]

theorem isMonotoneK_iff_marginalGain [DecidableEq V] (f : KSet V k → ℝ) :
    IsMonotoneK f ↔
      ∀ x : KSet V k, ∀ e : V, x.pos e = none → ∀ i : Fin k, 0 ≤ marginalGain f x e i := by
  rfl

theorem isOrthantSubmodular_iff [DecidableEq V] (f : KSet V k → ℝ) :
    IsOrthantSubmodular f ↔
      ∀ x y : KSet V k, x ≤ y → ∀ e : V, y.pos e = none → ∀ i : Fin k,
        marginalGain f y e i ≤ marginalGain f x e i := by
  rfl

theorem isPairwiseMonotone_iff [DecidableEq V] (f : KSet V k → ℝ) :
    IsPairwiseMonotone f ↔
      ∀ x : KSet V k, ∀ e : V, x.pos e = none → ∀ i j : Fin k, i ≠ j →
        0 ≤ marginalGain f x e i + marginalGain f x e j := by
  rfl

theorem isMonotoneK_iff_monotone [Finite V] [DecidableEq V] (f : KSet V k → ℝ) :
    IsMonotoneK f ↔ Monotone f := by
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hmono x y hxy
    suffices ∀ n : ℕ, ∀ x y : KSet V k, x ≤ y → (y.supp \ x.supp).card = n → f x ≤ f y from
      this (y.supp \ x.supp).card x y hxy rfl
    intro n
    induction n with
    | zero =>
      intro x y hxy hcard
      have hsub : y.supp ⊆ x.supp := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hcard)
      have heq : x = y := by
        apply le_antisymm hxy
        intro e i hyi
        have hmem : e ∈ x.supp := hsub (KSet.mem_supp_iff_exists.mpr ⟨i, hyi⟩)
        rcases KSet.mem_supp_iff_exists.mp hmem with ⟨j, hxj⟩
        have hjeq := Option.some.inj ((hxy e j hxj).symm.trans hyi)
        rwa [← hjeq]
      rw [heq]
    | succ m ih =>
      intro x y hxy hcard
      obtain ⟨e, he⟩ : (y.supp \ x.supp).Nonempty := Finset.card_pos.mp (by omega)
      rw [Finset.mem_sdiff] at he
      rcases KSet.mem_supp_iff_exists.mp he.1 with ⟨i, hyi⟩
      have hxe : x.pos e = none := KSet.notMem_supp_iff.mp he.2
      have hstep : f x ≤ f (x.addElem e i) := (isMonotoneK_iff f).mp hmono x e hxe i
      have hle' : x.addElem e i ≤ y := by
        intro u j hu
        by_cases hue : u = e
        · subst hue
          rw [KSet.addElem_pos_self] at hu
          exact (Option.some.inj hu) ▸ hyi
        · rw [KSet.addElem_pos_of_ne _ hue] at hu
          exact hxy u j hu
      have hdiff : y.supp \ (x.addElem e i).supp = (y.supp \ x.supp).erase e := by
        ext u
        simp only [KSet.supp_addElem, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hcard' : (y.supp \ (x.addElem e i).supp).card = m := by
        rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr he), hcard]
        omega
      exact hstep.trans (ih (x.addElem e i) y hle' hcard')
  · intro hmono x e hxe i
    exact sub_nonneg.mpr (hmono (KSet.le_addElem hxe i))

/-! ### Bridge to `Cslib.Algorithms.Lean.Submodular.IsSubmodular` for $k = 1$ -/

/-- Canonical equivalence between $1$-sets on a finite type `V` and `Finset V` (`main.tex:152`). -/
def kSetOneEquiv [Fintype V] [DecidableEq V] : KSet V 1 ≃ Finset V where
  toFun x := x.supp
  invFun S := ⟨fun e ↦ if e ∈ S then some ⟨0, Nat.zero_lt_one⟩ else none⟩
  left_inv x := by
    apply KSet.ext
    funext e
    cases h : x.pos e with
    | none => simp [KSet.mem_supp, h]
    | some i =>
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst hi
      simp [KSet.mem_supp, h]
  right_inv S := by
    ext e
    by_cases h : e ∈ S <;> simp [KSet.mem_supp, h]

theorem kSetOneEquiv_kInf [Fintype V] [DecidableEq V] (x y : KSet V 1) :
    kSetOneEquiv (KSet.kInf x y) = kSetOneEquiv x ∩ kSetOneEquiv y := by
  ext e
  simp only [kSetOneEquiv, Equiv.coe_fn_mk, KSet.mem_supp, Finset.mem_inter, KSet.kInf_pos]
  cases hx : x.pos e <;> cases hy : y.pos e
  · simp
  · simp
  · simp
  · rename_i i j
    have hij : i = j := Subsingleton.elim _ _
    simp [hij]

theorem kSetOneEquiv_kSup [Fintype V] [DecidableEq V] (x y : KSet V 1) :
    kSetOneEquiv (KSet.kSup x y) = kSetOneEquiv x ∪ kSetOneEquiv y := by
  ext e
  simp only [kSetOneEquiv, Equiv.coe_fn_mk, KSet.mem_supp, Finset.mem_union, KSet.kSup_pos]
  cases hx : x.pos e <;> cases hy : y.pos e
  · simp
  · simp
  · simp
  · rename_i i j
    have hij : i = j := Subsingleton.elim _ _
    simp [hij]

/-- For $k = 1$, $k$-submodularity coincides with `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
(`main.tex:152, 290–291`). -/
theorem isKSubmodular_iff_cslib_isSubmodular [Fintype V] [DecidableEq V] (f : Finset V → ℝ) :
    IsKSubmodular (fun x : KSet V 1 ↦ f (kSetOneEquiv x)) ↔
      Cslib.Algorithms.Lean.Submodular.IsSubmodular f := by
  constructor
  · intro hk A B
    have h := hk (kSetOneEquiv.symm A) (kSetOneEquiv.symm B)
    dsimp only at h
    rw [kSetOneEquiv_kInf, kSetOneEquiv_kSup, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    linarith
  · intro hs x y
    have h := hs (kSetOneEquiv x) (kSetOneEquiv y)
    dsimp only
    rw [kSetOneEquiv_kInf, kSetOneEquiv_kSup]
    linarith

end Functions

/-! ## The $k$-Submodular Cover ($\mathsf{kSC}$) Problem (Definition 1, `main.tex:149–151`) -/

section KSCProblem

/-- An instance $(V, f, k, T)$ of the monotone $k$-Submodular Cover ($\mathsf{kSC}$) problem
satisfying all standing hypotheses of Sections 1 and 2 (`main.tex:149–151, 259, 290–293`):
finite ground set `V`, integer `k ≥ 2`, non-negative normalized monotone $k$-submodular
objective `f : KSet V k → ℝ`, and threshold `T` attained by at least one $k$-set. -/
structure KSCInstance (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) where
  /-- Standing assumption $k \ge 2$ (`main.tex:290`). -/
  hk : 2 ≤ k
  /-- Objective function $f : (k+1)^V \to \mathbb{R}_+$ (`main.tex:262`). -/
  f : KSet V k → ℝ
  /-- Non-negativity $f(\mathbf{x}) \ge 0$ (`main.tex:259`). -/
  nonneg : ∀ x : KSet V k, 0 ≤ f x
  /-- Normalization $f(\mathbf{0}) = 0$ (`main.tex:259`). -/
  normalized : f KSet.empty = 0
  /-- $k$-submodularity (`main.tex:265`). -/
  ksubmodular : IsKSubmodular f
  /-- Monotonicity (`main.tex:274–278, 302`). -/
  monotone : IsMonotoneK f
  /-- Threshold $T \ge 0$ (`main.tex:149–151`). -/
  T : ℝ
  /-- Threshold non-negativity. -/
  T_nonneg : 0 ≤ T
  /-- Feasibility: $T \le \max_{\mathbf{x} \in (k+1)^V} f(\mathbf{x})$ (`main.tex:149`). -/
  feasible : ∃ x : KSet V k, T ≤ f x

namespace KSCInstance

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- A $k$-set $\mathbf{x}$ is feasible for a $\mathsf{kSC}$ instance if $f(\mathbf{x}) \ge T$
(`main.tex:150`). -/
def IsFeasible (inst : KSCInstance V k) (x : KSet V k) : Prop :=
  inst.T ≤ inst.f x

theorem isFeasible_iff (inst : KSCInstance V k) (x : KSet V k) :
    inst.IsFeasible x ↔ inst.T ≤ inst.f x := by
  rfl

/-- A $k$-set $\mathbf{o}$ is an optimal solution for `inst` if it is feasible and minimizes
$|\mathrm{supp}(\mathbf{x})|$ among all feasible $k$-sets (`main.tex:150, 293`). -/
def IsOptimal (inst : KSCInstance V k) (o : KSet V k) : Prop :=
  inst.IsFeasible o ∧ ∀ x : KSet V k, inst.IsFeasible x → o.size ≤ x.size

theorem isOptimal_iff (inst : KSCInstance V k) (o : KSet V k) :
    inst.IsOptimal o ↔ inst.IsFeasible o ∧ ∀ x : KSet V k, inst.IsFeasible x → o.size ≤ x.size := by
  rfl

/-- The optimal cost $\mathsf{opt} = |\mathrm{supp}(\mathbf{o})|$ (`main.tex:293`), defined as
the minimum support size of a feasible $k$-set. -/
noncomputable def optSize (inst : KSCInstance V k) : ℕ :=
  sInf { m : ℕ | ∃ x : KSet V k, inst.IsFeasible x ∧ x.size = m }

theorem exists_optimal (inst : KSCInstance V k) :
    ∃ o : KSet V k, inst.IsOptimal o ∧ o.size = inst.optSize := by
  have hne : { m : ℕ | ∃ x : KSet V k, inst.IsFeasible x ∧ x.size = m }.Nonempty := by
    rcases inst.feasible with ⟨x, hx⟩
    exact ⟨x.size, x, hx, rfl⟩
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨o, ho_feas, ho_sz⟩
  refine ⟨o, ⟨ho_feas, fun x hx ↦ ?_⟩, ho_sz⟩
  rw [ho_sz]
  exact Nat.sInf_le ⟨x, hx, rfl⟩

theorem optSize_le_of_isFeasible (inst : KSCInstance V k) {x : KSet V k}
    (hx : inst.IsFeasible x) : inst.optSize ≤ x.size :=
  Nat.sInf_le ⟨x, hx, rfl⟩

theorem optSize_eq_of_isOptimal (inst : KSCInstance V k) {o : KSet V k}
    (ho : inst.IsOptimal o) : inst.optSize = o.size := by
  apply le_antisymm
  · exact inst.optSize_le_of_isFeasible ho.1
  · rcases inst.exists_optimal with ⟨o', ho', hsz⟩
    rw [← hsz]
    exact ho.2 o' ho'.1

theorem optSize_le_card (inst : KSCInstance V k) : inst.optSize ≤ Fintype.card V := by
  rcases inst.exists_optimal with ⟨o, _, hsz⟩
  rw [← hsz]
  exact o.size_le_card

theorem optSize_pos_of_T_pos (inst : KSCInstance V k) (hT : 0 < inst.T) :
    0 < inst.optSize := by
  rcases inst.exists_optimal with ⟨o, ho, hsz⟩
  rw [← hsz]
  by_contra h0
  have hemp : o = KSet.empty := by
    have hcard : o.supp.card = 0 := by
      rw [← KSet.size]
      omega
    apply KSet.ext
    funext e
    rw [KSet.empty_pos, ← KSet.notMem_supp_iff, Finset.card_eq_zero.mp hcard]
    exact Finset.notMem_empty e
  have hf0 : inst.f o = 0 := hemp ▸ inst.normalized
  have hle : inst.T ≤ 0 := hf0 ▸ ho.1
  linarith

/-- A $k$-set $\mathbf{s}$ achieves a $(\delta_1, \delta_2)$-bicriteria approximation for `inst`
(`main.tex:296–298`) if $|\mathrm{supp}(\mathbf{s})| \le \delta_1 \cdot \mathsf{opt}$ and
$f(\mathbf{s}) \ge \delta_2 \cdot T$. -/
def IsBicriteriaApprox (inst : KSCInstance V k) (δ₁ δ₂ : ℝ) (s : KSet V k) : Prop :=
  (s.size : ℝ) ≤ δ₁ * (inst.optSize : ℝ) ∧ δ₂ * inst.T ≤ inst.f s

theorem isBicriteriaApprox_iff (inst : KSCInstance V k) (δ₁ δ₂ : ℝ) (s : KSet V k) :
    inst.IsBicriteriaApprox δ₁ δ₂ s ↔
      (s.size : ℝ) ≤ δ₁ * (inst.optSize : ℝ) ∧ δ₂ * inst.T ≤ inst.f s := by
  rfl

end KSCInstance

end KSCProblem

end Papers.arxiv_2511_00869
