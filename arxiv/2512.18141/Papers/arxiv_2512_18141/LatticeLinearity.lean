module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Streit, Vijay K. Garg, "Constrained
   Cuts, Flows, and Lattice-Linearity", arXiv:2512.18141, https://arxiv.org/abs/2512.18141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Birkhoff

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Lattice-Linear Predicates and $k$-Transition Bounds

Formalizes the order-theoretic and lattice-linear predicate foundations of Robert Streit and
Vijay K. Garg, *"Constrained Cuts, Flows, and Lattice-Linearity"* (`arXiv:2512.18141`),
Sections 3.1 and 4.2.

## Main definitions

* `Papers.arxiv_2512_18141.birkhoffRepresentation`: Birkhoff's representation theorem for finite
  nonempty distributive lattices (`main.tex:379-381`), recalling `OrderIso.lowerSetSupIrred`.
* `Papers.arxiv_2512_18141.IsExtendedSupIrred`: extended join-irreducibility (`main.tex:372`).
* `Papers.arxiv_2512_18141.IsForbidden`, `IsLatticeLinear`, `IsDualForbidden`,
  `IsDualLatticeLinear`, `IsRegular`: lattice-linearity on coordinate lattices
  `(i : ι) → α i` with linearly ordered coordinates (and specialized to bounded real boxes
  `BoundedRealBox U` and finite powerset lattices `Finset ι`).
* `Papers.arxiv_2512_18141.IsProgressAdv`, `IsStrongAdv`: weak (progress) and strong
  advancement operators on `Finset ι` (`main.tex:546-549`).
* `Papers.arxiv_2512_18141.IsKTransition`: $k$-transition predicates along chains in a preorder
  (`main.tex:998-1001`, Definition `defn:k-transition`).
* `Papers.arxiv_2512_18141.llpLoop`, `llpSolve`: abstract LLP fixed-point iteration returning
  the least satisfying element above a start state together with its round count.

## Main results

* `Papers.arxiv_2512_18141.isLatticeLinear_and` (Lemma `lem:basic-LLP`, `main.tex:519-521`):
  conjunction preserves lattice-linearity (and regularity).
* `Papers.arxiv_2512_18141.isLatticeLinear_iff_inf_closed` (Proposition `prop:semilattice-rep`,
  `main.tex:525-529`): lattice-linearity is equivalent to closure under binary meet on finite
  nonempty coordinate lattices (including `BoundedRealBox U` and `Finset ι`).
* `Papers.arxiv_2512_18141.isKTransition_and` (Lemma `lem:k-trans-conj`, `main.tex:1048-1052`):
  conjunction of $k_1$- and $k_2$-transition predicates is $(k_1 + k_2)$-transition.
* `Papers.arxiv_2512_18141.llpSolve_correct` and `llpLoop_rounds_le_of_kTransition`: exact
  least-element correctness of LLP iteration and the sharp `≤ k + 1` round bound under strong
  advancement of both conjuncts (`main.tex:1010-1044`).
-/

public section

namespace Papers.arxiv_2512_18141

/-! ### Birkhoff's Representation Theorem (`main.tex:379-381`) -/

/-- **Birkhoff's Representation Theorem** (`main.tex:379-381`): every finite nonempty distributive
lattice is order-isomorphic to the lattice of order ideals (`LowerSet`) of its poset of
join-irreducible elements (`SupIrred`), recalling Mathlib's `OrderIso.lowerSetSupIrred`. -/
noncomputable def birkhoffRepresentation (L : Type*) [DistribLattice L] [Fintype L]
    [OrderBot L] : L ≃o LowerSet {a : L // SupIrred a} := by
  classical
  exact OrderIso.lowerSetSupIrred

/-- Membership characterization of `birkhoffRepresentation`: a join-irreducible element `x`
belongs to the order ideal of `a` iff `x.val ≤ a`. -/
theorem mem_birkhoffRepresentation_iff {L : Type*} [DistribLattice L] [Fintype L] [OrderBot L]
    (a : L) (x : {a : L // SupIrred a}) :
    x ∈ birkhoffRepresentation L a ↔ x.val ≤ a := by
  classical
  dsimp only [birkhoffRepresentation]
  rfl

/-- Extended join-irreducibility (`main.tex:372`): `i` cannot be expressed as a join of two
elements both different from `i`. Unlike Mathlib's `SupIrred`, this includes the bottom element
when one exists. -/
@[expose] def IsExtendedSupIrred {L : Type*} [SemilatticeSup L] (i : L) : Prop :=
  ∀ x y : L, x ⊔ y = i → x = i ∨ y = i

/-- Every strictly join-irreducible element (`SupIrred`) is extended join-irreducible. -/
theorem isExtendedSupIrred_of_supIrred {L : Type*} [SemilatticeSup L] {i : L}
    (hi : SupIrred i) : IsExtendedSupIrred i :=
  hi.2

/-- The bottom element of a lattice is extended join-irreducible. -/
theorem isExtendedSupIrred_bot {L : Type*} [SemilatticeSup L] [OrderBot L] :
    IsExtendedSupIrred (⊥ : L) := by
  intro x y hxy
  exact Or.inl (le_bot_iff.mp (le_sup_left.trans_eq hxy))

/-- Extended join-irreducibility is equivalent to being strictly join-irreducible or bottom. -/
theorem isExtendedSupIrred_iff_supIrred_or_eq_bot {L : Type*} [SemilatticeSup L] [OrderBot L]
    {i : L} : IsExtendedSupIrred i ↔ SupIrred i ∨ i = ⊥ := by
  constructor
  · intro hi
    by_cases hbot : i = ⊥
    · exact Or.inr hbot
    · left
      exact ⟨fun hmin ↦ hbot (le_antisymm (hmin bot_le) bot_le), hi⟩
  · rintro (hi | rfl)
    · exact hi.2
    · exact isExtendedSupIrred_bot

/-! ### Lattice-Linearity on Coordinate Distributive Lattices (`main.tex:481-535`) -/

section CoordinateLattice

variable {ι : Type*} {α : ι → Type*}

/-- Coordinate `i` is *forbidden* in configuration `G` with respect to predicate `B`
(`main.tex:489-500`): every configuration `H ≥ G` agreeing with `G` at coordinate `i` falsifies
`B`. -/
@[expose] def IsForbidden [∀ i, LE (α i)] (B : ((i : ι) → α i) → Prop)
    (G : (i : ι) → α i) (i : ι) : Prop :=
  ∀ H : (j : ι) → α j, G ≤ H → G i = H i → ¬ B H

/-- Predicate `B` is *lattice-linear* (`main.tex:490-492`): every configuration falsifying `B`
admits a forbidden coordinate. -/
@[expose] def IsLatticeLinear [∀ i, LE (α i)] (B : ((i : ι) → α i) → Prop) : Prop :=
  ∀ G : (i : ι) → α i, ¬ B G → ∃ i : ι, IsForbidden B G i

/-- Coordinate `i` is *dual-forbidden* in `G` with respect to `B` (`main.tex:531`): every
configuration `H ≤ G` agreeing with `G` at coordinate `i` falsifies `B`. -/
@[expose] def IsDualForbidden [∀ i, LE (α i)] (B : ((i : ι) → α i) → Prop)
    (G : (i : ι) → α i) (i : ι) : Prop :=
  ∀ H : (j : ι) → α j, H ≤ G → H i = G i → ¬ B H

/-- Predicate `B` is *dual lattice-linear* (`main.tex:531-533`). -/
@[expose] def IsDualLatticeLinear [∀ i, LE (α i)] (B : ((i : ι) → α i) → Prop) : Prop :=
  ∀ G : (i : ι) → α i, ¬ B G → ∃ i : ι, IsDualForbidden B G i

/-- Predicate `B` is *regular* (`main.tex:534-535`) if it is both lattice-linear and dual
lattice-linear. -/
@[expose] def IsRegular [∀ i, LE (α i)] (B : ((i : ι) → α i) → Prop) : Prop :=
  IsLatticeLinear B ∧ IsDualLatticeLinear B

/-- **Lemma `lem:basic-LLP`** (`main.tex:519-521`): the conjunction of two lattice-linear
predicates is lattice-linear. -/
theorem isLatticeLinear_and [∀ i, LE (α i)] {B₁ B₂ : ((i : ι) → α i) → Prop}
    (h₁ : IsLatticeLinear B₁) (h₂ : IsLatticeLinear B₂) :
    IsLatticeLinear (fun G ↦ B₁ G ∧ B₂ G) := by
  intro G hG
  by_cases hB₁ : B₁ G
  · have hB₂ : ¬ B₂ G := fun h ↦ hG ⟨hB₁, h⟩
    obtain ⟨i, hi⟩ := h₂ G hB₂
    exact ⟨i, fun H hle heq hH ↦ hi H hle heq hH.2⟩
  · obtain ⟨i, hi⟩ := h₁ G hB₁
    exact ⟨i, fun H hle heq hH ↦ hi H hle heq hH.1⟩

/-- Conjunction preserves dual lattice-linearity (`main.tex:532-535`). -/
theorem isDualLatticeLinear_and [∀ i, LE (α i)] {B₁ B₂ : ((i : ι) → α i) → Prop}
    (h₁ : IsDualLatticeLinear B₁) (h₂ : IsDualLatticeLinear B₂) :
    IsDualLatticeLinear (fun G ↦ B₁ G ∧ B₂ G) := by
  intro G hG
  by_cases hB₁ : B₁ G
  · have hB₂ : ¬ B₂ G := fun h ↦ hG ⟨hB₁, h⟩
    obtain ⟨i, hi⟩ := h₂ G hB₂
    exact ⟨i, fun H hle heq hH ↦ hi H hle heq hH.2⟩
  · obtain ⟨i, hi⟩ := h₁ G hB₁
    exact ⟨i, fun H hle heq hH ↦ hi H hle heq hH.1⟩

/-- Conjunction preserves regularity (`main.tex:534-535`). -/
theorem isRegular_and [∀ i, LE (α i)] {B₁ B₂ : ((i : ι) → α i) → Prop}
    (h₁ : IsRegular B₁) (h₂ : IsRegular B₂) :
    IsRegular (fun G ↦ B₁ G ∧ B₂ G) :=
  ⟨isLatticeLinear_and h₁.1 h₂.1, isDualLatticeLinear_and h₁.2 h₂.2⟩

/-- Constant `True` predicate is regular. -/
theorem isRegular_const_true [∀ i, LE (α i)] :
    IsRegular (fun _ : (i : ι) → α i ↦ True) :=
  ⟨fun _ h ↦ absurd trivial h, fun _ h ↦ absurd trivial h⟩

/-- Closure of a predicate under finite nonempty meets `Finset.inf'`. -/
theorem inf'_closed {L : Type*} [SemilatticeInf L] {B : L → Prop}
    (hinf : ∀ x y, B x → B y → B (x ⊓ y)) {κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (f : κ → L) (hf : ∀ i ∈ s, B (f i)) : B (s.inf' hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons]
    exact hinf (f a) (s.inf' hs f) (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- Closure of a predicate under finite nonempty joins `Finset.sup'`. -/
theorem sup'_closed {L : Type*} [SemilatticeSup L] {B : L → Prop}
    (hsup : ∀ x y, B x → B y → B (x ⊔ y)) {κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (f : κ → L) (hf : ∀ i ∈ s, B (f i)) : B (s.sup' hs f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons]
    exact hsup (f a) (s.sup' hs f) (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- **Proposition `prop:semilattice-rep`** (`main.tex:525-529`): on a finite nonempty product of
linearly ordered coordinates, a predicate is lattice-linear if and only if its satisfying set is
closed under binary meet. -/
theorem isLatticeLinear_iff_inf_closed [Finite ι] [Nonempty ι] [∀ i, LinearOrder (α i)]
    {B : ((i : ι) → α i) → Prop} :
    IsLatticeLinear B ↔ ∀ G H, B G → B H → B (G ⊓ H) := by
  have := Fintype.ofFinite ι
  constructor
  · intro hll G H hG hH
    by_contra hGH
    obtain ⟨i, hi⟩ := hll (G ⊓ H) hGH
    rcases min_choice (G i) (H i) with hmin | hmin
    · exact hi G inf_le_left hmin hG
    · exact hi H inf_le_right hmin hH
  · intro hinf G hG
    by_contra hno
    push Not at hno
    have hex : ∀ i : ι, ∃ H : (j : ι) → α j, G ≤ H ∧ G i = H i ∧ B H := by
      intro i
      have hi := hno i
      unfold IsForbidden at hi
      push Not at hi
      exact hi
    choose H hle heq hB using hex
    have hinfB : B (Finset.univ.inf' Finset.univ_nonempty H) :=
      inf'_closed hinf Finset.univ Finset.univ_nonempty H (fun i _ ↦ hB i)
    have heqG : Finset.univ.inf' Finset.univ_nonempty H = G := by
      apply le_antisymm
      · intro j
        calc (Finset.univ.inf' Finset.univ_nonempty H) j
            ≤ H j j := Finset.inf'_le (f := H) (Finset.mem_univ j) j
          _ = G j := (heq j).symm
      · exact Finset.le_inf' Finset.univ_nonempty H (fun i _ ↦ hle i)
    exact hG (heqG ▸ hinfB)

/-- Dual counterpart of Proposition `prop:semilattice-rep` (`main.tex:531-533`): dual
lattice-linearity is equivalent to closure under binary join. -/
theorem isDualLatticeLinear_iff_sup_closed [Finite ι] [Nonempty ι] [∀ i, LinearOrder (α i)]
    {B : ((i : ι) → α i) → Prop} :
    IsDualLatticeLinear B ↔ ∀ G H, B G → B H → B (G ⊔ H) := by
  have := Fintype.ofFinite ι
  constructor
  · intro hdll G H hG hH
    by_contra hGH
    obtain ⟨i, hi⟩ := hdll (G ⊔ H) hGH
    rcases max_choice (G i) (H i) with hmax | hmax
    · exact hi G le_sup_left hmax.symm hG
    · exact hi H le_sup_right hmax.symm hH
  · intro hsup G hG
    by_contra hno
    push Not at hno
    have hex : ∀ i : ι, ∃ H : (j : ι) → α j, H ≤ G ∧ H i = G i ∧ B H := by
      intro i
      have hi := hno i
      unfold IsDualForbidden at hi
      push Not at hi
      exact hi
    choose H hle heq hB using hex
    have hsupB : B (Finset.univ.sup' Finset.univ_nonempty H) :=
      sup'_closed hsup Finset.univ Finset.univ_nonempty H (fun i _ ↦ hB i)
    have heqG : Finset.univ.sup' Finset.univ_nonempty H = G := by
      apply le_antisymm
      · exact Finset.sup'_le Finset.univ_nonempty H (fun i _ ↦ hle i)
      · intro j
        calc G j = H j j := (heq j).symm
          _ ≤ (Finset.univ.sup' Finset.univ_nonempty H) j :=
            Finset.le_sup' (f := H) (Finset.mem_univ j) j
    exact hG (heqG ▸ hsupB)

/-- Regularity characterization (`main.tex:534-535`): a predicate on a finite nonempty coordinate
lattice is regular if and only if its satisfying preimage is a sublattice. -/
theorem isRegular_iff_sublattice [Finite ι] [Nonempty ι] [∀ i, LinearOrder (α i)]
    {B : ((i : ι) → α i) → Prop} :
    IsRegular B ↔
      (∀ G H, B G → B H → B (G ⊓ H)) ∧ (∀ G H, B G → B H → B (G ⊔ H)) :=
  and_congr isLatticeLinear_iff_inf_closed isDualLatticeLinear_iff_sup_closed

/-- Bounded non-negative real vector lattice (`main.tex:482-483`): vectors in `ℝ^ι` with
`0 ≤ G i ≤ U i` for every coordinate `i`. -/
abbrev BoundedRealBox {ι : Type*} (U : ι → ℝ) : Type _ :=
  (i : ι) → Set.Icc (0 : ℝ) (U i)

/-- Specialization of Proposition `prop:semilattice-rep` to the paper's bounded real vector
lattice `BoundedRealBox U` (`main.tex:482-483, 525-529`). -/
theorem isLatticeLinear_boundedRealBox_iff_inf_closed [Finite ι] [Nonempty ι] {U : ι → ℝ}
    {B : BoundedRealBox U → Prop} :
    IsLatticeLinear B ↔ ∀ G H, B G → B H → B (G ⊓ H) :=
  isLatticeLinear_iff_inf_closed

end CoordinateLattice

/-! ### Finite Subset Lattices (`Finset ι`) and Advancement Operators -/

section FinsetLatticeDefs

variable {ι : Type*}

/-- Element `i` is *forbidden* in subset `S : Finset ι` for predicate `B` (`main.tex:697`):
no superset `T ⊇ S` agreeing with `S` at `i` satisfies `B`. -/
@[expose] def IsForbiddenFinset (B : Finset ι → Prop) (S : Finset ι) (i : ι) : Prop :=
  ∀ T : Finset ι, S ⊆ T → (i ∈ S ↔ i ∈ T) → ¬ B T

/-- Predicate `B : Finset ι → Prop` is *lattice-linear* on `(2^ι, ⊆)`. -/
@[expose] def IsLatticeLinearFinset (B : Finset ι → Prop) : Prop :=
  ∀ S : Finset ι, ¬ B S → ∃ i : ι, IsForbiddenFinset B S i

/-- Element `i` is *dual-forbidden* in subset `S : Finset ι` for predicate `B`. -/
@[expose] def IsDualForbiddenFinset (B : Finset ι → Prop) (S : Finset ι) (i : ι) : Prop :=
  ∀ T : Finset ι, T ⊆ S → (i ∈ T ↔ i ∈ S) → ¬ B T

/-- Predicate `B : Finset ι → Prop` is *dual lattice-linear* on `(2^ι, ⊆)`. -/
@[expose] def IsDualLatticeLinearFinset (B : Finset ι → Prop) : Prop :=
  ∀ S : Finset ι, ¬ B S → ∃ i : ι, IsDualForbiddenFinset B S i

/-- Predicate `B : Finset ι → Prop` is *regular* on `(2^ι, ⊆)`. -/
@[expose] def IsRegularFinset (B : Finset ι → Prop) : Prop :=
  IsLatticeLinearFinset B ∧ IsDualLatticeLinearFinset B

/-- Conjunction preserves lattice-linearity on `Finset ι` (`lem:basic-LLP`). -/
theorem isLatticeLinearFinset_and {B₁ B₂ : Finset ι → Prop}
    (h₁ : IsLatticeLinearFinset B₁) (h₂ : IsLatticeLinearFinset B₂) :
    IsLatticeLinearFinset (fun S ↦ B₁ S ∧ B₂ S) := by
  intro S hS
  by_cases hB₁ : B₁ S
  · have hB₂ : ¬ B₂ S := fun h ↦ hS ⟨hB₁, h⟩
    obtain ⟨i, hi⟩ := h₂ S hB₂
    exact ⟨i, fun T hsub hiff hT ↦ hi T hsub hiff hT.2⟩
  · obtain ⟨i, hi⟩ := h₁ S hB₁
    exact ⟨i, fun T hsub hiff hT ↦ hi T hsub hiff hT.1⟩

/-- Conjunction preserves dual lattice-linearity on `Finset ι`. -/
theorem isDualLatticeLinearFinset_and {B₁ B₂ : Finset ι → Prop}
    (h₁ : IsDualLatticeLinearFinset B₁) (h₂ : IsDualLatticeLinearFinset B₂) :
    IsDualLatticeLinearFinset (fun S ↦ B₁ S ∧ B₂ S) := by
  intro S hS
  by_cases hB₁ : B₁ S
  · have hB₂ : ¬ B₂ S := fun h ↦ hS ⟨hB₁, h⟩
    obtain ⟨i, hi⟩ := h₂ S hB₂
    exact ⟨i, fun T hsub hiff hT ↦ hi T hsub hiff hT.2⟩
  · obtain ⟨i, hi⟩ := h₁ S hB₁
    exact ⟨i, fun T hsub hiff hT ↦ hi T hsub hiff hT.1⟩

/-- Conjunction preserves regularity on `Finset ι`. -/
theorem isRegularFinset_and {B₁ B₂ : Finset ι → Prop}
    (h₁ : IsRegularFinset B₁) (h₂ : IsRegularFinset B₂) :
    IsRegularFinset (fun S ↦ B₁ S ∧ B₂ S) :=
  ⟨isLatticeLinearFinset_and h₁.1 h₂.1, isDualLatticeLinearFinset_and h₁.2 h₂.2⟩

/-- On `Finset ι`, any `B`-satisfying superset `T ⊇ S` must contain every forbidden element
lying outside `S`. -/
theorem mem_of_isForbiddenFinset {B : Finset ι → Prop} {S T : Finset ι} {i : ι}
    (hforb : IsForbiddenFinset B S i) (hiS : i ∉ S) (hsub : S ⊆ T) (hBT : B T) : i ∈ T := by
  by_contra hiT
  exact hforb T hsub (by simp [hiS, hiT]) hBT

/-- Whenever a `B`-satisfying superset of `S` exists, no element already in `S` is forbidden. -/
theorem not_mem_of_isForbiddenFinset_of_exists {B : Finset ι → Prop} {S : Finset ι} {i : ι}
    (hforb : IsForbiddenFinset B S i) (hex : ∃ T, S ⊆ T ∧ B T) : i ∉ S := by
  obtain ⟨T, hsub, hBT⟩ := hex
  intro hiS
  exact hforb T hsub ⟨fun _ ↦ hsub hiS, fun _ ↦ hiS⟩ hBT

end FinsetLatticeDefs

section FinsetLatticeIso

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Order isomorphism `Finset ι ≃o (ι → Bool)` for a finite ground set `ι`. -/
@[expose] def finsetIndicatorIso : Finset ι ≃o (ι → Bool) where
  toFun S i := decide (i ∈ S)
  invFun f := Finset.univ.filter fun i ↦ f i = true
  left_inv S := by ext i; simp
  right_inv f := by funext i; simp
  map_rel_iff' := by
    intro S T
    change (∀ i, decide (i ∈ S) ≤ decide (i ∈ T)) ↔ S ⊆ T
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    rfl

@[simp] theorem finsetIndicatorIso_apply (S : Finset ι) (i : ι) :
    finsetIndicatorIso S i = decide (i ∈ S) := rfl

@[simp] theorem mem_finsetIndicatorIso_symm (f : ι → Bool) (i : ι) :
    i ∈ finsetIndicatorIso.symm f ↔ f i = true := by
  change i ∈ Finset.univ.filter (fun j ↦ f j = true) ↔ f i = true
  simp

theorem isForbiddenFinset_iff_indicator (B : Finset ι → Prop) (S : Finset ι) (i : ι) :
    IsForbiddenFinset B S i ↔
      IsForbidden (fun f : ι → Bool ↦ B (finsetIndicatorIso.symm f))
        (finsetIndicatorIso S) i := by
  constructor
  · intro h H hle heq hBH
    have hsub : S ⊆ finsetIndicatorIso.symm H := by
      simpa [finsetIndicatorIso.le_symm_apply] using hle
    have hiff : i ∈ S ↔ i ∈ finsetIndicatorIso.symm H := by
      rw [mem_finsetIndicatorIso_symm]
      have h1 : decide (i ∈ S) = H i := heq
      rw [← h1, decide_eq_true_eq]
    exact h (finsetIndicatorIso.symm H) hsub hiff hBH
  · intro h T hsub hiff hBT
    have hle : finsetIndicatorIso S ≤ finsetIndicatorIso T :=
      finsetIndicatorIso.monotone hsub
    have heq : finsetIndicatorIso S i = finsetIndicatorIso T i := by
      simp [hiff]
    exact h (finsetIndicatorIso T) hle heq (by simpa using hBT)

theorem isLatticeLinearFinset_iff_indicator (B : Finset ι → Prop) :
    IsLatticeLinearFinset B ↔
      IsLatticeLinear (fun f : ι → Bool ↦ B (finsetIndicatorIso.symm f)) := by
  constructor
  · intro h G hG
    obtain ⟨i, hi⟩ := h (finsetIndicatorIso.symm G) hG
    refine ⟨i, ?_⟩
    simpa [isForbiddenFinset_iff_indicator] using hi
  · intro h S hS
    obtain ⟨i, hi⟩ := h (finsetIndicatorIso S) (by simpa using hS)
    exact ⟨i, (isForbiddenFinset_iff_indicator B S i).mpr hi⟩

theorem isDualForbiddenFinset_iff_indicator (B : Finset ι → Prop) (S : Finset ι) (i : ι) :
    IsDualForbiddenFinset B S i ↔
      IsDualForbidden (fun f : ι → Bool ↦ B (finsetIndicatorIso.symm f))
        (finsetIndicatorIso S) i := by
  constructor
  · intro h H hle heq hBH
    have hsub : finsetIndicatorIso.symm H ⊆ S := by
      simpa [finsetIndicatorIso.symm_apply_le] using hle
    have hiff : i ∈ finsetIndicatorIso.symm H ↔ i ∈ S := by
      rw [mem_finsetIndicatorIso_symm]
      have h1 : H i = decide (i ∈ S) := heq
      rw [h1, decide_eq_true_eq]
    exact h (finsetIndicatorIso.symm H) hsub hiff hBH
  · intro h T hsub hiff hBT
    have hle : finsetIndicatorIso T ≤ finsetIndicatorIso S :=
      finsetIndicatorIso.monotone hsub
    have heq : finsetIndicatorIso T i = finsetIndicatorIso S i := by
      simp [hiff]
    exact h (finsetIndicatorIso T) hle heq (by simpa using hBT)

theorem isDualLatticeLinearFinset_iff_indicator (B : Finset ι → Prop) :
    IsDualLatticeLinearFinset B ↔
      IsDualLatticeLinear (fun f : ι → Bool ↦ B (finsetIndicatorIso.symm f)) := by
  constructor
  · intro h G hG
    obtain ⟨i, hi⟩ := h (finsetIndicatorIso.symm G) hG
    refine ⟨i, ?_⟩
    simpa [isDualForbiddenFinset_iff_indicator] using hi
  · intro h S hS
    obtain ⟨i, hi⟩ := h (finsetIndicatorIso S) (by simpa using hS)
    exact ⟨i, (isDualForbiddenFinset_iff_indicator B S i).mpr hi⟩

end FinsetLatticeIso

section FinsetLatticeSemilattice

variable {ι : Type*} [DecidableEq ι]

/-- Meet-closure characterization of lattice-linearity on `Finset ι` (`prop:semilattice-rep`). -/
theorem isLatticeLinearFinset_iff_inter_closed [Finite ι] [Nonempty ι] {B : Finset ι → Prop} :
    IsLatticeLinearFinset B ↔ ∀ S T, B S → B T → B (S ∩ T) := by
  have := Fintype.ofFinite ι
  rw [isLatticeLinearFinset_iff_indicator, isLatticeLinear_iff_inf_closed]
  constructor
  · intro h S T hS hT
    have hST := h (finsetIndicatorIso S) (finsetIndicatorIso T) (by simpa using hS)
      (by simpa using hT)
    have hmap : finsetIndicatorIso.symm (finsetIndicatorIso S ⊓ finsetIndicatorIso T) = S ∩ T := by
      rw [map_inf]
      simp
    rwa [hmap] at hST
  · intro h G H hG hH
    have hmap : finsetIndicatorIso.symm (G ⊓ H) =
        finsetIndicatorIso.symm G ∩ finsetIndicatorIso.symm H :=
      map_inf finsetIndicatorIso.symm G H
    rw [hmap]
    exact h _ _ hG hH

/-- Join-closure characterization of dual lattice-linearity on `Finset ι`. -/
theorem isDualLatticeLinearFinset_iff_union_closed [Finite ι] [Nonempty ι] {B : Finset ι → Prop} :
    IsDualLatticeLinearFinset B ↔ ∀ S T, B S → B T → B (S ∪ T) := by
  have := Fintype.ofFinite ι
  rw [isDualLatticeLinearFinset_iff_indicator, isDualLatticeLinear_iff_sup_closed]
  constructor
  · intro h S T hS hT
    have hST := h (finsetIndicatorIso S) (finsetIndicatorIso T) (by simpa using hS)
      (by simpa using hT)
    have hmap : finsetIndicatorIso.symm (finsetIndicatorIso S ⊔ finsetIndicatorIso T) = S ∪ T := by
      rw [map_sup]
      simp
    rwa [hmap] at hST
  · intro h G H hG hH
    have hmap : finsetIndicatorIso.symm (G ⊔ H) =
        finsetIndicatorIso.symm G ∪ finsetIndicatorIso.symm H :=
      map_sup finsetIndicatorIso.symm G H
    rw [hmap]
    exact h _ _ hG hH

/-- Sublattice characterization of regularity on `Finset ι`. -/
theorem isRegularFinset_iff_sublattice [Finite ι] [Nonempty ι] {B : Finset ι → Prop} :
    IsRegularFinset B ↔
      (∀ S T, B S → B T → B (S ∩ T)) ∧ (∀ S T, B S → B T → B (S ∪ T)) :=
  and_congr isLatticeLinearFinset_iff_inter_closed isDualLatticeLinearFinset_iff_union_closed

/-- If `B` is intersection-closed and satisfiable above `S`, then there is a unique least
`B`-satisfying superset `S* ⊇ S`, and the forbidden elements of `S` are precisely `S* \ S`. -/
theorem exists_least_superset_and_forbidden_eq [Finite ι] {B : Finset ι → Prop}
    (hinter : ∀ X Y, B X → B Y → B (X ∩ Y)) {S : Finset ι} (hex : ∃ T, S ⊆ T ∧ B T) :
    ∃ Sstar : Finset ι, S ⊆ Sstar ∧ B Sstar ∧
      (∀ T, S ⊆ T → B T → Sstar ⊆ T) ∧
      (∀ i, IsForbiddenFinset B S i ↔ i ∈ Sstar \ S) := by
  classical
  have := Fintype.ofFinite ι
  let cands : Finset (Finset ι) := Finset.univ.filter fun T ↦ S ⊆ T ∧ B T
  have hne : cands.Nonempty := by
    obtain ⟨T, hsub, hBT⟩ := hex
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hsub, hBT⟩⟩
  let Sstar : Finset ι := cands.inf' hne id
  have hsub : S ⊆ Sstar := Finset.le_inf' hne id fun T hT ↦ (Finset.mem_filter.mp hT).2.1
  have hBstar : B Sstar :=
    inf'_closed hinter cands hne id fun T hT ↦ (Finset.mem_filter.mp hT).2.2
  have hleast : ∀ T, S ⊆ T → B T → Sstar ⊆ T := fun T hST hBT ↦
    Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hST, hBT⟩)
  refine ⟨Sstar, hsub, hBstar, hleast, fun i ↦ ?_⟩
  constructor
  · intro hforb
    have hiS : i ∉ S := not_mem_of_isForbiddenFinset_of_exists hforb hex
    exact Finset.mem_sdiff.mpr ⟨mem_of_isForbiddenFinset hforb hiS hsub hBstar, hiS⟩
  · intro hi T hST hiff hBT
    obtain ⟨hiStar, hiS⟩ := Finset.mem_sdiff.mp hi
    exact hiS (hiff.mpr (hleast T hST hBT hiStar))

end FinsetLatticeSemilattice

section FinsetAdvancement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A *progress (efficient) advancement* operator for predicate `B` on `Finset ι`: it only
returns forbidden elements outside `S`, and whenever `¬ B S` and a satisfying superset exists,
it returns at least one forbidden element. -/
structure IsProgressAdv (B : Finset ι → Prop) (adv : Finset ι → Finset ι) : Prop where
  /-- Every returned element lies outside `S` and is forbidden in `S`. -/
  sound : ∀ S, ∀ i ∈ adv S, i ∉ S ∧ IsForbiddenFinset B S i
  /-- Nonempty progress whenever `B S` is false yet satisfiable above `S`. -/
  progress : ∀ S, ¬ B S → (∃ T, S ⊆ T ∧ B T) → (adv S).Nonempty

/-- A *strong advancement* operator (`main.tex:546-549`) for predicate `B` on `Finset ι`:
it identifies and advances *every* forbidden element outside `S`, so advancing `S` immediately
satisfies `B` when feasible above `S`, hits `Finset.univ` when infeasible above `S`, and adds
nothing when `B S` already holds. -/
structure IsStrongAdv (B : Finset ι → Prop) (adv : Finset ι → Finset ι) : Prop extends
    IsProgressAdv B adv where
  /-- If `B S` holds, no element is advanced. -/
  empty_of_sat : ∀ S, B S → adv S = ∅
  /-- If a satisfying superset exists, advancing once immediately satisfies `B`. -/
  sat_of_exists : ∀ S, (∃ T, S ⊆ T ∧ B T) → B (S ∪ adv S)
  /-- If no satisfying superset exists, all remaining coordinates are vacuously forbidden and
  advanced to `Finset.univ`. -/
  univ_of_infeasible : ∀ S, ¬ (∃ T, S ⊆ T ∧ B T) → S ∪ adv S = Finset.univ

/-- Any strong advancement operator identifies the exact set of all forbidden elements in
`Finset.univ \ S`. -/
theorem IsStrongAdv.mem_adv_iff {B : Finset ι → Prop} {adv : Finset ι → Finset ι}
    (hadv : IsStrongAdv B adv) (S : Finset ι) (i : ι) :
    i ∈ adv S ↔ i ∉ S ∧ IsForbiddenFinset B S i := by
  constructor
  · exact hadv.sound S i
  · rintro ⟨hiS, hforb⟩
    by_cases hex : ∃ T, S ⊆ T ∧ B T
    · have hB := hadv.sat_of_exists S hex
      have hiUnion : i ∈ S ∪ adv S :=
        mem_of_isForbiddenFinset hforb hiS Finset.subset_union_left hB
      exact (Finset.mem_union.mp hiUnion).resolve_left hiS
    · have huniv := hadv.univ_of_infeasible S hex
      have hiUnion : i ∈ S ∪ adv S := huniv ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hiUnion).resolve_left hiS

/-- Canonical (classical) strong advancement operator for any meet-closed predicate `B`
(`main.tex:552`). -/
noncomputable def canonicalStrongAdv (B : Finset ι → Prop) (S : Finset ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ i ∉ S ∧ IsForbiddenFinset B S i

theorem isStrongAdv_canonicalStrongAdv {B : Finset ι → Prop}
    (hinter : ∀ X Y, B X → B Y → B (X ∩ Y)) :
    IsStrongAdv B (canonicalStrongAdv B) := by
  classical
  refine
    { sound := fun S i hi ↦ (Finset.mem_filter.mp hi).2
      progress := fun S hBS hex ↦ ?_
      empty_of_sat := fun S hBS ↦ ?_
      sat_of_exists := fun S hex ↦ ?_
      univ_of_infeasible := fun S hinfeas ↦ ?_ }
  · obtain ⟨Sstar, hsub, hBstar, _, hforb⟩ := exists_least_superset_and_forbidden_eq hinter hex
    have hne : (Sstar \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hBS (le_antisymm hempty hsub ▸ hBstar)
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2,
      (hforb i).mpr hi⟩⟩
  · ext i
    simp only [canonicalStrongAdv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro _ hforb
    exact hforb S Finset.Subset.rfl Iff.rfl hBS
  · obtain ⟨Sstar, hsub, hBstar, _, hforb⟩ := exists_least_superset_and_forbidden_eq hinter hex
    have heq : S ∪ canonicalStrongAdv B S = Sstar := by
      ext i
      simp only [Finset.mem_union, canonicalStrongAdv, Finset.mem_filter, Finset.mem_univ,
        true_and, hforb, Finset.mem_sdiff]
      by_cases hiS : i ∈ S
      · simp [hiS, hsub hiS]
      · simp [hiS]
    rwa [heq]
  · ext i
    simp only [Finset.mem_union, canonicalStrongAdv, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hiS : i ∈ S
    · exact Or.inl hiS
    · right
      exact ⟨hiS, fun T hST _ hBT ↦ hinfeas ⟨T, hST, hBT⟩⟩

end FinsetAdvancement

/-! ### $k$-Transition Predicates (`main.tex:984-1060`) -/

section KTransition

variable {L : Type*} [Preorder L]

/-- Number of truth-value transitions of predicate `B` along a finite monotone chain
`x : Fin (m + 1) → L`. -/
noncomputable def chainTransitions (B : L → Prop) {m : ℕ} (x : Fin (m + 1) → L) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦ (B (x i.castSucc) ↔ ¬ B (x i.succ))).card

omit [Preorder L] in
/-- Express `chainTransitions` using any `DecidablePred` instance for the transition condition. -/
theorem chainTransitions_eq_card_filter (B : L → Prop) {m : ℕ} (x : Fin (m + 1) → L)
    [DecidablePred fun i : Fin m ↦ (B (x i.castSucc) ↔ ¬ B (x i.succ))] :
    chainTransitions B x =
      (Finset.univ.filter fun i : Fin m ↦ (B (x i.castSucc) ↔ ¬ B (x i.succ))).card := by
  unfold chainTransitions
  congr 1
  ext i
  simp

/-- Number of truth-value transitions of `B` along the first `m` steps of an infinite chain
`x : ℕ → L`. -/
noncomputable def natChainTransitions (B : L → Prop) (x : ℕ → L) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter fun i ↦ (B (x i) ↔ ¬ B (x (i + 1)))).card

/-- **Definition `defn:k-transition`** (`main.tex:998-1001`): predicate `B` is a *$k$-transition
predicate* if along every finite monotone chain `x₀ ≤ x₁ ≤ … ≤ xₘ` in `L`, the number of indices
where `B(xᵢ)` and `B(xᵢ₊₁)` differ is at most `k`. -/
@[expose] def IsKTransition (B : L → Prop) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (x : Fin (m + 1) → L), Monotone x → chainTransitions B x ≤ k

theorem isKTransition_mono {B : L → Prop} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsKTransition B k₁) : IsKTransition B k₂ :=
  fun m x hx ↦ (h m x hx).trans hk

/-- Equivalence between the finite-chain definition of `IsKTransition` and the infinite-chain
(`ℕ → L`) formulation (`main.tex:1000`). -/
theorem isKTransition_iff_nat_chains (B : L → Prop) (k : ℕ) :
    IsKTransition B k ↔
      ∀ (x : ℕ → L), Monotone x → ∀ m : ℕ, natChainTransitions B x m ≤ k := by
  classical
  constructor
  · intro hk x hx m
    let y : Fin (m + 1) → L := fun i ↦ x i.val
    have hy : Monotone y := fun i j hij ↦ hx hij
    have hcard : natChainTransitions B x m = chainTransitions B y := by
      unfold natChainTransitions chainTransitions
      refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
        (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, Fin.val_castSucc, Fin.val_succ]
        exact (Finset.mem_filter.mp hi).2
      · refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, ?_⟩, rfl⟩
        simpa [y] using (Finset.mem_filter.mp hj).2
    rw [hcard]
    exact hk m y hy
  · intro hnat m x hx
    let y : ℕ → L := fun n ↦ if h : n ≤ m then x ⟨n, Nat.lt_succ_of_le h⟩ else x (Fin.last m)
    have hy : Monotone y := by
      intro a b hab
      dsimp only [y]
      split_ifs with ha hb hb
      · exact hx (show (⟨a, _⟩ : Fin (m + 1)) ≤ ⟨b, _⟩ from hab)
      · exact hx (Fin.le_last _)
      · omega
      · exact le_rfl
    have hcard : chainTransitions B x = natChainTransitions B y m := by
      unfold chainTransitions natChainTransitions
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
      · have hjle : i.val ≤ m := Nat.le_of_lt i.isLt
        have hj1 : i.val + 1 ≤ m := i.isLt
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩
        have htr := (Finset.mem_filter.mp hi).2
        have h1 : y i.val = x i.castSucc := by
          simp only [y, hjle, ↓reduceDIte]
          rfl
        have h2 : y (i.val + 1) = x i.succ := by
          simp only [y, hj1, ↓reduceDIte]
          rfl
        rwa [h1, h2]
      · have hjlt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hjle : j ≤ m := Nat.le_of_lt hjlt
        have hj1 : j + 1 ≤ m := hjlt
        refine ⟨⟨j, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have htr := (Finset.mem_filter.mp hj).2
        have h1 : y j = x (⟨j, hjlt⟩ : Fin m).castSucc := by
          simp only [y, hjle, ↓reduceDIte]
          rfl
        have h2 : y (j + 1) = x (⟨j, hjlt⟩ : Fin m).succ := by
          simp only [y, hj1, ↓reduceDIte]
          rfl
        rwa [h1, h2] at htr
    rw [hcard]
    exact hnat y hy m

/-- **Lemma `lem:k-trans-conj`** (`main.tex:1048-1060`): the conjunction of a $k_1$-transition
predicate and a $k_2$-transition predicate is a $(k_1 + k_2)$-transition predicate. -/
theorem isKTransition_and {B₁ B₂ : L → Prop} {k₁ k₂ : ℕ}
    (h₁ : IsKTransition B₁ k₁) (h₂ : IsKTransition B₂ k₂) :
    IsKTransition (fun x ↦ B₁ x ∧ B₂ x) (k₁ + k₂) := by
  classical
  intro m x hx
  have hsub :
      (Finset.univ.filter fun i : Fin m ↦
          ((B₁ (x i.castSucc) ∧ B₂ (x i.castSucc)) ↔ ¬ (B₁ (x i.succ) ∧ B₂ (x i.succ)))) ⊆
        (Finset.univ.filter fun i : Fin m ↦ (B₁ (x i.castSucc) ↔ ¬ B₁ (x i.succ))) ∪
          (Finset.univ.filter fun i : Fin m ↦ (B₂ (x i.castSucc) ↔ ¬ B₂ (x i.succ))) := by
    intro i hi
    have htr := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : B₁ (x i.castSucc) <;> by_cases hb : B₂ (x i.castSucc) <;>
      by_cases ha' : B₁ (x i.succ) <;> by_cases hb' : B₂ (x i.succ) <;> tauto
  have h1 : chainTransitions B₁ x ≤ k₁ := h₁ m x hx
  have h2 : chainTransitions B₂ x ≤ k₂ := h₂ m x hx
  rw [chainTransitions_eq_card_filter] at h1 h2 ⊢
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le
    (Finset.univ.filter fun i : Fin m ↦ (B₁ (x i.castSucc) ↔ ¬ B₁ (x i.succ)))
    (Finset.univ.filter fun i : Fin m ↦ (B₂ (x i.castSucc) ↔ ¬ B₂ (x i.succ)))
  omega

/-- Any constant predicate is $0$-transition. -/
theorem isKTransition_const (P : Prop) : IsKTransition (fun _ : L ↦ P) 0 := by
  classical
  intro m x _
  unfold chainTransitions
  have h0 : (Finset.univ.filter fun i : Fin m ↦ (P ↔ ¬ P)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ h
    tauto
  change (Finset.univ.filter fun i : Fin m ↦ (P ↔ ¬ P)).card ≤ 0
  rw [h0]
  simp

/-- A *stable* (upward-closed) predicate is $1$-transition (`main.tex:1005`). -/
theorem isKTransition_one_of_monotone {B : L → Prop}
    (hmono : ∀ x y : L, x ≤ y → B x → B y) : IsKTransition B 1 := by
  classical
  intro m x hx
  unfold chainTransitions
  rw [Finset.card_le_one]
  intro i hi j hj
  have hti := (Finset.mem_filter.mp hi).2
  have htj := (Finset.mem_filter.mp hj).2
  have hstep : ∀ r : Fin m, (B (x r.castSucc) ↔ ¬ B (x r.succ)) →
      ¬ B (x r.castSucc) ∧ B (x r.succ) := by
    intro r hr
    by_cases h : B (x r.castSucc)
    · exact absurd (hmono _ _ (hx (Fin.castSucc_le_succ r)) h) (hr.mp h)
    · exact ⟨h, not_not.mp (mt hr.mpr h)⟩
  obtain ⟨hiF, hiT⟩ := hstep i hti
  obtain ⟨hjF, hjT⟩ := hstep j htj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := hlt
    exact hjF (hmono _ _ (hx hle) hiT)
  · have hle : j.succ ≤ i.castSucc := hgt
    exact hiF (hmono _ _ (hx hle) hjT)

/-- A downward-closed predicate is $1$-transition. -/
theorem isKTransition_one_of_antitone {B : L → Prop}
    (hanti : ∀ x y : L, x ≤ y → B y → B x) : IsKTransition B 1 := by
  classical
  intro m x hx
  unfold chainTransitions
  rw [Finset.card_le_one]
  intro i hi j hj
  have hti := (Finset.mem_filter.mp hi).2
  have htj := (Finset.mem_filter.mp hj).2
  have hstep : ∀ r : Fin m, (B (x r.castSucc) ↔ ¬ B (x r.succ)) →
      B (x r.castSucc) ∧ ¬ B (x r.succ) := by
    intro r hr
    by_cases h : B (x r.succ)
    · exact absurd (hanti _ _ (hx (Fin.castSucc_le_succ r)) h) (mt hr.mp (not_not.mpr h))
    · exact ⟨hr.mpr h, h⟩
  obtain ⟨hiT, hiF⟩ := hstep i hti
  obtain ⟨hjT, hjF⟩ := hstep j htj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := hlt
    exact hiF (hanti _ _ (hx hle) hjT)
  · have hle : j.succ ≤ i.castSucc := hgt
    exact hjF (hanti _ _ (hx hle) hiT)

/-- A predicate whose satisfying set is the union of a downward-closed set and an upward-closed
set is $2$-transition (`main.tex:1003`, e.g. implicational cuts). -/
theorem isKTransition_two_of_antitone_or_monotone {P Q : L → Prop}
    (hP : ∀ x y : L, x ≤ y → P y → P x) (hQ : ∀ x y : L, x ≤ y → Q x → Q y) :
    IsKTransition (fun x ↦ P x ∨ Q x) 2 := by
  classical
  have hneg : IsKTransition (fun x ↦ ¬ P x ∧ ¬ Q x) (1 + 1) := by
    refine isKTransition_and (k₁ := 1) (k₂ := 1) ?_ ?_
    · exact isKTransition_one_of_monotone fun x y hxy hPx hPy ↦ hPx (hP x y hxy hPy)
    · exact isKTransition_one_of_antitone fun x y hxy hQy hQx ↦ hQy (hQ x y hxy hQx)
  intro m x hx
  have heq : chainTransitions (fun z ↦ P z ∨ Q z) x =
      chainTransitions (fun z ↦ ¬ P z ∧ ¬ Q z) x := by
    unfold chainTransitions
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [heq]
  exact hneg m x hx

/-- A *solitary* predicate (`main.tex:1005`), satisfied by at most one element `a`, is
$2$-transition in any partial order. -/
theorem isKTransition_two_of_solitary {P : Type*} [PartialOrder P] (a : P) :
    IsKTransition (fun x : P ↦ x = a) 2 := by
  have h : IsKTransition (fun x : P ↦ x ≤ a ∧ a ≤ x) (1 + 1) :=
    isKTransition_and
      (isKTransition_one_of_antitone fun _ _ hxy hya ↦ hxy.trans hya)
      (isKTransition_one_of_monotone fun _ _ hxy hax ↦ hax.trans hxy)
  intro m x hx
  have heq : chainTransitions (fun z : P ↦ z = a) x =
      chainTransitions (fun z : P ↦ z ≤ a ∧ a ≤ z) x := by
    unfold chainTransitions
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_antisymm_iff]
  rw [heq]
  exact h m x hx

/-- Every predicate on `Finset ι` is `Fintype.card ι`-transition (`main.tex:1006`). -/
theorem isKTransition_finset_card {ι : Type*} [Fintype ι] (B : Finset ι → Prop) :
    IsKTransition B (Fintype.card ι) := by
  classical
  intro m x hx
  have hsub :
      (Finset.univ.filter fun i : Fin m ↦ (B (x i.castSucc) ↔ ¬ B (x i.succ))) ⊆
        Finset.univ.filter fun i : Fin m ↦ (x i.castSucc).card < (x i.succ).card := by
    intro i hi
    have htr := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    have hsub' : x i.castSucc ⊆ x i.succ := hx (Fin.castSucc_le_succ i)
    have hne : x i.castSucc ≠ x i.succ := by
      intro heq
      rw [heq] at htr
      tauto
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hne⟩)
  have hcard_le : ∀ n (y : Fin (n + 1) → Finset ι), Monotone y →
      (Finset.univ.filter fun i : Fin n ↦ (y i.castSucc).card < (y i.succ).card).card +
        (y 0).card ≤ (y (Fin.last n)).card := by
    intro n
    induction n with
    | zero =>
      intro y _
      simp
    | succ n ih =>
      intro y hy
      let y' : Fin (n + 1) → Finset ι := fun j ↦ y j.castSucc
      have hy' : Monotone y' := fun a b hab ↦ hy (Fin.castSucc_le_castSucc_iff.mpr hab)
      have hih := ih y' hy'
      have hsplit :
          (Finset.univ.filter fun i : Fin (n + 1) ↦ (y i.castSucc).card < (y i.succ).card).card =
            (Finset.univ.filter fun i : Fin n ↦ (y' i.castSucc).card < (y' i.succ).card).card +
              if (y (Fin.last n).castSucc).card < (y (Fin.last (n + 1))).card then 1 else 0 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [y']
      have hlast_le : (y (Fin.last n).castSucc).card ≤ (y (Fin.last (n + 1))).card :=
        Finset.card_le_card (hy (Fin.le_last _))
      have hzero : y' 0 = y 0 := rfl
      have hlast' : y' (Fin.last n) = y (Fin.last n).castSucc := rfl
      rw [hsplit]
      rw [hzero, hlast'] at hih
      split_ifs with hlt <;> omega
  have h1 := Finset.card_le_card hsub
  have h2 := hcard_le m x hx
  have h3 : (x (Fin.last m)).card ≤ Fintype.card ι := Finset.card_le_univ _
  rw [chainTransitions_eq_card_filter]
  omega

end KTransition

/-! ### Abstract LLP Algorithm and Sharp $k + 1$ Round Bound (`main.tex:936-1044`) -/

section AbstractLLPTrace

variable {ι : Type*} [DecidableEq ι]

/-- Abstract LLP fixed-point iteration on `Finset ι` (`alg:constrained-cuts`), returning
`(result, rounds)` where `rounds` counts the strict advancement iterations performed. -/
@[expose] def llpLoop (B₁ B₂ : Finset ι → Prop) [DecidablePred B₁] [DecidablePred B₂]
    (adv₁ adv₂ : Finset ι → Finset ι) : ℕ → Finset ι → Option (Finset ι) × ℕ
  | 0, S => if B₁ S ∧ B₂ S then (some S, 0) else (none, 0)
  | fuel + 1, S =>
      if B₁ S ∧ B₂ S then (some S, 0)
      else if S ∪ adv₁ S ∪ adv₂ S = S then (none, 0)
      else
        let res := llpLoop B₁ B₂ adv₁ adv₂ fuel (S ∪ adv₁ S ∪ adv₂ S)
        (res.1, res.2 + 1)

/-- `llpLoop` terminates in `0` rounds when the current state already satisfies `B₁ ∧ B₂`. -/
theorem llpLoop_of_sat {B₁ B₂ : Finset ι → Prop} [DecidablePred B₁] [DecidablePred B₂]
    {adv₁ adv₂ : Finset ι → Finset ι} {fuel : ℕ} {S : Finset ι} (h : B₁ S ∧ B₂ S) :
    llpLoop B₁ B₂ adv₁ adv₂ fuel S = (some S, 0) := by
  cases fuel <;> simp [llpLoop, h]

/-- One strict advancement step of `llpLoop` when `¬ (B₁ S ∧ B₂ S)` and advancement changes `S`. -/
theorem llpLoop_succ_step {B₁ B₂ : Finset ι → Prop} [DecidablePred B₁] [DecidablePred B₂]
    {adv₁ adv₂ : Finset ι → Finset ι} {fuel : ℕ} {S : Finset ι}
    (hnot : ¬ (B₁ S ∧ B₂ S)) (hne : S ∪ adv₁ S ∪ adv₂ S ≠ S) :
    llpLoop B₁ B₂ adv₁ adv₂ (fuel + 1) S =
      let res := llpLoop B₁ B₂ adv₁ adv₂ fuel (S ∪ adv₁ S ∪ adv₂ S)
      (res.1, res.2 + 1) := by
  conv_lhs => unfold llpLoop
  simp only [hnot, hne, ↓reduceIte]

/-- Sequence of cuts visited during `llpLoop` starting from `S`. -/
private def llpTrace (adv₁ adv₂ : Finset ι → Finset ι) (S : Finset ι) : ℕ → Finset ι
  | 0 => S
  | t + 1 => llpTrace adv₁ adv₂ S t ∪ adv₁ (llpTrace adv₁ adv₂ S t) ∪ adv₂ (llpTrace adv₁ adv₂ S t)

private theorem llpTrace_mono (adv₁ adv₂ : Finset ι → Finset ι) (S : Finset ι) :
    Monotone (llpTrace adv₁ adv₂ S) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  dsimp only [llpTrace]
  exact Finset.subset_union_left.trans Finset.subset_union_left

private theorem llpLoop_rounds_trace {B₁ B₂ : Finset ι → Prop} [DecidablePred B₁] [DecidablePred B₂]
    {adv₁ adv₂ : Finset ι → Finset ι} :
    ∀ (fuel : ℕ) (S : Finset ι) (t : ℕ),
      t < (llpLoop B₁ B₂ adv₁ adv₂ fuel S).2 →
      ¬ (B₁ (llpTrace adv₁ adv₂ S t) ∧ B₂ (llpTrace adv₁ adv₂ S t)) ∧
        llpTrace adv₁ adv₂ S (t + 1) ≠ llpTrace adv₁ adv₂ S t := by
  intro fuel
  induction fuel with
  | zero =>
    intro S t ht
    unfold llpLoop at ht
    split_ifs at ht <;> simp at ht
  | succ fuel ih =>
    intro S t ht
    unfold llpLoop at ht
    by_cases hB : B₁ S ∧ B₂ S
    · simp [hB] at ht
    · by_cases hstuck : S ∪ adv₁ S ∪ adv₂ S = S
      · simp [hB, hstuck] at ht
      · simp only [hB, hstuck, ↓reduceIte] at ht
        cases t with
        | zero =>
          exact ⟨hB, hstuck⟩
        | succ t =>
          have ht' : t < (llpLoop B₁ B₂ adv₁ adv₂ fuel (S ∪ adv₁ S ∪ adv₂ S)).2 := by
            simpa using ht
          have hshift : ∀ k, llpTrace adv₁ adv₂ S (k + 1) =
              llpTrace adv₁ adv₂ (S ∪ adv₁ S ∪ adv₂ S) k := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              change llpTrace adv₁ adv₂ S (k + 1) ∪ adv₁ (llpTrace adv₁ adv₂ S (k + 1)) ∪
                adv₂ (llpTrace adv₁ adv₂ S (k + 1)) = _
              rw [ihk]
              rfl
          rw [hshift (t + 1), hshift t]
          exact ih (S ∪ adv₁ S ∪ adv₂ S) t ht'

end AbstractLLPTrace

section AbstractLLP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Top-level LLP solver starting from an initial subset `S₀` with sufficient fuel
`(Finset.univ \ S₀).card`. -/
@[expose] def llpSolve (B₁ B₂ : Finset ι → Prop) [DecidablePred B₁] [DecidablePred B₂]
    (adv₁ adv₂ : Finset ι → Finset ι) (S₀ : Finset ι) : Option (Finset ι) × ℕ :=
  llpLoop B₁ B₂ adv₁ adv₂ (Finset.univ \ S₀).card S₀

/-- Expresses `llpSolve` directly in terms of `llpLoop` with fuel `(Finset.univ \ S₀).card`. -/
theorem llpSolve_eq_llpLoop (B₁ B₂ : Finset ι → Prop) [DecidablePred B₁] [DecidablePred B₂]
    (adv₁ adv₂ : Finset ι → Finset ι) (S₀ : Finset ι) :
    llpSolve B₁ B₂ adv₁ adv₂ S₀ = llpLoop B₁ B₂ adv₁ adv₂ (Finset.univ \ S₀).card S₀ := rfl

theorem llpLoop_correct {B₁ B₂ : Finset ι → Prop} [DecidablePred B₁] [DecidablePred B₂]
    {adv₁ adv₂ : Finset ι → Finset ι}
    (hadv₁ : IsProgressAdv B₁ adv₁) (hadv₂ : IsProgressAdv B₂ adv₂) :
    ∀ (fuel : ℕ) (S : Finset ι), (Finset.univ \ S).card ≤ fuel →
      (∀ Sstar, (llpLoop B₁ B₂ adv₁ adv₂ fuel S).1 = some Sstar →
        S ⊆ Sstar ∧ B₁ Sstar ∧ B₂ Sstar ∧ ∀ T, S ⊆ T → B₁ T → B₂ T → Sstar ⊆ T) ∧
      ((llpLoop B₁ B₂ adv₁ adv₂ fuel S).1 = none → ¬ ∃ T, S ⊆ T ∧ B₁ T ∧ B₂ T) ∧
      (llpLoop B₁ B₂ adv₁ adv₂ fuel S).2 ≤ (Finset.univ \ S).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hfuel
    have hSuniv : S = Finset.univ := by
      have h0 : (Finset.univ \ S).card = 0 := Nat.eq_zero_of_le_zero hfuel
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact Finset.Subset.antisymm (Finset.subset_univ S) h0
    unfold llpLoop
    by_cases hB : B₁ S ∧ B₂ S
    · simp only [hB]
      refine ⟨fun Sstar h ↦ ?_, fun h ↦ by simp at h, Nat.zero_le _⟩
      injection h with hEq
      subst hEq
      exact ⟨Finset.Subset.rfl, hB.1, hB.2, fun T hST _ _ ↦ hST⟩
    · simp only [hB]
      refine ⟨fun Sstar h ↦ by simp at h, fun _ ⟨T, hST, hT1, hT2⟩ ↦ ?_, Nat.zero_le _⟩
      have hTeq : T = S :=
        Finset.Subset.antisymm (hSuniv ▸ Finset.subset_univ T) hST
      exact hB (hTeq ▸ ⟨hT1, hT2⟩)
  | succ fuel ih =>
    intro S hfuel
    unfold llpLoop
    by_cases hB : B₁ S ∧ B₂ S
    · simp only [hB]
      refine ⟨fun Sstar h ↦ ?_, fun h ↦ by simp at h, Nat.zero_le _⟩
      injection h with hEq
      subst hEq
      exact ⟨Finset.Subset.rfl, hB.1, hB.2, fun T hST _ _ ↦ hST⟩
    · by_cases hstuck : S ∪ adv₁ S ∪ adv₂ S = S
      · simp only [hB, hstuck, ↓reduceIte]
        refine ⟨fun Sstar h ↦ by simp at h, fun _ ⟨T, hST, hT1, hT2⟩ ↦ ?_, Nat.zero_le _⟩
        by_cases h1 : B₁ S
        · have h2 : ¬ B₂ S := fun h ↦ hB ⟨h1, h⟩
          obtain ⟨i, hi⟩ := hadv₂.progress S h2 ⟨T, hST, hT2⟩
          have hiS : i ∉ S := (hadv₂.sound S i hi).1
          have hiIn : i ∈ S ∪ adv₁ S ∪ adv₂ S := Finset.mem_union_right _ hi
          exact hiS (hstuck ▸ hiIn)
        · obtain ⟨i, hi⟩ := hadv₁.progress S h1 ⟨T, hST, hT1⟩
          have hiS : i ∉ S := (hadv₁.sound S i hi).1
          have hiIn : i ∈ S ∪ adv₁ S ∪ adv₂ S :=
            Finset.mem_union_left _ (Finset.mem_union_right _ hi)
          exact hiS (hstuck ▸ hiIn)
      · simp only [hB, hstuck, ↓reduceIte]
        set S' := S ∪ adv₁ S ∪ adv₂ S
        have hSsub : S ⊆ S' :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have hSlt : (Finset.univ \ S').card < (Finset.univ \ S).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hSsub, ?_⟩)
          intro heq
          apply hstuck
          ext x
          have hx : x ∈ Finset.univ \ S' ↔ x ∈ Finset.univ \ S := by rw [heq]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
          tauto
        have hS'_le_T : ∀ T, S ⊆ T → B₁ T → B₂ T → S' ⊆ T := by
          intro T hST hT1 hT2 x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · rcases Finset.mem_union.mp hx1 with hxS | hxA1
            · exact hST hxS
            · obtain ⟨hxnotS, hforb⟩ := hadv₁.sound S x hxA1
              exact mem_of_isForbiddenFinset hforb hxnotS hST hT1
          · obtain ⟨hxnotS, hforb⟩ := hadv₂.sound S x hx2
            exact mem_of_isForbiddenFinset hforb hxnotS hST hT2
        obtain ⟨hSome, hNone, hRounds⟩ := ih S' (Nat.le_of_lt_succ (lt_of_lt_of_le hSlt hfuel))
        refine ⟨fun Sstar hres ↦ ?_, fun hres ⟨T, hST, hT1, hT2⟩ ↦ ?_, ?_⟩
        · obtain ⟨hsub', hB1', hB2', hleast'⟩ := hSome Sstar hres
          exact ⟨hSsub.trans hsub', hB1', hB2',
            fun T hST hT1 hT2 ↦ hleast' T (hS'_le_T T hST hT1 hT2) hT1 hT2⟩
        · exact hNone hres ⟨T, hS'_le_T T hST hT1 hT2, hT1, hT2⟩
        · omega

/-- Exact correctness of `llpSolve` for any progress advancement operators (`main.tex:966-982`):
returns `some S*` iff a `(B₁ ∧ B₂)`-satisfying superset of `S₀` exists, in which case `S*` is
the unique least such superset, terminating in at most `|ι \ S₀|` rounds. -/
theorem llpSolve_correct {B₁ B₂ : Finset ι → Prop} [DecidablePred B₁] [DecidablePred B₂]
    {adv₁ adv₂ : Finset ι → Finset ι}
    (hadv₁ : IsProgressAdv B₁ adv₁) (hadv₂ : IsProgressAdv B₂ adv₂) (S₀ : Finset ι) :
    (∀ Sstar, (llpSolve B₁ B₂ adv₁ adv₂ S₀).1 = some Sstar →
      S₀ ⊆ Sstar ∧ B₁ Sstar ∧ B₂ Sstar ∧ ∀ T, S₀ ⊆ T → B₁ T → B₂ T → Sstar ⊆ T) ∧
    ((llpSolve B₁ B₂ adv₁ adv₂ S₀).1 = none → ¬ ∃ T, S₀ ⊆ T ∧ B₁ T ∧ B₂ T) ∧
    (llpSolve B₁ B₂ adv₁ adv₂ S₀).2 ≤ (Finset.univ \ S₀).card :=
  llpLoop_correct hadv₁ hadv₂ (Finset.univ \ S₀).card S₀ le_rfl

/-- **Abstract sharp $k + 1$ round bound under strong advancement** (`main.tex:1010-1044`,
Theorem `thm:k-trans`): when *both* `B₁` and `B₂` have strong advancement and `B₂` is a
$k$-transition predicate, `llpLoop` terminates in at most `k + 1` advancement rounds (even when
no solution exists). -/
theorem llpLoop_rounds_le_of_kTransition {B₁ B₂ : Finset ι → Prop} [DecidablePred B₁]
    [DecidablePred B₂] {adv₁ adv₂ : Finset ι → Finset ι}
    (hadv₁ : IsStrongAdv B₁ adv₁) (hadv₂ : IsStrongAdv B₂ adv₂) {k : ℕ}
    (hk : IsKTransition B₂ k) (fuel : ℕ) (S : Finset ι) :
    (llpLoop B₁ B₂ adv₁ adv₂ fuel S).2 ≤ k + 1 := by
  classical
  set η := (llpLoop B₁ B₂ adv₁ adv₂ fuel S).2 with hη
  by_cases hη0 : η ≤ 1
  · omega
  let m := 2 * (η - 1)
  let seq : Fin (m + 1) → Finset ι := fun j ↦
    let q := j.val / 2
    if j.val % 2 = 0 then llpTrace adv₁ adv₂ S q
    else llpTrace adv₁ adv₂ S q ∪ adv₂ (llpTrace adv₁ adv₂ S q)
  have hseq_mono : Monotone seq := by
    refine Fin.monotone_iff_le_succ.mpr fun j ↦ ?_
    dsimp only [seq]
    by_cases heven : j.val % 2 = 0
    · have hodd : (j.val + 1) % 2 = 1 := by omega
      have hdiv : (j.val + 1) / 2 = j.val / 2 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, heven, hodd, hdiv, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide]
      exact Finset.subset_union_left
    · have hodd : j.val % 2 = 1 := by omega
      have heven' : (j.val + 1) % 2 = 0 := by omega
      have hdiv : (j.val + 1) / 2 = j.val / 2 + 1 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, heven, heven', hdiv, ↓reduceIte]
      intro x hx
      dsimp only [llpTrace]
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1)
      · exact Finset.mem_union_right _ hx2
  have hstep_trans : ∀ t : Fin (η - 1),
      (B₂ (seq ⟨2 * t.val, by omega⟩) ↔ ¬ B₂ (seq ⟨2 * t.val + 1, by omega⟩)) ∨
        (B₂ (seq ⟨2 * t.val + 1, by omega⟩) ↔ ¬ B₂ (seq ⟨2 * t.val + 2, by omega⟩)) := by
    intro t
    have ht_lt : t.val < η := by omega
    have ht1_lt : t.val + 1 < η := by omega
    have htr0 := llpLoop_rounds_trace fuel S t.val ht_lt
    have htr1 := llpLoop_rounds_trace fuel S (t.val + 1) ht1_lt
    have hS1_ne_univ : llpTrace adv₁ adv₂ S (t.val + 1) ≠ Finset.univ := by
      intro huniv
      have hsub : llpTrace adv₁ adv₂ S (t.val + 1) ⊆ llpTrace adv₁ adv₂ S (t.val + 2) :=
        llpTrace_mono adv₁ adv₂ S (Nat.le_succ _)
      have heq : llpTrace adv₁ adv₂ S (t.val + 2) = llpTrace adv₁ adv₂ S (t.val + 1) :=
        Finset.Subset.antisymm (huniv ▸ Finset.subset_univ _) hsub
      exact htr1.2 heq
    have hs0 : seq ⟨2 * t.val, by omega⟩ = llpTrace adv₁ adv₂ S t.val := by
      simp [seq]
    have hs1 : seq ⟨2 * t.val + 1, by omega⟩ =
        llpTrace adv₁ adv₂ S t.val ∪ adv₂ (llpTrace adv₁ adv₂ S t.val) := by
      have hmod : (2 * t.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * t.val + 1) / 2 = t.val := by omega
      simp [seq, hmod, hdiv]
    have hs2 : seq ⟨2 * t.val + 2, by omega⟩ = llpTrace adv₁ adv₂ S (t.val + 1) := by
      have hmod : (2 * t.val + 2) % 2 = 0 := by omega
      have hdiv : (2 * t.val + 2) / 2 = t.val + 1 := by omega
      simp [seq, hmod, hdiv]
    rw [hs0, hs1, hs2]
    by_cases hB2 : B₂ (llpTrace adv₁ adv₂ S t.val)
    · right
      have hadv2_empty : adv₂ (llpTrace adv₁ adv₂ S t.val) = ∅ := hadv₂.empty_of_sat _ hB2
      have hmid : llpTrace adv₁ adv₂ S t.val ∪ adv₂ (llpTrace adv₁ adv₂ S t.val) =
          llpTrace adv₁ adv₂ S t.val := by simp [hadv2_empty]
      have hnext_eq : llpTrace adv₁ adv₂ S (t.val + 1) =
          llpTrace adv₁ adv₂ S t.val ∪ adv₁ (llpTrace adv₁ adv₂ S t.val) := by
        simp [llpTrace, hadv2_empty]
      have hfeas1 : ∃ T, llpTrace adv₁ adv₂ S t.val ⊆ T ∧ B₁ T := by
        by_contra hinfeas
        exact hS1_ne_univ (hnext_eq ▸ hadv₁.univ_of_infeasible _ hinfeas)
      have hB1_next : B₁ (llpTrace adv₁ adv₂ S (t.val + 1)) :=
        hnext_eq ▸ hadv₁.sat_of_exists _ hfeas1
      have hB2_next : ¬ B₂ (llpTrace adv₁ adv₂ S (t.val + 1)) :=
        fun h ↦ htr1.1 ⟨hB1_next, h⟩
      rw [hmid]
      exact ⟨fun _ ↦ hB2_next, fun _ ↦ hB2⟩
    · left
      have hfeas2 : ∃ T, llpTrace adv₁ adv₂ S t.val ⊆ T ∧ B₂ T := by
        by_contra hinfeas
        have huniv2 := hadv₂.univ_of_infeasible _ hinfeas
        have hsub : llpTrace adv₁ adv₂ S t.val ∪ adv₂ (llpTrace adv₁ adv₂ S t.val) ⊆
            llpTrace adv₁ adv₂ S (t.val + 1) := by
          intro x hx
          dsimp only [llpTrace]
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx1)
          · exact Finset.mem_union_right _ hx2
        rw [huniv2] at hsub
        exact hS1_ne_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
      have hB2_mid : B₂ (llpTrace adv₁ adv₂ S t.val ∪ adv₂ (llpTrace adv₁ adv₂ S t.val)) :=
        hadv₂.sat_of_exists _ hfeas2
      exact ⟨fun h ↦ absurd h hB2, fun h ↦ absurd hB2_mid h⟩
  let pick : Fin (η - 1) → Fin m := fun t ↦
    if B₂ (seq ⟨2 * t.val, by omega⟩) ↔ ¬ B₂ (seq ⟨2 * t.val + 1, by omega⟩) then
      ⟨2 * t.val, by omega⟩
    else
      ⟨2 * t.val + 1, by omega⟩
  have hpick_div : ∀ t : Fin (η - 1), (pick t).val / 2 = t.val := by
    intro t
    dsimp only [pick]
    split_ifs <;> simp
    omega
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have hdiv := congrArg (fun x : Fin m ↦ x.val / 2) hab
    rw [hpick_div a, hpick_div b] at hdiv
    exact Fin.ext hdiv
  have hpick_mem : ∀ t : Fin (η - 1),
      pick t ∈ Finset.univ.filter fun i : Fin m ↦ (B₂ (seq i.castSucc) ↔ ¬ B₂ (seq i.succ)) := by
    intro t
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pick]
    split_ifs with h1
    · exact h1
    · exact (hstep_trans t).resolve_left h1
  have hle_k : (Finset.univ.filter fun i : Fin m ↦
      (B₂ (seq i.castSucc) ↔ ¬ B₂ (seq i.succ))).card ≤ k := by
    rw [← chainTransitions_eq_card_filter]
    exact hk m seq hseq_mono
  have hsub_img : Finset.univ.image pick ⊆
      Finset.univ.filter fun i : Fin m ↦ (B₂ (seq i.castSucc) ↔ ¬ B₂ (seq i.succ)) := by
    intro i hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact hpick_mem t
  have hcard1 : η - 1 = (Finset.univ.image pick).card := by
    rw [Finset.card_image_of_injective _ hpick_inj]
    simp
  have hcard2 := Finset.card_le_card hsub_img
  omega

end AbstractLLP

end Papers.arxiv_2512_18141
