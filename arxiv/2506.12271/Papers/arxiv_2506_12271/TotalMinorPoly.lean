module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Dvarishkis, Josephine Reynes, Lucas
   J. Rusnak, "Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer
   matrices", arXiv:2506.12271, https://arxiv.org/abs/2506.12271. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12271.Contributors
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Contributor Components, Contributor Sign, and the Total-Minor Polynomial Theorem

This module formalizes component decompositions, contributor signs `csgn`, and the first
Total-Minor Polynomial Theorem from `arXiv:2506.12271` (`OHMonic.tex`, Section 1.2) under standard
Lean axioms:

1. **Cycle counts, components & sign (`csgn`)**: `evenCycleCount` with
   `(-1) ^ evenCycleCount π = π.sign`, loop/cycle/path component partition, counts `bs`, `nc`,
   `pc`, `ec`, `oc`, and `c.csgn = c.unreducedPerm.sign * ∏ v, (c.step v).stepSign`.
2. **Total-Minor Polynomial Theorem**: `totalMinorPoly` expanded over `MinorSpec V` and
   `ReducedContributor G S` (and nonzero `ZeroLoadedReduced G S`).

## Main declarations

- `evenCycleCount`, `neg_one_pow_evenCycleCount`, `ComponentKey`,
  `ReducedContributor.components`, `ReducedContributor.bs`, `ReducedContributor.nc`,
  `ReducedContributor.pc`, `ReducedContributor.ec`, `ReducedContributor.oc`,
  `ReducedContributor.csgn`, `ReducedContributor.csgn_eq_perm_sign_mul_prod`.
- `Contributor.bs`, `Contributor.nc`, `Contributor.pc`, `Contributor.ec`, `Contributor.oc`,
  `Contributor.csgn`, `Contributor.csgn_eq_perm_sign_mul_prod`.
- `ZeroLoadedReduced.csgn`, `ZeroLoadedReduced.csgn_nonzeroReducedEquiv`.
- `totalMinorPoly`, `totalMinorPoly_eq_sum_reducedContributors`, `totalMinorPoly_eq_sum_zeroLoaded`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`), Section 1.2:
- `OHMonic.tex` lines 229–233: `evenCycleCount`, `ComponentKey`, `ReducedContributor.bs`,
  `ReducedContributor.nc`, `ReducedContributor.pc`, `ReducedContributor.ec`,
  `ReducedContributor.oc`, `ReducedContributor.csgn`, `Contributor.csgn`.
- `\label{t:Main}` (`OHMonic.tex` lines 234–241): `totalMinorPoly`,
  `totalMinorPoly_eq_sum_reducedContributors`, `totalMinorPoly_eq_sum_zeroLoaded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12271

open scoped Finset Matrix

variable {V E I : Type*}

/-! ### Cycle Counts, Component Decomposition, and Contributor Sign -/

/-- Number of even-length cycles in the disjoint cycle decomposition of a permutation `π`. -/
def evenCycleCount [Fintype V] [DecidableEq V] (π : Equiv.Perm V) : ℕ :=
  (π.cycleFactorsFinset.filter fun γ ↦ Even γ.support.card).card

/-- Unfolding lemma for `evenCycleCount`. -/
theorem evenCycleCount_def [Fintype V] [DecidableEq V] (π : Equiv.Perm V) :
    evenCycleCount π = (π.cycleFactorsFinset.filter fun γ ↦ Even γ.support.card).card := rfl

/-- The identity permutation has `evenCycleCount 1 = 0`. -/
@[simp, grind =] theorem evenCycleCount_one [Fintype V] [DecidableEq V] :
    evenCycleCount (1 : Equiv.Perm V) = 0 := by simp [evenCycleCount_def]

/-- `evenCycleCount` is additive on disjoint permutations. -/
theorem evenCycleCount_mul_of_disjoint [Fintype V] [DecidableEq V] {σ τ : Equiv.Perm V}
    (h : σ.Disjoint τ) : evenCycleCount (σ * τ) = evenCycleCount σ + evenCycleCount τ := by
  rw [evenCycleCount_def, h.cycleFactorsFinset_mul_eq_union, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (h.disjoint_cycleFactorsFinset.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- Fundamental parity-sign identity `(-1 : ℤ) ^ evenCycleCount π = (π.sign : ℤ)`. -/
theorem neg_one_pow_evenCycleCount [Fintype V] [DecidableEq V] (π : Equiv.Perm V) :
    (-1 : ℤ) ^ evenCycleCount π = (Equiv.Perm.sign π : ℤ) := by
  refine Equiv.Perm.cycle_induction_on
    (P := fun σ : Equiv.Perm V ↦ (-1 : ℤ) ^ evenCycleCount σ = (Equiv.Perm.sign σ : ℤ))
    π (by simp) (fun σ hσ ↦ ?_) (fun σ τ hdisj _ hσ hτ ↦ ?_)
  · rw [evenCycleCount_def, hσ.cycleFactorsFinset_eq_singleton, Finset.filter_singleton,
      show (Equiv.Perm.sign σ : ℤ) = -(-1 : ℤ) ^ σ.support.card by
        simpa using congrArg (Units.coeHom ℤ) hσ.sign]
    by_cases hev : Even σ.support.card
    · rw [ite_eq_left hev, Finset.card_singleton, pow_one, Even.neg_one_pow hev]
    · rw [ite_eq_right hev, Finset.card_empty, pow_zero,
        (Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
  · rw [evenCycleCount_mul_of_disjoint hdisj, pow_add, hσ, hτ, Equiv.Perm.sign_mul, Units.val_mul]

/-- Identifier for components of a reduced contributor: loops, closed cycles inside `S.rowSetᶜ`,
and open paths starting in `S.colSet \ S.rowSet`. -/
inductive ComponentKey (V : Type*)
  /-- Single-vertex loop component anchored at `v`. -/ | loop (v : V) : ComponentKey V
  /-- Closed cycle component indexed by a cycle permutation `γ`. -/
  | cycle (γ : Equiv.Perm V) : ComponentKey V
  /-- Open path component starting at `w ∈ S.colSet \ S.rowSet`. -/ | path (w : V) : ComponentKey V

namespace ComponentKey

instance instDecidableEq [Fintype V] [DecidableEq V] : DecidableEq (ComponentKey V)
  | loop u, loop v => decidable_of_iff (u = v) ⟨congrArg loop, fun h ↦ by injection h⟩
  | cycle γ₁, cycle γ₂ => decidable_of_iff (γ₁ = γ₂) ⟨congrArg cycle, fun h ↦ by injection h⟩
  | path w₁, path w₂ => decidable_of_iff (w₁ = w₂) ⟨congrArg path, fun h ↦ by injection h⟩
  | loop _, cycle _ | loop _, path _ | cycle _, loop _
  | cycle _, path _ | path _, loop _ | path _, cycle _ => isFalse (by intro h; cases h)

end ComponentKey

namespace ReducedContributor

private theorem unreducedPerm_symm_mem_rowSet [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) {w : V} (hw : w ∈ S.colSet \ S.rowSet) :
    c.unreducedPerm.symm w ∈ S.rowSet := (c.unreducedPerm_mem_colSet_iff _).mp
  (by rw [c.unreducedPerm.apply_symm_apply]; exact (Finset.mem_sdiff.mp hw).1)

private theorem unreducedPerm_ne_self_of_sdiff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) {w : V} (hw : w ∈ S.colSet \ S.rowSet) :
    c.unreducedPerm w ≠ w := fun heq ↦ by
  have hmem := Finset.mem_sdiff.mp hw
  have hnot := (c.unreducedPerm_mem_colSet_iff w).not.mpr hmem.2
  rw [heq] at hnot; exact hnot hmem.1

section Helpers

variable [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}

/-- Number of backsteps `(c.step v).IsBackstep` in a reduced contributor `c`. -/
def bs [DecidableEq I] (c : ReducedContributor G S) : ℕ :=
  (Finset.univ.filter fun v : {v : V // v ∉ S.rowSet} ↦ (c.step v).IsBackstep).card

/-- Unfolding lemma for `ReducedContributor.bs`. -/
theorem bs_def [DecidableEq I] (c : ReducedContributor G S) : c.bs =
    (Finset.univ.filter fun v : {v : V // v ∉ S.rowSet} ↦ (c.step v).IsBackstep).card := rfl

theorem exists_pow_mem_rowSet_nonempty (c : ReducedContributor G S) {w : V}
    (hw : w ∈ S.colSet \ S.rowSet) : ((Finset.Icc 1 (Fintype.card V)).filter
      (fun k ↦ (c.unreducedPerm ^ k) w ∈ S.rowSet)).Nonempty := by
  have hsc : c.unreducedPerm.SameCycle w (c.unreducedPerm.symm w) := ⟨-1, rfl⟩
  obtain ⟨i, hi_pos, hi_le, hi_eq⟩ := hsc.exists_pow_eq
  by_cases heq : i = #(c.unreducedPerm.cycleOf w).support + 1
  · refine ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos_iff.mpr ⟨w⟩⟩, ?_⟩⟩
    have hpow1 : (c.unreducedPerm ^ #(c.unreducedPerm.cycleOf w).support) w = w := by
      rw [← Equiv.Perm.cycleOf_pow_apply_self,
        ← (Equiv.Perm.isCycle_cycleOf _ (c.unreducedPerm_ne_self_of_sdiff hw)).orderOf,
        pow_orderOf_eq_one, Equiv.Perm.coe_one, id]
    have hpow2 : (c.unreducedPerm ^ (#(c.unreducedPerm.cycleOf w).support + 1)) w =
        (c.unreducedPerm ^ 1) w := by rw [pow_succ', Equiv.Perm.mul_apply, hpow1, pow_one]
    rw [← hpow2, ← heq, hi_eq]; exact c.unreducedPerm_symm_mem_rowSet hw
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi_pos,
      (by omega : i ≤ #(c.unreducedPerm.cycleOf w).support).trans (Finset.card_le_univ _)⟩,
      hi_eq ▸ c.unreducedPerm_symm_mem_rowSet hw⟩⟩

/-- Length of the open path component starting at `w ∈ S.colSet \ S.rowSet`. -/
noncomputable def pathLength (c : ReducedContributor G S) (w : V) : ℕ :=
  if hw : w ∈ S.colSet \ S.rowSet then ((Finset.Icc 1 (Fintype.card V)).filter
      (fun k ↦ (c.unreducedPerm ^ k) w ∈ S.rowSet)).min' (c.exists_pow_mem_rowSet_nonempty hw)
  else 0

/-- For `w ∈ S.colSet \ S.rowSet`, `0 < c.pathLength w`. -/
theorem pathLength_pos (c : ReducedContributor G S) {w : V} (hw : w ∈ S.colSet \ S.rowSet) :
    0 < c.pathLength w := by
  rw [pathLength, dite_eq_left hw]; exact (Finset.mem_Icc.mp
    (Finset.mem_filter.mp (Finset.min'_mem _ (c.exists_pow_mem_rowSet_nonempty hw))).1).1

/-- For `w ∈ S.colSet \ S.rowSet`, `(c.unreducedPerm ^ c.pathLength w) w ∈ S.rowSet`. -/
theorem pow_pathLength_mem (c : ReducedContributor G S) {w : V} (hw : w ∈ S.colSet \ S.rowSet) :
    (c.unreducedPerm ^ c.pathLength w) w ∈ S.rowSet := by
  rw [pathLength, dite_eq_left hw]; exact (Finset.mem_filter.mp
    (Finset.min'_mem _ (c.exists_pow_mem_rowSet_nonempty hw))).2

/-- For `w ∈ S.colSet \ S.rowSet` and `j < c.pathLength w`, `(c.unreducedPerm ^ j) w ∉ S.rowSet`. -/
theorem pow_lt_pathLength_notMem (c : ReducedContributor G S) {w : V} (hw : w ∈ S.colSet \ S.rowSet)
    {j : ℕ} (hj : j < c.pathLength w) : (c.unreducedPerm ^ j) w ∉ S.rowSet := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos; · simpa using (Finset.mem_sdiff.mp hw).2
  intro hmem; rw [pathLength, dite_eq_left hw] at hj
  have hmin_le : ((Finset.Icc 1 (Fintype.card V)).filter
      (fun k ↦ (c.unreducedPerm ^ k) w ∈ S.rowSet)).min'
      (c.exists_pow_mem_rowSet_nonempty hw) ≤ Fintype.card V := (Finset.mem_Icc.mp
    (Finset.mem_filter.mp (Finset.min'_mem _ (c.exists_pow_mem_rowSet_nonempty hw))).1).2
  exact Nat.lt_le_asymm hj (Finset.min'_le _ j
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj_pos, hj.le.trans hmin_le⟩, hmem⟩))

/-- The terminal vertex `(c.unreducedPerm ^ c.pathLength w) w` lies in `S.rowSet \ S.colSet`. -/
theorem pow_pathLength_mem_sdiff (c : ReducedContributor G S) {w : V}
    (hw : w ∈ S.colSet \ S.rowSet) :
    (c.unreducedPerm ^ c.pathLength w) w ∈ S.rowSet \ S.colSet := by
  refine Finset.mem_sdiff.mpr ⟨c.pow_pathLength_mem hw, ?_⟩; have hpos := c.pathLength_pos hw
  have hstep : (c.unreducedPerm ^ c.pathLength w) w =
      c.unreducedPerm ((c.unreducedPerm ^ (c.pathLength w - 1)) w) := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos]
  rw [hstep, c.unreducedPerm_mem_colSet_iff]
  exact c.pow_lt_pathLength_notMem hw (Nat.sub_lt hpos zero_lt_one)

private theorem injOn_range_pathLength (c : ReducedContributor G S) {w : V}
    (hw : w ∈ S.colSet \ S.rowSet) :
    Set.InjOn (fun j ↦ (c.unreducedPerm ^ j) w) (Finset.range (c.pathLength w)) := by
  intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_coe, Finset.mem_range] at ha hb
  wlog hle : a ≤ b generalizing a b; · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
  exfalso
  have heq : (c.unreducedPerm ^ (b - a)) w = w := by
    apply (c.unreducedPerm ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab]
  have hstep : (c.unreducedPerm ^ (b - a)) w =
      c.unreducedPerm ((c.unreducedPerm ^ (b - a - 1)) w) := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
  have hnot : c.unreducedPerm ((c.unreducedPerm ^ (b - a - 1)) w) ∉ S.colSet := by
    rw [c.unreducedPerm_mem_colSet_iff]; exact c.pow_lt_pathLength_notMem hw (by omega)
  rw [← hstep, heq] at hnot; exact hnot (Finset.mem_sdiff.mp hw).1

/-- Loop component keys of `c : ReducedContributor G S`. -/
def loopKeys [DecidableEq I] (c : ReducedContributor G S) : Finset (ComponentKey V) :=
  (Finset.univ.filter fun v : {v : V // v ∉ S.rowSet} ↦ (c.step v).IsLoop).image
    (fun v ↦ ComponentKey.loop v.1)

/-- Closed cycle component keys of `c` lying entirely inside `S.rowSetᶜ`. -/
noncomputable def cycleKeys (c : ReducedContributor G S) : Finset (ComponentKey V) :=
  (c.unreducedPerm.cycleFactorsFinset.filter fun γ ↦ ∀ x ∈ γ.support, x ∉ S.rowSet).image
    ComponentKey.cycle

/-- Open path component keys starting at `w ∈ S.colSet \ S.rowSet`. -/
def pathKeys (_c : ReducedContributor G S) : Finset (ComponentKey V) :=
  (S.colSet \ S.rowSet).image ComponentKey.path

/-- Complete finset of component keys of a reduced contributor `c`. -/
noncomputable def components [DecidableEq I] (c : ReducedContributor G S) :
    Finset (ComponentKey V) := c.loopKeys ∪ c.cycleKeys ∪ c.pathKeys

/-- Set of unremoved vertices `{v : V // v ∉ S.rowSet}` belonging to component `k` of `c`. -/
noncomputable def componentVerts [DecidableEq I] (c : ReducedContributor G S)
    (k : ComponentKey V) : Finset {v : V // v ∉ S.rowSet} :=
  match k with
  | ComponentKey.loop u => Finset.univ.filter fun v ↦ v.1 = u ∧ (c.step v).IsLoop
  | ComponentKey.cycle γ =>
      if γ ∈ c.unreducedPerm.cycleFactorsFinset ∧ ∀ x ∈ γ.support, x ∉ S.rowSet then
        Finset.univ.filter fun v ↦ v.1 ∈ γ.support else ∅
  | ComponentKey.path w =>
      if w ∈ S.colSet \ S.rowSet then
        Finset.univ.filter fun v ↦ ∃ j < c.pathLength w, (c.unreducedPerm ^ j) w = v.1 else ∅

/-- Multiplicative sign of a component `k` of `c`. -/
noncomputable def componentSign [DecidableEq I] (c : ReducedContributor G S)
    (k : ComponentKey V) : ℤˣ := ∏ v ∈ c.componentVerts k, (c.step v).stepSign

/-- Ordered list of $P_1$-steps along an open path component starting at `w ∈ S.colSet \ S.rowSet`.
-/
noncomputable def pathSteps (c : ReducedContributor G S) (w : V) (hw : w ∈ S.colSet \ S.rowSet) :
    List G.P1Map := List.ofFn fun j : Fin (c.pathLength w) ↦
  c.step ⟨(c.unreducedPerm ^ j.1) w, c.pow_lt_pathLength_notMem hw j.2⟩

/-- Membership characterization for `c.components`. -/
theorem mem_components [DecidableEq I] (c : ReducedContributor G S) {k : ComponentKey V} :
    k ∈ c.components ↔
      (∃ v : {v : V // v ∉ S.rowSet}, (c.step v).IsLoop ∧ k = ComponentKey.loop v.1) ∨
      (∃ γ ∈ c.unreducedPerm.cycleFactorsFinset,
        (∀ x ∈ γ.support, x ∉ S.rowSet) ∧ k = ComponentKey.cycle γ) ∨
      (∃ w ∈ S.colSet \ S.rowSet, k = ComponentKey.path w) := by
  simp only [components, loopKeys, cycleKeys, pathKeys, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, or_assoc]
  exact ⟨by rintro (⟨v, hv, rfl⟩ | ⟨γ, ⟨h1, h2⟩, rfl⟩ | ⟨w, hw, rfl⟩) <;>
            first | exact Or.inl ⟨_, ‹_›, rfl⟩ | exact Or.inr (Or.inl ⟨_, h1, h2, rfl⟩)
                  | exact Or.inr (Or.inr ⟨_, ‹_›, rfl⟩),
         by rintro (⟨v, hv, rfl⟩ | ⟨γ, h1, h2, rfl⟩ | ⟨w, hw, rfl⟩) <;>
            first | exact Or.inl ⟨_, ‹_›, rfl⟩ | exact Or.inr (Or.inl ⟨_, ⟨h1, h2⟩, rfl⟩)
                  | exact Or.inr (Or.inr ⟨_, ‹_›, rfl⟩)⟩

private theorem mem_componentVerts_loop [DecidableEq I] (c : ReducedContributor G S) {u : V}
    {v : {v : V // v ∉ S.rowSet}} :
    v ∈ c.componentVerts (ComponentKey.loop u) ↔ v.1 = u ∧ (c.step v).IsLoop := by
  simp [componentVerts]

private theorem mem_componentVerts_cycle [DecidableEq I] (c : ReducedContributor G S)
    {γ : Equiv.Perm V} {v : {v : V // v ∉ S.rowSet}} :
    v ∈ c.componentVerts (ComponentKey.cycle γ) ↔
      γ ∈ c.unreducedPerm.cycleFactorsFinset ∧
        (∀ x ∈ γ.support, x ∉ S.rowSet) ∧ v.1 ∈ γ.support := by
  dsimp only [componentVerts]; split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨h.1, h.2, hv⟩, fun ⟨_, _, hv⟩ ↦ hv⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]; exact fun h1 h2 _ ↦ h ⟨h1, h2⟩

private theorem mem_componentVerts_path [DecidableEq I] (c : ReducedContributor G S) {w : V}
    {v : {v : V // v ∉ S.rowSet}} :
    v ∈ c.componentVerts (ComponentKey.path w) ↔
      w ∈ S.colSet \ S.rowSet ∧ ∃ j < c.pathLength w, (c.unreducedPerm ^ j) w = v.1 := by
  dsimp only [componentVerts]; split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ ⟨h, hj⟩, fun ⟨_, hj⟩ ↦ hj⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]; exact fun hw _ ↦ h hw

/-- Every active component `k ∈ c.components` has a nonempty vertex set. -/
theorem componentVerts_nonempty [DecidableEq I] (c : ReducedContributor G S) {k : ComponentKey V}
    (hk : k ∈ c.components) : (c.componentVerts k).Nonempty := by
  rcases (c.mem_components).mp hk with ⟨v, hv, rfl⟩ | ⟨γ, hγ1, hγ2, rfl⟩ | ⟨w, hw, rfl⟩
  · exact ⟨v, (c.mem_componentVerts_loop).mpr ⟨rfl, hv⟩⟩
  · obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγ1).1.nonempty_support
    exact ⟨⟨x, hγ2 x hx⟩, (c.mem_componentVerts_cycle).mpr ⟨hγ1, hγ2, hx⟩⟩
  · exact ⟨⟨w, (Finset.mem_sdiff.mp hw).2⟩,
      (c.mem_componentVerts_path).mpr ⟨hw, 0, c.pathLength_pos hw, rfl⟩⟩

/-- Every step in `c.componentVerts k` for `k ∈ c.components` is an adjacency (not a backstep). -/
theorem not_isBackstep_of_mem_componentVerts [DecidableEq I] (c : ReducedContributor G S)
    {k : ComponentKey V} (hk : k ∈ c.components) {v : {v : V // v ∉ S.rowSet}}
    (hv : v ∈ c.componentVerts k) : ¬ (c.step v).IsBackstep := by
  have hperm_of : (c.step v).IsBackstep → c.unreducedPerm v.1 = v.1 := fun hbs ↦ by
    rw [c.unreducedPerm_apply_of_notMem v.2, SignedIncidenceHypergraph.P1Map.headVertex_def,
      ← SignedIncidenceHypergraph.P1Map.isBackstep_iff.mp hbs,
        ← SignedIncidenceHypergraph.P1Map.tailVertex_def,
      c.tail_port]
  rcases (c.mem_components).mp hk with ⟨_, _, rfl⟩ | ⟨γ, hγ1, _, rfl⟩ | ⟨w, hw, rfl⟩
  · exact ((c.mem_componentVerts_loop).mp hv).2.1
  · obtain ⟨_, _, hv'⟩ := (c.mem_componentVerts_cycle).mp hv
    exact fun hbs ↦ (Equiv.Perm.mem_support.mp
      (Equiv.Perm.mem_cycleFactorsFinset_support_le hγ1 hv')) (hperm_of hbs)
  · obtain ⟨_, j, _, hj⟩ := (c.mem_componentVerts_path).mp hv
    exact fun hbs ↦ c.unreducedPerm_ne_self_of_sdiff hw ((Equiv.Perm.SameCycle.apply_eq_self_iff
      (⟨(j : ℤ), by simpa using hj⟩ : c.unreducedPerm.SameCycle w v.1)).mpr (hperm_of hbs))

private theorem sameCycle_path_mem_rowSet (c : ReducedContributor G S) {w : V}
    (hw : w ∈ S.colSet \ S.rowSet) {v : V}
    (hv : ∃ j < c.pathLength w, (c.unreducedPerm ^ j) w = v) :
    ∃ x ∈ (c.unreducedPerm.cycleOf v).support, x ∈ S.rowSet := by
  obtain ⟨j, _, rfl⟩ := hv
  have hne : c.unreducedPerm ((c.unreducedPerm ^ j) w) ≠ (c.unreducedPerm ^ j) w := fun heq ↦
    c.unreducedPerm_ne_self_of_sdiff hw
      ((Equiv.Perm.SameCycle.apply_eq_self_iff ⟨(j : ℤ), by simp⟩).mpr heq)
  refine ⟨c.unreducedPerm.symm w, ?_, c.unreducedPerm_symm_mem_rowSet hw⟩
  rw [Equiv.Perm.mem_support_cycleOf_iff' hne]; refine ⟨-1 + -(j : ℤ), ?_⟩
  rw [zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, zpow_neg, zpow_natCast,
    show (c.unreducedPerm ^ j)⁻¹ ((c.unreducedPerm ^ j) w) = w by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl, Equiv.Perm.inv_def]

private theorem path_start_unique (c : ReducedContributor G S) {w₁ w₂ v : V}
    (hw₁ : w₁ ∈ S.colSet \ S.rowSet) (hw₂ : w₂ ∈ S.colSet \ S.rowSet)
    {j₁ : ℕ} (hj₁ : j₁ < c.pathLength w₁) (heq₁ : (c.unreducedPerm ^ j₁) w₁ = v)
    {j₂ : ℕ} (hj₂ : j₂ < c.pathLength w₂) (heq₂ : (c.unreducedPerm ^ j₂) w₂ = v) : w₁ = w₂ := by
  wlog hle : j₁ ≤ j₂ generalizing w₁ w₂ j₁ j₂
  · exact (this hw₂ hw₁ hj₂ heq₂ hj₁ heq₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact (c.unreducedPerm ^ j₁).injective (heq₁.trans heq₂.symm)
  exfalso
  have heq : (c.unreducedPerm ^ (j₂ - j₁)) w₂ = w₁ := by
    apply (c.unreducedPerm ^ j₁).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq₂, ← heq₁]
  have hstep : (c.unreducedPerm ^ (j₂ - j₁)) w₂ =
      c.unreducedPerm ((c.unreducedPerm ^ (j₂ - j₁ - 1)) w₂) := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
  have hnot : c.unreducedPerm ((c.unreducedPerm ^ (j₂ - j₁ - 1)) w₂) ∉ S.colSet := by
    rw [c.unreducedPerm_mem_colSet_iff]; exact c.pow_lt_pathLength_notMem hw₂ (by omega)
  rw [← hstep, heq] at hnot; exact hnot (Finset.mem_sdiff.mp hw₁).1

private theorem exists_path_of_cycle_hits_rowSet (c : ReducedContributor G S)
    {v : {v : V // v ∉ S.rowSet}} (hv_fix : c.unreducedPerm v.1 ≠ v.1)
    {x : V} (hx_supp : x ∈ (c.unreducedPerm.cycleOf v.1).support) (hx_row : x ∈ S.rowSet) :
    ∃ w ∈ S.colSet \ S.rowSet, ∃ j < c.pathLength w, (c.unreducedPerm ^ j) w = v.1 := by
  obtain ⟨m, hm_eq⟩ := (Equiv.Perm.sameCycle_inv.mpr
    ((Equiv.Perm.mem_support_cycleOf_iff' hv_fix).mp hx_supp)).exists_nat_pow_eq
  have hex : ∃ n : ℕ, (c.unreducedPerm⁻¹ ^ n) v.1 ∈ S.rowSet := ⟨m, hm_eq ▸ hx_row⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : (c.unreducedPerm⁻¹ ^ k) v.1 ∈ S.rowSet := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0; have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero, Equiv.Perm.coe_one, id] at hk_spec; exact v.2 hk_spec
  let w : V := (c.unreducedPerm⁻¹ ^ (k - 1)) v.1
  have hw_col : w ∈ S.colSet := by
    have heq : c.unreducedPerm.symm w = (c.unreducedPerm⁻¹ ^ k) v.1 := by
      dsimp only [w]
      rw [← Equiv.Perm.inv_def, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk_pos]
    rw [← c.unreducedPerm.apply_symm_apply w, c.unreducedPerm_mem_colSet_iff, heq]; exact hk_spec
  have hw : w ∈ S.colSet \ S.rowSet :=
    Finset.mem_sdiff.mpr ⟨hw_col, Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)⟩
  have hw_pow : (c.unreducedPerm ^ (k - 1)) w = v.1 := by
    dsimp only [w]; rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.coe_one, id]
  have hlt_len : k - 1 < c.pathLength w := by
    by_contra hge; have hle : c.pathLength w ≤ k - 1 := Nat.le_of_not_lt hge
    have hpow_eq : (c.unreducedPerm ^ c.pathLength w) w =
        (c.unreducedPerm⁻¹ ^ (k - 1 - c.pathLength w)) v.1 := by
      nth_rw 2 [show w = (c.unreducedPerm ^ (-((k - 1 : ℕ) : ℤ))) v.1 by
        simp [w, zpow_neg, inv_pow]]
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
        show (c.pathLength w : ℤ) + -((k - 1 : ℕ) : ℤ) =
          -((k - 1 - c.pathLength w : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, inv_pow]
    exact Nat.find_min hex (by omega) (hpow_eq ▸ c.pow_pathLength_mem hw)
  exact ⟨w, hw, k - 1, hlt_len, hw_pow⟩

private noncomputable def componentOf (c : ReducedContributor G S) (v : {v : V // v ∉ S.rowSet}) :
    ComponentKey V :=
  if hv_fix : c.unreducedPerm v.1 = v.1 then ComponentKey.loop v.1
  else let γ := c.unreducedPerm.cycleOf v.1
    if hsub : ∀ x ∈ γ.support, x ∉ S.rowSet then ComponentKey.cycle γ
    else ComponentKey.path (by
      classical
      have h : ∃ x ∈ γ.support, x ∈ S.rowSet := by push Not at hsub; exact hsub
      exact (c.exists_path_of_cycle_hits_rowSet hv_fix h.choose_spec.1 h.choose_spec.2).choose)

private theorem componentOf_eq_of_mem [DecidableEq I] (c : ReducedContributor G S)
    {k : ComponentKey V} (hk : k ∈ c.components) {v : {v : V // v ∉ S.rowSet}}
    (hv : v ∈ c.componentVerts k) : k = c.componentOf v := by
  dsimp only [componentOf]
  rcases (c.mem_components).mp hk with ⟨_, _, rfl⟩ | ⟨γ, hγ, _, rfl⟩ | ⟨w, hw, rfl⟩
  · obtain ⟨hvu, hloop⟩ := (c.mem_componentVerts_loop).mp hv
    rw [dite_eq_left (by rw [c.unreducedPerm_apply_of_notMem v.2, ← hloop.2, c.tail_port]), hvu]
  · obtain ⟨_, hsub, hv_supp⟩ := (c.mem_componentVerts_cycle).mp hv
    have hv_fix : c.unreducedPerm v.1 ≠ v.1 :=
      Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hγ hv_supp)
    have hcyc : c.unreducedPerm.cycleOf v.1 = γ := (Equiv.Perm.cycle_is_cycleOf hv_supp hγ).symm
    rw [dite_eq_right hv_fix, dite_eq_left (hcyc ▸ hsub), hcyc]
  · obtain ⟨_, j, hj_lt, hj_eq⟩ := (c.mem_componentVerts_path).mp hv
    have hv_fix : c.unreducedPerm v.1 ≠ v.1 := fun heq ↦ c.unreducedPerm_ne_self_of_sdiff hw
      ((Equiv.Perm.SameCycle.apply_eq_self_iff
        (⟨(j : ℤ), by simpa using hj_eq⟩ : c.unreducedPerm.SameCycle w v.1)).mpr heq)
    obtain ⟨x, hx_supp, hx_row⟩ := c.sameCycle_path_mem_rowSet hw ⟨j, hj_lt, hj_eq⟩
    rw [dite_eq_right hv_fix, dite_eq_right fun h ↦ h x hx_supp hx_row]; congr 1; classical
    have hex : ∃ y ∈ (c.unreducedPerm.cycleOf v.1).support, y ∈ S.rowSet := ⟨x, hx_supp, hx_row⟩
    obtain ⟨hw', j', hj', hj'_eq⟩ :=
      (c.exists_path_of_cycle_hits_rowSet hv_fix hex.choose_spec.1 hex.choose_spec.2).choose_spec
    exact c.path_start_unique hw hw' hj_lt hj_eq hj' hj'_eq

/-- Distinct components in `c.components` have pairwise disjoint vertex sets. -/
theorem componentVerts_pairwiseDisjoint [DecidableEq I] (c : ReducedContributor G S) :
    (c.components : Set (ComponentKey V)).PairwiseDisjoint c.componentVerts :=
  fun _ hk₁ _ hk₂ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((c.componentOf_eq_of_mem hk₁ hv₁).trans (c.componentOf_eq_of_mem hk₂ hv₂).symm)

/-- The components of `c` partition the non-backstep steps of `c`. -/
theorem biUnion_componentVerts_eq [DecidableEq I] (c : ReducedContributor G S) :
    c.components.biUnion c.componentVerts =
      Finset.univ.filter fun v : {v : V // v ∉ S.rowSet} ↦ ¬ (c.step v).IsBackstep := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hk, hv⟩ ↦ c.not_isBackstep_of_mem_componentVerts hk hv, fun hnotbs ↦ ?_⟩
  by_cases hv_fix : c.unreducedPerm v.1 = v.1
  · have hloop : (c.step v).IsLoop :=
      ⟨hnotbs, by rw [c.tail_port v, ← c.unreducedPerm_apply_of_notMem v.2, hv_fix]⟩
    exact ⟨ComponentKey.loop v.1, (c.mem_components).mpr (Or.inl ⟨v, hloop, rfl⟩),
      (c.mem_componentVerts_loop).mpr ⟨rfl, hloop⟩⟩
  · let γ := c.unreducedPerm.cycleOf v.1
    have hγ : γ ∈ c.unreducedPerm.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hv_fix)
    by_cases hsub : ∀ x ∈ γ.support, x ∉ S.rowSet
    · exact ⟨ComponentKey.cycle γ, (c.mem_components).mpr (Or.inr (Or.inl ⟨γ, hγ, hsub, rfl⟩)),
        (c.mem_componentVerts_cycle).mpr
          ⟨hγ, hsub, (Equiv.Perm.mem_support_cycleOf_iff' hv_fix).mpr Equiv.Perm.SameCycle.rfl⟩⟩
    · push Not at hsub; obtain ⟨x, hx_supp, hx_row⟩ := hsub
      obtain ⟨w, hw, j, hj_lt, hj_eq⟩ := c.exists_path_of_cycle_hits_rowSet hv_fix hx_supp hx_row
      exact ⟨ComponentKey.path w, (c.mem_components).mpr (Or.inr (Or.inr ⟨w, hw, rfl⟩)),
        (c.mem_componentVerts_path).mpr ⟨hw, j, hj_lt, hj_eq⟩⟩

/-- Every loop component has cardinality `1`. -/
theorem componentVerts_card_loop [DecidableEq I] (c : ReducedContributor G S)
    {v : {v : V // v ∉ S.rowSet}} (hv : (c.step v).IsLoop) :
    (c.componentVerts (ComponentKey.loop v.1)).card = 1 := by
  rw [show c.componentVerts (ComponentKey.loop v.1) = {v} by
    ext u; rw [c.mem_componentVerts_loop, Finset.mem_singleton, Subtype.ext_iff]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Subtype.ext h ▸ hv⟩⟩, Finset.card_singleton]

/-- Every closed cycle component `γ` has cardinality `γ.support.card`. -/
theorem componentVerts_card_cycle [DecidableEq I] (c : ReducedContributor G S)
    {γ : Equiv.Perm V} (hγ : γ ∈ c.unreducedPerm.cycleFactorsFinset)
    (hsub : ∀ x ∈ γ.support, x ∉ S.rowSet) :
    (c.componentVerts (ComponentKey.cycle γ)).card = γ.support.card :=
  Finset.card_bij (fun v _ ↦ v.1) (fun _ hv ↦ ((c.mem_componentVerts_cycle).mp hv).2.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hsub x hx⟩, (c.mem_componentVerts_cycle).mpr ⟨hγ, hsub, hx⟩, rfl⟩)

/-- Every open path component starting at `w ∈ S.colSet \ S.rowSet` has cardinality
`c.pathLength w`. -/
theorem componentVerts_card_path [DecidableEq I] (c : ReducedContributor G S) {w : V}
    (hw : w ∈ S.colSet \ S.rowSet) :
    (c.componentVerts (ComponentKey.path w)).card = c.pathLength w := by
  symm; rw [← Finset.card_range (c.pathLength w)]
  exact Finset.card_bij
    (fun j hj ↦ ⟨(c.unreducedPerm ^ j) w, c.pow_lt_pathLength_notMem hw (Finset.mem_range.mp hj)⟩)
    (fun j hj ↦ (c.mem_componentVerts_path).mpr ⟨hw, j, Finset.mem_range.mp hj, rfl⟩)
    (fun a ha b hb hab ↦ c.injOn_range_pathLength hw ha hb (congrArg Subtype.val hab))
    (fun _ hv ↦ let ⟨_, j, hj, heq⟩ := (c.mem_componentVerts_path).mp hv
      ⟨j, Finset.mem_range.mpr hj, Subtype.ext heq⟩)

/-- Number of negative components (with `componentSign = -1`) in `c`. -/
noncomputable def nc [DecidableEq I] (c : ReducedContributor G S) : ℕ :=
  (c.components.filter fun k ↦ c.componentSign k = -1).card

/-- Number of positive components (with `componentSign = 1`) in `c`. -/
noncomputable def pc [DecidableEq I] (c : ReducedContributor G S) : ℕ :=
  (c.components.filter fun k ↦ c.componentSign k = 1).card

/-- Number of even-length components in `c`. -/
noncomputable def ec [DecidableEq I] (c : ReducedContributor G S) : ℕ :=
  (c.components.filter fun k ↦ Even (c.componentVerts k).card).card

/-- Number of odd-length components in `c`. -/
noncomputable def oc [DecidableEq I] (c : ReducedContributor G S) : ℕ :=
  (c.components.filter fun k ↦ Odd (c.componentVerts k).card).card

/-- Positive and negative component counts sum to the total number of components. -/
theorem pc_add_nc [DecidableEq I] (c : ReducedContributor G S) :
    c.pc + c.nc = c.components.card := by
  rw [pc, nc, show (c.components.filter fun k ↦ c.componentSign k = 1) =
      c.components.filter fun k ↦ ¬ c.componentSign k = -1 by
    ext k; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    rcases Int.units_eq_one_or (c.componentSign k) with h | h <;> simp [h], add_comm,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
    Finset.filter_union_filter_not_eq (p := fun k ↦ c.componentSign k = -1) c.components]

/-- Even and odd component counts sum to the total number of components. -/
theorem ec_add_oc [DecidableEq I] (c : ReducedContributor G S) :
    c.ec + c.oc = c.components.card := by
  rw [ec, oc, show (c.components.filter fun k ↦ Odd (c.componentVerts k).card) =
      c.components.filter fun k ↦ ¬ Even (c.componentVerts k).card by
    ext k; simp [Nat.not_even_iff_odd], ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
    Finset.filter_union_filter_not_eq (p := fun k ↦ Even (c.componentVerts k).card) c.components]

/-- Contributor sign `csgn(c) = (-1) ^ (evenCycleCount c.unreducedPerm + c.nc + c.bs)`. -/
noncomputable def csgn [DecidableEq I] (c : ReducedContributor G S) : ℤ :=
  (-1 : ℤ) ^ (evenCycleCount c.unreducedPerm + c.nc + c.bs)

/-- Unfolding lemma for `ReducedContributor.csgn`. -/
theorem csgn_def [DecidableEq I] (c : ReducedContributor G S) :
    c.csgn = (-1 : ℤ) ^ (evenCycleCount c.unreducedPerm + c.nc + c.bs) := rfl

/-- Fundamental sign identity: `c.csgn = c.unreducedPerm.sign * ∏ v, (c.step v).stepSign`. -/
theorem csgn_eq_perm_sign_mul_prod [DecidableEq I] (c : ReducedContributor G S) : c.csgn =
    (c.unreducedPerm.sign : ℤ) * ∏ v : {v : V // v ∉ S.rowSet}, ((c.step v).stepSign : ℤ) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun v : {v : V // v ∉ S.rowSet} ↦ (c.step v).IsBackstep) (fun v ↦ ((c.step v).stepSign : ℤ))
  have hbs : (∏ v ∈ Finset.univ.filter (fun v : {v : V // v ∉ S.rowSet} ↦ (c.step v).IsBackstep),
      ((c.step v).stepSign : ℤ)) = (-1 : ℤ) ^ c.bs := by
    rw [bs_def, ← Finset.prod_const]; exact Finset.prod_congr rfl fun v hv ↦ by
      rw [SignedIncidenceHypergraph.P1Map.stepSign_backstep (Finset.mem_filter.mp hv).2]; rfl
  have hnonbs :
      (∏ v ∈ Finset.univ.filter (fun v : {v : V // v ∉ S.rowSet} ↦ ¬ (c.step v).IsBackstep),
        ((c.step v).stepSign : ℤ)) = (-1 : ℤ) ^ c.nc := by
    rw [← c.biUnion_componentVerts_eq, Finset.prod_biUnion c.componentVerts_pairwiseDisjoint]
    have hcomp : (∏ k ∈ c.components, ∏ v ∈ c.componentVerts k, ((c.step v).stepSign : ℤ)) =
        ∏ k ∈ c.components, (c.componentSign k : ℤ) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [componentSign, Units.coe_prod]
    rw [hcomp, ← Finset.prod_filter_mul_prod_filter_not c.components
      (fun k ↦ c.componentSign k = -1) (fun k ↦ (c.componentSign k : ℤ)),
      show (∏ k ∈ c.components.filter (fun k ↦ c.componentSign k = -1),
          (c.componentSign k : ℤ)) = (-1 : ℤ) ^ c.nc by
        rw [nc, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]; rfl,
      Finset.prod_eq_one (fun k hk ↦ by
        rcases Int.units_eq_one_or (c.componentSign k) with h1 | hneg1
        · simp [h1]
        · exact False.elim ((Finset.mem_filter.mp hk).2 hneg1)), mul_one]
  rw [csgn_def, pow_add, pow_add, neg_one_pow_evenCycleCount, ← hsplit, hbs, hnonbs,
    mul_comm ((-1 : ℤ) ^ c.bs) ((-1 : ℤ) ^ c.nc), mul_assoc]

end Helpers

end ReducedContributor

namespace ZeroLoadedReduced

/-- Contributor sign of a reduced contributor in `zeroLoading G`. -/
noncomputable def csgn [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ZeroLoadedReduced G S) : ℤ := c.toReduced.csgn

/-- Unfolding lemma for `ZeroLoadedReduced.csgn`. -/
theorem csgn_def [Fintype V] [DecidableEq V] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ZeroLoadedReduced G S) : c.csgn = c.toReduced.csgn := rfl

/-- The explicit bijection `nonzeroReducedEquiv G S` preserves `csgn`. -/
theorem csgn_nonzeroReducedEquiv [Fintype V] [DecidableEq V] [DecidableEq I]
    (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V)
    (c : {c : ZeroLoadedReduced G S // c.IsNonzero}) :
    (nonzeroReducedEquiv G S c).csgn = c.1.csgn := by
  have hperm : (nonzeroReducedEquiv G S c).unreducedPerm = c.1.toReduced.unreducedPerm := by
    ext v; by_cases hv : v ∈ S.rowSet; · simp [hv]
    · simp only [ReducedContributor.unreducedPerm_apply_of_notMem _ hv,
        nonzeroReducedEquiv_apply_step]
      rw [← liftP1MapToZeroLoading_headVertex, (nonzeroStepExtract c.1 c.2 ⟨v, hv⟩).2]
  have hsign : ∀ v : {v : V // v ∉ S.rowSet},
      ((nonzeroReducedEquiv G S c).step v).stepSign = (c.1.toReduced.step v).stepSign := fun v ↦ by
    rw [nonzeroReducedEquiv_apply_step, ← liftP1MapToZeroLoading_stepSign,
      (nonzeroStepExtract c.1 c.2 v).2]
  rw [ReducedContributor.csgn_eq_perm_sign_mul_prod, csgn_def,
    ReducedContributor.csgn_eq_perm_sign_mul_prod, hperm]
  congr 1; exact Finset.prod_congr rfl fun v _ ↦ congrArg Units.val (hsign v)

end ZeroLoadedReduced

namespace Contributor

section Helpers

variable [Fintype V] [DecidableEq V] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}

/-- Non-backstep circle/loop components of an unreduced contributor `c : Contributor G`. -/
noncomputable def components (c : Contributor G) : Finset (ComponentKey V) :=
  (equivReducedBot G c).components

/-- Unfolding lemma for `Contributor.components`. -/
theorem components_def (c : Contributor G) :
    c.components = (equivReducedBot G c).components := rfl

/-- Number of backsteps in a contributor `c : Contributor G`. -/
def bs (c : Contributor G) : ℕ :=
  (Finset.univ.filter fun v : V ↦ (c.step v).IsBackstep).card

/-- `c.bs` agrees with `ReducedContributor.bs (equivReducedBot G c)`. -/
theorem bs_eq_reducedBot (c : Contributor G) : c.bs = (equivReducedBot G c).bs :=
  Finset.card_bij (fun v _ ↦ ⟨v, Finset.notMem_empty v⟩)
    (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v hv ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)

/-- Number of negative components in `c : Contributor G`, matching `(equivReducedBot G c).nc`. -/
noncomputable def nc (c : Contributor G) : ℕ := ReducedContributor.nc (equivReducedBot G c)

/-- Number of positive components in `c : Contributor G`, matching `(equivReducedBot G c).pc`. -/
noncomputable def pc (c : Contributor G) : ℕ := ReducedContributor.pc (equivReducedBot G c)

/-- Number of even-length components in `c : Contributor G`, matching `(equivReducedBot G c).ec`. -/
noncomputable def ec (c : Contributor G) : ℕ := ReducedContributor.ec (equivReducedBot G c)

/-- Number of odd-length components in `c : Contributor G`, matching `(equivReducedBot G c).oc`. -/
noncomputable def oc (c : Contributor G) : ℕ := ReducedContributor.oc (equivReducedBot G c)

/-- Contributor sign of `c : Contributor G`, matching `(equivReducedBot G c).csgn`. -/
noncomputable def csgn (c : Contributor G) : ℤ := (-1 : ℤ) ^ (evenCycleCount c.perm + c.nc + c.bs)

/-- `c.csgn` agrees with `ReducedContributor.csgn (equivReducedBot G c)`. -/
@[simp, grind =] theorem csgn_eq_reducedBot (c : Contributor G) :
    c.csgn = ReducedContributor.csgn (equivReducedBot G c) := by
  rw [csgn, ReducedContributor.csgn_def, equivReducedBot_unreducedPerm, nc, bs_eq_reducedBot]

/-- For an unreduced contributor `c : Contributor G`, `c.ec = evenCycleCount c.perm`. -/
theorem ec_eq_evenCycleCount (c : Contributor G) : c.ec = evenCycleCount c.perm := by
  dsimp only [ec, ReducedContributor.ec]; rw [evenCycleCount_def]
  rw [show ((equivReducedBot G c).components.filter
        fun k ↦ Even ((equivReducedBot G c).componentVerts k).card) =
      (c.perm.cycleFactorsFinset.filter fun γ ↦ Even γ.support.card).image ComponentKey.cycle by
    rw [Finset.ext_iff]; intro k
    rw [Finset.mem_filter, Finset.mem_image, ReducedContributor.mem_components]
    simp only [show (⊥ : MinorSpec V).colSet \ (⊥ : MinorSpec V).rowSet = ∅ by simp,
      Finset.notMem_empty, false_and, exists_false, or_false]; constructor
    · rintro ⟨⟨v, hv, rfl⟩ | ⟨γ, hγ, _, rfl⟩, heven⟩
      · exact False.elim
          (Nat.not_even_one ((equivReducedBot G c).componentVerts_card_loop hv ▸ heven))
      · rw [(equivReducedBot G c).componentVerts_card_cycle hγ (fun _ _ ↦ Finset.notMem_empty _)]
          at heven
        exact ⟨γ, Finset.mem_filter.mpr ⟨equivReducedBot_unreducedPerm G c ▸ hγ, heven⟩, rfl⟩
    · rintro ⟨γ, hγmem, rfl⟩; obtain ⟨hγ, heven⟩ := Finset.mem_filter.mp hγmem
      have hγ' : γ ∈ (equivReducedBot G c).unreducedPerm.cycleFactorsFinset := by
        simpa [equivReducedBot_unreducedPerm] using hγ
      exact ⟨Or.inr ⟨γ, hγ', fun _ _ ↦ Finset.notMem_empty _, rfl⟩,
        (equivReducedBot G c).componentVerts_card_cycle hγ'
          (fun _ _ ↦ Finset.notMem_empty _) ▸ heven⟩,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]

/-- Fundamental sign identity for unreduced contributors. -/
theorem csgn_eq_perm_sign_mul_prod (c : Contributor G) :
    c.csgn = (c.perm.sign : ℤ) * ∏ v : V, ((c.step v).stepSign : ℤ) := by
  rw [csgn_eq_reducedBot, ReducedContributor.csgn_eq_perm_sign_mul_prod,
    equivReducedBot_unreducedPerm]
  congr 1; exact Fintype.prod_equiv
    ⟨Subtype.val, fun v ↦ ⟨v, Finset.notMem_empty v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl

end Helpers

end Contributor

/-! ### Total-Minor Polynomial Theorem -/

/-- The *total-minor polynomial* `totalMinorPoly L := det(X - L) ∈ ℤ[x_{u,v}]` of an integer
square matrix `L : Matrix V V ℤ`. -/
noncomputable def totalMinorPoly [Fintype V] [DecidableEq V] (L : Matrix V V ℤ) :
    MvPolynomial (V × V) ℤ :=
  (Matrix.of (fun u v ↦ MvPolynomial.X (u, v)) - L.map MvPolynomial.C).det

/-- Unfolding lemma for `totalMinorPoly`. -/
theorem totalMinorPoly_def [Fintype V] [DecidableEq V] (L : Matrix V V ℤ) : totalMinorPoly L =
    (Matrix.of (fun u v ↦ MvPolynomial.X (u, v)) - L.map MvPolynomial.C).det := rfl

private def minorSpecOfPerm (π : Equiv.Perm V) (U : Finset V) : MinorSpec V where
  pairs := U.map ⟨fun u ↦ (u, π u), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  inj_fst _ hp _ hq h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hq
    cases h; rfl
  inj_snd _ hp _ hq h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hq
    cases π.injective h; rfl

private theorem mem_minorSpecOfPerm (π : Equiv.Perm V) (U : Finset V)
    (p : V × V) : p ∈ (minorSpecOfPerm π U).pairs ↔ p.1 ∈ U ∧ π p.1 = p.2 := by
  simp only [minorSpecOfPerm, Finset.mem_map]
  exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ ⟨hu, rfl⟩, fun ⟨hu, hp⟩ ↦ ⟨p.1, hu, Prod.ext rfl hp⟩⟩

private theorem minorSpecOfPerm_rowSet [DecidableEq V] (π : Equiv.Perm V) (U : Finset V) :
    (minorSpecOfPerm π U).rowSet = U := by ext; simp [mem_minorSpecOfPerm]

private theorem sum_perm_finset_eq_sum_minorSpec [Fintype V] [DecidableEq V] {R : Type*}
    [AddCommMonoid R] (f : Equiv.Perm V → Finset V → R) :
    ∑ π : Equiv.Perm V, ∑ U : Finset V, f π U = ∑ S : MinorSpec V,
      ∑ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2}, f π.1 S.rowSet := by
  rw [← Fintype.sum_prod_type']; refine (Fintype.sum_equiv
    { toFun := fun ⟨π, U⟩ ↦
        ⟨minorSpecOfPerm π U, ⟨π, fun p hp ↦ ((mem_minorSpecOfPerm π U p).mp hp).2⟩⟩
      invFun := fun ⟨S, ⟨π, _⟩⟩ ↦ (π, S.rowSet)
      left_inv := fun ⟨π, U⟩ ↦ Prod.ext rfl (minorSpecOfPerm_rowSet π U)
      right_inv := fun ⟨S, ⟨π, hπ⟩⟩ ↦ by
        have hS : minorSpecOfPerm π S.rowSet = S := by
          ext ⟨u, w⟩; rw [mem_minorSpecOfPerm, S.mem_rowSet]
          refine ⟨fun ⟨⟨w', hw'⟩, heq⟩ ↦ ?_, fun h ↦ ⟨⟨w, h⟩, hπ _ h⟩⟩
          exact (show w' = w from (hπ (u, w') hw').symm.trans heq) ▸ hw'
        exact Sigma.ext hS ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hS])).mpr rfl) }
    _ (fun p : Σ S : MinorSpec V, {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2} ↦
      f p.2.1 p.1.rowSet)
    fun ⟨π, U⟩ ↦ by dsimp; rw [minorSpecOfPerm_rowSet]).trans (Fintype.sum_sigma _)

private def sigmaToReduced [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (t : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2} →
      {v : V // v ∉ S.rowSet} → Finset G.P1Map)
    (ht : ∀ π v m, m ∈ t π v ↔ m.tailVertex = v.1 ∧ m.headVertex = π.1 v.1)
    (p : Σ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2},
      {f : {v : V // v ∉ S.rowSet} → G.P1Map // f ∈ Fintype.piFinset (t π)}) :
    ReducedContributor G S :=
  have hf' : ∀ v, (p.2.1 v).tailVertex = v.1 ∧ (p.2.1 v).headVertex = p.1.1 v.1 := fun v ↦
    (ht p.1 v (p.2.1 v)).mp (Fintype.mem_piFinset.mp p.2.2 v)
  { step := p.2.1, tail_port := fun v ↦ (hf' v).1
    head_notMem := fun v hcol ↦ by
      obtain ⟨u, hu⟩ := (S.mem_colSet _).mp hcol
      exact v.2 ((p.1.1.injective ((p.1.2 (u, _) hu).trans (hf' v).2)) ▸
        (S.mem_rowSet u).mpr ⟨_, hu⟩)
    bijective_head := ⟨fun v₁ v₂ h ↦ Subtype.ext (p.1.1.injective
        ((hf' v₁).2.symm.trans ((congrArg Subtype.val h).trans (hf' v₂).2))),
      fun ⟨w, hw⟩ ↦ ⟨⟨p.1.1.symm w, fun hrow ↦ by
          obtain ⟨w', hw'⟩ := (S.mem_rowSet _).mp hrow
          exact hw ((S.mem_colSet w).mpr ⟨p.1.1.symm w,
            ((p.1.1.apply_symm_apply w).symm.trans (p.1.2 _ hw')) ▸ hw'⟩)⟩,
        Subtype.ext ((hf' _).2.trans (p.1.1.apply_symm_apply w))⟩⟩ }

private theorem sigmaToReduced_unreducedPerm [Fintype V] [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (t : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2} →
      {v : V // v ∉ S.rowSet} → Finset G.P1Map)
    (ht : ∀ π v m, m ∈ t π v ↔ m.tailVertex = v.1 ∧ m.headVertex = π.1 v.1)
    (p : Σ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2},
      {f : {v : V // v ∉ S.rowSet} → G.P1Map // f ∈ Fintype.piFinset (t π)}) :
    (sigmaToReduced t ht p).unreducedPerm = p.1.1 := by
  ext v; by_cases hv : v ∈ S.rowSet
  · rw [ReducedContributor.unreducedPerm_apply_of_mem _ hv]
    exact (p.1.2 _ (S.toEquiv_mem_pairs ⟨v, hv⟩)).symm
  · rw [ReducedContributor.unreducedPerm_apply_of_notMem _ hv]
    exact ((ht p.1 ⟨v, hv⟩ (p.2.1 ⟨v, hv⟩)).mp (Fintype.mem_piFinset.mp p.2.2 ⟨v, hv⟩)).2

private theorem prod_neg_laplacian_eq_sum [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) :
    (∑ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2}, (Equiv.Perm.sign π.1 : ℤ) *
        ∏ v : {v : V // v ∉ S.rowSet}, (-G.laplacian v.1 (π.1 v.1))) =
    ∑ c : ReducedContributor G S, c.csgn := by
  let t : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2} →
      {v : V // v ∉ S.rowSet} → Finset G.P1Map := fun π v ↦
    Finset.univ.filter fun m : G.P1Map ↦ m.tailVertex = v.1 ∧ m.headVertex = π.1 v.1
  have ht : ∀ π v m, m ∈ t π v ↔ m.tailVertex = v.1 ∧ m.headVertex = π.1 v.1 := fun _ _ _ ↦ by
    simp [t]
  rw [show (∑ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2}, (Equiv.Perm.sign π.1 : ℤ) *
        ∏ v : {v : V // v ∉ S.rowSet}, (-G.laplacian v.1 (π.1 v.1))) =
      ∑ p : Σ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2},
          {f : {v : V // v ∉ S.rowSet} → G.P1Map // f ∈ Fintype.piFinset (t π)},
        (Equiv.Perm.sign p.1.1 : ℤ) * ∏ v : {v : V // v ∉ S.rowSet}, ((p.2.1 v).stepSign : ℤ) by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun π _ ↦ ?_; dsimp only
    rw [Finset.prod_congr rfl (fun v _ ↦ G.neg_laplacian_apply_eq_sum_p1Map v.1 (π.1 v.1)),
      Finset.prod_univ_sum, Finset.mul_sum]
    exact (Finset.sum_coe_sort (Fintype.piFinset (t π)) fun f ↦
      (Equiv.Perm.sign π.1 : ℤ) * ∏ v : {v : V // v ∉ S.rowSet}, ((f v).stepSign : ℤ)).symm]
  refine Fintype.sum_equiv (⟨sigmaToReduced t ht,
    fun c ↦ ⟨⟨c.unreducedPerm, fun _ hp ↦ c.unreducedPerm_apply_of_mem_pairs hp⟩,
      ⟨c.step, Fintype.mem_piFinset.mpr fun v ↦
        (ht _ v _).mpr ⟨c.tail_port v, (c.unreducedPerm_apply_of_notMem v.2).symm⟩⟩⟩,
    fun p ↦ by
      have hpi : (⟨(sigmaToReduced t ht p).unreducedPerm, fun _ hp ↦
          (sigmaToReduced t ht p).unreducedPerm_apply_of_mem_pairs hp⟩ :
          {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2}) = p.1 :=
        Subtype.ext (sigmaToReduced_unreducedPerm t ht p)
      exact Sigma.ext hpi ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hpi])).mpr rfl),
    fun _ ↦ rfl⟩ :
      (Σ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2},
        {f : {v : V // v ∉ S.rowSet} → G.P1Map // f ∈ Fintype.piFinset (t π)}) ≃
        ReducedContributor G S) _ _ fun p ↦ ?_
  change (Equiv.Perm.sign p.1.1 : ℤ) * ∏ v, ((p.2.1 v).stepSign : ℤ) = (sigmaToReduced t ht p).csgn
  rw [ReducedContributor.csgn_eq_perm_sign_mul_prod, sigmaToReduced_unreducedPerm]; rfl

/-- **Total-Minor Polynomial Theorem** (reduced contributor form):
`det(X - L_G)` equals `∑ S, C (∑ c : ReducedContributor G S, c.csgn) * ∏ p ∈ S.pairs, X p`. -/
theorem totalMinorPoly_eq_sum_reducedContributors [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    (G : SignedIncidenceHypergraph V E I) : totalMinorPoly G.laplacian =
      ∑ S : MinorSpec V, MvPolynomial.C (∑ c : ReducedContributor G S, c.csgn) *
        ∏ p ∈ S.pairs, MvPolynomial.X p := by
  rw [totalMinorPoly_def, Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Equiv.Perm V))]
  let M : Matrix V V (MvPolynomial (V × V) ℤ) :=
    Matrix.of (fun u v ↦ MvPolynomial.X (u, v)) - G.laplacian.map MvPolynomial.C
  have hterm : ∀ π : Equiv.Perm V,
      ((Equiv.Perm.sign π⁻¹ : ℤ) : MvPolynomial (V × V) ℤ) * ∏ i : V, M (π⁻¹ i) i =
      MvPolynomial.C (Equiv.Perm.sign π : ℤ) * ∑ U : Finset V, (∏ u ∈ U, MvPolynomial.X (u, π u)) *
        ∏ u ∈ Finset.univ \ U, MvPolynomial.C (-G.laplacian u (π u)) := fun π ↦ by
    rw [Equiv.Perm.sign_inv,
      ← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (V × V) ℤ), Int.cast_id,
      ← Equiv.prod_comp π, Finset.prod_congr rfl (fun u _ ↦ by simp [M, sub_eq_add_neg] :
        ∀ u ∈ Finset.univ, M (π⁻¹ (π u)) (π u) =
          MvPolynomial.X (u, π u) + MvPolynomial.C (-G.laplacian u (π u))),
      Finset.prod_add, Finset.powerset_univ]
  change (∑ π : Equiv.Perm V,
      ((Equiv.Perm.sign π⁻¹ : ℤ) : MvPolynomial (V × V) ℤ) * ∏ i : V, M (π⁻¹ i) i) = _
  simp_rw [hterm, Finset.mul_sum]; rw [sum_perm_finset_eq_sum_minorSpec]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hX : ∀ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2},
      (∏ u ∈ S.rowSet, (MvPolynomial.X (u, π.1 u) : MvPolynomial (V × V) ℤ)) =
        ∏ p ∈ S.pairs, MvPolynomial.X p := fun π ↦ by
    rw [MinorSpec.rowSet_def, Finset.prod_image (fun p hp q hq h ↦ S.inj_fst p hp q hq h)]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [π.2 p hp]
  have hcoeff : ∀ π : {π : Equiv.Perm V // ∀ p ∈ S.pairs, π p.1 = p.2},
      (MvPolynomial.C : ℤ →+* MvPolynomial (V × V) ℤ) (Equiv.Perm.sign π.1 : ℤ) *
          ((∏ p ∈ S.pairs, MvPolynomial.X p) * ∏ u ∈ Finset.univ \ S.rowSet,
            (MvPolynomial.C : ℤ →+* MvPolynomial (V × V) ℤ) (-G.laplacian u (π.1 u))) =
        (MvPolynomial.C : ℤ →+* MvPolynomial (V × V) ℤ) ((Equiv.Perm.sign π.1 : ℤ) *
          ∏ v : {v : V // v ∉ S.rowSet}, (-G.laplacian v.1 (π.1 v.1))) *
          ∏ p ∈ S.pairs, MvPolynomial.X p := fun π ↦ by
    rw [show (∏ u ∈ Finset.univ \ S.rowSet,
          (MvPolynomial.C : ℤ →+* MvPolynomial (V × V) ℤ) (-G.laplacian u (π.1 u))) =
        (MvPolynomial.C : ℤ →+* MvPolynomial (V × V) ℤ)
          (∏ v : {v : V // v ∉ S.rowSet}, (-G.laplacian v.1 (π.1 v.1))) by
      rw [map_prod]; symm; exact Finset.prod_bij (fun v _ ↦ v.1)
        (fun v _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, (Finset.mem_sdiff.mp hu).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl),
      map_mul]; ring
  simp_rw [hX, hcoeff, ← Finset.sum_mul, ← map_sum, prod_neg_laplacian_eq_sum]

/-- **Total-Minor Polynomial Theorem** (zero-loading form): `det(X - L_G)` equals the sum over
`MinorSpec V` and nonzero `{c : ZeroLoadedReduced G S // c.IsNonzero}` in `zeroLoading G`. -/
theorem totalMinorPoly_eq_sum_zeroLoaded [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    (G : SignedIncidenceHypergraph V E I) : totalMinorPoly G.laplacian =
      ∑ S : MinorSpec V,
        MvPolynomial.C (∑ c : {c : ZeroLoadedReduced G S // c.IsNonzero}, c.1.csgn) *
          ∏ p ∈ S.pairs, MvPolynomial.X p := by
  rw [totalMinorPoly_eq_sum_reducedContributors]; exact Finset.sum_congr rfl fun S _ ↦ by
    congr 2; exact (Fintype.sum_equiv (nonzeroReducedEquiv G S) _ _ fun c ↦
      (ZeroLoadedReduced.csgn_nonzeroReducedEquiv G S c).symm).symm

end Papers.arxiv_2506_12271
