module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21509.Defs
public import Papers.arxiv_2508_21509.GraphDefs

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# Graph-Theoretic and Combinatorial Lemmas for Sign Patterns

Graph-theoretic and composite-cycle combinatorics underlying `arXiv:2508.21509`:

* **Forests, trees, and tridiagonal patterns**: composite cycles on acyclic patterns are pure
  `2`-cycles; tree patterns have only even cycles; irreducible tridiagonal patterns have underlying
  graph `pathGraph n` and maximum composite cycle length `n` (even `n`) or `n - 1` (odd `n`).
* **Maximal signed path matching lemmas**: opposite-sign `2`-cycle composites on irreducible
  tridiagonal patterns (`≥ 2` odd maximal paths) and even cycles (with an odd maximal path).
* **Unicyclic graphs (`l28`, L1503–1624)** (with spanning odd path-adjacent cycles `nl111` in
  `CycleSpanning`).

## Source correspondence

Theorems `th11`, `th2.51`, `xxth3`(iii), `xxth3.14`(iii), `xxth3.22`(iii), and Lemma `l28` of
`arXiv:2508.21509`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix SimpleGraph Finset

/-! ### 1. Composite-Cycle Combinators, Forests, Trees, and Tridiagonal Patterns -/

section ForestsAndTrees

variable {ι : Type*}

/-- An irreducible combinatorially symmetric sign pattern has a connected underlying undirected
graph. -/
theorem IsIrreduciblePattern.connected_underlyingGraph {P : Matrix ι ι SignType}
    (hirr : IsIrreduciblePattern P) (hcs : IsCombinatoriallySymmetric P) :
    (underlyingGraph P).Connected := by
  obtain ⟨_, hreach⟩ := isIrreduciblePattern_iff.1 hirr; refine ⟨fun u v ↦ ?_⟩
  induction hreach u v with
  | refl => exact Reachable.refl _
  | @tail b c _ hbc ih => exact ih.trans ((hcs.underlyingGraph_adj_iff b c).2 hbc).reachable

private lemma adj_of_isCompositeCycle {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P) {S : Finset ι} {σ : Equiv.Perm S}
    (hσ : IsCompositeCycle P S σ) (x : S) : (underlyingGraph P).Adj x.1 (σ x).1 :=
  have h := isCompositeCycle_iff.1 hσ x
  (hcs.underlyingGraph_adj_iff _ _).2 ⟨fun e ↦ h (e ▸ hasZeroDiag_iff.1 hzd x.1), h⟩

private def orbitWalk {P : Matrix ι ι SignType} (hcs : IsCombinatoriallySymmetric P)
    (hzd : HasZeroDiag P) {S : Finset ι} {σ : Equiv.Perm S} (hσ : IsCompositeCycle P S σ)
    (x : S) : (m : ℕ) → (underlyingGraph P).Walk x.1 (σ^[m] x).1
  | 0 => Walk.nil
  | m + 1 => (Walk.cons (adj_of_isCompositeCycle hcs hzd hσ x)
      (orbitWalk hcs hzd hσ (σ x) m)).copy rfl (by rw [Function.iterate_succ_apply])

private lemma orbitWalk_length {P : Matrix ι ι SignType} (hcs : IsCombinatoriallySymmetric P)
    (hzd : HasZeroDiag P) {S : Finset ι} {σ : Equiv.Perm S} (hσ : IsCompositeCycle P S σ)
    (x : S) (m : ℕ) : (orbitWalk hcs hzd hσ x m).length = m := by
  induction m generalizing x with | zero => rfl | succ m ih => simp [orbitWalk, ih]

private lemma orbitWalk_getVert {P : Matrix ι ι SignType} (hcs : IsCombinatoriallySymmetric P)
    (hzd : HasZeroDiag P) {S : Finset ι} {σ : Equiv.Perm S} (hσ : IsCompositeCycle P S σ)
    (x : S) (m i : ℕ) (hi : i ≤ m) : (orbitWalk hcs hzd hσ x m).getVert i = (σ^[i] x).1 := by
  induction m generalizing x i with
  | zero => cases Nat.eq_zero_of_le_zero hi; rfl
  | succ m ih =>
    rcases i with _ | i
    · simp [orbitWalk]
    · simpa [orbitWalk, Function.iterate_succ_apply] using ih (σ x) i (by omega)

private lemma exists_cycle_of_ne_involution {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P) {S : Finset ι} {σ : Equiv.Perm S}
    (hσ : IsCompositeCycle P S σ) {x : S} (hx2 : σ (σ x) ≠ x) :
    ∃ c : (underlyingGraph P).Walk x.1 x.1, c.IsCycle ∧ c.length = Function.minimalPeriod σ x ∧
      ∀ y, y ∈ c.support ↔ ∃ i < Function.minimalPeriod σ x, y = (σ^[i] x).1 := by
  let k := Function.minimalPeriod σ x; have hkx : σ^[k] x = x := Function.iterate_minimalPeriod
  have hk_pos : 0 < k := Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ) (by
    change σ^[orderOf σ] x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq])
  have hk3 : 3 ≤ k := by
    have : k ≠ 1 := fun h ↦ (adj_of_isCompositeCycle hcs hzd hσ x).ne
      (congrArg Subtype.val (by simpa [h] using hkx)).symm
    have : k ≠ 2 := fun h ↦ hx2 (by simpa [h, Function.iterate_succ_apply] using hkx); omega
  let c := (orbitWalk hcs hzd hσ x k).copy rfl (congrArg Subtype.val hkx)
  have hclen : c.length = k := by simp [c, orbitWalk_length]
  have hc_get : ∀ i ≤ k, c.getVert i = (σ^[i] x).1 := fun i hi ↦ by
    simp [c, orbitWalk_getVert hcs hzd hσ x k i hi]
  refine ⟨c, Walk.isCycle_iff_isPath_dropLast_and_le_length.2 ⟨(Walk.IsPath.getVert_injOn_iff _).1
    fun i hi j hj hij ↦ by
      change i ≤ c.dropLast.length at hi; change j ≤ c.dropLast.length at hj
      rw [Walk.length_dropLast, hclen] at hi hj
      rw [Walk.getVert_dropLast (by omega), Walk.getVert_dropLast (by omega),
        hc_get i (by omega), hc_get j (by omega)] at hij
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega)
        (by omega)).1 (Subtype.ext hij), hclen ▸ hk3⟩, hclen,
    fun y ↦ ⟨fun hy ↦ ?_, fun ⟨i, hi, hy⟩ ↦ hy ▸ hc_get i hi.le ▸ Walk.getVert_mem_support c i⟩⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hy; rw [hclen] at hi
  exact (eq_or_lt_of_le hi).elim
    (fun h ↦ ⟨0, hk_pos, by rw [h, hc_get k le_rfl, hkx, Function.iterate_zero_apply]⟩)
    (fun h ↦ ⟨i, h, hc_get i h.le⟩)

/-- Every cycle walk `c` in `underlyingGraph P` induces a composite cycle permutation on
`c.support.toFinset` of cardinality `c.length` advancing each vertex along `c`. -/
theorem exists_compositeCycle_of_isCycle [DecidableEq ι] {P : Matrix ι ι SignType}
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle) :
    ∃ σ : Equiv.Perm c.support.toFinset,
      IsCompositeCycle P c.support.toFinset σ ∧ c.support.toFinset.card = c.length ∧
      ∀ (i : ℕ), i < c.length →
        (σ ⟨c.getVert i, List.mem_toFinset.2 (c.getVert_mem_support i)⟩).1 = c.getVert (i + 1) := by
  have hk_pos : 0 < c.length := lt_of_lt_of_le (by decide) hc.three_le_length
  have : NeZero c.length := ⟨hk_pos.ne'⟩
  let e : Fin c.length ≃ c.support.toFinset := Equiv.ofBijective
    (fun i ↦ ⟨c.getVert i.1, List.mem_toFinset.2 (c.getVert_mem_support i.1)⟩)
    ⟨fun i j hij ↦ Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) (congrArg Subtype.val hij)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 (List.mem_toFinset.1 hy)
      exact (eq_or_lt_of_le hj).elim (fun h ↦ ⟨⟨0, hk_pos⟩, Subtype.ext (by simp [h])⟩)
        (fun h ↦ ⟨⟨j, h⟩, rfl⟩)⟩
  let σ := e.permCongr (Equiv.addRight (1 : Fin c.length))
  have hstep : ∀ (i : ℕ) (hi : i < c.length),
      (σ ⟨c.getVert i, List.mem_toFinset.2 (c.getVert_mem_support i)⟩).1 = c.getVert (i + 1) := by
    intro i hi; change (σ (e ⟨i, hi⟩)).1 = c.getVert (i + 1)
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
    change c.getVert ((⟨i, hi⟩ + (1 : Fin c.length)).1) = c.getVert (i + 1)
    rw [show ((⟨i, hi⟩ : Fin c.length) + 1).1 = (i + 1) % c.length by
      simp [Fin.val_add, Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 3) hc.three_le_length)]]
    exact (eq_or_lt_of_le (Nat.add_one_le_iff.2 hi)).elim
      (fun h ↦ by rw [h, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length])
      (fun h ↦ by rw [Nat.mod_eq_of_lt h])
  refine ⟨σ, isCompositeCycle_iff.2 fun x ↦ ?_, by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _), hstep⟩
  obtain ⟨i, rfl⟩ := e.surjective x; change P (c.getVert i.1) (σ ⟨c.getVert i.1, _⟩).1 ≠ 0
  rw [hstep i.1 i.isLt]; exact ((underlyingGraph_adj_iff P _ _).1 (c.adj_getVert_succ i.isLt)).2.1

/-- Union of two permutations supported on disjoint finite sets. -/
lemma exists_perm_union [DecidableEq ι] {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂) :
    ∃ σ : Equiv.Perm (S₁ ∪ S₂ : Finset ι),
      (∀ x : S₁, (σ ⟨x.1, mem_union_left S₂ x.2⟩).1 = (σ₁ x).1) ∧
      (∀ x : S₂, (σ ⟨x.1, mem_union_right S₁ x.2⟩).1 = (σ₂ x).1) := by
  let e : S₁ ⊕ S₂ ≃ (S₁ ∪ S₂ : Finset ι) :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, mem_union_left S₂ x.2⟩)
        (fun x ↦ ⟨x.1, mem_union_right S₁ x.2⟩)
      invFun := fun x ↦ if hx : x.1 ∈ S₁ then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, (mem_union.1 x.2).resolve_left hx⟩
      left_inv := by rintro (x | x) <;> simp [x.2, disjoint_right.1 hdisj]
      right_inv := fun x ↦ by by_cases hx : x.1 ∈ S₁ <;> simp [hx] }
  refine ⟨e.permCongr (Equiv.Perm.sumCongr σ₁ σ₂), fun x ↦ ?_, fun x ↦ ?_⟩
  · have h : (⟨x.1, mem_union_left S₂ x.2⟩ : (S₁ ∪ S₂ : Finset ι)) = e (Sum.inl x) := rfl
    rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
  · have h : (⟨x.1, mem_union_right S₁ x.2⟩ : (S₁ ∪ S₂ : Finset ι)) = e (Sum.inr x) := rfl
    rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

/-- Disjoint union of permutations over a pairwise disjoint family of finite vertex sets. -/
lemma exists_perm_biUnion {α : Type*} [DecidableEq ι] (I : Finset α) (S : α → Finset ι)
    (hdisj : Set.PairwiseDisjoint (I : Set α) S) (σ : ∀ a ∈ I, Equiv.Perm (S a)) :
    ∃ τ : Equiv.Perm (I.biUnion S), ∀ a (ha : a ∈ I) (x : S a),
      (τ ⟨x.1, mem_biUnion.2 ⟨a, ha, x.2⟩⟩).1 = (σ a ha x).1 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, fun a ha ↦ absurd ha (notMem_empty a)⟩
  | @insert a I haI ih =>
    obtain ⟨τ', hτ'⟩ := ih (hdisj.subset fun _ hx ↦ mem_insert_of_mem hx)
      (fun b hb ↦ σ b (mem_insert_of_mem hb))
    obtain ⟨τ, hτL, hτR⟩ := exists_perm_union ((disjoint_biUnion_right (S a) I S).2 fun b hb ↦
      hdisj (mem_insert_self a I) (mem_insert_of_mem hb) (fun h ↦ haI (h ▸ hb)))
      (σ a (mem_insert_self a I)) τ'
    have heq : (insert a I).biUnion S = S a ∪ I.biUnion S := biUnion_insert
    let eEq : ((insert a I).biUnion S : Finset ι) ≃ (S a ∪ I.biUnion S : Finset ι) :=
      ⟨fun x ↦ ⟨x.1, heq ▸ x.2⟩, fun x ↦ ⟨x.1, heq.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ⟨eEq.symm.permCongr τ, fun b hb x ↦ (mem_insert.1 hb).elim
      (fun h ↦ by subst h; exact hτL x)
      fun hbI ↦ (hτR ⟨x.1, mem_biUnion.2 ⟨b, hbI, x.2⟩⟩).trans (hτ' b hbI x)⟩

private lemma exists_twoCycle_of_adj [DecidableEq ι] {P : Matrix ι ι SignType}
    {u v : ι} (hadj : (underlyingGraph P).Adj u v) :
    ∃ σ : Equiv.Perm ({u, v} : Finset ι), IsTwoCycleComposite P {u, v} σ ∧
      (σ ⟨u, mem_insert_self u {v}⟩).1 = v ∧
      (σ ⟨v, mem_insert_of_mem (mem_singleton_self v)⟩).1 = u := by
  have h := (underlyingGraph_adj_iff P u v).1 hadj
  let xu : ({u, v} : Finset ι) := ⟨u, mem_insert_self u {v}⟩
  let xv : ({u, v} : Finset ι) := ⟨v, mem_insert_of_mem (mem_singleton_self v)⟩
  have huv : xu ≠ xv := fun e ↦ h.1 (congrArg Subtype.val e)
  refine ⟨Equiv.swap xu xv, isTwoCycleComposite_iff.2 ⟨isCompositeCycle_iff.2 fun x ↦ ?_,
    fun x ↦ ⟨Equiv.swap_apply_self _ _ _, ?_⟩⟩,
    congrArg Subtype.val (Equiv.swap_apply_left xu xv),
    congrArg Subtype.val (Equiv.swap_apply_right xu xv)⟩ <;>
  · rcases mem_insert.1 x.2 with hx | hx
    · obtain rfl : x = xu := Subtype.ext hx
      first | simpa [xu, xv] using h.2.1 | simpa using huv.symm
    · obtain rfl : x = xv := Subtype.ext (mem_singleton.1 hx)
      first | simpa [xu, xv] using h.2.2 | simpa using huv

/-- A pairwise vertex-disjoint family of undirected edges yields a `2`-cycle composite cycle
in `D(P)` preserving each edge's sign. -/
lemma exists_matching_of_disjoint_edges {α : Type*} [DecidableEq ι]
    {P : Matrix ι ι SignType} (I : Finset α) (u v : α → ι)
    (hadj : ∀ a ∈ I, (underlyingGraph P).Adj (u a) (v a))
    (hdisj : Set.PairwiseDisjoint (I : Set α) (fun a ↦ ({u a, v a} : Finset ι))) :
    ∃ σ : Equiv.Perm (I.biUnion fun a ↦ ({u a, v a} : Finset ι)),
      IsTwoCycleComposite P (I.biUnion fun a ↦ ({u a, v a} : Finset ι)) σ ∧
      (I.biUnion fun a ↦ ({u a, v a} : Finset ι)).card = 2 * I.card ∧
      (∀ (a : α) (ha : a ∈ I) (x : ({u a, v a} : Finset ι)),
        edgeSign P x.1 (σ ⟨x.1, mem_biUnion.2 ⟨a, ha, x.2⟩⟩).1 = edgeSign P (u a) (v a)) := by
  choose σf hσf_tc hσf_u hσf_v using fun a (ha : a ∈ I) ↦ exists_twoCycle_of_adj (hadj a ha)
  obtain ⟨τ, hτ⟩ := exists_perm_biUnion I (fun a ↦ {u a, v a}) hdisj σf
  refine ⟨τ, isTwoCycleComposite_iff.2 ⟨isCompositeCycle_iff.2 fun x ↦ ?_, fun x ↦ ?_⟩,
    by rw [card_biUnion hdisj, sum_congr rfl fun a ha ↦ card_pair (hadj a ha).ne,
      sum_const, smul_eq_mul, mul_comm], fun a ha x ↦ ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 x.2
    change P x.1 (τ ⟨x.1, _⟩).1 ≠ 0; rw [hτ a ha ⟨x.1, hxa⟩]
    exact isCompositeCycle_iff.1 (isTwoCycleComposite_iff.1 (hσf_tc a ha)).1 ⟨x.1, hxa⟩
  · obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 x.2
    have hv1 := hτ a ha ⟨x.1, hxa⟩
    have hinv := (isTwoCycleComposite_iff.1 (hσf_tc a ha)).2 ⟨x.1, hxa⟩
    refine ⟨Subtype.ext ((hτ a ha ⟨(τ x).1, hv1 ▸ (σf a ha ⟨x.1, hxa⟩).2⟩).trans ?_), fun hne ↦
      hinv.2 (Subtype.ext (hv1.symm.trans (congrArg Subtype.val hne)))⟩
    rw [show (⟨(τ x).1, hv1 ▸ (σf a ha ⟨x.1, hxa⟩).2⟩ : ({u a, v a} : Finset ι)) =
      σf a ha ⟨x.1, hxa⟩ from Subtype.ext hv1, hinv.1]
  · rw [hτ a ha x]; exact (mem_insert.1 x.2).elim
      (fun hx ↦ by rw [show x = ⟨u a, mem_insert_self _ _⟩ from Subtype.ext hx, hσf_u a ha])
      fun hx ↦ by rw [show x = ⟨v a, mem_insert_of_mem (mem_singleton_self _)⟩ from
        Subtype.ext (mem_singleton.1 hx), hσf_v a ha, edgeSign_comm]

private lemma exists_twoCycleComposites_of_opp_adj_edges {α : Type*} [DecidableEq ι]
    {P : Matrix ι ι SignType} (Γ : Finset α) (u v : α → ι)
    (hadj : ∀ a ∈ Γ, (underlyingGraph P).Adj (u a) (v a))
    (hopp : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → ¬ Disjoint ({u a, v a} : Finset ι) {u b, v b} →
      edgeSign P (u a) (v a) ≠ edgeSign P (u b) (v b)) :
    ∃ (S₁ S₂ : Finset ι) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂),
      S₁ ⊆ (Γ.biUnion fun a ↦ {u a, v a}) ∧ S₂ ⊆ (Γ.biUnion fun a ↦ {u a, v a}) ∧
      AllTwoCyclesNegEdge P S₁ σ₁ ∧ AllTwoCyclesPosEdge P S₂ σ₂ ∧
      S₁.card + S₂.card = 2 * Γ.card := by
  classical
  let Γs : SignType → Finset α := fun sg ↦ Γ.filter fun a ↦ edgeSign P (u a) (v a) = sg
  have hsplit : (Γs (-1)).card + (Γs 1).card = Γ.card := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun a h1 h2 ↦
      absurd ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2) (by decide))]
    congr 1; ext a; simp only [Γs, mem_union, mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦
      (edgeSign_eq_one_or_neg_one_of_adj (hadj a h)).elim (Or.inr ⟨h, ·⟩) (Or.inl ⟨h, ·⟩)⟩
  have hdisj : ∀ sg, Set.PairwiseDisjoint (Γs sg : Set α) (fun a ↦ ({u a, v a} : Finset ι)) :=
    fun sg a ha b hb hne ↦ by_contra fun hnd ↦ hopp a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
      hne hnd ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  obtain ⟨σ₁, htc₁, hc₁, hs₁⟩ := exists_matching_of_disjoint_edges (Γs (-1)) u v
    (fun a ha ↦ hadj a (mem_filter.1 ha).1) (hdisj (-1))
  obtain ⟨σ₂, htc₂, hc₂, hs₂⟩ := exists_matching_of_disjoint_edges (Γs 1) u v
    (fun a ha ↦ hadj a (mem_filter.1 ha).1) (hdisj 1)
  refine ⟨_, _, σ₁, σ₂, biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _),
    biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _),
    allTwoCyclesNegEdge_iff.2 ⟨htc₁, fun x ↦ by
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 x.2
      simpa [(mem_filter.1 ha).2] using hs₁ a ha ⟨x.1, hxa⟩⟩,
    allTwoCyclesPosEdge_iff.2 ⟨htc₂, fun x ↦ by
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 x.2
      simpa [(mem_filter.1 ha).2] using hs₂ a ha ⟨x.1, hxa⟩⟩,
    by rw [hc₁, hc₂, ← mul_add, hsplit]⟩

/-- Every `2`-cycle composite cycle covers an even number of vertices. -/
theorem IsTwoCycleComposite.even_card {P : Matrix ι ι SignType} {S : Finset ι}
    {σ : Equiv.Perm S} (h : IsTwoCycleComposite P S σ) : Even S.card := by
  classical
  have hinv := (isTwoCycleComposite_iff.1 h).2
  let pairs : Finset (Finset ι) := S.attach.image fun x ↦ ({x.1, (σ x).1} : Finset ι)
  have hcover : pairs.biUnion id = S := by
    ext z; simp only [pairs, mem_biUnion, mem_image, mem_attach, true_and, id_eq]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hz⟩ ↦ (mem_insert.1 hz).elim (· ▸ x.2)
      (fun h ↦ mem_singleton.1 h ▸ (σ x).2),
      fun hz ↦ ⟨{z, (σ ⟨z, hz⟩).1}, ⟨⟨z, hz⟩, rfl⟩, mem_insert_self _ _⟩⟩
  have hdisj : Set.PairwiseDisjoint (pairs : Set (Finset ι)) id := fun A hA B hB hne ↦ by
    obtain ⟨x, _, rfl⟩ := mem_image.1 hA; obtain ⟨y, _, rfl⟩ := mem_image.1 hB
    refine disjoint_left.2 fun z hzx hzy ↦ hne ?_
    rcases mem_insert.1 hzx with rfl | hx <;> rcases mem_insert.1 hzy with hxy | hy
    · rw [show x = y from Subtype.ext hxy]
    · rw [show x = σ y from Subtype.ext (mem_singleton.1 hy), (hinv y).1, pair_comm]
    · rw [show y = σ x from Subtype.ext (hxy.symm.trans (mem_singleton.1 hx)),
        (hinv x).1, pair_comm]
    · rw [σ.injective (Subtype.ext ((mem_singleton.1 hx).symm.trans (mem_singleton.1 hy)))]
  refine ⟨pairs.card, ?_⟩
  have hcard : S.card = 2 * pairs.card := by
    rw [← hcover, card_biUnion hdisj]; simp only [id_eq]
    rw [sum_congr rfl (g := fun _ ↦ 2) fun A hA ↦ by
      obtain ⟨x, _, rfl⟩ := mem_image.1 hA
      exact card_pair fun hEq ↦ (hinv x).2 (Subtype.ext hEq.symm), sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every composite cycle in a combinatorially symmetric, zero-diagonal sign pattern whose
underlying undirected graph is acyclic consists solely of `2`-cycles. -/
theorem isTwoCycleComposite_of_acyclic {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    (hacyc : (underlyingGraph P).IsAcyclic) {S : Finset ι} {σ : Equiv.Perm S}
    (hσ : IsCompositeCycle P S σ) : IsTwoCycleComposite P S σ := by
  refine isTwoCycleComposite_iff.2 ⟨hσ, fun x ↦ ⟨by_contra fun hne ↦ ?_, fun h ↦
    (adj_of_isCompositeCycle hcs hzd hσ x).ne (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨c, hc, -, -⟩ := exists_cycle_of_ne_involution hcs hzd hσ hne; exact hacyc c hc

/-- Every zero-diagonal tree sign pattern has only even cycles. -/
theorem IsTreePattern.hasOnlyEvenCycles {P : Matrix ι ι SignType}
    (ht : IsTreePattern P) (hzd : HasZeroDiag P) : HasOnlyEvenCycles P :=
  let ⟨hcs, htree⟩ := isTreePattern_iff.1 ht
  hasOnlyEvenCycles_iff.2 fun _ _ hσ ↦
    (isTwoCycleComposite_of_acyclic hcs hzd htree.isAcyclic hσ).even_card

/-- The underlying undirected graph of an `n × n` irreducible tridiagonal sign pattern is
`SimpleGraph.pathGraph n`. -/
theorem IsIrreducibleTridiagonal.underlyingGraph_eq_pathGraph {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType} (hP : IsIrreducibleTridiagonal P) :
    underlyingGraph P = pathGraph n := by
  ext i j; rw [underlyingGraph_adj_iff, pathGraph_adj]
  obtain ⟨htri, hband⟩ := isIrreducibleTridiagonal_iff.1 hP
  refine ⟨fun ⟨_, h1, _⟩ ↦ by_contra fun hfar ↦ h1 (htri i j (by omega)), ?_⟩
  rintro (h | h)
  · have hp := hband i (h ▸ j.isLt)
    rw [show (⟨(i : ℕ) + 1, h ▸ j.isLt⟩ : Fin n) = j from Fin.ext h] at hp
    exact ⟨fun _ ↦ by omega, hp.1, hp.2⟩
  · have hp := hband j (h ▸ i.isLt)
    rw [show (⟨(j : ℕ) + 1, h ▸ i.isLt⟩ : Fin n) = i from Fin.ext h] at hp
    exact ⟨fun _ ↦ by omega, hp.2, hp.1⟩

/-- Every nonempty irreducible tridiagonal sign pattern is a tree sign pattern. -/
theorem IsIrreducibleTridiagonal.isTreePattern {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) SignType} (hP : IsIrreducibleTridiagonal P) : IsTreePattern P :=
  isTreePattern_iff.2 ⟨hP.isCombinatoriallySymmetric,
    hP.underlyingGraph_eq_pathGraph ▸ isTree_pathGraph.2 hn.ne'⟩

/-- The maximum composite cycle length of an `n × n` zero-diagonal irreducible tridiagonal sign
pattern is `n` when `n` is even and `n - 1` when `n` is odd. -/
theorem maxCompositeCycleLen_tridiag {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P) :
    maxCompositeCycleLen P = if Even n then n else n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Nat.eq_zero_of_le_zero (maxCompositeCycleLen_le_iff.2 fun S _ _ ↦
      le_of_eq (eq_empty_of_isEmpty S ▸ rfl))).trans (by simp)
  · refine le_antisymm (maxCompositeCycleLen_le_iff.2 fun S σ hσ ↦ ?_) ?_
    · have hev := hasOnlyEvenCycles_iff.1 ((hP.isTreePattern hn).hasOnlyEvenCycles hzd) S σ hσ
      have hle : S.card ≤ n := by simpa using card_le_univ S
      split_ifs with hn_ev
      · exact hle
      · exact Nat.le_sub_one_of_lt (lt_of_le_of_ne hle fun hEq ↦ hn_ev (hEq ▸ hev))
    · obtain ⟨σ, htc, hcard, -⟩ := exists_matching_of_disjoint_edges
        (univ : Finset (Fin (n / 2))) (fun j ↦ (⟨2 * j.1, by omega⟩ : Fin n))
        (fun j ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin n))
        (fun _ _ ↦ by rw [hP.underlyingGraph_eq_pathGraph, pathGraph_adj]; exact Or.inl rfl)
        (fun j₁ _ j₂ _ hne ↦ disjoint_left.2 fun x hx₁ hx₂ ↦ by
          simp only [mem_insert, mem_singleton] at hx₁ hx₂
          exact hne (Fin.ext (by
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
              have hv := congrArg Fin.val h <;> dsimp at hv <;> omega)))
      have hle := card_le_maxCompositeCycleLen (isTwoCycleComposite_iff.1 htc).1
      rw [hcard, card_univ, Fintype.card_fin] at hle
      split_ifs with hev
      · obtain ⟨r, rfl⟩ := hev; omega
      · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.1 hev; omega

end ForestsAndTrees

/-! ### 2. Tridiagonal Maximal Signed Paths Matching Lemma -/

section TridiagMatching

private lemma two_mul_card_filter_even_range (L : ℕ) :
    2 * ((range L).filter Even).card = L + if Odd L then 1 else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [range_add_one, filter_insert]
    by_cases hL : Even L
    · simp only [hL, hL.add_one, ↓reduceIte]
      simp only [Nat.not_odd_iff_even.2 hL, ↓reduceIte] at ih
      rw [card_insert_of_notMem (by simp)]; omega
    · have h1 := Nat.not_even_iff_odd.1 hL
      simp only [hL, Nat.not_odd_iff_even.2 h1.add_one, ↓reduceIte]
      simp only [h1, ↓reduceIte] at ih; omega

private lemma two_mul_card_fin_even_interval {m : ℕ} (a L : ℕ) (h : a + L ≤ m) :
    2 * (univ.filter fun k : Fin m ↦ a ≤ k.1 ∧ k.1 < a + L ∧ Even (k.1 - a)).card =
      L + if Odd L then 1 else 0 := by
  rw [card_bij (t := (range L).filter Even) (fun k _ ↦ k.1 - a)
    (fun k hk ↦ by
      obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hk).2; exact mem_filter.2 ⟨mem_range.2 (by omega), h3⟩)
    (fun _ h1 _ h2 he ↦ Fin.ext (by
      have := (mem_filter.1 h1).2.1; have := (mem_filter.1 h2).2.1; omega))
    (fun t ht ↦ by
      obtain ⟨hr, he⟩ := mem_filter.1 ht; have := mem_range.1 hr
      exact ⟨⟨a + t, by omega⟩, mem_filter.2 ⟨mem_univ _, by dsimp; omega,
        by dsimp; omega, by simpa using he⟩, by dsimp; omega⟩), two_mul_card_filter_even_range]

private lemma exists_tridiagMaxSignedPath_mem {n : ℕ} (P : Matrix (Fin n) (Fin n) SignType)
    (k : Fin (n - 1)) :
    ∃ (a b : Fin (n - 1)), IsTridiagMaxSignedPath P a.1 b.1 ∧ a.1 ≤ k.1 ∧ k.1 ≤ b.1 := by
  classical
  let s := tridiagEdgeSign P k
  let Lset : Finset (Fin (n - 1)) := univ.filter fun a ↦
    a.1 ≤ k.1 ∧ ∀ (j : ℕ) (hj : j < n - 1), a.1 ≤ j → j ≤ k.1 → tridiagEdgeSign P ⟨j, hj⟩ = s
  let Rset : Finset (Fin (n - 1)) := univ.filter fun b ↦
    k.1 ≤ b.1 ∧ ∀ (j : ℕ) (hj : j < n - 1), k.1 ≤ j → j ≤ b.1 → tridiagEdgeSign P ⟨j, hj⟩ = s
  have hkL : k ∈ Lset := mem_filter.2 ⟨mem_univ k, le_rfl, fun j hj h1 h2 ↦
    congrArg (tridiagEdgeSign P) (Fin.ext (by dsimp; omega))⟩
  have hkR : k ∈ Rset := mem_filter.2 ⟨mem_univ k, le_rfl, fun j hj h1 h2 ↦
    congrArg (tridiagEdgeSign P) (Fin.ext (by dsimp; omega))⟩
  let a := Lset.min' ⟨k, hkL⟩; let b := Rset.max' ⟨k, hkR⟩
  obtain ⟨ha_le, ha_c⟩ := (mem_filter.1 (min'_mem Lset ⟨k, hkL⟩)).2
  obtain ⟨hb_ge, hb_c⟩ := (mem_filter.1 (max'_mem Rset ⟨k, hkR⟩)).2
  have hbs : tridiagEdgeSign P b = s := hb_c b.1 b.isLt hb_ge le_rfl
  refine ⟨a, b, isTridiagMaxSignedPath_iff.2 ⟨le_trans ha_le hb_ge, b.isLt,
    fun j hj h1 h2 ↦ hbs.symm ▸ if hjk : j ≤ k.1 then ha_c j hj h1 hjk else hb_c j hj (by omega) h2,
    fun ha0 heq ↦ ?_, fun hb' heq ↦ ?_⟩, ha_le, hb_ge⟩
  · have : a.1 ≤ a.1 - 1 := min'_le Lset ⟨a.1 - 1, by omega⟩ (mem_filter.2 ⟨mem_univ _, by
      dsimp; omega, fun j hj h1 h2 ↦ by
      dsimp at h1; exact if hja : j = a.1 - 1 then
        (congrArg (tridiagEdgeSign P) (Fin.ext hja)).trans (heq.trans hbs)
      else ha_c j hj (by omega) h2⟩); omega
  · have : b.1 + 1 ≤ b.1 := le_max' Rset ⟨b.1 + 1, hb'⟩ (mem_filter.2 ⟨mem_univ _, by
      dsimp; omega, fun j hj h1 h2 ↦ by
      dsimp at h2; exact if hjb : j = b.1 + 1 then
        (congrArg (tridiagEdgeSign P) (Fin.ext hjb)).trans (heq.trans hbs)
      else hb_c j hj h1 (by omega)⟩); omega

private lemma tridiagMaxSignedPath_unique_of_mem {n : ℕ} {P : Matrix (Fin n) (Fin n) SignType}
    {a₁ b₁ a₂ b₂ : Fin (n - 1)} (h₁ : IsTridiagMaxSignedPath P a₁.1 b₁.1)
    (h₂ : IsTridiagMaxSignedPath P a₂.1 b₂.1) {k : Fin (n - 1)}
    (hk₁ : a₁.1 ≤ k.1 ∧ k.1 ≤ b₁.1) (hk₂ : a₂.1 ≤ k.1 ∧ k.1 ≤ b₂.1) : (a₁, b₁) = (a₂, b₂) := by
  obtain ⟨_, _, hc₁, hl₁, hr₁⟩ := isTridiagMaxSignedPath_iff.1 h₁
  obtain ⟨_, _, hc₂, hl₂, hr₂⟩ := isTridiagMaxSignedPath_iff.1 h₂
  have hs := (hc₁ k.1 k.isLt hk₁.1 hk₁.2).symm.trans (hc₂ k.1 k.isLt hk₂.1 hk₂.2)
  have ha : a₁.1 = a₂.1 := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun _ ↦ hl₂ (by omega) ((hc₁ (a₂.1 - 1) (by omega) (by omega) (by omega)).trans hs))
    (fun _ ↦ hl₁ (by omega) ((hc₂ (a₁.1 - 1) (by omega) (by omega) (by omega)).trans hs.symm))
  have hb : b₁.1 = b₂.1 := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun _ ↦ hr₁ (by omega) ((hc₂ (b₁.1 + 1) (by omega) (by omega) (by omega)).trans hs.symm))
    (fun _ ↦ hr₂ (by omega) ((hc₁ (b₂.1 + 1) (by omega) (by omega) (by omega)).trans hs))
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

/-- If a zero-diagonal irreducible tridiagonal sign pattern `P` has at least two maximal signed
paths of odd length, then `maxCompositeCycleLen P ≥ 2` and `D(P)` contains two `2`-cycle
composite cycles — one using only negative edges and one using only positive edges — whose total
length is at least `maxCompositeCycleLen P + 2`. -/
theorem exists_tridiag_twoCycleComposites_of_two_oddMaxPaths {n : ℕ}
    {P : Matrix (Fin n) (Fin n) SignType}
    (hP : IsIrreducibleTridiagonal P) (hzd : HasZeroDiag P)
    (h2 : 2 ≤ tridiagOddMaxPathCount P) :
    2 ≤ maxCompositeCycleLen P ∧
      ∃ (S₁ S₂ : Finset (Fin n)) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂),
        AllTwoCyclesNegEdge P S₁ σ₁ ∧ AllTwoCyclesPosEdge P S₂ σ₂ ∧
        maxCompositeCycleLen P + 2 ≤ S₁.card + S₂.card := by
  classical
  let m := n - 1
  let runs : Finset (Fin m × Fin m) := univ.filter fun p ↦ IsTridiagMaxSignedPath P p.1.1 p.2.1
  let oddRuns := runs.filter fun p ↦ Odd (p.2.1 - p.1.1 + 1)
  have hodd_card : oddRuns.card = tridiagOddMaxPathCount P := by
    rw [tridiagOddMaxPathCount_def]; congr 1; ext p; simp [oddRuns, runs]
  let I : Fin m × Fin m → Finset (Fin m) := fun p ↦ univ.filter fun k ↦ p.1.1 ≤ k.1 ∧ k.1 ≤ p.2.1
  let sel : Fin m × Fin m → Finset (Fin m) := fun p ↦ (I p).filter fun k ↦ Even (k.1 - p.1.1)
  have hI_disj : Set.PairwiseDisjoint (runs : Set (Fin m × Fin m)) I :=
    fun p₁ hp₁ p₂ hp₂ hne ↦ disjoint_left.2 fun k hk₁ hk₂ ↦
      hne (tridiagMaxSignedPath_unique_of_mem (mem_filter.1 hp₁).2 (mem_filter.1 hp₂).2
        (mem_filter.1 hk₁).2 (mem_filter.1 hk₂).2)
  have hI_cover : runs.biUnion I = univ := by
    ext k; simp only [mem_biUnion, mem_univ, iff_true]
    obtain ⟨a, b, hab, hak, hkb⟩ := exists_tridiagMaxSignedPath_mem P k
    exact ⟨(a, b), mem_filter.2 ⟨mem_univ _, hab⟩, mem_filter.2 ⟨mem_univ k, hak, hkb⟩⟩
  have hI_card : ∀ p ∈ runs, (I p).card = p.2.1 - p.1.1 + 1 := fun p hp ↦ by
    have hab := (isTridiagMaxSignedPath_iff.1 (mem_filter.1 hp).2).1
    refine (card_bij (fun (k : Fin m) _ ↦ k.1 - p.1.1)
      (fun k hk ↦ mem_range.2 (by have := (mem_filter.1 hk).2; omega))
      (fun _ hk₁ _ hk₂ h ↦ Fin.ext (by
        have := (mem_filter.1 hk₁).2; have := (mem_filter.1 hk₂).2; omega))
      (fun t ht ↦ ⟨⟨p.1.1 + t, by have := mem_range.1 ht; omega⟩, mem_filter.2
        ⟨mem_univ _, by dsimp; omega, by have := mem_range.1 ht; dsimp; omega⟩,
        by dsimp; omega⟩)).trans (card_range _)
  have hsel_card : ∀ p ∈ runs,
      2 * (sel p).card = (p.2.1 - p.1.1 + 1) + if Odd (p.2.1 - p.1.1 + 1) then 1 else 0 := by
    intro p hp; have hab := (isTridiagMaxSignedPath_iff.1 (mem_filter.1 hp).2).1
    have hsel_eq : sel p = univ.filter fun k : Fin m ↦
        p.1.1 ≤ k.1 ∧ k.1 < p.1.1 + (p.2.1 - p.1.1 + 1) ∧ Even (k.1 - p.1.1) := by
      ext k; simp only [sel, I, mem_filter, mem_univ, true_and]; exact
        ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩⟩
    rw [hsel_eq]; exact two_mul_card_fin_even_interval p.1.1 (p.2.1 - p.1.1 + 1) (by omega)
  have hsum_len : ∑ p ∈ runs, (p.2.1 - p.1.1 + 1) = m := by
    have h1 := card_biUnion hI_disj; rw [hI_cover, card_univ, Fintype.card_fin] at h1
    rw [← sum_congr rfl hI_card, ← h1]
  have hm2 : 2 ≤ m := by
    have h2' : 2 ≤ runs.card := le_trans (hodd_card ▸ h2) (card_mono (filter_subset _ _))
    have hge : ∑ _p ∈ runs, 1 ≤ ∑ p ∈ runs, (p.2.1 - p.1.1 + 1) := sum_le_sum fun _ _ ↦ by omega
    rw [sum_const, smul_eq_mul, mul_one, hsum_len] at hge; omega
  let Γ := runs.biUnion sel
  have hΓ_card : 2 * Γ.card = m + tridiagOddMaxPathCount P := by
    rw [card_biUnion fun p₁ hp₁ p₂ hp₂ hne ↦ (hI_disj hp₁ hp₂ hne).mono (filter_subset _ _)
      (filter_subset _ _), mul_sum, sum_congr rfl hsel_card, sum_add_distrib, hsum_len, ← hodd_card]
    congr 1; simp [oddRuns, sum_boole]
  have hadj_opp : ∀ k₁ ∈ Γ, ∀ k₂ ∈ Γ, k₁.1 + 1 = k₂.1 →
      tridiagEdgeSign P k₁ ≠ tridiagEdgeSign P k₂ := by
    intro k₁ hk₁ k₂ hk₂ hsucc
    obtain ⟨p₁, hp₁, hks₁⟩ := mem_biUnion.1 hk₁; obtain ⟨p₂, hp₂, hks₂⟩ := mem_biUnion.1 hk₂
    obtain ⟨hkI₁, hev₁⟩ := mem_filter.1 hks₁; obtain ⟨hkI₂, hev₂⟩ := mem_filter.1 hks₂
    have hI₁ := (mem_filter.1 hkI₁).2
    by_cases hp : p₁ = p₂
    · subst hp; obtain ⟨r, hr⟩ := hev₁; obtain ⟨s, hs⟩ := hev₂; omega
    · have hk₁_eq : k₁.1 = p₁.2.1 := by_contra fun _ ↦ disjoint_left.1 (hI_disj hp₁ hp₂ hp)
        (mem_filter.2 ⟨mem_univ k₂, by omega, by omega⟩) hkI₂
      obtain ⟨_, _, hc₁, _, hr₁⟩ := isTridiagMaxSignedPath_iff.1 (mem_filter.1 hp₁).2
      have hk₂_lt : p₁.2.1 + 1 < n - 1 := by omega
      rw [hc₁ k₁.1 k₁.isLt hI₁.1 hI₁.2,
        show k₂ = ⟨p₁.2.1 + 1, hk₂_lt⟩ from Fin.ext (by dsimp; omega)]
      exact (hr₁ hk₂_lt).symm
  obtain ⟨S₁, S₂, σ₁, σ₂, -, -, hneg, hpos, hcards⟩ := exists_twoCycleComposites_of_opp_adj_edges Γ
    (fun k ↦ (⟨k.1, by omega⟩ : Fin n)) (fun k ↦ (⟨k.1 + 1, by omega⟩ : Fin n))
    (fun _ _ ↦ by rw [hP.underlyingGraph_eq_pathGraph, pathGraph_adj]; exact Or.inl rfl)
    (fun k₁ hk₁ k₂ hk₂ hne hnd ↦ by
      obtain ⟨x, hx₁, hx₂⟩ := not_disjoint_iff.1 hnd
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      rw [← tridiagEdgeSign_def, ← tridiagEdgeSign_def]
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> have hv := congrArg Fin.val h
      · exact absurd (Fin.ext (by dsimp at hv; omega)) hne
      · exact (hadj_opp k₂ hk₂ k₁ hk₁ (by dsimp at hv; omega)).symm
      · exact hadj_opp k₁ hk₁ k₂ hk₂ (by dsimp at hv; omega)
      · exact absurd (Fin.ext (by dsimp at hv; omega)) hne)
  have hmax := maxCompositeCycleLen_tridiag hP hzd
  refine ⟨by rw [hmax]; split_ifs <;> omega, S₁, S₂, σ₁, σ₂, hneg, hpos, ?_⟩
  rw [hcards, hΓ_card, hmax]; split_ifs with hev
  · obtain ⟨r, rfl⟩ := hev; omega
  · omega

end TridiagMatching

/-! ### 3. Cyclic Odd Maximal Signed Path Matching Lemma -/

section CycleMatching

variable {ι : Type*}

/-- On an even cycle `c` in `underlyingGraph P` containing a maximal signed path of odd length,
there exist two `2`-cycle composite cycles supported in `c.support.toFinset` — one using only
negative edges and one using only positive edges — whose combined length is `c.length + 2`. -/
theorem exists_cycle_twoCycleComposites_of_oddMaxPath [DecidableEq ι]
    {P : Matrix ι ι SignType} {u : ι} {c : (underlyingGraph P).Walk u u}
    (hc : c.IsCycle) (heven : Even c.length) (hodd : CycleHasOddMaxSignedPath P c) :
    ∃ (S₁ S₂ : Finset ι) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂),
      S₁ ⊆ c.support.toFinset ∧ S₂ ⊆ c.support.toFinset ∧
      AllTwoCyclesNegEdge P S₁ σ₁ ∧ AllTwoCyclesPosEdge P S₂ σ₂ ∧
      S₁.card + S₂.card = c.length + 2 := by
  classical
  obtain ⟨hc_pos, i₀, L, s, hL1, hLk, hLodd, hrun, hprev, hnext⟩ :=
    cycleHasOddMaxSignedPath_iff.1 hodd
  let k := c.length; let v : ℕ → ι := fun t ↦ c.getVert ((i₀ + t) % k)
  have hv_next : ∀ t, c.getVert ((i₀ + t) % k + 1) = v (t + 1) := fun t ↦ by
    simp only [v, show (i₀ + (t + 1)) % k = ((i₀ + t) % k + 1) % k by
      rw [← add_assoc, Nat.add_mod, Nat.add_mod ((i₀ + t) % k) 1 k, Nat.mod_mod]]
    exact (eq_or_lt_of_le (Nat.add_one_le_iff.2 (Nat.mod_lt (i₀ + t) hc_pos))).elim
      (fun h ↦ by rw [h, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero])
      (fun h ↦ by rw [Nat.mod_eq_of_lt h])
  have hv_sign : ∀ t, edgeSign P (v t) (v (t + 1)) = cycleEdgeSignAt P c hc_pos (i₀ + t) := by
    intro t; rw [cycleEdgeSignAt_def]
    have hlt : (i₀ + t) % k < c.darts.length := by rw [Walk.length_darts]; exact Nat.mod_lt _ hc_pos
    change edgeSign P (v t) (v (t + 1)) =
      edgeSign P (c.darts[(i₀ + t) % k]'hlt).fst (c.darts[(i₀ + t) % k]'hlt).snd
    rw [Walk.darts_getElem_eq_getVert ((i₀ + t) % k) hlt]
    exact congrArg (edgeSign P (v t)) (hv_next t).symm
  have hv_inj : ∀ a b : ℕ, a < k → b < k → v a = v b → a = b := fun a b ha hb heq ↦ by
    have hab : a % k = b % k := Nat.ModEq.add_left_cancel' i₀ (hc.getVert_injOn'
      (by have := Nat.mod_lt (i₀ + a) hc_pos; dsimp [k]; omega)
      (by have := Nat.mod_lt (i₀ + b) hc_pos; dsimp [k]; omega) heq)
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
  let Γ : Finset (Fin k) := univ.filter fun t ↦ (t.1 < L ∧ Even t.1) ∨ (L ≤ t.1 ∧ Odd t.1)
  have hΓ_card : 2 * Γ.card = k + 2 := by
    let Γ₁ : Finset (Fin k) := univ.filter fun t ↦ 0 ≤ t.1 ∧ t.1 < 0 + L ∧ Even (t.1 - 0)
    let Γ₂ : Finset (Fin k) := univ.filter fun t ↦ L ≤ t.1 ∧ t.1 < L + (k - L) ∧ Even (t.1 - L)
    have hodd_d : Odd (k - L) := by
      obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hLodd; exact ⟨a - b - 1, by omega⟩
    rw [show Γ = Γ₁ ∪ Γ₂ by
        ext t; simp only [Γ, Γ₁, Γ₂, mem_union, mem_filter, mem_univ, true_and,
          Nat.zero_le, zero_add, Nat.sub_zero, true_and]
        obtain ⟨a, ha⟩ := hLodd
        exact or_congr_right ⟨fun ⟨hg, ⟨b, hb⟩⟩ ↦ ⟨hg, by omega, ⟨b - a, by omega⟩⟩,
          fun ⟨hg, _, ⟨b, hb⟩⟩ ↦ ⟨hg, a + b, by omega⟩⟩,
      card_union_of_disjoint (disjoint_left.2 fun t h1 h2 ↦ by
        have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega),
      mul_add, two_mul_card_fin_even_interval 0 L (by omega),
      two_mul_card_fin_even_interval L (k - L) (by omega), ite_eq_left hLodd, ite_eq_left hodd_d]
    omega
  have hadj_opp : ∀ t₁ ∈ Γ, ∀ t₂ ∈ Γ, (t₁.1 + 1) % k = t₂.1 →
      edgeSign P (v t₁.1) (v (t₁.1 + 1)) ≠ edgeSign P (v t₂.1) (v (t₂.1 + 1)) := by
    intro t₁ ht₁ t₂ ht₂ hsucc; rw [hv_sign, hv_sign]
    have h1 := (mem_filter.1 ht₁).2; have h2 := (mem_filter.1 ht₂).2
    by_cases hwrap : t₁.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hwrap] at hsucc
      rcases h1 with ⟨hl1, ⟨a, ha⟩⟩ | ⟨hg1, ⟨a, ha⟩⟩ <;>
        rcases h2 with ⟨hl2, ⟨b, hb⟩⟩ | ⟨hg2, ⟨b, hb⟩⟩ <;> try omega
      rw [show t₂.1 = L by omega, hrun t₁.1 hl1]; exact hnext.symm
    · have ht2 : t₂.1 = 0 := by
        rw [show t₁.1 + 1 = k by omega, Nat.mod_self] at hsucc; exact hsucc.symm
      rw [show t₁.1 = k - 1 by omega, ht2, hrun 0 (by omega),
        show i₀ + (k - 1) = i₀ + k - 1 by omega]; exact hprev
  obtain ⟨S₁, S₂, σ₁, σ₂, hsub₁, hsub₂, hneg, hpos, hcards⟩ :=
    exists_twoCycleComposites_of_opp_adj_edges Γ (fun t ↦ v t.1) (fun t ↦ v (t.1 + 1))
      (fun t _ ↦ hv_next t.1 ▸ c.adj_getVert_succ (Nat.mod_lt _ hc_pos))
      (fun t₁ ht₁ t₂ ht₂ hne hnd ↦ by
        obtain ⟨x, hx₁, hx₂⟩ := not_disjoint_iff.1 hnd
        have hv_mod : ∀ t, v (t + 1) = v ((t + 1) % k) := fun t ↦ by
          simp only [v]; congr 1; rw [Nat.add_mod, Nat.add_mod i₀ ((t + 1) % k) k, Nat.mod_mod]
        simp only [mem_insert, mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · exact absurd (Fin.ext (hv_inj t₁.1 t₂.1 t₁.isLt t₂.isLt h)) hne
        · rw [hv_mod] at h
          exact (hadj_opp t₂ ht₂ t₁ ht₁ (hv_inj t₁.1 _ t₁.isLt (Nat.mod_lt _ hc_pos) h).symm).symm
        · rw [hv_mod] at h
          exact hadj_opp t₁ ht₁ t₂ ht₂ (hv_inj _ t₂.1 (Nat.mod_lt _ hc_pos) t₂.isLt h)
        · rw [hv_mod, hv_mod] at h
          have h1 : t₁.1 % k = t₂.1 % k := Nat.ModEq.add_right_cancel' 1
            (hv_inj _ _ (Nat.mod_lt _ hc_pos) (Nat.mod_lt _ hc_pos) h)
          rw [Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at h1
          exact absurd (Fin.ext h1) hne)
  have hbi_sub : (Γ.biUnion fun t ↦ ({v t.1, v (t.1 + 1)} : Finset ι)) ⊆ c.support.toFinset :=
    fun x hx ↦ let ⟨_, _, hxt⟩ := mem_biUnion.1 hx; (mem_insert.1 hxt).elim
      (· ▸ List.mem_toFinset.2 (c.getVert_mem_support _))
      (fun h ↦ mem_singleton.1 h ▸ List.mem_toFinset.2 (c.getVert_mem_support _))
  exact ⟨S₁, S₂, σ₁, σ₂, hsub₁.trans hbi_sub, hsub₂.trans hbi_sub, hneg, hpos, hcards.trans hΓ_card⟩

end CycleMatching

/-! ### 4. Unicyclic Graphs with Even Leaf Distances (Lemma `l28`) -/

section UnicyclicGraphs

variable {ι : Type*}

/-- Cycles with identical edge sets have equal vertex support sets and equal lengths. -/
lemma support_and_length_eq_of_edgeSet_eq [DecidableEq ι] {G : SimpleGraph ι}
    {u₁ u₂ : ι} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (he : c₁.edgeSet = c₂.edgeSet) :
    c₁.support.toFinset = c₂.support.toFinset ∧ c₁.length = c₂.length := by
  have hsub : ∀ {a b : ι} (w₁ : G.Walk a a) (w₂ : G.Walk b b),
      w₁.IsCycle → w₁.edgeSet = w₂.edgeSet → w₁.support.toFinset ⊆ w₂.support.toFinset := by
    intro a b w₁ w₂ hw₁ hEq x hx
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (List.mem_toFinset.1 hx)
    have hmem : s(w₁.getVert (i % w₁.length), w₁.getVert (i % w₁.length + 1)) ∈ w₂.edges := by
      rw [← Walk.mem_edgeSet, ← hEq, Walk.mem_edgeSet]
      exact (Walk.mk_mem_edges_iff_exists w₁).2
        ⟨i % w₁.length, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hw₁.three_le_length), rfl⟩
    have hgx : w₁.getVert (i % w₁.length) = w₁.getVert i := (eq_or_lt_of_le hi).elim
      (fun h ↦ by rw [h, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length])
      (fun h ↦ by rw [Nat.mod_eq_of_lt h])
    exact List.mem_toFinset.2 (Walk.fst_mem_support_of_mem_edges w₂ (hgx ▸ hmem))
  refine ⟨Subset.antisymm (hsub c₁ c₂ hc₁ he) (hsub c₂ c₁ hc₂ he.symm), ?_⟩
  have h1 := List.toFinset_card_of_nodup hc₁.isTrail.edges_nodup
  have h2 := List.toFinset_card_of_nodup hc₂.isTrail.edges_nodup
  rw [Walk.length_edges] at h1 h2
  rw [← h1, show c₁.edges.toFinset = c₂.edges.toFinset by
    ext e; simp only [List.mem_toFinset]; change e ∈ c₁.edgeSet ↔ e ∈ c₂.edgeSet; rw [he], h2]

/-- Deleting the vertices of the unique cycle `c` from `underlyingGraph P` leaves an acyclic
graph. -/
theorem isAcyclic_submatrix_outside_uniqueCycle {P : Matrix ι ι SignType}
    {u : ι} {c : (underlyingGraph P).Walk u u}
    (huniq : HasUniqueCycle (underlyingGraph P) c) :
    (underlyingGraph (P.submatrix (Subtype.val : {x : ι // x ∉ c.support} → ι)
      Subtype.val)).IsAcyclic := by
  intro v c' hc'
  let f : underlyingGraph (P.submatrix (Subtype.val : {x : ι // x ∉ c.support} → ι) Subtype.val) →g
      underlyingGraph P :=
    ⟨Subtype.val, fun h ↦ (underlyingGraph_adj_iff _ _ _).2
      ⟨Subtype.coe_ne_coe.2 ((underlyingGraph_adj_iff _ _ _).1 h).1,
        ((underlyingGraph_adj_iff _ _ _).1 h).2⟩⟩
  have heq := (hasUniqueCycle_iff.1 huniq).2 _ (c'.map f) (hc'.map (f := f) Subtype.val_injective)
  have hu_mem : u ∈ (c'.map f).support := by
    have h0 : s(c.getVert 0, c.getVert 1) ∈ (c'.map f).edges := by
      rw [← Walk.mem_edgeSet, heq, Walk.mem_edgeSet]
      exact (Walk.mk_mem_edges_iff_exists c).2
        ⟨0, lt_of_lt_of_le (by decide) (hasUniqueCycle_iff.1 huniq).1.three_le_length, rfl⟩
    simpa [Walk.getVert_zero] using Walk.fst_mem_support_of_mem_edges (c'.map f) h0
  obtain ⟨x, _, hxu⟩ := List.mem_map.1 (Walk.support_map f c' ▸ hu_mem)
  exact x.2 (by change f x ∈ c.support; rw [hxu]; exact c.start_mem_support)

private lemma unicyclic_compositeCycle_cases {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P) {u : ι}
    {c : (underlyingGraph P).Walk u u} (huniq : HasUniqueCycle (underlyingGraph P) c)
    {S : Finset ι} {σ : Equiv.Perm S} (hσ : IsCompositeCycle P S σ) :
    IsTwoCycleComposite P S σ ∨
      ∃ (S' : Finset {x : ι // x ∉ c.support}) (σ' : Equiv.Perm S'), S.card = c.length + S'.card ∧
        IsCompositeCycle (P.submatrix (Subtype.val : {x : ι // x ∉ c.support} → ι) Subtype.val)
          S' σ' := by
  classical
  by_cases hinv : ∀ x : S, σ (σ x) = x
  · exact Or.inl (isTwoCycleComposite_iff.2 ⟨hσ, fun x ↦ ⟨hinv x, fun h ↦
      (adj_of_isCompositeCycle hcs hzd hσ x).ne (congrArg Subtype.val h).symm⟩⟩)
  · push Not at hinv; obtain ⟨x, hx2⟩ := hinv
    obtain ⟨c', hc', -, hsupp'⟩ := exists_cycle_of_ne_involution hcs hzd hσ hx2
    have huc := hasUniqueCycle_iff.1 huniq
    obtain ⟨hsupp_eq, -⟩ := support_and_length_eq_of_edgeSet_eq hc' huc.1 (huc.2 _ c' hc')
    have hC_sub : c.support.toFinset ⊆ S := fun y hy ↦ by
      rw [← hsupp_eq, List.mem_toFinset, hsupp'] at hy; obtain ⟨i, _, rfl⟩ := hy; exact (σ^[i] x).2
    have hC_inv : ∀ y : S, y.1 ∈ c.support → (σ y).1 ∈ c.support := fun y hy ↦ by
      rw [← List.mem_toFinset, ← hsupp_eq, List.mem_toFinset, hsupp'] at hy ⊢
      obtain ⟨i, hi, hyi⟩ := hy
      refine ⟨(i + 1) % Function.minimalPeriod σ x, Nat.mod_lt _ (by omega), ?_⟩
      rw [show y = σ^[i] x from Subtype.ext hyi, ← Function.iterate_succ_apply' σ i x]
      rcases eq_or_lt_of_le (Nat.add_one_le_iff.2 hi) with hEq | hlt
      · rw [hEq, Nat.mod_self, Function.iterate_zero_apply]
        exact congrArg Subtype.val (show σ^[i + 1] x = x from hEq ▸ Function.iterate_minimalPeriod)
      · rw [Nat.mod_eq_of_lt hlt]
    have hC_inv_neg : ∀ y : S, y.1 ∉ c.support → (σ y).1 ∉ c.support := fun y hy hσy ↦ by
      obtain ⟨z, hz, hzy⟩ := surjOn_of_injOn_of_card_le (f := σ)
        (s := S.attach.filter fun z ↦ z.1 ∈ c.support)
        (fun z hz ↦ mem_filter.2 ⟨mem_attach _ _, hC_inv z (mem_filter.1 hz).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h) le_rfl (mem_filter.2 ⟨mem_attach _ _, hσy⟩)
      exact hy ((σ.injective hzy) ▸ (mem_filter.1 hz).2)
    let S' : Finset {z : ι // z ∉ c.support} := (S \ c.support.toFinset).subtype (· ∉ c.support)
    have hmem_S' : ∀ z : {w : ι // w ∉ c.support}, z ∈ S' ↔ z.1 ∈ S := fun z ↦ by
      simp [S', mem_subtype, z.2]
    let f' : S' → S' := fun z ↦
      ⟨⟨(σ ⟨z.1.1, (hmem_S' z.1).1 z.2⟩).1, hC_inv_neg ⟨z.1.1, (hmem_S' z.1).1 z.2⟩ z.1.2⟩,
        (hmem_S' _).2 (σ ⟨z.1.1, (hmem_S' z.1).1 z.2⟩).2⟩
    let σ' : Equiv.Perm S' := Equiv.ofBijective f' (Finite.injective_iff_bijective.1 fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun w : S ↦ w.1) (σ.injective (Subtype.ext
        (congrArg (fun w : S' ↦ w.1.1) h) :
          σ ⟨a.1.1, (hmem_S' a.1).1 a.2⟩ = σ ⟨b.1.1, (hmem_S' b.1).1 b.2⟩)))))
    have hcard_c := (exists_compositeCycle_of_isCycle huc.1).choose_spec.2.1
    refine Or.inr ⟨S', σ', ?_, isCompositeCycle_iff.2 fun z ↦
      isCompositeCycle_iff.1 hσ ⟨z.1.1, (hmem_S' z.1).1 z.2⟩⟩
    have hcard_S' : S'.card = (S \ c.support.toFinset).card := card_bij (fun z _ ↦ z.1)
      (fun _ hz ↦ mem_subtype.1 hz) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, fun h ↦ (mem_sdiff.1 hw).2 (List.mem_toFinset.2 h)⟩, mem_subtype.2 hw, rfl⟩)
    rw [hcard_S', ← hcard_c, card_sdiff_of_subset hC_sub]; have := card_le_card hC_sub; omega

/-- If `underlyingGraph P` has a unique cycle `c` of even length, then every composite cycle of
`D(P)` has even length. -/
theorem hasOnlyEvenCycles_of_uniqueCycle_even {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u}
    (huniq : HasUniqueCycle (underlyingGraph P) c) (heven : Even c.length) :
    HasOnlyEvenCycles P := by
  classical
  refine hasOnlyEvenCycles_iff.2 fun S σ hσ ↦ ?_
  rcases unicyclic_compositeCycle_cases hcs hzd huniq hσ with htc | ⟨S', σ', hcard, hσ'⟩
  · exact htc.even_card
  · exact hcard ▸ heven.add (isTwoCycleComposite_of_acyclic
      (isCombinatoriallySymmetric_iff.2 fun i j ↦ isCombinatoriallySymmetric_iff.1 hcs i.1 j.1)
      (hasZeroDiag_iff.2 fun i ↦ hasZeroDiag_iff.1 hzd i.1)
      (isAcyclic_submatrix_outside_uniqueCycle huniq) hσ').even_card

/-- The start vertex of a simple path does not appear in the tail of its support list. -/
lemma not_mem_support_tail_of_isPath {G : SimpleGraph ι} {a b : ι} {w : G.Walk a b}
    (hp : w.IsPath) : a ∉ w.support.tail := by
  cases w with | nil => simp | cons _ _ => exact (List.nodup_cons.1 hp.support_nodup).1

private lemma shift_match_down [Fintype ι] [DecidableEq ι] {F : SimpleGraph ι} {d : ι → ℕ}
    (hd_lt : ∀ x, d x ≤ Fintype.card ι)
    (hF_step : ∀ x y, F.Adj x y → d x = d y + 1 ∨ d y = d x + 1)
    (hF_parent : ∀ x, 0 < d x → ∃! p, F.Adj x p ∧ d p + 1 = d x)
    (hodd_child : ∀ x, Odd (d x) → ∃ y, F.Adj x y ∧ d y = d x + 1) :
    ∀ k (r : ι) (σ : Equiv.Perm ι), Fintype.card ι - d r = k →
      (∀ x, σ (σ x) = x ∧ (σ x ≠ x → F.Adj x (σ x))) → Even (d r) → σ r ≠ r → d (σ r) = d r + 1 →
      ∃ τ : Equiv.Perm ι, (∀ x, τ (τ x) = x ∧ (τ x ≠ x → F.Adj x (τ x))) ∧
        (univ.filter fun x ↦ τ x ≠ x).card = (univ.filter fun x ↦ σ x ≠ x).card ∧
        τ r = r ∧ ∀ z, d z ≤ d r → z ≠ r → τ z = σ z := by
  have flip : ∀ {σ : Equiv.Perm ι} {r x₁ x₂ : ι},
      (∀ x, σ (σ x) = x ∧ (σ x ≠ x → F.Adj x (σ x))) → σ r = x₁ → x₁ ≠ r → F.Adj x₁ x₂ →
      σ x₂ = x₂ → x₂ ≠ r →
      ∃ τ : Equiv.Perm ι, (∀ x, τ (τ x) = x ∧ (τ x ≠ x → F.Adj x (τ x))) ∧
        (univ.filter fun x ↦ τ x ≠ x).card = (univ.filter fun x ↦ σ x ≠ x).card ∧
        τ r = r ∧ ∀ z, z ≠ r → z ≠ x₁ → z ≠ x₂ → τ z = σ z := by
    intro σ r x₁ x₂ hσ hr hr1 h12 hx₂ hr2
    have hσx₁ : σ x₁ = r := hr ▸ (hσ r).1
    let τ : Equiv.Perm ι := (σ.trans (Equiv.swap r x₁)).trans (Equiv.swap x₁ x₂)
    have hτr : τ r = r := by simp [τ, hr, Equiv.swap_apply_of_ne_of_ne hr1.symm hr2.symm]
    have hτ1 : τ x₁ = x₂ := by simp [τ, hσx₁]
    have hτ2 : τ x₂ = x₁ := by simp [τ, hx₂, Equiv.swap_apply_of_ne_of_ne hr2 h12.ne.symm]
    have hτo : ∀ z, z ≠ r → z ≠ x₁ → z ≠ x₂ → τ z = σ z := fun z hzr hz1 hz2 ↦ by
      change Equiv.swap x₁ x₂ (Equiv.swap r x₁ (σ z)) = σ z
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hz1 (σ.injective (h.trans hσx₁.symm)))
          (fun h ↦ hzr (σ.injective (h.trans hr.symm))),
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hzr (σ.injective (h.trans hr.symm)))
          (fun h ↦ hz2 (σ.injective (h.trans hx₂.symm)))]
    refine ⟨τ, fun x ↦ ?_, ?_, hτr, hτo⟩
    · by_cases hxr : x = r; · subst hxr; exact ⟨by simp [hτr], fun h ↦ absurd hτr h⟩
      · by_cases hx1 : x = x₁; · subst hx1; exact ⟨by rw [hτ1, hτ2], fun _ ↦ hτ1 ▸ h12⟩
        · by_cases hx2 : x = x₂; · subst hx2; exact ⟨by rw [hτ2, hτ1], fun _ ↦ hτ2 ▸ h12.symm⟩
          · exact ⟨by rw [hτo x hxr hx1 hx2, hτo (σ x)
              (fun h ↦ hx1 (σ.injective (h.trans hσx₁.symm)))
              (fun h ↦ hxr (σ.injective (h.trans hr.symm)))
              (fun h ↦ hx2 (σ.injective (h.trans hx₂.symm))), (hσ x).1],
              fun hx ↦ hτo x hxr hx1 hx2 ▸ (hσ x).2 (hτo x hxr hx1 hx2 ▸ hx)⟩
    · rw [show univ.filter (fun x ↦ τ x ≠ x) = insert x₂ ((univ.filter fun x ↦ σ x ≠ x).erase r) by
        ext z; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
        by_cases hzr : z = r; · subst hzr; simp [hτr, hr2.symm]
        · by_cases hz1 : z = x₁; · subst hz1; simp [hτ1, hσx₁, h12.ne, h12.ne.symm, hzr, hr1.symm]
          · by_cases hz2 : z = x₂; · subst hz2; simp [hτ2, h12.ne]
            · simp [hτo z hzr hz1 hz2, hzr, hz2],
        card_insert_of_notMem (by simp [hx₂]),
        card_erase_add_one (mem_filter.2 ⟨mem_univ r, hr ▸ hr1⟩)]
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r σ hk hσ hev hrne hsr; let x₁ := σ r; have hdx1 : d x₁ = d r + 1 := hsr
    obtain ⟨x₂, h12, hdx2⟩ := hodd_child x₁ (by obtain ⟨q, hq⟩ := hev; exact ⟨q, by omega⟩)
    have hr2 : x₂ ≠ r := fun h ↦ by rw [h] at hdx2; omega
    by_cases hx2 : σ x₂ = x₂
    · obtain ⟨τ, hτ, hcard, hτr, hτo⟩ := flip hσ rfl hrne h12 hx2 hr2
      exact ⟨τ, hτ, hcard, hτr, fun z hdz hzr ↦
        hτo z hzr (fun h ↦ by rw [h] at hdz; omega) (fun h ↦ by rw [h] at hdz; omega)⟩
    · have hdx2_step : d (σ x₂) = d x₂ + 1 :=
        (hF_step x₂ (σ x₂) ((hσ x₂).2 hx2)).resolve_left fun h ↦ by
          obtain ⟨_, -, hp_uniq⟩ := hF_parent x₂ (by omega)
          have hpx : σ x₂ = x₁ :=
            (hp_uniq (σ x₂) ⟨(hσ x₂).2 hx2, h.symm⟩).trans (hp_uniq x₁ ⟨h12.symm, hdx2.symm⟩).symm
          exact hr2 (by rw [← (hσ x₂).1, hpx]; exact (hσ r).1)
      obtain ⟨σ', hσ', hcard', hσ'2, hσ'eq⟩ := ih (Fintype.card ι - d x₂)
        (by have := hd_lt x₂; omega) x₂ σ rfl hσ (by obtain ⟨q, hq⟩ := hev; exact ⟨q + 1, by omega⟩)
        hx2 hdx2_step
      obtain ⟨τ, hτ, hcard'', hτr, hτo⟩ :=
        flip hσ' (hσ'eq r (by omega) hr2.symm) hrne h12 hσ'2 hr2
      exact ⟨τ, hτ, hcard''.trans hcard', hτr, fun z hdz hzr ↦
        (hτo z hzr (fun h ↦ by rw [h] at hdz; omega) (fun h ↦ by rw [h] at hdz; omega)).trans
          (hσ'eq z (by omega) (fun h ↦ by rw [h] at hdz; omega))⟩

/-- **Paper Lemma `l28`**: Let `P` be an irreducible combinatorially symmetric sign pattern with
zero diagonal whose underlying graph `G` has a unique cycle `c`. If every leaf of `G` has even
distance to `c`, then the maximum composite cycle length of `D(P)` equals `c.length` plus the
maximum composite cycle length of `D(P) \ V(c)`. -/
theorem maxCompositeCycleLen_unicyclic_eq_add [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u}
    (huniq : HasUniqueCycle (underlyingGraph P) c)
    (heven : ∀ v : ι, IsLeaf (underlyingGraph P) v →
      Even (distToCycle (underlyingGraph P) c v)) :
    maxCompositeCycleLen P =
      c.length + maxCompositeCycleLen
        (P.submatrix (Subtype.val : {x : ι // x ∉ c.support} → ι) Subtype.val) := by
  classical
  let G := underlyingGraph P
  let Pout : Matrix {x : ι // x ∉ c.support} {x : ι // x ∉ c.support} SignType :=
    P.submatrix Subtype.val Subtype.val
  have huc := hasUniqueCycle_iff.1 huniq; have hconn := hirr.connected_underlyingGraph hcs
  let F := G.deleteEdges c.edgeSet; let R := c.support.toFinset; let d : ι → ℕ := distToCycle G c
  have hF_acyc : F.IsAcyclic := fun v c' hc' ↦ by
    have heq := huc.2 _ _ ((Walk.isCycle_mapLe (G.deleteEdges_le c.edgeSet)).2 hc')
    have he0 : s(c.getVert 0, c.getVert 1) ∈ c.edgeSet :=
      (Walk.mk_mem_edges_iff_exists c).2 ⟨0, lt_of_lt_of_le (by decide) huc.1.three_le_length, rfl⟩
    have he0' : s(c.getVert 0, c.getVert 1) ∈ (c'.mapLe (G.deleteEdges_le c.edgeSet)).edges := by
      rw [← Walk.mem_edgeSet, heq]; exact he0
    obtain ⟨e, he_c', he_eq⟩ := List.mem_map.1 (Walk.edges_map _ c' ▸ he0')
    rw [show Sym2.map (Hom.ofLE (G.deleteEdges_le c.edgeSet)) e = e by cases e; rfl] at he_eq
    exact (deleteEdges_adj.1 (F.mem_edgeSet.1 (he_eq ▸ c'.edges_subset_edgeSet he_c'))).2 he0
  have hF_path_to_c : ∀ v : ι, ∃ w ∈ c.support, F.Reachable v w ∧ F.dist w v = d v := fun v ↦ by
    obtain ⟨w, hw, hdw⟩ := exists_mem_support_dist_eq_distToCycle G c v
    obtain ⟨p, -, hp_len⟩ := hconn.exists_path_of_dist v w
    let pF : F.Walk v w := p.transfer F fun e he ↦ by
      induction e with | h a b =>
        refine deleteEdges_adj.2 ⟨p.edges_subset_edgeSet he, fun hec ↦ ?_⟩
        obtain ⟨i, hi, he_eq⟩ := (Walk.mk_mem_edges_iff_exists p).1 he
        have : d v ≤ i := (distToCycle_le_of_mem_support
          (Walk.fst_mem_support_of_mem_edges c (he_eq ▸ hec))).trans
          ((dist_le (p.take i)).trans (by rw [Walk.take_length, Nat.min_eq_left hi.le]))
        have : d v = p.length := (hp_len.trans hdw).symm; omega
    exact ⟨w, hw, pF.reachable, le_antisymm
      (by dsimp [d]; rw [SimpleGraph.dist_comm, ← hdw, ← hp_len]; simpa [pF] using dist_le pF)
      (by dsimp [d]; rw [SimpleGraph.dist_comm, ← hdw]
          exact pF.reachable.dist_anti (G.deleteEdges_le _))⟩
  have hF_uniq_c : ∀ w₁ ∈ c.support, ∀ w₂ ∈ c.support, F.Reachable w₁ w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ hreach; by_contra hne
    obtain ⟨pF, hpF⟩ := hreach.exists_isPath
    let pG : G.Walk w₁ w₂ := pF.mapLe (G.deleteEdges_le c.edgeSet)
    have hpG_path : pG.IsPath := (Walk.isPath_mapLe _).2 hpF
    have hex_i : ∃ i, 0 < i ∧ i ≤ pG.length ∧ pG.getVert i ∈ c.support :=
      ⟨pG.length, by_contra fun h0 ↦ hne (Walk.length_eq_zero_iff.1 (Nat.eq_zero_of_not_pos h0)).eq,
        le_rfl, by simpa using hw₂⟩
    let i := Nat.find hex_i; obtain ⟨hi_pos, hi_le, hi_mem⟩ := Nat.find_spec hex_i
    let p₁ := pG.take i
    have hp₁_len : p₁.length = i := (Walk.take_length pG i).trans (Nat.min_eq_left hi_le)
    have hmem_cr : pG.getVert i ∈ (c.rotate w₁ hw₁).support :=
      (Walk.mem_support_rotate_iff c w₁ hw₁).2 hi_mem
    let q₁ := (c.rotate w₁ hw₁).takeUntil (pG.getVert i) hmem_cr
    have hq₁_path : q₁.IsPath := ((Walk.isCycle_rotate hw₁).2 huc.1).isPath_takeUntil hmem_cr
    have hp₁_nc : ∀ e ∈ p₁.edges, e ∉ c.edgeSet := fun e he ↦ by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1
        (Walk.edges_map _ pF ▸ List.mem_of_mem_take (Walk.edges_take pG i ▸ he))
      induction e' with | h _ _ =>
        exact (deleteEdges_adj.1 (F.mem_edgeSet.1 (pF.edges_subset_edgeSet he'))).2
    have hlen_gt : 1 < p₁.length ∨ 1 < q₁.reverse.length := by
      by_contra hnot; push Not at hnot
      have : 0 < q₁.length := by_contra fun h0 ↦ by
        have hEq := (Walk.length_eq_zero_iff.1 (Nat.eq_zero_of_not_pos h0)).eq
        have := hpG_path.getVert_injOn (Nat.zero_le _) hi_le
          (by simpa [Walk.getVert_zero] using hEq)
        omega
      have : q₁.length ≤ 1 := by simpa using hnot.2
      exact hp₁_nc _ (by simpa [Walk.getVert_zero, show (1 : ℕ) = p₁.length by omega] using
          (Walk.mk_mem_edges_iff_exists p₁).2 ⟨0, by omega, rfl⟩)
        ((Walk.rotate_edges c w₁ hw₁).mem_iff.1 (Walk.edges_takeUntil_subset_edges _ hmem_cr
          (by simpa [Walk.getVert_zero, show (1 : ℕ) = q₁.length by omega] using
            (Walk.mk_mem_edges_iff_exists q₁).2 ⟨0, by omega, rfl⟩)))
    have hdisj_tail : p₁.support.tail.Disjoint q₁.reverse.support.tail := fun z hzp hzq ↦ by
      have hz_c : z ∈ c.support := (Walk.mem_support_rotate_iff c w₁ hw₁).1
        (Walk.support_takeUntil_subset_support _ hmem_cr
          (List.mem_reverse.1 (Walk.support_reverse q₁ ▸ List.mem_of_mem_tail hzq)))
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 (List.mem_of_mem_tail hzp)
      rw [hp₁_len] at hj
      have hj_pos : 0 < j := by_contra fun h0 ↦ not_mem_support_tail_of_isPath (hpG_path.take i)
        (by simpa [Nat.eq_zero_of_not_pos h0] using hzp)
      have hgj : p₁.getVert j = pG.getVert j := by simp [p₁, Walk.take_getVert, Nat.min_eq_right hj]
      exact (eq_or_lt_of_le hj).elim
        (fun h ↦ not_mem_support_tail_of_isPath hq₁_path.reverse (by rw [hgj, h] at hzq; exact hzq))
        (fun h ↦ Nat.find_min hex_i h ⟨hj_pos, le_trans h.le hi_le, hgj ▸ hz_c⟩)
    exact hp₁_nc _ ((Walk.mk_mem_edges_iff_exists p₁).2 ⟨0, by omega, rfl⟩)
      ((huc.2 _ _ ((hpG_path.take i).isCycle_append hq₁_path.reverse hdisj_tail hlen_gt)) ▸
        Walk.edgeSet_append p₁ q₁.reverse ▸ Set.mem_union_left _
        ((Walk.mk_mem_edges_iff_exists p₁).2 ⟨0, by omega, rfl⟩))
  have hR_zero : ∀ v, v ∈ R ↔ d v = 0 := fun v ↦
    ⟨fun hv ↦ Nat.eq_zero_of_le_zero (by
        have hle := distToCycle_le_of_mem_support (G := G) (c := c) (v := v) (w := v)
          (List.mem_toFinset.1 hv)
        simpa [d] using hle),
      fun h0 ↦ by obtain ⟨w, hw, hdw⟩ := exists_mem_support_dist_eq_distToCycle G c v
                  exact List.mem_toFinset.2 (((hconn.dist_eq_zero_iff).1 (hdw.trans h0)) ▸ hw)⟩
  have hF_step : ∀ x y, F.Adj x y → d x = d y + 1 ∨ d y = d x + 1 := fun x y hxy ↦ by
    obtain ⟨wx, hwx, hrx, hdx⟩ := hF_path_to_c x; obtain ⟨wy, hwy, hry, hdy⟩ := hF_path_to_c y
    rw [← hdx, ← hdy, ← hF_uniq_c wx hwx wy hwy (hrx.symm.trans (hxy.reachable.trans hry))]
    exact hF_acyc.dist_eq_dist_add_one_of_adj_of_reachable wx hxy hrx.symm
  have hF_parent : ∀ x, 0 < d x → ∃! p, F.Adj x p ∧ d p + 1 = d x := fun x hdx_pos ↦ by
    obtain ⟨w, hw, hrx, hdx⟩ := hF_path_to_c x
    obtain ⟨q, hq_path, hq_len⟩ := hrx.symm.exists_path_of_dist
    have hpx := q.adj_penultimate (by rw [Walk.not_nil_iff_lt_length]; omega)
    have hdp : d q.penultimate + 1 = d x := by
      have hle : F.dist w q.penultimate ≤ q.dropLast.length := dist_le q.dropLast
      rw [Walk.length_dropLast, hq_len, hdx] at hle
      obtain ⟨wp, hwp, hrp, hdp'⟩ := hF_path_to_c q.penultimate
      have hweq := hF_uniq_c w hw wp hwp (hrx.symm.trans (hpx.symm.reachable.trans hrp))
      have hdp_le : d q.penultimate ≤ d x - 1 := by rw [← hdp', ← hweq]; exact hle
      rcases hF_step x q.penultimate hpx.symm with h | h <;> omega
    refine ⟨q.penultimate, ⟨hpx.symm, hdp⟩, fun p' ⟨hxp', hdp'⟩ ↦ ?_⟩
    obtain ⟨wp', hwp', hrp', hdp''⟩ := hF_path_to_c p'
    have hweq := hF_uniq_c w hw wp' hwp' (hrx.symm.trans (hxp'.reachable.trans hrp'))
    obtain ⟨q', hq'_path, hq'_len⟩ := (hweq ▸ hrp'.symm : F.Reachable w p').exists_path_of_dist
    have hx_not_q' : x ∉ q'.support := fun hxmem ↦ by
      have hle : F.dist w x ≤ (q'.takeUntil x hxmem).length := dist_le _
      have hlt := Walk.length_takeUntil_le_length q' hxmem
      have hdw : F.dist w p' = d p' := by rw [hweq]; exact hdp''
      rw [hdx] at hle; rw [hq'_len, hdw] at hlt; omega
    simpa [Walk.penultimate_concat] using congrArg Walk.penultimate (congrArg Subtype.val
      ((hF_acyc.subsingleton_path w x).elim ⟨_, hq'_path.concat hx_not_q' hxp'.symm⟩ ⟨q, hq_path⟩))
  have hd_lt : ∀ x, d x ≤ Fintype.card ι := fun x ↦ by
    obtain ⟨_, _, hrx, hdx⟩ := hF_path_to_c x
    obtain ⟨q, hq_path, _⟩ := hrx.symm.exists_path_of_dist; have := hq_path.length_lt; omega
  have hodd_child : ∀ x, Odd (d x) → ∃ y, F.Adj x y ∧ d y = d x + 1 := fun x hodd ↦ by
    by_contra hno; push Not at hno
    obtain ⟨p, ⟨hxp, _⟩, hp_uniq⟩ := hF_parent x (by obtain ⟨q, hq⟩ := hodd; omega)
    exact Nat.not_even_iff_odd.2 hodd (heven x ((isLeaf_iff G x).2
      (degree_eq_one_iff_existsUnique_adj.2 ⟨p, G.deleteEdges_le c.edgeSet hxp, fun y hxy ↦ by
        have hxyF : F.Adj x y := deleteEdges_adj.2 ⟨hxy, fun he ↦ by
          have := (hR_zero x).1 (List.mem_toFinset.2 (Walk.fst_mem_support_of_mem_edges c he))
          obtain ⟨q, hq⟩ := hodd; omega⟩
        exact (hF_step x y hxyF).elim
          (fun h ↦ hp_uniq y ⟨hxyF, h.symm⟩) (fun h ↦ absurd h (hno y hxyF))⟩)))
  have hF_match_le : ∀ (m : ℕ) (τ : Equiv.Perm ι), (R.filter fun x ↦ τ x ≠ x).card = m →
      (∀ x, τ (τ x) = x ∧ (τ x ≠ x → F.Adj x (τ x))) →
      (univ.filter fun x ↦ τ x ≠ x).card ≤ maxCompositeCycleLen Pout := by
    intro m; induction m with
    | zero =>
      intro τ hm hτ; let S := univ.filter fun x ↦ τ x ≠ x
      have hS_notR : ∀ x ∈ S, x ∉ c.support := fun x hx hxc ↦ by
        have : 0 < (R.filter fun y ↦ τ y ≠ y).card := card_pos.2
          ⟨x, mem_filter.2 ⟨List.mem_toFinset.2 hxc, (mem_filter.1 hx).2⟩⟩; omega
      let S' : Finset {x : ι // x ∉ c.support} := S.subtype (· ∉ c.support)
      have hτS : ∀ x ∈ S, τ x ∈ S := fun x hx ↦ mem_filter.2 ⟨mem_univ _, by
        rw [(hτ x).1]; exact (mem_filter.1 hx).2.symm⟩
      let f' : S' → S' := fun z ↦ ⟨⟨τ z.1.1, hS_notR _ (hτS z.1.1 (mem_subtype.1 z.2))⟩,
        mem_subtype.2 (hτS z.1.1 (mem_subtype.1 z.2))⟩
      have hle := card_le_maxCompositeCycleLen (P := Pout) (S := S')
        (σ := (show Function.Involutive f' from
          fun z ↦ Subtype.ext (Subtype.ext (hτ z.1.1).1)).toPerm f')
        (isCompositeCycle_iff.2 fun z ↦ ((underlyingGraph_adj_iff P _ _).1
          (G.deleteEdges_le c.edgeSet ((hτ z.1.1).2 (mem_filter.1 (mem_subtype.1 z.2)).2))).2.1)
      have hS'_card : S'.card = S.card := card_bij (fun z _ ↦ z.1) (fun _ hz ↦ mem_subtype.1 hz)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ⟨⟨w, hS_notR w hw⟩, mem_subtype.2 hw, rfl⟩)
      change S.card ≤ maxCompositeCycleLen Pout; omega
    | succ m ih =>
      intro τ hm hτ
      obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (R.filter fun x ↦ τ x ≠ x).card by omega)
      obtain ⟨hrR, hrne⟩ := mem_filter.1 hr; have hdr : d r = 0 := (hR_zero r).1 hrR
      obtain ⟨τ', hτ', hcard', hτ'r, hτ'eq⟩ := shift_match_down hd_lt hF_step hF_parent hodd_child
        (Fintype.card ι - d r) r τ rfl hτ (hdr ▸ ⟨0, rfl⟩) hrne
        (by rcases hF_step r (τ r) ((hτ r).2 hrne) with h | h <;> omega)
      have hfilt : R.filter (fun x ↦ τ' x ≠ x) = (R.filter fun x ↦ τ x ≠ x).erase r := by
        ext z; simp only [mem_filter, mem_erase]
        by_cases hzr : z = r; · subst hzr; simp [hτ'r]
        · exact ⟨fun ⟨hR, hn⟩ ↦ ⟨hzr, hR, (hτ'eq z (by rw [(hR_zero z).1 hR, hdr]) hzr) ▸ hn⟩,
            fun ⟨_, hR, hn⟩ ↦ ⟨hR, (hτ'eq z (by rw [(hR_zero z).1 hR, hdr]) hzr).symm ▸ hn⟩⟩
      exact hcard' ▸ ih τ' (by have := card_erase_add_one hr; rw [hfilt]; omega) hτ'
  obtain ⟨σc, hσc, hcard_c, -⟩ := exists_compositeCycle_of_isCycle huc.1
  refine le_antisymm (maxCompositeCycleLen_le_iff.2 fun S σ hσ ↦ ?_) ?_
  · rcases unicyclic_compositeCycle_cases hcs hzd huniq hσ with htc | ⟨S', σ', hcard, hσ'⟩
    · have hinv := (isTwoCycleComposite_iff.1 htc).2
      let Sc := S.filter fun x ↦ ∃ hx : x ∈ S, s(x, (σ ⟨x, hx⟩).1) ∈ c.edgeSet; let SF := S \ Sc
      have hSc_le : Sc.card ≤ c.length := hcard_c ▸ card_le_card fun x hx ↦
        List.mem_toFinset.2 (Walk.fst_mem_support_of_mem_edges c (mem_filter.1 hx).2.choose_spec)
      let fF : ι → ι := fun x ↦ if hx : x ∈ SF then (σ ⟨x, (mem_sdiff.1 hx).1⟩).1 else x
      have hSF_cl : ∀ x (hx : x ∈ SF), (σ ⟨x, (mem_sdiff.1 hx).1⟩).1 ∈ SF := fun x hx ↦
        mem_sdiff.2 ⟨(σ ⟨x, (mem_sdiff.1 hx).1⟩).2, fun hmem ↦ by
          obtain ⟨_, _, he⟩ := mem_filter.1 hmem
          rw [(hinv ⟨x, (mem_sdiff.1 hx).1⟩).1, Sym2.eq_swap] at he
          exact (mem_sdiff.1 hx).2 (mem_filter.2 ⟨(mem_sdiff.1 hx).1, (mem_sdiff.1 hx).1, he⟩)⟩
      have hinvF : Function.Involutive fF := fun x ↦ by
        by_cases hx : x ∈ SF
        · simp only [fF, dite_eq_left hx, dite_eq_left (hSF_cl x hx)]
          exact congrArg Subtype.val (hinv ⟨x, (mem_sdiff.1 hx).1⟩).1
        · simp [fF, hx]
      have hSF_le : SF.card ≤ maxCompositeCycleLen Pout :=
        (show (univ.filter fun x ↦ hinvF.toPerm fF x ≠ x) = SF by
          ext x; simp only [mem_filter, mem_univ, true_and]; change fF x ≠ x ↔ x ∈ SF
          by_cases hx : x ∈ SF
          · simp only [fF, dite_eq_left hx, hx, iff_true]
            exact fun h ↦ (hinv ⟨x, (mem_sdiff.1 hx).1⟩).2 (Subtype.ext h)
          · simp [fF, hx]) ▸ hF_match_le _ (hinvF.toPerm fF) rfl fun x ↦ ⟨hinvF x, fun hne ↦ by
            have hx : x ∈ SF := by_contra fun h ↦ hne (by simp [fF, h])
            have hxS := (mem_sdiff.1 hx).1; change F.Adj x (fF x); simp only [fF, dite_eq_left hx]
            exact deleteEdges_adj.2 ⟨adj_of_isCompositeCycle hcs hzd hσ ⟨x, hxS⟩,
              fun he ↦ (mem_sdiff.1 hx).2 (mem_filter.2 ⟨hxS, hxS, he⟩)⟩⟩
      have hsub := filter_subset (fun x ↦ ∃ hx : x ∈ S, s(x, (σ ⟨x, hx⟩).1) ∈ c.edgeSet) S
      have hsd : SF.card = S.card - Sc.card := card_sdiff_of_subset hsub
      have hle : Sc.card ≤ S.card := card_le_card hsub
      change S.card ≤ c.length + maxCompositeCycleLen Pout; omega
    · rw [hcard]; exact Nat.add_le_add_left (card_le_maxCompositeCycleLen hσ') c.length
  · obtain ⟨S', σ', hσ', hcard'⟩ := exists_maxCompositeCycle Pout
    let Sout : Finset ι := S'.image Subtype.val
    have hdisj : Disjoint c.support.toFinset Sout := disjoint_left.2 fun x h1 h2 ↦ by
      obtain ⟨y, _, rfl⟩ := mem_image.1 h2; exact y.2 (List.mem_toFinset.1 h1)
    let eOut : S' ≃ Sout := Equiv.ofBijective (fun x ↦ ⟨x.1.1, mem_image_of_mem _ x.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
    obtain ⟨τ, hτL, hτR⟩ := exists_perm_union hdisj σc (eOut.permCongr σ')
    have hle := card_le_maxCompositeCycleLen (P := P) (S := c.support.toFinset ∪ Sout) (σ := τ)
      (isCompositeCycle_iff.2 fun z ↦ by
        by_cases hz : z.1 ∈ c.support.toFinset
        · change P z.1 (τ ⟨z.1, mem_union_left Sout hz⟩).1 ≠ 0
          rw [hτL ⟨z.1, hz⟩]; exact isCompositeCycle_iff.1 hσc ⟨z.1, hz⟩
        · have hz' := (mem_union.1 z.2).resolve_left hz
          change P z.1 (τ ⟨z.1, mem_union_right c.support.toFinset hz'⟩).1 ≠ 0
          rw [hτR ⟨z.1, hz'⟩]; obtain ⟨y, hy⟩ := eOut.surjective ⟨z.1, hz'⟩
          rw [← hy, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            ← (congrArg Subtype.val hy : y.1.1 = z.1)]; exact isCompositeCycle_iff.1 hσ' y)
    rwa [card_union_of_disjoint hdisj, hcard_c,
      card_image_of_injective _ Subtype.val_injective, hcard'] at hle

end UnicyclicGraphs

end Papers.arxiv_2508_21509
