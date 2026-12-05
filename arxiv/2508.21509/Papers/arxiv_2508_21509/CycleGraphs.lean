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

public import Papers.arxiv_2508_21509.GraphDefs

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Papers.arxiv_2508_21509.CycleSpanning
import Papers.arxiv_2508_21509.GraphCombinatorics
import Papers.arxiv_2508_21509.Perturbation

/-!
# Cycle, Unicyclic, and Multi-Cycle Sign Patterns and Unique Inertia

Formalization of Section 3 (`s4`) of `arXiv:2508.21509`: necessary and sufficient conditions for
combinatorially symmetric zero-diagonal sign patterns whose underlying undirected graph is a cycle,
a unicyclic graph with even leaf distances, or a leafless multi-cycle graph with odd distances
between path-adjacent cycles.

## Main declarations

* `hasOnlyEvenCycles_iff_forall_isCycle_even`: equivalence between `HasOnlyEvenCycles P` and every
  undirected cycle in `underlyingGraph P` having even length.
* `oddCycleGraph_not_requiresUniqueInertia_of_allowsSingularity`,
  `oddCycleGraph_requiresUniqueInertia_of_isSignNonsingular`,
  `oddCycleGraph_requiresUniqueInertia_iff_isSignNonsingular`: Theorem `nth0.11`.
* `cycleGraph_not_requiresUniqueInertia_of_oddNegEdges`,
  `cycleGraph_not_requiresUniqueInertia_of_allNegEdges`,
  `cycleGraph_not_requiresUniqueInertia_of_even_oddMaxPath`,
  `cycleGraph_not_requiresUniqueInertia`: Theorem `xxth3`.
* `unicyclic_not_requiresUniqueInertia_of_oddNegEdges`,
  `unicyclic_not_requiresUniqueInertia_of_allNegEdges`,
  `unicyclic_not_requiresUniqueInertia_of_even_oddMaxPath`,
  `unicyclic_not_requiresUniqueInertia`: Theorem `xxth3.14`.
* `multiCycle_not_requiresUniqueInertia_of_oddNegEdges`,
  `multiCycle_not_requiresUniqueInertia_of_allNegEdges`,
  `multiCycle_not_requiresUniqueInertia_of_oddMaxPath`,
  `multiCycle_not_requiresUniqueInertia`: Theorem `xxth3.22`.

## Source correspondence

Corresponds to Theorems `\label{nth0.11}` (L1062–1076), `\label{xxth3}` (L1178–1240),
`\label{xxth3.14}` (L1655–1695), and `\label{xxth3.22}` (L1928–1982) of `arXiv:2508.21509`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix SimpleGraph Finset Polynomial Filter Topology

/-! ### 1. Shared Graph, Orbit, Sign, and Permutation Helpers -/

section SharedHelpers

variable {ι : Type*}

private abbrev subPat (P : Matrix ι ι SignType) (S : Finset ι) : Matrix S S SignType :=
  P.submatrix Subtype.val Subtype.val

private lemma edgeSign_subPat (P : Matrix ι ι SignType) (S : Finset ι) (x y : S) :
    edgeSign (subPat P S) x y = edgeSign P x.1 y.1 := by simp [edgeSign_def, subPat]

private def equivUniv (S : Finset ι) : S ≃ (univ : Finset S) :=
  ⟨fun x ↦ ⟨x, mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma equivUniv_permCongr_val {S : Finset ι} (σ : Equiv.Perm S)
    (x : ↥(univ : Finset S)) : ((equivUniv S).permCongr σ x).1 = σ x.1 := rfl

private lemma equivUniv_sameCycle_of {S : Finset ι} {σ : Equiv.Perm S}
    {x y : ↥(univ : Finset S)} (h : σ.SameCycle x.1 y.1) :
    ((equivUniv S).permCongr σ).SameCycle x y := by
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  refine ⟨(m : ℤ), Subtype.ext ?_⟩
  have hpow : ∀ k : ℕ, (((equivUniv S).permCongr σ ^ k) x).1 = (σ ^ k) x.1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg σ ih
  rw [zpow_natCast, hpow, hm]

private lemma isCompositeCycle_permCongr {α β : Type*} {P : Matrix α α SignType}
    {Q : Matrix β β SignType} {S : Finset α} {T : Finset β} (e : S ≃ T)
    (hPQ : ∀ x y : S, Q (e x).1 (e y).1 = P x.1 y.1) {σ : Equiv.Perm S}
    (hσ : IsCompositeCycle P S σ) : IsCompositeCycle Q T (e.permCongr σ) :=
  isCompositeCycle_iff.2 fun y ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hPQ]; exact isCompositeCycle_iff.1 hσ x

private lemma isTwoCycleComposite_permCongr {α β : Type*} {P : Matrix α α SignType}
    {Q : Matrix β β SignType} {S : Finset α} {T : Finset β} (e : S ≃ T)
    (hPQ : ∀ x y : S, Q (e x).1 (e y).1 = P x.1 y.1) {σ : Equiv.Perm S}
    (hσ : IsTwoCycleComposite P S σ) : IsTwoCycleComposite Q T (e.permCongr σ) := by
  obtain ⟨hc, hi⟩ := isTwoCycleComposite_iff.1 hσ
  refine isTwoCycleComposite_iff.2 ⟨isCompositeCycle_permCongr e hPQ hc, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact ⟨congrArg e (hi x).1, fun h ↦ (hi x).2 (e.injective h)⟩

private lemma multiset_eq_val_of_card_and_count_one {α : Type*} [DecidableEq α]
    {s : Multiset α} {t : Finset α} (hcard : s.card = t.card)
    (hcnt : ∀ z ∈ t, s.count z = 1) : t.val = s :=
  Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun z ↦ by
    by_cases hz : z ∈ t
    · rw [Multiset.count_eq_one_of_mem t.nodup hz, hcnt z hz]
    · rw [Multiset.count_eq_zero.2 hz]; exact Nat.zero_le _) (by rw [Finset.card_val, hcard])

private lemma nodup_of_mem_count_le_one {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : ∀ z ∈ s, s.count z ≤ 1) : s.Nodup :=
  Multiset.nodup_iff_count_le_one.2 fun z ↦
    if hz : z ∈ s then h z hz else by rw [Multiset.count_eq_zero.2 hz]; exact Nat.zero_le 1

private lemma card_toFinset_filter_eq_countP {α : Type*} [DecidableEq α] {s : Multiset α}
    (hnd : s.Nodup) (p : α → Prop) [DecidablePred p] :
    (s.toFinset.filter p).card = s.countP p := by
  rw [Multiset.countP_eq_card_filter,
    show s.toFinset.filter p = (s.filter p).toFinset by ext z; simp,
    Multiset.toFinset_card_of_nodup (hnd.filter p)]

private lemma exists_pos_nonZeroRe_ge [Fintype ι] {M : ℝ → Matrix ι ι ℝ}
    (hcont : ∀ i j, ContinuousAt (fun ε ↦ M ε i j) 0) :
    ∃ ε > 0, eigPosCount (M 0) + eigNegCount (M 0) ≤ Fintype.card ι - eigZeroReCount (M ε) := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      eigPosCount (M 0) + eigNegCount (M 0) ≤ Fintype.card ι - eigZeroReCount (M ε) := by
    filter_upwards [eventually_eigPosCount_ge hcont, eventually_eigNegCount_ge hcont] with ε h1 h2
    have := eigPosCount_add_eigNegCount_add_eigZeroReCount (M ε); omega
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ / 2, half_pos hδ,
    hb (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)⟩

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

private lemma minimalPeriod_perm_pos {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod σ x := by
  have := Fintype.ofFinite α
  exact Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ) (by
    change σ^[orderOf σ] x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq])

private lemma exists_cycle_of_ne_involution {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P) {S : Finset ι} {σ : Equiv.Perm S}
    (hσ : IsCompositeCycle P S σ) {x : S} (hx2 : σ (σ x) ≠ x) :
    ∃ c : (underlyingGraph P).Walk x.1 x.1, c.IsCycle ∧ c.length = Function.minimalPeriod σ x := by
  let k := Function.minimalPeriod σ x; have hkx : σ^[k] x = x := Function.iterate_minimalPeriod
  have hk_pos := minimalPeriod_perm_pos σ x
  have hk3 : 3 ≤ k := by
    have : k ≠ 1 := fun h ↦ (adj_of_isCompositeCycle hcs hzd hσ x).ne
      (congrArg Subtype.val (by simpa [h] using hkx)).symm
    have : k ≠ 2 := fun h ↦ hx2 (by simpa [h, Function.iterate_succ_apply] using hkx); omega
  let c := (orbitWalk hcs hzd hσ x k).copy rfl (congrArg Subtype.val hkx)
  have hclen : c.length = k := by simp [c, orbitWalk_length]
  refine ⟨c, Walk.isCycle_iff_isPath_dropLast_and_le_length.2 ⟨(Walk.IsPath.getVert_injOn_iff _).1
    fun i hi j hj hij ↦ by
      change i ≤ c.dropLast.length at hi; change j ≤ c.dropLast.length at hj
      rw [Walk.length_dropLast, hclen] at hi hj
      rw [Walk.getVert_dropLast (by omega), Walk.getVert_dropLast (by omega)] at hij
      simp only [c, Walk.getVert_copy] at hij
      rw [orbitWalk_getVert hcs hzd hσ x k i (by omega),
        orbitWalk_getVert hcs hzd hσ x k j (by omega)] at hij
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega)
        (by omega)).1 (Subtype.ext hij), hclen ▸ hk3⟩, hclen⟩

private lemma card_orbit_eq_minimalPeriod {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) [DecidableRel σ.SameCycle] (x : α) :
    (univ.filter (σ.SameCycle x)).card = Function.minimalPeriod σ x := by
  let k := Function.minimalPeriod σ x; have hkx : σ^[k] x = x := Function.iterate_minimalPeriod
  have hk_pos := minimalPeriod_perm_pos σ x
  have hmod : ∀ m : ℕ, σ^[m] x = σ^[m % k] x := fun m ↦ by
    have hmul : ∀ q : ℕ, σ^[k * q] x = x := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hkx]
    conv_lhs => rw [← Nat.div_add_mod m k, add_comm, Function.iterate_add_apply, hmul]
  let e : Fin k ≃ ↥(univ.filter (σ.SameCycle x)) := Equiv.ofBijective
    (fun i ↦ ⟨σ^[i.1] x, mem_filter.2 ⟨mem_univ _, ⟨(i.1 : ℤ), by
      rw [zpow_natCast, Equiv.Perm.coe_pow]⟩⟩⟩)
    ⟨fun i j hij ↦ Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).1
        (congrArg Subtype.val hij)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨m, rfl⟩ := (mem_filter.1 hy).2.exists_nat_pow_eq
      exact ⟨⟨m % k, Nat.mod_lt m hk_pos⟩,
        Subtype.ext (by dsimp only; rw [← hmod m, ← Equiv.Perm.coe_pow])⟩⟩
  rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm.trans (Fintype.card_fin k)

private lemma pow_mem_pair_of_involution {α : Type*} (σ : Equiv.Perm α) {x : α}
    (h2 : σ (σ x) = x) (m : ℕ) : (σ ^ m) x = x ∨ (σ ^ m) x = σ x := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.elim (fun h ↦ Or.inr (congrArg σ h)) (fun h ↦ Or.inl (by rw [h, h2]))

/-- A combinatorially symmetric, zero-diagonal sign pattern `P` has `HasOnlyEvenCycles P` if and
only if every undirected cycle in `underlyingGraph P` has even length. -/
theorem hasOnlyEvenCycles_iff_forall_isCycle_even {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P) :
    HasOnlyEvenCycles P ↔
      ∀ (v : ι) (c : (underlyingGraph P).Walk v v), c.IsCycle → Even c.length := by
  classical
  refine ⟨fun hEven v c hc ↦ ?_, fun hAll ↦ hasOnlyEvenCycles_iff.2 fun S σ hσ ↦ ?_⟩
  · obtain ⟨σ, hσ, hcard, -⟩ := exists_compositeCycle_of_isCycle hc
    exact hcard ▸ hasOnlyEvenCycles_iff.1 hEven c.support.toFinset σ hσ
  · have hpart : (permOrbits σ).biUnion id = (univ : Finset S) := by
      ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
      exact ⟨univ.filter (σ.SameCycle x), mem_permOrbits_iff.2 ⟨x, rfl⟩,
        mem_filter.2 ⟨mem_univ x, .rfl⟩⟩
    have hsum : S.card = ∑ O ∈ permOrbits σ, O.card := by
      rw [← Fintype.card_coe, ← card_univ, ← hpart,
        Finset.card_biUnion (t := id) fun _ h1 _ h2 hne ↦ disjoint_of_mem_permOrbits h1 h2 hne]; rfl
    have hO_even : ∀ O ∈ permOrbits σ, Even O.card := fun O hO ↦ by
      obtain ⟨x, rfl⟩ := mem_permOrbits_iff.1 hO
      by_cases h2 : σ (σ x) = x
      · have hne : σ x ≠ x := fun h ↦ (adj_of_isCompositeCycle hcs hzd hσ x).ne
          (congrArg Subtype.val h).symm
        have hpair : univ.filter (σ.SameCycle x) = {x, σ x} := by
          ext y; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          refine ⟨fun hsc ↦ ?_, fun h ↦ h.elim (· ▸ .rfl)
            (· ▸ (Equiv.Perm.sameCycle_apply_right (f := σ)).2 .rfl)⟩
          obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq; exact pow_mem_pair_of_involution σ h2 m
        rw [hpair, card_pair hne.symm]; exact ⟨1, rfl⟩
      · obtain ⟨c, hc, hclen⟩ := exists_cycle_of_ne_involution hcs hzd hσ h2
        rw [card_orbit_eq_minimalPeriod σ x, ← hclen]; exact hAll x.1 c hc
    rw [hsum, Nat.even_iff, Finset.sum_nat_mod,
      Finset.sum_eq_zero fun O hO ↦ Nat.even_iff.1 (hO_even O hO), Nat.zero_mod]

private lemma hasOnlyEvenCycles_submatrix {P : Matrix ι ι SignType}
    (hEven : HasOnlyEvenCycles P) (T : Finset ι) : HasOnlyEvenCycles (subPat P T) := by
  classical
  refine hasOnlyEvenCycles_iff.2 fun S' σ' hσ' ↦ ?_
  let e : S' ≃ S'.image Subtype.val := Equiv.ofBijective (fun x ↦ ⟨x.1.1, mem_image_of_mem _ x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  exact (card_image_of_injective S' Subtype.val_injective) ▸ hasOnlyEvenCycles_iff.1 hEven _ _
    (isCompositeCycle_permCongr e (fun _ _ ↦ rfl) hσ')

private def unionEquiv [DecidableEq ι] {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) :
    S₁ ⊕ S₂ ≃ (S₁ ∪ S₂ : Finset ι) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, mem_union_left S₂ x.2⟩) (fun x ↦ ⟨x.1, mem_union_right S₁ x.2⟩)
  invFun x := if hx : x.1 ∈ S₁ then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (mem_union.1 x.2).resolve_left hx⟩
  left_inv := by rintro (x | x) <;> simp [x.2, disjoint_right.1 hdisj]
  right_inv x := by by_cases hx : x.1 ∈ S₁ <;> simp [hx]

private def permUnion [DecidableEq ι] {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂) : Equiv.Perm (S₁ ∪ S₂ : Finset ι) :=
  (unionEquiv hdisj).permCongr (Equiv.Perm.sumCongr σ₁ σ₂)

private lemma permUnion_apply_left [DecidableEq ι] {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂) {x : ι} (hx : x ∈ S₁) :
    (permUnion hdisj σ₁ σ₂ ⟨x, mem_union_left S₂ hx⟩).1 = (σ₁ ⟨x, hx⟩).1 := by
  simp [permUnion, unionEquiv, hx]

private lemma permUnion_apply_right [DecidableEq ι] {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂) {x : ι} (hx : x ∈ S₂) :
    (permUnion hdisj σ₁ σ₂ ⟨x, mem_union_right S₁ hx⟩).1 = (σ₂ ⟨x, hx⟩).1 := by
  simp [permUnion, unionEquiv, disjoint_right.1 hdisj hx]

private lemma isCompositeCycle_permUnion [DecidableEq ι] {P : Matrix ι ι SignType}
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) {σ₁ : Equiv.Perm S₁} {σ₂ : Equiv.Perm S₂}
    (h₁ : IsCompositeCycle P S₁ σ₁) (h₂ : IsCompositeCycle P S₂ σ₂) :
    IsCompositeCycle P (S₁ ∪ S₂) (permUnion hdisj σ₁ σ₂) := isCompositeCycle_iff.2 fun x ↦ by
  by_cases hx : x.1 ∈ S₁
  · change P x.1 (permUnion hdisj σ₁ σ₂ ⟨x.1, mem_union_left S₂ hx⟩).1 ≠ 0
    rw [permUnion_apply_left hdisj σ₁ σ₂ hx]; exact isCompositeCycle_iff.1 h₁ ⟨x.1, hx⟩
  · have hx₂ := (mem_union.1 x.2).resolve_left hx
    change P x.1 (permUnion hdisj σ₁ σ₂ ⟨x.1, mem_union_right S₁ hx₂⟩).1 ≠ 0
    rw [permUnion_apply_right hdisj σ₁ σ₂ hx₂]; exact isCompositeCycle_iff.1 h₂ ⟨x.1, hx₂⟩

private lemma isTwoCycleComposite_permUnion [DecidableEq ι] {P : Matrix ι ι SignType}
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) {σ₁ : Equiv.Perm S₁} {σ₂ : Equiv.Perm S₂}
    (h₁ : IsTwoCycleComposite P S₁ σ₁) (h₂ : IsTwoCycleComposite P S₂ σ₂) :
    IsTwoCycleComposite P (S₁ ∪ S₂) (permUnion hdisj σ₁ σ₂) := by
  obtain ⟨h1c, h1i⟩ := isTwoCycleComposite_iff.1 h₁
  obtain ⟨h2c, h2i⟩ := isTwoCycleComposite_iff.1 h₂
  refine isTwoCycleComposite_iff.2 ⟨isCompositeCycle_permUnion hdisj h1c h2c, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (unionEquiv hdisj).surjective y
  simp only [permUnion, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases x with x | x
  · exact ⟨congrArg (unionEquiv hdisj) (by simp [(h1i x).1]),
      fun h ↦ (h1i x).2 (Sum.inl.inj ((unionEquiv hdisj).injective h))⟩
  · exact ⟨congrArg (unionEquiv hdisj) (by simp [(h2i x).1]),
      fun h ↦ (h2i x).2 (Sum.inr.inj ((unionEquiv hdisj).injective h))⟩

private lemma compositeCycleSign_permUnion [DecidableEq ι] (P : Matrix ι ι SignType)
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) (σ₁ : Equiv.Perm S₁) (σ₂ : Equiv.Perm S₂) :
    compositeCycleSign P (S₁ ∪ S₂) (permUnion hdisj σ₁ σ₂) =
      compositeCycleSign P S₁ σ₁ * compositeCycleSign P S₂ σ₂ := by
  rw [compositeCycleSign_def, compositeCycleSign_def, compositeCycleSign_def]
  have hsign : SignType.sign (Equiv.Perm.sign (permUnion hdisj σ₁ σ₂) : ℤ) =
      SignType.sign (Equiv.Perm.sign σ₁ : ℤ) * SignType.sign (Equiv.Perm.sign σ₂ : ℤ) := by
    rw [permUnion, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;> simp [h1, h2]
  have hprod : (∏ x : (S₁ ∪ S₂ : Finset ι), P x.1 (permUnion hdisj σ₁ σ₂ x).1) =
      (∏ x : S₁, P x.1 (σ₁ x).1) * (∏ x : S₂, P x.1 (σ₂ x).1) := by
    rw [← Fintype.prod_equiv (unionEquiv hdisj)
        (fun z ↦ P (unionEquiv hdisj z).1 (permUnion hdisj σ₁ σ₂ (unionEquiv hdisj z)).1) _
        (fun _ ↦ rfl), Fintype.prod_sum_type]
    exact congrArg₂ (· * ·)
      (Fintype.prod_congr _ _ fun x ↦ by simp [unionEquiv, permUnion_apply_left hdisj σ₁ σ₂ x.2])
      (Fintype.prod_congr _ _ fun x ↦ by simp [unionEquiv, permUnion_apply_right hdisj σ₁ σ₂ x.2])
  rw [hsign, hprod, mul_mul_mul_comm]

private lemma isCompositeCycle_inv {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) {S : Finset ι} {σ : Equiv.Perm S}
    (hσ : IsCompositeCycle P S σ) : IsCompositeCycle P S σ⁻¹ :=
  isCompositeCycle_iff.2 fun x ↦ (isCombinatoriallySymmetric_iff.1 hcs _ _).2
    (by simpa using isCompositeCycle_iff.1 hσ (σ⁻¹ x))

private lemma prod_darts_edgeSign_eq_neg_one_pow (P : Matrix ι ι SignType)
    (l : List (underlyingGraph P).Dart) :
    (l.map fun d ↦ edgeSign P d.fst d.snd).prod =
      (-1 : SignType) ^ (l.filter fun d ↦ decide (edgeSign P d.fst d.snd = -1)).length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.prod_cons, List.filter_cons, ih]
    rcases edgeSign_eq_one_or_neg_one_of_adj d.adj with h | h <;> simp [h, pow_succ']

private lemma exists_opp_sign_cycle_perms [DecidableEq ι] {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) {u : ι} {c : (underlyingGraph P).Walk u u}
    (hc : c.IsCycle) (hodd : Odd (cycleNegEdgeCount P c)) :
    ∃ σ₁ σ₂ : Equiv.Perm c.support.toFinset,
      IsCompositeCycle P c.support.toFinset σ₁ ∧ IsCompositeCycle P c.support.toFinset σ₂ ∧
      c.support.toFinset.card = c.length ∧
      compositeCycleSign P c.support.toFinset σ₁ = -compositeCycleSign P c.support.toFinset σ₂ := by
  obtain ⟨σ, hσ, hcard, hstep⟩ := exists_compositeCycle_of_isCycle hc
  have hσ_inv := isCompositeCycle_inv hcs hσ
  have hk_pos : 0 < c.length := lt_of_lt_of_le (by decide) hc.three_le_length
  let e : Fin c.length ≃ c.support.toFinset := Equiv.ofBijective
    (fun i ↦ ⟨c.getVert i.1, List.mem_toFinset.2 (c.getVert_mem_support i.1)⟩)
    ⟨fun i j hij ↦ Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) (congrArg Subtype.val hij)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 (List.mem_toFinset.1 hy)
      exact (eq_or_lt_of_le hj).elim (fun h ↦ ⟨⟨0, hk_pos⟩, Subtype.ext (by simp [h])⟩)
        (fun h ↦ ⟨⟨j, h⟩, rfl⟩)⟩
  have hodd_pow : (-1 : SignType) ^ cycleNegEdgeCount P c = -1 := by
    obtain ⟨m, hm⟩ := hodd; rw [hm]; clear hm
    induction m with
    | zero => decide
    | succ m ih => rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, ih]; decide
  have hprod_mul : (∏ x : c.support.toFinset, P x.1 (σ x).1) *
      (∏ x : c.support.toFinset, P x.1 (σ⁻¹ x).1) = -1 := by
    rw [← Fintype.prod_equiv σ (fun x ↦ P (σ x).1 (σ⁻¹ (σ x)).1) (fun x ↦ P x.1 (σ⁻¹ x).1)
      (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
    have h1 : (∏ x : c.support.toFinset, P x.1 (σ x).1 * P (σ x).1 (σ⁻¹ (σ x)).1) =
        ∏ i : Fin c.length, edgeSign P (c.getVert i.1) (c.getVert (i.1 + 1)) :=
      (Fintype.prod_equiv e (fun i ↦ edgeSign P (c.getVert i.1) (c.getVert (i.1 + 1))) _ fun i ↦ by
        have hs : (σ (e i)).1 = c.getVert (i.1 + 1) := hstep i.1 i.isLt
        have hi : σ⁻¹ (σ (e i)) = e i := by simp
        rw [hi, hs, edgeSign_def]; rfl).symm
    have h2 : (∏ i : Fin c.length, edgeSign P (c.getVert i.1) (c.getVert (i.1 + 1))) =
        (c.darts.map fun d ↦ edgeSign P d.fst d.snd).prod := by
      rw [← Fin.prod_ofFn, List.ofFn_eq_map]; congr 1
      refine List.ext_getElem (by simp [Walk.length_darts]) fun i _ hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange]
      rw [Walk.darts_getElem_eq_getVert i (by simpa using hi2)]; rfl
    rw [h1, h2, prod_darts_edgeSign_eq_neg_one_pow, ← cycleNegEdgeCount_def, hodd_pow]
  have hmul : compositeCycleSign P c.support.toFinset σ *
      compositeCycleSign P c.support.toFinset σ⁻¹ = -1 := by
    rw [compositeCycleSign_def, compositeCycleSign_def, map_inv, mul_mul_mul_comm, hprod_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine ⟨σ, σ⁻¹, hσ, hσ_inv, hcard, ?_⟩
  rcases SignType.trichotomy (compositeCycleSign P c.support.toFinset σ) with h1 | h1 | h1 <;>
    rcases SignType.trichotomy (compositeCycleSign P c.support.toFinset σ⁻¹) with h2 | h2 | h2 <;>
    simp_all

private lemma cycleNegEdgeCount_eq_length_of_allNeg {P : Matrix ι ι SignType}
    {u : ι} {c : (underlyingGraph P).Walk u u} (hallneg : CycleAllNegEdges P c) :
    cycleNegEdgeCount P c = c.length := by
  rw [cycleNegEdgeCount_def, List.filter_eq_self.2 fun d hd ↦
    decide_eq_true (cycleAllNegEdges_iff.1 hallneg d hd), Walk.length_darts]

private lemma hasUniqueCycle_of_isCycleGraph [Fintype ι] {G : SimpleGraph ι}
    {u : ι} {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length = Fintype.card ι)
    (hedges : ∀ v w, G.Adj v w ↔ s(v, w) ∈ c.edges) : HasUniqueCycle G c := by
  refine hasUniqueCycle_iff.2 ⟨hc, fun v c' hc' ↦ Set.Subset.antisymm (fun e he ↦ by
    induction e with | h a b => exact (hedges a b).1 (c'.edges_subset_edgeSet he))
    fun e₀ he₀ ↦ by_contra fun he₀' ↦ ?_⟩
  induction e₀ with
  | h a₀ b₀ =>
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := (Walk.mk_mem_edges_iff_exists c).1 he₀
    let k := c.length; have hk_pos : 0 < k := lt_of_lt_of_le (by decide) hc.three_le_length
    have hgv_mod : ∀ j < k, c.getVert ((j + 1) % k) = c.getVert (j + 1) := fun j hj ↦
      (eq_or_lt_of_le (Nat.add_one_le_iff.2 hj)).elim
        (fun h ↦ by rw [h, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length])
        (fun h ↦ by rw [Nat.mod_eq_of_lt h])
    let f : Fin k → ι := fun t ↦ c.getVert ((i₀ + 1 + t.1) % k)
    let e : Fin k ≃ ι := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
      ⟨fun s t hst ↦ Fin.ext (by
        have h1 := hc.getVert_injOn' (Nat.le_sub_one_of_lt (Nat.mod_lt (i₀ + 1 + s.1) hk_pos))
          (Nat.le_sub_one_of_lt (Nat.mod_lt (i₀ + 1 + t.1) hk_pos)) hst
        have h2 : s.1 % k = t.1 % k := Nat.ModEq.add_left_cancel' (i₀ + 1) h1
        rwa [Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] at h2),
      by rw [Fintype.card_fin]; exact hlen⟩)
    let φ : G.deleteEdges {s(a₀, b₀)} →g pathGraph k := ⟨e.symm, fun {a b} hab ↦ by
      obtain ⟨habG, hne₀⟩ := deleteEdges_adj.1 hab
      obtain ⟨j, hj, hj_eq⟩ := (Walk.mk_mem_edges_iff_exists c).1 ((hedges a b).1 habG)
      have hji₀ : j ≠ i₀ := fun h ↦ hne₀ (hj_eq.symm.trans (h ▸ hi₀_eq))
      let r : ℕ := if i₀ + 1 ≤ j then j - (i₀ + 1) else j + k - (i₀ + 1)
      have hr1 : r + 1 < k := by dsimp [r]; split_ifs <;> omega
      have he_r : e ⟨r, by omega⟩ = c.getVert j := by
        change c.getVert ((i₀ + 1 + r) % k) = _; dsimp [r]; split_ifs with h
        · rw [show i₀ + 1 + (j - (i₀ + 1)) = j by omega, Nat.mod_eq_of_lt hj]
        · rw [show i₀ + 1 + (j + k - (i₀ + 1)) = j + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]
      have he_r1 : e ⟨r + 1, hr1⟩ = c.getVert (j + 1) := by
        change c.getVert ((i₀ + 1 + (r + 1)) % k) = _; rw [← hgv_mod j hj]; congr 1
        dsimp [r]; split_ifs with h
        · rw [show i₀ + 1 + (j - (i₀ + 1) + 1) = j + 1 by omega]
        · rw [show i₀ + 1 + (j + k - (i₀ + 1) + 1) = (j + 1) + k by omega, Nat.add_mod_right]
      rw [← he_r, ← he_r1, Sym2.eq_iff] at hj_eq; rw [pathGraph_adj]
      rcases hj_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)⟩
    let c'del : (G.deleteEdges {s(a₀, b₀)}).Walk v v := c'.transfer _ fun e he ↦ by
      induction e with | h a b =>
        exact deleteEdges_adj.2 ⟨c'.edges_subset_edgeSet he, fun h ↦ he₀' (h ▸ he)⟩
    have hc'del : c'del.IsCycle := (Walk.isCycle_mapLe (G.deleteEdges_le _)).1
      (by simpa [c'del] using hc')
    exact (isTree_pathGraph.2 hk_pos.ne').isAcyclic _ (hc'del.map (f := φ) e.symm.injective)

private lemma cycleGraph_adj_getVert {G : SimpleGraph ι} {u : ι} {c : G.Walk u u} (hc : c.IsCycle)
    (hedges : ∀ v w, G.Adj v w ↔ s(v, w) ∈ c.edges) {i : ℕ} (hi : i < c.length) {w : ι}
    (hadj : G.Adj (c.getVert i) w) :
    w = c.getVert (i + 1) ∨ w = c.getVert ((i + c.length - 1) % c.length) := by
  have hk_pos : 0 < c.length := lt_of_lt_of_le (by decide) hc.three_le_length
  obtain ⟨j, hj, hj_eq⟩ := (Walk.mk_mem_edges_iff_exists c).1 ((hedges _ _).1 hadj)
  rw [Sym2.eq_iff] at hj_eq
  rcases hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (h2.symm.trans (by rw [hc.getVert_injOn' (Nat.le_sub_one_of_lt hj)
      (Nat.le_sub_one_of_lt hi) h1]))
  · have hgv : c.getVert (j + 1) = c.getVert ((j + 1) % c.length) :=
      (eq_or_lt_of_le (Nat.add_one_le_iff.2 hj)).elim
        (fun h ↦ by rw [h, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero])
        (fun h ↦ by rw [Nat.mod_eq_of_lt h])
    have hji : (j + 1) % c.length = i := hc.getVert_injOn'
      (Nat.le_sub_one_of_lt (Nat.mod_lt _ hk_pos)) (Nat.le_sub_one_of_lt hi) (hgv.symm.trans h2)
    have hjeq : j = (i + c.length - 1) % c.length := by
      rcases eq_or_lt_of_le (Nat.add_one_le_iff.2 hj) with h | h
      · rw [h, Nat.mod_self] at hji; subst hji; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt h] at hji
        rw [show i + c.length - 1 = j + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    exact Or.inr (h1.symm.trans (by rw [hjeq]))

end SharedHelpers

/-! ### 2. All-Negative Even-Cycle Block-Perturbation Helper -/

section AllNegEvenCyclePerturbation

variable {ι : Type*}

private lemma exists_distinct_eigs_pair_on_even_allNeg_cycle [DecidableEq ι]
    {P : Matrix ι ι SignType} (hEven : HasOnlyEvenCycles P) {u : ι}
    {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle) (heven : Even c.length)
    (hallneg : CycleAllNegEdges P c) :
    let T := c.support.toFinset
    ∃ B₁ B₂ : Matrix T T ℝ,
      B₁ ∈ qualitativeClass (subPat P T) ∧ (∀ z : ℂ, (complexEigs B₁).count z ≤ 1) ∧
      (∀ z ∈ complexEigs B₁, z.re = 0 ∧ z ≠ 0) ∧
      B₂ ∈ qualitativeClass (subPat P T) ∧ eigZeroReCount B₂ < c.length := by
  classical
  intro T; set P_c := subPat P T
  have hEven_c : HasOnlyEvenCycles P_c := hasOnlyEvenCycles_submatrix hEven T
  obtain ⟨σc, hσc, hTcard, hstep⟩ := exists_compositeCycle_of_isCycle hc
  have hcard_T : Fintype.card T = c.length := by rw [Fintype.card_coe, hTcard]
  obtain ⟨r, hr⟩ := heven; have hr_len : c.length = 2 * r := by omega
  let vt : ℕ → T := fun i ↦ ⟨c.getVert i, List.mem_toFinset.2 (c.getVert_mem_support i)⟩
  have hvt_inj : ∀ i j, i < c.length → j < c.length → vt i = vt j → i = j := fun i j hi hj h ↦
    hc.getVert_injOn' (Nat.le_sub_one_of_lt hi) (Nat.le_sub_one_of_lt hj) (congrArg Subtype.val h)
  obtain ⟨σ₁', htc₁', -, hs₁'⟩ := exists_matching_of_disjoint_edges (P := P_c)
    (univ : Finset (Fin r)) (fun j ↦ vt (2 * j.1)) (fun j ↦ vt (2 * j.1 + 1))
    (fun j _ ↦ by
      have hadj := c.adj_getVert_succ (by omega : 2 * j.1 < c.length)
      exact (underlyingGraph_adj_iff P_c _ _).2 ⟨fun h ↦ hadj.ne (congrArg Subtype.val h),
        ((underlyingGraph_adj_iff P _ _).1 hadj).2⟩)
    (fun j₁ _ j₂ _ hne ↦ disjoint_left.2 fun x hx₁ hx₂ ↦ by
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      exact hne (Fin.ext (by
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          have := hvt_inj _ _ (by omega) (by omega) h <;> omega)))
  have hbi_univ : (univ.biUnion fun j : Fin r ↦ ({vt (2 * j.1), vt (2 * j.1 + 1)} : Finset T)) =
      univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, iff_true]
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.1 (List.mem_toFinset.1 x.2)
    let i' := if i = c.length then 0 else i
    have hi'_lt : i' < c.length := by have := hc.three_le_length; dsimp [i']; split_ifs <;> omega
    have hx_eq : x = vt i' := Subtype.ext (by
      dsimp [i', vt]; split_ifs with h
      · rw [← hi_eq, h, Walk.getVert_length, Walk.getVert_zero]
      · exact hi_eq.symm)
    exact ⟨⟨i' / 2, by omega⟩, if hm : i' % 2 = 0 then
      Or.inl (hx_eq.trans (congrArg vt (by dsimp; omega)))
    else Or.inr (hx_eq.trans (congrArg vt (by dsimp; omega)))⟩
  let eU : ↥(univ.biUnion fun j : Fin r ↦ ({vt (2 * j.1), vt (2 * j.1 + 1)} : Finset T)) ≃
      ↥(univ : Finset T) := Equiv.subtypeEquivRight fun x ↦ by simp [hbi_univ]
  let σ₁ : Equiv.Perm (univ : Finset T) := eU.permCongr σ₁'
  have hneg₁ : AllTwoCyclesNegEdge P_c univ σ₁ := allTwoCyclesNegEdge_iff.2
    ⟨isTwoCycleComposite_permCongr eU (fun _ _ ↦ rfl) htc₁', fun y ↦ by
      obtain ⟨x, rfl⟩ := eU.surjective y
      have h1 : (σ₁ (eU x)).1 = (σ₁' x).1 := by
        rw [show σ₁ (eU x) = eU (σ₁' x) from by
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]]; rfl
      have h2 : (eU x).1 = x.1 := rfl
      rw [h1, h2]; obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 x.2; rw [hs₁' j hj ⟨x.1, hxj⟩]
      have hlt : 2 * j.1 < c.darts.length := by rw [Walk.length_darts]; omega
      simpa [edgeSign_def, P_c, subPat, vt, Walk.darts_getElem_eq_getVert (2 * j.1) hlt] using
        cycleAllNegEdges_iff.1 hallneg _ (List.getElem_mem hlt)⟩
  obtain ⟨w₁, hw₁_gt, hw₁_const, hw₁_inj⟩ := exists_orbit_const_weights σ₁ 0
  have hw₁_pos : ∀ x : ↥(univ : Finset T), 0 < w₁ x := fun x ↦
    lt_of_le_of_lt (le_max_left 0 0) (hw₁_gt x)
  let M₁ : ℝ → Matrix T T ℝ := fun ε ↦ blockCycleMatrix P_c ∅ 0 univ σ₁ w₁ ε
  have hM₁_mem : ∀ ε, 0 < ε → M₁ ε ∈ qualitativeClass P_c := fun _ hε ↦
    blockCycleMatrix_mem_qualitativeClass (fun _ h ↦ (notMem_empty _ h).elim) σ₁ hw₁_pos hε
  obtain ⟨S_im, hS_card, hS_props⟩ :=
    blockCycleMatrix_zero_twoCycle_neg_eigs hneg₁ hw₁_pos hw₁_const hw₁_inj
  have hM₁_cont : ∀ i j, ContinuousAt (fun ε ↦ M₁ ε i j) 0 := fun i j ↦
    (continuous_blockCycleMatrix_apply P_c ∅ 0 univ σ₁ w₁ i j).continuousAt
  have hM₁_ev := (eventually_eigPureImagNonzeroCount_ge_of_simple nhdsWithin_le_nhds hM₁_cont
      hS_props (eventually_nhdsWithin_of_forall fun ε hε ↦
        hEven_c.count_neg_complexEigs (hM₁_mem ε (Set.mem_Ioi.1 hε)))).and
    (nhdsWithin_le_nhds (eventually_distinct_complexEigs hM₁_cont fun z ↦ by
      rw [← multiset_eq_val_of_card_and_count_one (by rw [card_complexEigs, hS_card, card_univ])
        (fun z hz ↦ (hS_props z hz).2.2)]
      exact Multiset.nodup_iff_count_le_one.1 S_im.nodup z))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1 hM₁_ev
  obtain ⟨hB₁_pi, hB₁_dist⟩ := hball₁ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁)]; linarith, half_pos hδ₁⟩
  have hB₁_all : ∀ z ∈ complexEigs (M₁ (δ₁ / 2)), z.re = 0 ∧ z ≠ 0 := by
    rw [eigPureImagNonzeroCount_def, hS_card, card_univ] at hB₁_pi
    exact Multiset.countP_eq_card.1 (le_antisymm (Multiset.countP_le_card _ _)
      (by rwa [card_complexEigs]))
  let σ₂ : Equiv.Perm (univ : Finset T) := (equivUniv T).permCongr σc
  have hσ₂_single : ∀ x y : ↥(univ : Finset T), σ₂.SameCycle x y := by
    have hpow : ∀ m < c.length, ((σ₂ ^ m) ⟨vt 0, mem_univ _⟩).1 = vt m := fun m hm ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, equivUniv_permCongr_val, ih (by omega)]
        exact Subtype.ext (hstep m (by omega))
    have hfrom0 : ∀ x : ↥(univ : Finset T), σ₂.SameCycle ⟨vt 0, mem_univ _⟩ x := fun x ↦ by
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.1 (List.mem_toFinset.1 x.1.2)
      rcases eq_or_lt_of_le hi_le with rfl | hlt
      · rw [show x = ⟨vt 0, mem_univ _⟩ from Subtype.ext (Subtype.ext (by
          rw [← hi_eq, Walk.getVert_length]; exact (Walk.getVert_zero c).symm))]
      · exact ⟨(i : ℤ), Subtype.ext (by rw [zpow_natCast, hpow i hlt]; exact Subtype.ext hi_eq)⟩
    intro x y; exact (hfrom0 x).symm.trans (hfrom0 y)
  let M₂ : ℝ → Matrix T T ℝ := fun ε ↦ blockCycleMatrix P_c ∅ 0 univ σ₂ (fun _ ↦ 1) ε
  have hM₂_lt : eigZeroReCount (M₂ 0) < Fintype.card T :=
    (blockCycleMatrix_zero_singleCycle_props (isCompositeCycle_permCongr _ (fun _ _ ↦ rfl) hσc)
      hσ₂_single (by rw [card_univ, hcard_T]; exact hc.three_le_length) zero_lt_one).2.2
  obtain ⟨ε₂, hε₂_pos, hM₂_bd⟩ := exists_pos_nonZeroRe_ge (M := M₂)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P_c ∅ 0 univ σ₂ (fun _ ↦ 1) i j).continuousAt)
  have hM₂_tot := eigPosCount_add_eigNegCount_add_eigZeroReCount (M₂ 0)
  exact ⟨M₁ (δ₁ / 2), M₂ ε₂, hM₁_mem _ (half_pos hδ₁), hB₁_dist, hB₁_all,
    blockCycleMatrix_mem_qualitativeClass (fun _ h ↦ (notMem_empty _ h).elim) σ₂
      (fun _ ↦ zero_lt_one) hε₂_pos, by omega⟩

private lemma not_requiresUniqueInertia_of_allNeg_even_cycle_with_complement
    [Fintype ι] [DecidableEq ι] {P : Matrix ι ι SignType} (hEven : HasOnlyEvenCycles P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle) (heven : Even c.length)
    (hallneg : CycleAllNegEdges P c) {U : Finset ι} {τ : Equiv.Perm U}
    (hdisj : Disjoint c.support.toFinset U) (hτ : IsCompositeCycle P U τ)
    (hm : maxCompositeCycleLen P = c.length + U.card) : ¬ RequiresUniqueInertia P := by
  classical
  have hTcard : c.support.toFinset.card = c.length :=
    (exists_compositeCycle_of_isCycle hc).choose_spec.2.1
  obtain ⟨B₁, B₂, hB₁_mem, hB₁_dist, hB₁_all, hB₂_mem, hB₂_lt⟩ :=
    exists_distinct_eigs_pair_on_even_allNeg_cycle hEven hc heven hallneg
  let T := c.support.toFinset
  let extB : Matrix T T ℝ → Matrix ι ι ℝ := fun B ↦
    Matrix.of fun i j ↦ if hi : i ∈ T then if hj : j ∈ T then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hext_sub : ∀ B, (extB B).submatrix (Subtype.val : T → ι) Subtype.val = B :=
    fun B ↦ by ext i j; simp [extB, i.2, j.2]
  have hext_sign : ∀ {B}, B ∈ qualitativeClass (subPat P T) →
      ∀ i ∈ T, ∀ j ∈ T, SignType.sign (extB B i j) = P i j := fun hB i hi j hj ↦ by
    simpa [extB, hi, hj] using mem_qualitativeClass_iff.1 hB ⟨i, hi⟩ ⟨j, hj⟩
  let R : ℝ := 1 + ∑ z ∈ (complexEigs B₁).toFinset, ‖z‖
  obtain ⟨w, hw_gt, hw_const, hw_inj⟩ := exists_orbit_const_weights τ R
  have hw_pos : ∀ x : U, 0 < w x := fun x ↦ lt_of_le_of_lt (le_max_left 0 R) (hw_gt x)
  have hw_gt₁ : ∀ x : U, ∀ z ∈ complexEigs ((extB B₁).submatrix (Subtype.val : T → ι) Subtype.val),
      ‖z‖ < w x := fun x z hz ↦ by
    rw [hext_sub] at hz
    have hle := Finset.single_le_sum (fun y _ ↦ norm_nonneg y) (Multiset.mem_toFinset.2 hz)
    have hR := lt_of_le_of_lt (le_max_right 0 R) (hw_gt x); linarith
  let M₁ : ℝ → Matrix ι ι ℝ := fun ε ↦ blockCycleMatrix P T (extB B₁) U τ w ε
  let M₂ : ℝ → Matrix ι ι ℝ := fun ε ↦ blockCycleMatrix P T (extB B₂) U τ w ε
  have hM₁_mem : ∀ ε, 0 < ε → M₁ ε ∈ qualitativeClass P := fun _ hε ↦
    blockCycleMatrix_mem_qualitativeClass (hext_sign hB₁_mem) τ hw_pos hε
  have hM₂_mem : ∀ ε, 0 < ε → M₂ ε ∈ qualitativeClass P := fun _ hε ↦
    blockCycleMatrix_mem_qualitativeClass (hext_sign hB₂_mem) τ hw_pos hε
  let cycEigs : Multiset ℂ := ((permOrbits τ).val.map fun O ↦
    (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (τ x).1 : ℝ)) : ℝ) : ℂ))).bind Polynomial.roots
  have hM₁_0 : complexEigs (M₁ 0) =
      Multiset.replicate (Fintype.card ι - T.card - U.card) 0 + complexEigs B₁ + cycEigs := by
    have h := blockCycleMatrix_zero_complexEigs (P := P) hdisj (extB B₁) τ w; rwa [hext_sub] at h
  have hM₂_0 : complexEigs (M₂ 0) =
      Multiset.replicate (Fintype.card ι - T.card - U.card) 0 + complexEigs B₂ + cycEigs := by
    have h := blockCycleMatrix_zero_complexEigs (P := P) hdisj (extB B₂) τ w; rwa [hext_sub] at h
  have hm_le : maxCompositeCycleLen P ≤ Fintype.card ι := maxCompositeCycleLen_le_card P
  have hcyc_card : cycEigs.card = U.card := by
    have h := congrArg Multiset.card hM₁_0
    rw [card_complexEigs, Multiset.card_add, Multiset.card_add, Multiset.card_replicate,
      card_complexEigs, Fintype.card_coe, show T.card = c.length from hTcard] at h; omega
  have hcyc_props : ∀ z ∈ cycEigs, z ≠ 0 ∧ z ∉ complexEigs B₁ ∧ (complexEigs (M₁ 0)).count z = 1 :=
    fun z hz ↦ by
      obtain ⟨q, hq, hzq⟩ := Multiset.mem_bind.1 hz; obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 hq
      have h := blockCycleMatrix_zero_cycle_eigs_simple_and_disjoint hdisj (extB B₁) hτ hw_pos
        hw_const hw_inj hw_gt₁ hO hzq
      rwa [hext_sub] at h
  have hB₁_cnt : ∀ z ∈ complexEigs B₁, (complexEigs (M₁ 0)).count z = 1 := fun z hz ↦ by
    rw [hM₁_0, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
      ite_eq_right_iff.2 fun h ↦ absurd h.symm (hB₁_all z hz).2,
      Multiset.count_eq_zero.2 fun hc' ↦ (hcyc_props z hc').2.1 hz, zero_add, add_zero]
    have := Multiset.count_pos.2 hz; have := hB₁_dist z; omega
  let S_im : Finset ℂ := (complexEigs B₁).toFinset ∪ (cycEigs.toFinset.filter fun z : ℂ ↦ z.re = 0)
  have hS_im_props : ∀ z ∈ S_im, z.re = 0 ∧ z ≠ 0 ∧ (complexEigs (M₁ 0)).count z = 1 := fun z hz ↦
    (mem_union.1 hz).elim
      (fun h1 ↦ have hzB := Multiset.mem_toFinset.1 h1
        ⟨(hB₁_all z hzB).1, (hB₁_all z hzB).2, hB₁_cnt z hzB⟩)
      (fun h2 ↦ have ⟨hzc, hzre⟩ := mem_filter.1 h2; have hzc' := Multiset.mem_toFinset.1 hzc
        ⟨hzre, (hcyc_props z hzc').1, (hcyc_props z hzc').2.2⟩)
  have hS_im_card : S_im.card = c.length + cycEigs.countP (fun z : ℂ ↦ z.re = 0) := by
    rw [card_union_of_disjoint (disjoint_left.2 fun z h1 h2 ↦
        (hcyc_props z (Multiset.mem_toFinset.1 (mem_filter.1 h2).1)).2.1
          (Multiset.mem_toFinset.1 h1)),
      Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.2 hB₁_dist),
      card_complexEigs, Fintype.card_coe, hTcard,
      card_toFinset_filter_eq_countP (nodup_of_mem_count_le_one fun z hz ↦ by
        have hle := (hcyc_props z hz).2.2; rw [hM₁_0, Multiset.count_add] at hle; omega)]
  obtain ⟨δ₁, hδ₁, hM₁_bd⟩ := eventually_eigZeroReCount_ge_of_simple_pureImag (M := M₁) (t₀ := 0)
    (c₀ := Fintype.card ι - maxCompositeCycleLen P) (S_im := S_im)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P T (extB B₁) U τ w i j).continuousAt)
    hS_im_props (eventually_nhdsWithin_of_forall fun ε hε ↦
      hEven.count_neg_complexEigs (hM₁_mem ε (Set.mem_Ioi.1 hε)))
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      eigZeroCount_ge_sub_maxCompositeCycleLen (hM₁_mem ε (Set.mem_Ioi.1 hε)))
  have hA₁_bd := hM₁_bd (δ₁ / 2) ⟨half_pos hδ₁, by linarith⟩
  have hM₂_zero : eigZeroReCount (M₂ 0) =
      (Fintype.card ι - c.length - U.card) + eigZeroReCount B₂ +
        cycEigs.countP (fun z : ℂ ↦ z.re = 0) := by
    rw [eigZeroReCount_def, eigZeroReCount_def, hM₂_0, Multiset.countP_add, Multiset.countP_add,
      Multiset.countP_eq_card.2 fun z hz ↦ by simp [Multiset.eq_of_mem_replicate hz],
      Multiset.card_replicate, show T.card = c.length from hTcard]
  obtain ⟨ε₂, hε₂_pos, hA₂_bd⟩ := exists_pos_nonZeroRe_ge (M := M₂)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P T (extB B₂) U τ w i j).continuousAt)
  have hM₂_tot := eigPosCount_add_eigNegCount_add_eigZeroReCount (M₂ 0)
  have hcyc_le := Multiset.countP_le_card (p := fun z : ℂ ↦ z.re = 0) cycEigs
  exact not_requiresUniqueInertia_of_add_gt (hM₁_mem _ (half_pos hδ₁)) (hM₂_mem _ hε₂_pos)
    (by omega)

end AllNegEvenCyclePerturbation

/-! ### 3. Odd Cycle Graphs (Paper Theorem `nth0.11`) -/

section OddCycleGraphs

variable {ι : Type*}

/-- **Paper Theorem `nth0.11` (i)**: An odd-order combinatorially symmetric zero-diagonal cycle
sign pattern that allows singularity does not require a unique inertia. -/
theorem oddCycleGraph_not_requiresUniqueInertia_of_allowsSingularity [Fintype ι]
    {P : Matrix ι ι SignType} (hodd : Odd (Fintype.card ι))
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    (hcyc : IsCycleGraph (underlyingGraph P)) (hsing : AllowsSingularity P) :
    ¬ RequiresUniqueInertia P := by
  classical
  obtain ⟨u, c, hc, hlen, hedges⟩ := isCycleGraph_iff.1 hcyc
  have huniq := hasUniqueCycle_of_isCycleGraph hc hlen hedges
  obtain ⟨σ₀, hσ₀, hcard₀, hstep₀⟩ := exists_compositeCycle_of_isCycle hc
  have hsupp_univ : c.support.toFinset = univ := eq_univ_of_card _ (by rw [hcard₀, hlen])
  let e : c.support.toFinset ≃ (univ : Finset ι) :=
    Equiv.subtypeEquivRight fun x ↦ by simp [hsupp_univ]
  let σf : Equiv.Perm (univ : Finset ι) := e.permCongr σ₀
  have hσf : IsCompositeCycle P univ σf := isCompositeCycle_permCongr e (fun _ _ ↦ rfl) hσ₀
  have hσr := isCompositeCycle_inv hcs hσf
  have hstep : ∀ i < c.length, (σf ⟨c.getVert i, mem_univ _⟩).1 = c.getVert (i + 1) := hstep₀
  have honly : ∀ σ : Equiv.Perm (univ : Finset ι), IsCompositeCycle P univ σ →
      σ = σf ∨ σ = σf⁻¹ := by
    have hno_inv : ∀ σ : Equiv.Perm (univ : Finset ι), IsCompositeCycle P univ σ →
        ∀ y : ↥(univ : Finset ι), σ (σ y) ≠ y := fun σ hσ ↦ by
      obtain ⟨x, hx2⟩ : ∃ x : ↥(univ : Finset ι), σ (σ x) ≠ x := by
        by_contra hall; push Not at hall
        have hev := (isTwoCycleComposite_iff.2 ⟨hσ, fun x ↦ ⟨hall x, fun h ↦
          (adj_of_isCompositeCycle hcs hzd hσ x).ne (congrArg Subtype.val h).symm⟩⟩).even_card
        rw [card_univ] at hev; exact (Nat.not_even_iff_odd.2 hodd) hev
      obtain ⟨c', hc', hclen⟩ := exists_cycle_of_ne_involution hcs hzd hσ hx2
      have hper : Function.minimalPeriod σ x = Fintype.card ι := by
        rw [← hclen, (support_and_length_eq_of_edgeSet_eq hc' hc ((hasUniqueCycle_iff.1 huniq).2
          _ c' hc')).2, hlen]
      have horb_all : ∀ y : ↥(univ : Finset ι), σ.SameCycle x y := fun y ↦
        (mem_filter.1 ((eq_univ_of_card _ (by
          rw [card_orbit_eq_minimalPeriod σ x, hper, Fintype.card_coe, card_univ])).symm ▸
          mem_univ y)).2
      intro y hy2
      have hcard_y : (univ.filter (σ.SameCycle y)).card ≤ 2 := (card_le_card (fun z hz ↦ by
        obtain ⟨m, rfl⟩ := (mem_filter.1 hz).2.exists_nat_pow_eq
        simpa [mem_insert, mem_singleton] using pow_mem_pair_of_involution σ hy2 m :
        univ.filter (σ.SameCycle y) ⊆ {y, σ y})).trans card_le_two
      have heq_f : univ.filter (σ.SameCycle y) = univ.filter (σ.SameCycle x) := by
        ext z; simp only [mem_filter, mem_univ, true_and]
        exact ⟨(horb_all y).trans, (horb_all y).symm.trans⟩
      rw [heq_f, card_orbit_eq_minimalPeriod σ x, hper] at hcard_y
      have := hc.three_le_length; omega
    have hfwd : ∀ σ : Equiv.Perm (univ : Finset ι), IsCompositeCycle P univ σ →
        (σ ⟨c.getVert 0, mem_univ _⟩).1 = c.getVert 1 → σ = σf := fun σ hσ h0 ↦ by
      have hind : ∀ i < c.length, (σ ⟨c.getVert i, mem_univ _⟩).1 = c.getVert (i + 1) := by
        intro i; induction i with
        | zero => intro _; exact h0
        | succ i ih =>
          intro hi; have hprev := ih (by omega)
          rcases cycleGraph_adj_getVert hc hedges hi
              (adj_of_isCompositeCycle hcs hzd hσ ⟨c.getVert (i + 1), mem_univ _⟩) with h1 | h2
          · exact h1
          · exfalso
            rw [show (i + 1 + c.length - 1) % c.length = i by
              rw [show i + 1 + c.length - 1 = i + c.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]] at h2
            refine hno_inv σ hσ ⟨c.getVert i, mem_univ _⟩ (Subtype.ext ?_)
            rw [show σ ⟨c.getVert i, mem_univ _⟩ = ⟨c.getVert (i + 1), mem_univ _⟩ from
              Subtype.ext hprev]; exact h2
      ext ⟨y, hy⟩
      obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.1
        (List.mem_toFinset.1 (hsupp_univ.symm ▸ hy))
      rcases eq_or_lt_of_le hi_le with rfl | hi_lt
      · have h3 := hc.three_le_length
        rw [show (⟨c.getVert c.length, hy⟩ : ↥(univ : Finset ι)) = ⟨c.getVert 0, mem_univ _⟩ from
          Subtype.ext (by dsimp only; rw [Walk.getVert_length, Walk.getVert_zero]),
          hind 0 (by omega), hstep 0 (by omega)]
      · rw [hind i hi_lt, hstep i hi_lt]
    intro σ hσ; have h0_pos : 0 < c.length := lt_of_lt_of_le (by decide) hc.three_le_length
    rcases cycleGraph_adj_getVert hc hedges h0_pos
        (adj_of_isCompositeCycle hcs hzd hσ ⟨c.getVert 0, mem_univ _⟩) with h1 | h2
    · exact Or.inl (hfwd σ hσ h1)
    · refine Or.inr ?_; have hσi := isCompositeCycle_inv hcs hσ
      rcases cycleGraph_adj_getVert hc hedges h0_pos
          (adj_of_isCompositeCycle hcs hzd hσi ⟨c.getVert 0, mem_univ _⟩) with h1' | h2'
      · rw [← hfwd σ⁻¹ hσi h1', inv_inv]
      · exfalso; refine hno_inv σ hσ ⟨c.getVert 0, mem_univ _⟩ ?_
        rw [show σ ⟨c.getVert 0, mem_univ _⟩ = σ⁻¹ ⟨c.getVert 0, mem_univ _⟩ from
          Subtype.ext (h2.trans h2'.symm)]; simp
  have hne_fr : σf ≠ σf⁻¹ := fun hEq ↦ by
    have h3 := hc.three_le_length
    have hstep2 : (σf (σf ⟨c.getVert 0, mem_univ _⟩)).1 = c.getVert 2 := by
      rw [show σf ⟨c.getVert 0, mem_univ _⟩ = ⟨c.getVert 1, mem_univ _⟩ from
        Subtype.ext (hstep 0 (by omega))]; exact hstep 1 (by omega)
    have hfix : σf (σf ⟨c.getVert 0, mem_univ _⟩) = ⟨c.getVert 0, mem_univ _⟩ := by
      conv_lhs => arg 1; rw [hEq]
      simp
    have := hc.getVert_injOn' (by omega : 2 ≤ c.length - 1) (Nat.zero_le _)
      (hstep2.symm.trans (congrArg Subtype.val hfix)); omega
  obtain ⟨A, hA, hdet⟩ := allowsSingularity_iff.1 hsing
  have hsum : (0 : ℝ) =
      (compositeCycleSign P univ σf : ℝ) * (∏ x : ↥(univ : Finset ι), |A x.1 (σf x).1|) +
      (compositeCycleSign P univ σf⁻¹ : ℝ) * (∏ x : ↥(univ : Finset ι), |A x.1 (σf⁻¹ x).1|) := by
    have hpm := principalMinorSum_eq_sum_compositeCycles hA (Fintype.card ι)
    rw [Matrix.principalMinorSum_card, hdet, ← card_univ, powersetCard_self, sum_singleton] at hpm
    rw [hpm, Finset.sum_eq_add σf σf⁻¹ hne_fr (fun σ _ hne ↦ by
      have hnot : ¬ IsCompositeCycle P univ σ := fun h ↦ (honly σ h).elim hne.1 hne.2
      simp only [hnot, ↓reduceIte]) (fun h ↦ (h (mem_univ _)).elim) (fun h ↦ (h (mem_univ _)).elim)]
    simp only [hσf, hσr, ↓reduceIte]
  have hpos_f : 0 < ∏ x : ↥(univ : Finset ι), |A x.1 (σf x).1| := Finset.prod_pos fun x _ ↦
    abs_pos.2 ((ne_zero_iff_of_mem_qualitativeClass hA _ _).2 (isCompositeCycle_iff.1 hσf x))
  have hpos_r : 0 < ∏ x : ↥(univ : Finset ι), |A x.1 (σf⁻¹ x).1| := Finset.prod_pos fun x _ ↦
    abs_pos.2 ((ne_zero_iff_of_mem_qualitativeClass hA _ _).2 (isCompositeCycle_iff.1 hσr x))
  have hopp : compositeCycleSign P univ σf = -compositeCycleSign P univ σf⁻¹ := by
    rcases SignType.trichotomy (compositeCycleSign P univ σf) with h1 | h1 | h1 <;>
      rcases SignType.trichotomy (compositeCycleSign P univ σf⁻¹) with h2 | h2 | h2 <;>
      first | exact absurd h1 (compositeCycleSign_ne_zero hσf)
            | exact absurd h2 (compositeCycleSign_ne_zero hσr)
            | (simp [h1, h2]; done)
            | (simp only [h1, h2, SignType.coe_one, SignType.coe_neg_one] at hsum; linarith)
  have hmax : maxCompositeCycleLen P = Fintype.card ι :=
    le_antisymm (maxCompositeCycleLen_le_card P) (by simpa using card_le_maxCompositeCycleLen hσf)
  exact not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle
    (by have := hc.three_le_length; omega) hσf hσr (by simp [hmax]) (by simp [hmax]) hopp

/-- **Paper Theorem `nth0.11` (ii)**: A sign-nonsingular odd-order combinatorially symmetric
zero-diagonal cycle sign pattern requires a unique inertia. -/
theorem oddCycleGraph_requiresUniqueInertia_of_isSignNonsingular [Fintype ι]
    {P : Matrix ι ι SignType} (hodd : Odd (Fintype.card ι))
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    (hcyc : IsCycleGraph (underlyingGraph P)) (hns : IsSignNonsingular P) :
    RequiresUniqueInertia P := by
  classical
  obtain ⟨u, c, hc, hlen, hedges⟩ := isCycleGraph_iff.1 hcyc
  have huniq := hasUniqueCycle_of_isCycleGraph hc hlen hedges
  have hsupp_univ : c.support.toFinset = univ := eq_univ_of_card _
    (by rw [(exists_compositeCycle_of_isCycle hc).choose_spec.2.1, hlen])
  have hsub_even : ∀ (S : Finset ι) (σ : Equiv.Perm S),
      S.card < Fintype.card ι → IsCompositeCycle P S σ → Even S.card := fun S σ hSlt hσ ↦ by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ι, v₀ ∉ S := by
      by_contra hall; push Not at hall
      rw [eq_univ_iff_forall.2 hall, card_univ] at hSlt; omega
    have hacyc : (underlyingGraph (subPat P S)).IsAcyclic := fun v c' hc' ↦ by
      let f : underlyingGraph (subPat P S) →g underlyingGraph P :=
        ⟨Subtype.val, fun h ↦ (underlyingGraph_adj_iff P _ _).2
          ⟨Subtype.coe_ne_coe.2 ((underlyingGraph_adj_iff (subPat P S) _ _).1 h).1,
            ((underlyingGraph_adj_iff (subPat P S) _ _).1 h).2⟩⟩
      have heq := (hasUniqueCycle_iff.1 huniq).2 _ (c'.map f) (hc'.map Subtype.val_injective)
      have hv_in : v₀ ∈ (c'.map f).support := List.mem_toFinset.1 (by
        rw [(support_and_length_eq_of_edgeSet_eq (hc'.map Subtype.val_injective) hc heq).1,
          hsupp_univ]; exact mem_univ v₀)
      obtain ⟨x, _, hxv⟩ := List.mem_map.1 (Walk.support_map f c' ▸ hv_in)
      exact hv₀ (hxv ▸ x.2)
    simpa using (isTwoCycleComposite_of_acyclic
      (isCombinatoriallySymmetric_iff.2 fun i j ↦ isCombinatoriallySymmetric_iff.1 hcs i.1 j.1)
      (hasZeroDiag_iff.2 fun i ↦ hasZeroDiag_iff.1 hzd i.1) hacyc
      (isCompositeCycle_permCongr (equivUniv S) (fun _ _ ↦ rfl) hσ)).even_card
  have hzero_re : ∀ B ∈ qualitativeClass P, eigZeroReCount B = 0 := fun B hB ↦ by
    have hcoeff_even : ∀ j > 0, Even j → B.charpoly.coeff j = 0 := fun j hj hev ↦ by
      by_cases hle : j ≤ Fintype.card ι
      · let k := Fintype.card ι - j
        have hk_odd : Odd k := by
          obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hev; exact ⟨a - b, by omega⟩
        rw [show j = Fintype.card ι - k by omega,
          Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum B (by omega),
          principalMinorSum_eq_sum_compositeCycles hB k,
          Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun σ _ ↦ by
            have hnot : ¬ IsCompositeCycle P S σ := fun hcyc' ↦ by
              have hScard := (mem_powersetCard.1 hS).2
              exact (Nat.not_even_iff_odd.2 hk_odd) (hScard ▸ hsub_even S σ (by omega) hcyc')
            simp only [hnot, ↓reduceIte], mul_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)
    have hcoeff0 : B.charpoly.coeff 0 ≠ 0 := by
      have h0 := Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum B le_rfl
      rw [Nat.sub_self, Matrix.principalMinorSum_card] at h0; rw [h0]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (isSignNonsingular_iff.1 hns B hB)
    rw [eigZeroReCount_def, Multiset.countP_eq_zero]; intro z hz hzre
    have hroot : (B.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 :=
      (Polynomial.mem_roots ((Matrix.charpoly_monic B).map (algebraMap ℝ ℂ)).ne_zero).1
        (complexEigs_def B ▸ hz)
    have hre_eval : ((B.charpoly.map (algebraMap ℝ ℂ)).eval z).re = B.charpoly.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range, Complex.re_sum,
        Finset.sum_eq_single 0 (fun j _ hj0 ↦ ?_) (fun h ↦ absurd (mem_range.2 (Nat.succ_pos _)) h)]
      · simp
      · rw [Polynomial.coeff_map, Complex.coe_algebraMap]
        rcases Nat.even_or_odd j with hev | ⟨m, rfl⟩
        · rw [hcoeff_even j (Nat.pos_of_ne_zero hj0) hev]; simp
        · have hz_eq : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hzre]) (by simp)
          rw [hz_eq, mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq,
            show (B.charpoly.coeff (2 * m + 1) : ℂ) *
                ((z.im : ℂ) ^ (2 * m + 1) * ((-1 : ℂ) ^ m * Complex.I)) =
                (((B.charpoly.coeff (2 * m + 1) * z.im ^ (2 * m + 1) * (-1 : ℝ) ^ m : ℝ) : ℂ) *
                  Complex.I) by push_cast; ring,
            Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    exact hcoeff0 (hre_eval.symm.trans (by rw [hroot, Complex.zero_re]))
  exact requiresUniqueInertia_iff_const_eigZeroReCount.2 fun A hA B hB ↦
    (hzero_re A hA).trans (hzero_re B hB).symm

/-- **Paper Theorem `nth0.11` (combined equivalence)**: An odd-order combinatorially symmetric
zero-diagonal cycle sign pattern requires a unique inertia iff it is sign nonsingular. -/
theorem oddCycleGraph_requiresUniqueInertia_iff_isSignNonsingular [Fintype ι]
    {P : Matrix ι ι SignType} (hodd : Odd (Fintype.card ι))
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    (hcyc : IsCycleGraph (underlyingGraph P)) :
    RequiresUniqueInertia P ↔ IsSignNonsingular P :=
  ⟨fun hreq ↦ by_contra fun hnot ↦
    oddCycleGraph_not_requiresUniqueInertia_of_allowsSingularity hodd hcs hzd hcyc
      (allowsSingularity_iff_not_isSignNonsingular.2 hnot) hreq,
   oddCycleGraph_requiresUniqueInertia_of_isSignNonsingular hodd hcs hzd hcyc⟩

end OddCycleGraphs

/-! ### 4. Cycle Graphs (Paper Theorem `xxth3`) -/

section CycleGraphNecessary

variable {ι : Type*}

/-- **Paper Theorem `xxth3` (i)**: A combinatorially symmetric cycle sign pattern with an odd
number of negative edges does not require a unique inertia. -/
theorem cycleGraph_not_requiresUniqueInertia_of_oddNegEdges [Fintype ι]
    {P : Matrix ι ι SignType} (hcs : IsCombinatoriallySymmetric P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle)
    (hlen : c.length = Fintype.card ι) (hodd : Odd (cycleNegEdgeCount P c)) :
    ¬ RequiresUniqueInertia P := by
  classical
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hcard, hopp⟩ := exists_opp_sign_cycle_perms hcs hc hodd
  have hmax : maxCompositeCycleLen P = c.length := le_antisymm
    (hlen ▸ maxCompositeCycleLen_le_card P) (hcard ▸ card_le_maxCompositeCycleLen hσ₁)
  exact not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle
    (by have := hc.three_le_length; omega) hσ₁ hσ₂ (hcard.trans hmax.symm)
    (hcard.trans hmax.symm) hopp

/-- **Paper Theorem `xxth3` (ii)**: A combinatorially symmetric zero-diagonal cycle sign pattern
whose edges are all negative does not require a unique inertia. -/
theorem cycleGraph_not_requiresUniqueInertia_of_allNegEdges [Fintype ι]
    {P : Matrix ι ι SignType} (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle)
    (hlen : c.length = Fintype.card ι)
    (hedges : ∀ v w, (underlyingGraph P).Adj v w ↔ s(v, w) ∈ c.edges)
    (hallneg : CycleAllNegEdges P c) : ¬ RequiresUniqueInertia P := by
  classical
  rcases Nat.even_or_odd c.length with heven | hodd
  · obtain ⟨σ, hσ, hcard, -⟩ := exists_compositeCycle_of_isCycle hc
    have hmax : maxCompositeCycleLen P = c.length + (∅ : Finset ι).card := by
      simp only [card_empty, add_zero]
      exact le_antisymm (hlen ▸ maxCompositeCycleLen_le_card P)
        (hcard ▸ card_le_maxCompositeCycleLen hσ)
    exact not_requiresUniqueInertia_of_allNeg_even_cycle_with_complement
      (hasOnlyEvenCycles_of_uniqueCycle_even hcs hzd
        (hasUniqueCycle_of_isCycleGraph hc hlen hedges) heven)
      hc heven hallneg (τ := (1 : Equiv.Perm (∅ : Finset ι))) (disjoint_empty_right _)
      (isCompositeCycle_iff.2 fun x ↦ nomatch x.2) hmax
  · exact cycleGraph_not_requiresUniqueInertia_of_oddNegEdges hcs hc hlen
      (by rwa [cycleNegEdgeCount_eq_length_of_allNeg hallneg])

/-- **Paper Theorem `xxth3` (iii)**: An even-order combinatorially symmetric zero-diagonal cycle
sign pattern containing a maximal signed path of odd length does not require a unique inertia. -/
theorem cycleGraph_not_requiresUniqueInertia_of_even_oddMaxPath [Fintype ι]
    {P : Matrix ι ι SignType} (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle)
    (hlen : c.length = Fintype.card ι)
    (hedges : ∀ v w, (underlyingGraph P).Adj v w ↔ s(v, w) ∈ c.edges)
    (heven : Even c.length) (hodd : CycleHasOddMaxSignedPath P c) :
    ¬ RequiresUniqueInertia P := by
  classical
  obtain ⟨σ, hσ, hcard, -⟩ := exists_compositeCycle_of_isCycle hc
  have hmax : maxCompositeCycleLen P = c.length := le_antisymm
    (hlen ▸ maxCompositeCycleLen_le_card P) (hcard ▸ card_le_maxCompositeCycleLen hσ)
  obtain ⟨S₁, S₂, σ₁, σ₂, -, -, hneg, hpos, hsum⟩ :=
    exists_cycle_twoCycleComposites_of_oddMaxPath hc heven hodd
  exact not_requiresUniqueInertia_of_twoCycleComposites
    (hasOnlyEvenCycles_of_uniqueCycle_even hcs hzd
      (hasUniqueCycle_of_isCycleGraph hc hlen hedges) heven)
    (by have := hc.three_le_length; omega) hneg hpos (by omega)

/-- **Paper Theorem `xxth3` (combined)**: A combinatorially symmetric zero-diagonal cycle sign
pattern does not require a unique inertia if it has an odd number of negative edges, all negative
edges, or even length with an odd maximal signed path. -/
theorem cycleGraph_not_requiresUniqueInertia [Fintype ι] {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle)
    (hlen : c.length = Fintype.card ι)
    (hedges : ∀ v w, (underlyingGraph P).Adj v w ↔ s(v, w) ∈ c.edges)
    (h : Odd (cycleNegEdgeCount P c) ∨ CycleAllNegEdges P c ∨
      (Even c.length ∧ CycleHasOddMaxSignedPath P c)) : ¬ RequiresUniqueInertia P :=
  h.elim (cycleGraph_not_requiresUniqueInertia_of_oddNegEdges hcs hc hlen) fun h' ↦
    h'.elim (cycleGraph_not_requiresUniqueInertia_of_allNegEdges hcs hzd hc hlen hedges) fun h'' ↦
      cycleGraph_not_requiresUniqueInertia_of_even_oddMaxPath hcs hzd hc hlen hedges h''.1 h''.2

end CycleGraphNecessary

/-! ### 5. Unicyclic Graphs with Even Leaf Distances (Paper Theorem `xxth3.14`) -/

section UnicyclicNecessary

variable {ι : Type*}

private lemma unicyclic_max_outside [Fintype ι] [DecidableEq ι] {P : Matrix ι ι SignType}
    (hirr : IsIrreduciblePattern P) (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (huniq : HasUniqueCycle (underlyingGraph P) c)
    (heven_leaf : ∀ v : ι, IsLeaf (underlyingGraph P) v →
      Even (distToCycle (underlyingGraph P) c v)) :
    ∃ (U : Finset ι) (τ : Equiv.Perm U),
      Disjoint c.support.toFinset U ∧ IsTwoCycleComposite P U τ ∧
      maxCompositeCycleLen P = c.length + U.card := by
  let Pout : Matrix {x : ι // x ∉ c.support} {x : ι // x ∉ c.support} SignType :=
    P.submatrix Subtype.val Subtype.val
  obtain ⟨U', τ', hτ', hcard'⟩ := exists_maxCompositeCycle Pout
  have htc' := isTwoCycleComposite_of_acyclic
    (isCombinatoriallySymmetric_iff.2 fun i j ↦ isCombinatoriallySymmetric_iff.1 hcs i.1 j.1)
    (hasZeroDiag_iff.2 fun i ↦ hasZeroDiag_iff.1 hzd i.1)
    (isAcyclic_submatrix_outside_uniqueCycle huniq) hτ'
  let U : Finset ι := U'.image Subtype.val
  let e : U' ≃ U := Equiv.ofBijective (fun x ↦ ⟨x.1.1, mem_image_of_mem _ x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨U, e.permCongr τ', disjoint_left.2 fun _ hx1 hx2 ↦ by
      obtain ⟨y, _, rfl⟩ := mem_image.1 hx2; exact y.2 (List.mem_toFinset.1 hx1),
    isTwoCycleComposite_permCongr e (fun _ _ ↦ rfl) htc',
    (maxCompositeCycleLen_unicyclic_eq_add hirr hcs hzd huniq heven_leaf).trans
      (by rw [(card_image_of_injective U' Subtype.val_injective).trans hcard'])⟩

/-- **Paper Theorem `xxth3.14` (i)**: A unicyclic sign pattern with even leaf distances whose
unique cycle has an odd number of negative edges does not require a unique inertia. -/
theorem unicyclic_not_requiresUniqueInertia_of_oddNegEdges [Fintype ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (huniq : HasUniqueCycle (underlyingGraph P) c)
    (heven_leaf : ∀ v : ι, IsLeaf (underlyingGraph P) v →
      Even (distToCycle (underlyingGraph P) c v))
    (hodd : Odd (cycleNegEdgeCount P c)) : ¬ RequiresUniqueInertia P := by
  classical
  have hc := (hasUniqueCycle_iff.1 huniq).1
  obtain ⟨U, τ, hdisj, htc, hmax⟩ := unicyclic_max_outside hirr hcs hzd huniq heven_leaf
  have hτ := (isTwoCycleComposite_iff.1 htc).1
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hcard, hopp⟩ := exists_opp_sign_cycle_perms hcs hc hodd
  have hcard_u : (c.support.toFinset ∪ U).card = maxCompositeCycleLen P := by
    rw [card_union_of_disjoint hdisj, hcard, hmax]
  exact not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle
    (by have := hc.three_le_length; omega) (isCompositeCycle_permUnion hdisj hσ₁ hτ)
    (isCompositeCycle_permUnion hdisj hσ₂ hτ) hcard_u hcard_u
    (by rw [compositeCycleSign_permUnion, compositeCycleSign_permUnion, hopp, neg_mul])

/-- **Paper Theorem `xxth3.14` (ii)**: A unicyclic sign pattern with even leaf distances whose
unique cycle has all negative edges does not require a unique inertia. -/
theorem unicyclic_not_requiresUniqueInertia_of_allNegEdges [Fintype ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (huniq : HasUniqueCycle (underlyingGraph P) c)
    (heven_leaf : ∀ v : ι, IsLeaf (underlyingGraph P) v →
      Even (distToCycle (underlyingGraph P) c v))
    (hallneg : CycleAllNegEdges P c) : ¬ RequiresUniqueInertia P := by
  classical
  have hc := (hasUniqueCycle_iff.1 huniq).1
  rcases Nat.even_or_odd c.length with heven | hodd
  · obtain ⟨U, τ, hdisj, htc, hmax⟩ := unicyclic_max_outside hirr hcs hzd huniq heven_leaf
    exact not_requiresUniqueInertia_of_allNeg_even_cycle_with_complement
      (hasOnlyEvenCycles_of_uniqueCycle_even hcs hzd huniq heven) hc heven hallneg hdisj
      (isTwoCycleComposite_iff.1 htc).1 hmax
  · exact unicyclic_not_requiresUniqueInertia_of_oddNegEdges hirr hcs hzd huniq heven_leaf
      (by rwa [cycleNegEdgeCount_eq_length_of_allNeg hallneg])

private lemma split_twoCycleComposite_by_sign {P : Matrix ι ι SignType}
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P) {U : Finset ι} {τ : Equiv.Perm U}
    (htc : IsTwoCycleComposite P U τ) :
    ∃ (U_neg U_pos : Finset ι) (τ_neg : Equiv.Perm U_neg) (τ_pos : Equiv.Perm U_pos),
      U_neg ⊆ U ∧ U_pos ⊆ U ∧ AllTwoCyclesNegEdge P U_neg τ_neg ∧
      AllTwoCyclesPosEdge P U_pos τ_pos ∧ U_neg.card + U_pos.card = U.card := by
  classical
  obtain ⟨hcyc, hinv⟩ := isTwoCycleComposite_iff.1 htc
  let mkSub (sg : SignType) : Finset ι :=
    U.filter fun x ↦ ∃ hx : x ∈ U, edgeSign P x (τ ⟨x, hx⟩).1 = sg
  have hcl : ∀ (sg : SignType) (x : mkSub sg), (τ ⟨x.1, (mem_filter.1 x.2).1⟩).1 ∈ mkSub sg := by
    intro sg x; obtain ⟨hxU, -, hsg⟩ := mem_filter.1 x.2
    exact mem_filter.2 ⟨(τ ⟨x.1, hxU⟩).2, (τ ⟨x.1, hxU⟩).2, by
      rw [(hinv ⟨x.1, hxU⟩).1, edgeSign_comm, hsg]⟩
  let mkPerm (sg : SignType) : Equiv.Perm (mkSub sg) :=
    let f : mkSub sg → mkSub sg := fun x ↦ ⟨(τ ⟨x.1, (mem_filter.1 x.2).1⟩).1, hcl sg x⟩
    (show Function.Involutive f from fun x ↦ Subtype.ext (by
      simpa [f] using congrArg Subtype.val (hinv ⟨x.1, (mem_filter.1 x.2).1⟩).1)).toPerm f
  have hmk : ∀ sg, IsTwoCycleComposite P (mkSub sg) (mkPerm sg) ∧
      ∀ x : mkSub sg, edgeSign P x.1 (mkPerm sg x).1 = sg := fun sg ↦
    ⟨isTwoCycleComposite_iff.2 ⟨isCompositeCycle_iff.2 fun x ↦
        isCompositeCycle_iff.1 hcyc ⟨x.1, (mem_filter.1 x.2).1⟩,
      fun x ↦ ⟨Subtype.ext (by
          simpa [mkPerm] using congrArg Subtype.val (hinv ⟨x.1, (mem_filter.1 x.2).1⟩).1),
        fun h ↦ (hinv ⟨x.1, (mem_filter.1 x.2).1⟩).2 (Subtype.ext
          (show (τ ⟨x.1, (mem_filter.1 x.2).1⟩).1 = x.1 from congrArg Subtype.val h))⟩⟩,
     fun x ↦ (mem_filter.1 x.2).2.choose_spec⟩
  refine ⟨mkSub (-1), mkSub 1, mkPerm (-1), mkPerm 1, filter_subset _ _, filter_subset _ _,
    allTwoCyclesNegEdge_iff.2 (hmk (-1)), allTwoCyclesPosEdge_iff.2 (hmk 1), ?_⟩
  rw [← card_union_of_disjoint (disjoint_left.2 fun x h1 h2 ↦
    absurd ((mem_filter.1 h1).2.choose_spec.symm.trans (mem_filter.1 h2).2.choose_spec)
      (by decide))]
  congr 1; ext x; simp only [mkSub, mem_union, mem_filter]
  refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hxU ↦ ?_⟩
  exact (edgeSign_eq_one_or_neg_one_of_adj (adj_of_isCompositeCycle hcs hzd hcyc ⟨x, hxU⟩)).elim
    (fun h ↦ Or.inr ⟨hxU, hxU, h⟩) (fun h ↦ Or.inl ⟨hxU, hxU, h⟩)

/-- **Paper Theorem `xxth3.14` (iii)**: A unicyclic sign pattern with even leaf distances whose
unique cycle has even length and contains a maximal signed path of odd length does not require a
unique inertia. -/
theorem unicyclic_not_requiresUniqueInertia_of_even_oddMaxPath [Fintype ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (huniq : HasUniqueCycle (underlyingGraph P) c)
    (heven_leaf : ∀ v : ι, IsLeaf (underlyingGraph P) v →
      Even (distToCycle (underlyingGraph P) c v))
    (heven : Even c.length) (hodd : CycleHasOddMaxSignedPath P c) :
    ¬ RequiresUniqueInertia P := by
  classical
  have hc := (hasUniqueCycle_iff.1 huniq).1
  obtain ⟨U, τ, hdisj, htc, hmax⟩ := unicyclic_max_outside hirr hcs hzd huniq heven_leaf
  obtain ⟨U_neg, U_pos, τ_neg, τ_pos, hU_neg_sub, hU_pos_sub, hU_neg, hU_pos, hU_sum⟩ :=
    split_twoCycleComposite_by_sign hcs hzd htc
  obtain ⟨S₁, S₂, σ₁, σ₂, hS₁_sub, hS₂_sub, hS₁_neg, hS₂_pos, hS_sum⟩ :=
    exists_cycle_twoCycleComposites_of_oddMaxPath hc heven hodd
  have hd₁ : Disjoint S₁ U_neg := hdisj.mono hS₁_sub hU_neg_sub
  have hd₂ : Disjoint S₂ U_pos := hdisj.mono hS₂_sub hU_pos_sub
  have hsign_u : ∀ {A B : Finset ι} (hd : Disjoint A B) {σA : Equiv.Perm A} {σB : Equiv.Perm B}
      {sg : SignType}, (∀ x : A, edgeSign P x.1 (σA x).1 = sg) →
      (∀ x : B, edgeSign P x.1 (σB x).1 = sg) →
      ∀ x : (A ∪ B : Finset ι), edgeSign P x.1 (permUnion hd σA σB x).1 = sg := by
    intro A B hd σA σB sg hA hB x
    by_cases hx : x.1 ∈ A
    · change edgeSign P x.1 (permUnion hd _ _ ⟨x.1, mem_union_left _ hx⟩).1 = _
      rw [permUnion_apply_left hd _ _ hx]; exact hA ⟨x.1, hx⟩
    · have hx₂ := (mem_union.1 x.2).resolve_left hx
      change edgeSign P x.1 (permUnion hd _ _ ⟨x.1, mem_union_right _ hx₂⟩).1 = _
      rw [permUnion_apply_right hd _ _ hx₂]; exact hB ⟨x.1, hx₂⟩
  exact not_requiresUniqueInertia_of_twoCycleComposites
    (hasOnlyEvenCycles_of_uniqueCycle_even hcs hzd huniq heven)
    (by have := hc.three_le_length; omega)
    (allTwoCyclesNegEdge_iff.2 ⟨isTwoCycleComposite_permUnion hd₁
        (allTwoCyclesNegEdge_iff.1 hS₁_neg).1 (allTwoCyclesNegEdge_iff.1 hU_neg).1,
      hsign_u hd₁ (allTwoCyclesNegEdge_iff.1 hS₁_neg).2 (allTwoCyclesNegEdge_iff.1 hU_neg).2⟩)
    (allTwoCyclesPosEdge_iff.2 ⟨isTwoCycleComposite_permUnion hd₂
        (allTwoCyclesPosEdge_iff.1 hS₂_pos).1 (allTwoCyclesPosEdge_iff.1 hU_pos).1,
      hsign_u hd₂ (allTwoCyclesPosEdge_iff.1 hS₂_pos).2 (allTwoCyclesPosEdge_iff.1 hU_pos).2⟩)
    (by rw [card_union_of_disjoint hd₁, card_union_of_disjoint hd₂]; omega)

/-- **Paper Theorem `xxth3.14` (combined)**: A unicyclic sign pattern with even leaf distances
does not require a unique inertia if its unique cycle has an odd number of negative edges, all
negative edges, or even length with an odd maximal signed path. -/
theorem unicyclic_not_requiresUniqueInertia [Fintype ι] {P : Matrix ι ι SignType}
    (hirr : IsIrreduciblePattern P) (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    {u : ι} {c : (underlyingGraph P).Walk u u} (huniq : HasUniqueCycle (underlyingGraph P) c)
    (heven_leaf : ∀ v : ι, IsLeaf (underlyingGraph P) v →
      Even (distToCycle (underlyingGraph P) c v))
    (h : Odd (cycleNegEdgeCount P c) ∨ CycleAllNegEdges P c ∨
      (Even c.length ∧ CycleHasOddMaxSignedPath P c)) : ¬ RequiresUniqueInertia P :=
  h.elim (unicyclic_not_requiresUniqueInertia_of_oddNegEdges hirr hcs hzd huniq heven_leaf)
    fun h' ↦ h'.elim
      (unicyclic_not_requiresUniqueInertia_of_allNegEdges hirr hcs hzd huniq heven_leaf)
      fun h'' ↦ unicyclic_not_requiresUniqueInertia_of_even_oddMaxPath hirr hcs hzd huniq
        heven_leaf h''.1 h''.2

end UnicyclicNecessary

/-! ### 6. Leafless Multi-Cycle Graphs with Odd Path-Adjacent Distances (Paper `xxth3.22`) -/

section MultiCycleNecessary

variable {ι : Type*}

private lemma coe_prod_signType {β : Type*} (s : Finset β) (f : β → SignType) :
    ((∏ x ∈ s, f x : SignType) : ℝ) = ∏ x ∈ s, (f x : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ← ih]
    rcases SignType.trichotomy (f a) with h | h | h <;>
      rcases SignType.trichotomy (∏ x ∈ s, f x) with h' | h' | h' <;> simp [h, h']

private lemma blockCycleMatrix_univ_zero_eigs_props {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α SignType} {σ : Equiv.Perm (univ : Finset α)} (hcyc : IsCompositeCycle P univ σ)
    {w : ↥(univ : Finset α) → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_const : ∀ x, w (σ x) = w x)
    (hw_inj : ∀ x y, w x = w y → σ.SameCycle x y) :
    let M := blockCycleMatrix P ∅ 0 univ σ w 0
    ∀ z ∈ complexEigs M, z ≠ 0 ∧ (complexEigs M).count z = 1 ∧ ∃ x, ‖z‖ = w x := by
  classical
  intro M
  have hsub0 : complexEigs ((0 : Matrix α α ℝ).submatrix (Subtype.val : (∅ : Finset α) → α)
      Subtype.val) = 0 := by
    rw [complexEigs_def, Matrix.charpoly, Matrix.det_isEmpty, Polynomial.map_one,
      Polynomial.roots_one]; rfl
  have h0 := blockCycleMatrix_zero_complexEigs (P := P) (T := ∅) (disjoint_empty_left univ) 0 σ w
  rw [card_empty, Nat.sub_zero, card_univ, Nat.sub_self, Multiset.replicate_zero, zero_add,
    hsub0, zero_add] at h0
  intro z hz; rw [show M = blockCycleMatrix P ∅ 0 univ σ w 0 from rfl, h0] at hz
  obtain ⟨q, hq, hzq⟩ := Multiset.mem_bind.1 hz; obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 hq
  have hsimp := blockCycleMatrix_zero_cycle_eigs_simple_and_disjoint (P := P) (T := ∅)
    (disjoint_empty_left univ) 0 hcyc hw_pos hw_const hw_inj
    (fun _ _ hz0 ↦ by rw [hsub0] at hz0; exact nomatch hz0) hO hzq
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (card_pos_of_mem_permOrbits hO)
  have hprod : ∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) =
      ((∏ x ∈ O, P x.1 (σ x).1 : SignType) : ℝ) * (w x₀) ^ O.card := by
    rw [Finset.prod_mul_distrib, mul_comm, coe_prod_signType]; congr 1
    obtain ⟨y, hy⟩ := mem_permOrbits_iff.1 hO
    have hpow : ∀ m : ℕ, w ((σ ^ m) x₀) = w x₀ := fun m ↦ by
      induction m with | zero => rfl | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hw_const, ih]
    rw [Finset.prod_congr rfl (g := fun _ ↦ w x₀) fun x hx ↦ by
      rw [hy] at hx hx₀
      obtain ⟨m, rfl⟩ := ((mem_filter.1 hx₀).2.symm.trans (mem_filter.1 hx).2).exists_nat_pow_eq
      exact hpow m, Finset.prod_const]
  exact ⟨hsimp.1, hsimp.2.2, x₀, roots_X_pow_sub_C_norm (card_pos_of_mem_permOrbits hO)
    (Finset.prod_ne_zero_iff.2 fun x _ ↦ isCompositeCycle_iff.1 hcyc x) (hw_pos x₀)
    (by simpa only [hprod, Complex.ofReal_mul, Complex.ofReal_pow] using hzq)⟩

private lemma blockCycleMatrix_zero_permUnion_complexEigs [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι SignType) {S U : Finset ι} (hdisj : Disjoint S U)
    (σ : Equiv.Perm S) (τ : Equiv.Perm U) (wS : S → ℝ) (wU : U → ℝ) :
    let w : ↥(S ∪ U : Finset ι) → ℝ := fun x ↦
      if hx : x.1 ∈ S then wS ⟨x.1, hx⟩ else wU ⟨x.1, (mem_union.1 x.2).resolve_left hx⟩
    complexEigs (blockCycleMatrix P ∅ 0 (S ∪ U) (permUnion hdisj σ τ) w 0) =
      complexEigs (blockCycleMatrix (subPat P S) ∅ 0 univ
        ((equivUniv S).permCongr σ) (fun x ↦ wS x.1) 0) +
      complexEigs (blockCycleMatrix (subPat P U) ∅ 0 univ
        ((equivUniv U).permCongr τ) (fun x ↦ wU x.1) 0) +
      Multiset.replicate (Fintype.card ι - S.card - U.card) 0 := by
  intro w; set M := blockCycleMatrix P ∅ 0 (S ∪ U) (permUnion hdisj σ τ) w 0
  rw [blockDiag_complexEigs_eq_add (T := S) fun i hi j hj ↦ by
    have hne : (permUnion hdisj σ τ ⟨i, mem_union_left U hi⟩).1 ≠ j := by
      rw [permUnion_apply_left hdisj σ τ hi]; exact fun h ↦ hj (h ▸ (σ ⟨i, hi⟩).2)
    simp [M, blockCycleMatrix_def, mem_union_left U hi, hne]]
  have hS_mat : M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) =
      blockCycleMatrix (subPat P S) ∅ 0 univ ((equivUniv S).permCongr σ) (fun x ↦ wS x.1) 0 := by
    ext i j
    simp only [Matrix.submatrix_apply, M, blockCycleMatrix_def, notMem_empty, false_and, ↓reduceIte,
      mem_union_left U i.2, ↓reduceDIte, mem_univ, zero_mul, subPat]
    have hEq : (permUnion hdisj σ τ ⟨i.1, mem_union_left U i.2⟩).1 = j.1 ↔
        (((equivUniv S).permCongr σ) ⟨i, mem_univ i⟩).1 = j := by
      rw [permUnion_apply_left hdisj σ τ i.2]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    by_cases h : (((equivUniv S).permCongr σ) ⟨i, mem_univ i⟩).1 = j
    · simp only [h, hEq.2 h, ↓reduceIte, w, i.2, ↓reduceDIte]
    · simp only [h, mt hEq.1 h, ↓reduceIte]
  rw [hS_mat]; set Sc : Finset ι := univ \ S
  set M_Sc := M.submatrix (Subtype.val : ↥Sc → ι) (Subtype.val : ↥Sc → ι)
  let U' : Finset ↥Sc := univ.filter fun x : ↥Sc ↦ x.1 ∈ U
  rw [blockDiag_complexEigs_eq_add (M := M_Sc) (T := U') fun i hi j hj ↦ by
    have hiU : i.1 ∈ U := (mem_filter.1 hi).2
    have hne : (permUnion hdisj σ τ ⟨i.1, mem_union_right S hiU⟩).1 ≠ j.1 := by
      rw [permUnion_apply_right hdisj σ τ hiU]
      exact fun h ↦ hj (mem_filter.2 ⟨mem_univ j, h ▸ (τ ⟨i.1, hiU⟩).2⟩)
    simp [M_Sc, M, blockCycleMatrix_def, mem_union_right S hiU, hne]]
  let eU' : ↥U' ≃ U :=
    { toFun := fun x ↦ ⟨x.1.1, (mem_filter.1 x.2).2⟩
      invFun := fun x ↦ ⟨⟨x.1, mem_sdiff.2 ⟨mem_univ x.1, disjoint_right.1 hdisj x.2⟩⟩,
        mem_filter.2 ⟨mem_univ _, x.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hU_eigs : complexEigs (M_Sc.submatrix (Subtype.val : ↥U' → ↥Sc) Subtype.val) =
      complexEigs (blockCycleMatrix (subPat P U) ∅ 0 univ
        ((equivUniv U).permCongr τ) (fun x ↦ wU x.1) 0) := by
    rw [← complexEigs_reindex eU']; congr 1; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M_Sc, M, blockCycleMatrix_def,
      notMem_empty, false_and, ↓reduceIte, mem_univ, ↓reduceDIte, zero_mul, eU',
      Equiv.coe_fn_symm_mk, mem_union_right S i.2, subPat]
    have hEq : (permUnion hdisj σ τ ⟨i.1, mem_union_right S i.2⟩).1 = j.1 ↔
        (((equivUniv U).permCongr τ) ⟨i, mem_univ i⟩).1 = j := by
      rw [permUnion_apply_right hdisj σ τ i.2]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    by_cases h : (((equivUniv U).permCongr τ) ⟨i, mem_univ i⟩).1 = j
    · simp only [h, hEq.2 h, ↓reduceIte, w, disjoint_right.1 hdisj i.2, ↓reduceDIte]
    · simp only [h, mt hEq.1 h, ↓reduceIte]
  have hrem_zero : M_Sc.submatrix (Subtype.val : ↥(univ \ U' : Finset ↥Sc) → ↥Sc)
      (Subtype.val : ↥(univ \ U' : Finset ↥Sc) → ↥Sc) = 0 := Matrix.ext fun i j ↦ by
    have hiS : i.1.1 ∉ S := (mem_sdiff.1 i.1.2).2
    have hiU : i.1.1 ∉ U := fun h ↦ (mem_sdiff.1 i.2).2 (mem_filter.2 ⟨mem_univ _, h⟩)
    change M i.1.1 j.1.1 = 0; simp [M, blockCycleMatrix_def, hiS, hiU]
  have hrem_eigs : complexEigs (M_Sc.submatrix (Subtype.val : ↥(univ \ U' : Finset ↥Sc) → ↥Sc)
      (Subtype.val : ↥(univ \ U' : Finset ↥Sc) → ↥Sc)) =
      Multiset.replicate (Fintype.card ι - S.card - U.card) 0 := by
    have hcard_rem : Fintype.card ↥(univ \ U' : Finset ↥Sc) = Fintype.card ι - S.card - U.card := by
      have hU'c : U'.card = U.card := by simpa [Fintype.card_coe] using Fintype.card_congr eU'
      simp [Sc, Fintype.card_coe, hU'c]
    rw [hrem_zero, complexEigs_def, Matrix.charpoly, Matrix.charmatrix, map_zero, sub_zero,
      Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, card_univ, hcard_rem,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.roots_X_pow, Multiset.nsmul_singleton]
  rw [hU_eigs, hrem_eigs, add_assoc]

/-- **Paper Theorem `xxth3.22` (i)**: A leafless irreducible combinatorially symmetric sign pattern
with odd distances between path-adjacent cycles containing a cycle with an odd number of negative
edges does not require a unique inertia. -/
theorem multiCycle_not_requiresUniqueInertia_of_oddNegEdges [Fintype ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P) (hnoleaf : ∀ v : ι, ¬ IsLeaf (underlyingGraph P) v)
    (hodd_dist : ∀ (u₁ u₂ : ι) (c₁ : (underlyingGraph P).Walk u₁ u₁)
      (c₂ : (underlyingGraph P).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph P) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph P) c₁ c₂))
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle)
    (hodd : Odd (cycleNegEdgeCount P c)) : ¬ RequiresUniqueInertia P := by
  classical
  obtain ⟨U, τ, hdisj, hunion, hτ⟩ :=
    exists_spanning_compositeCycle_containing_cycle hirr hcs hnoleaf hodd_dist c hc
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, -, hopp⟩ := exists_opp_sign_cycle_perms hcs hc hodd
  have hmax : maxCompositeCycleLen P = Fintype.card ι :=
    maxCompositeCycleLen_eq_card_of_odd_pathAdjacent hirr hcs hnoleaf hodd_dist ⟨u, c, hc⟩
  have hcard_u : (c.support.toFinset ∪ U).card = maxCompositeCycleLen P := by
    rw [union_comm, hunion, card_univ, hmax]
  exact not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle
    (by have := hc.three_le_length; have hle := card_le_univ c.support.toFinset
        rw [(exists_compositeCycle_of_isCycle hc).choose_spec.2.1] at hle; omega)
    (isCompositeCycle_permUnion hdisj.symm hσ₁ hτ) (isCompositeCycle_permUnion hdisj.symm hσ₂ hτ)
    hcard_u hcard_u
    (by rw [compositeCycleSign_permUnion, compositeCycleSign_permUnion, hopp, neg_mul])

/-- **Paper Theorem `xxth3.22` (ii)**: A leafless irreducible combinatorially symmetric
zero-diagonal sign pattern with odd distances between path-adjacent cycles, all cycles even, and a
cycle whose edges are all negative does not require a unique inertia. -/
theorem multiCycle_not_requiresUniqueInertia_of_allNegEdges [Fintype ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    (hnoleaf : ∀ v : ι, ¬ IsLeaf (underlyingGraph P) v)
    (hodd_dist : ∀ (u₁ u₂ : ι) (c₁ : (underlyingGraph P).Walk u₁ u₁)
      (c₂ : (underlyingGraph P).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph P) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph P) c₁ c₂))
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle)
    (heven_all : ∀ (v : ι) (c' : (underlyingGraph P).Walk v v), c'.IsCycle → Even c'.length)
    (hallneg : CycleAllNegEdges P c) : ¬ RequiresUniqueInertia P := by
  classical
  obtain ⟨U, τ, hdisj, hunion, hτ⟩ :=
    exists_spanning_compositeCycle_containing_cycle hirr hcs hnoleaf hodd_dist c hc
  have hmax : maxCompositeCycleLen P = c.length + U.card := by
    rw [maxCompositeCycleLen_eq_card_of_odd_pathAdjacent hirr hcs hnoleaf hodd_dist ⟨u, c, hc⟩,
      ← card_univ, ← hunion, card_union_of_disjoint hdisj,
      (exists_compositeCycle_of_isCycle hc).choose_spec.2.1, add_comm]
  exact not_requiresUniqueInertia_of_allNeg_even_cycle_with_complement
    ((hasOnlyEvenCycles_iff_forall_isCycle_even hcs hzd).2 heven_all) hc (heven_all u c hc)
    hallneg hdisj.symm hτ hmax

/-- **Paper Theorem `xxth3.22` (iii)**: A leafless irreducible combinatorially symmetric
zero-diagonal sign pattern with odd distances between path-adjacent cycles, all cycles even, and a
cycle containing a maximal signed path of odd length does not require a unique inertia. -/
theorem multiCycle_not_requiresUniqueInertia_of_oddMaxPath [Fintype ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    (hnoleaf : ∀ v : ι, ¬ IsLeaf (underlyingGraph P) v)
    (hodd_dist : ∀ (u₁ u₂ : ι) (c₁ : (underlyingGraph P).Walk u₁ u₁)
      (c₂ : (underlyingGraph P).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph P) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph P) c₁ c₂))
    {u : ι} {c : (underlyingGraph P).Walk u u} (hc : c.IsCycle)
    (heven_all : ∀ (v : ι) (c' : (underlyingGraph P).Walk v v), c'.IsCycle → Even c'.length)
    (hodd : CycleHasOddMaxSignedPath P c) : ¬ RequiresUniqueInertia P := by
  classical
  have hEven := (hasOnlyEvenCycles_iff_forall_isCycle_even hcs hzd).2 heven_all
  obtain ⟨S₁, S₂, σ₁, σ₂, hS₁_sub, hS₂_sub, hS₁_neg, hS₂_pos, hS_sum⟩ :=
    exists_cycle_twoCycleComposites_of_oddMaxPath hc (heven_all u c hc) hodd
  obtain ⟨U, τ, hdisjU, hunion, hτ⟩ :=
    exists_spanning_compositeCycle_containing_cycle hirr hcs hnoleaf hodd_dist c hc
  have hU_card : c.length + U.card = Fintype.card ι := by
    rw [← card_univ, ← hunion, card_union_of_disjoint hdisjU,
      (exists_compositeCycle_of_isCycle hc).choose_spec.2.1, add_comm]
  have hd₁ : Disjoint S₁ U := hdisjU.symm.mono_left hS₁_sub
  have hd₂ : Disjoint S₂ U := hdisjU.symm.mono_left hS₂_sub
  obtain ⟨wU, hwU_gt, hwU_const, hwU_inj⟩ := exists_orbit_const_weights τ 0
  have hwU_pos : ∀ x : U, 0 < wU x := fun x ↦ lt_of_le_of_lt (le_max_left 0 0) (hwU_gt x)
  let R_U : ℝ := 1 + ∑ x : U, wU x
  have hwU_lt : ∀ x : U, wU x < R_U := fun x ↦ by
    have hle := Finset.single_le_sum (fun y _ ↦ (hwU_pos y).le) (mem_univ x); linarith
  obtain ⟨w₁', hw₁'_gt, hw₁'_const, hw₁'_inj⟩ := exists_orbit_const_weights σ₁ R_U
  have hw₁'_gtR : ∀ x : S₁, R_U < w₁' x := fun x ↦ lt_of_le_of_lt (le_max_right 0 R_U) (hw₁'_gt x)
  have hw₁'_pos : ∀ x : S₁, 0 < w₁' x := fun x ↦ lt_of_le_of_lt (le_max_left 0 R_U) (hw₁'_gt x)
  let w₁ : ↥(S₁ ∪ U : Finset ι) → ℝ := fun x ↦
    if hx : x.1 ∈ S₁ then w₁' ⟨x.1, hx⟩ else wU ⟨x.1, (mem_union.1 x.2).resolve_left hx⟩
  let w₂ : ↥(S₂ ∪ U : Finset ι) → ℝ := fun x ↦
    if hx : x.1 ∈ S₂ then 1 else wU ⟨x.1, (mem_union.1 x.2).resolve_left hx⟩
  let M₁ : ℝ → Matrix ι ι ℝ := fun ε ↦ blockCycleMatrix P ∅ 0 (S₁ ∪ U) (permUnion hd₁ σ₁ τ) w₁ ε
  let M₂ : ℝ → Matrix ι ι ℝ := fun ε ↦ blockCycleMatrix P ∅ 0 (S₂ ∪ U) (permUnion hd₂ σ₂ τ) w₂ ε
  have hM₁_mem : ∀ ε, 0 < ε → M₁ ε ∈ qualitativeClass P := fun _ hε ↦
    blockCycleMatrix_mem_qualitativeClass (fun _ h ↦ (notMem_empty _ h).elim) _
      (fun x ↦ by dsimp [w₁]; split_ifs <;> [exact hw₁'_pos _; exact hwU_pos _]) hε
  have hM₂_mem : ∀ ε, 0 < ε → M₂ ε ∈ qualitativeClass P := fun _ hε ↦
    blockCycleMatrix_mem_qualitativeClass (fun _ h ↦ (notMem_empty _ h).elim) _
      (fun x ↦ by dsimp [w₂]; split_ifs <;> [exact zero_lt_one; exact hwU_pos _]) hε
  let M_S₁ := blockCycleMatrix (subPat P S₁) ∅ 0 univ
    ((equivUniv S₁).permCongr σ₁) (fun x ↦ w₁' x.1) 0
  let M_S₂ := blockCycleMatrix (subPat P S₂) ∅ 0 univ ((equivUniv S₂).permCongr σ₂) (fun _ ↦ 1) 0
  let M_U := blockCycleMatrix (subPat P U) ∅ 0 univ ((equivUniv U).permCongr τ) (fun x ↦ wU x.1) 0
  have hM₁_0 := blockCycleMatrix_zero_permUnion_complexEigs P hd₁ σ₁ τ w₁' wU
  have hM₂_0 := blockCycleMatrix_zero_permUnion_complexEigs P hd₂ σ₂ τ (fun _ ↦ 1) wU
  have hS₁_neg' : AllTwoCyclesNegEdge (subPat P S₁) univ ((equivUniv S₁).permCongr σ₁) :=
    allTwoCyclesNegEdge_iff.2 ⟨isTwoCycleComposite_permCongr (equivUniv S₁) (fun _ _ ↦ rfl)
      (allTwoCyclesNegEdge_iff.1 hS₁_neg).1, fun x ↦ by
        rw [equivUniv_permCongr_val, edgeSign_subPat]
        exact (allTwoCyclesNegEdge_iff.1 hS₁_neg).2 _⟩
  have hS₂_pos' : AllTwoCyclesPosEdge (subPat P S₂) univ ((equivUniv S₂).permCongr σ₂) :=
    allTwoCyclesPosEdge_iff.2 ⟨isTwoCycleComposite_permCongr (equivUniv S₂) (fun _ _ ↦ rfl)
      (allTwoCyclesPosEdge_iff.1 hS₂_pos).1, fun x ↦ by
        rw [equivUniv_permCongr_val, edgeSign_subPat]
        exact (allTwoCyclesPosEdge_iff.1 hS₂_pos).2 _⟩
  have hS₁_props := blockCycleMatrix_univ_zero_eigs_props
    (isTwoCycleComposite_iff.1 (allTwoCyclesNegEdge_iff.1 hS₁_neg').1).1
    (fun x ↦ hw₁'_pos x.1) (fun x ↦ hw₁'_const x.1)
    (fun x y h ↦ equivUniv_sameCycle_of (hw₁'_inj x.1 y.1 h))
  have hU_props := blockCycleMatrix_univ_zero_eigs_props
    (isCompositeCycle_permCongr (Q := subPat P U) (equivUniv U) (fun _ _ ↦ rfl) hτ)
    (fun x ↦ hwU_pos x.1) (fun x ↦ hwU_const x.1)
    (fun x y h ↦ equivUniv_sameCycle_of (hwU_inj x.1 y.1 h))
  have hS₁_re0 : ∀ z ∈ complexEigs M_S₁, z.re = 0 := by
    obtain ⟨S_im₁, hS₁c, hS₁p⟩ := blockCycleMatrix_zero_twoCycle_neg_eigs hS₁_neg'
      (fun x ↦ hw₁'_pos x.1) (fun x ↦ hw₁'_const x.1)
      (fun x y h ↦ equivUniv_sameCycle_of (hw₁'_inj x.1 y.1 h))
    have hEq := multiset_eq_val_of_card_and_count_one
      (by rw [card_complexEigs, hS₁c, card_univ]) (fun z hz ↦ (hS₁p z hz).2.2)
    exact fun z hz ↦ (hS₁p z (by rwa [← hEq] at hz)).1
  have hdisj_eigs : ∀ z, z ∈ complexEigs M_S₁ → z ∉ complexEigs M_U := fun z h1 h2 ↦ by
    obtain ⟨-, -, x₁, hx₁⟩ := hS₁_props z h1; obtain ⟨-, -, x₂, hx₂⟩ := hU_props z h2
    linarith [hw₁'_gtR x₁.1, hwU_lt x₂.1]
  let S_im : Finset ℂ := (complexEigs M_S₁).toFinset ∪
    ((complexEigs M_U).toFinset.filter fun z : ℂ ↦ z.re = 0)
  have hS_im_props : ∀ z ∈ S_im, z.re = 0 ∧ z ≠ 0 ∧ (complexEigs (M₁ 0)).count z = 1 :=
    fun z hz ↦ (mem_union.1 hz).elim
      (fun h1 ↦ by
        have hz1 := Multiset.mem_toFinset.1 h1; obtain ⟨hnz, hcnt, -⟩ := hS₁_props z hz1
        refine ⟨hS₁_re0 z hz1, hnz, ?_⟩
        change (complexEigs (blockCycleMatrix P ∅ 0 (S₁ ∪ U) (permUnion hd₁ σ₁ τ) w₁ 0)).count z = 1
        rw [hM₁_0, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
          ite_eq_right_iff.2 fun h ↦ absurd h.symm hnz,
          Multiset.count_eq_zero.2 (hdisj_eigs z hz1), add_zero, add_zero]; exact hcnt)
      (fun h2 ↦ by
        obtain ⟨hzU, hre⟩ := mem_filter.1 h2
        have hzU' := Multiset.mem_toFinset.1 hzU; obtain ⟨hnz, hcnt, -⟩ := hU_props z hzU'
        refine ⟨hre, hnz, ?_⟩
        change (complexEigs (blockCycleMatrix P ∅ 0 (S₁ ∪ U) (permUnion hd₁ σ₁ τ) w₁ 0)).count z = 1
        rw [hM₁_0, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
          ite_eq_right_iff.2 fun h ↦ absurd h.symm hnz,
          Multiset.count_eq_zero.2 (fun h ↦ hdisj_eigs z h hzU'), zero_add, add_zero]; exact hcnt)
  have hS_im_card : S_im.card = S₁.card + eigZeroReCount M_U := by
    rw [card_union_of_disjoint (disjoint_left.2 fun z h1 h2 ↦
        hdisj_eigs z (Multiset.mem_toFinset.1 h1) (Multiset.mem_toFinset.1 (mem_filter.1 h2).1)),
      Multiset.toFinset_card_of_nodup (nodup_of_mem_count_le_one fun z h ↦ (hS₁_props z h).2.1.le),
      card_complexEigs, Fintype.card_coe,
      card_toFinset_filter_eq_countP (nodup_of_mem_count_le_one fun z h ↦ (hU_props z h).2.1.le),
      eigZeroReCount_def]
  obtain ⟨δ₁, hδ₁, hM₁_bd⟩ := eventually_eigZeroReCount_ge_of_simple_pureImag (M := M₁) (t₀ := 0)
    (c₀ := 0) (S_im := S_im)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P ∅ 0 (S₁ ∪ U) (permUnion hd₁ σ₁ τ) w₁
      i j).continuousAt)
    hS_im_props (eventually_nhdsWithin_of_forall fun ε hε ↦
      hEven.count_neg_complexEigs (hM₁_mem ε (Set.mem_Ioi.1 hε)))
    (eventually_nhdsWithin_of_forall fun _ _ ↦ Nat.zero_le _)
  have hA₁_bd := hM₁_bd (δ₁ / 2) ⟨half_pos hδ₁, by linarith⟩
  have hS₂_nz : eigPosCount M_S₂ + eigNegCount M_S₂ = S₂.card := by
    simpa [M_S₂] using blockCycleMatrix_zero_twoCycle_pos_eigs hS₂_pos'
      (fun _ ↦ zero_lt_one) (fun _ ↦ rfl)
  have hcp : ∀ (p : ℂ → Prop) [DecidablePred p], ¬ p 0 →
      (complexEigs (M₂ 0)).countP p = (complexEigs M_S₂).countP p + (complexEigs M_U).countP p :=
    fun p _ hp0 ↦ by
      change (complexEigs (blockCycleMatrix P ∅ 0 (S₂ ∪ U) (permUnion hd₂ σ₂ τ) w₂ 0)).countP p = _
      have hrep : (Multiset.replicate (Fintype.card ι - S₂.card - U.card) (0 : ℂ)).countP p = 0 :=
        Multiset.countP_eq_zero.2 fun z hz ↦ by rwa [Multiset.eq_of_mem_replicate hz]
      rw [hM₂_0, Multiset.countP_add, Multiset.countP_add, hrep, add_zero]
  have hpos : eigPosCount (M₂ 0) = eigPosCount M_S₂ + eigPosCount M_U := by
    simpa [eigPosCount_def] using hcp (fun z : ℂ ↦ 0 < z.re) (by simp)
  have hneg : eigNegCount (M₂ 0) = eigNegCount M_S₂ + eigNegCount M_U := by
    simpa [eigNegCount_def] using hcp (fun z : ℂ ↦ z.re < 0) (by simp)
  obtain ⟨ε₂, hε₂_pos, hA₂_bd⟩ := exists_pos_nonZeroRe_ge (M := M₂)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P ∅ 0 (S₂ ∪ U) (permUnion hd₂ σ₂ τ) w₂
      i j).continuousAt)
  have hU_tot : eigPosCount M_U + eigNegCount M_U + eigZeroReCount M_U = U.card := by
    simpa [Fintype.card_coe] using eigPosCount_add_eigNegCount_add_eigZeroReCount M_U
  exact not_requiresUniqueInertia_of_add_gt (hM₁_mem _ (half_pos hδ₁)) (hM₂_mem _ hε₂_pos)
    (by omega)

/-- **Paper Theorem `xxth3.22` (combined)**: Let `P` be an irreducible combinatorially symmetric
zero-diagonal sign pattern whose underlying graph `G` has no leaf and odd distance between every
pair of path-adjacent cycles. Then `P` does not require a unique inertia if:
(i) `G` has a cycle with an odd number of negative edges; or
(ii) all cycles in `G` have even length and `G` has a cycle with all edges negative; or
(iii) all cycles in `G` have even length and `G` has a cycle containing an odd maximal signed path.
-/
theorem multiCycle_not_requiresUniqueInertia [Fintype ι] {P : Matrix ι ι SignType}
    (hirr : IsIrreduciblePattern P) (hcs : IsCombinatoriallySymmetric P) (hzd : HasZeroDiag P)
    (hnoleaf : ∀ v : ι, ¬ IsLeaf (underlyingGraph P) v)
    (hodd_dist : ∀ (u₁ u₂ : ι) (c₁ : (underlyingGraph P).Walk u₁ u₁)
      (c₂ : (underlyingGraph P).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph P) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph P) c₁ c₂))
    (h : (∃ (u : ι) (c : (underlyingGraph P).Walk u u),
          c.IsCycle ∧ Odd (cycleNegEdgeCount P c)) ∨
      ((∀ (v : ι) (c' : (underlyingGraph P).Walk v v), c'.IsCycle → Even c'.length) ∧
        ∃ (u : ι) (c : (underlyingGraph P).Walk u u), c.IsCycle ∧ CycleAllNegEdges P c) ∨
      ((∀ (v : ι) (c' : (underlyingGraph P).Walk v v), c'.IsCycle → Even c'.length) ∧
        ∃ (u : ι) (c : (underlyingGraph P).Walk u u),
          c.IsCycle ∧ CycleHasOddMaxSignedPath P c)) : ¬ RequiresUniqueInertia P := by
  rcases h with ⟨u, c, hc, hodd⟩ | ⟨heven_all, u, c, hc, hallneg⟩ | ⟨heven_all, u, c, hc, hodd⟩
  · exact multiCycle_not_requiresUniqueInertia_of_oddNegEdges hirr hcs hnoleaf hodd_dist hc hodd
  · exact multiCycle_not_requiresUniqueInertia_of_allNegEdges hirr hcs hzd hnoleaf hodd_dist hc
      heven_all hallneg
  · exact multiCycle_not_requiresUniqueInertia_of_oddMaxPath hirr hcs hzd hnoleaf hodd_dist hc
      heven_all hodd

end MultiCycleNecessary

end Papers.arxiv_2508_21509
