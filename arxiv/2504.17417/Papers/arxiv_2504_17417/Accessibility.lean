module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs

import Papers.arxiv_2504_17417.Hosoe
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Input-Accessibility, First-Order Heterogeneous Complements, and Advantage Index Formula

This module formalizes Section III.B (Lemma 1 and Proposition 1) and Section IV.C (Lemma 3)
of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining Structural Network
Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417`), together with the
shared input-accessibility preservation theorem for extended networks:

1. **Input-accessibility preservation** (`ExtendedNetwork.isInputAccessible_of_masks`):
   if `net` is input-accessible and every interconnection and input block of `ext` has full
   local mask (`interMask = true` and `inMask = true`), then `(ext.toStructuredSystem net)`
   is input-accessible.
2. **Necessity of input-accessibility (Lemma 1)**
   (`FirstOrderNetwork.isInputAccessible_of_isStructurallyOutputControllable`):
   any structurally output controllable extended system over `net` forces `net` to be
   input-accessible, via a block-triangular reachability partition between accessible and
   inaccessible state nodes.
3. **First-order heterogeneous complement (Proposition 1 and Lemma 3)**:
   `firstOrderHeteroComplement` assigns first-order heterogeneous local dynamics precisely to
   vertices outside a vertex-disjoint cover `Z`, yielding structural controllability and
   structural output controllability when `Z` maximizes cover size
   (`exists_firstOrder_hetero_isStructurallyOutputControllable`), and establishing the exact
   minimum count formula `FirstOrderNetwork.minFirstOrderHeteroCount_eq`
   (`S = |V| - max |Z|`) and `advantageDelta_eq_of_isInputAccessible` (`Δ = (|V| - max |Z|) - Ŝ`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_17417.ExtendedNetwork.isInputAccessible_of_masks`
- `Papers.arxiv_2504_17417.FirstOrderNetwork` (with
  `isInputAccessible_of_isStructurallyOutputControllable`,
  `exists_firstOrder_hetero_isStructurallyOutputControllable`,
  `exists_higherOrder_hetero_isStructurallyOutputControllable`, and
  `minFirstOrderHeteroCount_eq`)
- `Papers.arxiv_2504_17417.firstOrderHeteroComplement`
- `Papers.arxiv_2504_17417.advantageDelta_eq_of_isInputAccessible`

## Source correspondence

- Section III.B, Lemma 1 (`paper.tex:188–215`):
  `FirstOrderNetwork.isInputAccessible_of_isStructurallyOutputControllable`.
- Section III.B, Proposition 1 (`paper.tex:234–236`):
  `FirstOrderNetwork.exists_firstOrder_hetero_isStructurallyOutputControllable`.
- Section IV.C, Lemma 3 (`paper.tex:366–372`):
  `firstOrderHeteroComplement`, `FirstOrderNetwork.minFirstOrderHeteroCount_eq`,
  `advantageDelta_eq_of_isInputAccessible`.
-/

public section

namespace Papers.arxiv_2504_17417

/-! ### 1. Digraph Helpers and Input-Accessibility Preservation -/

section AccessibilityPreservation

private lemma firstOrder_adj_inr_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (s : U) (i : V) :
    net.systemDigraph.Adj (.inr s) (.inl i) ↔ net.inputAdj s i = true :=
  Iff.rfl

private lemma firstOrder_adj_inl_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (i j : V) :
    net.systemDigraph.Adj (.inl i) (.inl j) ↔ j ≠ i ∧ net.adj i j = true := by
  change (decide (j ≠ i) && net.adj i j) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq]

private lemma ext_adj_inr_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (s : U) (q : ExtState ext.subsysDim) :
    (ext.systemDigraph net).Adj (.inr s) (.inl q) ↔
      net.inputAdj s q.1 = true ∧ ext.inMask q.1 s q.2 = true := by
  change (net.inputAdj s q.1 && ext.inMask q.1 s q.2) = true ↔ _
  rw [Bool.and_eq_true]

private lemma ext_adj_inl_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (p q : ExtState ext.subsysDim) :
    (ext.systemDigraph net).Adj (.inl p) (.inl q) ↔
      (if h : q.1 = p.1 then
        ext.isHetero q.1 = true ∧ ext.intraMask q.1 q.2 (h ▸ p.2) = true
      else
        net.adj p.1 q.1 = true ∧ ext.interMask q.1 p.1 q.2 p.2 = true) := by
  change (if h : q.1 = p.1 then
      ext.isHetero q.1 && ext.intraMask q.1 q.2 (h ▸ p.2)
    else
      net.adj p.1 q.1 && ext.interMask q.1 p.1 q.2 p.2) = true ↔ _
  split_ifs with h <;> simp only [Bool.and_eq_true]

private lemma allPaths_eq_append {V U : Type*} (C : StemCycleCover V U) :
    C.allPaths = C.stems ++ C.cycles :=
  rfl

private lemma isChain_and_ne_of_nodup {α : Type*} {r : α → α → Prop} {l : List α}
    (hnd : l.Nodup) (hch : l.IsChain r) : l.IsChain (fun a b ↦ r a b ∧ a ≠ b) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b bs =>
      rw [List.isChain_cons_cons] at hch
      have hne : a ≠ b := fun h ↦ (h ▸ (List.nodup_cons.mp hnd).1) List.mem_cons_self
      exact List.isChain_cons_cons.mpr ⟨⟨hch.1, hne⟩, ih (List.nodup_cons.mp hnd).2 hch.2⟩

/-- If `net` is input-accessible and every off-diagonal block mask `ext.interMask` and input mask
`ext.inMask` is identically `true`, then `(ext.toStructuredSystem net)` is input-accessible. -/
theorem ExtendedNetwork.isInputAccessible_of_masks {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (ext : ExtendedNetwork V U) (hacc : net.IsInputAccessible)
    (hinter : ∀ i j r c, ext.interMask i j r c = true)
    (hin : ∀ i s r, ext.inMask i s r = true) :
    (ext.toStructuredSystem net).IsInputAccessible := by
  intro ⟨v, r⟩
  obtain ⟨S, hS_stem, hS_last⟩ := hacc v
  obtain ⟨u, xs, hxs_ne, hxs_nd, rfl⟩ := IsStem.eq_inr_cons_map_inl hS_stem
  have hxs_last : xs.getLast hxs_ne = v := by
    have hmap_ne : xs.map (Sum.inl : V → SystemNode V U) ≠ [] := by simp [hxs_ne]
    rw [List.getLast?_cons_of_ne_nil hmap_ne, List.getLast?_map,
      List.getLast?_eq_some_getLast hxs_ne] at hS_last
    exact Sum.inl.inj (Option.some.inj hS_last)
  let lift : V → ExtState ext.subsysDim := fun x ↦
    if hx : x = v then ⟨v, hx ▸ r⟩ else ⟨x, ⟨0, Nat.succ_pos _⟩⟩
  have hlift_fst (x : V) : (lift x).1 = x := by
    dsimp [lift]; split_ifs with hx <;> [exact hx.symm; rfl]
  have hlift_inj : Function.Injective lift := fun x y h ↦ by
    simpa [hlift_fst] using congrArg Sigma.fst h
  let S' : List (SystemNode (ExtState ext.subsysDim) U) :=
    .inr u :: xs.map (fun a ↦ Sum.inl (lift a))
  have hS'_nd : S'.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hxs_nd.map (Sum.inl_injective.comp hlift_inj)⟩
    rintro hmem; obtain ⟨_, _, ⟨⟩⟩ := List.mem_map.mp hmem
  have hS'_ch : S'.IsChain (ext.systemDigraph net).Adj := by
    cases xs with
    | nil => exact (hxs_ne rfl).elim
    | cons x₀ xrest =>
      have hS_ch := hS_stem.1.isChain
      rw [List.map_cons, List.isChain_cons_cons] at hS_ch
      have hS'_head : (ext.systemDigraph net).Adj (.inr u) (.inl (lift x₀)) := by
        rw [ext_adj_inr_inl]
        refine ⟨?_, hin _ _ _⟩
        rw [hlift_fst, ← firstOrder_adj_inr_inl]
        exact hS_ch.1
      have hnd_step := isChain_and_ne_of_nodup hxs_nd ((List.isChain_map Sum.inl).mp hS_ch.2)
      have htail_ch :
          ((x₀ :: xrest).map (fun a ↦ (Sum.inl (lift a) :
            SystemNode (ExtState ext.subsysDim) U))).IsChain (ext.systemDigraph net).Adj := by
        rw [List.isChain_map]
        refine hnd_step.imp fun a b ⟨hadj, hne⟩ ↦ ?_
        rw [ext_adj_inl_inl, dite_eq_right (by rw [hlift_fst, hlift_fst]; exact hne.symm)]
        refine ⟨?_, hinter _ _ _ _⟩
        rw [hlift_fst, hlift_fst]
        exact ((firstOrder_adj_inl_inl a b).mp hadj).2
      dsimp only [S']
      rw [List.map_cons, List.isChain_cons_cons]
      exact ⟨hS'_head, htail_ch⟩
  have hS'_last : S'.getLast? = some (.inl ⟨v, r⟩) := by
    have hmap_ne' : xs.map (fun a : V ↦ (Sum.inl (lift a) : SystemNode _ U)) ≠ [] := by
      simp [hxs_ne]
    rw [List.getLast?_cons_of_ne_nil hmap_ne', List.getLast?_map,
      List.getLast?_eq_some_getLast hxs_ne, hxs_last]
    have hlv : lift v = ⟨v, r⟩ := by simp [lift]
    simp [hlv]
  exact ⟨S', ⟨⟨List.cons_ne_nil _ _, hS'_nd, hS'_ch⟩, ⟨u, rfl⟩, ⟨⟨v, r⟩, hS'_last⟩⟩, hS'_last⟩

end AccessibilityPreservation

/-! ### 2. Necessity of Input-Accessibility (Lemma 1) -/

section NecessityOfAccessibility

private lemma prefix_isStem_of_isStem {V U P : Type*} {sys : StructuredSystem V U P}
    {S : List (SystemNode V U)} (hS : IsStem sys.systemDigraph S)
    {k : ℕ} (hk : 2 ≤ k) (hklen : k ≤ S.length) : IsStem sys.systemDigraph (S.take k) := by
  obtain ⟨u, xs, _, _, rfl⟩ := IsStem.eq_inr_cons_map_inl hS
  cases k with
  | zero => omega
  | succ k' =>
    have hk'len : k' ≤ xs.length := by simpa using hklen
    let ys := xs.take k'
    have hys_ne : ys ≠ [] := by
      intro hy
      have hlen := congrArg List.length hy
      change (xs.take k').length = 0 at hlen
      rw [List.length_take, Nat.min_eq_left hk'len] at hlen
      omega
    have htake_eq : (.inr u :: xs.map Sum.inl).take (k' + 1) = .inr u :: ys.map Sum.inl := by
      simp [ys, List.take_succ_cons, List.map_take]
    have hpath : sys.systemDigraph.IsDirectedPath (.inr u :: ys.map Sum.inl) :=
      ⟨List.cons_ne_nil _ _, htake_eq ▸ hS.1.nodup.sublist (List.take_sublist _ _),
        htake_eq ▸ hS.1.isChain.take _⟩
    have hlast : (.inr u :: ys.map Sum.inl).getLast? = some (.inl (ys.getLast hys_ne)) := by
      have hne' : ys.map (Sum.inl : V → SystemNode V U) ≠ [] := by simp [hys_ne]
      rw [List.getLast?_cons_of_ne_nil hne', List.getLast?_map,
        List.getLast?_eq_some_getLast hys_ne]
      rfl
    exact htake_eq ▸ ⟨hpath, ⟨u, rfl⟩, ⟨ys.getLast hys_ne, hlast⟩⟩

private lemma inaccessible_no_input_edge {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {i : V}
    (hni : ¬ ∃ S, IsStem net.systemDigraph S ∧ S.getLast? = some (.inl i)) (s : U) :
    net.inputAdj s i = false := by
  by_contra htrue
  have ht : net.inputAdj s i = true := Bool.eq_true_of_not_eq_false htrue
  refine hni ⟨[.inr s, .inl i], ⟨⟨List.cons_ne_nil _ _, by simp, ?_⟩, ⟨s, rfl⟩, ⟨i, rfl⟩⟩, rfl⟩
  exact List.isChain_cons_cons.mpr ⟨(firstOrder_adj_inr_inl s i).mpr ht, List.isChain_singleton _⟩

private lemma inaccessible_no_edge_from_accessible {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {j i : V}
    (hj : ∃ S, IsStem net.systemDigraph S ∧ S.getLast? = some (.inl j))
    (hni : ¬ ∃ S, IsStem net.systemDigraph S ∧ S.getLast? = some (.inl i)) :
    net.adj j i = false := by
  by_contra htrue
  have ht : net.adj j i = true := Bool.eq_true_of_not_eq_false htrue
  by_cases hji : j = i
  · exact hni (hji ▸ hj)
  · obtain ⟨S, hS_stem, hS_last⟩ := hj
    have hadj : net.systemDigraph.Adj (.inl j) (.inl i) :=
      (firstOrder_adj_inl_inl j i).mpr ⟨Ne.symm hji, ht⟩
    by_cases himem : .inl i ∈ S
    · obtain ⟨u, xs, _, _, rfl⟩ := IsStem.eq_inr_cons_map_inl hS_stem
      have hixs : i ∈ xs := by
        rcases List.mem_cons.mp himem with h | h
        · cases h
        · exact (List.mem_map_of_injective Sum.inl_injective).mp h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hixs
      let S' : List (SystemNode V U) := (.inr u :: xs.map Sum.inl).take (k + 2)
      have hS' := prefix_isStem_of_isStem hS_stem (k := k + 2) (by omega) (by simp; omega)
      have htk : S' = .inr u :: (xs.take (k + 1)).map Sum.inl := by
        simp [S', List.take_succ_cons, List.map_take]
      have hne_tk : xs.take (k + 1) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        change (xs.take (k + 1)).length = 0 at hlen
        rw [List.length_take, Nat.min_eq_left (by omega)] at hlen
        omega
      have hne' : (xs.take (k + 1)).map (Sum.inl : V → SystemNode V U) ≠ [] :=
        fun h ↦ hne_tk (List.map_eq_nil_iff.mp h)
      have hS'_last : S'.getLast? = some (.inl xs[k]) := by
        rw [htk, List.getLast?_cons_of_ne_nil hne', List.getLast?_map,
          List.getLast?_eq_some_getLast hne_tk, List.getLast_eq_getElem]
        simp [List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ xs.length)]
      exact hni ⟨S', hS', hS'_last⟩
    · let S' := S ++ [.inl i]
      have hS'_nd : S'.Nodup :=
        List.nodup_append.mpr ⟨hS_stem.1.nodup, List.nodup_singleton _, fun a ha b hb h ↦ by
          rw [List.mem_singleton] at hb; subst hb h; exact himem ha⟩
      have hS'_ch : S'.IsChain net.systemDigraph.Adj := by
        rw [List.isChain_append]
        refine ⟨hS_stem.1.isChain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        rw [hS_last] at hx; rw [List.head?_singleton] at hy
        exact Option.some.inj hx ▸ Option.some.inj hy ▸ hadj
      obtain ⟨u, hu⟩ := hS_stem.2.1
      have hS'_head : S'.head? = some (.inr u) := by
        rw [List.head?_append_of_ne_nil _ hS_stem.1.ne_nil, hu]
      have hS'_last : S'.getLast? = some (.inl i) :=
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
      exact hni ⟨S', ⟨⟨by simp [S'], hS'_nd, hS'_ch⟩, ⟨u, hS'_head⟩, ⟨i, hS'_last⟩⟩, hS'_last⟩

/-- **Lemma 1** (`paper.tex:188–215`): if an extended network `(net, ext)` is structurally output
controllable, then the underlying first-order network `net` is input-accessible. -/
theorem FirstOrderNetwork.isInputAccessible_of_isStructurallyOutputControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (hout : ext.IsStructurallyOutputControllable net) : net.IsInputAccessible := by
  by_contra hnot
  change ¬ net.toStructuredSystem.IsInputAccessible at hnot
  rw [StructuredSystem.isInputAccessible_def] at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  let Acc (v : V) : Prop := ∃ S : List (SystemNode V U),
    IsStem net.systemDigraph S ∧ S.getLast? = some (.inl v)
  have hv₀_na : ¬ Acc v₀ := fun ⟨S, hS, hlast⟩ ↦ hv₀ S hS hlast
  obtain ⟨A, B, C, ⟨hAB, hC⟩, hout_ctrl⟩ := hout
  have hpowB : ∀ (t : ℕ) (q : ExtState ext.subsysDim) (s : U), ¬ Acc q.1 → (A ^ t * B) q s = 0 := by
    intro t
    induction t with
    | zero =>
      intro q s hna
      rw [pow_zero, Matrix.one_mul]
      refine hAB.2 q s ?_
      change (net.inputAdj s q.1 && ext.inMask q.1 s q.2) = false
      rw [inaccessible_no_input_edge hna s, Bool.false_and]
    | succ t ih =>
      intro q s hna
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hpa : Acc p.1
      · have hA0 : A q p = 0 := by
          refine hAB.1 q p ?_
          change (if h : q.1 = p.1 then
              ext.isHetero q.1 && ext.intraMask q.1 q.2 (h ▸ p.2)
            else
              net.adj p.1 q.1 && ext.interMask q.1 p.1 q.2 p.2) = false
          have hne : q.1 ≠ p.1 := fun heq ↦ hna (heq ▸ hpa)
          rw [dite_eq_right (fun h ↦ (hne h).elim),
            inaccessible_no_edge_from_accessible hpa hna, Bool.false_and]
        rw [hA0, zero_mul]
      · rw [ih p s hpa, mul_zero]
  have hrow0 : ∀ col : Fin (Fintype.card (ExtState ext.subsysDim)) × U,
      outputControllabilityMatrix A B C v₀ col = 0 := by
    rintro ⟨t, s⟩
    rw [outputControllabilityMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hqv : v₀ = q.1
    · rw [hpowB t.1 q s (hqv ▸ hv₀_na), mul_zero]
    · have hC0 : C v₀ q = 0 := by
        have hCv := hC v₀
        have hspec_eq : (ext.toStructuredSystem net).cSpec v₀ =
            if ext.subsysDim v₀ = 0 then
              OutputRowSpec.fixed fun q ↦ if v₀ = q.1 then 1 else 0
            else
              OutputRowSpec.structured fun q ↦ decide (v₀ = q.1) := rfl
        rw [hspec_eq] at hCv
        by_cases h0 : ext.subsysDim v₀ = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)] at hCv
          rw [hCv q]
          exact ite_eq_right_iff.mpr (fun h ↦ (hqv h).elim)
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)] at hCv
          exact hCv q (decide_eq_false hqv)
      rw [hC0, zero_mul]
  rw [isOutputControllable_iff, ← Matrix.mulVec_surjective_iff_rank_eq_card] at hout_ctrl
  obtain ⟨x, hx⟩ := hout_ctrl (fun _ ↦ 1)
  have hx0 : Matrix.mulVec (outputControllabilityMatrix A B C) x v₀ = 0 := by
    simp [Matrix.mulVec, dotProduct, hrow0]
  have hx1 : Matrix.mulVec (outputControllabilityMatrix A B C) x v₀ = 1 := congrFun hx v₀
  linarith

end NecessityOfAccessibility

/-! ### 3. First-Order Heterogeneous Complement (Proposition 1 and Lemma 3) -/

section FirstOrderHeteroComplement

/-- First-order heterogeneous complement of a state subset `Z : Finset V`: every subsystem stays
first-order (`subsysDim := 0`), nodes in `V \ Z` are endowed with heterogeneous internal dynamics
(`isHetero := true`), and all interconnection and input masks are unrestricted. -/
@[expose] def firstOrderHeteroComplement {V U : Type*} (_net : FirstOrderNetwork V U)
    (Z : Finset V) [DecidablePred (· ∈ Z)] : ExtendedNetwork V U where
  subsysDim := fun _ ↦ 0
  isHetero := fun i ↦ decide (i ∉ Z)
  intraMask := fun _ _ _ ↦ true
  interMask := fun _ _ _ _ ↦ true
  inMask := fun _ _ _ ↦ true

@[simp]
theorem firstOrderHeteroComplement_subsysDim {V U : Type*} (net : FirstOrderNetwork V U)
    (Z : Finset V) [DecidablePred (· ∈ Z)] (i : V) :
    (firstOrderHeteroComplement net Z).subsysDim i = 0 := rfl

@[simp]
theorem firstOrderHeteroComplement_isHetero {V U : Type*} (net : FirstOrderNetwork V U)
    (Z : Finset V) [DecidablePred (· ∈ Z)] (i : V) :
    (firstOrderHeteroComplement net Z).isHetero i = decide (i ∉ Z) := rfl

@[simp]
theorem firstOrderHeteroComplement_intraMask {V U : Type*} (net : FirstOrderNetwork V U)
    (Z : Finset V) [DecidablePred (· ∈ Z)] (i : V) (r c : Fin 1) :
    (firstOrderHeteroComplement net Z).intraMask i r c = true := rfl

@[simp]
theorem firstOrderHeteroComplement_interMask {V U : Type*} (net : FirstOrderNetwork V U)
    (Z : Finset V) [DecidablePred (· ∈ Z)] (i j : V) (r c : Fin 1) :
    (firstOrderHeteroComplement net Z).interMask i j r c = true := rfl

@[simp]
theorem firstOrderHeteroComplement_inMask {V U : Type*} (net : FirstOrderNetwork V U)
    (Z : Finset V) [DecidablePred (· ∈ Z)] (i : V) (s : U) (r : Fin 1) :
    (firstOrderHeteroComplement net Z).inMask i s r = true := rfl

theorem firstOrderHeteroComplement_isAllFirstOrder {V U : Type*} (net : FirstOrderNetwork V U)
    (Z : Finset V) [DecidablePred (· ∈ Z)] :
    (firstOrderHeteroComplement net Z).IsAllFirstOrder := fun _ ↦ rfl

theorem firstOrderHeteroComplement_hasFullHeteroBlocks {V U : Type*}
    (net : FirstOrderNetwork V U) (Z : Finset V) [DecidablePred (· ∈ Z)] :
    (firstOrderHeteroComplement net Z).HasFullHeteroBlocks := fun _ _ _ _ ↦ rfl

theorem firstOrderHeteroComplement_heteroCount {V U : Type*} [Fintype V]
    (net : FirstOrderNetwork V U) (Z : Finset V) [DecidablePred (· ∈ Z)] :
    (firstOrderHeteroComplement net Z).heteroCount = Fintype.card V - Z.card := by
  classical
  have hfilt : (Finset.univ.filter fun i : V ↦
      (firstOrderHeteroComplement net Z).isHetero i = true) = Finset.univ \ Z := by
    ext i; simp
  change (Finset.univ.filter fun i : V ↦
    (firstOrderHeteroComplement net Z).isHetero i = true).card = _
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]

private lemma liftNode_adj {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (Z : Finset V) [DecidablePred (· ∈ Z)]
    {w₁ w₂ : SystemNode V U} (hadj : net.systemDigraph.Adj w₁ w₂) :
    let ext := firstOrderHeteroComplement net Z
    let lf := Sum.map (fun v : V ↦ (⟨v, 0⟩ : ExtState ext.subsysDim)) (id : U → U)
    (ext.systemDigraph net).Adj (lf w₁) (lf w₂) := by
  cases w₁ with
  | inr s =>
    cases w₂ with
    | inr t => exact (net.toStructuredSystem.systemDigraph_not_adj_inr _ t hadj).elim
    | inl j =>
      change ((firstOrderHeteroComplement net Z).systemDigraph net).Adj (.inr s) (.inl ⟨j, 0⟩)
      rw [ext_adj_inr_inl]
      exact ⟨(firstOrder_adj_inr_inl s j).mp hadj, rfl⟩
  | inl i =>
    cases w₂ with
    | inr t => exact (net.toStructuredSystem.systemDigraph_not_adj_inr _ t hadj).elim
    | inl j =>
      change ((firstOrderHeteroComplement net Z).systemDigraph net).Adj (.inl ⟨i, 0⟩) (.inl ⟨j, 0⟩)
      have ha := (firstOrder_adj_inl_inl i j).mp hadj
      rw [ext_adj_inl_inl, dite_eq_right (fun h ↦ (ha.1 h).elim)]
      exact ⟨ha.2, rfl⟩

private lemma firstOrderHeteroComplement_isStructurallyControllable_of_max
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible)
    {Z : Finset V} [DecidablePred (· ∈ Z)]
    (hZcov : net.toStructuredSystem.IsDisjointCoverable Z)
    (hZcard : Z.card = net.toStructuredSystem.maxDisjointCoverSize) :
    (firstOrderHeteroComplement net Z).IsStructurallyControllable net := by
  classical
  let ext := firstOrderHeteroComplement net Z
  obtain ⟨C, hval, hdisj, hcov⟩ := hZcov
  have hmem_Z : ∀ P ∈ C.allPaths, ∀ v : V, Sum.inl v ∈ P → v ∈ Z := by
    intro P hP v hvP
    by_contra hnv
    have hcov' : C.CoversSet (insert v Z) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwZ
      · exact ⟨P, hP, hvP⟩
      · exact hcov w hwZ
    have hle := net.toStructuredSystem.card_le_maxDisjointCoverSize ⟨C, hval, hdisj, hcov'⟩
    rw [Finset.card_insert_of_notMem hnv, hZcard] at hle
    omega
  let f : V → ExtState ext.subsysDim := fun v ↦ ⟨v, 0⟩
  let lf : SystemNode V U → SystemNode (ExtState ext.subsysDim) U := Sum.map f id
  have hfinj : Function.Injective f := fun x y h ↦ congrArg Sigma.fst h
  have hlfinj : Function.Injective lf := Sum.map_injective.mpr ⟨hfinj, Function.injective_id⟩
  let outZ : Finset V := Finset.univ.filter fun v ↦ v ∉ Z
  let selfLoops : List (List (SystemNode (ExtState ext.subsysDim) U)) :=
    outZ.toList.map fun v ↦ [.inl (f v)]
  let C' : StemCycleCover (ExtState ext.subsysDim) U :=
    ⟨C.stems.map (List.map lf), C.cycles.map (List.map lf) ++ selfLoops⟩
  have hC'_val : C'.IsValidIn (ext.systemDigraph net) := by
    refine ⟨fun S' hS' ↦ ?_, fun Q' hQ' ↦ ?_⟩
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS'
      obtain ⟨hpath, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hval.1 S hS
      refine ⟨⟨by simp [hpath.ne_nil], hpath.nodup.map hlfinj,
        (List.isChain_map _).mpr (hpath.isChain.imp fun _ _ h ↦ liftNode_adj Z h)⟩,
        ⟨u, by rw [List.head?_map, hu]; rfl⟩, ⟨f v, by rw [List.getLast?_map, hv]; rfl⟩⟩
    · rcases List.mem_append.mp hQ' with hQ₁ | hQ₂
      · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hQ₁
        have hQc := hval.2 Q hQ
        refine ⟨by simp [hQc.ne_nil], hQc.nodup.map hlfinj,
          (List.isChain_map _).mpr (hQc.isChain.imp fun _ _ h ↦ liftNode_adj Z h), ?_⟩
        rw [List.getLast_map, List.head_map]; exact liftNode_adj Z hQc.adj_getLast_head
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hQ₂
        have hnv : v ∉ Z := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
        refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, ?_⟩
        rw [List.getLast_singleton, List.head_singleton, ext_adj_inl_inl, dite_eq_left rfl]
        exact ⟨by simp [ext, f, hnv], rfl⟩
  have hC'_disj : C'.IsVertexDisjoint := by
    change (C.stems.map (List.map lf) ++ (C.cycles.map (List.map lf) ++ selfLoops)).Pairwise
      List.Disjoint
    rw [← List.append_assoc, List.pairwise_append]
    have hdisj_orig : (C.allPaths.map (List.map lf)).Pairwise List.Disjoint := by
      refine List.pairwise_map.mpr (hdisj.imp fun h _ ha hb ↦ ?_)
      obtain ⟨x, hx, heq1⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, heq2⟩ := List.mem_map.mp hb
      exact h hx (hlfinj (heq1.trans heq2.symm) ▸ hy)
    have hdisj_orig' :
        (C.stems.map (List.map lf) ++ C.cycles.map (List.map lf)).Pairwise List.Disjoint := by
      rw [allPaths_eq_append, List.map_append] at hdisj_orig
      exact hdisj_orig
    refine ⟨hdisj_orig', ?_, ?_⟩
    · refine List.pairwise_map.mpr (outZ.nodup_toList.imp fun hne _ ha hb ↦ ?_)
      rw [List.mem_singleton] at ha hb
      exact hne (hfinj (Sum.inl.inj (ha.symm.trans hb)))
    · intro P' hP' Q' hQ' w hwP' hwQ'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hQ'
      rw [List.mem_singleton] at hwQ'; subst hwQ'
      have hnv : v ∉ Z := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
      have hP'_all : P' ∈ C.allPaths.map (List.map lf) := by
        rw [allPaths_eq_append, List.map_append]
        exact hP'
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'_all
      obtain ⟨x, hxP, hxv⟩ := List.mem_map.mp hwP'
      cases x with
      | inr _ => cases hxv
      | inl y => exact hnv (hfinj (Sum.inl.inj hxv) ▸ hmem_Z P hP y hxP)
  have hC'_cov : C'.CoversAllStates := by
    intro ⟨v, r⟩
    have hr0 : r = 0 := Fin.eq_zero r
    subst hr0
    by_cases hvZ : v ∈ Z
    · obtain ⟨P, hP, hvP⟩ := hcov v hvZ
      rcases List.mem_append.mp hP with hS | hQ
      · exact ⟨P.map lf, List.mem_append_left _ (List.mem_map.mpr ⟨P, hS, rfl⟩),
          List.mem_map.mpr ⟨.inl v, hvP, rfl⟩⟩
      · exact ⟨P.map lf, List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨P, hQ, rfl⟩)), List.mem_map.mpr ⟨.inl v, hvP, rfl⟩⟩
    · have hv_out : v ∈ outZ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvZ⟩
      exact ⟨[.inl (f v)], List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv_out, rfl⟩)), List.mem_singleton_self _⟩
  have hacc_ext : (ext.toStructuredSystem net).IsInputAccessible :=
    ext.isInputAccessible_of_masks hacc (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ((ext.toStructuredSystem net).isStructurallyControllable_iff_exists_cover hacc_ext).mpr
    ⟨C', hC'_val, hC'_disj, hC'_cov⟩

/-- **Proposition 1** (`paper.tex:234–236`): if `net` is input-accessible, then there exists a
first-order extended network with heterogeneous local dynamics that is structurally output
controllable. -/
theorem FirstOrderNetwork.exists_firstOrder_hetero_isStructurallyOutputControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible) :
    ∃ ext : ExtendedNetwork V U,
      ext.IsAllFirstOrder ∧ ext.HasFullHeteroBlocks ∧ ext.IsStructurallyOutputControllable net := by
  classical
  obtain ⟨Z, hZcov, hZcard⟩ := net.toStructuredSystem.exists_disjointCoverable_card_eq
  exact ⟨firstOrderHeteroComplement net Z,
    firstOrderHeteroComplement_isAllFirstOrder net Z,
    firstOrderHeteroComplement_hasFullHeteroBlocks net Z,
    ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable
      (firstOrderHeteroComplement_isStructurallyControllable_of_max hacc hZcov hZcard)⟩

/-- **Section III.B higher-order remark** (`paper.tex:238`): if `net` is input-accessible, then for
every local order `d + 1 > 1` (`1 ≤ d`), there exists an extended network of uniform subsystem
order `d + 1` with full heterogeneous internal dynamics that is structurally controllable and
structurally output controllable. -/
theorem FirstOrderNetwork.exists_higherOrder_hetero_isStructurallyOutputControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible) {d : ℕ} (hd : 1 ≤ d) :
    ∃ ext : ExtendedNetwork V U,
      (∀ i : V, 1 < ext.order i ∧ ext.order i = d + 1) ∧
      (∀ i : V, ext.isHetero i = true) ∧
      ext.HasFullHeteroBlocks ∧
      ext.IsStructurallyControllable net ∧
      ext.IsStructurallyOutputControllable net := by
  classical
  let ext : ExtendedNetwork V U :=
    { subsysDim := fun _ ↦ d
      isHetero := fun _ ↦ true
      intraMask := fun _ _ _ ↦ true
      interMask := fun _ _ _ _ ↦ true
      inMask := fun _ _ _ ↦ true }
  let allStates : Finset (ExtState ext.subsysDim) := Finset.univ
  let loops : List (List (SystemNode (ExtState ext.subsysDim) U)) :=
    allStates.toList.map fun q ↦ [.inl q]
  let C : StemCycleCover (ExtState ext.subsysDim) U := ⟨[], loops⟩
  have hval : C.IsValidIn (ext.systemDigraph net) := by
    refine ⟨?_, fun Q hQ ↦ ?_⟩
    · intro _ h; cases h
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hQ
    refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, ?_⟩
    rw [List.getLast_singleton, List.head_singleton, ext_adj_inl_inl, dite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  have hdisj : C.IsVertexDisjoint := by
    change ([] ++ loops).Pairwise List.Disjoint
    rw [List.nil_append]
    refine List.pairwise_map.mpr (allStates.nodup_toList.imp fun hne _ ha hb ↦ ?_)
    rw [List.mem_singleton] at ha hb
    exact hne (Sum.inl.inj (ha.symm.trans hb))
  have hcov : C.CoversAllStates := fun q ↦
    ⟨[.inl q], List.mem_append_right _ (List.mem_map.mpr
      ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩), List.mem_singleton_self _⟩
  have hacc_ext : (ext.toStructuredSystem net).IsInputAccessible :=
    ext.isInputAccessible_of_masks hacc (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hctrl : ext.IsStructurallyControllable net :=
    ((ext.toStructuredSystem net).isStructurallyControllable_iff_exists_cover hacc_ext).mpr
      ⟨C, hval, hdisj, hcov⟩
  exact ⟨ext, fun _ ↦ ⟨by change 1 < d + 1; omega, rfl⟩, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    hctrl, ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable hctrl⟩

private lemma fst_injective_of_allFirstOrder {V U : Type*} {ext : ExtendedNetwork V U}
    (hfo : ext.IsAllFirstOrder) :
    Function.Injective (Sigma.fst : ExtState ext.subsysDim → V) := by
  intro ⟨v₁, r₁⟩ ⟨v₂, r₂⟩ heq
  dsimp at heq; subst heq
  have h0 : ext.subsysDim v₁ = 0 := hfo v₁
  have h1 : r₁.1 < 1 := by simpa [h0] using r₁.isLt
  have h2 : r₂.1 < 1 := by simpa [h0] using r₂.isLt
  have hr1 : r₁.1 = 0 := by omega
  have hr2 : r₂.1 = 0 := by omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (hr1.trans hr2.symm)))

private lemma projNode_adj {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (hfo : ext.IsAllFirstOrder) {w₁ w₂ : SystemNode (ExtState ext.subsysDim) U}
    (hne : w₁ ≠ w₂) (hadj : (ext.systemDigraph net).Adj w₁ w₂) :
    net.systemDigraph.Adj (Sum.map Sigma.fst id w₁) (Sum.map Sigma.fst id w₂) := by
  cases w₁ with
  | inr s =>
    cases w₂ with
    | inr t => exact ((ext.toStructuredSystem net).systemDigraph_not_adj_inr _ t hadj).elim
    | inl q₂ =>
      rw [ext_adj_inr_inl] at hadj
      exact (firstOrder_adj_inr_inl s q₂.1).mpr hadj.1
  | inl q₁ =>
    cases w₂ with
    | inr t => exact ((ext.toStructuredSystem net).systemDigraph_not_adj_inr _ t hadj).elim
    | inl q₂ =>
      have hne' : q₁.1 ≠ q₂.1 := fun h ↦
        hne (congrArg Sum.inl (fst_injective_of_allFirstOrder hfo h))
      rw [ext_adj_inl_inl, dite_eq_right hne'.symm] at hadj
      exact (firstOrder_adj_inl_inl q₁.1 q₂.1).mpr ⟨hne'.symm, hadj.1⟩

private lemma card_sub_maxDisjointCoverSize_le_of_allFirstOrder
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (hfo : ext.IsAllFirstOrder) (hout : ext.IsStructurallyOutputControllable net) :
    Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize ≤ ext.heteroCount := by
  classical
  have hle_dc : Fintype.card V ≤ (ext.toStructuredSystem net).genericControllabilityDim :=
    ExtendedNetwork.card_le_genericControllabilityDim_of_isStructurallyOutputControllable hout
  have hle_max := (ext.toStructuredSystem net).genericControllabilityDim_le_maxDisjointCoverSize
  obtain ⟨Z_ext, ⟨C_ext, hval, hdisj, hcov⟩, hZcard⟩ :=
    (ext.toStructuredSystem net).exists_disjointCoverable_card_eq
  let p : SystemNode (ExtState ext.subsysDim) U → SystemNode V U := Sum.map Sigma.fst id
  have hpinj : Function.Injective p :=
    Sum.map_injective.mpr ⟨fst_injective_of_allFirstOrder hfo, Function.injective_id⟩
  let C_proj : StemCycleCover V U :=
    ⟨C_ext.stems.map (List.map p),
      (C_ext.cycles.filter (fun Q ↦ decide (2 ≤ Q.length))).map (List.map p)⟩
  have hCproj_val : C_proj.IsValidIn net.systemDigraph := by
    refine ⟨fun S hS ↦ ?_, fun Q hQ ↦ ?_⟩
    · obtain ⟨S₀, hS₀, rfl⟩ := List.mem_map.mp hS
      obtain ⟨hpath, ⟨u, hu⟩, ⟨q, hq⟩⟩ := hval.1 S₀ hS₀
      exact ⟨⟨by simp [hpath.ne_nil], hpath.nodup.map hpinj,
        (List.isChain_map p).mpr
          ((isChain_and_ne_of_nodup hpath.nodup hpath.isChain).imp fun _ _ ⟨h, hne⟩ ↦
            projNode_adj hfo hne h)⟩,
        ⟨u, by rw [List.head?_map, hu]; rfl⟩, ⟨q.1, by rw [List.getLast?_map, hq]; rfl⟩⟩
    · obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ
      rw [List.mem_filter, decide_eq_true_eq] at hQ₀
      have hQc := hval.2 Q₀ hQ₀.1
      have hlen2 : 2 ≤ Q₀.length := hQ₀.2
      have hlast_ne_head : Q₀.getLast hQc.ne_nil ≠ Q₀.head hQc.ne_nil := by
        intro heq
        rw [List.getLast_eq_getElem hQc.ne_nil, List.head_eq_getElem_zero hQc.ne_nil] at heq
        have hidx := (List.nodup_iff_injective_getElem.mp hQc.nodup)
          (a₁ := ⟨Q₀.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
        have h0 : Q₀.length - 1 = 0 := Fin.mk.inj hidx
        omega
      refine ⟨by simp [hQc.ne_nil], hQc.nodup.map hpinj,
        (List.isChain_map p).mpr
          ((isChain_and_ne_of_nodup hQc.nodup hQc.isChain).imp fun _ _ ⟨h, hne⟩ ↦
            projNode_adj hfo hne h), ?_⟩
      rw [List.getLast_map, List.head_map]
      exact projNode_adj hfo hlast_ne_head hQc.adj_getLast_head
  have hCproj_disj : C_proj.IsVertexDisjoint := by
    let allSub := C_ext.stems ++ C_ext.cycles.filter (fun Q ↦ decide (2 ≤ Q.length))
    have hpw_sub : allSub.Pairwise List.Disjoint :=
      hdisj.sublist (List.Sublist.append (List.Sublist.refl _) List.filter_sublist)
    have hpw_proj : (allSub.map (List.map p)).Pairwise List.Disjoint := by
      refine List.pairwise_map.mpr (hpw_sub.imp fun h _ ha hb ↦ ?_)
      obtain ⟨x, hx, heq1⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, heq2⟩ := List.mem_map.mp hb
      exact h hx (hpinj (heq1.trans heq2.symm) ▸ hy)
    change (C_proj.stems ++ C_proj.cycles).Pairwise List.Disjoint
    simpa [C_proj, allSub, List.map_append] using hpw_proj
  let H : Finset V := Finset.univ.filter fun i : V ↦ ext.isHetero i = true
  let Z_proj : Finset V := Z_ext.image Sigma.fst \ H
  have hCproj_cov : C_proj.CoversSet Z_proj := by
    intro v hv
    obtain ⟨hv_img, hv_notH⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨q, hqZ, rfl⟩ := Finset.mem_image.mp hv_img
    obtain ⟨P, hP, hqP⟩ := hcov q hqZ
    rcases List.mem_append.mp hP with hS | hQ
    · exact ⟨P.map p, List.mem_append_left _ (List.mem_map.mpr ⟨P, hS, rfl⟩),
        List.mem_map.mpr ⟨.inl q, hqP, rfl⟩⟩
    · have hlen2 : 2 ≤ P.length := by
        by_contra hlt
        have hPcyc := hval.2 P hQ
        have hlen_pos : 0 < P.length := List.length_pos_iff.mpr hPcyc.ne_nil
        cases P with
        | nil => simp at hlen_pos
        | cons w₀ rest =>
          cases rest with
          | cons _ _ => simp at hlt
          | nil =>
            have hw₀ : .inl q = w₀ := by simpa using hqP
            subst hw₀
            have hself : (ext.systemDigraph net).Adj (.inl q) (.inl q) := by
              simpa using hPcyc.adj_getLast_head
            rw [ext_adj_inl_inl, dite_eq_left rfl] at hself
            exact hv_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, hself.1⟩)
      exact ⟨P.map p, List.mem_append_right _ (List.mem_map.mpr
        ⟨P, List.mem_filter.mpr ⟨hQ, decide_eq_true hlen2⟩, rfl⟩),
        List.mem_map.mpr ⟨.inl q, hqP, rfl⟩⟩
  have hZproj_le := net.toStructuredSystem.card_le_maxDisjointCoverSize
    ⟨C_proj, hCproj_val, hCproj_disj, hCproj_cov⟩
  have hZimg_card : (Z_ext.image Sigma.fst).card = Z_ext.card :=
    Finset.card_image_of_injective Z_ext (fst_injective_of_allFirstOrder hfo)
  have hsdiff_card : (Z_ext.image Sigma.fst).card ≤ Z_proj.card + H.card := by
    have h := Finset.card_sdiff_add_card_inter (Z_ext.image Sigma.fst) H
    have hinter_le : (Z_ext.image Sigma.fst ∩ H).card ≤ H.card :=
      Finset.card_le_card Finset.inter_subset_right
    change Z_proj.card + (Z_ext.image Sigma.fst ∩ H).card = (Z_ext.image Sigma.fst).card at h
    omega
  have hH_eq : H.card = ext.heteroCount := rfl
  omega

/-- **Lemma 3** (`paper.tex:366–372`): for any input-accessible first-order
network `net`, the minimum number `S` of subsystems where first-order heterogeneous internal
dynamics must be introduced to achieve structural output controllability equals
`|V| - net.toStructuredSystem.maxDisjointCoverSize`. -/
theorem FirstOrderNetwork.minFirstOrderHeteroCount_eq
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible) :
    net.minFirstOrderHeteroCount =
      Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize := by
  classical
  let S_set : Set ℕ := {k : ℕ | net.HasFirstOrderHeteroExtensionOfSize k}
  have hS_eq : net.minFirstOrderHeteroCount = sInf S_set := rfl
  obtain ⟨Z, hZcov, hZcard⟩ := net.toStructuredSystem.exists_disjointCoverable_card_eq
  have hmem : Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize ∈ S_set := by
    refine ⟨firstOrderHeteroComplement net Z, firstOrderHeteroComplement_isAllFirstOrder net Z,
      ?_, ?_⟩
    · rw [firstOrderHeteroComplement_heteroCount, hZcard]
    · exact ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable
        (firstOrderHeteroComplement_isStructurallyControllable_of_max hacc hZcov hZcard)
  rw [hS_eq]
  apply le_antisymm (Nat.sInf_le hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro k ⟨ext, hfo, rfl, hout⟩
  exact card_sub_maxDisjointCoverSize_le_of_allFirstOrder hfo hout

/-- Exact integer formula for the advantage index `Δ = S - Ŝ` on any input-accessible first-order
network: `advantageDelta net ext = ((|V| - max |Z|) : ℤ) - (ext.higherOrderCount : ℤ)`. -/
theorem advantageDelta_eq_of_isInputAccessible
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible)
    (ext : ExtendedNetwork V U) :
    advantageDelta net ext =
      ((Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize : ℕ) : ℤ) -
        (ext.higherOrderCount : ℤ) := by
  rw [advantageDelta_def, net.minFirstOrderHeteroCount_eq hacc]

end FirstOrderHeteroComplement

end Papers.arxiv_2504_17417
