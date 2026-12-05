module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring Temporal Graphs
   with Frequent and Regular Edges", arXiv:2505.14046, https://arxiv.org/abs/2505.14046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14046.RestrictedClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Counterexample Construction: The 27-Arm Spider Sequential Connection Graph

This module constructs the 27-arm spider sequential connection graph `spiderSeqGraph27` and
establishes all standing and local structural properties required for the Case-2 refutation of the
Section 4.2 `4 * |E|` exploration claim in `SequentialRefutation.lean`:

## Main definitions

- `SpiderVertex`, `spiderSimpleGraph`, `spiderSeqGraph27`, `centerPerm27`

## Main results

- `spiderSeqGraph27_basic`, `spiderSimpleGraph27_isTree`,
  `spiderSeqGraph27_isSequentialConnectionGraph`, `spiderSimpleGraph27_card_edges`, and
  `spiderSeqGraph27_explorable`.
-/

namespace Papers.arxiv_2505_14046

public section

/-! ### Case-2 Refutation of the Section 4.2 `4 * |E|` Exploration Theorem -/

/-- Vertex type of the `k`-arm spider tree whose `i`-th arm (`i : Fin k`) has length `i.val + 2`:
`center` is the hub, and `arm i j` is the `(j.val + 1)`-th vertex along arm `i` (so `j = 0` is
adjacent to `center` and `j = i.val + 1` is the leaf). -/
inductive SpiderVertex (k : ℕ) where
  | center : SpiderVertex k
  | arm (i : Fin k) (j : Fin (i.val + 2)) : SpiderVertex k
  deriving DecidableEq

/-- Finite equivalence between `SpiderVertex k` and `Option (Σ i : Fin k, Fin (i.val + 2))`. -/
def spiderVertexEquiv (k : ℕ) :
    SpiderVertex k ≃ Option (Σ i : Fin k, Fin (i.val + 2)) where
  toFun
    | .center => none
    | .arm i j => some ⟨i, j⟩
  invFun
    | none => .center
    | some ⟨i, j⟩ => .arm i j
  left_inv v := by cases v <;> rfl
  right_inv x := by cases x with | none => rfl | some p => rfl

instance instFintypeSpiderVertex (k : ℕ) : Fintype (SpiderVertex k) :=
  Fintype.ofEquiv _ (spiderVertexEquiv k).symm

/-- The static undirected spider tree on `SpiderVertex k`. -/
@[expose] def spiderSimpleGraph (k : ℕ) : SimpleGraph (SpiderVertex k) where
  Adj u v :=
    match u, v with
    | .center, .arm _ j => j.val = 0
    | .arm _ j, .center => j.val = 0
    | .arm i₁ j₁, .arm i₂ j₂ => i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | .center, .center => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    cases u with
    | center => exact h
    | arm i j => rcases h with ⟨_, h1 | h2⟩ <;> omega⟩

/-- Decidability of `spiderSimpleGraph k`. -/
instance instDecidableRelSpiderSimpleGraph (k : ℕ) :
    DecidableRel (spiderSimpleGraph k).Adj := fun u v => by
  cases u <;> cases v <;> dsimp [spiderSimpleGraph] <;> infer_instance

/-- Exact permutation of `Fin 27` used at the spider center: arm `i` maps to residue
`(4 * i.val + 4) % 27`, with inverse `r ↦ (7 * (r + 23)) % 27` (since `4 * 7 ≡ 1 mod 27`). -/
@[expose] def centerPerm27 : Fin 27 ≃ Fin 27 where
  toFun i := ⟨(4 * i.val + 4) % 27, Nat.mod_lt _ (by omega)⟩
  invFun r := ⟨(7 * (r.val + 23)) % 27, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext
    dsimp only
    have hi : i.val < 27 := i.isLt
    omega
  right_inv r := by
    ext
    dsimp only
    have hr : r.val < 27 := r.isLt
    omega

/-- The 27-arm spider sequential connection graph `spiderSeqGraph27` of lifetime `4050`:
- At every leaf `arm i (i + 1)` (degree `1`): parent arc `arm i i → arm i (i + 1)` active always.
- At every internal arm vertex `arm i j` (`j < i + 1`, degree `2`): down-arc from parent active at
  odd 1-indexed timesteps `(t + 1) % 2 = 1`, up-arc from child active at even `(t + 1) % 2 = 0`.
- At `center` (degree `27`): arc `arm i 0 → center` active iff `(t + 1) % 27 = (4 * i + 4) % 27`. -/
@[expose] def spiderSeqGraph27 : DirTemporalGraph (SpiderVertex 27) where
  lifetime := 4050
  snapshot t :=
    { Adj := fun u v =>
        match v with
        | .center =>
          match u with
          | .arm i j => j.val = 0 ∧ (t.val + 1) % 27 = (4 * i.val + 4) % 27
          | .center => False
        | .arm i j =>
          if j.val = i.val + 1 then
            match u with
            | .arm i' j' => i' = i ∧ j'.val = i.val
            | .center => False
          else if (t.val + 1) % 2 = 1 then
            if j.val = 0 then u = .center
            else match u with
              | .arm i' j' => i' = i ∧ j'.val + 1 = j.val
              | .center => False
          else
            match u with
            | .arm i' j' => i' = i ∧ j'.val = j.val + 1
            | .center => False }

/-- Every active arc of `spiderSeqGraph27` is an edge of `spiderSimpleGraph 27`. -/
theorem spiderSeqGraph27_snapshot_le (t : Fin spiderSeqGraph27.lifetime)
    {u v : SpiderVertex 27} (h : (spiderSeqGraph27.snapshot t).Adj u v) :
    (spiderSimpleGraph 27).Adj u v := by
  cases v with
  | center =>
    cases u with
    | center => exact False.elim h
    | arm i j => exact h.1
  | arm i j =>
    dsimp [spiderSeqGraph27] at h
    split_ifs at h with hleaf hodd hj0
    · cases u with
      | center => exact False.elim h
      | arm i' j' => exact ⟨h.1, Or.inl (by omega)⟩
    · subst h; exact hj0
    · cases u with
      | center => exact False.elim h
      | arm i' j' => exact ⟨h.1, Or.inl h.2⟩
    · cases u with
      | center => exact False.elim h
      | arm i' j' => exact ⟨h.1, Or.inr h.2.symm⟩

/-- Conversely, every edge of `spiderSimpleGraph 27` is active as a directed arc in
`spiderSeqGraph27` at some timestep `< 4050`. -/
private theorem spiderSeqGraph27_underlyingGraph_iff (u v : SpiderVertex 27) :
    spiderSeqGraph27.underlyingGraph.Adj u v ↔ (spiderSimpleGraph 27).Adj u v := by
  constructor
  · rintro ⟨t, ht⟩
    exact spiderSeqGraph27_snapshot_le t ht
  · intro huv
    cases v with
    | center =>
      cases u with
      | center => exact False.elim huv
      | arm i j =>
        have hj0 : j.val = 0 := huv
        let r := (4 * i.val + 4) % 27
        have hr : r < 27 := Nat.mod_lt _ (by omega)
        refine ⟨⟨r + 26, by dsimp [spiderSeqGraph27]; omega⟩, hj0, ?_⟩
        dsimp only
        have : (r + 26 + 1) % 27 = r % 27 := by
          rw [show r + 26 + 1 = r + 27 by omega, Nat.add_mod_right]
        rw [this, Nat.mod_eq_of_lt hr]
    | arm i j =>
      by_cases hleaf : j.val = i.val + 1
      · cases u with
        | center => dsimp [spiderSimpleGraph] at huv; omega
        | arm i' j' =>
          rcases huv with ⟨rfl, h1 | h2⟩
          · refine ⟨⟨0, by decide⟩, ?_⟩
            dsimp only [spiderSeqGraph27]
            rw [ite_eq_left_iff.mpr (fun h => absurd hleaf h)]
            exact ⟨rfl, by omega⟩
          · have := j'.isLt; omega
      · cases u with
        | center =>
          have hj0 : j.val = 0 := huv
          refine ⟨⟨0, by decide⟩, ?_⟩
          dsimp only [spiderSeqGraph27]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hleaf),
            ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd hj0 h)]
        | arm i' j' =>
          rcases huv with ⟨rfl, h1 | h2⟩
          · refine ⟨⟨0, by decide⟩, ?_⟩
            dsimp only [spiderSeqGraph27]
            have hj_ne0 : j.val ≠ 0 := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hleaf),
              ite_eq_left_iff.mpr (fun h => absurd rfl h),
              ite_eq_right_iff.mpr (fun h => absurd h hj_ne0)]
            exact ⟨rfl, h1⟩
          · refine ⟨⟨1, by decide⟩, ?_⟩
            dsimp only [spiderSeqGraph27]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hleaf),
              ite_eq_right_iff.mpr (fun h => by omega)]
            exact ⟨rfl, h2.symm⟩

/-- `spiderSeqGraph27` is symmetric, loopless, has nonempty snapshots, and its underlying simple
graph equals `spiderSimpleGraph 27`. -/
theorem spiderSeqGraph27_basic :
    spiderSeqGraph27.IsSymmetric ∧
    spiderSeqGraph27.IsLoopless ∧
    spiderSeqGraph27.HasNonemptySnapshots ∧
    spiderSeqGraph27.underlyingSimpleGraph = spiderSimpleGraph 27 := by
  have hsymm : spiderSeqGraph27.IsSymmetric := fun u v => by
    rw [spiderSeqGraph27_underlyingGraph_iff, spiderSeqGraph27_underlyingGraph_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hloop : spiderSeqGraph27.IsLoopless := fun t v hv =>
    (spiderSimpleGraph 27).loopless.irrefl v (spiderSeqGraph27_snapshot_le t hv)
  have hne : spiderSeqGraph27.HasNonemptySnapshots := fun t =>
    ⟨.arm ⟨0, by omega⟩ ⟨0, by omega⟩, .arm ⟨0, by omega⟩ ⟨1, by omega⟩, by
      dsimp [spiderSeqGraph27]
      exact ⟨rfl, rfl⟩⟩
  have hgraph : spiderSeqGraph27.underlyingSimpleGraph = spiderSimpleGraph 27 := by
    ext u v
    rw [spiderSeqGraph27.underlyingSimpleGraph_adj_iff hsymm hloop,
      spiderSeqGraph27_underlyingGraph_iff]
  exact ⟨hsymm, hloop, hne, hgraph⟩

/-- Value formula for `centerPerm27`. -/
theorem centerPerm27_val (i : Fin 27) : (centerPerm27 i).val = (4 * i.val + 4) % 27 := rfl

/-- Entering `arm i 0` from `center` happens only at odd 1-indexed timesteps. -/
theorem spiderSeqGraph27_enter_odd {t : Fin spiderSeqGraph27.lifetime} {i : Fin 27}
    (h : (spiderSeqGraph27.snapshot t).Adj .center (.arm i ⟨0, by omega⟩)) :
    (t.val + 1) % 2 = 1 := by
  dsimp [spiderSeqGraph27] at h
  split_ifs at h
  assumption

/-- Stepping downward `arm i d → arm i (d + 1)` (to an internal vertex `d + 1 ≤ i.val`) happens
only at odd 1-indexed timesteps. -/
theorem spiderSeqGraph27_down_odd {t : Fin spiderSeqGraph27.lifetime} {i : Fin 27}
    {d : ℕ} (hd : d + 1 ≤ i.val)
    (h : (spiderSeqGraph27.snapshot t).Adj
      (.arm i ⟨d, by omega⟩) (.arm i ⟨d + 1, by omega⟩)) :
    (t.val + 1) % 2 = 1 := by
  dsimp [spiderSeqGraph27] at h
  split_ifs at h <;> first | assumption | omega

/-- Stepping upward `arm i (d + 1) → arm i d` (`d ≤ i.val`) happens only at even 1-indexed
timesteps. -/
theorem spiderSeqGraph27_up_even {t : Fin spiderSeqGraph27.lifetime} {i : Fin 27}
    {d : ℕ} (hd : d ≤ i.val)
    (h : (spiderSeqGraph27.snapshot t).Adj
      (.arm i ⟨d + 1, by omega⟩) (.arm i ⟨d, by omega⟩)) :
    (t.val + 1) % 2 = 0 := by
  dsimp [spiderSeqGraph27] at h
  split_ifs at h <;> omega

/-- Every arc entering leaf `arm i (i + 1)` originates at `arm i i`. -/
theorem spiderSeqGraph27_leaf_src {t : Fin spiderSeqGraph27.lifetime} {i : Fin 27}
    {u : SpiderVertex 27}
    (h : (spiderSeqGraph27.snapshot t).Adj u (.arm i ⟨i.val + 1, by omega⟩)) :
    u = .arm i ⟨i.val, by omega⟩ := by
  dsimp [spiderSeqGraph27] at h
  rw [ite_eq_left_iff.mpr (fun heq => absurd rfl heq)] at h
  cases u with
  | center => exact False.elim h
  | arm i' j' =>
    rcases h with ⟨rfl, hj'⟩
    exact congrArg (SpiderVertex.arm i') (Fin.ext hj')

/-- `spiderSimpleGraph 27` is a tree (connected and acyclic). -/
theorem spiderSimpleGraph27_isTree : (spiderSimpleGraph 27).IsTree := by
  have hconn : (spiderSimpleGraph 27).Connected := by
    have : Nonempty (SpiderVertex 27) := ⟨.center⟩
    have hreach : ∀ v : SpiderVertex 27, (spiderSimpleGraph 27).Reachable .center v := by
      intro v
      cases v with
      | center => exact SimpleGraph.Reachable.refl SpiderVertex.center
      | arm i j =>
        rcases j with ⟨m, hm⟩
        induction m with
        | zero => exact SimpleGraph.Adj.reachable (show (spiderSimpleGraph 27).Adj .center
            (.arm i ⟨0, hm⟩) from rfl)
        | succ m ih =>
          have hprev := ih (by omega)
          have hstep : (spiderSimpleGraph 27).Adj (.arm i ⟨m, by omega⟩) (.arm i ⟨m + 1, hm⟩) :=
            ⟨rfl, Or.inl rfl⟩
          exact hprev.trans hstep.reachable
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  -- Count edges = vertices - 1 to deduce acyclicity (or prove directly via no simple cycle).
  -- Direct cycle-free proof: any walk of length ≥ 1 in `spiderSimpleGraph 27` returning to its
  -- start must have a vertex of maximum depth whose two incident steps both go to its unique
  -- parent, contradicting `IsCycle`.
  refine ⟨hconn, ?_⟩
  intro v p hp
  -- Consider the vertex of maximum depth `d : SpiderVertex 27 → ℕ` in `p.support`.
  let dep : SpiderVertex 27 → ℕ
    | .center => 0
    | .arm _ j => j.val + 1
  have huniq_parent : ∀ x : SpiderVertex 27, 0 < dep x →
      ∃! y : SpiderVertex 27, (spiderSimpleGraph 27).Adj x y ∧ dep y < dep x := by
    intro x hx
    cases x with
    | center => dsimp [dep] at hx; omega
    | arm i j =>
      by_cases hj0 : j.val = 0
      · refine ⟨.center, ⟨hj0, by dsimp [dep]; omega⟩, ?_⟩
        rintro y ⟨hxy, hdy⟩
        cases y with
        | center => rfl
        | arm i' j' => dsimp [dep] at hdy; omega
      · refine ⟨.arm i ⟨j.val - 1, by omega⟩,
          ⟨⟨rfl, Or.inr (by dsimp only; omega)⟩, by dsimp only [dep]; omega⟩, ?_⟩
        rintro y ⟨hxy, hdy⟩
        cases y with
        | center => dsimp [spiderSimpleGraph] at hxy; omega
        | arm i' j' =>
          rcases hxy with ⟨rfl, h1 | h2⟩
          · dsimp [dep] at hdy; omega
          · congr 1; ext; dsimp only; omega
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  let S : Finset (Fin p.length) := Finset.univ
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image S (fun idx : Fin p.length => dep (p.getVert idx.val)) hSne
  let x := p.getVert k.val
  have hx_pos : 0 < dep x := by
    by_contra h0
    have hdx0 : dep x = 0 := by omega
    have h0_le : dep (p.getVert 0) ≤ dep x := hk_max ⟨0, by omega⟩ (Finset.mem_univ _)
    have h1_le : dep (p.getVert 1) ≤ dep x := hk_max ⟨1, by omega⟩ (Finset.mem_univ _)
    have hx0 : p.getVert 0 = .center := by
      cases h : p.getVert 0 with
      | center => rfl
      | arm i j => rw [h, hdx0] at h0_le; dsimp only [dep] at h0_le; omega
    have hx1 : p.getVert 1 = .center := by
      cases h : p.getVert 1 with
      | center => rfl
      | arm i j => rw [h, hdx0] at h1_le; dsimp only [dep] at h1_le; omega
    have hadj01 := p.adj_getVert_succ (i := 0) (by omega)
    rw [hx0, hx1] at hadj01
    exact (spiderSimpleGraph 27).loopless.irrefl .center hadj01
  have hdep_adj_ne : ∀ a b : SpiderVertex 27, (spiderSimpleGraph 27).Adj a b → dep a ≠ dep b := by
    intro a b hab
    cases a with
    | center =>
      cases b with
      | center => exact False.elim hab
      | arm _ _ => dsimp [dep]; omega
    | arm _ _ =>
      cases b with
      | center => dsimp [dep]; omega
      | arm _ _ => rcases hab with ⟨_, h1 | h2⟩ <;> dsimp [dep] <;> omega
  let prevIdx : Fin p.length :=
    ⟨if k.val = 0 then p.length - 1 else k.val - 1, by split_ifs <;> omega⟩
  let nextIdx : Fin p.length :=
    ⟨if k.val + 1 = p.length then 0 else k.val + 1, by split_ifs <;> omega⟩
  have hprev_adj : (spiderSimpleGraph 27).Adj x (p.getVert prevIdx.val) := by
    by_cases hk0 : k.val = 0
    · have hp_end : p.getVert p.length = p.getVert 0 := by simp
      have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
      have heq : p.length - 1 + 1 = p.length := by omega
      rw [heq, hp_end] at hadj
      simpa [x, prevIdx, hk0] using hadj.symm
    · have hadj := p.adj_getVert_succ (i := k.val - 1) (by omega)
      have heq : k.val - 1 + 1 = k.val := by omega
      rw [heq] at hadj
      simpa [x, prevIdx, hk0] using hadj.symm
  have hnext_adj : (spiderSimpleGraph 27).Adj x (p.getVert nextIdx.val) := by
    by_cases hkl : k.val + 1 = p.length
    · have hadj := p.adj_getVert_succ (i := k.val) k.isLt
      rw [hkl, SimpleGraph.Walk.getVert_length] at hadj
      simpa [x, nextIdx, hkl] using hadj
    · have hadj := p.adj_getVert_succ (i := k.val) k.isLt
      simpa [x, nextIdx, hkl] using hadj
  have hprev_lt : dep (p.getVert prevIdx.val) < dep x := by
    have hle : dep (p.getVert prevIdx.val) ≤ dep x := hk_max prevIdx (Finset.mem_univ _)
    have hne := hdep_adj_ne x _ hprev_adj
    omega
  have hnext_lt : dep (p.getVert nextIdx.val) < dep x := by
    have hle : dep (p.getVert nextIdx.val) ≤ dep x := hk_max nextIdx (Finset.mem_univ _)
    have hne := hdep_adj_ne x _ hnext_adj
    omega
  obtain ⟨y, _, hy_uniq⟩ := huniq_parent x hx_pos
  have heq_pn : p.getVert prevIdx.val = p.getVert nextIdx.val :=
    (hy_uniq _ ⟨hprev_adj, hprev_lt⟩).trans (hy_uniq _ ⟨hnext_adj, hnext_lt⟩).symm
  -- Yet `prevIdx ≠ nextIdx` (since `p.length ≥ 3`), contradicting `p.support.tail.Nodup`!
  have hne_idx : prevIdx.val ≠ nextIdx.val := by
    dsimp [prevIdx, nextIdx]
    split_ifs <;> omega
  have hnd_init : (p.support.dropLast).Nodup := by
    have h1 := hp.support_nodup
    have hlen_s : p.support.length = p.length + 1 := p.length_support
    -- `p.support = v :: p.support.tail` and `p.support.getLast = v`, so `dropLast` has the same
    -- elements as `tail` (shifted by 1).
    have hperm : p.support.dropLast.Perm p.support.tail := by
      cases hp_w : p with
      | nil => simp [hp_w] at hlen3
      | cons hadj q =>
        have hlast_q : q.support.getLast (SimpleGraph.Walk.support_ne_nil q) = v := by
          simp [SimpleGraph.Walk.getLast_support]
        have hcat := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q)
        rw [hlast_q] at hcat
        have hdl : (SimpleGraph.Walk.cons hadj q).support.dropLast =
            v :: q.support.dropLast := by
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil
            (SimpleGraph.Walk.support_ne_nil q)]
        rw [hdl, SimpleGraph.Walk.support_cons, List.tail_cons]
        conv_rhs => rw [← hcat]
        exact List.perm_append_singleton v q.support.dropLast |>.symm
    exact hperm.nodup_iff.mpr h1
  have hlen_dl : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, p.length_support]; omega
  have hget_dl : ∀ i (hi : i < p.length),
      p.support.dropLast[i]'(by omega) = p.getVert i := by
    intro i hi
    rw [List.getElem_dropLast]
    exact p.getVert_eq_support_getElem (le_of_lt hi) |>.symm
  have hpw := (List.nodup_iff_injective_getElem.mp hnd_init)
  have hEq_fin : (⟨prevIdx.val, by omega⟩ : Fin p.support.dropLast.length) =
      ⟨nextIdx.val, by omega⟩ := by
    apply hpw
    dsimp only
    rw [hget_dl prevIdx.val prevIdx.isLt, hget_dl nextIdx.val nextIdx.isLt]
    exact heq_pn
  exact hne_idx (by simpa using congrArg Fin.val hEq_fin)

/-- Unfolding lemma for incoming arcs to `arm i j` in `spiderSeqGraph27`. -/
private theorem spiderSeqGraph27_adj_arm (t : Fin spiderSeqGraph27.lifetime)
    (u : SpiderVertex 27) (i : Fin 27) (j : Fin (i.val + 2)) :
    (spiderSeqGraph27.snapshot t).Adj u (.arm i j) ↔
      if j.val = i.val + 1 then
        match u with
        | .arm i' j' => i' = i ∧ j'.val = i.val
        | .center => False
      else if (t.val + 1) % 2 = 1 then
        if j.val = 0 then u = .center
        else match u with
          | .arm i' j' => i' = i ∧ j'.val + 1 = j.val
          | .center => False
      else
        match u with
        | .arm i' j' => i' = i ∧ j'.val = j.val + 1
        | .center => False :=
  Iff.rfl

/-- `spiderSeqGraph27` is a valid sequential connection graph. -/
theorem spiderSeqGraph27_isSequentialConnectionGraph :
    IsSequentialConnectionGraph spiderSeqGraph27 := by
  obtain ⟨hsymm, hloop, _, hgraph⟩ := spiderSeqGraph27_basic
  refine ⟨hsymm, hloop, fun v => ?_⟩
  let nbCongr : (spiderSimpleGraph 27).neighborSet v ≃
      spiderSeqGraph27.underlyingSimpleGraph.neighborSet v := {
    toFun := fun ⟨x, hx⟩ => ⟨x, by rw [hgraph]; exact hx⟩
    invFun := fun ⟨x, hx⟩ => ⟨x, by rw [← hgraph]; exact hx⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hnbCongr_val : ∀ x, (nbCongr x).val = x.val := fun _ => rfl
  cases v with
  | center =>
    let hnb_equiv : Fin 27 ≃ (spiderSimpleGraph 27).neighborSet .center := {
      toFun := fun i => ⟨.arm i ⟨0, by omega⟩, rfl⟩
      invFun := fun x => match x with | ⟨.arm i _, _⟩ => i | ⟨.center, h⟩ => False.elim h
      left_inv := fun i => rfl
      right_inv := fun ⟨x, hx⟩ => by
        cases x with
        | center => exact False.elim hx
        | arm i j =>
          have hj0 : j.val = 0 := hx
          exact Subtype.ext (congrArg (SpiderVertex.arm i) (Fin.ext hj0.symm))
    }
    have hcard : Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet .center) = 27 :=
      (Nat.card_congr (hnb_equiv.trans nbCongr).symm).trans (Nat.card_fin 27)
    let ecard : Fin (Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet .center)) ≃
        Fin 27 := {
      toFun := fun k => ⟨k.val, by have := k.isLt; omega⟩
      invFun := fun k => ⟨k.val, by have := k.isLt; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    refine ⟨ecard.trans (centerPerm27.symm.trans (hnb_equiv.trans nbCongr)), fun t u => ?_⟩
    have hcast : ∀ hpos : 0 <
        Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet .center),
        ecard ⟨(t.val + 1) %
          Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet .center),
          Nat.mod_lt _ hpos⟩ = ⟨(t.val + 1) % 27, Nat.mod_lt _ (by omega)⟩ := by
      intro _; ext; change (t.val + 1) % _ = _; rw [hcard]
    constructor
    · intro hu
      cases u with
      | center => exact False.elim hu
      | arm i j =>
        rcases hu with ⟨hj0, hmod⟩
        refine ⟨by omega, ?_⟩
        change SpiderVertex.arm (centerPerm27.symm (ecard _)) _ = SpiderVertex.arm i j
        rw [hcast (by omega)]
        have hinv : centerPerm27.symm ⟨(t.val + 1) % 27, Nat.mod_lt _ (by omega)⟩ = i := by
          have : (⟨(t.val + 1) % 27, Nat.mod_lt _ (by omega)⟩ : Fin 27) = centerPerm27 i :=
            Fin.ext hmod
          rw [this, Equiv.symm_apply_apply]
        rw [hinv]
        congr 1
        exact Fin.ext (by dsimp only; exact hj0.symm)
    · rintro ⟨hpos, heq⟩
      change SpiderVertex.arm (centerPerm27.symm (ecard _)) _ = u at heq
      rw [hcast hpos] at heq
      set i := centerPerm27.symm ⟨(t.val + 1) % 27, Nat.mod_lt _ (by omega)⟩
      rw [← heq]
      refine ⟨rfl, ?_⟩
      have := congrArg Fin.val (centerPerm27.apply_symm_apply
        ⟨(t.val + 1) % 27, Nat.mod_lt _ (by omega)⟩)
      exact this.symm
  | arm i j =>
    by_cases hleaf : j.val = i.val + 1
    · -- Leaf: degree 1, unique neighbor `arm i ⟨i.val, _⟩`.
      let hnb_equiv : Fin 1 ≃ (spiderSimpleGraph 27).neighborSet (.arm i j) := {
        toFun := fun _ => ⟨.arm i ⟨i.val, by omega⟩, ⟨rfl, Or.inr (by dsimp only; omega)⟩⟩
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun ⟨x, hx⟩ => by
          cases x with
          | center => have hj0 : j.val = 0 := hx; omega
          | arm i' j' =>
            rcases hx with ⟨rfl, h1 | h2⟩
            · have := j'.isLt; omega
            · exact Subtype.ext (congrArg (SpiderVertex.arm i)
                (Fin.ext (by dsimp only; omega)))
      }
      have hcard : Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)) = 1 :=
        (Nat.card_congr (hnb_equiv.trans nbCongr).symm).trans (Nat.card_fin 1)
      let ecard : Fin (Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j))) ≃
          Fin 1 := finCongr hcard
      refine ⟨ecard.trans (hnb_equiv.trans nbCongr), fun t u => ?_⟩
      rw [spiderSeqGraph27_adj_arm, ite_eq_left_iff.mpr (fun h => absurd hleaf h)]
      constructor
      · intro hu
        cases u with
        | center => exact False.elim hu
        | arm i' j' =>
          rcases hu with ⟨rfl, hj'⟩
          refine ⟨by omega, ?_⟩
          change SpiderVertex.arm i' ⟨i'.val, by omega⟩ = SpiderVertex.arm i' j'
          congr 1; exact Fin.ext (by dsimp only; exact hj'.symm)
      · rintro ⟨_, heq⟩
        change SpiderVertex.arm i ⟨i.val, by omega⟩ = u at heq
        rw [← heq]
        exact ⟨rfl, rfl⟩
    · -- Internal arm vertex (`j.val < i.val + 1`): degree 2, parent at residue 1, child at 0.
      let par : SpiderVertex 27 :=
        if hj0 : j.val = 0 then .center else .arm i ⟨j.val - 1, by omega⟩
      let ch : SpiderVertex 27 := .arm i ⟨j.val + 1, by omega⟩
      have hpar_adj : (spiderSimpleGraph 27).Adj (.arm i j) par := by
        dsimp [par]
        split_ifs with hj0
        · exact hj0
        · exact ⟨rfl, Or.inr (by dsimp only; omega)⟩
      have hch_adj : (spiderSimpleGraph 27).Adj (.arm i j) ch := ⟨rfl, Or.inl rfl⟩
      let hnb_equiv : Fin 2 ≃ (spiderSimpleGraph 27).neighborSet (.arm i j) := {
        toFun := fun idx => if idx.val = 0 then ⟨ch, hch_adj⟩ else ⟨par, hpar_adj⟩
        invFun := fun ⟨x, _⟩ => if x = ch then ⟨0, by omega⟩ else ⟨1, by omega⟩
        left_inv := fun idx => by
          fin_cases idx
          · simp
          · have hne : par ≠ ch := by
              dsimp [par, ch]; split_ifs with hj0
              · decide
              · intro h
                have hval := congrArg (fun v : SpiderVertex 27 =>
                  match v with | .center => 0 | .arm _ k => k.val) h
                dsimp only at hval
                omega
            simp [hne]
        right_inv := fun ⟨x, hx⟩ => by
          by_cases hxc : x = ch
          · simp [hxc]
          · have hxp : x = par := by
              cases x with
              | center =>
                have hj0 : j.val = 0 := hx
                simp [par, hj0]
              | arm i' j' =>
                rcases hx with ⟨rfl, h1 | h2⟩
                · exact absurd (by congr 1; exact Fin.ext h1.symm) hxc
                · have hj0 : j.val ≠ 0 := by omega
                  simp only [par, dite_eq_right_of_eq_false (eq_false hj0)]
                  congr 1; exact Fin.ext (by dsimp only; omega)
            simp only [hxc, ↓reduceIte]
            exact Subtype.ext hxp.symm
      }
      have hcard : Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)) = 2 :=
        (Nat.card_congr (hnb_equiv.trans nbCongr).symm).trans (Nat.card_fin 2)
      let ecard : Fin (Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j))) ≃
          Fin 2 := {
        toFun := fun k => ⟨k.val, by have := k.isLt; omega⟩
        invFun := fun k => ⟨k.val, by have := k.isLt; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      refine ⟨ecard.trans (hnb_equiv.trans nbCongr), fun t u => ?_⟩
      rw [spiderSeqGraph27_adj_arm, ite_eq_right_iff.mpr (fun h => absurd h hleaf)]
      have hmod_cast : ∀ hpos : 0 <
          Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)),
          (ecard ⟨(t.val + 1) %
            Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)),
            Nat.mod_lt _ hpos⟩).val = (t.val + 1) % 2 := by
        intro _; change (t.val + 1) % _ = _; rw [hcard]
      by_cases hodd : (t.val + 1) % 2 = 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hodd h)]
        have hu_iff_par : (if j.val = 0 then u = .center else
            match u with | .arm i' j' => i' = i ∧ j'.val + 1 = j.val | .center => False) ↔
            par = u := by
          by_cases hj0 : j.val = 0
          · simp [hj0, par, eq_comm]
          · simp only [hj0, ↓reduceIte, par, dite_eq_right_of_eq_false (eq_false hj0)]
            cases u with
            | center => simp
            | arm i' j' =>
              constructor
              · rintro ⟨rfl, h⟩; congr 1; exact Fin.ext (by dsimp only; omega)
              · intro h; cases h; exact ⟨rfl, by dsimp only; omega⟩
        rw [hu_iff_par]
        constructor
        · intro hpar
          refine ⟨by omega, ?_⟩
          have hne0 : (ecard ⟨(t.val + 1) %
              Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)),
              Nat.mod_lt _ (by omega)⟩).val ≠ 0 := by rw [hmod_cast (by omega)]; omega
          simp only [Equiv.trans_apply, hnbCongr_val, hnb_equiv, Equiv.coe_fn_mk,
            ite_eq_right_iff.mpr (fun h => absurd h hne0)]
          exact hpar
        · rintro ⟨hpos, heq⟩
          have hne0 : (ecard ⟨(t.val + 1) %
              Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)),
              Nat.mod_lt _ hpos⟩).val ≠ 0 := by rw [hmod_cast hpos]; omega
          simp only [Equiv.trans_apply, hnbCongr_val, hnb_equiv, Equiv.coe_fn_mk,
            ite_eq_right_iff.mpr (fun h => absurd h hne0)] at heq
          exact heq
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hodd)]
        have heven : (t.val + 1) % 2 = 0 := by omega
        have hu_iff_ch : (match u with
            | .arm i' j' => i' = i ∧ j'.val = j.val + 1 | .center => False) ↔ ch = u := by
          cases u with
          | center => simp [ch]
          | arm i' j' =>
            constructor
            · rintro ⟨rfl, h⟩; dsimp [ch]; congr 1; exact Fin.ext h.symm
            · intro h; dsimp [ch] at h; cases h; exact ⟨rfl, rfl⟩
        rw [hu_iff_ch]
        constructor
        · intro hch
          refine ⟨by omega, ?_⟩
          have heq0 : (ecard ⟨(t.val + 1) %
              Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)),
              Nat.mod_lt _ (by omega)⟩).val = 0 := by rw [hmod_cast (by omega)]; exact heven
          simp only [Equiv.trans_apply, hnbCongr_val, hnb_equiv, Equiv.coe_fn_mk,
            ite_eq_left_iff.mpr (fun h => absurd heq0 h)]
          exact hch
        · rintro ⟨hpos, heq⟩
          have heq0 : (ecard ⟨(t.val + 1) %
              Nat.card (spiderSeqGraph27.underlyingSimpleGraph.neighborSet (.arm i j)),
              Nat.mod_lt _ hpos⟩).val = 0 := by rw [hmod_cast hpos]; exact heven
          simp only [Equiv.trans_apply, hnbCongr_val, hnb_equiv, Equiv.coe_fn_mk,
            ite_eq_left_iff.mpr (fun h => absurd heq0 h)] at heq
          exact heq

/-- Edge count of `spiderSimpleGraph 27` is `405` (so `4 * |E| = 1620`). -/
theorem spiderSimpleGraph27_card_edges :
    (spiderSimpleGraph 27).edgeFinset.card = 405 := by
  have hnc := spiderSimpleGraph27_isTree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hnc
  have hcardV : Fintype.card (SpiderVertex 27) = 406 := by
    rw [Fintype.card_congr (spiderVertexEquiv 27), Fintype.card_option, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    decide
  omega

/-- Every starting vertex `v` of `spiderSeqGraph27` admits an exploring walk within `2268 ≤ 4050`
timesteps (standing non-vacuity of explorability). -/
theorem spiderSeqGraph27_explorable (v : SpiderVertex 27) :
    DirHasExplorationWithin spiderSeqGraph27 v 2268 := by
  classical
  have hbasic := spiderSeqGraph27_basic
  have hseq := spiderSeqGraph27_isSequentialConnectionGraph
  have hT : spiderSeqGraph27.underlyingSimpleGraph.IsSpanningTree (spiderSimpleGraph 27) :=
    ⟨by rw [hbasic.2.2.2], spiderSimpleGraph27_isTree⟩
  have hsum_eq :
      (∑ x : SpiderVertex 27, (spiderSimpleGraph 27).degree x *
        spiderSeqGraph27.underlyingSimpleGraph.degree x) ≤ 2268 := by
    have hdeg_le : ∀ x : SpiderVertex 27, (spiderSimpleGraph 27).degree x ≤
        match x with
        | .center => 27
        | .arm i j => if j.val = i.val + 1 then 1 else 2 := by
      intro x
      cases x with
      | center =>
        have hsub : (spiderSimpleGraph 27).neighborFinset .center ⊆
            Finset.univ.image (fun i : Fin 27 => SpiderVertex.arm i ⟨0, by omega⟩) := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          cases y with
          | center => exact False.elim hy
          | arm i j =>
            have hj0 : j.val = 0 := hy
            rw [Finset.mem_image]
            exact ⟨i, Finset.mem_univ i, by congr 1; exact Fin.ext hj0.symm⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      | arm i j =>
        dsimp only
        by_cases hleaf : j.val = i.val + 1
        · simp only [hleaf, ↓reduceIte]
          have hsub : (spiderSimpleGraph 27).neighborFinset (.arm i j) ⊆
              {.arm i ⟨i.val, by omega⟩} := by
            intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy
            rw [Finset.mem_singleton]
            cases y with
            | center => dsimp [spiderSimpleGraph] at hy; omega
            | arm i' j' =>
              rcases hy with ⟨rfl, h1 | h2⟩
              · have := j'.isLt; omega
              · congr 1; exact Fin.ext (by dsimp only; omega)
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · simp only [hleaf, ↓reduceIte]
          let par : SpiderVertex 27 :=
            if hj0 : j.val = 0 then .center else .arm i ⟨j.val - 1, by omega⟩
          let ch : SpiderVertex 27 := .arm i ⟨j.val + 1, by omega⟩
          have hsub : (spiderSimpleGraph 27).neighborFinset (.arm i j) ⊆ {par, ch} := by
            intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy
            rw [Finset.mem_insert, Finset.mem_singleton]
            cases y with
            | center => left; simp [par, show j.val = 0 from hy]
            | arm i' j' =>
              rcases hy with ⟨rfl, h1 | h2⟩
              · right; dsimp [ch]; congr 1; exact Fin.ext h1.symm
              · left; simp only [par, dite_eq_right_of_eq_false (eq_false (by omega : j.val ≠ 0))]
                congr 1; exact Fin.ext (by dsimp only; omega)
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have h1 : (∑ x : SpiderVertex 27, (spiderSimpleGraph 27).degree x *
        spiderSeqGraph27.underlyingSimpleGraph.degree x) =
        ∑ x : SpiderVertex 27, (spiderSimpleGraph 27).degree x *
          (spiderSimpleGraph 27).degree x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have hG := hbasic.2.2.2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset, hG]
    rw [h1]
    let f : SpiderVertex 27 → ℕ
      | .center => 27
      | .arm i j => if j.val = i.val + 1 then 1 else 2
    have h2 : (∑ x : SpiderVertex 27, (spiderSimpleGraph 27).degree x *
        (spiderSimpleGraph 27).degree x) ≤ ∑ x : SpiderVertex 27, f x * f x :=
      Finset.sum_le_sum fun x _ => Nat.mul_le_mul (hdeg_le x) (hdeg_le x)
    have h3 : (∑ x : SpiderVertex 27, f x * f x) = 2268 := by
      rw [Fintype.sum_equiv (spiderVertexEquiv 27) _
        (fun o => match o with
          | none => 27 * 27
          | some ⟨i, j⟩ => (if j.val = i.val + 1 then 1 else 2) *
              (if j.val = i.val + 1 then 1 else 2))
        (fun x => by cases x <;> rfl)]
      rw [Fintype.sum_option, Fintype.sum_sigma]
      have harm : ∀ i : Fin 27,
          (∑ j : Fin (i.val + 2),
            (if j.val = i.val + 1 then 1 else 2) * (if j.val = i.val + 1 then 1 else 2)) =
            4 * (i.val + 1) + 1 := by
        intro i
        rw [Fin.sum_univ_eq_sum_range (fun x =>
          (if x = i.val + 1 then 1 else 2) * (if x = i.val + 1 then 1 else 2))]
        rw [Finset.sum_range_succ]
        have hlt : ∑ x ∈ Finset.range (i.val + 1),
            (if x = i.val + 1 then 1 else 2) * (if x = i.val + 1 then 1 else 2) =
            ∑ _x ∈ Finset.range (i.val + 1), 4 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ i.val + 1 := by rw [Finset.mem_range] at hx; omega
          simp [hne]
        rw [hlt]
        simp [Nat.mul_comm]
      simp only [harm]
      decide
    omega
  obtain ⟨w, hexp, hlen⟩ := sequential_connection_exploration_spanning_tree spiderSeqGraph27 hseq hT
    (le_trans hsum_eq (by decide : 2268 ≤ spiderSeqGraph27.lifetime)) v
  exact ⟨w, hexp, le_trans hlen hsum_eq⟩


end

end Papers.arxiv_2505_14046
