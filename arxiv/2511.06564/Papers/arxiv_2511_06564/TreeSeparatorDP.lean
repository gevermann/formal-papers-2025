module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_06564.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# Exact Dynamic Programming for Weighted Tree Separators (Appendix C)

This module formalizes the exact dynamic program for the Weighted `α`-Separator Problem on trees
in Appendix C (`main.tex:883-959`) of Michał Szyfelbein's *Approximating the Average-Case Graph
Search Problem with Non-Uniform Costs* (`arXiv:2511.06564`):

## Main definitions

* `RootedTree`: explicit rooted-tree decomposition of any connected induced subtree of an
  acyclic graph (`buildRootedTree`).
* `SubtreeDP`, `dpCombineStep`, `dpBaseOut`, `computeTreeDP`, `dpWork`: the bottom-up,
  left-to-right dynamic program computing `C_v^{in}`, `C_{v, i}^{out}(w)`, `C_v^{out}(w)`, and
  `C_v` together with an optimal separator (`main.tex:896-958`).
* `treeSeparatorDPOn`, `treeSeparatorDPOnWork`, `treeSeparatorDP`: optimal `k`-bounded and
  weighted `α`-separator algorithms on trees.

## Main results

* `dpCombineStep_baseOut_cases`: exact 3-case equation for `i = 1` (`main.tex:926-931`),
  including the zero-weight case `w = w(v)` highlighted by the paper (`main.tex:887`).
* `treeSeparatorDPOn_subset`, `treeSeparatorDPOn_component_weight_le`,
  `treeSeparatorDPOn_cost_le`, `treeSeparatorDPOnWork_le`: optimality and `O(n · k^2)` work bound
  on any connected subtree.
* `treeSeparatorDP_theorem`: **Theorem `separator`** (`main.tex:889-893`), optimality and
  `O(n · (w(T) / α)^2)` work bound on finite trees.
-/

public section

namespace Papers.arxiv_2511_06564

section RootedTrees

variable {V : Type*}

/-- An explicit rooted tree whose nodes carry vertices of `V`. -/
inductive RootedTree (V : Type*) where
  /-- A node labeled `root` with an ordered list of child subtrees. -/
  | node (root : V) (children : List (RootedTree V)) : RootedTree V

/-- The root vertex of a `RootedTree`. -/
def RootedTree.root : RootedTree V → V
  | .node r _ => r

/-- The ordered list of child subtrees of a `RootedTree`. -/
def RootedTree.children : RootedTree V → List (RootedTree V)
  | .node _ cs => cs

/-- Total number of vertices (nodes) in a `RootedTree`. -/
def RootedTree.size : RootedTree V → ℕ
  | .node _ cs => 1 + (cs.map RootedTree.size).sum

/-- The finset of vertices appearing in a `RootedTree`. -/
def RootedTree.verts [DecidableEq V] : RootedTree V → Finset V
  | .node r cs => insert r (cs.foldr (fun ch acc => ch.verts ∪ acc) ∅)

private theorem mem_foldr_union {α β : Type*} [DecidableEq α] {f : β → Finset α}
    {l : List β} {x : α} :
    x ∈ l.foldr (fun ch acc => f ch ∪ acc) ∅ ↔ ∃ ch ∈ l, x ∈ f ch := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨ch, hch, hx⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨ch, Or.inr hch, hx⟩
    · rintro ⟨ch, rfl | hch, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨ch, hch, hx⟩

/-- Membership in `RootedTree.verts`. -/
theorem RootedTree.mem_verts_node [DecidableEq V] (r : V) (cs : List (RootedTree V)) (x : V) :
    x ∈ (RootedTree.node r cs).verts ↔ x = r ∨ ∃ ch ∈ cs, x ∈ ch.verts := by
  simp [RootedTree.verts, mem_foldr_union]

/-- The root of a `RootedTree` belongs to its vertex set. -/
theorem RootedTree.root_mem_verts [DecidableEq V] (rt : RootedTree V) : rt.root ∈ rt.verts := by
  cases rt with
  | node r cs => exact (RootedTree.mem_verts_node r cs r).mpr (Or.inl rfl)

/-- Structural invariant: `rt` is a faithful rooted-tree decomposition of the induced connected
subtree `T[U]` of an acyclic graph `T`. -/
inductive IsRootedTreeOf [DecidableEq V] (T : SimpleGraph V) :
    Finset V → RootedTree V → Prop
  | node {U : Finset V} (hU : IsConnectedSubset T U) (r : V) (hr : r ∈ U)
      (cs : List (RootedTree V))
      (hNodup : (cs.map RootedTree.verts).Nodup)
      (hComps : ∀ C : Finset V, C ∈ componentsAfterDelete T U {r} ↔ ∃ ch ∈ cs, ch.verts = C)
      (hAdj : ∀ ch ∈ cs, T.Adj r ch.root)
      (hUniqAdj : ∀ ch ∈ cs, ∀ x ∈ ch.verts, T.Adj r x → x = ch.root)
      (hChildren : ∀ ch ∈ cs, IsRootedTreeOf T ch.verts ch) :
      IsRootedTreeOf T U (.node r cs)

/-- The vertex set of a faithful `RootedTree` equals `U`. -/
theorem IsRootedTreeOf.verts_eq [DecidableEq V] {T : SimpleGraph V} {U : Finset V}
    {rt : RootedTree V} (h : IsRootedTreeOf T U rt) : rt.verts = U := by
  cases h with
  | node hU r hr cs hNodup hComps _ _ _ =>
    ext x
    rw [RootedTree.mem_verts_node]
    constructor
    · rintro (rfl | ⟨ch, hch, hx⟩)
      · exact hr
      · have hC : ch.verts ∈ componentsAfterDelete T U {r} := (hComps _).mpr ⟨ch, hch, rfl⟩
        exact subset_of_mem_componentsAfterDelete hC hx
    · intro hxU
      by_cases hxr : x = r
      · exact Or.inl hxr
      · right
        obtain ⟨C, ⟨hC, hxC⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := T) hxU (Finset.notMem_singleton.mpr hxr)
        obtain ⟨ch, hch, rfl⟩ := (hComps C).mp hC
        exact ⟨ch, hch, hxC⟩

/-- The size of a faithful `RootedTree` equals `U.card`. -/
theorem IsRootedTreeOf.size_eq_card [DecidableEq V] {T : SimpleGraph V} {U : Finset V}
    {rt : RootedTree V} (h : IsRootedTreeOf T U rt) : rt.size = U.card := by
  induction h with
  | @node U hU r hr cs hNodup hComps _ _ hChildren ih =>
    simp only [RootedTree.size]
    have hpart : U = insert r ((componentsAfterDelete T U {r}).biUnion id) := by
      rw [biUnion_componentsAfterDelete T U {r}]
      ext v
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun hv => if hvr : v = r then Or.inl hvr else Or.inr ⟨hv, hvr⟩,
        fun h => h.elim (fun e => e ▸ hr) And.left⟩
    have hrNotMem : r ∉ (componentsAfterDelete T U {r}).biUnion id := by
      rw [biUnion_componentsAfterDelete T U {r}]
      simp
    rw [hpart, Finset.card_insert_of_notMem hrNotMem,
      Finset.card_biUnion (pairwiseDisjoint_componentsAfterDelete T U {r})]
    rw [Nat.add_comm]
    congr 1
    have hmap : cs.map RootedTree.size = cs.map (fun ch => ch.verts.card) :=
      List.map_congr_left fun ch hch => ih ch hch
    rw [hmap]
    have htoFinset : (cs.map RootedTree.verts).toFinset = componentsAfterDelete T U {r} := by
      ext C
      simp only [List.mem_toFinset, List.mem_map]
      exact (hComps C).symm
    rw [← htoFinset]
    simp only [id_eq]
    rw [List.sum_toFinset Finset.card hNodup, List.map_map]
    rfl

/-- In an acyclic graph `T`, every component `C ∈ T[U \ {r}]` of a connected subset `U` has a
unique vertex adjacent to `r`. -/
private theorem existsUnique_adj_in_component {T : SimpleGraph V} (hAcyc : T.IsAcyclic)
    {U C : Finset V} (hU : IsConnectedSubset T U) {r : V} (hr : r ∈ U)
    (hC : C ∈ componentsAfterDelete T U {r}) :
    ∃! c, c ∈ C ∧ T.Adj r c := by
  have hCconn := isConnectedSubset_of_mem_componentsAfterDelete hC
  have hCU := subset_of_mem_componentsAfterDelete hC
  have hrNotC : r ∉ C :=
    Finset.disjoint_right.mp (disjoint_of_mem_componentsAfterDelete hC)
      (Finset.mem_singleton_self r)
  obtain ⟨c, hcC, x, hxU, hxNotC, hadj⟩ :=
    hU.exists_adj_crossing hCU hCconn.nonempty ⟨r, hr, hrNotC⟩
  have hxr : x = r := by
    by_contra hne
    obtain ⟨Cx, ⟨hCx, hxCx⟩, _⟩ :=
      existsUnique_mem_componentsAfterDelete (G := T) hxU (Finset.notMem_singleton.mpr hne)
    have hneC : C ≠ Cx := fun hEq => hxNotC (hEq ▸ hxCx)
    exact not_adj_of_mem_componentsAfterDelete_ne hC hCx hneC hcC hxCx hadj
  subst x
  refine ⟨c, ⟨hcC, hadj.symm⟩, ?_⟩
  rintro c' ⟨hc'C, hadj'⟩
  by_contra hne
  classical
  obtain ⟨p⟩ := hCconn.connected ⟨c, hcC⟩ ⟨c', hc'C⟩
  let q := p.toPath
  have hqPath : q.1.IsPath := q.2
  let fEmb := (SimpleGraph.Embedding.induce (G := T) (C : Set V)).toHom
  have hfInj : Function.Injective fEmb :=
    (SimpleGraph.Embedding.induce (G := T) (C : Set V)).injective
  have hPathT : (q.1.map fEmb).IsPath := hqPath.map hfInj
  have hrNotSupp : r ∉ (q.1.map fEmb).support := by
    intro hrMem
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hrMem
    obtain ⟨⟨v, hvC⟩, _, rfl⟩ := hrMem
    exact hrNotC hvC
  have hrNotRev : r ∉ (q.1.map fEmb).reverse.support := by
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
  let p₁ : T.Path r c := ⟨SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil,
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simp [hadj.symm.ne])⟩
  let p₂ : T.Path r c := ⟨SimpleGraph.Walk.cons hadj' (q.1.map fEmb).reverse,
    SimpleGraph.Walk.IsPath.cons hPathT.reverse hrNotRev⟩
  have hEq : p₁ = p₂ := (hAcyc.subsingleton_path r c).elim p₁ p₂
  have hsupp : p₁.1.support = p₂.1.support := congrArg (fun x => x.1.support) hEq
  have hc' : c' ∈ p₂.1.support :=
    List.mem_cons_of_mem r (SimpleGraph.Walk.start_mem_support (q.1.map fEmb).reverse)
  rw [← hsupp] at hc'
  simp only [p₁, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact hadj'.ne rfl
  · exact hne rfl

/-- Build a faithful `RootedTree` for any connected subset `U` of an acyclic graph `T` rooted at
any `r ∈ U`. -/
noncomputable def buildRootedTree [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (r : V) (hr : r ∈ U) : RootedTree V :=
  let comps := (componentsAfterDelete T U {r}).toList
  let cs : List (RootedTree V) := comps.attach.map fun ⟨C, hCmem⟩ =>
    have hC : C ∈ componentsAfterDelete T U {r} := Finset.mem_toList.mp hCmem
    have _hlt : C.card < U.card := card_lt_of_mem_componentsAfterDelete_singleton hr hC
    let hEx := existsUnique_adj_in_component hAcyc hU hr hC
    buildRootedTree T hAcyc C (isConnectedSubset_of_mem_componentsAfterDelete hC)
      hEx.choose hEx.choose_spec.1.1
  RootedTree.node r cs
termination_by U.card

/-- The root of `buildRootedTree` is `r`. -/
theorem root_buildRootedTree [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (r : V) (hr : r ∈ U) :
    (buildRootedTree T hAcyc U hU r hr).root = r := by
  rw [buildRootedTree]
  rfl

/-- `buildRootedTree` satisfies the faithful rooted-tree invariant `IsRootedTreeOf`. -/
theorem isRootedTreeOf_buildRootedTree [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (r : V) (hr : r ∈ U) :
    IsRootedTreeOf T U (buildRootedTree T hAcyc U hU r hr) := by
  induction hN : U.card using Nat.strong_induction_on generalizing U r with
  | ind n ih =>
    rw [buildRootedTree]
    let comps := (componentsAfterDelete T U {r}).toList
    let mkChild : {C // C ∈ comps} → RootedTree V := fun ⟨C, hCmem⟩ =>
      have hC : C ∈ componentsAfterDelete T U {r} := Finset.mem_toList.mp hCmem
      let hEx := existsUnique_adj_in_component hAcyc hU hr hC
      buildRootedTree T hAcyc C (isConnectedSubset_of_mem_componentsAfterDelete hC)
        hEx.choose hEx.choose_spec.1.1
    have hChildSpec : ∀ p : {C // C ∈ comps},
        IsRootedTreeOf T p.1 (mkChild p) := fun ⟨C, hCmem⟩ => by
      have hC : C ∈ componentsAfterDelete T U {r} := Finset.mem_toList.mp hCmem
      have hlt : C.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_singleton hr hC
      let hEx := existsUnique_adj_in_component hAcyc hU hr hC
      exact ih C.card hlt C (isConnectedSubset_of_mem_componentsAfterDelete hC)
        hEx.choose hEx.choose_spec.1.1 rfl
    have hVertsEq : ∀ p : {C // C ∈ comps}, (mkChild p).verts = p.1 :=
      fun p => (hChildSpec p).verts_eq
    refine IsRootedTreeOf.node hU r hr (comps.attach.map mkChild) ?_ ?_ ?_ ?_ ?_
    · rw [List.map_map]
      have hEq : (RootedTree.verts ∘ mkChild) = Subtype.val := by
        funext p
        exact hVertsEq p
      rw [hEq]
      simpa using Finset.nodup_toList (componentsAfterDelete T U {r})
    · intro C
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hC
        have hCmem : C ∈ comps := Finset.mem_toList.mpr hC
        exact ⟨mkChild ⟨C, hCmem⟩, ⟨C, hCmem, rfl⟩, hVertsEq ⟨C, hCmem⟩⟩
      · rintro ⟨_, ⟨C', hC'mem, rfl⟩, rfl⟩
        rw [hVertsEq ⟨C', hC'mem⟩]
        exact Finset.mem_toList.mp hC'mem
    · intro ch hch
      obtain ⟨⟨C, hCmem⟩, _, rfl⟩ := List.mem_map.mp hch
      have hC : C ∈ componentsAfterDelete T U {r} := Finset.mem_toList.mp hCmem
      let hEx := existsUnique_adj_in_component hAcyc hU hr hC
      change T.Adj r (buildRootedTree T hAcyc C _ hEx.choose hEx.choose_spec.1.1).root
      rw [root_buildRootedTree]
      exact hEx.choose_spec.1.2
    · intro ch hch x hx hadj
      obtain ⟨⟨C, hCmem⟩, _, rfl⟩ := List.mem_map.mp hch
      have hC : C ∈ componentsAfterDelete T U {r} := Finset.mem_toList.mp hCmem
      have hxC : x ∈ C := by simpa only [hVertsEq ⟨C, hCmem⟩] using hx
      let hEx := existsUnique_adj_in_component hAcyc hU hr hC
      change x = (buildRootedTree T hAcyc C _ hEx.choose hEx.choose_spec.1.1).root
      rw [root_buildRootedTree]
      exact hEx.unique ⟨hxC, hadj⟩ hEx.choose_spec.1
    · intro ch hch
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hch
      rw [hVertsEq p]
      exact hChildSpec p

end RootedTrees

section TreeDP

variable {V : Type*}

/-- Choose the minimum-cost `Option (ℕ × Finset V)` entry (`none` represents `+∞`). -/
def dpOptMin (a b : Option (ℕ × Finset V)) : Option (ℕ × Finset V) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some p, some q => if p.1 ≤ q.1 then some p else some q

/-- Add two `Option (ℕ × Finset V)` DP entries (cost sum + separator union; `none` absorbs). -/
def dpOptAdd [DecidableEq V] (a b : Option (ℕ × Finset V)) : Option (ℕ × Finset V) :=
  match a, b with
  | some p, some q => some (p.1 + q.1, p.2 ∪ q.2)
  | _, _ => none

private theorem dpOptMin_some_iff {a b : Option (ℕ × Finset V)} {p : ℕ × Finset V} :
    dpOptMin a b = some p → (a = some p ∨ b = some p) := by
  cases a with
  | none =>
    intro h
    exact Or.inr h
  | some pa =>
    cases b with
    | none =>
      intro h
      exact Or.inl h
    | some pb =>
      simp only [dpOptMin]
      intro h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h

private theorem dpOptMin_le_left {a b : Option (ℕ × Finset V)} {pa : ℕ × Finset V}
    (ha : a = some pa) : ∃ p, dpOptMin a b = some p ∧ p.1 ≤ pa.1 := by
  subst ha
  cases b with
  | none => exact ⟨pa, rfl, le_rfl⟩
  | some pb =>
    simp only [dpOptMin]
    split_ifs with h
    · exact ⟨pa, rfl, le_rfl⟩
    · exact ⟨pb, rfl, by omega⟩

private theorem dpOptMin_le_right {a b : Option (ℕ × Finset V)} {pb : ℕ × Finset V}
    (hb : b = some pb) : ∃ p, dpOptMin a b = some p ∧ p.1 ≤ pb.1 := by
  subst hb
  cases a with
  | none => exact ⟨pb, rfl, le_rfl⟩
  | some pa =>
    simp only [dpOptMin]
    split_ifs with h
    · exact ⟨pa, rfl, h⟩
    · exact ⟨pb, rfl, le_rfl⟩

/-- Minimum over `j ∈ 0..m` of `f j` under `dpOptMin`. -/
def dpRangeMin (m : ℕ) (f : ∀ j, j ≤ m → Option (ℕ × Finset V)) : Option (ℕ × Finset V) :=
  match m with
  | 0 => f 0 le_rfl
  | m' + 1 => dpOptMin (dpRangeMin m' fun j hj => f j (Nat.le_succ_of_le hj)) (f (m' + 1) le_rfl)

private theorem dpRangeMin_sound {m : ℕ} {f : ∀ j, j ≤ m → Option (ℕ × Finset V)}
    {p : ℕ × Finset V} (h : dpRangeMin m f = some p) :
    ∃ j, ∃ hj : j ≤ m, f j hj = some p := by
  induction m with
  | zero => exact ⟨0, le_rfl, h⟩
  | succ m' ih =>
    simp only [dpRangeMin] at h
    rcases dpOptMin_some_iff h with h1 | h2
    · obtain ⟨j, hj, hfj⟩ := ih h1
      exact ⟨j, Nat.le_succ_of_le hj, hfj⟩
    · exact ⟨m' + 1, le_rfl, h2⟩

private theorem dpRangeMin_le {m : ℕ} {f : ∀ j, j ≤ m → Option (ℕ × Finset V)}
    {j : ℕ} (hj : j ≤ m) {pj : ℕ × Finset V} (hfj : f j hj = some pj) :
    ∃ p, dpRangeMin m f = some p ∧ p.1 ≤ pj.1 := by
  induction m with
  | zero =>
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact ⟨pj, hfj, le_rfl⟩
  | succ m' ih =>
    simp only [dpRangeMin]
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact dpOptMin_le_right hfj
    · obtain ⟨p1, hp1, hle1⟩ :=
        ih (f := fun j hj => f j (Nat.le_succ_of_le hj)) (Nat.lt_succ_iff.mp hlt) hfj
      obtain ⟨p, hp, hle⟩ := dpOptMin_le_left hp1
      exact ⟨p, hp, hle.trans hle1⟩

/-- DP table bundle for a rooted subtree `T_v`: `best` is `C_v`, `inEntry` is `C_v^{in}`, and
`outTable W` is `C_v^{out}(W)` (`main.tex:898-913`). -/
structure SubtreeDP (V : Type*) (k : ℕ) where
  /-- Optimal separator `(C_v, S_v)` of `T_v`. -/
  best : ℕ × Finset V
  /-- Optimal separator `(C_v^{in}, S_v^{in})` with `v ∈ S_v^{in}`. -/
  inEntry : ℕ × Finset V
  /-- For `0 ≤ W ≤ k`, optimal separator `(C_v^{out}(W), S_v^{out}(W))` with `v ∉ S` and
  `w(H_v) = W` (`none` represents `+∞`). -/
  outTable : Fin (k + 1) → Option (ℕ × Finset V)

/-- Single left-to-right DP transition incorporating one child `chDP` into the prefix table
`prev` (`main.tex:936-940`):
`C_{v, i}^{out}(W) = min(C_{v, i-1}^{out}(W) + C_{c_i}^{in},
  min_{0 ≤ j ≤ W} (C_{v, i-1}^{out}(W - j) + C_{c_i}^{out}(j)))`. -/
def dpCombineStep [DecidableEq V] {k : ℕ}
    (prev : Fin (k + 1) → Option (ℕ × Finset V)) (chDP : SubtreeDP V k) :
    Fin (k + 1) → Option (ℕ × Finset V) :=
  fun W =>
    let branchIn := dpOptAdd (prev W) (some chDP.inEntry)
    let branchOut := dpRangeMin W.1 fun j hj =>
      dpOptAdd (prev ⟨W.1 - j, by omega⟩) (chDP.outTable ⟨j, by omega⟩)
    dpOptMin branchIn branchOut

/-- Base prefix table `C_{v, 0}^{out}(W)` for the single-vertex prefix `{v}` (`main.tex:951-954`):
`0` if `W = w(v) ≤ k`, and `none` (`+∞`) otherwise. -/
def dpBaseOut (w : V → ℕ) (k : ℕ) (v : V) : Fin (k + 1) → Option (ℕ × Finset V) :=
  fun W => if W.1 = w v then some (0, ∅) else none

/-- Bottom-up left-to-right DP solving the Weighted `k`-Bounded Separator Problem on a
`RootedTree` (`main.tex:896-958`). -/
def computeTreeDP [DecidableEq V] (c w : V → ℕ) (k : ℕ) : RootedTree V → SubtreeDP V k
  | .node v cs =>
    let childDPs := cs.map (computeTreeDP c w k)
    let inCost := c v + (childDPs.map (fun d => d.best.1)).sum
    let inSep := insert v (childDPs.foldr (fun d acc => d.best.2 ∪ acc) ∅)
    let inEntry : ℕ × Finset V := (inCost, inSep)
    let outTable := childDPs.foldl dpCombineStep (dpBaseOut w k v)
    let bestOut := dpRangeMin k fun W hW => outTable ⟨W, Nat.lt_succ_of_le hW⟩
    let best := match dpOptMin (some inEntry) bestOut with
      | some p => p
      | none => inEntry
    ⟨best, inEntry, outTable⟩

/-- Explicit operation count of `computeTreeDP` (`main.tex:956-957`):
for each node `v`, initializes `k + 1` base entries, spends `1 + (k + 1) * (k + 2)` steps per
child transition, and scans `k + 1` entries for `C_v`. -/
def dpWork (k : ℕ) : RootedTree V → ℕ
  | .node _ cs =>
    (k + 1) + (k + 1) + cs.length * (1 + (k + 1) * (k + 2)) + (cs.map (dpWork k)).sum

/-- **Appendix C running-time bound (`main.tex:956-957`)**:
`dpWork k rt ≤ 5 * rt.size * (k + 1)^2` (hence `O(n · (w(T) / α)^2)`). -/
theorem dpWork_le (k : ℕ) (rt : RootedTree V) :
    dpWork k rt ≤ 5 * rt.size * (k + 1) ^ 2 := by
  have haux : ∀ n : ℕ, ∀ t : RootedTree V, t.size = n →
      dpWork k t + (1 + (k + 1) * (k + 2)) ≤ 5 * t.size * (k + 1) ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht
      cases t with
      | node v cs =>
        simp only [dpWork, RootedTree.size] at ht ⊢
        have hch_lt : ∀ ch ∈ cs, ch.size < n := by
          intro ch hch
          have hle : ch.size ≤ (cs.map RootedTree.size).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hch)
          omega
        have hsum : (cs.map (dpWork k)).sum + cs.length * (1 + (k + 1) * (k + 2)) ≤
            5 * (cs.map RootedTree.size).sum * (k + 1) ^ 2 := by
          clear v ht
          induction cs with
          | nil => simp
          | cons ch rest ihr =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := ih ch.size (hch_lt ch (List.mem_cons_self ..)) ch rfl
            have h2 := ihr (fun x hx => hch_lt x (List.mem_cons_of_mem ch hx))
            have hmul : 5 * (ch.size + (rest.map RootedTree.size).sum) * (k + 1) ^ 2 =
                5 * ch.size * (k + 1) ^ 2 +
                  5 * (rest.map RootedTree.size).sum * (k + 1) ^ 2 := by
              ring
            rw [hmul]
            have hmul2 : (rest.length + 1) * (1 + (k + 1) * (k + 2)) =
                rest.length * (1 + (k + 1) * (k + 2)) + (1 + (k + 1) * (k + 2)) := by
              ring
            rw [hmul2]
            omega
        have hbase : (k + 1) + (k + 1) + (1 + (k + 1) * (k + 2)) ≤ 5 * 1 * (k + 1) ^ 2 := by
          nlinarith
        have hmul : 5 * (1 + (cs.map RootedTree.size).sum) * (k + 1) ^ 2 =
            5 * 1 * (k + 1) ^ 2 + 5 * (cs.map RootedTree.size).sum * (k + 1) ^ 2 := by
          ring
        rw [hmul]
        omega
  have := haux rt.size rt rfl
  omega

/-- Exact 3-case verification of `C_{v, 1}^{out}(W)` (`main.tex:926-931`), including the
`W = w(v)` case `min(C_{c_1}^{in}, C_{c_1}^{out}(0))` noted in Appendix C (`main.tex:887`). -/
theorem dpCombineStep_baseOut_cases [DecidableEq V] (w : V → ℕ) (k : ℕ) (v : V)
    (chDP : SubtreeDP V k) (W : Fin (k + 1)) :
    (W.1 < w v → dpCombineStep (dpBaseOut w k v) chDP W = none) ∧
    (W.1 = w v →
      (dpCombineStep (dpBaseOut w k v) chDP W).map Prod.fst =
        (dpOptMin (some chDP.inEntry) (chDP.outTable ⟨0, Nat.zero_lt_succ k⟩)).map Prod.fst) ∧
    (w v < W.1 →
      (dpCombineStep (dpBaseOut w k v) chDP W).map Prod.fst =
        (chDP.outTable ⟨W.1 - w v, by omega⟩).map Prod.fst) := by
  have hrange_none : ∀ (m : ℕ) (f : ∀ j, j ≤ m → Option (ℕ × Finset V)),
      (∀ j (hj : j ≤ m), f j hj = none) → dpRangeMin m f = none := by
    intro m
    induction m with
    | zero => intro f hf; exact hf 0 le_rfl
    | succ m' ih =>
      intro f hf
      simp only [dpRangeMin, hf (m' + 1) le_rfl]
      rw [ih (fun j hj => f j (Nat.le_succ_of_le hj)) (fun j hj => hf j (Nat.le_succ_of_le hj))]
      rfl
  have hrange_single : ∀ (m : ℕ) (f : ∀ j, j ≤ m → Option (ℕ × Finset V)) (j₀ : ℕ) (hj₀ : j₀ ≤ m),
      (∀ j (hj : j ≤ m), j ≠ j₀ → f j hj = none) → dpRangeMin m f = f j₀ hj₀ := by
    intro m
    induction m with
    | zero =>
      intro f j₀ hj₀ _
      have h0 : j₀ = 0 := Nat.le_zero.mp hj₀
      subst h0
      rfl
    | succ m' ih =>
      intro f j₀ hj₀ hother
      simp only [dpRangeMin]
      rcases Nat.eq_or_lt_of_le hj₀ with rfl | hlt
      · rw [hrange_none m' (fun j hj => f j (Nat.le_succ_of_le hj))
          (fun j hj => hother j (Nat.le_succ_of_le hj) (by omega))]
        rfl
      · rw [hother (m' + 1) le_rfl (by omega),
          ih (fun j hj => f j (Nat.le_succ_of_le hj)) j₀ (Nat.lt_succ_iff.mp hlt)
            (fun j hj hne => hother j (Nat.le_succ_of_le hj) hne)]
        cases f j₀ hj₀ <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    simp only [dpCombineStep, dpBaseOut, show ¬(W.1 = w v) by omega, ↓reduceIte]
    rw [hrange_none W.1 _ fun j hj => by
      simp [show ¬(W.1 - j = w v) by omega, dpOptAdd]]
    rfl
  · intro heq
    cases W with
    | mk wv hwv =>
      dsimp only at heq
      subst heq
      simp only [dpCombineStep, dpBaseOut, ↓reduceIte]
      have hsingle := hrange_single (w v)
        (fun j hj => dpOptAdd (if w v - j = w v then some (0, ∅) else none)
          (chDP.outTable ⟨j, by omega⟩)) 0 (Nat.zero_le _)
        (fun j hj hne => by
          have hne' : w v - j ≠ w v := by omega
          simp [hne', dpOptAdd])
      rw [hsingle]
      simp only [Nat.sub_zero, ↓reduceIte]
      cases chDP.outTable ⟨0, Nat.zero_lt_succ k⟩ with
      | none => simp [dpOptAdd, dpOptMin]
      | some p =>
        simp only [dpOptAdd, Nat.zero_add, Finset.empty_union, dpOptMin]
  · intro hgt
    simp only [dpCombineStep, dpBaseOut, show ¬(W.1 = w v) by omega, ↓reduceIte]
    have hsingle := hrange_single W.1
      (fun j hj => dpOptAdd (if W.1 - j = w v then some (0, ∅) else none)
        (chDP.outTable ⟨j, by omega⟩)) (W.1 - w v) (Nat.sub_le _ _)
      (fun j hj hne => by
        have hne' : W.1 - j ≠ w v := by omega
        simp [hne', dpOptAdd])
    rw [hsingle]
    have hsub : W.1 - (W.1 - w v) = w v := by omega
    simp only [hsub, ↓reduceIte, dpOptAdd, dpOptMin]
    cases chDP.outTable ⟨W.1 - w v, by omega⟩ <;> simp

/-- Prefix vertex set `T_{v, cs}` consisting of `v` and all child subtrees in `cs`. -/
private def prefixVerts [DecidableEq V] (v : V) (cs : List (RootedTree V)) : Finset V :=
  insert v (cs.foldr (fun ch acc => ch.verts ∪ acc) ∅)

private theorem prefixVerts_nil [DecidableEq V] (v : V) : prefixVerts v [] = {v} := by
  simp [prefixVerts]

private theorem prefixVerts_append_singleton [DecidableEq V] (v : V) (cs : List (RootedTree V))
    (ch : RootedTree V) :
    prefixVerts v (cs ++ [ch]) = prefixVerts v cs ∪ ch.verts := by
  ext x
  simp only [prefixVerts, Finset.mem_insert, mem_foldr_union, List.mem_append,
    List.mem_singleton, Finset.mem_union]
  constructor
  · rintro (rfl | ⟨c, hc | rfl, hx⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨c, hc, hx⟩)
    · exact Or.inr hx
  · rintro ((rfl | ⟨c, hc, hx⟩) | hx)
    · exact Or.inl rfl
    · exact Or.inr ⟨c, Or.inl hc, hx⟩
    · exact Or.inr ⟨ch, Or.inr rfl, hx⟩

/-- No edge in `T` connects two vertices from distinct subtrees in `cs`, and the only edge from
`v` into `ch.verts` goes to `ch.root`. -/
private theorem no_edge_between_prefix_and_child [DecidableEq V] {T : SimpleGraph V}
    {U : Finset V} {v : V} {cs : List (RootedTree V)}
    (hComps : ∀ C : Finset V, C ∈ componentsAfterDelete T U {v} ↔ ∃ ch ∈ cs, ch.verts = C)
    (hNodup : (cs.map RootedTree.verts).Nodup)
    {p₁ p₂ : List (RootedTree V)} {ch : RootedTree V}
    (hsplit : cs = p₁ ++ ch :: p₂) :
    Disjoint (prefixVerts v p₁) ch.verts ∧
    ∀ a ∈ prefixVerts v p₁, ∀ b ∈ ch.verts, T.Adj a b → a = v := by
  have hch_mem : ch ∈ cs := by rw [hsplit]; simp
  have hch_comp : ch.verts ∈ componentsAfterDelete T U {v} := (hComps _).mpr ⟨ch, hch_mem, rfl⟩
  have hvNotCh : v ∉ ch.verts :=
    Finset.disjoint_right.mp (disjoint_of_mem_componentsAfterDelete hch_comp)
      (Finset.mem_singleton_self v)
  have hne_verts : ∀ c ∈ p₁, c.verts ≠ ch.verts := by
    intro c hc hEq
    rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hNodup
    exact hNodup.2.2 c.verts (List.mem_map_of_mem hc) ch.verts (List.mem_cons_self ..) hEq
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [prefixVerts, Finset.mem_insert, mem_foldr_union] at hx₁
    rcases hx₁ with rfl | ⟨c, hc, hxc⟩
    · exact hvNotCh hx₂
    · have hc_comp : c.verts ∈ componentsAfterDelete T U {v} :=
        (hComps _).mpr ⟨c, by rw [hsplit]; exact List.mem_append_left _ hc, rfl⟩
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_componentsAfterDelete T U {v} hc_comp hch_comp (hne_verts c hc)) hxc hx₂
  · intro a ha b hb hadj
    simp only [prefixVerts, Finset.mem_insert, mem_foldr_union] at ha
    rcases ha with rfl | ⟨c, hc, hac⟩
    · rfl
    · have hc_comp : c.verts ∈ componentsAfterDelete T U {v} :=
        (hComps _).mpr ⟨c, by rw [hsplit]; exact List.mem_append_left _ hc, rfl⟩
      exact absurd hadj
        (not_adj_of_mem_componentsAfterDelete_ne hc_comp hch_comp (hne_verts c hc) hac hb)

/-- Gluing two disjoint induced vertex sets `A` and `B` when the only edges between `A \ S_A` and
`B \ S_B` are absent (`u ∈ S_B`, where `u` is the unique neighbor of `v` in `B`): components stay
disjoint and unchanged. -/
private theorem componentsAfterDelete_union_separated [DecidableEq V] {T : SimpleGraph V}
    {A B SA SB : Finset V} (hDisjAB : Disjoint A B) (hSA : SA ⊆ A) (hSB : SB ⊆ B)
    (hNoEdge : ∀ a ∈ A, a ∉ SA → ∀ b ∈ B, b ∉ SB → ¬T.Adj a b) :
    componentsAfterDelete T (A ∪ B) (SA ∪ SB) =
      componentsAfterDelete T A SA ∪ componentsAfterDelete T B SB := by
  have hSA_B : Disjoint SA B := Finset.disjoint_of_subset_left hSA hDisjAB
  have hSB_A : Disjoint SB A := Finset.disjoint_of_subset_left hSB hDisjAB.symm
  ext H
  simp only [Finset.mem_union]
  constructor
  · intro hH
    have hHconn := isConnectedSubset_of_mem_componentsAfterDelete hH
    have hHAB : H ⊆ A ∪ B := subset_of_mem_componentsAfterDelete hH
    have hHdisjS : Disjoint H (SA ∪ SB) := disjoint_of_mem_componentsAfterDelete hH
    by_cases hHA : (H ∩ A).Nonempty
    · left
      have hsubA : H ⊆ A := by
        by_contra hnot
        have hex : ∃ b ∈ H, b ∉ H ∩ A := by
          rw [Finset.not_subset] at hnot
          obtain ⟨b, hbH, hbNotA⟩ := hnot
          exact ⟨b, hbH, fun h => hbNotA (Finset.mem_inter.mp h).2⟩
        obtain ⟨a, ha, b, hbH, hbNotHA, hadj⟩ :=
          hHconn.exists_adj_crossing Finset.inter_subset_left hHA hex
        have haH : a ∈ H := (Finset.mem_inter.mp ha).1
        have haA : a ∈ A := (Finset.mem_inter.mp ha).2
        have hbNotA : b ∉ A := fun h => hbNotHA (Finset.mem_inter.mpr ⟨hbH, h⟩)
        have hbB : b ∈ B := (Finset.mem_union.mp (hHAB hbH)).resolve_left hbNotA
        have haNotSA : a ∉ SA := fun h =>
          Finset.disjoint_left.mp hHdisjS haH (Finset.mem_union_left SB h)
        have hbNotSB : b ∉ SB := fun h =>
          Finset.disjoint_left.mp hHdisjS hbH (Finset.mem_union_right SA h)
        exact hNoEdge a haA haNotSA b hbB hbNotSB hadj
      apply mem_componentsAfterDelete_of_closed hHconn hsubA
        (Finset.disjoint_of_subset_right Finset.subset_union_left hHdisjS)
      intro u hu v hvA hvNotSA hadj
      have hvNotSB : v ∉ SB := Finset.disjoint_right.mp hSB_A hvA
      have hvNotS : v ∉ SA ∪ SB := fun h => (Finset.mem_union.mp h).elim hvNotSA hvNotSB
      obtain ⟨Hv, ⟨hHv, hvHv⟩, _⟩ :=
        existsUnique_mem_componentsAfterDelete (G := T) (Finset.mem_union_left B hvA) hvNotS
      by_cases hEq : H = Hv
      · rwa [hEq]
      · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hH hHv hEq hu hvHv)
    · right
      have hsubB : H ⊆ B := by
        intro x hx
        have hxNotA : x ∉ A := fun hxA => hHA ⟨x, Finset.mem_inter.mpr ⟨hx, hxA⟩⟩
        exact (Finset.mem_union.mp (hHAB hx)).resolve_left hxNotA
      apply mem_componentsAfterDelete_of_closed hHconn hsubB
        (Finset.disjoint_of_subset_right Finset.subset_union_right hHdisjS)
      intro u hu v hvB hvNotSB hadj
      have hvNotSA : v ∉ SA := Finset.disjoint_right.mp hSA_B hvB
      have hvNotS : v ∉ SA ∪ SB := fun h => (Finset.mem_union.mp h).elim hvNotSA hvNotSB
      obtain ⟨Hv, ⟨hHv, hvHv⟩, _⟩ :=
        existsUnique_mem_componentsAfterDelete (G := T) (Finset.mem_union_right A hvB) hvNotS
      by_cases hEq : H = Hv
      · rwa [hEq]
      · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hH hHv hEq hu hvHv)
  · rintro (hHA | hHB)
    · have hHconn := isConnectedSubset_of_mem_componentsAfterDelete hHA
      have hHAsub := subset_of_mem_componentsAfterDelete hHA
      have hHdisjSA := disjoint_of_mem_componentsAfterDelete hHA
      have hHdisjSB : Disjoint H SB := Finset.disjoint_of_subset_left hHAsub hSB_A.symm
      apply mem_componentsAfterDelete_of_closed hHconn (hHAsub.trans Finset.subset_union_left)
        (Finset.disjoint_union_right.mpr ⟨hHdisjSA, hHdisjSB⟩)
      intro u hu v hvAB hvNotS hadj
      have huA : u ∈ A := hHAsub hu
      have huNotSA : u ∉ SA := Finset.disjoint_left.mp hHdisjSA hu
      have hvNotSA : v ∉ SA := fun h => hvNotS (Finset.mem_union_left SB h)
      have hvNotSB : v ∉ SB := fun h => hvNotS (Finset.mem_union_right SA h)
      have hvA : v ∈ A := (Finset.mem_union.mp hvAB).resolve_right
        (fun hvB => hNoEdge u huA huNotSA v hvB hvNotSB hadj)
      obtain ⟨Hv, ⟨hHv, hvHv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := T) hvA hvNotSA
      by_cases hEq : H = Hv
      · rwa [hEq]
      · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hHA hHv hEq hu hvHv)
    · have hHconn := isConnectedSubset_of_mem_componentsAfterDelete hHB
      have hHBsub := subset_of_mem_componentsAfterDelete hHB
      have hHdisjSB := disjoint_of_mem_componentsAfterDelete hHB
      have hHdisjSA : Disjoint H SA := Finset.disjoint_of_subset_left hHBsub hSA_B.symm
      apply mem_componentsAfterDelete_of_closed hHconn (hHBsub.trans Finset.subset_union_right)
        (Finset.disjoint_union_right.mpr ⟨hHdisjSA, hHdisjSB⟩)
      intro u hu v hvAB hvNotS hadj
      have huB : u ∈ B := hHBsub hu
      have huNotSB : u ∉ SB := Finset.disjoint_left.mp hHdisjSB hu
      have hvNotSA : v ∉ SA := fun h => hvNotS (Finset.mem_union_left SB h)
      have hvNotSB : v ∉ SB := fun h => hvNotS (Finset.mem_union_right SA h)
      have hvB : v ∈ B := (Finset.mem_union.mp hvAB).resolve_left
        (fun hvA => hNoEdge v hvA hvNotSA u huB huNotSB hadj.symm)
      obtain ⟨Hv, ⟨hHv, hvHv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := T) hvB hvNotSB
      by_cases hEq : H = Hv
      · rwa [hEq]
      · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hHB hHv hEq hu hvHv)

/-- Gluing two disjoint induced vertex sets `A` and `B` across a single bridge edge `T.Adj v u`
(`v ∈ A \ SA`, `u ∈ B \ SB`): the component `Hv` of `v` in `A \ SA` and the component `Hu` of `u`
in `B \ SB` merge into `Hv ∪ Hu`, while all other components stay unchanged. -/
private theorem componentsAfterDelete_union_bridge [DecidableEq V] {T : SimpleGraph V}
    {A B SA SB Hv Hu : Finset V} {v u : V}
    (hDisjAB : Disjoint A B) (hSA : SA ⊆ A) (hSB : SB ⊆ B)
    (hBridge : T.Adj v u)
    (hOnlyEdge : ∀ a ∈ A, ∀ b ∈ B, T.Adj a b → a = v ∧ b = u)
    (hHv : Hv ∈ componentsAfterDelete T A SA) (hvIn : v ∈ Hv)
    (hHu : Hu ∈ componentsAfterDelete T B SB) (huIn : u ∈ Hu) :
    Hv ∪ Hu ∈ componentsAfterDelete T (A ∪ B) (SA ∪ SB) ∧
    ∀ H ∈ componentsAfterDelete T (A ∪ B) (SA ∪ SB),
      H = Hv ∪ Hu ∨
      (H ∈ componentsAfterDelete T A SA ∧ H ≠ Hv) ∨
      (H ∈ componentsAfterDelete T B SB ∧ H ≠ Hu) := by
  have hSA_B : Disjoint SA B := Finset.disjoint_of_subset_left hSA hDisjAB
  have hSB_A : Disjoint SB A := Finset.disjoint_of_subset_left hSB hDisjAB.symm
  have hHvA : Hv ⊆ A := subset_of_mem_componentsAfterDelete hHv
  have hHuB : Hu ⊆ B := subset_of_mem_componentsAfterDelete hHu
  have hHvConn := isConnectedSubset_of_mem_componentsAfterDelete hHv
  have hHuConn := isConnectedSubset_of_mem_componentsAfterDelete hHu
  have hUnionConn : IsConnectedSubset T (Hv ∪ Hu) := by
    rw [isConnectedSubset_iff]
    refine ⟨⟨v, Finset.mem_union_left Hu hvIn⟩,
      { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_,
        nonempty := ⟨⟨v, Finset.mem_union_left Hu hvIn⟩⟩ }⟩
    let fA : T.induce (Hv : Set V) →g T.induce ((Hv ∪ Hu : Finset V) : Set V) :=
      ⟨fun x => ⟨x.1, Finset.mem_union_left Hu x.2⟩, fun h => h⟩
    let fB : T.induce (Hu : Set V) →g T.induce ((Hv ∪ Hu : Finset V) : Set V) :=
      ⟨fun x => ⟨x.1, Finset.mem_union_right Hv x.2⟩, fun h => h⟩
    have liftA : ∀ {a b : (Hv : Set V)}, (T.induce (Hv : Set V)).Reachable a b →
        (T.induce ((Hv ∪ Hu : Finset V) : Set V)).Reachable
          ⟨a.1, Finset.mem_union_left Hu a.2⟩ ⟨b.1, Finset.mem_union_left Hu b.2⟩ :=
      fun hr => hr.map fA
    have liftB : ∀ {a b : (Hu : Set V)}, (T.induce (Hu : Set V)).Reachable a b →
        (T.induce ((Hv ∪ Hu : Finset V) : Set V)).Reachable
          ⟨a.1, Finset.mem_union_right Hv a.2⟩ ⟨b.1, Finset.mem_union_right Hv b.2⟩ :=
      fun hr => hr.map fB
    have hvu : (T.induce ((Hv ∪ Hu : Finset V) : Set V)).Reachable
        ⟨v, Finset.mem_union_left Hu hvIn⟩ ⟨u, Finset.mem_union_right Hv huIn⟩ :=
      SimpleGraph.Adj.reachable hBridge
    have hx' : x ∈ Hv ∨ x ∈ Hu := Finset.mem_union.mp hx
    have hy' : y ∈ Hv ∨ y ∈ Hu := Finset.mem_union.mp hy
    rcases hx' with hxA | hxB <;> rcases hy' with hyA | hyB
    · exact liftA (hHvConn.connected ⟨x, hxA⟩ ⟨y, hyA⟩)
    · exact (liftA (hHvConn.connected ⟨x, hxA⟩ ⟨v, hvIn⟩)).trans
        (hvu.trans (liftB (hHuConn.connected ⟨u, huIn⟩ ⟨y, hyB⟩)))
    · exact (liftB (hHuConn.connected ⟨x, hxB⟩ ⟨u, huIn⟩)).trans
        (hvu.symm.trans (liftA (hHvConn.connected ⟨v, hvIn⟩ ⟨y, hyA⟩)))
    · exact liftB (hHuConn.connected ⟨x, hxB⟩ ⟨y, hyB⟩)
  have hUnionSub : Hv ∪ Hu ⊆ A ∪ B := Finset.union_subset_union hHvA hHuB
  have hUnionDisj : Disjoint (Hv ∪ Hu) (SA ∪ SB) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨disjoint_of_mem_componentsAfterDelete hHv,
        Finset.disjoint_of_subset_left hHvA hSB_A.symm⟩,
      ⟨Finset.disjoint_of_subset_left hHuB hSA_B.symm,
        disjoint_of_mem_componentsAfterDelete hHu⟩⟩
  have hMerged : Hv ∪ Hu ∈ componentsAfterDelete T (A ∪ B) (SA ∪ SB) := by
    apply mem_componentsAfterDelete_of_closed hUnionConn hUnionSub hUnionDisj
    intro a ha b hbAB hbNotS hadj
    have hbNotSA : b ∉ SA := fun h => hbNotS (Finset.mem_union_left SB h)
    have hbNotSB : b ∉ SB := fun h => hbNotS (Finset.mem_union_right SA h)
    rw [Finset.mem_union]
    rcases Finset.mem_union.mp ha with haV | haU
    · rcases Finset.mem_union.mp hbAB with hbA | hbB
      · left
        obtain ⟨Hb, ⟨hHb, hbHb⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := T) hbA hbNotSA
        by_cases hEq : Hv = Hb
        · rwa [hEq]
        · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hHv hHb hEq haV hbHb)
      · right
        have hEq := (hOnlyEdge a (hHvA haV) b hbB hadj).2
        exact hEq ▸ huIn
    · rcases Finset.mem_union.mp hbAB with hbA | hbB
      · left
        have hEq := (hOnlyEdge b hbA a (hHuB haU) hadj.symm).1
        exact hEq ▸ hvIn
      · right
        obtain ⟨Hb, ⟨hHb, hbHb⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := T) hbB hbNotSB
        by_cases hEq : Hu = Hb
        · rwa [hEq]
        · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hHu hHb hEq haU hbHb)
  refine ⟨hMerged, fun H hH => ?_⟩
  by_cases hEq : H = Hv ∪ Hu
  · exact Or.inl hEq
  · right
    have hDisjM := pairwiseDisjoint_componentsAfterDelete T (A ∪ B) (SA ∪ SB) hH hMerged hEq
    have hvNotH : v ∉ H := Finset.disjoint_right.mp hDisjM (Finset.mem_union_left Hu hvIn)
    have huNotH : u ∉ H := Finset.disjoint_right.mp hDisjM (Finset.mem_union_right Hv huIn)
    have hHconn := isConnectedSubset_of_mem_componentsAfterDelete hH
    have hHAB := subset_of_mem_componentsAfterDelete hH
    have hHdisjS := disjoint_of_mem_componentsAfterDelete hH
    by_cases hHA : (H ∩ A).Nonempty
    · left
      have hsubA : H ⊆ A := by
        by_contra hnot
        have hex : ∃ b ∈ H, b ∉ H ∩ A := by
          rw [Finset.not_subset] at hnot
          obtain ⟨b, hbH, hbNotA⟩ := hnot
          exact ⟨b, hbH, fun h => hbNotA (Finset.mem_inter.mp h).2⟩
        obtain ⟨a, ha, b, hbH, hbNotHA, hadj⟩ :=
          hHconn.exists_adj_crossing Finset.inter_subset_left hHA hex
        have haH : a ∈ H := (Finset.mem_inter.mp ha).1
        have haA : a ∈ A := (Finset.mem_inter.mp ha).2
        have hbNotA : b ∉ A := fun h => hbNotHA (Finset.mem_inter.mpr ⟨hbH, h⟩)
        have hbB : b ∈ B := (Finset.mem_union.mp (hHAB hbH)).resolve_left hbNotA
        exact hvNotH ((hOnlyEdge a haA b hbB hadj).1 ▸ haH)
      refine ⟨?_, fun hEqV => hvNotH (hEqV ▸ hvIn)⟩
      apply mem_componentsAfterDelete_of_closed hHconn hsubA
        (Finset.disjoint_of_subset_right Finset.subset_union_left hHdisjS)
      intro a ha b hbA hbNotSA hadj
      have hbNotSB : b ∉ SB := Finset.disjoint_right.mp hSB_A hbA
      have hbNotS : b ∉ SA ∪ SB := fun h => (Finset.mem_union.mp h).elim hbNotSA hbNotSB
      obtain ⟨Hb, ⟨hHb, hbHb⟩, _⟩ :=
        existsUnique_mem_componentsAfterDelete (G := T) (Finset.mem_union_left B hbA) hbNotS
      by_cases hEqH : H = Hb
      · rwa [hEqH]
      · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hH hHb hEqH ha hbHb)
    · right
      have hsubB : H ⊆ B := by
        intro x hx
        have hxNotA : x ∉ A := fun hxA => hHA ⟨x, Finset.mem_inter.mpr ⟨hx, hxA⟩⟩
        exact (Finset.mem_union.mp (hHAB hx)).resolve_left hxNotA
      refine ⟨?_, fun hEqU => huNotH (hEqU ▸ huIn)⟩
      apply mem_componentsAfterDelete_of_closed hHconn hsubB
        (Finset.disjoint_of_subset_right Finset.subset_union_right hHdisjS)
      intro a ha b hbB hbNotSB hadj
      have hbNotSA : b ∉ SA := Finset.disjoint_right.mp hSA_B hbB
      have hbNotS : b ∉ SA ∪ SB := fun h => (Finset.mem_union.mp h).elim hbNotSA hbNotSB
      obtain ⟨Hb, ⟨hHb, hbHb⟩, _⟩ :=
        existsUnique_mem_componentsAfterDelete (G := T) (Finset.mem_union_right A hbB) hbNotS
      by_cases hEqH : H = Hb
      · rwa [hEqH]
      · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hH hHb hEqH ha hbHb)

/-- Full correctness invariant for `computeTreeDP`: soundness and optimality of `best`, `inEntry`,
and `outTable` on any faithful rooted subtree `rt` of `T`. -/
private def DPOk (T : SimpleGraph V) (c w : V → ℕ) (k : ℕ)
    (U : Finset V) (v : V) (dp : SubtreeDP V k) : Prop :=
  -- `best` is a valid `k`-bounded separator on `U` with exact cost
  (dp.best.2 ⊆ U ∧ setCost c dp.best.2 = dp.best.1 ∧
    ∀ H ∈ componentsAfterDelete T U dp.best.2, setWeight w H ≤ k) ∧
  -- `best` is optimal among all `k`-bounded separators on `U`
  (∀ S ⊆ U, (∀ H ∈ componentsAfterDelete T U S, setWeight w H ≤ k) → dp.best.1 ≤ setCost c S) ∧
  -- `inEntry` is a valid `k`-bounded separator on `U` containing `v`
  (dp.inEntry.2 ⊆ U ∧ v ∈ dp.inEntry.2 ∧ setCost c dp.inEntry.2 = dp.inEntry.1 ∧
    ∀ H ∈ componentsAfterDelete T U dp.inEntry.2, setWeight w H ≤ k) ∧
  -- `inEntry` is optimal among all `k`-bounded separators on `U` containing `v`
  (∀ S ⊆ U, v ∈ S → (∀ H ∈ componentsAfterDelete T U S, setWeight w H ≤ k) →
    dp.inEntry.1 ≤ setCost c S) ∧
  -- `outTable W` soundness
  (∀ W : Fin (k + 1), ∀ p, dp.outTable W = some p →
    p.2 ⊆ U ∧ v ∉ p.2 ∧ setCost c p.2 = p.1 ∧
    (∀ H ∈ componentsAfterDelete T U p.2, setWeight w H ≤ k) ∧
    (∃ Hv ∈ componentsAfterDelete T U p.2, v ∈ Hv ∧ setWeight w Hv = W.1)) ∧
  -- `outTable W` optimality
  (∀ S ⊆ U, v ∉ S → ∀ (hBound : ∀ H ∈ componentsAfterDelete T U S, setWeight w H ≤ k),
    ∀ (Hv : Finset V) (hHv : Hv ∈ componentsAfterDelete T U S), v ∈ Hv →
      ∃ p, dp.outTable ⟨setWeight w Hv, Nat.lt_succ_of_le (hBound Hv hHv)⟩ = some p ∧
        p.1 ≤ setCost c S)

/-- Prefix table invariant for `dpCombineStep` fold over a prefix `pref` of children of `v`. -/
private def PrefixOk [DecidableEq V] (T : SimpleGraph V) (c w : V → ℕ) (k : ℕ)
    (v : V) (pref : List (RootedTree V)) (tbl : Fin (k + 1) → Option (ℕ × Finset V)) : Prop :=
  (∀ W : Fin (k + 1), ∀ p, tbl W = some p →
    p.2 ⊆ prefixVerts v pref ∧ v ∉ p.2 ∧ setCost c p.2 = p.1 ∧
    (∀ H ∈ componentsAfterDelete T (prefixVerts v pref) p.2, setWeight w H ≤ k) ∧
    (∃ Hv ∈ componentsAfterDelete T (prefixVerts v pref) p.2, v ∈ Hv ∧ setWeight w Hv = W.1)) ∧
  (∀ S ⊆ prefixVerts v pref, v ∉ S →
    ∀ (hBound : ∀ H ∈ componentsAfterDelete T (prefixVerts v pref) S, setWeight w H ≤ k),
    ∀ (Hv : Finset V) (hHv : Hv ∈ componentsAfterDelete T (prefixVerts v pref) S), v ∈ Hv →
      ∃ p, tbl ⟨setWeight w Hv, Nat.lt_succ_of_le (hBound Hv hHv)⟩ = some p ∧ p.1 ≤ setCost c S)

private theorem prefixOk_nil [DecidableEq V] (T : SimpleGraph V) (c w : V → ℕ) (k : ℕ) (v : V) :
    PrefixOk T c w k v [] (dpBaseOut w k v) := by
  refine ⟨?_, ?_⟩
  · intro W p hp
    simp only [dpBaseOut] at hp
    by_cases hW : W.1 = w v
    · simp only [hW, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hcomp : componentsAfterDelete T {v} ∅ = {{v}} :=
        componentsAfterDelete_empty_of_connected (isConnectedSubset_singleton T v)
      refine ⟨Finset.empty_subset _, Finset.notMem_empty v, setCost_empty c, ?_, ?_⟩
      · intro H hH
        rw [prefixVerts_nil, hcomp, Finset.mem_singleton] at hH
        subst hH
        rw [setWeight_singleton]
        omega
      · refine ⟨{v}, ?_, Finset.mem_singleton_self v, by rw [setWeight_singleton, hW]⟩
        rw [prefixVerts_nil, hcomp]
        exact Finset.mem_singleton_self _
    · simp [hW] at hp
  · intro S hS hvNotS hBound Hv hHv hvIn
    rw [prefixVerts_nil] at hS hHv
    have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxv : x = v := Finset.mem_singleton.mp (hS hx)
      exact hvNotS (hxv ▸ hx)
    subst hSempty
    have hcomp : componentsAfterDelete T {v} ∅ = {{v}} :=
      componentsAfterDelete_empty_of_connected (isConnectedSubset_singleton T v)
    rw [hcomp, Finset.mem_singleton] at hHv
    subst hHv
    refine ⟨(0, ∅), ?_, Nat.zero_le _⟩
    simp [dpBaseOut, setWeight_singleton]

private theorem prefixOk_step [DecidableEq V] {T : SimpleGraph V} {U : Finset V}
    {c w : V → ℕ} {k : ℕ} {v : V} {cs p₁ p₂ : List (RootedTree V)} {ch : RootedTree V}
    (hComps : ∀ C : Finset V, C ∈ componentsAfterDelete T U {v} ↔ ∃ c ∈ cs, c.verts = C)
    (hNodup : (cs.map RootedTree.verts).Nodup)
    (hsplit : cs = p₁ ++ ch :: p₂)
    (hAdj : T.Adj v ch.root)
    (hUniqAdj : ∀ x ∈ ch.verts, T.Adj v x → x = ch.root)
    {prev : Fin (k + 1) → Option (ℕ × Finset V)} {chDP : SubtreeDP V k}
    (hPrev : PrefixOk T c w k v p₁ prev)
    (hCh : DPOk T c w k ch.verts ch.root chDP) :
    PrefixOk T c w k v (p₁ ++ [ch]) (dpCombineStep prev chDP) := by
  obtain ⟨hDisj, hOnlyV⟩ := no_edge_between_prefix_and_child hComps hNodup hsplit
  have hOnlyEdge : ∀ a ∈ prefixVerts v p₁, ∀ b ∈ ch.verts, T.Adj a b → a = v ∧ b = ch.root :=
    fun a ha b hb hadj =>
      let haV := hOnlyV a ha b hb hadj
      ⟨haV, hUniqAdj b hb (haV ▸ hadj)⟩
  have hvInPrev : v ∈ prefixVerts v p₁ := Finset.mem_insert_self v _
  have huInCh : ch.root ∈ ch.verts := ch.root_mem_verts
  refine ⟨?_, ?_⟩
  · -- Soundness
    intro W p hp
    simp only [dpCombineStep] at hp
    rw [prefixVerts_append_singleton]
    rcases dpOptMin_some_iff hp with hIn | hOut
    · -- Branch 1: `ch.root ∈ S_ch`
      cases hprevW : prev W with
      | none => simp [hprevW, dpOptAdd] at hIn
      | some pA =>
        simp only [hprevW, dpOptAdd, Option.some.injEq] at hIn
        subst hIn
        obtain ⟨hSA, hvNotA, hCostA, hBoundA, Hv, hHv, hvInHv, hWtHv⟩ := hPrev.1 W pA hprevW
        obtain ⟨hSB, huInB, hCostB, hBoundB⟩ := hCh.2.2.1
        have hDisjS : Disjoint pA.2 chDP.inEntry.2 := Disjoint.mono hSA hSB hDisj
        have hNoEdge : ∀ a ∈ prefixVerts v p₁, a ∉ pA.2 → ∀ b ∈ ch.verts, b ∉ chDP.inEntry.2 →
            ¬T.Adj a b := fun a ha _ b hb hbNotB hadj =>
          hbNotB ((hOnlyEdge a ha b hb hadj).2 ▸ huInB)
        have hCompsUnion := componentsAfterDelete_union_separated hDisj hSA hSB hNoEdge
        refine ⟨Finset.union_subset_union hSA hSB, ?_, ?_, ?_, ?_⟩
        · intro hvU
          rcases Finset.mem_union.mp hvU with hvA | hvB
          · exact hvNotA hvA
          · exact Finset.disjoint_left.mp hDisj hvInPrev (hSB hvB)
        · rw [setCost_union_of_disjoint c hDisjS, hCostA, hCostB]
        · intro H hH
          rw [hCompsUnion, Finset.mem_union] at hH
          exact hH.elim (hBoundA H) (hBoundB H)
        · exact ⟨Hv, by rw [hCompsUnion]; exact Finset.mem_union_left _ hHv, hvInHv, hWtHv⟩
    · -- Branch 2: `ch.root ∉ S_ch`, merge `Hv` (weight `W - j`) and `Hu` (weight `j`)
      obtain ⟨j, hj, hAdd⟩ := dpRangeMin_sound hOut
      cases hprevJ : prev ⟨W.1 - j, by omega⟩ with
      | none => simp [hprevJ, dpOptAdd] at hAdd
      | some pA =>
        cases hchJ : chDP.outTable ⟨j, by omega⟩ with
        | none => simp [hprevJ, hchJ, dpOptAdd] at hAdd
        | some pB =>
          simp only [hprevJ, hchJ, dpOptAdd, Option.some.injEq] at hAdd
          subst hAdd
          obtain ⟨hSA, hvNotA, hCostA, hBoundA, Hv, hHv, hvInHv, hWtHv⟩ :=
            hPrev.1 ⟨W.1 - j, by omega⟩ pA hprevJ
          obtain ⟨hSB, huNotB, hCostB, hBoundB, Hu, hHu, huInHu, hWtHu⟩ :=
            hCh.2.2.2.2.1 ⟨j, by omega⟩ pB hchJ
          have hDisjS : Disjoint pA.2 pB.2 := Disjoint.mono hSA hSB hDisj
          have hDisjH : Disjoint Hv Hu := Disjoint.mono
            (subset_of_mem_componentsAfterDelete hHv)
            (subset_of_mem_componentsAfterDelete hHu) hDisj
          obtain ⟨hMerged, hAll⟩ := componentsAfterDelete_union_bridge hDisj hSA hSB hAdj
            hOnlyEdge hHv hvInHv hHu huInHu
          have hWtMerged : setWeight w (Hv ∪ Hu) = W.1 := by
            rw [setWeight_union_of_disjoint w hDisjH, hWtHv, hWtHu]
            dsimp only
            omega
          refine ⟨Finset.union_subset_union hSA hSB, ?_, ?_, ?_, ?_⟩
          · intro hvU
            rcases Finset.mem_union.mp hvU with hvA | hvB
            · exact hvNotA hvA
            · exact Finset.disjoint_left.mp hDisj hvInPrev (hSB hvB)
          · rw [setCost_union_of_disjoint c hDisjS, hCostA, hCostB]
          · intro H hH
            rcases hAll H hH with rfl | ⟨hHA, _⟩ | ⟨hHB, _⟩
            · rw [hWtMerged]
              exact Nat.lt_succ_iff.mp W.2
            · exact hBoundA H hHA
            · exact hBoundB H hHB
          · exact ⟨Hv ∪ Hu, hMerged, Finset.mem_union_left Hu hvInHv, hWtMerged⟩
  · -- Completeness (optimality)
    intro S hS hvNotS hBound Hv hHv hvIn
    rw [prefixVerts_append_singleton] at hS hHv hBound
    let SA := S ∩ prefixVerts v p₁
    let SB := S ∩ ch.verts
    have hSA : SA ⊆ prefixVerts v p₁ := Finset.inter_subset_right
    have hSB : SB ⊆ ch.verts := Finset.inter_subset_right
    have hDisjS : Disjoint SA SB := Disjoint.mono hSA hSB hDisj
    have hSunion : SA ∪ SB = S := by
      ext x
      simp only [SA, SB, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hx => (Finset.mem_union.mp (hS hx)).elim (fun h => Or.inl ⟨hx, h⟩)
          (fun h => Or.inr ⟨hx, h⟩)⟩
    have hCostSplit : setCost c S = setCost c SA + setCost c SB := by
      rw [← hSunion, setCost_union_of_disjoint c hDisjS]
    have hvNotSA : v ∉ SA := fun h => hvNotS (Finset.mem_inter.mp h).1
    have hBoundA : ∀ H ∈ componentsAfterDelete T (prefixVerts v p₁) SA, setWeight w H ≤ k := by
      intro H hH
      obtain ⟨C, hC, hHC⟩ := exists_superset_componentsAfterDelete_of_subset
        (U₂ := prefixVerts v p₁ ∪ ch.verts) (S₂ := S)
        (fun x hx hxNotSA => ⟨Finset.mem_union_left _ hx,
          fun hxS => hxNotSA (Finset.mem_inter.mpr ⟨hxS, hx⟩)⟩) hH
      exact (setWeight_mono w hHC).trans (hBound C hC)
    have hBoundB : ∀ H ∈ componentsAfterDelete T ch.verts SB, setWeight w H ≤ k := by
      intro H hH
      obtain ⟨C, hC, hHC⟩ := exists_superset_componentsAfterDelete_of_subset
        (U₂ := prefixVerts v p₁ ∪ ch.verts) (S₂ := S)
        (fun x hx hxNotSB => ⟨Finset.mem_union_right _ hx,
          fun hxS => hxNotSB (Finset.mem_inter.mpr ⟨hxS, hx⟩)⟩) hH
      exact (setWeight_mono w hHC).trans (hBound C hC)
    obtain ⟨HvA, ⟨hHvA, hvInA⟩, _⟩ :=
      existsUnique_mem_componentsAfterDelete (G := T) hvInPrev hvNotSA
    have hW_le : setWeight w Hv ≤ k := hBound Hv hHv
    by_cases huInS : ch.root ∈ S
    · -- Case 1: `ch.root ∈ S`
      have huInSB : ch.root ∈ SB := Finset.mem_inter.mpr ⟨huInS, huInCh⟩
      have hNoEdge : ∀ a ∈ prefixVerts v p₁, a ∉ SA → ∀ b ∈ ch.verts, b ∉ SB → ¬T.Adj a b :=
        fun a ha _ b hb hbNotB hadj => hbNotB ((hOnlyEdge a ha b hb hadj).2 ▸ huInSB)
      have hCompsUnion := componentsAfterDelete_union_separated hDisj hSA hSB hNoEdge
      rw [hSunion] at hCompsUnion
      have hHvEq : Hv = HvA := by
        have hHvA_mem : HvA ∈ componentsAfterDelete T (prefixVerts v p₁ ∪ ch.verts) S := by
          rw [hCompsUnion]; exact Finset.mem_union_left _ hHvA
        obtain ⟨_, _, huniq⟩ := existsUnique_mem_componentsAfterDelete (G := T)
          (Finset.mem_union_left ch.verts hvInPrev) hvNotS
        exact (huniq Hv ⟨hHv, hvIn⟩).trans (huniq HvA ⟨hHvA_mem, hvInA⟩).symm
      obtain ⟨pA, hpA, hleA⟩ := hPrev.2 SA hSA hvNotSA hBoundA HvA hHvA hvInA
      have hleB : chDP.inEntry.1 ≤ setCost c SB := hCh.2.2.2.1 SB hSB huInSB hBoundB
      have hBranchIn : dpOptAdd (prev ⟨setWeight w Hv, Nat.lt_succ_of_le hW_le⟩)
          (some chDP.inEntry) = some (pA.1 + chDP.inEntry.1, pA.2 ∪ chDP.inEntry.2) := by
        have hEqFin : (⟨setWeight w Hv, Nat.lt_succ_of_le hW_le⟩ : Fin (k + 1)) =
            ⟨setWeight w HvA, Nat.lt_succ_of_le (hBoundA HvA hHvA)⟩ :=
          Fin.ext (congrArg (setWeight w) hHvEq)
        rw [hEqFin, hpA, dpOptAdd]
      obtain ⟨p, hp, hle⟩ := dpOptMin_le_left hBranchIn
      refine ⟨p, hp, ?_⟩
      dsimp at hle
      omega
    · -- Case 2: `ch.root ∉ S`
      have huNotSB : ch.root ∉ SB := fun h => huInS (Finset.mem_inter.mp h).1
      obtain ⟨HuB, ⟨hHuB, huInB⟩, _⟩ :=
        existsUnique_mem_componentsAfterDelete (G := T) huInCh huNotSB
      obtain ⟨hMerged, _⟩ := componentsAfterDelete_union_bridge hDisj hSA hSB hAdj
        hOnlyEdge hHvA hvInA hHuB huInB
      rw [hSunion] at hMerged
      have hHvEq : Hv = HvA ∪ HuB := by
        obtain ⟨_, _, huniq⟩ := existsUnique_mem_componentsAfterDelete (G := T)
          (Finset.mem_union_left ch.verts hvInPrev) hvNotS
        exact (huniq Hv ⟨hHv, hvIn⟩).trans
          (huniq (HvA ∪ HuB) ⟨hMerged, Finset.mem_union_left HuB hvInA⟩).symm
      have hDisjH : Disjoint HvA HuB := Disjoint.mono
        (subset_of_mem_componentsAfterDelete hHvA) (subset_of_mem_componentsAfterDelete hHuB) hDisj
      have hWtEq : setWeight w Hv = setWeight w HvA + setWeight w HuB := by
        rw [hHvEq, setWeight_union_of_disjoint w hDisjH]
      obtain ⟨pA, hpA, hleA⟩ := hPrev.2 SA hSA hvNotSA hBoundA HvA hHvA hvInA
      obtain ⟨pB, hpB, hleB⟩ := hCh.2.2.2.2.2 SB hSB huNotSB hBoundB HuB hHuB huInB
      let j := setWeight w HuB
      have hj : j ≤ setWeight w Hv := by omega
      have hStepAdd : dpOptAdd (prev ⟨setWeight w Hv - j, by omega⟩)
          (chDP.outTable ⟨j, by omega⟩) = some (pA.1 + pB.1, pA.2 ∪ pB.2) := by
        have hEqA : (⟨setWeight w Hv - j, by omega⟩ : Fin (k + 1)) =
            ⟨setWeight w HvA, Nat.lt_succ_of_le (hBoundA HvA hHvA)⟩ :=
          Fin.ext (by dsimp only; omega)
        have hEqB : (⟨j, by omega⟩ : Fin (k + 1)) =
            ⟨setWeight w HuB, Nat.lt_succ_of_le (hBoundB HuB hHuB)⟩ := Fin.ext rfl
        rw [hEqA, hEqB, hpA, hpB, dpOptAdd]
      obtain ⟨pOut, hpOut, hleOut⟩ := dpRangeMin_le
        (f := fun j' hj' => dpOptAdd (prev ⟨setWeight w Hv - j', by omega⟩)
          (chDP.outTable ⟨j', by omega⟩)) hj hStepAdd
      obtain ⟨p, hp, hle⟩ := dpOptMin_le_right hpOut
      refine ⟨p, hp, ?_⟩
      dsimp at hleOut
      omega

/-- Core correctness theorem for `computeTreeDP`: `DPOk` holds on every faithful rooted subtree. -/
private theorem dpOk_computeTreeDP [DecidableEq V] {T : SimpleGraph V} {U : Finset V}
    {rt : RootedTree V} (hrt : IsRootedTreeOf T U rt) (c w : V → ℕ) (k : ℕ) :
    DPOk T c w k U rt.root (computeTreeDP c w k rt) := by
  induction hrt with
  | @node U hU v hv cs hNodup hComps hAdj hUniqAdj hChildren ih =>
    have hPairwise : ∀ {c₁ c₂ : RootedTree V}, c₁ ∈ cs → c₂ ∈ cs → c₁.verts ≠ c₂.verts →
        Disjoint c₁.verts c₂.verts := fun {c₁ c₂} hc₁ hc₂ hne =>
      pairwiseDisjoint_componentsAfterDelete T U {v}
        ((hComps _).mpr ⟨c₁, hc₁, rfl⟩) ((hComps _).mpr ⟨c₂, hc₂, rfl⟩) hne
    -- Prove `PrefixOk` for every prefix of `cs`
    have hPrefixAll : ∀ (p₁ p₂ : List (RootedTree V)), cs = p₁ ++ p₂ →
        PrefixOk T c w k v p₁ ((p₁.map (computeTreeDP c w k)).foldl dpCombineStep
          (dpBaseOut w k v)) := by
      intro p₁
      induction p₁ using List.reverseRecOn with
      | nil =>
        intro _ _
        exact prefixOk_nil T c w k v
      | append_singleton p₁ ch ihp =>
        intro p₂ hsplit
        have hsplit1 : cs = p₁ ++ (ch :: p₂) := by simpa [List.append_assoc] using hsplit
        have hPrev := ihp (ch :: p₂) hsplit1
        have hchMem : ch ∈ cs := by rw [hsplit1]; simp
        have hChOk := ih ch hchMem
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact prefixOk_step hComps hNodup hsplit1 (hAdj ch hchMem) (hUniqAdj ch hchMem) hPrev hChOk
    have hOutFull := hPrefixAll cs [] (List.append_nil cs).symm
    have hPrefVertsFull : prefixVerts v cs = U := by
      have hrtEq := (IsRootedTreeOf.node hU v hv cs hNodup hComps hAdj hUniqAdj hChildren).verts_eq
      simpa [RootedTree.verts, prefixVerts] using hrtEq
    have hOutFull1 : ∀ W : Fin (k + 1), ∀ p,
        (cs.map (computeTreeDP c w k)).foldl dpCombineStep (dpBaseOut w k v) W = some p →
        p.2 ⊆ U ∧ v ∉ p.2 ∧ setCost c p.2 = p.1 ∧
        (∀ H ∈ componentsAfterDelete T U p.2, setWeight w H ≤ k) ∧
        (∃ Hv ∈ componentsAfterDelete T U p.2, v ∈ Hv ∧ setWeight w Hv = W.1) := by
      simpa only [hPrefVertsFull] using hOutFull.1
    have hOutFull2 : ∀ S ⊆ U, v ∉ S →
        ∀ (hBound : ∀ H ∈ componentsAfterDelete T U S, setWeight w H ≤ k),
        ∀ (Hv : Finset V) (hHv : Hv ∈ componentsAfterDelete T U S), v ∈ Hv →
          ∃ p, (cs.map (computeTreeDP c w k)).foldl dpCombineStep (dpBaseOut w k v)
            ⟨setWeight w Hv, Nat.lt_succ_of_le (hBound Hv hHv)⟩ = some p ∧ p.1 ≤ setCost c S := by
      simpa only [hPrefVertsFull] using hOutFull.2
    -- Establish `inEntry` soundness and optimality
    let childDPs := cs.map (computeTreeDP c w k)
    let inCost := c v + (childDPs.map (fun d => d.best.1)).sum
    let inSep := insert v (childDPs.foldr (fun d acc => d.best.2 ∪ acc) ∅)
    have hinSep_sub : inSep ⊆ U := by
      intro x hx
      simp only [inSep, childDPs, Finset.mem_insert, mem_foldr_union, List.mem_map] at hx
      rcases hx with rfl | ⟨_, ⟨ch, hch, rfl⟩, hxch⟩
      · exact hv
      · exact subset_of_mem_componentsAfterDelete ((hComps _).mpr ⟨ch, hch, rfl⟩)
          ((ih ch hch).1.1 hxch)
    have hvInSep : v ∈ inSep := Finset.mem_insert_self v _
    have hinCost_eq : setCost c inSep = inCost := by
      have hfold_cost : ∀ (l : List (RootedTree V)), (∀ ch ∈ l, ch ∈ cs) →
          (l.map RootedTree.verts).Nodup →
          setCost c ((l.map (computeTreeDP c w k)).foldr (fun d acc => d.best.2 ∪ acc) ∅) =
            ((l.map (computeTreeDP c w k)).map (fun d => d.best.1)).sum := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons ch rest ihr =>
          intro hl hnd
          simp only [List.map_cons, List.foldr_cons, List.sum_cons]
          have hchMem : ch ∈ cs := hl ch (List.mem_cons_self ..)
          have hrestMem : ∀ x ∈ rest, x ∈ cs := fun x hx => hl x (List.mem_cons_of_mem ch hx)
          have hnd' := List.nodup_cons.mp hnd
          have hdisj : Disjoint (computeTreeDP c w k ch).best.2
              ((rest.map (computeTreeDP c w k)).foldr (fun d acc => d.best.2 ∪ acc) ∅) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [mem_foldr_union] at hx2
            obtain ⟨_, hd, hx2⟩ := hx2
            obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hd
            have hne : ch.verts ≠ c2.verts := fun hEq =>
              hnd'.1 (hEq ▸ List.mem_map_of_mem hc2)
            exact Finset.disjoint_left.mp (hPairwise hchMem (hrestMem c2 hc2) hne)
              ((ih ch hchMem).1.1 hx1) ((ih c2 (hrestMem c2 hc2)).1.1 hx2)
          rw [setCost_union_of_disjoint c hdisj, (ih ch hchMem).1.2.1, ihr hrestMem hnd'.2]
      have hvNotRest : v ∉ childDPs.foldr (fun d acc => d.best.2 ∪ acc) ∅ := by
        rw [mem_foldr_union]
        rintro ⟨_, hd, hvIn⟩
        obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hd
        have hchComp := (hComps _).mpr ⟨ch, hch, rfl⟩
        exact Finset.disjoint_right.mp (disjoint_of_mem_componentsAfterDelete hchComp)
          (Finset.mem_singleton_self v) ((ih ch hch).1.1 hvIn)
      dsimp only [inSep, inCost]
      rw [setCost_eq_sum, Finset.sum_insert hvNotRest, ← setCost_eq_sum,
        hfold_cost cs (fun _ h => h) hNodup]
    have hinBound : ∀ H ∈ componentsAfterDelete T U inSep, setWeight w H ≤ k := by
      intro H hH
      have hHdisjV : Disjoint H {v} := Finset.disjoint_singleton_right.mpr fun hvH =>
        Finset.disjoint_left.mp (disjoint_of_mem_componentsAfterDelete hH) hvH hvInSep
      obtain ⟨C, ⟨hC, hHC⟩, _⟩ := existsUnique_superset_componentsAfterDelete
        (isConnectedSubset_of_mem_componentsAfterDelete hH)
        (subset_of_mem_componentsAfterDelete hH) hHdisjV
      obtain ⟨ch, hch, rfl⟩ := (hComps C).mp hC
      have hsub : ∀ x ∈ H, x ∈ ch.verts ∧ x ∉ (computeTreeDP c w k ch).best.2 := by
        intro x hx
        refine ⟨hHC hx, fun hxB => Finset.disjoint_left.mp
          (disjoint_of_mem_componentsAfterDelete hH) hx ?_⟩
        exact Finset.mem_insert_of_mem (mem_foldr_union.mpr
          ⟨computeTreeDP c w k ch, List.mem_map_of_mem hch, hxB⟩)
      obtain ⟨H', hH', hHH'⟩ := exists_superset_componentsAfterDelete_of_subset
        (U₁ := H) (S₁ := ∅) (U₂ := ch.verts) (S₂ := (computeTreeDP c w k ch).best.2)
        (fun x hx _ => hsub x hx)
        (by
          rw [componentsAfterDelete_empty_of_connected
            (isConnectedSubset_of_mem_componentsAfterDelete hH)]
          exact Finset.mem_singleton_self H)
      exact (setWeight_mono w hHH').trans ((ih ch hch).1.2.2 H' hH')
    have hinOpt : ∀ S ⊆ U, v ∈ S → (∀ H ∈ componentsAfterDelete T U S, setWeight w H ≤ k) →
        inCost ≤ setCost c S := by
      intro S hSU hvS hBound
      have hcost_ge : ∀ (l : List (RootedTree V)), (∀ ch ∈ l, ch ∈ cs) →
          (l.map RootedTree.verts).Nodup →
          ((l.map (computeTreeDP c w k)).map (fun d => d.best.1)).sum ≤
            setCost c (S ∩ l.foldr (fun ch acc => ch.verts ∪ acc) ∅) := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons ch rest ihr =>
          intro hl hnd
          simp only [List.map_cons, List.sum_cons, List.foldr_cons]
          have hchMem : ch ∈ cs := hl ch (List.mem_cons_self ..)
          have hrestMem : ∀ x ∈ rest, x ∈ cs := fun x hx => hl x (List.mem_cons_of_mem ch hx)
          have hnd' := List.nodup_cons.mp hnd
          have hDisjCR : Disjoint (S ∩ ch.verts)
              (S ∩ rest.foldr (fun c acc => c.verts ∪ acc) ∅) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hxCh := (Finset.mem_inter.mp hx1).2
            have hxR := (Finset.mem_inter.mp hx2).2
            rw [mem_foldr_union] at hxR
            obtain ⟨c2, hc2, hxC2⟩ := hxR
            have hne : ch.verts ≠ c2.verts := fun hEq =>
              hnd'.1 (hEq ▸ List.mem_map_of_mem hc2)
            exact Finset.disjoint_left.mp (hPairwise hchMem (hrestMem c2 hc2) hne) hxCh hxC2
          rw [Finset.inter_union_distrib_left, setCost_union_of_disjoint c hDisjCR]
          apply Nat.add_le_add
          · apply (ih ch hchMem).2.1 (S ∩ ch.verts) Finset.inter_subset_right
            intro H hH
            obtain ⟨C, hC, hHC⟩ := exists_superset_componentsAfterDelete_of_subset
              (U₂ := U) (S₂ := S)
              (fun x hx hxNot => ⟨subset_of_mem_componentsAfterDelete
                ((hComps _).mpr ⟨ch, hchMem, rfl⟩) hx,
                fun hxS => hxNot (Finset.mem_inter.mpr ⟨hxS, hx⟩)⟩) hH
            exact (setWeight_mono w hHC).trans (hBound C hC)
          · exact ihr hrestMem hnd'.2
      have hRestSub : S ∩ cs.foldr (fun ch acc => ch.verts ∪ acc) ∅ ⊆ S \ {v} := by
        intro x hx
        obtain ⟨hxS, hxR⟩ := Finset.mem_inter.mp hx
        refine Finset.mem_sdiff.mpr ⟨hxS, fun hxv => ?_⟩
        have hxv' : x = v := Finset.mem_singleton.mp hxv
        rw [hxv', mem_foldr_union] at hxR
        obtain ⟨ch, hch, hvCh⟩ := hxR
        exact Finset.disjoint_right.mp
          (disjoint_of_mem_componentsAfterDelete ((hComps _).mpr ⟨ch, hch, rfl⟩))
          (Finset.mem_singleton_self v) hvCh
      have hSplitS : c v + setCost c (S \ {v}) = setCost c S := by
        have h1 : setCost c (S \ {v}) + setCost c {v} = setCost c S := by
          rw [setCost_eq_sum, setCost_eq_sum, setCost_eq_sum]
          exact Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hvS)
        rw [setCost_singleton] at h1
        omega
      have hle := hcost_ge cs (fun _ h => h) hNodup
      have hmono := setCost_mono c hRestSub
      dsimp only [inCost, childDPs]
      omega
    -- Combine `inEntry` and `outTable` into `best`
    simp only [computeTreeDP, RootedTree.root]
    let bestOut := dpRangeMin k fun W hW =>
      (cs.map (computeTreeDP c w k)).foldl dpCombineStep (dpBaseOut w k v)
        ⟨W, Nat.lt_succ_of_le hW⟩
    have hBestSome : ∃ p, dpOptMin (some (inCost, inSep)) bestOut = some p ∧
        p.1 ≤ inCost ∧
        (p = (inCost, inSep) ∨ ∃ W : Fin (k + 1),
          (cs.map (computeTreeDP c w k)).foldl dpCombineStep (dpBaseOut w k v) W = some p) := by
      cases hbo : bestOut with
      | none => exact ⟨(inCost, inSep), rfl, le_rfl, Or.inl rfl⟩
      | some q =>
        simp only [dpOptMin]
        split_ifs with hle
        · exact ⟨(inCost, inSep), rfl, le_rfl, Or.inl rfl⟩
        · obtain ⟨W, hW, hq⟩ := dpRangeMin_sound hbo
          exact ⟨q, rfl, by omega, Or.inr ⟨⟨W, Nat.lt_succ_of_le hW⟩, hq⟩⟩
    obtain ⟨pBest, hpBestEq, hpBestLeIn, hpBestCase⟩ := hBestSome
    have hBestMatch : (match dpOptMin (some (inCost, inSep)) bestOut with
        | some p => p | none => (inCost, inSep)) = pBest := by
      rw [hpBestEq]
    refine ⟨?_, ?_, ⟨hinSep_sub, hvInSep, hinCost_eq, hinBound⟩, hinOpt, hOutFull1, hOutFull2⟩
    · rw [hBestMatch]
      rcases hpBestCase with rfl | ⟨W, hW⟩
      · exact ⟨hinSep_sub, hinCost_eq, hinBound⟩
      · obtain ⟨hsub, _, hcost, hbd, _⟩ := hOutFull1 W pBest hW
        exact ⟨hsub, hcost, hbd⟩
    · intro S hSU hBound
      rw [hBestMatch]
      by_cases hvS : v ∈ S
      · exact hpBestLeIn.trans (hinOpt S hSU hvS hBound)
      · obtain ⟨Hv, ⟨hHv, hvIn⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := T) hv hvS
        obtain ⟨pOut, hpOut, hleOut⟩ := hOutFull2 S hSU hvS hBound Hv hHv hvIn
        obtain ⟨q, hq, hleQ⟩ := dpRangeMin_le
          (f := fun W hW => (cs.map (computeTreeDP c w k)).foldl dpCombineStep (dpBaseOut w k v)
            ⟨W, Nat.lt_succ_of_le hW⟩) (hBound Hv hHv) hpOut
        obtain ⟨p', hp', hleP'⟩ := dpOptMin_le_right (a := some (inCost, inSep)) hq
        have hpEq : pBest = p' := Option.some.inj (hpBestEq.symm.trans hp')
        rw [hpEq]
        exact hleP'.trans (hleQ.trans hleOut)

/-- Optimal `k`-bounded vertex separator on a connected subtree `U` of an acyclic graph `T`,
computed by the exact Appendix C dynamic program (`main.tex:889-958`). -/
noncomputable def treeSeparatorDPOn [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (k : ℕ) : Finset V :=
  let r := hU.nonempty.choose
  let rt := buildRootedTree T hAcyc U hU r hU.nonempty.choose_spec
  (computeTreeDP c w k rt).best.2

/-- Exact DP operation count of `treeSeparatorDPOn`. -/
noncomputable def treeSeparatorDPOnWork [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (k : ℕ) : ℕ :=
  let r := hU.nonempty.choose
  let rt := buildRootedTree T hAcyc U hU r hU.nonempty.choose_spec
  dpWork k rt

/-- `treeSeparatorDPOn` returns a subset of `U`. -/
theorem treeSeparatorDPOn_subset [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (k : ℕ) :
    treeSeparatorDPOn T hAcyc U hU c w k ⊆ U := by
  unfold treeSeparatorDPOn
  exact (dpOk_computeTreeDP
    (isRootedTreeOf_buildRootedTree T hAcyc U hU hU.nonempty.choose hU.nonempty.choose_spec)
    c w k).1.1

/-- `treeSeparatorDPOn` is a valid `k`-bounded separator on `U`. -/
theorem treeSeparatorDPOn_component_weight_le [DecidableEq V] (T : SimpleGraph V)
    (hAcyc : T.IsAcyclic) (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (k : ℕ)
    {H : Finset V} (hH : H ∈ componentsAfterDelete T U (treeSeparatorDPOn T hAcyc U hU c w k)) :
    setWeight w H ≤ k := by
  unfold treeSeparatorDPOn at hH
  exact (dpOk_computeTreeDP
    (isRootedTreeOf_buildRootedTree T hAcyc U hU hU.nonempty.choose hU.nonempty.choose_spec)
    c w k).1.2.2 H hH

/-- `treeSeparatorDPOn` achieves minimum query cost among all `k`-bounded separators on `U`. -/
theorem treeSeparatorDPOn_cost_le [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (k : ℕ) {S : Finset V}
    (hSU : S ⊆ U) (hBound : ∀ H ∈ componentsAfterDelete T U S, setWeight w H ≤ k) :
    setCost c (treeSeparatorDPOn T hAcyc U hU c w k) ≤ setCost c S := by
  unfold treeSeparatorDPOn
  have hOk := dpOk_computeTreeDP
    (isRootedTreeOf_buildRootedTree T hAcyc U hU hU.nonempty.choose hU.nonempty.choose_spec)
    c w k
  rw [hOk.1.2.1]
  exact hOk.2.1 S hSU hBound

/-- Work bound for `treeSeparatorDPOn`: `≤ 5 · |U| · (k + 1)^2`. -/
theorem treeSeparatorDPOnWork_le [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (k : ℕ) :
    treeSeparatorDPOnWork T hAcyc U hU k ≤ 5 * U.card * (k + 1) ^ 2 := by
  unfold treeSeparatorDPOnWork
  have hrt := isRootedTreeOf_buildRootedTree T hAcyc U hU
    hU.nonempty.choose hU.nonempty.choose_spec
  rw [← hrt.size_eq_card]
  exact dpWork_le k _

/-- Optimal Weighted `α`-Separator algorithm on a full tree `T` (`main.tex:889-893`). -/
noncomputable def treeSeparatorDP [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (hT : T.IsTree) (c w : V → ℕ) (α : ℝ) : Finset V :=
  treeSeparatorDPOn T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected) c w
    ⌊(totalWeight w : ℝ) / α⌋₊

/-- **Theorem `separator` (`main.tex:889-893`)**:
on any finite tree `T`, `treeSeparatorDP` returns an optimal Weighted `α`-separator in
`O(n · (w(T)/α)^2)` operations (exact bound `≤ 5 · n · (⌊w(T)/α⌋ + 1)^2`). -/
theorem treeSeparatorDP_theorem [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) {α : ℝ} (hα : 0 < α) :
    IsAlphaSeparator T w α (treeSeparatorDP T hT c w α) ∧
    (∀ S : Finset V, IsAlphaSeparator T w α S →
      setCost c (treeSeparatorDP T hT c w α) ≤ setCost c S) ∧
    treeSeparatorDPOnWork T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected)
      ⌊(totalWeight w : ℝ) / α⌋₊ ≤
      5 * Fintype.card V * (⌊(totalWeight w : ℝ) / α⌋₊ + 1) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isAlphaSeparator_iff_isWeightBoundedSeparator hα, isWeightBoundedSeparator_iff]
    intro H hH
    exact treeSeparatorDPOn_component_weight_le T hT.isAcyclic Finset.univ
      (isConnectedSubset_univ hT.connected) c w ⌊(totalWeight w : ℝ) / α⌋₊ hH
  · intro S hS
    rw [isAlphaSeparator_iff_isWeightBoundedSeparator hα, isWeightBoundedSeparator_iff] at hS
    exact treeSeparatorDPOn_cost_le T hT.isAcyclic Finset.univ
      (isConnectedSubset_univ hT.connected) c w ⌊(totalWeight w : ℝ) / α⌋₊
      (Finset.subset_univ S) hS
  · simpa only [Finset.card_univ] using
      treeSeparatorDPOnWork_le T hT.isAcyclic Finset.univ
        (isConnectedSubset_univ hT.connected) ⌊(totalWeight w : ℝ) / α⌋₊

end TreeDP

end Papers.arxiv_2511_06564
