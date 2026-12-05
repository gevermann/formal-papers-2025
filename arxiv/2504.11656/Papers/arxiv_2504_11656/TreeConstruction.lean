module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2504_11656.Defs

/-!
# Binary Heap Trees and Periodic 1--3 Tree Constructions

Formalizes Section 3.1 and the small-`n` almost-perfect 1--3 tree of
Section 3.2 in Di Braccio, Katsamaktsis, Ma, Malekshahian, and Zhao (arXiv:2504.11656):
1. **Binary heap trees (`binHeapTree`)**: rooted binary tree on `Fin k` with root distance
   `Nat.log 2 (x.val + 1)` and exact leaf depth bounds for `2 ^ a - 1` and odd `k`.
2. **Almost-perfect 1--3 trees (`almostPerfectOneThreeTree`)**: `n`-vertex 1--3 tree
   (`card_almostPerfectOneThreeTree_verts`) on `Option (Fin (n - 1))` (`≤ 2 * Nat.log 2 n + 2`
   leaf-to-leaf path lengths).
3. **Periodic 1--3 trees (`periodicBinaryTree`)**: `n`-vertex 1--3 tree (`n ≥ 4` even) along
   spine `v_0 ... v_{t+1}` via `cyclicA`, `truncLen`, `lastTreeSize`, and `subtreeSize`.

## Formalization Notes

In Proposition `\label{prop:additive-to-tree}` (Case 3, line 555 of `main.tex`), the distance from
`v_0` to a leaf `v ∈ T_j` (`1 ≤ j < t`) is stated as `a_{(j)_m^*} + j + 1`; since leaves of `T_j`
have distance `a_{(j)_m^*} - 1` from `r_j`, the true distance is `a_{(j)_m^*} + j`
(`dist_periodicBinaryTree_spineStart_branch_leaf`,
`dist_periodicBinaryTree_spineStart_leaf_witness_ne_add_one`).
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph

private lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z, z ∈ p.support → z ∈ q.support → z = v) : (p.append q).IsPath := by
  rw [Walk.isPath_append]; cases q with
  | nil => simpa using hp
  | cons hadj q' =>
      obtain ⟨hq', hv⟩ := (Walk.cons_isPath_iff hadj q').mp hq
      exact ⟨hp, by simpa using hq', List.disjoint_left.mpr fun z hzp hzq' ↦
        hv ((hinter z hzp (List.mem_cons_of_mem _ hzq')) ▸ hzq')⟩

private lemma dist_eq_of_isPath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : G.dist u v = p.length := by
  rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp]

private lemma dist_map_of_isTree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (f : G →g H) (hf : Function.Injective f) (x y : V) :
    H.dist (f x) (f y) = G.dist x y := by
  rw [dist_eq_of_isPath hH ((hG.uniquePath_isPath x y).map hf), Walk.length_map,
    hG.uniquePath_length_eq_dist]

private lemma odd_pow_two_sub_one {a : ℕ} (ha : 1 ≤ a) : (2 ^ a - 1) % 2 = 1 := by
  obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
  have hpow := Nat.one_le_pow a 2 (by omega); rw [hk] at hpow ⊢; omega

/-! ### 1. Binary Heap Trees -/
section BinHeapTree

/-- Binary heap tree on `Fin k`: `i ~ j` iff `(j + 1) / 2 = i + 1` or `(i + 1) / 2 = j + 1`. -/
def binHeapTree (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := (j.val + 1) / 2 = i.val + 1 ∨ (i.val + 1) / 2 = j.val + 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

theorem binHeapTree_def (k : ℕ) (i j : Fin k) :
    (binHeapTree k).Adj i j ↔ (j.val + 1) / 2 = i.val + 1 ∨ (i.val + 1) / 2 = j.val + 1 := by rfl
@[simp, grind =] theorem binHeapTree_adj {k : ℕ} {i j : Fin k} :
    (binHeapTree k).Adj i j ↔ (j.val + 1) / 2 = i.val + 1 ∨ (i.val + 1) / 2 = j.val + 1 := by rfl
/-- Decidable adjacency instance for `binHeapTree k`. -/
instance instDecidableRelBinHeapTreeAdj (k : ℕ) : DecidableRel (binHeapTree k).Adj :=
  fun i j ↦ decidable_of_iff' _ (binHeapTree_adj (k := k) (i := i) (j := j))

private lemma exists_path_binHeapTree_root (k m : ℕ) (hm : m < k) :
    ∃ p : (binHeapTree k).Walk ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hm⟩ ⟨m, hm⟩,
      p.IsPath ∧ p.length = Nat.log 2 (m + 1) ∧ ∀ z ∈ p.support, z.val ≤ m := by
  induction m using Nat.strong_induction_on with | ind m ih => cases m with
  | zero => exact ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z hz ↦ by simp at hz; simp [hz]⟩
  | succ m' =>
      obtain ⟨q, hqp, hql, hqs⟩ := ih ((m' + 2) / 2 - 1) (by omega) (lt_trans (by omega) hm)
      have hadj : (binHeapTree k).Adj ⟨(m' + 2) / 2 - 1, lt_trans (by omega) hm⟩ ⟨m' + 1, hm⟩ :=
        binHeapTree_adj.mpr (Or.inl (by dsimp; omega))
      refine ⟨q.concat hadj, hqp.concat (fun h ↦ by have := hqs _ h; dsimp at *; omega) hadj,
        by rw [Walk.length_concat, hql, show m' + 1 + 1 = m' + 2 by omega,
          Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega : 2 ≤ m' + 2),
          show (m' + 2) / 2 - 1 + 1 = (m' + 2) / 2 by omega], fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl <;> [exact le_trans (hqs z hz) (by omega); exact le_rfl]

theorem isTree_binHeapTree {k : ℕ} (hk : 1 ≤ k) : (binHeapTree k).IsTree := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hreach : ∀ x : Fin k, (binHeapTree k).Reachable ⟨0, hk⟩ x := fun x ↦
    ⟨(exists_path_binHeapTree_root k x.val x.isLt).choose⟩
  refine isTree_iff_connected_and_card.mpr ⟨Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v),
    ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  suffices (binHeapTree k).edgeFinset.card = (Finset.univ.erase (⟨0, hk⟩ : Fin k)).card by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this; omega
  refine Eq.symm <| Finset.card_bij (fun x _ ↦ s(⟨(x.val + 1) / 2 - 1, by omega⟩, x))
    (fun x hx ↦ mem_edgeFinset.mpr <| binHeapTree_adj.mpr <| Or.inl <| by
      have := mt Fin.ext (Finset.mem_erase.mp hx).1; dsimp at *; omega) ?_ ?_
  · intro x hx y hy heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩; · exact h2
    have := mt Fin.ext (Finset.mem_erase.mp hx).1; have := mt Fin.ext (Finset.mem_erase.mp hy).1
    have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, binHeapTree_adj] at he; rcases he with huv | hvu
    · exact ⟨v, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩,
        by rw [show (⟨(v.val + 1) / 2 - 1, by omega⟩ : Fin k) = u from Fin.ext (by dsimp; omega)]⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, by
        rw [show (⟨(u.val + 1) / 2 - 1, by omega⟩ : Fin k) = v from Fin.ext (by dsimp; omega),
          Sym2.eq_swap]⟩

theorem degree_binHeapTree_eq (k : ℕ) (x : Fin k) :
    (binHeapTree k).degree x = (if 1 ≤ x.val then 1 else 0) +
      (if 2 * x.val + 1 < k then 1 else 0) + (if 2 * x.val + 2 < k then 1 else 0) := by
  let s0 : Finset (Fin k) := if _ : 1 ≤ x.val then {⟨(x.val + 1) / 2 - 1, by omega⟩} else ∅
  let s1 : Finset (Fin k) := if h1 : 2 * x.val + 1 < k then {⟨2 * x.val + 1, h1⟩} else ∅
  let s2 : Finset (Fin k) := if h2 : 2 * x.val + 2 < k then {⟨2 * x.val + 2, h2⟩} else ∅
  have hx := x.isLt
  have hns : (binHeapTree k).neighborFinset x = s0 ∪ s1 ∪ s2 := by
    ext y; have hy := y.isLt; rw [mem_neighborFinset, binHeapTree_adj]
    by_cases h0 : 1 ≤ x.val <;> by_cases h1 : 2 * x.val + 1 < k <;>
      by_cases h2 : 2 * x.val + 2 < k <;> simp [s0, s1, s2, h0, h1, h2, Fin.ext_iff] <;> omega
  rw [← card_neighborFinset_eq_degree, hns,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z ↦ by
      dsimp [s0, s1, s2]; split_ifs <;> simp [Fin.ext_iff] <;> omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z ↦ by
      dsimp [s0, s1]; split_ifs <;> simp [Fin.ext_iff]; omega)]
  dsimp [s0, s1, s2]; split_ifs <;> simp

theorem degree_binHeapTree_root {k : ℕ} (hk : 1 ≤ k) :
    (binHeapTree k).degree ⟨0, hk⟩ = if k = 1 then 0 else if k = 2 then 1 else 2 := by
  rw [degree_binHeapTree_eq]; dsimp; split_ifs <;> omega

theorem degree_binHeapTree_of_odd_of_ne_zero {k : ℕ} (hk : k % 2 = 1) {x : Fin k}
    (hx : x.val ≠ 0) : (binHeapTree k).degree x = 1 ∨ (binHeapTree k).degree x = 3 := by
  rw [degree_binHeapTree_eq]; split_ifs <;> omega

theorem degree_binHeapTree_eq_one_iff_of_odd {k : ℕ} (hk : k % 2 = 1) {x : Fin k}
    (hx : x.val ≠ 0) : (binHeapTree k).degree x = 1 ↔ k < 2 * (x.val + 1) := by
  rw [degree_binHeapTree_eq]; split_ifs <;> omega

/-- Exact distance from the root `0` to `x` in `binHeapTree k`. -/
theorem dist_binHeapTree_root {k : ℕ} (x : Fin k) :
    (binHeapTree k).dist ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩ x =
      Nat.log 2 (x.val + 1) := by
  have hx := x.isLt; obtain ⟨_, hp, hlen, -⟩ := exists_path_binHeapTree_root k x.val hx
  exact (dist_eq_of_isPath (isTree_binHeapTree (by omega)) hp).trans hlen

theorem dist_binHeapTree_le {k : ℕ} (hk : 1 ≤ k) (x y : Fin k) :
    (binHeapTree k).dist x y ≤ 2 * Nat.log 2 k := by
  have htri := (isTree_binHeapTree hk).connected.dist_triangle (u := x) (v := ⟨0, hk⟩) (w := y)
  rw [dist_comm (u := x) (v := ⟨0, hk⟩), dist_binHeapTree_root, dist_binHeapTree_root] at htri
  have := Nat.log_mono_right (b := 2) (by omega : x.val + 1 ≤ k)
  have := Nat.log_mono_right (b := 2) (by omega : y.val + 1 ≤ k); omega

private lemma leaf_ne_zero_and_lt {k : ℕ} (hk2 : 1 < k) (hk : k % 2 = 1) {x : Fin k}
    (hx : (binHeapTree k).degree x ≤ 1) : x.val ≠ 0 ∧ k < 2 * (x.val + 1) := by
  have hx0 : x.val ≠ 0 := fun h0 ↦ by
    rw [show x = ⟨0, by omega⟩ from Fin.ext h0, degree_binHeapTree_root (by omega)] at hx
    split_ifs at hx <;> omega
  refine ⟨hx0, (degree_binHeapTree_eq_one_iff_of_odd hk hx0).mp ?_⟩
  rcases degree_binHeapTree_of_odd_of_ne_zero hk hx0 with h | h <;> omega

/-- When `k = 2 ^ a - 1` (`a ≥ 1`), every leaf of `binHeapTree k` has root distance `a - 1`. -/
theorem dist_binHeapTree_root_of_pow_sub_one {a : ℕ} (ha : 1 ≤ a) {x : Fin (2 ^ a - 1)}
    (hx : (binHeapTree (2 ^ a - 1)).degree x ≤ 1) :
    (binHeapTree (2 ^ a - 1)).dist ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩ x = a - 1 := by
  rw [dist_binHeapTree_root]; rcases eq_or_lt_of_le ha with rfl | ha2
  · rw [show x.val = 0 by omega]; simp
  · have hpow : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) ha2)
    have ⟨_, hlt⟩ := leaf_ne_zero_and_lt (by omega) (odd_pow_two_sub_one ha) hx
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, Nat.pow_succ, mul_comm]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega)
      (by rw [Nat.sub_add_cancel ha]; have := x.isLt; omega)

theorem degree_binHeapTree_pow_sub_one {a : ℕ} (ha : 2 ≤ a) (x : Fin (2 ^ a - 1)) :
    (x.val = 0 → (binHeapTree (2 ^ a - 1)).degree x = 2) ∧
      (x.val ≠ 0 → 1 < (binHeapTree (2 ^ a - 1)).degree x →
        (binHeapTree (2 ^ a - 1)).degree x = 3) := by
  have hpow : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) ha)
  refine ⟨fun hx0 ↦ ?_, fun hx0 _ ↦ ?_⟩
  · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, degree_binHeapTree_root (by omega)]
    split_ifs <;> omega
  · rcases degree_binHeapTree_of_odd_of_ne_zero (odd_pow_two_sub_one (by omega)) hx0 with h | h <;>
      omega

/-- For odd `k ≥ 1`, every leaf of `binHeapTree k` has root distance `log₂ k` or `log₂ k - 1`. -/
theorem dist_binHeapTree_root_of_odd {k : ℕ} (hk1 : 1 ≤ k) (hk : k % 2 = 1) {x : Fin k}
    (hx : (binHeapTree k).degree x ≤ 1) :
    (binHeapTree k).dist ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩ x = Nat.log 2 k ∨
      (binHeapTree k).dist ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩ x = Nat.log 2 k - 1 := by
  rw [dist_binHeapTree_root]; rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [show x.val = 0 by omega]; simp
  · obtain ⟨_, hlt⟩ := leaf_ne_zero_and_lt hk2 hk hx
    have hlp : 1 ≤ Nat.log 2 k := Nat.log_pos Nat.one_lt_two hk2
    have hpl : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    rw [show 2 ^ Nat.log 2 k = 2 * 2 ^ (Nat.log 2 k - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hlp, Nat.pow_succ, mul_comm]] at hpl
    have := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ (Nat.log 2 k - 1) ≤ x.val + 1)
    have := Nat.log_mono_right (b := 2) (by omega : x.val + 1 ≤ k); omega
end BinHeapTree

/-! ### 2. Almost-Perfect 1--3 Trees -/
section AlmostPerfect

/-- Almost-perfect binary tree on `Option (Fin (n - 1))`: `none` attached to root `some 0`. -/
def almostPerfectOneThreeTree (n : ℕ) : SimpleGraph (Option (Fin (n - 1))) where
  Adj | none, none => False | none, some y => y.val = 0 | some x, none => x.val = 0
      | some x, some y => (binHeapTree (n - 1)).Adj x y
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun | none => by simp | some x => (binHeapTree (n - 1)).loopless.irrefl x⟩

theorem almostPerfectOneThreeTree_adj_iff (n : ℕ) (x y : Option (Fin (n - 1))) :
    (almostPerfectOneThreeTree n).Adj x y ↔ match x, y with
      | none, none => False | none, some b => b.val = 0
      | some a, none => a.val = 0 | some a, some b => (binHeapTree (n - 1)).Adj a b := by
  cases x <;> cases y <;> rfl
theorem almostPerfectOneThreeTree_adj_none_none (n : ℕ) :
    ¬(almostPerfectOneThreeTree n).Adj none none := by simp [almostPerfectOneThreeTree]
@[simp, grind =] theorem almostPerfectOneThreeTree_adj_none_some (n : ℕ) (y : Fin (n - 1)) :
    (almostPerfectOneThreeTree n).Adj none (some y) ↔ y.val = 0 := by rfl
@[simp, grind =] theorem almostPerfectOneThreeTree_adj_some_none (n : ℕ) (x : Fin (n - 1)) :
    (almostPerfectOneThreeTree n).Adj (some x) none ↔ x.val = 0 := by rfl
@[simp, grind =] theorem almostPerfectOneThreeTree_adj_some_some (n : ℕ) (x y : Fin (n - 1)) :
    (almostPerfectOneThreeTree n).Adj (some x) (some y) ↔ (binHeapTree (n - 1)).Adj x y := by rfl
/-- Decidable adjacency instance for `almostPerfectOneThreeTree n`. -/
instance instDecidableRelAlmostPerfectOneThreeTreeAdj (n : ℕ) :
    DecidableRel (almostPerfectOneThreeTree n).Adj := fun x y ↦ by
  rcases x with _ | x <;> rcases y with _ | y <;>
    rw [almostPerfectOneThreeTree_adj_iff] <;> dsimp <;> infer_instance

theorem card_almostPerfectOneThreeTree_verts {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Option (Fin (n - 1))) = n := by simp; omega
theorem almostPerfectOneThreeTree_eq_adjoinLeaf {n : ℕ} (hn2 : 2 ≤ n) :
    almostPerfectOneThreeTree n = (binHeapTree (n - 1)).adjoinLeaf ⟨0, by omega⟩ := by
  ext x y; cases x <;> cases y <;> simp [SimpleGraph.adjoinLeaf_def, Fin.ext_iff]
theorem isTree_almostPerfectOneThreeTree {n : ℕ} (hn2 : 2 ≤ n) :
    (almostPerfectOneThreeTree n).IsTree := by
  rw [almostPerfectOneThreeTree_eq_adjoinLeaf hn2]
  exact isTree_attachLeaf (isTree_binHeapTree (by omega)) ⟨0, by omega⟩

@[simp] theorem degree_almostPerfectOneThreeTree_none {n : ℕ} (hn2 : 2 ≤ n) :
    (almostPerfectOneThreeTree n).degree none = 1 := by
  rw [← card_neighborFinset_eq_degree, show (almostPerfectOneThreeTree n).neighborFinset none =
    {some ⟨0, by omega⟩} from by ext z; cases z <;> simp [Fin.ext_iff], Finset.card_singleton]

theorem degree_almostPerfectOneThreeTree_some (n : ℕ) (x : Fin (n - 1)) :
    (almostPerfectOneThreeTree n).degree (some x) =
      (binHeapTree (n - 1)).degree x + if x.val = 0 then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let S := ((binHeapTree (n - 1)).neighborFinset x).map ⟨Option.some, Option.some_injective _⟩
  rw [show (almostPerfectOneThreeTree n).neighborFinset (some x) =
      if x.val = 0 then insert none S else S by
    ext z; cases z <;> split_ifs with hx <;> simp [S, hx]]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp [S]), Finset.card_map];
    rw [Finset.card_map, add_zero]]

/-- For even `n ≥ 2`, `almostPerfectOneThreeTree n` is an `n`-vertex 1--3 tree. -/
theorem isOneThreeTree_almostPerfectOneThreeTree {n : ℕ} (hn2 : 2 ≤ n) (hne : Even n) :
    IsOneThreeTree (almostPerfectOneThreeTree n) := by
  rw [isOneThreeTree_iff]
  refine ⟨isTree_almostPerfectOneThreeTree hn2, fun | none => ?_ | some x => ?_⟩
  · exact Or.inl (degree_almostPerfectOneThreeTree_none hn2)
  · rw [degree_almostPerfectOneThreeTree_some]
    have hodd : (n - 1) % 2 = 1 := by obtain ⟨k, rfl⟩ := hne; omega
    by_cases hx0 : x.val = 0
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, degree_binHeapTree_root (by omega)]
      rcases eq_or_lt_of_le hn2 with rfl | hn3 <;> [simp; (obtain ⟨_, rfl⟩ := hne; right)]
      dsimp; split_ifs <;> omega
    · simp [hx0, degree_binHeapTree_of_odd_of_ne_zero hodd hx0]

private abbrev apHom (n : ℕ) : binHeapTree (n - 1) →g almostPerfectOneThreeTree n :=
  ⟨Option.some, fun h ↦ h⟩

@[simp]
private lemma apHom_apply (n : ℕ) (x : Fin (n - 1)) : apHom n x = some x := rfl

theorem dist_almostPerfectOneThreeTree_none_some {n : ℕ} (hn2 : 2 ≤ n) (x : Fin (n - 1)) :
    (almostPerfectOneThreeTree n).dist none (some x) = Nat.log 2 (x.val + 1) + 1 := by
  have hTb := isTree_binHeapTree (k := n - 1) (by omega)
  let x0 : Fin (n - 1) := ⟨0, by omega⟩
  have hadj0 : (almostPerfectOneThreeTree n).Adj none (apHom n x0) := by simp [x0]
  have hp : (Walk.cons hadj0 ((hTb.uniquePath x0 x).map (apHom n))).IsPath :=
    (Walk.cons_isPath_iff _ _).mpr ⟨(hTb.uniquePath_isPath x0 x).map (Option.some_injective _),
      fun h ↦ by rw [Walk.support_map, List.mem_map] at h; rcases h with ⟨_, -, h⟩; simp at h⟩
  change (almostPerfectOneThreeTree n).dist none (apHom n x) = Nat.log 2 (x.val + 1) + 1
  rw [dist_eq_of_isPath (isTree_almostPerfectOneThreeTree hn2) hp, Walk.length_cons,
    Walk.length_map, hTb.uniquePath_length_eq_dist, dist_binHeapTree_root, add_comm]

theorem dist_almostPerfectOneThreeTree_some_some {n : ℕ} (hn2 : 2 ≤ n) (x y : Fin (n - 1)) :
    (almostPerfectOneThreeTree n).dist (some x) (some y) = (binHeapTree (n - 1)).dist x y :=
  dist_map_of_isTree (isTree_binHeapTree (by omega)) (isTree_almostPerfectOneThreeTree hn2)
    (apHom n) (Option.some_injective _) x y

theorem dist_almostPerfectOneThreeTree_le {n : ℕ} (hn2 : 2 ≤ n) (u v : Option (Fin (n - 1))) :
    (almostPerfectOneThreeTree n).dist u v ≤ 2 * Nat.log 2 n + 1 := by
  have := Nat.log_mono_right (b := 2) (by omega : n - 1 ≤ n)
  rcases u with _ | x <;> rcases v with _ | y
  · simp
  · rw [dist_almostPerfectOneThreeTree_none_some hn2 y]
    have := Nat.log_mono_right (b := 2) (by omega : y.val + 1 ≤ n - 1); omega
  · rw [dist_comm, dist_almostPerfectOneThreeTree_none_some hn2 x]
    have := Nat.log_mono_right (b := 2) (by omega : x.val + 1 ≤ n - 1); omega
  · rw [dist_almostPerfectOneThreeTree_some_some hn2 x y]
    have := dist_binHeapTree_le (k := n - 1) (by omega) x y; omega

/-- For `n ≥ 2`, `almostPerfectOneThreeTree n` has `≤ 2 * log₂ n + 2` leaf-to-leaf path lengths. -/
theorem card_leafToLeafPathLengths_almostPerfectOneThreeTree_le {n : ℕ} (hn2 : 2 ≤ n) :
    (leafToLeafPathLengths (almostPerfectOneThreeTree n)).card ≤ 2 * Nat.log 2 n + 2 := by
  refine (Finset.card_le_card (t := Finset.range (2 * Nat.log 2 n + 2)) fun l hl ↦ ?_).trans_eq
    (Finset.card_range _)
  obtain ⟨u, -, v, -, rfl⟩ :=
    (mem_leafToLeafPathLengths_iff_dist (isTree_almostPerfectOneThreeTree hn2)).mp hl
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (dist_almostPerfectOneThreeTree_le hn2 u v))
end AlmostPerfect

/-! ### 3. Cyclic Truncation and Periodic 1--3 Trees -/
section PeriodicConstruction

/-- 1-based periodic extension of `a : Fin m → ℕ`: `a ⟨(i - 1) % m, _⟩`. -/
def cyclicA {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (i : ℕ) : ℕ := a ⟨(i - 1) % m, Nat.mod_lt _ hm⟩
theorem cyclicA_def {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (i : ℕ) :
    cyclicA hm a i = a ⟨(i - 1) % m, Nat.mod_lt _ hm⟩ := by rfl
theorem one_le_cyclicA {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ j, 1 ≤ a j) (i : ℕ) :
    1 ≤ cyclicA hm a i := ha _
theorem cyclicA_succ_fin {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (k : Fin m) :
    cyclicA hm a (k.val + 1) = a k := by rw [cyclicA_def]; simp [Nat.mod_eq_of_lt k.isLt]
theorem cyclicA_add_mul {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) {i : ℕ} (hi : 1 ≤ i) (q : ℕ) :
    cyclicA hm a (i + q * m) = cyclicA hm a i := by
  simp only [cyclicA_def]; congr 1; ext; dsimp
  rw [show i + q * m - 1 = (i - 1) + q * m by omega, Nat.add_mul_mod_self_right]

/-- Prefix capacity `2 + ∑_{i=1}^t 2^{a'_i}` for the cyclic depth sequence `a'`. -/
def periodicPrefixSum {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (t : ℕ) : ℕ :=
  2 + ∑ i ∈ Finset.Icc 1 t, 2 ^ cyclicA hm a i
theorem periodicPrefixSum_def {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (t : ℕ) :
    periodicPrefixSum hm a t = 2 + ∑ i ∈ Finset.Icc 1 t, 2 ^ cyclicA hm a i := by rfl
@[simp] theorem periodicPrefixSum_zero {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    periodicPrefixSum hm a 0 = 2 := by simp [periodicPrefixSum]
theorem periodicPrefixSum_succ {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (t : ℕ) :
    periodicPrefixSum hm a (t + 1) = periodicPrefixSum hm a t + 2 ^ cyclicA hm a (t + 1) := by
  rw [periodicPrefixSum_def, periodicPrefixSum_def,
    show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by ext; simp; omega,
    Finset.sum_insert (by simp), add_comm (2 ^ cyclicA hm a (t + 1)), add_assoc]

private lemma even_periodicPrefixSum {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (t : ℕ) : Even (periodicPrefixSum hm a t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [periodicPrefixSum_succ]; exact ih.add (even_iff_two_dvd.mpr
      (dvd_pow_self 2 (by have := one_le_cyclicA hm a ha (t + 1); omega)))

private lemma le_periodicPrefixSum_max {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    n ≤ periodicPrefixSum hm a (max n 1) := by
  have : max n 1 ≤ ∑ _i ∈ Finset.Icc 1 (max n 1), 2 ^ cyclicA hm a _i :=
    (show max n 1 = ∑ _i ∈ Finset.Icc 1 (max n 1), 1 by simp).trans_le
      (Finset.sum_le_sum fun _ _ ↦ Nat.one_le_pow _ _ (by omega))
  rw [periodicPrefixSum_def]; omega

/-- Shortest positive truncation length `t ≥ 1` with `n ≤ 2 + ∑_{i=1}^t 2^{a'_i}`. -/
def truncLen {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) : ℕ :=
  @Nat.find (fun t ↦ 1 ≤ t ∧ n ≤ periodicPrefixSum hm a t) (fun _ ↦ inferInstance)
    ⟨max n 1, le_max_right _ _, le_periodicPrefixSum_max hm a n⟩
private lemma truncLen_spec {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    1 ≤ truncLen hm a n ∧ n ≤ periodicPrefixSum hm a (truncLen hm a n) :=
  @Nat.find_spec (fun t ↦ 1 ≤ t ∧ n ≤ periodicPrefixSum hm a t) (fun _ ↦ inferInstance) _
theorem one_le_truncLen {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    1 ≤ truncLen hm a n := (truncLen_spec hm a n).1
theorem le_periodicPrefixSum_truncLen {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    n ≤ periodicPrefixSum hm a (truncLen hm a n) := (truncLen_spec hm a n).2
theorem truncLen_le_of_le_periodicPrefixSum {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n t : ℕ)
    (ht1 : 1 ≤ t) (ht : n ≤ periodicPrefixSum hm a t) : truncLen hm a n ≤ t :=
  @Nat.find_min' (fun s ↦ 1 ≤ s ∧ n ≤ periodicPrefixSum hm a s) (fun _ ↦ inferInstance) _ t
    ⟨ht1, ht⟩
theorem periodicPrefixSum_truncLen_sub_one_lt {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ)
    (hn : 3 ≤ n) : periodicPrefixSum hm a (truncLen hm a n - 1) < n := by
  rcases eq_or_lt_of_le (one_le_truncLen hm a n) with h1 | h2
  · rw [← h1, Nat.sub_self, periodicPrefixSum_zero]; omega
  · by_contra hle; exact @Nat.find_min (fun t ↦ 1 ≤ t ∧ n ≤ periodicPrefixSum hm a t)
      (fun _ ↦ inferInstance) ⟨max n 1, le_max_right _ _, le_periodicPrefixSum_max hm a n⟩
      (truncLen hm a n - 1) (by change truncLen hm a n - 1 < truncLen hm a n; omega)
      ⟨by omega, by omega⟩

/-- Order `L = n - (S - 2^{a'_t} + 1)` of the final subtree `T_t` in `periodicBinaryTree`. -/
def lastTreeSize {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) : ℕ :=
  n - (periodicPrefixSum hm a (truncLen hm a n - 1) + 1)
theorem lastTreeSize_def {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    lastTreeSize hm a n = n - (periodicPrefixSum hm a (truncLen hm a n - 1) + 1) := by rfl
private lemma lastTreeSize_pos_and_odd {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} (hn : 4 ≤ n) (hne : Even n) :
    1 ≤ lastTreeSize hm a n ∧ lastTreeSize hm a n % 2 = 1 := by
  have := periodicPrefixSum_truncLen_sub_one_lt hm a n (by omega)
  obtain ⟨_, _⟩ := hne; obtain ⟨_, _⟩ := even_periodicPrefixSum hm a ha (truncLen hm a n - 1)
  rw [lastTreeSize_def]; omega
theorem one_le_lastTreeSize {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} (hn : 4 ≤ n) (hne : Even n) : 1 ≤ lastTreeSize hm a n :=
  (lastTreeSize_pos_and_odd hm a ha hn hne).1
theorem lastTreeSize_mod_two {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} (hn : 4 ≤ n) (hne : Even n) : lastTreeSize hm a n % 2 = 1 :=
  (lastTreeSize_pos_and_odd hm a ha hn hne).2
theorem lastTreeSize_le_pow_sub_one {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    lastTreeSize hm a n ≤ 2 ^ cyclicA hm a (truncLen hm a n) - 1 := by
  have := le_periodicPrefixSum_truncLen hm a n
  have hsucc := periodicPrefixSum_succ hm a (truncLen hm a n - 1)
  rw [Nat.sub_add_cancel (one_le_truncLen hm a n)] at hsucc
  have := Nat.one_le_pow (cyclicA hm a (truncLen hm a n)) 2 (by omega)
  rw [lastTreeSize_def]; omega
theorem log_lastTreeSize_add_one_le {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} (hn : 4 ≤ n) (hne : Even n) :
    Nat.log 2 (lastTreeSize hm a n) + 1 ≤ cyclicA hm a (truncLen hm a n) := by
  have := one_le_lastTreeSize hm a ha hn hne; have := lastTreeSize_le_pow_sub_one hm a n
  have := Nat.one_le_pow (cyclicA hm a (truncLen hm a n)) 2 (by omega)
  exact Nat.log_lt_of_lt_pow (by omega) (by omega)

/-- Vertex count of the `i`-th attached binary subtree `T_i` in `periodicBinaryTree`. -/
def subtreeSize {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n i : ℕ) : ℕ :=
  if i = truncLen hm a n then lastTreeSize hm a n else 2 ^ cyclicA hm a i - 1
theorem subtreeSize_def {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n i : ℕ) :
    subtreeSize hm a n i =
      if i = truncLen hm a n then lastTreeSize hm a n else 2 ^ cyclicA hm a i - 1 := by rfl
theorem subtreeSize_of_lt {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) {i : ℕ}
    (hit : i < truncLen hm a n) : subtreeSize hm a n i = 2 ^ cyclicA hm a i - 1 := by
  rw [subtreeSize_def, ite_eq_right_iff]; exact fun h ↦ (hit.ne h).elim
theorem subtreeSize_last {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    subtreeSize hm a n (truncLen hm a n) = lastTreeSize hm a n := by simp [subtreeSize_def]
theorem one_le_subtreeSize {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} (hn : 4 ≤ n) (hne : Even n) (i : ℕ) : 1 ≤ subtreeSize hm a n i := by
  rw [subtreeSize_def]; split_ifs
  · exact one_le_lastTreeSize hm a ha hn hne
  · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (one_le_cyclicA hm a ha i); simp at this; omega
theorem subtreeSize_mod_two {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} (hn : 4 ≤ n) (hne : Even n) (i : ℕ) : subtreeSize hm a n i % 2 = 1 := by
  rw [subtreeSize_def]; split_ifs
  · exact lastTreeSize_mod_two hm a ha hn hne
  · exact odd_pow_two_sub_one (one_le_cyclicA hm a ha i)

/-- Vertex type of `T_n((a_i))`: spine ends `spineStart`, `spineEnd`, and `branch i o`. -/
inductive PeriodicTreeVert {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) : Type
  | spineStart | spineEnd
  | branch (i : Fin (truncLen hm a n)) :
      Option (Fin (subtreeSize hm a n (i.val + 1))) → PeriodicTreeVert hm a n

/-- Equivalence identifying `PeriodicTreeVert` with a disjoint sum of spine endpoints and
branch-subtree vertices. -/
def periodicTreeVertEquiv {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    PeriodicTreeVert hm a n ≃ Unit ⊕ Unit ⊕
      (Σ i : Fin (truncLen hm a n), Option (Fin (subtreeSize hm a n (i.val + 1)))) where
  toFun := fun | .spineStart => .inl () | .spineEnd => .inr (.inl ())
               | .branch i o => .inr (.inr ⟨i, o⟩)
  invFun := fun | .inl () => .spineStart | .inr (.inl ()) => .spineEnd
                | .inr (.inr ⟨i, o⟩) => .branch i o
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | ⟨i, o⟩ <;> rfl

/-- Decidable equality instance for `PeriodicTreeVert`. -/
instance instDecidableEqPeriodicTreeVert {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    DecidableEq (PeriodicTreeVert hm a n) := fun _ _ ↦
  decidable_of_iff _ (periodicTreeVertEquiv hm a n).injective.eq_iff

/-- `Fintype` instance for `PeriodicTreeVert`. -/
instance instFintypePeriodicTreeVert {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    Fintype (PeriodicTreeVert hm a n) := Fintype.ofEquiv _ (periodicTreeVertEquiv hm a n).symm

/-- Horizontal spine coordinate (`0`, `i + 1`, or `t + 1`) of a vertex in `PeriodicTreeVert`. -/
def PeriodicTreeVert.spineIdx {m : ℕ} {hm : 0 < m} {a : Fin m → ℕ} {n : ℕ} :
    PeriodicTreeVert hm a n → ℕ
  | .spineStart => 0 | .branch i _ => i.val + 1 | .spineEnd => truncLen hm a n + 1
@[simp] theorem PeriodicTreeVert.spineIdx_spineStart {m : ℕ} {hm : 0 < m} {a : Fin m → ℕ}
    {n : ℕ} : (PeriodicTreeVert.spineStart : PeriodicTreeVert hm a n).spineIdx = 0 := by rfl
@[simp] theorem PeriodicTreeVert.spineIdx_branch {m : ℕ} {hm : 0 < m} {a : Fin m → ℕ}
    {n : ℕ} (i : Fin (truncLen hm a n)) (o : Option (Fin (subtreeSize hm a n (i.val + 1)))) :
    (PeriodicTreeVert.branch i o).spineIdx = i.val + 1 := by rfl
@[simp] theorem PeriodicTreeVert.spineIdx_spineEnd {m : ℕ} {hm : 0 < m} {a : Fin m → ℕ}
    {n : ℕ} :
    (PeriodicTreeVert.spineEnd : PeriodicTreeVert hm a n).spineIdx = truncLen hm a n + 1 := by rfl

/-- The periodic 1--3 tree `T_n((a_i))` has `n` vertices. -/
theorem card_periodicTreeVert {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (PeriodicTreeVert hm a n) = n := by
  rw [Fintype.card_congr (periodicTreeVertEquiv hm a n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_option,
    Fintype.card_fin]
  have ht1 := one_le_truncLen hm a n
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ subtreeSize hm a n (k + 1) + 1),
    show truncLen hm a n = (truncLen hm a n - 1) + 1 by omega, Finset.sum_range_succ,
    Nat.sub_add_cancel ht1,
    show (∑ j ∈ Finset.range (truncLen hm a n - 1), (subtreeSize hm a n (j + 1) + 1)) =
      ∑ i ∈ Finset.Icc 1 (truncLen hm a n - 1), 2 ^ cyclicA hm a i from
      Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [subtreeSize_of_lt hm a n (by omega)]
          have := Nat.one_le_pow (cyclicA hm a (j + 1)) 2 (by omega); omega),
    subtreeSize_last, lastTreeSize_def, periodicPrefixSum_def]
  have hlt := periodicPrefixSum_truncLen_sub_one_lt hm a n (by omega)
  rw [periodicPrefixSum_def] at hlt; omega

private def periodicAdj {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    PeriodicTreeVert hm a n → PeriodicTreeVert hm a n → Prop
  | .spineStart, .branch i none | .branch i none, .spineStart => i.val = 0
  | .spineEnd, .branch i none | .branch i none, .spineEnd => i.val + 1 = truncLen hm a n
  | .branch i none, .branch j none => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .branch i none, .branch j (some y) => i = j ∧ y.val = 0
  | .branch i (some x), .branch j none => i = j ∧ x.val = 0
  | .branch i (some x), .branch j (some y) =>
      i = j ∧ ((y.val + 1) / 2 = x.val + 1 ∨ (x.val + 1) / 2 = y.val + 1)
  | _, _ => False

/-- The periodic 1--3 tree `T_n((a_i))` on `n` vertices (`n ≥ 4` even). -/
def periodicBinaryTree {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    SimpleGraph (PeriodicTreeVert hm a n) where
  Adj := periodicAdj hm a n
  symm := ⟨fun x y h ↦ by
    rcases x with _ | _ | ⟨i, _ | x⟩ <;> rcases y with _ | _ | ⟨j, _ | y⟩ <;>
      first | exact h | exact h.symm | exact ⟨h.1.symm, h.2⟩ | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | _ | ⟨i, _ | x⟩ <;> simp only [periodicAdj] at h <;> omega⟩

section PeriodicAPI
variable {m : ℕ} {hm : 0 < m} {a : Fin m → ℕ} {n : ℕ}

theorem periodicBinaryTree_adj_iff (u v : PeriodicTreeVert hm a n) :
    (periodicBinaryTree hm a n).Adj u v ↔ match u, v with
      | .spineStart, .branch i none | .branch i none, .spineStart => i.val = 0
      | .spineEnd, .branch i none | .branch i none, .spineEnd => i.val + 1 = truncLen hm a n
      | .branch i none, .branch j none => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | .branch i none, .branch j (some y) => i = j ∧ y.val = 0
      | .branch i (some x), .branch j none => i = j ∧ x.val = 0
      | .branch i (some x), .branch j (some y) =>
          i = j ∧ ((y.val + 1) / 2 = x.val + 1 ∨ (x.val + 1) / 2 = y.val + 1)
      | _, _ => False := by
  rcases u with _ | _ | ⟨i, _ | x⟩ <;> rcases v with _ | _ | ⟨j, _ | y⟩ <;> rfl
@[simp, grind =] theorem periodicBinaryTree_adj_spineStart_branch_none
    (i : Fin (truncLen hm a n)) :
    (periodicBinaryTree hm a n).Adj .spineStart (.branch i none) ↔ i.val = 0 := by rfl
@[simp, grind =] theorem periodicBinaryTree_adj_branch_none_spineStart
    (i : Fin (truncLen hm a n)) :
    (periodicBinaryTree hm a n).Adj (.branch i none) .spineStart ↔ i.val = 0 := by rfl
@[simp, grind =] theorem periodicBinaryTree_adj_spineEnd_branch_none
    (i : Fin (truncLen hm a n)) :
    (periodicBinaryTree hm a n).Adj .spineEnd (.branch i none) ↔
      i.val + 1 = truncLen hm a n := by rfl
@[simp, grind =] theorem periodicBinaryTree_adj_branch_none_spineEnd
    (i : Fin (truncLen hm a n)) :
    (periodicBinaryTree hm a n).Adj (.branch i none) .spineEnd ↔
      i.val + 1 = truncLen hm a n := by rfl
@[simp, grind =] theorem periodicBinaryTree_adj_branch_none_branch_none
    (i j : Fin (truncLen hm a n)) :
    (periodicBinaryTree hm a n).Adj (.branch i none) (.branch j none) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by rfl
@[simp, grind =] theorem periodicBinaryTree_adj_branch_none_branch_some
    (i j : Fin (truncLen hm a n)) (y : Fin (subtreeSize hm a n (j.val + 1))) :
    (periodicBinaryTree hm a n).Adj (.branch i none) (.branch j (some y)) ↔
      i = j ∧ y.val = 0 := by rfl
@[simp, grind =] theorem periodicBinaryTree_adj_branch_some_branch_none
    (i j : Fin (truncLen hm a n)) (x : Fin (subtreeSize hm a n (i.val + 1))) :
    (periodicBinaryTree hm a n).Adj (.branch i (some x)) (.branch j none) ↔
      i = j ∧ x.val = 0 := by rfl
@[simp, grind =] theorem periodicBinaryTree_adj_branch_some_branch_some
    (i j : Fin (truncLen hm a n)) (x : Fin (subtreeSize hm a n (i.val + 1)))
    (y : Fin (subtreeSize hm a n (j.val + 1))) :
    (periodicBinaryTree hm a n).Adj (.branch i (some x)) (.branch j (some y)) ↔
      i = j ∧ ((y.val + 1) / 2 = x.val + 1 ∨ (x.val + 1) / 2 = y.val + 1) := by rfl

/-- Decidable adjacency instance for `periodicBinaryTree`. -/
instance instDecidableRelPeriodicBinaryTreeAdj :
    DecidableRel (periodicBinaryTree hm a n).Adj := fun x y ↦ by
  rcases x with _ | _ | ⟨i, _ | x⟩ <;> rcases y with _ | _ | ⟨j, _ | y⟩ <;>
    rw [periodicBinaryTree_adj_iff] <;> dsimp <;> infer_instance

private abbrev periodicBranchHom (i : Fin (truncLen hm a n)) :
    binHeapTree (subtreeSize hm a n (i.val + 1)) →g periodicBinaryTree hm a n :=
  ⟨fun x ↦ .branch i (some x), fun h ↦ ⟨rfl, h⟩⟩

private lemma branch_none_eq_iff {i j : Fin (truncLen hm a n)} :
    (PeriodicTreeVert.branch i none : PeriodicTreeVert hm a n) = .branch j none ↔ i = j :=
  ⟨fun h ↦ (PeriodicTreeVert.branch.inj h).1, fun h ↦ h ▸ rfl⟩

private lemma branch_some_ne_none {i j : Fin (truncLen hm a n)}
    {x : Fin (subtreeSize hm a n (i.val + 1))}
    (h : (PeriodicTreeVert.branch i (some x) : PeriodicTreeVert hm a n) = .branch j none) :
    False := by
  obtain ⟨hij, h2⟩ := PeriodicTreeVert.branch.inj h
  subst hij
  cases eq_of_heq h2
private def periodicVertRank : PeriodicTreeVert hm a n → ℕ
  | .spineStart => 0 | .branch i none => (i.val + 1) * (n + 1)
  | .branch i (some x) => (i.val + 1) * (n + 1) + (x.val + 1)
  | .spineEnd => (truncLen hm a n + 1) * (n + 1)
private def periodicParentVert : PeriodicTreeVert hm a n → PeriodicTreeVert hm a n
  | .spineStart => .spineStart
  | .spineEnd =>
      .branch ⟨truncLen hm a n - 1, Nat.sub_lt (one_le_truncLen hm a n) Nat.one_pos⟩ none
  | .branch i none => if _ : i.val = 0 then .spineStart else .branch ⟨i.val - 1, by omega⟩ none
  | .branch i (some x) =>
      if _ : x.val = 0 then .branch i none else .branch i (some ⟨(x.val + 1) / 2 - 1, by omega⟩)

private lemma periodicParentVert_adj {v : PeriodicTreeVert hm a n} (hv : v ≠ .spineStart) :
    (periodicBinaryTree hm a n).Adj (periodicParentVert v) v := by
  rcases v with _ | _ | ⟨i, _ | x⟩
  · exact (hv rfl).elim
  · simp [periodicParentVert, Nat.sub_add_cancel (one_le_truncLen hm a n)]
  · dsimp [periodicParentVert]; split_ifs with hi0 <;> simp [hi0]; omega
  · dsimp [periodicParentVert]; split_ifs with hx0 <;> simp [hx0]; omega

private lemma periodicVertRank_parent_lt (v : PeriodicTreeVert hm a n) (hv : v ≠ .spineStart)
    (hcard : Fintype.card (PeriodicTreeVert hm a n) = n) :
    periodicVertRank (periodicParentVert v) < periodicVertRank v := by
  have : ∀ i : Fin (truncLen hm a n), subtreeSize hm a n (i.val + 1) ≤ n := fun i ↦ by
    simpa [hcard] using Fintype.card_le_of_injective
      (fun x : Fin (subtreeSize hm a n (i.val + 1)) ↦
        (PeriodicTreeVert.branch i (some x) : PeriodicTreeVert hm a n)) fun _ _ h ↦ by cases h; rfl
  rcases v with _ | _ | ⟨i, _ | x⟩
  · exact (hv rfl).elim
  · simp only [periodicParentVert, periodicVertRank, Nat.sub_add_cancel (one_le_truncLen hm a n)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
  · dsimp [periodicParentVert]; split_ifs with hi0
    · simp [periodicVertRank]
    · simp only [periodicVertRank]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · dsimp [periodicParentVert]; split_ifs <;> simp [periodicVertRank]; omega

private lemma adj_eq_parent_or_swap {u v : PeriodicTreeVert hm a n}
    (h : (periodicBinaryTree hm a n).Adj u v) :
    u = periodicParentVert v ∨ v = periodicParentVert u := by
  rw [periodicBinaryTree_adj_iff] at h; match u, v, h with
  | .spineStart, .branch _ none, hj => left; simp [periodicParentVert, hj]
  | .branch _ none, .spineStart, hi => right; simp [periodicParentVert, hi]
  | .spineEnd, .branch _ none, _ =>
      right; exact congrArg (PeriodicTreeVert.branch · none) (Fin.ext (by dsimp; omega))
  | .branch _ none, .spineEnd, _ =>
      left; exact congrArg (PeriodicTreeVert.branch · none) (Fin.ext (by dsimp; omega))
  | .branch _ none, .branch j none, .inl _ =>
      left; simp only [periodicParentVert, show j.val ≠ 0 by omega, ↓reduceDIte]
      exact congrArg (PeriodicTreeVert.branch · none) (Fin.ext (by dsimp; omega))
  | .branch i none, .branch _ none, .inr _ =>
      right; simp only [periodicParentVert, show i.val ≠ 0 by omega, ↓reduceDIte]
      exact congrArg (PeriodicTreeVert.branch · none) (Fin.ext (by dsimp; omega))
  | .branch _ none, .branch _ (some _), ⟨rfl, hy0⟩ => left; simp [periodicParentVert, hy0]
  | .branch _ (some _), .branch _ none, ⟨rfl, hx0⟩ => right; simp [periodicParentVert, hx0]
  | .branch _ (some _), .branch _ (some y), ⟨rfl, .inl _⟩ =>
      left; simp only [periodicParentVert, show y.val ≠ 0 by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
  | .branch _ (some x), .branch _ (some _), ⟨rfl, .inr _⟩ =>
      right; simp only [periodicParentVert, show x.val ≠ 0 by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)

theorem isTree_periodicBinaryTree (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n) :
    (periodicBinaryTree hm a n).IsTree := by
  let T := periodicBinaryTree hm a n
  have : Nonempty (PeriodicTreeVert hm a n) := ⟨.spineStart⟩
  have hcard := card_periodicTreeVert hm a hn
  have hreach_none : ∀ i : Fin (truncLen hm a n), T.Reachable .spineStart (.branch i none) := by
    rintro ⟨i, hi⟩; induction i with
    | zero => exact Adj.reachable (by simp [T])
    | succ i ih => exact (ih (by omega)).trans (Adj.reachable (by simp [T]))
  have hreach : ∀ v : PeriodicTreeVert hm a n, T.Reachable .spineStart v := fun v ↦ by
    rcases v with _ | _ | ⟨i, _ | x⟩
    · exact Reachable.rfl
    · exact (hreach_none ⟨truncLen hm a n - 1,
        Nat.sub_lt (one_le_truncLen hm a n) Nat.one_pos⟩).trans
        (Adj.reachable (by simp [T, Nat.sub_add_cancel (one_le_truncLen hm a n)]))
    · exact hreach_none i
    · have hsub := one_le_subtreeSize hm a ha hn hne (i.val + 1)
      exact (hreach_none i).trans ((Adj.reachable (by simp [T] : T.Adj (.branch i none)
        (.branch i (some ⟨0, hsub⟩)))).trans (((isTree_binHeapTree hsub).connected ⟨0, hsub⟩ x).map
        (periodicBranchHom i)))
  refine isTree_iff_connected_and_card.mpr ⟨Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v),
    ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  suffices hE : (periodicBinaryTree hm a n).edgeFinset.card =
      (Finset.univ.erase (.spineStart : PeriodicTreeVert hm a n)).card by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hE
    have : 1 ≤ Fintype.card (PeriodicTreeVert hm a n) := Fintype.card_pos_iff.mpr ⟨.spineStart⟩
    omega
  refine Eq.symm <| Finset.card_bij (fun v _ ↦ s(periodicParentVert v, v))
    (fun v hv ↦ mem_edgeFinset.mpr
      (periodicParentVert_adj (Finset.mem_erase.mp hv).1))
    ?_ ?_
  · intro u hu v hv heq
    have hlu := periodicVertRank_parent_lt u (Finset.mem_erase.mp hu).1 hcard
    have hlv := periodicVertRank_parent_lt v (Finset.mem_erase.mp hv).1 hcard
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> [exact h2; (rw [h1, h2] at hlu; omega)]
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he; rcases adj_eq_parent_or_swap he with rfl | rfl
    · exact ⟨v, Finset.mem_erase.mpr ⟨fun hv ↦ by subst hv; simp [periodicParentVert] at he,
        Finset.mem_univ _⟩, rfl⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨fun hu ↦ by subst hu; simp [periodicParentVert] at he,
        Finset.mem_univ _⟩, Sym2.eq_swap⟩

theorem degree_periodicBinaryTree_spineStart :
    (periodicBinaryTree hm a n).degree .spineStart = 1 := by
  rw [← card_neighborFinset_eq_degree, show (periodicBinaryTree hm a n).neighborFinset
    .spineStart = {.branch ⟨0, one_le_truncLen hm a n⟩ none} from by
    ext w; rcases w with _ | _ | ⟨i, _ | x⟩
    · simp
    · simp [periodicBinaryTree_adj_iff]
    · simp only [mem_neighborFinset, periodicBinaryTree_adj_spineStart_branch_none,
        Finset.mem_singleton, branch_none_eq_iff, Fin.ext_iff]
    · simp only [mem_neighborFinset, periodicBinaryTree_adj_iff, Finset.mem_singleton]
      exact ⟨False.elim, branch_some_ne_none⟩,
    Finset.card_singleton]

theorem degree_periodicBinaryTree_spineEnd :
    (periodicBinaryTree hm a n).degree .spineEnd = 1 := by
  have ht1 := one_le_truncLen hm a n
  rw [← card_neighborFinset_eq_degree, show (periodicBinaryTree hm a n).neighborFinset
    .spineEnd = {.branch ⟨truncLen hm a n - 1, Nat.sub_lt ht1 Nat.one_pos⟩ none} from by
    ext w; rcases w with _ | _ | ⟨i, _ | x⟩
    · simp [periodicBinaryTree_adj_iff]
    · simp
    · simp only [mem_neighborFinset, periodicBinaryTree_adj_spineEnd_branch_none,
        Finset.mem_singleton, branch_none_eq_iff, Fin.ext_iff]
      have := i.isLt; omega
    · simp only [mem_neighborFinset, periodicBinaryTree_adj_iff, Finset.mem_singleton]
      exact ⟨False.elim, branch_some_ne_none⟩,
    Finset.card_singleton]

theorem degree_periodicBinaryTree_branch_none (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (i : Fin (truncLen hm a n)) :
    (periodicBinaryTree hm a n).degree (.branch i none) = 3 := by
  have hsub := one_le_subtreeSize hm a ha hn hne (i.val + 1)
  let nbL : PeriodicTreeVert hm a n :=
    if _ : i.val = 0 then .spineStart else .branch ⟨i.val - 1, by omega⟩ none
  let nbR : PeriodicTreeVert hm a n :=
    if _ : i.val + 1 = truncLen hm a n then .spineEnd else .branch ⟨i.val + 1, by omega⟩ none
  have hLR : nbL ≠ nbR := fun h ↦ by
    have := congrArg PeriodicTreeVert.spineIdx h; dsimp [nbL, nbR] at this
    (split_ifs at this <;> simp at this); omega
  have hnotL : ∀ j y, PeriodicTreeVert.branch j (some y) ≠ nbL := by
    intro j y h; dsimp [nbL] at h; split_ifs at h; exact branch_some_ne_none h
  have hnotR : ∀ j y, PeriodicTreeVert.branch j (some y) ≠ nbR := by
    intro j y h; dsimp [nbR] at h; split_ifs at h; exact branch_some_ne_none h
  have hB : PeriodicTreeVert.branch i (some ⟨0, hsub⟩) ∉ ({nbL, nbR} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hnotL i _ h
    · exact hnotR i _ h
  have hmemL : ∀ j : Fin (truncLen hm a n),
      PeriodicTreeVert.branch j none = nbL ↔ i.val ≠ 0 ∧ j.val = i.val - 1 := fun j ↦ by
    dsimp [nbL]; split_ifs with h0
    · exact ⟨fun h ↦ (by cases h), fun ⟨h, _⟩ ↦ (h h0).elim⟩
    · rw [branch_none_eq_iff, Fin.ext_iff]; simp [h0]
  have hmemR : ∀ j : Fin (truncLen hm a n),
      PeriodicTreeVert.branch j none = nbR ↔
        i.val + 1 ≠ truncLen hm a n ∧ j.val = i.val + 1 := fun j ↦ by
    dsimp [nbR]; split_ifs with ht
    · exact ⟨fun h ↦ (by cases h), fun ⟨h, _⟩ ↦ (h ht).elim⟩
    · rw [branch_none_eq_iff, Fin.ext_iff]; simp [ht]
  rw [← card_neighborFinset_eq_degree, show (periodicBinaryTree hm a n).neighborFinset
      (.branch i none) = insert (.branch i (some ⟨0, hsub⟩)) {nbL, nbR} by
    ext w; rcases w with _ | _ | ⟨j, _ | y⟩
    · dsimp [nbL, nbR]; split_ifs <;> simp [periodicBinaryTree_adj_iff] <;> omega
    · dsimp [nbL, nbR]; split_ifs <;> simp [periodicBinaryTree_adj_iff] <;> omega
    · have hi_lt := i.isLt; have hj_lt := j.isLt
      simp only [mem_neighborFinset, periodicBinaryTree_adj_branch_none_branch_none,
        Finset.mem_insert, Finset.mem_singleton,
        show PeriodicTreeVert.branch j none ≠ .branch i (some ⟨0, hsub⟩) from
          fun h ↦ branch_some_ne_none h.symm, false_or, hmemL j, hmemR j]
      omega
    · simp only [mem_neighborFinset, periodicBinaryTree_adj_branch_none_branch_some,
        Finset.mem_insert, Finset.mem_singleton, hnotL j y, hnotR j y, or_false]
      by_cases hij : i = j
      · subst hij; simp [Fin.ext_iff]
      · refine ⟨fun ⟨h, _⟩ ↦ (hij h).elim, fun h ↦ ?_⟩
        obtain ⟨h1, _⟩ := PeriodicTreeVert.branch.inj h; exact (hij h1.symm).elim,
    Finset.card_insert_of_notMem hB, Finset.card_pair hLR]

theorem degree_periodicBinaryTree_branch_some (i : Fin (truncLen hm a n))
    (x : Fin (subtreeSize hm a n (i.val + 1))) :
    (periodicBinaryTree hm a n).degree (.branch i (some x)) =
      (binHeapTree (subtreeSize hm a n (i.val + 1))).degree x + if x.val = 0 then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let emb : Fin (subtreeSize hm a n (i.val + 1)) ↪ PeriodicTreeVert hm a n :=
    ⟨fun y ↦ PeriodicTreeVert.branch i (some y),
      fun _ _ h ↦ Option.some.inj (eq_of_heq (PeriodicTreeVert.branch.inj h).2)⟩
  let S : Finset (PeriodicTreeVert hm a n) :=
    ((binHeapTree (subtreeSize hm a n (i.val + 1))).neighborFinset x).map emb
  have hnone_not_S : ∀ j, PeriodicTreeVert.branch j none ∉ S := by
    intro j hj; obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hj
    exact branch_some_ne_none hy
  rw [show (periodicBinaryTree hm a n).neighborFinset (.branch i (some x)) =
      if x.val = 0 then insert (.branch i none) S else S by
    ext z; rcases z with _ | _ | ⟨j, _ | y⟩
    · split_ifs <;> simp [S, emb, periodicBinaryTree_adj_iff]
    · split_ifs <;> simp [S, emb, periodicBinaryTree_adj_iff]
    · split_ifs with hx0
      · simp only [mem_neighborFinset, periodicBinaryTree_adj_branch_some_branch_none,
          Finset.mem_insert, branch_none_eq_iff, hnone_not_S, or_false, hx0, and_true, eq_comm]
      · simp only [mem_neighborFinset, periodicBinaryTree_adj_branch_some_branch_none,
          hnone_not_S, hx0, and_false]
    · by_cases hij : j = i
      · subst hij
        have hmemS : PeriodicTreeVert.branch j (some y) ∈ S ↔
            (binHeapTree (subtreeSize hm a n (j.val + 1))).Adj x y := by
          change emb y ∈ S ↔ _
          rw [Finset.mem_map' emb, mem_neighborFinset]
        split_ifs <;>
          simp [periodicBinaryTree_adj_iff, hmemS, binHeapTree_adj,
            show PeriodicTreeVert.branch j (some y) ≠ .branch j none from branch_some_ne_none]
      · have hnotS : PeriodicTreeVert.branch j (some y) ∉ S := by
          intro hmS; obtain ⟨y', -, hy'⟩ := Finset.mem_map.mp hmS
          exact hij (PeriodicTreeVert.branch.inj hy').1.symm
        have hij' : i ≠ j := Ne.symm hij
        split_ifs <;>
          simp [periodicBinaryTree_adj_iff, hnotS, hij',
            show PeriodicTreeVert.branch j (some y) ≠ .branch i none from branch_some_ne_none]]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (hnone_not_S i), Finset.card_map];
    rw [Finset.card_map, add_zero]]

/-- For positive `a : Fin m → ℕ` and even `n ≥ 4`, `periodicBinaryTree` is a 1--3 tree. -/
theorem isOneThreeTree_periodicBinaryTree (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n) :
    IsOneThreeTree (periodicBinaryTree hm a n) := by
  rw [isOneThreeTree_iff]; refine ⟨isTree_periodicBinaryTree ha hn hne, fun v ↦ ?_⟩
  rcases v with _ | _ | ⟨i, _ | x⟩
  · exact Or.inl degree_periodicBinaryTree_spineStart
  · exact Or.inl degree_periodicBinaryTree_spineEnd
  · exact Or.inr (degree_periodicBinaryTree_branch_none ha hn hne i)
  · rw [degree_periodicBinaryTree_branch_some i x]
    have hK1 := one_le_subtreeSize hm a ha hn hne (i.val + 1)
    have hodd := subtreeSize_mod_two hm a ha hn hne (i.val + 1)
    by_cases hx0 : x.val = 0
    · rw [show x = ⟨0, hK1⟩ from Fin.ext hx0, degree_binHeapTree_root hK1]
      dsimp; split_ifs <;> [left; omega; right] <;> omega
    · simp only [hx0, ↓reduceIte, add_zero]
      exact degree_binHeapTree_of_odd_of_ne_zero hodd hx0

theorem branch_some_mem_treeLeaves_periodicBinaryTree_iff (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) (i : Fin (truncLen hm a n)) (x : Fin (subtreeSize hm a n (i.val + 1))) :
    PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n) ↔
      (binHeapTree (subtreeSize hm a n (i.val + 1))).degree x ≤ 1 := by
  rw [mem_treeLeaves_iff, degree_periodicBinaryTree_branch_some i x]
  have hK1 := one_le_subtreeSize hm a ha hn hne (i.val + 1)
  have hodd := subtreeSize_mod_two hm a ha hn hne (i.val + 1)
  by_cases hx0 : x.val = 0
  · rw [show x = ⟨0, hK1⟩ from Fin.ext hx0, degree_binHeapTree_root hK1]
    dsimp; split_ifs <;> [simp; omega; simp]
  · simp [hx0]

/-- Exact characterization of all tree leaves of `periodicBinaryTree`. -/
theorem mem_treeLeaves_periodicBinaryTree_iff (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (v : PeriodicTreeVert hm a n) :
    v ∈ treeLeaves (periodicBinaryTree hm a n) ↔ match v with
      | .spineStart | .spineEnd => True | .branch _ none => False
      | .branch i (some x) => (binHeapTree (subtreeSize hm a n (i.val + 1))).degree x ≤ 1 := by
  rcases v with _ | _ | ⟨i, _ | x⟩
  · simp [mem_treeLeaves_iff, degree_periodicBinaryTree_spineStart]
  · simp [mem_treeLeaves_iff, degree_periodicBinaryTree_spineEnd]
  · simp [mem_treeLeaves_iff, degree_periodicBinaryTree_branch_none ha hn hne]
  · exact branch_some_mem_treeLeaves_periodicBinaryTree_iff ha hn hne i x
end PeriodicAPI
end PeriodicConstruction

/-! ### 4. Exact Distances in `periodicBinaryTree` -/
section PeriodicDistances

private def spineVert {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (n : ℕ) :
    (k : ℕ) → k ≤ truncLen hm a n + 1 → PeriodicTreeVert hm a n
  | 0, _ => .spineStart
  | k + 1, _ => if h : k < truncLen hm a n then .branch ⟨k, h⟩ none else .spineEnd

private def spineGate {m : ℕ} {hm : 0 < m} {a : Fin m → ℕ} {n : ℕ} :
    PeriodicTreeVert hm a n → PeriodicTreeVert hm a n
  | .spineStart => .spineStart | .branch i _ => .branch i none | .spineEnd => .spineEnd

variable {m : ℕ} {hm : 0 < m} {a : Fin m → ℕ} {ha : ∀ i, 1 ≤ a i}
  {n : ℕ} {hn : 4 ≤ n} {hne : Even n}

private lemma spineVert_spineIdx (v : PeriodicTreeVert hm a n)
    (hv : v.spineIdx ≤ truncLen hm a n + 1) : spineVert hm a n v.spineIdx hv = spineGate v := by
  rcases v with _ | _ | ⟨i, _ | x⟩
  · rfl
  · dsimp [spineVert, spineGate, PeriodicTreeVert.spineIdx]
    split_ifs with h <;> [exact (lt_irrefl _ h).elim; rfl]
  · dsimp [spineVert, spineGate, PeriodicTreeVert.spineIdx]
    split_ifs with h <;> [rfl; exact (h i.isLt).elim]
  · dsimp [spineVert, spineGate, PeriodicTreeVert.spineIdx]
    split_ifs with h <;> [rfl; exact (h i.isLt).elim]

private lemma spineIdx_spineVert (k : ℕ) (hk : k ≤ truncLen hm a n + 1) :
    (spineVert hm a n k hk).spineIdx = k := by
  cases k <;> [rfl; (dsimp [spineVert]; split_ifs <;> simp; omega)]

private lemma adj_spineVert_succ (k : ℕ) (hk : k + 1 ≤ truncLen hm a n + 1) :
    (periodicBinaryTree hm a n).Adj
      (spineVert hm a n k (by omega)) (spineVert hm a n (k + 1) hk) := by
  have := one_le_truncLen hm a n; cases k with
  | zero => dsimp [spineVert]; split_ifs <;> [simp; omega]
  | succ k => dsimp [spineVert]; split_ifs <;> simp <;> omega

private lemma exists_spinePath (u v : ℕ) (huv : u ≤ v) (hv : v ≤ truncLen hm a n + 1) :
    ∃ p : (periodicBinaryTree hm a n).Walk
        (spineVert hm a n u (le_trans huv hv)) (spineVert hm a n v hv),
      p.IsPath ∧ p.length = v - u ∧ ∀ z ∈ p.support,
        (∀ i y, z ≠ .branch i (some y)) ∧ u ≤ z.spineIdx ∧ z.spineIdx ≤ v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv; induction d with
  | zero =>
      refine ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz
      refine ⟨?_, by rw [spineIdx_spineVert], by rw [spineIdx_spineVert]; omega⟩
      cases u with
      | zero => exact fun _ _ h ↦ by cases h
      | succ u => dsimp [spineVert]; split_ifs <;> exact fun _ _ h ↦ by cases h
  | succ d ih =>
      obtain ⟨q, hq, hlen, hsupp⟩ := ih (by omega) (by omega)
      have hadj := adj_spineVert_succ (a := a) (n := n) (u + d) hv
      have hnotin : spineVert hm a n (u + d + 1) hv ∉ q.support := fun hmem ↦ by
        have := (hsupp _ hmem).2.2; rw [spineIdx_spineVert] at this; omega
      refine ⟨q.concat hadj, hq.concat hnotin hadj, by rw [Walk.length_concat, hlen]; omega,
        fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz; rcases hz with hz | rfl
      · obtain ⟨hnb, h1, _⟩ := hsupp z hz; exact ⟨hnb, h1, by omega⟩
      · refine ⟨?_, by rw [spineIdx_spineVert]; omega, by rw [spineIdx_spineVert]⟩
        dsimp [spineVert]; split_ifs <;> exact fun _ _ h ↦ by cases h

private lemma exists_branchGateWalk (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (i : Fin (truncLen hm a n)) (x : Fin (subtreeSize hm a n (i.val + 1))) :
    ∃ p : (periodicBinaryTree hm a n).Walk (.branch i none) (.branch i (some x)),
      p.IsPath ∧ p.length = 1 + (binHeapTree (subtreeSize hm a n (i.val + 1))).dist
        ⟨0, one_le_subtreeSize hm a ha hn hne (i.val + 1)⟩ x ∧
      ∀ z ∈ p.support, z.spineIdx = i.val + 1 ∧
        (z = .branch i none ∨ ∃ i' y, z = .branch i' (some y)) := by
  have hK1 := one_le_subtreeSize hm a ha hn hne (i.val + 1); have hTb := isTree_binHeapTree hK1
  let f := periodicBranchHom (hm := hm) (a := a) (n := n) i
  have hadj0 : (periodicBinaryTree hm a n).Adj (.branch i none) (f ⟨0, hK1⟩) := ⟨rfl, rfl⟩
  have hp : (Walk.cons hadj0 ((hTb.uniquePath ⟨0, hK1⟩ x).map f)).IsPath :=
    (Walk.cons_isPath_iff _ _).mpr ⟨(hTb.uniquePath_isPath _ x).map
      (fun _ _ h ↦ Option.some.inj (eq_of_heq (PeriodicTreeVert.branch.inj h).2)),
      fun h ↦ by
        rw [Walk.support_map, List.mem_map] at h; rcases h with ⟨_, -, h⟩
        exact branch_some_ne_none h⟩
  refine ⟨_, hp, by rw [Walk.length_cons, Walk.length_map, hTb.uniquePath_length_eq_dist, add_comm],
    fun z hz ↦ ?_⟩
  rw [Walk.support_cons, List.mem_cons] at hz; rcases hz with rfl | hz
  · exact ⟨rfl, Or.inl rfl⟩
  · rw [Walk.support_map, List.mem_map] at hz; obtain ⟨y, -, rfl⟩ := hz
    exact ⟨rfl, Or.inr ⟨i, y, rfl⟩⟩

theorem dist_periodicBinaryTree_branch_gate (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (i : Fin (truncLen hm a n)) (x : Fin (subtreeSize hm a n (i.val + 1))) :
    (periodicBinaryTree hm a n).dist (.branch i none) (.branch i (some x)) =
      1 + (binHeapTree (subtreeSize hm a n (i.val + 1))).dist
        ⟨0, one_le_subtreeSize hm a ha hn hne (i.val + 1)⟩ x := by
  obtain ⟨_, hp, hlen, -⟩ := exists_branchGateWalk ha hn hne i x
  exact (dist_eq_of_isPath (isTree_periodicBinaryTree ha hn hne) hp).trans hlen

private lemma exists_branchGatePath (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (v : PeriodicTreeVert hm a n) :
    ∃ p : (periodicBinaryTree hm a n).Walk (spineGate v) v,
      p.IsPath ∧ p.length = (periodicBinaryTree hm a n).dist (spineGate v) v ∧
      ∀ z ∈ p.support,
        z.spineIdx = v.spineIdx ∧ (z = spineGate v ∨ ∃ i y, z = .branch i (some y)) := by
  rcases v with _ | _ | ⟨i, _ | x⟩
  · dsimp only [spineGate]
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z hz ↦ by simp at hz; simp [hz]⟩
  · dsimp only [spineGate]
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z hz ↦ by simp at hz; simp [hz]⟩
  · dsimp only [spineGate]
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z hz ↦ by simp at hz; simp [hz]⟩
  · obtain ⟨p, hp, hlen, hsupp⟩ := exists_branchGateWalk ha hn hne i x
    exact ⟨p, hp, hlen.trans (dist_periodicBinaryTree_branch_gate ha hn hne i x).symm, hsupp⟩

private lemma dist_periodicBinaryTree_via_spine (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    {u v : PeriodicTreeVert hm a n} (huv : u.spineIdx < v.spineIdx) :
    (periodicBinaryTree hm a n).dist u v =
      (periodicBinaryTree hm a n).dist u (spineGate u) + (v.spineIdx - u.spineIdx) +
        (periodicBinaryTree hm a n).dist (spineGate v) v := by
  have hle : v.spineIdx ≤ truncLen hm a n + 1 := by rcases v with _ | _ | ⟨j, _⟩ <;> simp
  obtain ⟨pu, hpu, hlenu, hsuppu⟩ := exists_branchGatePath ha hn hne u
  obtain ⟨ps, hps, hlens, hsupps⟩ :=
    exists_spinePath u.spineIdx v.spineIdx (by omega) hle
  obtain ⟨pv, hpv, hlenv, hsuppv⟩ := exists_branchGatePath ha hn hne v
  let ps' := ps.copy (spineVert_spineIdx u (by omega)) (spineVert_spineIdx v hle)
  have hp12 : (pu.reverse.append ps').IsPath :=
    isPath_append_of_inter_eq hpu.reverse ((Walk.isPath_copy ps _ _).mpr hps) fun z hz1 hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz1
      obtain ⟨-, hbr⟩ := hsuppu z hz1; obtain ⟨hnb, -⟩ := hsupps z (by simpa [ps'] using hz2)
      rcases hbr with rfl | ⟨i, y, rfl⟩ <;> [rfl; exact (hnb i y rfl).elim]
  have hp : ((pu.reverse.append ps').append pv).IsPath :=
    isPath_append_of_inter_eq hp12 hpv fun z hz12 hz3 ↦ by
      obtain ⟨hspv, hbrv⟩ := hsuppv z hz3
      rcases (Walk.mem_support_append_iff pu.reverse ps').mp hz12 with hz1 | hz2
      · rw [Walk.support_reverse, List.mem_reverse] at hz1; have := (hsuppu z hz1).1; omega
      · obtain ⟨hnb, -⟩ := hsupps z (by simpa [ps'] using hz2)
        rcases hbrv with rfl | ⟨i, y, rfl⟩ <;> [rfl; exact (hnb i y rfl).elim]
  rw [dist_eq_of_isPath (isTree_periodicBinaryTree ha hn hne) hp, Walk.length_append,
    Walk.length_append, Walk.length_reverse, hlenu, hlenv, Walk.length_copy, hlens,
    dist_comm (G := periodicBinaryTree hm a n) (u := spineGate u) (v := u)]

theorem dist_periodicBinaryTree_spineStart_spineEnd (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) :
    (periodicBinaryTree hm a n).dist .spineStart .spineEnd = truncLen hm a n + 1 := by
  rw [dist_periodicBinaryTree_via_spine ha hn hne (by simp)]; simp [spineGate]

theorem dist_periodicBinaryTree_branch_some_same (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (i : Fin (truncLen hm a n)) (x y : Fin (subtreeSize hm a n (i.val + 1))) :
    (periodicBinaryTree hm a n).dist (.branch i (some x)) (.branch i (some y)) =
      (binHeapTree (subtreeSize hm a n (i.val + 1))).dist x y :=
  dist_map_of_isTree (isTree_binHeapTree (one_le_subtreeSize hm a ha hn hne (i.val + 1)))
    (isTree_periodicBinaryTree ha hn hne) (periodicBranchHom i)
    (fun _ _ h ↦ by cases h; rfl) x y

theorem dist_periodicBinaryTree_branch_some_same_le (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) (i : Fin (truncLen hm a n)) (x y : Fin (subtreeSize hm a n (i.val + 1))) :
    (periodicBinaryTree hm a n).dist (.branch i (some x)) (.branch i (some y)) ≤
      2 * (cyclicA hm a (i.val + 1) - 1) := by
  rw [dist_periodicBinaryTree_branch_some_same ha hn hne]
  have hK1 := one_le_subtreeSize hm a ha hn hne (i.val + 1)
  have hK_lt : subtreeSize hm a n (i.val + 1) < 2 ^ cyclicA hm a (i.val + 1) := by
    rw [subtreeSize_def]; split_ifs with hit
    · have := lastTreeSize_le_pow_sub_one hm a n
      have := Nat.one_le_pow (cyclicA hm a (truncLen hm a n)) 2 (by omega); rw [hit]; omega
    · have := Nat.one_le_pow (cyclicA hm a (i.val + 1)) 2 (by omega); omega
  have := one_le_cyclicA hm a ha (i.val + 1)
  have := Nat.log_lt_of_lt_pow (by omega) hK_lt; have := dist_binHeapTree_le hK1 x y; omega

private lemma leaf_dist_gate_of_lt (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (i : Fin (truncLen hm a n)) (hit : i.val + 1 < truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist (.branch i none) (.branch i (some x)) =
      cyclicA hm a (i.val + 1) := by
  rw [dist_periodicBinaryTree_branch_gate ha hn hne]
  have hdeg := (branch_some_mem_treeLeaves_periodicBinaryTree_iff ha hn hne i x).mp hx
  have hsz := subtreeSize_of_lt hm a n hit
  have hx' : (binHeapTree (2 ^ cyclicA hm a (i.val + 1) - 1)).degree (Fin.cast hsz x) ≤ 1 := by
    rw [degree_binHeapTree_eq, show (Fin.cast hsz x).val = x.val from rfl, ← hsz,
      ← degree_binHeapTree_eq]; exact hdeg
  have hdist := dist_binHeapTree_root_of_pow_sub_one (one_le_cyclicA hm a ha (i.val + 1)) hx'
  rw [dist_binHeapTree_root] at hdist ⊢; simp only [Fin.cast] at hdist
  have := one_le_cyclicA hm a ha (i.val + 1); omega

private lemma leaf_dist_gate_of_last (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    (i : Fin (truncLen hm a n)) (hit : i.val + 1 = truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist (.branch i none) (.branch i (some x)) =
      Nat.log 2 (lastTreeSize hm a n) + 1 ∨
    (periodicBinaryTree hm a n).dist (.branch i none) (.branch i (some x)) =
      Nat.log 2 (lastTreeSize hm a n) := by
  rw [dist_periodicBinaryTree_branch_gate ha hn hne]
  have hdeg := (branch_some_mem_treeLeaves_periodicBinaryTree_iff ha hn hne i x).mp hx
  have hdist := dist_binHeapTree_root_of_odd (one_le_subtreeSize hm a ha hn hne (i.val + 1))
    (subtreeSize_mod_two hm a ha hn hne (i.val + 1)) hdeg
  rw [dist_binHeapTree_root] at hdist ⊢
  rw [congrArg (Nat.log 2) (by rw [hit, subtreeSize_last] :
    subtreeSize hm a n (i.val + 1) = lastTreeSize hm a n)] at hdist
  rcases eq_or_lt_of_le (one_le_lastTreeSize hm a ha hn hne) with hL1 | hL2
  · left; rcases hdist with h | h <;> simp [← hL1] at h ⊢ <;> omega
  · have := Nat.log_pos Nat.one_lt_two
      (by have := lastTreeSize_mod_two hm a ha hn hne; omega : 1 < lastTreeSize hm a n)
    rcases hdist with h | h <;> [left; right] <;> omega

/-- Distance from `v_0` to a leaf in `T_j` (`1 ≤ j < t`) is `a'_j + j` (not `j + 1`). -/
theorem dist_periodicBinaryTree_spineStart_branch_leaf (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) {i : Fin (truncLen hm a n)} (hit : i.val + 1 < truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist .spineStart (.branch i (some x)) =
      cyclicA hm a (i.val + 1) + (i.val + 1) := by
  rw [dist_periodicBinaryTree_via_spine ha hn hne (by simp)]
  simp only [PeriodicTreeVert.spineIdx_spineStart, PeriodicTreeVert.spineIdx_branch, spineGate,
    dist_self, zero_add, Nat.sub_zero, leaf_dist_gate_of_lt ha hn hne i hit hx, add_comm]

theorem dist_periodicBinaryTree_spineStart_branch_last_leaf (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) {i : Fin (truncLen hm a n)} (hit : i.val + 1 = truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist .spineStart (.branch i (some x)) =
        truncLen hm a n + (Nat.log 2 (lastTreeSize hm a n) + 1) ∨
      (periodicBinaryTree hm a n).dist .spineStart (.branch i (some x)) =
        truncLen hm a n + Nat.log 2 (lastTreeSize hm a n) := by
  rw [dist_periodicBinaryTree_via_spine ha hn hne (by simp)]
  simp only [PeriodicTreeVert.spineIdx_spineStart, PeriodicTreeVert.spineIdx_branch, spineGate,
    dist_self, zero_add, Nat.sub_zero, hit]
  rcases leaf_dist_gate_of_last ha hn hne i hit hx with h | h <;> [left; right] <;> omega

theorem dist_periodicBinaryTree_branch_leaf_spineEnd (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) {i : Fin (truncLen hm a n)} (hit : i.val + 1 < truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist (.branch i (some x)) .spineEnd =
      cyclicA hm a (i.val + 1) + (truncLen hm a n - i.val) := by
  rw [dist_periodicBinaryTree_via_spine ha hn hne (by simp)]
  simp only [PeriodicTreeVert.spineIdx_branch, PeriodicTreeVert.spineIdx_spineEnd, spineGate,
    dist_self, add_zero]
  rw [SimpleGraph.dist_comm (u := PeriodicTreeVert.branch i (some x))
    (v := PeriodicTreeVert.branch i none), leaf_dist_gate_of_lt ha hn hne i hit hx]; omega

theorem dist_periodicBinaryTree_branch_last_leaf_spineEnd (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) {i : Fin (truncLen hm a n)} (hit : i.val + 1 = truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist (.branch i (some x)) .spineEnd =
        (Nat.log 2 (lastTreeSize hm a n) + 1) + 1 ∨
      (periodicBinaryTree hm a n).dist (.branch i (some x)) .spineEnd =
        Nat.log 2 (lastTreeSize hm a n) + 1 := by
  rw [dist_periodicBinaryTree_via_spine ha hn hne (by simp)]
  simp only [PeriodicTreeVert.spineIdx_branch, PeriodicTreeVert.spineIdx_spineEnd, spineGate,
    dist_self, add_zero]
  rw [SimpleGraph.dist_comm (u := PeriodicTreeVert.branch i (some x))
    (v := PeriodicTreeVert.branch i none)]
  rcases leaf_dist_gate_of_last ha hn hne i hit hx with h | h <;> [left; right] <;> omega

/-- Leaf-to-leaf distance between leaves in distinct non-final subtrees `T_{i+1}, T_{j+1}`. -/
theorem dist_periodicBinaryTree_branch_leaf_branch_leaf (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) {i j : Fin (truncLen hm a n)} (hij : i.val < j.val)
    (hjt : j.val + 1 < truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))} {y : Fin (subtreeSize hm a n (j.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n))
    (hy : PeriodicTreeVert.branch j (some y) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist (.branch i (some x)) (.branch j (some y)) =
      cyclicA hm a (i.val + 1) + (j.val - i.val) + cyclicA hm a (j.val + 1) := by
  rw [dist_periodicBinaryTree_via_spine ha hn hne (by simp; omega)]
  simp only [PeriodicTreeVert.spineIdx_branch, spineGate]
  rw [SimpleGraph.dist_comm (u := PeriodicTreeVert.branch i (some x))
    (v := PeriodicTreeVert.branch i none), leaf_dist_gate_of_lt ha hn hne i (by omega) hx,
    leaf_dist_gate_of_lt ha hn hne j hjt hy]; omega

/-- Leaf-to-leaf distance between a leaf in `T_{i+1}` (`i + 1 < t`) and a leaf in `T_t`. -/
theorem dist_periodicBinaryTree_branch_leaf_branch_last_leaf (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n)
    (hne : Even n) {i j : Fin (truncLen hm a n)} (hij : i.val < j.val)
    (hjt : j.val + 1 = truncLen hm a n)
    {x : Fin (subtreeSize hm a n (i.val + 1))} {y : Fin (subtreeSize hm a n (j.val + 1))}
    (hx : PeriodicTreeVert.branch i (some x) ∈ treeLeaves (periodicBinaryTree hm a n))
    (hy : PeriodicTreeVert.branch j (some y) ∈ treeLeaves (periodicBinaryTree hm a n)) :
    (periodicBinaryTree hm a n).dist (.branch i (some x)) (.branch j (some y)) =
        cyclicA hm a (i.val + 1) + (j.val - i.val) + (Nat.log 2 (lastTreeSize hm a n) + 1) ∨
      (periodicBinaryTree hm a n).dist (.branch i (some x)) (.branch j (some y)) =
        cyclicA hm a (i.val + 1) + (j.val - i.val) + Nat.log 2 (lastTreeSize hm a n) := by
  rw [dist_periodicBinaryTree_via_spine ha hn hne (by simp; omega)]
  simp only [PeriodicTreeVert.spineIdx_branch, spineGate]
  rw [SimpleGraph.dist_comm (u := PeriodicTreeVert.branch i (some x))
    (v := PeriodicTreeVert.branch i none), leaf_dist_gate_of_lt ha hn hne i (by omega) hx]
  rcases leaf_dist_gate_of_last ha hn hne j hjt hy with h | h <;> [left; right] <;> omega

theorem spineIdx_sub_le_dist_periodicBinaryTree (ha : ∀ i, 1 ≤ a i) (hn : 4 ≤ n) (hne : Even n)
    {u v : PeriodicTreeVert hm a n} (huv : u.spineIdx ≤ v.spineIdx) :
    v.spineIdx - u.spineIdx ≤ (periodicBinaryTree hm a n).dist u v := by
  rcases eq_or_lt_of_le huv with heq | hlt; · simp [heq]
  · rw [dist_periodicBinaryTree_via_spine ha hn hne hlt]; omega

/-- Concrete Case-3 erratum check (`a = ![1]`, `n = 6`): distance from `v_0` to leaf in `T_1` is
`cyclicA _ a 1 + 1 = 2 ≠ cyclicA _ a 1 + 1 + 1`. -/
theorem dist_periodicBinaryTree_spineStart_leaf_witness_ne_add_one :
    let a : Fin 1 → ℕ := fun _ ↦ 1
    ∃ (i : Fin (truncLen Nat.one_pos a 6)) (x : Fin (subtreeSize Nat.one_pos a 6 (i.val + 1))),
      i.val + 1 < truncLen Nat.one_pos a 6 ∧
      PeriodicTreeVert.branch i (some x) ∈
        treeLeaves (periodicBinaryTree Nat.one_pos a 6) ∧
      (periodicBinaryTree Nat.one_pos a 6).dist .spineStart
          (.branch i (some x)) = cyclicA Nat.one_pos a 1 + 1 ∧
      (periodicBinaryTree Nat.one_pos a 6).dist .spineStart
          (.branch i (some x)) ≠ cyclicA Nat.one_pos a 1 + 1 + 1 := by
  intro a
  have ha : ∀ i, 1 ≤ a i := fun _ ↦ le_rfl
  have ht : 1 < truncLen Nat.one_pos a 6 := by
    by_contra hle; have hs := le_periodicPrefixSum_truncLen Nat.one_pos a 6
    rw [le_antisymm (by omega) (one_le_truncLen _ _ _), periodicPrefixSum_succ,
      periodicPrefixSum_zero] at hs
    simp [cyclicA, a] at hs
  let i : Fin (truncLen Nat.one_pos a 6) := ⟨0, lt_trans Nat.zero_lt_one ht⟩
  let x : Fin (subtreeSize Nat.one_pos a 6 (i.val + 1)) :=
    ⟨0, one_le_subtreeSize Nat.one_pos a ha (by decide : 4 ≤ 6) (by decide) (i.val + 1)⟩
  have hx : PeriodicTreeVert.branch i (some x) ∈
      treeLeaves (periodicBinaryTree Nat.one_pos a 6) := by
    rw [branch_some_mem_treeLeaves_periodicBinaryTree_iff ha (by decide) (by decide),
      degree_binHeapTree_eq, show x.val = 0 from rfl, subtreeSize_of_lt Nat.one_pos a 6 ht]
    simp [cyclicA, a]
  have hd := dist_periodicBinaryTree_spineStart_branch_leaf ha (by decide) (by decide) ht hx
  change _ = cyclicA Nat.one_pos a 1 + 1 at hd
  exact ⟨i, x, ht, hx, hd, by omega⟩
end PeriodicDistances

end Papers.arxiv_2504_11656
