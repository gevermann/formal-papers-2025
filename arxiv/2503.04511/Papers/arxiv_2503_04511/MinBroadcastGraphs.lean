module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes A.
   Harutyunyan, "Source-Oblivious Broadcast", arXiv:2503.04511,
   https://arxiv.org/abs/2503.04511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2503_04511.BinomialTrees
public import Papers.arxiv_2503_04511.BroadcastGraphs
public import Papers.arxiv_2503_04511.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Source-Oblivious Broadcast: Section 4 Minimum Broadcast Graphs (Theorem 2)

This module formalizes Section 4 (`Minimum Broadcast Graphs`) of Pierre Fraigniaud and
Hovhannes A. Harutyunyan, *Source-Oblivious Broadcast* (`arXiv:2503.04511`).

## Main definitions

* `Papers.arxiv_2503_04511.MbgVert`, `mbgGraph`, `mbgScheme`: the Section 4 graph on
  `n = 2^m - 2^k - r` vertices (`0 ≤ k ≤ m - 2`, `0 ≤ r < 2^k`) built from binomial
  trees `T_{m-1}, ..., T_k` with all vertices connected to the `m - k` roots, together
  with its fully-adaptive universal list scheme.
* `Papers.arxiv_2503_04511.isBinomDescendant`: descendant relation inside a binomial
  tree component of `mbgGraph`.

## Main results

* `card_edgeFinset_mbgGraph_le`: `|E(G)| ≤ (m - k + 1) n - 2 (m - k)`.
* `binomialSubtree_informed` (Fact 1): any root of a binomial
  subtree of dimension `d` informed by round `m - d` (once roots `v_{m-1}, ..., v_{max(k,d)}`
  are informed) informs its entire binomial subtree by round `m`.
* `faBroadcastTime_mbgGraph`: `b_fa(G) = m = ⌈log₂ n⌉`.
* `exists_sparse_faBroadcastGraph` / `exists_faBroadcastGraph_edge_bound`
  (Theorem 2): for every `n ≥ 1`, there exists an `n`-node broadcast
  graph in the fully-adaptive source-oblivious model with at most `3 · n · L(n)` edges
  (hence `O(n · L(n))` edges).
* `exists_linear_faBroadcastGraph_of_range` (Remark in §1.3): for `k ≥ 1` and
  `2^k < n ≤ 2^k + 2^(k - 1)`, there exists an `n`-node broadcast graph with at most
  `3 · n` edges.
-/

public section

namespace Papers.arxiv_2503_04511

section MinBroadcastConstruction

/-- Vertex set of the Section 4 sparse broadcast graph on `n = 2^m - 2^k - r` vertices
(`0 ≤ k ≤ m - 2`, `0 ≤ r < 2^k`): disjoint union of binomial trees `T_{m-1}, ..., T_{k+1}`
(untruncated) and `T_k` (with `r` furthest leaves deleted). -/
abbrev MbgVert (m k r : ℕ) : Type :=
  { p : (q : Fin (m - k)) × (Fin (m - 1 - q.val) → Bool) //
    inTrunc (m - 1 - p.1.val) (if p.1.val = m - k - 1 then r else 0) p.2 }

theorem card_mbgVert {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) :
    Fintype.card (MbgVert m k r) = 2 ^ m - 2 ^ k - r := by
  have heq : MbgVert m k r ≃
      (q : Fin (m - k)) ×
        { x : Fin (m - 1 - q.val) → Bool //
          inTrunc (m - 1 - q.val) (if q.val = m - k - 1 then r else 0) x } :=
    { toFun := fun ⟨⟨q, x⟩, hx⟩ ↦ ⟨q, ⟨x, hx⟩⟩
      invFun := fun ⟨q, ⟨x, hx⟩⟩ ↦ ⟨⟨q, x⟩, hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  have hterm :
      ∑ q : Fin (m - k),
          Fintype.card { x : Fin (m - 1 - q.val) → Bool //
            inTrunc (m - 1 - q.val) (if q.val = m - k - 1 then r else 0) x } =
        ∑ q : Fin (m - k),
          (2 ^ (m - 1 - q.val) - if q.val = m - k - 1 then r else 0) :=
    Finset.sum_congr rfl fun q _ ↦ card_inTrunc _ _
  rw [hterm]
  have hsum_pow : ∀ t : ℕ, ∑ i : Fin t, 2 ^ (k + i.val) = 2 ^ (k + t) - 2 ^ k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : 2 ^ k ≤ 2 ^ (k + t) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (k + (t + 1)) = 2 ^ (k + t) + 2 ^ (k + t) := by
        rw [show k + (t + 1) = (k + t) + 1 by omega, pow_succ]
        omega
      omega
  have hsplit :
      ∑ q : Fin (m - k), (2 ^ (m - 1 - q.val) - if q.val = m - k - 1 then r else 0) =
        (∑ q : Fin (m - k), 2 ^ (m - 1 - q.val)) - r := by
    have hlast : (⟨m - k - 1, by omega⟩ : Fin (m - k)) ∈ (Finset.univ : Finset (Fin (m - k))) :=
      Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hlast, ← Finset.add_sum_erase _ (fun q : Fin (m - k) ↦
      2 ^ (m - 1 - q.val)) hlast]
    have hrest :
        ∑ q ∈ Finset.univ.erase (⟨m - k - 1, by omega⟩ : Fin (m - k)),
            (2 ^ (m - 1 - q.val) - if q.val = m - k - 1 then r else 0) =
          ∑ q ∈ Finset.univ.erase (⟨m - k - 1, by omega⟩ : Fin (m - k)),
            2 ^ (m - 1 - q.val) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : q.val ≠ m - k - 1 := fun h ↦
        (Finset.mem_erase.mp hq).1 (Fin.ext h)
      simp [hne]
    rw [hrest]
    simp only [↓reduceIte]
    have hdim_last : m - 1 - (m - k - 1) = k := by omega
    rw [hdim_last]
    omega
  rw [hsplit]
  have hrev :
      ∑ q : Fin (m - k), 2 ^ (m - 1 - q.val) = ∑ i : Fin (m - k), 2 ^ (k + i.val) := by
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun q ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1; omega
  rw [hrev, hsum_pow (m - k), show k + (m - k) = m by omega]

/-- The root vertex `v_{m - 1 - q}` of tree `T_{m - 1 - q}` in `MbgVert m k r`. -/
def mbgRoot {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) (q : Fin (m - k)) : MbgVert m k r :=
  ⟨⟨q, binomRoot (m - 1 - q.val)⟩, by
    by_cases hq : q.val = m - k - 1
    · simp only [hq, ↓reduceIte]
      have hdim : m - 1 - q.val = k := by omega
      exact inTrunc_root (by rw [hdim]; exact hr)
    · simp only [hq, ↓reduceIte]
      exact inTrunc_zero _ _⟩

/-- Subtree dimension of a vertex `u = (q, x)` in `MbgVert m k r`. -/
def mbgDim {m k r : ℕ} (u : MbgVert m k r) : ℕ :=
  binomDim u.val.2

/-- Whether `u` is one of the `m - k` tree roots `v_{m-1}, ..., v_k`. -/
def isMbgRoot {m k r : ℕ} (u : MbgVert m k r) : Prop :=
  u.val.2 = binomRoot (m - 1 - u.val.1.val)

instance {m k r : ℕ} : DecidablePred (@isMbgRoot m k r) := fun u ↦
  inferInstanceAs (Decidable (u.val.2 = binomRoot (m - 1 - u.val.1.val)))

theorem isMbgRoot_iff_eq_mbgRoot {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k)
    (u : MbgVert m k r) :
    isMbgRoot u ↔ u = mbgRoot hk hr u.val.1 := by
  constructor
  · intro h
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq h)
  · intro h
    rcases u with ⟨⟨q, x⟩, hx⟩
    have heq : (⟨q, x⟩ : (q : Fin (m - k)) × (Fin (m - 1 - q.val) → Bool)) =
        ⟨q, binomRoot (m - 1 - q.val)⟩ := congrArg Subtype.val h
    exact eq_of_heq (Sigma.mk.inj heq).2

theorem mbgDim_lt_m {m k r : ℕ} (hk : k + 2 ≤ m) (u : MbgVert m k r) :
    mbgDim u < m := by
  unfold mbgDim
  have := binomDim_le u.val.2
  omega

theorem mbgDim_root {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) (q : Fin (m - k)) :
    mbgDim (mbgRoot hk hr q) = m - 1 - q.val :=
  binomDim_root _

theorem mbgRoot_injective {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) :
    Function.Injective (mbgRoot hk hr) := by
  intro q₁ q₂ h
  exact congrArg (fun u : MbgVert m k r ↦ u.val.1) h

/-- Parent of a non-root vertex `u` in its binomial tree (still in `MbgVert m k r` by
upward-closedness of `inTrunc`). -/
def mbgParent {m k r : ℕ} (u : MbgVert m k r) (hu : ¬ isMbgRoot u) : MbgVert m k r :=
  ⟨⟨u.val.1, binomParent u.val.2 hu⟩, inTrunc_parent hu u.property⟩

theorem mbgDim_lt_mbgDim_parent {m k r : ℕ} {u : MbgVert m k r} (hu : ¬ isMbgRoot u) :
    mbgDim u < mbgDim (mbgParent u hu) :=
  binomDim_lt_binomDim_parent hu

/-- Parent-child adjacency inside the forest `T_{m-1} ∪ ... ∪ T_k`. -/
def isMbgTreeParent {m k r : ℕ} (w u : MbgVert m k r) : Prop :=
  ∃ hu : ¬ isMbgRoot u, mbgParent u hu = w

/-- The Section 4 graph `G` on `MbgVert m k r`: union of the `m - k` binomial trees
`T_{m-1}, ..., T_k` plus edges connecting every vertex to all `m - k` roots. -/
def mbgGraph (m k r : ℕ) : SimpleGraph (MbgVert m k r) where
  Adj u v :=
    u ≠ v ∧ (isMbgTreeParent u v ∨ isMbgTreeParent v u ∨ isMbgRoot u ∨ isMbgRoot v)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Edge-count upper bound matching Eq. on line 293 of `main.tex`:
`|E(G)| ≤ (m - k + 1) * n - 2 * (m - k)`. -/
theorem card_edgeFinset_mbgGraph_le {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k)
    [DecidableRel (mbgGraph m k r).Adj] :
    (mbgGraph m k r).edgeFinset.card ≤
      (m - k + 1) * (2 ^ m - 2 ^ k - r) - 2 * (m - k) := by
  classical
  set n := 2 ^ m - 2 ^ k - r
  have hcardV : Fintype.card (MbgVert m k r) = n := card_mbgVert hk hr
  let parOrSelf : MbgVert m k r → MbgVert m k r := fun u ↦
    if hu : isMbgRoot u then u else mbgParent u hu
  let treeEdges : Finset (Sym2 (MbgVert m k r)) :=
    (Finset.univ.filter (fun u : MbgVert m k r ↦ ¬ isMbgRoot u)).image
      (fun u ↦ s(u, parOrSelf u))
  let rootEdges : Finset (Sym2 (MbgVert m k r)) :=
    (Finset.univ : Finset (Fin (m - k))).biUnion fun q ↦
      (Finset.univ.erase (mbgRoot hk hr q)).image (fun u ↦ s(mbgRoot hk hr q, u))
  have hsub : (mbgGraph m k r).edgeFinset ⊆ treeEdges ∪ rootEdges := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hne, hp1 | hp2 | hr1 | hr2⟩
      · rcases hp1 with ⟨hv, rfl⟩
        rw [Finset.mem_union]
        left
        rw [Finset.mem_image]
        refine ⟨v, by simp [hv], ?_⟩
        simp only [parOrSelf, hv, ↓reduceDIte]
        exact Sym2.eq_swap
      · rcases hp2 with ⟨hu, rfl⟩
        rw [Finset.mem_union]
        left
        rw [Finset.mem_image]
        refine ⟨u, by simp [hu], ?_⟩
        simp only [parOrSelf, hu, ↓reduceDIte]
      · rw [Finset.mem_union]
        right
        rw [Finset.mem_biUnion]
        refine ⟨u.val.1, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
        have hu_eq : u = mbgRoot hk hr u.val.1 := (isMbgRoot_iff_eq_mbgRoot hk hr u).mp hr1
        refine ⟨v, Finset.mem_erase.mpr ⟨hu_eq ▸ hne.symm, Finset.mem_univ _⟩, ?_⟩
        conv_rhs => rw [hu_eq]
      · rw [Finset.mem_union]
        right
        rw [Finset.mem_biUnion]
        refine ⟨v.val.1, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
        have hv_eq : v = mbgRoot hk hr v.val.1 := (isMbgRoot_iff_eq_mbgRoot hk hr v).mp hr2
        refine ⟨u, Finset.mem_erase.mpr ⟨hv_eq ▸ hne, Finset.mem_univ _⟩, ?_⟩
        rw [Sym2.eq_swap]
        conv_rhs => rw [hv_eq]
  have hroots_card : (Finset.univ.filter (fun u : MbgVert m k r ↦ isMbgRoot u)).card = m - k := by
    have heq :
        Finset.univ.filter (fun u : MbgVert m k r ↦ isMbgRoot u) =
          Finset.univ.image (mbgRoot hk hr) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨u.val.1, ((isMbgRoot_iff_eq_mbgRoot hk hr u).mp hu).symm⟩
      · rintro ⟨q, rfl⟩
        rfl
    rw [heq, Finset.card_image_of_injective _ (mbgRoot_injective hk hr), Finset.card_univ,
      Fintype.card_fin]
  have hnonroots_card :
      (Finset.univ.filter (fun u : MbgVert m k r ↦ ¬ isMbgRoot u)).card = n - (m - k) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun u : MbgVert m k r ↦ isMbgRoot u))
        (Finset.univ.filter (fun u : MbgVert m k r ↦ ¬ isMbgRoot u)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion :
        Finset.univ.filter (fun u : MbgVert m k r ↦ isMbgRoot u) ∪
          Finset.univ.filter (fun u : MbgVert m k r ↦ ¬ isMbgRoot u) = Finset.univ := by
      ext u; simp [em]
    have hsum : (Finset.univ.filter (fun u : MbgVert m k r ↦ isMbgRoot u)).card +
        (Finset.univ.filter (fun u : MbgVert m k r ↦ ¬ isMbgRoot u)).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcardV]
    rw [hroots_card] at hsum
    omega
  have hmk_le_n : m - k ≤ n := by
    have hle : (Finset.univ.filter (fun u : MbgVert m k r ↦ isMbgRoot u)).card ≤
        (Finset.univ : Finset (MbgVert m k r)).card := Finset.card_filter_le _ _
    rw [hroots_card, Finset.card_univ, hcardV] at hle
    exact hle
  have htree_le : treeEdges.card ≤ n - (m - k) := by
    calc treeEdges.card
        ≤ (Finset.univ.filter (fun u : MbgVert m k r ↦ ¬ isMbgRoot u)).card :=
          Finset.card_image_le
      _ = n - (m - k) := hnonroots_card
  have hroot_le : rootEdges.card ≤ (m - k) * (n - 1) := by
    calc rootEdges.card
        ≤ ∑ q : Fin (m - k), ((Finset.univ.erase (mbgRoot hk hr q)).image
            (fun u ↦ s(mbgRoot hk hr q, u))).card := Finset.card_biUnion_le
      _ ≤ ∑ q : Fin (m - k), (Finset.univ.erase (mbgRoot hk hr q)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ _q : Fin (m - k), (n - 1) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV]
      _ = (m - k) * (n - 1) := by simp
  have htotal : (mbgGraph m k r).edgeFinset.card ≤ (n - (m - k)) + (m - k) * (n - 1) := by
    calc (mbgGraph m k r).edgeFinset.card
        ≤ (treeEdges ∪ rootEdges).card := Finset.card_le_card hsub
      _ ≤ treeEdges.card + rootEdges.card := Finset.card_union_le _ _
      _ ≤ (n - (m - k)) + (m - k) * (n - 1) := Nat.add_le_add htree_le hroot_le
  have halg : (n - (m - k)) + (m - k) * (n - 1) = (m - k + 1) * n - 2 * (m - k) := by
    have hn1 : 1 ≤ n := by omega
    have hmul : (m - k) * (n - 1) = (m - k) * n - (m - k) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hmk_le_mul : m - k ≤ (m - k) * n := Nat.le_mul_of_pos_right _ (by omega)
    rw [hmul, Nat.add_mul, one_mul]
    omega
  exact htotal.trans halg.le

/-- Root prefix of `ℓ_u` in Section 4 (Eqs. (2)–(3)): `v_{m-1}, ..., v_{max(k, mbgDim u)}`,
excluding `u` itself if `u` is a root. -/
def mbgRootList {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) (u : MbgVert m k r) :
    List (MbgVert m k r) :=
  if isMbgRoot u then
    ((List.finRange (m - k)).take u.val.1.val).map (mbgRoot hk hr)
  else
    ((List.finRange (m - k)).take (m - mbgDim u)).map (mbgRoot hk hr)

/-- Optional child of `u` at bit `t` in `MbgVert m k r`. -/
def mbgChildOpt {m k r : ℕ} (u : MbgVert m k r) (t : ℕ) : Option (MbgVert m k r) :=
  if ht : t < mbgDim u then
    let c := binomChild u.val.2 ht
    if hc : inTrunc (m - 1 - u.val.1.val) (if u.val.1.val = m - k - 1 then r else 0) c then
      some ⟨⟨u.val.1, c⟩, hc⟩
    else none
  else none

/-- Child suffix of `ℓ_u` in Section 4: `c_{d-1}(u), ..., c_0(u)` filtered to vertices present
in `MbgVert m k r`. -/
def mbgChildList {m k r : ℕ} (u : MbgVert m k r) : List (MbgVert m k r) :=
  ((List.range (mbgDim u)).reverse).filterMap (mbgChildOpt u)

private theorem mbgChildOpt_spec {m k r : ℕ} {u z : MbgVert m k r} {t : ℕ}
    (h : mbgChildOpt u t = some z) :
    mbgDim z = t ∧ ¬ isMbgRoot z ∧ isMbgTreeParent u z := by
  unfold mbgChildOpt at h
  by_cases ht : t < mbgDim u
  · simp only [ht, ↓reduceDIte] at h
    by_cases hc : inTrunc (m - 1 - u.val.1.val)
        (if u.val.1.val = m - k - 1 then r else 0) (binomChild u.val.2 ht)
    · simp only [hc, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have hne : ¬ isMbgRoot (⟨⟨u.val.1, binomChild u.val.2 ht⟩, hc⟩ : MbgVert m k r) :=
        binomChild_ne_root u.val.2 ht
      refine ⟨binomDim_child u.val.2 ht, hne, hne, ?_⟩
      apply Subtype.ext
      exact Sigma.ext rfl (heq_of_eq (binomParent_child u.val.2 ht))
    · simp only [hc, ↓reduceDIte] at h; cases h
  · simp only [ht, ↓reduceDIte] at h; cases h

private theorem mbgChildOpt_parent_eq {m k r : ℕ} {z : MbgVert m k r} (hz_nr : ¬ isMbgRoot z) :
    mbgChildOpt (mbgParent z hz_nr) (mbgDim z) = some z := by
  rcases z with ⟨⟨q, x⟩, hp⟩
  have hnr : x ≠ binomRoot (m - 1 - q.val) := hz_nr
  have ht : binomDim x < binomDim (binomParent x hnr) := binomDim_lt_binomDim_parent hnr
  have hceq : binomChild (binomParent x hnr) ht = x := binomChild_parent hnr
  have htr : inTrunc (m - 1 - q.val) (if q.val = m - k - 1 then r else 0)
      (binomChild (binomParent x hnr) ht) := by
    rw [hceq]
    exact hp
  unfold mbgChildOpt mbgParent mbgDim
  dsimp only
  simp only [ht, ↓reduceDIte, htr, Option.some.injEq]
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq hceq)

private theorem mbgChildList_nodup {m k r : ℕ} (u : MbgVert m k r) :
    (mbgChildList u).Nodup := by
  unfold mbgChildList
  have hnd : ((List.range (mbgDim u)).reverse).Nodup :=
    List.nodup_reverse.mpr List.nodup_range
  generalize ((List.range (mbgDim u)).reverse) = l at hnd ⊢
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
    rw [List.filterMap_cons]
    cases hopt : mbgChildOpt u a with
    | none => exact ih ht
    | some z =>
      rw [List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih ht⟩
      rcases List.mem_filterMap.mp hmem with ⟨b, hb_mem, hb_opt⟩
      have h1 := (mbgChildOpt_spec hopt).1
      have h2 := (mbgChildOpt_spec hb_opt).1
      have hab : a = b := h1.symm.trans h2
      exact ha (hab ▸ hb_mem)

/-- The universal list scheme `L` of Section 4. -/
def mbgScheme {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) :
    UniversalListScheme (mbgGraph m k r) where
  list u := mbgRootList hk hr u ++ mbgChildList u
  adj_of_mem u v hv := by
    rw [List.mem_append] at hv
    rcases hv with hroot | hchild
    · unfold mbgRootList at hroot
      by_cases hu : isMbgRoot u
      · simp only [hu, ↓reduceIte, List.mem_map] at hroot
        rcases hroot with ⟨q, hq_mem, rfl⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq_mem
        have hlt : q.val < u.val.1.val := by
          rw [List.length_take, List.length_finRange] at hidx
          rw [List.getElem_take, List.getElem_finRange] at hget
          have := congrArg Fin.val hget
          dsimp at this; omega
        refine ⟨fun heq ↦ ?_, Or.inr (Or.inr (Or.inl hu))⟩
        have := congrArg (fun z : MbgVert m k r ↦ z.val.1.val) heq
        dsimp [mbgRoot] at this
        omega
      · simp only [hu, ↓reduceIte, List.mem_map] at hroot
        rcases hroot with ⟨q, _, rfl⟩
        refine ⟨fun heq ↦ hu (heq ▸ rfl), Or.inr (Or.inr (Or.inr rfl))⟩
    · rcases List.mem_filterMap.mp hchild with ⟨t, _, ht⟩
      obtain ⟨_, _, hpar⟩ := mbgChildOpt_spec ht
      refine ⟨fun heq ↦ ?_, Or.inl hpar⟩
      rcases hpar with ⟨hv', hp⟩
      have hlt := mbgDim_lt_mbgDim_parent hv'
      rw [hp, heq] at hlt
      exact lt_irrefl _ hlt
  nodup u := by
    rw [List.nodup_append]
    refine ⟨?_, mbgChildList_nodup u, fun x hx y hy hxy ↦ ?_⟩
    · unfold mbgRootList
      split_ifs
      · exact ((List.nodup_finRange _).sublist (List.take_sublist _ _)).map
          (mbgRoot_injective hk hr)
      · exact ((List.nodup_finRange _).sublist (List.take_sublist _ _)).map
          (mbgRoot_injective hk hr)
    · subst hxy
      have hroot_x : isMbgRoot x := by
        unfold mbgRootList at hx
        split_ifs at hx <;>
          · rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; rfl
      rcases List.mem_filterMap.mp hy with ⟨t, _, ht⟩
      exact (mbgChildOpt_spec ht).2.1 hroot_x

private theorem mbgRootList_split {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k)
    (u : MbgVert m k r) (q : Fin (m - k))
    (hq : if isMbgRoot u then q.val < u.val.1.val else q.val < m - mbgDim u) :
    ∃ rest,
      mbgRootList hk hr u =
        ((List.finRange (m - k)).take q.val).map (mbgRoot hk hr) ++ mbgRoot hk hr q :: rest := by
  have htake_split : ∀ N : ℕ, q.val < N →
      (List.finRange (m - k)).take N =
        (List.finRange (m - k)).take q.val ++
          q :: ((List.finRange (m - k)).take N).drop (q.val + 1) := by
    intro N hqN
    have h1 := (List.take_append_drop q.val ((List.finRange (m - k)).take N)).symm
    have hlt : q.val < ((List.finRange (m - k)).take N).length := by
      rw [List.length_take, List.length_finRange]; omega
    have h2 := List.drop_eq_getElem_cons hlt
    rw [h2, List.take_take, Nat.min_eq_left (by omega)] at h1
    have hget : ((List.finRange (m - k)).take N)[q.val] = q := by
      rw [List.getElem_take, List.getElem_finRange]
      exact Fin.ext rfl
    rw [hget] at h1
    exact h1
  unfold mbgRootList
  by_cases hu : isMbgRoot u
  · simp only [hu, ↓reduceIte] at hq ⊢
    rw [htake_split u.val.1.val hq, List.map_append, List.map_cons]
    exact ⟨_, rfl⟩
  · simp only [hu, ↓reduceIte] at hq ⊢
    rw [htake_split (m - mbgDim u) hq, List.map_append, List.map_cons]
    exact ⟨_, rfl⟩

private theorem mbgChildList_split {m k r : ℕ} {w z : MbgVert m k r}
    (hpar : isMbgTreeParent w z) :
    ∃ mid rest,
      mbgChildList w = mid ++ z :: rest ∧
      mid.length ≤ mbgDim w - 1 - mbgDim z ∧
      ∀ u : MbgVert m k r, isMbgTreeParent w u → mbgDim z < mbgDim u → u ∈ mid := by
  rcases hpar with ⟨hz_nr, rfl⟩
  set w := mbgParent z hz_nr
  set d := mbgDim w
  set t₀ := mbgDim z
  have ht0_lt : t₀ < d := mbgDim_lt_mbgDim_parent hz_nr
  have hrev_split :
      (List.range d).reverse =
        ((List.range d).reverse).take (d - 1 - t₀) ++
          t₀ :: ((List.range d).reverse).drop (d - t₀) := by
    have h1 := (List.take_append_drop (d - 1 - t₀) (List.range d).reverse).symm
    have hidx : d - 1 - t₀ < (List.range d).reverse.length := by
      rw [List.length_reverse, List.length_range]; omega
    have h2 := List.drop_eq_getElem_cons hidx
    have hget : (List.range d).reverse[d - 1 - t₀] = t₀ := by
      rw [List.getElem_reverse, List.getElem_range]
      simp only [List.length_range]
      omega
    rw [h2, hget, show d - 1 - t₀ + 1 = d - t₀ by omega] at h1
    exact h1
  have hopt_z : mbgChildOpt w t₀ = some z := mbgChildOpt_parent_eq hz_nr
  refine ⟨(((List.range d).reverse).take (d - 1 - t₀)).filterMap (mbgChildOpt w),
    (((List.range d).reverse).drop (d - t₀)).filterMap (mbgChildOpt w), ?_, ?_, ?_⟩
  · unfold mbgChildList
    conv_lhs => rw [show mbgDim w = d from rfl, hrev_split]
    rw [List.filterMap_append, List.filterMap_cons, hopt_z]
  · calc ((((List.range d).reverse).take (d - 1 - t₀)).filterMap (mbgChildOpt w)).length
        ≤ (((List.range d).reverse).take (d - 1 - t₀)).length := List.length_filterMap_le _ _
      _ ≤ d - 1 - t₀ := by rw [List.length_take, List.length_reverse, List.length_range]; omega
  · intro u hpar_u hdim_lt
    rcases hpar_u with ⟨hu_nr, hwu⟩
    have hu_lt : mbgDim u < d := by
      dsimp only [d]; rw [← hwu]; exact mbgDim_lt_mbgDim_parent hu_nr
    have hopt_u : mbgChildOpt w (mbgDim u) = some u := by
      rw [← hwu]; exact mbgChildOpt_parent_eq hu_nr
    rw [List.mem_filterMap]
    refine ⟨mbgDim u, ?_, hopt_u⟩
    have hidx : d - 1 - mbgDim u < (((List.range d).reverse).take (d - 1 - t₀)).length := by
      rw [List.length_take, List.length_reverse, List.length_range]; omega
    have hget : (((List.range d).reverse).take (d - 1 - t₀))[d - 1 - mbgDim u] = mbgDim u := by
      rw [List.getElem_take, List.getElem_reverse, List.getElem_range]
      simp only [List.length_range]; omega
    exact hget ▸ List.getElem_mem hidx

/-- Descendant relation in the same binomial tree: `z` belongs to the binomial subtree rooted at
`w` iff `z` is in the same tree, `mbgDim z ≤ mbgDim w`, and `z` agrees with `w` on all bits
`≥ mbgDim w`. -/
def isBinomDescendant {m k r : ℕ} (w z : MbgVert m k r) : Prop :=
  ∃ hq : z.val.1 = w.val.1,
    mbgDim z ≤ mbgDim w ∧
    ∀ j : Fin (m - 1 - w.val.1.val), mbgDim w ≤ j.val →
      z.val.2 (j.cast (by rw [hq])) = w.val.2 j

theorem isBinomDescendant_refl {m k r : ℕ} (w : MbgVert m k r) :
    isBinomDescendant w w :=
  ⟨rfl, le_rfl, fun _ _ ↦ rfl⟩

private theorem mbgVert_eq_of_descendant_dim_eq {m k r : ℕ} {w z : MbgVert m k r}
    (hdesc : isBinomDescendant w z) (hdim : mbgDim z = mbgDim w) : z = w := by
  rcases w with ⟨⟨qw, xw⟩, hpw⟩
  rcases z with ⟨⟨qz, xz⟩, hpz⟩
  rcases hdesc with ⟨hq, _, hagree⟩
  dsimp at hq
  subst hq
  apply Subtype.ext
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  by_cases hj : binomDim xw ≤ j.val
  · exact hagree j hj
  · have hj1 : j.val < binomDim xw := by omega
    have hj2 : j.val < binomDim xz := by
      change binomDim xz = binomDim xw at hdim; omega
    dsimp only
    rw [binom_bit_eq_false_of_lt_dim hj1, binom_bit_eq_false_of_lt_dim hj2]

theorem isBinomDescendant_parent {m k r : ℕ} {w z : MbgVert m k r}
    (hdesc : isBinomDescendant w z) (hne : z ≠ w) :
    ∃ hz_nr : ¬ isMbgRoot z, isBinomDescendant w (mbgParent z hz_nr) := by
  have hlt : mbgDim z < mbgDim w :=
    lt_of_le_of_ne hdesc.2.1 fun heq ↦ hne (mbgVert_eq_of_descendant_dim_eq hdesc heq)
  rcases w with ⟨⟨qw, xw⟩, hpw⟩
  rcases z with ⟨⟨qz, xz⟩, hpz⟩
  rcases hdesc with ⟨hq, hdim_le, hagree⟩
  dsimp at hq
  subst hq
  have hz_nr : ¬ isMbgRoot (⟨⟨qz, xz⟩, hpz⟩ : MbgVert m k r) := by
    intro hroot
    have h1 : binomDim xz = m - 1 - qz.val := binomDim_eq_self_iff.mpr hroot
    have h2 : binomDim xw ≤ m - 1 - qz.val := binomDim_le xw
    change binomDim xz < binomDim xw at hlt
    omega
  have hxz_nr : xz ≠ binomRoot (m - 1 - qz.val) := hz_nr
  refine ⟨hz_nr, rfl, ?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    have hw_lt : binomDim xw < m - 1 - qz.val :=
      lt_of_lt_of_le hgt (binomDim_le (binomParent xz hxz_nr))
    have hw_nr : xw ≠ binomRoot (m - 1 - qz.val) :=
      mt binomDim_eq_self_iff.mpr (ne_of_lt hw_lt)
    let j : Fin (m - 1 - qz.val) := ⟨binomDim xw, hw_lt⟩
    have hj_w : xw j = true := binom_bit_dim_eq_true hw_nr
    have hj_z : xz j = true := (hagree j le_rfl).trans hj_w
    have hj_par : binomParent xz hxz_nr j = false :=
      binom_bit_eq_false_of_lt_dim (by dsimp [j]; exact hgt)
    have hj_ne : j ≠ ⟨binomDim xz, binomDim_lt_of_ne hxz_nr⟩ := by
      intro heq
      have := congrArg Fin.val heq
      change binomDim xz < binomDim xw at hlt
      dsimp [j] at this
      omega
    rw [binomParent_apply_of_ne hxz_nr hj_ne, hj_z] at hj_par
    cases hj_par
  · intro j hj
    have hj_ne : j ≠ ⟨binomDim xz, binomDim_lt_of_ne hxz_nr⟩ := by
      intro heq
      have := congrArg Fin.val heq
      change binomDim xz < binomDim xw at hlt
      change binomDim xw ≤ j.val at hj
      dsimp at this
      omega
    change binomParent xz hxz_nr j = xw j
    rw [binomParent_apply_of_ne hxz_nr hj_ne]
    exact hagree j hj

/-- **Fact 1:** In the Section 4 graph `mbgGraph m k r`, if all roots
`v_{m-1}, ..., v_k` are informed by rounds `1, ..., m - k` respectively and a vertex `w`
(root of a binomial subtree of dimension `d = mbgDim w`) is informed by round `m - d`, then
every vertex `z` in `w`'s binomial subtree is informed by round `m - mbgDim z ≤ m`. -/
theorem binomialSubtree_informed {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k)
    (s w : MbgVert m k r)
    (hroots : ∀ q : Fin (m - k), mbgRoot hk hr q ∈ (mbgScheme hk hr).informed s (q.val + 1))
    (hw : w ∈ (mbgScheme hk hr).informed s (m - mbgDim w)) :
    ∀ z : MbgVert m k r, isBinomDescendant w z →
      z ∈ (mbgScheme hk hr).informed s (m - mbgDim z) := by
  set L := mbgScheme hk hr
  have hstrong : ∀ t : ℕ, ∀ z : MbgVert m k r,
      m - mbgDim z = t → isBinomDescendant w z → z ∈ L.informed s t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro z htz hdesc
      by_cases hzw : z = w
      · subst hzw; exact htz ▸ hw
      · obtain ⟨hz_nr, hpar_desc⟩ := isBinomDescendant_parent hdesc hzw
        set p := mbgParent z hz_nr
        have hdim_lt : mbgDim z < mbgDim p := mbgDim_lt_mbgDim_parent hz_nr
        have hp_lt_m : mbgDim p < m := mbgDim_lt_m hk p
        have htp_lt : m - mbgDim p < t := by omega
        have hp_inf : p ∈ L.informed s (m - mbgDim p) := ih (m - mbgDim p) htp_lt p rfl hpar_desc
        have hroots_p : ∀ v ∈ mbgRootList hk hr p, v ∈ L.informed s (m - mbgDim p) := by
          intro v hv
          unfold mbgRootList at hv
          by_cases hpr : isMbgRoot p
          · simp only [hpr, ↓reduceIte, List.mem_map] at hv
            rcases hv with ⟨q, hq_mem, rfl⟩
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq_mem
            have hq_lt : q.val < p.val.1.val := by
              rw [List.length_take, List.length_finRange] at hidx
              rw [List.getElem_take, List.getElem_finRange] at hget
              have := congrArg Fin.val hget
              dsimp at this; omega
            have hp_dim : mbgDim p = m - 1 - p.val.1.val := binomDim_eq_self_iff.mpr hpr
            exact L.informed_mono s (by omega) (hroots q)
          · simp only [hpr, ↓reduceIte, List.mem_map] at hv
            rcases hv with ⟨q, hq_mem, rfl⟩
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq_mem
            have hq_lt : q.val < m - mbgDim p := by
              rw [List.length_take, List.length_finRange] at hidx
              rw [List.getElem_take, List.getElem_finRange] at hget
              have := congrArg Fin.val hget
              dsimp at this; omega
            exact L.informed_mono s (by omega) (hroots q)
        obtain ⟨mid, rest, hchild_split, hmid_len, _⟩ :=
          mbgChildList_split (w := p) (z := z) ⟨hz_nr, rfl⟩
        have hlist_p : L.list p = mbgRootList hk hr p ++ mid ++ z :: rest := by
          change mbgRootList hk hr p ++ mbgChildList p = _
          rw [hchild_split, List.append_assoc]
        have hz_inf := L.informed_of_prefix_mid s hlist_p hp_inf hroots_p
        exact L.informed_mono s (by omega) hz_inf
  intro z hdesc
  exact hstrong (m - mbgDim z) z rfl hdesc

private theorem countUninformed_empty {V : Type*} (l : List V) :
    countUninformed (∅ : Set V) l = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [countUninformed_cons_of_notMem (Set.notMem_empty a), ih, List.length_cons]
    omega

/-- Master root-informing lemma for Section 4: from any source `s ∈ MbgVert m k r`, every tree
root `v_{m - 1 - q}` is informed by round `q + 1`. -/
private theorem mbg_root_informed {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k)
    (s : MbgVert m k r) (q : Fin (m - k)) :
    mbgRoot hk hr q ∈ (mbgScheme hk hr).informed s (q.val + 1) := by
  set L := mbgScheme hk hr
  set p := m - mbgDim s
  have hp_ge : 1 ≤ p := by have := mbgDim_lt_m hk s; omega
  have hroots_le_p : ∀ q' : Fin (m - k), q'.val < p →
      mbgRoot hk hr q' ∈ L.informed s (q'.val + 1) := by
    intro q' hq'
    by_cases hs_root : isMbgRoot s
    · have hs_dim : mbgDim s = m - 1 - s.val.1.val := binomDim_eq_self_iff.mpr hs_root
      have hs_eq : s = mbgRoot hk hr s.val.1 := (isMbgRoot_iff_eq_mbgRoot hk hr s).mp hs_root
      by_cases hlt : q'.val < s.val.1.val
      · obtain ⟨rest, hsplit⟩ := mbgRootList_split hk hr s q' (by simp [hs_root, hlt])
        have hlist_s :
            L.list s = [] ++ ((List.finRange (m - k)).take q'.val).map (mbgRoot hk hr) ++
              mbgRoot hk hr q' :: (rest ++ mbgChildList s) := by
          change mbgRootList hk hr s ++ mbgChildList s = _
          rw [hsplit, List.nil_append, List.append_assoc, List.cons_append]
        have hinf := L.informed_of_prefix_mid s hlist_s (L.self_mem_informed s 0) (by simp)
        have hlen :
            (((List.finRange (m - k)).take q'.val).map (mbgRoot hk hr)).length = q'.val := by
          rw [List.length_map, List.length_take, List.length_finRange]; omega
        rw [hlen, zero_add] at hinf
        exact hinf
      · have hqeq : q' = s.val.1 := Fin.ext (by omega)
        rw [hqeq, ← hs_eq]
        exact L.self_mem_informed s _
    · obtain ⟨rest, hsplit⟩ :=
        mbgRootList_split hk hr s q' (by simp only [hs_root, ↓reduceIte]; exact hq')
      have hlist_s :
          L.list s = [] ++ ((List.finRange (m - k)).take q'.val).map (mbgRoot hk hr) ++
            mbgRoot hk hr q' :: (rest ++ mbgChildList s) := by
        change mbgRootList hk hr s ++ mbgChildList s = _
        rw [hsplit, List.nil_append, List.append_assoc, List.cons_append]
      have hinf := L.informed_of_prefix_mid s hlist_s (L.self_mem_informed s 0) (by simp)
      have hlen :
          (((List.finRange (m - k)).take q'.val).map (mbgRoot hk hr)).length = q'.val := by
        rw [List.length_map, List.length_take, List.length_finRange]; omega
      rw [hlen, zero_add] at hinf
      exact hinf
  by_cases hp_ge_mk : m - k ≤ p
  · exact hroots_le_p q (by omega)
  · have hqs_lt : s.val.1.val < m - k - 1 := by
      have hle : mbgDim s ≤ m - 1 - s.val.1.val := binomDim_le s.val.2
      omega
    have hhelper : ∀ l : ℕ, (hl_lo : p ≤ l) → (hl_hi : l < m - k) →
        ∃ c : MbgVert m k r, ¬ isMbgRoot c ∧ mbgDim c = m - 1 - l ∧ c ∈ L.informed s l := by
      by_cases hs_root : isMbgRoot s
      · have hs_dim : mbgDim s = m - 1 - s.val.1.val := binomDim_eq_self_iff.mpr hs_root
        intro l hl_lo hl_hi
        have ht_lt : m - 1 - l < mbgDim s := by omega
        have htr : inTrunc (m - 1 - s.val.1.val) (if s.val.1.val = m - k - 1 then r else 0)
            (binomChild s.val.2 ht_lt) := by
          have hne : s.val.1.val ≠ m - k - 1 := by omega
          simp only [hne, ↓reduceIte]
          exact inTrunc_zero _ _
        let c : MbgVert m k r := ⟨⟨s.val.1, binomChild s.val.2 ht_lt⟩, htr⟩
        have hc_nr : ¬ isMbgRoot c := binomChild_ne_root s.val.2 ht_lt
        have hc_dim : mbgDim c = m - 1 - l := binomDim_child s.val.2 ht_lt
        have hpar : isMbgTreeParent s c := by
          refine ⟨hc_nr, ?_⟩
          apply Subtype.ext
          exact Sigma.ext rfl (heq_of_eq (binomParent_child s.val.2 ht_lt))
        obtain ⟨mid, rest, hchild_split, hmid_len, _⟩ := mbgChildList_split hpar
        have hlist_s : L.list s = [] ++ (mbgRootList hk hr s ++ mid) ++ c :: rest := by
          change mbgRootList hk hr s ++ mbgChildList s = _
          rw [hchild_split, List.nil_append, List.append_assoc]
        have hinf := L.informed_of_prefix_mid s hlist_s (L.self_mem_informed s 0) (by simp)
        have hroot_len : (mbgRootList hk hr s).length = s.val.1.val := by
          simp only [mbgRootList, hs_root, ↓reduceIte, List.length_map, List.length_take,
            List.length_finRange]
          omega
        rw [List.length_append, hroot_len, zero_add] at hinf
        exact ⟨c, hc_nr, hc_dim, L.informed_mono s (by omega) hinf⟩
      · have hanc_inf : ∀ t : ℕ, ∀ x : MbgVert m k r,
            m - mbgDim x = t → isBinomDescendant x s → x ≠ s → x ∈ L.informed s t := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
            intro x htx hdesc hxs
            have hdim_strict : mbgDim s < mbgDim x :=
              lt_of_le_of_ne hdesc.2.1 fun heq ↦
                hxs (mbgVert_eq_of_descendant_dim_eq hdesc heq).symm
            by_cases hxr : isMbgRoot x
            · have hx_dim : mbgDim x = m - 1 - x.val.1.val := binomDim_eq_self_iff.mpr hxr
              have hx_eq : x = mbgRoot hk hr x.val.1 := (isMbgRoot_iff_eq_mbgRoot hk hr x).mp hxr
              have hq_lt_p : x.val.1.val < p := by omega
              rw [hx_eq]
              have ht_eq : x.val.1.val + 1 = t := by omega
              rw [← ht_eq]
              exact hroots_le_p x.val.1 hq_lt_p
            · set px := mbgParent x hxr
              have hdim_lt : mbgDim x < mbgDim px := mbgDim_lt_mbgDim_parent hxr
              have hpx_lt_m : mbgDim px < m := mbgDim_lt_m hk px
              have hpx_desc : isBinomDescendant px s := by
                rcases hdesc with ⟨hq, hdim_le, hagree⟩
                refine ⟨hq, le_trans hdim_le (le_of_lt hdim_lt), fun j hj ↦ ?_⟩
                have hj_gt : mbgDim x < j.val := lt_of_lt_of_le hdim_lt hj
                have hnr_x : x.val.2 ≠ binomRoot (m - 1 - x.val.1.val) := hxr
                have hj_ne : j ≠ ⟨binomDim x.val.2, binomDim_lt_of_ne hnr_x⟩ := by
                  intro heq; have := congrArg Fin.val heq; dsimp at this
                  change binomDim x.val.2 < j.val at hj_gt; omega
                have h1 := hagree j (le_of_lt hj_gt)
                dsimp only [px, mbgParent]
                rw [binomParent_apply_of_ne hnr_x hj_ne]
                exact h1
              have hpx_ne_s : px ≠ s := fun heq ↦ by rw [heq] at hdim_lt; omega
              have hpx_inf : px ∈ L.informed s (m - mbgDim px) :=
                ih (m - mbgDim px) (by omega) px rfl hpx_desc hpx_ne_s
              have hpx_lt_p : m - mbgDim px < p := by omega
              have hroots_px : ∀ v ∈ mbgRootList hk hr px, v ∈ L.informed s (m - mbgDim px) := by
                intro v hv
                unfold mbgRootList at hv
                by_cases hpxr : isMbgRoot px
                · simp only [hpxr, ↓reduceIte, List.mem_map] at hv
                  rcases hv with ⟨q', hq'_mem, rfl⟩
                  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq'_mem
                  have hq'_lt : q'.val < px.val.1.val := by
                    rw [List.length_take, List.length_finRange] at hidx
                    rw [List.getElem_take, List.getElem_finRange] at hget
                    have := congrArg Fin.val hget; dsimp at this; omega
                  have hpx_dim : mbgDim px = m - 1 - px.val.1.val := binomDim_eq_self_iff.mpr hpxr
                  exact L.informed_mono s (by omega) (hroots_le_p q' (by omega))
                · simp only [hpxr, ↓reduceIte, List.mem_map] at hv
                  rcases hv with ⟨q', hq'_mem, rfl⟩
                  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq'_mem
                  have hq'_lt : q'.val < m - mbgDim px := by
                    rw [List.length_take, List.length_finRange] at hidx
                    rw [List.getElem_take, List.getElem_finRange] at hget
                    have := congrArg Fin.val hget; dsimp at this; omega
                  exact L.informed_mono s (by omega) (hroots_le_p q' (by omega))
              obtain ⟨mid, rest, hchild_split, hmid_len, _⟩ :=
                mbgChildList_split (w := px) (z := x) ⟨hxr, rfl⟩
              have hlist_px : L.list px = mbgRootList hk hr px ++ mid ++ x :: rest := by
                change mbgRootList hk hr px ++ mbgChildList px = _
                rw [hchild_split, List.append_assoc]
              have hx_inf := L.informed_of_prefix_mid s hlist_px hpx_inf hroots_px
              exact L.informed_mono s (by omega) hx_inf
        set w := mbgParent s hs_root
        have hs_lt_w : mbgDim s < mbgDim w := mbgDim_lt_mbgDim_parent hs_root
        have hw_lt_m : mbgDim w < m := mbgDim_lt_m hk w
        have hw_desc : isBinomDescendant w s := by
          refine ⟨rfl, le_of_lt hs_lt_w, fun j hj ↦ ?_⟩
          have hnr_s : s.val.2 ≠ binomRoot (m - 1 - s.val.1.val) := hs_root
          let j' : Fin (m - 1 - s.val.1.val) := j
          have hj_ne : j' ≠ ⟨binomDim s.val.2, binomDim_lt_of_ne hnr_s⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp [j'] at this
            change binomDim s.val.2 < mbgDim w at hs_lt_w; omega
          exact (binomParent_apply_of_ne hnr_s hj_ne).symm
        have hw_ne_s : w ≠ s := fun h ↦ absurd (h ▸ hs_lt_w) (lt_irrefl _)
        have hw_inf : w ∈ L.informed s (m - mbgDim w) :=
          hanc_inf (m - mbgDim w) w rfl hw_desc hw_ne_s
        have hroots_w : ∀ v ∈ mbgRootList hk hr w, v ∈ L.informed s (m - mbgDim w) := by
          intro v hv
          unfold mbgRootList at hv
          by_cases hwr : isMbgRoot w
          · simp only [hwr, ↓reduceIte, List.mem_map] at hv
            rcases hv with ⟨q', hq'_mem, rfl⟩
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq'_mem
            have hq'_lt : q'.val < w.val.1.val := by
              rw [List.length_take, List.length_finRange] at hidx
              rw [List.getElem_take, List.getElem_finRange] at hget
              have := congrArg Fin.val hget; dsimp at this; omega
            have hw_dim : mbgDim w = m - 1 - w.val.1.val := binomDim_eq_self_iff.mpr hwr
            exact L.informed_mono s (by omega) (hroots_le_p q' (by omega))
          · simp only [hwr, ↓reduceIte, List.mem_map] at hv
            rcases hv with ⟨q', hq'_mem, rfl⟩
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq'_mem
            have hq'_lt : q'.val < m - mbgDim w := by
              rw [List.length_take, List.length_finRange] at hidx
              rw [List.getElem_take, List.getElem_finRange] at hget
              have := congrArg Fin.val hget; dsimp at this; omega
            exact L.informed_mono s (by omega) (hroots_le_p q' (by omega))
        intro l hl_lo hl_hi
        have ht_lt : m - 1 - l < mbgDim w := by omega
        have htr : inTrunc (m - 1 - w.val.1.val) (if w.val.1.val = m - k - 1 then r else 0)
            (binomChild w.val.2 ht_lt) := by
          have hne : w.val.1.val ≠ m - k - 1 := by
            change s.val.1.val ≠ m - k - 1; omega
          simp only [hne, ↓reduceIte]
          exact inTrunc_zero _ _
        let c : MbgVert m k r := ⟨⟨w.val.1, binomChild w.val.2 ht_lt⟩, htr⟩
        have hc_nr : ¬ isMbgRoot c := binomChild_ne_root w.val.2 ht_lt
        have hc_dim : mbgDim c = m - 1 - l := binomDim_child w.val.2 ht_lt
        have hpar_c : isMbgTreeParent w c := by
          refine ⟨hc_nr, ?_⟩
          apply Subtype.ext
          exact Sigma.ext rfl (heq_of_eq (binomParent_child w.val.2 ht_lt))
        have hpar_s : isMbgTreeParent w s := ⟨hs_root, rfl⟩
        obtain ⟨mid, rest, hchild_split, hmid_len, hmid_mem⟩ := mbgChildList_split hpar_c
        have hs_in_mid : s ∈ mid := hmid_mem s hpar_s (by omega)
        have hlist_w : L.list w = (mbgRootList hk hr w ++ mid) ++ c :: rest := by
          change mbgRootList hk hr w ++ mbgChildList w = _
          rw [hchild_split, List.append_assoc]
        have hcount_mid : countUninformed (L.informed s (m - mbgDim w)) mid ≤
            mbgDim w - 2 - (m - 1 - l) := by
          have hlt_cnt : countUninformed (L.informed s (m - mbgDim w)) mid < mid.length := by
            have h1 := countUninformed_lt_of_mem (S₁ := ∅) (S₂ := L.informed s (m - mbgDim w))
              (Set.empty_subset _) hs_in_mid (Set.notMem_empty s) (L.self_mem_informed s _)
            rw [countUninformed_empty] at h1
            exact h1
          omega
        have hcount_all :
            countUninformed (L.informed s (m - mbgDim w)) (mbgRootList hk hr w ++ mid) ≤
              mbgDim w - 2 - (m - 1 - l) := by
          rw [countUninformed_append, countUninformed_eq_zero_iff.mpr hroots_w, zero_add]
          exact hcount_mid
        have hc_inf := L.informed_of_split s hlist_w hw_inf hcount_all
        exact ⟨c, hc_nr, hc_dim, L.informed_mono s (by omega) hc_inf⟩
    have hroots_all : ∀ l : ℕ, (hl : l < m - k) →
        mbgRoot hk hr ⟨l, hl⟩ ∈ L.informed s (l + 1) := by
      intro l
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        intro hl
        by_cases hlt : l < p
        · exact hroots_le_p ⟨l, hl⟩ hlt
        · obtain ⟨c, hc_nr, hc_dim, hc_inf⟩ := hhelper l (by omega) hl
          obtain ⟨rest, hsplit⟩ := mbgRootList_split hk hr c ⟨l, hl⟩ (by simp [hc_nr]; omega)
          have hlist_c :
              L.list c = ((List.finRange (m - k)).take l).map (mbgRoot hk hr) ++ [] ++
                mbgRoot hk hr ⟨l, hl⟩ :: (rest ++ mbgChildList c) := by
            change mbgRootList hk hr c ++ mbgChildList c = _
            rw [hsplit, List.append_nil, List.append_assoc, List.cons_append]
          have hpref_c :
              ∀ v ∈ ((List.finRange (m - k)).take l).map (mbgRoot hk hr), v ∈ L.informed s l := by
            intro v hv
            rcases List.mem_map.mp hv with ⟨q', hq'_mem, rfl⟩
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq'_mem
            have hq'_lt : q'.val < l := by
              rw [List.length_take, List.length_finRange] at hidx
              rw [List.getElem_take, List.getElem_finRange] at hget
              have := congrArg Fin.val hget; dsimp at this; omega
            have hinf := ih q'.val hq'_lt q'.isLt
            exact L.informed_mono s (by omega) hinf
          have hinf := L.informed_of_prefix_mid s hlist_c hc_inf hpref_c
          simpa using hinf
    exact hroots_all q.val q.isLt

/-- Full broadcast correctness of `mbgScheme hk hr` on `mbgGraph m k r` in `m` rounds. -/
theorem mbgScheme_informed {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k)
    (s : MbgVert m k r) :
    (mbgScheme hk hr).informed s m = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  have hroots := mbg_root_informed hk hr s
  let w := mbgRoot hk hr z.val.1
  have hw_inf : w ∈ (mbgScheme hk hr).informed s (m - mbgDim w) := by
    have hdim : mbgDim w = m - 1 - z.val.1.val := mbgDim_root hk hr z.val.1
    have hround : m - mbgDim w = z.val.1.val + 1 := by omega
    rw [hround]
    exact hroots z.val.1
  have hdesc : isBinomDescendant w z := by
    refine ⟨rfl, ?_, fun j hj ↦ ?_⟩
    · rw [mbgDim_root hk hr z.val.1]
      exact binomDim_le z.val.2
    · rw [mbgDim_root hk hr z.val.1] at hj
      have hjlt : j.val < m - 1 - z.val.1.val := j.isLt
      omega
  have hz_inf := binomialSubtree_informed hk hr s w hroots hw_inf z hdesc
  exact (mbgScheme hk hr).informed_mono s (Nat.sub_le m _) hz_inf

/-- Exact fully-adaptive broadcast time `b_fa(mbgGraph m k r) = m = ⌈log₂ n⌉`. -/
theorem faBroadcastTime_mbgGraph {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) :
    faBroadcastTime (mbgGraph m k r) = (m : ℕ) := by
  have hcard : Fintype.card (MbgVert m k r) = 2 ^ m - 2 ^ k - r := card_mbgVert hk hr
  have h2m : 2 ^ (m - 1) < 2 ^ m - 2 ^ k - r := by
    have h1 : 2 ^ (k + 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    omega
  have hlt : 2 ^ m - 2 ^ k - r < 2 ^ m := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hclog : Nat.clog 2 (2 ^ m - 2 ^ k - r) = m := by
    refine le_antisymm ?_ ?_
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt hlt)
    · by_contra hlt_c
      push Not at hlt_c
      have hle_m1 : Nat.clog 2 (2 ^ m - 2 ^ k - r) ≤ m - 1 := by omega
      have hpow := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hle_m1
      omega
  have : Nonempty (MbgVert m k r) := ⟨mbgRoot hk hr ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · exact faBroadcastTime_le_of_scheme (mbgScheme hk hr) (mbgScheme_informed hk hr)
  · have hlb := clog_two_le_faBroadcastTime (mbgGraph m k r)
    rwa [hcard, hclog] at hlb

/-- **Theorem 2, explicit constant form:** For every `n ≥ 1`, there exists
an `n`-node broadcast graph in the fully-adaptive source-oblivious model with at most
`3 · n · L(n)` edges. -/
theorem exists_sparse_faBroadcastGraph (n : ℕ) (hn : 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      faBroadcastTime G = (Nat.clog 2 n : ℕ) ∧
      ∀ [DecidableRel G.Adj], G.edgeFinset.card ≤ 3 * n * leadingOnes n := by
  classical
  set m := Nat.clog 2 n
  have hle_pow : n ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) n
  by_cases heq : n = 2 ^ m
  · have hcard : Fintype.card (Fin m → Bool) = n := by simp [heq]
    let e : (Fin m → Bool) ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let G : SimpleGraph (Fin n) := SimpleGraph.comap e.symm (SimpleGraph.hypercubeGraph m)
    let iso : SimpleGraph.hypercubeGraph m ≃g G :=
      { toEquiv := e
        map_rel_iff' := by intro u v; simp [G] }
    refine ⟨G, ?_, fun {_} ↦ ?_⟩
    · rw [faBroadcastTime_congr iso, faBroadcastTime_hypercubeGraph m]
    · have hedge : G.edgeFinset.card = (SimpleGraph.hypercubeGraph m).edgeFinset.card := by
        simpa [SimpleGraph.edgeFinset] using (Fintype.card_congr iso.mapEdgeSet).symm
      rw [hedge, SimpleGraph.card_edgeFinset_hypercubeGraph, heq, leadingOnes_two_pow m]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0]; simp
      · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
        rw [hd, Nat.succ_sub_one, pow_succ]
        nlinarith [Nat.one_le_two_pow (n := d)]
  · have hlt : n < 2 ^ m := lt_of_le_of_ne hle_pow heq
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm_le1 : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with hm0 | hm1
      · rw [hm0] at hlt; simp at hlt; omega
      · rw [hm1] at hlt; simp at hlt
        have hn1 : n = 1 := by omega
        have hm0 : m = 0 := by simp [m, hn1]
        omega
    have hgt : 2 ^ (m - 1) < n := by
      by_contra hle
      push Not at hle
      have hc : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    set diff := 2 ^ m - n
    have hdiff_pos : 0 < diff := by omega
    have hdiff_lt : diff < 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        omega
      omega
    set k := Nat.log 2 diff
    have hk_le : 2 ^ k ≤ diff := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : diff < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) diff
    have hk_bound : k + 2 ≤ m := by
      have hlt_log : k < m - 1 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hdiff_lt
      omega
    set r := diff - 2 ^ k
    have hr : r < 2 ^ k := by
      have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      omega
    have hn_eq : 2 ^ m - 2 ^ k - r = n := by omega
    have hL : leadingOnes n = m - k - 1 := by
      rw [← hn_eq]
      exact leadingOnes_eq_sub_sub_one hk_bound hr
    have hcard : Fintype.card (MbgVert m k r) = n := by
      rw [card_mbgVert hk_bound hr, hn_eq]
    let e : MbgVert m k r ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let G : SimpleGraph (Fin n) := SimpleGraph.comap e.symm (mbgGraph m k r)
    let iso : mbgGraph m k r ≃g G :=
      { toEquiv := e
        map_rel_iff' := by intro u v; simp [G] }
    refine ⟨G, ?_, fun {_} ↦ ?_⟩
    · rw [faBroadcastTime_congr iso, faBroadcastTime_mbgGraph hk_bound hr]
    · have hedge : G.edgeFinset.card = (mbgGraph m k r).edgeFinset.card := by
        simpa [SimpleGraph.edgeFinset] using (Fintype.card_congr iso.mapEdgeSet).symm
      rw [hedge]
      have hle := card_edgeFinset_mbgGraph_le hk_bound hr
      rw [hn_eq] at hle
      have hL1 : 1 ≤ leadingOnes n := by omega
      have hmk : m - k + 1 = leadingOnes n + 2 := by omega
      calc (mbgGraph m k r).edgeFinset.card
          ≤ (m - k + 1) * n - 2 * (m - k) := hle
        _ ≤ (m - k + 1) * n := Nat.sub_le _ _
        _ = (leadingOnes n + 2) * n := by rw [hmk]
        _ ≤ 3 * n * leadingOnes n := by nlinarith

/-- **Theorem 2, `O(n · L(n))` form:** In the fully-adaptive
source-oblivious model, there is a universal constant `C` such that for every `n ≥ 1`,
there exists an `n`-node broadcast graph with at most `C · n · L(n)` edges. -/
theorem exists_faBroadcastGraph_edge_bound :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ G : SimpleGraph (Fin n),
        faBroadcastTime G = (Nat.clog 2 n : ℕ) ∧
        ∀ [DecidableRel G.Adj], G.edgeFinset.card ≤ C * n * leadingOnes n :=
  ⟨3, fun n hn ↦ exists_sparse_faBroadcastGraph n hn⟩

/-- **Remark (§1.3):** For every `k ≥ 0` and `2^k < n` with `2 * n ≤ 3 * 2^k` (i.e.
`2^k < n ≤ 2^k + 2^(k - 1)`), the broadcast graph from Theorem 2 has linearly many edges
(`≤ 3 * n`), since `L(n) = 1`. -/
theorem exists_linear_faBroadcastGraph_of_range {k n : ℕ}
    (hlo : 2 ^ k < n) (hhi : 2 * n ≤ 3 * 2 ^ k) :
    ∃ G : SimpleGraph (Fin n),
      faBroadcastTime G = (Nat.clog 2 n : ℕ) ∧
      ∀ [DecidableRel G.Adj], G.edgeFinset.card ≤ 3 * n := by
  have hn : 1 ≤ n := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  obtain ⟨G, htime, hedge⟩ := exists_sparse_faBroadcastGraph n hn
  refine ⟨G, htime, fun {_} ↦ ?_⟩
  have hL := leadingOnes_eq_one_of_range hlo hhi
  simpa [hL] using hedge

/-- Non-vacuity witness for Fact 1 (`binomialSubtree_informed`) and the Section 4 sparse broadcast
graph construction on `n = 11` (`m = 4, k = 2, r = 1`, with non-trivial truncation and pairwise
distinct source `s`, subtree root `w`, and strict non-root descendant `z`). -/
theorem mbgGraph_eleven_witness :
    Fintype.card (MbgVert 4 2 1) = 11 ∧
    faBroadcastTime (mbgGraph 4 2 1) = (4 : ℕ) ∧
    (∃ s w z : MbgVert 4 2 1,
      s ≠ w ∧ s ≠ z ∧ z ≠ w ∧ ¬ isMbgRoot z ∧ isBinomDescendant w z ∧
      (∀ q : Fin (4 - 2),
        mbgRoot (m := 4) (k := 2) (r := 1) (by omega) (by omega) q ∈
          (mbgScheme (m := 4) (k := 2) (r := 1) (by omega) (by omega)).informed s (q.val + 1)) ∧
      w ∈ (mbgScheme (m := 4) (k := 2) (r := 1) (by omega) (by omega)).informed s
        (4 - mbgDim w)) := by
  have hk : 2 + 2 ≤ 4 := by omega
  have hr : 1 < 2 ^ 2 := by omega
  refine ⟨by rw [card_mbgVert hk hr]; rfl, faBroadcastTime_mbgGraph hk hr, ?_⟩
  let q0 : Fin (4 - 2) := ⟨0, by omega⟩
  let q1 : Fin (4 - 2) := ⟨1, by omega⟩
  let s : MbgVert 4 2 1 := mbgRoot hk hr q1
  let w : MbgVert 4 2 1 := mbgRoot hk hr q0
  have ht : 0 < binomDim w.val.2 := by
    have : mbgDim w = 4 - 1 - 0 := mbgDim_root hk hr q0
    change binomDim w.val.2 = 3 at this
    omega
  have htr : inTrunc (4 - 1 - q0.val) (if q0.val = 4 - 2 - 1 then 1 else 0)
      (binomChild w.val.2 ht) := by
    simp only [q0, show (0 : ℕ) ≠ 4 - 2 - 1 by omega, ↓reduceIte]
    exact inTrunc_zero _ _
  let z : MbgVert 4 2 1 := ⟨⟨q0, binomChild w.val.2 ht⟩, htr⟩
  have hzr : ¬ isMbgRoot z := binomChild_ne_root w.val.2 ht
  have hsw : s ≠ w := fun h ↦ by
    have := congrArg (fun u : MbgVert 4 2 1 ↦ u.val.1.val) h
    dsimp [s, w, mbgRoot, q0, q1] at this; omega
  have hsz : s ≠ z := fun h ↦ by
    have := congrArg (fun u : MbgVert 4 2 1 ↦ u.val.1.val) h
    dsimp [s, z, mbgRoot, q0, q1] at this; omega
  have hzw : z ≠ w := fun h ↦ hzr (by rw [h]; rfl)
  have hdesc : isBinomDescendant w z := by
    refine ⟨rfl, ?_, fun j hj ↦ ?_⟩
    · rw [mbgDim_root hk hr q0]; exact binomDim_le _
    · rw [mbgDim_root hk hr q0] at hj
      have hjlt : j.val < 3 := j.isLt
      dsimp [q0] at hj
      omega
  have hroots := mbg_root_informed hk hr s
  have hw_inf : w ∈ (mbgScheme hk hr).informed s (4 - mbgDim w) := by
    have hdim : mbgDim w = 3 := mbgDim_root hk hr q0
    rw [hdim]
    exact hroots q0
  exact ⟨s, w, z, hsw, hsz, hzw, hzr, hdesc, hroots, hw_inf⟩

end MinBroadcastConstruction

end Papers.arxiv_2503_04511
