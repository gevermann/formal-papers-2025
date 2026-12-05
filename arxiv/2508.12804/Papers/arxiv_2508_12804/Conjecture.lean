module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.LeafBoundsPlus
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 5 Bipartite Conjecture (`conj:bip`) and Sharpness Remarks

Formalization of the Section 3 extremal value remarks (`L282`), the Section 5 bipartite extremal
conjecture (`conj:bip`, `L713–718`), its deduction of Theorem `thm:extremal-trees-gamma_d^1`, and
the $K_{r, r}$ witness showing necessity of $d \ge 2$ (`L718`) from Csilla Bujtás, Vesna Iršič
Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `indepDistDomNum_eq_one_of_card_le_succ`: connected graphs of order $n \le d + 1$ satisfy
  $\gamma_d^1(G) = 1$ (`L282`).
- `cycleGraph_double_add_two_indepDistDomNum`: for $d \ge 1$, $C_{2d+2}$ is connected and
  bipartite with $\gamma_d^1(C_{2d+2}) = 2$ (`L282`, `L715`).
- `completeBipartiteGraph_self_indepDistDomNum`: for $r \ge 1$, $K_{r, r}$ is connected and
  bipartite with $\gamma_1^1(K_{r, r}) = r$, and for $r \ge 3$ lies outside
  $\{C_4\} \cup \mathcal{B}_1 \cup \{|V| = 2\}$, showing necessity of $d \ge 2$ in `conj:bip`
  (`L282`, `L718`).
- `extremal_trees_indepDistDom_of_bipartite_conjecture`: conditional deduction of
  `thm:extremal-trees-gamma_d^1` from `conj:bip` (`L718`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Connected Order-$n \le d + 1$ and $C_{2d+2}$ Extremal Value Remarks (`L282`) -/

section BipartiteExtremalRemarks

/-- **Section 3 Remark (`L282`)**: any finite connected graph $G$ of order $n \le d + 1$ satisfies
$\gamma_d^1(G) = 1$ (so when $n = d + 1$, $(d + 1)\gamma_d^1(G) = n$). -/
theorem indepDistDomNum_eq_one_of_card_le_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (hn : Fintype.card V ≤ d + 1) :
    G.indepDistDomNum d = 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  let v₀ : V := Classical.arbitrary V
  let S : Finset V := {v₀}
  have hind : G.IsIndepSet (S : Set V) := fun a ha b hb hne _ ↦ by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, S] at ha hb
    exact hne (ha.trans hb.symm)
  have hdom : G.IsDistDominatingSet d (S : Set V) := fun u ↦ by
    refine ⟨v₀, Finset.mem_coe.mpr (Finset.mem_singleton_self v₀), ?_⟩
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v₀
    have hcard_le := p.bypass_isPath.support_nodup.length_le_card
    have hsup := p.bypass.length_support
    have hlen : p.bypass.length ≤ d := by omega
    have hdist : G.dist u v₀ ≤ d := (G.dist_le p.bypass).trans hlen
    rw [← (hconn u v₀).coe_dist_eq_edist]
    exact Nat.cast_le.mpr hdist
  have hle1 : G.indepDistDomNum d ≤ 1 :=
    (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
      (Finset.card_singleton v₀)
  have hge1_enat : (1 : ℕ∞) ≤ G.indepDistDomNumENat d :=
    le_indepDistDomNumENat_iff.mpr fun S' hS' ↦ by
      obtain ⟨w, hw, _⟩ := hS'.isDistDominatingSet v₀
      exact Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨w, hw⟩)
  have hne_top : G.indepDistDomNumENat d ≠ ⊤ := by
    have h1 := indepDistDomNumENat_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩
    have hs1 : ((S : Set V).encard) = 1 := by simp [S]
    exact ne_top_of_le_ne_top (by simp) (h1.trans_eq hs1)
  have hge1 : 1 ≤ G.indepDistDomNum d := by
    have h := hge1_enat
    rw [← coe_indepDistDomNum_of_ne_top hne_top] at h
    exact Nat.cast_le.mp h
  omega

private def cycNorm {m : ℕ} (z : Fin m) : ℕ := min z.val (m - z.val)

private lemma cycNorm_add_one_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (z : Fin m) :
    cycNorm (z + 1) ≤ cycNorm z + 1 := by
  have hz : z.val < m := z.isLt
  have h1val : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (z + 1).val = (z.val + 1) % m := by rw [Fin.val_add, h1val]
  dsimp only [cycNorm]
  by_cases htop : z.val + 1 = m
  · have h0 : (z + 1).val = 0 := by rw [hval, htop, Nat.mod_self]
    rw [h0]
    omega
  · have hlt : (z + 1).val = z.val + 1 := by
      rw [hval, Nat.mod_eq_of_lt (by omega)]
    rw [hlt]
    omega

private lemma cycNorm_le_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (z : Fin m) :
    cycNorm z ≤ cycNorm (z + 1) + 1 := by
  have hz : z.val < m := z.isLt
  have h1val : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (z + 1).val = (z.val + 1) % m := by rw [Fin.val_add, h1val]
  dsimp only [cycNorm]
  by_cases htop : z.val + 1 = m
  · have h1 : m - z.val = 1 := by omega
    omega
  · have hlt : (z + 1).val = z.val + 1 := by
      rw [hval, Nat.mod_eq_of_lt (by omega)]
    rw [hlt]
    omega

private lemma cycNorm_sub_le_walk_length {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∀ {u v : Fin m} (w : (cycleGraph m).Walk u v), cycNorm (v - u) ≤ w.length
  | _, _, .nil => by simp [cycNorm]
  | a, v, .cons (v := b) hadj q => by
      have ih := cycNorm_sub_le_walk_length hm q
      rw [Walk.length_cons]
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · have hsub : v - a = (v - (a + 1)) + 1 := by abel
        rw [hsub]
        exact (cycNorm_add_one_le hm (v - (a + 1))).trans (Nat.add_le_add_right ih 1)
      · have hsub : v - b = (v - (b + 1)) + 1 := by abel
        rw [hsub] at ih
        exact (cycNorm_le_add_one hm (v - (b + 1))).trans (Nat.add_le_add_right ih 1)

private lemma exists_cycleGraph_walk_add {m : ℕ} (hm : 3 ≤ m) (x : Fin m) :
    ∀ k : ℕ, ∃ w : (cycleGraph m).Walk x (x + ⟨k % m, Nat.mod_lt k (by omega)⟩),
      w.length = k
  | 0 => by
      have : NeZero m := ⟨by omega⟩
      have h0 : (⟨0 % m, Nat.mod_lt 0 (by omega)⟩ : Fin m) = 0 := Fin.ext (by simp)
      rw [h0, Fin.add_zero]
      exact ⟨Walk.nil, rfl⟩
  | k + 1 => by
      have : NeZero m := ⟨by omega⟩
      obtain ⟨w', hw'⟩ := exists_cycleGraph_walk_add hm x k
      have hstep : (x + ⟨(k + 1) % m, Nat.mod_lt (k + 1) (by omega)⟩) =
          (x + ⟨k % m, Nat.mod_lt k (by omega)⟩) + 1 := by
        apply Fin.ext
        have h1 : (1 : Fin m).val = 1 := by
          change 1 % m = 1
          exact Nat.mod_eq_of_lt (by omega)
        simp only [Fin.val_add, h1]
        simp only [Nat.add_assoc, Nat.add_mod_mod, Nat.mod_add_mod]
      have hadj : (cycleGraph m).Adj (x + ⟨k % m, Nat.mod_lt k (by omega)⟩)
          (x + ⟨(k + 1) % m, Nat.mod_lt (k + 1) (by omega)⟩) := by
        rw [hstep]
        exact TauCeti.cycleGraph_adj_add_one hm _
      exact ⟨w'.concat hadj, by rw [Walk.length_concat, hw']⟩

/-- **Section 3 / Section 5 Remark (`L282`, `L715`)**: for $d \ge 1$, the cycle $C_{2d+2}$ is
connected and bipartite with $\gamma_d^1(C_{2d+2}) = 2$. -/
theorem cycleGraph_double_add_two_indepDistDomNum {d : ℕ} (hd : 1 ≤ d) :
    (cycleGraph (2 * d + 2)).Connected ∧ (cycleGraph (2 * d + 2)).IsBipartite ∧
      (cycleGraph (2 * d + 2)).indepDistDomNum d = 2 := by
  have hconn : (cycleGraph (2 * d + 2)).Connected := by
    change (cycleGraph ((2 * d + 1) + 1)).Connected
    exact SimpleGraph.connected_cycleGraph_add_one
  have hbip : (cycleGraph (2 * d + 2)).IsBipartite :=
    SimpleGraph.IsBipartite.cycleGraph_of_even ⟨d + 1, by omega⟩
  refine ⟨hconn, hbip, le_antisymm ?_ ?_⟩
  · let a₀ : Fin (2 * d + 2) := ⟨0, by omega⟩
    let a₁ : Fin (2 * d + 2) := ⟨d + 1, by omega⟩
    let S : Finset (Fin (2 * d + 2)) := {a₀, a₁}
    have hne : a₀ ≠ a₁ := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [a₀, a₁] at this
      omega
    have hind : (cycleGraph (2 * d + 2)).IsIndepSet (S : Set (Fin (2 * d + 2))) := by
      rintro x hx y hy hne_xy hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, S] at hx hy
      have hnot : ¬ (cycleGraph (2 * d + 2)).Adj a₀ a₁ := fun h ↦ by
        have h1val : (1 : Fin (2 * d + 2)).val = 1 := by
          change 1 % (2 * d + 2) = 1
          exact Nat.mod_eq_of_lt (by omega)
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
        · have hv := congrArg Fin.val h1
          have hval1 : (a₀ + 1).val = 1 := by
            rw [Fin.val_add, h1val]
            dsimp [a₀]
            exact Nat.mod_eq_of_lt (by omega)
          dsimp [a₁] at hv
          rw [hval1] at hv
          omega
        · have hv := congrArg Fin.val h1
          have hval1 : (a₁ + 1).val = d + 2 := by
            rw [Fin.val_add, h1val]
            dsimp [a₁]
            rw [Nat.mod_eq_of_lt (by omega)]
          dsimp [a₀] at hv
          rw [hval1] at hv
          omega
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne_xy rfl
      · exact hnot hadj
      · exact hnot hadj.symm
      · exact hne_xy rfl
    have hdom : (cycleGraph (2 * d + 2)).IsDistDominatingSet d (S : Set (Fin (2 * d + 2))) := by
      intro z
      by_cases hz : z.val ≤ d
      · refine ⟨a₀, by simp [S], ?_⟩
        obtain ⟨w, hw⟩ := exists_cycleGraph_walk_add (by omega : 3 ≤ 2 * d + 2) a₀ z.val
        have hzeq : a₀ + ⟨z.val % (2 * d + 2), Nat.mod_lt z.val (by omega)⟩ = z := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp [a₀]
          rw [zero_add, Nat.mod_eq_of_lt z.isLt, Nat.mod_eq_of_lt z.isLt]
        have hle : (cycleGraph (2 * d + 2)).edist a₀
            (a₀ + ⟨z.val % (2 * d + 2), Nat.mod_lt z.val (by omega)⟩) ≤ d :=
          ((cycleGraph (2 * d + 2)).edist_le w).trans (Nat.cast_le.mpr (by rw [hw]; exact hz))
        rw [hzeq, SimpleGraph.edist_comm] at hle
        exact hle
      · refine ⟨a₁, by simp [S], ?_⟩
        have hk : z.val - (d + 1) ≤ d := by have := z.isLt; omega
        obtain ⟨w, hw⟩ :=
          exists_cycleGraph_walk_add (by omega : 3 ≤ 2 * d + 2) a₁ (z.val - (d + 1))
        have hzeq :
            a₁ + ⟨(z.val - (d + 1)) % (2 * d + 2), Nat.mod_lt _ (by omega)⟩ = z := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp [a₁]
          rw [Nat.mod_eq_of_lt (by have := z.isLt; omega : z.val - (d + 1) < 2 * d + 2)]
          have hsum : d + 1 + (z.val - (d + 1)) = z.val := by omega
          rw [hsum, Nat.mod_eq_of_lt z.isLt]
        have hle : (cycleGraph (2 * d + 2)).edist a₁
            (a₁ + ⟨(z.val - (d + 1)) % (2 * d + 2), Nat.mod_lt _ (by omega)⟩) ≤ d :=
          ((cycleGraph (2 * d + 2)).edist_le w).trans (Nat.cast_le.mpr (by rw [hw]; exact hk))
        rw [hzeq, SimpleGraph.edist_comm] at hle
        exact hle
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
      (Finset.card_pair hne)
  · by_contra hlt
    have hle1 : (cycleGraph (2 * d + 2)).indepDistDomNum d ≤ 1 := by omega
    obtain ⟨D, hD, hDcard⟩ :=
      (cycleGraph (2 * d + 2)).exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos hd
    have hpos : 1 ≤ D.card := by
      obtain ⟨w, hw, _⟩ := hD.isDistDominatingSet ⟨0, by omega⟩
      exact Finset.card_pos.mpr ⟨w, hw⟩
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
    let opp : Fin (2 * d + 2) := c + ⟨d + 1, by omega⟩
    obtain ⟨w, hw, hdw⟩ := hD.isDistDominatingSet opp
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    rw [hw] at hdw
    have hwalk_len : ∀ q : (cycleGraph (2 * d + 2)).Walk opp c, d + 1 ≤ q.length := fun q ↦ by
      have hnorm := cycNorm_sub_le_walk_length (by omega : 2 ≤ 2 * d + 2) q.reverse
      have hdiff : opp - c = ⟨d + 1, by omega⟩ := by dsimp [opp]; abel
      rw [hdiff] at hnorm
      have hcn : cycNorm (⟨d + 1, by omega⟩ : Fin (2 * d + 2)) = d + 1 := by
        dsimp only [cycNorm]
        omega
      rw [hcn, Walk.length_reverse] at hnorm
      exact hnorm
    obtain ⟨q, hq⟩ := (hconn opp c).exists_walk_length_eq_dist
    have hdist_ge : d + 1 ≤ (cycleGraph (2 * d + 2)).dist opp c := hq ▸ hwalk_len q
    rw [← (hconn opp c).coe_dist_eq_edist] at hdw
    have hle_d : (cycleGraph (2 * d + 2)).dist opp c ≤ d := Nat.cast_le.mp hdw
    omega

end BipartiteExtremalRemarks

/-! ### 2. $K_{r, r}$ Necessity Remark (`L718`) and Deduction of `thm:extremal-trees-gamma_d^1` -/

section ConjectureSection

/-- **Section 5 Remark (`L718`, `L282`)**: for $r \ge 1$, the complete bipartite graph $K_{r, r}$
is connected and bipartite with $\gamma_1^1(K_{r, r}) = r = |V(K_{r, r})| / 2$. Moreover, for
$r \ge 3$, $K_{r, r}$ is neither $C_4$ nor of order $2$ nor isomorphic to $H \circ P_1$ for any
graph $H$, showing that the hypothesis $d \ge 2$ in Conjecture `conj:bip` is necessary. -/
theorem completeBipartiteGraph_self_indepDistDomNum {r : ℕ} (hr : 1 ≤ r) :
    let G := completeBipartiteGraph (Fin r) (Fin r)
    G.Connected ∧ G.IsBipartite ∧ G.indepDistDomNum 1 = r ∧
      (3 ≤ r → ¬ Nonempty (G ≃g cycleGraph 4) ∧ ¬ IsBipartitePathCorona G 1 ∧
        (∀ (m : ℕ) (H : SimpleGraph (Fin m)), ¬ Nonempty (G ≃g pathCorona H 1)) ∧
        Fintype.card (Fin r ⊕ Fin r) ≠ 2) := by
  classical
  dsimp only
  let G := completeBipartiteGraph (Fin r) (Fin r)
  have hconn : G.Connected := by
    have : Nonempty (Fin r ⊕ Fin r) := ⟨.inl ⟨0, hr⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin r ⊕ Fin r, G.Reachable x (.inl ⟨0, hr⟩) := fun x ↦ by
      rcases x with a | b
      · exact (by simp [G] : G.Adj (.inl a) (.inr ⟨0, hr⟩)).reachable.trans
          (by simp [G] : G.Adj (.inr ⟨0, hr⟩) (.inl ⟨0, hr⟩)).reachable
      · exact (by simp [G] : G.Adj (.inr b) (.inl ⟨0, hr⟩)).reachable
    exact (h0 u).trans (h0 v).symm
  have hbip : G.IsBipartite := SimpleGraph.IsBipartite.completeBipartiteGraph _ _
  have hind_eq : G.indepDistDomNum 1 = r := by
    refine le_antisymm ?_ ?_
    · let S : Finset (Fin r ⊕ Fin r) := Finset.univ.image Sum.inl
      have hind : G.IsIndepSet (S : Set (Fin r ⊕ Fin r)) := by
        rintro a ha b hb hne hadj
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at ha hb
        obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ := hb
        simp [G] at hadj
      have hdom : G.IsDistDominatingSet 1 (S : Set (Fin r ⊕ Fin r)) := fun v ↦ by
        rcases v with i | j
        · exact ⟨.inl i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            by simp⟩
        · exact ⟨.inl ⟨0, hr⟩,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            (edist_eq_one_iff_adj.mpr (by simp [G] : G.Adj (.inr j) (.inl ⟨0, hr⟩))).le⟩
      have hScard : S.card = r := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq hScard
    · by_contra hlt
      have hle : G.indepDistDomNum 1 ≤ r - 1 := by omega
      obtain ⟨D, hD, hDcard⟩ := G.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos
        le_rfl
      have hD_nonempty : D.Nonempty := by
        obtain ⟨w, hw, _⟩ := hD.isDistDominatingSet (.inl ⟨0, hr⟩)
        exact ⟨w, hw⟩
      obtain ⟨w₀, hw₀⟩ := hD_nonempty
      rcases w₀ with a₀ | b₀
      · have hno_inr : ∀ b : Fin r, Sum.inr b ∉ D := fun b hb ↦
          hD.isIndepSet hw₀ hb (by simp) (by simp [G] : G.Adj (.inl a₀) (.inr b))
        have hnot_all : ∃ i₀ : Fin r, Sum.inl i₀ ∉ D := by
          by_contra hall
          push Not at hall
          have hsub2 : Finset.univ.image Sum.inl ⊆ D := fun x hx ↦ by
            rw [Finset.mem_image] at hx
            obtain ⟨i, _, rfl⟩ := hx
            exact hall i
          have hcard_ge := Finset.card_le_card hsub2
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
            Fintype.card_fin] at hcard_ge
          omega
        obtain ⟨i₀, hi₀⟩ := hnot_all
        obtain ⟨w, hw, hdw⟩ := hD.isDistDominatingSet (.inl i₀)
        rcases w with i | b
        · have hne_i : i₀ ≠ i := fun h ↦ hi₀ (h ▸ hw)
          have hadj_no : ¬ G.Adj (.inl i₀) (.inl i) := by simp [G]
          rw [← (hconn (.inl i₀) (.inl i)).coe_dist_eq_edist] at hdw
          have hle1 : G.dist (.inl i₀) (.inl i) ≤ 1 := Nat.cast_le.mp hdw
          obtain ⟨p, hp⟩ := (hconn (.inl i₀) (.inl i)).exists_walk_length_eq_dist
          rw [← hp] at hle1
          cases p with
          | nil => exact hne_i rfl
          | @cons _ v _ hadj q =>
              cases q with
              | nil => exact hadj_no hadj
              | cons _ _ => simp at hle1
        · exact hno_inr b hw
      · have hno_inl : ∀ a : Fin r, Sum.inl a ∉ D := fun a ha ↦
          hD.isIndepSet hw₀ ha (by simp) (by simp [G] : G.Adj (.inr b₀) (.inl a))
        have hnot_all : ∃ j₀ : Fin r, Sum.inr j₀ ∉ D := by
          by_contra hall
          push Not at hall
          have hsub2 : Finset.univ.image Sum.inr ⊆ D := fun x hx ↦ by
            rw [Finset.mem_image] at hx
            obtain ⟨j, _, rfl⟩ := hx
            exact hall j
          have hcard_ge := Finset.card_le_card hsub2
          rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin] at hcard_ge
          omega
        obtain ⟨j₀, hj₀⟩ := hnot_all
        obtain ⟨w, hw, hdw⟩ := hD.isDistDominatingSet (.inr j₀)
        rcases w with a | j
        · exact hno_inl a hw
        · have hne_j : j₀ ≠ j := fun h ↦ hj₀ (h ▸ hw)
          have hadj_no : ¬ G.Adj (.inr j₀) (.inr j) := by simp [G]
          rw [← (hconn (.inr j₀) (.inr j)).coe_dist_eq_edist] at hdw
          have hle1 : G.dist (.inr j₀) (.inr j) ≤ 1 := Nat.cast_le.mp hdw
          obtain ⟨p, hp⟩ := (hconn (.inr j₀) (.inr j)).exists_walk_length_eq_dist
          rw [← hp] at hle1
          cases p with
          | nil => exact hne_j rfl
          | @cons _ v _ hadj q =>
              cases q with
              | nil => exact hadj_no hadj
              | cons _ _ => simp at hle1
  refine ⟨hconn, hbip, hind_eq, fun hr3 ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have hcard := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  · intro hb
    rw [isBipartitePathCorona_iff] at hb
    omega
  · intro m H ⟨e⟩
    have hm_pos : 0 < m := by
      have hc := Fintype.card_congr e.toEquiv
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
      omega
    let tip : Fin m ⊕ (Fin m × Fin 1) := .inr (⟨0, hm_pos⟩, ⟨0, Nat.zero_lt_one⟩)
    have hleaf_tip : (pathCorona H 1).IsLeaf tip :=
      isLeaf_pathCorona_last H le_rfl ⟨0, hm_pos⟩
    have hleaf_G : G.IsLeaf (e.symm tip) := (e.symm.isLeaf_iff tip).mp hleaf_tip
    have hdeg1 : G.degree (e.symm tip) = 1 := isLeaf_iff_degree_eq_one.mp hleaf_G
    have hdeg_ge : 3 ≤ G.degree (e.symm tip) := by
      cases h_v : e.symm tip with
      | inl i =>
          have hsub : Finset.univ.image Sum.inr ⊆ G.neighborFinset (.inl i) := fun x hx ↦ by
            rw [Finset.mem_image] at hx
            obtain ⟨j, _, rfl⟩ := hx
            rw [SimpleGraph.mem_neighborFinset]
            simp [G]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at hcard
          omega
      | inr j =>
          have hsub : Finset.univ.image Sum.inl ⊆ G.neighborFinset (.inr j) := fun x hx ↦ by
            rw [Finset.mem_image] at hx
            obtain ⟨i, _, rfl⟩ := hx
            rw [SimpleGraph.mem_neighborFinset]
            simp [G]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
            Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at hcard
          omega
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega

/-- **Section 5 Deduction (`conj:bip` implies `thm:extremal-trees-gamma_d^1`, `L713–718`)**:
assuming Conjecture `conj:bip` for connected bipartite graphs at $d \ge 2$, any finite tree $T$
satisfies $(d + 1)\gamma_d^1(T) = |V(T)|$ if and only if $|V(T)| = d + 1$ or
$T \in \mathcal{T}_d$. -/
theorem extremal_trees_indepDistDom_of_bipartite_conjecture.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hconj : ∀ {W : Type u} [Fintype W] {G : SimpleGraph W},
      G.Connected → G.IsBipartite →
        ((d + 1) * G.indepDistDomNum d = Fintype.card W ↔
          Nonempty (G ≃g cycleGraph (2 * d + 2)) ∨ IsBipartitePathCorona G d ∨
            Fintype.card W = d + 1)) :
    (d + 1) * T.indepDistDomNum d = Fintype.card V ↔
      Fintype.card V = d + 1 ∨ IsPathCoronaTree T d := by
  classical
  have : Nonempty V := hT.connected.nonempty
  rw [hconj hT.connected hT.isBipartite]
  constructor
  · rintro (hne | hbp | hcard)
    · exfalso
      obtain ⟨e⟩ := hne
      have hcardV : Fintype.card V = 2 * d + 2 := by
        simpa using Fintype.card_congr e.toEquiv
      have h2l := two_le_ncard_leafSet_of_isTree hT (by omega)
      have hne_leaf : T.leafSet.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.ncard_empty] at h2l
        omega
      obtain ⟨l, hl⟩ := hne_leaf
      have hdeg1 : (cycleGraph (2 * d + 2)).degree (e l) = 1 := by
        rw [e.degree_eq]
        convert isLeaf_iff_degree_eq_one.mp hl
      have hv_ne : e l + 1 ≠ e l - 1 := fun h ↦ by
        have hadd1 : e l + 1 + 1 = e l - 1 + 1 := congrArg (· + 1) h
        have hsum_eq : e l + ((1 : Fin (2 * d + 2)) + 1) = e l + 0 := by
          calc e l + ((1 : Fin (2 * d + 2)) + 1) = e l + 1 + 1 := (add_assoc _ _ _).symm
            _ = e l - 1 + 1 := hadd1
            _ = e l := sub_add_cancel _ _
            _ = e l + 0 := (Fin.add_zero _).symm
        have h2eq0 : (1 : Fin (2 * d + 2)) + 1 = 0 := add_left_cancel hsum_eq
        have h1val : (1 : Fin (2 * d + 2)).val = 1 := by
          change 1 % (2 * d + 2) = 1
          exact Nat.mod_eq_of_lt (by omega)
        have h2val : ((1 : Fin (2 * d + 2)) + 1).val = 2 := by
          rw [Fin.val_add, h1val]
          exact Nat.mod_eq_of_lt (by omega)
        have h0val : (0 : Fin (2 * d + 2)).val = 0 := rfl
        have heq := congrArg Fin.val h2eq0
        rw [h2val, h0val] at heq
        omega
      have hsub : {e l + 1, e l - 1} ⊆ (cycleGraph (2 * d + 2)).neighborFinset (e l) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact TauCeti.cycleGraph_adj_add_one (by omega) (e l)
        · have hadj := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * d + 2) (e l - 1)
          rw [sub_add_cancel] at hadj
          exact hadj.symm
      have hpair : ({e l + 1, e l - 1} : Finset (Fin (2 * d + 2))).card = 2 :=
        Finset.card_pair hv_ne
      have hdeg2 : 2 ≤ (cycleGraph (2 * d + 2)).degree (e l) := by
        calc 2 = ({e l + 1, e l - 1} : Finset (Fin (2 * d + 2))).card := hpair.symm
          _ ≤ ((cycleGraph (2 * d + 2)).neighborFinset (e l)).card := Finset.card_le_card hsub
          _ = (cycleGraph (2 * d + 2)).degree (e l) := SimpleGraph.card_neighborFinset_eq_degree _ _
      omega
    · rw [isBipartitePathCorona_iff] at hbp
      obtain ⟨_, m, H, _, ⟨e⟩⟩ := hbp
      have hpc_tree : (pathCorona H d).IsTree := e.isTree_iff.mp hT
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        exact False.elim
          (Sum.elim (Fin.elim0 ·) (fun p ↦ Fin.elim0 p.1) (e (Classical.arbitrary V)))
      rcases Nat.eq_or_lt_of_le hm_pos with rfl | hm2
      · left
        have hcard := Fintype.card_congr e.toEquiv
        rw [card_pathCorona, Fintype.card_fin] at hcard
        omega
      · right
        have hHconn : H.Connected := by
          have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          let proj : Fin m ⊕ (Fin m × Fin d) → Fin m
            | .inl x => x
            | .inr (x, _) => x
          have hreach : ∀ {x y : Fin m ⊕ (Fin m × Fin d)},
              (pathCorona H d).Walk x y → H.Reachable (proj x) (proj y) := by
            intro x y w
            induction w with
            | nil => exact Reachable.refl _
            | @cons x₁ x₂ x₃ hadj _ ih =>
                rcases x₁ with a₁ | ⟨a₁, i₁⟩ <;> rcases x₂ with a₂ | ⟨a₂, i₂⟩
                · exact (pathCorona_adj_inl_inl.mp hadj).reachable.trans ih
                · obtain ⟨rfl, _⟩ := pathCorona_adj_inl_inr.mp hadj
                  exact ih
                · obtain ⟨rfl, _⟩ := pathCorona_adj_inr_inl.mp hadj
                  exact ih
                · obtain ⟨rfl, _⟩ := pathCorona_adj_inr_inr.mp hadj
                  exact ih
          obtain ⟨w⟩ := hpc_tree.connected (.inl a) (.inl b)
          exact hreach w
        have hHacyc : H.IsAcyclic := by
          intro v c hc
          let f : H →g pathCorona H d :=
            ⟨.inl, fun h ↦ pathCorona_adj_inl_inl.mpr h⟩
          have hc_map : (c.map f).IsCycle := hc.map Sum.inl_injective
          exact hpc_tree.isAcyclic _ hc_map
        rw [isPathCoronaTree_iff]
        exact ⟨by omega, m, H, hm2, ⟨hHconn, hHacyc⟩, ⟨e⟩⟩
    · exact Or.inl hcard
  · rintro (hcard | hpc)
    · exact Or.inr (Or.inr hcard)
    · exact Or.inr (Or.inl (hpc.isBipartitePathCorona hd))

end ConjectureSection

end Papers.arxiv_2508_12804
