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

public import Papers.arxiv_2508_12804.BipartitePartition

/-!
# Exact $d$-Distance Domination Values for $P_d$-Coronas, Double Stars, and Ma–Chen Steps

Formalization of Proposition `prop:extremal-bipartite-graphs-value-gamma_d^1` and the exact
domination-number identities for $K_2$, double stars $D_{m, n}$, and the Ma–Chen recursive step
`maChenStep` used in Theorem `thm:extremal-trees-gamma_1^1` of Csilla Bujtás, Vesna Iršič
Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `distDomNum_pathCorona_and_indepDistDomNum`: $\gamma_d(H \circ P_d) = \gamma_d^1(H \circ P_d) =
  |V(H)|$ for every finite graph $H$ and $d \ge 1$.
- `extremal_bipartite_graphs_value_indepDistDomNum`:
  $(d + 1) \gamma_d^1(G) = |V(G)|$ for $G \in \mathcal{B}_d$
  (`prop:extremal-bipartite-graphs-value-gamma_d^1`).
- `pathCoronaTree_domNum_eq`: exact $\gamma_d$ and $\gamma_d^1$ for $T \in \mathcal{T}_d$.
- `indepDistDomNum_doubleStar`: $\gamma_1^1(D_{m, n}) = 1 + \min(m, n)$ for $m, n \ge 1$.
- `isMaChenFin_doubleStar_same`: balanced double stars $D_{m, m}$ belong to $\zeta_1$.
- `indepDistDomNum_maChenStep_eq`: $\gamma_1^1(\mathrm{maChenStep}(T, v, t)) = \gamma_1^1(T) + t$
  when $v$ is a support vertex of the tree $T$ and $t \ge 1$.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

private lemma eq_or_adj_of_edist_le_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≤ 1) : u = v ∨ G.Adj u v := by
  have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
  have hlen : w.length ≤ 1 := by exact_mod_cast (hw.symm ▸ h)
  cases w with
  | nil => exact Or.inl rfl
  | @cons _ b _ hab q =>
      cases q with
      | nil => exact Or.inr hab
      | cons _ _ => simp at hlen

/-! ### 1. Exact $\gamma_d^1$ Value on $P_d$-Coronas -/

section PathCoronaValues

private lemma walk_pathCorona_inl_to_inr {V : Type*} (H : SimpleGraph V) {d : ℕ} (u : V)
    (i : Fin d) :
    ∃ w : (pathCorona H d).Walk (.inl u) (.inr (u, i)), w.length = i.val + 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = i.val := ⟨i.val, rfl⟩
  induction m generalizing i with
  | zero =>
      have hi0 : i.val = 0 := hm.symm
      exact ⟨Walk.cons (pathCorona_adj_inl_inr.mpr ⟨rfl, hi0⟩) Walk.nil, by simp [hi0]⟩
  | succ m' ih =>
      have hi_lt : m' < d := by omega
      let i' : Fin d := ⟨m', hi_lt⟩
      obtain ⟨w', hw'⟩ := ih i' rfl
      have hadj : (pathCorona H d).Adj (.inr (u, i')) (.inr (u, i)) :=
        pathCorona_adj_inr_inr.mpr ⟨rfl, pathGraph_adj.mpr (Or.inl (by dsimp [i']; omega))⟩
      exact ⟨w'.concat hadj, by rw [Walk.length_concat, hw']; dsimp [i']; omega⟩

private lemma walk_pathCorona_inr_le_last {V : Type*} (H : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d)
    (u : V) (i : Fin d) :
    (pathCorona H d).edist (.inr (u, i)) (.inr (u, ⟨d - 1, by omega⟩)) ≤ d := by
  have hadj : ∀ m : ℕ, (hm : m < d) →
      ∃ w : (pathCorona H d).Walk (.inr (u, ⟨m, hm⟩)) (.inr (u, ⟨d - 1, by omega⟩)),
        w.length = d - 1 - m := by
    intro m hm
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = d - 1 - m := ⟨d - 1 - m, rfl⟩
    induction t generalizing m with
    | zero =>
        have hmeq : m = d - 1 := by omega
        subst hmeq
        exact ⟨Walk.nil, by simp⟩
    | succ t' ih =>
        have hm1 : m + 1 < d := by omega
        obtain ⟨w', hw'⟩ := ih (m + 1) hm1 (by omega)
        have hstep : (pathCorona H d).Adj (.inr (u, ⟨m, hm⟩)) (.inr (u, ⟨m + 1, hm1⟩)) :=
          pathCorona_adj_inr_inr.mpr ⟨rfl, pathGraph_adj.mpr (Or.inl rfl)⟩
        exact ⟨Walk.cons hstep w', by simp [hw']; omega⟩
  obtain ⟨w, hw⟩ := hadj i.val i.isLt
  have hle : (pathCorona H d).edist (.inr (u, i)) (.inr (u, ⟨d - 1, by omega⟩)) ≤ w.length := by
    simpa using (pathCorona H d).edist_le w
  exact hle.trans (Nat.cast_le.mpr (by omega))

private lemma walk_pathCorona_last_inv {V : Type*} (H : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d)
    (u : V) :
    ∀ (len : ℕ), len ≤ d →
      ∀ {y : V ⊕ (V × Fin d)} (w : (pathCorona H d).Walk y (.inr (u, ⟨d - 1, by omega⟩))),
        w.length = len →
        (y = .inl u ∧ len = d) ∨ (∃ j : Fin d, y = .inr (u, j) ∧ d - 1 ≤ len + j.val)
  | 0, _, _, w, hw => by
      cases w with
      | nil => exact Or.inr ⟨⟨d - 1, by omega⟩, rfl, by simp⟩
      | cons _ _ => simp at hw
  | len + 1, hlen, y, w, hw => by
      cases w with
      | nil => simp at hw
      | @cons _ z _ hyz w' =>
          have hw' : w'.length = len := by simpa using hw
          rcases walk_pathCorona_last_inv H hd u len (by omega) w' hw' with
            ⟨_, _⟩ | ⟨j, rfl, hbound⟩
          · omega
          · rcases y with v | ⟨v, i⟩
            · obtain ⟨rfl, hj0⟩ := pathCorona_adj_inl_inr.mp hyz
              rw [hj0, add_zero] at hbound
              exact Or.inl ⟨rfl, by omega⟩
            · obtain ⟨rfl, hij⟩ := pathCorona_adj_inr_inr.mp hyz
              rw [pathGraph_adj] at hij
              exact Or.inr ⟨i, rfl, by omega⟩

private lemma mem_block_of_edist_pathCorona_last {V : Type*} (H : SimpleGraph V) {d : ℕ}
    (hd : 1 ≤ d) (u : V) {x : V ⊕ (V × Fin d)}
    (hx : (pathCorona H d).edist (.inr (u, ⟨d - 1, by omega⟩)) x ≤ d) :
    x = .inl u ∨ ∃ i : Fin d, x = .inr (u, i) := by
  have hne_top : (pathCorona H d).edist (.inr (u, ⟨d - 1, by omega⟩)) x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top d) hx
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne_top
  have hq_le : q.length ≤ d := Nat.cast_le.mp (hq.symm ▸ hx)
  rcases walk_pathCorona_last_inv H hd u q.reverse.length (by simpa using hq_le)
      q.reverse rfl with ⟨rfl, _⟩ | ⟨j, rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, rfl⟩

/-- For any finite graph $H$ and $d \ge 1$, the $P_d$-corona $H \circ P_d$ satisfies
$\gamma_d(H \circ P_d) = \gamma_d^1(H \circ P_d) = |V(H)|$. -/
theorem distDomNum_pathCorona_and_indepDistDomNum {V : Type*} [Fintype V] (H : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) :
    (pathCorona H d).distDomNum d = Fintype.card V ∧
      (pathCorona H d).indepDistDomNum d = Fintype.card V := by
  classical
  let last : Fin d := ⟨d - 1, by omega⟩
  let S : Finset (V ⊕ (V × Fin d)) := Finset.univ.image fun u : V ↦ .inr (u, last)
  have hind : (pathCorona H d).IsIndepSet (S : Set _) := by
    rintro x hx y hy hne hadj
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨rfl, hij⟩ := pathCorona_adj_inr_inr.mp hadj
    exact (pathGraph d).ne_of_adj hij rfl
  have hdom : (pathCorona H d).IsDistDominatingSet d (S : Set _) := by
    intro v
    rcases v with u | ⟨u, i⟩
    · obtain ⟨w, hw⟩ := walk_pathCorona_inl_to_inr H u last
      refine ⟨.inr (u, last), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        ?_⟩
      exact ((pathCorona H d).edist_le w).trans (Nat.cast_le.mpr (by omega))
    · refine ⟨.inr (u, last), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        ?_⟩
      exact walk_pathCorona_inr_le_last H hd u i
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun u v h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
      Finset.card_univ]
  have hupper : (pathCorona H d).indepDistDomNum d ≤ Fintype.card V :=
    (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq hScard
  have hlower : Fintype.card V ≤ (pathCorona H d).distDomNum d := by
    obtain ⟨D, hD, hcard⟩ := (pathCorona H d).exists_isDistDominatingSet_card_eq_distDomNum d
    rw [← hcard]
    let B : V → Finset (V ⊕ (V × Fin d)) := fun u ↦
      D.filter fun x ↦ x = .inl u ∨ ∃ i : Fin d, x = .inr (u, i)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) B := by
      intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxu hxv
      simp only [Finset.mem_filter, B] at hxu hxv
      rcases hxu.2 with rfl | ⟨i, rfl⟩ <;> rcases hxv.2 with h | ⟨j, h⟩ <;> simp_all
    have hpos : ∀ u : V, 1 ≤ (B u).card := fun u ↦ by
      obtain ⟨x, hxD, hdx⟩ := hD (.inr (u, last))
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxD,
        mem_block_of_edist_pathCorona_last H hd u hdx⟩⟩
    calc Fintype.card V = ∑ _u : V, 1 := by simp
      _ ≤ ∑ u : V, (B u).card := Finset.sum_le_sum fun u _ ↦ hpos u
      _ = (Finset.univ.biUnion B).card :=
          (Finset.card_biUnion
            (fun a _ b _ h ↦ hdisj (Finset.mem_univ a) (Finset.mem_univ b) h)).symm
      _ ≤ D.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ D)
  have hmid := (pathCorona H d).distDomNum_le_indepDistDomNum_of_pos hd
  exact ⟨by omega, by omega⟩

/-- **Proposition 3.1 (`prop:extremal-bipartite-graphs-value-gamma_d^1`)**: If $G \in \mathcal{B}_d$
is of order $n$, then $(d + 1) \gamma_d^1(G) = n$ (so $\gamma_d^1(G) = \frac{n}{d + 1}$). -/
theorem extremal_bipartite_graphs_value_indepDistDomNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hG : IsBipartitePathCorona G d) :
    (d + 1) * G.indepDistDomNum d = Fintype.card V := by
  rw [isBipartitePathCorona_iff] at hG
  obtain ⟨hd, m, H, _, ⟨e⟩⟩ := hG
  have h1 : G.indepDistDomNum d = (pathCorona H d).indepDistDomNum d := e.indepDistDomNum_eq d
  have h2 : (pathCorona H d).indepDistDomNum d = m := by
    simpa using (distDomNum_pathCorona_and_indepDistDomNum H (by omega : 1 ≤ d)).2
  have hcard : Fintype.card V = (d + 1) * m := by
    calc Fintype.card V = Fintype.card (Fin m ⊕ (Fin m × Fin d)) := Fintype.card_congr e.toEquiv
      _ = (d + 1) * m := by simpa using card_pathCorona (V := Fin m) d
  rw [h1, h2, hcard]

/-- Division form of `extremal_bipartite_graphs_value_indepDistDomNum`:
for $G \in \mathcal{B}_d$, $\gamma_d^1(G) = |V(G)| / (d + 1)$. -/
theorem extremal_bipartite_graphs_value_indepDistDomNum_div {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hG : IsBipartitePathCorona G d) :
    G.indepDistDomNum d = Fintype.card V / (d + 1) := by
  have hd : 0 < d + 1 := Nat.succ_pos d
  rw [← extremal_bipartite_graphs_value_indepDistDomNum hG, Nat.mul_div_right _ hd]

/-- Exact $\gamma_d(T) = \gamma_d^1(T) = |V(T)| / (d + 1)$ for every tree $T \in \mathcal{T}_d$
($d \ge 1$). -/
theorem pathCoronaTree_domNum_eq {V : Type*} [Fintype V] {T : SimpleGraph V} {d : ℕ}
    (hT : IsPathCoronaTree T d) :
    (d + 1) * T.distDomNum d = Fintype.card V ∧
      (d + 1) * T.indepDistDomNum d = Fintype.card V := by
  rw [isPathCoronaTree_iff] at hT
  obtain ⟨hd, m, H, _, _, ⟨e⟩⟩ := hT
  have hval := distDomNum_pathCorona_and_indepDistDomNum H hd
  have hcard : Fintype.card V = (d + 1) * m := by
    calc Fintype.card V = Fintype.card (Fin m ⊕ (Fin m × Fin d)) := Fintype.card_congr e.toEquiv
      _ = (d + 1) * m := by simpa using card_pathCorona (V := Fin m) d
  rw [e.distDomNum_eq d, e.indepDistDomNum_eq d, hval.1, hval.2]
  simp [hcard]

end PathCoronaValues

/-! ### 2. Exact Values for $K_2$, Double Stars, and `maChenStep` -/

section MaChenStepValue

/-- $\gamma_1^1(K_2) = 1$. -/
theorem indepDistDomNum_pathGraph_two : (pathGraph 2).indepDistDomNum 1 = 1 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 2) := {0}
    have hind : (pathGraph 2).IsIndepSet (S : Set (Fin 2)) := by
      intro x hx y hy hne _
      simp_all [S]
    have hdom : (pathGraph 2).IsDistDominatingSet 1 (S : Set (Fin 2)) := by
      intro v
      fin_cases v
      · exact ⟨0, by simp [S], by simp⟩
      · exact ⟨0, by simp [S], (edist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inr rfl))).le⟩
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
      (Finset.card_singleton (0 : Fin 2))
  · exact (pathGraph 2).one_le_distDomNum_of_nonempty 1 |>.trans
      ((pathGraph 2).distDomNum_le_indepDistDomNum_of_pos le_rfl)

/-- For $m, n \ge 1$, the double star $D_{m, n}$ satisfies $\gamma_1^1(D_{m, n}) = 1 + \min(m, n)$.
-/
theorem indepDistDomNum_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (doubleStar m n).indepDistDomNum 1 = 1 + min m n := by
  classical
  refine le_antisymm ?_ ?_
  · have hle_n : (doubleStar m n).indepDistDomNum 1 ≤ 1 + n := by
      let S : Finset (Option (Fin m) ⊕ Option (Fin n)) :=
        insert (.inl none) (Finset.univ.image fun j : Fin n ↦ .inr (some j))
      have hind : (doubleStar m n).IsIndepSet (S : Set _) := by
        intro x hx y hy hne hadj
        simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_insert_iff, Set.mem_range, S] at hx hy
        rcases hx with rfl | ⟨j₁, rfl⟩ <;> rcases hy with rfl | ⟨j₂, rfl⟩
        · exact hne rfl
        · simp [doubleStar_adj_inl_inr] at hadj
        · simp [doubleStar_adj_inr_inl] at hadj
        · simp [doubleStar_adj_inr_inr] at hadj
      have hdom : (doubleStar m n).IsDistDominatingSet 1 (S : Set _) := by
        intro x
        rcases x with (_ | i) | (_ | j)
        · exact ⟨.inl none, by simp [S], by simp⟩
        · refine ⟨.inl none, by simp [S], (edist_eq_one_iff_adj.mpr ?_).le⟩
          simp [doubleStar_adj_inl_inl]
        · let j₀ : Fin n := ⟨0, hn⟩
          refine ⟨.inr (some j₀), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), (edist_eq_one_iff_adj.mpr ?_).le⟩
          simp [doubleStar_adj_inr_inr]
        · refine ⟨.inr (some j), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by simp⟩
      have hcard : S.card = 1 + n := by
        have hnot : (Sum.inl none : Option (Fin m) ⊕ Option (Fin n)) ∉
            Finset.univ.image fun j : Fin n ↦ .inr (some j) := by simp
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin, add_comm]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq hcard
    have hle_m : (doubleStar m n).indepDistDomNum 1 ≤ 1 + m := by
      let S : Finset (Option (Fin m) ⊕ Option (Fin n)) :=
        insert (.inr none) (Finset.univ.image fun i : Fin m ↦ .inl (some i))
      have hind : (doubleStar m n).IsIndepSet (S : Set _) := by
        intro x hx y hy hne hadj
        simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_insert_iff, Set.mem_range, S] at hx hy
        rcases hx with rfl | ⟨i₁, rfl⟩ <;> rcases hy with rfl | ⟨i₂, rfl⟩
        · exact hne rfl
        · simp [doubleStar_adj_inr_inl] at hadj
        · simp [doubleStar_adj_inl_inr] at hadj
        · simp [doubleStar_adj_inl_inl] at hadj
      have hdom : (doubleStar m n).IsDistDominatingSet 1 (S : Set _) := by
        intro x
        rcases x with (_ | i) | (_ | j)
        · let i₀ : Fin m := ⟨0, hm⟩
          refine ⟨.inl (some i₀), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), (edist_eq_one_iff_adj.mpr ?_).le⟩
          simp [doubleStar_adj_inl_inl]
        · refine ⟨.inl (some i), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by simp⟩
        · exact ⟨.inr none, by simp [S], by simp⟩
        · refine ⟨.inr none, by simp [S], (edist_eq_one_iff_adj.mpr ?_).le⟩
          simp [doubleStar_adj_inr_inr]
      have hcard : S.card = 1 + m := by
        have hnot : (Sum.inr none : Option (Fin m) ⊕ Option (Fin n)) ∉
            Finset.univ.image fun i : Fin m ↦ .inl (some i) := by simp
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin, add_comm]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq hcard
    omega
  · obtain ⟨D, hD, hcard⟩ :=
      (doubleStar m n).exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos le_rfl
    rw [← hcard]
    by_cases hl : (.inl none : Option (Fin m) ⊕ Option (Fin n)) ∈ D
    · have hr : (.inr none : Option (Fin m) ⊕ Option (Fin n)) ∉ D := fun hr ↦
        hD.isIndepSet hl hr (by simp) (doubleStar_adj_inl_inr.mpr ⟨rfl, rfl⟩)
      have hjs : ∀ j : Fin n, (.inr (some j) : Option (Fin m) ⊕ Option (Fin n)) ∈ D := by
        intro j
        obtain ⟨u, huD, hdu⟩ := hD.isDistDominatingSet (.inr (some j))
        rcases eq_or_adj_of_edist_le_one hdu with rfl | hadj
        · exact huD
        · have heq : u = .inr none := by
            rcases u with (_ | i) | (_ | j')
            · simp at hadj
            · simp at hadj
            · rfl
            · simp [doubleStar_adj_inr_inr] at hadj
          exact absurd (heq ▸ huD) hr
      let S : Finset (Option (Fin m) ⊕ Option (Fin n)) :=
        insert (.inl none) (Finset.univ.image fun j : Fin n ↦ .inr (some j))
      have hsub : S ⊆ D := Finset.insert_subset_iff.mpr
        ⟨hl, Finset.image_subset_iff.mpr fun j _ ↦ hjs j⟩
      have hS : S.card = 1 + n := by
        have hnot : (Sum.inl none : Option (Fin m) ⊕ Option (Fin n)) ∉
            Finset.univ.image fun j : Fin n ↦ .inr (some j) := by simp
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin, add_comm]
      have hle : 1 + n ≤ D.card := hS ▸ Finset.card_le_card hsub
      omega
    · have his : ∀ i : Fin m, (.inl (some i) : Option (Fin m) ⊕ Option (Fin n)) ∈ D := by
        intro i
        obtain ⟨u, huD, hdu⟩ := hD.isDistDominatingSet (.inl (some i))
        rcases eq_or_adj_of_edist_le_one hdu with rfl | hadj
        · exact huD
        · have heq : u = .inl none := by
            rcases u with (_ | i') | (_ | j)
            · rfl
            · simp [doubleStar_adj_inl_inl] at hadj
            · simp at hadj
            · simp at hadj
          exact absurd (heq ▸ huD) hl
      let j₀ : Fin n := ⟨0, hn⟩
      obtain ⟨u, huD, hdu⟩ := hD.isDistDominatingSet (.inr (some j₀))
      have hu_inr : ∃ y : Option (Fin n), u = .inr y := by
        rcases eq_or_adj_of_edist_le_one hdu with rfl | hadj
        · exact ⟨some j₀, rfl⟩
        · rcases u with (_ | i) | (_ | j')
          · simp at hadj
          · simp at hadj
          · exact ⟨none, rfl⟩
          · exact ⟨some j', rfl⟩
      obtain ⟨y, rfl⟩ := hu_inr
      let S : Finset (Option (Fin m) ⊕ Option (Fin n)) :=
        insert (.inr y) (Finset.univ.image fun i : Fin m ↦ .inl (some i))
      have hsub : S ⊆ D := Finset.insert_subset_iff.mpr
        ⟨huD, Finset.image_subset_iff.mpr fun i _ ↦ his i⟩
      have hS : S.card = 1 + m := by
        have hnot : (Sum.inr y : Option (Fin m) ⊕ Option (Fin n)) ∉
            Finset.univ.image fun i : Fin m ↦ .inl (some i) := by simp
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin, add_comm]
      have hle : 1 + m ≤ D.card := hS ▸ Finset.card_le_card hsub
      omega

/-- Every balanced double star $D_{m, m}$ ($m \ge 1$) belongs to $\zeta_1$
(`isMaChenTree_doubleStar_same`). -/
theorem isMaChenTree_doubleStar_same {m : ℕ} (hm : 1 ≤ m) :
    IsMaChenTree (doubleStar m m) := by
  let e : doubleStar m m ≃g maChenStep (pathGraph 2) 0 m :=
    { toFun := fun
        | .inl none => .inl 0
        | .inl (some i) =>
            if h : i.val = 0 then .inl 1 else .inr (.inl ⟨i.val - 1, by omega⟩)
        | .inr none => .inr (.inr none)
        | .inr (some j) => .inr (.inr (some j))
      invFun := fun
        | .inl 0 => .inl none
        | .inl 1 => .inl (some ⟨0, hm⟩)
        | .inr (.inl j) => .inl (some ⟨j.val + 1, by omega⟩)
        | .inr (.inr none) => .inr none
        | .inr (.inr (some k)) => .inr (some k)
      left_inv := fun x ↦ by
        rcases x with (_ | i) | (_ | j)
        · rfl
        · dsimp only
          split_ifs with h
          · exact congrArg Sum.inl (congrArg some (Fin.ext h.symm))
          · exact congrArg Sum.inl (congrArg some (Fin.ext (by dsimp; omega)))
        · rfl
        · rfl
      right_inv := fun y ↦ by
        rcases y with ⟨a, ha⟩ | (j | (_ | k))
        · match a, ha with
          | 0, _ => rfl
          | 1, _ => simp
          | _ + 2, ha => omega
        · dsimp only
          simp
        · rfl
        · rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with (_ | i₁) | (_ | j₁) <;> rcases y with (_ | i₂) | (_ | j₂)
        · simp
        · by_cases h₂ : i₂.val = 0 <;> simp [h₂, doubleStar_adj_inl_inl, pathGraph_adj]
        · simp [doubleStar_adj_inl_inr]
        · simp [doubleStar_adj_inl_inr]
        · by_cases h₁ : i₁.val = 0 <;> simp [h₁, doubleStar_adj_inl_inl, pathGraph_adj]
        · by_cases h₁ : i₁.val = 0 <;> by_cases h₂ : i₂.val = 0 <;>
            simp [h₁, h₂, doubleStar_adj_inl_inl]
        · by_cases h₁ : i₁.val = 0 <;> simp [h₁, doubleStar_adj_inl_inr]
        · by_cases h₁ : i₁.val = 0 <;> simp [h₁, doubleStar_adj_inl_inr]
        · simp [doubleStar_adj_inr_inl]
        · by_cases h₂ : i₂.val = 0 <;> simp [h₂, doubleStar_adj_inr_inl]
        · simp
        · simp [doubleStar_adj_inr_inr]
        · simp [doubleStar_adj_inr_inl]
        · by_cases h₂ : i₂.val = 0 <;> simp [h₂, doubleStar_adj_inr_inl]
        · simp [doubleStar_adj_inr_inr]
        · simp [doubleStar_adj_inr_inr] }
  have hv0 : (pathGraph 2).IsSupportVertex 0 := by
    rw [isSupportVertex_iff]
    refine ⟨1, pathGraph_adj.mpr (Or.inl rfl), ⟨0, pathGraph_adj.mpr (Or.inr rfl), fun w hw ↦ ?_⟩⟩
    fin_cases w <;> simp_all [pathGraph_adj]
  have hbase : IsMaChenTree (pathGraph 2) :=
    isMaChenTree_of_maChenFin (IsMaChenFin.base ⟨Iso.refl⟩)
  exact (iso_isMaChenTree_iff e).mpr (isMaChenTree_maChenStep hbase hv0 hm)

/-- Adding a Ma–Chen step at a support vertex `v` of a finite graph increases $\gamma_1^1$ by
exactly `t`. -/
theorem indepDistDomNum_maChenStep_eq {W : Type*} [Finite W] {T : SimpleGraph W}
    {v : W} (hv : T.IsSupportVertex v) {t : ℕ} (ht : 1 ≤ t) :
    (maChenStep T v t).indepDistDomNum 1 = T.indepDistDomNum 1 + t := by
  classical
  have : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · obtain ⟨D', hD', hcard'⟩ :=
      T.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos le_rfl
    by_cases hvD : v ∈ D'
    · let S : Finset (W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) :=
        D'.image Sum.inl ∪ Finset.univ.image fun k : Fin t ↦ .inr (.inr (some k))
      have hind : (maChenStep T v t).IsIndepSet (S : Set _) := by
        intro x hx y hy hne hadj
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_range, S] at hx hy
        rcases hx with ⟨a, ha, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨k₂, rfl⟩
        · exact hD'.isIndepSet ha hb (fun h ↦ hne (congrArg Sum.inl h))
            (maChenStep_adj_inl_inl.mp hadj)
        · exact maChenStep_adj_inl_some a k₂ hadj
        · exact maChenStep_adj_some_inl k₁ b hadj
        · exact maChenStep_adj_some_some k₁ k₂ hadj
      have hdom : (maChenStep T v t).IsDistDominatingSet 1 (S : Set _) := by
        intro x
        rcases x with a | (j | (_ | k))
        · obtain ⟨b, hbD, hab⟩ := hD'.isDistDominatingSet a
          refine ⟨.inl b, Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hbD)), ?_⟩
          rcases eq_or_adj_of_edist_le_one hab with rfl | hadj
          · simp
          · exact (edist_eq_one_iff_adj.mpr (maChenStep_adj_inl_inl.mpr hadj)).le
        · refine ⟨.inl v, Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hvD)), (edist_eq_one_iff_adj.mpr ?_).le⟩
          exact maChenStep_adj_inr_inl_inl.mpr rfl
        · refine ⟨.inl v, Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hvD)), (edist_eq_one_iff_adj.mpr ?_).le⟩
          exact maChenStep_adj_center_inl.mpr rfl
        · exact ⟨.inr (.inr (some k)), Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by simp⟩
      have hdisj : Disjoint (D'.image Sum.inl)
          (Finset.univ.image fun k : Fin t ↦
            (Sum.inr (Sum.inr (some k)) : W ⊕ (Fin (t - 1) ⊕ Option (Fin t)))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1
        obtain ⟨_, heq⟩ := hx2
        cases heq
      have hScard : S.card = D'.card + t := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
        (hScard.trans (by rw [hcard']))
    · let S : Finset (W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) :=
        D'.image Sum.inl ∪ insert (.inr (.inr none))
          (Finset.univ.image fun j : Fin (t - 1) ↦ .inr (.inl j))
      have hind : (maChenStep T v t).IsIndepSet (S : Set _) := by
        intro x hx y hy hne hadj
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_univ,
          Set.image_univ, Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff,
          Set.mem_range, S] at hx hy
        rcases hx with ⟨a, ha, rfl⟩ | rfl | ⟨j₁, rfl⟩ <;>
          rcases hy with ⟨b, hb, rfl⟩ | rfl | ⟨j₂, rfl⟩
        · exact hD'.isIndepSet ha hb (fun h ↦ hne (congrArg Sum.inl h))
            (maChenStep_adj_inl_inl.mp hadj)
        · obtain rfl : a = v := maChenStep_adj_inl_center.mp hadj
          exact hvD ha
        · obtain rfl : a = v := maChenStep_adj_inl_inr_inl.mp hadj
          exact hvD ha
        · obtain rfl : b = v := maChenStep_adj_center_inl.mp hadj
          exact hvD hb
        · exact maChenStep_adj_center_center hadj
        · exact maChenStep_adj_center_inr_inl j₂ hadj
        · obtain rfl : b = v := maChenStep_adj_inr_inl_inl.mp hadj
          exact hvD hb
        · exact maChenStep_adj_inr_inl_center j₁ hadj
        · exact maChenStep_adj_inr_inr_false j₁ j₂ hadj
      have hdom : (maChenStep T v t).IsDistDominatingSet 1 (S : Set _) := by
        intro x
        rcases x with a | (j | (_ | k))
        · obtain ⟨b, hbD, hab⟩ := hD'.isDistDominatingSet a
          refine ⟨.inl b, Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hbD)), ?_⟩
          rcases eq_or_adj_of_edist_le_one hab with rfl | hadj
          · simp
          · exact (edist_eq_one_iff_adj.mpr (maChenStep_adj_inl_inl.mpr hadj)).le
        · exact ⟨.inr (.inl j), Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), by simp⟩
        · exact ⟨.inr (.inr none), Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_insert_self _ _)), by simp⟩
        · refine ⟨.inr (.inr none), Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_insert_self _ _)), (edist_eq_one_iff_adj.mpr ?_).le⟩
          exact maChenStep_adj_some_center k
      have hdisj : Disjoint (D'.image Sum.inl)
          (insert (.inr (.inr none))
            (Finset.univ.image fun j : Fin (t - 1) ↦
              (Sum.inr (Sum.inl j) : W ⊕ (Fin (t - 1) ⊕ Option (Fin t))))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1
        rcases hx2 with heq | ⟨_, heq⟩ <;> cases heq
      have hScard : S.card = D'.card + t := by
        have hnot : (Sum.inr (.inr none) : W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) ∉
            Finset.univ.image fun j : Fin (t - 1) ↦ .inr (.inl j) := by simp
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin]
        omega
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
        (hScard.trans (by rw [hcard']))
  · obtain ⟨D, hD, hcard⟩ :=
      (maChenStep T v t).exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos le_rfl
    rw [← hcard]
    let D_W : Finset W := Finset.univ.filter fun w ↦ .inl w ∈ D
    let D_R : Finset (Fin (t - 1) ⊕ Option (Fin t)) := Finset.univ.filter fun r ↦ .inr r ∈ D
    have hD_eq : D = D_W.image Sum.inl ∪ D_R.image Sum.inr := by
      ext x
      rcases x with w | r <;> simp [D_W, D_R]
    have hdisj : Disjoint (D_W.image Sum.inl) (D_R.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, heq⟩ := hx2
      cases heq
    have hD_card : D.card = D_W.card + D_R.card := by
      rw [hD_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hDW_ind : T.IsIndepSet (D_W : Set W) := fun a ha b hb hne hab ↦ by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, D_W] at ha hb
      exact hD.isIndepSet ha hb (fun h ↦ hne (Sum.inl.inj h)) (maChenStep_adj_inl_inl.mpr hab)
    have hDW_dom : T.IsDistDominatingSet 1 (D_W : Set W) := fun w ↦ by
      by_cases hwv : w = v
      · subst hwv
        by_cases hvin : (.inl w : W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) ∈ D
        · exact ⟨w, by simpa [D_W] using hvin, by simp⟩
        · obtain ⟨w₀, hw₀_adj, hw₀_leaf⟩ := isSupportVertex_iff.mp hv
          have hw₀_ne : w₀ ≠ w := hw₀_adj.ne.symm
          have hw₀_in : (.inl w₀ : W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) ∈ D := by
            obtain ⟨z, hzD, hdz⟩ := hD.isDistDominatingSet (.inl w₀)
            rcases eq_or_adj_of_edist_le_one hdz with rfl | hadj
            · exact hzD
            · rcases z with b | (j | (_ | k))
              · have hb : b = w := hw₀_leaf.eq_of_adj (maChenStep_adj_inl_inl.mp hadj) hw₀_adj.symm
                exact absurd (hb ▸ hzD) hvin
              · simp only [maChenStep_adj_inl_inr_inl] at hadj; exact absurd hadj hw₀_ne
              · simp only [maChenStep_adj_inl_center] at hadj; exact absurd hadj hw₀_ne
              · simp at hadj
          exact ⟨w₀, by simpa [D_W] using hw₀_in, (edist_eq_one_iff_adj.mpr hw₀_adj).le⟩
      · obtain ⟨z, hzD, hdz⟩ := hD.isDistDominatingSet (.inl w)
        rcases eq_or_adj_of_edist_le_one hdz with rfl | hadj
        · exact ⟨w, by simpa [D_W] using hzD, by simp⟩
        · rcases z with b | (j | (_ | k))
          · exact ⟨b, by simpa [D_W] using hzD,
              (edist_eq_one_iff_adj.mpr (maChenStep_adj_inl_inl.mp hadj)).le⟩
          · simp only [maChenStep_adj_inl_inr_inl] at hadj; exact absurd hadj hwv
          · simp only [maChenStep_adj_inl_center] at hadj; exact absurd hadj hwv
          · simp at hadj
    have hDW_ge : T.indepDistDomNum 1 ≤ D_W.card :=
      indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hDW_ind, hDW_dom⟩
    have hDR_ge : t ≤ D_R.card := by
      by_cases hu : (.inr (.inr none) : W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) ∈ D
      · have hvin : (.inl v : W ⊕ (Fin (t - 1) ⊕ Option (Fin t))) ∉ D := fun hvin ↦
          hD.isIndepSet hvin hu (by simp) (maChenStep_adj_inl_center.mpr rfl)
        have hj_mem : ∀ j : Fin (t - 1), .inr (.inl j) ∈ D := by
          intro j
          obtain ⟨z, hzD, hdz⟩ := hD.isDistDominatingSet (.inr (.inl j))
          rcases eq_or_adj_of_edist_le_one hdz with rfl | hadj
          · exact hzD
          · rcases z with b | (j' | (_ | k))
            · simp only [maChenStep_adj_inr_inl_inl] at hadj
              exact absurd (hadj ▸ hzD) hvin
            · simp at hadj
            · simp at hadj
            · simp at hadj
        let S_R : Finset (Fin (t - 1) ⊕ Option (Fin t)) :=
          insert (.inr none) (Finset.univ.image Sum.inl)
        have hsub : S_R ⊆ D_R := Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hu⟩, Finset.image_subset_iff.mpr fun j _ ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_mem j⟩⟩
        have hSR_card : S_R.card = t := by
          have hnot : (Sum.inr none : Fin (t - 1) ⊕ Option (Fin t)) ∉
              Finset.univ.image Sum.inl := by simp
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_univ, Fintype.card_fin]
          omega
        exact hSR_card.symm.trans_le (Finset.card_le_card hsub)
      · have hk_mem : ∀ k : Fin t, .inr (.inr (some k)) ∈ D := by
          intro k
          obtain ⟨z, hzD, hdz⟩ := hD.isDistDominatingSet (.inr (.inr (some k)))
          rcases eq_or_adj_of_edist_le_one hdz with rfl | hadj
          · exact hzD
          · rcases z with b | (j' | (_ | k'))
            · simp at hadj
            · simp at hadj
            · exact absurd hzD hu
            · simp at hadj
        let S_R : Finset (Fin (t - 1) ⊕ Option (Fin t)) :=
          Finset.univ.image fun k : Fin t ↦ .inr (some k)
        have hsub : S_R ⊆ D_R := Finset.image_subset_iff.mpr fun k _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_mem k⟩
        have hSR_card : S_R.card = t := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
            Finset.card_univ, Fintype.card_fin]
        exact hSR_card.symm.trans_le (Finset.card_le_card hsub)
    omega

end MaChenStepValue

end Papers.arxiv_2508_12804
