module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Xueliang Li, "On the local
   metric dimension of $K_5$-free graphs", arXiv:2507.13752, https://arxiv.org/abs/2507.13752.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13752.FiveProcesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Theorem: Local Metric Dimension of Connected `K_5`-Free Graphs (`ω(G) = 4`)

This module proves that the repaired five-process set `S` is a local adjacency resolving set
for every connected `K_5`-free finite graph `G` with at least `5` vertices, and deduces
Theorem `\ref{3th}` (`dim_l(G) ≤ ⌊(2 / 3) * n(G)⌋` for `ω(G) = 4`) as well as the `ω(G) ≤ 4`
resolution of Conjecture `\ref{con2}` from `DA18483R1.tex`.

## Main declarations

* `Papers.arxiv_2507_13752.xFinal_eq_empty`: under connectedness and `5 ≤ Fintype.card V`,
  every `K_4` copy in `d.packs 3` is consumed by Processes 1–3 (`XFinal = ∅`).
* `Papers.arxiv_2507_13752.repaired_isLocalAdjMetricGenerator`: the repaired set `S` is a
  local adjacency metric generator for `G`.
* `Papers.arxiv_2507_13752.localAdjMetricDim_le_two_thirds_of_cliqueFree_five`,
  `Papers.arxiv_2507_13752.localMetricDim_le_two_thirds_of_cliqueFree_five`.
* `Papers.arxiv_2507_13752.three_mul_localMetricDim_le_two_mul_card_of_cliqueNum_eq_four`,
  `Papers.arxiv_2507_13752.localMetricDim_le_two_thirds_of_cliqueNum_eq_four`
  (`Theorem \ref{3th}`).
* `Papers.arxiv_2507_13752.localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_four`,
  `Papers.arxiv_2507_13752.localMetricDim_le_cliqueConjectureBound_of_cliqueNum_le_four`
  (`Conjecture \ref{con2}` for `3 ≤ ω(G) ≤ 4`).

## Source correspondence

* `DA18483R1.tex:91-109, 360-362`: Theorem `\ref{3th}` (`dim_l(G) ≤ ⌊(2/3) n(G)⌋`) and
  positive resolution of Conjecture `\ref{con2}` for `ω(G) ≤ 4`.

## Formalization Notes

None (uses `IsRepairedFiveProcessResult`, omitting `V_7` from `(5.2)`).
-/

public section

namespace Papers.arxiv_2507_13752

open SimpleGraph

/-! ### 1. Leftover `K_4` exhaustion (`XFinal = ∅`) and level-ordered partition helpers -/

section Helpers

/-- Under connectedness and `5 ≤ Fintype.card V`, Processes 1–3 consume every `K_4` copy in
`d.packs 3`, so `XFinal = ∅`. -/
theorem xFinal_eq_empty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V) (hcf : G.CliqueFree 5)
    {d : GreedyDecomp G} {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) : XFinal = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro X hX
  have hX3 : X ∈ d.packs 3 := List.mem_toFinset.mp (hres.XFinal_subset hX)
  have hlt : (embVerts X).card < (Finset.univ : Finset V).card := by
    rw [card_embVerts, modelOrder_three, Finset.card_univ]; omega
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨a, ha, b, hb, hab⟩ := SimpleGraph.exists_adj_of_connected_of_nonempty G hconn
    ⟨X (0 : Fin 4), apply_mem_embVerts X (0 : Fin 4)⟩ hb₀
  obtain ⟨j, rfl⟩ := (mem_embVerts_iff X a).mp ha
  by_cases hb3 : b ∈ activeVerts d.packs 3
  · exact d.propIV hcf hX3 j (Finset.mem_sdiff.mpr ⟨hb3, hb⟩) hab
  · rcases d.mem_partition_unique b with ⟨⟨k, hbk, _⟩, _⟩ | ⟨_, hb6⟩
    · have hk2 : k.val ≤ 2 := by
        by_contra! hgt
        have hk_le : (3 : Fin 7) ≤ k.castSucc := by rw [Fin.le_def]; simp; omega
        exact hb3 (activeVerts_subset hk_le (d.unionVerts_subset k hbk))
      obtain ⟨H, hH, hbH⟩ := mem_unionVerts_iff.mp hbk
      exact hres.not_adj_of_mem_XFinal hk2 hH hX b hbH (X j) ha hab.symm
    · exact hb3 (activeVerts_subset (by decide : (3 : Fin 7) ≤ 6) hb6)

private noncomputable def vertLevel {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (v : V) : Fin 7 := by
  classical
  exact if h : ∃ k : Fin 6, v ∈ unionVerts (d.packs k) then (Classical.choose h).castSucc else 6

private lemma vertLevel_eq_castSucc {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {v : V} {k : Fin 6} (hv : vertLevel d v = k.castSucc) :
    v ∈ unionVerts (d.packs k) := by
  classical
  unfold vertLevel at hv
  split_ifs at hv with h
  · exact Fin.castSucc_injective 6 hv ▸ Classical.choose_spec h
  · exfalso
    have hval := congrArg Fin.val hv
    change 6 = k.val at hval
    omega

private lemma vertLevel_eq_last {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {v : V} (hv : vertLevel d v = 6) :
    v ∈ activeVerts d.packs 6 := by
  classical
  unfold vertLevel at hv
  split_ifs at hv with h
  · exfalso
    have hlt := (Classical.choose h).isLt
    have hval := congrArg Fin.val hv
    change (Classical.choose h).val = 6 at hval
    omega
  · rcases d.mem_partition_unique v with ⟨⟨k, hk, _⟩, _⟩ | ⟨_, hv6⟩
    · exact (h ⟨k, hk⟩).elim
    · exact hv6

private lemma activeVerts_of_vertLevel_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : GreedyDecomp G) {x y : V} {k : Fin 6}
    (hx : vertLevel d x = k.castSucc) (hxy : vertLevel d x ≤ vertLevel d y) :
    y ∈ activeVerts d.packs k.castSucc := by
  classical
  have hle : k.castSucc ≤ vertLevel d y := hx ▸ hxy
  unfold vertLevel at hle
  split_ifs at hle with h
  · exact activeVerts_subset hle (d.unionVerts_subset _ (Classical.choose_spec h))
  · rcases d.mem_partition_unique y with ⟨⟨j, hj, _⟩, _⟩ | ⟨_, hy6⟩
    · exact (h ⟨j, hj⟩).elim
    · exact activeVerts_subset (Fin.le_last k.castSucc) hy6

private lemma resolve_of_mem_S {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {w x y : V} (hwS : w ∈ S) (hwx : G.Adj w x) (hwy : ¬ G.Adj w y) :
    ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) :=
  ⟨w, hwS, by simp [hwx, hwy]⟩

private lemma card_four_insert_of_ne {V : Type*} [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

private lemma card_five_insert_of_ne {V : Type*} [DecidableEq V] {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset V).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
    card_four_insert_of_ne hbc hbd hbe hcd hce hde]

end Helpers

/-! ### 2. Per-level local adjacency resolution (`H_1` through `H_6`) -/

section PerLevelResolution

private lemma adj_H1_of_le_two {V : Type*} {G : SimpleGraph V} (H : graphH 0 ↪g G)
    {c d : Fin 5} (hcd : H c ≠ H d) (hle : c.val ≤ 2 ∨ d.val ≤ 2) :
    G.Adj (H c) (H d) := by
  have hne : c ≠ d := fun h ↦ hcd (congrArg (fun i : Fin 5 ↦ H i) h)
  refine H.map_adj_iff.mpr ?_
  rw [graphH_zero, graphH1_adj]
  refine ⟨hne, fun hs ↦ ?_⟩
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma adj_H2_of_ne_four {V : Type*} {G : SimpleGraph V} (H : graphH 1 ↪g G)
    {c d : Fin 5} (hcd : H c ≠ H d) (hc4 : c ≠ 4) (hd4 : d ≠ 4) :
    G.Adj (H c) (H d) := by
  have hne : c ≠ d := fun h ↦ hcd (congrArg (fun i : Fin 5 ↦ H i) h)
  refine H.map_adj_iff.mpr ?_
  rw [graphH_one, graphH2_adj]
  refine ⟨hne, ?_, ?_⟩ <;> intro hs <;>
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hc4 | exact absurd rfl hd4

private lemma adj_H3_of_ne_four {V : Type*} {G : SimpleGraph V} (H : graphH 2 ↪g G)
    {c d : Fin 5} (hcd : H c ≠ H d) (hc4 : c ≠ 4) (hd4 : d ≠ 4) :
    G.Adj (H c) (H d) := by
  have hne : c ≠ d := fun h ↦ hcd (congrArg (fun i : Fin 5 ↦ H i) h)
  refine H.map_adj_iff.mpr ?_
  rw [graphH_two, graphH3_adj]
  refine ⟨hne, ?_, ?_, ?_⟩ <;> intro hs <;>
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hc4 | exact absurd rfl hd4

private lemma resolve_of_sdiff_castSucc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S E : Finset V} {u : Fin 5 → V} (hu : Function.Injective u) (huE : ∀ i : Fin 5, u i ∈ E)
    {l : Fin 4} (hlS : E \ {u l.castSucc} ⊆ S) {a : Fin 5} {y : V}
    (hxS : u a ∉ S) (hyS : y ∉ S) (hadj : G.Adj (u a) y)
    (hadj_u : ∀ m : Fin 4, m ≠ l → G.Adj (u m.castSucc) (u l.castSucc))
    (hex : y ∉ E → G.Adj (u l.castSucc) y → ∃ m : Fin 4, m ≠ l ∧ ¬ G.Adj (u m.castSucc) y) :
    ∃ v ∈ S, (G.Adj v (u a) ↔ ¬ G.Adj v y) := by
  have hal : u a = u l.castSucc := by
    by_contra hne
    exact hxS (hlS (Finset.mem_sdiff.mpr ⟨huE a, fun h ↦ hne (Finset.mem_singleton.mp h)⟩))
  have hal' : a = l.castSucc := hu hal
  subst hal'
  have hyE : y ∉ E := fun hy ↦
    hyS (hlS (Finset.mem_sdiff.mpr ⟨hy, fun h ↦ hadj.ne' (Finset.mem_singleton.mp h)⟩))
  obtain ⟨m, hm, hnot⟩ := hex hyE hadj
  have hmS : u m.castSucc ∈ S := hlS (Finset.mem_sdiff.mpr
    ⟨huE m.castSucc, fun h ↦ hm (Fin.castSucc_injective 4 (hu (Finset.mem_singleton.mp h)))⟩)
  exact resolve_of_mem_S hmS (hadj_u m hm) hnot

private lemma resolve_of_cover_triple {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u : Fin 5 → V} (hu : Function.Injective u)
    {c₀ c₁ p d₀ d₁ : Fin 5} (hc01_ne : c₀ ≠ c₁) (hc0d0 : c₀ ≠ d₀) (hc0d1 : c₀ ≠ d₁)
    (hc1d0 : c₁ ≠ d₀) (hc1d1 : c₁ ≠ d₁)
    (hall : ∀ i : Fin 5, i = c₀ ∨ i = c₁ ∨ i = p ∨ i = d₀ ∨ i = d₁)
    (hcov : ({u c₀, u c₁, u p} : Finset V) ⊆ S)
    (hpd0 : G.Adj (u p) (u d₀)) (hpd1 : ¬ G.Adj (u p) (u d₁))
    (hc01 : G.Adj (u c₀) (u c₁))
    (hc0d0_adj : G.Adj (u c₀) (u d₀)) (hc0d1_adj : G.Adj (u c₀) (u d₁))
    (hc1d0_adj : G.Adj (u c₁) (u d₀)) (hc1d1_adj : G.Adj (u c₁) (u d₁))
    {a : Fin 5} {y : V} (hxS : u a ∉ S) (hyS : y ∉ S) (hadj : G.Adj (u a) y)
    (hno4 : (a = d₀ ∨ a = d₁) → y ∉ Set.range u → ¬ G.IsNClique 4 {u c₀, u c₁, u a, y}) :
    ∃ v ∈ S, (G.Adj v (u a) ↔ ¬ G.Adj v y) := by
  have ha_mem : ∀ i : Fin 5, u i ∉ S → i = d₀ ∨ i = d₁ := by
    intro i hiS
    rcases hall i with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hcov (by simp)) hiS
    · exact absurd (hcov (by simp)) hiS
    · exact absurd (hcov (by simp)) hiS
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ha : a = d₀ ∨ a = d₁ := ha_mem a hxS
  by_cases hy : ∃ b : Fin 5, u b = y
  · obtain ⟨b, rfl⟩ := hy
    have hb := ha_mem b hyS
    refine ⟨u p, hcov (by simp), ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hadj.ne rfl).elim
    · exact iff_of_true hpd0 hpd1
    · exact iff_of_false hpd1 (not_not.mpr hpd0)
    · exact (hadj.ne rfl).elim
  · have hnot_both : ¬ (G.Adj (u c₀) y ∧ G.Adj (u c₁) y) := by
      rintro ⟨h0y, h1y⟩
      refine hno4 ha hy ⟨?_, ?_⟩
      · intro v hv w hw hvw
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hv hw
        have hca : G.Adj (u c₀) (u a) := by
          rcases ha with rfl | rfl <;> [exact hc0d0_adj; exact hc0d1_adj]
        have hda : G.Adj (u c₁) (u a) := by
          rcases ha with rfl | rfl <;> [exact hc1d0_adj; exact hc1d1_adj]
        rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
        · exact (hvw rfl).elim
        · exact hc01
        · exact hca
        · exact h0y
        · exact hc01.symm
        · exact (hvw rfl).elim
        · exact hda
        · exact h1y
        · exact hca.symm
        · exact hda.symm
        · exact (hvw rfl).elim
        · exact hadj
        · exact h0y.symm
        · exact h1y.symm
        · exact hadj.symm
        · exact (hvw rfl).elim
      · have hac0 : c₀ ≠ a := by rcases ha with rfl | rfl <;> [exact hc0d0; exact hc0d1]
        have hac1 : c₁ ≠ a := by rcases ha with rfl | rfl <;> [exact hc1d0; exact hc1d1]
        exact card_four_insert_of_ne (hu.ne hc01_ne) (hu.ne hac0) (fun h ↦ hy ⟨c₀, h⟩)
          (hu.ne hac1) (fun h ↦ hy ⟨c₁, h⟩) (fun h ↦ hy ⟨a, h⟩)
    rcases not_and_or.mp hnot_both with h0n | h1n
    · refine resolve_of_mem_S (hcov (by simp)) ?_ h0n
      rcases ha with rfl | rfl <;> [exact hc0d0_adj; exact hc0d1_adj]
    · refine resolve_of_mem_S (hcov (by simp)) ?_ h1n
      rcases ha with rfl | rfl <;> [exact hc1d0_adj; exact hc1d1_adj]

private lemma resolve_H1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {S : Finset V}
    {XFinal : Finset (graphH 3 ↪g G)} (hres : IsRepairedFiveProcessResult d S XFinal)
    {H : graphH 0 ↪g G} (hH : H ∈ d.packs 0) {x y : V} (hx : x ∈ embVerts H)
    (hxS : x ∉ S) (hyS : y ∉ S) (hadj : G.Adj x y) :
    ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 5, H a = x := (mem_embVerts_iff H x).mp hx
  rcases hres.cover_H1 H hH with h012 | ⟨l, hlS⟩
  · have ha34 : a = 3 ∨ a = 4 := by
      fin_cases a <;>
        [exact absurd (h012 (by simp)) hxS; exact absurd (h012 (by simp)) hxS;
         exact absurd (h012 (by simp)) hxS; exact Or.inl rfl; exact Or.inr rfl]
    have hy : y ∉ embVerts H := by
      intro hyE
      obtain ⟨b, rfl⟩ : ∃ b : Fin 5, H b = y := (mem_embVerts_iff H y).mp hyE
      have hb34 : b = 3 ∨ b = 4 := by
        fin_cases b <;>
          [exact absurd (h012 (by simp)) hyS; exact absurd (h012 (by simp)) hyS;
           exact absurd (h012 (by simp)) hyS; exact Or.inl rfl; exact Or.inr rfl]
      have hbad : graphH1.Adj a b := by
        have h' := H.map_adj_iff.mp hadj
        rwa [graphH_zero] at h'
      rw [graphH1_adj] at hbad
      rcases ha34 with rfl | rfl <;> rcases hb34 with rfl | rfl <;> simp_all
    have hy_ne : ∀ c : Fin 5, H c ≠ y := fun c hc ↦ hy (hc ▸ apply_mem_embVerts H c)
    have hex_not : ∃ i ∈ ({0, 1, 2} : Finset (Fin 5)), ¬ G.Adj (H i) y := by
      by_contra! hall
      have h0y : G.Adj (H (0 : Fin 5)) y := hall 0 (by simp)
      have h1y : G.Adj (H (1 : Fin 5)) y := hall 1 (by simp)
      have h2y : G.Adj (H (2 : Fin 5)) y := hall 2 (by simp)
      have ha012 : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2 := by rcases ha34 with rfl | rfl <;> decide
      have hadj01 : G.Adj (H (0 : Fin 5)) (H (1 : Fin 5)) :=
        adj_H1_of_le_two H (H.injective.ne (by decide : (0 : Fin 5) ≠ 1)) (Or.inl (by decide))
      have hadj02 : G.Adj (H (0 : Fin 5)) (H (2 : Fin 5)) :=
        adj_H1_of_le_two H (H.injective.ne (by decide : (0 : Fin 5) ≠ 2)) (Or.inl (by decide))
      have hadj12 : G.Adj (H (1 : Fin 5)) (H (2 : Fin 5)) :=
        adj_H1_of_le_two H (H.injective.ne (by decide : (1 : Fin 5) ≠ 2)) (Or.inl (by decide))
      have hadj0a : G.Adj (H (0 : Fin 5)) (H a) :=
        adj_H1_of_le_two H (H.injective.ne ha012.1.symm) (Or.inl (by decide))
      have hadj1a : G.Adj (H (1 : Fin 5)) (H a) :=
        adj_H1_of_le_two H (H.injective.ne ha012.2.1.symm) (Or.inl (by decide))
      have hadj2a : G.Adj (H (2 : Fin 5)) (H a) :=
        adj_H1_of_le_two H (H.injective.ne ha012.2.2.symm) (Or.inl (by decide))
      have hclq : G.IsNClique 5 {H (0 : Fin 5), H (1 : Fin 5), H (2 : Fin 5), H a, y} := by
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl | rfl | rfl | rfl <;>
            rcases hv with rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact (huv rfl).elim
            | exact hadj01 | exact hadj01.symm | exact hadj02 | exact hadj02.symm
            | exact hadj12 | exact hadj12.symm | exact hadj0a | exact hadj0a.symm
            | exact hadj1a | exact hadj1a.symm | exact hadj2a | exact hadj2a.symm
            | exact h0y | exact h0y.symm | exact h1y | exact h1y.symm
            | exact h2y | exact h2y.symm | exact hadj | exact hadj.symm
        · exact card_five_insert_of_ne
            (H.injective.ne (by decide : (0 : Fin 5) ≠ 1))
            (H.injective.ne (by decide : (0 : Fin 5) ≠ 2))
            (H.injective.ne ha012.1.symm) (hy_ne 0)
            (H.injective.ne (by decide : (1 : Fin 5) ≠ 2))
            (H.injective.ne ha012.2.1.symm) (hy_ne 1)
            (H.injective.ne ha012.2.2.symm) (hy_ne 2) (hy_ne a)
      exact d.propI hcf H hH a (by rcases ha34 with rfl | rfl <;> simp) y hy hclq
    obtain ⟨i, hi, hnot⟩ := hex_not
    have hiS : H i ∈ S := h012 (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> simp)
    have hi_le : i.val ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    have hia : H i ≠ H a := H.injective.ne (fun h ↦ by
      rcases ha34 with rfl | rfl <;> subst h <;> exact absurd hi_le (by decide))
    exact resolve_of_mem_S hiS (adj_H1_of_le_two H hia (Or.inl hi_le)) hnot
  · by_cases hl4 : l.val < 4
    · let l₀ : Fin 4 := ⟨l.val, hl4⟩
      have hl₀_eq : l₀.castSucc = l := Fin.ext rfl
      rw [← hl₀_eq] at hlS
      exact resolve_of_sdiff_castSucc H.injective (fun i ↦ apply_mem_embVerts H i) hlS
        hxS hyS hadj (fun m hm ↦ adj_H1_of_le_two H
          (H.injective.ne (fun h ↦ hm (Fin.castSucc_injective 4 h)))
          (by have : m.val ≠ l₀.val := fun h ↦ hm (Fin.ext h); change m.val ≤ 2 ∨ l₀.val ≤ 2
              omega))
        (fun hyE hadj' ↦ exists_not_adj_H1_castSucc_of_notMem hcf H l₀ hyE hadj')
    · have hl_eq : l = (4 : Fin 5) := Fin.ext (by omega)
      subst hl_eq
      have ha4 : a = 4 := by
        by_contra hne
        exact hxS (hlS (Finset.mem_sdiff.mpr
          ⟨apply_mem_embVerts H a, fun h ↦ hne (H.injective (Finset.mem_singleton.mp h))⟩))
      subst ha4
      have hy : y ∉ embVerts H := fun hyE ↦
        hyS (hlS (Finset.mem_sdiff.mpr ⟨hyE, fun h ↦ hadj.ne' (Finset.mem_singleton.mp h)⟩))
      obtain ⟨m, hnot⟩ := exists_not_adj_H1_four_of_notMem hcf H hy hadj
      have hmS : H m.castSucc.castSucc ∈ S := hlS (Finset.mem_sdiff.mpr
        ⟨apply_mem_embVerts H _, fun h ↦ by
          have := congrArg Fin.val (H.injective (Finset.mem_singleton.mp h))
          change m.val = 4 at this; omega⟩)
      have hne_H : H m.castSucc.castSucc ≠ H (4 : Fin 5) :=
        H.injective.ne (Fin.ne_of_val_ne (by change m.val ≠ 4; omega))
      exact resolve_of_mem_S hmS
        (adj_H1_of_le_two H hne_H (Or.inl (by change m.val ≤ 2; omega))) hnot

private lemma resolve_H2 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {S : Finset V}
    {XFinal : Finset (graphH 3 ↪g G)} (hres : IsRepairedFiveProcessResult d S XFinal)
    {H : graphH 1 ↪g G} (hH : H ∈ d.packs 1) {x y : V} (hx : x ∈ embVerts H)
    (hxS : x ∉ S) (hyS : y ∉ S) (hadj : G.Adj x y) (hy1 : y ∈ activeVerts d.packs 1) :
    ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 5, H a = x := (mem_embVerts_iff H x).mp hx
  rcases hres.cover_H2 H hH with h034 | ⟨l, hlS⟩
  · refine resolve_of_cover_triple H.injective (c₀ := 0) (c₁ := 3) (p := 4) (d₀ := 1) (d₁ := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i ↦ by fin_cases i <;> tauto) h034
      (H.map_adj_iff.mpr (by rw [graphH_one, graphH2_adj]; decide))
      (fun h ↦ absurd (H.map_adj_iff.mp h) (by rw [graphH_one, graphH2_adj]; decide))
      (adj_H2_of_ne_four H (H.injective.ne (by decide : (0 : Fin 5) ≠ 3)) (by decide) (by decide))
      (adj_H2_of_ne_four H (H.injective.ne (by decide : (0 : Fin 5) ≠ 1)) (by decide) (by decide))
      (adj_H2_of_ne_four H (H.injective.ne (by decide : (0 : Fin 5) ≠ 2)) (by decide) (by decide))
      (adj_H2_of_ne_four H (H.injective.ne (by decide : (3 : Fin 5) ≠ 1)) (by decide) (by decide))
      (adj_H2_of_ne_four H (H.injective.ne (by decide : (3 : Fin 5) ≠ 2)) (by decide) (by decide))
      hxS hyS hadj (fun ha hy_range hclq ↦ ?_)
    have hy : y ∉ embVerts H := fun hyE ↦ by
      obtain ⟨b, rfl⟩ : ∃ b : Fin 5, H b = y := (mem_embVerts_iff H y).mp hyE
      exact hy_range ⟨b, rfl⟩
    exact d.propII hcf hH (by rcases ha with rfl | rfl <;> simp)
      (Finset.mem_sdiff.mpr ⟨hy1, hy⟩) hclq
  · exact resolve_of_sdiff_castSucc H.injective (fun i ↦ apply_mem_embVerts H i) hlS
      hxS hyS hadj (fun m hm ↦ adj_H2_of_ne_four H
        (H.injective.ne (fun h ↦ hm (Fin.castSucc_injective 4 h)))
        (Fin.castSucc_lt_last m).ne (Fin.castSucc_lt_last l).ne)
      (fun hyE hadj' ↦ exists_not_adj_H2_castSucc_of_notMem hcf H l hyE hadj')

private lemma resolve_H3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hcf : G.CliqueFree 5) {S : Finset V}
    {XFinal : Finset (graphH 3 ↪g G)} (hres : IsRepairedFiveProcessResult d S XFinal)
    {H : graphH 2 ↪g G} (hH : H ∈ d.packs 2) {x y : V} (hx : x ∈ embVerts H)
    (hxS : x ∉ S) (hyS : y ∉ S) (hadj : G.Adj x y) (hy2 : y ∈ activeVerts d.packs 2) :
    ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 5, H a = x := (mem_embVerts_iff H x).mp hx
  rcases hres.cover_H3 H hH with h234 | ⟨l, hlS⟩
  · refine resolve_of_cover_triple H.injective (c₀ := 2) (c₁ := 3) (p := 4) (d₀ := 0) (d₁ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i ↦ by fin_cases i <;> tauto) h234
      (H.map_adj_iff.mpr (by rw [graphH_two, graphH3_adj]; decide))
      (fun h ↦ absurd (H.map_adj_iff.mp h) (by rw [graphH_two, graphH3_adj]; decide))
      (adj_H3_of_ne_four H (H.injective.ne (by decide : (2 : Fin 5) ≠ 3)) (by decide) (by decide))
      (adj_H3_of_ne_four H (H.injective.ne (by decide : (2 : Fin 5) ≠ 0)) (by decide) (by decide))
      (adj_H3_of_ne_four H (H.injective.ne (by decide : (2 : Fin 5) ≠ 1)) (by decide) (by decide))
      (adj_H3_of_ne_four H (H.injective.ne (by decide : (3 : Fin 5) ≠ 0)) (by decide) (by decide))
      (adj_H3_of_ne_four H (H.injective.ne (by decide : (3 : Fin 5) ≠ 1)) (by decide) (by decide))
      hxS hyS hadj (fun ha hy_range hclq ↦ ?_)
    have hy : y ∉ embVerts H := fun hyE ↦ by
      obtain ⟨b, rfl⟩ : ∃ b : Fin 5, H b = y := (mem_embVerts_iff H y).mp hyE
      exact hy_range ⟨b, rfl⟩
    exact d.propIII hcf hH (by rcases ha with rfl | rfl <;> simp)
      (Finset.mem_sdiff.mpr ⟨hy2, hy⟩) hclq
  · exact resolve_of_sdiff_castSucc H.injective (fun i ↦ apply_mem_embVerts H i) hlS
      hxS hyS hadj (fun m hm ↦ adj_H3_of_ne_four H
        (H.injective.ne (fun h ↦ hm (Fin.castSucc_injective 4 h)))
        (Fin.castSucc_lt_last m).ne (Fin.castSucc_lt_last l).ne)
      (fun hyE hadj' ↦ exists_not_adj_H3_castSucc_of_notMem hcf H l hyE hadj')

private lemma resolve_H4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    (hcf : G.CliqueFree 5) {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) {H : graphH 3 ↪g G} (hH : H ∈ d.packs 3)
    {x y : V} (hx : x ∈ embVerts H) (hxS : x ∉ S) (hyS : y ∉ S) (hadj : G.Adj x y)
    (hy3 : y ∈ activeVerts d.packs 3) :
    ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
  by_cases hy : y ∈ embVerts H
  · have hXemp := xFinal_eq_empty hconn hcard hcf hres
    have hcons : H ∈ (d.packs 3).toFinset \ XFinal :=
      Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hH, hXemp ▸ Finset.notMem_empty H⟩
    obtain ⟨x₁, _, x₂, _, _, hsubS, h, hhS, _, hiff⟩ := hres.cover_H4_consumed H hcons
    have hx12 : x = x₁ ∨ x = x₂ := by
      by_contra hno; push Not at hno
      exact hxS (hsubS (Finset.mem_sdiff.mpr ⟨hx, by simp [hno.1, hno.2]⟩))
    have hy12 : y = x₁ ∨ y = x₂ := by
      by_contra hno; push Not at hno
      exact hyS (hsubS (Finset.mem_sdiff.mpr ⟨hy, by simp [hno.1, hno.2]⟩))
    rcases hx12 with rfl | rfl <;> rcases hy12 with rfl | rfl
    · exact (hadj.ne rfl).elim
    · exact ⟨h, hhS, hiff⟩
    · exact ⟨h, hhS, by tauto⟩
    · exact (hadj.ne rfl).elim
  · obtain ⟨a, rfl⟩ := (mem_embVerts_iff H x).mp hx
    exact (d.propIV hcf hH a (Finset.mem_sdiff.mpr ⟨hy3, hy⟩) hadj).elim

private lemma resolve_H5 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) {H : graphH 4 ↪g G} (hH : H ∈ d.packs 4)
    {x y : V} (hx : x ∈ embVerts H) (hxS : x ∉ S) (hyS : y ∉ S) (hadj : G.Adj x y)
    (hy4 : y ∈ activeVerts d.packs 4) :
    ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
  have ⟨h0S, h1S⟩ := hres.cover_H5 H hH
  obtain ⟨a, rfl⟩ : ∃ a : Fin 3, H a = x := (mem_embVerts_iff H x).mp hx
  have ha2 : a = 2 := by fin_cases a <;> [exact absurd h0S hxS; exact absurd h1S hxS; rfl]
  subst ha2
  by_cases hy : y ∈ embVerts H
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 3, H b = y := (mem_embVerts_iff H y).mp hy
    have hb2 : b = 2 := by fin_cases b <;> [exact absurd h0S hyS; exact absurd h1S hyS; rfl]
    subst hb2; exact (hadj.ne rfl).elim
  · have hy_sdiff : y ∈ activeVerts d.packs 4 \ embVerts H := Finset.mem_sdiff.mpr ⟨hy4, hy⟩
    have hnot_both : ¬ (G.Adj (H (0 : Fin 3)) y ∧ G.Adj (H (1 : Fin 3)) y) := by
      rintro ⟨h0y, h1y⟩
      refine d.propVI hH hy_sdiff ⟨?_, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          mem_embVerts_iff] at hu hv
        rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
        · exact (huv rfl).elim
        · fin_cases j <;> [exact h0y.symm; exact h1y.symm; exact hadj.symm]
        · fin_cases i <;> [exact h0y; exact h1y; exact hadj]
        · refine H.map_adj_iff.mpr ?_; rw [graphH_four]
          let i' : Fin 3 := i; let j' : Fin 3 := j
          exact (graphH5_adj i' j').mpr fun h ↦ huv (congrArg H h)
      · rw [Finset.card_insert_of_notMem hy, card_embVerts, modelOrder_four]
    have h02 : G.Adj (H (0 : Fin 3)) (H (2 : Fin 3)) :=
      H.map_adj_iff.mpr (by rw [graphH_four, graphH5_adj]; decide)
    have h12 : G.Adj (H (1 : Fin 3)) (H (2 : Fin 3)) :=
      H.map_adj_iff.mpr (by rw [graphH_four, graphH5_adj]; decide)
    rcases not_and_or.mp hnot_both with h0n | h1n
    · exact resolve_of_mem_S h0S h02 h0n
    · exact resolve_of_mem_S h1S h12 h1n

private lemma resolve_H6 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : GreedyDecomp G) {S : Finset V} {XFinal : Finset (graphH 3 ↪g G)}
    (hres : IsRepairedFiveProcessResult d S XFinal) {H : graphH 5 ↪g G} (hH : H ∈ d.packs 5)
    {x y : V} (hx : x ∈ embVerts H) (hxS : x ∉ S) (hyS : y ∉ S) (hadj : G.Adj x y)
    (hy5 : y ∈ activeVerts d.packs 5) :
    ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
  have h0S := hres.cover_H6 H hH
  obtain ⟨a, rfl⟩ : ∃ a : Fin 2, H a = x := (mem_embVerts_iff H x).mp hx
  have ha1 : a = 1 := by fin_cases a <;> [exact absurd h0S hxS; rfl]
  subst ha1
  by_cases hy : y ∈ embVerts H
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, H b = y := (mem_embVerts_iff H y).mp hy
    have hb1 : b = 1 := by fin_cases b <;> [exact absurd h0S hyS; rfl]
    subst hb1; exact (hadj.ne rfl).elim
  · have hy_sdiff : y ∈ activeVerts d.packs 5 \ embVerts H := Finset.mem_sdiff.mpr ⟨hy5, hy⟩
    have h0n : ¬ G.Adj (H (0 : Fin 2)) y := by
      intro h0y
      refine d.propVII hH hy_sdiff ⟨?_, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          mem_embVerts_iff] at hu hv
        rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
        · exact (huv rfl).elim
        · fin_cases j <;> [exact h0y.symm; exact hadj.symm]
        · fin_cases i <;> [exact h0y; exact hadj]
        · refine H.map_adj_iff.mpr ?_; rw [graphH_five]
          let i' : Fin 2 := i; let j' : Fin 2 := j
          exact (graphH6_adj i' j').mpr fun h ↦ huv (congrArg H h)
      · rw [Finset.card_insert_of_notMem hy, card_embVerts, modelOrder_five]
    have h01 : G.Adj (H (0 : Fin 2)) (H (1 : Fin 2)) :=
      H.map_adj_iff.mpr (by rw [graphH_five, graphH6_adj]; decide)
    exact resolve_of_mem_S h0S h01 h0n

end PerLevelResolution

/-! ### 3. Local adjacency resolving set and Theorem `\ref{3th}` -/

section MainTheorems

/-- Every repaired five-process result `S` is a local adjacency metric generator for `G`
(`DA18483R1.tex:362`). -/
theorem repaired_isLocalAdjMetricGenerator {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    (hcf : G.CliqueFree 5) {d : GreedyDecomp G} {S : Finset V}
    {XFinal : Finset (graphH 3 ↪g G)} (hres : IsRepairedFiveProcessResult d S XFinal) :
    G.IsLocalAdjMetricGenerator (S : Set V) := by
  rw [isLocalAdjMetricGenerator_def]
  have hle : ∀ ⦃x y : V⦄, x ∉ S → y ∉ S → G.Adj x y → vertLevel d x ≤ vertLevel d y →
      ∃ v ∈ S, (G.Adj v x ↔ ¬ G.Adj v y) := by
    intro x y hxS hyS hadj hxy
    generalize hkx : vertLevel d x = kx
    fin_cases kx <;> dsimp at hkx
    · obtain ⟨H, hH, hx⟩ := mem_unionVerts_iff.mp (vertLevel_eq_castSucc d (k := 0) hkx)
      exact resolve_H1 d hcf hres hH hx hxS hyS hadj
    · obtain ⟨H, hH, hx⟩ := mem_unionVerts_iff.mp (vertLevel_eq_castSucc d (k := 1) hkx)
      exact resolve_H2 d hcf hres hH hx hxS hyS hadj
        (activeVerts_of_vertLevel_le d (k := 1) hkx hxy)
    · obtain ⟨H, hH, hx⟩ := mem_unionVerts_iff.mp (vertLevel_eq_castSucc d (k := 2) hkx)
      exact resolve_H3 d hcf hres hH hx hxS hyS hadj
        (activeVerts_of_vertLevel_le d (k := 2) hkx hxy)
    · obtain ⟨H, hH, hx⟩ := mem_unionVerts_iff.mp (vertLevel_eq_castSucc d (k := 3) hkx)
      exact resolve_H4 d hconn hcard hcf hres hH hx hxS hyS hadj
        (activeVerts_of_vertLevel_le d (k := 3) hkx hxy)
    · obtain ⟨H, hH, hx⟩ := mem_unionVerts_iff.mp (vertLevel_eq_castSucc d (k := 4) hkx)
      exact resolve_H5 d hres hH hx hxS hyS hadj
        (activeVerts_of_vertLevel_le d (k := 4) hkx hxy)
    · obtain ⟨H, hH, hx⟩ := mem_unionVerts_iff.mp (vertLevel_eq_castSucc d (k := 5) hkx)
      exact resolve_H6 d hres hH hx hxS hyS hadj
        (activeVerts_of_vertLevel_le d (k := 5) hkx hxy)
    · have h6y : vertLevel d y = 6 := Fin.eq_last_of_not_lt (by rw [hkx] at hxy; omega)
      exact (d.adj_v7_false (vertLevel_eq_last d hkx) (vertLevel_eq_last d h6y) hadj).elim
  intro x y hx hy hadj
  rcases le_total (vertLevel d x) (vertLevel d y) with hxy | hyx
  · exact hle hx hy hadj hxy
  · obtain ⟨v, hvS, hiff⟩ := hle hy hx hadj.symm hyx
    exact ⟨v, hvS, by tauto⟩

/-- Local adjacency metric dimension bound `G.localAdjMetricDim ≤ (2 * |V|) / 3` for every
connected `K_5`-free graph with at least `5` vertices. -/
theorem localAdjMetricDim_le_two_thirds_of_cliqueFree_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    (hcf : G.CliqueFree 5) :
    G.localAdjMetricDim ≤ (2 * Fintype.card V) / 3 := by
  classical
  obtain ⟨d⟩ := exists_greedyDecomp G
  obtain ⟨S, XFinal, hres⟩ := exists_repairedFiveProcessResult d hcf
  have hgen := repaired_isLocalAdjMetricGenerator hconn hcard hcf hres
  have hdim := localAdjMetricDim_le_of_isLocalAdjMetricGenerator hgen
  have h3 := hres.three_mul_card_le_two_mul_card
  omega

/-- Local metric dimension bound `G.localMetricDim ≤ (2 * |V|) / 3` for every connected
`K_5`-free graph with at least `5` vertices. -/
theorem localMetricDim_le_two_thirds_of_cliqueFree_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    (hcf : G.CliqueFree 5) :
    G.localMetricDim ≤ (2 * Fintype.card V) / 3 :=
  G.localMetricDim_le_localAdjMetricDim.trans
    (localAdjMetricDim_le_two_thirds_of_cliqueFree_five G hconn hcard hcf)

private lemma cliqueFree_five_of_cliqueNum_eq_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hω : G.cliqueNum = 4) : G.CliqueFree 5 := by
  intro s hs
  have h5 := hs.card_eq
  have hle := hs.isClique.card_le_cliqueNum
  omega

/-- Cleared-denominator natural-number bound `3 * G.localMetricDim ≤ 2 * |V|` when `ω(G) = 4`
and `|V| ≥ 5`. -/
theorem three_mul_localMetricDim_le_two_mul_card_of_cliqueNum_eq_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    (hω : G.cliqueNum = 4) :
    3 * G.localMetricDim ≤ 2 * Fintype.card V := by
  have hle := localMetricDim_le_two_thirds_of_cliqueFree_five G hconn hcard
    (cliqueFree_five_of_cliqueNum_eq_four hω)
  omega

/-- Every connected finite graph `G` of order `n(G) ≥ 5` with `G.cliqueNum = 4` satisfies
`G.localMetricDim ≤ Nat.floor ((2 / 3 : ℝ) * (Fintype.card V : ℝ))`. -/
theorem localMetricDim_le_two_thirds_of_cliqueNum_eq_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    (hω : G.cliqueNum = 4) :
    G.localMetricDim ≤ Nat.floor ((2 / 3 : ℝ) * (Fintype.card V : ℝ)) := by
  have h3 := three_mul_localMetricDim_le_two_mul_card_of_cliqueNum_eq_four G hconn hcard hω
  rw [Nat.le_floor_iff (by positivity)]
  have h3r : (3 : ℝ) * (G.localMetricDim : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast h3
  linarith

/-- Positive resolution of the clique-number local metric dimension conjecture when
`G.cliqueNum = 4` and `5 ≤ Fintype.card V`. -/
theorem localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    (hω : G.cliqueNum = 4) :
    (G.localMetricDim : ℝ) ≤
      (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ) := by
  rw [localMetricDim_le_cliqueRatio_iff_nat G (by omega), hω]
  exact three_mul_localMetricDim_le_two_mul_card_of_cliqueNum_eq_four G hconn hcard hω

/-- Resolution of the clique-number local metric dimension conjecture for `3 ≤ G.cliqueNum ≤ 4`
and `G.cliqueNum + 1 ≤ Fintype.card V`: combines the `ω(G) = 3` bound with the `ω(G) = 4`
upper bound `2 * n(G) / 3`. -/
theorem localMetricDim_le_cliqueConjectureBound_of_cliqueNum_le_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hω3 : 3 ≤ G.cliqueNum)
    (hω4 : G.cliqueNum ≤ 4) (hcard : G.cliqueNum + 1 ≤ Fintype.card V) :
    (G.localMetricDim : ℝ) ≤
      (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ) := by
  have h34 : G.cliqueNum = 3 ∨ G.cliqueNum = 4 := by omega
  rcases h34 with h3 | h4
  · exact localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_three G hconn (by omega) h3
  · exact localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_four G hconn (by omega) h4

end MainTheorems

end Papers.arxiv_2507_13752
