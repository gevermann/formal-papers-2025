module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs
public import Papers.arxiv_2502_09052.Constructions

import Papers.arxiv_2502_09052.ConnectedFeasibility
import Papers.arxiv_2502_09052.GeneralBounds
import Papers.arxiv_2502_09052.ContainmentHelpers
import Papers.arxiv_2502_09052.SmallTreesExt
import Papers.arxiv_2502_09052.Spiders
import Papers.arxiv_2502_09052.Theorem11
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Bipartite Turán Numbers of Small Trees (Theorem 7)

This module formalizes Theorem 7 (1)–(4) of Caro, Patkós, and Tuza
(`arXiv:2502.09052`), proved under standard Lean axioms:

1. $\mathrm{ex}_{\mathrm{b,c}}(n, P_5) = \mathrm{ex}_{\mathrm{b,c}}(n, P_6) = 2n - 1$ for
   $n \ge 3$.
2. $\mathrm{ex}_{\mathrm{b,c}}(n, D_{2,2}) = \mathrm{ex}_{\mathrm{b}}(n, D_{2,2})$ for
   $3 \le n \le 5$ (namely $6, 9, 12$), and
   $\mathrm{ex}_{\mathrm{b,c}}(n, D_{2,2}) = 4n - 9$ for $n \ge 6$.
3. $\mathrm{ex}_{\mathrm{b,c}}(n, S_{3,1,1}) = 2n$ for $n \ge 4$.
4. $\mathrm{ex}_{\mathrm{b,c}}(n, S_{2,2,1}) = 2n$ for $n \ge 3$.

## Main declarations

- `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_pathGraph_six`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_pathGraph_five`: Theorem 7 (1).
- `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_three`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_four`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_five`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_of_le_five`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_of_ge_six`:
  Theorem 7 (2).
- `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_spiderLongStarLeaf_two`:
  Theorem 7 (3).
- `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_spiderTwoTwoOne`:
  Theorem 7 (4).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.2 &
Section 3, Theorem 7.

## Formalization Notes

None.
-/

public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Shared Walk, Cycle, and Small-Tree Embedding Helpers -/

section SharedConnectedHelpers

private lemma path6_isContained {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} (hnodup : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) : pathGraph 6 ⊑ G := by
  let f : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
  have hinj : Function.Injective f := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnodup
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨⟨⟨f, fun {i j} hadj ↦ ?_⟩, hinj⟩⟩
  fin_cases i <;> fin_cases j <;>
    simp_all [f, pathGraph_adj, h01.symm, h12.symm, h23.symm, h34.symm, h45.symm]

private def spiderTwoTwoOneEquivLocal :
    Option (Σ i : Fin 3, Fin (![2, 2, 1] i)) ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | none => .inl 0
    | some ⟨i, k⟩ =>
      if i.1 = 0 then (if k.1 = 0 then .inr 0 else .inl 1)
      else if i.1 = 1 then (if k.1 = 0 then .inr 1 else .inl 2)
      else .inr 2
  invFun
    | .inl 0 => none
    | .inl 1 => some ⟨0, ⟨1, by decide⟩⟩
    | .inl 2 => some ⟨1, ⟨1, by decide⟩⟩
    | .inr 0 => some ⟨0, ⟨0, by decide⟩⟩
    | .inr 1 => some ⟨1, ⟨0, by decide⟩⟩
    | .inr 2 => some ⟨2, ⟨0, by decide⟩⟩
  left_inv x := by
    rcases x with _ | ⟨i, k⟩
    · rfl
    · fin_cases i <;> fin_cases k <;> rfl
  right_inv y := by
    rcases y with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

private lemma spiderTwoTwoOne_adj_imp_local
    {u v : Option (Σ i : Fin 3, Fin (![2, 2, 1] i))} (h : spiderTwoTwoOne.Adj u v) :
    (u = none ∧ v = some ⟨0, ⟨0, by decide⟩⟩) ∨
    (v = none ∧ u = some ⟨0, ⟨0, by decide⟩⟩) ∨
    (u = some ⟨0, ⟨0, by decide⟩⟩ ∧ v = some ⟨0, ⟨1, by decide⟩⟩) ∨
    (v = some ⟨0, ⟨0, by decide⟩⟩ ∧ u = some ⟨0, ⟨1, by decide⟩⟩) ∨
    (u = none ∧ v = some ⟨1, ⟨0, by decide⟩⟩) ∨
    (v = none ∧ u = some ⟨1, ⟨0, by decide⟩⟩) ∨
    (u = some ⟨1, ⟨0, by decide⟩⟩ ∧ v = some ⟨1, ⟨1, by decide⟩⟩) ∨
    (v = some ⟨1, ⟨0, by decide⟩⟩ ∧ u = some ⟨1, ⟨1, by decide⟩⟩) ∨
    (u = none ∧ v = some ⟨2, ⟨0, by decide⟩⟩) ∨
    (v = none ∧ u = some ⟨2, ⟨0, by decide⟩⟩) := by
  rcases u with _ | ⟨⟨i₁, hi₁⟩, ⟨k₁, hk₁⟩⟩ <;> rcases v with _ | ⟨⟨i₂, hi₂⟩, ⟨k₂, hk₂⟩⟩
  · exact absurd h (SimpleGraph.irrefl _)
  · rw [spiderGraph_adj_none_some] at h; dsimp only at h hi₂ hk₂; subst h
    interval_cases i₂ <;> simp
  · rw [spiderGraph_adj_some_none] at h; dsimp only at h hi₁ hk₁; subst h
    interval_cases i₁ <;> simp
  · rw [spiderGraph_adj_some_some] at h
    obtain ⟨hi_eq, hk_eq⟩ := h
    have hi : i₁ = i₂ := congrArg Fin.val hi_eq
    subst hi; dsimp only at hk₁ hk₂ hk_eq
    interval_cases i₁ <;> simp at hk₁ hk₂
    · interval_cases k₁ <;> interval_cases k₂ <;> simp at hk_eq ⊢
    · interval_cases k₁ <;> interval_cases k₂ <;> simp at hk_eq ⊢
    · omega

private lemma spiderTwoTwoOne_isContained_local {V : Type*} {G : SimpleGraph V}
    {c a₁ a₂ b₁ b₂ d₁ : V} (hnodup : [c, a₁, a₂, b₁, b₂, d₁].Nodup)
    (hca1 : G.Adj c a₁) (ha12 : G.Adj a₁ a₂) (hcb1 : G.Adj c b₁)
    (hb12 : G.Adj b₁ b₂) (hcd1 : G.Adj c d₁) : spiderTwoTwoOne ⊑ G := by
  let arr : Fin 3 ⊕ Fin 3 → V
    | .inl 0 => c | .inr 0 => a₁ | .inl 1 => a₂
    | .inr 1 => b₁ | .inl 2 => b₂ | .inr 2 => d₁
  have harr_inj : Function.Injective arr := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnodup
    intro x y h; rcases x with i | j <;> rcases y with i' | j'
    · fin_cases i <;> fin_cases i' <;> simp_all [arr]
    · fin_cases i <;> fin_cases j' <;> simp_all [arr]
    · fin_cases j <;> fin_cases i' <;> simp_all [arr]
    · fin_cases j <;> fin_cases j' <;> simp_all [arr]
  refine ⟨⟨⟨arr ∘ spiderTwoTwoOneEquivLocal, fun {u v} hadj ↦ ?_⟩,
    harr_inj.comp spiderTwoTwoOneEquivLocal.injective⟩⟩
  rcases spiderTwoTwoOne_adj_imp_local hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hca1, hca1.symm, ha12, ha12.symm, hcb1, hcb1.symm, hb12, hb12.symm, hcd1, hcd1.symm]

private lemma walk_isLeft_iff_even_length {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {u v : Fin a ⊕ Fin b} (p : G.Walk u v) : (u.isLeft = v.isLeft) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons u y v hadj p' ih =>
    have hside := side_ne_of_le_completeBipartiteGraph h_le hadj
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    rcases u with _ | _ <;> rcases y with _ | _ <;> rcases v with _ | _ <;> simp_all

private lemma isCycle_even_four_le {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {u : Fin a ⊕ Fin b} {p : G.Walk u u} (hp : p.IsCycle) :
    Even p.length ∧ 4 ≤ p.length := by
  have heven : Even p.length := (walk_isLeft_iff_even_length h_le p).mp rfl
  have h3 : 3 ≤ p.length := hp.three_le_length
  obtain ⟨k, hk⟩ := heven
  refine ⟨⟨k, hk⟩, by omega⟩

private lemma mem_support_rotate_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u : V} {p : G.Walk v v} (hp : p.IsCycle) (hu : u ∈ p.support) (w : V) :
    w ∈ (p.rotate u hu).support ↔ w ∈ p.support := by
  have h1 : w ∈ p.support ↔ w ∈ p.support.tail :=
    ⟨fun hw ↦ ((Walk.mem_support_iff p).mp hw).elim
      (fun h ↦ h ▸ p.end_mem_tail_support hp.not_nil) id,
     List.mem_of_mem_tail⟩
  have hrot : (p.rotate u hu).IsCycle := hp.rotate hu
  have h2 : w ∈ (p.rotate u hu).support ↔ w ∈ (p.rotate u hu).support.tail :=
    ⟨fun hw ↦ ((Walk.mem_support_iff (p.rotate u hu)).mp hw).elim
      (fun h ↦ h ▸ (p.rotate u hu).end_mem_tail_support hrot.not_nil) id,
     List.mem_of_mem_tail⟩
  rw [h1, h2, (Walk.support_rotate p u hu).mem_iff]

private lemma exists_isPath_to_finset {V : Type*} {G : SimpleGraph V}
    (h_conn : G.Connected) {s : Finset V} (hs : s.Nonempty) {w : V} (hw : w ∉ s) :
    ∃ x ∈ s, ∃ q : G.Walk w x, q.IsPath ∧ 1 ≤ q.length ∧
      ∀ z ∈ q.support, z ∈ s → z = x := by
  classical
  obtain ⟨u₀, hu₀⟩ := hs
  obtain ⟨p, hp⟩ := h_conn.exists_isPath w u₀
  have hne : {x ∈ s | x ∈ p.support}.Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, Walk.end_mem_support p⟩⟩
  obtain ⟨x, hx_s, hx_supp, hx_first⟩ :=
    Walk.exists_mem_support_forall_mem_support_imp_eq s hne
  let q := p.takeUntil x hx_supp
  have hq : q.IsPath := hp.takeUntil hx_supp
  have hwx : w ≠ x := fun h ↦ hw (h ▸ hx_s)
  have hlen : 1 ≤ q.length := Nat.pos_of_ne_zero fun h0 ↦
    hwx (Walk.length_eq_zero_iff.mp h0).eq
  exact ⟨x, hx_s, q, hq, hlen, fun z hz hzs ↦ hx_first z hzs hz⟩

private lemma isPath_getVert_ne_end {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi : i < p.length) :
    p.getVert i ≠ v := by
  intro h
  have heq := hp.getVert_injOn (by simp; omega) (by simp) (h.trans (Walk.getVert_length p).symm)
  omega

private lemma isPath_rev_getVert_notMem {V : Type*} {G : SimpleGraph V} {w z : V}
    {S : Finset V} {q : G.Walk w z} (hq : q.IsPath)
    (hq_first : ∀ t ∈ q.support, t ∈ S → t = z)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ q.length) : q.reverse.getVert k ∉ S := fun hkS ↦ by
  have hqr : q.reverse.IsPath := (Walk.isPath_reverse_iff q).mpr hq
  have hsupp : q.reverse.getVert k ∈ q.support := by simpa using q.reverse.getVert_mem_support k
  have h0 : q.reverse.getVert k = q.reverse.getVert 0 :=
    (hq_first _ hsupp hkS).trans q.reverse.getVert_zero.symm
  have hle : q.reverse.length = q.length := Walk.length_reverse q
  have := hqr.getVert_injOn (by simp; omega) (by simp) h0
  omega

private lemma cycle_length_eq_four_canon {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {v₀ : Fin n ⊕ Fin n} {p : G.Walk v₀ v₀} (hp : p.IsCycle) (hlen : p.length = 4) :
    ∃ a₀ a₁ b₀ b₁ : Fin n, a₀ ≠ a₁ ∧ b₀ ≠ b₁ ∧
      G.Adj (.inl a₀) (.inr b₀) ∧ G.Adj (.inl a₁) (.inr b₀) ∧
      G.Adj (.inl a₁) (.inr b₁) ∧ G.Adj (.inl a₀) (.inr b₁) ∧
      (∀ e ∈ p.edges, ∃ a ∈ ({a₀, a₁} : Finset (Fin n)),
        ∃ b ∈ ({b₀, b₁} : Finset (Fin n)), e = s(.inl a, .inr b)) ∧
      (∀ a ∈ ({a₀, a₁} : Finset (Fin n)), ∀ b ∈ ({b₀, b₁} : Finset (Fin n)),
        s(.inl a, .inr b) ∈ p.edges) := by
  classical
  have hrot : ∃ u : Fin n, ∃ q : G.Walk (.inl u) (.inl u),
      q.IsCycle ∧ q.length = 4 ∧ q.edges ~r p.edges := by
    rcases v₀ with a | b
    · exact ⟨a, p, hp, hlen, List.IsRotated.refl _⟩
    · have hadj : G.Adj (.inr b) (p.getVert 1) := by
        have h := p.adj_getVert_succ (i := 0) (by omega)
        rwa [p.getVert_zero] at h
      have hcb := h_le hadj
      rcases h1 : p.getVert 1 with a | b'
      · let q := p.rotate (.inl a) (h1 ▸ p.getVert_mem_support 1)
        exact ⟨a, q, hp.rotate _, (Walk.length_rotate p _ _).trans hlen, Walk.rotate_edges p _ _⟩
      · simp [h1] at hcb
  obtain ⟨a₀, q, hq, hqlen, hqedges⟩ := hrot
  have hq0 : q.getVert 0 = .inl a₀ := q.getVert_zero
  have hq4 : q.getVert 4 = .inl a₀ := hqlen ▸ q.getVert_length
  have ha01 : G.Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (by omega)
  have ha12 : G.Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega)
  have ha23 : G.Adj (q.getVert 2) (q.getVert 3) := q.adj_getVert_succ (by omega)
  have ha34 : G.Adj (q.getVert 3) (q.getVert 4) := q.adj_getVert_succ (by omega)
  rcases h1 : q.getVert 1 with _ | b₀; · have := h_le (hq0 ▸ h1 ▸ ha01); simp at this
  rcases h2 : q.getVert 2 with a₁ | _; swap; · have := h_le (h1 ▸ h2 ▸ ha12); simp at this
  rcases h3 : q.getVert 3 with _ | b₁; · have := h_le (h2 ▸ h3 ▸ ha23); simp at this
  rw [hq0, h1] at ha01; rw [h1, h2] at ha12; rw [h2, h3] at ha23; rw [h3, hq4] at ha34
  have hinj := hq.getVert_injOn'
  have ha0_ne : a₀ ≠ a₁ := fun h ↦ by
    have heq := hinj (by simp [hqlen] : 0 ∈ {i | i ≤ q.length - 1})
      (by simp [hqlen] : 2 ∈ {i | i ≤ q.length - 1}) (by rw [hq0, h2, h])
    omega
  have hb0_ne : b₀ ≠ b₁ := fun h ↦ by
    have heq := hinj (by simp [hqlen] : 1 ∈ {i | i ≤ q.length - 1})
      (by simp [hqlen] : 3 ∈ {i | i ≤ q.length - 1}) (by rw [h1, h3, h])
    omega
  refine ⟨a₀, a₁, b₀, b₁, ha0_ne, hb0_ne, ha01, ha12.symm, ha23, ha34.symm, ?_, ?_⟩
  · intro e he
    have heq : e ∈ q.edges := hqedges.mem_iff.mpr he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Walk.mk_mem_edges_iff_exists] at heq
      obtain ⟨i, hi, hxy⟩ := heq
      rw [hqlen] at hi
      interval_cases i
      · rw [hq0, h1] at hxy; exact ⟨a₀, by simp, b₀, by simp, hxy.symm⟩
      · rw [h1, h2, Sym2.eq_swap] at hxy; exact ⟨a₁, by simp, b₀, by simp, hxy.symm⟩
      · rw [h2, h3] at hxy; exact ⟨a₁, by simp, b₁, by simp, hxy.symm⟩
      · rw [h3, hq4, Sym2.eq_swap] at hxy; exact ⟨a₀, by simp, b₁, by simp, hxy.symm⟩
  · intro a ha b hb
    rw [← hqedges.mem_iff, Walk.mk_mem_edges_iff_exists]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨0, by omega, by rw [hq0, h1]⟩
    · exact ⟨3, by omega, by rw [h3, hq4, Sym2.eq_swap]⟩
    · exact ⟨1, by omega, by rw [h1, h2, Sym2.eq_swap]⟩
    · exact ⟨2, by omega, by rw [h2, h3]⟩

private lemma c4_orient_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x₀ x₁ x₂ x₃ : V} (hnodup : [x₀, x₁, x₂, x₃].Nodup)
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    {z : V} (hz : z ∈ ({x₀, x₁, x₂, x₃} : Finset V)) :
    ∃ c₁ c₂ c₃ : V, ({z, c₁, c₂, c₃} : Finset V) = {x₀, x₁, x₂, x₃} ∧
      [z, c₁, c₂, c₃].Nodup ∧ G.Adj z c₁ ∧ G.Adj c₁ c₂ ∧ G.Adj c₂ c₃ ∧ G.Adj z c₃ := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnodup
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨x₁, x₂, x₃, by ext y; simp, ?_, h01, h12, h23, h30.symm⟩
    simp [hnodup]
  · refine ⟨x₂, x₃, x₀, by ext y; simp; tauto, ?_, h12, h23, h30, h01.symm⟩
    simp_all [Ne.symm]
  · refine ⟨x₃, x₀, x₁, by ext y; simp; tauto, ?_, h23, h30, h01, h12.symm⟩
    simp_all [Ne.symm]
  · refine ⟨x₀, x₁, x₂, by ext y; simp; tauto, ?_, h30, h01, h12, h23.symm⟩
    simp_all [Ne.symm]

end SharedConnectedHelpers

/-! ### 2. Theorem 7 (3): Connected Bipartite Turán Number for $S_{3,1,1}$ -/

section Theorem7Part3

/-- **Theorem 7 (3)**: For `4 ≤ n`,
`ex_{b,c}(n, S_{3,1,1}) = 2n`. -/
theorem bipartiteConnectedExtremalNumberSymm_spiderLongStarLeaf_two {n : ℕ} (hn : 4 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n (spiderLongStarLeaf 2) = 2 * n :=
  bipartiteConnectedExtremalNumberSymm_spiderLongStarLeaf (d := 2) le_rfl hn

end Theorem7Part3

/-! ### 3. Theorem 7 (1): Connected Bipartite Turán Numbers for $P_5$ and $P_6$ -/

section Theorem7Part1

private lemma pathGraph_degree_pos {k : ℕ} (hk : 2 ≤ k) (w : Fin k) :
    0 < (pathGraph k).degree w := by
  refine Finset.card_pos.mpr ?_
  by_cases hw : w.1 = 0
  · refine ⟨⟨1, by omega⟩, (mem_neighborFinset _ _ _).mpr ?_⟩
    simp [pathGraph_adj, hw]
  · refine ⟨⟨w.1 - 1, by omega⟩, (mem_neighborFinset _ _ _).mpr ?_⟩
    simp only [pathGraph_adj]; omega

private lemma not_isExcludedConnectedBipartite_pathGraph_five :
    ¬ IsExcludedConnectedBipartite (pathGraph 5) := by
  have htree : (pathGraph 5).IsTree := isTree_pathGraph.mpr (by omega)
  rintro (h2 | h4 | hs)
  · have hedge := htree.card_edgeFinset
    simp only [Fintype.card_fin] at hedge
    omega
  · obtain ⟨e⟩ := h4
    have hc := Fintype.card_congr e.toEquiv
    simp at hc
  · obtain ⟨e⟩ := hs
    obtain ⟨w⟩ := htree.connected.preconnected (e.symm (.inl 0)) (e.symm (.inr 0))
    have hw : (pathGraph 3 ⊕g pathGraph 2).Reachable (.inl 0) (.inr 0) :=
      ⟨by simpa using w.map e.toHom⟩
    obtain ⟨p⟩ := hw
    have hinl : ∀ {u v : Fin 3 ⊕ Fin 2}, (pathGraph 3 ⊕g pathGraph 2).Walk u v →
        u.isLeft → v.isLeft := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons x y _ hxy _ ih =>
        refine ih ?_
        rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all
    exact absurd (hinl p rfl) (by simp)

private lemma not_isExcludedConnectedBipartite_pathGraph_six :
    ¬ IsExcludedConnectedBipartite (pathGraph 6) := by
  have htree : (pathGraph 6).IsTree := isTree_pathGraph.mpr (by omega)
  rintro (h2 | h4 | hs)
  · have hedge := htree.card_edgeFinset
    simp only [Fintype.card_fin] at hedge
    omega
  · obtain ⟨e⟩ := h4
    have hc := Fintype.card_congr e.toEquiv
    simp at hc
  · obtain ⟨e⟩ := hs
    have hc := Fintype.card_congr e.toEquiv
    simp at hc

private lemma path6_of_cycle_length_ge_six {V : Type*} {G : SimpleGraph V}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsCycle) (h6 : 6 ≤ p.length) :
    pathGraph 6 ⊑ G := by
  have hinj := hp.getVert_injOn'
  have hnodup : [p.getVert 0, p.getVert 1, p.getVert 2,
      p.getVert 3, p.getVert 4, p.getVert 5].Nodup := by
    have hlt : ∀ k < 6, k ∈ {i | i ≤ p.length - 1} := fun k hk ↦ by simp; omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro heq <;> exact absurd (hinj (hlt _ (by omega)) (hlt _ (by omega)) heq) (by omega)
  exact path6_isContained hnodup (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega))
    (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega))

private lemma path6_of_cycle_length_four {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_conn : G.Connected) {v₀ : Fin n ⊕ Fin n} {p : G.Walk v₀ v₀}
    (hp : p.IsCycle) (hlen : p.length = 4) : pathGraph 6 ⊑ G := by
  classical
  obtain ⟨a₀, a₁, b₀, b₁, ha01, hb01, h00, h10, h11, h01, _, _⟩ :=
    cycle_length_eq_four_canon h_le hp hlen
  let S : Finset (Fin n ⊕ Fin n) := {.inl a₀, .inl a₁, .inr b₀, .inr b₁}
  have ha2_ex : ∃ a₂ : Fin n, a₂ ∉ ({a₀, a₁} : Finset (Fin n)) := by
    have hc : #((univ : Finset (Fin n)) \ {a₀, a₁}) > 0 := by
      have := Finset.le_card_sdiff ({a₀, a₁} : Finset (Fin n)) univ
      rw [card_univ, Fintype.card_fin, Finset.card_pair ha01] at this; omega
    obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp hc
    exact ⟨a₂, (Finset.mem_sdiff.mp ha₂).2⟩
  have hb2_ex : ∃ b₂ : Fin n, b₂ ∉ ({b₀, b₁} : Finset (Fin n)) := by
    have hc : #((univ : Finset (Fin n)) \ {b₀, b₁}) > 0 := by
      have := Finset.le_card_sdiff ({b₀, b₁} : Finset (Fin n)) univ
      rw [card_univ, Fintype.card_fin, Finset.card_pair hb01] at this; omega
    obtain ⟨b₂, hb₂⟩ := Finset.card_pos.mp hc
    exact ⟨b₂, (Finset.mem_sdiff.mp hb₂).2⟩
  obtain ⟨a₂, ha₂⟩ := ha2_ex
  obtain ⟨b₂, hb₂⟩ := hb2_ex
  have ha2_not_S : Sum.inl a₂ ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
    simpa using ha₂
  have hb2_not_S : Sum.inr b₂ ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
    simpa using hb₂
  obtain ⟨xa, hxa_S, qa, hqa, hqa_len, hqa_first⟩ :=
    exists_isPath_to_finset h_conn ⟨.inl a₀, by simp [S]⟩ ha2_not_S
  obtain ⟨xb, hxb_S, qb, hqb, hqb_len, hqb_first⟩ :=
    exists_isPath_to_finset h_conn ⟨.inl a₀, by simp [S]⟩ hb2_not_S
  have hof_ge2 : ∀ {w z : Fin n ⊕ Fin n}, z ∈ S → ∀ q : G.Walk w z,
      q.IsPath → 2 ≤ q.length → (∀ t ∈ q.support, t ∈ S → t = z) → pathGraph 6 ⊑ G := by
    intro w z hz q hq hq2 hq_first
    let u := q.getVert (q.length - 2)
    let v := q.getVert (q.length - 1)
    have huv : G.Adj u v := by
      have h := q.adj_getVert_succ (i := q.length - 2) (by omega)
      rwa [show q.length - 2 + 1 = q.length - 1 by omega] at h
    have hvz : G.Adj v z := by
      have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
      rwa [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at h
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hu_not : u ∉ S := fun huS ↦
      isPath_getVert_ne_end hq (by omega) (hq_first u (q.getVert_mem_support _) huS)
    have hv_not : v ∉ S := fun hvS ↦
      isPath_getVert_ne_end hq (by omega) (hq_first v (q.getVert_mem_support _) hvS)
    have hnodup_C : ([.inl a₀, .inr b₀, .inl a₁, .inr b₁] : List (Fin n ⊕ Fin n)).Nodup := by
      simp [ha01, hb01]
    have hzC : z ∈ ({.inl a₀, .inr b₀, .inl a₁, .inr b₁} : Finset (Fin n ⊕ Fin n)) := by
      simpa [S, or_comm, or_left_comm, or_assoc] using hz
    obtain ⟨c₁, c₂, c₃, hS_eq, hc_nodup, hzc1, hc12, hc23, _⟩ :=
      c4_orient_at hnodup_C h00 h10.symm h11 h01.symm hzC
    have hmem_S : ∀ t ∈ ({z, c₁, c₂, c₃} : Finset (Fin n ⊕ Fin n)), t ∈ S := by
      intro t ht; rw [hS_eq] at ht; simpa [S, or_comm, or_left_comm, or_assoc] using ht
    have hnodup6 : [u, v, z, c₁, c₂, c₃].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
        List.nodup_nil, and_true] at hc_nodup ⊢
      refine ⟨⟨huv_ne, fun h ↦ hu_not (h ▸ hmem_S z (by simp)),
        fun h ↦ hu_not (h ▸ hmem_S c₁ (by simp)),
        fun h ↦ hu_not (h ▸ hmem_S c₂ (by simp)),
        fun h ↦ hu_not (h ▸ hmem_S c₃ (by simp))⟩,
        ⟨fun h ↦ hv_not (h ▸ hmem_S z (by simp)),
        fun h ↦ hv_not (h ▸ hmem_S c₁ (by simp)),
        fun h ↦ hv_not (h ▸ hmem_S c₂ (by simp)),
        fun h ↦ hv_not (h ▸ hmem_S c₃ (by simp))⟩, hc_nodup⟩
    exact path6_isContained hnodup6 huv hvz hzc1 hc12 hc23
  by_cases hqa2 : 2 ≤ qa.length
  · exact hof_ge2 hxa_S qa hqa hqa2 hqa_first
  by_cases hqb2 : 2 ≤ qb.length
  · exact hof_ge2 hxb_S qb hqb hqb2 hqb_first
  have hqa1 : qa.length = 1 := by omega
  have hqb1 : qb.length = 1 := by omega
  have hadj_a : G.Adj (.inl a₂) xa := by
    have h := qa.adj_getVert_succ (i := 0) (by omega)
    rwa [qa.getVert_zero, show (0 : ℕ) + 1 = qa.length by omega, qa.getVert_length] at h
  have hadj_b : G.Adj (.inr b₂) xb := by
    have h := qb.adj_getVert_succ (i := 0) (by omega)
    rwa [qb.getVert_zero, show (0 : ℕ) + 1 = qb.length by omega, qb.getVert_length] at h
  rcases hxa : xa with ia | b'
  · have := h_le (hxa ▸ hadj_a); simp at this
  rcases hxb : xb with a' | jb; swap
  · have := h_le (hxb ▸ hadj_b); simp at this
  rw [hxa] at hxa_S hadj_a; rw [hxb] at hxb_S hadj_b
  have hb'_mem : b' = b₀ ∨ b' = b₁ := by simpa [S] using hxa_S
  have ha'_mem : a' = a₀ ∨ a' = a₁ := by simpa [S] using hxb_S
  let b'' := if b' = b₀ then b₁ else b₀
  let a'' := if a' = a₀ then a₁ else a₀
  have hbb : b' ≠ b'' := by rcases hb'_mem with rfl | rfl <;> simp [b'', hb01, hb01.symm]
  have haa : a' ≠ a'' := by rcases ha'_mem with rfl | rfl <;> simp [a'', ha01, ha01.symm]
  have ha2_ne_a' : a₂ ≠ a' := fun h ↦ by
    apply ha₂; rcases ha'_mem with rfl | rfl <;> simp [h]
  have ha2_ne_a'' : a₂ ≠ a'' := fun h ↦ by
    apply ha₂; rcases ha'_mem with rfl | rfl <;> simp [a'', h]
  have hb2_ne_b' : b₂ ≠ b' := fun h ↦ by
    apply hb₂; rcases hb'_mem with rfl | rfl <;> simp [h]
  have hb2_ne_b'' : b₂ ≠ b'' := fun h ↦ by
    apply hb₂; rcases hb'_mem with rfl | rfl <;> simp [b'', h]
  have hadj_all : ∀ a ∈ ({a₀, a₁} : Finset (Fin n)), ∀ b ∈ ({b₀, b₁} : Finset (Fin n)),
      G.Adj (.inl a) (.inr b) := fun a ha b hb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  have ha'_in : a' ∈ ({a₀, a₁} : Finset (Fin n)) := by
    rcases ha'_mem with rfl | rfl <;> simp
  have hb'_in : b' ∈ ({b₀, b₁} : Finset (Fin n)) := by
    rcases hb'_mem with rfl | rfl <;> simp
  have ha''_in : a'' ∈ ({a₀, a₁} : Finset (Fin n)) := by dsimp [a'']; split_ifs <;> simp
  have hb''_in : b'' ∈ ({b₀, b₁} : Finset (Fin n)) := by dsimp [b'']; split_ifs <;> simp
  have hadj_ba'' : G.Adj (.inr b') (.inl a'') := (hadj_all a'' ha''_in b' hb'_in).symm
  have hadj_a''b'' : G.Adj (.inl a'') (.inr b'') := hadj_all a'' ha''_in b'' hb''_in
  have hadj_b''a' : G.Adj (.inr b'') (.inl a') := (hadj_all a' ha'_in b'' hb''_in).symm
  have hnodup6 : ([.inl a₂, .inr b', .inl a'', .inr b'', .inl a', .inr b₂] :
      List (Fin n ⊕ Fin n)).Nodup := by
    simp [ha2_ne_a'', ha2_ne_a', haa.symm, hbb, hb2_ne_b'.symm, hb2_ne_b''.symm]
  exact path6_isContained hnodup6 hadj_a hadj_ba'' hadj_a''b'' hadj_b''a' hadj_b.symm

/-- **Theorem 7 (1), `P_6`**: For `3 ≤ n`,
`ex_{b,c}(n, P_6) = 2n - 1`. -/
theorem bipartiteConnectedExtremalNumberSymm_pathGraph_six {n : ℕ} (hn : 3 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n (pathGraph 6) = 2 * n - 1 := by
  refine le_antisymm ?_ ?_
  · rw [bipartiteConnectedExtremalNumberSymm_def, ← Fintype.card_fin n,
      bipartiteConnectedExtremalNumber_le_iff]
    intro G _ h_le h_conn h_free
    simp only [Fintype.card_fin]
    by_contra hgt
    have hedge : 2 * n ≤ #G.edgeFinset := by omega
    have hcard : Nat.card (Fin n ⊕ Fin n) ≤ G.edgeSet.ncard := by
      rw [Nat.card_sum, Nat.card_fin, Set.ncard_eq_toFinset_card' G.edgeSet]
      have heq : G.edgeSet.toFinset = G.edgeFinset := by ext e; simp
      rw [heq]; omega
    have hnot_tree : ¬ G.IsTree := fun ht ↦ by
      have htc := ht.card_edgeFinset
      simp only [Fintype.card_sum, Fintype.card_fin] at htc
      omega
    have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ hnot_tree ⟨h_conn, hacyc⟩
    obtain ⟨v₀, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
    obtain ⟨heven, h4⟩ := isCycle_even_four_le h_le hp
    by_cases h6 : 6 ≤ p.length
    · exact h_free (path6_of_cycle_length_ge_six hp h6)
    · obtain ⟨k, hk⟩ := heven
      have hp4 : p.length = 4 := by omega
      exact h_free (path6_of_cycle_length_four hn h_le h_conn hp hp4)
  · exact bipartiteConnectedExtremalNumberSymm_ge_two_mul_sub_one
      (pathGraph_degree_pos (by omega)) not_isExcludedConnectedBipartite_pathGraph_six hn

/-- **Theorem 7 (1), `P_5`**: For `3 ≤ n`,
`ex_{b,c}(n, P_5) = 2n - 1`. -/
theorem bipartiteConnectedExtremalNumberSymm_pathGraph_five {n : ℕ} (hn : 3 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n (pathGraph 5) = 2 * n - 1 := by
  refine le_antisymm ?_ ?_
  · exact (IsContained.bipartiteConnectedExtremalNumber_le (a := n) (b := n)
      (pathGraph_sub_of_le (by omega : 5 ≤ 6))).trans
      (bipartiteConnectedExtremalNumberSymm_pathGraph_six hn).le
  · exact bipartiteConnectedExtremalNumberSymm_ge_two_mul_sub_one
      (pathGraph_degree_pos (by omega)) not_isExcludedConnectedBipartite_pathGraph_five hn

end Theorem7Part1

/-! ### 4. Theorem 7 (2): Connected Bipartite Turán Number for $D_{2,2}$ -/

section Theorem7Part2

private lemma bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_ge_theta {n : ℕ}
    (hn : 2 ≤ n) :
    3 * n - 3 ≤ bipartiteConnectedExtremalNumberSymm n (doubleStar 2 2) := by
  have hle := card_edgeFinset_le_bipartiteConnectedExtremalNumber
    (thetaThreeMatchingBipartite_le n) (thetaThreeMatchingBipartite_connected hn)
    (thetaThreeMatchingBipartite_free_doubleStar n)
  rw [Fintype.card_fin, thetaThreeMatchingBipartite_card_edgeFinset] at hle
  exact hle

/-- **Theorem 7 (2), `n = 3`**:
`ex_{b,c}(3, D_{2,2}) = 6`. -/
theorem bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_three :
    bipartiteConnectedExtremalNumberSymm 3 (doubleStar 2 2) = 6 := by
  refine le_antisymm ?_
    (bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_ge_theta (n := 3) (by omega))
  exact (bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber 3 3 (doubleStar 2 2)).trans_eq
    bipartiteExtremalNumberSymm_doubleStar_two_two_three

/-- **Theorem 7 (2), `n = 4`**:
`ex_{b,c}(4, D_{2,2}) = 9`. -/
theorem bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_four :
    bipartiteConnectedExtremalNumberSymm 4 (doubleStar 2 2) = 9 := by
  refine le_antisymm ?_
    (bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_ge_theta (n := 4) (by omega))
  exact (bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber 4 4 (doubleStar 2 2)).trans_eq
    bipartiteExtremalNumberSymm_doubleStar_two_two_four

/-- **Theorem 7 (2), `n = 5`**:
`ex_{b,c}(5, D_{2,2}) = 12`. -/
theorem bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_five :
    bipartiteConnectedExtremalNumberSymm 5 (doubleStar 2 2) = 12 := by
  refine le_antisymm ?_
    (bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_ge_theta (n := 5) (by omega))
  exact (bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber 5 5 (doubleStar 2 2)).trans_eq
    (bipartiteExtremalNumberSymm_doubleStar_two_two_of_ge_five (n := 5) le_rfl)

/-- **Theorem 7 (2), `3 ≤ n ≤ 5`**:
`ex_{b,c}(n, D_{2,2}) = ex_b(n, D_{2,2})` for `3 ≤ n ≤ 5`. -/
theorem bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_of_le_five {n : ℕ}
    (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    bipartiteConnectedExtremalNumberSymm n (doubleStar 2 2) =
      bipartiteExtremalNumberSymm n (doubleStar 2 2) := by
  interval_cases n
  · rw [bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_three,
      bipartiteExtremalNumberSymm_doubleStar_two_two_three]
  · rw [bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_four,
      bipartiteExtremalNumberSymm_doubleStar_two_two_four]
  · rw [bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_five,
      bipartiteExtremalNumberSymm_doubleStar_two_two_of_ge_five (n := 5) le_rfl]

private def doubleStarTwoTwoConnAdj (i j : ℕ) : Prop :=
  (i = 0 ∧ j ≤ 1) ∨ (i = 1 ∧ (j = 0 ∨ 3 ≤ j)) ∨
    (i = 2 ∧ 3 ≤ j) ∨ (3 ≤ i ∧ (j = 1 ∨ j = 2))

private instance instDecidableDoubleStarTwoTwoConnAdj (i j : ℕ) :
    Decidable (doubleStarTwoTwoConnAdj i j) :=
  inferInstanceAs (Decidable ((i = 0 ∧ j ≤ 1) ∨ (i = 1 ∧ (j = 0 ∨ 3 ≤ j)) ∨
    (i = 2 ∧ 3 ≤ j) ∨ (3 ≤ i ∧ (j = 1 ∨ j = 2))))

private def doubleStarTwoTwoConn (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j | .inr j, .inl i => doubleStarTwoTwoConnAdj i.1 j.1
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨fun {u v} h ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | _ <;> exact h⟩

private instance instDecidableRelDoubleStarTwoTwoConnAdj (n : ℕ) :
    DecidableRel (doubleStarTwoTwoConn n).Adj
  | .inl i, .inr j | .inr j, .inl i =>
    instDecidableDoubleStarTwoTwoConnAdj i.1 j.1
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

private lemma doubleStarTwoTwoConn_le (n : ℕ) :
    doubleStarTwoTwoConn n ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj; rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all [doubleStarTwoTwoConn]

private lemma doubleStarTwoTwoConn_connected {n : ℕ} (hn : 6 ≤ n) :
    (doubleStarTwoTwoConn n).Connected := by
  let u₀ : Fin n ⊕ Fin n := .inl ⟨0, by omega⟩
  have : Nonempty (Fin n ⊕ Fin n) := ⟨u₀⟩
  refine Connected.mk fun x y ↦ ?_
  suffices hreach : ∀ z : Fin n ⊕ Fin n, (doubleStarTwoTwoConn n).Reachable u₀ z from
    (hreach x).symm.trans (hreach y)
  have hv0 : (doubleStarTwoTwoConn n).Reachable u₀ (.inr ⟨0, by omega⟩) :=
    Adj.reachable (by simp [u₀, doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj])
  have hv1 : (doubleStarTwoTwoConn n).Reachable u₀ (.inr ⟨1, by omega⟩) :=
    Adj.reachable (by simp [u₀, doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj])
  have hu1 : (doubleStarTwoTwoConn n).Reachable u₀ (.inl ⟨1, by omega⟩) :=
    hv0.trans (Adj.reachable (by simp [doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj]))
  have hu3 : (doubleStarTwoTwoConn n).Reachable u₀ (.inl ⟨3, by omega⟩) :=
    hv1.trans (Adj.reachable (by simp [doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj]))
  have hv2 : (doubleStarTwoTwoConn n).Reachable u₀ (.inr ⟨2, by omega⟩) :=
    hu3.trans (Adj.reachable (by simp [doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj]))
  have hv3 : (doubleStarTwoTwoConn n).Reachable u₀ (.inr ⟨3, by omega⟩) :=
    hu1.trans (Adj.reachable (by simp [doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj]))
  have hu2 : (doubleStarTwoTwoConn n).Reachable u₀ (.inl ⟨2, by omega⟩) :=
    hv3.trans (Adj.reachable (by simp [doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj]))
  intro z; rcases z with i | j
  · rcases lt_or_ge i.1 3 with hi | hi
    · interval_cases hival : i.1
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hival
        rw [hi_eq]
      · simpa [show i = ⟨1, by omega⟩ from Fin.ext hival] using hu1
      · simpa [show i = ⟨2, by omega⟩ from Fin.ext hival] using hu2
    · exact hv1.trans (Adj.reachable (by simp [doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj, hi]))
  · rcases lt_or_ge j.1 3 with hj | hj
    · interval_cases hjval : j.1
      · simpa [show j = ⟨0, by omega⟩ from Fin.ext hjval] using hv0
      · simpa [show j = ⟨1, by omega⟩ from Fin.ext hjval] using hv1
      · simpa [show j = ⟨2, by omega⟩ from Fin.ext hjval] using hv2
    · exact hu1.trans (Adj.reachable (by simp [doubleStarTwoTwoConn, doubleStarTwoTwoConnAdj, hj]))

private lemma doubleStarTwoTwoConn_free_doubleStar {n : ℕ} (hn : 6 ≤ n) :
    (doubleStar 2 2).Free (doubleStarTwoTwoConn n) := by
  classical
  rintro ⟨f⟩
  let G := doubleStarTwoTwoConn n
  have hdeg_map : ∀ c, (doubleStar 2 2).degree c ≤ G.degree (f c) := fun c ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn f (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
    rw [mem_coe, mem_neighborFinset] at hy ⊢; exact f.toHom.map_adj hy
  have hhigh : ∀ v : Fin n ⊕ Fin n, 3 ≤ G.degree v →
      (∃ i : Fin n, v = .inl i ∧ (i.1 = 1 ∨ i.1 = 2)) ∨
      (∃ j : Fin n, v = .inr j ∧ (j.1 = 1 ∨ j.1 = 2)) := by
    intro v hv; rcases v with i | j
    · refine Or.inl ⟨i, rfl, ?_⟩
      by_contra hnot; push Not at hnot
      let S : Finset (Fin n ⊕ Fin n) := if i.1 = 0 then
        {.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩}
        else {.inr ⟨1, by omega⟩, .inr ⟨2, by omega⟩}
      have hsub : G.neighborFinset (.inl i) ⊆ S := fun x hx ↦ by
        rw [mem_neighborFinset] at hx
        rcases x with _ | j; · exact False.elim hx
        · change doubleStarTwoTwoConnAdj i.1 j.1 at hx
          by_cases h0 : i.1 = 0
          · have hj : j.1 = 0 ∨ j.1 = 1 := by simp only [doubleStarTwoTwoConnAdj] at hx; omega
            simpa [S, h0, Fin.ext_iff] using hj
          · have hj : j.1 = 1 ∨ j.1 = 2 := by simp only [doubleStarTwoTwoConnAdj] at hx; omega
            simpa [S, h0, Fin.ext_iff] using hj
      have hc := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hc
      have hS : #S ≤ 2 := by dsimp only [S]; split_ifs <;> exact Finset.card_le_two
      omega
    · refine Or.inr ⟨j, rfl, ?_⟩
      by_contra hnot; push Not at hnot
      let S : Finset (Fin n ⊕ Fin n) := if j.1 = 0 then
        {.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩}
        else {.inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩}
      have hsub : G.neighborFinset (.inr j) ⊆ S := fun x hx ↦ by
        rw [mem_neighborFinset] at hx
        rcases x with i | _; swap; · exact False.elim hx
        · change doubleStarTwoTwoConnAdj i.1 j.1 at hx
          by_cases h0 : j.1 = 0
          · have hi : i.1 = 0 ∨ i.1 = 1 := by simp only [doubleStarTwoTwoConnAdj] at hx; omega
            simpa [S, h0, Fin.ext_iff] using hi
          · have hi : i.1 = 1 ∨ i.1 = 2 := by simp only [doubleStarTwoTwoConnAdj] at hx; omega
            simpa [S, h0, Fin.ext_iff] using hi
      have hc := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hc
      have hS : #S ≤ 2 := by dsimp only [S]; split_ifs <;> exact Finset.card_le_two
      omega
  have hl := hhigh _ ((degree_doubleStar_inl_none 2 2).symm ▸ hdeg_map (.inl none))
  have hr := hhigh _ ((degree_doubleStar_inr_none 2 2).symm ▸ hdeg_map (.inr none))
  have hadj : G.Adj (f (.inl none)) (f (.inr none)) := f.toHom.map_adj (by simp)
  rcases hl with ⟨i₁, hl_eq, hi₁⟩ | ⟨j₁, hl_eq, hj₁⟩ <;>
    rcases hr with ⟨i₂, hr_eq, hi₂⟩ | ⟨j₂, hr_eq, hj₂⟩ <;>
    rw [hl_eq, hr_eq] at hadj
  · exact False.elim hadj
  · change doubleStarTwoTwoConnAdj i₁.1 j₂.1 at hadj
    simp only [doubleStarTwoTwoConnAdj] at hadj; omega
  · change doubleStarTwoTwoConnAdj i₂.1 j₁.1 at hadj
    simp only [doubleStarTwoTwoConnAdj] at hadj; omega
  · exact False.elim hadj

private lemma doubleStarTwoTwoConn_card_edgeFinset {n : ℕ} (hn : 6 ≤ n) :
    #(doubleStarTwoTwoConn n).edgeFinset = 4 * n - 9 := by
  let G := doubleStarTwoTwoConn n
  rw [← sum_degree_inl_eq_card_edgeFinset (doubleStarTwoTwoConn_le n)]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let S3 : Finset (Fin n) := {i0, i1, i2}
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hdeg0 : G.degree (.inl i0) = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (.inl i0) = {.inr i0, .inr i1} := by
      ext x; rcases x with _ | j
      · rw [mem_neighborFinset]; simp [G, doubleStarTwoTwoConn]
      · simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq]
        change doubleStarTwoTwoConnAdj 0 j.1 ↔ j = i0 ∨ j = i1
        simp only [doubleStarTwoTwoConnAdj, i0, i1, Fin.ext_iff, true_and]; omega
    rw [heq, Finset.card_pair (by simp [h01])]
  have hdeg1 : G.degree (.inl i1) = n - 2 := by
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (.inl i1) = (univ \ {i1, i2}).map Function.Embedding.inr := by
      ext x; rcases x with _ | j
      · rw [mem_neighborFinset]; simp [G, doubleStarTwoTwoConn]
      · simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.inr_apply,
          Sum.inr.injEq, Finset.mem_sdiff, mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, exists_eq_right]
        change doubleStarTwoTwoConnAdj 1 j.1 ↔ ¬ (j = i1 ∨ j = i2)
        simp only [doubleStarTwoTwoConnAdj, i1, i2, Fin.ext_iff, true_and]; omega
    rw [heq, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin,
      Finset.card_pair h12]
  have hdeg2 : G.degree (.inl i2) = n - 3 := by
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (.inl i2) = (univ \ S3).map Function.Embedding.inr := by
      ext x; rcases x with _ | j
      · rw [mem_neighborFinset]; simp [G, doubleStarTwoTwoConn]
      · simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.inr_apply,
          Sum.inr.injEq, Finset.mem_sdiff, mem_univ, S3, Finset.mem_insert, Finset.mem_singleton,
          true_and, exists_eq_right]
        change doubleStarTwoTwoConnAdj 2 j.1 ↔ ¬ (j = i0 ∨ j = i1 ∨ j = i2)
        simp only [doubleStarTwoTwoConnAdj, i0, i1, i2, Fin.ext_iff, true_and]; omega
    have hS3 : #S3 = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    rw [heq, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, card_univ,
      Fintype.card_fin, hS3]
  have hdeg_rest : ∀ i ∈ univ \ S3, G.degree (.inl i) = 2 := fun i hi ↦ by
    simp only [Finset.mem_sdiff, mem_univ, S3, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hi
    have hi3 : 3 ≤ i.1 := by
      have : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      have : i.1 ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
      have : i.1 ≠ 2 := fun h ↦ hi.2.2 (Fin.ext h)
      omega
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (.inl i) = {.inr i1, .inr i2} := by
      ext x; rcases x with _ | j
      · rw [mem_neighborFinset]; simp [G, doubleStarTwoTwoConn]
      · simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq]
        change doubleStarTwoTwoConnAdj i.1 j.1 ↔ j = i1 ∨ j = i2
        simp only [doubleStarTwoTwoConnAdj, i1, i2, Fin.ext_iff]; omega
    rw [heq, Finset.card_pair (by simp [h12])]
  have hsplit : ∑ i : Fin n, G.degree (.inl i) =
      ∑ i ∈ S3, G.degree (.inl i) + ∑ i ∈ univ \ S3, G.degree (.inl i) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ hx hxs ↦
      (Finset.mem_sdiff.mp hxs).2 hx), Finset.union_sdiff_of_subset (Finset.subset_univ S3)]
  have hS3_sum : ∑ i ∈ S3, G.degree (.inl i) = 2 + (n - 2) + (n - 3) := by
    simp only [S3, Finset.sum_insert (by simp [h01, h02] : i0 ∉ ({i1, i2} : Finset (Fin n))),
      Finset.sum_pair h12, hdeg0, hdeg1, hdeg2]; omega
  have hS3_card : #S3 = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hrest_sum : ∑ i ∈ univ \ S3, G.degree (.inl i) = 2 * (n - 3) := by
    rw [Finset.sum_congr rfl hdeg_rest, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
      Finset.inter_univ, card_univ, Fintype.card_fin, hS3_card]; ring
  rw [hsplit, hS3_sum, hrest_sum]; omega

private lemma not_connected_twoCompleteBipartiteGraph_two {n : ℕ} (hn : 3 ≤ n) :
    ¬ (twoCompleteBipartiteGraph 2 n n).Connected := by
  intro hconn
  let P : Fin n ⊕ Fin n → Prop
    | .inl i => i.1 < 2
    | .inr j => 2 ≤ j.1
  have hwalk : ∀ {u v : Fin n ⊕ Fin n}, (twoCompleteBipartiteGraph 2 n n).Walk u v →
      (P u ↔ P v) := by
    intro u v w; induction w with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      have hstep : P x ↔ P y := by
        rcases x with i | j <;> rcases y with i' | j' <;>
          simp only [twoCompleteBipartiteGraph_adj_inl_inr, twoCompleteBipartiteGraph_adj_inr_inl,
            twoCompleteBipartiteGraph_adj_inl_inl, twoCompleteBipartiteGraph_adj_inr_inr] at hadj
        · simp only [P]; omega
        · simp only [P]; omega
      exact hstep.trans ih
  obtain ⟨w⟩ := hconn.preconnected (.inl ⟨0, by omega⟩) (.inl ⟨2, by omega⟩)
  have hiff := hwalk w
  simp [P] at hiff

/-- **Theorem 7 (2), `n ≥ 6`**: For `6 ≤ n`,
`ex_{b,c}(n, D_{2,2}) = 4n - 9`. -/
theorem bipartiteConnectedExtremalNumberSymm_doubleStar_two_two_of_ge_six {n : ℕ} (hn : 6 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n (doubleStar 2 2) = 4 * n - 9 := by
  refine le_antisymm ?_ ?_
  · classical
    rw [bipartiteConnectedExtremalNumberSymm_def, ← Fintype.card_fin n,
      bipartiteConnectedExtremalNumber_le_iff]
    intro G _ h_le h_conn h_free
    simp only [Fintype.card_fin]
    have hupper : #G.edgeFinset ≤ 4 * n - 8 := by
      have h1 := card_edgeFinset_le_bipartiteExtremalNumber h_le h_free
      rw [Fintype.card_fin, ← bipartiteExtremalNumberSymm_def,
        bipartiteExtremalNumberSymm_doubleStar_two_two_of_ge_five (by omega)] at h1
      exact h1
    by_contra hgt
    have heq : #G.edgeFinset = 4 * n - 8 := by omega
    obtain ⟨e⟩ := extremal_doubleStar_two_two_iso_twoCompleteBipartiteGraph hn h_le h_free heq
    exact not_connected_twoCompleteBipartiteGraph_two (by omega) (e.connected_iff.mp h_conn)
  · have hle := card_edgeFinset_le_bipartiteConnectedExtremalNumber
      (doubleStarTwoTwoConn_le n) (doubleStarTwoTwoConn_connected hn)
      (doubleStarTwoTwoConn_free_doubleStar hn)
    rw [Fintype.card_fin, doubleStarTwoTwoConn_card_edgeFinset hn] at hle
    exact hle

end Theorem7Part2

/-! ### 5. Theorem 7 (4): Connected Bipartite Turán Number for $S_{2,2,1}$ -/

section Theorem7Part4

private lemma spiderTwoTwoOne_of_c4_and_path_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {c c₁ c₂ c₃ w : V} (hnodup : [c, c₁, c₂, c₃].Nodup)
    (h01 : G.Adj c c₁) (h12 : G.Adj c₁ c₂) (h03 : G.Adj c c₃)
    {q : G.Walk c w} (_hq : q.IsPath) (hlen : 2 ≤ q.length)
    (hq1 : q.getVert 1 ∉ ({c, c₁, c₂, c₃} : Finset V))
    (hq2 : q.getVert 2 ∉ ({c, c₁, c₂, c₃} : Finset V)) :
    spiderTwoTwoOne ⊑ G := by
  let q₁ := q.getVert 1
  let q₂ := q.getVert 2
  have hcq1 : G.Adj c q₁ := by
    simpa [Walk.getVert_zero] using q.adj_getVert_succ (i := 0) (by omega)
  have hq12 : G.Adj q₁ q₂ := q.adj_getVert_succ (i := 1) (by omega)
  have hq1_ne_q2 : q₁ ≠ q₂ := G.ne_of_adj hq12
  have hnodup6 : [c, c₁, c₂, q₁, q₂, c₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
      List.nodup_nil, and_true] at hnodup ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq1 hq2
    refine ⟨⟨hnodup.1.1, hnodup.1.2.1, Ne.symm hq1.1, Ne.symm hq2.1, hnodup.1.2.2⟩,
      ⟨hnodup.2.1.1, Ne.symm hq1.2.1, Ne.symm hq2.2.1, hnodup.2.1.2⟩,
      ⟨Ne.symm hq1.2.2.1, Ne.symm hq2.2.2.1, hnodup.2.2⟩,
      ⟨hq1_ne_q2, hq1.2.2.2⟩, hq2.2.2.2⟩
  exact spiderTwoTwoOne_isContained_local hnodup6 h01 h12 hcq1 hq12 h03

private lemma spiderTwoTwoOne_of_cycle_length_ge_six {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (h_conn : G.Connected)
    (hedges : 2 * n + 1 ≤ #G.edgeFinset)
    {v₀ : Fin n ⊕ Fin n} {p : G.Walk v₀ v₀} (hp : p.IsCycle) (h6 : 6 ≤ p.length) :
    spiderTwoTwoOne ⊑ G := by
  classical
  let S : Finset (Fin n ⊕ Fin n) := p.support.toFinset
  by_cases hcov : ∃ w : Fin n ⊕ Fin n, w ∉ S
  · obtain ⟨w, hw⟩ := hcov
    obtain ⟨x, hx_S, q, hq, hq_len, hq_first⟩ :=
      exists_isPath_to_finset h_conn ⟨v₀, by simp [S]⟩ hw
    have hx_supp : x ∈ p.support := List.mem_toFinset.mp hx_S
    let d₁ := q.getVert (q.length - 1)
    have hd_adj : G.Adj x d₁ := by
      have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
      rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at h
      exact h.symm
    have hd_not_S : d₁ ∉ S := fun hdS ↦
      isPath_getVert_ne_end hq (by omega) (hq_first d₁ (q.getVert_mem_support _) hdS)
    let p' := p.rotate x hx_supp
    have hp' : p'.IsCycle := hp.rotate hx_supp
    have hlen' : p'.length = p.length := Walk.length_rotate p x hx_supp
    have hp'0 : p'.getVert 0 = x := p'.getVert_zero
    have hp'len : p'.getVert p'.length = x := p'.getVert_length
    have hd_not_supp : d₁ ∉ p'.support := fun hd ↦
      hd_not_S (List.mem_toFinset.mpr ((mem_support_rotate_iff hp hx_supp d₁).mp hd))
    have hinj := hp'.getVert_injOn'
    have hne_idx : ∀ i j, i < p'.length → j < p'.length → i ≠ j →
        p'.getVert i ≠ p'.getVert j := fun i j hi hj hij h ↦
      hij (hinj (by simp; omega) (by simp; omega) h)
    have hnd : ∀ k, p'.getVert k ≠ d₁ := fun k h ↦
      hd_not_supp (h ▸ p'.getVert_mem_support k)
    have hx_ne : ∀ k, 1 ≤ k → k < p'.length → x ≠ p'.getVert k := fun k hk1 hkl h ↦
      hne_idx 0 k (by omega) hkl (by omega) (hp'0.trans h)
    have hnodup6 : [x, p'.getVert 1, p'.getVert 2,
        p'.getVert (p'.length - 1), p'.getVert (p'.length - 2), d₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨hx_ne 1 (by omega) (by omega), hx_ne 2 (by omega) (by omega),
          hx_ne (p'.length - 1) (by omega) (by omega),
          hx_ne (p'.length - 2) (by omega) (by omega),
          fun h ↦ hnd 0 (hp'0.trans h)⟩,
        ⟨hne_idx 1 2 (by omega) (by omega) (by omega),
          hne_idx 1 (p'.length - 1) (by omega) (by omega) (by omega),
          hne_idx 1 (p'.length - 2) (by omega) (by omega) (by omega), hnd 1⟩,
        ⟨hne_idx 2 (p'.length - 1) (by omega) (by omega) (by omega),
          hne_idx 2 (p'.length - 2) (by omega) (by omega) (by omega), hnd 2⟩,
        ⟨hne_idx (p'.length - 1) (p'.length - 2) (by omega) (by omega) (by omega),
          hnd (p'.length - 1)⟩,
        hnd (p'.length - 2)⟩
    have ha01 : G.Adj x (p'.getVert 1) := by
      simpa [hp'0] using p'.adj_getVert_succ (i := 0) (by omega)
    have ha12 : G.Adj (p'.getVert 1) (p'.getVert 2) := p'.adj_getVert_succ (i := 1) (by omega)
    have hb01 : G.Adj x (p'.getVert (p'.length - 1)) := by
      have h := p'.adj_getVert_succ (i := p'.length - 1) (by omega)
      rw [show p'.length - 1 + 1 = p'.length by omega, hp'len] at h; exact h.symm
    have hb12 : G.Adj (p'.getVert (p'.length - 1)) (p'.getVert (p'.length - 2)) := by
      have h := p'.adj_getVert_succ (i := p'.length - 2) (by omega)
      rw [show p'.length - 2 + 1 = p'.length - 1 by omega] at h; exact h.symm
    exact spiderTwoTwoOne_isContained_local hnodup6 ha01 ha12 hb01 hb12 hd_adj
  · push Not at hcov
    have hlen_le : p.length ≤ 2 * n := by
      have hcard_tail : p.support.tail.length ≤ Fintype.card (Fin n ⊕ Fin n) :=
        hp.support_nodup.length_le_card
      have hlen_tail : p.support.tail.length = p.length := by
        have := p.length_support; simp [this]
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard_tail
      omega
    have hcard_edges : #p.edges.toFinset = p.length := by
      rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges]
    have hex_edge : ∃ e ∈ G.edgeFinset, e ∉ p.edges := by
      by_contra hnone; push Not at hnone
      have hsub : G.edgeFinset ⊆ p.edges.toFinset := fun e he ↦ List.mem_toFinset.mpr (hnone e he)
      have hc := Finset.card_le_card hsub
      omega
    obtain ⟨e, he_G, he_not_p⟩ := hex_edge
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset] at he_G
      have hx_supp : x ∈ p.support := List.mem_toFinset.mp (hcov x)
      let p' := p.rotate x hx_supp
      have hp' : p'.IsCycle := hp.rotate hx_supp
      have hlen' : p'.length = p.length := Walk.length_rotate p x hx_supp
      have heven' : Even p'.length := (isCycle_even_four_le h_le hp').1
      have hp'0 : p'.getVert 0 = x := p'.getVert_zero
      have hp'len : p'.getVert p'.length = x := p'.getVert_length
      have he_not_p' : s(x, y) ∉ p'.edges :=
        fun h ↦ he_not_p ((Walk.rotate_edges p x hx_supp).mem_iff.mp h)
      have hy_supp' : y ∈ p'.support :=
        (mem_support_rotate_iff hp hx_supp y).mpr (List.mem_toFinset.mp (hcov y))
      obtain ⟨k, hky, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy_supp'
      have hk_lt : k < p'.length := by
        rcases eq_or_lt_of_le hk_le with rfl | hk_lt
        · exact absurd (hp'len ▸ hky) (G.ne_of_adj he_G)
        · exact hk_lt
      have hk_ne0 : k ≠ 0 := fun h ↦ by subst h; exact G.ne_of_adj he_G (hp'0.symm.trans hky)
      have hk_ne1 : k ≠ 1 := fun h ↦ by
        subst h; apply he_not_p'
        rw [Walk.mk_mem_edges_iff_exists]
        exact ⟨0, by omega, by rw [hp'0, hky]⟩
      have hk_ne_last : k ≠ p'.length - 1 := fun h ↦ by
        subst h; apply he_not_p'
        rw [Walk.mk_mem_edges_iff_exists]
        refine ⟨p'.length - 1, by omega, ?_⟩
        rw [hky, show p'.length - 1 + 1 = p'.length by omega, hp'len, Sym2.eq_swap]
      have hk_odd : Odd k := by
        have hlen_take : (p'.take k).length = k := by simp [Walk.take_length, le_of_lt hk_lt]
        have heven_iff : (x.isLeft = y.isLeft) ↔ Even k := by
          rw [← hlen_take, ← hky]
          exact walk_isLeft_iff_even_length h_le (p'.take k)
        have hside := side_ne_of_le_completeBipartiteGraph h_le he_G
        exact Nat.not_even_iff_odd.mp fun hev ↦ hside (heven_iff.mpr hev)
      have hk_ne2 : k ≠ 2 := fun h ↦ by subst h; exact absurd hk_odd (by decide)
      have hk_ne_pen2 : k ≠ p'.length - 2 := fun h ↦ by
        obtain ⟨m, hm⟩ := heven'
        have hev : Even (p'.length - 2) := ⟨m - 1, by omega⟩
        rw [h] at hk_odd
        exact (Nat.not_odd_iff_even.mpr hev) hk_odd
      have hinj := hp'.getVert_injOn'
      have hne_idx : ∀ i j, i < p'.length → j < p'.length → i ≠ j →
          p'.getVert i ≠ p'.getVert j := fun i j hi hj hij h ↦
        hij (hinj (by simp; omega) (by simp; omega) h)
      have hx_ne : ∀ j, 1 ≤ j → j < p'.length → x ≠ p'.getVert j := fun j hj1 hjl h ↦
        hne_idx 0 j (by omega) hjl (by omega) (hp'0.trans h)
      have hy_ne : ∀ j, j < p'.length → j ≠ k → p'.getVert j ≠ y := fun j hjl hjk h ↦
        hne_idx j k hjl hk_lt hjk (h.trans hky.symm)
      have hnodup6 : [x, p'.getVert 1, p'.getVert 2,
          p'.getVert (p'.length - 1), p'.getVert (p'.length - 2), y].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
          List.nodup_nil, and_true]
        refine ⟨⟨hx_ne 1 (by omega) (by omega), hx_ne 2 (by omega) (by omega),
            hx_ne (p'.length - 1) (by omega) (by omega),
            hx_ne (p'.length - 2) (by omega) (by omega), G.ne_of_adj he_G⟩,
          ⟨hne_idx 1 2 (by omega) (by omega) (by omega),
            hne_idx 1 (p'.length - 1) (by omega) (by omega) (by omega),
            hne_idx 1 (p'.length - 2) (by omega) (by omega) (by omega),
            hy_ne 1 (by omega) hk_ne1.symm⟩,
          ⟨hne_idx 2 (p'.length - 1) (by omega) (by omega) (by omega),
            hne_idx 2 (p'.length - 2) (by omega) (by omega) (by omega),
            hy_ne 2 (by omega) hk_ne2.symm⟩,
          ⟨hne_idx (p'.length - 1) (p'.length - 2) (by omega) (by omega) (by omega),
            hy_ne (p'.length - 1) (by omega) hk_ne_last.symm⟩,
          hy_ne (p'.length - 2) (by omega) hk_ne_pen2.symm⟩
      have ha01 : G.Adj x (p'.getVert 1) := by
        simpa [hp'0] using p'.adj_getVert_succ (i := 0) (by omega)
      have ha12 : G.Adj (p'.getVert 1) (p'.getVert 2) := p'.adj_getVert_succ (i := 1) (by omega)
      have hb01 : G.Adj x (p'.getVert (p'.length - 1)) := by
        have h := p'.adj_getVert_succ (i := p'.length - 1) (by omega)
        rw [show p'.length - 1 + 1 = p'.length by omega, hp'len] at h; exact h.symm
      have hb12 : G.Adj (p'.getVert (p'.length - 1)) (p'.getVert (p'.length - 2)) := by
        have h := p'.adj_getVert_succ (i := p'.length - 2) (by omega)
        rw [show p'.length - 2 + 1 = p'.length - 1 by omega] at h; exact h.symm
      exact spiderTwoTwoOne_isContained_local hnodup6 ha01 ha12 hb01 hb12 he_G

private lemma spiderTwoTwoOne_of_k23_left {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_conn : G.Connected) {x y b₁ b₂ b₃ : Fin n} (hxy : x ≠ y)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hx1 : G.Adj (.inl x) (.inr b₁)) (hx2 : G.Adj (.inl x) (.inr b₂))
    (hx3 : G.Adj (.inl x) (.inr b₃)) (hy1 : G.Adj (.inl y) (.inr b₁))
    (hy2 : G.Adj (.inl y) (.inr b₂)) (hy3 : G.Adj (.inl y) (.inr b₃)) :
    spiderTwoTwoOne ⊑ G := by
  classical
  have hw_ex : ∃ w : Fin n, w ∉ ({x, y} : Finset (Fin n)) := by
    have hc : #((univ : Finset (Fin n)) \ {x, y}) > 0 := by
      have := Finset.le_card_sdiff ({x, y} : Finset (Fin n)) univ
      rw [card_univ, Fintype.card_fin, Finset.card_pair hxy] at this; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
    exact ⟨w, (Finset.mem_sdiff.mp hw).2⟩
  obtain ⟨w, hw⟩ := hw_ex
  let S : Finset (Fin n ⊕ Fin n) := {.inl x, .inl y, .inr b₁, .inr b₂, .inr b₃}
  have hw_not_S : Sum.inl w ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
    simpa using hw
  obtain ⟨z, hz_S, q, hq, hq_len, hq_first⟩ :=
    exists_isPath_to_finset h_conn ⟨.inl x, by simp [S]⟩ hw_not_S
  have hof_left : ∀ {x' y' : Fin n}, x' ≠ y' →
      ({x', y'} : Finset (Fin n)) = {x, y} → z = .inl x' → spiderTwoTwoOne ⊑ G := by
    intro x' y' hx'y' hset hz_eq
    subst hz_eq
    have hq_ge2 : 2 ≤ q.length := by
      by_contra hlt; have h1 : q.length = 1 := by omega
      have hadj : G.Adj (.inl w) (.inl x') := by
        have h := q.adj_getVert_succ (i := 0) (by omega)
        rwa [q.getVert_zero, show (0 : ℕ) + 1 = q.length by omega, q.getVert_length] at h
      have hcb := h_le hadj; simp at hcb
    let qr := q.reverse
    have hqr : qr.IsPath := (Walk.isPath_reverse_iff q).mpr hq
    have hqr1_not : qr.getVert 1 ∉ S := isPath_rev_getVert_notMem hq hq_first (by omega) (by omega)
    have hqr2_not : qr.getVert 2 ∉ S := isPath_rev_getVert_notMem hq hq_first (by omega) (by omega)
    have hx'_mem : x' ∈ ({x, y} : Finset (Fin n)) := hset ▸ by simp
    have hy'_mem : y' ∈ ({x, y} : Finset (Fin n)) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_mem hy'_mem
    have h1 : G.Adj (.inl x') (.inr b₁) := by rcases hx'_mem with rfl | rfl <;> assumption
    have h2 : G.Adj (.inr b₁) (.inl y') := by
      rcases hy'_mem with rfl | rfl <;> exact ‹G.Adj (.inl _) (.inr b₁)›.symm
    have h3 : G.Adj (.inl x') (.inr b₂) := by rcases hx'_mem with rfl | rfl <;> assumption
    have hsub4 : ({.inl x', .inr b₁, .inl y', .inr b₂} : Finset (Fin n ⊕ Fin n)) ⊆ S := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [S, hx'_mem, hy'_mem]
    exact spiderTwoTwoOne_of_c4_and_path_ge_two (by simp [hx'y', hb12]) h1 h2 h3 hqr
      (by simpa [qr] using hq_ge2) (fun h ↦ hqr1_not (hsub4 h)) (fun h ↦ hqr2_not (hsub4 h))
  have hof_right : ∀ {c₁ c₂ c₃ : Fin n}, [c₁, c₂, c₃].Nodup →
      ({c₁, c₂, c₃} : Finset (Fin n)) = {b₁, b₂, b₃} → z = .inr c₁ → spiderTwoTwoOne ⊑ G := by
    intro c₁ c₂ c₃ hnodup_c hcset hz_eq
    subst hz_eq
    let u := q.getVert (q.length - 1)
    have hu_adj : G.Adj (.inr c₁) u := by
      have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
      rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at h
      exact h.symm
    have hu_not_S : u ∉ S := fun huS ↦
      isPath_getVert_ne_end hq (by omega) (hq_first u (q.getVert_mem_support _) huS)
    have hc1_mem : c₁ ∈ ({b₁, b₂, b₃} : Finset (Fin n)) := hcset ▸ by simp
    have hc2_mem : c₂ ∈ ({b₁, b₂, b₃} : Finset (Fin n)) := hcset ▸ by simp
    have hc3_mem : c₃ ∈ ({b₁, b₂, b₃} : Finset (Fin n)) := hcset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc1_mem hc2_mem hc3_mem
    have hxc1 : G.Adj (.inl x) (.inr c₁) := by rcases hc1_mem with rfl | rfl | rfl <;> assumption
    have hxc2 : G.Adj (.inl x) (.inr c₂) := by rcases hc2_mem with rfl | rfl | rfl <;> assumption
    have hc2y : G.Adj (.inr c₂) (.inl y) := by
      rcases hc2_mem with rfl | rfl | rfl <;> exact ‹G.Adj (.inl y) (.inr _)›.symm
    have hxc3 : G.Adj (.inl x) (.inr c₃) := by rcases hc3_mem with rfl | rfl | rfl <;> assumption
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
      List.nodup_nil, and_true] at hnodup_c
    have hnodup6 : [.inl x, .inr c₁, u, .inr c₂, .inl y, .inr c₃].Nodup := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not_S
      have hu_x : u ≠ .inl x := hu_not_S.1
      have hu_y : u ≠ .inl y := hu_not_S.2.1
      have hu_c1 : .inr c₁ ≠ u := G.ne_of_adj hu_adj
      have hu_c2 : u ≠ .inr c₂ := fun h ↦ by
        rcases hc2_mem with rfl | rfl | rfl <;> simp [h] at hu_not_S
      have hu_c3 : u ≠ .inr c₃ := fun h ↦ by
        rcases hc3_mem with rfl | rfl | rfl <;> simp [h] at hu_not_S
      simp [hxy, hu_x.symm, hu_y, hu_c1, hu_c2, hu_c3, hnodup_c]
    exact spiderTwoTwoOne_isContained_local hnodup6 hxc1 hu_adj hxc2 hc2y hxc3
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz_S
  rcases hz_S with hz | hz | hz | hz | hz
  · exact hof_left hxy rfl hz
  · exact hof_left hxy.symm (by ext t; simp; tauto) hz
  · exact hof_right (c₁ := b₁) (c₂ := b₂) (c₃ := b₃) (by simp [hb12, hb13, hb23]) rfl hz
  · exact hof_right (c₁ := b₂) (c₂ := b₃) (c₃ := b₁)
      (by simp [hb23, hb12.symm, hb13.symm]) (by ext t; simp; tauto) hz
  · exact hof_right (c₁ := b₃) (c₂ := b₁) (c₃ := b₂)
      (by simp [hb13.symm, hb23.symm, hb12]) (by ext t; simp; tauto) hz

private lemma spiderTwoTwoOne_of_disjoint_c4 {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} (h_conn : G.Connected)
    {a₀ a₁ b₀ b₁ a'₀ a'₁ b'₀ b'₁ : Fin n}
    (ha01 : a₀ ≠ a₁) (hb01 : b₀ ≠ b₁)
    (h00 : G.Adj (.inl a₀) (.inr b₀)) (h10 : G.Adj (.inl a₁) (.inr b₀))
    (h11 : G.Adj (.inl a₁) (.inr b₁)) (h01 : G.Adj (.inl a₀) (.inr b₁))
    (h'00 : G.Adj (.inl a'₀) (.inr b'₀))
    (hdisjA : Disjoint ({a₀, a₁} : Finset (Fin n)) {a'₀, a'₁})
    (hdisjB : Disjoint ({b₀, b₁} : Finset (Fin n)) {b'₀, b'₁}) :
    spiderTwoTwoOne ⊑ G := by
  classical
  let V₁ : Finset (Fin n ⊕ Fin n) := {.inl a₀, .inr b₀, .inl a₁, .inr b₁}
  have ha'0_not : Sum.inl a'₀ ∉ V₁ := fun h ↦ by
    simp only [V₁, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false, false_or] at h
    exact (Finset.disjoint_left.mp hdisjA) (by simpa using h) (Finset.mem_insert_self _ _)
  have hb'0_not : Sum.inr b'₀ ∉ V₁ := fun h ↦ by
    simp only [V₁, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq,
      false_or] at h
    exact (Finset.disjoint_left.mp hdisjB) (by simpa using h) (Finset.mem_insert_self _ _)
  obtain ⟨z, hz_V1, q, hq, hq_len, hq_first⟩ :=
    exists_isPath_to_finset h_conn ⟨.inl a₀, by simp [V₁]⟩ ha'0_not
  have hnodup_C : ([.inl a₀, .inr b₀, .inl a₁, .inr b₁] : List (Fin n ⊕ Fin n)).Nodup := by
    simp [ha01, hb01]
  obtain ⟨c₁, c₂, c₃, hV1_eq, hc_nodup, hzc1, hc12, _, hzc3⟩ :=
    c4_orient_at hnodup_C h00 h10.symm h11 h01.symm hz_V1
  have hmem_V1 : ∀ t ∈ ({z, c₁, c₂, c₃} : Finset (Fin n ⊕ Fin n)), t ∈ V₁ := fun t ht ↦ by
    rw [hV1_eq] at ht; exact ht
  by_cases hlen2 : 2 ≤ q.length
  · let qr := q.reverse
    have hqr : qr.IsPath := (Walk.isPath_reverse_iff q).mpr hq
    have hqr1_not : qr.getVert 1 ∉ V₁ := isPath_rev_getVert_notMem hq hq_first (by omega) (by omega)
    have hqr2_not : qr.getVert 2 ∉ V₁ := isPath_rev_getVert_notMem hq hq_first (by omega) (by omega)
    exact spiderTwoTwoOne_of_c4_and_path_ge_two hc_nodup hzc1 hc12 hzc3 hqr
      (by simpa [qr] using hlen2) (fun h ↦ hqr1_not (hmem_V1 _ h))
      (fun h ↦ hqr2_not (hmem_V1 _ h))
  · have hq1 : q.length = 1 := by omega
    have hadj : G.Adj z (.inl a'₀) := by
      have h := q.adj_getVert_succ (i := 0) (by omega)
      rw [q.getVert_zero, show (0 : ℕ) + 1 = q.length by omega, q.getVert_length] at h
      exact h.symm
    have hnodup6 : [z, c₁, c₂, .inl a'₀, .inr b'₀, c₃].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
        List.nodup_nil, and_true] at hc_nodup ⊢
      refine ⟨⟨hc_nodup.1.1, hc_nodup.1.2.1, fun h ↦ ha'0_not (h ▸ hmem_V1 z (by simp)),
        fun h ↦ hb'0_not (h ▸ hmem_V1 z (by simp)), hc_nodup.1.2.2⟩,
        ⟨hc_nodup.2.1.1, fun h ↦ ha'0_not (h ▸ hmem_V1 c₁ (by simp)),
        fun h ↦ hb'0_not (h ▸ hmem_V1 c₁ (by simp)), hc_nodup.2.1.2⟩,
        ⟨fun h ↦ ha'0_not (h ▸ hmem_V1 c₂ (by simp)),
        fun h ↦ hb'0_not (h ▸ hmem_V1 c₂ (by simp)), hc_nodup.2.2⟩,
        ⟨by simp, fun h ↦ ha'0_not (h.symm ▸ hmem_V1 c₃ (by simp))⟩,
        fun h ↦ hb'0_not (h.symm ▸ hmem_V1 c₃ (by simp))⟩
    exact spiderTwoTwoOne_isContained_local hnodup6 hzc1 hc12 hadj h'00 hzc3

private lemma spiderTwoTwoOne_of_one_common_left {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {a₀ a₁ b₀ b₁ a'₀ a'₁ b'₀ b'₁ : Fin n}
    (ha01 : a₀ ≠ a₁) (hb01 : b₀ ≠ b₁) (ha'01 : a'₀ ≠ a'₁)
    (h00 : G.Adj (.inl a₀) (.inr b₀)) (h10 : G.Adj (.inl a₁) (.inr b₀))
    (h11 : G.Adj (.inl a₁) (.inr b₁)) (h01 : G.Adj (.inl a₀) (.inr b₁))
    (h'00 : G.Adj (.inl a'₀) (.inr b'₀)) (h'10 : G.Adj (.inl a'₁) (.inr b'₀))
    (hA : #({a₀, a₁} ∩ ({a'₀, a'₁} : Finset (Fin n))) = 1)
    (hdisjB : Disjoint ({b₀, b₁} : Finset (Fin n)) {b'₀, b'₁}) :
    spiderTwoTwoOne ⊑ G := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hA
  have hx_int : x ∈ ({a₀, a₁} ∩ ({a'₀, a'₁} : Finset (Fin n))) := by rw [hx]; simp
  have hxA1 := (Finset.mem_inter.mp hx_int).1
  have hxA2 := (Finset.mem_inter.mp hx_int).2
  let a' := if x = a₀ then a₁ else a₀
  let a'' := if x = a'₀ then a'₁ else a'₀
  have hx_a' : x ≠ a' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA1
    rcases hxA1 with rfl | rfl <;> simp [a', ha01, ha01.symm]
  have hx_a'' : x ≠ a'' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA2
    rcases hxA2 with rfl | rfl <;> simp [a'', ha'01, ha'01.symm]
  have ha'_mem : a' ∈ ({a₀, a₁} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA1
    rcases hxA1 with rfl | rfl <;> simp [a']
  have ha''_mem : a'' ∈ ({a'₀, a'₁} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA2
    rcases hxA2 with rfl | rfl <;> simp [a'']
  have ha'_ne_a'' : a' ≠ a'' := fun h ↦ by
    have hmem : a' ∈ ({a₀, a₁} ∩ ({a'₀, a'₁} : Finset (Fin n))) :=
      Finset.mem_inter.mpr ⟨ha'_mem, h ▸ ha''_mem⟩
    rw [hx, Finset.mem_singleton] at hmem
    exact hx_a' hmem.symm
  have hb0_not : b₀ ∉ ({b'₀, b'₁} : Finset (Fin n)) := Finset.disjoint_left.mp hdisjB (by simp)
  have hb1_not : b₁ ∉ ({b'₀, b'₁} : Finset (Fin n)) := Finset.disjoint_left.mp hdisjB (by simp)
  have hnodup6 : ([.inl x, .inr b₀, .inl a', .inr b'₀, .inl a'', .inr b₁] :
      List (Fin n ⊕ Fin n)).Nodup := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb0_not hb1_not
    simp [hx_a', hx_a'', ha'_ne_a'', hb0_not.1, hb01, Ne.symm hb1_not.1]
  have hxb0 : G.Adj (.inl x) (.inr b₀) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA1
    rcases hxA1 with rfl | rfl <;> assumption
  have hb0a' : G.Adj (.inr b₀) (.inl a') := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA1
    rcases hxA1 with rfl | rfl
    · simp [a', h10.symm]
    · simp [a', ha01.symm, h00.symm]
  have hxb'0 : G.Adj (.inl x) (.inr b'₀) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA2
    rcases hxA2 with rfl | rfl <;> assumption
  have hb'0a'' : G.Adj (.inr b'₀) (.inl a'') := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA2
    rcases hxA2 with rfl | rfl
    · simp [a'', h'10.symm]
    · simp [a'', ha'01.symm, h'00.symm]
  have hxb1 : G.Adj (.inl x) (.inr b₁) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA1
    rcases hxA1 with rfl | rfl <;> assumption
  exact spiderTwoTwoOne_isContained_local hnodup6 hxb0 hb0a' hxb'0 hb'0a'' hxb1

private lemma spiderTwoTwoOne_of_adj_common {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {a₀ a₁ b₀ b₁ a'₀ a'₁ b'₀ b'₁ : Fin n}
    (ha01 : a₀ ≠ a₁) (hb01 : b₀ ≠ b₁) (ha'01 : a'₀ ≠ a'₁) (hb'01 : b'₀ ≠ b'₁)
    (h00 : G.Adj (.inl a₀) (.inr b₀)) (h10 : G.Adj (.inl a₁) (.inr b₀))
    (h11 : G.Adj (.inl a₁) (.inr b₁)) (h01 : G.Adj (.inl a₀) (.inr b₁))
    (h'00 : G.Adj (.inl a'₀) (.inr b'₀)) (h'10 : G.Adj (.inl a'₁) (.inr b'₀))
    (h'11 : G.Adj (.inl a'₁) (.inr b'₁)) (h'01 : G.Adj (.inl a'₀) (.inr b'₁))
    (hA : #({a₀, a₁} ∩ ({a'₀, a'₁} : Finset (Fin n))) = 1)
    (hB : #({b₀, b₁} ∩ ({b'₀, b'₁} : Finset (Fin n))) = 1) :
    spiderTwoTwoOne ⊑ G := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hA
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hB
  have hx_int : x ∈ ({a₀, a₁} ∩ ({a'₀, a'₁} : Finset (Fin n))) := by rw [hx]; simp
  have hy_int : y ∈ ({b₀, b₁} ∩ ({b'₀, b'₁} : Finset (Fin n))) := by rw [hy]; simp
  have hxA1 := (Finset.mem_inter.mp hx_int).1
  have hxA2 := (Finset.mem_inter.mp hx_int).2
  have hyB1 := (Finset.mem_inter.mp hy_int).1
  have hyB2 := (Finset.mem_inter.mp hy_int).2
  let a' := if x = a₀ then a₁ else a₀
  let a'' := if x = a'₀ then a'₁ else a'₀
  let b' := if y = b₀ then b₁ else b₀
  let b'' := if y = b'₀ then b'₁ else b'₀
  have hx_a' : x ≠ a' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA1
    rcases hxA1 with rfl | rfl <;> simp [a', ha01, ha01.symm]
  have hx_a'' : x ≠ a'' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA2
    rcases hxA2 with rfl | rfl <;> simp [a'', ha'01, ha'01.symm]
  have hy_b' : y ≠ b' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyB1
    rcases hyB1 with rfl | rfl <;> simp [b', hb01, hb01.symm]
  have hy_b'' : y ≠ b'' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyB2
    rcases hyB2 with rfl | rfl <;> simp [b'', hb'01, hb'01.symm]
  have ha'_mem : a' ∈ ({a₀, a₁} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA1
    rcases hxA1 with rfl | rfl <;> simp [a']
  have ha''_mem : a'' ∈ ({a'₀, a'₁} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA2
    rcases hxA2 with rfl | rfl <;> simp [a'']
  have hb'_mem : b' ∈ ({b₀, b₁} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyB1
    rcases hyB1 with rfl | rfl <;> simp [b']
  have hb''_mem : b'' ∈ ({b'₀, b'₁} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyB2
    rcases hyB2 with rfl | rfl <;> simp [b'']
  have ha'_ne_a'' : a' ≠ a'' := fun h ↦ by
    have hmem : a' ∈ ({a₀, a₁} ∩ ({a'₀, a'₁} : Finset (Fin n))) :=
      Finset.mem_inter.mpr ⟨ha'_mem, h ▸ ha''_mem⟩
    rw [hx, Finset.mem_singleton] at hmem; exact hx_a' hmem.symm
  have hb'_ne_b'' : b' ≠ b'' := fun h ↦ by
    have hmem : b' ∈ ({b₀, b₁} ∩ ({b'₀, b'₁} : Finset (Fin n))) :=
      Finset.mem_inter.mpr ⟨hb'_mem, h ▸ hb''_mem⟩
    rw [hy, Finset.mem_singleton] at hmem; exact hy_b' hmem.symm
  have hadj1 : ∀ a ∈ ({a₀, a₁} : Finset (Fin n)), ∀ b ∈ ({b₀, b₁} : Finset (Fin n)),
      G.Adj (.inl a) (.inr b) := fun a ha b hb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  have hadj2 : ∀ a ∈ ({a'₀, a'₁} : Finset (Fin n)), ∀ b ∈ ({b'₀, b'₁} : Finset (Fin n)),
      G.Adj (.inl a) (.inr b) := fun a ha b hb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  have hnodup6 : ([.inl x, .inr b', .inl a', .inr b'', .inl a'', .inr y] :
      List (Fin n ⊕ Fin n)).Nodup := by
    simp [hx_a', hx_a'', ha'_ne_a'', hb'_ne_b'', hy_b'.symm, hy_b''.symm]
  exact spiderTwoTwoOne_isContained_local hnodup6
    (hadj1 x hxA1 b' hb'_mem) (hadj1 a' ha'_mem b' hb'_mem).symm
    (hadj2 x hxA2 b'' hb''_mem) (hadj2 a'' ha''_mem b'' hb''_mem).symm
    (hadj1 x hxA1 y hyB1)

private lemma spiderTwoTwoOne_of_two_c4 {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_conn : G.Connected) {v₁ v₂ : Fin n ⊕ Fin n}
    {p₁ : G.Walk v₁ v₁} {p₂ : G.Walk v₂ v₂} (hp₁ : p₁.IsCycle) (hp₂ : p₂.IsCycle)
    (hlen₁ : p₁.length = 4) (hlen₂ : p₂.length = 4)
    {e₁ : Sym2 (Fin n ⊕ Fin n)} (he₁_in : e₁ ∈ p₁.edges) (he₁_out : e₁ ∉ p₂.edges) :
    spiderTwoTwoOne ⊑ G := by
  classical
  obtain ⟨a₀, a₁, b₀, b₁, ha01, hb01, h00, h10, h11, h01, hed₁, _⟩ :=
    cycle_length_eq_four_canon h_le hp₁ hlen₁
  obtain ⟨a'₀, a'₁, b'₀, b'₁, ha'01, hb'01, h'00, h'10, h'11, h'01, _, hmem₂⟩ :=
    cycle_length_eq_four_canon h_le hp₂ hlen₂
  let A₁ : Finset (Fin n) := {a₀, a₁}
  let A₂ : Finset (Fin n) := {a'₀, a'₁}
  let B₁ : Finset (Fin n) := {b₀, b₁}
  let B₂ : Finset (Fin n) := {b'₀, b'₁}
  have hA1 : #A₁ = 2 := Finset.card_pair ha01
  have hA2 : #A₂ = 2 := Finset.card_pair ha'01
  have hB1 : #B₁ = 2 := Finset.card_pair hb01
  have hB2 : #B₂ = 2 := Finset.card_pair hb'01
  have hA_le : #(A₁ ∩ A₂) ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hA1
  have hB_le : #(B₁ ∩ B₂) ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hB1
  have hnot_both : ¬ (#(A₁ ∩ A₂) = 2 ∧ #(B₁ ∩ B₂) = 2) := by
    rintro ⟨hA_eq, hB_eq⟩
    have h1 : A₁ ∩ A₂ = A₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : A₁ ∩ A₂ = A₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have h3 : B₁ ∩ B₂ = B₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h4 : B₁ ∩ B₂ = B₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    obtain ⟨a, ha, b, hb, rfl⟩ := hed₁ e₁ he₁_in
    have ha2 : a ∈ A₂ := by rw [← h2, h1]; exact ha
    have hb2 : b ∈ B₂ := by rw [← h4, h3]; exact hb
    exact he₁_out (hmem₂ a ha2 b hb2)
  have hadj2 : ∀ a ∈ A₂, ∀ b ∈ B₂, G.Adj (.inl a) (.inr b) := fun a ha b hb ↦ by
    simp only [A₂, B₂, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
  by_cases hA2_eq : #(A₁ ∩ A₂) = 2
  · by_cases hB2_eq : #(B₁ ∩ B₂) = 2
    · exact absurd ⟨hA2_eq, hB2_eq⟩ hnot_both
    · have h1 : A₁ ∩ A₂ = A₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : A₁ ∩ A₂ = A₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hA_eq' : A₁ = A₂ := h1.symm.trans h2
      have hB_ex : ∃ b₂ ∈ B₂, b₂ ∉ B₁ := by
        by_contra hsub; push Not at hsub
        have := Finset.card_le_card (Finset.subset_inter hsub Subset.rfl); omega
      obtain ⟨b₂, hb2_B2, hb2_not⟩ := hB_ex
      simp only [B₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hb2_not
      exact spiderTwoTwoOne_of_k23_left hn h_le h_conn ha01 hb01
        (Ne.symm hb2_not.1) (Ne.symm hb2_not.2) h00 h01
        (hadj2 a₀ (hA_eq' ▸ by simp [A₁]) b₂ hb2_B2)
        h10 h11 (hadj2 a₁ (hA_eq' ▸ by simp [A₁]) b₂ hb2_B2)
  by_cases hB2_eq : #(B₁ ∩ B₂) = 2
  · have h3 : B₁ ∩ B₂ = B₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h4 : B₁ ∩ B₂ = B₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hB_eq : B₁ = B₂ := h3.symm.trans h4
    have hA_ex : ∃ a₂ ∈ A₂, a₂ ∉ A₁ := by
      by_contra hsub; push Not at hsub
      have := Finset.card_le_card (Finset.subset_inter hsub Subset.rfl); omega
    obtain ⟨a₂, ha2_A2, ha2_not⟩ := hA_ex
    simp only [A₁, Finset.mem_insert, Finset.mem_singleton, not_or] at ha2_not
    have hsub : spiderTwoTwoOne ⊑ swapSides G :=
      spiderTwoTwoOne_of_k23_left hn (swapSides_le h_le) ((swapSides_connected_iff G).mpr h_conn)
        hb01 ha01 (Ne.symm ha2_not.1) (Ne.symm ha2_not.2)
        ((swapSides_adj_inl_inr G b₀ a₀).mpr h00.symm)
        ((swapSides_adj_inl_inr G b₀ a₁).mpr h10.symm)
        ((swapSides_adj_inl_inr G b₀ a₂).mpr (hadj2 a₂ ha2_A2 b₀ (hB_eq ▸ by simp [B₁])).symm)
        ((swapSides_adj_inl_inr G b₁ a₀).mpr h01.symm)
        ((swapSides_adj_inl_inr G b₁ a₁).mpr h11.symm)
        ((swapSides_adj_inl_inr G b₁ a₂).mpr (hadj2 a₂ ha2_A2 b₁ (hB_eq ▸ by simp [B₁])).symm)
    by_contra hnot; exact (swapSides_free_iff G spiderTwoTwoOne).mpr hnot hsub
  have hA_lt : #(A₁ ∩ A₂) < 2 := by omega
  have hB_lt : #(B₁ ∩ B₂) < 2 := by omega
  interval_cases hAc : #(A₁ ∩ A₂) <;> interval_cases hBc : #(B₁ ∩ B₂)
  · exact spiderTwoTwoOne_of_disjoint_c4 h_conn ha01 hb01 h00 h10 h11 h01 h'00
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hAc))
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hBc))
  · have hsub : spiderTwoTwoOne ⊑ swapSides G := by
      have hk : #({b₀, b₁} ∩ ({b'₀, b'₁} : Finset (Fin n))) = 1 := hBc
      have hd : Disjoint ({a₀, a₁} : Finset (Fin n)) {a'₀, a'₁} :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hAc)
      exact spiderTwoTwoOne_of_one_common_left hb01 ha01 hb'01
        ((swapSides_adj_inl_inr G b₀ a₀).mpr h00.symm)
        ((swapSides_adj_inl_inr G b₁ a₀).mpr h01.symm)
        ((swapSides_adj_inl_inr G b₁ a₁).mpr h11.symm)
        ((swapSides_adj_inl_inr G b₀ a₁).mpr h10.symm)
        ((swapSides_adj_inl_inr G b'₀ a'₀).mpr h'00.symm)
        ((swapSides_adj_inl_inr G b'₁ a'₀).mpr h'01.symm) hk hd
    by_contra hnot; exact (swapSides_free_iff G spiderTwoTwoOne).mpr hnot hsub
  · exact spiderTwoTwoOne_of_one_common_left ha01 hb01 ha'01 h00 h10 h11 h01 h'00 h'10 hAc
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hBc))
  · exact spiderTwoTwoOne_of_adj_common ha01 hb01 ha'01 hb'01
      h00 h10 h11 h01 h'00 h'10 h'11 h'01 hAc hBc

/-- **Theorem 7 (4)**: For `3 ≤ n`,
`ex_{b,c}(n, S_{2,2,1}) = 2n`. -/
theorem bipartiteConnectedExtremalNumberSymm_spiderTwoTwoOne {n : ℕ} (hn : 3 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n spiderTwoTwoOne = 2 * n := by
  classical
  refine le_antisymm ?_ ?_
  · rw [bipartiteConnectedExtremalNumberSymm_def, ← Fintype.card_fin n,
      bipartiteConnectedExtremalNumber_le_iff]
    intro G _ h_le h_conn h_free
    have : Nonempty (Fin n ⊕ Fin n) := h_conn.nonempty
    simp only [Fintype.card_fin]
    by_contra hgt
    have hedge : 2 * n + 1 ≤ #G.edgeFinset := by omega
    have hcard1 : Nat.card (Fin n ⊕ Fin n) ≤ G.edgeSet.ncard := by
      rw [Nat.card_sum, Nat.card_fin, Set.ncard_eq_toFinset_card' G.edgeSet]
      have heq : G.edgeSet.toFinset = G.edgeFinset := by ext e; simp
      rw [heq]; omega
    obtain ⟨v₁, p₁, hp₁⟩ := exists_isCycle_of_card_le hcard1
    obtain ⟨heven₁, _⟩ := isCycle_even_four_le h_le hp₁
    by_cases h6_1 : 6 ≤ p₁.length
    · exact h_free (spiderTwoTwoOne_of_cycle_length_ge_six h_le h_conn hedge hp₁ h6_1)
    have hlen1 : p₁.length = 4 := by obtain ⟨k, hk⟩ := heven₁; omega
    have hne_nil : p₁.edges ≠ [] := by
      intro hnil; have := p₁.length_edges; rw [hnil] at this; simp at this; omega
    let e₁ := p₁.edges.head hne_nil
    have he₁_mem : e₁ ∈ p₁.edges := List.head_mem hne_nil
    have he₁_set : e₁ ∈ G.edgeSet := p₁.edges_subset_edgeSet he₁_mem
    have hnot_bridge : ¬ G.IsBridge e₁ := by
      rw [isBridge_iff_forall_cycle_notMem he₁_set]; push Not; exact ⟨v₁, p₁, hp₁, he₁_mem⟩
    let G' := G.deleteEdges ({e₁} : Set (Sym2 (Fin n ⊕ Fin n)))
    have hG'_conn : G'.Connected :=
      h_conn.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
    have hG'_le : G' ≤ completeBipartiteGraph (Fin n) (Fin n) :=
      (deleteEdges_le _).trans h_le
    have hG'_edges : #G'.edgeFinset = #G.edgeFinset - 1 := by
      have heq : G'.edgeFinset = G.edgeFinset \ {e₁} := by
        ext e; simp [G', edgeSet_deleteEdges]
      have he1_fin : e₁ ∈ G.edgeFinset := mem_edgeFinset.mpr he₁_set
      rw [heq, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem he1_fin]
    have hcard2 : Nat.card (Fin n ⊕ Fin n) ≤ G'.edgeSet.ncard := by
      rw [Nat.card_sum, Nat.card_fin, Set.ncard_eq_toFinset_card' G'.edgeSet]
      have heq : G'.edgeSet.toFinset = G'.edgeFinset := by ext e; simp
      rw [heq]; omega
    obtain ⟨v₂, p₂', hp₂'⟩ := exists_isCycle_of_card_le hcard2
    have hsub_G : ∀ e ∈ p₂'.edges, e ∈ G.edgeSet := fun e he ↦
      edgeSet_mono (deleteEdges_le _) (p₂'.edges_subset_edgeSet he)
    let p₂ : G.Walk v₂ v₂ := p₂'.transfer G hsub_G
    have hp₂ : p₂.IsCycle := (Walk.isCycle_transfer hsub_G).mpr hp₂'
    have he₁_not_p2 : e₁ ∉ p₂.edges := by
      rw [Walk.edges_transfer]; intro he
      have hset := p₂'.edges_subset_edgeSet he
      induction e₁ using Sym2.ind with
      | _ x y => simp [G'] at hset
    obtain ⟨heven₂, _⟩ := isCycle_even_four_le h_le hp₂
    by_cases h6_2 : 6 ≤ p₂.length
    · exact h_free (spiderTwoTwoOne_of_cycle_length_ge_six h_le h_conn hedge hp₂ h6_2)
    have hlen2 : p₂.length = 4 := by obtain ⟨k, hk⟩ := heven₂; omega
    exact h_free (spiderTwoTwoOne_of_two_c4 hn h_le h_conn hp₁ hp₂ hlen1 hlen2 he₁_mem he₁_not_p2)
  · have hdeg_none : spiderTwoTwoOne.degree none = 3 :=
      spiderGraph_degree_none fun i ↦ by fin_cases i <;> decide
    have hge := bipartiteConnectedExtremalNumberSymm_ge_of_maxDegree
      (F := spiderTwoTwoOne) (w₀ := none) (by omega) (n := n) (by omega)
    rw [hdeg_none] at hge
    simpa [Nat.mul_comm] using hge

end Theorem7Part4

end Papers.arxiv_2502_09052

