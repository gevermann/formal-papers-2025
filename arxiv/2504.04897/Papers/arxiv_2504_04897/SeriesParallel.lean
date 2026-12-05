module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Basic.Finite.Sum

/-!
# Two-Terminal Series-Parallel Simple Graphs

This module defines two-terminal series composition (`seriesCompose`), parallel composition
(`parallelCompose`), inductive two-terminal series-parallel simple graphs
(`IsTwoTerminalSeriesParallel`), and series-parallel simple graphs (`IsSeriesParallel`),
matching Section 2.2 of T. Calamoneri, F. Corò, and G. Paesani (`arXiv:2504.04897`).

## Main definitions

* `Papers.arxiv_2504_04897.seriesCompose`: merges sink `t₁` of `G₁` with source `s₂` of `G₂`.
* `Papers.arxiv_2504_04897.parallelCompose`: merges sources `s₁, s₂` and sinks `t₁, t₂`.
* `Papers.arxiv_2504_04897.IsTwoTerminalSeriesParallel`: inductive class of two-terminal
  series-parallel simple graphs.
* `Papers.arxiv_2504_04897.IsSeriesParallel`: simple graphs admitting source and sink terminals
  making them two-terminal series-parallel.
-/

public section

namespace Papers.arxiv_2504_04897

open SimpleGraph

universe u v

/-- **Series composition** of two-terminal graphs `(G₁, s₁, t₁)` and `(G₂, s₂, t₂)`: identifies
the sink `t₁` of `G₁` with the source `s₂` of `G₂`. -/
def seriesCompose {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) : SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ s₂}) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => G₁.Adj x y
    | Sum.inr y, Sum.inr w => G₂.Adj y.1 w.1
    | Sum.inl x, Sum.inr y => x = t₁ ∧ G₂.Adj s₂ y.1
    | Sum.inr y, Sum.inl x => x = t₁ ∧ G₂.Adj s₂ y.1
  symm := ⟨by
    intro a b h
    rcases a with x | y <;> rcases b with z | w
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | y
    · exact G₁.loopless.irrefl x h
    · exact G₂.loopless.irrefl y.1 h⟩

@[simp]
lemma seriesCompose_adj_inl_inl {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (x y : V₁) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl x) (Sum.inl y) ↔ G₁.Adj x y := Iff.rfl

@[simp]
lemma seriesCompose_adj_inr_inr {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (y w : {y : V₂ // y ≠ s₂}) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr y) (Sum.inr w) ↔ G₂.Adj y.1 w.1 := Iff.rfl

@[simp]
lemma seriesCompose_adj_inl_inr {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (x : V₁) (y : {y : V₂ // y ≠ s₂}) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl x) (Sum.inr y) ↔ x = t₁ ∧ G₂.Adj s₂ y.1 := Iff.rfl

@[simp]
lemma seriesCompose_adj_inr_inl {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (y : {y : V₂ // y ≠ s₂}) (x : V₁) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr y) (Sum.inl x) ↔ x = t₁ ∧ G₂.Adj s₂ y.1 := Iff.rfl

/-- **Parallel composition** of two-terminal graphs `(G₁, s₁, t₁)` and `(G₂, s₂, t₂)`: merges
sources `s₁` with `s₂` and sinks `t₁` with `t₂`. -/
def parallelCompose {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) :
    SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y =>
        G₁.Adj x y ∨ (x ≠ y ∧ ((x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)) ∧ G₂.Adj s₂ t₂)
    | Sum.inr y, Sum.inr w => G₂.Adj y.1 w.1
    | Sum.inl x, Sum.inr y => (x = s₁ ∧ G₂.Adj s₂ y.1) ∨ (x = t₁ ∧ G₂.Adj t₂ y.1)
    | Sum.inr y, Sum.inl x => (x = s₁ ∧ G₂.Adj y.1 s₂) ∨ (x = t₁ ∧ G₂.Adj y.1 t₂)
  symm := ⟨by
    intro a b h
    rcases a with x | y <;> rcases b with z | w
    · rcases h with h | ⟨hne, hpair, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hne.symm, hpair.symm.imp And.symm And.symm, h2⟩
    · exact h.imp (And.imp_right Adj.symm) (And.imp_right Adj.symm)
    · exact h.imp (And.imp_right Adj.symm) (And.imp_right Adj.symm)
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | y
    · rcases h with h | ⟨hne, _⟩
      · exact G₁.loopless.irrefl x h
      · exact hne rfl
    · exact G₂.loopless.irrefl y.1 h⟩

@[simp]
lemma parallelCompose_adj_inl_inl {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (x y : V₁) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl x) (Sum.inl y) ↔
      G₁.Adj x y ∨ (x ≠ y ∧ ((x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)) ∧ G₂.Adj s₂ t₂) := Iff.rfl

@[simp]
lemma parallelCompose_adj_inr_inr {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (y w : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr y) (Sum.inr w) ↔ G₂.Adj y.1 w.1 := Iff.rfl

@[simp]
lemma parallelCompose_adj_inl_inr {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (x : V₁) (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl x) (Sum.inr y) ↔
      (x = s₁ ∧ G₂.Adj s₂ y.1) ∨ (x = t₁ ∧ G₂.Adj t₂ y.1) := Iff.rfl

@[simp]
lemma parallelCompose_adj_inr_inl {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) (x : V₁) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr y) (Sum.inl x) ↔
      (x = s₁ ∧ G₂.Adj y.1 s₂) ∨ (x = t₁ ∧ G₂.Adj y.1 t₂) := Iff.rfl

private noncomputable def seriesComposeSwapIso {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁)
    (t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ : V₂) :
    seriesCompose G₁ t₁ G₂ s₂ ≃g seriesCompose G₂ s₂ G₁ t₁ where
  toEquiv := by
    classical
    exact
      { toFun := Sum.elim (fun x ↦ if hx : x = t₁ then Sum.inl s₂ else Sum.inr ⟨x, hx⟩)
          (fun y ↦ Sum.inl y.1)
        invFun := Sum.elim (fun y ↦ if hy : y = s₂ then Sum.inl t₁ else Sum.inr ⟨y, hy⟩)
          (fun x ↦ Sum.inl x.1)
        left_inv := fun a ↦ by
          rcases a with x | y
          · by_cases hx : x = t₁ <;> simp [hx]
          · simp [y.2]
        right_inv := fun b ↦ by
          rcases b with y | x
          · by_cases hy : y = s₂ <;> simp [hy]
          · simp [x.2] }
  map_rel_iff' := by
    intro a b
    rcases a with x | y <;> rcases b with z | w <;> dsimp
    · by_cases hx : x = t₁ <;> by_cases hz : z = t₁ <;>
        simp [hx, hz, G₁.adj_comm]
    · by_cases hx : x = t₁ <;> simp [hx, w.2]
    · by_cases hz : z = t₁ <;> simp [hz, y.2, G₂.adj_comm]
    · simp

private def parallelComposeSwapIso {V₁ : Type u} {V₂ : Type v} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) :
    parallelCompose G₁ s₁ t₁ G₂ s₂ t₂ ≃g parallelCompose G₁ t₁ s₁ G₂ t₂ s₂ where
  toEquiv := Equiv.sumCongr (Equiv.refl V₁)
    { toFun := fun y ↦ ⟨y.1, y.2.2, y.2.1⟩
      invFun := fun y ↦ ⟨y.1, y.2.2, y.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro a b
    rcases a with x | y <;> rcases b with z | w
    · simp [parallelCompose_adj_inl_inl, G₂.adj_comm, or_comm]
    · simp [parallelCompose_adj_inl_inr, or_comm]
    · simp [parallelCompose_adj_inr_inl, or_comm]
    · simp [parallelCompose_adj_inr_inr]

/-- A two-terminal simple graph `(G, s, t)` on `V : Type u` is **two-terminal series-parallel**
if it is obtained from a single edge `K₂` via graph isomorphisms, series compositions, and
parallel compositions. -/
inductive IsTwoTerminalSeriesParallel : ∀ {V : Type u}, SimpleGraph V → V → V → Prop where
  | edge {V : Type u} {G : SimpleGraph V} {s t : V} (hst : s ≠ t)
      (e : G ≃g completeGraph (Fin 2)) :
      IsTwoTerminalSeriesParallel G s t
  | iso {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂} (e : G₁ ≃g G₂) (hs : e s₁ = s₂) (ht : e t₁ = t₂) :
      IsTwoTerminalSeriesParallel G₁ s₁ t₁ → IsTwoTerminalSeriesParallel G₂ s₂ t₂
  | series {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂)
      (hne₂ : s₂ ≠ t₂) :
      IsTwoTerminalSeriesParallel (seriesCompose G₁ t₁ G₂ s₂) (Sum.inl s₁)
        (Sum.inr ⟨t₂, hne₂.symm⟩)
  | parallel {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂) :
      IsTwoTerminalSeriesParallel (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂) (Sum.inl s₁) (Sum.inl t₁)

/-- A simple graph `G` is **series-parallel** if it is two-terminal series-parallel for some
source `s` and sink `t`. -/
def IsSeriesParallel {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ s t : V, IsTwoTerminalSeriesParallel G s t

/-- The terminals of any two-terminal series-parallel graph are distinct. -/
theorem IsTwoTerminalSeriesParallel.ne {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : IsTwoTerminalSeriesParallel G s t) : s ≠ t := by
  induction h with
  | edge hst _ => exact hst
  | iso e hs ht _ ih => intro hst; exact ih (e.injective (hs.trans (hst.trans ht.symm)))
  | series _ _ _ _ _ => exact Sum.inl_ne_inr
  | parallel _ _ ih₁ _ => exact fun h ↦ ih₁ (Sum.inl.inj h)

/-- Two-terminal series-parallelness is symmetric in `s` and `t`. -/
theorem IsTwoTerminalSeriesParallel.symm {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : IsTwoTerminalSeriesParallel G s t) : IsTwoTerminalSeriesParallel G t s := by
  induction h with
  | edge hst e => exact IsTwoTerminalSeriesParallel.edge hst.symm e
  | iso e hs ht _ ih => exact IsTwoTerminalSeriesParallel.iso e ht hs ih
  | @series _ _ G₁ G₂ s₁ t₁ s₂ t₂ _ _ hne₂ ih₁ ih₂ =>
      have hne₁ : t₁ ≠ s₁ := ih₁.ne
      have hsub := IsTwoTerminalSeriesParallel.series ih₂ ih₁ hne₁
      refine IsTwoTerminalSeriesParallel.iso (seriesComposeSwapIso G₂ s₂ G₁ t₁) ?_ ?_ hsub
      · simp [seriesComposeSwapIso, hne₂.symm]
      · simp [seriesComposeSwapIso]
  | @parallel _ _ G₁ G₂ s₁ t₁ s₂ t₂ _ _ ih₁ ih₂ =>
      have hsub := IsTwoTerminalSeriesParallel.parallel ih₁ ih₂
      exact IsTwoTerminalSeriesParallel.iso (parallelComposeSwapIso G₁ t₁ s₁ G₂ t₂ s₂) rfl rfl hsub

/-- Every two-terminal series-parallel graph is series-parallel. -/
theorem IsTwoTerminalSeriesParallel.isSeriesParallel {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : IsTwoTerminalSeriesParallel G s t) : IsSeriesParallel G := ⟨s, t, h⟩

/-- Every two-terminal series-parallel graph has finite vertex set. -/
theorem IsTwoTerminalSeriesParallel.finite {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : IsTwoTerminalSeriesParallel G s t) : Finite V := by
  induction h with
  | edge _ e => exact Finite.of_equiv (Fin 2) e.toEquiv.symm
  | iso e _ _ _ ih => exact @Finite.of_equiv _ _ ih e.toEquiv
  | series _ _ _ ih₁ ih₂ => let _ := ih₁; let _ := ih₂; exact inferInstance
  | parallel _ _ ih₁ ih₂ => let _ := ih₁; let _ := ih₂; exact inferInstance

/-- `completeGraph (Fin 2)` is two-terminal series-parallel between any two distinct vertices. -/
theorem isTwoTerminalSeriesParallel_completeGraph_fin_two {s t : Fin 2} (hst : s ≠ t) :
    IsTwoTerminalSeriesParallel (completeGraph (Fin 2)) s t :=
  IsTwoTerminalSeriesParallel.edge hst Iso.refl

/-- Every path graph `pathGraph n` (`2 ≤ n`) is two-terminal series-parallel between `0` and
`n - 1`. -/
theorem isTwoTerminalSeriesParallel_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsTwoTerminalSeriesParallel (pathGraph n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
      have htop : pathGraph 2 = completeGraph (Fin 2) := by
        ext u v
        fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]
      rw [htop]
      exact isTwoTerminalSeriesParallel_completeGraph_fin_two
        (fun h ↦ by have := congrArg Fin.val h; simp at this)
  | succ m ih =>
      let G₁ := pathGraph (m + 2)
      let G₂ := completeGraph (Fin 2)
      have hser : IsTwoTerminalSeriesParallel (seriesCompose G₁ ⟨m + 1, by omega⟩ G₂ 0)
          (Sum.inl 0) (Sum.inr ⟨1, by decide⟩) :=
        IsTwoTerminalSeriesParallel.series (ih (by omega))
          (isTwoTerminalSeriesParallel_completeGraph_fin_two (by decide)) (by decide)
      let eFun : Fin (m + 2) ⊕ {y : Fin 2 // y ≠ 0} → Fin (m + 3) :=
        Sum.elim Fin.castSucc (fun _ ↦ Fin.last (m + 2))
      let eInv : Fin (m + 3) → Fin (m + 2) ⊕ {y : Fin 2 // y ≠ 0} := fun k ↦
        if hk : k.1 < m + 2 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨1, by decide⟩
      let eqv : Fin (m + 2) ⊕ {y : Fin 2 // y ≠ 0} ≃ Fin (m + 3) :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun a ↦ by
            rcases a with x | y
            · simp [eFun, eInv, x.isLt]
            · have hy1 : y.1 = 1 := by omega
              simp only [eFun, Sum.elim_inr, eInv, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
                Sum.inr.injEq]
              exact Subtype.ext (Fin.ext (by simp [hy1]))
          right_inv := fun k ↦ by
            by_cases hk : k.1 < m + 2
            · simp [eInv, eFun, hk]
            · have hkeq : k = Fin.last (m + 2) := Fin.ext (by rw [Fin.val_last]; omega)
              simp [eInv, eFun, hkeq] }
      let isoP : seriesCompose G₁ ⟨m + 1, by omega⟩ G₂ 0 ≃g pathGraph (m + 3) :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro a b
            rcases a with x | y <;> rcases b with z | w <;>
              simp only [Equiv.coe_fn_mk, eqv, eFun, Sum.elim_inl, Sum.elim_inr,
                seriesCompose_adj_inl_inl, seriesCompose_adj_inr_inr,
                seriesCompose_adj_inl_inr, seriesCompose_adj_inr_inl, G₁, G₂]
            · simp [pathGraph_adj]
            · have hw1 : w.1 = 1 := by omega
              simp only [hw1, top_adj, ne_eq, zero_ne_one, not_false_eq_true, and_true,
                pathGraph_adj, Fin.val_castSucc, Fin.val_last]
              constructor
              · rintro (h | h) <;> exact Fin.ext (by dsimp; have := x.isLt; omega)
              · intro hx; left; rw [hx]
            · have hy1 : y.1 = 1 := by omega
              simp only [hy1, top_adj, ne_eq, zero_ne_one, not_false_eq_true, and_true,
                pathGraph_adj, Fin.val_castSucc, Fin.val_last]
              constructor
              · rintro (h | h) <;> exact Fin.ext (by dsimp; have := z.isLt; omega)
              · intro hz; right; rw [hz]
            · have hy1 : y.1 = 1 := by omega
              have hw1 : w.1 = 1 := by omega
              simp [hy1, hw1] }
      refine IsTwoTerminalSeriesParallel.iso isoP ?_ ?_ hser
      · simp [isoP, eqv, eFun]
      · simp [isoP, eqv, eFun, Fin.last]

end Papers.arxiv_2504_04897
