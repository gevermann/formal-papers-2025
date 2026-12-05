module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18637.HypergraphConnectivity
public import Papers.arxiv_2508_18637.Reduction

import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Layered Auxiliary Graphs and Stages `G₁`, `G₂`, `G₃` (Section 2, Steps 1–4)

This module formalizes Steps 1–4 of Section 2 of Chandrasekaran–Chekuri–Kulkarni
(`arXiv:2508.18637`):
- `layeredGraph`: the tripartite graph `V₀ ⊕ H.edges ⊕ S` used for `G₁`, `G₂`, and `G₃`.
- Step 2 (`elemConn_G1_eq_elemConn_G0`): expanding `s` in the Levi graph `G₀` into a clique `S₁`
  with a matching to `H.incEdges s` preserves all pairwise element-connectivities on `V₀`.
- Step 3 (`exists_G2_reduction`): repeated Chekuri–Korula reductions on edges inside the gadget
  yield `G₂` with an independent gadget `S₂`.
- Step 4 (`SplittingOffStageG3`, `exists_splittingOffStageG3`): choosing a minimal subset
  `K ⊆ H.incEdges s` of surviving edges between `H.edges` and `S₂` yields `G₃`.

## Main definitions

- `Papers.arxiv_2508_18637.layeredGraph`: parameterized tripartite graph `V₀ ⊕ H.edges ⊕ S`.
- `Papers.arxiv_2508_18637.layeredTerminals`: terminal set `V₀` embedded in `V₀ ⊕ H.edges ⊕ S`.
- `Papers.arxiv_2508_18637.SplittingOffStageG3`: packaged stage `(S₂, φ, K)` for `G₃`.

## Main results

- `Papers.arxiv_2508_18637.elemConn_G1_eq_elemConn_G0`: `κ'_{G₁}(u, v) = κ'_{G₀}(u, v)`.
- `Papers.arxiv_2508_18637.exists_G2_reduction`: existence of `G₂` with independent `S₂`.
- `Papers.arxiv_2508_18637.exists_splittingOffStageG3`: existence of edge-minimal stage `G₃`.

## References

- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Section 2.
-/

public section

namespace Papers.arxiv_2508_18637

open Finset SimpleGraph

universe u v

section LayeredGraphs

variable {V : Type u} {E : Type v}

/-- The parameterized graph on `V₀ ⊕ H.edges ⊕ S`, where `V₀ = H.verts.erase s`, `H.edges` are
hyperedge nodes, `S` is the gadget vertex set (`S₁` in `G₁`, `S₂` in `G₂` and `G₃`), `φ` maps
each hyperedge incident to `s` to its neighbor in `S`, `K ⊆ H.incEdges s` is the subset of
remaining `E`–`S` edges, and `GS` is the graph on `S`. -/
@[expose] def layeredGraph [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S) :
    SimpleGraph (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S) where
  Adj x y := match x, y with
    | Sum.inl w, Sum.inr (Sum.inl e) => w.1 ∈ H.inc e.1
    | Sum.inr (Sum.inl e), Sum.inl w => w.1 ∈ H.inc e.1
    | Sum.inr (Sum.inl e), Sum.inr (Sum.inr a) =>
        e.1 ∈ K ∧ ∃ h : e.1 ∈ H.incEdges s, φ ⟨e.1, h⟩ = a
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inl e) =>
        e.1 ∈ K ∧ ∃ h : e.1 ∈ H.incEdges s, φ ⟨e.1, h⟩ = a
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => GS.Adj a b
    | _, _ => False
  symm := ⟨by
    rintro (w₁ | e₁ | a₁) (w₂ | e₂ | a₂) h <;> dsimp only at h ⊢ <;>
      first | exact h | exact GS.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (w | e | a) h <;> first | exact GS.loopless.irrefl a h | exact h⟩

/-- Adjacency projection lemmas for `layeredGraph`. -/
theorem layeredGraph_adj_inl_inl [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (w₁ w₂ : ↥(H.verts.erase s)) :
    (layeredGraph H s S φ K GS).Adj (Sum.inl w₁) (Sum.inl w₂) ↔ False := Iff.rfl

theorem layeredGraph_adj_inl_inr_inl [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (w : ↥(H.verts.erase s)) (e : ↥H.edges) :
    (layeredGraph H s S φ K GS).Adj (Sum.inl w) (Sum.inr (Sum.inl e)) ↔ w.1 ∈ H.inc e.1 := Iff.rfl

theorem layeredGraph_adj_inl_inr_inr [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (w : ↥(H.verts.erase s)) (a : S) :
    (layeredGraph H s S φ K GS).Adj (Sum.inl w) (Sum.inr (Sum.inr a)) ↔ False := Iff.rfl

theorem layeredGraph_adj_inr_inl_inl [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (e : ↥H.edges) (w : ↥(H.verts.erase s)) :
    (layeredGraph H s S φ K GS).Adj (Sum.inr (Sum.inl e)) (Sum.inl w) ↔ w.1 ∈ H.inc e.1 := Iff.rfl

theorem layeredGraph_adj_inr_inl_inr_inl [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (e₁ e₂ : ↥H.edges) :
    (layeredGraph H s S φ K GS).Adj (Sum.inr (Sum.inl e₁)) (Sum.inr (Sum.inl e₂)) ↔ False :=
  Iff.rfl

theorem layeredGraph_adj_inr_inl_inr_inr [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (e : ↥H.edges) (a : S) :
    (layeredGraph H s S φ K GS).Adj (Sum.inr (Sum.inl e)) (Sum.inr (Sum.inr a)) ↔
      e.1 ∈ K ∧ ∃ h : e.1 ∈ H.incEdges s, φ ⟨e.1, h⟩ = a := Iff.rfl

theorem layeredGraph_adj_inr_inr_inl [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (a : S) (w : ↥(H.verts.erase s)) :
    (layeredGraph H s S φ K GS).Adj (Sum.inr (Sum.inr a)) (Sum.inl w) ↔ False := Iff.rfl

theorem layeredGraph_adj_inr_inr_inr_inl [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (a : S) (e : ↥H.edges) :
    (layeredGraph H s S φ K GS).Adj (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl e)) ↔
      e.1 ∈ K ∧ ∃ h : e.1 ∈ H.incEdges s, φ ⟨e.1, h⟩ = a := Iff.rfl

theorem layeredGraph_adj_inr_inr_inr_inr [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (a b : S) :
    (layeredGraph H s S φ K GS).Adj (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) ↔ GS.Adj a b :=
  Iff.rfl

/-- The terminal vertex set `V₀ = H.verts.erase s` inside `layeredGraph`. -/
noncomputable def layeredTerminals [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) : Finset (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S) := by
  classical
  exact Finset.univ.image Sum.inl

theorem mem_layeredTerminals_iff [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (x : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S) :
    x ∈ layeredTerminals H s S ↔ ∃ w : ↥(H.verts.erase s), x = Sum.inl w := by
  classical
  simp [layeredTerminals, eq_comm]

theorem inl_mem_layeredTerminals [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (w : ↥(H.verts.erase s)) :
    Sum.inl w ∈ layeredTerminals H s S :=
  (mem_layeredTerminals_iff H s S _).2 ⟨w, rfl⟩

theorem inr_notMem_layeredTerminals [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (z : ↥H.edges ⊕ S) :
    Sum.inr z ∉ layeredTerminals H s S := by
  rw [mem_layeredTerminals_iff]
  rintro ⟨_, h⟩
  cases h

/-- **Step 2 of Lemma 2.1 (`main.tex:444-445`)**: replacing terminal `s` in `G₀ = H.leviGraph`
with a clique `S₁` of size `deg(s)` (forming `G₁`) preserves pairwise element-connectivity among
all distinct terminals `u, v ∈ V₀`. -/
theorem elemConn_G1_eq_elemConn_G0 [DecidableEq V] (H : MultiHypergraph V E) (s : V)
    {u v : ↥(H.verts.erase s)} (huv : (u : V) ≠ (v : V)) :
    let S₁ : Type (max u v) := ULift.{u} ↥(H.incEdges s)
    let G₁ := layeredGraph H s S₁ ULift.up (H.incEdges s) ⊤
    let u₀ : H.verts := ⟨u.1, (Finset.mem_erase.1 u.2).2⟩
    let v₀ : H.verts := ⟨v.1, (Finset.mem_erase.1 v.2).2⟩
    elemConn G₁ (layeredTerminals H s S₁) (Sum.inl u) (Sum.inl v) =
      elemConn H.leviGraph (leviTerminals H) (Sum.inl u₀) (Sum.inl v₀) := by
  classical
  intro S₁ G₁ u₀ v₀
  have huv_G1 : (Sum.inl u : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁) ≠ Sum.inl v :=
    fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h))
  have huv_G0 : (Sum.inl u₀ : H.verts ⊕ H.edges) ≠ Sum.inl v₀ :=
    fun h ↦ huv (congrArg (Subtype.val : ↥H.verts → V) (Sum.inl.inj h))
  refine le_antisymm ?_ ?_
  · -- `κ'_{G₁}(u, v) ≤ κ'_{G₀}(u, v) = λ_H(u, v)`.
    rw [← hyperedgeConn_eq_elemConn_leviGraph H huv]
    obtain ⟨U, hUsub, huU, hvU, hUcard⟩ := exists_cutCard_eq_hyperedgeConn H u₀.2 huv
    let X : Finset (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁) :=
      (Finset.univ.filter fun e : H.edges ↦ e.1 ∈ H.cutEdges U).image (fun e ↦ Sum.inr (Sum.inl e))
    -- Note: if `s ∈ U`, every `s_e` reached from `u` stays on the `U`-side; if `s ∉ U`, no `s_e`
    -- is reachable from `u` without crossing `H.cutEdges U`.
    have hcut : IsElemCut G₁ (layeredTerminals H s S₁) (Sum.inl u) (Sum.inl v) X ∅ := by
      refine ⟨?_, by simp, fun p ↦ Or.inl ?_⟩
      · rw [Finset.disjoint_left]
        intro z hzX hzT
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hzX
        exact inr_notMem_layeredTerminals H s S₁ _ hzT
      · by_contra hnot
        push Not at hnot
        -- Invariant along any walk in `G₁ - X` starting at `u ∈ U`:
        -- `Sum.inl w` has `w.1 ∈ U`; `Sum.inr (Sum.inl e)` has `∃ a ∈ H.inc e.1, a ∈ U` (hence
        -- ALL vertices of `H.inc e.1` lie in `U`, since `e.1 ∉ H.cutEdges U`!);
        -- `Sum.inr (Sum.inr a)` implies `s ∈ U`!
        let Inv (z : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁) : Prop :=
          match z with
          | Sum.inl w => w.1 ∈ U
          | Sum.inr (Sum.inl e) => ∀ a ∈ H.inc e.1, a ∈ U
          | Sum.inr (Sum.inr _) => s ∈ U
        have hstep : ∀ {x y}, G₁.Adj x y → x ∉ X → y ∉ X → Inv x → Inv y := by
          intro x y hadj _ hyX hxInv
          have hnotcut : ∀ e : H.edges, (Sum.inr (Sum.inl e) : _ ⊕ _ ⊕ S₁) ∉ X →
              (∃ a ∈ H.inc e.1, a ∈ U) → ∀ b ∈ H.inc e.1, b ∈ U := by
            intro e heX ⟨a, hae, haU⟩ b hbe
            by_contra hbU
            apply heX
            exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              MultiHypergraph.mem_cutEdges_iff.2 ⟨e.2, ⟨a, hae, haU⟩, ⟨b, hbe, hbU⟩⟩⟩, rfl⟩
          cases x with
          | inl w =>
            cases y with
            | inl w' => exact False.elim hadj
            | inr y' =>
              cases y' with
              | inl e => exact hnotcut e hyX ⟨w.1, hadj, hxInv⟩
              | inr a => exact False.elim hadj
          | inr x' =>
            cases x' with
            | inl e =>
              cases y with
              | inl w => exact hxInv w.1 hadj
              | inr y' =>
                cases y' with
                | inl e' => exact False.elim hadj
                | inr a => exact hxInv s (MultiHypergraph.mem_incEdges_iff.1 hadj.1).2
            | inr a =>
              cases y with
              | inl w => exact False.elim hadj
              | inr y' =>
                cases y' with
                | inl e =>
                  exact hnotcut e hyX ⟨s, (MultiHypergraph.mem_incEdges_iff.1 hadj.1).2, hxInv⟩
                | inr b => exact hxInv
        have hwalk : ∀ {x y} (q : G₁.Walk x y), (∀ z ∈ q.support, z ∉ X) → Inv x → Inv y := by
          intro x y q
          induction q with
          | nil => intro _ hx; exact hx
          | cons hadj rest ih =>
            intro hqX hx
            exact ih (fun z hz ↦ hqX z (List.mem_cons_of_mem _ hz))
              (hstep hadj (hqX _ List.mem_cons_self)
                (hqX _ (List.mem_cons_of_mem _ rest.start_mem_support)) hx)
        exact hvU (hwalk p hnot huU)
    have hXcard : #X = H.cutCard U := by
      rw [H.cutCard_def,
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))]
      refine Finset.card_bij (fun (e : H.edges) _ ↦ e.1)
        (fun e he ↦ (Finset.mem_filter.1 he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, H.cutEdges_subset_edges U he⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩)
    have hle := elemConn_le_of_isElemCut hcut
    simp only [Finset.card_empty, add_zero, hXcard, hUcard] at hle
    exact hle
  · -- `κ'_{G₀}(u, v) = λ_H(u, v) ≤ κ'_{G₁}(u, v)`: project a minimum cut `(X, F)` in `G₁`
    -- to a hyperedge set `X₀ ⊆ H.edges` of size `≤ #X + #F` using the clique-cut bound `a*b ≥ a`.
    rw [← hyperedgeConn_eq_elemConn_leviGraph H huv]
    obtain ⟨X, F, hcut, hcard⟩ :=
      exists_isElemCut_card_eq_elemConn G₁ (layeredTerminals H s S₁) huv_G1
    -- Split `F` into clique edges `F_cl` (inside `S₁`) and non-clique edges `F_nc`.
    let isCliqueEdge (ed : Sym2 (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁)) : Prop :=
      ∃ a b : S₁, ed = s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b))
    let F_cl := F.filter isCliqueEdge
    let F_nc := F.filter (fun ed ↦ ¬ isCliqueEdge ed)
    have hF_split : #F = #F_nc + #F_cl := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1 h2)]
      congr 1; ext ed
      simp only [Finset.mem_union, Finset.mem_filter]; tauto
    -- Base deleted hyperedges from `X` and `F_nc`:
    let Xe_from_X : Finset E :=
      (Finset.univ.filter fun e : H.edges ↦
        (Sum.inr (Sum.inl e) : _ ⊕ _ ⊕ S₁) ∈ X).image Subtype.val ∪
      (Finset.univ.filter fun a : S₁ ↦
        (Sum.inr (Sum.inr a) : _ ⊕ _ ⊕ S₁) ∈ X).image (fun a ↦ a.down.1)
    have hXeX_card : #Xe_from_X ≤ #X := by
      let fX (z : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁) : Option E :=
        match z with
        | Sum.inl _ => none
        | Sum.inr (Sum.inl e) => some e.1
        | Sum.inr (Sum.inr a) => some a.down.1
      have hsub : Xe_from_X ⊆ X.biUnion fun z ↦ match fX z with | some e => {e} | none => ∅ := by
        intro e he
        rcases Finset.mem_union.1 he with h1 | h2
        · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 h1
          exact Finset.mem_biUnion.2
            ⟨Sum.inr (Sum.inl e'), (Finset.mem_filter.1 he').2, by simp [fX]⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h2
          exact Finset.mem_biUnion.2 ⟨Sum.inr (Sum.inr a), (Finset.mem_filter.1 ha).2, by simp [fX]⟩
      calc #Xe_from_X ≤ #(X.biUnion fun z ↦ match fX z with | some e => {e} | none => ∅) :=
            Finset.card_le_card hsub
        _ ≤ ∑ z ∈ X, #(match fX z with | some e => ({e} : Finset E) | none => ∅) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ X, 1 := Finset.sum_le_sum fun z _ ↦ by cases fX z <;> simp
        _ = #X := by simp
    let extractNC (ed : Sym2 (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁)) : Option E :=
      if h : ∃ e : H.edges, (Sum.inr (Sum.inl e) : _ ⊕ _ ⊕ S₁) ∈ ed then some h.choose.1 else none
    let Xe_from_Fnc : Finset E :=
      F_nc.biUnion fun ed ↦ match extractNC ed with | some e => {e} | none => ∅
    have hXeFnc_card : #Xe_from_Fnc ≤ #F_nc := by
      calc #Xe_from_Fnc
          ≤ ∑ ed ∈ F_nc, #(match extractNC ed with | some e => ({e} : Finset E) | none => ∅) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ed ∈ F_nc, 1 := Finset.sum_le_sum fun ed _ ↦ by cases extractNC ed <;> simp
        _ = #F_nc := by simp
    have hmem_Fnc : ∀ (e : H.edges) (z : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁),
        (∀ e' : H.edges, z ≠ Sum.inr (Sum.inl e')) →
        s(Sum.inr (Sum.inl e), z) ∈ F → e.1 ∈ Xe_from_Fnc := by
      intro e z hz hmem
      have hnotcl : ¬ isCliqueEdge s(Sum.inr (Sum.inl e), z) := by
        rintro ⟨a, b, heq⟩
        rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      refine Finset.mem_biUnion.2 ⟨s(Sum.inr (Sum.inl e), z),
        Finset.mem_filter.2 ⟨hmem, hnotcl⟩, ?_⟩
      have hex : ∃ e' : H.edges, (Sum.inr (Sum.inl e') : _ ⊕ _ ⊕ S₁) ∈ s(Sum.inr (Sum.inl e), z) :=
        ⟨e, Sym2.mem_mk_left _ _⟩
      have hch : hex.choose = e := by
        have hm := hex.choose_spec
        rw [Sym2.mem_iff] at hm
        rcases hm with h1 | h2
        · exact Sum.inl.inj (Sum.inr.inj h1)
        · exact (hz hex.choose h2.symm).elim
      simp only [extractNC, hex, ↓reduceDIte, hch, Finset.mem_singleton]
    -- Reachability from `u` in `G₁ - X - F`.
    let ReachU (z : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S₁) : Prop :=
      ∃ p : G₁.Walk (Sum.inl u) z, (∀ x ∈ p.support, x ∉ X) ∧ (∀ ed ∈ p.edges, ed ∉ F)
    let A : Finset S₁ := Finset.univ.filter fun a : S₁ ↦
      (Sum.inr (Sum.inr a) : _ ⊕ _ ⊕ S₁) ∉ X ∧ ReachU (Sum.inr (Sum.inr a))
    let B : Finset S₁ := Finset.univ.filter fun a : S₁ ↦
      (Sum.inr (Sum.inr a) : _ ⊕ _ ⊕ S₁) ∉ X ∧ ¬ ReachU (Sum.inr (Sum.inr a))
    -- Every pair `(a, b) ∈ A × B` has its clique edge in `F_cl`!
    have hAB_cl : #A * #B ≤ #F_cl := by
      have hprod : #(A ×ˢ B) ≤ #F_cl := by
        refine Finset.card_le_card_of_injOn
          (fun p : S₁ × S₁ ↦ s(Sum.inr (Sum.inr p.1), Sum.inr (Sum.inr p.2)))
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        · rcases Finset.mem_product.1 hp with ⟨ha, hb⟩
          rcases Finset.mem_filter.1 ha with ⟨_, _, haR⟩
          rcases Finset.mem_filter.1 hb with ⟨_, hbX, hbR⟩
          have hab : p.1 ≠ p.2 := fun h ↦ hbR (h ▸ haR)
          have hmemF : s(Sum.inr (Sum.inr p.1), Sum.inr (Sum.inr p.2)) ∈ F := by
            by_contra hnotF
            obtain ⟨q, hqX, hqF⟩ := haR
            have hadj : G₁.Adj (Sum.inr (Sum.inr p.1)) (Sum.inr (Sum.inr p.2)) := hab
            apply hbR
            refine ⟨q.concat hadj, fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
            · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
              exact hz.elim (hqX z) (fun h ↦ h ▸ hbX)
            · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append,
                List.mem_append, List.mem_singleton] at hed
              exact hed.elim (hqF ed) (fun h ↦ h ▸ hnotF)
          exact Finset.mem_filter.2 ⟨hmemF, p.1, p.2, rfl⟩
        · rcases Finset.mem_product.1 hp₁ with ⟨ha₁, hb₁⟩
          rcases Finset.mem_product.1 hp₂ with ⟨ha₂, hb₂⟩
          rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext (Sum.inr.inj (Sum.inr.inj h1)) (Sum.inr.inj (Sum.inr.inj h2))
          · exfalso
            have h1' : p₁.1 = p₂.2 := Sum.inr.inj (Sum.inr.inj h1)
            exact (Finset.mem_filter.1 hb₂).2.2 (h1' ▸ (Finset.mem_filter.1 ha₁).2.2)
      rwa [Finset.card_product] at hprod
    -- Extra deleted hyperedges: if `B.Nonempty`, delete `A` (cost `#A ≤ #A * #B ≤ #F_cl`),
    -- else delete nothing (every `a ∉ X` is in `A`, so no `a ∉ X` reaches `v`, symmetrically!).
    let X_extra : Finset E := if B.Nonempty then A.image (fun a ↦ a.down.1) else ∅
    have hXextra_card : #X_extra ≤ #F_cl := by
      by_cases hB : B.Nonempty
      · simp only [X_extra, hB, ↓reduceIte]
        have hB1 : 1 ≤ #B := Finset.one_le_card.2 hB
        calc #(A.image fun a : S₁ ↦ a.down.1) ≤ #A := Finset.card_image_le
          _ ≤ #A * #B := Nat.le_mul_of_pos_right #A hB1
          _ ≤ #F_cl := hAB_cl
      · simp [X_extra, hB]
    let X₀ : Finset E := Xe_from_X ∪ Xe_from_Fnc ∪ X_extra
    have hX₀_card : #X₀ ≤ #X + #F := by
      calc #X₀ ≤ #(Xe_from_X ∪ Xe_from_Fnc) + #X_extra := Finset.card_union_le _ _
        _ ≤ #Xe_from_X + #Xe_from_Fnc + #X_extra := add_le_add (Finset.card_union_le _ _) le_rfl
        _ ≤ #X + #F_nc + #F_cl := add_le_add (add_le_add hXeX_card hXeFnc_card) hXextra_card
        _ = #X + #F := by omega
    -- Show `u.1` and `v.1` are disconnected in `H' := H.deleteEdges X₀`!
    let H' := H.deleteEdges X₀
    have hnot_reach : ¬ H'.VertReachable u.1 v.1 := by
      intro hreach
      -- Helper: any walk in `H'` avoiding `s` lifts to a walk in `G₁ - X - F`.
      have hlift_no_s : ∀ {x y : V} (p : Hyperwalk H' x y),
          s ∉ p.verts →
          ∀ (hx : x ∈ H.verts.erase s) (hy : y ∈ H.verts.erase s),
          ∃ q : G₁.Walk (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩),
            (∀ z ∈ q.support, z ∉ X) ∧ (∀ ed ∈ q.edges, ed ∉ F) := by
        intro x y p
        induction p with
        | nil hu' =>
          rename_i z
          intro _ hx hy
          have hxz : (Sum.inl ⟨z, hx⟩ : _ ⊕ _ ⊕ S₁) ∉ X :=
            Finset.disjoint_right.1 hcut.1 (inl_mem_layeredTerminals H s S₁ _)
          exact ⟨.nil, by simp [hxz], by simp⟩
        | cons e heH' hxinc hwinc rest ih =>
          rename_i x₁ w₁ y₁
          intro hns hx hy
          have hws : w₁ ≠ s := fun h ↦ hns (List.mem_cons_of_mem _ (by
            cases rest <;> simp [Hyperwalk.verts_nil, Hyperwalk.verts_cons, h]))
          rcases MultiHypergraph.mem_deleteEdges_edges_iff.1 heH' with ⟨heH, henotX₀⟩
          rw [MultiHypergraph.deleteEdges_inc_of_notMem henotX₀] at hxinc hwinc
          have hwV : w₁ ∈ H.verts.erase s :=
            Finset.mem_erase.2 ⟨hws, H.inc_subset_verts heH hwinc⟩
          obtain ⟨q, hqX, hqF⟩ := ih (fun h ↦ hns (List.mem_cons_of_mem _ h)) hwV hy
          let e' : H.edges := ⟨e, heH⟩
          have henotX : (Sum.inr (Sum.inl e') : _ ⊕ _ ⊕ S₁) ∉ X := fun h ↦
            henotX₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩))))
          have hadj1 : G₁.Adj (Sum.inl ⟨x₁, hx⟩) (Sum.inr (Sum.inl e')) := hxinc
          have hadj2 : G₁.Adj (Sum.inr (Sum.inl e')) (Sum.inl ⟨w₁, hwV⟩) := hwinc
          have hed1 : s(Sum.inl ⟨x₁, hx⟩, Sum.inr (Sum.inl e')) ∉ F := fun h ↦
            henotX₀ (Finset.mem_union_left _ (Finset.mem_union_right _
              (hmem_Fnc e' (Sum.inl ⟨x₁, hx⟩) (fun _ h' ↦ by cases h')
                (Sym2.eq_swap ▸ h))))
          have hed2 : s(Sum.inr (Sum.inl e'), Sum.inl ⟨w₁, hwV⟩) ∉ F := fun h ↦
            henotX₀ (Finset.mem_union_left _ (Finset.mem_union_right _
              (hmem_Fnc e' (Sum.inl ⟨w₁, hwV⟩) (fun _ h' ↦ by cases h') h)))
          refine ⟨SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 q),
            fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | rfl | hzq
            · exact Finset.disjoint_right.1 hcut.1 (inl_mem_layeredTerminals H s S₁ _)
            · exact henotX
            · exact hqX z hzq
          · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hed
            rcases hed with rfl | rfl | hedq
            · exact hed1
            · exact hed2
            · exact hqF ed hedq
      -- Helper: if `x ∈ V₀` reaches `s` in `H'` via a single edge `e`, then `s_e` is reachable
      -- from `x` in `G₁ - X - F`!
      have hreach_edge_to_S1 : ∀ {x : V} (hx : x ∈ H.verts.erase s) {e : E},
          e ∈ H'.edges → x ∈ H'.inc e → s ∈ H'.inc e →
          ∃ a : S₁, a.down.1 = e ∧ (Sum.inr (Sum.inr a) : _ ⊕ _ ⊕ S₁) ∉ X ∧
            ∃ q : G₁.Walk (Sum.inl ⟨x, hx⟩) (Sum.inr (Sum.inr a)),
              (∀ z ∈ q.support, z ∉ X) ∧ (∀ ed ∈ q.edges, ed ∉ F) := by
        intro x hx e heH' hxinc hsinc
        rcases MultiHypergraph.mem_deleteEdges_edges_iff.1 heH' with ⟨heH, henotX₀⟩
        rw [MultiHypergraph.deleteEdges_inc_of_notMem henotX₀] at hxinc hsinc
        have heEs : e ∈ H.incEdges s := MultiHypergraph.mem_incEdges_iff.2 ⟨heH, hsinc⟩
        let e' : H.edges := ⟨e, heH⟩
        let a : S₁ := ULift.up ⟨e, heEs⟩
        have henotX : (Sum.inr (Sum.inl e') : _ ⊕ _ ⊕ S₁) ∉ X := fun h ↦
          henotX₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩))))
        have hanotX : (Sum.inr (Sum.inr a) : _ ⊕ _ ⊕ S₁) ∉ X := fun h ↦
          henotX₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩))))
        have hadj1 : G₁.Adj (Sum.inl ⟨x, hx⟩) (Sum.inr (Sum.inl e')) := hxinc
        have hadj2 : G₁.Adj (Sum.inr (Sum.inl e')) (Sum.inr (Sum.inr a)) := ⟨heEs, heEs, rfl⟩
        have hed1 : s(Sum.inl ⟨x, hx⟩, Sum.inr (Sum.inl e')) ∉ F := fun h ↦
          henotX₀ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hmem_Fnc e' (Sum.inl ⟨x, hx⟩) (fun _ h' ↦ by cases h')
              (Sym2.eq_swap ▸ h))))
        have hed2 : s(Sum.inr (Sum.inl e'), Sum.inr (Sum.inr a)) ∉ F := fun h ↦
          henotX₀ (Finset.mem_union_left _ (Finset.mem_union_right _
            (hmem_Fnc e' (Sum.inr (Sum.inr a)) (fun _ h' ↦ by cases Sum.inr.inj h') h)))
        refine ⟨a, rfl, hanotX, SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil),
          fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.disjoint_right.1 hcut.1 (inl_mem_layeredTerminals H s S₁ _)
          · exact henotX
          · exact hanotX
        · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hed
          rcases hed with rfl | rfl
          · exact hed1
          · exact hed2
      -- Convert `H'.VertReachable u.1 v.1` into a `Hyperwalk H' u.1 v.1`.
      have hrel_to_hw : ∀ {x y : V}, Relation.ReflTransGen H'.Adj x y →
          x ∈ H'.verts → y ∈ H'.verts → Nonempty (Hyperwalk H' x y) := by
        intro x y hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => intro hx _; exact ⟨Hyperwalk.nil hx⟩
        | head hadj _ ih =>
          intro hx hy
          rcases hadj with ⟨e, he, hxinc, hwinc⟩
          obtain ⟨q⟩ := ih (H'.inc_subset_verts he hwinc) hy
          exact ⟨Hyperwalk.cons e he hxinc hwinc q⟩
      obtain ⟨hw⟩ := hrel_to_hw hreach.2.2 hreach.1 hreach.2.1
      by_cases hs_on : s ∈ hw.verts
      · -- Split `hw` at its FIRST visit to `s` (prefix `u → ... → x —e₁— s`) and its LAST visit
        -- to `s` (suffix `s —e₂— y → ... → v`)!
        have hfirst : ∀ {x y : V} (p : Hyperwalk H' x y), x ≠ s → s ∈ p.verts →
            ∃ (x' : V) (p₁ : Hyperwalk H' x x') (e₁ : E),
              s ∉ p₁.verts ∧ e₁ ∈ H'.edges ∧ x' ∈ H'.inc e₁ ∧ s ∈ H'.inc e₁ := by
          intro x y p
          induction p with
          | nil => intro hxs hs; simp [Hyperwalk.verts_nil] at hs; exact (hxs hs.symm).elim
          | cons e he hxinc hwinc rest ih =>
            rename_i x₁ w₁ y₁
            intro hx₁s hs
            by_cases hws : w₁ = s
            · subst hws
              exact ⟨x₁, Hyperwalk.nil (H'.inc_subset_verts he hxinc), e,
                by simp [Hyperwalk.verts_nil, Ne.symm hx₁s], he, hxinc, hwinc⟩
            · have hs_rest : s ∈ rest.verts := by
                simp only [Hyperwalk.verts_cons, List.mem_cons] at hs
                exact hs.resolve_left (Ne.symm hx₁s)
              obtain ⟨x', p₁, e₁, hns, he₁, hx'e₁, hse₁⟩ := ih hws hs_rest
              exact ⟨x', Hyperwalk.cons e he hxinc hwinc p₁, e₁,
                by simp [Hyperwalk.verts_cons, Ne.symm hx₁s, hns], he₁, hx'e₁, hse₁⟩
        have hlast : ∀ {x y : V} (p : Hyperwalk H' x y), y ≠ s → s ∈ p.verts →
            ∃ (y' : V) (p₂ : Hyperwalk H' y' y) (e₂ : E),
              s ∉ p₂.verts ∧ e₂ ∈ H'.edges ∧ s ∈ H'.inc e₂ ∧ y' ∈ H'.inc e₂ := by
          intro x y p
          induction p with
          | nil => intro hys hs; simp [Hyperwalk.verts_nil] at hs; exact (hys hs.symm).elim
          | cons e he hxinc hwinc rest ih =>
            rename_i x₁ w₁ y₁
            intro hy₁s hs
            by_cases hs_rest : s ∈ rest.verts
            · exact ih hy₁s hs_rest
            · have hxs : x₁ = s := by
                simp only [Hyperwalk.verts_cons, List.mem_cons] at hs
                exact (hs.resolve_right hs_rest).symm
              subst hxs
              exact ⟨w₁, rest, e, hs_rest, he, hxinc, hwinc⟩
        obtain ⟨x', p₁, e₁, hns₁, he₁, hx'e₁, hse₁⟩ :=
          hfirst hw (Finset.mem_erase.1 u.2).1 hs_on
        obtain ⟨y', p₂, e₂, hns₂, he₂, hse₂, hy'e₂⟩ :=
          hlast hw (Finset.mem_erase.1 v.2).1 hs_on
        have hstart_mem : ∀ {a b : V} (p : Hyperwalk H' a b), a ∈ p.verts := fun p ↦ by
          cases p <;> exact List.mem_cons_self
        have hend_mem : ∀ {a b : V} (p : Hyperwalk H' a b), b ∈ p.verts := fun p ↦ by
          induction p with
          | nil => exact List.mem_cons_self
          | cons _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
        have hx'V : x' ∈ H.verts.erase s := Finset.mem_erase.2 ⟨by
          intro h; exact hns₁ (h ▸ hend_mem p₁),
          H.inc_subset_verts (MultiHypergraph.mem_deleteEdges_edges_iff.1 he₁).1
            (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem
              (MultiHypergraph.mem_deleteEdges_edges_iff.1 he₁).2] at hx'e₁)⟩
        have hy'V : y' ∈ H.verts.erase s := Finset.mem_erase.2 ⟨by
          intro h; exact hns₂ (h ▸ hstart_mem p₂),
          H.inc_subset_verts (MultiHypergraph.mem_deleteEdges_edges_iff.1 he₂).1
            (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem
              (MultiHypergraph.mem_deleteEdges_edges_iff.1 he₂).2] at hy'e₂)⟩
        obtain ⟨q₁, hq₁X, hq₁F⟩ := hlift_no_s p₁ hns₁ u.2 hx'V
        obtain ⟨a₁, ha₁e, ha₁X, r₁, hr₁X, hr₁F⟩ := hreach_edge_to_S1 hx'V he₁ hx'e₁ hse₁
        have ha₁R : ReachU (Sum.inr (Sum.inr a₁)) :=
          ⟨q₁.append r₁,
            fun z hz ↦ by
              rw [SimpleGraph.Walk.mem_support_append_iff] at hz
              exact hz.elim (hq₁X z) (hr₁X z),
            fun ed hed ↦ (List.mem_append.1 (SimpleGraph.Walk.edges_append q₁ r₁ ▸ hed)).elim
              (hq₁F ed) (hr₁F ed)⟩
        have ha₁A : a₁ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₁X, ha₁R⟩
        by_cases hB : B.Nonempty
        · -- `e₁ ∈ X_extra ⊆ X₀`, contradicting `e₁ ∈ H'.edges`!
          have he₁X₀ : e₁ ∈ X₀ :=
            Finset.mem_union_right _ (by
              simp only [X_extra, hB, ↓reduceIte]
              exact Finset.mem_image.2 ⟨a₁, ha₁A, ha₁e⟩)
          exact (MultiHypergraph.mem_deleteEdges_edges_iff.1 he₁).2 he₁X₀
        · -- `B = ∅`, so EVERY `a₂ ∉ X` is in `A` (reachable from `u`!), including `a₂` for `e₂`!
          obtain ⟨q₂, hq₂X, hq₂F⟩ := hlift_no_s p₂ hns₂ hy'V v.2
          obtain ⟨a₂, _, ha₂X, r₂, hr₂X, hr₂F⟩ := hreach_edge_to_S1 hy'V he₂ hy'e₂ hse₂
          have ha₂R : ReachU (Sum.inr (Sum.inr a₂)) := by
            by_contra hnotR
            exact hB ⟨a₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₂X, hnotR⟩⟩
          obtain ⟨p_ua2, hpX, hpF⟩ := ha₂R
          let full : G₁.Walk (Sum.inl u) (Sum.inl v) := (p_ua2.append r₂.reverse).append q₂
          rcases hcut.2.2 full with ⟨z, hz, hzX⟩ | ⟨ed, hed, hedF⟩
          · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
            rcases hz with h1 | h2
            · rw [SimpleGraph.Walk.mem_support_append_iff] at h1
              rcases h1 with h1a | h1b
              · exact hpX z h1a hzX
              · exact hr₂X z (by simpa [SimpleGraph.Walk.support_reverse] using h1b) hzX
            · exact hq₂X z h2 hzX
          · rw [SimpleGraph.Walk.edges_append, List.mem_append] at hed
            rcases hed with h1 | h2
            · rw [SimpleGraph.Walk.edges_append, List.mem_append] at h1
              rcases h1 with h1a | h1b
              · exact hpF ed h1a hedF
              · exact hr₂F ed (by simpa [SimpleGraph.Walk.edges_reverse] using h1b) hedF
            · exact hq₂F ed h2 hedF
      · -- `s ∉ hw.verts`: lift `hw` directly to a walk from `u` to `v` in `G₁ - X - F`!
        obtain ⟨q, hqX, hqF⟩ := hlift_no_s hw hs_on u.2 v.2
        rcases hcut.2.2 q with ⟨z, hz, hzX⟩ | ⟨ed, hed, hedF⟩
        · exact hqX z hz hzX
        · exact hqF ed hed hedF
    -- Now `S := H'.componentOf u.1` separates `u.1` from `v.1` with `cutEdges ⊆ X₀`.
    let S := H'.componentOf u.1
    have hSsub : S ⊆ H.verts := (H'.componentOf_subset_verts u.1).trans (by simp [H'])
    have huS : u.1 ∈ S :=
      H'.mem_componentOf_self (by rw [MultiHypergraph.deleteEdges_verts]; exact u₀.2)
    have hvS : v.1 ∉ S := fun h ↦ hnot_reach (MultiHypergraph.mem_componentOf_iff.1 h)
    have hcut_sub : H.cutEdges S ⊆ X₀ := by
      intro e he
      rcases MultiHypergraph.mem_cutEdges_iff.1 he with ⟨heH, ⟨a, hae, haS⟩, ⟨b, hbe, hbS⟩⟩
      by_contra henotX₀
      have heH' : e ∈ H'.edges := MultiHypergraph.mem_deleteEdges_edges_iff.2 ⟨heH, henotX₀⟩
      have hreach_ab : H'.VertReachable a b :=
        MultiHypergraph.VertReachable.of_mem_inc heH'
          (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem henotX₀])
          (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem henotX₀])
      exact hbS (MultiHypergraph.mem_componentOf_iff.2
        ((MultiHypergraph.mem_componentOf_iff.1 haS).trans hreach_ab))
    have hle1 := hyperedgeConn_le_cutCard hSsub huS hvS
    have hle2 : H.cutCard S ≤ #X₀ := Finset.card_le_card hcut_sub
    change hyperedgeConn H u.1 v.1 ≤ elemConn G₁ (layeredTerminals H s S₁) (Sum.inl u) (Sum.inl v)
    omega

/-- Contracting an edge `s(a, b)` inside the gadget layer `S` of `layeredGraph` is isomorphic to
replacing `S` by `Quotient (edgeSetoid s(a, b))` and `GS` by `GS.contractEdge s(a, b)`. -/
private noncomputable def layeredGraph_contractS_iso [DecidableEq V]
    (H : MultiHypergraph V E) (s : V)
    (S : Type (max u v)) (φ : ↥(H.incEdges s) → S) (K : Finset E) (GS : SimpleGraph S)
    (a b : S) :
    (layeredGraph H s S φ K GS).contractEdge s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)) ≃g
      layeredGraph H s (Quotient (edgeSetoid s(a, b))) (contractProj s(a, b) ∘ φ) K
        (GS.contractEdge s(a, b)) := by
  classical
  let e_big : Sym2 (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S) :=
    s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b))
  let toFun_raw : (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S) →
      (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ Quotient (edgeSetoid s(a, b))) :=
    Sum.map id (Sum.map id (contractProj s(a, b)))
  have hresp : ∀ x y, (edgeSetoid e_big).r x y → toFun_raw x = toFun_raw y := by
    intro x y hr
    rcases hr with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [toFun_raw, contractProj_eq_iff]
      · simp [toFun_raw, contractProj_eq_iff, Sym2.eq_swap]
  let toFun : Quotient (edgeSetoid e_big) →
      (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ Quotient (edgeSetoid s(a, b))) :=
    Quotient.lift toFun_raw hresp
  let invS : Quotient (edgeSetoid s(a, b)) → Quotient (edgeSetoid e_big) :=
    Quotient.lift (fun x : S ↦ contractProj e_big (Sum.inr (Sum.inr x))) fun x y hr ↦ by
      rcases hr with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact contractProj_eq_iff.2 (Or.inr rfl)
        · exact contractProj_eq_iff.2 (Or.inr Sym2.eq_swap)
  let invFun : (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ Quotient (edgeSetoid s(a, b))) →
      Quotient (edgeSetoid e_big) :=
    Sum.elim (fun w ↦ contractProj e_big (Sum.inl w))
      (Sum.elim (fun e ↦ contractProj e_big (Sum.inr (Sum.inl e))) invS)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro q
    refine Quotient.inductionOn q fun x ↦ ?_
    rcases x with w | (e | c) <;> rfl
  · rintro (w | (e | q))
    · rfl
    · rfl
    · refine Quotient.inductionOn q fun c ↦ rfl
  · intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
    change (layeredGraph H s (Quotient (edgeSetoid s(a, b))) (contractProj s(a, b) ∘ φ) K
        (GS.contractEdge s(a, b))).Adj (toFun_raw x) (toFun_raw y) ↔
      ((layeredGraph H s S φ K GS).contractEdge e_big).Adj (contractProj e_big x)
        (contractProj e_big y)
    rw [contractEdge_adj_iff]
    have hneq_iff : toFun_raw x ≠ toFun_raw y ↔ contractProj e_big x ≠ contractProj e_big y := by
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ hresp x y (contractProj_eq_iff.1 h)⟩
      rcases x with w₁ | (e₁ | c₁) <;> rcases y with w₂ | (e₂ | c₂) <;>
        simp only [toFun_raw, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at h
      · subst h; rfl
      · subst h; rfl
      · rw [contractProj_eq_iff] at h
        rcases h with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact contractProj_eq_iff.2 (Or.inr rfl)
          · exact contractProj_eq_iff.2 (Or.inr Sym2.eq_swap)
    rcases x with w₁ | (e₁ | c₁) <;> rcases y with w₂ | (e₂ | c₂) <;>
      simp only [layeredGraph, toFun_raw, Sum.map_inl, Sum.map_inr, id_eq, Function.comp_apply]
    · simp only [false_iff, not_and, not_exists]; intro _ x' y' hadj hx' hy'
      have hx1 : x' = Sum.inl w₁ := by
        rcases contractProj_eq_iff.1 hx' with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      have hy1 : y' = Sum.inl w₂ := by
        rcases contractProj_eq_iff.1 hy' with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      subst hx1; subst hy1; exact hadj
    · constructor
      · intro h
        refine ⟨by rw [← hneq_iff]; simp [toFun_raw], Sum.inl w₁, Sum.inr (Sum.inl e₂), h, rfl, rfl⟩
      · rintro ⟨_, x', y', hadj, hx', hy'⟩
        have hx1 : x' = Sum.inl w₁ := by
          rcases contractProj_eq_iff.1 hx' with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        have hy1 : y' = Sum.inr (Sum.inl e₂) := by
          rcases contractProj_eq_iff.1 hy' with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        subst hx1; subst hy1; exact hadj
    · simp only [false_iff, not_and, not_exists]; intro _ x' y' hadj hx' hy'
      have hx1 : x' = Sum.inl w₁ := by
        rcases contractProj_eq_iff.1 hx' with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      rcases y' with wy | (ey | cy)
      · rcases contractProj_eq_iff.1 hy' with h | hpair
        · cases h
        · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · rcases contractProj_eq_iff.1 hy' with h | hpair
        · cases h
        · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · subst hx1; exact hadj
    · constructor
      · intro h
        refine ⟨by rw [← hneq_iff]; simp [toFun_raw], Sum.inr (Sum.inl e₁), Sum.inl w₂, h, rfl, rfl⟩
      · rintro ⟨_, x', y', hadj, hx', hy'⟩
        have hx1 : x' = Sum.inr (Sum.inl e₁) := by
          rcases contractProj_eq_iff.1 hx' with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        have hy1 : y' = Sum.inl w₂ := by
          rcases contractProj_eq_iff.1 hy' with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        subst hx1; subst hy1; exact hadj
    · simp only [false_iff, not_and, not_exists]; intro _ x' y' hadj hx' hy'
      have hx1 : x' = Sum.inr (Sum.inl e₁) := by
        rcases contractProj_eq_iff.1 hx' with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      have hy1 : y' = Sum.inr (Sum.inl e₂) := by
        rcases contractProj_eq_iff.1 hy' with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      subst hx1; subst hy1; exact hadj
    · constructor
      · rintro ⟨hK, hEs, hφ⟩
        refine ⟨by rw [← hneq_iff]; simp [toFun_raw],
          Sum.inr (Sum.inl e₁), Sum.inr (Sum.inr (φ ⟨e₁.1, hEs⟩)), ⟨hK, hEs, rfl⟩, rfl, ?_⟩
        rw [contractProj_eq_iff] at hφ ⊢
        rcases hφ with h | hpair
        · exact Or.inl (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h)
        · rcases Sym2.eq_iff.1 hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (by simp [e_big, h1, h2])
          · exact Or.inr (by simp [e_big, h1, h2, Sym2.eq_swap])
      · rintro ⟨_, x', y', hadj, hx', hy'⟩
        have hx1 : x' = Sum.inr (Sum.inl e₁) := by
          rcases contractProj_eq_iff.1 hx' with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        subst hx1
        rcases y' with wy | (ey | cy)
        · rcases contractProj_eq_iff.1 hy' with h | hpair
          · cases h
          · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases contractProj_eq_iff.1 hy' with h | hpair
          · cases h
          · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hadj with ⟨hK, hEs, rfl⟩
          refine ⟨hK, hEs, ?_⟩
          have := hresp _ _ (contractProj_eq_iff.1 hy')
          simp only [toFun_raw, Sum.map_inr, Sum.inr.injEq] at this
          exact this
    · simp only [false_iff, not_and, not_exists]; intro _ x' y' hadj hx' hy'
      have hy1 : y' = Sum.inl w₂ := by
        rcases contractProj_eq_iff.1 hy' with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      rcases x' with wx | (ex | cx)
      · rcases contractProj_eq_iff.1 hx' with h | hpair
        · cases h
        · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · rcases contractProj_eq_iff.1 hx' with h | hpair
        · cases h
        · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · subst hy1; exact hadj
    · constructor
      · rintro ⟨hK, hEs, hφ⟩
        refine ⟨by rw [← hneq_iff]; simp [toFun_raw],
          Sum.inr (Sum.inr (φ ⟨e₂.1, hEs⟩)), Sum.inr (Sum.inl e₂), ⟨hK, hEs, rfl⟩, ?_, rfl⟩
        rw [contractProj_eq_iff] at hφ ⊢
        rcases hφ with h | hpair
        · exact Or.inl (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h)
        · rcases Sym2.eq_iff.1 hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (by simp [e_big, h1, h2])
          · exact Or.inr (by simp [e_big, h1, h2, Sym2.eq_swap])
      · rintro ⟨_, x', y', hadj, hx', hy'⟩
        have hy1 : y' = Sum.inr (Sum.inl e₂) := by
          rcases contractProj_eq_iff.1 hy' with rfl | hpair
          · rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        subst hy1
        rcases x' with wx | (ex | cx)
        · rcases contractProj_eq_iff.1 hx' with h | hpair
          · cases h
          · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases contractProj_eq_iff.1 hx' with h | hpair
          · cases h
          · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hadj with ⟨hK, hEs, rfl⟩
          refine ⟨hK, hEs, ?_⟩
          have := hresp _ _ (contractProj_eq_iff.1 hx')
          simp only [toFun_raw, Sum.map_inr, Sum.inr.injEq] at this
          exact this
    · rw [contractEdge_adj_iff]
      constructor
      · rintro ⟨hneq, x', y', hadj, hx', hy'⟩
        refine ⟨by rw [← hneq_iff]; simp [toFun_raw, hneq],
          Sum.inr (Sum.inr x'), Sum.inr (Sum.inr y'), hadj, ?_, ?_⟩
        · rw [contractProj_eq_iff] at hx' ⊢
          rcases hx' with rfl | hpair
          · exact Or.inl rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr rfl
            · exact Or.inr Sym2.eq_swap
        · rw [contractProj_eq_iff] at hy' ⊢
          rcases hy' with rfl | hpair
          · exact Or.inl rfl
          · rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr rfl
            · exact Or.inr Sym2.eq_swap
      · rintro ⟨hneq, x', y', hadj, hx', hy'⟩
        rcases x' with wx | (ex | cx)
        · rcases contractProj_eq_iff.1 hx' with h | hpair
          · cases h
          · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases contractProj_eq_iff.1 hx' with h | hpair
          · cases h
          · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases y' with wy | (ey | cy)
          · rcases contractProj_eq_iff.1 hy' with h | hpair
            · cases h
            · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · rcases contractProj_eq_iff.1 hy' with h | hpair
            · cases h
            · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · refine ⟨by intro h; apply hneq_iff.2 hneq; simp [toFun_raw, h],
              cx, cy, hadj, ?_, ?_⟩
            · have := hresp _ _ (contractProj_eq_iff.1 hx')
              simp only [toFun_raw, Sum.map_inr, Sum.inr.injEq] at this
              exact this
            · have := hresp _ _ (contractProj_eq_iff.1 hy')
              simp only [toFun_raw, Sum.map_inr, Sum.inr.injEq] at this
              exact this

/-- **Step 3 of Section 2**: repeatedly apply Theorem 1.2 to all edges in the gadget clique `S₁`
to obtain `G₂ = layeredGraph H s S₂ φ (H.incEdges s) ⊥` preserving all pairwise terminal
element-connectivities. -/
theorem exists_G2_reduction [DecidableEq V] (H : MultiHypergraph V E) (s : V) :
    ∃ (S₂ : Type (max u v)) (_ : Fintype S₂) (φ : ↥(H.incEdges s) → S₂),
      ∀ u v : ↥(H.verts.erase s), (u : V) ≠ (v : V) →
        elemConn (layeredGraph H s S₂ φ (H.incEdges s) ⊥) (layeredTerminals H s S₂)
            (Sum.inl u) (Sum.inl v) =
          hyperedgeConn H u.1 v.1 := by
  classical
  have hgen : ∀ n : ℕ, ∀ (S : Type (max u v)) [Fintype S] (φ : ↥(H.incEdges s) → S)
      (GS : SimpleGraph S), GS.edgeSet.ncard = n →
      ∃ (S₂ : Type (max u v)) (_ : Fintype S₂) (φ₂ : ↥(H.incEdges s) → S₂),
        ∀ u v : ↥(H.verts.erase s), (u : V) ≠ (v : V) →
          elemConn (layeredGraph H s S₂ φ₂ (H.incEdges s) ⊥) (layeredTerminals H s S₂)
              (Sum.inl u) (Sum.inl v) =
            elemConn (layeredGraph H s S φ (H.incEdges s) GS) (layeredTerminals H s S)
              (Sum.inl u) (Sum.inl v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S _ φ GS hn
      by_cases hex : ∃ a b : S, GS.Adj a b
      · obtain ⟨a, b, hab⟩ := hex
        let G := layeredGraph H s S φ (H.incEdges s) GS
        let T := layeredTerminals H s S
        have hadjG : G.Adj (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) := hab
        rcases chekuri_korula_reduction G T hadjG
            (inr_notMem_layeredTerminals H s S _) (inr_notMem_layeredTerminals H s S _) with
            hdel | hcon
        · have hGdel : deleteSingleEdge G (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) =
              layeredGraph H s S φ (H.incEdges s) (deleteSingleEdge GS a b) := by
            ext x y
            rw [deleteSingleEdge_adj_iff]
            rcases x with w₁ | (e₁ | c₁) <;> rcases y with w₂ | (e₂ | c₂) <;>
              simp [G, layeredGraph, deleteSingleEdge_adj_iff]
          have hlt : (deleteSingleEdge GS a b).edgeSet.ncard < n := by
            rw [← hn]
            have hsub : (deleteSingleEdge GS a b).edgeSet ⊂ GS.edgeSet := by
              refine Set.ssubset_iff_subset_ne.2
                ⟨SimpleGraph.edgeSet_mono (deleteSingleEdge_le _ _ _), fun heq ↦ ?_⟩
              have hmem : s(a, b) ∈ (deleteSingleEdge GS a b).edgeSet := heq ▸ GS.mem_edgeSet.2 hab
              exact ((deleteSingleEdge_adj_iff GS a b a b).1
                ((deleteSingleEdge GS a b).mem_edgeSet.1 hmem)).2 rfl
            exact Set.ncard_lt_ncard hsub (Set.toFinite _)
          obtain ⟨S₂, hFS₂, φ₂, hpres₂⟩ := ih _ hlt S φ (deleteSingleEdge GS a b) rfl
          refine ⟨S₂, hFS₂, φ₂, fun u v huv ↦ ?_⟩
          rw [hpres₂ u v huv, ← hGdel]
          exact hdel _ (inl_mem_layeredTerminals H s S u) _ (inl_mem_layeredTerminals H s S v)
            (fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h)))
        · let S' := Quotient (edgeSetoid s(a, b))
          let _ : Fintype S' := Quotient.fintype (edgeSetoid s(a, b))
          let GS' := GS.contractEdge s(a, b)
          have hlt : GS'.edgeSet.ncard < n := by
            rw [← hn]; have := hab.ncard_edgeSet_contractEdge_add_one_le
            dsimp only [GS']; omega
          obtain ⟨S₂, hFS₂, φ₂, hpres₂⟩ :=
            ih _ hlt S' (contractProj s(a, b) ∘ φ) GS' rfl
          let iso := layeredGraph_contractS_iso H s S φ (H.incEdges s) GS a b
          have hTmap : (contractTerminals T (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b))).map
              iso.toEquiv.toEmbedding = layeredTerminals H s S' := by
            ext z
            simp only [T, Finset.mem_map, mem_contractTerminals_iff, mem_layeredTerminals_iff]
            constructor
            · rintro ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
              exact ⟨w, rfl⟩
            · rintro ⟨w, rfl⟩
              exact ⟨contractProj s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)) (Sum.inl w),
                ⟨Sum.inl w, ⟨w, rfl⟩, rfl⟩, rfl⟩
          refine ⟨S₂, hFS₂, φ₂, fun u v huv ↦ ?_⟩
          rw [hpres₂ u v huv]
          have hne_inl : (Sum.inl u : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ S) ≠ Sum.inl v :=
            fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h))
          have hne_q : contractProj s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)) (Sum.inl u) ≠
              contractProj s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)) (Sum.inl v) := fun h ↦
            hne_inl (contractProj_injOn_terminals (inr_notMem_layeredTerminals H s S _)
              (inr_notMem_layeredTerminals H s S _)
              (inl_mem_layeredTerminals H s S u) (inl_mem_layeredTerminals H s S v) h)
          have hiso_conn := elemConn_congr_iso iso
            (contractTerminals T (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b))) hne_q
          rw [hTmap] at hiso_conn
          change elemConn (layeredGraph H s S' (contractProj s(a, b) ∘ φ) (H.incEdges s) GS')
              (layeredTerminals H s S') (Sum.inl u) (Sum.inl v) =
            elemConn (G.contractEdge s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)))
              (contractTerminals T (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)))
              (contractProj s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)) (Sum.inl u))
              (contractProj s(Sum.inr (Sum.inr a), Sum.inr (Sum.inr b)) (Sum.inl v)) at hiso_conn
          rw [hiso_conn]
          exact hcon _ (inl_mem_layeredTerminals H s S u) _
            (inl_mem_layeredTerminals H s S v) hne_inl
      · push Not at hex
        have hbot : GS = ⊥ := by ext x y; simp [hex x y]
        subst hbot
        exact ⟨S, inferInstance, φ, fun _ _ _ ↦ rfl⟩
  let S₁ : Type (max u v) := ULift.{u} ↥(H.incEdges s)
  obtain ⟨S₂, hFS₂, φ, hpres⟩ := hgen (⊤ : SimpleGraph S₁).edgeSet.ncard S₁ ULift.up ⊤ rfl
  refine ⟨S₂, hFS₂, φ, fun u v huv ↦ ?_⟩
  rw [hpres u v huv, elemConn_G1_eq_elemConn_G0 H s huv,
    ← hyperedgeConn_eq_elemConn_leviGraph H huv]

end LayeredGraphs

/-! ### Stage G₃, Claim 2.1, Lemma 2.1, Lemma 2.2, and Theorem 1.3 -/

section MainProof

variable {V : Type u} {E : Type v}

/-- Packaged stage `G₃` from Section 2 Steps 3–4 of `arXiv:2508.18637`:
the gadget vertex set `S₂`, unique neighbor map `φ : H.incEdges s → S₂`, and minimal surviving
edge subset `K ⊆ H.incEdges s` such that `G₃ = layeredGraph H s S₂ φ K ⊥` preserves all
pairwise terminal element-connectivities and no edge incident to `S₂` can be deleted further. -/
structure SplittingOffStageG3 [DecidableEq V] (H : MultiHypergraph V E) (s : V) where
  /-- The reduced gadget vertex set `S₂`. -/
  S₂ : Type (max u v)
  /-- Finiteness of `S₂`. -/
  instFintype : Fintype S₂
  /-- Unique neighbor in `S₂` for each hyperedge incident to `s`. -/
  φ : ↥(H.incEdges s) → S₂
  /-- Surviving edges `K ⊆ H.incEdges s` still incident to `S₂` in `G₃`. -/
  K : Finset E
  /-- `K` consists of hyperedges incident to `s`. -/
  K_subset : K ⊆ H.incEdges s
  /-- `G₃` preserves pairwise connectivity for all distinct `u, v ∈ V₀`. -/
  preserves : ∀ u v : ↥(H.verts.erase s), (u : V) ≠ (v : V) →
    elemConn (layeredGraph H s S₂ φ K ⊥) (layeredTerminals H s S₂)
      (Sum.inl u) (Sum.inl v) = hyperedgeConn H u.1 v.1
  /-- Minimality of `K`: deleting any edge `{e, φ(e)}` (`e ∈ K`) destroys connectivity for some
  pair of distinct terminals. -/
  minimal : ∀ e : E, e ∈ K → ∃ u v : ↥(H.verts.erase s), (u : V) ≠ (v : V) ∧
    elemConn (layeredGraph H s S₂ φ (@Finset.erase E (Classical.decEq E) K e) ⊥)
      (layeredTerminals H s S₂) (Sum.inl u) (Sum.inl v) ≠
      hyperedgeConn H u.1 v.1

attribute [instance] SplittingOffStageG3.instFintype

/-- Existence of a valid `SplittingOffStageG3` (Steps 3 and 4 of Section 2). -/
theorem exists_splittingOffStageG3 [DecidableEq V] (H : MultiHypergraph V E) (s : V) :
    Nonempty (SplittingOffStageG3 H s) := by
  classical
  obtain ⟨S₂, hFS₂, φ, hG2⟩ := exists_G2_reduction H s
  let Good : Finset (Finset E) :=
    (H.incEdges s).powerset.filter fun K ↦
      ∀ u v : ↥(H.verts.erase s), (u : V) ≠ (v : V) →
        elemConn (layeredGraph H s S₂ φ K ⊥) (layeredTerminals H s S₂) (Sum.inl u) (Sum.inl v) =
          hyperedgeConn H u.1 v.1
  have hEs_mem : H.incEdges s ∈ Good :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hG2⟩
  obtain ⟨K, hKmem, hKmin⟩ := Good.exists_min_image Finset.card ⟨H.incEdges s, hEs_mem⟩
  rcases Finset.mem_filter.1 hKmem with ⟨hKpow, hKpres⟩
  refine ⟨⟨S₂, hFS₂, φ, K, Finset.mem_powerset.1 hKpow, hKpres, fun e heK ↦ ?_⟩⟩
  by_contra hall
  push Not at hall
  have hemem : @Finset.erase E (Classical.decEq E) K e ∈ Good := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      ((Finset.erase_subset e K).trans (Finset.mem_powerset.1 hKpow)), ?_⟩
    simpa [Subsingleton.elim (Classical.decEq E) inferInstance] using hall
  have hle := hKmin _ hemem
  have hlt : #(@Finset.erase E (Classical.decEq E) K e) < #K := by
    rw [Subsingleton.elim (Classical.decEq E) inferInstance]
    exact Finset.card_erase_lt_of_mem heK
  omega

end MainProof

end Papers.arxiv_2508_18637
