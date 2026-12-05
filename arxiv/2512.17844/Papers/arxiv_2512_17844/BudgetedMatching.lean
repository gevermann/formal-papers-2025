module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.PartitionEdgeCover

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Budgeted Matching and Theorem `thm:EC` (`sec:w-pec`)

This module formalizes the second and third stages of Section 4 of Dabas–Khuller–Rivkin
(`arXiv:2512.17844`, `main.tex:615-782`): reducing Weighted Budgeted Matching (`WBM`) to Maximum
Weight Matching (`lem:min-max`, `lem:feasibility`, `lem:optimality`) and to contracted
degree-constrained `b`-matching (`f`-factor) for **Theorem `thm:EC`**.

## Main definitions

- `groupVerts`, `WBMAuxVertex`, `wbmToMWMGraph`, `wbmToMWMWeight`, `extractGEdges`: auxiliary
  graph `H` on `≤ 2n` vertices and `≤ m + n^2` edges (`main.tex:617`).
- `wbmToBMatching`, `wpecToBMatching`, `wpecRecoverFromBMatching`: contracted `b`-matching
  (`f`-factor) reduction on `2n + ω + 1` vertices and `≤ m + 3n` edges (`main.tex:778-781`).

## Main results

- `wbmToMWM_infeasible_iff`: infeasibility certificate `(n - 1) M` (`main.tex:618`).
- `lem_feasibility`, `lem_optimality`, `lem_min_max`: **Lemmas `lem:feasibility`,
  `lem:optimality`, and `lem:min-max`** (`main.tex:705-746`).
- `wbmToBMatching_card_vertices`, `wbmToBMatching_optimal`, `thm_EC_exact_reduction`,
  `thm_EC_runtime_composition`: exact reduction and complexity composition for
  **Theorem `thm:EC`** (`main.tex:214-217`, `778-781`).
-/

public section

namespace Papers.arxiv_2512_17844

open Finset

/-! ### Part 2: Reduction from Weighted Budgeted Matching to Maximum Weight Matching -/

section WBMToMWM

variable {V : Type*} [Fintype V] {ω : ℕ}

/-- The set of vertices in group `g` of a partition graph instance. -/
def groupVerts (I : PartitionGraphInstance V ω) (g : Fin ω) : Finset V :=
  Finset.univ.filter fun v ↦ I.group v = g

theorem sum_card_groupVerts (I : PartitionGraphInstance V ω) :
    ∑ g : Fin ω, (groupVerts I g).card = Fintype.card V := by
  have hpart := Finset.card_eq_sum_card_fiberwise (f := I.group) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simpa [groupVerts] using hpart.symm

/-- Vertex type of the auxiliary graph `H` (`main.tex:617`):
`V ⊔ ⋃_g V'_g`, where `|V'_g| = |V_g| - ρ_g`. -/
abbrev WBMAuxVertex (I : WBMInstance V ω) :=
  V ⊕ Σ g : Fin ω, Fin ((groupVerts I g).card - I.req g)

/-- Auxiliary graph `H` of Section 4 (`main.tex:617`): copy of `G` plus complete bipartite edges
between each `V_g` and `V'_g`. -/
def wbmToMWMGraph (I : WBMInstance V ω) : SimpleGraph (WBMAuxVertex I) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => I.G.Adj u v
    | Sum.inl v, Sum.inr ⟨g, _⟩ => I.group v = g
    | Sum.inr ⟨g, _⟩, Sum.inl v => I.group v = g
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl v => exact I.G.loopless.irrefl v h
    | inr a => exact h⟩

/-- Edge weight function `p^H` on `H` (`main.tex:617`): `2M - p_e` on original edges of `G`, and
`M` on auxiliary edges between `V_g` and `V'_g`. -/
def wbmToMWMWeight (I : WBMInstance V ω) (M : ℝ) : Sym2 (WBMAuxVertex I) → ℝ :=
  Sym2.lift ⟨fun x y ↦
    match x, y with
    | Sum.inl u, Sum.inl v => 2 * M - I.weight s(u, v)
    | Sum.inl _, Sum.inr _ => M
    | Sum.inr _, Sum.inl _ => M
    | Sum.inr _, Sum.inr _ => 0,
    fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

/-- Vertex count of `H`: at most `2n` (`lem:min-max`, `main.tex:706`). -/
theorem wbmToMWM_card_vertices_le (I : WBMInstance V ω) :
    Fintype.card (WBMAuxVertex I) ≤ 2 * Fintype.card V := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∑ g : Fin ω, ((groupVerts I g).card - I.req g) ≤ Fintype.card V := by
    calc ∑ g : Fin ω, ((groupVerts I g).card - I.req g)
        ≤ ∑ g : Fin ω, (groupVerts I g).card := Finset.sum_le_sum fun g _ ↦ Nat.sub_le _ _
      _ = Fintype.card V := sum_card_groupVerts I
  omega

/-- Edge count of `H`: at most `m + n^2` (`lem:min-max`, `main.tex:706`). -/
theorem wbmToMWM_card_edges_le (I : WBMInstance V ω) :
    (edgeFinsetOf (wbmToMWMGraph I)).card ≤ (edgeFinsetOf I.G).card + (Fintype.card V) ^ 2 := by
  classical
  rw [edgeFinsetOf_eq_edgeFinset, edgeFinsetOf_eq_edgeFinset]
  let A := Σ g : Fin ω, Fin ((groupVerts I g).card - I.req g)
  let orig : Finset (Sym2 (WBMAuxVertex I)) := I.G.edgeFinset.image (Sym2.map Sum.inl)
  let cross : Finset (Sym2 (WBMAuxVertex I)) :=
    (Finset.univ ×ˢ (Finset.univ : Finset A)).image fun p ↦ s(Sum.inl p.1, Sum.inr p.2)
  have hsub : (wbmToMWMGraph I).edgeFinset ⊆ orig ∪ cross := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨s(u, v), ?_, by simp⟩)
          exact SimpleGraph.mem_edgeFinset.2 (by simpa [wbmToMWMGraph] using he)
        | inr a =>
          exact Finset.mem_union_right _
            (Finset.mem_image.2
              ⟨(u, a), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
      | inr a =>
        cases y with
        | inl v =>
          refine Finset.mem_union_right _
            (Finset.mem_image.2
              ⟨(v, a), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩)
          exact Sym2.eq_swap
        | inr b => simp [wbmToMWMGraph, SimpleGraph.mem_edgeSet] at he
  have hA_le : Fintype.card A ≤ Fintype.card V := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc ∑ g : Fin ω, ((groupVerts I g).card - I.req g)
        ≤ ∑ g : Fin ω, (groupVerts I g).card := Finset.sum_le_sum fun g _ ↦ Nat.sub_le _ _
      _ = Fintype.card V := sum_card_groupVerts I
  have hcross_le : cross.card ≤ (Fintype.card V) ^ 2 := by
    calc cross.card
        ≤ (Finset.univ ×ˢ (Finset.univ : Finset A)).card := Finset.card_image_le
      _ = Fintype.card V * Fintype.card A := by simp
      _ ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_left _ hA_le
      _ = (Fintype.card V) ^ 2 := (sq _).symm
  calc (wbmToMWMGraph I).edgeFinset.card
      ≤ (orig ∪ cross).card := Finset.card_le_card hsub
    _ ≤ orig.card + cross.card := Finset.card_union_le _ _
    _ ≤ I.G.edgeFinset.card + (Fintype.card V) ^ 2 :=
        Nat.add_le_add Finset.card_image_le hcross_le

section DecidableWBM

variable [DecidableEq V]

/-- Extract the matching `M_H ∩ E(G)` on original vertices `V` from any edge set on `V ⊕ α`. -/
def extractGEdges {α : Type*} (M_H : Finset (Sym2 (V ⊕ α))) : Finset (Sym2 V) :=
  let toOrig : Sym2 (V ⊕ α) → Option (Sym2 V) :=
    Sym2.lift ⟨fun x y ↦
      match x, y with
      | Sum.inl u, Sum.inl v => some s(u, v)
      | _, _ => none,
      fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
  M_H.biUnion fun e ↦ (toOrig e).toFinset

omit [Fintype V] in
theorem mem_extractGEdges {α : Type*} {M_H : Finset (Sym2 (V ⊕ α))} {e : Sym2 V} :
    e ∈ extractGEdges M_H ↔ e.map Sum.inl ∈ M_H := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [extractGEdges, Finset.mem_biUnion, Option.mem_toFinset]
    constructor
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | _ x y =>
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            change some s(a, b) = some s(u, v) at hmap
            injection hmap with hs
            rw [← hs]
            exact he'
          | inr _ => simp at hmap
        | inr _ => simp at hmap
    · intro h
      exact ⟨s(Sum.inl u, Sum.inl v), by simpa using h, by simp⟩

/-- Core algebraic weight identity shared by both `wbmToMWM` and the contracted `b`-matching
graph `wbmToBMatching`: for any subgraph `F` on `V ⊕ α` whose edges all have at least one
endpoint in `V` and in which every `v ∈ V` has degree `≤ 1`,
`edgeWeight wH F = k_V(F) * M - edgeWeight p (F ∩ E(G))`, where `k_V(F)` is the number of
vertices of `V` incident to `F`. -/
private theorem sum_weight_bipartite_aux {α : Type*} [DecidableEq α]
    (G : SimpleGraph V) (p : Sym2 V → ℝ) (M : ℝ) (wH : Sym2 (V ⊕ α) → ℝ)
    (hwH_G : ∀ u v : V, wH s(Sum.inl u, Sum.inl v) = 2 * M - p s(u, v))
    (hwH_aux : ∀ (u : V) (a : α), wH s(Sum.inl u, Sum.inr a) = M)
    (F : Finset (Sym2 (V ⊕ α)))
    (hG : ∀ u v : V, s(Sum.inl u, Sum.inl v) ∈ F → G.Adj u v)
    (hnoAA : ∀ a b : α, s(Sum.inr a, Sum.inr b) ∉ F)
    (hdegV : ∀ v : V, edgeDeg F (Sum.inl v) ≤ 1) :
    edgeWeight wH F =
      ((Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F).card : ℝ) * M -
        edgeWeight p (extractGEdges F) := by
  classical
  let F_G : Finset (Sym2 (V ⊕ α)) :=
    F.filter fun e ↦ e ∈ (extractGEdges F).image (Sym2.map Sum.inl)
  let F_aux : Finset (Sym2 (V ⊕ α)) := F \ F_G
  have hdisj : Disjoint F_G F_aux := Finset.disjoint_sdiff
  have hunion : F_G ∪ F_aux = F := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hF_G_eq : F_G = (extractGEdges F).image (Sym2.map Sum.inl) := by
    ext e
    simp only [F_G, Finset.mem_filter, Finset.mem_image, mem_extractGEdges]
    constructor
    · rintro ⟨_, e0, he0, rfl⟩; exact ⟨e0, he0, rfl⟩
    · rintro ⟨e0, he0, rfl⟩; exact ⟨he0, e0, he0, rfl⟩
  have hsum_FG : ∑ e ∈ F_G, wH e =
      2 * ((extractGEdges F).card : ℝ) * M - edgeWeight p (extractGEdges F) := by
    rw [hF_G_eq, Finset.sum_image (fun e₁ _ e₂ _ h ↦ Sym2.map.injective Sum.inl_injective h)]
    have hpt : ∀ e ∈ extractGEdges F, wH (e.map Sum.inl) = 2 * M - p e := fun e _ ↦ by
      induction e using Sym2.ind with
      | _ u v => exact hwH_G u v
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      edgeWeight_eq_sum]
    ring
  have hsum_Faux : ∑ e ∈ F_aux, wH e = (F_aux.card : ℝ) * M := by
    have hpt : ∀ e ∈ F_aux, wH e = M := by
      intro e he
      rw [Finset.mem_sdiff] at he
      induction e using Sym2.ind with
      | _ x y =>
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            exfalso
            apply he.2
            rw [hF_G_eq]
            exact Finset.mem_image.2
              ⟨s(u, v), mem_extractGEdges.2 (by simpa using he.1), by simp⟩
          | inr a => exact hwH_aux u a
        | inr a =>
          cases y with
          | inl v => rw [Sym2.eq_swap]; exact hwH_aux v a
          | inr b => exact absurd he.1 (hnoAA a b)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hcnt_FG : ∑ e ∈ F_G, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0) =
      2 * (extractGEdges F).card := by
    rw [hF_G_eq, Finset.sum_image (fun e₁ _ e₂ _ h ↦ Sym2.map.injective Sum.inl_injective h)]
    have h2 : ∀ e ∈ extractGEdges F,
        ∑ v : V, (if Sum.inl v ∈ Sym2.map (Sum.inl : V → V ⊕ α) e then 1 else 0) = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (hG u v (by simpa [mem_extractGEdges] using he))
        have hfilt : (Finset.univ.filter fun z : V ↦
            (Sum.inl z : V ⊕ α) ∈ s((Sum.inl u : V ⊕ α), Sum.inl v)) = {u, v} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Sum.inl.injEq, Finset.mem_insert, Finset.mem_singleton]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Sym2.map_mk, hfilt,
          Finset.card_pair huv]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcnt_Faux : ∑ e ∈ F_aux, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0) = F_aux.card := by
    have h1 : ∀ e ∈ F_aux, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0) = 1 := by
      intro e he
      rw [Finset.mem_sdiff] at he
      induction e using Sym2.ind with
      | _ x y =>
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            exfalso; apply he.2
            rw [hF_G_eq]
            exact Finset.mem_image.2
              ⟨s(u, v), mem_extractGEdges.2 (by simpa using he.1), by simp⟩
          | inr a =>
            rw [Finset.sum_eq_single u]
            · simp
            · intro z _ hz; simp [hz]
            · intro h; exact absurd (Finset.mem_univ _) h
        | inr a =>
          cases y with
          | inl v =>
            rw [Finset.sum_eq_single v]
            · simp
            · intro z _ hz; simp [hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          | inr b => exact absurd he.1 (hnoAA a b)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hkV_eq : (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F).card =
      2 * (extractGEdges F).card + F_aux.card := by
    have hk_sum : (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F).card =
        ∑ v : V, edgeDeg F (Sum.inl v) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hd := hdegV v
      by_cases hv : Sum.inl v ∈ coveredVertices F
      · rw [ite_eq_left hv]
        have hpos : 0 < edgeDeg F (Sum.inl v) := edgeDeg_pos_iff.2 hv
        omega
      · rw [ite_eq_right hv]
        exact (edgeDeg_eq_zero_iff.2 hv).symm
    have hswap : ∑ v : V, edgeDeg F (Sum.inl v) =
        ∑ e ∈ F, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0) := by
      simp only [edgeDeg_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hsplit : ∑ e ∈ F, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0) =
        2 * (extractGEdges F).card + F_aux.card := by
      calc ∑ e ∈ F, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0)
          = ∑ e ∈ F_G ∪ F_aux, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0) := by rw [hunion]
        _ = (∑ e ∈ F_G, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0)) +
            (∑ e ∈ F_aux, ∑ v : V, (if Sum.inl v ∈ e then 1 else 0)) := Finset.sum_union hdisj
        _ = 2 * (extractGEdges F).card + F_aux.card := by rw [hcnt_FG, hcnt_Faux]
    exact hk_sum.trans (hswap.trans hsplit)
  have hsum_F : edgeWeight wH F = ∑ e ∈ F_G, wH e + ∑ e ∈ F_aux, wH e := by
    rw [← hunion, edgeWeight_union _ hdisj, edgeWeight_eq_sum, edgeWeight_eq_sum]
  rw [hsum_F, hsum_FG, hsum_Faux, hkV_eq]
  push_cast
  ring

/-- If `M > 0`, `edgeWeight p (extractGEdges F) ≥ 0`, and `edgeWeight wH F = k_V · M - p(F ∩ E(G))`
strictly exceeds `(n - 1) · M`, then `F` saturates every original vertex `Sum.inl v` (`k_V = n`). -/
private theorem all_inl_covered_of_weight_gt {α : Type*} [DecidableEq α]
    {F : Finset (Sym2 (V ⊕ α))} {M W C : ℝ}
    (hM_pos : 0 < M) (hC_nn : 0 ≤ C) (hgt : ((Fintype.card V : ℝ) - 1) * M < W)
    (hwt : W = ((Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F).card : ℝ) * M - C) :
    (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F).card = Fintype.card V ∧
    ∀ v : V, Sum.inl v ∈ coveredVertices F := by
  set kV := (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F).card
  have hk_le : kV ≤ Fintype.card V := (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hk_eq : kV = Fintype.card V := by
    by_contra hne
    have hlt : kV + 1 ≤ Fintype.card V := by omega
    have hcast : (kV : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : ((kV + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hlt
      push_cast at this
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcast hM_pos.le
    linarith
  refine ⟨hk_eq, fun v ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F) = Finset.univ :=
    Finset.eq_univ_of_card _ hk_eq
  have hv : v ∈ Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F :=
    hfilt.symm ▸ Finset.mem_univ v
  exact (Finset.mem_filter.1 hv).2

/-- Extension of any feasible WBM matching `M*` to a matching `M*_H` in `H` that saturates every
vertex of `V` (`main.tex:715-717`). -/
private theorem exists_extension_wbmToMWM (I : WBMInstance V ω) {Mstar : Finset (Sym2 V)}
    (hMstar : I.IsFeasibleMatching Mstar) (M : ℝ) :
    ∃ M_H : Finset (Sym2 (WBMAuxVertex I)),
      IsEdgeMatching (wbmToMWMGraph I) M_H ∧
      (∀ v : V, Sum.inl v ∈ coveredVertices M_H) ∧
      extractGEdges M_H = Mstar ∧
      edgeWeight (wbmToMWMWeight I M) M_H =
        (Fintype.card V : ℝ) * M - edgeWeight I.weight Mstar := by
  classical
  let U (g : Fin ω) : Finset V := (groupVerts I g) \ coveredVertices Mstar
  have hU_card (g : Fin ω) : (U g).card ≤ (groupVerts I g).card - I.req g := by
    have hdisj_eq : (U g).card + ((coveredVertices Mstar).filter fun v ↦ I.group v = g).card =
        (groupVerts I g).card := by
      have h1 : (groupVerts I g) ∩ coveredVertices Mstar =
          (coveredVertices Mstar).filter fun v ↦ I.group v = g := by
        ext v; simp [groupVerts, and_comm]
      rw [← h1]
      exact Finset.card_sdiff_add_card_inter (groupVerts I g) (coveredVertices Mstar)
    have hreq := hMstar.2 g
    omega
  let toAux (g : Fin ω) (v : U g) : Fin ((groupVerts I g).card - I.req g) :=
    Fin.castLE (hU_card g) (Finset.equivFin (U g) v)
  have htoAux_inj (g : Fin ω) : Function.Injective (toAux g) := by
    intro v₁ v₂ h
    exact (Finset.equivFin (U g)).injective (Fin.castLE_injective _ h)
  let origPart : Finset (Sym2 (WBMAuxVertex I)) := Mstar.image (Sym2.map Sum.inl)
  let auxPart : Finset (Sym2 (WBMAuxVertex I)) :=
    Finset.univ.biUnion fun g : Fin ω ↦
      (U g).attach.image fun v ↦ s(Sum.inl v.1, Sum.inr ⟨g, toAux g v⟩)
  let M_H : Finset (Sym2 (WBMAuxVertex I)) := origPart ∪ auxPart
  have hM_edges : ∀ e ∈ M_H, e ∈ (wbmToMWMGraph I).edgeSet := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 h1
      have hedge := hMstar.1.1 e0 he0
      induction e0 using Sym2.ind with
      | _ u v => simpa [wbmToMWMGraph] using hedge
    · simp only [auxPart, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach] at h2
      obtain ⟨g, ⟨v, hv⟩, rfl⟩ := h2
      have hvg : I.group v = g := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1).2
      simpa [wbmToMWMGraph] using hvg
  have hM_deg : ∀ x : WBMAuxVertex I, edgeDeg M_H x ≤ 1 := by
    intro x
    rw [edgeDeg_eq_card_filter, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter] at he₁ he₂
    cases x with
    | inr a =>
      rcases a with ⟨g, idx⟩
      have getAux (e : Sym2 (WBMAuxVertex I)) (heM : e ∈ M_H) (ha : Sum.inr ⟨g, idx⟩ ∈ e) :
          ∃ v : U g, toAux g v = idx ∧ e = s(Sum.inl v.1, Sum.inr ⟨g, idx⟩) := by
        rcases Finset.mem_union.1 heM with h1 | h2
        · obtain ⟨e0, _, rfl⟩ := Finset.mem_image.1 h1
          rw [Sym2.mem_map] at ha
          obtain ⟨_, _, h⟩ := ha; cases h
        · simp only [auxPart, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach] at h2
          obtain ⟨g', v, rfl⟩ := h2
          rcases Sym2.mem_iff.1 ha with h | h
          · cases h
          · injection h with hsigma
            cases hsigma
            exact ⟨v, rfl, rfl⟩
      obtain ⟨v₁, h1, rfl⟩ := getAux e₁ he₁.1 he₁.2
      obtain ⟨v₂, h2, rfl⟩ := getAux e₂ he₂.1 he₂.2
      have hv_eq : v₁ = v₂ := htoAux_inj g (h1.trans h2.symm)
      rw [hv_eq]
    | inl v =>
      rcases Finset.mem_union.1 he₁.1 with h1 | h1 <;>
        rcases Finset.mem_union.1 he₂.1 with h2 | h2
      · obtain ⟨e₁0, he₁0, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨e₂0, he₂0, rfl⟩ := Finset.mem_image.1 h2
        have hv1 : v ∈ e₁0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₁.2
          injection heq with heq; exact heq ▸ hu
        have hv2 : v ∈ e₂0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₂.2
          injection heq with heq; exact heq ▸ hu
        have heq0 := Finset.card_le_one.1 (hMstar.1.2 v)
          e₁0 (Finset.mem_filter.2 ⟨he₁0, hv1⟩) e₂0 (Finset.mem_filter.2 ⟨he₂0, hv2⟩)
        rw [heq0]
      · exfalso
        obtain ⟨e₁0, he₁0, rfl⟩ := Finset.mem_image.1 h1
        have hv1 : v ∈ e₁0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₁.2
          injection heq with heq; exact heq ▸ hu
        simp only [auxPart, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach] at h2
        obtain ⟨g, ⟨u, hu⟩, rfl⟩ := h2
        rcases Sym2.mem_iff.1 he₂.2 with h | h
        · injection h with hvu; subst hvu
          exact (Finset.mem_sdiff.1 hu).2 (mem_coveredVertices.2 ⟨e₁0, he₁0, hv1⟩)
        · cases h
      · exfalso
        obtain ⟨e₂0, he₂0, rfl⟩ := Finset.mem_image.1 h2
        have hv2 : v ∈ e₂0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₂.2
          injection heq with heq; exact heq ▸ hu
        simp only [auxPart, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach] at h1
        obtain ⟨g, ⟨u, hu⟩, rfl⟩ := h1
        rcases Sym2.mem_iff.1 he₁.2 with h | h
        · injection h with hvu; subst hvu
          exact (Finset.mem_sdiff.1 hu).2 (mem_coveredVertices.2 ⟨e₂0, he₂0, hv2⟩)
        · cases h
      · simp only [auxPart, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach] at h1 h2
        obtain ⟨g₁, ⟨u₁, hu₁⟩, rfl⟩ := h1
        obtain ⟨g₂, ⟨u₂, hu₂⟩, rfl⟩ := h2
        have hvu1 : v = u₁ := by
          rcases Sym2.mem_iff.1 he₁.2 with h | h
          · injection h
          · cases h
        have hvu2 : v = u₂ := by
          rcases Sym2.mem_iff.1 he₂.2 with h | h
          · injection h
          · cases h
        subst hvu1; subst hvu2
        have hg1 : I.group v = g₁ := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hu₁).1).2
        have hg2 : I.group v = g₂ := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hu₂).1).2
        have hg : g₁ = g₂ := hg1.symm.trans hg2
        subst hg
        rfl
  have hallV : ∀ v : V, Sum.inl v ∈ coveredVertices M_H := by
    intro v
    by_cases hv : v ∈ coveredVertices Mstar
    · obtain ⟨e0, he0, hve0⟩ := mem_coveredVertices.1 hv
      refine mem_coveredVertices.2 ⟨e0.map Sum.inl, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ he0), Sym2.mem_map.2 ⟨v, hve0, rfl⟩⟩
    · let g := I.group v
      have hvU : v ∈ U g := Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, hv⟩
      refine mem_coveredVertices.2 ⟨s(Sum.inl v, Sum.inr ⟨g, toAux g ⟨v, hvU⟩⟩),
        Finset.mem_union_right _ ?_, Sym2.mem_mk_left _ _⟩
      simp only [auxPart, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      exact ⟨g, ⟨v, hvU⟩, rfl⟩
  have hextract : extractGEdges M_H = Mstar := by
    ext e
    rw [mem_extractGEdges]
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h1 | h2
      · obtain ⟨e0, he0, heq⟩ := Finset.mem_image.1 h1
        exact (Sym2.map.injective Sum.inl_injective heq) ▸ he0
      · simp only [auxPart, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach] at h2
        obtain ⟨g, v, heq⟩ := h2
        have hmem : Sum.inr (⟨g, toAux g v⟩ : Σ g : Fin ω, Fin ((groupVerts I g).card - I.req g)) ∈
            e.map Sum.inl := heq ▸ Sym2.mem_mk_right _ _
        obtain ⟨_, _, h⟩ := Sym2.mem_map.1 hmem
        cases h
    · intro he
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have hwt := sum_weight_bipartite_aux I.G I.weight M (wbmToMWMWeight I M)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) M_H
    (fun u v h ↦ by simpa [wbmToMWMGraph] using hM_edges _ h)
    (fun a b h ↦ by simpa [wbmToMWMGraph] using hM_edges _ h)
    (fun v ↦ hM_deg (Sum.inl v))
  have hkV : (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices M_H).card =
      Fintype.card V := by
    rw [Finset.filter_true_of_mem fun v _ ↦ hallV v, Finset.card_univ]
  refine ⟨M_H, ⟨hM_edges, hM_deg⟩, hallV, hextract, ?_⟩
  rw [hkV, hextract] at hwt
  exact hwt

/-- Specialized bipartite weight identity for any matching `M_H` of `wbmToMWMGraph I`. -/
private theorem wbmToMWM_edgeWeight_eq (I : WBMInstance V ω) (M : ℝ)
    {M_H : Finset (Sym2 (WBMAuxVertex I))}
    (hmatch : IsEdgeMatching (wbmToMWMGraph I) M_H) :
    edgeWeight (wbmToMWMWeight I M) M_H =
      ((Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices M_H).card : ℝ) * M -
        edgeWeight I.weight (extractGEdges M_H) :=
  sum_weight_bipartite_aux I.G I.weight M (wbmToMWMWeight I M)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) M_H
    (fun u v h ↦ by simpa [wbmToMWMGraph] using hmatch.1 _ h)
    (fun a b h ↦ by simpa [wbmToMWMGraph] using hmatch.1 _ h)
    (fun v ↦ hmatch.2 (Sum.inl v))

/-- **Infeasibility criterion (`main.tex:618`)**: under the standing well-formedness condition
`∀ g, ρ_g ≤ |V_g|` and `M > ∑_{e ∈ E(G)} p_e`, a WBM instance `I` is feasible iff a
maximum-weight matching in `H` has weight strictly greater than `(n - 1) * M`. -/
theorem wbmToMWM_infeasible_iff (I : WBMInstance V ω)
    (hreq : ∀ g : Fin ω, I.req g ≤ (groupVerts I g).card) {M : ℝ}
    (hM_big : ∑ e ∈ edgeFinsetOf I.G, I.weight e < M)
    {M_H : Finset (Sym2 (WBMAuxVertex I))}
    (hmax : IsMaxWeightMatching (wbmToMWMGraph I) (wbmToMWMWeight I M) M_H) :
    I.IsFeasible ↔ ((Fintype.card V : ℝ) - 1) * M < edgeWeight (wbmToMWMWeight I M) M_H := by
  classical
  rw [edgeFinsetOf_eq_edgeFinset] at hM_big
  have hM_pos : 0 < M := lt_of_le_of_lt
    (Finset.sum_nonneg fun e he ↦ I.weight_nonneg e (SimpleGraph.mem_edgeFinset.1 he)) hM_big
  constructor
  · rintro ⟨Mstar, hMstar⟩
    obtain ⟨MHstar, hMHstar_match, _, _, hMHstar_wt⟩ := exists_extension_wbmToMWM I hMstar M
    have hle : edgeWeight I.weight Mstar ≤ ∑ e ∈ I.G.edgeFinset, I.weight e :=
      edgeWeight_le_of_subset (fun e he ↦ SimpleGraph.mem_edgeFinset.2 (hMstar.1.1 e he))
        (fun e he ↦ I.weight_nonneg e (SimpleGraph.mem_edgeFinset.1 he))
    have hopt := hmax.2 MHstar hMHstar_match
    linarith
  · intro hgt
    have hwt := wbmToMWM_edgeWeight_eq I M hmax.1
    have hG_nn : 0 ≤ edgeWeight I.weight (extractGEdges M_H) :=
      Finset.sum_nonneg fun e he ↦ I.weight_nonneg e (by
        have := hmax.1.1 _ (mem_extractGEdges.1 he)
        induction e using Sym2.ind with
        | _ u v => simpa [wbmToMWMGraph] using this)
    obtain ⟨_, hallV⟩ := all_inl_covered_of_weight_gt hM_pos hG_nn hgt hwt
    refine ⟨extractGEdges M_H, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      have := hmax.1.1 _ (mem_extractGEdges.1 he)
      induction e using Sym2.ind with
      | _ u v => simpa [wbmToMWMGraph] using this
    · intro v
      have hsub : ((extractGEdges M_H).filter fun e ↦ v ∈ e).image (Sym2.map Sum.inl) ⊆
          M_H.filter fun e' ↦ Sum.inl v ∈ e' := by
        intro e' he'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
        rw [Finset.mem_filter] at he ⊢
        exact ⟨mem_extractGEdges.1 he.1, Sym2.mem_map.2 ⟨v, he.2, rfl⟩⟩
      calc edgeDeg (extractGEdges M_H) v
          = (((extractGEdges M_H).filter fun e ↦ v ∈ e).image (Sym2.map Sum.inl)).card :=
            (Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)).symm
        _ ≤ edgeDeg M_H (Sum.inl v) := Finset.card_le_card hsub
        _ ≤ 1 := hmax.1.2 (Sum.inl v)
    · intro g
      let unmatched : Finset V := (groupVerts I g) \ coveredVertices (extractGEdges M_H)
      have hunm_aux : ∀ v ∈ unmatched,
          ∃ idx : Fin ((groupVerts I g).card - I.req g),
            s(Sum.inl v, Sum.inr ⟨g, idx⟩) ∈ M_H := by
        intro v hv
        have hv_g : I.group v = g := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1).2
        have hv_notG : v ∉ coveredVertices (extractGEdges M_H) := (Finset.mem_sdiff.1 hv).2
        obtain ⟨e, heM, hve⟩ := mem_coveredVertices.1 (hallV v)
        rcases Sym2.mem_iff_exists.1 hve with ⟨y, rfl⟩
        cases y with
        | inl u =>
          exfalso
          exact hv_notG (mem_coveredVertices.2 ⟨s(v, u), mem_extractGEdges.2 (by simpa using heM),
            Sym2.mem_mk_left v u⟩)
        | inr a =>
          rcases a with ⟨g', idx⟩
          have hg' : I.group v = g' := by simpa [wbmToMWMGraph] using hmax.1.1 _ heM
          have heqg : g' = g := hg'.symm.trans hv_g
          subst heqg
          exact ⟨idx, heM⟩
      let f_aux : unmatched → Fin ((groupVerts I g).card - I.req g) :=
        fun v ↦ (hunm_aux v.1 v.2).choose
      have hf_inj : Function.Injective f_aux := by
        intro v₁ v₂ h
        have h1 : s(Sum.inl v₁.1, Sum.inr ⟨g, f_aux v₁⟩) ∈ M_H := (hunm_aux v₁.1 v₁.2).choose_spec
        have h2 : s(Sum.inl v₂.1, Sum.inr ⟨g, f_aux v₂⟩) ∈ M_H := (hunm_aux v₂.1 v₂.2).choose_spec
        rw [← h] at h2
        have heq := Finset.card_le_one.1 (hmax.1.2 (Sum.inr ⟨g, f_aux v₁⟩))
          _ (Finset.mem_filter.2 ⟨h1, Sym2.mem_mk_right _ _⟩)
          _ (Finset.mem_filter.2 ⟨h2, Sym2.mem_mk_right _ _⟩)
        rcases Sym2.eq_iff.1 heq with ⟨hv, _⟩ | ⟨hc, _⟩
        · injection hv with hv; exact Subtype.ext hv
        · cases hc
      have hunm_le : unmatched.card ≤ (groupVerts I g).card - I.req g := by
        simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f_aux hf_inj
      have hpart : unmatched.card +
          ((coveredVertices (extractGEdges M_H)).filter fun v ↦ I.group v = g).card =
          (groupVerts I g).card := by
        have h1 : (groupVerts I g) ∩ coveredVertices (extractGEdges M_H) =
            (coveredVertices (extractGEdges M_H)).filter fun v ↦ I.group v = g := by
          ext v; simp [groupVerts, and_comm]
        rw [← h1]
        exact Finset.card_sdiff_add_card_inter
          (groupVerts I g) (coveredVertices (extractGEdges M_H))
      have hrg := hreq g
      omega

/-- **Lemma `lem:feasibility` (`main.tex:709-720`)**: assuming `I` is feasible and
`M > ∑_{e ∈ E(G)} p_e`, any maximum-weight matching `M_H` of `H` saturates all vertices of `V`
and matches at least `ρ_g` vertices of each group `V_g` via edges of `G`. -/
theorem lem_feasibility (I : WBMInstance V ω) (hfeas : I.IsFeasible) {M : ℝ}
    (hM_big : ∑ e ∈ edgeFinsetOf I.G, I.weight e < M)
    {M_H : Finset (Sym2 (WBMAuxVertex I))}
    (hmax : IsMaxWeightMatching (wbmToMWMGraph I) (wbmToMWMWeight I M) M_H) :
    (∀ v : V, Sum.inl v ∈ coveredVertices M_H) ∧
    I.IsFeasibleMatching (extractGEdges M_H) := by
  classical
  rw [edgeFinsetOf_eq_edgeFinset] at hM_big
  have hM_pos : 0 < M := lt_of_le_of_lt
    (Finset.sum_nonneg fun e he ↦ I.weight_nonneg e (SimpleGraph.mem_edgeFinset.1 he)) hM_big
  obtain ⟨Mstar, hMstar⟩ := hfeas
  have hreq_le (g : Fin ω) : I.req g ≤ (groupVerts I g).card := by
    have hsub : ((coveredVertices Mstar).filter fun v ↦ I.group v = g) ⊆ groupVerts I g := by
      intro v hv; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
    exact (hMstar.2 g).trans (Finset.card_le_card hsub)
  have hgt : ((Fintype.card V : ℝ) - 1) * M < edgeWeight (wbmToMWMWeight I M) M_H := by
    obtain ⟨MHstar, hMHstar_match, _, _, hMHstar_wt⟩ := exists_extension_wbmToMWM I hMstar M
    have hle : edgeWeight I.weight Mstar ≤ ∑ e ∈ I.G.edgeFinset, I.weight e :=
      edgeWeight_le_of_subset (fun e he ↦ SimpleGraph.mem_edgeFinset.2 (hMstar.1.1 e he))
        (fun e he ↦ I.weight_nonneg e (SimpleGraph.mem_edgeFinset.1 he))
    have hopt := hmax.2 MHstar hMHstar_match
    linarith
  have hwt := wbmToMWM_edgeWeight_eq I M hmax.1
  have hG_nn : 0 ≤ edgeWeight I.weight (extractGEdges M_H) :=
    Finset.sum_nonneg fun e he ↦ I.weight_nonneg e (by
      have := hmax.1.1 _ (mem_extractGEdges.1 he)
      induction e using Sym2.ind with
      | _ u v => simpa [wbmToMWMGraph] using this)
  obtain ⟨_, hallV⟩ := all_inl_covered_of_weight_gt hM_pos hG_nn hgt hwt
  refine ⟨hallV, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    have := hmax.1.1 _ (mem_extractGEdges.1 he)
    induction e using Sym2.ind with
    | _ u v => simpa [wbmToMWMGraph] using this
  · intro v
    have hsub : ((extractGEdges M_H).filter fun e ↦ v ∈ e).image (Sym2.map Sum.inl) ⊆
        M_H.filter fun e' ↦ Sum.inl v ∈ e' := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      rw [Finset.mem_filter] at he ⊢
      exact ⟨mem_extractGEdges.1 he.1, Sym2.mem_map.2 ⟨v, he.2, rfl⟩⟩
    calc edgeDeg (extractGEdges M_H) v
        = (((extractGEdges M_H).filter fun e ↦ v ∈ e).image (Sym2.map Sum.inl)).card :=
          (Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)).symm
      _ ≤ edgeDeg M_H (Sum.inl v) := Finset.card_le_card hsub
      _ ≤ 1 := hmax.1.2 (Sum.inl v)
  · intro g
    let unmatched : Finset V := (groupVerts I g) \ coveredVertices (extractGEdges M_H)
    have hunm_aux : ∀ v ∈ unmatched,
        ∃ idx : Fin ((groupVerts I g).card - I.req g),
          s(Sum.inl v, Sum.inr ⟨g, idx⟩) ∈ M_H := by
      intro v hv
      have hv_g : I.group v = g := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1).2
      have hv_notG : v ∉ coveredVertices (extractGEdges M_H) := (Finset.mem_sdiff.1 hv).2
      obtain ⟨e, heM, hve⟩ := mem_coveredVertices.1 (hallV v)
      rcases Sym2.mem_iff_exists.1 hve with ⟨y, rfl⟩
      cases y with
      | inl u =>
        exfalso
        exact hv_notG (mem_coveredVertices.2 ⟨s(v, u), mem_extractGEdges.2 (by simpa using heM),
          Sym2.mem_mk_left v u⟩)
      | inr a =>
        rcases a with ⟨g', idx⟩
        have hg' : I.group v = g' := by simpa [wbmToMWMGraph] using hmax.1.1 _ heM
        have heqg : g' = g := hg'.symm.trans hv_g
        subst heqg
        exact ⟨idx, heM⟩
    let f_aux : unmatched → Fin ((groupVerts I g).card - I.req g) :=
      fun v ↦ (hunm_aux v.1 v.2).choose
    have hf_inj : Function.Injective f_aux := by
      intro v₁ v₂ h
      have h1 : s(Sum.inl v₁.1, Sum.inr ⟨g, f_aux v₁⟩) ∈ M_H := (hunm_aux v₁.1 v₁.2).choose_spec
      have h2 : s(Sum.inl v₂.1, Sum.inr ⟨g, f_aux v₂⟩) ∈ M_H := (hunm_aux v₂.1 v₂.2).choose_spec
      rw [← h] at h2
      have heq := Finset.card_le_one.1 (hmax.1.2 (Sum.inr ⟨g, f_aux v₁⟩))
        _ (Finset.mem_filter.2 ⟨h1, Sym2.mem_mk_right _ _⟩)
        _ (Finset.mem_filter.2 ⟨h2, Sym2.mem_mk_right _ _⟩)
      rcases Sym2.eq_iff.1 heq with ⟨hv, _⟩ | ⟨hc, _⟩
      · injection hv with hv; exact Subtype.ext hv
      · cases hc
    have hunm_le : unmatched.card ≤ (groupVerts I g).card - I.req g := by
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f_aux hf_inj
    have hpart : unmatched.card +
        ((coveredVertices (extractGEdges M_H)).filter fun v ↦ I.group v = g).card =
        (groupVerts I g).card := by
      have h1 : (groupVerts I g) ∩ coveredVertices (extractGEdges M_H) =
          (coveredVertices (extractGEdges M_H)).filter fun v ↦ I.group v = g := by
        ext v; simp [groupVerts, and_comm]
      rw [← h1]
      exact Finset.card_sdiff_add_card_inter (groupVerts I g) (coveredVertices (extractGEdges M_H))
    have hrg := hreq_le g
    omega

/-- **Lemma `lem:optimality` (`main.tex:723-746`)**: assuming `I` is feasible and
`M > ∑_{e ∈ E(G)} p_e`, the restriction `M_H ∩ E(G)` of any maximum-weight matching `M_H` of `H`
is a minimum-weight feasible matching for the Weighted Budgeted Matching instance `I`. -/
theorem lem_optimality (I : WBMInstance V ω) (hfeas : I.IsFeasible) {M : ℝ}
    (hM_big : ∑ e ∈ edgeFinsetOf I.G, I.weight e < M)
    {M_H : Finset (Sym2 (WBMAuxVertex I))}
    (hmax : IsMaxWeightMatching (wbmToMWMGraph I) (wbmToMWMWeight I M) M_H) :
    I.IsOptimal (extractGEdges M_H) := by
  classical
  obtain ⟨hallV, hfeasG⟩ := lem_feasibility I hfeas hM_big hmax
  refine ⟨hfeasG, fun M' hM' ↦ ?_⟩
  obtain ⟨M_H', hM_H'match, _, _, hM_H'wt⟩ := exists_extension_wbmToMWM I hM' M
  have hwt := wbmToMWM_edgeWeight_eq I M hmax.1
  have hkV : (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices M_H).card =
      Fintype.card V := by
    rw [Finset.filter_true_of_mem fun v _ ↦ hallV v, Finset.card_univ]
  rw [hkV] at hwt
  have hopt := hmax.2 M_H' hM_H'match
  linarith

/-- **Lemma `lem:min-max` (`main.tex:705-707`)**: exact reduction from Weighted Budgeted Matching
on `(n, m)` to Maximum Weight Matching on `(≤ 2n, ≤ m + n^2)` with infeasibility certificate
and optimality recovery. -/
theorem lem_min_max (I : WBMInstance V ω) {M : ℝ}
    (hM_big : ∑ e ∈ edgeFinsetOf I.G, I.weight e < M) :
    Fintype.card (WBMAuxVertex I) ≤ 2 * Fintype.card V ∧
    ((edgeFinsetOf (wbmToMWMGraph I)).card ≤ (edgeFinsetOf I.G).card + (Fintype.card V) ^ 2) ∧
    (∀ M_H, IsMaxWeightMatching (wbmToMWMGraph I) (wbmToMWMWeight I M) M_H →
      I.IsFeasible → I.IsOptimal (extractGEdges M_H)) :=
  ⟨wbmToMWM_card_vertices_le I, wbmToMWM_card_edges_le I,
    fun _ hmax hfeas ↦ lem_optimality I hfeas hM_big hmax⟩

end DecidableWBM

end WBMToMWM

/-! ### Part 3: Contracted `b`-Matching (`f`-Factor) Reduction and Theorem `thm:EC` -/

section ContractedBMatching

variable {V : Type*} [Fintype V] {ω : ℕ}

/-- Contracted `b`-matching (`f`-factor) graph of `main.tex:778-780`: contracts each `V'_g` into
a single vertex `Sum.inr g` with degree bound `|V_g| - ρ_g` and edges of weight `M` to all
`v ∈ V_g`, while every `v ∈ V` keeps degree bound `1`. -/
def wbmToBMatching (I : WBMInstance V ω) (M : ℝ) : BMatchingInstance (V ⊕ Fin ω) where
  G := {
    Adj := fun x y ↦
      match x, y with
      | Sum.inl u, Sum.inl v => I.G.Adj u v
      | Sum.inl v, Sum.inr g => I.group v = g
      | Sum.inr g, Sum.inl v => I.group v = g
      | Sum.inr _, Sum.inr _ => False
    symm := ⟨fun x y h ↦ by
      cases x <;> cases y <;> simp only at h ⊢
      · exact h.symm
      · exact h
      · exact h⟩
    loopless := ⟨fun x h ↦ by
      cases x with
      | inl v => exact I.G.loopless.irrefl v h
      | inr _ => exact h⟩
  }
  weight := Sym2.lift ⟨fun x y ↦
    match x, y with
    | Sum.inl u, Sum.inl v => 2 * M - I.weight s(u, v)
    | Sum.inl _, Sum.inr _ => M
    | Sum.inr _, Sum.inl _ => M
    | Sum.inr _, Sum.inr _ => 0,
    fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
  cap x :=
    match x with
    | Sum.inl _ => 1
    | Sum.inr g => (groupVerts I g).card - I.req g

/-- Vertex count of the contracted `b`-matching graph is `n + ω` (`main.tex:779`). -/
theorem wbmToBMatching_card_vertices :
    Fintype.card (V ⊕ Fin ω) = Fintype.card V + ω := by
  simp

/-- Edge count of the contracted `b`-matching graph is at most `m + n` (`main.tex:779`). -/
theorem wbmToBMatching_card_edges_le (I : WBMInstance V ω) (M : ℝ) :
    (edgeFinsetOf (wbmToBMatching I M).G).card ≤ (edgeFinsetOf I.G).card + Fintype.card V := by
  classical
  rw [edgeFinsetOf_eq_edgeFinset, edgeFinsetOf_eq_edgeFinset]
  let orig : Finset (Sym2 (V ⊕ Fin ω)) := I.G.edgeFinset.image (Sym2.map Sum.inl)
  let star : Finset (Sym2 (V ⊕ Fin ω)) :=
    Finset.univ.image fun v : V ↦ s(Sum.inl v, Sum.inr (I.group v))
  have hsub : (wbmToBMatching I M).G.edgeFinset ⊆ orig ∪ star := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨s(u, v), ?_, by simp⟩)
          exact SimpleGraph.mem_edgeFinset.2 (by simpa [wbmToBMatching] using he)
        | inr g =>
          have hg : I.group u = g := by simpa [wbmToBMatching] using he
          subst hg
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩)
      | inr g =>
        cases y with
        | inl v =>
          have hg : I.group v = g := by simpa [wbmToBMatching] using he
          subst hg
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, Finset.mem_univ _, ?_⟩)
          exact Sym2.eq_swap
        | inr _ => simp [wbmToBMatching, SimpleGraph.mem_edgeSet] at he
  calc (wbmToBMatching I M).G.edgeFinset.card
      ≤ (orig ∪ star).card := Finset.card_le_card hsub
    _ ≤ orig.card + star.card := Finset.card_union_le _ _
    _ ≤ I.G.edgeFinset.card + Fintype.card V :=
        Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans_eq Finset.card_univ)

/-- Total degree capacity `∑ u, b(u) ≤ 2n` of the contracted `b`-matching instance. -/
theorem wbmToBMatching_sum_cap_le (I : WBMInstance V ω) (M : ℝ) :
    ∑ u : V ⊕ Fin ω, (wbmToBMatching I M).cap u ≤ 2 * Fintype.card V := by
  rw [Fintype.sum_sum_type]
  simp only [wbmToBMatching, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hsum : ∑ g : Fin ω, ((groupVerts I g).card - I.req g) ≤ Fintype.card V := by
    calc ∑ g : Fin ω, ((groupVerts I g).card - I.req g)
        ≤ ∑ g : Fin ω, (groupVerts I g).card := Finset.sum_le_sum fun g _ ↦ Nat.sub_le _ _
      _ = Fintype.card V := sum_card_groupVerts I
  omega

/-- Full composed reduction from Weighted Partition Edge Cover (`W-PEC`) to degree-constrained
`b`-matching (`f`-factor) (`main.tex:608-611`, `778-781`). -/
noncomputable def wpecToBMatching (I : WPECInstance V ω) (M : ℝ) :
    BMatchingInstance ((V ⊕ V) ⊕ Fin (ω + 1)) :=
  wbmToBMatching (wpecToWBM I) M

section DecidableBMatching

variable [DecidableEq V]

/-- Extension of any feasible WBM matching `M*` to a feasible `b`-matching in `wbmToBMatching I M`
of weight `n * M - p(M*)`. -/
private theorem exists_extension_wbmToBMatching (I : WBMInstance V ω) {Mstar : Finset (Sym2 V)}
    (hMstar : I.IsFeasibleMatching Mstar) (M : ℝ) :
    ∃ F : Finset (Sym2 (V ⊕ Fin ω)),
      (wbmToBMatching I M).IsFeasible F ∧
      edgeWeight (wbmToBMatching I M).weight F =
        (Fintype.card V : ℝ) * M - edgeWeight I.weight Mstar := by
  classical
  let origPart : Finset (Sym2 (V ⊕ Fin ω)) := Mstar.image (Sym2.map Sum.inl)
  let unmatched : Finset V := Finset.univ \ coveredVertices Mstar
  let auxPart : Finset (Sym2 (V ⊕ Fin ω)) :=
    unmatched.image fun v ↦ s(Sum.inl v, Sum.inr (I.group v))
  let F : Finset (Sym2 (V ⊕ Fin ω)) := origPart ∪ auxPart
  have hF_edges : ∀ e ∈ F, e ∈ (wbmToBMatching I M).G.edgeSet := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 h1
      have hedge := hMstar.1.1 e0 he0
      induction e0 using Sym2.ind with
      | _ u v => simpa [wbmToBMatching] using hedge
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 h2
      simp [wbmToBMatching]
  have hF_deg : ∀ x : V ⊕ Fin ω, edgeDeg F x ≤ (wbmToBMatching I M).cap x := by
    intro x
    cases x with
    | inl v =>
      dsimp only [wbmToBMatching]
      rw [edgeDeg_eq_card_filter, Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      rcases Finset.mem_union.1 he₁.1 with h1 | h1 <;>
        rcases Finset.mem_union.1 he₂.1 with h2 | h2
      · obtain ⟨e₁0, he₁0, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨e₂0, he₂0, rfl⟩ := Finset.mem_image.1 h2
        have hv1 : v ∈ e₁0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₁.2
          injection heq with heq; exact heq ▸ hu
        have hv2 : v ∈ e₂0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₂.2
          injection heq with heq; exact heq ▸ hu
        rw [Finset.card_le_one.1 (hMstar.1.2 v) e₁0 (Finset.mem_filter.2 ⟨he₁0, hv1⟩)
          e₂0 (Finset.mem_filter.2 ⟨he₂0, hv2⟩)]
      · exfalso
        obtain ⟨e₁0, he₁0, rfl⟩ := Finset.mem_image.1 h1
        have hv1 : v ∈ e₁0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₁.2
          injection heq with heq; exact heq ▸ hu
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
        rcases Sym2.mem_iff.1 he₂.2 with h | h
        · injection h with hvu; subst hvu
          exact (Finset.mem_sdiff.1 hu).2 (mem_coveredVertices.2 ⟨e₁0, he₁0, hv1⟩)
        · cases h
      · exfalso
        obtain ⟨e₂0, he₂0, rfl⟩ := Finset.mem_image.1 h2
        have hv2 : v ∈ e₂0 := by
          obtain ⟨u, hu, heq⟩ := Sym2.mem_map.1 he₂.2
          injection heq with heq; exact heq ▸ hu
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h1
        rcases Sym2.mem_iff.1 he₁.2 with h | h
        · injection h with hvu; subst hvu
          exact (Finset.mem_sdiff.1 hu).2 (mem_coveredVertices.2 ⟨e₂0, he₂0, hv2⟩)
        · cases h
      · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.1 h2
        have hvu1 : v = u₁ := by
          rcases Sym2.mem_iff.1 he₁.2 with h | h
          · injection h
          · cases h
        have hvu2 : v = u₂ := by
          rcases Sym2.mem_iff.1 he₂.2 with h | h
          · injection h
          · cases h
        subst hvu1; subst hvu2; rfl
    | inr g =>
      dsimp only [wbmToBMatching]
      have hsub : F.filter (fun e ↦ Sum.inr g ∈ e) ⊆
          ((groupVerts I g) \ coveredVertices Mstar).image fun v ↦ s(Sum.inl v, Sum.inr g) := by
        intro e he
        rw [Finset.mem_filter] at he
        rcases Finset.mem_union.1 he.1 with h1 | h2
        · obtain ⟨e0, _, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨_, _, h⟩ := Sym2.mem_map.1 he.2; cases h
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h2
          rcases Sym2.mem_iff.1 he.2 with h | h
          · cases h
          · injection h with hgv
            rw [← hgv]
            exact Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hgv.symm⟩,
                (Finset.mem_sdiff.1 hv).2⟩, rfl⟩
      have hcard_unm : ((groupVerts I g) \ coveredVertices Mstar).card ≤
          (groupVerts I g).card - I.req g := by
        have h1 : (groupVerts I g) ∩ coveredVertices Mstar =
            (coveredVertices Mstar).filter fun v ↦ I.group v = g := by
          ext v; simp [groupVerts, and_comm]
        have h2 := Finset.card_sdiff_add_card_inter (groupVerts I g) (coveredVertices Mstar)
        rw [h1] at h2
        have hreq := hMstar.2 g
        omega
      calc edgeDeg F (Sum.inr g)
          ≤ (((groupVerts I g) \ coveredVertices Mstar).image
              fun v ↦ s(Sum.inl v, Sum.inr g)).card :=
            Finset.card_le_card hsub
        _ ≤ ((groupVerts I g) \ coveredVertices Mstar).card := Finset.card_image_le
        _ ≤ (groupVerts I g).card - I.req g := hcard_unm
  have hallV : ∀ v : V, Sum.inl v ∈ coveredVertices F := by
    intro v
    by_cases hv : v ∈ coveredVertices Mstar
    · obtain ⟨e0, he0, hve0⟩ := mem_coveredVertices.1 hv
      exact mem_coveredVertices.2 ⟨e0.map Sum.inl, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ he0), Sym2.mem_map.2 ⟨v, hve0, rfl⟩⟩
    · exact mem_coveredVertices.2 ⟨s(Sum.inl v, Sum.inr (I.group v)),
        Finset.mem_union_right _
          (Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩),
        Sym2.mem_mk_left _ _⟩
  have hextract : extractGEdges F = Mstar := by
    ext e
    rw [mem_extractGEdges]
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h1 | h2
      · obtain ⟨e0, he0, heq⟩ := Finset.mem_image.1 h1
        exact (Sym2.map.injective Sum.inl_injective heq) ▸ he0
      · obtain ⟨v, _, heq⟩ := Finset.mem_image.1 h2
        have hmem : Sum.inr (I.group v) ∈ e.map Sum.inl := heq ▸ Sym2.mem_mk_right _ _
        obtain ⟨_, _, h⟩ := Sym2.mem_map.1 hmem
        cases h
    · intro he; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have hwt := sum_weight_bipartite_aux I.G I.weight M (wbmToBMatching I M).weight
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) F
    (fun u v h ↦ by simpa [wbmToBMatching] using hF_edges _ h)
    (fun a b h ↦ by simpa [wbmToBMatching] using hF_edges _ h)
    (fun v ↦ hF_deg (Sum.inl v))
  have hkV : (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ coveredVertices F).card =
      Fintype.card V := by
    rw [Finset.filter_true_of_mem fun v _ ↦ hallV v, Finset.card_univ]
  refine ⟨F, ⟨hF_edges, hF_deg⟩, ?_⟩
  rw [hkV, hextract] at hwt
  exact hwt

/-- Feasibility and optimality of the contracted `b`-matching reduction for WBM
(`main.tex:778-780`): for `M > ∑_{e ∈ E(G)} p_e`, if `I` is feasible and `F` is a maximum-weight
`b`-matching of `wbmToBMatching I M`, then `extractGEdges F` is an optimal solution to `I`. -/
theorem wbmToBMatching_optimal (I : WBMInstance V ω) (hfeas : I.IsFeasible) {M : ℝ}
    (hM_big : ∑ e ∈ edgeFinsetOf I.G, I.weight e < M)
    {F : Finset (Sym2 (V ⊕ Fin ω))} (hopt : (wbmToBMatching I M).IsOptimal F) :
    I.IsOptimal (extractGEdges F) := by
  classical
  rw [edgeFinsetOf_eq_edgeFinset] at hM_big
  have hM_pos : 0 < M := lt_of_le_of_lt
    (Finset.sum_nonneg fun e he ↦ I.weight_nonneg e (SimpleGraph.mem_edgeFinset.1 he)) hM_big
  obtain ⟨Mstar, hMstar⟩ := hfeas
  have hreq_le (g : Fin ω) : I.req g ≤ (groupVerts I g).card := by
    have hsub : ((coveredVertices Mstar).filter fun v ↦ I.group v = g) ⊆ groupVerts I g := by
      intro v hv; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
    exact (hMstar.2 g).trans (Finset.card_le_card hsub)
  have hgt : ((Fintype.card V : ℝ) - 1) * M < edgeWeight (wbmToBMatching I M).weight F := by
    obtain ⟨Fstar, hFstar_feas, hFstar_wt⟩ := exists_extension_wbmToBMatching I hMstar M
    have hle : edgeWeight I.weight Mstar ≤ ∑ e ∈ I.G.edgeFinset, I.weight e :=
      edgeWeight_le_of_subset (fun e he ↦ SimpleGraph.mem_edgeFinset.2 (hMstar.1.1 e he))
        (fun e he ↦ I.weight_nonneg e (SimpleGraph.mem_edgeFinset.1 he))
    have hge := hopt.2 Fstar hFstar_feas
    linarith
  have hwt := sum_weight_bipartite_aux I.G I.weight M (wbmToBMatching I M).weight
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) F
    (fun u v h ↦ by simpa [wbmToBMatching] using hopt.1.1 _ h)
    (fun a b h ↦ by simpa [wbmToBMatching] using hopt.1.1 _ h)
    (fun v ↦ hopt.1.2 (Sum.inl v))
  have hG_nn : 0 ≤ edgeWeight I.weight (extractGEdges F) :=
    Finset.sum_nonneg fun e he ↦ I.weight_nonneg e (by
      have := hopt.1.1 _ (mem_extractGEdges.1 he)
      induction e using Sym2.ind with
      | _ u v => simpa [wbmToBMatching] using this)
  obtain ⟨hk_eq, hallV⟩ := all_inl_covered_of_weight_gt hM_pos hG_nn hgt hwt
  have hfeasG : I.IsFeasibleMatching (extractGEdges F) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      have := hopt.1.1 _ (mem_extractGEdges.1 he)
      induction e using Sym2.ind with
      | _ u v => simpa [wbmToBMatching] using this
    · intro v
      have hsub : ((extractGEdges F).filter fun e ↦ v ∈ e).image (Sym2.map Sum.inl) ⊆
          F.filter fun e' ↦ Sum.inl v ∈ e' := by
        intro e' he'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
        rw [Finset.mem_filter] at he ⊢
        exact ⟨mem_extractGEdges.1 he.1, Sym2.mem_map.2 ⟨v, he.2, rfl⟩⟩
      calc edgeDeg (extractGEdges F) v
          = (((extractGEdges F).filter fun e ↦ v ∈ e).image (Sym2.map Sum.inl)).card :=
            (Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)).symm
        _ ≤ edgeDeg F (Sum.inl v) := Finset.card_le_card hsub
        _ ≤ 1 := hopt.1.2 (Sum.inl v)
    · intro g
      let unmatched : Finset V := (groupVerts I g) \ coveredVertices (extractGEdges F)
      have hsub_deg : unmatched.image (fun v ↦ s(Sum.inl v, Sum.inr g)) ⊆
          F.filter fun e ↦ Sum.inr g ∈ e := by
        intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
        have hv_g : I.group v = g := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1).2
        have hv_notG : v ∉ coveredVertices (extractGEdges F) := (Finset.mem_sdiff.1 hv).2
        obtain ⟨e0, he0F, hve0⟩ := mem_coveredVertices.1 (hallV v)
        rcases Sym2.mem_iff_exists.1 hve0 with ⟨y, rfl⟩
        cases y with
        | inl u =>
          exfalso
          exact hv_notG (mem_coveredVertices.2 ⟨s(v, u), mem_extractGEdges.2 (by simpa using he0F),
            Sym2.mem_mk_left v u⟩)
        | inr g' =>
          have hg' : I.group v = g' := by simpa [wbmToBMatching] using hopt.1.1 _ he0F
          have heqg : g' = g := hg'.symm.trans hv_g
          subst heqg
          exact Finset.mem_filter.2 ⟨he0F, Sym2.mem_mk_right _ _⟩
      have hinj : Function.Injective (fun v : V ↦ s(Sum.inl v, Sum.inr g)) := by
        intro v₁ v₂ h
        rcases Sym2.eq_iff.1 h with ⟨hv, _⟩ | ⟨hc, _⟩
        · injection hv
        · cases hc
      have hunm_le : unmatched.card ≤ (groupVerts I g).card - I.req g := by
        calc unmatched.card
            = (unmatched.image fun v ↦ s(Sum.inl v, Sum.inr g)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ edgeDeg F (Sum.inr g) := Finset.card_le_card hsub_deg
          _ ≤ (groupVerts I g).card - I.req g := hopt.1.2 (Sum.inr g)
      have hpart : unmatched.card +
          ((coveredVertices (extractGEdges F)).filter fun v ↦ I.group v = g).card =
          (groupVerts I g).card := by
        have h1 : (groupVerts I g) ∩ coveredVertices (extractGEdges F) =
            (coveredVertices (extractGEdges F)).filter fun v ↦ I.group v = g := by
          ext v; simp [groupVerts, and_comm]
        rw [← h1]
        exact Finset.card_sdiff_add_card_inter (groupVerts I g) (coveredVertices (extractGEdges F))
      have hrg := hreq_le g
      omega
  refine ⟨hfeasG, fun M' hM' ↦ ?_⟩
  obtain ⟨F', hF'feas, hF'wt⟩ := exists_extension_wbmToBMatching I hM' M
  have hge := hopt.2 F' hF'feas
  rw [hk_eq] at hwt
  linarith

/-- Solution recovery from a `b`-matching of `wpecToBMatching I M` back to a Partition Edge Cover
of `I`. -/
noncomputable def wpecRecoverFromBMatching (I : WPECInstance V ω)
    (F : Finset (Sym2 ((V ⊕ V) ⊕ Fin (ω + 1)))) : Finset (Sym2 V) :=
  wpecRecover I (extractGEdges F)

/-- **Theorem `thm:EC` (`main.tex:214-217`, `778-781`)**: Exact reduction of Weighted Partition
Edge Cover on `(n, m)` with `ω` groups to a single maximum-weight `b`-matching (`f`-factor)
instance on `2n + ω + 1` vertices, at most `m + 3n` edges, and total degree bound `≤ 4n`,
together with exact optimal recovery and unconditional existence of an optimal solution. -/
theorem thm_EC_exact_reduction (I : WPECInstance V ω) {M : ℝ}
    (hM_big : ∑ e ∈ edgeFinsetOf (wpecToWBM I).G, (wpecToWBM I).weight e < M) :
    Fintype.card ((V ⊕ V) ⊕ Fin (ω + 1)) = 2 * Fintype.card V + ω + 1 ∧
    ((edgeFinsetOf (wpecToBMatching I M).G).card ≤
      (edgeFinsetOf I.G).card + 3 * Fintype.card V) ∧
    (∑ u : (V ⊕ V) ⊕ Fin (ω + 1), (wpecToBMatching I M).cap u ≤ 4 * Fintype.card V) ∧
    (∀ F, (wpecToBMatching I M).IsOptimal F → I.IsFeasible →
      I.IsOptimal (wpecRecoverFromBMatching I F)) ∧
    (I.IsFeasible → ∃ F_opt, I.IsOptimal F_opt) := by
  classical
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
  · calc (edgeFinsetOf (wpecToBMatching I M).G).card
        ≤ (edgeFinsetOf (wpecToWBM I).G).card + Fintype.card (V ⊕ V) :=
          wbmToBMatching_card_edges_le (wpecToWBM I) M
      _ ≤ ((edgeFinsetOf I.G).card + Fintype.card V) + 2 * Fintype.card V :=
          Nat.add_le_add (wpecToWBM_card_edges_le I) (le_of_eq wpecToWBM_card_vertices)
      _ = (edgeFinsetOf I.G).card + 3 * Fintype.card V := by omega
  · calc ∑ u, (wpecToBMatching I M).cap u
        ≤ 2 * Fintype.card (V ⊕ V) := wbmToBMatching_sum_cap_le (wpecToWBM I) M
      _ = 4 * Fintype.card V := by rw [wpecToWBM_card_vertices]; omega
  · intro F hFopt hIfeas
    have hWBMfeas : (wpecToWBM I).IsFeasible := (lem_PEC_WBM I).2.2.1.1 hIfeas
    have hMopt : (wpecToWBM I).IsOptimal (extractGEdges F) :=
      wbmToBMatching_optimal (wpecToWBM I) hWBMfeas hM_big hFopt
    exact (lem_PEC_WBM I).2.2.2 _ hMopt
  · intro hIfeas
    obtain ⟨F, hFopt⟩ := (wpecToBMatching I M).exists_isOptimal
    have hWBMfeas : (wpecToWBM I).IsFeasible := (lem_PEC_WBM I).2.2.1.1 hIfeas
    have hMopt : (wpecToWBM I).IsOptimal (extractGEdges F) :=
      wbmToBMatching_optimal (wpecToWBM I) hWBMfeas hM_big hFopt
    exact ⟨wpecRecoverFromBMatching I F, (lem_PEC_WBM I).2.2.2 _ hMopt⟩

end DecidableBMatching

/-- Asymptotic complexity composition for **Theorem `thm:EC`** (`main.tex:214-217`, `778-780`):
when every group is nonempty (`ω ≤ n`) and `n ≥ 2`, substituting the reduced dimensions
`N ≤ 3n + 1`, `E ≤ m + 3n` into an `O(N E + N^2 log N)` `b`-matching runtime (such as Gabow's
`f`-factor algorithm) plus `O(m + n)` reduction overhead yields `O(mn + n^2 log n)`. -/
theorem thm_EC_runtime_composition (n m ω : ℕ) (hn : 2 ≤ n) (hω : ω ≤ n) (logN logn : ℝ)
    (hlog : logN ≤ 3 * logn) (hlogn_ge : 1 ≤ logn) :
    let N : ℝ := 2 * n + ω + 1
    let E : ℝ := m + 3 * n
    N * E + N ^ 2 * logN + (m + n) ≤ 61 * ((m : ℝ) * n + (n : ℝ) ^ 2 * logn) := by
  intro N E
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hωR : (ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hN_le : N ≤ 4 * (n : ℝ) := by dsimp [N]; linarith
  have hN_nn : 0 ≤ N := by dsimp [N]; positivity
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have h1 : N * E ≤ 4 * (n : ℝ) * ((m : ℝ) + 3 * n) :=
    mul_le_mul_of_nonneg_right hN_le hE_nn
  have h2 : N ^ 2 * logN ≤ (4 * (n : ℝ)) ^ 2 * (3 * logn) := by
    have hsq : N ^ 2 ≤ (4 * (n : ℝ)) ^ 2 := by nlinarith
    have h3log : 0 ≤ 3 * logn := by linarith
    rcases le_total 0 logN with hln | hln
    · exact mul_le_mul hsq hlog hln (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) hln).trans (by positivity)
  nlinarith

end ContractedBMatching

end Papers.arxiv_2512_17844
