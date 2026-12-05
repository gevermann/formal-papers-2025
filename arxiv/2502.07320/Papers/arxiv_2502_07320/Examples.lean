/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tài Huy Hà, Takayuki Hibi, "Vertex
   connectivity of chordal graphs", arXiv:2502.07320, https://arxiv.org/abs/2502.07320, DOI:
   https://doi.org/10.1016/j.disc.2025.114777. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChordalMetric
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2502_07320.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Universal-Vertex Reduction, Extremal Non-Chordal Families, Cycles, and Six-Vertex Examples

This module establishes the examples, non-chordal comparison families, and universal-vertex
reduction from Hà–Hibi, "Vertex connectivity of chordal graphs" (`arXiv:2502.07320`):

1. **Universal-vertex reduction and one-vertex guard**: nonexistence of chordal$^*$ graphs on
   subsingletons (`not_exists_isChordalStar_of_subsingleton`,
   `not_exists_isChordalStar_fin_one`), the one-vertex universal-reduction counterexample
   (`universalVertex_fin_one_counterexample`), and
   `vertexConnectivity_eq_induce_compl_singleton_add_one`.
2. **Comparison families `extEvenGraph` ($G_{2m}$) and `extOddGraph` ($H_{2m+1}$)**: no universal
   vertices, non-chordality for $m \ge 2$, and vertex connectivity $2m - 2$ for $m \ge 1$.
3. **Cycle graphs `cycleGraph n` ($n \ge 4$)**: $\kappa(C_n) = 2$, $\tau_{\max}(C_n^c) = n - 2$,
   and $\kappa(C_n) + \tau_{\max}(C_n^c) = n$.
4. **Six-vertex chordal$^*$ examples**: $(6 - 1) - \lceil 2\sqrt{6} - 2 \rceil = 2$, and
   non-isomorphic chordal$^*$ witnesses `figOneLeft` and `SimpleGraph.threeSunGraph` of
   connectivity $2$.

## Main declarations

* `Papers.arxiv_2502_07320.not_exists_isChordalStar_of_subsingleton`,
  `Papers.arxiv_2502_07320.not_exists_isChordalStar_fin_one`,
  `Papers.arxiv_2502_07320.universalVertex_fin_one_counterexample`,
  `Papers.arxiv_2502_07320.vertexConnectivity_eq_induce_compl_singleton_add_one`
* `Papers.arxiv_2502_07320.extEvenGraph_hasNoUniversalVertex`,
  `Papers.arxiv_2502_07320.extEvenGraph_not_isChordal`,
  `Papers.arxiv_2502_07320.extEvenGraph_vertexConnectivity`,
  `Papers.arxiv_2502_07320.extOddGraph_hasNoUniversalVertex`,
  `Papers.arxiv_2502_07320.extOddGraph_not_isChordal`,
  `Papers.arxiv_2502_07320.extOddGraph_vertexConnectivity`
* `Papers.arxiv_2502_07320.cycleGraph_vertexConnectivity`,
  `Papers.arxiv_2502_07320.tauMax_compl_cycleGraph`,
  `Papers.arxiv_2502_07320.cycleGraph_vertexConnectivity_add_tauMax_compl`
* `Papers.arxiv_2502_07320.six_chordalStar_bound_eq_two`,
  `Papers.arxiv_2502_07320.figOneLeft_isChordalStar`,
  `Papers.arxiv_2502_07320.threeSunGraph_isChordalStar`,
  `Papers.arxiv_2502_07320.figOneLeft_vertexConnectivity`,
  `Papers.arxiv_2502_07320.threeSunGraph_vertexConnectivity`,
  `Papers.arxiv_2502_07320.isEmpty_figOneLeft_iso_threeSunGraph`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`):
* Introduction (`main.tex:258`, `main.tex:271`): universal-vertex reduction and comparison graphs
  `extEvenGraph` and `extOddGraph`.
* Section 1, Example 1.2 (`main.tex:306-308`): cycle graph calculations.
* Section 2, Example 2.1 and Figure 1 (`main.tex:335-380`): six-vertex chordal$^*$ witnesses.

## Formalization Notes

See `README.md#formalization-notes`: on a nonempty subsingleton vertex set (`n = 1`), the
unique vertex is vacuously universal, so no chordal$^*$ graph exists.
-/

public section

namespace Papers.arxiv_2502_07320

/-! ### 1. Universal-vertex connectivity reduction and one-vertex guard -/

section UniversalReduction

/-- No chordal$^*$ graph exists on a nonempty subsingleton vertex type, since the unique vertex is
vacuously universal. -/
theorem not_exists_isChordalStar_of_subsingleton {V : Type*} [Nonempty V] [Subsingleton V] :
    ¬ ∃ G : SimpleGraph V, IsChordalStar G := by
  rintro ⟨G, hG⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact hasNoUniversalVertex_iff.mp (isChordalStar_iff.mp hG).2 v
    SimpleGraph.IsUniversal.of_subsingleton

/-- No chordal$^*$ graph exists on `Fin 1`. -/
theorem not_exists_isChordalStar_fin_one : ¬ ∃ G : SimpleGraph (Fin 1), IsChordalStar G :=
  not_exists_isChordalStar_of_subsingleton

/-- On `Fin 1`, the unique vertex `0` is universal in `(⊤ : SimpleGraph (Fin 1))`, yet
`(⊤ : SimpleGraph (Fin 1)).vertexConnectivity = 0` whereas
`((⊤ : SimpleGraph (Fin 1)).induce ({0}ᶜ : Set (Fin 1))).vertexConnectivity + 1 = 1`. -/
theorem universalVertex_fin_one_counterexample :
    (⊤ : SimpleGraph (Fin 1)).IsUniversal 0 ∧
      (⊤ : SimpleGraph (Fin 1)).vertexConnectivity ≠
        ((⊤ : SimpleGraph (Fin 1)).induce ({0}ᶜ : Set (Fin 1))).vertexConnectivity + 1 := by
  have : IsEmpty ↥({(0 : Fin 1)}ᶜ : Set (Fin 1)) :=
    ⟨fun ⟨x, hx⟩ ↦ hx (Subsingleton.elim x 0)⟩
  rw [SimpleGraph.vertexConnectivity_of_subsingleton, SimpleGraph.vertexConnectivity_of_isEmpty,
    zero_add]
  exact ⟨SimpleGraph.IsUniversal.of_subsingleton, zero_ne_one⟩

private lemma preconnected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : G.Preconnected) : H.Preconnected := fun u v ↦ by
  obtain ⟨p⟩ := h (e.symm u) (e.symm v)
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩

private def induceComplSingletonIso {V : Type*} (G : SimpleGraph V) (x : V)
    (s : Set ↥({x}ᶜ : Set V)) {S : Set V} (hS : {x} ∪ Subtype.val '' s = S) :
    (G.induce ({x}ᶜ : Set V)).induce sᶜ ≃g G.induce Sᶜ where
  toFun z := ⟨z.1.1, by
    rw [← hS]; rintro (hxz | ⟨w, hw, hw_eq⟩)
    · exact z.1.2 hxz
    · exact z.2 (Subtype.ext hw_eq ▸ hw)⟩
  invFun y :=
    have hy : y.1 ∉ {x} ∪ Subtype.val '' s := hS ▸ y.2
    ⟨⟨y.1, fun hyx ↦ hy (Or.inl hyx)⟩, fun hys ↦ hy (Or.inr ⟨_, hys, rfl⟩)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Upper bound on vertex connectivity from a vertex cut `S` isolating `u` from `v`. -/
lemma vertexConnectivity_le_encard_of_isolated_outside {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} {u v : V} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    (hisol : ∀ w : V, G.Adj u w → w ∈ S) :
    G.vertexConnectivity ≤ S.encard := by
  have : Nonempty V := ⟨u⟩
  have hnot_pre : ¬ (G.induce Sᶜ).Preconnected := fun hpre ↦ by
    obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨v, hv⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ z _ hadj _ => exact z.2 (hisol z.1 hadj)
  obtain ⟨m₀, hm₀⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Set.Finite.encard_lt_top (Set.toFinite S)).ne
  rw [← hm₀, ← hk]
  by_contra hlt
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity := by
    rw [← hm₀]; norm_cast at hlt ⊢; omega
  have hconn := (G.isVertexConnected_iff_le_vertexConnectivity (k + 1)).mpr hle
  have hS_lt : S.encard < ((k + 1 : ℕ) : ℕ∞) := by rw [← hk]; norm_cast; omega
  exact hnot_pre ((SimpleGraph.isVertexConnected_iff.mp hconn).2 hS_lt)

private lemma enatCard_eq_compl_singleton_add_one {V : Type*} [Finite V] (x : V) :
    ENat.card V = ENat.card ↥({x}ᶜ : Set V) + 1 := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite ↥({x}ᶜ : Set V)
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card]
  have hcard : Fintype.card ↥({x}ᶜ : Set V) + 1 = Fintype.card V := by
    rw [Fintype.card_of_subtype (Finset.univ.erase x) (fun y ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  exact_mod_cast hcard.symm

private lemma isVertexConnected_succ_iff_induce_compl_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} {x : V} (hx : G.IsUniversal x) (k : ℕ) :
    G.IsVertexConnected (k + 1 : ℕ) ↔
      (G.induce ({x}ᶜ : Set V)).IsVertexConnected (k : ℕ) := by
  rw [SimpleGraph.isVertexConnected_iff, SimpleGraph.isVertexConnected_iff]
  have hcard_eq := enatCard_eq_compl_singleton_add_one x
  constructor
  · rintro ⟨hcard, hconn⟩
    refine ⟨?_, fun {s} hs ↦ ?_⟩
    · rw [hcard_eq] at hcard; push_cast at hcard
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hcard
    · let S : Set V := {x} ∪ Subtype.val '' s
      have hS_lt : S.encard < ((k + 1 : ℕ) : ℕ∞) := by
        have hle : S.encard ≤ (1 : ℕ∞) + s.encard :=
          (Set.encard_union_le {x} (Subtype.val '' s)).trans
            (by rw [Set.encard_singleton]; gcongr; exact Set.encard_image_le Subtype.val s)
        rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℕ∞) 1]
        exact hle.trans_lt ((ENat.add_lt_add_iff_left ENat.one_ne_top).mpr hs)
      exact preconnected_of_iso (induceComplSingletonIso G x s rfl).symm (hconn hS_lt)
  · rintro ⟨hcard, hconn⟩
    refine ⟨?_, fun {S} hS ↦ ?_⟩
    · rw [hcard_eq]; push_cast
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).mpr hcard
    · by_cases hxS : x ∈ S
      · let s : Set ↥({x}ᶜ : Set V) := Subtype.val ⁻¹' S
        have hS_eq : {x} ∪ Subtype.val '' s = S := by
          ext y
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_preimage, s]
          refine ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hxS) (fun ⟨_, hz, hzy⟩ ↦ hzy ▸ hz), fun hy ↦ ?_⟩
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨⟨y, hyx⟩, hy, rfl⟩
        have hx_notMem : x ∉ Subtype.val '' s := fun ⟨⟨_, hy⟩, _, h⟩ ↦ hy h
        have hs_encard : s.encard + 1 = S.encard := by
          rw [← hS_eq, Set.singleton_union, Set.encard_insert_of_notMem hx_notMem,
            Subtype.val_injective.encard_image]
        have hs_lt : s.encard < (k : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_one, ← hs_encard] at hS
          exact (ENat.add_lt_add_iff_right ENat.one_ne_top).mp hS
        exact preconnected_of_iso (induceComplSingletonIso G x s hS_eq) (hconn hs_lt)
      · let x₀ : ↥Sᶜ := ⟨x, hxS⟩
        have hr : ∀ u : ↥Sᶜ, (G.induce Sᶜ).Reachable x₀ u := fun u ↦ by
          by_cases hux : u = x₀
          · exact hux ▸ .rfl
          · exact SimpleGraph.Adj.reachable (hx fun h ↦ hux (Subtype.ext h.symm))
        exact fun u v ↦ (hr u).symm.trans (hr v)

/-- If `x` is a universal vertex of a finite graph `G` on at least `2` vertices, then
`G.vertexConnectivity = (G.induce ({x}ᶜ)).vertexConnectivity + 1`. -/
theorem vertexConnectivity_eq_induce_compl_singleton_add_one {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {x : V} (hx : G.IsUniversal x) :
    G.vertexConnectivity = (G.induce ({x}ᶜ : Set V)).vertexConnectivity + 1 := by
  obtain ⟨y, hyx⟩ := exists_ne x
  let G' : SimpleGraph ↥({x}ᶜ : Set V) := G.induce ({x}ᶜ : Set V)
  have : Nonempty ↥({x}ᶜ : Set V) := ⟨⟨y, hyx⟩⟩
  obtain ⟨k₀, hk₀⟩ := ENat.ne_top_iff_exists.mp G'.vertexConnectivity_ne_top
  obtain ⟨m₀, hm₀⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  refine le_antisymm ?_ ?_
  · rcases m₀ with _ | k
    · rw [← hm₀]; simp
    · have hm_conn := (G.isVertexConnected_iff_le_vertexConnectivity (k + 1)).mpr (by rw [← hm₀])
      have hk_conn := (isVertexConnected_succ_iff_induce_compl_singleton hx k).mp hm_conn
      have hle := (G'.isVertexConnected_iff_le_vertexConnectivity k).mp hk_conn
      rw [← hm₀, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left hle 1
  · have hk₀_conn := (G'.isVertexConnected_iff_le_vertexConnectivity k₀).mpr (by rw [← hk₀])
    have hk₀_succ := (isVertexConnected_succ_iff_induce_compl_singleton hx k₀).mpr hk₀_conn
    have hle := (G.isVertexConnected_iff_le_vertexConnectivity (k₀ + 1)).mp hk₀_succ
    simpa [hk₀, Nat.cast_add, Nat.cast_one] using hle

end UniversalReduction

/-! ### 2. Extremal non-chordal comparison families `extEvenGraph` and `extOddGraph` -/

section ExtremalNonChordal

private lemma encard_add_encard_compl_fin {N : ℕ} (S : Set (Fin N)) :
    S.encard + (Sᶜ : Set (Fin N)).encard = (N : ℕ∞) := by
  rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

private lemma three_le_encard_compl_of_lt {N : ℕ} {S : Set (Fin N)}
    (hS : S.encard < ((N - 2 : ℕ) : ℕ∞)) (hN : 2 ≤ N) :
    (3 : ℕ∞) ≤ (Sᶜ : Set (Fin N)).encard := by
  have huniv := encard_add_encard_compl_fin S
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Set.Finite.encard_lt_top (Set.toFinite S)).ne
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp (Set.Finite.encard_lt_top (Set.toFinite Sᶜ)).ne
  rw [← hk] at hS huniv; rw [← hl] at huniv ⊢
  norm_cast at hS huniv ⊢; omega

/-- For `1 ≤ m`, `extEvenGraph m` has no universal vertex because every vertex `u` is non-adjacent
to its matched mate in `{2 * (u / 2), 2 * (u / 2) + 1}`. -/
theorem extEvenGraph_hasNoUniversalVertex {m : ℕ} (hm : 1 ≤ m) :
    HasNoUniversalVertex (extEvenGraph m) := by
  rw [hasNoUniversalVertex_iff]
  intro u hu
  let k : ℕ := 2 * (u.val / 2) + (1 - u.val % 2)
  have hk_lt : k < 2 * m := by have _h0m := hm; dsimp [k]; omega
  have hne : (⟨k, hk_lt⟩ : Fin (2 * m)) ≠ u := fun h ↦ by
    have hval : k = u.val := congrArg Fin.val h
    dsimp [k] at hval; omega
  have hadj : u.val / 2 ≠ k / 2 := extEvenGraph_adj.mp (hu hne.symm)
  dsimp [k] at hadj; omega

/-- For `2 ≤ m`, `extEvenGraph m` contains an induced $4$-cycle on `{0, 2, 1, 3}` and is therefore
not chordal. -/
theorem extEvenGraph_not_isChordal {m : ℕ} (hm : 2 ≤ m) :
    ¬ (extEvenGraph m).IsChordal := by
  intro hch
  let v : Fin 4 → Fin (2 * m) := fun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨3, by omega⟩
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    have hval := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only [v] at hval; omega)
  let f : SimpleGraph.cycleGraph 4 ↪g extEvenGraph m :=
    { toFun := v
      inj' := hv_inj
      map_rel_iff' := fun {i j} ↦ by
        change (extEvenGraph m).Adj (v i) (v j) ↔ (SimpleGraph.cycleGraph 4).Adj i j
        rw [extEvenGraph_adj, SimpleGraph.cycleGraph_adj']
        fin_cases i <;> fin_cases j <;> dsimp only [v] <;> decide }
  exact (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 le_rfl).false f

private lemma extEvenGraph_isVertexConnected {m : ℕ} (hm : 2 ≤ m) :
    (extEvenGraph m).IsVertexConnected (2 * m - 2 : ℕ) := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast; omega,
    fun {S} hS u v ↦ ?_⟩
  have hSc_card := three_le_encard_compl_of_lt hS (by omega)
  by_cases huv : u = v
  · exact huv ▸ .rfl
  · by_cases hdiv : u.1.val / 2 ≠ v.1.val / 2
    · exact SimpleGraph.Adj.reachable (G := (extEvenGraph m).induce Sᶜ)
        (extEvenGraph_adj.mpr hdiv)
    · push Not at hdiv
      have hnot_sub : ¬ (Sᶜ : Set (Fin (2 * m))) ⊆ {u.1, v.1} := fun hsub ↦ by
        have hle := (Set.encard_le_encard hsub).trans (Set.encard_insert_le {v.1} u.1)
        rw [Set.encard_singleton] at hle
        have h32 : (3 : ℕ∞) ≤ 2 := hSc_card.trans (hle.trans (by norm_num))
        norm_num at h32
      obtain ⟨w, hwSc, hw_pair⟩ := Set.not_subset.mp hnot_sub
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_pair
      have hwu : u.1.val / 2 ≠ w.val / 2 := by
        have := Fin.val_ne_of_ne hw_pair.1; have := Fin.val_ne_of_ne hw_pair.2
        have := Fin.val_ne_of_ne (fun h ↦ huv (Subtype.ext h))
        omega
      have hwv : w.val / 2 ≠ v.1.val / 2 := hdiv ▸ hwu.symm
      exact (SimpleGraph.Adj.reachable (G := (extEvenGraph m).induce Sᶜ) (v := ⟨w, hwSc⟩)
        (extEvenGraph_adj.mpr hwu)).trans
        (SimpleGraph.Adj.reachable (G := (extEvenGraph m).induce Sᶜ) (extEvenGraph_adj.mpr hwv))

/-- For `1 ≤ m`, the vertex connectivity of `extEvenGraph m` is `2 * m - 2`. -/
theorem extEvenGraph_vertexConnectivity {m : ℕ} (hm : 1 ≤ m) :
    (extEvenGraph m).vertexConnectivity = ((2 * m - 2 : ℕ) : ℕ∞) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.mul_one, Nat.sub_self, Nat.cast_zero]
    exact le_zero_iff.mp ((vertexConnectivity_le_encard_of_isolated_outside (G := extEvenGraph 1)
      (S := ∅) (u := 0) (v := 1) (Set.notMem_empty _) (Set.notMem_empty _) (by decide)
      (fun w hadj ↦ by rw [extEvenGraph_adj] at hadj; fin_cases w <;> simp_all)).trans_eq
      Set.encard_empty)
  · have hm2' : 2 ≤ m := Nat.succ_le_of_lt hm2
    refine le_antisymm ?_
      (((extEvenGraph m).isVertexConnected_iff_le_vertexConnectivity (2 * m - 2)).mp
        (extEvenGraph_isVertexConnected hm2'))
    let S : Set (Fin (2 * m)) := {u | 2 ≤ u.val}
    have hle := vertexConnectivity_le_encard_of_isolated_outside (G := extEvenGraph m) (S := S)
      (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (by simp [S]) (by simp [S])
      (by simp [Fin.ext_iff]) (fun w hadj ↦ by
        have h0 : 0 / 2 ≠ w.val / 2 := extEvenGraph_adj.mp hadj
        change 2 ≤ w.val; omega)
    have hSc : Sᶜ = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin (2 * m))) := by
      ext u; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff]; omega
    have huniv := encard_add_encard_compl_fin S
    have hSc_card : (Sᶜ : Set (Fin (2 * m))).encard = 2 := by
      rw [hSc]; exact Set.encard_pair (by simp [Fin.ext_iff])
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Set.Finite.encard_lt_top (Set.toFinite S)).ne
    rw [← hk, hSc_card] at huniv
    exact hle.trans_eq (by rw [← hk]; norm_cast at huniv ⊢; omega)

/-- For `1 ≤ m`, `extOddGraph m` has no universal vertex. -/
theorem extOddGraph_hasNoUniversalVertex {m : ℕ} (hm : 1 ≤ m) :
    HasNoUniversalVertex (extOddGraph m) := by
  rw [hasNoUniversalVertex_iff]
  intro u hu
  by_cases hlt : u.val < 2 * m
  · let k : ℕ := 2 * (u.val / 2) + (1 - u.val % 2)
    have hk_lt : k < 2 * m + 1 := by dsimp [k]; omega
    have hne : (⟨k, hk_lt⟩ : Fin (2 * m + 1)) ≠ u :=
      Fin.ne_of_val_ne (by dsimp [k]; omega)
    have hadj := extOddGraph_adj.mp (hu hne.symm)
    change (u.val < 2 * m ∧ k < 2 * m ∧ u.val / 2 ≠ k / 2) ∨
      (u.val = 2 * m ∧ 0 < k ∧ k < 2 * m) ∨
      (k = 2 * m ∧ 0 < u.val ∧ u.val < 2 * m) at hadj
    dsimp [k] at hadj; rcases hadj with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · have hne0 : u ≠ (⟨0, by omega⟩ : Fin (2 * m + 1)) :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have hadj := extOddGraph_adj.mp (hu hne0)
    change (u.val < 2 * m ∧ 0 < 2 * m ∧ u.val / 2 ≠ 0 / 2) ∨
      (u.val = 2 * m ∧ 0 < 0 ∧ 0 < 2 * m) ∨
      (0 = 2 * m ∧ 0 < u.val ∧ u.val < 2 * m) at hadj
    rcases hadj with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private def extEvenToOddEmbedding (m : ℕ) : extEvenGraph m ↪g extOddGraph m where
  toFun u := ⟨u.val, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)
  map_rel_iff' {u v} := by
    change (extOddGraph m).Adj ⟨u.val, _⟩ ⟨v.val, _⟩ ↔ (extEvenGraph m).Adj u v
    rw [extOddGraph_adj, extEvenGraph_adj]
    change (u.val < 2 * m ∧ v.val < 2 * m ∧ u.val / 2 ≠ v.val / 2) ∨
      (u.val = 2 * m ∧ 0 < v.val ∧ v.val < 2 * m) ∨
      (v.val = 2 * m ∧ 0 < u.val ∧ u.val < 2 * m) ↔ u.val / 2 ≠ v.val / 2
    exact ⟨fun h ↦ by
        have := u.isLt; have := v.isLt
        rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega,
      fun h ↦ Or.inl ⟨u.isLt, v.isLt, h⟩⟩

/-- For `2 ≤ m`, `extOddGraph m` contains `extEvenGraph m` as an induced subgraph and is therefore
not chordal. -/
theorem extOddGraph_not_isChordal {m : ℕ} (hm : 2 ≤ m) :
    ¬ (extOddGraph m).IsChordal :=
  fun hch ↦ extEvenGraph_not_isChordal hm ((extEvenToOddEmbedding m).isChordal hch)

private lemma extOddGraph_isVertexConnected {m : ℕ} (hm : 2 ≤ m) :
    (extOddGraph m).IsVertexConnected (2 * m - 2 : ℕ) := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast; omega,
    fun {S} hS ↦ ?_⟩
  let g := extEvenToOddEmbedding m
  let S₀ : Set (Fin (2 * m)) := g ⁻¹' S
  have hS₀_lt : S₀.encard < ((2 * m - 2 : ℕ) : ℕ∞) :=
    (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage g S) g.injective.injOn).trans_lt hS
  have heven_pre : ((extEvenGraph m).induce S₀ᶜ).Preconnected :=
    (SimpleGraph.isVertexConnected_iff.mp (extEvenGraph_isVertexConnected hm)).2 hS₀_lt
  have hS₀c_card := three_le_encard_compl_of_lt hS₀_lt (by omega)
  have hnot_sub : ¬ (S₀ᶜ : Set (Fin (2 * m))) ⊆ {⟨0, by omega⟩} := fun hsub ↦ by
    have hle := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton _)
    have h31 : (3 : ℕ∞) ≤ 1 := hS₀c_card.trans hle
    norm_num at h31
  obtain ⟨u₀, hu₀S₀, hu₀_ne⟩ := Set.not_subset.mp hnot_sub
  have hu₀_pos : 0 < u₀.val := by
    have hne0 : u₀.val ≠ 0 := fun h ↦ hu₀_ne (Set.mem_singleton_iff.mpr (Fin.ext h))
    omega
  let base : ↥Sᶜ := ⟨g u₀, hu₀S₀⟩
  let liftHom : (extEvenGraph m).induce S₀ᶜ →g (extOddGraph m).induce Sᶜ :=
    { toFun := fun x ↦ ⟨g x.1, x.2⟩, map_rel' := fun hadj ↦ g.map_adj_iff.mpr hadj }
  have hr : ∀ x : ↥Sᶜ, ((extOddGraph m).induce Sᶜ).Reachable base x := fun x ↦ by
    by_cases hx : x.1.val < 2 * m
    · obtain ⟨p⟩ := heven_pre ⟨u₀, hu₀S₀⟩ ⟨⟨x.1.val, hx⟩, x.2⟩
      exact ⟨(p.map liftHom).copy rfl (Subtype.ext (Fin.ext rfl))⟩
    · have hx_eq : x.1.val = 2 * m := by have := x.1.isLt; omega
      exact SimpleGraph.Adj.reachable (G := (extOddGraph m).induce Sᶜ)
        (extOddGraph_adj.mpr (Or.inr (Or.inr ⟨hx_eq, hu₀_pos, u₀.isLt⟩)))
  exact fun a b ↦ (hr a).symm.trans (hr b)

/-- For `1 ≤ m`, the vertex connectivity of `extOddGraph m` is `2 * m - 2`. -/
theorem extOddGraph_vertexConnectivity {m : ℕ} (hm : 1 ≤ m) :
    (extOddGraph m).vertexConnectivity = ((2 * m - 2 : ℕ) : ℕ∞) := by
  have : Nonempty (Fin (2 * m + 1)) := ⟨⟨0, by omega⟩⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.mul_one, Nat.sub_self, Nat.cast_zero]
    exact le_zero_iff.mp ((vertexConnectivity_le_encard_of_isolated_outside (G := extOddGraph 1)
      (S := ∅) (u := 0) (v := 1) (Set.notMem_empty _) (Set.notMem_empty _) (by decide)
      (fun w hadj ↦ by revert hadj; fin_cases w <;> decide)).trans_eq Set.encard_empty)
  · have hm2' : 2 ≤ m := Nat.succ_le_of_lt hm2
    refine le_antisymm ?_
      (((extOddGraph m).isVertexConnected_iff_le_vertexConnectivity (2 * m - 2)).mp
        (extOddGraph_isVertexConnected hm2'))
    let S : Set (Fin (2 * m + 1)) := {v | 2 ≤ v.val ∧ v.val < 2 * m}
    have hle := vertexConnectivity_le_encard_of_isolated_outside (G := extOddGraph m) (S := S)
      (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (by simp [S]) (by simp [S]) (by simp [Fin.ext_iff])
      (fun w hadj ↦ by
        have hadj' : (0 < 2 * m ∧ w.val < 2 * m ∧ 0 / 2 ≠ w.val / 2) ∨
            (0 = 2 * m ∧ 0 < w.val ∧ w.val < 2 * m) ∨
            (w.val = 2 * m ∧ 0 < 0 ∧ 0 < 2 * m) := extOddGraph_adj.mp hadj
        change 2 ≤ w.val ∧ w.val < 2 * m
        rcases hadj' with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
    have hSc : Sᶜ = ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * m, by omega⟩} :
        Set (Fin (2 * m + 1))) := by
      ext u; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff]; omega
    have huniv := encard_add_encard_compl_fin S
    have hnot0 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ∉
        ({⟨1, by omega⟩, ⟨2 * m, by omega⟩} : Set (Fin (2 * m + 1))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega
    have hne12 : (⟨1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have hSc_card : (Sᶜ : Set (Fin (2 * m + 1))).encard = 3 := by
      rw [hSc, Set.encard_insert_of_notMem hnot0, Set.encard_pair hne12]; norm_num
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Set.Finite.encard_lt_top (Set.toFinite S)).ne
    rw [← hk, hSc_card] at huniv
    exact hle.trans_eq (by rw [← hk]; norm_cast at huniv ⊢; omega)

end ExtremalNonChordal

/-! ### 3. Cycle graphs `cycleGraph n` (`n ≥ 4`) -/

section CycleExample

private lemma fin_one_ne_zero {n : ℕ} (hn : 4 ≤ n) [NeZero n] : (1 : Fin n) ≠ 0 := fun h ↦ by
  have hval := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma cycleGraph_adj_val {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (h : (SimpleGraph.cycleGraph n).Adj u v) :
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hu := u.isLt; have hv := v.isLt
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with huv | hvu
  · have hval : v.val = (u.val + 1) % n := by
      have := congrArg Fin.val huv
      rwa [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at this
    by_cases hlt : u.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : u.val + 1 = n := by omega
      rw [heq, Nat.mod_self] at hval; omega
  · have hval : u.val = (v.val + 1) % n := by
      have := congrArg Fin.val hvu
      rwa [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at this
    by_cases hlt : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : v.val + 1 = n := by omega
      rw [heq, Nat.mod_self] at hval; omega

private lemma cycleGraph_induce_compl_singleton_preconnected {n : ℕ} (hn : 4 ≤ n)
    (x : Fin n) : ((SimpleGraph.cycleGraph n).induce ({x}ᶜ : Set (Fin n))).Preconnected := by
  have : NeZero n := ⟨by omega⟩
  have hx1 : x + 1 ≠ x := fun h ↦ fin_one_ne_zero hn (add_left_cancel (h.trans (add_zero x).symm))
  have hstep_ne : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n), x + ⟨d, hdn⟩ ≠ x :=
    fun d hd1 hdn h ↦ by
      have hd0 : (⟨d, hdn⟩ : Fin n) = 0 := add_left_cancel (h.trans (add_zero x).symm)
      have hval : d = 0 := by simpa using congrArg Fin.val hd0
      omega
  have hreach_nat : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n),
      ((SimpleGraph.cycleGraph n).induce ({x}ᶜ : Set (Fin n))).Reachable
        ⟨x + 1, hx1⟩ ⟨x + ⟨d, hdn⟩, hstep_ne d hd1 hdn⟩ := by
    intro d
    induction d with
    | zero => intro hd1; omega
    | succ k ih =>
        intro _ hkn
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · have h1eq : (⟨1, hkn⟩ : Fin n) = 1 := by
            ext; rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          exact (Subtype.ext (congrArg (x + ·) h1eq) :
            (⟨x + ⟨1, hkn⟩, hstep_ne 1 le_rfl hkn⟩ : ↥({x}ᶜ : Set (Fin n))) =
              ⟨x + 1, hx1⟩) ▸ .rfl
        · have hk1 : 1 ≤ k := Nat.succ_le_of_lt hkpos
          have hkn' : k < n := by omega
          have hsucc_eq : (⟨k + 1, hkn⟩ : Fin n) = ⟨k, hkn'⟩ + 1 := by
            ext; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; exact (Nat.mod_eq_of_lt hkn).symm
          have hadj : ((SimpleGraph.cycleGraph n).induce ({x}ᶜ : Set (Fin n))).Adj
              ⟨x + ⟨k, hkn'⟩, hstep_ne k hk1 hkn'⟩
              ⟨x + ⟨k + 1, hkn⟩, hstep_ne (k + 1) (by omega) hkn⟩ := by
            change (SimpleGraph.cycleGraph n).Adj (x + ⟨k, hkn'⟩) (x + ⟨k + 1, hkn⟩)
            rw [hsucc_eq, ← add_assoc]
            exact TauCeti.cycleGraph_adj_add_one (by omega) (x + ⟨k, hkn'⟩)
          exact (ih hk1 hkn').trans hadj.reachable
  have hr : ∀ u : ↥({x}ᶜ : Set (Fin n)),
      ((SimpleGraph.cycleGraph n).induce ({x}ᶜ : Set (Fin n))).Reachable
        ⟨x + 1, hx1⟩ u := fun u ↦ by
    let δ : Fin n := u.1 - x
    have hδ1 : 1 ≤ δ.val := by have : δ.val ≠ 0 := fun h ↦ sub_ne_zero.mpr u.2 (Fin.ext h); omega
    have hu_eq : (⟨x + ⟨δ.val, δ.isLt⟩, hstep_ne δ.val hδ1 δ.isLt⟩ :
        ↥({x}ᶜ : Set (Fin n))) = u := Subtype.ext (add_sub_cancel x u.1)
    exact hu_eq ▸ hreach_nat δ.val hδ1 δ.isLt
  exact fun u v ↦ (hr u).symm.trans (hr v)

private lemma cycleGraph_isVertexConnected_two {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).IsVertexConnected (2 : ℕ) := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast; omega,
    fun {s} hs u v ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
  have hexists_avoid : ∃ x : Fin n, s ⊆ {x} ∧ u.1 ≠ x ∧ v.1 ≠ x := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · by_cases h0 : u.1.val ≠ 0 ∧ v.1.val ≠ 0
      · exact ⟨⟨0, by omega⟩, Set.empty_subset _, Fin.ne_of_val_ne h0.1, Fin.ne_of_val_ne h0.2⟩
      · by_cases h1 : u.1.val ≠ 1 ∧ v.1.val ≠ 1
        · exact ⟨⟨1, by omega⟩, Set.empty_subset _, Fin.ne_of_val_ne h1.1, Fin.ne_of_val_ne h1.2⟩
        · refine ⟨⟨2, by omega⟩, Set.empty_subset _, ?_, ?_⟩ <;>
            exact Fin.ne_of_val_ne (by dsimp; omega)
    · exact ⟨x, fun _ hy ↦ hsub hy hx, fun h ↦ u.2 (h ▸ hx), fun h ↦ v.2 (h ▸ hx)⟩
  obtain ⟨x, hsx, hux, hvx⟩ := hexists_avoid
  obtain ⟨p⟩ := cycleGraph_induce_compl_singleton_preconnected hn x ⟨u.1, hux⟩ ⟨v.1, hvx⟩
  let incl : (SimpleGraph.cycleGraph n).induce ({x}ᶜ : Set (Fin n)) →g
      (SimpleGraph.cycleGraph n).induce sᶜ :=
    { toFun := fun z ↦ ⟨z.1, fun hzs ↦ z.2 (hsx hzs)⟩, map_rel' := fun h ↦ h }
  exact ⟨p.map incl⟩

/-- For `4 ≤ n`, the cycle graph `SimpleGraph.cycleGraph n` has vertex connectivity `2`. -/
theorem cycleGraph_vertexConnectivity {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).vertexConnectivity = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_
    (((SimpleGraph.cycleGraph n).isVertexConnected_iff_le_vertexConnectivity 2).mp
      (cycleGraph_isVertexConnected_two hn))
  let S : Set (Fin n) := {⟨1, by omega⟩, ⟨n - 1, by omega⟩}
  have hle := vertexConnectivity_le_encard_of_isolated_outside (G := SimpleGraph.cycleGraph n)
    (S := S) (u := ⟨0, by omega⟩) (v := ⟨2, by omega⟩)
    (by simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega)
    (by simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff])
    (fun w hadj ↦ by
      have hw := cycleGraph_adj_val hn hadj
      have hw_lt := w.isLt
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at hw ⊢
      rcases hw with hw | hw | ⟨_, hw⟩ | ⟨hw, _⟩ <;> omega)
  have hne1n : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  exact hle.trans (by rw [Set.encard_pair hne1n])

private lemma cycleGraph_not_triangle {n : ℕ} (hn : 4 ≤ n) {a b c : Fin n}
    (hab : (SimpleGraph.cycleGraph n).Adj a b)
    (hbc : (SimpleGraph.cycleGraph n).Adj b c)
    (hac : (SimpleGraph.cycleGraph n).Adj a c) : False := by
  have h1 := cycleGraph_adj_val hn hab
  have h2 := cycleGraph_adj_val hn hbc
  have h3 := cycleGraph_adj_val hn hac
  omega

/-- For `4 ≤ n`, every minimal vertex cover of `(SimpleGraph.cycleGraph n)ᶜ` is the complement of
an edge of `SimpleGraph.cycleGraph n`, so `tauMax (SimpleGraph.cycleGraph n)ᶜ = n - 2`. -/
theorem tauMax_compl_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    tauMax (SimpleGraph.cycleGraph n)ᶜ = n - 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C, hC, hCcard⟩ :=
    exists_isMinimalVertexCover_card_eq_tauMax (SimpleGraph.cycleGraph n)ᶜ
  rw [← hCcard]
  obtain ⟨hvc, hmin⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hC
  let K : Finset (Fin n) := Finset.univ \ C
  have hK_clique : (SimpleGraph.cycleGraph n).IsClique (K : Set (Fin n)) := by
    intro a ha b hb hab
    have haC : a ∉ (C : Set (Fin n)) := by
      simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2
    have hbC : b ∉ (C : Set (Fin n)) := by
      simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).2
    by_contra hnadj
    have hadj_c : (SimpleGraph.cycleGraph n)ᶜ.Adj a b := by
      rw [SimpleGraph.compl_adj]; exact ⟨hab, hnadj⟩
    exact (hvc hadj_c).elim haC hbC
  have hK_le : K.card ≤ 2 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
    exact cycleGraph_not_triangle hn
      (hK_clique ha hb hab) (hK_clique hb hc hbc) (hK_clique ha hc hac)
  have hK_ge : 2 ≤ K.card := by
    by_contra hlt
    have hex : ∃ x : Fin n, ∀ z ∈ K, z = x := by
      have hcard_le1 : K.card ≤ 1 := by omega
      rcases eq_or_lt_of_le hcard_le1 with h1 | h0
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        exact ⟨x, fun z hz ↦ Finset.mem_singleton.mp (hx ▸ hz)⟩
      · have hempty : K = ∅ := Finset.card_eq_zero.mp (by omega)
        exact ⟨0, fun z hz ↦ by simp [hempty] at hz⟩
    obtain ⟨x, hx⟩ := hex
    have hvx : x + 1 ≠ x :=
      fun h ↦ fin_one_ne_zero hn (add_left_cancel (h.trans (add_zero x).symm))
    have hvC : x + 1 ∈ (C : Set (Fin n)) := by
      by_contra hnot
      exact hvx (hx (x + 1) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_coe.not.mp hnot⟩))
    obtain ⟨u, huC, hadj⟩ := hmin (x + 1) hvC
    have hux : u = x :=
      hx u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_coe.not.mp huC⟩)
    subst hux
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (TauCeti.cycleGraph_adj_add_one (by omega) u).symm
  have hsum : K.card + C.card = n := by
    simpa [K, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  have hK_eq : K.card = 2 := by omega
  omega

/-- For `4 ≤ n`, `(SimpleGraph.cycleGraph n).vertexConnectivity + tauMax (cycleGraph n)ᶜ = n`,
exceeding `n - 1`. -/
theorem cycleGraph_vertexConnectivity_add_tauMax_compl {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).vertexConnectivity +
      (tauMax (SimpleGraph.cycleGraph n)ᶜ : ℕ∞) = (n : ℕ∞) := by
  rw [cycleGraph_vertexConnectivity hn, tauMax_compl_cycleGraph hn]
  norm_cast; omega

end CycleExample

/-! ### 4. Six-vertex chordal* examples (`figOneLeft` and `SimpleGraph.threeSunGraph`) -/

section SixVertexExamples

/-- At `n = 6`, the chordal$^*$ vertex-connectivity upper bound `(6 - 1) - ⌈2√6 - 2⌉₊` equals
`2`. -/
theorem six_chordalStar_bound_eq_two :
    (6 - 1) - ⌈2 * Real.sqrt (6 : ℝ) - 2⌉₊ = 2 := by
  have hceil : ⌈2 * Real.sqrt (6 : ℝ) - 2⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide)]
    push_cast
    constructor
    · have h2 : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · have h25 : Real.sqrt 6 ≤ (5 : ℝ) / 2 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
  rw [hceil]

/-- The six-vertex graph `figOneLeft` is chordal$^*$. -/
theorem figOneLeft_isChordalStar : IsChordalStar figOneLeft := by
  rw [isChordalStar_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
    let σ : Fin (Fintype.card (Fin 6)) ≃ Fin 6 :=
      (finCongr (Fintype.card_fin 6)).trans (Equiv.addRight 4)
    refine ⟨σ, SimpleGraph.isPerfectElimination_iff.mpr ?_⟩
    intro i j k hij hik hjk hadj1 hadj2
    revert hij hik hjk hadj1 hadj2
    change ∀ (_ : i < j) (_ : i < k) (_ : j ≠ k),
      figOneLeft.Adj (σ i) (σ j) → figOneLeft.Adj (σ i) (σ k) → figOneLeft.Adj (σ j) (σ k)
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · simp only [hasNoUniversalVertex_iff, SimpleGraph.IsUniversal]
    decide

/-- The six-vertex 3-sun graph `SimpleGraph.threeSunGraph` is chordal$^*$. -/
theorem threeSunGraph_isChordalStar : IsChordalStar SimpleGraph.threeSunGraph := by
  rw [isChordalStar_iff]
  refine ⟨SimpleGraph.isChordal_threeSunGraph, ?_⟩
  simp only [hasNoUniversalVertex_iff, SimpleGraph.IsUniversal]
  decide

private lemma isVertexConnected_two_of_hamiltonian_six {G : SimpleGraph (Fin 6)}
    (e : Fin 6 ≃ Fin 6) (hcycle : ∀ i : Fin 6, G.Adj (e i) (e (i + 1))) :
    G.IsVertexConnected (2 : ℕ) := by
  have hc6 : (SimpleGraph.cycleGraph 6).IsVertexConnected (2 : ℕ) :=
    cycleGraph_isVertexConnected_two (by decide)
  let hom : SimpleGraph.cycleGraph 6 →g G :=
    { toFun := e
      map_rel' := fun {a b} hab ↦ by
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
        · exact hcycle a
        · exact (hcycle b).symm }
  refine SimpleGraph.isVertexConnected_def.mpr
    ⟨(SimpleGraph.isVertexConnected_def.mp hc6).1, fun u v ↦ ?_⟩
  simpa [hom] using (hc6.isVertexReachable (e.symm u) (e.symm v)).map hom e.injective

/-- The six-vertex chordal$^*$ graph `figOneLeft` has vertex connectivity `2`. -/
theorem figOneLeft_vertexConnectivity : figOneLeft.vertexConnectivity = 2 := by
  refine le_antisymm ?_ ?_
  · exact (vertexConnectivity_le_encard_of_isolated_outside (G := figOneLeft)
      (S := ({0, 2} : Set (Fin 6))) (u := 4) (v := 1) (by decide) (by decide) (by decide)
      (fun w hadj ↦ by revert hadj; fin_cases w <;> decide)).trans_eq (Set.encard_pair (by decide))
  · let e : Fin 6 ≃ Fin 6 :=
      { toFun := ![0, 4, 2, 1, 5, 3]
        invFun := ![0, 3, 2, 5, 1, 4]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    exact (figOneLeft.isVertexConnected_iff_le_vertexConnectivity 2).mp
      (isVertexConnected_two_of_hamiltonian_six e (fun i ↦ by fin_cases i <;> decide))

/-- The six-vertex chordal$^*$ 3-sun graph `SimpleGraph.threeSunGraph` has vertex connectivity
`2`. -/
theorem threeSunGraph_vertexConnectivity : SimpleGraph.threeSunGraph.vertexConnectivity = 2 := by
  refine le_antisymm ?_ ?_
  · exact (vertexConnectivity_le_encard_of_isolated_outside (G := SimpleGraph.threeSunGraph)
      (S := ({0, 1} : Set (Fin 6))) (u := 3) (v := 2) (by decide) (by decide) (by decide)
      (fun w hadj ↦ by revert hadj; fin_cases w <;> decide)).trans_eq (Set.encard_pair (by decide))
  · let e : Fin 6 ≃ Fin 6 :=
      { toFun := ![0, 3, 1, 4, 2, 5]
        invFun := ![0, 2, 4, 1, 3, 5]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    exact (SimpleGraph.threeSunGraph.isVertexConnected_iff_le_vertexConnectivity 2).mp
      (isVertexConnected_two_of_hamiltonian_six e (fun i ↦ by fin_cases i <;> decide))

/-- The six-vertex chordal$^*$ graphs `figOneLeft` and `SimpleGraph.threeSunGraph` are
non-isomorphic (`figOneLeft` contains a $4$-clique `{0, 1, 2, 3}`, whereas every vertex outside
`{0, 1, 2}` in `SimpleGraph.threeSunGraph` has degree `2`). -/
theorem isEmpty_figOneLeft_iso_threeSunGraph :
    IsEmpty (figOneLeft ≃g SimpleGraph.threeSunGraph) := by
  refine ⟨fun e ↦ ?_⟩
  let K : Finset (Fin 6) := ({0, 1, 2, 3} : Finset (Fin 6)).map e.toEquiv.toEmbedding
  have hK_card : K.card = 4 := by rw [Finset.card_map]; decide
  have hK_clique : SimpleGraph.threeSunGraph.IsClique (K : Set (Fin 6)) :=
      fun x hx y hy hxy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    have hab : a ≠ b := fun h ↦ hxy (congrArg e h)
    exact e.map_adj_iff.mpr (by revert ha hb hab; fin_cases a <;> fin_cases b <;> decide)
  have hnot_sub : ¬ K ⊆ ({0, 1, 2} : Finset (Fin 6)) := fun hsub ↦
    absurd (hK_card ▸ Finset.card_le_card hsub) (by decide)
  obtain ⟨w, hwK, hw_not⟩ := Finset.not_subset.mp hnot_sub
  let N : Finset (Fin 6) := Finset.univ.filter (SimpleGraph.threeSunGraph.Adj w)
  have hcard_le : (K.erase w).card ≤ N.card := Finset.card_le_card fun z hz ↦ by
    obtain ⟨hzw, hzK⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      hK_clique (Finset.mem_coe.mpr hwK) (Finset.mem_coe.mpr hzK) hzw.symm⟩
  rw [Finset.card_erase_of_mem hwK, hK_card] at hcard_le
  have hN_card : N.card = 2 := by dsimp [N]; revert hw_not; fin_cases w <;> decide
  omega

end SixVertexExamples

end Papers.arxiv_2502_07320
