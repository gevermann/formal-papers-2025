module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09432.ChvatalReduction
public import Papers.arxiv_2510_09432.MinDegConstExact

import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.1: NP-Completeness of `StableCutset` and `StableCutsetMinDeg c` (`c > 1`)

This module formalizes Section 6.1 of Vroon and Bodlaender (`arXiv:2510.09432`,
`scsminimumdegreec.tex:4-27`), together with the line-graph reduction completing Chvátal's
`NP`-completeness proof for `StableCutset`:

* **Vroon–Bodlaender Edge-Clique Attachment** (`attachEdgeCliques`, `scsminimumdegreec.tex:10-20`):
  attaching a `(c - 1)`-clique `Q_e` to the endpoints of every edge `e` of `G` yields a graph `G'`
  with `|V(G')| = m * (c - 1) + n`, `|E(G')| = m * (c * (c + 1) / 2)`, minimum degree `≥ c`
  whenever `1 ≤ G.minDegree`, and `HasStableCutset G' ↔ HasStableCutset G` (`2 ≤ c`).
* **Polynomial-Time Many-One Reduction `StableCutset ≤_p StableCutsetMinDeg c`**
  (`polyTimeReducible_StableCutset_StableCutsetMinDeg`, `scsminimumdegreec.tex:11-19`).
* **Line-Graph Reduction** (`lineGraphGraph`, `StableCutset_npComplete`).
* **Theorem 24** (`StableCutsetMinDeg_npComplete`, `scsminimumdegreec.tex:6-8`): `StableCutset`
  remains `NP`-complete when restricted to graphs with minimum degree `c` for every constant
  `c > 1`.
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib
open Cslib.Logic.PL Turing.MultiTapeTM

/-! ## Part 1: Edge-Clique Attachment Construction on `SimpleGraph` (Theorem 24) -/

section EdgeCliqueAttachment

variable {V : Type*} (G : _root_.SimpleGraph V)

/-- Vertex type of Vroon and Bodlaender's edge-clique attachment graph `G'`
(`scsminimumdegreec.tex:11`): original vertices `V` plus a `(c - 1)`-vertex clique `Q_e` for each
edge `e ∈ G.edgeSet`. -/
abbrev EdgeCliqueVertex (c : ℕ) : Type _ :=
  V ⊕ (G.edgeSet × Fin (c - 1))

/-- Vroon and Bodlaender's edge-clique attachment graph `G'` (`scsminimumdegreec.tex:11` and
Figure 8): for each edge `e = {u, v} ∈ G.edgeSet`, attach a `(c - 1)`-clique `Q_e` adjacent to both
`u` and `v`, forming an induced `(c + 1)`-clique `Q_e ∪ {u, v}`. -/
@[expose] def attachEdgeCliques (c : ℕ) : _root_.SimpleGraph (EdgeCliqueVertex G c) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (e, _) => u ∈ (e.1 : Sym2 V)
    | .inr (e, _), .inl v => v ∈ (e.1 : Sym2 V)
    | .inr (e₁, i₁), .inr (e₂, i₂) => e₁ = e₂ ∧ i₁ ≠ i₂
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact (h : G.Adj _ _).symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact G.ne_of_adj h rfl
    · exact h.2 rfl⟩

instance instDecidableAdjAttachEdgeCliques [DecidableEq V] [DecidableRel G.Adj] (c : ℕ) :
    DecidableRel (attachEdgeCliques G c).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp only [attachEdgeCliques] <;> infer_instance

private theorem card_edgeSet_eq_card_edgeFinset [Fintype V] [DecidableRel G.Adj] :
    Fintype.card G.edgeSet = G.edgeFinset.card :=
  (Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, G.mem_edgeFinset.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, G.mem_edgeFinset.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_coe G.edgeFinset)

/-- Vertex count of `attachEdgeCliques G c` (`scsminimumdegreec.tex:11`):
`|V(G')| = m * (c - 1) + n`. -/
theorem card_edgeCliqueVertex [Fintype V] [DecidableRel G.Adj] (c : ℕ) :
    Fintype.card (EdgeCliqueVertex G c) = G.edgeFinset.card * (c - 1) + Fintype.card V := by
  classical
  dsimp only [EdgeCliqueVertex]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_edgeSet_eq_card_edgeFinset G, Nat.add_comm]

/-- Degree of an original vertex `Sum.inl u` in `attachEdgeCliques G c` (`1 ≤ c`):
`deg_{G'}(u) = c * deg_G(u)`. -/
theorem degree_attachEdgeCliques_inl [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : ℕ} (hc : 1 ≤ c) (u : V) :
    (attachEdgeCliques G c).degree (.inl u) = c * G.degree u := by
  let incEdges : Finset G.edgeSet := Finset.univ.filter fun e ↦ u ∈ (e.1 : Sym2 V)
  have hcard_inc : incEdges.card = G.degree u := by
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (e : G.edgeSet) (he : e ∈ incEdges) ↦
        Sym2.Mem.other ((Finset.mem_filter.mp he).2))
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun v hv ↦ ?_)
    · have hmem : u ∈ (e.1 : Sym2 V) := (Finset.mem_filter.mp he).2
      have hpair := Sym2.other_spec hmem
      have hadj : G.Adj u (Sym2.Mem.other hmem) :=
        G.mem_edgeSet.mp (by rw [hpair]; exact e.2)
      exact (G.mem_neighborFinset u _).mpr hadj
    · have hm₁ : u ∈ (e₁.1 : Sym2 V) := (Finset.mem_filter.mp he₁).2
      have hm₂ : u ∈ (e₂.1 : Sym2 V) := (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      rw [← Sym2.other_spec hm₁, ← Sym2.other_spec hm₂, heq]
    · have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      have he : e ∈ incEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Sym2.mem_mk_left u v⟩
      refine ⟨e, he, ?_⟩
      have hmem : u ∈ (e.1 : Sym2 V) := (Finset.mem_filter.mp he).2
      have hspec : s(u, Sym2.Mem.other hmem) = s(u, v) := Sym2.other_spec hmem
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  have hsplit : (attachEdgeCliques G c).neighborFinset (.inl u) =
      (G.neighborFinset u).map Function.Embedding.inl ∪
        (incEdges ×ˢ (Finset.univ : Finset (Fin (c - 1)))).map Function.Embedding.inr := by
    ext x
    rw [_root_.SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v =>
      dsimp only [attachEdgeCliques]
      simp
    | inr p =>
      rcases p with ⟨e, i⟩
      dsimp only [attachEdgeCliques, incEdges]
      simp
  have hdisj : Disjoint ((G.neighborFinset u).map Function.Embedding.inl)
      ((incEdges ×ˢ (Finset.univ : Finset (Fin (c - 1)))).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx2
    nomatch heq
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hsplit,
    Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, hcard_inc,
    _root_.SimpleGraph.card_neighborFinset_eq_degree]
  have : 1 + (c - 1) = c := by omega
  nlinarith

/-- Degree of an attached clique vertex `Sum.inr (e, i)` in `attachEdgeCliques G c` (`2 ≤ c`):
`deg_{G'}(x) = c`. -/
theorem degree_attachEdgeCliques_inr [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : ℕ} (hc : 2 ≤ c) (e : G.edgeSet) (i : Fin (c - 1)) :
    (attachEdgeCliques G c).degree (.inr (e, i)) = c := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp hs
    have huv : u ≠ v := G.ne_of_adj hadj
    let e₀ : G.edgeSet := ⟨s(u, v), hs⟩
    have hsplit : (attachEdgeCliques G c).neighborFinset (.inr (e₀, i)) =
        ({u, v} : Finset V).map Function.Embedding.inl ∪
          (({e₀} : Finset G.edgeSet) ×ˢ
            ((Finset.univ : Finset (Fin (c - 1))).erase i)).map Function.Embedding.inr := by
      ext x
      rw [_root_.SimpleGraph.mem_neighborFinset]
      cases x with
      | inl w =>
        dsimp only [attachEdgeCliques, e₀]
        simp
      | inr p =>
        rcases p with ⟨e', j⟩
        dsimp only [attachEdgeCliques]
        constructor
        · rintro ⟨rfl, hij⟩
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr
            ⟨(e₀, j), Finset.mem_product.mpr ⟨Finset.mem_singleton_self e₀,
              Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩⟩, rfl⟩))
        · intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h1; nomatch heq
          · obtain ⟨⟨e₁, j₁⟩, hp, heq⟩ := Finset.mem_map.mp h2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
            obtain ⟨he₁, hj₁⟩ := Finset.mem_product.mp hp
            exact ⟨(Finset.mem_singleton.mp he₁).symm, (Finset.mem_erase.mp hj₁).1.symm⟩
    have hdisj : Disjoint (({u, v} : Finset V).map Function.Embedding.inl)
        ((({e₀} : Finset G.edgeSet) ×ˢ
          ((Finset.univ : Finset (Fin (c - 1))).erase i)).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx2
      nomatch heq
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hsplit,
      Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_product,
      Finset.card_singleton, Finset.card_pair huv, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega

/-- Edge count of `attachEdgeCliques G c` (`2 ≤ c`, `scsminimumdegreec.tex:11`):
`|E(G')| = m * (c * (c + 1) / 2)`. -/
theorem card_edgeFinset_attachEdgeCliques [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : ℕ} (hc : 2 ≤ c) :
    (attachEdgeCliques G c).edgeFinset.card = G.edgeFinset.card * (c * (c + 1) / 2) := by
  have hhand_G' := (attachEdgeCliques G c).sum_degrees_eq_twice_card_edges
  have hhand_G := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hhand_G'
  simp_rw [degree_attachEdgeCliques_inl G (by omega : 1 ≤ c),
    degree_attachEdgeCliques_inr G hc,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    card_edgeSet_eq_card_edgeFinset G, smul_eq_mul, ← Finset.mul_sum] at hhand_G'
  rw [hhand_G] at hhand_G'
  have heven : 2 ∣ c * (c + 1) := by
    rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨q, hq⟩ := heven
  have hq_div : c * (c + 1) / 2 = q := by omega
  rw [hq_div]
  have h1 : c * (2 * G.edgeFinset.card) + G.edgeFinset.card * ((c - 1) * c) =
      G.edgeFinset.card * (c * (c + 1)) := by
    have hc1 : (c - 1) + 2 = c + 1 := by omega
    calc c * (2 * G.edgeFinset.card) + G.edgeFinset.card * ((c - 1) * c)
        = G.edgeFinset.card * (c * ((c - 1) + 2)) := by ring
      _ = G.edgeFinset.card * (c * (c + 1)) := by rw [hc1]
  rw [h1, hq] at hhand_G'
  linarith

/-- Minimum degree bound of `attachEdgeCliques G c` (`2 ≤ c`, `scsminimumdegreec.tex:11`): if `G`
is nonempty and has no isolated vertices (`1 ≤ G.minDegree`), then
`c ≤ (attachEdgeCliques G c).minDegree`. -/
theorem minDegree_attachEdgeCliques_ge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : ℕ} (hc : 2 ≤ c) [Nonempty V] (hmin : 1 ≤ G.minDegree) :
    c ≤ (attachEdgeCliques G c).minDegree := by
  have _ : Nonempty (EdgeCliqueVertex G c) := ⟨.inl (Classical.arbitrary V)⟩
  obtain ⟨x_min, hx_min⟩ := (attachEdgeCliques G c).exists_minimal_degree_vertex
  rw [hx_min]
  cases x_min with
  | inl u =>
    rw [degree_attachEdgeCliques_inl G (by omega) u]
    have hdu : 1 ≤ G.degree u := hmin.trans (G.minDegree_le_degree u)
    nlinarith
  | inr p =>
    rw [degree_attachEdgeCliques_inr G hc p.1 p.2]

/-- **Theorem 24 (Equivalence of Stable Cutsets under Edge-Clique Attachment)**
(`scsminimumdegreec.tex:13-18`): for every `c : ℕ` and every graph `G`, `attachEdgeCliques G c`
admits a stable cutset if and only if `G` admits a stable cutset. -/
theorem hasStableCutset_attachEdgeCliques_iff (c : ℕ) :
    PaperLib.SimpleGraph.HasStableCutset (attachEdgeCliques G c) ↔
      PaperLib.SimpleGraph.HasStableCutset G := by
  constructor
  · rintro ⟨S', hS'⟩
    rw [PaperLib.SimpleGraph.isStableCutset_iff_exists_separation] at hS'
    obtain ⟨hS'indep, A', B', ⟨a', ha'⟩, ⟨b', hb'⟩, hdisj', hunion', hno'⟩ := hS'
    let S : Set V := {u : V | Sum.inl u ∈ S'}
    let A : Set V := {u : V | Sum.inl u ∈ A'}
    let B : Set V := {u : V | Sum.inl u ∈ B'}
    have hshore_nonempty : ∀ (C' : Set (EdgeCliqueVertex G c)),
        C'.Nonempty → (C' ⊆ A' ∨ C' ⊆ B') →
        (∀ x ∈ C', ∀ y ∈ (S'ᶜ \ C'), ¬ (attachEdgeCliques G c).Adj x y) →
        ∃ u : V, Sum.inl u ∈ C' := by
      rintro C' ⟨z, hz⟩ _ hsep
      cases z with
      | inl u => exact ⟨u, hz⟩
      | inr p =>
        rcases p with ⟨⟨e, he⟩, i⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj_uv : G.Adj u v := G.mem_edgeSet.mp he
          have hnot_both_S : ¬ (Sum.inl u ∈ S' ∧ Sum.inl v ∈ S') := fun ⟨huS, hvS⟩ ↦
            hS'indep huS hvS (fun h ↦ G.ne_of_adj hadj_uv (Sum.inl.inj h)) hadj_uv
          have hex_nonS : ∃ w : V, w ∈ (s(u, v) : Sym2 V) ∧ Sum.inl w ∉ S' := by
            by_cases huS : Sum.inl u ∈ S'
            · exact ⟨v, Sym2.mem_mk_right u v, fun hvS ↦ hnot_both_S ⟨huS, hvS⟩⟩
            · exact ⟨u, Sym2.mem_mk_left u v, huS⟩
          obtain ⟨w, hw_e, hwnS⟩ := hex_nonS
          refine ⟨w, ?_⟩
          by_contra hwnC
          exact hsep _ hz (Sum.inl w) ⟨hwnS, hwnC⟩ hw_e
    have hA_ne : A.Nonempty := by
      refine hshore_nonempty A' ⟨a', ha'⟩ (Or.inl Set.Subset.rfl) fun x hx y hy hadj ↦ ?_
      have hyAB : y ∈ A' ∪ B' := hunion' ▸ hy.1
      exact hno' x hx y (hyAB.resolve_left hy.2) hadj
    have hB_ne : B.Nonempty := by
      refine hshore_nonempty B' ⟨b', hb'⟩ (Or.inr Set.Subset.rfl) fun x hx y hy hadj ↦ ?_
      have hyAB : y ∈ A' ∪ B' := hunion' ▸ hy.1
      exact hno' y (hyAB.resolve_right hy.2) x hx hadj.symm
    refine ⟨S, PaperLib.SimpleGraph.isStableCutset_iff_exists_separation.mpr
      ⟨?_, A, B, hA_ne, hB_ne, ?_, ?_, ?_⟩⟩
    · intro u hu v hv huv hadj
      exact hS'indep hu hv (fun h ↦ huv (Sum.inl.inj h)) hadj
    · exact Set.disjoint_left.mpr fun u h1 h2 ↦ Set.disjoint_left.mp hdisj' h1 h2
    · ext u
      have := Set.ext_iff.mp hunion' (Sum.inl u)
      simpa [S, A, B] using this
    · intro u hu v hv hadj
      exact hno' (Sum.inl u) hu (Sum.inl v) hv hadj
  · rintro ⟨S, hS⟩
    rw [PaperLib.SimpleGraph.isStableCutset_iff_exists_separation] at hS
    obtain ⟨hSindep, A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hunion, hno⟩ := hS
    let edgeInA (e : G.edgeSet) : Prop := ∃ w ∈ (e.1 : Sym2 V), w ∈ A
    let S' : Set (EdgeCliqueVertex G c) := {x | ∃ u ∈ S, x = .inl u}
    let A' : Set (EdgeCliqueVertex G c) :=
      {x | (∃ u ∈ A, x = .inl u) ∨ ∃ p : G.edgeSet × Fin (c - 1), edgeInA p.1 ∧ x = .inr p}
    let B' : Set (EdgeCliqueVertex G c) :=
      {x | (∃ u ∈ B, x = .inl u) ∨ ∃ p : G.edgeSet × Fin (c - 1), ¬ edgeInA p.1 ∧ x = .inr p}
    have hedge_no_B : ∀ {e : G.edgeSet}, edgeInA e → ∀ v ∈ (e.1 : Sym2 V), v ∉ B := by
      rintro ⟨s, hs⟩ ⟨w, hws, hwA⟩ v hvs hvB
      induction s using Sym2.ind with
      | _ x y =>
        have hadj_xy : G.Adj x y := G.mem_edgeSet.mp hs
        simp only [Sym2.mem_iff] at hws hvs
        rcases hws with rfl | rfl <;> rcases hvs with rfl | rfl
        · exact Set.disjoint_left.mp hdisj hwA hvB
        · exact hno w hwA v hvB hadj_xy
        · exact hno w hwA v hvB hadj_xy.symm
        · exact Set.disjoint_left.mp hdisj hwA hvB
    refine ⟨S', PaperLib.SimpleGraph.isStableCutset_iff_exists_separation.mpr
      ⟨?_, A', B', ⟨.inl a₀, Or.inl ⟨a₀, ha₀, rfl⟩⟩, ⟨.inl b₀, Or.inl ⟨b₀, hb₀, rfl⟩⟩,
        ?_, ?_, ?_⟩⟩
    · rintro _ ⟨u, huS, rfl⟩ _ ⟨v, hvS, rfl⟩ hne hadj
      exact hSindep huS hvS (fun h ↦ hne (congrArg Sum.inl h)) hadj
    · rw [Set.disjoint_left]
      rintro x (⟨u, huA, rfl⟩ | ⟨p, hpA, rfl⟩) (⟨v, hvB, heq⟩ | ⟨q, hqB, heq⟩)
      · exact Set.disjoint_left.mp hdisj huA (Sum.inl.inj heq ▸ hvB)
      · nomatch heq
      · nomatch heq
      · exact hqB (Sum.inr.inj heq ▸ hpA)
    · ext x
      cases x with
      | inl u =>
        have hu := Set.ext_iff.mp hunion u
        simpa [S', A', B', exists_eq_right'] using hu
      | inr p =>
        constructor
        · rintro _ ⟨_, _, h⟩; nomatch h
        · intro _
          by_cases hA : edgeInA p.1
          · exact Or.inl (Or.inr ⟨p, hA, rfl⟩)
          · exact Or.inr (Or.inr ⟨p, hA, rfl⟩)
    · rintro x hx y hy hadj
      rcases hx with ⟨u, huA, rfl⟩ | ⟨⟨e₁, i₁⟩, he₁A, rfl⟩ <;>
        rcases hy with ⟨v, hvB, rfl⟩ | ⟨⟨e₂, i₂⟩, he₂B, rfl⟩
      · exact hno u huA v hvB hadj
      · exact he₂B ⟨u, hadj, huA⟩
      · exact hedge_no_B he₁A v hadj hvB
      · exact he₂B (hadj.1 ▸ he₁A)

end EdgeCliqueAttachment

/-! ## Part 2: Polynomial-Time Reduction `StableCutset ≤_p StableCutsetMinDeg c` (Theorem 24) -/

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem computableInPolyTime_unary_add_comp {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ f x + g x) enc encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private theorem computableInPolyTime_unary_mul_comp {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ f x * g x) enc encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

attribute [local fun_prop]
  computableInPolyTime_unary_add_comp computableInPolyTime_unary_mul_comp

/-- Polynomial-time encoded-graph implementation of Vroon and Bodlaender's edge-clique attachment
(`scsminimumdegreec.tex:11`). -/
def attachEdgeCliquesGraph (c : ℕ) (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let n := G.distinctVertices.length
  let E := canonIndexEdges G
  let m := E.length
  { vertices := List.range (n + m * (c - 1))
    edges :=
      E.zipIdx.flatMap fun ⟨ij, e⟩ ↦
        [(ij.1, ij.2)] ++
          ((List.range (c - 1)).flatMap fun t ↦
            [(ij.1, n + e * (c - 1) + t), (ij.2, n + e * (c - 1) + t)]) ++
          ((List.range (c - 1)).flatMap fun t₁ ↦
            (List.range (c - 1)).flatMap fun t₂ ↦
              if t₁ < t₂ then [(n + e * (c - 1) + t₁, n + e * (c - 1) + t₂)] else []) }

theorem computableInPolyTime_attachEdgeCliquesGraph (c : ℕ) :
    ComputableInPolyTime (attachEdgeCliquesGraph c) Cslib.Complexity.encGraph
      Cslib.Complexity.encGraph := by
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hE := computableInPolyTime_canonIndexEdges
  have hm : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ (canonIndexEdges G).length)
      Cslib.Complexity.encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE
  have hverts : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        List.range (G.distinctVertices.length + (canonIndexEdges G).length * (c - 1)))
      Cslib.Complexity.encGraph (encList encNat) :=
    computableInPolyTime_natRangeList (by fun_prop)
  have hEzip : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ (canonIndexEdges G).zipIdx)
      Cslib.Complexity.encGraph (encList (encPair (encPair encUnary encUnary) encUnary)) := by
    have hzip : ComputableInPolyTime (List.zipIdx (α := ℕ × ℕ))
        (encList (encPair encUnary encUnary))
        (encList (encPair (encPair encUnary encUnary) encUnary)) := by fun_prop
    exact hzip.comp hE
  have hnE : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦ p.1.distinctVertices.length)
      (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary))
      encUnary :=
    hn.comp (ComputableInPolyTime.fst _ _)
  have hiE : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦ p.2.1.1)
      (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hjE : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦ p.2.1.2)
      (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have heE : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦ p.2.2)
      (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary))
      encUnary := by fun_prop
  have hhead : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦ ([(p.2.1.1, p.2.1.2)] : List (ℕ × ℕ)))
      (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary))
      (encList (encPair encNat encNat)) := by fun_prop
  have hatt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦ (List.range (c - 1)).flatMap fun t ↦
        [(p.2.1.1, p.1.distinctVertices.length + p.2.2 * (c - 1) + t),
         (p.2.1.2, p.1.distinctVertices.length + p.2.2 * (c - 1) + t)])
      (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary))
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapConst (List.range (c - 1)) fun t _ ↦ ?_
    have hv_t : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦
          p.1.distinctVertices.length + p.2.2 * (c - 1) + t)
        (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    fun_prop
  have hclq : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦ (List.range (c - 1)).flatMap fun t₁ ↦
        (List.range (c - 1)).flatMap fun t₂ ↦
          if t₁ < t₂ then
            [(p.1.distinctVertices.length + p.2.2 * (c - 1) + t₁,
              p.1.distinctVertices.length + p.2.2 * (c - 1) + t₂)]
          else [])
      (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary))
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapConst (List.range (c - 1)) fun t₁ _ ↦ ?_
    refine ComputableInPolyTime.flatMapConst (List.range (c - 1)) fun t₂ _ ↦ ?_
    split_ifs
    · have hv1 : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦
            p.1.distinctVertices.length + p.2.2 * (c - 1) + t₁)
          (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary))
          encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hv2 : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ((ℕ × ℕ) × ℕ) ↦
            p.1.distinctVertices.length + p.2.2 * (c - 1) + t₂)
          (encPair Cslib.Complexity.encGraph (encPair (encPair encUnary encUnary) encUnary))
          encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      fun_prop
    · exact .const []
  have hedges : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ (attachEdgeCliquesGraph c G).edges)
      Cslib.Complexity.encGraph (encList (encPair encNat encNat)) := by
    dsimp only [attachEdgeCliquesGraph]
    exact ComputableInPolyTime.flatMapWithInput hEzip
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hhead hatt) hclq)
  have : attachEdgeCliquesGraph c =
      fun G ↦ Cslib.Complexity.Graph.mk
        (List.range (G.distinctVertices.length + (canonIndexEdges G).length * (c - 1)))
        (attachEdgeCliquesGraph c G).edges := funext fun _ ↦ rfl
  rw [this]; fun_prop

/-- Graph isomorphism between `(attachEdgeCliquesGraph c G).induced` and
`attachEdgeCliques G.induced c`. -/
noncomputable def attachEdgeCliquesGraphIso (c : ℕ) (G : Cslib.Complexity.Graph) :
    (attachEdgeCliquesGraph c G).induced ≃g attachEdgeCliques G.induced c := by
  classical
  let n := G.distinctVertices.length
  let E := canonIndexEdges G
  let m := E.length
  let eqvV : Fin n ≃ {v // v ∈ G.vertices} := G.vertexEquiv
  have hE_edge : ∀ k : Fin m,
      (E[k.1]).1 < (E[k.1]).2 ∧ (E[k.1]).2 < n ∧
        G.induced.Adj (eqvV ⟨(E[k.1]).1,
          ((mem_canonIndexEdges_iff G E[k.1]).mp (List.getElem_mem k.2)).1.trans
            ((mem_canonIndexEdges_iff G E[k.1]).mp (List.getElem_mem k.2)).2.1⟩)
          (eqvV ⟨(E[k.1]).2,
            ((mem_canonIndexEdges_iff G E[k.1]).mp (List.getElem_mem k.2)).2.1⟩) := by
    intro k
    obtain ⟨h12, h2n, hadjB⟩ := (mem_canonIndexEdges_iff G E[k.1]).mp (List.getElem_mem k.2)
    refine ⟨h12, h2n, ?_⟩
    rw [Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply]
    exact (G.adjBool_eq_true_iff _ _).mp hadjB
  let edgeOfFin (k : Fin m) : G.induced.edgeSet :=
    ⟨s(eqvV ⟨(E[k.1]).1, (hE_edge k).1.trans (hE_edge k).2.1⟩, eqvV ⟨(E[k.1]).2, (hE_edge k).2.1⟩),
      G.induced.mem_edgeSet.mpr (hE_edge k).2.2⟩
  have hedgeOfFin_bij : Function.Bijective edgeOfFin := by
    have hnodup := nodup_canonIndexEdges G
    refine ⟨fun a b hab ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := congrArg Fin.val (eqvV.injective h1)
        have e2 := congrArg Fin.val (eqvV.injective h2)
        exact Fin.ext ((hnodup.getElem_inj_iff (hi := a.2) (hj := b.2)).mp (Prod.ext e1 e2))
      · have e1 := congrArg Fin.val (eqvV.injective h1)
        have e2 := congrArg Fin.val (eqvV.injective h2)
        have ha12 := (hE_edge a).1; have hb12 := (hE_edge b).1
        dsimp only at e1 e2; omega
    · induction s using Sym2.ind with
      | _ u w =>
        have hadj : G.induced.Adj u w := G.induced.mem_edgeSet.mp hs
        let iu := eqvV.symm u; let iw := eqvV.symm w
        have hiu_ne_iw : iu.1 ≠ iw.1 := fun h ↦
          G.induced.ne_of_adj hadj (eqvV.symm.injective (Fin.ext h))
        let i := min iu.1 iw.1; let j := max iu.1 iw.1
        have hij : i < j := by dsimp only [i, j]; omega
        have hjn : j < n := max_lt iu.2 iw.2
        have hadjB : G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) =
            true := by
          rw [G.adjBool_eq_true_iff]
          rcases Nat.lt_or_gt_of_ne hiu_ne_iw with hlt | hgt
          · have hu_v := G.vertexEquiv_apply iu; rw [eqvV.apply_symm_apply] at hu_v
            have hw_v := G.vertexEquiv_apply iw; rw [eqvV.apply_symm_apply] at hw_v
            rw [show i = iu.1 from Nat.min_eq_left hlt.le,
              show j = iw.1 from Nat.max_eq_right hlt.le, ← hu_v, ← hw_v]; exact hadj
          · have hu_v := G.vertexEquiv_apply iu; rw [eqvV.apply_symm_apply] at hu_v
            have hw_v := G.vertexEquiv_apply iw; rw [eqvV.apply_symm_apply] at hw_v
            rw [show i = iw.1 from Nat.min_eq_right hgt.le,
              show j = iu.1 from Nat.max_eq_left hgt.le, ← hw_v, ← hu_v]; exact hadj.symm
        have hmemE : (i, j) ∈ E := (mem_canonIndexEdges_iff G (i, j)).mpr ⟨hij, hjn, hadjB⟩
        let idx := E.idxOf (i, j)
        have hidx : idx < m := List.idxOf_lt_length_iff.mpr hmemE
        have hget : E[idx] = (i, j) := List.getElem_idxOf hidx
        refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
        dsimp only [edgeOfFin]
        rcases Nat.lt_or_gt_of_ne hiu_ne_iw with hlt | hgt
        · have e1 : (⟨(E[idx]).1, (hE_edge ⟨idx, hidx⟩).1.trans (hE_edge ⟨idx, hidx⟩).2.1⟩ :
              Fin n) = iu := Fin.ext (by dsimp only; rw [hget]; exact Nat.min_eq_left hlt.le)
          have e2 : (⟨(E[idx]).2, (hE_edge ⟨idx, hidx⟩).2.1⟩ : Fin n) = iw :=
            Fin.ext (by dsimp only; rw [hget]; exact Nat.max_eq_right hlt.le)
          exact congrArg₂ (fun x y ↦ s(x, y))
            ((congrArg eqvV e1).trans (eqvV.apply_symm_apply u))
            ((congrArg eqvV e2).trans (eqvV.apply_symm_apply w))
        · have e1 : (⟨(E[idx]).1, (hE_edge ⟨idx, hidx⟩).1.trans (hE_edge ⟨idx, hidx⟩).2.1⟩ :
              Fin n) = iw := Fin.ext (by dsimp only; rw [hget]; exact Nat.min_eq_right hgt.le)
          have e2 : (⟨(E[idx]).2, (hE_edge ⟨idx, hidx⟩).2.1⟩ : Fin n) = iu :=
            Fin.ext (by dsimp only; rw [hget]; exact Nat.max_eq_left hgt.le)
          exact (congrArg₂ (fun x y ↦ s(x, y))
            ((congrArg eqvV e1).trans (eqvV.apply_symm_apply w))
            ((congrArg eqvV e2).trans (eqvV.apply_symm_apply u))).trans Sym2.eq_swap
  let eqvE : Fin m ≃ G.induced.edgeSet := Equiv.ofBijective edgeOfFin hedgeOfFin_bij
  have hdiv_edge : ∀ (k : ℕ) {t : ℕ}, t < c - 1 →
      (n + k * (c - 1) + t - n) / (c - 1) = k := by
    intro k t ht
    rw [show n + k * (c - 1) + t - n = t + k * (c - 1) by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_zero_iff.mpr (Or.inr ht), zero_add]
  have hmod_edge : ∀ (k : ℕ) {t : ℕ}, t < c - 1 →
      (n + k * (c - 1) + t - n) % (c - 1) = t := by
    intro k t ht
    rw [show n + k * (c - 1) + t - n = t + k * (c - 1) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  let toFun (x : {z // z ∈ (attachEdgeCliquesGraph c G).vertices}) :
      EdgeCliqueVertex G.induced c :=
    have hx : x.1 < n + m * (c - 1) := List.mem_range.mp x.2
    if hlt : x.1 < n then
      .inl (eqvV ⟨x.1, hlt⟩)
    else
      have hc1_pos : 0 < c - 1 := by
        by_contra h0
        have hc1 : c - 1 = 0 := by omega
        rw [hc1, Nat.mul_zero, add_zero] at hx
        exact hlt hx
      let off := x.1 - n
      let eIdx : Fin m := ⟨off / (c - 1),
        (Nat.div_lt_iff_lt_mul hc1_pos).mpr (by dsimp only [off]; omega)⟩
      let tIdx : Fin (c - 1) := ⟨off % (c - 1), Nat.mod_lt _ hc1_pos⟩
      .inr (eqvE eIdx, tIdx)
  let invFun (y : EdgeCliqueVertex G.induced c) :
      {z // z ∈ (attachEdgeCliquesGraph c G).vertices} :=
    match y with
    | .inl u =>
      ⟨(eqvV.symm u).1, List.mem_range.mpr (Nat.lt_add_right _ (eqvV.symm u).2)⟩
    | .inr (e, t) =>
      ⟨n + (eqvE.symm e).1 * (c - 1) + t.1, List.mem_range.mpr (by
        have he := (eqvE.symm e).2
        have ht := t.2
        have : ((eqvE.symm e).1 + 1) ≤ m := he
        nlinarith)⟩
  have hleft_inv : Function.LeftInverse invFun toFun := fun x ↦ by
    apply Subtype.ext
    have hx : x.1 < n + m * (c - 1) := List.mem_range.mp x.2
    dsimp only [toFun, invFun]
    split_ifs with hlt
    · simp
    · simp only [Equiv.symm_apply_apply]
      have hdm := Nat.div_add_mod (x.1 - n) (c - 1)
      rw [Nat.mul_comm] at hdm
      omega
  have hright_inv : Function.RightInverse invFun toFun := fun y ↦ by
    cases y with
    | inl u =>
      dsimp only [invFun, toFun]
      rw [dite_eq_left (eqvV.symm u).2]
      exact congrArg Sum.inl (eqvV.apply_symm_apply u)
    | inr p =>
      rcases p with ⟨e, t⟩
      dsimp only [invFun, toFun]
      rw [dite_eq_right (by omega)]
      congr 1; apply Prod.ext
      · exact Eq.trans (b := eqvE (eqvE.symm e))
          (congrArg eqvE (Fin.ext (hdiv_edge _ t.2))) (eqvE.apply_symm_apply e)
      · exact Fin.ext (hmod_edge _ t.2)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := hleft_inv
      right_inv := hright_inv
      map_rel_iff' := by
        intro x y
        obtain ⟨x', rfl⟩ : ∃ x', invFun x' = x := ⟨toFun x, hleft_inv x⟩
        obtain ⟨y', rfl⟩ : ∃ y', invFun y' = y := ⟨toFun y, hleft_inv y⟩
        dsimp only [Equiv.coe_fn_mk]
        rw [hright_inv x', hright_inv y', Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.toSimpleGraph_adj]
        have hmem_edges : ∀ a b : ℕ, (a, b) ∈ (attachEdgeCliquesGraph c G).edges ↔
            ∃ (e : Fin m),
              ((a = (E[e.1]).1 ∧ b = (E[e.1]).2) ∨
               (∃ t < c - 1, (a = (E[e.1]).1 ∨ a = (E[e.1]).2) ∧ b = n + e.1 * (c - 1) + t) ∨
               (∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₂ < c - 1 ∧
                 a = n + e.1 * (c - 1) + t₁ ∧ b = n + e.1 * (c - 1) + t₂)) := by
          intro a b
          dsimp only [attachEdgeCliquesGraph]
          simp only [List.mem_flatMap, List.mem_append, List.mem_range]
          constructor
          · rintro ⟨⟨ij, e⟩, he_zip, (hab | ⟨t, ht, h12⟩) | ⟨t₁, _, t₂, ht₂, hif⟩⟩
            · obtain ⟨he_lt, hij_eq⟩ := List.getElem?_eq_some_iff.mp
                (List.mem_zipIdx_iff_getElem?.mp he_zip)
              dsimp only at he_lt hij_eq hab
              simp only [List.mem_singleton, Prod.mk.injEq] at hab
              exact ⟨⟨e, he_lt⟩, Or.inl (hij_eq ▸ hab)⟩
            · obtain ⟨he_lt, hij_eq⟩ := List.getElem?_eq_some_iff.mp
                (List.mem_zipIdx_iff_getElem?.mp he_zip)
              dsimp only at he_lt hij_eq h12
              rw [← hij_eq] at h12
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h12
              rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact ⟨⟨e, he_lt⟩, Or.inr (Or.inl ⟨t, ht, Or.inl ha, hb⟩)⟩
              · exact ⟨⟨e, he_lt⟩, Or.inr (Or.inl ⟨t, ht, Or.inr ha, hb⟩)⟩
            · obtain ⟨he_lt, _⟩ := List.getElem?_eq_some_iff.mp
                (List.mem_zipIdx_iff_getElem?.mp he_zip)
              dsimp only at he_lt hif
              split_ifs at hif with hlt_t
              · simp only [List.mem_singleton, Prod.mk.injEq] at hif
                exact ⟨⟨e, he_lt⟩, Or.inr (Or.inr ⟨t₁, t₂, hlt_t, ht₂, hif.1, hif.2⟩)⟩
              · simp at hif
          · rintro ⟨e, ⟨ha, hb⟩ | ⟨t, ht, ha_or, hb⟩ | ⟨t₁, t₂, h12, ht₂, ha, hb⟩⟩
            · exact ⟨(E[e.1], e.1),
                List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem e.2),
                Or.inl (Or.inl (List.mem_singleton.mpr (Prod.ext ha hb)))⟩
            · refine ⟨(E[e.1], e.1),
                List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem e.2),
                Or.inl (Or.inr ⟨t, ht, ?_⟩)⟩
              dsimp only [n] at hb
              rcases ha_or with ha | ha <;> simp [ha, hb]
            · refine ⟨(E[e.1], e.1),
                List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem e.2),
                Or.inr ⟨t₁, h12.trans ht₂, t₂, ht₂, ?_⟩⟩
              dsimp only [n] at ha hb
              simp [h12, ha, hb]
        have hE_lt_n : ∀ e : Fin m, (E[e.1]).1 < (E[e.1]).2 ∧ (E[e.1]).2 < n :=
          fun e ↦ ⟨(hE_edge e).1, (hE_edge e).2.1⟩
        cases x' with
        | inl u =>
          cases y' with
          | inl v =>
            dsimp only [invFun, attachEdgeCliques]
            constructor
            · intro hadj
              have hne_uv : u ≠ v := G.induced.ne_of_adj hadj
              have hne_idx : (eqvV.symm u).1 ≠ (eqvV.symm v).1 := fun h ↦
                hne_uv (by rw [← eqvV.apply_symm_apply u, ← eqvV.apply_symm_apply v, Fin.ext h])
              let e0 : G.induced.edgeSet := ⟨s(u, v), G.induced.mem_edgeSet.mpr hadj⟩
              let eIdx := eqvE.symm e0
              have he_spec : edgeOfFin eIdx = e0 := eqvE.apply_symm_apply e0
              have hsym := Subtype.ext_iff.mp he_spec
              dsimp only [edgeOfFin, e0] at hsym
              refine ⟨hne_idx, ?_⟩
              rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have i1 : (E[eIdx.1]).1 = (eqvV.symm u).1 :=
                  congrArg Fin.val (eqvV.symm_apply_eq.mpr h1.symm).symm
                have i2 : (E[eIdx.1]).2 = (eqvV.symm v).1 :=
                  congrArg Fin.val (eqvV.symm_apply_eq.mpr h2.symm).symm
                exact Or.inl ((hmem_edges _ _).mpr ⟨eIdx, Or.inl ⟨i1.symm, i2.symm⟩⟩)
              · have i1 : (E[eIdx.1]).1 = (eqvV.symm v).1 :=
                  congrArg Fin.val (eqvV.symm_apply_eq.mpr h1.symm).symm
                have i2 : (E[eIdx.1]).2 = (eqvV.symm u).1 :=
                  congrArg Fin.val (eqvV.symm_apply_eq.mpr h2.symm).symm
                exact Or.inr ((hmem_edges _ _).mpr ⟨eIdx, Or.inl ⟨i1.symm, i2.symm⟩⟩)
            · rintro ⟨_, hfwd | hbwd⟩
              · obtain ⟨e, ⟨h1, h2⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, _, _, _, hb⟩⟩ :=
                  (hmem_edges _ _).mp hfwd
                · have hu' : u = eqvV ⟨(E[e.1]).1, by have := hE_lt_n e; omega⟩ := by
                    have hfin : eqvV.symm u = ⟨(E[e.1]).1, by have := hE_lt_n e; omega⟩ :=
                      Fin.ext h1
                    rw [← hfin, eqvV.apply_symm_apply]
                  have hv' : v = eqvV ⟨(E[e.1]).2, (hE_lt_n e).2⟩ := by
                    have hfin : eqvV.symm v = ⟨(E[e.1]).2, (hE_lt_n e).2⟩ := Fin.ext h2
                    rw [← hfin, eqvV.apply_symm_apply]
                  rw [hu', hv']; exact (hE_edge e).2.2
                · have := (eqvV.symm v).2; omega
                · have := (eqvV.symm v).2; omega
              · obtain ⟨e, ⟨h1, h2⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, _, _, _, hb⟩⟩ :=
                  (hmem_edges _ _).mp hbwd
                · have hv' : v = eqvV ⟨(E[e.1]).1, by have := hE_lt_n e; omega⟩ := by
                    have hfin : eqvV.symm v = ⟨(E[e.1]).1, by have := hE_lt_n e; omega⟩ :=
                      Fin.ext h1
                    rw [← hfin, eqvV.apply_symm_apply]
                  have hu' : u = eqvV ⟨(E[e.1]).2, (hE_lt_n e).2⟩ := by
                    have hfin : eqvV.symm u = ⟨(E[e.1]).2, (hE_lt_n e).2⟩ := Fin.ext h2
                    rw [← hfin, eqvV.apply_symm_apply]
                  rw [hu', hv']; exact (hE_edge e).2.2.symm
                · have := (eqvV.symm u).2; omega
                · have := (eqvV.symm u).2; omega
          | inr p =>
            rcases p with ⟨e, t⟩
            dsimp only [invFun, attachEdgeCliques]
            have he_eq : e = edgeOfFin (eqvE.symm e) := (eqvE.apply_symm_apply e).symm
            constructor
            · intro hmem
              rw [he_eq] at hmem; dsimp only [edgeOfFin] at hmem; simp only [Sym2.mem_iff] at hmem
              refine ⟨by have := (eqvV.symm u).2; omega, Or.inl ((hmem_edges _ _).mpr
                ⟨eqvE.symm e, Or.inr (Or.inl ⟨t.1, t.2, ?_, rfl⟩)⟩)⟩
              rcases hmem with rfl | rfl
              · exact Or.inl (congrArg Fin.val (eqvV.symm_apply_apply _))
              · exact Or.inr (congrArg Fin.val (eqvV.symm_apply_apply _))
            · rintro ⟨_, hfwd | hbwd⟩
              · obtain ⟨e', ⟨_, h2⟩ | ⟨t', ht', ha_or, hb⟩ | ⟨_, _, _, _, ha, _⟩⟩ :=
                  (hmem_edges _ _).mp hfwd
                · have := (hE_lt_n e').2; omega
                · have d1 := hdiv_edge (eqvE.symm e).1 t.2
                  have d2 := hdiv_edge e'.1 ht'
                  rw [hb] at d1
                  have he'_eq : e' = eqvE.symm e := Fin.ext (d2.symm.trans d1)
                  subst he'_eq; rw [he_eq]; dsimp only [edgeOfFin]; simp only [Sym2.mem_iff]
                  rcases ha_or with h1 | h2
                  · left; rw [← eqvV.apply_symm_apply u]; congr 1; exact Fin.ext h1
                  · right; rw [← eqvV.apply_symm_apply u]; congr 1; exact Fin.ext h2
                · have := (eqvV.symm u).2; omega
              · obtain ⟨e', ⟨h1, _⟩ | ⟨_, _, ha_or, _⟩ | ⟨_, _, _, _, _, hb⟩⟩ :=
                  (hmem_edges _ _).mp hbwd
                · have := hE_lt_n e'; omega
                · rcases ha_or with ha | ha <;> (have := hE_lt_n e'; omega)
                · have := (eqvV.symm u).2; omega
        | inr p =>
          rcases p with ⟨e, t⟩
          cases y' with
          | inl v =>
            dsimp only [invFun, attachEdgeCliques]
            have he_eq : e = edgeOfFin (eqvE.symm e) := (eqvE.apply_symm_apply e).symm
            constructor
            · intro hmem
              rw [he_eq] at hmem; dsimp only [edgeOfFin] at hmem; simp only [Sym2.mem_iff] at hmem
              refine ⟨by have := (eqvV.symm v).2; omega, Or.inr ((hmem_edges _ _).mpr
                ⟨eqvE.symm e, Or.inr (Or.inl ⟨t.1, t.2, ?_, rfl⟩)⟩)⟩
              rcases hmem with rfl | rfl
              · exact Or.inl (congrArg Fin.val (eqvV.symm_apply_apply _))
              · exact Or.inr (congrArg Fin.val (eqvV.symm_apply_apply _))
            · rintro ⟨_, hfwd | hbwd⟩
              · obtain ⟨e', ⟨h1, _⟩ | ⟨_, _, ha_or, _⟩ | ⟨_, _, _, _, _, hb⟩⟩ :=
                  (hmem_edges _ _).mp hfwd
                · have := hE_lt_n e'; omega
                · rcases ha_or with ha | ha <;> (have := hE_lt_n e'; omega)
                · have := (eqvV.symm v).2; omega
              · obtain ⟨e', ⟨_, h2⟩ | ⟨t', ht', ha_or, hb⟩ | ⟨_, _, _, _, ha, _⟩⟩ :=
                  (hmem_edges _ _).mp hbwd
                · have := (hE_lt_n e').2; omega
                · have d1 := hdiv_edge (eqvE.symm e).1 t.2
                  have d2 := hdiv_edge e'.1 ht'
                  rw [hb] at d1
                  have he'_eq : e' = eqvE.symm e := Fin.ext (d2.symm.trans d1)
                  subst he'_eq; rw [he_eq]; dsimp only [edgeOfFin]; simp only [Sym2.mem_iff]
                  rcases ha_or with h1 | h2
                  · left; rw [← eqvV.apply_symm_apply v]; congr 1; exact Fin.ext h1
                  · right; rw [← eqvV.apply_symm_apply v]; congr 1; exact Fin.ext h2
                · have := (eqvV.symm v).2; omega
          | inr q =>
            rcases q with ⟨e₂, t₂⟩
            dsimp only [invFun, attachEdgeCliques]
            constructor
            · rintro ⟨rfl, ht_ne⟩
              have ht_val : t.1 ≠ t₂.1 := Fin.val_ne_of_ne ht_ne
              refine ⟨by omega, ?_⟩
              rcases Nat.lt_or_gt_of_ne ht_val with hlt | hgt
              · exact Or.inl ((hmem_edges _ _).mpr ⟨eqvE.symm e,
                  Or.inr (Or.inr ⟨t.1, t₂.1, hlt, t₂.2, rfl, rfl⟩)⟩)
              · exact Or.inr ((hmem_edges _ _).mpr ⟨eqvE.symm e,
                  Or.inr (Or.inr ⟨t₂.1, t.1, hgt, t.2, rfl, rfl⟩)⟩)
            · rintro ⟨hne_num, hfwd | hbwd⟩
              · obtain ⟨e', ⟨h1, _⟩ | ⟨_, _, ha_or, _⟩ | ⟨s₁, s₂, hs12, hs2, ha, hb⟩⟩ :=
                  (hmem_edges _ _).mp hfwd
                · have := hE_lt_n e'; omega
                · rcases ha_or with ha | ha <;> (have := hE_lt_n e'; omega)
                · have d1 := hdiv_edge (eqvE.symm e).1 t.2
                  have d2 := hdiv_edge e'.1 (hs12.trans hs2)
                  rw [ha] at d1
                  have e1 := hdiv_edge (eqvE.symm e₂).1 t₂.2
                  have e2 := hdiv_edge e'.1 hs2
                  rw [hb] at e1
                  have hee : e = e₂ :=
                    eqvE.symm.injective (Fin.ext ((d1.symm.trans d2).trans (e2.symm.trans e1)))
                  refine ⟨hee, fun htt ↦ ?_⟩
                  subst hee htt; exact hne_num rfl
              · obtain ⟨e', ⟨h1, _⟩ | ⟨_, _, ha_or, _⟩ | ⟨s₁, s₂, hs12, hs2, ha, hb⟩⟩ :=
                  (hmem_edges _ _).mp hbwd
                · have := hE_lt_n e'; omega
                · rcases ha_or with ha | ha <;> (have := hE_lt_n e'; omega)
                · have e1 := hdiv_edge (eqvE.symm e₂).1 t₂.2
                  have e2 := hdiv_edge e'.1 (hs12.trans hs2)
                  rw [ha] at e1
                  have d1 := hdiv_edge (eqvE.symm e).1 t.2
                  have d2 := hdiv_edge e'.1 hs2
                  rw [hb] at d1
                  have hee : e = e₂ :=
                    eqvE.symm.injective (Fin.ext ((d1.symm.trans d2).trans (e2.symm.trans e1)))
                  refine ⟨hee, fun htt ↦ ?_⟩
                  subst hee htt; exact hne_num rfl }

private theorem minDegree_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.minDegree = H.minDegree := by
  classical
  have hdeg : ∀ u : V, G.degree u = H.degree (e u) := by
    intro u
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
      ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_)
      (fun a _ b _ h ↦ e.injective h) (fun w hw ↦ ?_)
    · exact (H.mem_neighborFinset _ _).mpr (e.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp hv))
    · refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [G.mem_neighborFinset, ← e.map_rel_iff, e.apply_symm_apply]
      exact (H.mem_neighborFinset _ _).mp hw
  by_cases hV : Nonempty V
  · have _ : Nonempty V := hV
    have _ : Nonempty W := ⟨e (Classical.arbitrary V)⟩
    obtain ⟨u₀, hu₀⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w₀, hw₀⟩ := H.exists_minimal_degree_vertex
    apply le_antisymm
    · rw [hw₀, ← e.apply_symm_apply w₀, ← hdeg]
      exact G.minDegree_le_degree _
    · rw [hu₀, hdeg u₀]
      exact H.minDegree_le_degree _
  · have _ : IsEmpty V := not_nonempty_iff.mp hV
    have _ : IsEmpty W := e.symm.isEmpty
    simp [_root_.SimpleGraph.minDegree]

private def pathThreeEncoded : Cslib.Complexity.Graph :=
  { vertices := [0, 1, 2], edges := [(0, 1), (1, 2)] }

/-- Total polynomial-time many-one reduction from `StableCutset` to `StableCutsetMinDeg c`
(`1 < c`, **Theorem 24**, `scsminimumdegreec.tex:10-20`). -/
def reduceToMinDeg (c : ℕ) (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let V := G.distinctVertices
  if decide (V.length < 2) then
    { vertices := [], edges := [] }
  else if V.any fun u ↦ !(V.any fun w ↦ G.adjBool u w) then
    attachEdgeCliquesGraph c pathThreeEncoded
  else
    attachEdgeCliquesGraph c G

/-- **Theorem 24 (Polynomial-Time Reduction `StableCutset ≤_p StableCutsetMinDeg c`)**
(`scsminimumdegreec.tex:10-20`): for every constant `c > 1`, `StableCutset` reduces in polynomial
time on multi-tape Turing machines to `StableCutsetMinDeg c`. -/
theorem polyTimeReducible_StableCutset_StableCutsetMinDeg (c : ℕ) (hc : 1 < c) :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encGraph Cslib.Complexity.encGraph
      StableCutset (StableCutsetMinDeg c) := by
  have hc2 : 2 ≤ c := hc
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hlen := (ComputableInPolyTime.length_list encNat).comp hV
  have hiso_bool : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        G.distinctVertices.any fun u ↦ !(G.distinctVertices.any fun w ↦ G.adjBool u w))
      Cslib.Complexity.encGraph encBool := by
    refine ComputableInPolyTime.anyWithInput hV (ComputableInPolyTime.bool_not.comp ?_)
    exact ComputableInPolyTime.anyWithInput (hV.comp (ComputableInPolyTime.fst _ _)) (by fun_prop)
  have hred_poly : ComputableInPolyTime (reduceToMinDeg c) Cslib.Complexity.encGraph
      Cslib.Complexity.encGraph := by
    unfold reduceToMinDeg
    have hlt2 : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ decide (G.distinctVertices.length < 2))
        Cslib.Complexity.encGraph encBool := by fun_prop
    exact hlt2.ite (.const ({ vertices := [], edges := [] } : Cslib.Complexity.Graph))
      (hiso_bool.ite (.const (attachEdgeCliquesGraph c pathThreeEncoded))
        (computableInPolyTime_attachEdgeCliquesGraph c))
  refine ⟨reduceToMinDeg c, hred_poly, fun G ↦ ?_⟩
  have hattach_spec : ∀ H : Cslib.Complexity.Graph,
      2 ≤ H.distinctVertices.length →
      (∀ u ∈ H.distinctVertices, ∃ w ∈ H.distinctVertices, H.adjBool u w = true) →
      (attachEdgeCliquesGraph c H ∈ StableCutsetMinDeg c ↔ H ∈ StableCutset) := by
    intro H hH2 hHno_iso
    rw [mem_StableCutsetMinDeg_iff, mem_StableCutset_iff, mem_StableCutset_iff]
    let iso := attachEdgeCliquesGraphIso c H
    have hscs_iff : PaperLib.SimpleGraph.HasStableCutset (attachEdgeCliquesGraph c H).induced ↔
        PaperLib.SimpleGraph.HasStableCutset H.induced :=
      (PaperLib.SimpleGraph.Iso.hasStableCutset_iff iso).symm.trans
        (hasStableCutset_attachEdgeCliques_iff H.induced c)
    have h0_lt : 0 < H.distinctVertices.length := by omega
    have _ : Nonempty {w // w ∈ H.vertices} :=
      ⟨⟨H.distinctVertices[0], H.mem_distinctVertices.mp (List.getElem_mem h0_lt)⟩⟩
    have hmin1 : 1 ≤ H.induced.minDegree := by
      obtain ⟨u_min, hu_min⟩ := H.induced.exists_minimal_degree_vertex
      rw [hu_min, ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨w, hwDV, hadjB⟩ := hHno_iso u_min.1 (H.mem_distinctVertices.mpr u_min.2)
      exact Finset.card_pos.mpr ⟨⟨w, H.mem_distinctVertices.mp hwDV⟩,
        (H.induced.mem_neighborFinset _ _).mpr ((H.adjBool_eq_true_iff _ _).mp hadjB)⟩
    have hmd_ge : c ≤ Graph.minDeg (attachEdgeCliquesGraph c H) := by
      change c ≤ (attachEdgeCliquesGraph c H).induced.minDegree
      rw [minDegree_of_iso iso]
      exact minDegree_attachEdgeCliques_ge H.induced hc2 hmin1
    exact ⟨fun ⟨_, h⟩ ↦ hscs_iff.mp h, fun h ↦ ⟨hmd_ge, hscs_iff.mpr h⟩⟩
  dsimp only [reduceToMinDeg]
  by_cases hlt2 : G.distinctVertices.length < 2
  · simp only [hlt2, decide_true, ↓reduceIte]
    have hsub : Subsingleton {w // w ∈ G.vertices} := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha := G.mem_distinctVertices.mpr a.2
      have hb := G.mem_distinctVertices.mpr b.2
      rcases h : G.distinctVertices with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · simp [h] at ha
      · simp only [h, List.mem_singleton] at ha hb; exact ha.trans hb.symm
      · simp [h] at hlt2
    have hnG : G ∉ StableCutset := by
      rw [mem_StableCutset_iff]
      exact @PaperLib.SimpleGraph.not_hasStableCutset_of_subsingleton _ _ hsub
    have hnEmpty : ({ vertices := [], edges := [] } : Cslib.Complexity.Graph) ∉
        StableCutsetMinDeg c := by
      rw [mem_StableCutsetMinDeg_iff]
      rintro ⟨hmd, _⟩
      have _ : IsEmpty {w // w ∈ ([] : List ℕ)} := ⟨fun w ↦ List.not_mem_nil w.2⟩
      have : ({ vertices := [], edges := [] } : Cslib.Complexity.Graph).induced.minDegree = 0 := by
        simp [_root_.SimpleGraph.minDegree]
      change c ≤ ({ vertices := [], edges := [] } : Cslib.Complexity.Graph).induced.minDegree at hmd
      omega
    exact iff_of_false hnG hnEmpty
  · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hge2 : 2 ≤ G.distinctVertices.length := by omega
    by_cases hiso : (G.distinctVertices.any fun u ↦
        !(G.distinctVertices.any fun w ↦ G.adjBool u w)) = true
    · rw [ite_eq_left hiso]
      have hG_yes : G ∈ StableCutset := by
        rw [mem_StableCutset_iff]
        simp only [List.any_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hiso
        obtain ⟨u, huDV, hno_w'⟩ := hiso
        let u' : {x // x ∈ G.vertices} := ⟨u, G.mem_distinctVertices.mp huDV⟩
        obtain ⟨v, hvDV, hvu⟩ : ∃ v ∈ G.distinctVertices, v ≠ u := by
          rcases h : G.distinctVertices with _ | ⟨a, _ | ⟨b, bs⟩⟩
          · simp [h] at hge2
          · simp [h] at hge2
          · have hnd := G.nodup_distinctVertices; rw [h] at hnd
            have hab : a ≠ b := fun heq ↦ (List.nodup_cons.mp hnd).1 (by simp [heq])
            by_cases hau : a = u
            · exact ⟨b, by simp, fun hbu ↦ hab (hau.trans hbu.symm)⟩
            · exact ⟨a, by simp, hau⟩
        let v' : {x // x ∈ G.vertices} := ⟨v, G.mem_distinctVertices.mp hvDV⟩
        refine ⟨∅, by simp, PaperLib.SimpleGraph.isCutset_iff_exists_separation.mpr ?_⟩
        refine ⟨{u'}, {x | x ≠ u'}, ⟨u', rfl⟩, ⟨v', fun h ↦ hvu (congrArg Subtype.val h)⟩,
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1, ?_, ?_⟩
        · ext x; simp [em]
        · intro a ha b _ hadj
          rw [Set.mem_singleton_iff] at ha; subst ha
          have hadjB := (G.adjBool_eq_true_iff u b.1).mpr hadj
          rw [hno_w' b.1 (G.mem_distinctVertices.mpr b.2)] at hadjB
          exact Bool.false_ne_true hadjB
      have hP3_yes : attachEdgeCliquesGraph c pathThreeEncoded ∈ StableCutsetMinDeg c := by
        refine (hattach_spec pathThreeEncoded (by decide) ?_).mpr ?_
        · intro u hu
          have hdv : pathThreeEncoded.distinctVertices = [0, 1, 2] := by decide
          rw [hdv] at hu ⊢
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        · rw [mem_StableCutset_iff]
          refine ⟨{⟨1, by decide⟩}, ?_, PaperLib.SimpleGraph.isCutset_iff_exists_separation.mpr ?_⟩
          · intro a ha b hb hab
            rw [Set.mem_singleton_iff] at ha hb
            exact (hab (ha.trans hb.symm)).elim
          · refine ⟨{⟨0, by decide⟩}, {⟨2, by decide⟩}, ⟨_, rfl⟩, ⟨_, rfl⟩,
              Set.disjoint_singleton.mpr
              (fun h ↦ absurd (congrArg Subtype.val h : (0 : ℕ) = 2) (by decide)),
              ?_, ?_⟩
            · ext ⟨x, hx⟩
              simp only [pathThreeEncoded, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> simp [Subtype.ext_iff]
            · intro a ha b hb hadj
              rw [Set.mem_singleton_iff] at ha hb; subst ha hb
              have : ¬ pathThreeEncoded.toSimpleGraph.Adj 0 2 := by
                simp [pathThreeEncoded, Cslib.Complexity.Graph.toSimpleGraph_adj]
              exact this hadj
      exact iff_of_true hG_yes hP3_yes
    · rw [ite_eq_right hiso]
      have hno_iso : ∀ u ∈ G.distinctVertices, ∃ w ∈ G.distinctVertices, G.adjBool u w = true := by
        intro u hu
        by_contra hno; push Not at hno
        apply hiso
        rw [List.any_eq_true]
        refine ⟨u, hu, ?_⟩
        rw [Bool.not_eq_true', List.any_eq_false]
        intro w hw htr
        exact hno w hw htr
      exact (hattach_spec G hge2 hno_iso).symm

/-! ## Part 3: Line-Graph Reduction and NP-Completeness of `StableCutset` & `StableCutsetMinDeg` -/

private def sharesEndpoint (e₁ e₂ : ℕ × ℕ) : Bool :=
  decide (e₁.1 = e₂.1) || decide (e₁.1 = e₂.2) || decide (e₁.2 = e₂.1) || decide (e₁.2 = e₂.2)

/-- Polynomial-time line-graph transformation on `Cslib.Complexity.Graph`. -/
def lineGraphGraph (H : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let E := canonIndexEdges H
  let m := E.length
  { vertices := List.range m
    edges :=
      (List.range m).flatMap fun a ↦
        (List.range m).flatMap fun b ↦
          if decide (a < b) && sharesEndpoint (E.getD a (0, 0)) (E.getD b (0, 0)) then
            [(a, b)]
          else [] }

private theorem computableInPolyTime_lineGraphGraph :
    ComputableInPolyTime lineGraphGraph Cslib.Complexity.encGraph Cslib.Complexity.encGraph := by
  have hE := computableInPolyTime_canonIndexEdges
  have hm : ComputableInPolyTime (fun H : Cslib.Complexity.Graph ↦ (canonIndexEdges H).length)
      Cslib.Complexity.encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE
  have hverts : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph ↦ List.range (canonIndexEdges H).length)
      Cslib.Complexity.encGraph (encList encNat) :=
    computableInPolyTime_natRangeList hm
  have hr : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph ↦ List.range (canonIndexEdges H).length)
      Cslib.Complexity.encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp hm
  have hH2 : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary)
      Cslib.Complexity.encGraph := by fun_prop
  have ha2 : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encUnary := by fun_prop
  have hb2 : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.2)
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encUnary := by fun_prop
  have hea : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ (canonIndexEdges p.1.1).getD p.1.2 (0, 0))
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary)
      (encPair encUnary encUnary) :=
    (ComputableInPolyTime.listGetD (encA := encPair encUnary encUnary)
      (encL := encList (encPair encUnary encUnary)) (0, 0)).comp ((hE.comp hH2).prod ha2)
  have heb : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ (canonIndexEdges p.1.1).getD p.2 (0, 0))
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary)
      (encPair encUnary encUnary) :=
    (ComputableInPolyTime.listGetD (encA := encPair encUnary encUnary)
      (encL := encList (encPair encUnary encUnary)) (0, 0)).comp ((hE.comp hH2).prod hb2)
  have hcond : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ decide (p.1.2 < p.2) &&
        sharesEndpoint ((canonIndexEdges p.1.1).getD p.1.2 (0, 0))
          ((canonIndexEdges p.1.1).getD p.2 (0, 0)))
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encBool := by
    have hea1 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ ((canonIndexEdges p.1.1).getD p.1.2 (0, 0)).1)
        (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.fst encUnary encUnary).comp hea)
    have hea2 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ ((canonIndexEdges p.1.1).getD p.1.2 (0, 0)).2)
        (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encUnary encUnary).comp hea)
    have heb1 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ ((canonIndexEdges p.1.1).getD p.2 (0, 0)).1)
        (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.fst encUnary encUnary).comp heb)
    have heb2 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ ((canonIndexEdges p.1.1).getD p.2 (0, 0)).2)
        (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encUnary encUnary).comp heb)
    have hsh : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          sharesEndpoint ((canonIndexEdges p.1.1).getD p.1.2 (0, 0))
            ((canonIndexEdges p.1.1).getD p.2 (0, 0)))
        (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encBool := by
      unfold sharesEndpoint; fun_prop
    have hab : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ decide (p.1.2 < p.2))
        (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encBool := by fun_prop
    fun_prop
  have ha_bin : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ha2
  have hb_bin : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.2)
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hb2
  have hbody : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
        if decide (p.1.2 < p.2) &&
            sharesEndpoint ((canonIndexEdges p.1.1).getD p.1.2 (0, 0))
              ((canonIndexEdges p.1.1).getD p.2 (0, 0)) then
          [(p.1.2, p.2)]
        else ([] : List (ℕ × ℕ)))
      (encPair (encPair Cslib.Complexity.encGraph encUnary) encUnary)
      (encList (encPair encNat encNat)) :=
    hcond.ite (by fun_prop) (.const [])
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        (List.range (canonIndexEdges p.1).length).flatMap fun b ↦
          if decide (p.2 < b) &&
              sharesEndpoint ((canonIndexEdges p.1).getD p.2 (0, 0))
                ((canonIndexEdges p.1).getD b (0, 0)) then
            [(p.2, b)]
          else [])
      (encPair Cslib.Complexity.encGraph encUnary) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput
      (hr.comp (ComputableInPolyTime.fst Cslib.Complexity.encGraph encUnary)) hbody
  have hedges : ComputableInPolyTime (fun H : Cslib.Complexity.Graph ↦ (lineGraphGraph H).edges)
      Cslib.Complexity.encGraph (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hr hinner
  have : lineGraphGraph = fun H ↦ Cslib.Complexity.Graph.mk
      (List.range (canonIndexEdges H).length) (lineGraphGraph H).edges := funext fun _ ↦ rfl
  rw [this]; fun_prop

theorem mem_StableCutset_lineGraphGraph_iff_of_minDeg_two (H : Cslib.Complexity.Graph)
    (hmin : 2 ≤ H.induced.minDegree) :
    lineGraphGraph H ∈ StableCutset ↔ H ∈ MatchingCut := by
  classical
  let n := H.distinctVertices.length
  let E := canonIndexEdges H
  let m := E.length
  let eqvV : Fin n ≃ {v // v ∈ H.vertices} := H.vertexEquiv
  have hE_edge : ∀ k : Fin m,
      (E[k.1]).1 < (E[k.1]).2 ∧ (E[k.1]).2 < n ∧
        H.induced.Adj (eqvV ⟨(E[k.1]).1,
          ((mem_canonIndexEdges_iff H E[k.1]).mp (List.getElem_mem k.2)).1.trans
            ((mem_canonIndexEdges_iff H E[k.1]).mp (List.getElem_mem k.2)).2.1⟩)
          (eqvV ⟨(E[k.1]).2,
            ((mem_canonIndexEdges_iff H E[k.1]).mp (List.getElem_mem k.2)).2.1⟩) := by
    intro k
    obtain ⟨h12, h2n, hadjB⟩ := (mem_canonIndexEdges_iff H E[k.1]).mp (List.getElem_mem k.2)
    refine ⟨h12, h2n, ?_⟩
    rw [Cslib.Complexity.Graph.induced_adj, H.vertexEquiv_apply, H.vertexEquiv_apply]
    exact (H.adjBool_eq_true_iff _ _).mp hadjB
  let edgeOfFin (k : Fin m) : H.induced.edgeSet :=
    ⟨s(eqvV ⟨(E[k.1]).1, (hE_edge k).1.trans (hE_edge k).2.1⟩, eqvV ⟨(E[k.1]).2, (hE_edge k).2.1⟩),
      H.induced.mem_edgeSet.mpr (hE_edge k).2.2⟩
  have hedgeOfFin_bij : Function.Bijective edgeOfFin := by
    have hnodup := nodup_canonIndexEdges H
    refine ⟨fun a b hab ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := congrArg Fin.val (eqvV.injective h1)
        have e2 := congrArg Fin.val (eqvV.injective h2)
        exact Fin.ext ((hnodup.getElem_inj_iff (hi := a.2) (hj := b.2)).mp (Prod.ext e1 e2))
      · have e1 := congrArg Fin.val (eqvV.injective h1)
        have e2 := congrArg Fin.val (eqvV.injective h2)
        have ha12 := (hE_edge a).1; have hb12 := (hE_edge b).1
        dsimp only at e1 e2; omega
    · induction s using Sym2.ind with
      | _ u w =>
        have hadj : H.induced.Adj u w := H.induced.mem_edgeSet.mp hs
        let iu := eqvV.symm u; let iw := eqvV.symm w
        have hiu_ne : iu.1 ≠ iw.1 := fun h ↦
          H.induced.ne_of_adj hadj (eqvV.symm.injective (Fin.ext h))
        let i := min iu.1 iw.1; let j := max iu.1 iw.1
        have hij : i < j := by dsimp only [i, j]; omega
        have hjn : j < n := max_lt iu.2 iw.2
        have hadjB : H.adjBool (H.distinctVertices.getD i 0) (H.distinctVertices.getD j 0) =
            true := by
          rw [H.adjBool_eq_true_iff]
          rcases Nat.lt_or_gt_of_ne hiu_ne with hlt | hgt
          · have hu_v := H.vertexEquiv_apply iu; rw [eqvV.apply_symm_apply] at hu_v
            have hw_v := H.vertexEquiv_apply iw; rw [eqvV.apply_symm_apply] at hw_v
            rw [show i = iu.1 from Nat.min_eq_left hlt.le,
              show j = iw.1 from Nat.max_eq_right hlt.le, ← hu_v, ← hw_v]; exact hadj
          · have hu_v := H.vertexEquiv_apply iu; rw [eqvV.apply_symm_apply] at hu_v
            have hw_v := H.vertexEquiv_apply iw; rw [eqvV.apply_symm_apply] at hw_v
            rw [show i = iw.1 from Nat.min_eq_right hgt.le,
              show j = iu.1 from Nat.max_eq_left hgt.le, ← hw_v, ← hu_v]; exact hadj.symm
        have hmemE : (i, j) ∈ E := (mem_canonIndexEdges_iff H (i, j)).mpr ⟨hij, hjn, hadjB⟩
        let idx := E.idxOf (i, j)
        have hidx : idx < m := List.idxOf_lt_length_iff.mpr hmemE
        have hget : E[idx] = (i, j) := List.getElem_idxOf hidx
        refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
        dsimp only [edgeOfFin]
        rcases Nat.lt_or_gt_of_ne hiu_ne with hlt | hgt
        · have e1 : (⟨(E[idx]).1, (hE_edge ⟨idx, hidx⟩).1.trans (hE_edge ⟨idx, hidx⟩).2.1⟩ :
              Fin n) = iu := Fin.ext (by dsimp only; rw [hget]; exact Nat.min_eq_left hlt.le)
          have e2 : (⟨(E[idx]).2, (hE_edge ⟨idx, hidx⟩).2.1⟩ : Fin n) = iw :=
            Fin.ext (by dsimp only; rw [hget]; exact Nat.max_eq_right hlt.le)
          exact congrArg₂ (fun x y ↦ s(x, y))
            ((congrArg eqvV e1).trans (eqvV.apply_symm_apply u))
            ((congrArg eqvV e2).trans (eqvV.apply_symm_apply w))
        · have e1 : (⟨(E[idx]).1, (hE_edge ⟨idx, hidx⟩).1.trans (hE_edge ⟨idx, hidx⟩).2.1⟩ :
              Fin n) = iw := Fin.ext (by dsimp only; rw [hget]; exact Nat.min_eq_right hgt.le)
          have e2 : (⟨(E[idx]).2, (hE_edge ⟨idx, hidx⟩).2.1⟩ : Fin n) = iu :=
            Fin.ext (by dsimp only; rw [hget]; exact Nat.max_eq_left hgt.le)
          exact (congrArg₂ (fun x y ↦ s(x, y))
            ((congrArg eqvV e1).trans (eqvV.apply_symm_apply w))
            ((congrArg eqvV e2).trans (eqvV.apply_symm_apply u))).trans Sym2.eq_swap
  let eqvLG : {a // a ∈ (lineGraphGraph H).vertices} ≃ H.induced.edgeSet :=
    ({ toFun := fun a ↦ ⟨a.1, List.mem_range.mp a.2⟩
       invFun := fun k ↦ ⟨k.1, List.mem_range.mpr k.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } : {a // a ∈ (lineGraphGraph H).vertices} ≃ Fin m).trans
      (Equiv.ofBijective edgeOfFin hedgeOfFin_bij)
  let isoLG : (lineGraphGraph H).induced ≃g H.induced.lineGraph :=
    { toEquiv := eqvLG
      map_rel_iff' := by
        intro x y
        have hx : x.1 < m := List.mem_range.mp x.2
        have hy : y.1 < m := List.mem_range.mp y.2
        rw [_root_.SimpleGraph.lineGraph_adj_iff_exists, Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.toSimpleGraph_adj]
        have hne_iff : eqvLG x ≠ eqvLG y ↔ x.1 ≠ y.1 :=
          ⟨fun h hval ↦ h (congrArg eqvLG (Subtype.ext hval)),
           fun h heq ↦ h (congrArg Subtype.val (eqvLG.injective heq))⟩
        have hmem_e : ∀ (a b : ℕ) (ha : a < E.length) (hb : b < E.length),
            (a, b) ∈ (lineGraphGraph H).edges ↔
              a < b ∧ sharesEndpoint (E[a]'ha) (E[b]'hb) = true := by
          intro a b ha hb
          simp only [lineGraphGraph, List.mem_flatMap, List.mem_range]
          constructor
          · rintro ⟨a', ha', b', hb', hm⟩
            split_ifs at hm with hc
            · simp only [List.mem_singleton, Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              rw [list_getD_eq_getElem _ _ ha, list_getD_eq_getElem _ _ hb] at hc
              exact hc
            · simp at hm
          · rintro ⟨hab, hsh⟩
            refine ⟨a, ha, b, hb, ?_⟩
            rw [list_getD_eq_getElem _ _ ha, list_getD_eq_getElem _ _ hb]
            simp [hab, hsh]
        have hsh_iff : sharesEndpoint E[x.1] E[y.1] = true ↔
            ∃ v, v ∈ ((eqvLG x).1 : Sym2 _) ∧ v ∈ ((eqvLG y).1 : Sym2 _) := by
          dsimp only [sharesEndpoint, eqvLG, Equiv.trans_apply, Equiv.coe_fn_mk,
            Equiv.ofBijective_apply, edgeOfFin]
          simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]
          constructor
          · rintro (h | h | h | h)
            · exact ⟨eqvV ⟨(E[x.1]).1, (hE_edge ⟨x.1, hx⟩).1.trans (hE_edge ⟨x.1, hx⟩).2.1⟩,
                Sym2.mem_mk_left _ _, Sym2.mem_iff.mpr (Or.inl (congrArg eqvV (Fin.ext h)))⟩
            · exact ⟨eqvV ⟨(E[x.1]).1, (hE_edge ⟨x.1, hx⟩).1.trans (hE_edge ⟨x.1, hx⟩).2.1⟩,
                Sym2.mem_mk_left _ _, Sym2.mem_iff.mpr (Or.inr (congrArg eqvV (Fin.ext h)))⟩
            · exact ⟨eqvV ⟨(E[x.1]).2, (hE_edge ⟨x.1, hx⟩).2.1⟩,
                Sym2.mem_mk_right _ _, Sym2.mem_iff.mpr (Or.inl (congrArg eqvV (Fin.ext h)))⟩
            · exact ⟨eqvV ⟨(E[x.1]).2, (hE_edge ⟨x.1, hx⟩).2.1⟩,
                Sym2.mem_mk_right _ _, Sym2.mem_iff.mpr (Or.inr (congrArg eqvV (Fin.ext h)))⟩
          · rintro ⟨v, hvx, hvy⟩
            simp only [Sym2.mem_iff] at hvx hvy
            rcases hvx with rfl | rfl <;> rcases hvy with heq | heq
            · exact Or.inl (congrArg Fin.val (eqvV.injective heq))
            · exact Or.inr (Or.inl (congrArg Fin.val (eqvV.injective heq)))
            · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val (eqvV.injective heq))))
            · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val (eqvV.injective heq))))
        rw [hne_iff, hmem_e x.1 y.1 hx hy, hmem_e y.1 x.1 hy hx]
        have hsh_symm : (sharesEndpoint E[y.1] E[x.1] = true) ↔
            (sharesEndpoint E[x.1] E[y.1] = true) := by
          dsimp only [sharesEndpoint]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor <;> rintro (((h | h) | h) | h)
          · exact Or.inl (Or.inl (Or.inl h.symm))
          · exact Or.inl (Or.inr h.symm)
          · exact Or.inl (Or.inl (Or.inr h.symm))
          · exact Or.inr h.symm
          · exact Or.inl (Or.inl (Or.inl h.symm))
          · exact Or.inl (Or.inr h.symm)
          · exact Or.inl (Or.inl (Or.inr h.symm))
          · exact Or.inr h.symm
        rw [hsh_symm, hsh_iff]
        constructor
        · rintro ⟨hne, hex⟩
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨hne, Or.inl ⟨hlt, hex⟩⟩
          · exact ⟨hne, Or.inr ⟨hgt, hex⟩⟩
        · rintro ⟨hne, ⟨_, hex⟩ | ⟨_, hex⟩⟩ <;> exact ⟨hne, hex⟩ }
  have hdeg2_H : ∀ u : {w // w ∈ H.vertices},
      ∃ v₁ v₂, v₁ ≠ v₂ ∧ H.induced.Adj u v₁ ∧ H.induced.Adj u v₂ := by
    intro u
    have hdu : 1 < (H.induced.neighborFinset u).card := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]
      have := H.induced.minDegree_le_degree u; omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hdu
    exact ⟨v₁, v₂, hne, (H.induced.mem_neighborFinset u v₁).mp hv₁,
      (H.induced.mem_neighborFinset u v₂).mp hv₂⟩
  rw [mem_StableCutset_iff, mem_MatchingCut_iff,
    ← PaperLib.SimpleGraph.Iso.hasStableCutset_iff isoLG,
    PaperLib.SimpleGraph.lineGraph_hasStableCutset_iff_hasMatchingCut hdeg2_H]

/-- Total polynomial-time Chvátal reduction from `PositiveOneInExactThreeSAT` to `StableCutset`
via `lineGraphGraph ∘ chvatalCore`. -/
def chvatalToStableCutset (φ : CNF ℕ) : Cslib.Complexity.Graph :=
  if Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ then
    if φ.isEmpty then
      pathThreeEncoded
    else
      lineGraphGraph (chvatalCore φ)
  else
    { vertices := [], edges := [] }

theorem polyTimeReducible_PositiveOneInExactThreeSAT_StableCutset :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encCNF Cslib.Complexity.encGraph
      Cslib.Complexity.PositiveOneInExactThreeSAT StableCutset := by
  have hsyn_poly : ComputableInPolyTime Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck
      Cslib.Complexity.encCNF encBool := by
    unfold Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck
    refine ComputableInPolyTime.bool_and' ?_
      Cslib.Complexity.OneSAT.computableInPolyTime_positiveCheck
    unfold Cslib.Complexity.encCNF
    exact ComputableInPolyTime.allWithInput .id'
      (Cslib.Complexity.OneSAT.computableInPolyTime_exactClauseCheck.comp
        (ComputableInPolyTime.snd _ _))
  have hemp_poly : ComputableInPolyTime (List.isEmpty (α := Clause ℕ))
      Cslib.Complexity.encCNF encBool := by
    unfold Cslib.Complexity.encCNF; fun_prop
  have hpoly : ComputableInPolyTime chvatalToStableCutset
      Cslib.Complexity.encCNF Cslib.Complexity.encGraph := by
    unfold chvatalToStableCutset
    exact hsyn_poly.ite
      (hemp_poly.ite (.const pathThreeEncoded)
        (computableInPolyTime_lineGraphGraph.comp computableInPolyTime_chvatalCore))
      (.const ({ vertices := [], edges := [] } : Cslib.Complexity.Graph))
  refine ⟨chvatalToStableCutset, hpoly, fun φ ↦ ?_⟩
  have hmem_iff : φ ∈ Cslib.Complexity.PositiveOneInExactThreeSAT ↔
      Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ = true ∧ φ.OneSatisfiable := by
    simp [Cslib.Complexity.PositiveOneInExactThreeSAT,
      Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck_iff, and_assoc]
  rw [hmem_iff]
  dsimp only [chvatalToStableCutset]
  by_cases hsyn : Cslib.Complexity.PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceIte, true_and]
    by_cases hemp : φ.isEmpty = true
    · rw [ite_eq_left hemp]
      have hφ_nil : φ = [] := List.isEmpty_iff.mp hemp
      subst hφ_nil
      have hone : CNF.OneSatisfiable ([] : CNF ℕ) := ⟨fun _ ↦ false, rfl⟩
      have hP3 : pathThreeEncoded ∈ StableCutset := by
        rw [mem_StableCutset_iff]
        refine ⟨{⟨1, by decide⟩}, ?_, PaperLib.SimpleGraph.isCutset_iff_exists_separation.mpr ?_⟩
        · intro a ha b hb hab
          rw [Set.mem_singleton_iff] at ha hb
          exact (hab (ha.trans hb.symm)).elim
        · refine ⟨{⟨0, by decide⟩}, {⟨2, by decide⟩}, ⟨_, rfl⟩, ⟨_, rfl⟩,
            Set.disjoint_singleton.mpr
              (fun h ↦ absurd (congrArg Subtype.val h : (0 : ℕ) = 2) (by decide)),
            ?_, ?_⟩
          · ext ⟨x, hx⟩
            simp only [pathThreeEncoded, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> simp [Subtype.ext_iff]
          · intro a ha b hb hadj
            rw [Set.mem_singleton_iff] at ha hb; subst ha hb
            have : ¬ pathThreeEncoded.toSimpleGraph.Adj 0 2 := by
              simp [pathThreeEncoded, Cslib.Complexity.Graph.toSimpleGraph_adj]
            exact this hadj
      exact iff_of_true hone hP3
    · rw [ite_eq_right hemp]
      have hm_pos : 1 ≤ φ.length := by
        rcases φ with _ | ⟨_, _⟩
        · simp at hemp
        · simp
      obtain ⟨hmin2, hmc_iff⟩ := chvatalCore_spec hsyn hm_pos
      rw [mem_StableCutset_lineGraphGraph_iff_of_minDeg_two _ hmin2, hmc_iff]
  · rw [ite_eq_right hsyn]
    have hnot : ({ vertices := [], edges := [] } : Cslib.Complexity.Graph) ∉ StableCutset := by
      rw [mem_StableCutset_iff]
      have hsub : Subsingleton {w // w ∈ ([] : List ℕ)} := ⟨fun a _ ↦ (List.not_mem_nil a.2).elim⟩
      exact @PaperLib.SimpleGraph.not_hasStableCutset_of_subsingleton _ _ hsub
    exact iff_of_false (fun h ↦ hsyn h.1) hnot

/-- `StableCutset` is `NP`-complete on multi-tape Turing machines (Chvátal 1984). -/
theorem StableCutset_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encGraph StableCutset :=
  ⟨StableCutset_mem_NP,
    Cslib.Complexity.PositiveOneInExactThreeSAT_npHard.trans
      polyTimeReducible_PositiveOneInExactThreeSAT_StableCutset⟩

/-- `StableCutsetMinDeg c` belongs to `NP` for every `c : ℕ`. -/
theorem StableCutsetMinDeg_mem_NP (c : ℕ) :
    StableCutsetMinDeg c ∈ Cslib.Complexity.NP Cslib.Complexity.encGraph := by
  let guard (G : Cslib.Complexity.Graph) : Bool :=
    let V := G.distinctVertices
    if c = 0 then true
    else decide (1 ≤ V.length) && V.all fun u ↦ decide (c ≤ V.countP fun w ↦ G.adjBool u w)
  have hguard_poly : ComputableInPolyTime guard Cslib.Complexity.encGraph encBool := by
    have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
    have hlen := (ComputableInPolyTime.length_list encNat).comp hV
    have hdeg : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          p.1.distinctVertices.countP fun w ↦ p.1.adjBool p.2 w)
        (encPair Cslib.Complexity.encGraph encNat) encUnary :=
      ComputableInPolyTime.countPWithInput (hV.comp (ComputableInPolyTime.fst _ _)) (by fun_prop)
    dsimp only [guard]
    split_ifs
    · exact .const true
    · exact ComputableInPolyTime.bool_and' (by fun_prop)
        (ComputableInPolyTime.allWithInput hV (by fun_prop))
  have hguard_iff : ∀ G : Cslib.Complexity.Graph,
      G ∈ StableCutsetMinDeg c ↔ guard G = true ∧ G ∈ StableCutset := by
    intro G
    rw [mem_StableCutsetMinDeg_iff]
    refine and_congr_left' ?_
    dsimp only [guard]
    split_ifs with h0
    · subst h0; simp
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      have hdeg_eq : ∀ (u : ℕ) (hu : u ∈ G.distinctVertices),
          (G.distinctVertices.countP fun w ↦ G.adjBool u w) =
            G.induced.degree ⟨u, G.mem_distinctVertices.mp hu⟩ := by
        intro u hu
        let u' : {w // w ∈ G.vertices} := ⟨u, G.mem_distinctVertices.mp hu⟩
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
        have hcard_map : (G.induced.neighborFinset u').card =
            ((G.induced.neighborFinset u').map (Function.Embedding.subtype _)).card :=
          (Finset.card_map _).symm
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hcard_map]
        congr 1; ext w
        simp only [List.mem_toFinset, List.mem_filter, G.mem_distinctVertices,
          G.adjBool_eq_true_iff, Finset.mem_map, Function.Embedding.coe_subtype,
          _root_.SimpleGraph.mem_neighborFinset, Cslib.Complexity.Graph.induced_adj]
        exact ⟨fun ⟨hwV, hadj⟩ ↦ ⟨⟨w, hwV⟩, hadj, rfl⟩,
          fun ⟨⟨w', hw'V⟩, hadj, heq⟩ ↦ by subst heq; exact ⟨hw'V, hadj⟩⟩
      change c ≤ G.induced.minDegree ↔
        (1 ≤ G.distinctVertices.length ∧
          ∀ u ∈ G.distinctVertices, c ≤ G.distinctVertices.countP fun w ↦ G.adjBool u w)
      by_cases hV : G.distinctVertices = []
      · have hmd0 : G.induced.minDegree = 0 := by
          have _ : IsEmpty {w // w ∈ G.vertices} :=
            ⟨fun w ↦ List.not_mem_nil (hV ▸ G.mem_distinctVertices.mpr w.2)⟩
          simp [_root_.SimpleGraph.minDegree]
        simp [hV, hmd0, h0]
      · have h1 : 1 ≤ G.distinctVertices.length :=
          Nat.pos_iff_ne_zero.mpr (List.length_pos_iff_ne_nil.mpr hV |>.ne')
        simp only [h1, true_and]
        obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil G.distinctVertices hV
        have _ : Nonempty {w // w ∈ G.vertices} := ⟨⟨u₀, G.mem_distinctVertices.mp hu₀⟩⟩
        obtain ⟨v_min, hv_min⟩ := G.induced.exists_minimal_degree_vertex
        constructor
        · intro hle u hu
          rw [hdeg_eq u hu]; exact hle.trans (G.induced.minDegree_le_degree _)
        · intro hall
          have hv_DV : v_min.1 ∈ G.distinctVertices := G.mem_distinctVertices.mpr v_min.2
          have := hall v_min.1 hv_DV
          rwa [hdeg_eq v_min.1 hv_DV, ← hv_min] at this
  exact Cslib.Complexity.mem_NP_of_guard hguard_poly StableCutset_mem_NP hguard_iff

/-- **Theorem 24** (`scsminimumdegreec.tex:6-8`): `StableCutset` remains `NP`-complete when
restricted to graphs with minimum degree `c`, for every constant `c > 1`. -/
theorem StableCutsetMinDeg_npComplete (c : ℕ) (hc : 1 < c) :
    Cslib.Complexity.NPComplete Cslib.Complexity.encGraph (StableCutsetMinDeg c) :=
  ⟨StableCutsetMinDeg_mem_NP c,
    StableCutset_npComplete.2.trans (polyTimeReducible_StableCutset_StableCutsetMinDeg c hc)⟩

end Papers.arxiv_2510_09432
