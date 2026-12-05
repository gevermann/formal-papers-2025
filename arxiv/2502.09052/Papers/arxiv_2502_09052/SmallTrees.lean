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
public import Papers.arxiv_2502_09052.GeneralBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite and Connected Bipartite Turán Numbers for Small Trees

This module formalizes Proposition 5 and Theorem 6 (1)
of Caro, Patkós, and Tuza (`arXiv:2502.09052`), determining $\mathrm{ex}_{\mathrm{b}}(n, T)$ and
$\mathrm{ex}_{\mathrm{b,c}}(n, T)$ (together with extremal uniqueness characterizations) for stars
$K_{1, d+1}$, star-plus-leaf spiders $S_{2, d*1}$, paths $P_3, P_4$, and the $6$-vertex spider
$S_{3,1,1}$, proved under standard Lean axioms. Remaining parts of Theorem 6 and Theorem 7 live in
`SmallTreesExt` and `SmallTreesConnected`.

## Main declarations

- `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_starGraph`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_starGraph`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_spiderStarLeaf`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_spiderStarLeaf`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_pathGraph_three`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_pathGraph_four`,
  `Papers.arxiv_2502_09052.not_exists_connected_spanning_pathGraph_three_free`,
  `Papers.arxiv_2502_09052.not_exists_connected_spanning_pathGraph_four_free`:
  Proposition 5.
- `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_spiderLongStarLeaf_two_le`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_spiderLongStarLeaf_two_eq_iff`,
  `Papers.arxiv_2502_09052.extremal_spiderLongStarLeaf_two_iso_blockCompleteBipartiteGraph`:
  Theorem 6 (1).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.2 &
Section 3:
- Proposition 5: stars and $S_{2, d*1}$ ($d \ge 2$), and $P_3, P_4$ ($d = 1$).
- Theorem 6 (1): $\mathrm{ex}_{\mathrm{b}}(n, S_{3,1,1}) \le 3n$ with
  equality iff $3 \mid n$ and unique extremal graph $\frac{n}{3} K_{3,3}$.

## Formalization Notes

None for the results in this module.
-/

public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Embedding, Bipartition, Degree, and Symmetry Helpers -/

section SmallTreeHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_iso_bipartite_of_equiv {W : Type*} {F : SimpleGraph W} {p q : ℕ}
    (ψ : W ≃ Fin p ⊕ Fin q) (h_bip : ∀ u v, F.Adj u v → (ψ u).isLeft ≠ (ψ v).isLeft) :
    ∃ F' : SimpleGraph (Fin p ⊕ Fin q), Nonempty (F ≃g F') ∧
      (F.Connected → F'.Connected) ∧ F' ≤ completeBipartiteGraph (Fin p) (Fin q) := by
  refine ⟨F.map ψ.toEmbedding, ⟨Iso.map ψ F⟩,
    fun hc ↦ (Iso.map ψ F).connected_iff.mp hc, fun u v hadj ↦ ?_⟩
  obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj
  have hne := h_bip a b hab
  rcases h1 : ψ a with _ | _ <;> rcases h2 : ψ b with _ | _ <;> simp_all

private lemma bipartite_side_ne {V₁ V₂ : Type*} {H : SimpleGraph (V₁ ⊕ V₂)}
    (h_le : H ≤ completeBipartiteGraph V₁ V₂) {x y : V₁ ⊕ V₂} (hadj : H.Adj x y) :
    x.isLeft ≠ y.isLeft := by
  have h1 := h_le hadj; rcases x with _ | _ <;> rcases y with _ | _ <;> simp at h1 ⊢

private lemma bipartite_side_eq_of_adj_adj {V₁ V₂ : Type*} {H : SimpleGraph (V₁ ⊕ V₂)}
    (h_le : H ≤ completeBipartiteGraph V₁ V₂) {x y z : V₁ ⊕ V₂}
    (hxy : H.Adj x y) (hyz : H.Adj y z) : x.isLeft = z.isLeft := by
  have h1 := bipartite_side_ne h_le hxy; have h2 := bipartite_side_ne h_le hyz
  cases hx : x.isLeft <;> cases hy : y.isLeft <;> cases hz : z.isLeft <;> simp_all

private lemma exists_neighbor_ne_of_two_le_degree [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : 2 ≤ G.degree v) (u : V) : ∃ w, G.Adj v w ∧ w ≠ u := by
  classical
  rw [← card_neighborFinset_eq_degree] at hv
  have hsd := Finset.le_card_sdiff {u} (G.neighborFinset v)
  rw [Finset.card_singleton] at hsd
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset v \ {u}))
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hw; exact ⟨w, hw⟩

private lemma exists_neighbor_ne_pair_of_three_le_degree [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : 3 ≤ G.degree v) (u₁ u₂ : V) : ∃ w, G.Adj v w ∧ w ≠ u₁ ∧ w ≠ u₂ := by
  classical
  rw [← card_neighborFinset_eq_degree] at hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < #(G.neighborFinset v \ {u₁, u₂}) by
    have := Finset.le_card_sdiff {u₁, u₂} (G.neighborFinset v)
    have : #({u₁, u₂} : Finset V) ≤ 2 := Finset.card_insert_le _ _; omega)
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨w, hw⟩

private lemma eq_of_degree_eq_one_of_adj [Fintype V] [DecidableRel G.Adj]
    {z u w : V} (hd : G.degree z = 1) (hu : G.Adj z u) (hw : G.Adj z w) : u = w := by
  classical
  rw [← card_neighborFinset_eq_degree] at hd; by_contra hne
  have hc := Finset.card_le_card (show ({u, w} : Finset V) ⊆ G.neighborFinset z by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [mem_neighborFinset, hu, hw])
  rw [Finset.card_pair hne] at hc; omega

private lemma card_filter_not_fin (n : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    #(univ.filter fun i : Fin n ↦ ¬ P i) = n - #(univ.filter P) := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) P
  simp only [card_univ, Fintype.card_fin] at h; omega

private lemma sum_degree_inl_le_sum_degree_inr_of_mapsTo {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {A B : Finset (Fin n)} (hmap : ∀ i ∈ A, ∀ j, G.Adj (.inl i) (.inr j) → j ∈ B) :
    ∑ i ∈ A, G.degree (.inl i) ≤ ∑ j ∈ B, G.degree (.inr j) := by
  simp_rw [← card_neighborFinset_eq_degree]
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun p : Σ _ : Fin n, Fin n ⊕ Fin n ↦ ⟨match p.2 with | .inl _ => p.1 | .inr j => j, .inl p.1⟩)
    (fun ⟨i, x⟩ hp ↦ ?_) (fun ⟨i₁, x₁⟩ hp₁ ⟨i₂, x₂⟩ hp₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_sigma, mem_neighborFinset] at hp ⊢
    have hcb := h_le hp.2; rcases x with _ | j <;> simp at hcb
    exact ⟨hmap i hp.1 j hp.2, hp.2.symm⟩
  · simp only [Finset.mem_coe, Finset.mem_sigma, mem_neighborFinset] at hp₁ hp₂
    have h1 := h_le hp₁.2; have h2 := h_le hp₂.2
    rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂ <;> simp at h1 h2
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨hj, hi⟩ := heq; cases hi; subst hj; rfl

private lemma nodup_bipartite_2_4 {V₁ V₂ : Type*} {a₁ a₂ : V₁} {b₁ b₂ b₃ b₄ : V₂}
    (ha : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb14 : b₁ ≠ b₄)
    (hb23 : b₂ ≠ b₃) (hb24 : b₂ ≠ b₄) (hb34 : b₃ ≠ b₄) :
    [(.inl a₁ : V₁ ⊕ V₂), .inr b₁, .inl a₂, .inr b₂, .inr b₃, .inr b₄].Nodup := by
  simp [ha, hb12, hb13, hb14, hb23, hb24, hb34]

private lemma pathGraph_isContained_of_list {k : ℕ} (f : Fin k → V)
    (hinj : Function.Injective f) (hadj : ∀ i : ℕ, (hi : i + 1 < k) →
      G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) : pathGraph k ⊑ G := by
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  rw [pathGraph_adj] at hab
  rcases hab with h | h
  · have hlt : a.1 + 1 < k := h ▸ b.2
    exact (Fin.ext h : (⟨a.1 + 1, hlt⟩ : Fin k) = b) ▸ hadj a.1 hlt
  · have hlt : b.1 + 1 < k := h ▸ a.2
    exact (Fin.ext h : (⟨b.1 + 1, hlt⟩ : Fin k) = a) ▸ (hadj b.1 hlt).symm

private lemma spiderStarLeaf_isContained {d : ℕ} {c a b : V} {s : Fin d → V}
    (hca : G.Adj c a) (hab : G.Adj a b) (hcs : ∀ i, G.Adj c (s i))
    (hcb : c ≠ b) (has : ∀ i, a ≠ s i) (hbs : ∀ i, b ≠ s i) (hsinj : Function.Injective s) :
    spiderStarLeaf d ⊑ G := by
  have hca' := G.ne_of_adj hca; have hcs' : ∀ i, c ≠ s i := fun i ↦ G.ne_of_adj (hcs i)
  let φ : Option (Σ i : Fin (d + 1), Fin (Fin.cases 2 (fun _ : Fin d ↦ 1) i)) → V
    | none => c
    | some ⟨i, r⟩ => Fin.cases (fun r : Fin 2 ↦ if r.1 = 0 then a else b) (fun j _ ↦ s j) i r
  refine ⟨⟨⟨φ, fun {u v} hadj ↦ ?_⟩, fun u v h ↦ ?_⟩⟩
  · rcases u with _ | ⟨⟨_ | j₁, hi₁⟩, r₁⟩ <;> rcases v with _ | ⟨⟨_ | j₂, hi₂⟩, r₂⟩
    · simp at hadj
    · simp only [spiderGraph_adj_none_some] at hadj
      change G.Adj c (if r₂.1 = 0 then a else b); rw [hadj]; exact hca
    · exact hcs _
    · simp only [spiderGraph_adj_some_none] at hadj
      change G.Adj (if r₁.1 = 0 then a else b) c; rw [hadj]; exact hca.symm
    · simp only [spiderGraph_adj_some_some] at hadj
      change G.Adj (if r₁.1 = 0 then a else b) (if r₂.1 = 0 then a else b)
      have h1 : r₁.1 < 2 := r₁.2; have h2 : r₂.1 < 2 := r₂.2
      rcases hadj.2 with h | h
      · have hr1 : r₁.1 = 0 := by omega
        have hr2 : r₂.1 = 1 := by omega
        rw [hr1, hr2]; exact hab
      · have hr2 : r₂.1 = 0 := by omega
        have hr1 : r₁.1 = 1 := by omega
        rw [hr1, hr2]; exact hab.symm
    · simp only [spiderGraph_adj_some_some, Fin.ext_iff] at hadj; omega
    · exact (hcs _).symm
    · simp only [spiderGraph_adj_some_some, Fin.ext_iff] at hadj; omega
    · simp only [spiderGraph_adj_some_some] at hadj
      have hr1 := r₁.2; have hr2 := r₂.2; simp at hr1 hr2; obtain ⟨_, hp⟩ := hadj; omega
  · rcases u with _ | ⟨⟨_ | j₁, hi₁⟩, r₁⟩ <;> rcases v with _ | ⟨⟨_ | j₂, hi₂⟩, r₂⟩
    · rfl
    · change c = (if r₂.1 = 0 then a else b) at h
      split_ifs at h; exacts [absurd h hca', absurd h hcb]
    · exact absurd h (hcs' _)
    · change (if r₁.1 = 0 then a else b) = c at h
      split_ifs at h; exacts [absurd h hca'.symm, absurd h hcb.symm]
    · change (if r₁.1 = 0 then a else b) = (if r₂.1 = 0 then a else b) at h
      have hhi : hi₁ = hi₂ := rfl; subst hhi
      have hr : r₁ = r₂ := by
        split_ifs at h with h1 h2
        · exact Fin.ext (by omega)
        · exact absurd h (G.ne_of_adj hab)
        · exact absurd h (G.ne_of_adj hab.symm)
        · have hr1 : r₁.1 < 2 := r₁.2; have hr2 : r₂.1 < 2 := r₂.2; exact Fin.ext (by omega)
      subst hr; rfl
    · change (if r₁.1 = 0 then a else b) = s ⟨j₂, Nat.lt_of_succ_lt_succ hi₂⟩ at h
      split_ifs at h; exacts [absurd h (has _), absurd h (hbs _)]
    · exact absurd h (hcs' _).symm
    · change s ⟨j₁, Nat.lt_of_succ_lt_succ hi₁⟩ = (if r₂.1 = 0 then a else b) at h
      split_ifs at h; exacts [absurd h (has _).symm, absurd h (hbs _).symm]
    · change s ⟨j₁, Nat.lt_of_succ_lt_succ hi₁⟩ = s ⟨j₂, Nat.lt_of_succ_lt_succ hi₂⟩ at h
      have hj := Fin.mk.inj (hsinj h); subst hj
      have hr : r₁ = r₂ := Fin.ext (by
        have h1 := r₁.2; have h2 := r₂.2; simp at h1 h2; omega)
      subst hr; rfl

private lemma starGraph_isContained_spiderStarLeaf (d : ℕ) :
    starGraph (0 : Fin (d + 2)) ⊑ spiderStarLeaf d := by
  let φ : Fin (d + 2) →
      Option (Σ i : Fin (d + 1), Fin (Fin.cases 2 (fun _ : Fin d ↦ 1) i)) :=
    Fin.cases none fun k ↦ some ⟨k, ⟨0, by induction k using Fin.cases <;> simp⟩⟩
  refine ⟨⟨⟨φ, fun {u v} hadj ↦ ?_⟩, fun u v h ↦ ?_⟩⟩
  · rw [starGraph_adj] at hadj
    rcases hadj with ⟨hne, rfl | rfl⟩
    · induction v using Fin.cases with | zero => exact absurd rfl hne | succ k => simp [φ]
    · induction u using Fin.cases with | zero => exact absurd rfl hne | succ k => simp [φ]
  · change φ u = φ v at h
    induction u using Fin.cases <;> induction v using Fin.cases
    · rfl
    · simp only [φ, Fin.cases_zero, Fin.cases_succ, reduceCtorEq] at h
    · simp only [φ, Fin.cases_zero, Fin.cases_succ, reduceCtorEq] at h
    · simp only [φ, Fin.cases_succ, Option.some.injEq, Sigma.mk.injEq] at h
      exact congrArg Fin.succ h.1

private def swapGraph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) :
    SimpleGraph (Fin n ⊕ Fin n) :=
  G.map (Equiv.sumComm (Fin n) (Fin n)).toEmbedding

private lemma swapGraph_adj_iff {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (x y : Fin n ⊕ Fin n) : (swapGraph G).Adj x y ↔ G.Adj x.swap y.swap := by
  simp only [swapGraph, Function.Embedding.coeFn_mk, Equiv.sumComm_apply]
  exact ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦ by
    have ha' : x.swap = a := by rw [← ha, Sum.swap_swap]
    have hb' : y.swap = b := by rw [← hb, Sum.swap_swap]
    rw [ha', hb']; exact hab,
    fun h ↦ ⟨fun heq ↦ G.ne_of_adj h (congrArg Sum.swap heq),
      x.swap, y.swap, h, Sum.swap_swap x, Sum.swap_swap y⟩⟩

private lemma swapGraph_le {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n)) :
    swapGraph G ≤ completeBipartiteGraph (Fin n) (Fin n) := fun x y hadj ↦ by
  rw [swapGraph_adj_iff] at hadj; have hcb := h_le hadj
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp at hcb ⊢

private lemma swapGraph_free {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} {W : Type*}
    {F : SimpleGraph W} (h_free : F.Free G) : F.Free (swapGraph G) :=
  (free_congr (.refl (G := F)) (Iso.map (Equiv.sumComm (Fin n) (Fin n)) G)).mp h_free

private lemma card_edgeFinset_swapGraph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] [DecidableRel (swapGraph G).Adj] :
    #(swapGraph G).edgeFinset = #G.edgeFinset := by
  classical
  let sc := Equiv.sumComm (Fin n) (Fin n)
  refine Finset.card_bij (fun x _ ↦ Sym2.map sc x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective sc.injective h)
    (fun y hy ↦ ⟨Sym2.map sc.symm y, ?_, by simp [Sym2.map_map]⟩)
  · induction x using Sym2.ind with | _ u v =>
    rw [Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
    rw [mem_edgeFinset, mem_edgeSet] at hx
    exact (swapGraph_adj_iff G u v).mp hx
  · induction y using Sym2.ind with | _ u v =>
    rw [Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
    rw [mem_edgeFinset, mem_edgeSet] at hy
    rw [swapGraph_adj_iff]; simpa [sc] using hy

private lemma degree_swapGraph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] [DecidableRel (swapGraph G).Adj] (x : Fin n ⊕ Fin n) :
    (swapGraph G).degree x = G.degree x.swap := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.swap) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ Function.Involutive.injective Sum.swap_swap h)
    (fun z hz ↦ ⟨z.swap, ?_, Sum.swap_swap z⟩)
  · rw [mem_neighborFinset, swapGraph_adj_iff] at hy
    rw [mem_neighborFinset]; exact hy
  · rw [mem_neighborFinset] at hz ⊢; rw [swapGraph_adj_iff, Sum.swap_swap]; exact hz

end SmallTreeHelpers

/-! ### 2. Stars, Star-Plus-Leaf Spiders, and Short Paths (Proposition 5) -/

section Proposition5

private lemma degree_eq_one_of_adj_of_spiderStarLeaf_free {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph V₁ V₂) {d : ℕ}
    (h_free : (spiderStarLeaf d).Free G) {v u : V₁ ⊕ V₂}
    (hv : d + 1 ≤ G.degree v) (hvu : G.Adj v u) : G.degree u = 1 := by
  classical
  have hpos : 1 ≤ G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hvu.symm⟩
  by_contra hne1
  obtain ⟨w, hwu, hwv⟩ := exists_neighbor_ne_of_two_le_degree (by omega : 2 ≤ G.degree u) v
  rw [← card_neighborFinset_eq_degree] at hv
  have hsub_v : d ≤ #(G.neighborFinset v \ {u}) := by
    have hsd := Finset.le_card_sdiff ({u} : Finset (V₁ ⊕ V₂)) (G.neighborFinset v)
    rw [Finset.card_singleton] at hsd; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hsub_v
  let e : Fin d ↪ V₁ ⊕ V₂ :=
    (S.equivFinOfCardEq hS_card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hS_mem : ∀ i : Fin d, G.Adj v (e i) ∧ e i ≠ u := fun i ↦ by
    have hm := hS_sub ((S.equivFinOfCardEq hS_card).symm i).2
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hm; exact hm
  exact h_free (spiderStarLeaf_isContained hvu hwu (fun i ↦ (hS_mem i).1)
    (Ne.symm hwv) (fun i ↦ (hS_mem i).2.symm)
    (fun i h ↦ bipartite_side_ne h_le (hS_mem i).1
      ((bipartite_side_eq_of_adj_adj h_le hvu hwu).trans (congrArg Sum.isLeft h))) e.injective)

private lemma bipartiteExtremalNumberSymm_spiderStarLeaf_eq {d n : ℕ}
    (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    bipartiteExtremalNumberSymm n (spiderStarLeaf d) = d * n := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, bipartiteExtremalNumber_le_iff]
    intro G _ h_le h_free; rw [Fintype.card_fin]; classical
    let SL := (univ : Finset (Fin n)).filter fun i ↦ d + 1 ≤ G.degree (.inl i)
    let SR := (univ : Finset (Fin n)).filter fun j ↦ d + 1 ≤ G.degree (.inr j)
    let NL := (univ : Finset (Fin n)).filter fun i ↦ ∃ j ∈ SR, G.Adj (.inl i) (.inr j)
    let NR := (univ : Finset (Fin n)).filter fun j ↦ ∃ i ∈ SL, G.Adj (.inl i) (.inr j)
    have hNR_deg : ∀ j ∈ NR, G.degree (.inr j) = 1 := fun j hj ↦ by
      obtain ⟨_, i, hi, hadj⟩ := mem_filter.mp hj
      exact degree_eq_one_of_adj_of_spiderStarLeaf_free h_le h_free (mem_filter.mp hi).2 hadj
    have hNL_deg : ∀ i ∈ NL, G.degree (.inl i) = 1 := fun i hi ↦ by
      obtain ⟨_, j, hj, hadj⟩ := mem_filter.mp hi
      exact degree_eq_one_of_adj_of_spiderStarLeaf_free h_le h_free (mem_filter.mp hj).2 hadj.symm
    have hdisj_SL_NL : Disjoint SL NL := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      have := (mem_filter.mp hi1).2; have := hNL_deg i hi2; omega
    have hdisj_SR_NR : Disjoint SR NR := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have := (mem_filter.mp hj1).2; have := hNR_deg j hj2; omega
    have hcard_L : #SL + #NL + #(univ \ (SL ∪ NL)) = n := by
      rw [← Finset.card_union_of_disjoint hdisj_SL_NL,
        ← Finset.card_union_of_disjoint disjoint_sdiff,
        Finset.union_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hcard_R : #SR + #NR + #(univ \ (SR ∪ NR)) = n := by
      rw [← Finset.card_union_of_disjoint hdisj_SR_NR,
        ← Finset.card_union_of_disjoint disjoint_sdiff,
        Finset.union_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hsum_SL : ∑ i ∈ SL, G.degree (.inl i) ≤ #NR := by
      have h1 := sum_degree_inl_le_sum_degree_inr_of_mapsTo h_le (A := SL) (B := NR)
        fun i hi j hadj ↦ mem_filter.mpr ⟨mem_univ _, i, hi, hadj⟩
      rw [Finset.sum_congr rfl hNR_deg, Finset.sum_const, smul_eq_mul, mul_one] at h1; exact h1
    have hsum_NL : ∑ i ∈ NL, G.degree (.inl i) = #NL := by
      rw [Finset.sum_congr rfl hNL_deg, Finset.sum_const, smul_eq_mul, mul_one]
    have hrem_A : ∑ i ∈ univ \ (SL ∪ NL), G.degree (.inl i) ≤ d * #(univ \ (SL ∪ NL)) := calc
      _ ≤ ∑ _ ∈ univ \ (SL ∪ NL), d := Finset.sum_le_sum fun i hi ↦ by
          simp only [SL, mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_or] at hi; omega
      _ = d * #(univ \ (SL ∪ NL)) := by simp [Nat.mul_comm]
    have hrem_B : ∑ i ∈ univ \ (SL ∪ NL), G.degree (.inl i) ≤ d * #(univ \ (SR ∪ NR)) := by
      have h1 := sum_degree_inl_le_sum_degree_inr_of_mapsTo h_le
        (A := univ \ (SL ∪ NL)) (B := univ \ (SR ∪ NR)) fun i hi j hadj ↦ by
          simp only [SL, NL, SR, NR, mem_sdiff, mem_union, mem_filter, mem_univ, true_and,
            not_or, not_exists, not_and] at hi ⊢
          refine ⟨fun hsr ↦ hi.2 j hsr hadj, fun i' hsl hadj' ↦ hi.1 (by
            have hd1 := degree_eq_one_of_adj_of_spiderStarLeaf_free h_le h_free hsl hadj'
            have hieq : i = i' := Sum.inl.inj (eq_of_degree_eq_one_of_adj hd1 hadj.symm hadj'.symm)
            rw [hieq]; exact hsl)⟩
      calc _ ≤ ∑ j ∈ univ \ (SR ∪ NR), G.degree (.inr j) := h1
        _ ≤ ∑ _ ∈ univ \ (SR ∪ NR), d := Finset.sum_le_sum fun j hj ↦ by
            simp only [SR, mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_or] at hj
            omega
        _ = d * #(univ \ (SR ∪ NR)) := by simp [Nat.mul_comm]
    have hedges : #G.edgeFinset = ∑ i ∈ SL, G.degree (.inl i) +
        ∑ i ∈ NL, G.degree (.inl i) + ∑ i ∈ univ \ (SL ∪ NL), G.degree (.inl i) := by
      rw [← sum_degree_inl_eq_card_edgeFinset h_le]
      conv_lhs => rw [← Finset.union_sdiff_of_subset (subset_univ (SL ∪ NL))]
      rw [Finset.sum_union disjoint_sdiff, Finset.sum_union hdisj_SL_NL]
    have h2l := Nat.mul_le_mul_right #NL hd; have h2r := Nat.mul_le_mul_right #NR hd
    have hda : d * #NL + d * #(univ \ (SL ∪ NL)) ≤ d * n := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d (by omega)
    have hdb : d * #NR + d * #(univ \ (SR ∪ NR)) ≤ d * n := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d (by omega)
    omega
  · have hfree : (spiderStarLeaf d).Free (circulantBipartiteGraph n d) :=
      free_of_exists_degree_gt ⟨none, by
        rw [← card_neighborFinset_eq_degree]
        let f₀ : Fin (d + 1) →
            Option (Σ i : Fin (d + 1), Fin (Fin.cases 2 (fun _ : Fin d ↦ 1) i)) :=
          fun i ↦ .some ⟨i, ⟨0, by rcases i with ⟨_ | r, hr⟩ <;> simp⟩⟩
        have heq : (spiderStarLeaf d).neighborFinset none =
            (univ : Finset (Fin (d + 1))).map
              ⟨f₀, fun i₁ i₂ h ↦ by
                dsimp only [f₀] at h; injection h with h'; exact (Sigma.mk.inj_iff.mp h').1⟩ := by
          ext x; rcases x with _ | ⟨i, k⟩; · simp
          · simp only [mem_neighborFinset, spiderGraph_adj_none_some, Finset.mem_map, mem_univ,
              true_and]
            refine ⟨fun hk0 ↦
              ⟨i, congrArg Option.some (Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm)))⟩,
              fun ⟨i', hi'⟩ ↦ ?_⟩
            dsimp only [f₀] at hi'
            injection hi' with hi''; obtain ⟨rfl, hk'⟩ := Sigma.mk.inj_iff.mp hi''
            cases eq_of_heq hk'; rfl
        rw [heq, Finset.card_map, Finset.card_fin]; omega⟩ fun v ↦
        le_of_eq (degree_circulantBipartiteGraph (by omega) v)
    have hle := card_edgeFinset_le_bipartiteExtremalNumber (circulantBipartiteGraph_le n d) hfree
    rw [Fintype.card_fin, card_edgeFinset_circulantBipartiteGraph (by omega), Nat.mul_comm] at hle
    exact hle

private lemma circulantBipartiteGraph_starGraph_free (d n : ℕ) (hdn : d ≤ n) :
    (starGraph (0 : Fin (d + 2))).Free (circulantBipartiteGraph n d) :=
  free_of_exists_degree_gt ⟨(0 : Fin (d + 2)), by simp [degree_starGraph_center]⟩ fun v ↦
    le_of_eq (degree_circulantBipartiteGraph hdn v)

/-- **Proposition 5 (1)**: For `d ≥ 2` and `n ≥ d + 2`,
`ex_b(n, K_{1, d+1}) = d * n`. -/
theorem bipartiteExtremalNumberSymm_starGraph {d n : ℕ} (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    bipartiteExtremalNumberSymm n (starGraph (0 : Fin (d + 2))) = d * n := by
  refine le_antisymm ?_ ?_
  · calc bipartiteExtremalNumberSymm n (starGraph (0 : Fin (d + 2)))
        ≤ bipartiteExtremalNumberSymm n (spiderStarLeaf d) :=
          IsContained.bipartiteExtremalNumber_le (starGraph_isContained_spiderStarLeaf d)
      _ = d * n := bipartiteExtremalNumberSymm_spiderStarLeaf_eq hd hn
  · have hle := card_edgeFinset_le_bipartiteExtremalNumber
      (circulantBipartiteGraph_le n d) (circulantBipartiteGraph_starGraph_free d n (by omega))
    rw [Fintype.card_fin, card_edgeFinset_circulantBipartiteGraph (by omega), Nat.mul_comm] at hle
    exact hle

/-- **Proposition 5 (1) connected**: For `d ≥ 2` and `n ≥ d + 2`,
`ex_{b,c}(n, K_{1, d+1}) = d * n`. -/
theorem bipartiteConnectedExtremalNumberSymm_starGraph {d n : ℕ} (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n (starGraph (0 : Fin (d + 2))) = d * n := by
  refine le_antisymm ?_ ?_
  · exact (bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber n n _).trans_eq
      (bipartiteExtremalNumberSymm_starGraph hd hn)
  · have hle := card_edgeFinset_le_bipartiteConnectedExtremalNumber
      (circulantBipartiteGraph_le n d)
      (connected_circulantBipartiteGraph hd (by omega))
      (circulantBipartiteGraph_starGraph_free d n (by omega))
    rw [Fintype.card_fin, card_edgeFinset_circulantBipartiteGraph (by omega), Nat.mul_comm] at hle
    exact hle

/-- **Proposition 5 (2)**: For `d ≥ 2` and `n ≥ d + 3`,
`ex_b(n, S_{2, d*1}) = d * n`. -/
theorem bipartiteExtremalNumberSymm_spiderStarLeaf {d n : ℕ} (hd : 2 ≤ d) (hn : d + 3 ≤ n) :
    bipartiteExtremalNumberSymm n (spiderStarLeaf d) = d * n :=
  bipartiteExtremalNumberSymm_spiderStarLeaf_eq hd (by omega)

/-- **Proposition 5 (2) connected**: For `d ≥ 2` and `n ≥ d + 3`,
`ex_{b,c}(n, S_{2, d*1}) = d * n`. -/
theorem bipartiteConnectedExtremalNumberSymm_spiderStarLeaf {d n : ℕ}
    (hd : 2 ≤ d) (hn : d + 3 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n (spiderStarLeaf d) = d * n := by
  refine le_antisymm ?_ ?_
  · exact (bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber n n _).trans_eq
      (bipartiteExtremalNumberSymm_spiderStarLeaf hd hn)
  · calc d * n = bipartiteConnectedExtremalNumberSymm n (starGraph (0 : Fin (d + 2))) :=
          (bipartiteConnectedExtremalNumberSymm_starGraph hd (by omega)).symm
      _ ≤ bipartiteConnectedExtremalNumberSymm n (spiderStarLeaf d) :=
          IsContained.bipartiteConnectedExtremalNumber_le (starGraph_isContained_spiderStarLeaf d)

/-- **Proposition 5 (3), `P_3`**: For `1 ≤ n`, `ex_b(n, P_3) = n`. -/
theorem bipartiteExtremalNumberSymm_pathGraph_three {n : ℕ} (hn : 1 ≤ n) :
    bipartiteExtremalNumberSymm n (pathGraph 3) = n := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, bipartiteExtremalNumber_le_iff]
    intro G _ h_le h_free
    refine (card_edgeFinset_le_card_mul_of_degree_inl_le h_le fun i ↦ ?_).trans_eq (mul_one _)
    by_contra hgt
    have hdeg2 : 2 ≤ G.degree (.inl i) := by omega
    rw [← card_neighborFinset_eq_degree] at hdeg2
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hdeg2
    rw [mem_neighborFinset] at hu₁ hu₂
    exact h_free (pathGraph_isContained_of_list ![u₁, .inl i, u₂]
      (fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> first
          | rfl | exact absurd h hne | exact absurd h (Ne.symm hne)
          | (change _ = _ at h; first
              | exact absurd h (G.ne_of_adj hu₁) | exact absurd h (G.ne_of_adj hu₁.symm)
              | exact absurd h (G.ne_of_adj hu₂) | exact absurd h (G.ne_of_adj hu₂.symm)))
      (fun k hk ↦ by rcases k with _ | _ | k; exacts [hu₁.symm, hu₂, by omega]))
  · have hfree : (pathGraph 3).Free (circulantBipartiteGraph n 1) :=
      free_of_exists_degree_gt ⟨(1 : Fin 3), by decide⟩ fun v ↦
        le_of_eq (degree_circulantBipartiteGraph hn v)
    have hle := card_edgeFinset_le_bipartiteExtremalNumber (circulantBipartiteGraph_le n 1) hfree
    rw [Fintype.card_fin, card_edgeFinset_circulantBipartiteGraph hn, mul_one] at hle; exact hle

private lemma card_edgeFinset_le_two_mul_sub_two_of_pathGraph4_free {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (h_free : (pathGraph 4).Free G) :
    #G.edgeFinset ≤ 2 * n - 2 := by
  classical
  have hnb1 : ∀ {v u : Fin n ⊕ Fin n}, 2 ≤ G.degree v → G.Adj v u → G.degree u = 1 := by
    intro v u hv2 hu
    have hpos : 1 ≤ G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hu.symm⟩
    by_contra hne1
    obtain ⟨u', hvu', hu'u⟩ := exists_neighbor_ne_of_two_le_degree hv2 u
    obtain ⟨z, huz, hzv⟩ := exists_neighbor_ne_of_two_le_degree (by omega : 2 ≤ G.degree u) v
    exact h_free (pathGraph_isContained_of_list ![u', v, u, z]
      (fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> first
          | rfl | exact absurd h hu'u | exact absurd h (Ne.symm hu'u)
          | exact absurd h hzv | exact absurd h (Ne.symm hzv)
          | (change _ = _ at h; first
              | exact absurd h (G.ne_of_adj hu) | exact absurd h (G.ne_of_adj hu.symm)
              | exact absurd h (fun h' ↦ bipartite_side_ne h_le hvu' (congrArg Sum.isLeft h'))
              | exact absurd h (fun h' ↦ bipartite_side_ne h_le hvu' (congrArg Sum.isLeft h').symm)
              | exact absurd h (fun h' ↦ bipartite_side_ne h_le huz (congrArg Sum.isLeft h'))
              | exact absurd h (fun h' ↦ bipartite_side_ne h_le huz (congrArg Sum.isLeft h').symm)
              | (exact absurd (h : u' = z) (fun h' ↦ bipartite_side_ne h_le hvu'
                  ((bipartite_side_eq_of_adj_adj h_le hu huz).trans (congrArg Sum.isLeft h').symm)))
              | (exact absurd (h.symm : u' = z) (fun h' ↦ bipartite_side_ne h_le hvu'
                  ((bipartite_side_eq_of_adj_adj h_le hu huz).trans
                    (congrArg Sum.isLeft h').symm)))))
      (fun k hk ↦ by rcases k with _ | _ | _ | k; exacts [hvu'.symm, hu, huz, by omega]))
  let HL := (univ : Finset (Fin n)).filter fun i ↦ 2 ≤ G.degree (.inl i)
  let HR := (univ : Finset (Fin n)).filter fun j ↦ 2 ≤ G.degree (.inr j)
  by_cases hHL0 : #HL = 0
  · have hdeg1 : ∀ i : Fin n, G.degree (.inl i) ≤ 1 := fun i ↦ by
      by_contra hgt
      have hpos : 0 < #HL := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      omega
    have hle := card_edgeFinset_le_card_mul_of_degree_inl_le h_le hdeg1
    rw [Fintype.card_fin, mul_one] at hle; omega
  · by_cases hHR0 : #HR = 0
    · have hdeg1 : ∀ j : Fin n, G.degree (.inr j) ≤ 1 := fun j ↦ by
        by_contra hgt
        have hpos : 0 < #HR := Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
        omega
      have hle := card_edgeFinset_le_card_mul_of_degree_inr_le h_le hdeg1
      rw [Fintype.card_fin, mul_one] at hle; omega
    · let NL := (univ : Finset (Fin n)).filter fun i ↦ ∃ j ∈ HR, G.Adj (.inl i) (.inr j)
      let NR := (univ : Finset (Fin n)).filter fun j ↦ ∃ i ∈ HL, G.Adj (.inl i) (.inr j)
      have hNL_deg : ∀ i ∈ NL, G.degree (.inl i) = 1 := fun i hi ↦ by
        obtain ⟨_, j, hj, hadj⟩ := mem_filter.mp hi
        exact hnb1 (mem_filter.mp hj).2 hadj.symm
      have hNR_deg : ∀ j ∈ NR, G.degree (.inr j) = 1 := fun j hj ↦ by
        obtain ⟨_, i, hi, hadj⟩ := mem_filter.mp hj
        exact hnb1 (mem_filter.mp hi).2 hadj
      have hdisj_SL : Disjoint HL NL := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have := (mem_filter.mp h1).2; have := hNL_deg i h2; omega
      have hdisj_SR : Disjoint HR NR := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := (mem_filter.mp h1).2; have := hNR_deg j h2; omega
      have hcard_L : #HL + #NL + #(univ \ (HL ∪ NL)) = n := by
        rw [← Finset.card_union_of_disjoint hdisj_SL,
          ← Finset.card_union_of_disjoint disjoint_sdiff,
          Finset.union_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have hcard_R : #HR + #NR + #(univ \ (HR ∪ NR)) = n := by
        rw [← Finset.card_union_of_disjoint hdisj_SR,
          ← Finset.card_union_of_disjoint disjoint_sdiff,
          Finset.union_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have hsum_HL : ∑ i ∈ HL, G.degree (.inl i) ≤ #NR := by
        have h1 := sum_degree_inl_le_sum_degree_inr_of_mapsTo h_le (A := HL) (B := NR)
          fun i hi j hadj ↦ mem_filter.mpr ⟨mem_univ _, i, hi, hadj⟩
        rw [Finset.sum_congr rfl hNR_deg, Finset.sum_const, smul_eq_mul, mul_one] at h1; exact h1
      have hsum_NL : ∑ i ∈ NL, G.degree (.inl i) = #NL := by
        rw [Finset.sum_congr rfl hNL_deg, Finset.sum_const, smul_eq_mul, mul_one]
      have hsum_rem : ∑ i ∈ univ \ (HL ∪ NL), G.degree (.inl i) ≤ #(univ \ (HR ∪ NR)) := by
        have h1 := sum_degree_inl_le_sum_degree_inr_of_mapsTo h_le
          (A := univ \ (HL ∪ NL)) (B := univ \ (HR ∪ NR)) fun i hi j hadj ↦ by
            simp only [HL, NL, HR, NR, mem_sdiff, mem_union, mem_filter, mem_univ, true_and,
              not_or, not_exists, not_and] at hi ⊢
            refine ⟨fun hjr ↦ hi.2 j hjr hadj, fun i' hil hadj' ↦ hi.1 (by
              have hd1 := hnb1 hil hadj'
              have hieq : i = i' :=
                Sum.inl.inj (eq_of_degree_eq_one_of_adj hd1 hadj.symm hadj'.symm)
              rw [hieq]; exact hil)⟩
        calc _ ≤ ∑ j ∈ univ \ (HR ∪ NR), G.degree (.inr j) := h1
          _ ≤ ∑ _ ∈ univ \ (HR ∪ NR), 1 := Finset.sum_le_sum fun j hj ↦ by
              simp only [HR, mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_or] at hj
              omega
          _ = #(univ \ (HR ∪ NR)) := by simp
      have hedges : #G.edgeFinset = ∑ i ∈ HL, G.degree (.inl i) +
          ∑ i ∈ NL, G.degree (.inl i) + ∑ i ∈ univ \ (HL ∪ NL), G.degree (.inl i) := by
        rw [← sum_degree_inl_eq_card_edgeFinset h_le]
        conv_lhs => rw [← Finset.union_sdiff_of_subset (subset_univ (HL ∪ NL))]
        rw [Finset.sum_union disjoint_sdiff, Finset.sum_union hdisj_SL]
      omega

/-- **Proposition 5 (3), `P_4`**: For `2 ≤ n`, `ex_b(n, P_4) = 2 * n - 2`. -/
theorem bipartiteExtremalNumberSymm_pathGraph_four {n : ℕ} (hn : 2 ≤ n) :
    bipartiteExtremalNumberSymm n (pathGraph 4) = 2 * n - 2 := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, bipartiteExtremalNumber_le_iff]
    intro G _ h_le h_free; rw [Fintype.card_fin]
    exact card_edgeFinset_le_two_mul_sub_two_of_pathGraph4_free hn h_le h_free
  · let f : Fin 4 → Fin 2 ⊕ Fin 2 := ![.inl 0, .inr 0, .inl 1, .inr 1]
    let g : Fin 2 ⊕ Fin 2 → Fin 4
      | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
    let ψ : Fin 4 ≃ Fin 2 ⊕ Fin 2 := ⟨f, g, by decide, by decide⟩
    obtain ⟨F', he, hconn, hF'⟩ :=
      exists_iso_bipartite_of_equiv (F := pathGraph 4) ψ (by decide)
    have hge := bipartiteExtremalNumberSymm_ge_of_smallerPart he
      (hconn (isTree_pathGraph.mpr (by omega)).connected) hF'
      (by omega) (by omega) (by omega : 2 - 1 ≤ n)
    omega

private lemma not_exists_connected_spanning_of_bipartiteExtremalNumberSymm_lt
    {W : Type*} {F : SimpleGraph W} {n : ℕ}
    (hlt : bipartiteExtremalNumberSymm n F < 2 * n - 1) :
    ¬ ∃ G : SimpleGraph (Fin n ⊕ Fin n),
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧ G.Connected ∧ F.Free G := by
  classical
  rintro ⟨G, h_le, h_conn, h_free⟩
  have h1 := h_conn.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet = #G.edgeFinset := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  rw [Nat.card_sum, Nat.card_fin, h2] at h1
  have hle := card_edgeFinset_le_bipartiteExtremalNumber h_le h_free
  rw [Fintype.card_fin, ← bipartiteExtremalNumberSymm_def] at hle; omega

/-- **Proposition 5 (3), connected non-existence for `P_3`**: For `3 ≤ n`, no
connected spanning `P_3`-free subgraph of `completeBipartiteGraph (Fin n) (Fin n)` exists. -/
theorem not_exists_connected_spanning_pathGraph_three_free {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ G : SimpleGraph (Fin n ⊕ Fin n),
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧ G.Connected ∧ (pathGraph 3).Free G :=
  not_exists_connected_spanning_of_bipartiteExtremalNumberSymm_lt
    (by rw [bipartiteExtremalNumberSymm_pathGraph_three (by omega)]; omega)

/-- **Proposition 5 (3), connected non-existence for `P_4`**: For `3 ≤ n`, no
connected spanning `P_4`-free subgraph of `completeBipartiteGraph (Fin n) (Fin n)` exists. -/
theorem not_exists_connected_spanning_pathGraph_four_free {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ G : SimpleGraph (Fin n ⊕ Fin n),
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧ G.Connected ∧ (pathGraph 4).Free G :=
  not_exists_connected_spanning_of_bipartiteExtremalNumberSymm_lt
    (by rw [bipartiteExtremalNumberSymm_pathGraph_four (by omega)]; omega)

end Proposition5

/-! ### 3. Six-Vertex Tree Embedding Helpers -/

section SixVertexEmbeddings

variable {V : Type*} {G : SimpleGraph V}

private lemma nodup_six_injective {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hnodup : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup) :
    Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
  intro a b h; fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)

private lemma isContained_of_fin6 {W : Type*} {F : SimpleGraph W}
    (idx : W ↪ Fin 6) (v₀ v₁ v₂ v₃ v₄ v₅ : V)
    (hnodup : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup)
    (hadj : ∀ a b : W, F.Adj a b →
      G.Adj (![v₀, v₁, v₂, v₃, v₄, v₅] (idx a)) (![v₀, v₁, v₂, v₃, v₄, v₅] (idx b))) :
    F ⊑ G :=
  ⟨⟨⟨fun x ↦ ![v₀, v₁, v₂, v₃, v₄, v₅] (idx x), fun hab ↦ hadj _ _ hab⟩,
    (nodup_six_injective hnodup).comp idx.injective⟩⟩

private lemma pathGraph_six_isContained {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hnodup : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) :
    pathGraph 6 ⊑ G :=
  pathGraph_isContained_of_list ![v₀, v₁, v₂, v₃, v₄, v₅] (nodup_six_injective hnodup)
    fun k hk ↦ by rcases k with _ | _ | _ | _ | _ | k; exacts [h01, h12, h23, h34, h45, by omega]

private lemma doubleStar_two_two_isContained {u v u₁ u₂ v₁ v₂ : V}
    (hnodup : [u, v, u₁, u₂, v₁, v₂].Nodup)
    (huv : G.Adj u v) (hu1 : G.Adj u u₁) (hu2 : G.Adj u u₂)
    (hv1 : G.Adj v v₁) (hv2 : G.Adj v v₂) :
    doubleStar 2 2 ⊑ G := by
  let idx : Option (Fin 2) ⊕ Option (Fin 2) → Fin 6
    | .inl none => 0 | .inr none => 1
    | .inl (some ⟨0, _⟩) => 2 | .inl (some ⟨1, _⟩) => 3
    | .inr (some ⟨0, _⟩) => 4 | .inr (some ⟨1, _⟩) => 5
  let inv : Fin 6 → Option (Fin 2) ⊕ Option (Fin 2) :=
    ![.inl none, .inr none, .inl (some ⟨0, by decide⟩), .inl (some ⟨1, by decide⟩),
      .inr (some ⟨0, by decide⟩), .inr (some ⟨1, by decide⟩)]
  have hli : Function.LeftInverse inv idx := by decide
  refine isContained_of_fin6 ⟨idx, hli.injective⟩ u v u₁ u₂ v₁ v₂ hnodup fun x y hadj ↦ ?_
  rw [← hli x, ← hli y] at hadj ⊢; generalize idx x = a, idx y = b at hadj ⊢
  fin_cases a <;> fin_cases b <;> (try exact absurd hadj (by decide)) <;> dsimp [inv, idx] <;>
    first | exact huv | exact huv.symm | exact hu1 | exact hu1.symm | exact hu2 |
      exact hu2.symm | exact hv1 | exact hv1.symm | exact hv2 | exact hv2.symm

private lemma spiderLongStarLeaf_two_isContained {c a₁ a₂ a₃ b₁ b₂ : V}
    (hnodup : [c, a₁, a₂, a₃, b₁, b₂].Nodup)
    (hca1 : G.Adj c a₁) (ha12 : G.Adj a₁ a₂) (ha23 : G.Adj a₂ a₃)
    (hcb1 : G.Adj c b₁) (hcb2 : G.Adj c b₂) :
    spiderLongStarLeaf 2 ⊑ G := by
  let idx : Option (Σ i : Fin 3, Fin (Fin.cases 3 (fun _ : Fin 2 ↦ 1) i)) → Fin 6
    | none => 0
    | some ⟨i, r⟩ => Fin.cases (fun r : Fin 3 ↦ ⟨1 + r.1, by omega⟩)
        (Fin.cases (fun _ ↦ 4) (fun _ ↦ 5)) i r
  let inv : Fin 6 → Option (Σ i : Fin 3, Fin (Fin.cases 3 (fun _ : Fin 2 ↦ 1) i)) :=
    ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨0, ⟨1, by decide⟩⟩,
      some ⟨0, ⟨2, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩, some ⟨2, ⟨0, by decide⟩⟩]
  have hli : Function.LeftInverse inv idx := by decide
  refine isContained_of_fin6 ⟨idx, hli.injective⟩ c a₁ a₂ a₃ b₁ b₂ hnodup fun x y hadj ↦ ?_
  rw [← hli x, ← hli y] at hadj ⊢; generalize idx x = a, idx y = b at hadj ⊢
  fin_cases a <;> fin_cases b <;> (try exact absurd hadj (by decide)) <;> dsimp [inv, idx] <;>
    first | exact hca1 | exact hca1.symm | exact ha12 | exact ha12.symm |
      exact ha23 | exact ha23.symm | exact hcb1 | exact hcb1.symm | exact hcb2 | exact hcb2.symm

private lemma spiderTwoTwoOne_isContained {c a₁ a₂ b₁ b₂ d₁ : V}
    (hnodup : [c, a₁, a₂, b₁, b₂, d₁].Nodup)
    (hca1 : G.Adj c a₁) (ha12 : G.Adj a₁ a₂)
    (hcb1 : G.Adj c b₁) (hb12 : G.Adj b₁ b₂) (hcd1 : G.Adj c d₁) :
    spiderTwoTwoOne ⊑ G := by
  let idx : Option (Σ i : Fin 3, Fin (![2, 2, 1] i)) → Fin 6
    | none => 0
    | some ⟨i, r⟩ => Fin.cases (fun r : Fin 2 ↦ ⟨1 + r.1, by omega⟩)
        (Fin.cases (fun r : Fin 2 ↦ ⟨3 + r.1, by omega⟩) (fun _ ↦ 5)) i r
  let inv : Fin 6 → Option (Σ i : Fin 3, Fin (![2, 2, 1] i)) :=
    ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨0, ⟨1, by decide⟩⟩,
      some ⟨1, ⟨0, by decide⟩⟩, some ⟨1, ⟨1, by decide⟩⟩, some ⟨2, ⟨0, by decide⟩⟩]
  have hli : Function.LeftInverse inv idx := by decide
  refine isContained_of_fin6 ⟨idx, hli.injective⟩ c a₁ a₂ b₁ b₂ d₁ hnodup fun x y hadj ↦ ?_
  rw [← hli x, ← hli y] at hadj ⊢; generalize idx x = a, idx y = b at hadj ⊢
  fin_cases a <;> fin_cases b <;> (try exact absurd hadj (by decide)) <;> dsimp [inv, idx] <;>
    first | exact hca1 | exact hca1.symm | exact ha12 | exact ha12.symm |
      exact hcb1 | exact hcb1.symm | exact hb12 | exact hb12.symm | exact hcd1 | exact hcd1.symm

end SixVertexEmbeddings

/-! ### 4. Theorem 6 (1): Extremal Number and Uniqueness for $S_{3,1,1}$ -/

section SmallTreesS311

private lemma spiderLongStarLeaf_two_iso_bipartite :
    ∃ F' : SimpleGraph (Fin 2 ⊕ Fin 4),
      Nonempty (spiderLongStarLeaf 2 ≃g F') ∧ F'.Connected ∧
        F' ≤ completeBipartiteGraph (Fin 2) (Fin 4) := by
  let f : Option (Σ i : Fin 3, Fin (Fin.cases 3 (fun _ : Fin 2 ↦ 1) i)) → Fin 2 ⊕ Fin 4
    | none => .inl 0
    | some ⟨i, r⟩ =>
      if i.1 = 0 then (if r.1 = 0 then .inr 0 else if r.1 = 1 then .inl 1 else .inr 1)
      else if i.1 = 1 then .inr 2 else .inr 3
  let g : Fin 2 ⊕ Fin 4 → Option (Σ i : Fin 3, Fin (Fin.cases 3 (fun _ : Fin 2 ↦ 1) i))
    | .inl 0 => none | .inr 0 => some ⟨0, ⟨0, by decide⟩⟩ | .inl 1 => some ⟨0, ⟨1, by decide⟩⟩
    | .inr 1 => some ⟨0, ⟨2, by decide⟩⟩ | .inr 2 => some ⟨1, ⟨0, by decide⟩⟩
    | .inr 3 => some ⟨2, ⟨0, by decide⟩⟩
  let ψ : Option (Σ i : Fin 3, Fin (Fin.cases 3 (fun _ : Fin 2 ↦ 1) i)) ≃ Fin 2 ⊕ Fin 4 :=
    ⟨f, g, by decide, by decide⟩
  obtain ⟨F', he, hconn, hF'⟩ :=
    exists_iso_bipartite_of_equiv (F := spiderLongStarLeaf 2) ψ (by decide)
  exact ⟨F', he, hconn (isTree_spiderGraph _).connected, hF'⟩

private lemma spiderLongStarLeaf_two_free_lt_of_left_le_right {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (spiderLongStarLeaf 2).Free G) (hex : ∃ v : Fin n ⊕ Fin n, 4 ≤ G.degree v)
    (hLR : #{i : Fin n | (∃ v, 4 ≤ G.degree v ∧
        (.inl i : Fin n ⊕ Fin n) ∈ insert v (G.neighborFinset v ∪
          (univ.filter fun z ↦ z ≠ v ∧ ∃ u ∈ G.neighborFinset v, G.Adj u z)))} ≤
      #{j : Fin n | (∃ v, 4 ≤ G.degree v ∧
        (.inr j : Fin n ⊕ Fin n) ∈ insert v (G.neighborFinset v ∪
          (univ.filter fun z ↦ z ≠ v ∧ ∃ u ∈ G.neighborFinset v, G.Adj u z)))}) :
    #G.edgeFinset < 3 * n := by
  classical
  let Shigh := (univ : Finset (Fin n ⊕ Fin n)).filter fun v ↦ 4 ≤ G.degree v
  have hShigh_ne : Shigh.Nonempty := by
    obtain ⟨v, hv⟩ := hex; exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hnot_p3 : ∀ {v u z w : Fin n ⊕ Fin n},
      4 ≤ G.degree v → G.Adj v u → G.Adj u z → G.Adj z w → z ≠ v → w ≠ u → False := by
    intro v u z w hv hvu huz hzw hzv hwu
    rw [← card_neighborFinset_eq_degree] at hv
    have hsub : 2 ≤ #(G.neighborFinset v \ {u, w}) := by
      have hsd := Finset.le_card_sdiff {u, w} (G.neighborFinset v)
      have h2 : #({u, w} : Finset (Fin n ⊕ Fin n)) ≤ 2 := Finset.card_insert_le _ _; omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < #(G.neighborFinset v \ {u, w}))
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
      at hb₁ hb₂
    have hsvz := bipartite_side_eq_of_adj_adj h_le hvu huz
    have hnodup : [v, u, z, w, b₁, b₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun h ↦ bipartite_side_ne h_le hvu (congrArg Sum.isLeft h), Ne.symm hzv,
          fun h ↦ bipartite_side_ne h_le hzw (hsvz.symm.trans (congrArg Sum.isLeft h)),
          fun h ↦ bipartite_side_ne h_le hb₁.1 (congrArg Sum.isLeft h),
          fun h ↦ bipartite_side_ne h_le hb₂.1 (congrArg Sum.isLeft h)⟩,
        ⟨fun h ↦ bipartite_side_ne h_le huz (congrArg Sum.isLeft h),
          Ne.symm hwu, Ne.symm hb₁.2.1, Ne.symm hb₂.2.1⟩,
        ⟨fun h ↦ bipartite_side_ne h_le hzw (congrArg Sum.isLeft h),
          fun h ↦ bipartite_side_ne h_le hb₁.1 (hsvz.trans (congrArg Sum.isLeft h)),
          fun h ↦ bipartite_side_ne h_le hb₂.1 (hsvz.trans (congrArg Sum.isLeft h))⟩,
        ⟨Ne.symm hb₁.2.2, Ne.symm hb₂.2.2⟩, hb12⟩
    exact h_free (spiderLongStarLeaf_two_isContained hnodup hvu huz hzw hb₁.1 hb₂.1)
  let C : (Fin n ⊕ Fin n) → Finset (Fin n ⊕ Fin n) := fun v ↦
    insert v (G.neighborFinset v ∪
      (univ : Finset (Fin n ⊕ Fin n)).filter fun z ↦
        z ≠ v ∧ ∃ u ∈ G.neighborFinset v, G.Adj u z)
  have hz_deg1 : ∀ v ∈ Shigh, ∀ z, z ≠ v →
      (∃ u ∈ G.neighborFinset v, G.Adj u z) → G.degree z = 1 := by
    intro v hv z hzv ⟨u, hu, huz⟩
    rw [mem_filter] at hv; rw [mem_neighborFinset] at hu
    have hpos : 1 ≤ G.degree z := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr huz.symm⟩
    by_contra hne1
    obtain ⟨w, hzw, hwu⟩ := exists_neighbor_ne_of_two_le_degree (by omega : 2 ≤ G.degree z) u
    exact hnot_p3 hv.2 hu huz hzw hzv hwu
  have hC_closed : ∀ v ∈ Shigh, ∀ {y₁ y₂}, y₁ ∈ C v → G.Adj y₁ y₂ → y₂ ∈ C v := by
    intro v hv y₁ y₂ hy₁ hadj
    simp only [C, Finset.mem_insert, Finset.mem_union, mem_neighborFinset, mem_filter,
      mem_univ, true_and] at hy₁ ⊢
    rcases hy₁ with rfl | hvy | ⟨hy1v, u, hvu, huy⟩
    · exact Or.inr (Or.inl hadj)
    · by_cases hyv : y₂ = v
      · exact Or.inl hyv
      · exact Or.inr (Or.inr ⟨hyv, y₁, hvy, hadj⟩)
    · have hyu : y₂ = u := (eq_of_degree_eq_one_of_adj
        (hz_deg1 v hv y₁ hy1v ⟨u, (mem_neighborFinset _ _ _).mpr hvu, huy⟩) huy.symm hadj).symm
      subst hyu; exact Or.inr (Or.inl hvu)
  let T : Finset (Fin n ⊕ Fin n) := Shigh.biUnion C
  have hT_closed : ∀ {y₁ y₂}, y₁ ∈ T → G.Adj y₁ y₂ → y₂ ∈ T := fun hy hadj ↦ by
    rw [Finset.mem_biUnion] at hy ⊢; obtain ⟨v, hv, hyv⟩ := hy
    exact ⟨v, hv, hC_closed v hv hyv hadj⟩
  have hC_eq_of_mem : ∀ v₁ ∈ Shigh, ∀ v₂ ∈ Shigh, ∀ z ∈ C v₁, z ∈ C v₂ → C v₁ = C v₂ := by
    intro v₁ hv₁ v₂ hv₂ z hz1 hz2
    have hreach : ∀ v ∈ Shigh, ∀ w ∈ C v, G.Reachable v w := fun v _ w hw ↦ by
      simp only [C, Finset.mem_insert, Finset.mem_union, mem_neighborFinset, mem_filter,
        mem_univ, true_and] at hw
      rcases hw with rfl | hvw | ⟨_, u, hvu, huw⟩
      · exact Reachable.refl _
      · exact hvw.reachable
      · exact hvu.reachable.trans huw.reachable
    have step : ∀ v ∈ Shigh, ∀ {a b} (q : G.Walk a b), a ∈ C v → b ∈ C v := fun v hv a b q ha ↦ by
      induction q with
      | nil => exact ha
      | @cons u w _ hadj _ ih => exact ih (hC_closed v hv ha hadj)
    obtain ⟨w12⟩ := (hreach v₁ hv₁ z hz1).trans (hreach v₂ hv₂ z hz2).symm
    obtain ⟨w21⟩ := (hreach v₂ hv₂ z hz2).trans (hreach v₁ hv₁ z hz1).symm
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨wy⟩ := hreach v₁ hv₁ y hy
      exact step v₂ hv₂ wy (step v₂ hv₂ w21 (Finset.mem_insert_self v₂ _))
    · obtain ⟨wy⟩ := hreach v₂ hv₂ y hy
      exact step v₁ hv₁ wy (step v₁ hv₁ w12 (Finset.mem_insert_self v₁ _))
  let comps := Shigh.image C
  have hcomps_disj : (comps : Set (Finset (Fin n ⊕ Fin n))).PairwiseDisjoint id := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hc₂
    change Disjoint (C v₁) (C v₂); rw [Finset.disjoint_left]; intro z hz1 hz2
    exact hne (hC_eq_of_mem v₁ hv₁ v₂ hv₂ z hz1 hz2)
  have hT_card : #T = ∑ c ∈ comps, #c := by
    have hEq : T = comps.biUnion id := by
      ext z; simp only [T, comps, Finset.mem_biUnion, Finset.mem_image, id_eq]
      exact ⟨fun ⟨v, hv, hz⟩ ↦ ⟨C v, ⟨v, hv, rfl⟩, hz⟩, fun ⟨_, ⟨v, hv, rfl⟩, hz⟩ ↦ ⟨v, hv, hz⟩⟩
    rw [hEq, Finset.card_biUnion hcomps_disj]; rfl
  let ET := G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ T
  have hC_edges : ∀ v ∈ Shigh,
      #(G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ C v) + 1 ≤ #(C v) := by
    intro v hv
    let U := G.neighborFinset v
    let Z := (univ : Finset (Fin n ⊕ Fin n)).filter fun z ↦ z ≠ v ∧ ∃ u ∈ U, G.Adj u z
    have hdisj_UZ : Disjoint U Z := Finset.disjoint_left.mpr fun z hzU hzZ ↦ by
      rw [mem_neighborFinset] at hzU; rw [mem_filter] at hzZ
      obtain ⟨_, _, u, hu, huz⟩ := hzZ; rw [mem_neighborFinset] at hu
      exact bipartite_side_ne h_le hzU (bipartite_side_eq_of_adj_adj h_le hu huz)
    have hdisj_v : v ∉ U ∪ Z := by
      simp only [U, Z, Finset.mem_union, mem_neighborFinset, mem_filter, mem_univ, true_and]
      rintro (hvv | ⟨hne, _⟩); exacts [G.loopless.irrefl v hvv, hne rfl]
    have hUZ : #(U ∪ Z) = #U + #Z := Finset.card_union_of_disjoint hdisj_UZ
    have hCv : #(C v) = 1 + #(U ∪ Z) :=
      (Finset.card_insert_of_notMem hdisj_v).trans (Nat.add_comm _ 1)
    let fE : (Fin n ⊕ Fin n) → Sym2 (Fin n ⊕ Fin n) := fun z ↦
      if z ∈ U then s(v, z)
      else if hne : (G.neighborFinset z).Nonempty then s(hne.choose, z) else s(v, z)
    have hdeg1_image : ∀ {z w : Fin n ⊕ Fin n},
        G.degree z = 1 → G.Adj w z → z ∉ U → z ∈ Z → s(w, z) ∈ (U ∪ Z).image fE := by
      intro z w hd1 hwz hzU hzZ
      have hne_nb : (G.neighborFinset z).Nonempty := ⟨w, (mem_neighborFinset _ _ _).mpr hwz.symm⟩
      have hch : hne_nb.choose = w := eq_of_degree_eq_one_of_adj hd1
        ((mem_neighborFinset _ _ _).mp hne_nb.choose_spec) hwz.symm
      refine Finset.mem_image.mpr ⟨z, Finset.mem_union_right _ hzZ, ?_⟩
      simp only [fE, hzU, ↓reduceIte, hne_nb, ↓reduceDIte, hch]
    have hsub_e : (G.edgeFinset.filter fun e ↦ ∀ y ∈ e, y ∈ C v) ⊆ (U ∪ Z).image fE := by
      intro e he; obtain ⟨heG, heC⟩ := mem_filter.mp he; rw [mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ y₁ y₂ =>
        rw [G.mem_edgeSet] at heG
        have hy1C := heC y₁ (Sym2.mem_mk_left y₁ y₂); have hy2C := heC y₂ (Sym2.mem_mk_right y₁ y₂)
        simp only [C, Finset.mem_insert, Finset.mem_union, mem_neighborFinset, mem_filter,
          mem_univ, true_and] at hy1C hy2C
        rcases hy1C with rfl | hvy | ⟨hy1v, u, hvu, huy1⟩
        · exact Finset.mem_image.mpr ⟨y₂, Finset.mem_union_left _
            ((mem_neighborFinset _ _ _).mpr heG), by simp only [fE, U, mem_neighborFinset, heG,
            ↓reduceIte]⟩
        · rcases hy2C with rfl | hvy2 | ⟨hy2v, u', hvu', huy2⟩
          · exact Finset.mem_image.mpr ⟨y₁, Finset.mem_union_left _
              ((mem_neighborFinset _ _ _).mpr hvy), by simp only [fE, U, mem_neighborFinset, hvy,
              ↓reduceIte, Sym2.eq_swap]⟩
          · exact absurd (bipartite_side_eq_of_adj_adj h_le hvy.symm hvy2)
              (bipartite_side_ne h_le heG)
          · have hd1 := hz_deg1 v hv y₂ hy2v ⟨u', (mem_neighborFinset _ _ _).mpr hvu', huy2⟩
            have hy2U : y₂ ∉ U := fun hvy2 ↦
              bipartite_side_ne h_le ((mem_neighborFinset _ _ _).mp hvy2)
                (bipartite_side_eq_of_adj_adj h_le hvu' huy2)
            exact hdeg1_image hd1 heG hy2U
              (mem_filter.mpr ⟨mem_univ _, hy2v, u', (mem_neighborFinset _ _ _).mpr hvu', huy2⟩)
        · have hd1 := hz_deg1 v hv y₁ hy1v ⟨u, (mem_neighborFinset _ _ _).mpr hvu, huy1⟩
          have hy1U : y₁ ∉ U := fun hvy ↦ bipartite_side_ne h_le ((mem_neighborFinset _ _ _).mp hvy)
            (bipartite_side_eq_of_adj_adj h_le hvu huy1)
          rw [Sym2.eq_swap]
          exact hdeg1_image hd1 heG.symm hy1U
            (mem_filter.mpr ⟨mem_univ _, hy1v, u, (mem_neighborFinset _ _ _).mpr hvu, huy1⟩)
    have hc1 := Finset.card_le_card hsub_e
    have hc2 : #((U ∪ Z).image fE) ≤ #(U ∪ Z) := Finset.card_image_le
    omega
  have hET_le : #ET + #comps ≤ #T := by
    have hsub : ET ⊆ comps.biUnion fun c ↦ G.edgeFinset.filter fun z ↦ ∀ w ∈ z, w ∈ c := by
      intro e he; obtain ⟨heG, heT⟩ := mem_filter.mp he; rw [mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ y₁ y₂ =>
        rw [G.mem_edgeSet] at heG
        obtain ⟨v, hv, hyv⟩ := Finset.mem_biUnion.mp (heT y₁ (Sym2.mem_mk_left y₁ y₂))
        refine Finset.mem_biUnion.mpr ⟨C v, Finset.mem_image_of_mem C hv,
          mem_filter.mpr ⟨mem_edgeFinset.mpr heG, fun z hz ↦ ?_⟩⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        exacts [hyv, hC_closed v hv hyv heG]
    have hsum : ∑ c ∈ comps, (#(G.edgeFinset.filter fun z ↦ ∀ w ∈ z, w ∈ c) + 1) ≤
        ∑ c ∈ comps, #c := Finset.sum_le_sum fun c hc ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc; exact hC_edges v hv
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hT_card] at hsum
    have hc1 := Finset.card_le_card hsub
    have hc2 : #(comps.biUnion fun c ↦ G.edgeFinset.filter fun z ↦ ∀ w ∈ z, w ∈ c) ≤
        ∑ c ∈ comps, #(G.edgeFinset.filter fun z ↦ ∀ w ∈ z, w ∈ c) := Finset.card_biUnion_le
    omega
  let TL := (univ : Finset (Fin n)).filter fun i ↦ (.inl i : Fin n ⊕ Fin n) ∈ T
  let TR := (univ : Finset (Fin n)).filter fun j ↦ (.inr j : Fin n ⊕ Fin n) ∈ T
  have hLR' : #TL ≤ #TR := by convert hLR using 2 <;> ext x <;> simp [TL, TR, T, Shigh, C]
  have hTR4 : 4 ≤ #TR := by
    obtain ⟨x, hx⟩ := hex
    rcases hx_side : x with i₀ | j₀
    · have hsub : G.neighborFinset (.inl i₀) ⊆ TR.map Function.Embedding.inr := fun z hz ↦ by
        rw [mem_neighborFinset] at hz
        have hzT : z ∈ T := hT_closed (Finset.mem_biUnion.mpr ⟨.inl i₀,
          mem_filter.mpr ⟨mem_univ _, by rw [← hx_side]; omega⟩, Finset.mem_insert_self _ _⟩) hz
        have hcb := h_le hz; rcases z with _ | j
        · simp at hcb
        · exact Finset.mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hzT⟩, rfl⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree, ← hx_side] at hc; omega
    · have hsub : G.neighborFinset (.inr j₀) ⊆ TL.map Function.Embedding.inl := fun z hz ↦ by
        rw [mem_neighborFinset] at hz
        have hzT : z ∈ T := hT_closed (Finset.mem_biUnion.mpr ⟨.inr j₀,
          mem_filter.mpr ⟨mem_univ _, by rw [← hx_side]; omega⟩, Finset.mem_insert_self _ _⟩) hz
        have hcb := h_le hz; rcases z with i | _
        · exact Finset.mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hzT⟩, rfl⟩
        · simp at hcb
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree, ← hx_side] at hc; omega
  have hE_split : #G.edgeFinset ≤ #ET + 3 * (n - #TR) := by
    let Eout := G.edgeFinset \ ET
    have hcard_split : #G.edgeFinset = #ET + #Eout := by
      have hs :=
        Finset.card_sdiff_add_card_eq_card (show ET ⊆ G.edgeFinset from Finset.filter_subset _ _)
      change #Eout + #ET = #G.edgeFinset at hs; omega
    let Rout : Finset (Fin n) := univ.filter fun j : Fin n ↦ (.inr j : Fin n ⊕ Fin n) ∉ T
    have hRout_card : #Rout = n - #TR := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun j : Fin n ↦ (.inr j : Fin n ⊕ Fin n) ∈ T)
      simp only [card_univ, Fintype.card_fin] at h
      have hTR_eq : #(univ.filter fun j : Fin n ↦ (.inr j : Fin n ⊕ Fin n) ∈ T) = #TR := rfl
      have hRout_eq : #(univ.filter fun j : Fin n ↦ (.inr j : Fin n ⊕ Fin n) ∉ T) = #Rout := rfl
      omega
    have hEout_sub : Eout ⊆ Rout.biUnion fun j ↦
        (G.neighborFinset (.inr j)).image fun z ↦ s(z, .inr j) := by
      intro e he; rw [Finset.mem_sdiff, mem_edgeFinset, mem_filter] at he
      induction e using Sym2.ind with
      | _ y₁ y₂ =>
        rw [G.mem_edgeSet] at he; have hcb := h_le he.1
        rcases y₁ with i | j <;> rcases y₂ with i' | j' <;> simp at hcb
        · have hjT : (.inr j' : Fin n ⊕ Fin n) ∉ T := fun hj ↦
            he.2 ⟨mem_edgeFinset.mpr he.1, fun z hz ↦ by
              rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [hT_closed hj he.1.symm, hj]⟩
          exact Finset.mem_biUnion.mpr ⟨j', mem_filter.mpr ⟨mem_univ _, hjT⟩,
            Finset.mem_image.mpr ⟨.inl i, (mem_neighborFinset _ _ _).mpr he.1.symm, rfl⟩⟩
        · have hjT : (.inr j : Fin n ⊕ Fin n) ∉ T := fun hj ↦
            he.2 ⟨mem_edgeFinset.mpr he.1, fun z hz ↦ by
              rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [hj, hT_closed hj he.1]⟩
          exact Finset.mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hjT⟩,
            Finset.mem_image.mpr ⟨.inl i', (mem_neighborFinset _ _ _).mpr he.1, Sym2.eq_swap⟩⟩
    have hc_out : #Eout ≤ 3 * #Rout := calc
      #Eout ≤ #(Rout.biUnion fun j ↦ (G.neighborFinset (.inr j)).image fun z ↦ s(z, .inr j)) :=
        Finset.card_le_card hEout_sub
      _ ≤ ∑ j ∈ Rout, #((G.neighborFinset (.inr j)).image fun z ↦ s(z, .inr j)) :=
        Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Rout, G.degree (.inr j) := Finset.sum_le_sum fun j _ ↦ by
        rw [← card_neighborFinset_eq_degree]; exact Finset.card_image_le
      _ ≤ ∑ _ ∈ Rout, 3 := Finset.sum_le_sum fun j hj ↦ by
        rw [mem_filter] at hj; by_contra hgt_j
        exact hj.2 (Finset.mem_biUnion.mpr ⟨.inr j,
          mem_filter.mpr ⟨mem_univ _, by omega⟩, Finset.mem_insert_self _ _⟩)
      _ = 3 * #Rout := by simp [Nat.mul_comm]
    have hTR_le_n' : #TR ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  have hT_split : #T = #TL + #TR := by
    have huniv : T = (TL.map Function.Embedding.inl) ∪ (TR.map Function.Embedding.inr) := by
      ext z; rcases z with i | j <;> simp [TL, TR]
    have hdisj : Disjoint (TL.map Function.Embedding.inl) (TR.map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hz2; nomatch h
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hc; exact hc
  have hcomps_ne : 1 ≤ #comps := Finset.card_pos.mpr (hShigh_ne.image C)
  have hTR_le_n : #TR ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  omega

private lemma spiderLongStarLeaf_two_free_lt_of_exists_four_le_degree {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (spiderLongStarLeaf 2).Free G) (hex : ∃ v : Fin n ⊕ Fin n, 4 ≤ G.degree v) :
    #G.edgeFinset < 3 * n := by
  classical
  let P (H : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel H.Adj] (x : Fin n ⊕ Fin n) : Prop :=
    ∃ v, 4 ≤ H.degree v ∧ x ∈ insert v (H.neighborFinset v ∪
      (univ.filter fun z ↦ z ≠ v ∧ ∃ u ∈ H.neighborFinset v, H.Adj u z))
  by_cases hLR : #{i : Fin n | P G (.inl i)} ≤ #{j : Fin n | P G (.inr j)}
  · exact spiderLongStarLeaf_two_free_lt_of_left_le_right h_le h_free hex hLR
  · rw [← card_edgeFinset_swapGraph G]
    have hex' : ∃ v : Fin n ⊕ Fin n, 4 ≤ (swapGraph G).degree v := by
      obtain ⟨v, hv⟩ := hex; refine ⟨v.swap, ?_⟩; rw [degree_swapGraph, Sum.swap_swap]; exact hv
    have hP_swap : ∀ x : Fin n ⊕ Fin n, P (swapGraph G) x ↔ P G x.swap := fun x ↦ by
      simp only [P, mem_insert, mem_union, mem_neighborFinset, mem_filter, mem_univ, true_and,
        degree_swapGraph, swapGraph_adj_iff]
      refine ⟨fun ⟨v, hv, hmem⟩ ↦ ⟨v.swap, hv, ?_⟩, fun ⟨v, hv, hmem⟩ ↦ ⟨v.swap, ?_, ?_⟩⟩
      · rcases hmem with rfl | h1 | ⟨hne, u, hvu, huz⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨fun h ↦ hne (Function.Involutive.injective Sum.swap_swap h),
            u.swap, hvu, huz⟩)
      · rwa [Sum.swap_swap]
      · rcases hmem with h | h1 | ⟨hne, u, hvu, huz⟩
        · exact Or.inl
            (Function.Involutive.injective Sum.swap_swap (h.trans (Sum.swap_swap v).symm))
        · exact Or.inr (Or.inl (by rwa [Sum.swap_swap]))
        · refine Or.inr (Or.inr ⟨fun h ↦ hne ((congrArg Sum.swap h).trans (Sum.swap_swap v)),
            u.swap, ?_, ?_⟩)
          · rw [Sum.swap_swap, Sum.swap_swap]; exact hvu
          · rw [Sum.swap_swap]; exact huz
    have hLR' :
        #{i : Fin n | P (swapGraph G) (.inl i)} ≤ #{j : Fin n | P (swapGraph G) (.inr j)} := by
      have h1 : (univ.filter fun i : Fin n ↦ P (swapGraph G) (.inl i)) =
          univ.filter fun i : Fin n ↦ P G (.inr i) := by ext i; simp [hP_swap]
      have h2 : (univ.filter fun j : Fin n ↦ P (swapGraph G) (.inr j)) =
          univ.filter fun j : Fin n ↦ P G (.inl j) := by ext j; simp [hP_swap]
      rw [h1, h2]; omega
    exact spiderLongStarLeaf_two_free_lt_of_left_le_right (swapGraph_le h_le)
      (swapGraph_free h_free) hex' hLR'

/-- **Theorem 6 (1) upper bound**: For all `n`,
`ex_b(n, S_{3,1,1}) ≤ 3 * n`. -/
theorem bipartiteExtremalNumberSymm_spiderLongStarLeaf_two_le (n : ℕ) :
    bipartiteExtremalNumberSymm n (spiderLongStarLeaf 2) ≤ 3 * n := by
  rw [← Fintype.card_fin n, bipartiteExtremalNumber_le_iff]
  intro G _ h_le h_free; rw [Fintype.card_fin]
  by_cases hex : ∃ v : Fin n ⊕ Fin n, 4 ≤ G.degree v
  · exact le_of_lt (spiderLongStarLeaf_two_free_lt_of_exists_four_le_degree h_le h_free hex)
  · push Not at hex
    have hle := card_edgeFinset_le_card_mul_of_degree_inl_le h_le fun i ↦
      show G.degree (.inl i) ≤ 3 by have := hex (.inl i); omega
    rw [Fintype.card_fin, Nat.mul_comm] at hle; exact hle

/-- **Theorem 6 (1) uniqueness**: Every extremal `S_{3,1,1}`-free spanning
subgraph of `completeBipartiteGraph (Fin n) (Fin n)` with `3 * n` edges satisfies `3 ∣ n` and is
isomorphic to `blockCompleteBipartiteGraph n 3` (`(n/3) K_{3,3}`). -/
theorem extremal_spiderLongStarLeaf_two_iso_blockCompleteBipartiteGraph {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (spiderLongStarLeaf 2).Free G) (hedges : #G.edgeFinset = 3 * n) :
    3 ∣ n ∧ Nonempty (G ≃g blockCompleteBipartiteGraph n 3) := by
  classical
  have hdeg_le3 : ∀ x : Fin n ⊕ Fin n, G.degree x ≤ 3 := fun x ↦ by
    by_contra hgt
    have := spiderLongStarLeaf_two_free_lt_of_exists_four_le_degree h_le h_free ⟨x, by omega⟩; omega
  have hdeg_inl : ∀ i : Fin n, G.degree (.inl i) = 3 := by
    by_contra hall; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hsum := sum_degree_inl_eq_card_edgeFinset h_le; rw [hedges] at hsum
    have hle0 := hdeg_le3 (.inl i₀)
    have hlt : ∑ i : Fin n, G.degree (.inl i) < ∑ _ : Fin n, 3 :=
      Finset.sum_lt_sum (fun i _ ↦ hdeg_le3 (.inl i)) ⟨i₀, mem_univ _, by omega⟩
    simp at hlt; linarith
  have hdeg_inr : ∀ j : Fin n, G.degree (.inr j) = 3 := by
    by_contra hall; push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    have hsum := sum_degree_inr_eq_card_edgeFinset h_le; rw [hedges] at hsum
    have hle0 := hdeg_le3 (.inr j₀)
    have hlt : ∑ j : Fin n, G.degree (.inr j) < ∑ _ : Fin n, 3 :=
      Finset.sum_lt_sum (fun j _ ↦ hdeg_le3 (.inr j)) ⟨j₀, mem_univ _, by omega⟩
    simp at hlt; linarith
  have htwin_L : ∀ {j i₁ i₂ : Fin n},
      G.Adj (.inl i₁) (.inr j) → G.Adj (.inl i₂) (.inr j) →
      G.neighborFinset (.inl i₁) = G.neighborFinset (.inl i₂) := by
    intro j i₁ i₂ h1 h2
    by_cases hi12 : i₁ = i₂
    · subst hi12; rfl
    · have hd1 := hdeg_inl i₁; have hd2 := hdeg_inl i₂
      have hcard1 : #(G.neighborFinset (.inl i₁)) = 3 := by rw [card_neighborFinset_eq_degree, hd1]
      have hcard2 : #(G.neighborFinset (.inl i₂)) = 3 := by rw [card_neighborFinset_eq_degree, hd2]
      by_cases hemp : (G.neighborFinset (.inl i₁) \ G.neighborFinset (.inl i₂)).Nonempty
      · exfalso
        obtain ⟨x', hx'⟩ := hemp
        rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hx'
        obtain ⟨j', rfl⟩ : ∃ j' : Fin n, x' = .inr j' := by
          have hcb := h_le hx'.1; rcases x' with _ | j' <;> simp at hcb; exact ⟨j', rfl⟩
        have hjj' : j ≠ j' := fun h ↦ hx'.2 (h ▸ h2)
        obtain ⟨x'', hx''⟩ := exists_neighbor_ne_pair_of_three_le_degree
          (by omega : 3 ≤ G.degree (.inl i₁)) (.inr j) (.inr j')
        obtain ⟨j'', rfl⟩ : ∃ j'' : Fin n, x'' = .inr j'' := by
          have hcb := h_le hx''.1; rcases x'' with _ | j'' <;> simp at hcb; exact ⟨j'', rfl⟩
        obtain ⟨x₃, hx₃⟩ := exists_neighbor_ne_pair_of_three_le_degree
          (by omega : 3 ≤ G.degree (.inl i₂)) (.inr j) (.inr j'')
        obtain ⟨j₃, rfl⟩ : ∃ j₃ : Fin n, x₃ = .inr j₃ := by
          have hcb := h_le hx₃.1; rcases x₃ with _ | j₃ <;> simp at hcb; exact ⟨j₃, rfl⟩
        have hj'3 : j' ≠ j₃ := fun h ↦ hx'.2 (h ▸ hx₃.1)
        exact h_free (spiderLongStarLeaf_two_isContained
          (nodup_bipartite_2_4 hi12 (fun h ↦ hx₃.2.1 (congrArg Sum.inr h.symm))
            hjj' (fun h ↦ hx''.2.1 (congrArg Sum.inr h.symm))
            hj'3.symm (fun h ↦ hx₃.2.2 (congrArg Sum.inr h))
            (fun h ↦ hx''.2.2 (congrArg Sum.inr h.symm)))
          h1 h2.symm hx₃.1 hx'.1 hx''.1)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact Finset.eq_of_subset_of_card_le hemp (by omega)
  let R : Fin n → Fin n → Prop := fun i₁ i₂ ↦
    G.neighborFinset (.inl i₁) = G.neighborFinset (.inl i₂)
  let sR : Setoid (Fin n) := ⟨R, ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  let Q := Quotient sR
  have hfib_L : ∀ i : Fin n, #(univ.filter fun i' : Fin n ↦ R i' i) = 3 := by
    intro i
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hdeg_inl]; omega :
      0 < #(G.neighborFinset (.inl i)))
    rw [mem_neighborFinset] at hx₀
    obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin n, x₀ = .inr j₀ := by
      have hcb := h_le hx₀; rcases x₀ with _ | j₀ <;> simp at hcb; exact ⟨j₀, rfl⟩
    have heq : (univ.filter fun i' : Fin n ↦ R i' i).map Function.Embedding.inl =
        G.neighborFinset (.inr j₀) := by
      ext x; rw [Finset.mem_map, mem_neighborFinset]
      rcases x with i' | j'
      · simp only [Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, mem_filter,
          mem_univ, true_and, R]
        refine ⟨fun hR ↦ ?_, fun hadj ↦ htwin_L hadj.symm hx₀⟩
        have hm : (.inr j₀ : Fin n ⊕ Fin n) ∈ G.neighborFinset (.inl i') :=
          hR ▸ (mem_neighborFinset _ _ _).mpr hx₀
        exact ((mem_neighborFinset _ _ _).mp hm).symm
      · simp only [Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, false_iff]
        intro hcb; have := h_le hcb; simp at this
    have hc := congrArg Finset.card heq
    rw [Finset.card_map, card_neighborFinset_eq_degree, hdeg_inr] at hc; exact hc
  let q := Fintype.card Q
  have hn_eq : n = q * 3 := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk sR)
      (s := (univ : Finset (Fin n))) (t := (univ : Finset Q)) (fun _ _ ↦ mem_univ _)
    rw [card_univ, Fintype.card_fin] at hsum
    have hterm : ∀ c ∈ (univ : Finset Q),
        #(univ.filter fun i : Fin n ↦ Quotient.mk sR i = c) = 3 := by
      intro c _; obtain ⟨i, rfl⟩ := Quotient.exists_rep c
      have hf : (univ.filter fun i' : Fin n ↦ Quotient.mk sR i' = Quotient.mk sR i) =
          univ.filter fun i' : Fin n ↦ R i' i := by
        ext i'; simp only [mem_filter, mem_univ, true_and]; exact Quotient.eq
      rw [hf, hfib_L i]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_univ, smul_eq_mul] at hsum; exact hsum
  refine ⟨⟨q, by omega⟩, ?_⟩
  let eQ : Q ≃ Fin q := Fintype.equivFin Q
  have hfib_L' : ∀ k : Fin q, Fintype.card {i : Fin n // eQ (Quotient.mk sR i) = k} = 3 := by
    intro k; rw [Fintype.card_subtype]; obtain ⟨i, hi⟩ := Quotient.exists_rep (eQ.symm k)
    have hf : (univ.filter fun i' : Fin n ↦ eQ (Quotient.mk sR i') = k) =
        univ.filter fun i' : Fin n ↦ R i' i := by
      ext i'; simp only [mem_filter, mem_univ, true_and]
      rw [← eQ.apply_symm_apply k, eQ.injective.eq_iff, ← hi]; exact Quotient.eq
    rw [hf, hfib_L i]
  have hrep_spec : ∀ j : Fin n, ∃ i : Fin n, G.Adj (.inl i) (.inr j) := by
    intro j
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hdeg_inr]; omega :
      0 < #(G.neighborFinset (.inr j)))
    rw [mem_neighborFinset] at hx; have hcb := h_le hx
    rcases x with i | _ <;> simp at hcb; exact ⟨i, hx.symm⟩
  let rep : Fin n → Fin n := fun j ↦ (hrep_spec j).choose
  have hrep_adj : ∀ j : Fin n, G.Adj (.inl (rep j)) (.inr j) := fun j ↦ (hrep_spec j).choose_spec
  have hfib_R' : ∀ k : Fin q, Fintype.card {j : Fin n // eQ (Quotient.mk sR (rep j)) = k} = 3 := by
    intro k; rw [Fintype.card_subtype]; obtain ⟨i, hi⟩ := Quotient.exists_rep (eQ.symm k)
    have heq : (univ.filter fun j : Fin n ↦ eQ (Quotient.mk sR (rep j)) = k).map
        Function.Embedding.inr = G.neighborFinset (.inl i) := by
      ext x; rw [Finset.mem_map, mem_neighborFinset]
      rcases x with i' | j
      · simp only [Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false, false_iff]
        intro hcb; have := h_le hcb; simp at this
      · simp only [Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, mem_filter,
          mem_univ, true_and]
        rw [← eQ.apply_symm_apply k, eQ.injective.eq_iff, ← hi, Quotient.eq]
        refine ⟨fun hR ↦ ?_, fun hadj ↦ htwin_L (hrep_adj j) hadj⟩
        have hm : (.inr j : Fin n ⊕ Fin n) ∈ G.neighborFinset (.inl (rep j)) :=
          (mem_neighborFinset _ _ _).mpr (hrep_adj j)
        rw [hR] at hm; exact (mem_neighborFinset _ _ _).mp hm
    have hc := congrArg Finset.card heq
    rw [Finset.card_map, card_neighborFinset_eq_degree, hdeg_inl] at hc; exact hc
  let eBlock : (Σ _ : Fin q, Fin 3) ≃ Fin n :=
    { toFun := fun p ↦ ⟨p.1.1 * 3 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
      invFun := fun m ↦ ⟨⟨m.1 / 3, by have := m.2; omega⟩, ⟨m.1 % 3, Nat.mod_lt _ (by omega)⟩⟩
      left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ ↦ Sigma.ext (Fin.ext (by dsimp only; omega))
        (heq_of_eq (Fin.ext (by dsimp only; omega)))
      right_inv := fun ⟨m, hm⟩ ↦ Fin.ext (by dsimp only; omega) }
  let ψL : Fin n ≃ Fin n :=
    ((Equiv.sigmaFiberEquiv (fun i : Fin n ↦ eQ (Quotient.mk sR i))).symm.trans
      (Equiv.sigmaCongrRight fun k ↦ Fintype.equivFinOfCardEq (hfib_L' k))).trans eBlock
  let ψR : Fin n ≃ Fin n :=
    ((Equiv.sigmaFiberEquiv (fun j : Fin n ↦ eQ (Quotient.mk sR (rep j)))).symm.trans
      (Equiv.sigmaCongrRight fun k ↦ Fintype.equivFinOfCardEq (hfib_R' k))).trans eBlock
  have hdivL : ∀ i : Fin n, (ψL i).1 / 3 = (eQ (Quotient.mk sR i)).1 := fun i ↦ by
    have h1 := (Fintype.equivFinOfCardEq (hfib_L' (eQ (Quotient.mk sR i))) ⟨i, rfl⟩).2
    change ((eQ (Quotient.mk sR i)).1 * 3 +
      ((Fintype.equivFinOfCardEq (hfib_L' (eQ (Quotient.mk sR i))) ⟨i, rfl⟩).1)) / 3 = _; omega
  have hdivR : ∀ j : Fin n, (ψR j).1 / 3 = (eQ (Quotient.mk sR (rep j))).1 := fun j ↦ by
    have h1 := (Fintype.equivFinOfCardEq (hfib_R' (eQ (Quotient.mk sR (rep j)))) ⟨j, rfl⟩).2
    change ((eQ (Quotient.mk sR (rep j))).1 * 3 +
      ((Fintype.equivFinOfCardEq (hfib_R' (eQ (Quotient.mk sR (rep j)))) ⟨j, rfl⟩).1)) / 3 = _
    omega
  refine ⟨{ toEquiv := Equiv.sumCongr ψL ψR, map_rel_iff' := ?_ }⟩
  intro x y; rcases x with i | j <;> rcases y with i' | j'
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, blockCompleteBipartiteGraph_adj_inl_inl]
    exact ⟨False.elim, fun hadj ↦ by have := h_le hadj; simp at this⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      blockCompleteBipartiteGraph_adj_inl_inr, hdivL, hdivR, ← Fin.ext_iff, eQ.injective.eq_iff]
    rw [Quotient.eq]
    refine ⟨fun hR ↦ ?_, fun hadj ↦ htwin_L hadj (hrep_adj j')⟩
    have hm : (.inr j' : Fin n ⊕ Fin n) ∈ G.neighborFinset (.inl (rep j')) :=
      (mem_neighborFinset _ _ _).mpr (hrep_adj j')
    rw [← hR] at hm; exact (mem_neighborFinset _ _ _).mp hm
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
      blockCompleteBipartiteGraph_adj_inr_inl, hdivL, hdivR, ← Fin.ext_iff, eQ.injective.eq_iff]
    rw [Quotient.eq]
    refine ⟨fun hR ↦ ?_, fun hadj ↦ htwin_L hadj.symm (hrep_adj j)⟩
    have hm : (.inr j : Fin n ⊕ Fin n) ∈ G.neighborFinset (.inl (rep j)) :=
      (mem_neighborFinset _ _ _).mpr (hrep_adj j)
    rw [← hR] at hm; exact ((mem_neighborFinset _ _ _).mp hm).symm
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, blockCompleteBipartiteGraph_adj_inr_inr]
    exact ⟨False.elim, fun hadj ↦ by have := h_le hadj; simp at this⟩

/-- **Theorem 6 (1) equality characterization**:
`ex_b(n, S_{3,1,1}) = 3 * n` if and only if `3 ∣ n`. -/
theorem bipartiteExtremalNumberSymm_spiderLongStarLeaf_two_eq_iff (n : ℕ) :
    bipartiteExtremalNumberSymm n (spiderLongStarLeaf 2) = 3 * n ↔ 3 ∣ n := by
  classical
  refine ⟨fun heq ↦ ?_, fun hdvd ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact dvd_zero 3
    · have hlt : 3 * n - 1 < bipartiteExtremalNumberSymm n (spiderLongStarLeaf 2) := by
        rw [heq]; omega
      rw [← Fintype.card_fin n, lt_bipartiteExtremalNumber_iff] at hlt
      obtain ⟨G, _, h_le, h_free, hgt⟩ := hlt
      have hle := card_edgeFinset_le_bipartiteExtremalNumber h_le h_free
      rw [Fintype.card_fin] at hle hgt
      have hle' : #G.edgeFinset ≤ 3 * n :=
        le_trans hle (bipartiteExtremalNumberSymm_spiderLongStarLeaf_two_le n)
      exact (extremal_spiderLongStarLeaf_two_iso_blockCompleteBipartiteGraph h_le h_free
        (by omega)).1
  · refine le_antisymm (bipartiteExtremalNumberSymm_spiderLongStarLeaf_two_le n) ?_
    obtain ⟨F', ⟨e⟩, hconn, hF'⟩ := spiderLongStarLeaf_two_iso_bipartite
    have hfree : (spiderLongStarLeaf 2).Free (blockCompleteBipartiteGraph n 3) :=
      (free_congr e (.refl (G := blockCompleteBipartiteGraph n 3))).mpr
        (free_blockCompleteBipartiteGraph_of_part_gt (by omega) hconn hF' (by omega))
    have hle := card_edgeFinset_le_bipartiteExtremalNumber
      (blockCompleteBipartiteGraph_le n 3) hfree
    rw [Fintype.card_fin, card_edgeFinset_blockCompleteBipartiteGraph (by omega)] at hle
    obtain ⟨q, rfl⟩ := hdvd
    have hdiv : (3 * q) / 3 = q := Nat.mul_div_right q (by omega)
    have hmod : (3 * q) % 3 = 0 := Nat.mul_mod_right 3 q
    rw [hdiv, hmod] at hle; linarith

end SmallTreesS311

end Papers.arxiv_2502_09052
