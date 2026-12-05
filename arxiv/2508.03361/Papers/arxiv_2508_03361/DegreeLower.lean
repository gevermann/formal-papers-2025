module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.StarModels
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exploration Lower Bound Based on Vertex Degree

Formalization of the bounded-degree exploration lower bound (`thm:bounded-degree-lower`,
Section 5.3) and intended-domain joint non-vacuity witnesses for Baguley, Göbel, Klodt, Skretas,
Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning Tree Models*
(`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `chainedStarProdGraph`, `chainedStarTree`, `chainedStarGraph`: $n$-vertex tree $T_i$ formed by
  chaining $k = n / (d - 1)$ copies of a $(d - 1)$-vertex star at centre $i \in [(d - 1) / 2]$
  along a path, together with their bounded-degree union graph (`sec:lowerdeg`, `fig:degree-lower`).
- `chainedStarTree_isTree`, `chainedStarTree_degree_le`, `chainedStarTree_degree_eq_of_three_le`,
  `chainedStarTree_injective`, `chainedStarGraph_natCard_neighborSet_le`: structural tree, maximum
  degree $\le d$ (sharp at $d$ for $k \ge 3$), and distinctness properties.
- `chainedStarNoncentres`, `visitTime_chainedStarNoncentres_ge`: non-centre set $L$ of size $n / 2$
  and bottleneck bound $t_{|L| - 1} \le T_{\mathcal{G}}(L)$.
- `card_sub_one_le_texp`, `bounded_degree_lower_bound`, `bounded_degree_lower_bound_degree`,
  `bounded_degree_lower_bound_underlying`: Theorem `thm:bounded-degree-lower` showing
  $\mathbb{P}[\mathrm{Texp}(\mathcal{G}) > \sqrt{d}\, n / 50] \ge 1 - e^{-\Omega(n)}$ on
  bounded-degree trees (`sec:lowerdeg`).
- `chainedStar_fig_example_nonvacuity`, `chainedStar_spanningTree_model_nonvacuity`,
  `star_and_online_model_nonvacuity`: intended-domain joint non-vacuity witnesses across the
  paper's main hypothesis bundles.

## Source correspondence

- Section 1.3 (`arXiv:2508.03361v1`, `main.tex` L274–276) & Section 5.3 (`main.tex` L1838–1975):
  `thm:bounded-degree-lower` and `fig:degree-lower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal BigOperators

/-! ### Chained-star trees and bounded-degree underlying graph (`sec:lowerdeg`) -/

/-- Chained-star tree $T_i$ on `Fin k × Fin (d - 1)`: within each block `j : Fin k` the vertices
form a star centered at `(j, i)`, and consecutive block centres `(j, i)` and `(j + 1, i)` are
joined by a path edge. -/
def chainedStarProdGraph (k d : ℕ) (i : Fin ((d - 1) / 2)) :
    SimpleGraph (Fin k × Fin (d - 1)) where
  Adj p₁ p₂ :=
    (p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 ∧ (p₁.2.1 = i.1 ∨ p₂.2.1 = i.1)) ∨
      (p₁.2.1 = i.1 ∧ p₂.2.1 = i.1 ∧ (p₁.1.1 + 1 = p₂.1.1 ∨ p₂.1.1 + 1 = p₁.1.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, hne, _⟩ | ⟨_, _, hstep⟩
    · exact hne rfl
    · omega⟩

@[simp]
theorem chainedStarProdGraph_adj (k d : ℕ) (i : Fin ((d - 1) / 2))
    (p₁ p₂ : Fin k × Fin (d - 1)) :
    (chainedStarProdGraph k d i).Adj p₁ p₂ ↔
      (p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 ∧ (p₁.2.1 = i.1 ∨ p₂.2.1 = i.1)) ∨
        (p₁.2.1 = i.1 ∧ p₂.2.1 = i.1 ∧ (p₁.1.1 + 1 = p₂.1.1 ∨ p₂.1.1 + 1 = p₁.1.1)) := by
  rw [chainedStarProdGraph]

/-- Computable decidability of adjacency in `chainedStarProdGraph`. -/
instance instDecidableRelChainedStarProdGraphAdj (k d : ℕ) (i : Fin ((d - 1) / 2)) :
    DecidableRel (chainedStarProdGraph k d i).Adj := fun p₁ p₂ ↦ by
  rw [chainedStarProdGraph_adj]
  infer_instance

/-- Chained-star tree $T_i$ on `Fin (k * (d - 1))` (`arXiv:2508.03361v1`, Section 5.3), obtained by
pulling back `chainedStarProdGraph k d i` along `finProdFinEquiv.symm`. -/
def chainedStarTree (k d : ℕ) (i : Fin ((d - 1) / 2)) : SimpleGraph (Fin (k * (d - 1))) :=
  SimpleGraph.comap finProdFinEquiv.symm (chainedStarProdGraph k d i)

theorem chainedStarTree_def (k d : ℕ) (i : Fin ((d - 1) / 2)) :
    chainedStarTree k d i =
      SimpleGraph.comap finProdFinEquiv.symm (chainedStarProdGraph k d i) := by
  rw [chainedStarTree]

@[simp]
theorem chainedStarTree_adj (k d : ℕ) (i : Fin ((d - 1) / 2)) (u v : Fin (k * (d - 1))) :
    (chainedStarTree k d i).Adj u v ↔
      (chainedStarProdGraph k d i).Adj (finProdFinEquiv.symm u) (finProdFinEquiv.symm v) := by
  rw [chainedStarTree]
  rfl

/-- Computable decidability of adjacency in `chainedStarTree`. -/
instance instDecidableRelChainedStarTreeAdj (k d : ℕ) (i : Fin ((d - 1) / 2)) :
    DecidableRel (chainedStarTree k d i).Adj := fun u v ↦ by
  rw [chainedStarTree_adj]
  infer_instance

/-- Graph isomorphism between `chainedStarTree k d i` and `chainedStarProdGraph k d i`. -/
def chainedStarTreeIso (k d : ℕ) (i : Fin ((d - 1) / 2)) :
    chainedStarTree k d i ≃g chainedStarProdGraph k d i :=
  SimpleGraph.Iso.comap finProdFinEquiv.symm (chainedStarProdGraph k d i)

/-- Underlying supergraph on `Fin (k * (d - 1))` obtained as the union of `chainedStarTree k d i`
over all `i : Fin ((d - 1) / 2)`. -/
def chainedStarGraph (k d : ℕ) : SimpleGraph (Fin (k * (d - 1))) :=
  ⨆ i : Fin ((d - 1) / 2), chainedStarTree k d i

theorem chainedStarGraph_def (k d : ℕ) :
    chainedStarGraph k d = ⨆ i : Fin ((d - 1) / 2), chainedStarTree k d i := by
  rw [chainedStarGraph]

/-- Every `chainedStarTree k d i` is a subgraph of `chainedStarGraph k d`. -/
theorem chainedStarTree_le_chainedStarGraph (k d : ℕ) (i : Fin ((d - 1) / 2)) :
    chainedStarTree k d i ≤ chainedStarGraph k d := by
  rw [chainedStarGraph_def]
  exact le_iSup (chainedStarTree k d) i

private lemma index_lt_pred {d : ℕ} (i : Fin ((d - 1) / 2)) : i.1 < d - 1 ∧ 3 ≤ d := by
  have hi := i.2
  omega

/-- Every edge of `chainedStarProdGraph k d i` touching block `u.1` is incident to the active
centre `(u.1, ⟨i.1, _⟩)` of that block. -/
private lemma adj_eq_block_centre {k d : ℕ} {i : Fin ((d - 1) / 2)}
    {u v : Fin k × Fin (d - 1)} (hadj : (chainedStarProdGraph k d i).Adj u v) :
    let iFin : Fin (d - 1) := ⟨i.1, (index_lt_pred i).1⟩
    u = (u.1, iFin) ∨ v = (u.1, iFin) := by
  intro iFin
  rw [chainedStarProdGraph_adj] at hadj
  rcases hadj with ⟨hblk, _, hr⟩ | ⟨hu, _, _⟩
  · rcases hr with hu | hv
    · left; exact Prod.ext rfl (Fin.ext hu)
    · right; exact Prod.ext hblk.symm (Fin.ext hv)
  · left; exact Prod.ext rfl (Fin.ext hu)

/-- Connectedness of `chainedStarProdGraph k d i` for `1 ≤ k`. -/
theorem chainedStarProdGraph_connected {k d : ℕ} (hk : 1 ≤ k) (i : Fin ((d - 1) / 2)) :
    (chainedStarProdGraph k d i).Connected := by
  have hd := index_lt_pred i
  let iFin : Fin (d - 1) := ⟨i.1, hd.1⟩
  let root : Fin k × Fin (d - 1) := (⟨0, hk⟩, iFin)
  have : Nonempty (Fin k × Fin (d - 1)) := ⟨root⟩
  have hspine : ∀ (m : ℕ) (hm : m < k),
      (chainedStarProdGraph k d i).Reachable root (⟨m, hm⟩, iFin) := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (Adj.reachable ?_)
      rw [chainedStarProdGraph_adj]
      exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
  have hblock : ∀ p : Fin k × Fin (d - 1),
      (chainedStarProdGraph k d i).Reachable (p.1, iFin) p := fun p ↦ by
    by_cases hp : p.2 = iFin
    · have heq : (p.1, iFin) = p := Prod.ext rfl hp.symm
      rw [heq]
    · refine Adj.reachable ?_
      rw [chainedStarProdGraph_adj]
      exact Or.inl ⟨rfl, Ne.symm hp, Or.inl rfl⟩
  exact SimpleGraph.Connected.mk fun u v ↦
    ((hspine u.1.1 u.1.2).trans (hblock u)).symm.trans ((hspine v.1.1 v.1.2).trans (hblock v))

/-- Every `chainedStarProdGraph k d i` (`1 ≤ k`) is a tree. -/
theorem chainedStarProdGraph_isTree {k d : ℕ} (hk : 1 ≤ k) (i : Fin ((d - 1) / 2)) :
    (chainedStarProdGraph k d i).IsTree := by
  have hd := index_lt_pred i
  let iFin : Fin (d - 1) := ⟨i.1, hd.1⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨chainedStarProdGraph_connected hk i, ?_⟩
  let intraFn : Fin k × {r : Fin (d - 1) // r ≠ iFin} → Sym2 (Fin k × Fin (d - 1)) :=
    fun p ↦ s((p.1, iFin), (p.1, p.2.1))
  let interFn : Fin (k - 1) → Sym2 (Fin k × Fin (d - 1)) :=
    fun j ↦ s((⟨j.1, by omega⟩, iFin), (⟨j.1 + 1, by omega⟩, iFin))
  let S_intra : Finset (Sym2 (Fin k × Fin (d - 1))) := Finset.univ.image intraFn
  let S_inter : Finset (Sym2 (Fin k × Fin (d - 1))) := Finset.univ.image interFn
  have hedge : (chainedStarProdGraph k d i).edgeSet =
      ((S_intra ∪ S_inter : Finset _) : Set _) := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [SimpleGraph.mem_edgeSet, chainedStarProdGraph_adj, Finset.mem_coe,
      Finset.mem_union, S_intra, S_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hblk, hne, hr⟩ | ⟨hu, hv, hstep⟩)
      · rcases hr with hu | hv
        · left
          have hru : u.2 = iFin := Fin.ext hu
          have hrv : v.2 ≠ iFin := fun h ↦ hne (hru.trans h.symm)
          exact ⟨(u.1, ⟨v.2, hrv⟩),
            congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext rfl hru.symm) (Prod.ext hblk rfl)⟩
        · left
          have hrv : v.2 = iFin := Fin.ext hv
          have hru : u.2 ≠ iFin := fun h ↦ hne (h.trans hrv.symm)
          refine ⟨(u.1, ⟨u.2, hru⟩), ?_⟩
          rw [Sym2.eq_swap]
          exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext hblk hrv.symm) (Prod.mk.eta)
      · right
        have hru : u.2 = iFin := Fin.ext hu
        have hrv : v.2 = iFin := Fin.ext hv
        rcases hstep with h12 | h21
        · refine ⟨⟨u.1.1, by omega⟩, ?_⟩
          exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext (Fin.ext rfl) hru.symm)
            (Prod.ext (Fin.ext h12) hrv.symm)
        · refine ⟨⟨v.1.1, by omega⟩, ?_⟩
          rw [Sym2.eq_swap]
          exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext (Fin.ext rfl) hrv.symm)
            (Prod.ext (Fin.ext h21) hru.symm)
    · rintro (⟨⟨j, r⟩, heq⟩ | ⟨j, heq⟩)
      · simp only [intraFn, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, Ne.symm r.2, Or.inl rfl⟩
        · exact Or.inl ⟨rfl, r.2, Or.inr rfl⟩
      · simp only [interFn, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
        · exact Or.inr ⟨rfl, rfl, Or.inr rfl⟩
  have hdisj : Disjoint S_intra S_inter := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    rcases Finset.mem_image.mp he1 with ⟨⟨j₁, r⟩, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨j₂, _, heq⟩
    simp only [intraFn, interFn, Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact r.2 (congrArg Prod.snd h2).symm
    · exact r.2 (congrArg Prod.snd h1).symm
  have hinj_intra : Function.Injective intraFn := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
    simp only [intraFn, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (by simpa using congrArg Prod.fst h1)
        (Subtype.ext (by simpa using congrArg Prod.snd h2))
    · have hsnd : iFin = r₂.1 := congrArg Prod.snd h1
      exact absurd hsnd.symm r₂.2
  have hinj_inter : Function.Injective interFn := by
    intro j₁ j₂ heq
    simp only [interFn, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (fun x ↦ x.1.1) h1)
    · have e1 := congrArg (fun x ↦ x.1.1) h1
      have e2 := congrArg (fun x ↦ x.1.1) h2
      dsimp only at e1 e2
      omega
  have hcard_sub : Fintype.card {r : Fin (d - 1) // r ≠ iFin} = d - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj_intra, Finset.card_image_of_injective _ hinj_inter,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcard_sub,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have : k * (d - 2) + (k - 1) + 1 = k * (d - 2) + k := by omega
  rw [this, show k * (d - 2) + k = k * ((d - 2) + 1) by ring]
  congr 1
  omega

/-- Every `chainedStarTree k d i` (`1 ≤ k`) is an `n`-vertex tree. -/
theorem chainedStarTree_isTree {k d : ℕ} (hk : 1 ≤ k) (i : Fin ((d - 1) / 2)) :
    (chainedStarTree k d i).IsTree := by
  have heq := (chainedStarTreeIso k d i).isTree_iff
  exact heq.mpr (chainedStarProdGraph_isTree hk i)

/-- Connectedness of `chainedStarTree k d i` for `1 ≤ k`. -/
theorem chainedStarTree_connected {k d : ℕ} (hk : 1 ≤ k) (i : Fin ((d - 1) / 2)) :
    (chainedStarTree k d i).Connected :=
  (chainedStarTree_isTree hk i).connected

/-- Every vertex in `chainedStarProdGraph k d i` (`1 ≤ k`) has degree at most `d`. -/
theorem chainedStarProdGraph_degree_le {k d : ℕ} (hk : 1 ≤ k) (i : Fin ((d - 1) / 2))
    (v : Fin k × Fin (d - 1)) :
    (chainedStarProdGraph k d i).degree v ≤ d := by
  have hd := index_lt_pred i
  let iFin : Fin (d - 1) := ⟨i.1, hd.1⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v.2 = iFin
  · let jPrev : Fin k := ⟨v.1.1 - 1, by omega⟩
    let jNext : Fin k := ⟨min (v.1.1 + 1) (k - 1), by omega⟩
    let S_intra : Finset (Fin k × Fin (d - 1)) :=
      (Finset.univ.erase iFin).image fun r ↦ (v.1, r)
    have hsub : (chainedStarProdGraph k d i).neighborFinset v ⊆
        insert (jPrev, iFin) (insert (jNext, iFin) S_intra) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, chainedStarProdGraph_adj] at hw
      simp only [Finset.mem_insert, S_intra, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true]
      rcases hw with ⟨hblk, hne, _⟩ | ⟨_, hwi, hstep⟩
      · right; right
        exact ⟨w.2, fun h ↦ hne (hv.trans h.symm), Prod.ext hblk rfl⟩
      · have hw2 : w.2 = iFin := Fin.ext hwi
        rcases hstep with h12 | h21
        · right; left
          refine Prod.ext (Fin.ext ?_) hw2
          dsimp only [jNext]
          rw [← h12, Nat.min_eq_left (by omega)]
        · left
          refine Prod.ext (Fin.ext ?_) hw2
          dsimp only [jPrev]
          omega
    have hcard_intra : S_intra.card = d - 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ iFin), Finset.card_univ, Fintype.card_fin]
      omega
    calc ((chainedStarProdGraph k d i).neighborFinset v).card
        ≤ (insert (jPrev, iFin) (insert (jNext, iFin) S_intra)).card := Finset.card_le_card hsub
      _ ≤ (insert (jNext, iFin) S_intra).card + 1 := Finset.card_insert_le _ _
      _ ≤ S_intra.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = d := by rw [hcard_intra]; omega
  · have hsub : (chainedStarProdGraph k d i).neighborFinset v ⊆ {(v.1, iFin)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases adj_eq_block_centre hw with h1 | h2
      · exact absurd (congrArg Prod.snd h1) hv
      · exact Finset.mem_singleton.mpr h2
    calc ((chainedStarProdGraph k d i).neighborFinset v).card
        ≤ ({(v.1, iFin)} : Finset _).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ d := by omega

/-- Every vertex in `chainedStarTree k d i` (`1 ≤ k`) has degree at most `d`. -/
theorem chainedStarTree_degree_le {k d : ℕ} (hk : 1 ≤ k) (i : Fin ((d - 1) / 2))
    (v : Fin (k * (d - 1))) :
    (chainedStarTree k d i).degree v ≤ d := by
  have heq := (chainedStarTreeIso k d i).degree_eq v
  have hfn : (chainedStarTreeIso k d i) v = finProdFinEquiv.symm v := by
    rw [chainedStarTreeIso]
    rfl
  rw [hfn] at heq
  rw [← heq]
  exact chainedStarProdGraph_degree_le hk i (finProdFinEquiv.symm v)

/-- Cardinality of `(chainedStarTree k d i).neighborSet v` is at most `d`. -/
theorem chainedStarTree_natCard_neighborSet_le {k d : ℕ} (hk : 1 ≤ k) (i : Fin ((d - 1) / 2))
    (v : Fin (k * (d - 1))) :
    Nat.card ((chainedStarTree k d i).neighborSet v) ≤ d := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact chainedStarTree_degree_le hk i v

/-- Sharpness of the degree bound: for `3 ≤ k`, the centre of block `1` in `chainedStarTree k d i`
has degree exactly `d`. -/
theorem chainedStarTree_degree_eq_of_three_le {k d : ℕ} (hk : 3 ≤ k) (i : Fin ((d - 1) / 2)) :
    (chainedStarTree k d i).degree
      (finProdFinEquiv
        ((⟨1, by omega⟩ : Fin k), (⟨i.1, by have := i.2; omega⟩ : Fin (d - 1)))) = d := by
  have hd := index_lt_pred i
  let iFin : Fin (d - 1) := ⟨i.1, hd.1⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  let v : Fin (k * (d - 1)) := finProdFinEquiv (j₁, iFin)
  have heq := (chainedStarTreeIso k d i).degree_eq v
  have hfn : (chainedStarTreeIso k d i) v = (j₁, iFin) := by
    rw [chainedStarTreeIso]
    exact finProdFinEquiv.symm_apply_apply (j₁, iFin)
  rw [hfn] at heq
  change _ = d
  rw [← heq, ← SimpleGraph.card_neighborFinset_eq_degree]
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₂ : Fin k := ⟨2, by omega⟩
  let S_intra : Finset (Fin k × Fin (d - 1)) :=
    (Finset.univ.erase iFin).image fun r ↦ (j₁, r)
  have hN_eq : (chainedStarProdGraph k d i).neighborFinset (j₁, iFin) =
      insert (j₀, iFin) (insert (j₂, iFin) S_intra) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, chainedStarProdGraph_adj, Finset.mem_insert,
      S_intra, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (⟨hblk, hne, _⟩ | ⟨_, hwi, hstep⟩)
      · right; right
        exact ⟨w.2, Ne.symm hne, Prod.ext hblk rfl⟩
      · have hw2 : w.2 = iFin := Fin.ext hwi
        rcases hstep with h12 | h21
        · right; left; exact Prod.ext (Fin.ext (by dsimp [j₁, j₂] at h12 ⊢; omega)) hw2
        · left; exact Prod.ext (Fin.ext (by dsimp [j₁, j₀] at h21 ⊢; omega)) hw2
    · rintro (rfl | rfl | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨rfl, rfl, Or.inr rfl⟩
      · exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Ne.symm hr, Or.inl rfl⟩
  have hnot1 : (j₂, iFin) ∉ S_intra := by
    simp only [S_intra, Finset.mem_image, not_exists, not_and]
    intro r _ h
    have hj := congrArg (fun x ↦ x.1.1) h
    dsimp only [j₁, j₂] at hj
    omega
  have hnot0 : (j₀, iFin) ∉ insert (j₂, iFin) S_intra := by
    simp only [Finset.mem_insert, S_intra, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun h ↦ ?_, fun r _ h ↦ ?_⟩
    · have hj := congrArg (fun x ↦ x.1.1) h
      dsimp only [j₀, j₂] at hj
      omega
    · have hj := congrArg (fun x ↦ x.1.1) h
      dsimp only [j₀, j₁] at hj
      omega
  rw [hN_eq, Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1,
    Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2),
    Finset.card_erase_of_mem (Finset.mem_univ iFin), Finset.card_univ, Fintype.card_fin]
  omega

/-- Every vertex in the union supergraph `chainedStarGraph k d` (`1 ≤ k`) also has degree at
most `d` (`arXiv:2508.03361v1`, Section 1.3 & Section 5.3). -/
theorem chainedStarGraph_natCard_neighborSet_le {k d : ℕ} (hk : 1 ≤ k)
    (v : Fin (k * (d - 1))) :
    Nat.card ((chainedStarGraph k d).neighborSet v) ≤ d := by
  classical
  let p := finProdFinEquiv.symm v
  by_cases hp : p.2.1 < (d - 1) / 2
  · let i₀ : Fin ((d - 1) / 2) := ⟨p.2.1, hp⟩
    have hset_eq : (chainedStarGraph k d).neighborSet v =
        (chainedStarTree k d i₀).neighborSet v := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, chainedStarGraph_def, SimpleGraph.iSup_adj,
        chainedStarTree_adj]
      constructor
      · rintro ⟨i, hadj⟩
        by_cases hi : i = i₀
        · rwa [← hi]
        · have hp_ne : p.2.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
          rcases adj_eq_block_centre hadj with h1 | h2
          · exact absurd (congrArg (fun x ↦ x.2.1) h1) hp_ne
          · rw [chainedStarProdGraph_adj]
            refine Or.inl ⟨(congrArg Prod.fst h2).symm, ?_, Or.inl rfl⟩
            intro hr
            apply hp_ne
            have hw : (finProdFinEquiv.symm w).2.1 = i.1 := congrArg (fun x ↦ x.2.1) h2
            rwa [← hr] at hw
      · intro hadj
        exact ⟨i₀, hadj⟩
    rw [hset_eq]
    exact chainedStarTree_natCard_neighborSet_le hk i₀ v
  · let S_centres : Finset (Fin (k * (d - 1))) :=
      (Finset.univ : Finset (Fin ((d - 1) / 2))).image fun i ↦
        finProdFinEquiv (p.1, ⟨i.1, (index_lt_pred i).1⟩)
    have hsub : (chainedStarGraph k d).neighborSet v ⊆ (S_centres : Set _) := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet, chainedStarGraph_def, SimpleGraph.iSup_adj] at hw
      rcases hw with ⟨i, hadj⟩
      rw [chainedStarTree_adj] at hadj
      rcases adj_eq_block_centre hadj with h1 | h2
      · exfalso
        have hlt : p.2.1 < (d - 1) / 2 := by
          have := congrArg (fun x ↦ x.2.1) h1
          dsimp only [p] at this ⊢
          rw [this]
          exact i.2
        exact hp hlt
      · rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨i, Finset.mem_univ i, ?_⟩
        calc finProdFinEquiv (p.1, ⟨i.1, (index_lt_pred i).1⟩)
            = finProdFinEquiv (finProdFinEquiv.symm w) := congrArg finProdFinEquiv h2.symm
          _ = w := finProdFinEquiv.apply_symm_apply w
    calc Nat.card ((chainedStarGraph k d).neighborSet v)
        ≤ Nat.card (S_centres : Set (Fin (k * (d - 1)))) :=
          Nat.card_mono (Set.toFinite _) hsub
      _ = S_centres.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      _ ≤ (Finset.univ : Finset (Fin ((d - 1) / 2))).card := Finset.card_image_le
      _ = (d - 1) / 2 := by rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ d := by omega

/-- Distinct indices `i₁ ≠ i₂` in `Fin ((d - 1) / 2)` yield distinct trees `chainedStarTree k d i`.
-/
theorem chainedStarTree_injective {k d : ℕ} (hk : 1 ≤ k) :
    Function.Injective (chainedStarTree k d) := by
  intro i₁ i₂ hEq
  have hm_pos : 1 ≤ (d - 1) / 2 := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₁.2)
  have hm_lt : (d - 1) / 2 < d - 1 := by omega
  let u := finProdFinEquiv ((⟨0, hk⟩ : Fin k), (⟨(d - 1) / 2, hm_lt⟩ : Fin (d - 1)))
  let v := finProdFinEquiv ((⟨0, hk⟩ : Fin k), (⟨i₁.1, (index_lt_pred i₁).1⟩ : Fin (d - 1)))
  have hadj₁ : (chainedStarTree k d i₁).Adj u v := by
    rw [chainedStarTree_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      chainedStarProdGraph_adj]
    exact Or.inl ⟨rfl, fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt i₁.2), Or.inr rfl⟩
  rw [hEq, chainedStarTree_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    chainedStarProdGraph_adj] at hadj₁
  rcases hadj₁ with ⟨_, _, h | h⟩ | ⟨h, _, _⟩
  · exact absurd h (Nat.ne_of_gt i₂.2)
  · exact Fin.ext h
  · exact absurd h (Nat.ne_of_gt i₂.2)

/-! ### Non-centre bottleneck in chained-star temporal graphs -/

/-- Set $L = \bigcup_{j = 1}^k L_j$ of non-centre vertices in `Fin (k * (d - 1))`, consisting of
vertices whose intra-block index satisfies `(d - 1) / 2 ≤ r`. -/
def chainedStarNoncentres (k d : ℕ) : Finset (Fin (k * (d - 1))) :=
  Finset.univ.filter fun v ↦ (d - 1) / 2 ≤ (finProdFinEquiv.symm v).2.1

theorem chainedStarNoncentres_def (k d : ℕ) :
    chainedStarNoncentres k d =
      Finset.univ.filter fun v ↦ (d - 1) / 2 ≤ (finProdFinEquiv.symm v).2.1 := by
  rw [chainedStarNoncentres]

@[simp]
theorem mem_chainedStarNoncentres_iff {k d : ℕ} {v : Fin (k * (d - 1))} :
    v ∈ chainedStarNoncentres k d ↔ (d - 1) / 2 ≤ (finProdFinEquiv.symm v).2.1 := by
  simp [chainedStarNoncentres]

/-- For odd `d`, `chainedStarNoncentres k d` has exact cardinality `k * ((d - 1) / 2) = n / 2`. -/
theorem card_chainedStarNoncentres {k d : ℕ} (hodd : Odd d) :
    (chainedStarNoncentres k d).card = k * ((d - 1) / 2) := by
  rcases hodd with ⟨m, rfl⟩
  have hm_eq : (2 * m + 1 - 1) / 2 = m := by omega
  let S_prod : Finset (Fin k × Fin (2 * m + 1 - 1)) :=
    Finset.univ ×ˢ (Finset.univ.filter fun r : Fin (2 * m + 1 - 1) ↦ m ≤ r.1)
  have himg : chainedStarNoncentres k (2 * m + 1) = S_prod.image finProdFinEquiv := by
    ext v
    simp only [mem_chainedStarNoncentres_iff, hm_eq, S_prod, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hv ↦ ⟨finProdFinEquiv.symm v, hv, finProdFinEquiv.apply_symm_apply v⟩,
      fun ⟨p, hp, hpv⟩ ↦ by subst hpv; simpa using hp⟩
  have hcard_r : (Finset.univ.filter fun r : Fin (2 * m + 1 - 1) ↦ m ≤ r.1).card = m := by
    let shiftFn : Fin m → Fin (2 * m + 1 - 1) := fun a ↦ ⟨m + a.1, by omega⟩
    have hinj : Function.Injective shiftFn := fun a b h ↦ by
      have hv := congrArg Fin.val h
      dsimp only [shiftFn] at hv
      exact Fin.ext (by omega)
    have heq : (Finset.univ.filter fun r : Fin (2 * m + 1 - 1) ↦ m ≤ r.1) =
        Finset.univ.image shiftFn := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, shiftFn]
      exact ⟨fun hr ↦ ⟨⟨r.1 - m, by omega⟩, Fin.ext (by simp; omega)⟩,
        fun ⟨a, ha⟩ ↦ by rw [← ha]; simp⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [himg, Finset.card_image_of_injective _ finProdFinEquiv.injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, hcard_r, hm_eq]

/-- Any segment of a temporal walk on `chainedStarProdGraph k d (X ·)` whose start and end vertices
both lie in `{(j, r) | (d - 1) / 2 ≤ r}` must repeat a snapshot index `X (w.times s)`. -/
private lemma chainedStarProd_subwalk_repeat {k d T : ℕ} (X : ℕ → Fin ((d - 1) / 2))
    {u₀ u_end : Fin k × Fin (d - 1)}
    (w : TemporalWalk (fun s ↦ chainedStarProdGraph k d (X s)) T u₀ u_end)
    {a b : Fin (w.length + 1)} (hab : a < b)
    (ha : (d - 1) / 2 ≤ (w.verts a).2.1) (hb : (d - 1) / 2 ≤ (w.verts b).2.1) :
    ∃ p q : Fin w.length, a.1 ≤ p.1 ∧ p < q ∧ q.1 < b.1 ∧ X (w.times p) = X (w.times q) := by
  by_contra hno
  push Not at hno
  let j := (w.verts a).1
  have hind : ∀ (r : ℕ) (hr : r < b.1 - a.1),
      w.verts ⟨a.1 + r + 1, by omega⟩ =
        (j, ⟨(X (w.times ⟨a.1 + r, by omega⟩)).1, (index_lt_pred _).1⟩) := by
    intro r
    induction r with
    | zero =>
      intro hr
      let s₀ : Fin w.length := ⟨a.1, by omega⟩
      have hadj := w.adj s₀
      have hc0 : s₀.castSucc = a := Fin.ext rfl
      have hs0 : s₀.succ = ⟨a.1 + 0 + 1, by omega⟩ := Fin.ext (by simp [s₀])
      rw [hc0, hs0] at hadj
      rcases adj_eq_block_centre hadj with h1 | h2
      · exfalso
        have hlt : (w.verts a).2.1 < (d - 1) / 2 := by
          rw [congrArg (fun x ↦ x.2.1) h1]
          exact (X (w.times s₀)).2
        omega
      · exact h2
    | succ r ih =>
      intro hr
      have ihr := ih (by omega)
      let s_prev : Fin w.length := ⟨a.1 + r, by omega⟩
      let s_curr : Fin w.length := ⟨a.1 + (r + 1), by omega⟩
      have hadj := w.adj s_curr
      have hc : s_curr.castSucc = ⟨a.1 + r + 1, by omega⟩ := Fin.ext (by simp [s_curr]; omega)
      have hs : s_curr.succ = ⟨a.1 + (r + 1) + 1, by omega⟩ := Fin.ext (by simp [s_curr])
      rw [hc, hs] at hadj
      have hfst : (w.verts ⟨a.1 + r + 1, by omega⟩).1 = j := by rw [ihr]
      rcases adj_eq_block_centre hadj with h1 | h2
      · exfalso
        rw [hfst] at h1
        have hX_eq : X (w.times s_prev) = X (w.times s_curr) :=
          Fin.ext (congrArg (fun x ↦ x.2.1) (ihr.symm.trans h1))
        exact hno s_prev s_curr (by simp [s_prev])
          (Fin.mk_lt_mk.mpr (by simp))
          (by simp [s_curr]; omega) hX_eq
      · rwa [hfst] at h2
  have hab_val : a.1 < b.1 := hab
  have hlast := hind (b.1 - a.1 - 1) (by omega)
  have hb_idx : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin (w.length + 1)) = b := by
    ext; simp; omega
  rw [hb_idx] at hlast
  have hlt : (w.verts b).2.1 < (d - 1) / 2 := by
    rw [congrArg (fun x ↦ x.2.1) hlast]
    exact (X _).2
  omega

/-- Bottleneck lower bound (`arXiv:2508.03361v1`, Section 5.3, `main.tex` L1958–1961): for any
snapshot index sequence `X : ℕ → Fin ((d - 1) / 2)` (`Odd d`, `5 ≤ d`, `1 ≤ k`), visiting all
`ℓ = k * ((d - 1) / 2)` non-centres of `G t = chainedStarTree k d (X t)` takes at least
`collisionTime X (ℓ - 1)` snapshots from every starting vertex. -/
theorem visitTime_chainedStarNoncentres_ge {k d : ℕ} (hodd : Odd d) (hd : 5 ≤ d) (hk : 1 ≤ k)
    (X : ℕ → Fin ((d - 1) / 2)) :
    let G : TemporalGraph (Fin (k * (d - 1))) := fun t ↦ chainedStarTree k d (X t)
    let L := chainedStarNoncentres k d
    ((collisionTime X (L.card - 1) : ℕ) : ℕ∞) ≤ visitTime G (L : Set (Fin (k * (d - 1)))) := by
  classical
  intro G L
  have hL_card : L.card = k * ((d - 1) / 2) := card_chainedStarNoncentres hodd
  have hm_ge2 : 2 ≤ (d - 1) / 2 := by omega
  have hL_ge2 : 2 ≤ L.card := by rw [hL_card]; nlinarith
  have hlower_v0 : ∀ v₀ : Fin (k * (d - 1)),
      ((collisionTime X (L.card - 1) : ℕ) : ℕ∞) ≤ visitTimeFrom G (L : Set _) v₀ := by
    intro v₀
    by_contra hnot
    push Not at hnot
    have hpos : 0 < collisionTime X (L.card - 1) := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hnot
      exact not_lt_of_ge bot_le hnot
    let T := collisionTime X (L.card - 1) - 1
    have hle : visitTimeFrom G (L : Set _) v₀ ≤ (T : ℕ∞) := by
      by_contra hgt
      push Not at hgt
      have hlt_all : ∀ x ∈ (Nat.cast : ℕ → ℕ∞) '' {T' : ℕ | ExploresIn G (L : Set _) v₀ T'},
          ((collisionTime X (L.card - 1) : ℕ) : ℕ∞) ≤ x := by
        rintro _ ⟨T', hT', rfl⟩
        have hT_lt_T' : T < T' := by
          by_contra hle'
          exact not_le_of_gt hgt ((visitTimeFrom_le_natCast_iff G (L : Set _) v₀ T).mpr
            (exploresIn_mono (Nat.not_lt.mp hle') hT'))
        exact_mod_cast (show collisionTime X (L.card - 1) ≤ T' by omega)
      exact not_lt_of_ge (le_sInf hlt_all) hnot
    rcases (visitTimeFrom_le_natCast_iff G (L : Set _) v₀ T).mp hle with ⟨u_end, w, hL_vis⟩
    let w_prod : TemporalWalk (fun s ↦ chainedStarProdGraph k d (X s)) T
        (finProdFinEquiv.symm v₀) (finProdFinEquiv.symm u_end) :=
      { length := w.length
        verts := fun idx ↦ finProdFinEquiv.symm (w.verts idx)
        times := w.times
        start_eq := congrArg finProdFinEquiv.symm w.start_eq
        end_eq := congrArg finProdFinEquiv.symm w.end_eq
        times_lt := w.times_lt
        times_strictMono := w.times_strictMono
        adj := fun idx ↦ (chainedStarTree_adj k d (X (w.times idx)) _ _).mp (w.adj idx) }
    have hex_idx : ∀ x : L, ∃ m : Fin (w.length + 1), w.verts m = x.1 :=
      fun x ↦ hL_vis (Finset.mem_coe.mpr x.2)
    let firstIdx : L → Fin (w.length + 1) := fun x ↦ Finset.min'
      (Finset.univ.filter fun m : Fin (w.length + 1) ↦ w.verts m = x.1)
      ⟨Classical.choose (hex_idx x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hex_idx x)⟩⟩
    have hfirst_vert : ∀ x : L, w.verts (firstIdx x) = x.1 := fun x ↦ by
      have hmem := Finset.min'_mem
        (Finset.univ.filter fun m : Fin (w.length + 1) ↦ w.verts m = x.1)
        ⟨Classical.choose (hex_idx x),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hex_idx x)⟩⟩
      exact (Finset.mem_filter.mp hmem).2
    have hfirst_inj : Function.Injective firstIdx := fun x y hEq ↦
      Subtype.ext (by rw [← hfirst_vert x, hEq, hfirst_vert y])
    let M : Finset (Fin (w.length + 1)) := Finset.univ.image firstIdx
    have hM_card : M.card = L.card := by
      rw [Finset.card_image_of_injective _ hfirst_inj, Finset.card_univ, Fintype.card_coe]
    let mIdx : ℕ → Fin (w.length + 1) := fun r ↦
      if hr : r < M.card then M.orderEmbOfFin rfl ⟨r, hr⟩ else Fin.last w.length
    have hm_mem : ∀ r < L.card, mIdx r ∈ M := fun r hr ↦ by
      have hr' : r < M.card := hM_card ▸ hr
      simp only [mIdx, hr', ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem M rfl ⟨r, hr'⟩
    have hm_strict : ∀ r, r + 1 < L.card → mIdx r < mIdx (r + 1) := fun r hr ↦ by
      have hr1 : r < M.card := hM_card ▸ (by omega)
      have hr2 : r + 1 < M.card := hM_card ▸ hr
      simp only [mIdx, hr1, hr2, ↓reduceDIte]
      exact (M.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    have hm_in_L : ∀ r < L.card, (d - 1) / 2 ≤ (w_prod.verts (mIdx r)).2.1 := fun r hr ↦ by
      rcases Finset.mem_image.mp (hm_mem r hr) with ⟨x, _, hEq⟩
      change (d - 1) / 2 ≤ (finProdFinEquiv.symm (w.verts (mIdx r))).2.1
      rw [← hEq, hfirst_vert]
      exact mem_chainedStarNoncentres_iff.mp x.2
    have hsub_rep : ∀ r, r + 1 < L.card →
        ∃ p q : Fin w.length, (mIdx r).1 ≤ p.1 ∧ p < q ∧ q.1 < (mIdx (r + 1)).1 ∧
          X (w.times p) = X (w.times q) := fun r hr ↦
      chainedStarProd_subwalk_repeat X w_prod (hm_strict r hr) (hm_in_L r (by omega))
        (hm_in_L (r + 1) hr)
    let a : ℕ → ℕ := fun r ↦
      if hr : r + 1 < L.card then w.times (Classical.choose (hsub_rep r hr)) else 0
    let b : ℕ → ℕ := fun r ↦
      if hr : r + 1 < L.card then
        w.times (Classical.choose (Classical.choose_spec (hsub_rep r hr))) + 1
      else 0
    have hcol_le : collisionTime X (L.card - 1) ≤ T := by
      refine collisionTime_le_of_disjoint_repeats X (L.card - 1) T a b ?_ ?_ ?_
      · intro r hr
        have hr' : r + 1 < L.card := by omega
        simp only [a, b, hr', ↓reduceDIte]
        have hspec := Classical.choose_spec (Classical.choose_spec (hsub_rep r hr'))
        rw [hasRepeatIn_iff]
        exact ⟨w.times _, w.times _, le_rfl, w.times_strictMono hspec.2.1, Nat.lt_succ_self _,
          hspec.2.2.2⟩
      · intro r hr
        have hr1 : r + 1 < L.card := by omega
        have hr2 : (r + 1) + 1 < L.card := by omega
        simp only [a, b, hr1, hr2, ↓reduceDIte]
        have hspec1 := Classical.choose_spec (Classical.choose_spec (hsub_rep r hr1))
        have hspec2 := Classical.choose_spec (Classical.choose_spec (hsub_rep (r + 1) hr2))
        have hq_lt_p :
            Classical.choose (Classical.choose_spec (hsub_rep r hr1)) <
              Classical.choose (hsub_rep (r + 1) hr2) :=
          Fin.mk_lt_mk.mpr (lt_of_lt_of_le hspec1.2.2.1 hspec2.1)
        exact Nat.succ_le_of_lt (w.times_strictMono hq_lt_p)
      · intro r hr
        have hr' : r + 1 < L.card := by omega
        simp only [b, hr', ↓reduceDIte]
        exact Nat.succ_le_of_lt (w.times_lt _)
    omega
  have hv₀ : Fin (k * (d - 1)) := ⟨0, Nat.mul_pos hk (by omega)⟩
  exact (hlower_v0 hv₀).trans (le_iSup (visitTimeFrom G (L : Set _)) hv₀)

/-! ### Deterministic walk bound and Theorem `thm:bounded-degree-lower` -/

/-- Deterministic lower bound: exploring all vertices of a finite nonempty vertex set `V` requires
at least `|V| - 1` snapshots. -/
theorem card_sub_one_le_texp {V : Type*} [Fintype V] [Nonempty V] (G : TemporalGraph V) :
    ((Fintype.card V - 1 : ℕ) : ℕ∞) ≤ texp G := by
  cases h : texp G with
  | top => exact le_top
  | coe T =>
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rcases ((texp_le_natCast_iff G T).mp (le_of_eq h)) v₀ with ⟨_, w, hw⟩
    have hsurj : Function.Surjective w.verts := fun x ↦ hw (Set.mem_univ x)
    have hcard_verts : Fintype.card V ≤ w.length + 1 := by
      simpa using Fintype.card_le_of_surjective w.verts hsurj
    let toFinT : Fin w.length → Fin T := fun idx ↦ ⟨w.times idx, w.times_lt idx⟩
    have hinj_times : Function.Injective toFinT := fun a b hab ↦
      w.times_strictMono.injective (congrArg Fin.val hab)
    have hlen_le : w.length ≤ T := by
      simpa using Fintype.card_le_of_injective toFinT hinj_times
    exact_mod_cast (show Fintype.card V - 1 ≤ T by omega)

private lemma measurableSet_texp_le {V : Type*} [Finite V] (T : ℕ) :
    MeasurableSet {G : TemporalGraph V | texp G ≤ (T : ℕ∞)} := by
  let proj : TemporalGraph V → (Fin T → SimpleGraph V) := fun G idx ↦ G idx.1
  have hcongr : ∀ G₁ G₂ : TemporalGraph V, (∀ s < T, G₁ s = G₂ s) →
      (texp G₁ ≤ (T : ℕ∞) ↔ texp G₂ ≤ (T : ℕ∞)) := by
    intro G₁ G₂ hG
    simp only [texp_le_natCast_iff]
    refine forall_congr' fun v ↦ ?_
    have hexp : ∀ (H₁ H₂ : TemporalGraph V), (∀ s < T, H₁ s = H₂ s) →
        ExploresIn H₁ Set.univ v T → ExploresIn H₂ Set.univ v T := by
      rintro H₁ H₂ hH ⟨u, w, hw⟩
      exact ⟨u,
        { length := w.length
          verts := w.verts
          times := w.times
          start_eq := w.start_eq
          end_eq := w.end_eq
          times_lt := w.times_lt
          times_strictMono := w.times_strictMono
          adj := fun idx ↦ by rw [← hH (w.times idx) (w.times_lt idx)]; exact w.adj idx }, hw⟩
    exact ⟨hexp G₁ G₂ hG, hexp G₂ G₁ fun s hs ↦ (hG s hs).symm⟩
  have hpre : {G : TemporalGraph V | texp G ≤ (T : ℕ∞)} =
      proj ⁻¹' {H : Fin T → SimpleGraph V |
        texp (fun s ↦ if hs : s < T then H ⟨s, hs⟩ else ⊥) ≤ (T : ℕ∞)} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hcongr G _ fun s hs ↦ by simp [proj, hs]
  rw [hpre]
  exact (Measurable.of_eval fun idx ↦ measurable_pi_apply idx.1) MeasurableSet.of_discrete

private lemma ofReal_lt_toENNReal_iff_not_le_floor {x : ℝ} (hx : 0 ≤ x) (e : ℕ∞) :
    ENNReal.ofReal x < ENat.toENNReal e ↔ ¬ (e ≤ ((⌊x⌋₊ : ℕ) : ℕ∞)) := by
  cases e with
  | top => simp [ENNReal.ofReal_lt_top]
  | coe m =>
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [ENat.toENNReal_coe, Nat.cast_le, not_le]
      rw [← ENNReal.ofReal_natCast m,
        ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
      exact (Nat.floor_lt hx).symm

private lemma small_degree_det_lt {k d : ℕ} (hd5 : 5 ≤ d) (hd_hi : d ≤ 2401) (hk : 1 ≤ k) :
    Real.sqrt d * ((k * (d - 1) : ℕ) : ℝ) / 50 < ((k * (d - 1) - 1 : ℕ) : ℝ) := by
  let n := k * (d - 1)
  have hn4 : 4 ≤ n := by
    have hd4 : 4 ≤ d - 1 := by omega
    dsimp only [n]
    nlinarith
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn_sub]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hd51 : d ≤ 51
  · have hsqrt8 : Real.sqrt d < 8 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact_mod_cast (show d < 64 by omega)
    have hn4_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hmul : Real.sqrt d * (n : ℝ) < 8 * (n : ℝ) :=
      mul_lt_mul_of_pos_right hsqrt8 hn_pos
    linarith
  · have hn51 : 51 ≤ n := by
      have hd51' : 51 ≤ d - 1 := by omega
      dsimp only [n]
      nlinarith
    have hn51_real : (51 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn51
    have hsqrt49 : Real.sqrt d ≤ 49 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by exact_mod_cast (show d ≤ 2401 by omega)⟩
    have hmul : Real.sqrt d * (n : ℝ) ≤ 49 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt49 (le_of_lt hn_pos)
    linarith

private lemma large_degree_mean_gap {k d : ℕ} (hodd : Odd d) (hd : 2403 ≤ d) (hk : 1 ≤ k) :
    let m := (d - 1) / 2
    let ℓ := k * m
    let n := k * (d - 1)
    let Eτ := ∫ Y : ℕ → Fin m, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure m)
    (1 / 5 : ℝ) * Real.sqrt d * (n : ℝ) ≤
      ((ℓ - 1 : ℕ) : ℝ) * Eτ - Real.sqrt d * (n : ℝ) / 50 := by
  intro m ℓ n Eτ
  rcases hodd with ⟨m', hm'_eq⟩
  have hm_eq : m = m' := by dsimp only [m]; omega
  have hd_eq : d = 2 * m + 1 := by omega
  have hm_ge : 1201 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hn_eq : n = 2 * ℓ := by dsimp only [n, ℓ]; rw [hd_eq, Nat.add_sub_cancel]; ring
  have hℓ_ge : 1201 ≤ ℓ := by dsimp only [ℓ]; nlinarith
  have hEτ_lb := (integral_birthdayGap_bounds hm_pos).1
  have hsqrt_d_ge : 8 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
    exact_mod_cast (show 64 ≤ d by omega)
  have h11_20 : (11 / 20 : ℝ) * Real.sqrt d ≤ Real.sqrt (Real.pi * (m : ℝ) / 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hm_real : (1201 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hd_real : (d : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hd_eq
    rw [hd_real]
    nlinarith
  have hhalf_d : (1 / 2 : ℝ) * Real.sqrt d ≤ Eτ := by
    dsimp only [Eτ]
    linarith
  have hℓ_sub : (9 / 20 : ℝ) * (n : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
    have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hℓ_real : (1201 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
    have hn_real : (n : ℝ) = 2 * (ℓ : ℝ) := by exact_mod_cast hn_eq
    rw [hsub, hn_real]
    linarith
  have hprod : (9 / 40 : ℝ) * (Real.sqrt d * (n : ℝ)) ≤ ((ℓ - 1 : ℕ) : ℝ) * Eτ := by
    have h1 := mul_le_mul hℓ_sub hhalf_d (by positivity) (by positivity)
    linarith
  have hnonneg : 0 ≤ Real.sqrt d * (n : ℝ) := by positivity
  nlinarith

private lemma collisionTime_tail_ge {k d : ℕ} (hodd : Odd d) (hd : 2403 ≤ d) (hk : 1 ≤ k) :
    let m := (d - 1) / 2
    let ℓ := k * m
    let n := k * (d - 1)
    1 - Real.exp (-(1 / 7200000 : ℝ) * (n : ℝ)) ≤
      (unifSeqMeasure m).real
        {X : ℕ → Fin m | Real.sqrt d * (n : ℝ) / 50 < (collisionTime X (ℓ - 1) : ℝ)} := by
  intro m ℓ n
  rcases hodd with ⟨m', hm'_eq⟩
  have hm_eq : m = m' := by dsimp only [m]; omega
  have hd_eq : d = 2 * m + 1 := by omega
  have hm_ge : 1201 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hn_eq : n = 2 * ℓ := by dsimp only [n, ℓ]; rw [hd_eq, Nat.add_sub_cancel]; ring
  have hℓ_ge : 1201 ≤ ℓ := by dsimp only [ℓ]; nlinarith
  have : IsProbabilityMeasure (unifSeqMeasure m) := isProbabilityMeasure_unifSeqMeasure hm_pos
  let Eτ := ∫ Y : ℕ → Fin m, (birthdayGap Y 0 : ℝ) ∂(unifSeqMeasure m)
  have hgap : (1 / 5 : ℝ) * Real.sqrt d * (n : ℝ) ≤
      ((ℓ - 1 : ℕ) : ℝ) * Eτ - Real.sqrt d * (n : ℝ) / 50 :=
    large_degree_mean_gap ⟨m', hm'_eq⟩ hd hk
  let A : Set (ℕ → Fin m) :=
    {X | Real.sqrt d * (n : ℝ) / 50 < (collisionTime X (ℓ - 1) : ℝ)}
  have hnat_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (hnat_meas.comp (measurable_collisionTime m (ℓ - 1)))
  by_cases hn_big : 18000 ≤ n
  · let t : ℝ := (1 / 5 : ℝ) * Real.sqrt d * (n : ℝ)
    have ht_nonneg : 0 ≤ t := by positivity
    have hcompl_sub : Aᶜ ⊆
        {X : ℕ → Fin m | t ≤ |(collisionTime X (ℓ - 1) : ℝ) - ((ℓ - 1 : ℕ) : ℝ) * Eτ|} := by
      intro X hX
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hX ⊢
      have hdiff : t ≤ ((ℓ - 1 : ℕ) : ℝ) * Eτ - (collisionTime X (ℓ - 1) : ℝ) := by
        dsimp only [t]; linarith
      exact hdiff.trans (le_abs_self _ |>.trans_eq (abs_sub_comm _ _))
    have hconc := (measureReal_mono hcompl_sub).trans
      (birthday_sum_concentration_explicit hm_pos (ℓ - 1) ht_nonneg)
    have hexp_le : 2 * Real.exp (-t ^ 2 / (1440 * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ))) ≤
        Real.exp (-(1 / 7200000 : ℝ) * (n : ℝ)) := by
      have ht_sq : t ^ 2 = (1 / 25 : ℝ) * (d : ℝ) * (n : ℝ) ^ 2 := by
        dsimp only [t]
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        ring
      have hℓ_le : ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 : ℓ - 1 ≤ ℓ := Nat.sub_le ℓ 1
        have h2 : (ℓ : ℝ) = (n : ℝ) / 2 := by
          have : (n : ℝ) = 2 * (ℓ : ℝ) := by exact_mod_cast hn_eq
          linarith
        linarith [show ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast h1]
      have hm_le : (m : ℝ) ≤ (d : ℝ) / 2 := by
        have : (d : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hd_eq
        linarith
      have hden_pos : 0 < 1440 * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) := by
        have : 0 < ℓ - 1 := by omega
        positivity
      have hden_le : 1440 * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) ≤ 360 * (d : ℝ) * (n : ℝ) := by
        have h1 : ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) ≤ ((n : ℝ) / 2) * ((d : ℝ) / 2) :=
          mul_le_mul hℓ_le hm_le (Nat.cast_nonneg m) (by positivity)
        linarith
      have hquot : (n : ℝ) / 9000 ≤ t ^ 2 / (1440 * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9000) hden_pos, ht_sq]
        have hdn_nonneg : 0 ≤ (d : ℝ) * (n : ℝ) := by positivity
        nlinarith
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hn_real : (18000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
      calc 2 * Real.exp (-t ^ 2 / (1440 * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ)))
          ≤ 2 * Real.exp (-(n : ℝ) / 9000) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
            rw [neg_div, neg_div]
            exact neg_le_neg hquot
        _ ≤ Real.exp 1 * Real.exp (-(n : ℝ) / 9000) :=
            mul_le_mul_of_nonneg_right h2_le_e (Real.exp_nonneg _)
        _ = Real.exp (1 - (n : ℝ) / 9000) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(1 / 7200000 : ℝ) * (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            linarith
    have hcompl_prob : (unifSeqMeasure m).real Aᶜ = 1 - (unifSeqMeasure m).real A := by
      rw [measureReal_compl hA_meas, probReal_univ]
    linarith [hconc.trans hexp_le]
  · push Not at hn_big
    let M_cap : ℝ := (((ℓ - 1) * (m + 1) : ℕ) : ℝ)
    have hint_gap : ∀ j : ℕ,
        Integrable (fun X : ℕ → Fin m ↦ (birthdayGap X j : ℝ)) (unifSeqMeasure m) := fun j ↦ by
      refine Integrable.of_bound (hnat_meas.comp (measurable_birthdayGap m j)).aestronglyMeasurable
        ((m + 1 : ℕ) : ℝ) (Filter.Eventually.of_forall fun X ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hb := birthdayGap_le_card_add_one X j
      rw [Fintype.card_fin] at hb
      exact_mod_cast hb
    have hint_col :
        Integrable (fun X : ℕ → Fin m ↦ (collisionTime X (ℓ - 1) : ℝ)) (unifSeqMeasure m) := by
      have heq : (fun X : ℕ → Fin m ↦ (collisionTime X (ℓ - 1) : ℝ)) =
          fun X ↦ ∑ j ∈ Finset.range (ℓ - 1), (birthdayGap X j : ℝ) := by
        funext X; rw [collisionTime_eq_sum_birthdayGap, Nat.cast_sum]
      rw [heq]
      exact integrable_finsetSum _ fun j _ ↦ hint_gap j
    have hint_eq : ∫ X : ℕ → Fin m, (collisionTime X (ℓ - 1) : ℝ) ∂(unifSeqMeasure m) =
        ((ℓ - 1 : ℕ) : ℝ) * Eτ := by
      have heq : (fun X : ℕ → Fin m ↦ (collisionTime X (ℓ - 1) : ℝ)) =
          fun X ↦ ∑ j ∈ Finset.range (ℓ - 1), (birthdayGap X j : ℝ) := by
        funext X; rw [collisionTime_eq_sum_birthdayGap, Nat.cast_sum]
      rw [heq, integral_finsetSum _ fun j _ ↦ hint_gap j]
      have hterm : ∀ j : ℕ,
          ∫ X : ℕ → Fin m, (birthdayGap X j : ℝ) ∂(unifSeqMeasure m) = Eτ := fun j ↦
        ((identDistrib_birthdayGap hm_pos j).comp hnat_meas).integral_eq
      simp [hterm]
    let indA : (ℕ → Fin m) → ℝ := A.indicator (1 : (ℕ → Fin m) → ℝ)
    have hindA_int : Integrable indA (unifSeqMeasure m) :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    have hpoint : ∀ X : ℕ → Fin m, (collisionTime X (ℓ - 1) : ℝ) ≤
        Real.sqrt d * (n : ℝ) / 50 + M_cap * indA X := fun X ↦ by
      by_cases hX : X ∈ A
      · have hle := collisionTime_le_mul_card_add_one X (ℓ - 1)
        rw [Fintype.card_fin] at hle
        have hcast : (collisionTime X (ℓ - 1) : ℝ) ≤ M_cap := by
          dsimp only [M_cap]; exact_mod_cast hle
        have hnonneg : 0 ≤ Real.sqrt d * (n : ℝ) / 50 := by positivity
        simp only [indA, Set.indicator_of_mem hX, Pi.one_apply, mul_one]
        linarith
      · simp only [indA, Set.indicator_of_notMem hX, mul_zero, add_zero]
        simp only [A, Set.mem_ofPred_eq, not_lt] at hX
        exact hX
    have hint_rhs : Integrable (fun X : ℕ → Fin m ↦
        Real.sqrt d * (n : ℝ) / 50 + M_cap * indA X) (unifSeqMeasure m) :=
      (integrable_const _).add (hindA_int.const_mul M_cap)
    have hmono := integral_mono hint_col hint_rhs hpoint
    have hrhs_eq : ∫ X : ℕ → Fin m,
        (Real.sqrt d * (n : ℝ) / 50 + M_cap * indA X) ∂(unifSeqMeasure m) =
        Real.sqrt d * (n : ℝ) / 50 + M_cap * (unifSeqMeasure m).real A := by
      rw [integral_add (integrable_const _) (hindA_int.const_mul M_cap),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      dsimp only [indA]
      rw [integral_indicator_one hA_meas]
    rw [hint_eq, hrhs_eq] at hmono
    have hM_le : M_cap ≤ (135 / 2 : ℝ) * Real.sqrt d * (n : ℝ) := by
      have h1 : ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have : (n : ℝ) = 2 * (ℓ : ℝ) := by exact_mod_cast hn_eq
        have : ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ 1
        linarith
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show m + 1 ≤ d by omega)
      have hd_lt : d ≤ 18000 := by
        have hd1 : d - 1 ≤ n := by dsimp only [n]; exact Nat.le_mul_of_pos_left _ hk
        omega
      have hsqrt135 : Real.sqrt d ≤ 135 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by exact_mod_cast (show d ≤ 18225 by omega)⟩
      have hd_le_sqrt : (d : ℝ) ≤ 135 * Real.sqrt d := by
        calc (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (Nat.cast_nonneg d)).symm
          _ ≤ 135 * Real.sqrt d := mul_le_mul_of_nonneg_right hsqrt135 (Real.sqrt_nonneg d)
      have hM_eq : M_cap = ((ℓ - 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        dsimp only [M_cap]; push_cast; rfl
      rw [hM_eq]
      have hm12 := mul_le_mul h1 (h2.trans hd_le_sqrt) (Nat.cast_nonneg _) (by positivity)
      linarith
    have hPA_ge : (1 / 400 : ℝ) ≤ (unifSeqMeasure m).real A := by
      have hprod_le : M_cap * (unifSeqMeasure m).real A ≤
          (135 / 2 : ℝ) * Real.sqrt d * (n : ℝ) * (unifSeqMeasure m).real A :=
        mul_le_mul_of_nonneg_right hM_le measureReal_nonneg
      have hpos_dn : 0 < Real.sqrt d * (n : ℝ) := by
        have : 0 < d := by omega
        have : 0 < n := Nat.mul_pos hk (by omega)
        positivity
      nlinarith
    have hexp_lb : 1 - (1 / 7200000 : ℝ) * (n : ℝ) ≤
        Real.exp (-(1 / 7200000 : ℝ) * (n : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 7200000 : ℝ) * (n : ℝ))]
    have hn_lt_real : (n : ℝ) ≤ 18000 := by exact_mod_cast (le_of_lt hn_big)
    linarith

/-- **Theorem `thm:bounded-degree-lower` (bounded-degree underlying graph form)**
(`arXiv:2508.03361v1`, Section 1.3 & Section 5.3, `main.tex` L275, L1841, L1924–1930): there
exists a universal constant $c > 0$ such that for every odd $d \ge 5$ and $k \ge 1$, setting
$n = k (d - 1)$, there exist a connected graph $G_0$ on `Fin n` of maximum degree at most $d$ and
a nonempty set $S$ of spanning trees of $G_0$ such that for $\mathcal{G} \sim (S, \mathrm{unif})$,
$\mathbb{P}[\mathrm{Texp}(\mathcal{G}) > \sqrt{d}\, n / 50] \ge 1 - e^{-c n}$. -/
theorem bounded_degree_lower_bound_underlying :
    ∃ c : ℝ, 0 < c ∧
      ∀ d : ℕ, Odd d → 5 ≤ d →
        ∀ k : ℕ, 1 ≤ k →
          let n := k * (d - 1)
          ∃ (G₀ : SimpleGraph (Fin n)) (S : Finset (SimpleGraph (Fin n))),
            G₀.Connected ∧ (∀ v : Fin n, Nat.card (G₀.neighborSet v) ≤ d) ∧
            S.Nonempty ∧ (∀ F ∈ S, F ≤ G₀ ∧ F.IsTree) ∧
            1 - Real.exp (-c * (n : ℝ)) ≤
              (rstMeasure (uniformOnFinset S)).real
                {G | ENNReal.ofReal (Real.sqrt d * (n : ℝ) / 50) < ENat.toENNReal (texp G)} := by
  classical
  refine ⟨1 / 7200000, by norm_num, fun d hodd hd5 k hk ↦ ?_⟩
  intro n
  let m := (d - 1) / 2
  have hm_pos : 0 < m := by dsimp only [m]; omega
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let G₀ : SimpleGraph (Fin n) := chainedStarGraph k d
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.image (chainedStarTree k d)
  have hS_ne : S.Nonempty := ⟨chainedStarTree k d i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hG0_conn : G₀.Connected :=
    (chainedStarTree_connected hk i₀).mono (chainedStarTree_le_chainedStarGraph k d i₀)
  have hS_trees : ∀ F ∈ S, F ≤ G₀ ∧ F.IsTree := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨i, _, rfl⟩
    exact ⟨chainedStarTree_le_chainedStarGraph k d i, chainedStarTree_isTree hk i⟩
  refine ⟨G₀, S, hG0_conn, chainedStarGraph_natCard_neighborSet_le hk, hS_ne, hS_trees, ?_⟩
  have : IsProbabilityMeasure (uniformOnFinset S) := isProbabilityMeasure_uniformOnFinset hS_ne
  let Ev : Set (TemporalGraph (Fin n)) :=
    {G | ENNReal.ofReal (Real.sqrt d * (n : ℝ) / 50) < ENat.toENNReal (texp G)}
  change 1 - Real.exp (-(1 / 7200000 : ℝ) * (n : ℝ)) ≤ (rstMeasure (uniformOnFinset S)).real Ev
  by_cases hd_small : d ≤ 2401
  · have hn_pos : 0 < n := Nat.mul_pos hk (by omega)
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hEv_univ : Ev = Set.univ := by
      ext G
      simp only [Ev, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hdet : ((n - 1 : ℕ) : ℕ∞) ≤ texp G := by
        simpa [Fintype.card_fin] using card_sub_one_le_texp G
      have hlt_real := small_degree_det_lt hd5 hd_small hk
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have hd4 : 4 ≤ d - 1 := by omega
        have hn4 : 4 ≤ n := by dsimp only [n]; nlinarith
        exact_mod_cast (show 0 < n - 1 by omega)
      have hofReal_lt : ENNReal.ofReal (Real.sqrt d * (n : ℝ) / 50) <
          ENNReal.ofReal ((n - 1 : ℕ) : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff hn1_pos).mpr hlt_real
      have hcoe : ENNReal.ofReal ((n - 1 : ℕ) : ℝ) = ENat.toENNReal ((n - 1 : ℕ) : ℕ∞) := by
        rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
      exact (hofReal_lt.trans_eq hcoe).trans_le (ENat.toENNReal_mono hdet)
    rw [hEv_univ, probReal_univ]
    linarith [Real.exp_pos (-(1 / 7200000 : ℝ) * (n : ℝ))]
  · have hd2403 : 2403 ≤ d := by
      rcases hodd with ⟨m', hm'_eq⟩
      omega
    have : Nonempty (Fin m) := ⟨i₀⟩
    have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin m))) :=
      isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
    let treeTG : (ℕ → Fin m) → TemporalGraph (Fin n) := fun X s ↦ chainedStarTree k d (X s)
    have hinj : Function.Injective (chainedStarTree k d) := chainedStarTree_injective hk
    have hunif_map : (uniformOnFinset (Finset.univ : Finset (Fin m))).map (chainedStarTree k d) =
        uniformOnFinset S := by
      ext B _
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
        uniformOnFinset_apply, uniformOnFinset_apply, Finset.card_image_of_injective _ hinj]
      congr 1
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        by_cases hi : chainedStarTree k d i ∈ B <;> simp [Set.indicator, hi]
    have hmap_tg : (unifSeqMeasure m).map treeTG = rstMeasure (uniformOnFinset S) := by
      change (unifBoxMeasure m).map treeTG = rstMeasure (uniformOnFinset S)
      rw [unifBoxMeasure_def, rstMeasure_def, ← hunif_map]
      simpa [treeTG] using
        Measure.infinitePi_map_pi
          (μ := fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin m)))
          (f := fun _ : ℕ ↦ chainedStarTree k d) (fun _ ↦ measurable_of_countable _)
    have htreeTG_meas : Measurable treeTG := Measurable.of_eval fun s ↦
      (measurable_of_countable (chainedStarTree k d)).comp (measurable_pi_apply s)
    have hEv_meas : MeasurableSet Ev := by
      let x₀ : ℝ := Real.sqrt d * (n : ℝ) / 50
      have hx0 : 0 ≤ x₀ := by positivity
      have heq : Ev = {G : TemporalGraph (Fin n) | texp G ≤ ((⌊x₀⌋₊ : ℕ) : ℕ∞)}ᶜ := by
        ext G; exact ofReal_lt_toENNReal_iff_not_le_floor hx0 (texp G)
      rw [heq]
      exact (measurableSet_texp_le ⌊x₀⌋₊).compl
    have hpull : (rstMeasure (uniformOnFinset S)).real Ev =
        (unifSeqMeasure m).real (treeTG ⁻¹' Ev) := by
      rw [Measure.real, Measure.real, ← hmap_tg, Measure.map_apply htreeTG_meas hEv_meas]
    let ℓ := k * m
    have hsub : {X : ℕ → Fin m | Real.sqrt d * (n : ℝ) / 50 < (collisionTime X (ℓ - 1) : ℝ)} ⊆
        treeTG ⁻¹' Ev := by
      intro X hX
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Ev] at hX ⊢
      have hvt : ((collisionTime X ((chainedStarNoncentres k d).card - 1) : ℕ) : ℕ∞) ≤
          visitTime (treeTG X) (chainedStarNoncentres k d : Set (Fin n)) :=
        visitTime_chainedStarNoncentres_ge hodd hd5 hk X
      rw [card_chainedStarNoncentres hodd] at hvt
      have hcol_le : ((collisionTime X (ℓ - 1) : ℕ) : ℕ∞) ≤ texp (treeTG X) :=
        hvt.trans (visitTime_le_texp (treeTG X) _)
      have hpos_col : 0 < (collisionTime X (ℓ - 1) : ℝ) :=
        lt_of_le_of_lt (by positivity) hX
      have hofReal : ENNReal.ofReal (Real.sqrt d * (n : ℝ) / 50) <
          ENNReal.ofReal (collisionTime X (ℓ - 1) : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff hpos_col).mpr hX
      have hcoe : ENNReal.ofReal (collisionTime X (ℓ - 1) : ℝ) =
          ENat.toENNReal ((collisionTime X (ℓ - 1) : ℕ) : ℕ∞) := by
        rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
      exact (hofReal.trans_eq hcoe).trans_le (ENat.toENNReal_mono hcol_le)
    rw [hpull]
    have : IsProbabilityMeasure (unifSeqMeasure m) := isProbabilityMeasure_unifSeqMeasure hm_pos
    exact (collisionTime_tail_ge hodd hd2403 hk).trans (measureReal_mono hsub)

/-- **Theorem `thm:bounded-degree-lower`** (`arXiv:2508.03361v1`, Section 5.3, `main.tex`
L1924–1930): there exists a universal constant $c > 0$ such that for each odd $d \ge 5$ and
$n = k (d - 1)$ with $k \ge 1$, there exists a nonempty set $S$ of $n$-vertex trees with maximum
degree at most $d$ such that for $\mathcal{G} \sim (S, \mathrm{unif})$,
$\mathbb{P}[\mathrm{Texp}(\mathcal{G}) > \sqrt{d}\, n / 50] \ge 1 - e^{-c n}$. -/
theorem bounded_degree_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ d : ℕ, Odd d → 5 ≤ d →
        ∀ k : ℕ, 1 ≤ k →
          let n := k * (d - 1)
          ∃ S : Finset (SimpleGraph (Fin n)), S.Nonempty ∧
            (∀ F ∈ S, F.IsTree ∧ ∀ v : Fin n, Nat.card (F.neighborSet v) ≤ d) ∧
            1 - Real.exp (-c * (n : ℝ)) ≤
              (rstMeasure (uniformOnFinset S)).real
                {G | ENNReal.ofReal (Real.sqrt d * (n : ℝ) / 50) < ENat.toENNReal (texp G)} := by
  rcases bounded_degree_lower_bound_underlying with ⟨c, hc, hmain⟩
  refine ⟨c, hc, fun d hodd hd5 k hk ↦ ?_⟩
  rcases hmain d hodd hd5 k hk with ⟨G₀, S, _, hdegG0, hS_ne, hS_trees, hprob⟩
  refine ⟨S, hS_ne, fun F hF ↦ ⟨(hS_trees F hF).2, fun v ↦ ?_⟩, hprob⟩
  have hsub : F.neighborSet v ⊆ G₀.neighborSet v :=
    SimpleGraph.neighborSet_mono (hS_trees F hF).1 v
  exact (Nat.card_mono (Set.toFinite _) hsub).trans (hdegG0 v)

/-- `SimpleGraph.degree` formulation of **Theorem `thm:bounded-degree-lower`**. -/
theorem bounded_degree_lower_bound_degree :
    ∃ c : ℝ, 0 < c ∧
      ∀ d : ℕ, Odd d → 5 ≤ d →
        ∀ k : ℕ, 1 ≤ k →
          let n := k * (d - 1)
          ∃ S : Finset (SimpleGraph (Fin n)), S.Nonempty ∧
            (∀ F ∈ S, F.IsTree ∧ ∀ (v : Fin n) [Fintype (F.neighborSet v)], F.degree v ≤ d) ∧
            1 - Real.exp (-c * (n : ℝ)) ≤
              (rstMeasure (uniformOnFinset S)).real
                {G | ENNReal.ofReal (Real.sqrt d * (n : ℝ) / 50) < ENat.toENNReal (texp G)} := by
  rcases bounded_degree_lower_bound with ⟨c, hc, hmain⟩
  refine ⟨c, hc, fun d hodd hd5 k hk ↦ ?_⟩
  rcases hmain d hodd hd5 k hk with ⟨S, hS_ne, hS, hprob⟩
  refine ⟨S, hS_ne, fun F hF ↦ ⟨(hS F hF).1, fun v _ ↦ ?_⟩, hprob⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact (hS F hF).2 v

/-! ### Intended-domain joint non-vacuity witnesses -/

/-- Concrete joint non-vacuity witness on `Fin 18` (`d = 7`, `k = 3`, `n = 18`), corresponding to
Figure `fig:degree-lower` (`arXiv:2508.03361v1`, Section 5.3, `main.tex` L1919–1921): exhibits 3
distinct 18-vertex spanning trees of the degree-7 connected graph `chainedStarGraph 3 7`, with
degree 7 attained at an internal block centre. -/
theorem chainedStar_fig_example_nonvacuity :
    let S : Finset (SimpleGraph (Fin 18)) :=
      Finset.univ.map ⟨chainedStarTree 3 7, chainedStarTree_injective (by decide)⟩
    let G₀ : SimpleGraph (Fin 18) := chainedStarGraph 3 7
    S.card = 3 ∧ G₀.Connected ∧
      (∀ v : Fin 18, Nat.card (G₀.neighborSet v) ≤ 7) ∧
      (∃ v : Fin 18, (chainedStarTree 3 7 0).degree v = 7) ∧
      (∀ F ∈ S, F ≤ G₀ ∧ F.IsTree ∧ ∀ v : Fin 18, Nat.card (F.neighborSet v) ≤ 7) ∧
      IsProbabilityMeasure (uniformOnFinset S) ∧
      uniformOnFinset S {F : SimpleGraph (Fin 18) | F ≤ G₀ ∧ F.IsTree}ᶜ = 0 := by
  intro S G₀
  have hcard : S.card = 3 := by simp [S]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hconn : G₀.Connected :=
    (chainedStarTree_connected (k := 3) (d := 7) (by decide) 0).mono
      (chainedStarTree_le_chainedStarGraph 3 7 0)
  have hsupp : uniformOnFinset S {F : SimpleGraph (Fin 18) | F ≤ G₀ ∧ F.IsTree}ᶜ = 0 := by
    refine measure_mono_null (fun F hF ↦ ?_) (uniformOnFinset_compl_eq_zero S)
    rw [Set.mem_compl_iff] at hF ⊢
    intro hFS
    apply hF
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hFS) with ⟨i, _, rfl⟩
    exact ⟨chainedStarTree_le_chainedStarGraph 3 7 i, chainedStarTree_isTree (by decide) i⟩
  refine ⟨hcard, hconn, chainedStarGraph_natCard_neighborSet_le (k := 3) (d := 7) (by decide),
    ⟨_, chainedStarTree_degree_eq_of_three_le (k := 3) (d := 7) (by decide) 0⟩,
    fun F hF ↦ ?_, isProbabilityMeasure_uniformOnFinset hS_ne, hsupp⟩
  rcases Finset.mem_map.mp hF with ⟨i, _, rfl⟩
  exact ⟨chainedStarTree_le_chainedStarGraph 3 7 i, chainedStarTree_isTree (by decide) i,
    chainedStarTree_natCard_neighborSet_le (k := 3) (d := 7) (by decide) i⟩

/-- Intended-domain joint non-vacuity witness above arbitrary vertex and edge thresholds `N₀, M₀`,
simultaneously inhabiting the hypothesis bundles of `general_exploration_upper_bound`,
`exploration_time_linear_in_edges`, `DegreeUpperConjecture` (at `d = 7 ≤ n - 1`),
`GreedyApproxConjecture`, `HalfStarsConjecture`, and `bounded_degree_lower_bound`. -/
theorem chainedStar_spanningTree_model_nonvacuity (N₀ M₀ : ℕ) :
    ∃ (n : ℕ) (G₀ : SimpleGraph (Fin n)) (S : Finset (SimpleGraph (Fin n))),
      max N₀ 8 ≤ n ∧ G₀.Connected ∧ M₀ ≤ G₀.edgeSet.ncard ∧
      (∀ v : Fin n, Nat.card (G₀.neighborSet v) ≤ 7) ∧
      S.card = 3 ∧ (∀ F ∈ S, F ≤ G₀ ∧ F.IsTree) ∧
      (IsProbabilityMeasure (uniformOnFinset S) ∧
        uniformOnFinset S {F : SimpleGraph (Fin n) | F ≤ G₀ ∧ F.IsTree}ᶜ = 0) := by
  let k := max N₀ (M₀ + 1) + 2
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  let G₀ : SimpleGraph (Fin (k * (7 - 1))) := chainedStarGraph k 7
  let S : Finset (SimpleGraph (Fin (k * (7 - 1)))) :=
    Finset.univ.map ⟨chainedStarTree k 7, chainedStarTree_injective hk1⟩
  have hS_card : S.card = 3 := by simp [S]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have htree0 : (chainedStarTree k 7 0).IsTree := chainedStarTree_isTree hk1 0
  have hle0 : chainedStarTree k 7 0 ≤ G₀ := chainedStarTree_le_chainedStarGraph k 7 0
  have htree_edges : (chainedStarTree k 7 0).edgeSet.ncard + 1 = k * 6 := by
    have hc := (SimpleGraph.isTree_iff_connected_and_card.mp htree0).2
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    exact hc
  have hG0_edges : M₀ ≤ G₀.edgeSet.ncard := by
    have hmono : (chainedStarTree k 7 0).edgeSet.ncard ≤ G₀.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle0) (Set.toFinite _)
    dsimp only [k] at htree_edges hmono
    omega
  have hsupp : uniformOnFinset S {F | F ≤ G₀ ∧ F.IsTree}ᶜ = 0 := by
    refine measure_mono_null (fun F hF ↦ ?_) (uniformOnFinset_compl_eq_zero S)
    rw [Set.mem_compl_iff] at hF ⊢
    intro hFS
    apply hF
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hFS) with ⟨i, _, rfl⟩
    exact ⟨chainedStarTree_le_chainedStarGraph k 7 i, chainedStarTree_isTree hk1 i⟩
  refine ⟨k * (7 - 1), G₀, S, by dsimp only [k]; omega,
    htree0.connected.mono hle0, hG0_edges, chainedStarGraph_natCard_neighborSet_le hk1,
    hS_card, fun F hF ↦ ?_, ⟨isProbabilityMeasure_uniformOnFinset hS_ne, hsupp⟩⟩
  rcases Finset.mem_map.mp hF with ⟨i, _, rfl⟩
  exact ⟨chainedStarTree_le_chainedStarGraph k 7 i, chainedStarTree_isTree hk1 i⟩

/-- Non-trivial moving online explorer on `Fin n` (`0 < n`) that starts at `0` and at each step
moves to the minimum-index neighbor of its current vertex in snapshot `t` whenever one exists. -/
noncomputable def minNeighborExplorer {n : ℕ} (hn : 0 < n) : OnlineExplorer (Fin n) where
  init := ⟨0, hn⟩
  step t H v := by
    classical
    let Nv : Finset (Fin n) := Finset.univ.filter fun u ↦ (H (Fin.last t)).Adj v u
    exact if h : Nv.Nonempty then Nv.min' h else v
  step_valid t H v := by
    classical
    dsimp only
    let Nv : Finset (Fin n) := Finset.univ.filter fun u ↦ (H (Fin.last t)).Adj v u
    by_cases h : Nv.Nonempty
    · right
      simp only [Nv, h, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Nv.min'_mem h)).2
    · left
      simp only [Nv, h, ↓reduceDIte]

/-- Whenever `v` has at least one neighbor in `H (Fin.last t)`, `minNeighborExplorer` moves to an
adjacent vertex. -/
theorem minNeighborExplorer_step_adj {n : ℕ} (hn : 0 < n) (t : ℕ)
    (H : Fin (t + 1) → SimpleGraph (Fin n)) {v u : Fin n} (hu : (H (Fin.last t)).Adj v u) :
    (H (Fin.last t)).Adj v ((minNeighborExplorer hn).step t H v) := by
  classical
  dsimp [minNeighborExplorer]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact absurd ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩ h

/-- Intended-domain joint non-vacuity witness for the star RST and online exploration theorems
(`visitTime_noncentres_concentration`, `online_stars_lower_bound`, `IsGenStarFamily`, and
`OnlineExplorer`): for every even `n ≥ 4`, constructs `n / 2` distinct `n`-vertex stars on `Fin n`
together with a genuine edge-traversing `OnlineExplorer`. -/
theorem star_and_online_model_nonvacuity {n : ℕ} [NeZero n] (hn_even : Even n) (hn4 : 4 ≤ n) :
    ∃ (S : Finset (SimpleGraph (Fin n))) (A : OnlineExplorer (Fin n)),
      S.card = n / 2 ∧
      (∀ F ∈ S, F.IsTree ∧ ∃ c : Fin n, F = starAt c) ∧
      2 ≤ (Finset.univ \ starCentres S).card ∧
      IsGenStarFamily (S : Set (SimpleGraph (Fin n))) (starCentres S : Set (Fin n)) starCentreOf ∧
      ∀ (G : TemporalGraph (Fin n)) (t : ℕ),
        (∃ u : Fin n, (G t).Adj (A.pos G t) u) → (G t).Adj (A.pos G t) (A.pos G (t + 1)) := by
  classical
  rcases hn_even with ⟨k, hk_eq⟩
  have hn_2k : n = 2 * k := by omega
  have hk2 : 2 ≤ k := by omega
  have hn_pos : 0 < n := by omega
  have hcard3 : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let emb : Fin k → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.image (starAt ∘ emb)
  have hstar_inj : Function.Injective (starAt ∘ emb) :=
    (starAt_injective hcard3).comp hemb_inj
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hstar_inj, Finset.card_univ, Fintype.card_fin]
  have hS_stars : ∀ F ∈ S, ∃ c : Fin n, F = starAt c := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨i, _, rfl⟩
    exact ⟨emb i, rfl⟩
  have hK_card : (starCentres S).card = k := (card_starCentres hcard3 hS_stars).trans hS_card
  have hL_card : 2 ≤ (Finset.univ \ starCentres S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hK_card]
    omega
  let A := minNeighborExplorer hn_pos
  refine ⟨S, A, by rw [hS_card]; omega,
    fun F hF ↦ ⟨let ⟨c, hc⟩ := hS_stars F hF; hc ▸ starAt_isTree c, hS_stars F hF⟩,
    hL_card, isGenStarFamily_stars hcard3 hS_stars, fun G t ⟨u, hu⟩ ↦ ?_⟩
  rw [OnlineExplorer.pos_succ]
  exact minNeighborExplorer_step_adj hn_pos t (fun i ↦ G i.1) (by simpa [Fin.val_last] using hu)

end Papers.arxiv_2508_03361
