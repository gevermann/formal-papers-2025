module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.CountingTrees
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Stars and $c$-Star-Like Spanning Trees

This module formalizes the star-intersection properties and $c$-star-like spanning tree bounds from
Pitchayut Saengrungkongka, *"On $t$-intersecting Families of Spanning Trees"*
(`arXiv:2507.18629v1`, Section 2.1, Section 5, and Section 5.3):

1. **Stars (`SimpleGraph.IsStar`)**: single-edge intersection between distinct stars
   (`ncard_inter_edgeSet_eq_one_of_isStar`, `card_inter_edgeFinset_le_one_of_isStar`),
   total count `ncard_setOf_isStar_le`, and edge-avoiding star count
   `ncard_setOf_isStar_notMem_edgeSet_le` (as used in `\label{thm:original}`).
2. **$c$-star-like trees (`IsStarLike`)**: `IsStarLike.exists_ncard_neighborSet_ge_add_one` and
   `IsStarLike.exists_ncard_neighborSet_ge` deduce a vertex of degree at least `n / (2 * c)` from
   an edge adjacent to at least `n / c` other edges.
3. **Weighted Multivariate Cayley bounds**:
   `card_isTree_ncard_neighborSet_ge_le_of_pos`, `card_isTree_isStarLike_le_of_pos`,
   `card_isTree_isStarLike_le` (`2^n n^{n - n/(2c)}`), and the sharper $\alpha = 1/4, c = 12$
   estimates `card_isTree_isStarLike_twelve_explicit_le` and `card_isTree_isStarLike_twelve_le`
   (`n^{n - 101}` for $n \ge 2^{19}$), together with the witness
   `exists_isStar_and_isStarLike_fin_three`.

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`):

- Lines 100–115, 217–218: `SimpleGraph.IsStar`, `SimpleGraph.isTree_starGraph`,
  `ncard_inter_edgeSet_le_one_of_isStar`, `ncard_setOf_isStar_le`,
  `ncard_setOf_isStar_notMem_edgeSet_le`.
- Lines 641–645: `IsStarLike`, `IsStarLike.exists_ncard_neighborSet_ge_add_one`,
  `IsStarLike.exists_ncard_neighborSet_ge`.
- `\label{lem:few_star_like_trees}` (lines 893–913): `card_isTree_ncard_neighborSet_ge_le_of_pos`,
  `card_isTree_isStarLike_le_of_pos`, `card_isTree_isStarLike_le`,
  `card_isTree_isStarLike_twelve_explicit_le`, `card_isTree_isStarLike_twelve_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_18629

open SimpleGraph

section StarGraphs

/-- Any two distinct star graphs on the same vertex set share exactly one edge. -/
theorem ncard_inter_edgeSet_eq_one_of_isStar {V : Type*} {T₁ T₂ : SimpleGraph V}
    (h₁ : T₁.IsStar) (h₂ : T₂.IsStar) (hne : T₁ ≠ T₂) :
    (T₁.edgeSet ∩ T₂.edgeSet).ncard = 1 := by
  obtain ⟨r₁, rfl⟩ := SimpleGraph.isStar_iff.mp h₁
  obtain ⟨r₂, rfl⟩ := SimpleGraph.isStar_iff.mp h₂
  have hr : r₁ ≠ r₂ := fun h ↦ hne (h ▸ rfl)
  have hinter : (SimpleGraph.starGraph r₁).edgeSet ∩ (SimpleGraph.starGraph r₂).edgeSet =
      {s(r₁, r₂)} := by
    ext ⟨u, v⟩
    simp only [Set.mem_inter_iff, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨huv, hu | hv⟩, ⟨_, hu' | hv'⟩⟩
      · exact (hr (hu.symm.trans hu')).elim
      · exact Or.inl ⟨hu, hv'⟩
      · exact Or.inr ⟨hu', hv⟩
      · exact (hr (hv.symm.trans hv')).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hr, Or.inl rfl⟩, ⟨hr, Or.inr rfl⟩⟩
      · exact ⟨⟨hr.symm, Or.inr rfl⟩, ⟨hr.symm, Or.inl rfl⟩⟩
  rw [hinter, Set.ncard_singleton]

/-- Any two distinct star graphs on the same vertex set share at most one edge. -/
theorem ncard_inter_edgeSet_le_one_of_isStar {V : Type*} {T₁ T₂ : SimpleGraph V}
    (h₁ : T₁.IsStar) (h₂ : T₂.IsStar) (hne : T₁ ≠ T₂) :
    (T₁.edgeSet ∩ T₂.edgeSet).ncard ≤ 1 :=
  (ncard_inter_edgeSet_eq_one_of_isStar h₁ h₂ hne).le

/-- `Finset`-card form of `ncard_inter_edgeSet_le_one_of_isStar`. -/
theorem card_inter_edgeFinset_le_one_of_isStar {V : Type*} {T₁ T₂ : SimpleGraph V}
    [Fintype T₁.edgeSet] [Fintype T₂.edgeSet] [DecidableEq (Sym2 V)]
    (h₁ : T₁.IsStar) (h₂ : T₂.IsStar) (hne : T₁ ≠ T₂) :
    (T₁.edgeFinset ∩ T₂.edgeFinset).card ≤ 1 := by
  rw [← Set.ncard_coe_finset, Finset.coe_inter, SimpleGraph.coe_edgeFinset,
    SimpleGraph.coe_edgeFinset]
  exact ncard_inter_edgeSet_le_one_of_isStar h₁ h₂ hne

/-- The number of star graphs on `V` is at most `Fintype.card V`. -/
theorem ncard_setOf_isStar_le {V : Type*} [Fintype V] :
    {T : SimpleGraph V | T.IsStar}.ncard ≤ Fintype.card V := by
  have hsub : {T : SimpleGraph V | T.IsStar} ⊆
      SimpleGraph.starGraph '' (Set.univ : Set V) := by
    intro T hT
    obtain ⟨r, rfl⟩ := SimpleGraph.isStar_iff.mp hT
    exact ⟨r, Set.mem_univ _, rfl⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))

/-- The number of star graphs on `V` avoiding a non-diagonal edge `e` is at most `|V| - 2`. -/
theorem ncard_setOf_isStar_notMem_edgeSet_le {V : Type*} [Fintype V]
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    {T : SimpleGraph V | T.IsStar ∧ e ∉ T.edgeSet}.ncard ≤ Fintype.card V - 2 := by
  classical
  rcases e with ⟨u, v⟩
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
  have hsub : {T : SimpleGraph V | T.IsStar ∧ s(u, v) ∉ T.edgeSet} ⊆
      SimpleGraph.starGraph '' ({r : V | r ≠ u ∧ r ≠ v} : Set V) := by
    intro T ⟨hT, hnot⟩
    obtain ⟨r, rfl⟩ := SimpleGraph.isStar_iff.mp hT
    refine ⟨r, ⟨?_, ?_⟩, rfl⟩
    · rintro rfl
      exact hnot (SimpleGraph.starGraph_center_adj huv)
    · rintro rfl
      exact hnot (SimpleGraph.starGraph_center_adj' huv.symm)
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have hcard : ({r : V | r ≠ u ∧ r ≠ v} : Set V).ncard = Fintype.card V - 2 := by
    have hset : ({r : V | r ≠ u ∧ r ≠ v} : Set V) = (({u, v} : Set V)ᶜ) := by
      ext r; simp [not_or]
    rw [hset, Set.ncard_compl, Set.ncard_pair huv, Nat.card_eq_fintype_card]
  exact hle.trans hcard.le

end StarGraphs

section StarLikeBounds

/-- A graph `T` on `V` is **`c`-star-like** if it contains an edge `s(u, v)` adjacent to at least
`Nat.card V / c` other edges of `T`. -/
@[expose] def IsStarLike {V : Type*} (c : ℝ) (T : SimpleGraph V) : Prop :=
  ∃ u v : V, T.Adj u v ∧
    (Nat.card V : ℝ) / c ≤ ({e ∈ T.edgeSet | e ≠ s(u, v) ∧ (u ∈ e ∨ v ∈ e)}.ncard : ℝ)

theorem isStarLike_def {V : Type*} (c : ℝ) (T : SimpleGraph V) :
    IsStarLike c T = (∃ u v : V, T.Adj u v ∧
      (Nat.card V : ℝ) / c ≤
        ({e ∈ T.edgeSet | e ≠ s(u, v) ∧ (u ∈ e ∨ v ∈ e)}.ncard : ℝ)) := rfl

@[simp, grind =]
theorem isStarLike_iff {V : Type*} {c : ℝ} {T : SimpleGraph V} :
    IsStarLike c T ↔ ∃ u v : V, T.Adj u v ∧
      (Nat.card V : ℝ) / c ≤
        ({e ∈ T.edgeSet | e ≠ s(u, v) ∧ (u ∈ e ∨ v ∈ e)}.ncard : ℝ) := by
  rw [isStarLike_def]

theorem isStarLike_iff_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} {T : SimpleGraph V} [Fintype T.edgeSet] :
    IsStarLike c T ↔ ∃ u v : V, T.Adj u v ∧
      (Fintype.card V : ℝ) / c ≤
        (((T.edgeFinset.erase s(u, v)).filter (fun e' ↦ u ∈ e' ∨ v ∈ e')).card : ℝ) := by
  rw [isStarLike_iff, Nat.card_eq_fintype_card]
  refine exists₂_congr fun u v ↦ and_congr_right fun _ ↦ ?_
  have hset : ({e ∈ T.edgeSet | e ≠ s(u, v) ∧ (u ∈ e ∨ v ∈ e)} : Set (Sym2 V)) =
      ↑((T.edgeFinset.erase s(u, v)).filter (fun e' ↦ u ∈ e' ∨ v ∈ e')) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_edgeFinset]
    tauto
  rw [hset, Set.ncard_coe_finset]

private lemma ncard_adjacent_edges_eq {V : Type*} [Finite V] {T : SimpleGraph V}
    {u v : V} (huv : T.Adj u v) :
    {e ∈ T.edgeSet | e ≠ s(u, v) ∧ (u ∈ e ∨ v ∈ e)}.ncard =
      ((T.neighborSet u).ncard - 1) + ((T.neighborSet v).ncard - 1) := by
  let S₁ : Set (Sym2 V) := {e ∈ T.edgeSet | e ≠ s(u, v) ∧ u ∈ e}
  let S₂ : Set (Sym2 V) := {e ∈ T.edgeSet | e ≠ s(u, v) ∧ v ∈ e}
  have hunion : {e ∈ T.edgeSet | e ≠ s(u, v) ∧ (u ∈ e ∨ v ∈ e)} = S₁ ∪ S₂ := by
    ext e; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨he, hne, hux⟩ ⟨_, _, hvx⟩
    have hxy : x ≠ y := (T.mem_edgeSet.mp he).ne
    simp only [Sym2.mem_iff] at hux hvx
    rcases hux with rfl | rfl <;> rcases hvx with rfl | rfl
    · exact huv.ne rfl
    · exact hne rfl
    · exact hne Sym2.eq_swap
    · exact huv.ne rfl
  have hcard_side : ∀ a b : V, T.Adj a b →
      {e ∈ T.edgeSet | e ≠ s(a, b) ∧ a ∈ e}.ncard = (T.neighborSet a).ncard - 1 := by
    intro a b hab
    let f : V → Sym2 V := fun w ↦ s(a, w)
    have hbij : Set.BijOn f ((T.neighborSet a) \ {b}) {e ∈ T.edgeSet | e ≠ s(a, b) ∧ a ∈ e} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro w ⟨hwa, hwb⟩
        refine ⟨hwa, ?_, Sym2.mem_mk_left _ _⟩
        intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hwb rfl
        · exact hab.ne rfl
      · intro w₁ _ w₂ _ hfeq
        rw [Sym2.eq_iff] at hfeq
        rcases hfeq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · rintro ⟨x, y⟩ ⟨hxy, hne, hmem⟩
        simp only [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨y, ⟨hxy, fun hy ↦ hne (hy ▸ rfl)⟩, rfl⟩
        · exact ⟨x, ⟨hxy.symm, fun hx ↦ hne (hx ▸ Sym2.eq_swap)⟩, Sym2.eq_swap⟩
    rw [← hbij.ncard_eq]
    have hmem : b ∈ T.neighborSet a := hab
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hmem)
      (Set.toFinite _)
    rw [Set.ncard_singleton] at hdiff
    omega
  have hS₂_eq : S₂ = {e ∈ T.edgeSet | e ≠ s(v, u) ∧ v ∈ e} := by
    ext e; simp only [S₂, Set.mem_ofPred_eq, ne_eq, Sym2.eq_swap]
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hcard_side u v huv, hS₂_eq, hcard_side v u huv.symm]

/-- Any `c`-star-like tree on `V` has a vertex of degree at least `|V| / (2 * c) + 1`. -/
theorem IsStarLike.exists_ncard_neighborSet_ge_add_one {V : Type*} [Finite V] {c : ℝ}
    {T : SimpleGraph V} (hT : IsStarLike c T) :
    ∃ v : V, (Nat.card V : ℝ) / (2 * c) + 1 ≤ ((T.neighborSet v).ncard : ℝ) := by
  obtain ⟨u, v, huv, hle⟩ := isStarLike_iff.mp hT
  rw [ncard_adjacent_edges_eq huv] at hle
  have hu1 : 1 ≤ (T.neighborSet u).ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, huv⟩
  have hv1 : 1 ≤ (T.neighborSet v).ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨u, huv.symm⟩
  push_cast at hle
  rw [Nat.cast_sub hu1, Nat.cast_sub hv1] at hle
  rcases le_total ((T.neighborSet u).ncard : ℝ) ((T.neighborSet v).ncard : ℝ) with huv' | hvu'
  · exact ⟨v, by linarith [show (Nat.card V : ℝ) / (2 * c) = ((Nat.card V : ℝ) / c) / 2 by ring]⟩
  · exact ⟨u, by linarith [show (Nat.card V : ℝ) / (2 * c) = ((Nat.card V : ℝ) / c) / 2 by ring]⟩

/-- Any `c`-star-like tree on `V` has a vertex of degree at least `|V| / (2 * c)`. -/
theorem IsStarLike.exists_ncard_neighborSet_ge {V : Type*} [Finite V] {c : ℝ}
    {T : SimpleGraph V} (hT : IsStarLike c T) :
    ∃ v : V, (Nat.card V : ℝ) / (2 * c) ≤ ((T.neighborSet v).ncard : ℝ) := by
  obtain ⟨v, hv⟩ := hT.exists_ncard_neighborSet_ge_add_one
  exact ⟨v, by linarith⟩

/-- General weighted Multivariate Cayley degree-tail bound: for `2 ≤ n`, `α > 0` with
`1 ≤ α * n`, and any `v₀ : V`, the number of spanning trees with `d ≤ deg_T(v₀)` is at most
`(α * n) * ((1 + α) * n) ^ (n - 2) / (α * n) ^ d`. -/
theorem card_isTree_ncard_neighborSet_ge_le_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (α d : ℝ) (hV : 2 ≤ Fintype.card V) (hα : 0 < α)
    (hαn : 1 ≤ α * (Fintype.card V : ℝ))
    [DecidablePred (fun T : SimpleGraph V ↦ T.IsTree ∧ d ≤ ((T.neighborSet v₀).ncard : ℝ))] :
    ((Finset.univ.filter fun T : SimpleGraph V ↦
        T.IsTree ∧ d ≤ ((T.neighborSet v₀).ncard : ℝ)).card : ℝ) ≤
      (α * (Fintype.card V : ℝ)) * ((1 + α) * (Fintype.card V : ℝ)) ^ (Fintype.card V - 2) /
        (α * (Fintype.card V : ℝ)) ^ d := by
  classical
  let n : ℝ := Fintype.card V
  let x : V → ℝ := fun v ↦ if v = v₀ then α * n else 1
  let S := Finset.univ.filter fun T : SimpleGraph V ↦
    T.IsTree ∧ d ≤ ((T.neighborSet v₀).ncard : ℝ)
  let TAll := (Finset.univ : Finset (SimpleGraph V)).filter (fun T ↦ T.IsTree)
  have hS_sub : S ⊆ TAll := fun T hT ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.1⟩
  have hterm_nonneg : ∀ T : SimpleGraph V,
      (0 : ℝ) ≤ ∏ v : V, x v ^ (T.neighborSet v).ncard := fun T ↦
    Finset.prod_nonneg fun v _ ↦ pow_nonneg (by dsimp only [x]; split_ifs <;> positivity) _
  have hprod_val : ∀ T : SimpleGraph V,
      ∏ v : V, x v ^ (T.neighborSet v).ncard = (α * n) ^ (T.neighborSet v₀).ncard := by
    intro T
    rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ x v ^ (T.neighborSet v).ncard)
      (Finset.mem_univ v₀)]
    have h1 : x v₀ ^ (T.neighborSet v₀).ncard = (α * n) ^ (T.neighborSet v₀).ncard := by simp [x]
    have h2 : ∏ v ∈ Finset.univ.erase v₀, x v ^ (T.neighborSet v).ncard = 1 :=
      Finset.prod_eq_one fun v hv ↦ by simp [x, (Finset.mem_erase.mp hv).1]
    rw [h1, h2, mul_one]
  have hS_le : (S.card : ℝ) * (α * n) ^ d ≤
      ∑ T ∈ TAll, ∏ v : V, x v ^ (T.neighborSet v).ncard := by
    have h1 : (S.card : ℝ) * (α * n) ^ d = ∑ _T ∈ S, (α * n) ^ d := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _T ∈ S, (α * n) ^ d ≤ ∑ T ∈ S, ∏ v : V, x v ^ (T.neighborSet v).ncard := by
      refine Finset.sum_le_sum fun T hT ↦ ?_
      rw [hprod_val T, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hαn (Finset.mem_filter.mp hT).2.2
    have h3 : ∑ T ∈ S, ∏ v : V, x v ^ (T.neighborSet v).ncard ≤
        ∑ T ∈ TAll, ∏ v : V, x v ^ (T.neighborSet v).ncard :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun T _ _ ↦ hterm_nonneg T
    exact h1.trans_le (h2.trans h3)
  have hcayley : ∑ T ∈ TAll, ∏ v : V, x v ^ (T.neighborSet v).ncard =
      (∏ v : V, x v) * (∑ v : V, x v) ^ (Fintype.card V - 2) := by
    convert sum_isTree_prod_pow_ncard_neighborSet hV x
  have hprod_x : ∏ v : V, x v = α * n := by
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ v₀)]
    have h1 : x v₀ = α * n := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    have h2 : ∏ v ∈ Finset.univ.erase v₀, x v = 1 :=
      Finset.prod_eq_one fun v hv ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hv).1 h).elim
    rw [h1, h2, mul_one]
  have hsum_x : ∑ v : V, x v ≤ (1 + α) * n := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ v₀)]
    have h1 : x v₀ = α * n := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    have h2 : ∑ v ∈ Finset.univ.erase v₀, x v = (Fintype.card V - 1 : ℕ) := by
      have hconst : ∑ v ∈ Finset.univ.erase v₀, x v = ∑ _v ∈ Finset.univ.erase v₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦
          ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hv).1 h).elim
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ, nsmul_eq_mul, mul_one]
    have hle_n : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.sub_le (Fintype.card V) 1
    dsimp only [n] at hle_n ⊢
    rw [h1, h2]; linarith
  have hsum_nonneg : 0 ≤ ∑ v : V, x v :=
    Finset.sum_nonneg fun v _ ↦ by dsimp only [x]; split_ifs <;> positivity
  have hpow_le : (∑ v : V, x v) ^ (Fintype.card V - 2) ≤ ((1 + α) * n) ^ (Fintype.card V - 2) :=
    pow_le_pow_left₀ hsum_nonneg hsum_x _
  have hRHS_le : (S.card : ℝ) * (α * n) ^ d ≤
      (α * n) * ((1 + α) * n) ^ (Fintype.card V - 2) := by
    calc
      (S.card : ℝ) * (α * n) ^ d ≤ (∏ v : V, x v) * (∑ v : V, x v) ^ (Fintype.card V - 2) :=
        hS_le.trans_eq hcayley
      _ ≤ (α * n) * ((1 + α) * n) ^ (Fintype.card V - 2) := by
        rw [hprod_x]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hdenom_pos : 0 < (α * n) ^ d := Real.rpow_pos_of_pos (by positivity) d
  exact (le_div_iff₀ hdenom_pos).mpr hRHS_le

/-- Parametric bound on `c`-star-like spanning trees on `V` (`|V| ≥ 2`) for any `α > 0` with
`1 ≤ α * |V|`. -/
theorem card_isTree_isStarLike_le_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (α c : ℝ) [DecidablePred (fun T : SimpleGraph V ↦ T.IsTree ∧ IsStarLike c T)]
    (hV : 2 ≤ Fintype.card V) (hα : 0 < α) (hαn : 1 ≤ α * (Fintype.card V : ℝ)) :
    ((Finset.univ.filter fun T : SimpleGraph V ↦ T.IsTree ∧ IsStarLike c T).card : ℝ) ≤
      α * ((1 + α) ^ (Fintype.card V - 2)) *
        (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * c)) /
        α ^ ((Fintype.card V : ℝ) / (2 * c)) := by
  classical
  let n : ℝ := Fintype.card V
  let d : ℝ := n / (2 * c)
  let S := Finset.univ.filter fun T : SimpleGraph V ↦ T.IsTree ∧ IsStarLike c T
  let F : V → Finset (SimpleGraph V) := fun v₀ ↦
    Finset.univ.filter fun T : SimpleGraph V ↦ T.IsTree ∧ d ≤ ((T.neighborSet v₀).ncard : ℝ)
  have hsub : S ⊆ Finset.univ.biUnion F := by
    intro T hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨hTree, hStar⟩
    obtain ⟨v₀, hv₀⟩ := hStar.exists_ncard_neighborSet_ge
    rw [Nat.card_eq_fintype_card] at hv₀
    exact Finset.mem_biUnion.mpr ⟨v₀, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hTree, hv₀⟩⟩
  have hcard_sum : (S.card : ℝ) ≤ ∑ v₀ : V, ((F v₀).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ v₀ : V, ((F v₀).card : ℝ) ≤
      (α * n) * ((1 + α) * n) ^ (Fintype.card V - 2) / (α * n) ^ d := fun v₀ ↦
    card_isTree_ncard_neighborSet_ge_le_of_pos v₀ α d hV hα hαn
  have hsum_le : ∑ v₀ : V, ((F v₀).card : ℝ) ≤
      n * ((α * n) * ((1 + α) * n) ^ (Fintype.card V - 2) / (α * n) ^ d) := by
    calc
      ∑ v₀ : V, ((F v₀).card : ℝ) ≤ ∑ _v₀ : V,
          ((α * n) * ((1 + α) * n) ^ (Fintype.card V - 2) / (α * n) ^ d) :=
        Finset.sum_le_sum fun v₀ _ ↦ hterm v₀
      _ = n * ((α * n) * ((1 + α) * n) ^ (Fintype.card V - 2) / (α * n) ^ d) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hexp_n : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := Nat.cast_sub hV
  have hrpow_id : n * (n * n ^ (Fintype.card V - 2)) / n ^ d = n ^ (n - d) := by
    dsimp only [n]
    rw [← Real.rpow_natCast (Fintype.card V : ℝ) (Fintype.card V - 2), hexp_n,
      ← Real.rpow_one_add' hn_pos.le (by linarith),
      ← Real.rpow_one_add' hn_pos.le (by linarith),
      ← Real.rpow_sub hn_pos]
    congr 1; ring
  calc
    (S.card : ℝ) ≤ n * ((α * n) * ((1 + α) * n) ^ (Fintype.card V - 2) / (α * n) ^ d) :=
      hcard_sum.trans hsum_le
    _ = α * (1 + α) ^ (Fintype.card V - 2) *
          (n * (n * n ^ (Fintype.card V - 2)) / n ^ d) / α ^ d := by
      rw [mul_pow, Real.mul_rpow hα.le hn_pos.le]; ring
    _ = α * (1 + α) ^ (Fintype.card V - 2) * n ^ (n - d) / α ^ d := by rw [hrpow_id]

/-- **`\label{lem:few_star_like_trees}`.** For every finite type `V` and `c : ℝ`, the number of
`c`-star-like spanning trees on `V` is at most `2^n n^{n - n/(2c)}`. -/
theorem card_isTree_isStarLike_le {V : Type*} [Fintype V] (c : ℝ)
    [DecidableEq V] [DecidablePred (fun T : SimpleGraph V ↦ T.IsTree ∧ IsStarLike c T)] :
    ((Finset.univ.filter fun T : SimpleGraph V ↦ T.IsTree ∧ IsStarLike c T).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V *
        (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * c)) := by
  classical
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h1 | h2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : (Finset.univ.filter fun T : SimpleGraph V ↦
        T.IsTree ∧ IsStarLike c T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro T _ ⟨_, u, v, huv, _⟩
      exact huv.ne (Subsingleton.elim u v)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have h1n : (1 : ℝ) ≤ (1 : ℝ) * (Fintype.card V : ℝ) := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
      linarith
    have hgen := card_isTree_isStarLike_le_of_pos (V := V) 1 c h2 one_pos h1n
    have h2pow : (1 + 1 : ℝ) ^ (Fintype.card V - 2) ≤ (2 : ℝ) ^ Fintype.card V := by
      have h12 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h12]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 2)
    have hrpow_nn : (0 : ℝ) ≤
        (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * c)) := by
      positivity
    calc
      ((Finset.univ.filter fun T : SimpleGraph V ↦ T.IsTree ∧ IsStarLike c T).card : ℝ)
        ≤ 1 * (1 + 1 : ℝ) ^ (Fintype.card V - 2) *
            (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * c)) /
            (1 : ℝ) ^ ((Fintype.card V : ℝ) / (2 * c)) := hgen
      _ = (1 + 1 : ℝ) ^ (Fintype.card V - 2) *
            (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * c)) := by
          simp
      _ ≤ (2 : ℝ) ^ Fintype.card V *
            (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * c)) :=
          mul_le_mul_of_nonneg_right h2pow hrpow_nn

/-- Sharper `α = 1/4, c = 12` star-like tree bound for `4 ≤ Fintype.card V`. -/
theorem card_isTree_isStarLike_twelve_explicit_le {V : Type*} [Fintype V]
    (hV : 4 ≤ Fintype.card V) :
    ({T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T}.ncard : ℝ) ≤
      ((5 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24)) *
        (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) := by
  classical
  have hncard : ({T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T}.ncard : ℝ) =
      ((Finset.univ.filter fun T : SimpleGraph V ↦ T.IsTree ∧ IsStarLike 12 T).card : ℝ) := by
    rw [← Set.ncard_coe_finset]
    congr 2; ext T; simp
  rw [hncard]
  have h14 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ) := by
    have : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    linarith
  have hgen := card_isTree_isStarLike_le_of_pos (V := V) (1 / 4) 12 (by omega) (by norm_num) h14
  have hc2 : (2 : ℝ) * 12 = 24 := by norm_num
  rw [hc2] at hgen
  have hpow54 : (1 / 4 : ℝ) * (1 + 1 / 4 : ℝ) ^ (Fintype.card V - 2) ≤
      (5 / 4 : ℝ) ^ Fintype.card V := by
    have h1 : (1 + 1 / 4 : ℝ) = 5 / 4 := by norm_num
    rw [h1]
    have hle : (5 / 4 : ℝ) ^ (Fintype.card V - 2) ≤ (5 / 4 : ℝ) ^ Fintype.card V :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 2)
    have hnn : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ (Fintype.card V - 2) := by positivity
    linarith
  have hinv : ((1 / 4 : ℝ) ^ ((Fintype.card V : ℝ) / 24))⁻¹ =
      (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24) := by
    rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
  have hle_main : (1 / 4 : ℝ) * (1 + 1 / 4 : ℝ) ^ (Fintype.card V - 2) *
      (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) /
      (1 / 4 : ℝ) ^ ((Fintype.card V : ℝ) / 24) ≤
      ((5 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24)) *
        (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) := by
    rw [div_eq_mul_inv, hinv]
    have hrpow_nn : (0 : ℝ) ≤
        (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) *
          (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24) := by
      positivity
    calc
      (1 / 4 : ℝ) * (1 + 1 / 4 : ℝ) ^ (Fintype.card V - 2) *
          (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) *
          (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24)
        = ((1 / 4 : ℝ) * (1 + 1 / 4 : ℝ) ^ (Fintype.card V - 2)) *
            ((Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) *
              (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24)) := by ring
      _ ≤ (5 / 4 : ℝ) ^ Fintype.card V *
            ((Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) *
              (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24)) :=
          mul_le_mul_of_nonneg_right hpow54 hrpow_nn
      _ = ((5 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ ((Fintype.card V : ℝ) / 24)) *
            (Fintype.card V : ℝ) ^ ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 24) := by
          ring
  exact hgen.trans hle_main

/-- Corollary for `thm:original`: for `2 ^ 19 ≤ Fintype.card V`, the number of `12`-star-like
spanning trees is at most `n ^ (n - 101)`. -/
theorem card_isTree_isStarLike_twelve_le {V : Type*} [Fintype V]
    (hV : 2 ^ 19 ≤ Fintype.card V) :
    ({T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T}.ncard : ℝ) ≤
      (Fintype.card V : ℝ) ^ (Fintype.card V - 101 : ℕ) := by
  have h4 : 4 ≤ Fintype.card V := le_trans (by norm_num) hV
  have hbase := card_isTree_isStarLike_twelve_explicit_le (V := V) h4
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := by positivity
  have hn_ge : (2 : ℝ) ^ (19 : ℕ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  change (2 : ℝ) ^ (19 : ℕ) ≤ n at hn_ge
  have hn_ge1 : 1 ≤ n := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hbase_num : ((5 / 4 : ℝ) ^ (24 : ℕ) * 4) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have hfac_eq : (5 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ (n / 24) =
      ((5 / 4 : ℝ) ^ (24 : ℕ) * 4) ^ (n / 24) := by
    rw [← Real.rpow_natCast (5 / 4 : ℝ) (Fintype.card V),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (5 / 4 : ℝ) 24, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hstep1 : ((5 / 4 : ℝ) ^ (24 : ℕ) * 4) ^ (n / 24) ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (n / 24) :=
    Real.rpow_le_rpow (by positivity) hbase_num.le (by positivity)
  have hstep2 : ((2 : ℝ) ^ (10 : ℕ)) ^ (n / 24) =
      ((2 : ℝ) ^ (19 : ℕ)) ^ ((10 / 19 : ℝ) * (n / 24)) := by
    rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_natCast (2 : ℝ) 19,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hstep3 : ((2 : ℝ) ^ (19 : ℕ)) ^ ((10 / 19 : ℝ) * (n / 24)) ≤
      n ^ ((10 / 19 : ℝ) * (n / 24)) :=
    Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
  have hexp_le : (10 / 19 : ℝ) * (n / 24) ≤ n / 24 - 101 := by
    have : (524288 : ℝ) ≤ n := by linarith [show (524288 : ℝ) = (2 : ℝ) ^ (19 : ℕ) by norm_num]
    linarith
  have hstep4 : n ^ ((10 / 19 : ℝ) * (n / 24)) ≤ n ^ (n / 24 - 101) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
  have hcomb : (5 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ (n / 24) ≤ n ^ (n / 24 - 101) :=
    hfac_eq ▸ hstep1.trans (hstep2 ▸ hstep3.trans hstep4)
  have hfin_eq : n ^ (n / 24 - 101) * n ^ (n - n / 24) = n ^ (Fintype.card V - 101 : ℕ) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast n (Fintype.card V - 101)]
    have h101 : 101 ≤ Fintype.card V := le_trans (by norm_num) hV
    have hsub : ((Fintype.card V - 101 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 101 :=
      Nat.cast_sub h101
    change ((Fintype.card V - 101 : ℕ) : ℝ) = n - 101 at hsub
    rw [hsub]; congr 1; ring
  calc
    ({T : SimpleGraph V | T.IsTree ∧ IsStarLike 12 T}.ncard : ℝ)
      ≤ ((5 / 4 : ℝ) ^ Fintype.card V * (4 : ℝ) ^ (n / 24)) * n ^ (n - n / 24) := hbase
    _ ≤ n ^ (n / 24 - 101) * n ^ (n - n / 24) :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = n ^ (Fintype.card V - 101 : ℕ) := hfin_eq

end StarLikeBounds

section Witness

/-- Non-vacuity witness on `Fin 3`: `SimpleGraph.starGraph (0 : Fin 3)` is a star graph and
`3`-star-like. -/
theorem exists_isStar_and_isStarLike_fin_three :
    ∃ T : SimpleGraph (Fin 3), T.IsStar ∧ IsStarLike 3 T := by
  let T : SimpleGraph (Fin 3) := SimpleGraph.starGraph 0
  have hstar : T.IsStar := SimpleGraph.isStar_starGraph 0
  have hlike : IsStarLike 3 T := by
    refine isStarLike_iff.mpr ⟨0, 1, SimpleGraph.starGraph_center_adj (by decide), ?_⟩
    rw [Nat.card_fin, ncard_adjacent_edges_eq (SimpleGraph.starGraph_center_adj (by decide))]
    have h0 : (T.neighborSet 0).ncard = 2 := by
      have : T.neighborSet 0 = {1, 2} := by ext w; fin_cases w <;> simp [T]
      rw [this, Set.ncard_pair (by decide)]
    have h1 : (T.neighborSet 1).ncard = 1 := by
      have : T.neighborSet 1 = {0} := by ext w; fin_cases w <;> simp [T]
      rw [this, Set.ncard_singleton]
    rw [h0, h1]
    norm_num
  exact ⟨T, hstar, hlike⟩

end Witness

end Papers.arxiv_2507_18629
