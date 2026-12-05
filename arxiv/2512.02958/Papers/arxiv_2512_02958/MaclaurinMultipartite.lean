module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran, "Generalized
   Zykov's Theorem", arXiv:2512.02958 (v3), https://arxiv.org/abs/2512.02958v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02958.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.ErdosCliqueCount
public import PaperLib.Combinatorics.TrianglePacking.Multipartite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maclaurin Equality Characterization and Regular Complete Multipartite Graphs

This module proves the Maclaurin equality characterization and its specialization to
`Convexity.StdSimplex`, structural and clique-counting evaluations for regular complete
multipartite graphs via `SimpleGraph.completeEquipartiteGraph`, and induced-subgraph reduction
lemmas on vertices with clique number at least `t`, all under standard Lean axioms.

## Main declarations

- **Maclaurin equality characterization**:
  `elemSymm_eq_choose_mul_pow_iff`, `sum_support_weights`,
  `sum_cliqueFinset_prod_weights_eq_of_isClique`,
  `sum_cliqueFinset_prod_weights_le_of_isClique`,
  `sum_cliqueFinset_prod_weights_eq_iff_of_isClique`.
- **Regular complete multipartite graphs & clique evaluations**:
  `isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph`,
  `cliqueNum_completeEquipartiteGraph`, `vertexCliqueNum_completeEquipartiteGraph`,
  `edgeCliqueNum_completeEquipartiteGraph`, `cliqueContainingNum_completeEquipartiteGraph`,
  `card_cliqueFinset_completeEquipartiteGraph`, `ourtheorem_eq_of_isRegularCompleteMultipartite`.
- **Induced subgraph reduction on `{v : V | t ≤ G.vertexCliqueNum v}`**:
  `vertexCliqueNum_induce_ge_t`, `card_cliqueFinset_induce_ge_t`, `sum_cliqueWeight_induce_ge_t`.

## Source correspondence

- `main.tex:249-253` (`eqn6`) & `main.tex:290` (`ec1`): `elemSymm_eq_choose_mul_pow_iff`,
  `sum_cliqueFinset_prod_weights_le_of_isClique`,
  `sum_cliqueFinset_prod_weights_eq_iff_of_isClique`.
- `main.tex:277-280` (If part of `ourtheorem`):
  `isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph`,
  `ourtheorem_eq_of_isRegularCompleteMultipartite`.
- `main.tex:275` (Isolated-vertex / small-clique reduction):
  `vertexCliqueNum_induce_ge_t`, `card_cliqueFinset_induce_ge_t`, `sum_cliqueWeight_induce_ge_t`
  (see Note 1 in `Papers/arxiv_2512_02958/README.md`).
-/

public section

namespace Papers.arxiv_2512_02958

open Finset

/-! ### 1. Maclaurin Equality Characterization and Simplex Specialization -/

section MaclaurinEquality

private lemma sum_powersetCard_prod_insert_two {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (u : ℕ) (f : ι → R) :
    ∑ S ∈ s.powersetCard (u + 2), ∏ k ∈ S, f k =
      (∑ S ∈ ((s.erase i).erase j).powersetCard (u + 2), ∏ k ∈ S, f k) +
      (f i + f j) * (∑ S ∈ ((s.erase i).erase j).powersetCard (u + 1), ∏ k ∈ S, f k) +
      f i * f j * (∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ k ∈ S, f k) := by
  let s' := (s.erase i).erase j
  have hs_eq : insert i (insert j s') = s := by
    rw [Finset.insert_erase (mem_erase.mpr ⟨hij.symm, hj⟩), Finset.insert_erase hi]
  calc ∑ S ∈ s.powersetCard (u + 2), ∏ k ∈ S, f k
      = ∑ S ∈ (insert i (insert j s')).powersetCard (u + 2), ∏ k ∈ S, f k := by rw [hs_eq]
    _ = (∑ S ∈ (insert j s').powersetCard (u + 2), ∏ k ∈ S, f k) +
          f i * ∑ S ∈ (insert j s').powersetCard (u + 1), ∏ k ∈ S, f k :=
        Finset.sum_powersetCard_succ_insert_multipartite (by simp [s', hij]) (u + 1) f
    _ = ((∑ S ∈ s'.powersetCard (u + 2), ∏ k ∈ S, f k) +
          f j * ∑ S ∈ s'.powersetCard (u + 1), ∏ k ∈ S, f k) +
          f i * ((∑ S ∈ s'.powersetCard (u + 1), ∏ k ∈ S, f k) +
            f j * ∑ S ∈ s'.powersetCard u, ∏ k ∈ S, f k) := by
        rw [Finset.sum_powersetCard_succ_insert_multipartite (notMem_erase j _) (u + 1) f,
          Finset.sum_powersetCard_succ_insert_multipartite (notMem_erase j _) u f]
    _ = _ := by ring

private lemma sum_powersetCard_congr_erase_two {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {s : Finset ι} (i j : ι) (f g : ι → R) (u : ℕ)
    (hcongr : ∀ k ∈ (s.erase i).erase j, f k = g k) :
    ∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ k ∈ S, f k =
      ∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ k ∈ S, g k :=
  Finset.sum_congr rfl fun _ hS ↦ Finset.prod_congr rfl fun k hk ↦
    hcongr k ((Finset.mem_powersetCard.mp hS).1 hk)

private lemma sum_erase_two_add {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (f : ι → R) :
    ∑ k ∈ s, f k = f i + f j + ∑ k ∈ (s.erase i).erase j, f k := by
  have h1 := Finset.add_sum_erase s f hi
  have h2 := Finset.add_sum_erase (s.erase i) f (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
  rw [← h1, ← h2, add_assoc]

/-- Equality characterization in Maclaurin's inequality: for `2 ≤ t ≤ s.card`, nonnegative real
weights `c` on `s` with positive total sum attain equality iff `c` is constant on `s`. -/
theorem elemSymm_eq_choose_mul_pow_iff {ι : Type*} (s : Finset ι) {t : ℕ}
    (ht : 2 ≤ t) (hts : t ≤ s.card) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hsum : 0 < ∑ i ∈ s, c i) :
    ∑ S ∈ s.powersetCard t, ∏ i ∈ S, c i =
        (s.card.choose t : ℝ) * ((∑ i ∈ s, c i) / s.card) ^ t ↔
      ∀ i ∈ s, ∀ j ∈ s, c i = c j := by
  classical
  have hs_pos : 0 < s.card := by omega
  have hs_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  let μ : ℝ := (∑ x ∈ s, c x) / s.card
  have hμ_pos : 0 < μ := div_pos hsum (Nat.cast_pos.mpr hs_pos)
  constructor
  · intro heq
    by_contra! hnot
    have hall_μ : ¬ ∀ i ∈ s, c i = μ := fun h ↦ by
      obtain ⟨i, hi, j, hj, hne⟩ := hnot
      exact hne ((h i hi).trans (h j hj).symm)
    have hsum_diff : ∑ i ∈ s, (c i - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        show (s.card : ℝ) * μ = ∑ x ∈ s, c x from mul_div_cancel₀ _ hs_ne, sub_self]
    have h_lt : ∃ i ∈ s, c i < μ := by
      by_contra! hge
      exact hall_μ fun i hi ↦ sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun a ha ↦ sub_nonneg.mpr (hge a ha)).mp hsum_diff i hi)
    have h_gt : ∃ j ∈ s, μ < c j := by
      by_contra! hle
      have hneg : ∑ i ∈ s, (μ - c i) = 0 := by
        rw [← neg_zero, ← hsum_diff, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact hall_μ fun i hi ↦ (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun a ha ↦ sub_nonneg.mpr (hle a ha)).mp hneg i hi)).symm
    obtain ⟨i, hi, hci⟩ := h_lt; obtain ⟨j, hj, hcj⟩ := h_gt
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    let c' : ι → ℝ := fun x ↦ if x = i then μ else if x = j then c i + c j - μ else c x
    have hc'_nonneg : ∀ x ∈ s, 0 ≤ c' x := fun x hx ↦ by
      dsimp only [c']; split_ifs <;> linarith [hc i hi, hc x hx]
    have hcongr : ∀ x ∈ (s.erase i).erase j, c x = c' x := fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hx; simp [c', hx.2.1, hx.1]
    have hsum_c' : ∑ x ∈ s, c' x = ∑ x ∈ s, c x := by
      rw [sum_erase_two_add s hi hj hij c', sum_erase_two_add s hi hj hij c,
        Finset.sum_congr rfl hcongr, show c' i = μ by simp [c'],
        show c' j = c i + c j - μ by simp [c', hij.symm]]; ring
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hpos : 0 < ∑ S ∈ s.powersetCard (u + 2), ∏ x ∈ S, c x := by
      rw [heq]; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hts)) (pow_pos hμ_pos _)
    obtain ⟨S₀, hS₀_mem, hS₀_pos⟩ : ∃ S₀ ∈ s.powersetCard (u + 2), 0 < ∏ x ∈ S₀, c x := by
      by_contra! hle0
      have h0 : ∑ S ∈ s.powersetCard (u + 2), ∏ x ∈ S, c x ≤ 0 := Finset.sum_nonpos hle0; linarith
    obtain ⟨hS₀_sub, hS₀_card⟩ := Finset.mem_powersetCard.mp hS₀_mem
    have hT₀_sub : (S₀.erase i).erase j ⊆ (s.erase i).erase j := fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk ⊢; exact ⟨hk.1, hk.2.1, hS₀_sub hk.2.2⟩
    have hT₀_card : u ≤ ((S₀.erase i).erase j).card := by
      have := Finset.pred_card_le_card_erase (s := S₀) (a := i)
      have := Finset.pred_card_le_card_erase (s := S₀.erase i) (a := j); omega
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hT₀_card
    have hc_S₀_pos : ∀ x ∈ S₀, 0 < c x := fun x hx ↦ by
      by_contra! hx0
      have := Finset.prod_eq_zero hx (le_antisymm hx0 (hc x (hS₀_sub hx))); linarith
    have hU₀_pos : 0 < ∏ x ∈ U₀, c x := Finset.prod_pos fun x hx ↦
      hc_S₀_pos x (Finset.erase_subset i S₀ (Finset.erase_subset j (S₀.erase i) (hU₀_sub hx)))
    have heu_pos : 0 < ∑ S ∈ ((s.erase i).erase j).powersetCard u, ∏ x ∈ S, c x :=
      lt_of_lt_of_le hU₀_pos (Finset.single_le_sum
        (fun S hS ↦ Finset.prod_nonneg fun x hx ↦ hc x (Finset.erase_subset i s
          (Finset.erase_subset j (s.erase i) ((Finset.mem_powersetCard.mp hS).1 hx))))
        (Finset.mem_powersetCard.mpr ⟨hU₀_sub.trans hT₀_sub, hU₀_card⟩))
    have hadd_eq : c i + c j = c' i + c' j := by simp [c', hij.symm]
    have hmul_lt : c i * c j < c' i * c' j := by
      have hprod : c' i * c' j - c i * c j = (μ - c i) * (c j - μ) := by
        simp [c', hij.symm]; ring
      have := mul_pos (sub_pos.mpr hci) (sub_pos.mpr hcj); linarith
    have hstrict : ∑ S ∈ s.powersetCard (u + 2), ∏ x ∈ S, c x <
        ∑ S ∈ s.powersetCard (u + 2), ∏ x ∈ S, c' x := by
      rw [sum_powersetCard_prod_insert_two hi hj hij u c,
        sum_powersetCard_prod_insert_two hi hj hij u c',
        ← sum_powersetCard_congr_erase_two i j c c' (u + 2) hcongr,
        ← sum_powersetCard_congr_erase_two i j c c' (u + 1) hcongr,
        ← sum_powersetCard_congr_erase_two i j c c' u hcongr, ← hadd_eq]
      have := mul_lt_mul_of_pos_right hmul_lt heu_pos; linarith
    have hle := PaperLib.SimpleGraph.elemSymm_le_choose_mul_pow s hs_pos c' hc'_nonneg (u + 2)
    rw [hsum_c', ← heq] at hle; exact (hstrict.trans_le hle).false
  · intro hall
    have hconst : ∀ i ∈ s, c i = μ := fun i hi ↦ by
      have hsum_eq : ∑ x ∈ s, c x = (s.card : ℝ) * c i := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun x hx ↦ hall x hx i hi
      dsimp only [μ]; rw [hsum_eq, mul_div_cancel_left₀ _ hs_ne]
    have hprod : ∀ S ∈ s.powersetCard t, ∏ i ∈ S, c i = μ ^ t := fun S hS ↦ by
      rw [Finset.prod_congr rfl fun i hi ↦ hconst i ((Finset.mem_powersetCard.mp hS).1 hi),
        Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- The sum of weights over `x.weights.support` equals `1`. -/
theorem sum_support_weights {V : Type*} (x : Convexity.StdSimplex ℝ V) :
    ∑ v ∈ x.weights.support, x.weights v = 1 :=
  x.total

/-- When the support of `x` induces a clique in `G`, `funcB G t x` reduces to the `t`-th
elementary symmetric sum of `x.weights` over `x.weights.support`. -/
theorem sum_cliqueFinset_prod_weights_eq_of_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (t : ℕ) {x : Convexity.StdSimplex ℝ V}
    (hcl : G.IsClique (x.weights.support : Set V)) :
    funcB G t x = ∑ S ∈ x.weights.support.powersetCard t, ∏ v ∈ S, x.weights v := by
  rw [funcB_def]; symm
  refine Finset.sum_subset ?_ ?_
  · intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    exact SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hcl.subset (Finset.coe_subset.mpr hsub), hcard⟩
  · intro K hK hK_not
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hK
    rw [Finset.mem_powersetCard, not_and] at hK_not
    obtain ⟨v, hvK, hv_not⟩ := Finset.not_subset.mp fun hsub ↦ hK_not hsub hK.2
    exact Finset.prod_eq_zero hvK (Finsupp.notMem_support_iff.mp hv_not)

/-- When the support of `x` induces a clique in `G`, Maclaurin's inequality gives
`funcB G t x ≤ cliqueWeight t x.weights.support.card`. -/
theorem sum_cliqueFinset_prod_weights_le_of_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (t : ℕ) {x : Convexity.StdSimplex ℝ V}
    (hcl : G.IsClique (x.weights.support : Set V)) :
    funcB G t x ≤ cliqueWeight t x.weights.support.card := by
  rw [sum_cliqueFinset_prod_weights_eq_of_isClique t hcl]
  have hle := PaperLib.SimpleGraph.elemSymm_le_choose_mul_pow x.weights.support
    (Finset.card_pos.mpr x.support_weights_nonempty) x.weights (fun v _ ↦ x.weights_nonneg v) t
  rw [sum_support_weights] at hle
  rwa [cliqueWeight_def, div_eq_mul_inv, ← inv_pow, ← one_div]

/-- When the support of `x` induces a clique in `G` and `2 ≤ t ≤ x.weights.support.card`,
`funcB G t x = cliqueWeight t x.weights.support.card` iff `x` is uniform on its support. -/
theorem sum_cliqueFinset_prod_weights_eq_iff_of_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {x : Convexity.StdSimplex ℝ V}
    (hcl : G.IsClique (x.weights.support : Set V)) (ht : 2 ≤ t)
    (htc : t ≤ x.weights.support.card) :
    funcB G t x = cliqueWeight t x.weights.support.card ↔
      ∀ v ∈ x.weights.support, x.weights v = (x.weights.support.card : ℝ)⁻¹ := by
  conv_lhs =>
    rw [sum_cliqueFinset_prod_weights_eq_of_isClique t hcl, cliqueWeight_def, div_eq_mul_inv,
      ← inv_pow, ← one_div, ← sum_support_weights x]
  have hsum : 0 < ∑ v ∈ x.weights.support, x.weights v := by rw [sum_support_weights]; norm_num
  rw [elemSymm_eq_choose_mul_pow_iff x.weights.support ht htc x.weights
    (fun v _ ↦ x.weights_nonneg v) hsum]
  refine ⟨fun hall v hv ↦ ?_, fun hunif u hu v hv ↦ by rw [hunif u hu, hunif v hv]⟩
  have hsum_eq : ∑ u ∈ x.weights.support, x.weights u =
      (x.weights.support.card : ℝ) * x.weights v := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu ↦ hall u hu v hv
  rw [sum_support_weights] at hsum_eq
  exact eq_inv_of_mul_eq_one_right hsum_eq.symm

end MaclaurinEquality

/-! ### 2. Regular Complete Multipartite Graphs and Clique Evaluations -/

section RegularMultipartite

private lemma isNClique_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t : ℕ} {K : Finset V} (hK : G.IsNClique t K) :
    H.IsNClique t (K.map e.toEquiv.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hK.2]⟩
  rintro _ ha _ hb hab
  rcases Finset.mem_coe.mp ha |> Finset.mem_map.mp with ⟨a', ha', rfl⟩
  rcases Finset.mem_coe.mp hb |> Finset.mem_map.mp with ⟨b', hb', rfl⟩
  exact e.map_adj_iff.mpr (hK.1 ha' hb' (fun h ↦ hab (congrArg e h)))

/-- Graph isomorphisms preserve the number of `t`-cliques. -/
theorem card_cliqueFinset_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (t : ℕ) :
    #(G.cliqueFinset t) = #(H.cliqueFinset t) := by
  refine Finset.card_bij (fun K _ ↦ K.map e.toEquiv.toEmbedding)
    (fun _ hK ↦ SimpleGraph.mem_cliqueFinset_iff.mpr
      (isNClique_map_iso e (SimpleGraph.mem_cliqueFinset_iff.mp hK)))
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_
  intro K' hK'
  refine ⟨K'.map e.symm.toEquiv.toEmbedding, SimpleGraph.mem_cliqueFinset_iff.mpr
    (isNClique_map_iso e.symm (SimpleGraph.mem_cliqueFinset_iff.mp hK')), ?_⟩
  ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by simpa [← h] using ha,
    fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩

/-- A finite graph is regular complete multipartite iff it is isomorphic to
`SimpleGraph.completeEquipartiteGraph r s` for some `r, s : ℕ`. -/
theorem isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsRegularCompleteMultipartite G ↔
      ∃ r s : ℕ, Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s) := by
  rw [isRegularCompleteMultipartite_iff]
  constructor
  · rintro ⟨hmp, d, hd⟩
    rcases isEmpty_or_nonempty V with hEmpty | _
    · exact ⟨0, 0, ⟨⟨Equiv.equivOfIsEmpty V (Fin 0 × Fin 0),
        fun {u} ↦ IsEmpty.elim hEmpty u⟩⟩⟩
    · classical
      let S : Setoid V := hmp.setoid
      have : Finite (Quotient S) := Finite.of_surjective (Quotient.mk S) Quotient.mk_surjective
      have : Fintype (Quotient S) := Fintype.ofFinite (Quotient S)
      let r : ℕ := Fintype.card (Quotient S)
      let eQ : Quotient S ≃ Fin r := Fintype.equivFin (Quotient S)
      let p : V → Fin r := fun v ↦ eQ (Quotient.mk S v)
      have hG_eq : G = SimpleGraph.comap p (⊤ : SimpleGraph (Fin r)) := by
        ext u v
        simp only [SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq, p, eQ.injective.ne_iff]
        rw [← not_iff_not, not_ne_iff]; exact (@Quotient.eq V S u v).symm
      have hp_surj : Function.Surjective p := fun i ↦ by
        obtain ⟨u, hu⟩ := Quotient.mk_surjective (eQ.symm i); exact ⟨u, by simp [p, hu]⟩
      let s : ℕ := Fintype.card V - d
      have hfib_const : ∀ i : Fin r, SimpleGraph.fiberCard p i = s := fun i ↦ by
        obtain ⟨u, rfl⟩ := hp_surj i
        have hnb : G.neighborFinset u = (SimpleGraph.fiberFinset p (p u))ᶜ := by
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_compl,
            SimpleGraph.mem_fiberFinset_iff]; rw [hG_eq]; simp [ne_comm]
        have hdeg := hd u
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_compl,
          ← SimpleGraph.fiberCard_def] at hdeg
        have hle : SimpleGraph.fiberCard p (p u) ≤ Fintype.card V := Finset.card_le_univ _
        omega
      let fibEquiv (i : Fin r) : SimpleGraph.fiberFinset p i ≃ Fin s := Fintype.equivOfCardEq
        (by simpa only [Fintype.card_coe, ← SimpleGraph.fiberCard_def, Fintype.card_fin] using
          hfib_const i)
      let eV : V ≃ Σ i : Fin r, SimpleGraph.fiberFinset p i :=
        { toFun := fun v ↦ ⟨p v, v, SimpleGraph.mem_fiberFinset_iff.mpr rfl⟩
          invFun := fun x ↦ x.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨i, ⟨v, hv⟩⟩ ↦ by
            have hpv : p v = i := SimpleGraph.mem_fiberFinset_iff.mp hv; subst hpv; rfl }
      let eTot : V ≃ Fin r × Fin s :=
        eV.trans ((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaEquivProd (Fin r) (Fin s)))
      refine ⟨r, s, ⟨⟨eTot, fun {u v} ↦ ?_⟩⟩⟩
      have hfst : ∀ w : V, (eTot w).1 = p w := fun _ ↦ rfl
      rw [SimpleGraph.completeEquipartiteGraph_adj, hfst u, hfst v, hG_eq]; rfl
  · rintro ⟨r, s, ⟨e⟩⟩
    refine ⟨SimpleGraph.completeEquipartiteGraph.isCompleteMultipartite.comap e.toEmbedding,
      (r - 1) * s, fun v ↦ ?_⟩
    have hdeg := e.degree_eq v
    rw [SimpleGraph.degree_completeEquipartiteGraph] at hdeg; exact hdeg.symm

private lemma injOn_fst_of_isClique_completeEquipartiteGraph {r s : ℕ}
    {K : Finset (Fin r × Fin s)}
    (hK : (SimpleGraph.completeEquipartiteGraph r s).IsClique (K : Set (Fin r × Fin s))) :
    Set.InjOn Prod.fst (K : Set (Fin r × Fin s)) := fun _ ha _ hb hfst ↦ by
  by_contra hne
  exact (SimpleGraph.completeEquipartiteGraph_adj.mp (hK ha hb hne)) hfst

private lemma card_le_of_isClique_completeEquipartiteGraph {r s : ℕ}
    {K : Finset (Fin r × Fin s)}
    (hK : (SimpleGraph.completeEquipartiteGraph r s).IsClique (K : Set (Fin r × Fin s))) :
    K.card ≤ r := by
  rw [← Finset.card_image_of_injOn (injOn_fst_of_isClique_completeEquipartiteGraph hK)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)

private lemma isNClique_image_completeEquipartiteGraph {r s : ℕ} (f : Fin r → Fin r × Fin s)
    (hfst : ∀ i : Fin r, (f i).1 = i) :
    (SimpleGraph.completeEquipartiteGraph r s).IsNClique r (Finset.univ.image f) := by
  have hinj : Function.Injective f := fun a b hab ↦ by rw [← hfst a, ← hfst b, hab]
  refine ⟨?_, ?_⟩
  · rintro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i₁, rfl⟩ := ha; obtain ⟨i₂, rfl⟩ := hb
    rw [SimpleGraph.completeEquipartiteGraph_adj, hfst i₁, hfst i₂]
    exact fun h ↦ hab (by subst h; rfl)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For `0 < s`, the clique number of `completeEquipartiteGraph r s` is `r`. -/
theorem cliqueNum_completeEquipartiteGraph (r : ℕ) {s : ℕ} (hs : 0 < s) :
    (SimpleGraph.completeEquipartiteGraph r s).cliqueNum = r := by
  apply le_antisymm
  · obtain ⟨K, hK⟩ := (SimpleGraph.completeEquipartiteGraph r s).exists_isNClique_cliqueNum
    rw [← hK.card_eq]; exact card_le_of_isClique_completeEquipartiteGraph hK.isClique
  · have hK := isNClique_image_completeEquipartiteGraph (fun i : Fin r ↦ (i, ⟨0, hs⟩))
      (fun _ ↦ rfl)
    calc r = (Finset.univ.image (fun i : Fin r ↦ (i, (⟨0, hs⟩ : Fin s)))).card := hK.card_eq.symm
      _ ≤ (SimpleGraph.completeEquipartiteGraph r s).cliqueNum := hK.isClique.card_le_cliqueNum

/-- Every vertex in `completeEquipartiteGraph r s` has `vertexCliqueNum` equal to `r`. -/
theorem vertexCliqueNum_completeEquipartiteGraph (r s : ℕ) (v : Fin r × Fin s) :
    (SimpleGraph.completeEquipartiteGraph r s).vertexCliqueNum v = r := by
  apply le_antisymm
  · exact ((SimpleGraph.completeEquipartiteGraph r s).vertexCliqueNum_le_cliqueNum v).trans_eq
      (cliqueNum_completeEquipartiteGraph r v.2.pos)
  · have hK := isNClique_image_completeEquipartiteGraph (fun i : Fin r ↦ (i, v.2)) (fun _ ↦ rfl)
    exact hK.le_vertexCliqueNum
      (Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, Prod.ext rfl rfl⟩)

/-- Every edge in `completeEquipartiteGraph r s` has `edgeCliqueNum` equal to `r`. -/
theorem edgeCliqueNum_completeEquipartiteGraph (r s : ℕ) {e : Sym2 (Fin r × Fin s)}
    (he : e ∈ (SimpleGraph.completeEquipartiteGraph r s).edgeSet) :
    (SimpleGraph.completeEquipartiteGraph r s).edgeCliqueNum e = r := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u.1 ≠ v.1 := SimpleGraph.completeEquipartiteGraph_adj.mp he
  apply le_antisymm
  · obtain ⟨K, hK, _⟩ :=
    SimpleGraph.exists_isNClique_edgeCliqueNum ((SimpleGraph.mem_edgeSet _).mp he)
    rw [← hK.card_eq]; exact card_le_of_isClique_completeEquipartiteGraph hK.isClique
  · let f : Fin r → Fin r × Fin s :=
      fun i ↦ if i = u.1 then u else if i = v.1 then v else (i, u.2)
    have hfst : ∀ i : Fin r, (f i).1 = i := fun i ↦ by
      dsimp only [f]; split_ifs with h1 h2 <;> [exact h1.symm; exact h2.symm; rfl]
    have hK := isNClique_image_completeEquipartiteGraph f hfst
    have hfu : f u.1 = u := by simp [f]
    have hfv : f v.1 = v := by simp [f, huv.symm]
    refine hK.le_edgeCliqueNum fun w hw ↦ ?_
    rw [Sym2.mem_iff] at hw
    rcases hw with hwu | hwv
    · rw [hwu]; exact Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, hfu⟩
    · rw [hwv]; exact Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, hfv⟩

/-- For `0 < s`, every `t`-clique `T` in `completeEquipartiteGraph r s` has
`cliqueContainingNum (completeEquipartiteGraph r s) T = r`. -/
theorem cliqueContainingNum_completeEquipartiteGraph (r : ℕ) {s : ℕ} (hs : 0 < s) {t : ℕ}
    {T : Finset (Fin r × Fin s)}
    (hT : T ∈ (SimpleGraph.completeEquipartiteGraph r s).cliqueFinset t) :
    cliqueContainingNum (SimpleGraph.completeEquipartiteGraph r s) T = r := by
  classical
  rw [SimpleGraph.mem_cliqueFinset_iff] at hT
  apply le_antisymm
  · obtain ⟨_, K, hK, _⟩ := exists_isNClique_cliqueContainingNum hT
    rw [← hK.card_eq]; exact card_le_of_isClique_completeEquipartiteGraph hK.isClique
  · have hTinj := injOn_fst_of_isClique_completeEquipartiteGraph hT.isClique
    let f : Fin r → Fin r × Fin s := fun i ↦
      if h : ∃ u ∈ T, u.1 = i then h.choose else (i, ⟨0, hs⟩)
    have hfst : ∀ i : Fin r, (f i).1 = i := fun i ↦ by
      dsimp only [f]; split_ifs with h <;> [exact h.choose_spec.2; rfl]
    have hK := isNClique_image_completeEquipartiteGraph f hfst
    refine isNClique_le_cliqueContainingNum hK fun u hu ↦ ?_
    have hex : ∃ w ∈ T, w.1 = u.1 := ⟨u, hu, rfl⟩
    have hchoose : hex.choose = u := hTinj hex.choose_spec.1 hu hex.choose_spec.2
    have hfu : f u.1 = u := by dsimp only [f]; split_ifs; exact hchoose
    exact Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, hfu⟩

/-- Exact number of `t`-cliques in `completeEquipartiteGraph r s`. -/
theorem card_cliqueFinset_completeEquipartiteGraph (r s t : ℕ) :
    #((SimpleGraph.completeEquipartiteGraph r s).cliqueFinset t) = Nat.choose r t * s ^ t := by
  change #((SimpleGraph.comap (Prod.fst : Fin r × Fin s → Fin r)
    (⊤ : SimpleGraph (Fin r))).cliqueFinset t) = Nat.choose r t * s ^ t
  rw [SimpleGraph.card_cliqueFinset_comap_top (Prod.fst : Fin r × Fin s → Fin r) t]
  have hfib : ∀ i : Fin r, SimpleGraph.fiberCard (Prod.fst : Fin r × Fin s → Fin r) i = s :=
    fun i ↦ by
      rw [SimpleGraph.fiberCard_def,
        show SimpleGraph.fiberFinset (Prod.fst : Fin r × Fin s → _) i =
            ({i} : Finset (Fin r)) ×ˢ Finset.univ from by
          ext v; simp [SimpleGraph.mem_fiberFinset_iff, Prod.ext_iff, eq_comm],
        Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin r)).powersetCard t,
      ∏ i ∈ S, SimpleGraph.fiberCard (Prod.fst : Fin r × Fin s → Fin r) i = s ^ t := fun S hS ↦ by
    rw [Finset.prod_congr rfl fun i _ ↦ hfib i, Finset.prod_const,
      (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact equality holds in the generalized Zykov bound for every regular complete multipartite
graph and every `1 ≤ t`. -/
theorem ourtheorem_eq_of_isRegularCompleteMultipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hreg : IsRegularCompleteMultipartite G) :
    (#(G.cliqueFinset t) : ℝ) =
      (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
  · have hempty_cl : G.cliqueFinset t = ∅ :=
      SimpleGraph.cliqueFinset_eq_empty_iff.mpr fun K hK ↦ by
        have hle : K.card ≤ 0 := by simpa [Fintype.card_eq_zero] using Finset.card_le_univ K
        have := hK.card_eq; omega
    simp [hempty_cl]
  · obtain ⟨r, s, ⟨e⟩⟩ :=
      (isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph G).mp hreg
    have hcardV : Fintype.card V = r * s := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e.toEquiv
    have hcl_card : #(G.cliqueFinset t) = Nat.choose r t * s ^ t := by
      rw [card_cliqueFinset_eq_of_iso e t, card_cliqueFinset_completeEquipartiteGraph]
    have hvc : ∀ v : V, G.vertexCliqueNum v = r := fun v ↦ by
      rw [e.vertexCliqueNum_eq v, vertexCliqueNum_completeEquipartiteGraph]
    have hsum : ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) =
        (Fintype.card V : ℝ) * ((Nat.choose r t : ℝ) / (r : ℝ) ^ t) := by
      simp_rw [hvc, cliqueWeight_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcl_card, hsum, hcardV]; push_cast
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (e v₀).1.pos.ne'
    have hpow : ((r : ℝ) * (s : ℝ)) ^ (t - 1) * ((r : ℝ) * (s : ℝ)) = ((r : ℝ) * (s : ℝ)) ^ t :=
      by rw [← pow_succ, Nat.sub_add_cancel ht]
    rw [← mul_assoc, hpow, mul_pow]; field_simp

end RegularMultipartite

/-! ### 3. Induced Subgraph Reduction on Vertices with Clique Number at Least `t` -/

section InducedGeT

private lemma map_subtype_eq_of_subset {V : Type*} {S : Set V} [DecidablePred (· ∈ S)]
    {K : Finset V} (hKS : ∀ w ∈ K, w ∈ S) :
    (K.subtype (· ∈ S)).map (Function.Embedding.subtype _) = K := by
  ext w; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
  exact ⟨by rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ha, fun hw ↦ ⟨⟨w, hKS w hw⟩, hw, rfl⟩⟩

/-- Restricting `G` to `S := {v : V | t ≤ G.vertexCliqueNum v}` preserves `vertexCliqueNum` for
every vertex in `S`. -/
theorem vertexCliqueNum_induce_ge_t {V : Type*} [Finite V] (G : SimpleGraph V) (t : ℕ)
    {u : V} (hu : u ∈ {v : V | t ≤ G.vertexCliqueNum v}) :
    (G.induce {v : V | t ≤ G.vertexCliqueNum v}).vertexCliqueNum ⟨u, hu⟩ =
      G.vertexCliqueNum u := by
  classical
  let S : Set V := {v : V | t ≤ G.vertexCliqueNum v}
  apply le_antisymm
  · obtain ⟨K', hK', huK'⟩ := (G.induce S).exists_isNClique_vertexCliqueNum ⟨u, hu⟩
    exact ((SimpleGraph.isNClique_induce_iff S K' _).mp hK').le_vertexCliqueNum
      (Finset.mem_map.mpr ⟨⟨u, hu⟩, huK', rfl⟩)
  · obtain ⟨K, hK, huK⟩ := G.exists_isNClique_vertexCliqueNum u
    have hmap := map_subtype_eq_of_subset (S := S)
      (fun w hw ↦ le_trans hu (hK.le_vertexCliqueNum hw))
    have hK' : (G.induce S).IsNClique (G.vertexCliqueNum u) (K.subtype (· ∈ S)) :=
      (SimpleGraph.isNClique_induce_iff S _ _).mpr (by simpa only [hmap] using hK)
    exact hK'.le_vertexCliqueNum (Finset.mem_subtype.mpr huK)

/-- Restricting `G` to `{v : V | t ≤ G.vertexCliqueNum v}` preserves the `t`-clique count. -/
theorem card_cliqueFinset_induce_ge_t {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    [Fintype {v : V | t ≤ G.vertexCliqueNum v}] :
    #((G.induce {v : V | t ≤ G.vertexCliqueNum v}).cliqueFinset t) = #(G.cliqueFinset t) := by
  classical
  let S : Set V := {v : V | t ≤ G.vertexCliqueNum v}
  refine Finset.card_bij (fun K _ ↦ K.map (Function.Embedding.subtype _)) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_
  · intro K hK
    exact SimpleGraph.mem_cliqueFinset_iff.mpr
      ((SimpleGraph.isNClique_induce_iff S K t).mp (SimpleGraph.mem_cliqueFinset_iff.mp hK))
  · intro K hK
    rw [SimpleGraph.mem_cliqueFinset_iff] at hK
    have hmap := map_subtype_eq_of_subset (S := S) (fun w hw ↦ hK.le_vertexCliqueNum hw)
    exact ⟨K.subtype (· ∈ S), SimpleGraph.mem_cliqueFinset_iff.mpr
      ((SimpleGraph.isNClique_induce_iff S _ t).mpr (by simpa only [hmap] using hK)), hmap⟩

/-- Restricting `G` to `{v : V | t ≤ G.vertexCliqueNum v}` preserves the total `cliqueWeight`
sum over vertices. -/
theorem sum_cliqueWeight_induce_ge_t {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    [Fintype {v : V | t ≤ G.vertexCliqueNum v}] :
    ∑ v : {v : V | t ≤ G.vertexCliqueNum v},
        cliqueWeight t ((G.induce {v : V | t ≤ G.vertexCliqueNum v}).vertexCliqueNum v) =
      ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
  classical
  let S : Set V := {v : V | t ≤ G.vertexCliqueNum v}
  have hcongr : ∑ v : S, cliqueWeight t ((G.induce S).vertexCliqueNum v) =
      ∑ v : S, cliqueWeight t (G.vertexCliqueNum v.1) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [vertexCliqueNum_induce_ge_t G t v.2]
  have hsub : ∑ v : S, cliqueWeight t (G.vertexCliqueNum v.1) =
      ∑ v ∈ Finset.univ.filter (· ∈ S), cliqueWeight t (G.vertexCliqueNum v) := by
    refine Finset.sum_bij (fun v _ ↦ v.1)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hcongr, hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hvn ↦ cliqueWeight_eq_zero_of_lt ?_
  by_contra! hle
  exact hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)

end InducedGeT

end Papers.arxiv_2512_02958
