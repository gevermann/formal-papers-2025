module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04233.Cycles

import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Leaf-Reduction Formula and Even-Length Path Factorization

Formalizes the introduction of Section 5 (Lemma `\label{Shaboingboing}` and Example 5.2) and
Section 5.1 (`\label{Path graphs with an even number of vertices}`) of `arXiv:2504.04233` under
standard Lean axioms:

- **Leaf reduction (`leafReducedGraph`)**: removing a vertex `v` together with two leaf neighbors
  `lp 0, lp 1` and reattaching `m` further leaf neighbors `l k` to the remaining `m` neighbors
  `g k` splits off a factor `floodPolynomial (pathGraph 3)`. We prove both the general version
  (without assuming `g k` are non-leaves, needed in Section 5.2) and the exact
  Lemma `\label{Shaboingboing}` degree/leaf-count formulation (`hdeg : ... = 2 * m + 2`,
  `hleaves : ... = m + 2`), together with a concrete Section 5.0 witness.
- **Even-length paths (`2 * n`, `3 ≤ n`)**: explicit size-preserving bijection
  $\mathcal{F}(P_{2n}) \simeq \mathcal{F}(P_n \oplus O_n)$ yielding
  $F_{P_{2n}}(x) = F_{P_n}(x) \cdot F_{O_n}(x)$ and $f_{2n} = f_n \cdot L_n$, alongside the
  algebraic Lucas identity `floodFibPoly (2 * n) = floodFibPoly n * floodLucasPoly n`.

## Main declarations

- **Leaf reduction**: `Papers.«arxiv-2504.04233».leafReducedGraph`,
  `leafReducedGraph_adj`, `floodPolynomial_leafReducedGraph`,
  `exists_leafReducedGraph_of_ncard_neighborSet`, `leafReduction_example`.
- **Even-length path graphs**: `floodFinsets_pathGraph_two_mul_equiv_prod`,
  `floodFinsets_pathGraph_two_mul_equiv`, `floodPolynomial_pathGraph_two_mul`,
  `floodFibPoly_two_mul`, `card_floodFinsets_pathGraph_two_mul`,
  `fib_two_mul_eq_fib_mul_lucas_of_three_le`.

## Source correspondence

Formalizes Section 5 (Lemma `\label{Shaboingboing}`, Example 5.2) and Section 5.1
(`\label{An Alternate Proof that $F_{2n}(x) = F_n(x)L_n(x)$}` and its Fibonacci–Lucas
number corollary) of `arXiv:2504.04233` (`main.tex`).

## Formalization notes

The Lemma `\label{Shaboingboing}` non-leaf remark for Section 5.2 is documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open SimpleGraph

section LeafReduction

variable {V : Type*}

/-- The leaf-reduced graph $G'$ formed from `G : SimpleGraph V` by removing `v`, `lp 0`, and
`lp 1` and adding edges between `l k` and `g k` for `k : Fin m`. -/
def leafReducedGraph {m : ℕ} (G : SimpleGraph V) (v : V) (l g : Fin m → V)
    (lp : Fin 2 → V) : SimpleGraph {x : V // x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1} where
  Adj x y := G.Adj x.1 y.1 ∨
    (x.1 ≠ y.1 ∧ ∃ k : Fin m, (x.1 = l k ∧ y.1 = g k) ∨ (x.1 = g k ∧ y.1 = l k))
  symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm) fun ⟨hne, k, hk⟩ ↦
    Or.inr ⟨hne.symm, k, hk.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ha ↦ G.loopless.irrefl _ ha) fun ⟨hne, _⟩ ↦ hne rfl⟩

lemma leafReducedGraph_def {m : ℕ} (G : SimpleGraph V) (v : V) (l g : Fin m → V)
    (lp : Fin 2 → V) :
    (leafReducedGraph G v l g lp).Adj = fun x y ↦ G.Adj x.1 y.1 ∨
      (x.1 ≠ y.1 ∧ ∃ k : Fin m, (x.1 = l k ∧ y.1 = g k) ∨ (x.1 = g k ∧ y.1 = l k)) := rfl

@[simp, grind =] lemma leafReducedGraph_adj {m : ℕ} {G : SimpleGraph V} {v : V} {l g : Fin m → V}
    {lp : Fin 2 → V} {x y : {x : V // x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1}} :
    (leafReducedGraph G v l g lp).Adj x y ↔ G.Adj x.1 y.1 ∨
      (x.1 ≠ y.1 ∧ ∃ k : Fin m, (x.1 = l k ∧ y.1 = g k) ∨ (x.1 = g k ∧ y.1 = l k)) := Iff.rfl

/- Global `DecidableRel` instance on `(leafReducedGraph G v l g lp).Adj` is safe because it is
keyed on the project constant `leafReducedGraph`. -/
/-- Adjacency in `leafReducedGraph G v l g lp` is decidable when `V` and `G.Adj` are decidable. -/
instance instDecidableRelLeafReducedGraphAdj {m : ℕ} (G : SimpleGraph V) (v : V) (l g : Fin m → V)
    (lp : Fin 2 → V) [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (leafReducedGraph G v l g lp).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1 ∨
    (x.1 ≠ y.1 ∧ ∃ k : Fin m, (x.1 = l k ∧ y.1 = g k) ∨ (x.1 = g k ∧ y.1 = l k))))

private def leafReductionReplaced {m : ℕ} (G : SimpleGraph V) (v : V) (l g : Fin m → V)
    (lp : Fin 2 → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧
    (((x = v ∧ (y = lp 0 ∨ y = lp 1)) ∨ (y = v ∧ (x = lp 0 ∨ x = lp 1))) ∨
      ((x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1 ∧ y ≠ v ∧ y ≠ lp 0 ∧ y ≠ lp 1) ∧
        (G.Adj x y ∨ ∃ k : Fin m, (x = l k ∧ y = g k) ∨ (x = g k ∧ y = l k))))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm)
    fun ⟨hc, h2⟩ ↦ Or.inr ⟨⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hc.1, hc.2.1, hc.2.2.1⟩,
      h2.elim (fun ha ↦ Or.inl ha.symm) fun ⟨k, hk⟩ ↦ Or.inr ⟨k, hk.symm.imp And.symm And.symm⟩⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma leafReductionReplaced_adj_of_surviving {m : ℕ} {G : SimpleGraph V} {v : V}
    {l g : Fin m → V} {lp : Fin 2 → V} {x y : V}
    (hx : x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1) (hy : y ≠ v ∧ y ≠ lp 0 ∧ y ≠ lp 1) :
    (leafReductionReplaced G v l g lp).Adj x y ↔
      x ≠ y ∧ (G.Adj x y ∨ ∃ k : Fin m, (x = l k ∧ y = g k) ∨ (x = g k ∧ y = l k)) := by
  simp only [leafReductionReplaced]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hx.1 rfl).elim
      · exact (hy.1 rfl).elim
    · exact ⟨hne, h2.2⟩
  · rintro ⟨hne, h2⟩
    exact ⟨hne, Or.inr ⟨⟨hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2⟩, h2⟩⟩

private noncomputable def leafReductionReplacedSumIso {m : ℕ} (G : SimpleGraph V) (v : V)
    (l g : Fin m → V) (lp : Fin 2 → V) (hv0 : v ≠ lp 0) (hv1 : v ≠ lp 1) (h01 : lp 0 ≠ lp 1) :
    (leafReducedGraph G v l g lp ⊕g pathGraph 3) ≃g leafReductionReplaced G v l g lp := by
  classical
  let f : {x : V // x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1} ⊕ Fin 3 → V
    | .inl x => x.1
    | .inr 0 => lp 0
    | .inr 1 => v
    | .inr 2 => lp 1
  let ginv : V → {x : V // x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1} ⊕ Fin 3 := fun x ↦
    if h1 : x = lp 0 then .inr 0
    else if h2 : x = v then .inr 1
    else if h3 : x = lp 1 then .inr 2
    else .inl ⟨x, h2, h1, h3⟩
  have hleft : Function.LeftInverse ginv f := by
    rintro (⟨x, hxv, hx0, hx1⟩ | i)
    · simp [f, ginv, hx0, hxv, hx1]
    · fin_cases i
      · simp [f, ginv]
      · simp [f, ginv, hv0]
      · simp [f, ginv, h01.symm, hv1.symm]
  have hright : Function.RightInverse ginv f := by
    intro x
    by_cases h1 : x = lp 0
    · simp [f, ginv, h1]
    · by_cases h2 : x = v
      · simp [f, ginv, h2, hv0]
      · by_cases h3 : x = lp 1
        · simp [f, ginv, h3, h01.symm, hv1.symm]
        · simp [f, ginv, h1, h2, h3]
  refine { toEquiv := { toFun := f, invFun := ginv, left_inv := hleft, right_inv := hright }
           map_rel_iff' := ?_ }
  intro a b
  rcases a with ⟨x, hx⟩ | i <;> rcases b with ⟨y, hy⟩ | j
  · simp only [Equiv.coe_fn_mk, f, sum_adj_inl, leafReducedGraph_adj,
      leafReductionReplaced_adj_of_surviving hx hy]
    constructor
    · rintro ⟨hne, ha | h'⟩
      · exact Or.inl ha
      · exact Or.inr ⟨hne, h'⟩
    · rintro (ha | ⟨hne, h'⟩)
      · exact ⟨G.ne_of_adj ha, Or.inl ha⟩
      · exact ⟨hne, Or.inr h'⟩
  · fin_cases j <;> simp [f, leafReductionReplaced, hx.1, hx.2.1, hx.2.2]
  · fin_cases i <;> simp [f, leafReductionReplaced, hy.1, hy.2.1, hy.2.2]
  · fin_cases i <;> fin_cases j <;>
      simp [f, leafReductionReplaced, pathGraph_adj, hv0, hv0.symm, hv1, hv1.symm, h01, h01.symm]

private lemma isLeaf_leafReductionReplaced_lp {m : ℕ} {G : SimpleGraph V} {v : V}
    {l g : Fin m → V} {lp : Fin 2 → V} (hv0 : v ≠ lp 0) (hv1 : v ≠ lp 1)
    (j : Fin 2) : (leafReductionReplaced G v l g lp).IsLeaf (lp j) := by
  refine ⟨v, ?_, fun w hw ↦ ?_⟩
  · fin_cases j <;> simp [leafReductionReplaced, hv0.symm, hv1.symm]
  · fin_cases j
    · rcases hw with ⟨_, ⟨⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩⟩
      · exact absurd rfl hv0
      · rfl
      · exact absurd rfl hc.2.1
    · rcases hw with ⟨_, ⟨⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩⟩
      · exact absurd rfl hv1
      · rfl
      · exact absurd rfl hc.2.2.1

private lemma isLeaf_leafReductionReplaced_l {m : ℕ} {G : SimpleGraph V} {v : V}
    {l g : Fin m → V} {lp : Fin 2 → V}
    (hl_adj : ∀ k : Fin m, G.Adj v (l k)) (hl_leaf : ∀ k : Fin m, G.IsLeaf (l k))
    (hg_adj : ∀ k : Fin m, G.Adj v (g k))
    (hl_inj : Function.Injective l) (hl_lp : ∀ k j, l k ≠ lp j)
    (hl_g : ∀ k₁ k₂, l k₁ ≠ g k₂) (hlp_g : ∀ j k, lp j ≠ g k) (k : Fin m) :
    (leafReductionReplaced G v l g lp).IsLeaf (l k) := by
  have hlv : l k ≠ v := G.ne_of_adj (hl_adj k).symm
  have hgv : g k ≠ v := G.ne_of_adj (hg_adj k).symm
  have hlk_surv : l k ≠ v ∧ l k ≠ lp 0 ∧ l k ≠ lp 1 := ⟨hlv, hl_lp k 0, hl_lp k 1⟩
  have hgk_surv : g k ≠ v ∧ g k ≠ lp 0 ∧ g k ≠ lp 1 :=
    ⟨hgv, (hlp_g 0 k).symm, (hlp_g 1 k).symm⟩
  refine ⟨g k, (leafReductionReplaced_adj_of_surviving hlk_surv hgk_surv).mpr
    ⟨hl_g k k, Or.inr ⟨k, Or.inl ⟨rfl, rfl⟩⟩⟩, fun w hw ↦ ?_⟩
  rcases hw with ⟨_, ⟨⟨h1, _⟩ | ⟨rfl, h2⟩⟩ | ⟨hc, ha | ⟨k', ⟨h1, h2⟩ | ⟨h1, _⟩⟩⟩⟩
  · exact absurd h1 hlv
  · rcases h2 with h2 | h2
    · exact absurd h2 (hl_lp k 0)
    · exact absurd h2 (hl_lp k 1)
  · have hwv : w = v := (hl_leaf k).eq_of_adj ha (hl_adj k).symm
    exact absurd hwv hc.2.2.2.1
  · rw [h2, ← hl_inj h1]
  · exact absurd h1 (hl_g k k')

private lemma cascadeStep_subset_leafReductionReplaced {m : ℕ} {G : SimpleGraph V} {v : V}
    {l g : Fin m → V} {lp : Fin 2 → V}
    (hl_adj : ∀ k : Fin m, G.Adj v (l k)) (hl_leaf : ∀ k : Fin m, G.IsLeaf (l k))
    (hlp_adj : ∀ j : Fin 2, G.Adj v (lp j)) (hlp_leaf : ∀ j : Fin 2, G.IsLeaf (lp j))
    (hlp_inj : Function.Injective lp) (hl_lp : ∀ k j, l k ≠ lp j)
    (hl_g : ∀ k₁ k₂, l k₁ ≠ g k₂)
    (hnb : G.neighborSet v ⊆ Set.range l ∪ Set.range lp ∪ Set.range g)
    {C : Set V} (hC : IsFloodingCascadeSet G C) :
    cascadeStep G C ⊆ cascadeStep (leafReductionReplaced G v l g lp) C := by
  intro x hx
  by_cases hxC : x ∈ C
  · exact subset_cascadeStep _ C hxC
  obtain ⟨u, huC, w, hwC, huw, hxu, hxw⟩ := (mem_cascadeStep.mp hx).resolve_left hxC
  have hl_mem : ∀ k : Fin m, l k ∈ C :=
    fun k ↦ isolatedOrLeaf_mem_of_isFloodingCascadeSet hC (Or.inr (hl_leaf k))
  have hlp_mem : ∀ j : Fin 2, lp j ∈ C :=
    fun j ↦ isolatedOrLeaf_mem_of_isFloodingCascadeSet hC (Or.inr (hlp_leaf j))
  by_cases hxv : x = v
  · subst hxv
    refine mem_cascadeStep.mpr (Or.inr ⟨lp 0, hlp_mem 0, lp 1, hlp_mem 1,
      hlp_inj.ne (by decide), ?_, ?_⟩)
    · exact ⟨G.ne_of_adj (hlp_adj 0), Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨G.ne_of_adj (hlp_adj 1), Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
  have hxl : ∀ k : Fin m, x ≠ l k := fun k h ↦ hxC (h ▸ hl_mem k)
  have hxlp : ∀ j : Fin 2, x ≠ lp j := fun j h ↦ hxC (h ▸ hlp_mem j)
  have hx_surv : x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1 := ⟨hxv, hxlp 0, hxlp 1⟩
  have hadj_lp_false : ∀ {y : V} {j : Fin 2}, y ≠ v → ¬ G.Adj y (lp j) := by
    intro y j hyv hyj
    exact hyv ((hlp_leaf j).eq_of_adj hyj.symm (hlp_adj j).symm)
  by_cases hxg : ∃ k : Fin m, x = g k
  · obtain ⟨k, rfl⟩ := hxg
    have hnot_both_v : u ≠ v ∨ w ≠ v := by
      by_contra hboth; rw [not_or, not_not, not_not] at hboth
      exact huw (hboth.1.trans hboth.2.symm)
    obtain ⟨z, hzC, hxz, hzv⟩ : ∃ z ∈ C, G.Adj (g k) z ∧ z ≠ v := by
      rcases hnot_both_v with huv | hwv
      · exact ⟨u, huC, hxu, huv⟩
      · exact ⟨w, hwC, hxw, hwv⟩
    have hz0 : z ≠ lp 0 := fun h ↦ hadj_lp_false hxv (h ▸ hxz)
    have hz1 : z ≠ lp 1 := fun h ↦ hadj_lp_false hxv (h ▸ hxz)
    have hzlk : z ≠ l k := fun h ↦
      hxv ((hl_leaf k).eq_of_adj (h ▸ hxz).symm (hl_adj k).symm)
    have hlk_surv : l k ≠ v ∧ l k ≠ lp 0 ∧ l k ≠ lp 1 :=
      ⟨G.ne_of_adj (hl_adj k).symm, hl_lp k 0, hl_lp k 1⟩
    refine mem_cascadeStep.mpr (Or.inr ⟨z, hzC, l k, hl_mem k, hzlk, ?_, ?_⟩)
    · exact (leafReductionReplaced_adj_of_surviving hx_surv ⟨hzv, hz0, hz1⟩).mpr
        ⟨G.ne_of_adj hxz, Or.inl hxz⟩
    · exact (leafReductionReplaced_adj_of_surviving hx_surv hlk_surv).mpr
        ⟨(hl_g k k).symm, Or.inr ⟨k, Or.inr ⟨rfl, rfl⟩⟩⟩
  · have hnot_nb : ¬ G.Adj v x := by
      intro hvx
      rcases hnb hvx with (⟨k, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩
      · exact hxl k rfl
      · exact hxlp j rfl
      · exact hxg ⟨k, rfl⟩
    have huv : u ≠ v := fun h ↦ hnot_nb (h ▸ hxu.symm)
    have hwv : w ≠ v := fun h ↦ hnot_nb (h ▸ hxw.symm)
    have hu0 : u ≠ lp 0 := fun h ↦ hadj_lp_false hxv (h ▸ hxu)
    have hu1 : u ≠ lp 1 := fun h ↦ hadj_lp_false hxv (h ▸ hxu)
    have hw0 : w ≠ lp 0 := fun h ↦ hadj_lp_false hxv (h ▸ hxw)
    have hw1 : w ≠ lp 1 := fun h ↦ hadj_lp_false hxv (h ▸ hxw)
    refine mem_cascadeStep.mpr (Or.inr ⟨u, huC, w, hwC, huw, ?_, ?_⟩)
    · exact (leafReductionReplaced_adj_of_surviving hx_surv ⟨huv, hu0, hu1⟩).mpr
        ⟨G.ne_of_adj hxu, Or.inl hxu⟩
    · exact (leafReductionReplaced_adj_of_surviving hx_surv ⟨hwv, hw0, hw1⟩).mpr
        ⟨G.ne_of_adj hxw, Or.inl hxw⟩

private lemma cascadeStep_leafReductionReplaced_subset {m : ℕ} {G : SimpleGraph V} {v : V}
    {l g : Fin m → V} {lp : Fin 2 → V}
    (hl_adj : ∀ k : Fin m, G.Adj v (l k)) (hl_leaf : ∀ k : Fin m, G.IsLeaf (l k))
    (hlp_adj : ∀ j : Fin 2, G.Adj v (lp j))
    (hg_adj : ∀ k : Fin m, G.Adj v (g k))
    (hl_inj : Function.Injective l) (hg_inj : Function.Injective g)
    (hl_lp : ∀ k j, l k ≠ lp j)
    (hl_g : ∀ k₁ k₂, l k₁ ≠ g k₂) (hlp_g : ∀ j k, lp j ≠ g k)
    {C : Set V} (hvC : v ∈ C) (hC : IsFloodingCascadeSet (leafReductionReplaced G v l g lp) C) :
    cascadeStep (leafReductionReplaced G v l g lp) C ⊆ cascadeStep G C := by
  have hv0 : v ≠ lp 0 := G.ne_of_adj (hlp_adj 0)
  have hv1 : v ≠ lp 1 := G.ne_of_adj (hlp_adj 1)
  have hleaf_lp : ∀ j : Fin 2, (leafReductionReplaced G v l g lp).IsLeaf (lp j) :=
    isLeaf_leafReductionReplaced_lp hv0 hv1
  have hleaf_l : ∀ k : Fin m, (leafReductionReplaced G v l g lp).IsLeaf (l k) :=
    isLeaf_leafReductionReplaced_l hl_adj hl_leaf hg_adj hl_inj hl_lp hl_g hlp_g
  intro x hx
  by_cases hxC : x ∈ C
  · exact subset_cascadeStep G C hxC
  have hxv : x ≠ v := fun h ↦ hxC (h ▸ hvC)
  have hxlp : ∀ j : Fin 2, x ≠ lp j := fun j h ↦ hxC (h ▸
    isolatedOrLeaf_mem_of_isFloodingCascadeSet hC (Or.inr (hleaf_lp j)))
  have hxl : ∀ k : Fin m, x ≠ l k := fun k h ↦ hxC (h ▸
    isolatedOrLeaf_mem_of_isFloodingCascadeSet hC (Or.inr (hleaf_l k)))
  obtain ⟨u, huC, w, hwC, huw, hxu, hxw⟩ := (mem_cascadeStep.mp hx).resolve_left hxC
  have hsurv : ∀ {y : V}, (leafReductionReplaced G v l g lp).Adj x y →
      y ≠ v ∧ y ≠ lp 0 ∧ y ≠ lp 1 := by
    intro y hxy
    rcases hxy with ⟨_, ⟨⟨rfl, _⟩ | ⟨rfl, hy⟩⟩ | ⟨hc, _⟩⟩
    · exact absurd rfl hxv
    · rcases hy with rfl | rfl <;> [exact absurd rfl (hxlp 0); exact absurd rfl (hxlp 1)]
    · exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  have hu_surv := hsurv hxu
  have hw_surv := hsurv hxw
  have hxu' := (leafReductionReplaced_adj_of_surviving ⟨hxv, hxlp 0, hxlp 1⟩ hu_surv).mp hxu
  have hxw' := (leafReductionReplaced_adj_of_surviving ⟨hxv, hxlp 0, hxlp 1⟩ hw_surv).mp hxw
  by_cases hxg : ∃ k : Fin m, x = g k
  · obtain ⟨k, rfl⟩ := hxg
    have hnot_both_lk : u ≠ l k ∨ w ≠ l k := by
      by_contra hboth; rw [not_or, not_not, not_not] at hboth
      exact huw (hboth.1.trans hboth.2.symm)
    have hadj_of_ne : ∀ {y : V}, (leafReductionReplaced G v l g lp).Adj (g k) y → y ≠ l k →
        G.Adj (g k) y ∧ y ≠ v := by
      intro y hgy hne
      have hy_surv := hsurv hgy
      rcases ((leafReductionReplaced_adj_of_surviving ⟨hxv, hxlp 0, hxlp 1⟩ hy_surv).mp hgy).2
        with ha | ⟨k', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · exact ⟨ha, hy_surv.1⟩
      · exact absurd h1.symm (hl_g k' k)
      · exact absurd (by rw [h2, ← hg_inj h1]) hne
    obtain ⟨z, hzC, hgz, hzv⟩ : ∃ z ∈ C, G.Adj (g k) z ∧ z ≠ v := by
      rcases hnot_both_lk with hulk | hwlk
      · obtain ⟨ha, hzv⟩ := hadj_of_ne hxu hulk
        exact ⟨u, huC, ha, hzv⟩
      · obtain ⟨ha, hzv⟩ := hadj_of_ne hxw hwlk
        exact ⟨w, hwC, ha, hzv⟩
    exact mem_cascadeStep.mpr (Or.inr ⟨z, hzC, v, hvC, hzv, hgz, (hg_adj k).symm⟩)
  · have hadj_orig : ∀ {y : V},
        (x ≠ y ∧ (G.Adj x y ∨ ∃ k : Fin m, (x = l k ∧ y = g k) ∨ (x = g k ∧ y = l k))) →
        G.Adj x y := by
      rintro y ⟨_, ha | ⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
      · exact ha
      · exact absurd h1 (hxl k)
      · exact absurd h1 (fun h ↦ hxg ⟨k, h⟩)
    exact mem_cascadeStep.mpr
      (Or.inr ⟨u, huC, w, hwC, huw, hadj_orig hxu', hadj_orig hxw'⟩)

private theorem isFloodingCascadeSet_iff_leafReductionReplaced [Finite V] {m : ℕ}
    {G : SimpleGraph V} {v : V} {l g : Fin m → V} {lp : Fin 2 → V}
    (hl_adj : ∀ k : Fin m, G.Adj v (l k)) (hl_leaf : ∀ k : Fin m, G.IsLeaf (l k))
    (hlp_adj : ∀ j : Fin 2, G.Adj v (lp j)) (hlp_leaf : ∀ j : Fin 2, G.IsLeaf (lp j))
    (hg_adj : ∀ k : Fin m, G.Adj v (g k))
    (hl_inj : Function.Injective l) (hg_inj : Function.Injective g)
    (hlp_inj : Function.Injective lp) (hl_lp : ∀ k j, l k ≠ lp j)
    (hl_g : ∀ k₁ k₂, l k₁ ≠ g k₂) (hlp_g : ∀ j k, lp j ≠ g k)
    (hnb : G.neighborSet v ⊆ Set.range l ∪ Set.range lp ∪ Set.range g) (C : Set V) :
    IsFloodingCascadeSet G C ↔ IsFloodingCascadeSet (leafReductionReplaced G v l g lp) C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G' := leafReductionReplaced G v l g lp
  have hto : ∀ d : ℕ, ∀ S : Finset V, Fintype.card V - S.card ≤ d →
      IsFloodingCascadeSet G (S : Set V) → IsFloodingCascadeSet G' (S : Set V) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro S hd hSG
      by_cases huniv : S = Finset.univ
      · subst huniv; simp
      · have hne_step : cascadeFinsetStep G S ≠ S := by
          intro hfix
          have hseq : ∀ k, cascadeSeq G (S : Set V) k = (S : Set V) := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [cascadeSeq_succ, ihk, ← coe_cascadeFinsetStep, hfix]
          have hcl : cascadeClosure G (S : Set V) = (S : Set V) := by
            rw [cascadeClosure_def]; ext y; simp [hseq]
          rw [isFloodingCascadeSet_iff, hcl, Finset.coe_eq_univ] at hSG
          exact huniv hSG
        have hss : S ⊂ cascadeFinsetStep G S :=
          ssubset_iff_subset_ne.mpr
            ⟨Finset.coe_subset.mp (by rw [coe_cascadeFinsetStep]; exact subset_cascadeStep G _),
              hne_step.symm⟩
        have hcard_lt : S.card < (cascadeFinsetStep G S).card := Finset.card_lt_card hss
        have hstepG : IsFloodingCascadeSet G ((cascadeFinsetStep G S : Finset V) : Set V) := by
          rw [coe_cascadeFinsetStep, isFloodingCascadeSet_cascadeStep_iff]; exact hSG
        have hlt_d : Fintype.card V - (cascadeFinsetStep G S).card < d := by
          have := (cascadeFinsetStep G S).card_le_univ; omega
        have hstepG' := ih (Fintype.card V - (cascadeFinsetStep G S).card) hlt_d
          (cascadeFinsetStep G S) le_rfl hstepG
        rw [coe_cascadeFinsetStep] at hstepG'
        have hmono := isFloodingCascadeSet_mono hstepG'
          (cascadeStep_subset_leafReductionReplaced hl_adj hl_leaf hlp_adj hlp_leaf
            hlp_inj hl_lp hl_g hnb hSG)
        exact (isFloodingCascadeSet_cascadeStep_iff G' _).mp hmono
  have hv0 : v ≠ lp 0 := G.ne_of_adj (hlp_adj 0)
  have hv1 : v ≠ lp 1 := G.ne_of_adj (hlp_adj 1)
  have h01 : lp 0 ≠ lp 1 := hlp_inj.ne (by decide)
  have hback : ∀ d : ℕ, ∀ S : Finset V, Fintype.card V - S.card ≤ d →
      IsFloodingCascadeSet G' (S : Set V) → IsFloodingCascadeSet G (S : Set V) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro S hd hSG'
      by_cases huniv : S = Finset.univ
      · subst huniv; simp
      · by_cases hvS : v ∈ S
        · have hne_step : cascadeFinsetStep G' S ≠ S := by
            intro hfix
            have hseq : ∀ k, cascadeSeq G' (S : Set V) k = (S : Set V) := fun k ↦ by
              induction k with
              | zero => rfl
              | succ k ihk =>
                rw [cascadeSeq_succ, ihk, ← coe_cascadeFinsetStep, hfix]
            have hcl : cascadeClosure G' (S : Set V) = (S : Set V) := by
              rw [cascadeClosure_def]; ext y; simp [hseq]
            rw [isFloodingCascadeSet_iff, hcl, Finset.coe_eq_univ] at hSG'
            exact huniv hSG'
          have hss : S ⊂ cascadeFinsetStep G' S :=
            ssubset_iff_subset_ne.mpr
              ⟨Finset.coe_subset.mp
                  (by rw [coe_cascadeFinsetStep]; exact subset_cascadeStep G' _),
                hne_step.symm⟩
          have hcard_lt : S.card < (cascadeFinsetStep G' S).card := Finset.card_lt_card hss
          have hstepG' : IsFloodingCascadeSet G' ((cascadeFinsetStep G' S : Finset V) : Set V) := by
            rw [coe_cascadeFinsetStep, isFloodingCascadeSet_cascadeStep_iff]; exact hSG'
          have hlt_d : Fintype.card V - (cascadeFinsetStep G' S).card < d := by
            have := (cascadeFinsetStep G' S).card_le_univ; omega
          have hstepG := ih (Fintype.card V - (cascadeFinsetStep G' S).card) hlt_d
            (cascadeFinsetStep G' S) le_rfl hstepG'
          rw [coe_cascadeFinsetStep] at hstepG
          have hmono := isFloodingCascadeSet_mono hstepG
            (cascadeStep_leafReductionReplaced_subset hl_adj hl_leaf hlp_adj hg_adj hl_inj hg_inj
              hl_lp hl_g hlp_g hvS hSG')
          exact (isFloodingCascadeSet_cascadeStep_iff G _).mp hmono
        · have hlp0 : lp 0 ∈ S := Finset.mem_coe.mp (isolatedOrLeaf_mem_of_isFloodingCascadeSet
            hSG' (Or.inr (isLeaf_leafReductionReplaced_lp hv0 hv1 0)))
          have hlp1 : lp 1 ∈ S := Finset.mem_coe.mp (isolatedOrLeaf_mem_of_isFloodingCascadeSet
            hSG' (Or.inr (isLeaf_leafReductionReplaced_lp hv0 hv1 1)))
          let S' := insert v S
          have hcS' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hvS
          have hleS' : S'.card ≤ Fintype.card V := S'.card_le_univ
          have hlt_d : Fintype.card V - S'.card < d := by omega
          have hS'G' : IsFloodingCascadeSet G' (S' : Set V) :=
            isFloodingCascadeSet_mono hSG' (Finset.coe_subset.mpr (Finset.subset_insert v S))
          have hS'G := ih (Fintype.card V - S'.card) hlt_d S' le_rfl hS'G'
          have hsub_step : (S' : Set V) ⊆ cascadeStep G (S : Set V) := by
            intro y hy
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyS
            · exact mem_cascadeStep.mpr
                (Or.inr ⟨lp 0, hlp0, lp 1, hlp1, h01, hlp_adj 0, hlp_adj 1⟩)
            · exact subset_cascadeStep G _ hyS
          exact (isFloodingCascadeSet_cascadeStep_iff G _).mp
            (isFloodingCascadeSet_mono hS'G hsub_step)
  have hfinC : C.Finite := Set.toFinite C
  have heq : (hfinC.toFinset : Set V) = C := hfinC.coe_toFinset
  rw [← heq]
  exact ⟨hto _ _ le_rfl, hback _ _ le_rfl⟩

/-- General leaf-reduction theorem (Lemma `\label{Shaboingboing}` without requiring `g k` to be
non-leaves): if `v` has neighbors partitioned into leaves `l : Fin m → V`, two extra leaves
`lp : Fin 2 → V`, and `m` further neighbors `g : Fin m → V`, then
$F_G(x) = F_{P_3}(x) \cdot F_{G'}(x)$ where $G'$ is `leafReducedGraph G v l g lp`. -/
theorem floodPolynomial_leafReducedGraph [Fintype V] [DecidableEq V] {m : ℕ}
    {G : SimpleGraph V} {v : V} {l g : Fin m → V} {lp : Fin 2 → V}
    (hl_adj : ∀ k : Fin m, G.Adj v (l k)) (hl_leaf : ∀ k : Fin m, G.IsLeaf (l k))
    (hlp_adj : ∀ j : Fin 2, G.Adj v (lp j)) (hlp_leaf : ∀ j : Fin 2, G.IsLeaf (lp j))
    (hg_adj : ∀ k : Fin m, G.Adj v (g k))
    (hl_inj : Function.Injective l) (hg_inj : Function.Injective g)
    (hlp_inj : Function.Injective lp) (hl_lp : ∀ k j, l k ≠ lp j)
    (hl_g : ∀ k₁ k₂, l k₁ ≠ g k₂) (hlp_g : ∀ j k, lp j ≠ g k)
    (hnb : G.neighborSet v ⊆ Set.range l ∪ Set.range lp ∪ Set.range g) :
    floodPolynomial G =
      floodPolynomial (pathGraph 3) * floodPolynomial (leafReducedGraph G v l g lp) := by
  classical
  have hfinset : floodFinsets G = floodFinsets (leafReductionReplaced G v l g lp) := by
    ext C; simp only [mem_floodFinsets]
    exact isFloodingCascadeSet_iff_leafReductionReplaced hl_adj hl_leaf hlp_adj hlp_leaf hg_adj
      hl_inj hg_inj hlp_inj hl_lp hl_g hlp_g hnb (C : Set V)
  have heqv := leafReductionReplacedSumIso G v l g lp (G.ne_of_adj (hlp_adj 0))
    (G.ne_of_adj (hlp_adj 1)) (hlp_inj.ne (by decide))
  rw [floodPolynomial_eq_of_floodFinsets_eq hfinset, ← iso_floodPolynomial_eq heqv,
    floodPolynomial_sum, mul_comm]

/-- Lemma `\label{Shaboingboing}` (exact neighborhood cardinality formulation): if
`(G.neighborSet v).ncard = 2 * m + 2` and `(G.leafNeighbors v).ncard = m + 2`, then there exist
injective enumerations `l`, `lp`, and `g` of the leaf and non-leaf neighbors of `v` such that
$F_G(x) = F_{P_3}(x) \cdot F_{G'}(x)$ for `G' = leafReducedGraph G v l g lp`. -/
theorem exists_leafReducedGraph_of_ncard_neighborSet [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (v : V)
    (hdeg : (G.neighborSet v).ncard = 2 * m + 2)
    (hleaves : (G.leafNeighbors v).ncard = m + 2) :
    ∃ (l g : Fin m → V) (lp : Fin 2 → V),
      Function.Injective l ∧ Function.Injective g ∧ Function.Injective lp ∧
      (∀ k, l k ∈ G.leafNeighbors v) ∧ (∀ j, lp j ∈ G.leafNeighbors v) ∧
      (∀ k, g k ∈ G.neighborSet v \ G.leafNeighbors v) ∧
      (∀ k j, l k ≠ lp j) ∧
      floodPolynomial G =
        floodPolynomial (pathGraph 3) * floodPolynomial (leafReducedGraph G v l g lp) := by
  classical
  let L : Finset V := (G.leafNeighbors v).toFinset
  let N : Finset V := (G.neighborSet v \ G.leafNeighbors v).toFinset
  have hsub : G.leafNeighbors v ⊆ G.neighborSet v := fun _ hw ↦ hw.1
  have hLcard : L.card = m + 2 := by simpa [L, Set.ncard_eq_toFinset_card'] using hleaves
  have hNncard : (G.neighborSet v \ G.leafNeighbors v).ncard = m := by
    have := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    omega
  have hNcard : N.card = m := by simpa [N, Set.ncard_eq_toFinset_card'] using hNncard
  let eL : Fin (m + 2) ≃ L := (L.equivFinOfCardEq hLcard).symm
  let eN : Fin m ≃ N := (N.equivFinOfCardEq hNcard).symm
  let l : Fin m → V := fun k ↦ (eL ⟨k.1, by omega⟩).1
  let lp : Fin 2 → V := fun j ↦ (eL ⟨m + j.1, by omega⟩).1
  let g : Fin m → V := fun k ↦ (eN k).1
  have hl_mem : ∀ k, l k ∈ G.leafNeighbors v := fun k ↦ Set.mem_toFinset.mp (eL ⟨k.1, by omega⟩).2
  have hlp_mem : ∀ j, lp j ∈ G.leafNeighbors v :=
    fun j ↦ Set.mem_toFinset.mp (eL ⟨m + j.1, by omega⟩).2
  have hg_mem : ∀ k, g k ∈ G.neighborSet v \ G.leafNeighbors v :=
    fun k ↦ Set.mem_toFinset.mp (eN k).2
  have hl_inj : Function.Injective l := fun k₁ k₂ h ↦ by
    have := eL.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hlp_inj : Function.Injective lp := fun j₁ j₂ h ↦ by
    have := eL.injective (Subtype.ext h)
    have hv := congrArg Fin.val this
    dsimp at hv
    exact Fin.ext (by omega)
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ eN.injective (Subtype.ext h)
  have hl_lp : ∀ k j, l k ≠ lp j := fun k j h ↦ by
    have := eL.injective (Subtype.ext h)
    have hv := congrArg Fin.val this
    dsimp at hv
    have := k.isLt
    omega
  have hl_g : ∀ k₁ k₂, l k₁ ≠ g k₂ := fun k₁ k₂ h ↦ (hg_mem k₂).2 (h ▸ hl_mem k₁)
  have hlp_g : ∀ j k, lp j ≠ g k := fun j k h ↦ (hg_mem k).2 (h ▸ hlp_mem j)
  have hnb : G.neighborSet v ⊆ Set.range l ∪ Set.range lp ∪ Set.range g := by
    intro w hw
    by_cases hwL : w ∈ G.leafNeighbors v
    · obtain ⟨⟨idx, hidx⟩, hid⟩ := eL.surjective ⟨w, Set.mem_toFinset.mpr hwL⟩
      have hval : (eL ⟨idx, hidx⟩).1 = w := congrArg Subtype.val hid
      by_cases hlt : idx < m
      · exact Or.inl (Or.inl ⟨⟨idx, hlt⟩, hval⟩)
      · exact Or.inl (Or.inr ⟨⟨idx - m, by omega⟩,
          (congrArg Subtype.val (congrArg eL (Fin.ext (by dsimp; omega)))).trans hval⟩)
    · obtain ⟨k, hk⟩ := eN.surjective ⟨w, Set.mem_toFinset.mpr ⟨hw, hwL⟩⟩
      exact Or.inr ⟨k, congrArg Subtype.val hk⟩
  refine ⟨l, g, lp, hl_inj, hg_inj, hlp_inj, hl_mem, hlp_mem, hg_mem, hl_lp, ?_⟩
  exact floodPolynomial_leafReducedGraph (fun k ↦ (hl_mem k).1) (fun k ↦ (hl_mem k).2)
    (fun j ↦ (hlp_mem j).1) (fun j ↦ (hlp_mem j).2) (fun k ↦ (hg_mem k).1)
    hl_inj hg_inj hlp_inj hl_lp hl_g hlp_g hnb

/-- Concrete Example 5.2 witness (`m = 1`): `P_4` with two leaves attached to vertex `1` reduces
via `leafReducedGraph` to `P_3 ⊕g P_3`, giving flood polynomial $(x^3 + x^2)^2$. -/
theorem leafReduction_example :
    let G : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5)
    let l : Fin 1 → Fin 6 := fun _ ↦ 0
    let g : Fin 1 → Fin 6 := fun _ ↦ 2
    let lp : Fin 2 → Fin 6 := ![4, 5]
    (G.neighborSet 1).ncard = 4 ∧ (G.leafNeighbors 1).ncard = 3 ∧
      floodPolynomial G =
        floodPolynomial (pathGraph 3) * floodPolynomial (leafReducedGraph G 1 l g lp) ∧
      floodPolynomial G = (Polynomial.X ^ 3 + Polynomial.X ^ 2) ^ 2 := by
  let G : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5)
  let l : Fin 1 → Fin 6 := fun _ ↦ 0
  let g : Fin 1 → Fin 6 := fun _ ↦ 2
  let lp : Fin 2 → Fin 6 := ![4, 5]
  have hadj : ∀ a b : Fin 6, G.Adj a b ↔ a ≠ b ∧
      (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
        (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
        (b = 1 ∧ a = 4) ∨ (b = 1 ∧ a = 5))) := by
    intro a b; simp [G, SimpleGraph.fromRel_adj]
  have hnb1 : G.neighborSet 1 = {0, 2, 4, 5} := by
    ext w; simp only [mem_neighborSet, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases w <;> decide
  have hl0 : G.IsLeaf 0 := ⟨1, (hadj 0 1).mpr (by decide), fun w hw ↦ by
    dsimp only at hw; rw [hadj] at hw; fin_cases w <;> revert hw <;> decide⟩
  have hl4 : G.IsLeaf 4 := ⟨1, (hadj 4 1).mpr (by decide), fun w hw ↦ by
    dsimp only at hw; rw [hadj] at hw; fin_cases w <;> revert hw <;> decide⟩
  have hl5 : G.IsLeaf 5 := ⟨1, (hadj 5 1).mpr (by decide), fun w hw ↦ by
    dsimp only at hw; rw [hadj] at hw; fin_cases w <;> revert hw <;> decide⟩
  have hnl2 : ¬ G.IsLeaf 2 := fun h ↦ by
    have := h.eq_of_adj ((hadj 2 1).mpr (by decide)) ((hadj 2 3).mpr (by decide))
    revert this; decide
  have hL1 : G.leafNeighbors 1 = {0, 4, 5} := by
    ext w; simp only [mem_leafNeighbors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases w
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨(hadj 1 0).mpr (by decide), hl0⟩⟩
    · exact ⟨fun h ↦ by have := h.1; rw [hadj] at this; revert this; decide,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h.2 hnl2, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ by have := h.1; rw [hadj] at this; revert this; decide,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨(hadj 1 4).mpr (by decide), hl4⟩⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨(hadj 1 5).mpr (by decide), hl5⟩⟩
  have hdeg : (G.neighborSet 1).ncard = 4 := by
    rw [hnb1, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  have hleaves : (G.leafNeighbors 1).ncard = 3 := by
    rw [hL1, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have hred := floodPolynomial_leafReducedGraph (G := G) (v := 1) (l := l) (g := g) (lp := lp)
    (fun _ ↦ (hadj 1 0).mpr (by decide)) (fun _ ↦ hl0)
    (fun j ↦ by fin_cases j <;> rw [hadj] <;> decide)
    (fun j ↦ by fin_cases j <;> [exact hl4; exact hl5])
    (fun _ ↦ (hadj 1 2).mpr (by decide))
    (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b)
    (fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide)
    (fun _ j ↦ by fin_cases j <;> decide) (fun _ _ ↦ by decide)
    (fun j _ ↦ by fin_cases j <;> decide) (by
      rw [hnb1]; intro w hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨0, rfl⟩)
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl (Or.inr ⟨0, rfl⟩)
      · exact Or.inl (Or.inr ⟨1, rfl⟩))
  let e : leafReducedGraph G 1 l g lp ≃g pathGraph 3 :=
    { toEquiv :=
        { toFun := fun x ↦ if x.1 = 0 then 0 else if x.1 = 2 then 1 else 2
          invFun := fun i ↦ match i with
            | 0 => ⟨0, by decide⟩
            | 1 => ⟨2, by decide⟩
            | 2 => ⟨3, by decide⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            have hx' : x ≠ 1 ∧ x ≠ 4 ∧ x ≠ 5 := by simpa [lp] using hx
            have hx_mem : x = 0 ∨ x = 2 ∨ x = 3 := by
              fin_cases x <;>
                first
                | exact Or.inl rfl
                | exact Or.inr (Or.inl rfl)
                | exact Or.inr (Or.inr rfl)
                | exact False.elim (hx'.1 rfl)
                | exact False.elim (hx'.2.1 rfl)
                | exact False.elim (hx'.2.2 rfl)
            rcases hx_mem with rfl | rfl | rfl <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> decide }
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        have ha' : a ≠ 1 ∧ a ≠ 4 ∧ a ≠ 5 := by simpa [lp] using ha
        have hb' : b ≠ 1 ∧ b ≠ 4 ∧ b ≠ 5 := by simpa [lp] using hb
        have ha_mem : a = 0 ∨ a = 2 ∨ a = 3 := by
          fin_cases a <;>
            first
            | exact Or.inl rfl
            | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr rfl)
            | exact False.elim (ha'.1 rfl)
            | exact False.elim (ha'.2.1 rfl)
            | exact False.elim (ha'.2.2 rfl)
        have hb_mem : b = 0 ∨ b = 2 ∨ b = 3 := by
          fin_cases b <;>
            first
            | exact Or.inl rfl
            | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr rfl)
            | exact False.elim (hb'.1 rfl)
            | exact False.elim (hb'.2.1 rfl)
            | exact False.elim (hb'.2.2 rfl)
        simp only [Equiv.coe_fn_mk, leafReducedGraph_adj, hadj, pathGraph_adj, l, g,
          Fin.exists_fin_one]
        rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl <;> simp }
  have hp3 : floodPolynomial (pathGraph 3) = Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    rw [floodPolynomial_pathGraph_eq_floodFibPoly (by decide),
      show (3 : ℕ) = 1 + 2 from rfl, floodFibPoly_add_two, floodFibPoly_two, floodFibPoly_one]
    ring
  refine ⟨hdeg, hleaves, hred, ?_⟩
  rw [hred, iso_floodPolynomial_eq e, hp3]; ring

end LeafReduction

section EvenPathGraphs

private lemma mem_floodFinsets_pathGraph_iff_nat {n : ℕ} (hn : 1 ≤ n) (C : Finset (Fin n)) :
    C ∈ floodFinsets (pathGraph n) ↔
      (⟨0, hn⟩ ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C := by
  rw [mem_floodFinsets, isFloodingCascadeSet_pathGraph_iff, hasPathFloodProperty_iff]
  simp only [Finset.mem_coe]
  exact and_congr ⟨fun h ↦ h hn, fun h _ ↦ h⟩ Iff.rfl

private lemma mem_floodFinsets_cycleGraph_nat_iff {n : ℕ} (hn : 3 ≤ n) (C : Finset (Fin n)) :
    C ∈ floodFinsets (cycleGraph n) ↔
      (⟨0, by omega⟩ ∈ C ∨ ⟨n - 1, by omega⟩ ∈ C) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, by omega⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C := by
  rw [mem_floodFinsets, isFloodingCascadeSet_cycleGraph_iff_add_one hn]
  have : NeZero n := ⟨by omega⟩
  have h1 : ∀ hlt, (⟨1, hlt⟩ : Fin n) = 1 :=
    fun _ ↦ Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  have h1v : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  simp_rw [Finset.mem_coe, h1]
  constructor
  · intro h
    refine ⟨(h ⟨n - 1, by omega⟩).symm.imp (fun h0 ↦ ?_) id, fun i hi ↦ ?_⟩
    · have hadd : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]; dsimp only
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rwa [hadd] at h0
    · have hadd : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]; exact Nat.mod_eq_of_lt hi
      simpa [hadd] using h ⟨i, by omega⟩
  · rintro ⟨hwrap, hcon⟩ ⟨i, hi⟩
    by_cases hi1 : i + 1 < n
    · have hadd : (⟨i, hi⟩ : Fin n) + 1 = ⟨i + 1, hi1⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]; exact Nat.mod_eq_of_lt hi1
      simpa [hadd] using hcon i hi1
    · have hilast : (⟨i, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hadd : (⟨i, hi⟩ : Fin n) + 1 = ⟨0, by omega⟩ := Fin.ext <| by
        rw [Fin.val_add, h1v]; dsimp only
        rw [show i + 1 = n by omega, Nat.mod_self]
      rw [hadd, hilast]
      exact hwrap.symm

/-- Restrict a subset `C ⊆ Fin (2 * n)` to its lower half `0 .. n - 1` as a subset of `Fin n`. -/
def splitHalfFst {n : ℕ} (C : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (⟨i.1, by omega⟩ : Fin (2 * n)) ∈ C

/-- Restrict `C ⊆ Fin (2 * n)` to its upper half `n .. 2 * n - 1` as a subset of `Fin n`. -/
def splitHalfSnd {n : ℕ} (C : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (⟨n + i.1, by omega⟩ : Fin (2 * n)) ∈ C

/-- Join subsets `X, Y ⊆ Fin n` into the lower and upper halves of `Fin (2 * n)`. -/
def joinHalves {n : ℕ} (X Y : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun k : Fin (2 * n) ↦
    if h : k.1 < n then ⟨k.1, h⟩ ∈ X else ⟨k.1 - n, by omega⟩ ∈ Y

@[simp] lemma mem_splitHalfFst {n : ℕ} {C : Finset (Fin (2 * n))} {i : Fin n} :
    i ∈ splitHalfFst C ↔ (⟨i.1, by omega⟩ : Fin (2 * n)) ∈ C := by
  simp [splitHalfFst]

@[simp] lemma mem_splitHalfSnd {n : ℕ} {C : Finset (Fin (2 * n))} {i : Fin n} :
    i ∈ splitHalfSnd C ↔ (⟨n + i.1, by omega⟩ : Fin (2 * n)) ∈ C := by
  simp [splitHalfSnd]

lemma mem_joinHalves_lt {n : ℕ} {X Y : Finset (Fin n)} {i : ℕ} (hi : i < n) :
    (⟨i, by omega⟩ : Fin (2 * n)) ∈ joinHalves X Y ↔ (⟨i, hi⟩ : Fin n) ∈ X := by
  simp [joinHalves, hi]

lemma mem_joinHalves_ge {n : ℕ} {X Y : Finset (Fin n)} {i : ℕ} (hi1 : n ≤ i)
    (hi2 : i < 2 * n) :
    (⟨i, hi2⟩ : Fin (2 * n)) ∈ joinHalves X Y ↔ (⟨i - n, by omega⟩ : Fin n) ∈ Y := by
  have hnot : ¬ i < n := by omega
  simp [joinHalves, hnot]

lemma card_splitHalfFst_add_snd {n : ℕ} (C : Finset (Fin (2 * n))) :
    (splitHalfFst C).card + (splitHalfSnd C).card = C.card := by
  classical
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n + i.1, by omega⟩)
      invFun := fun k ↦ if h : k.1 < n then .inl ⟨k.1, h⟩ else .inr ⟨k.1 - n, by omega⟩
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp [i.isLt]
        · dsimp only [Sum.elim_inr]
          split_ifs with h
          · exact absurd h (Nat.not_lt.mpr (Nat.le_add_right _ _))
          · exact congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel_left _ _))
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with h
        · exact Fin.ext rfl
        · exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h)) }
  let S : Finset (Fin n ⊕ Fin n) := Finset.univ.filter fun x ↦ e x ∈ C
  have hS : S.card = C.card := by
    refine Finset.card_bij (fun x _ ↦ e x) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ e.injective h) fun y hy ↦
        ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          e.apply_symm_apply y⟩
  have hL : S.toLeft = splitHalfFst C := by ext i; simp [S, e, splitHalfFst]
  have hR : S.toRight = splitHalfSnd C := by ext i; simp [S, e, splitHalfSnd]
  rw [← hL, ← hR, Finset.card_toLeft_add_card_toRight, hS]

lemma splitHalfFst_joinHalves {n : ℕ} (X Y : Finset (Fin n)) :
    splitHalfFst (joinHalves X Y) = X := by
  ext ⟨i, hi⟩; simp [mem_joinHalves_lt hi]

lemma splitHalfSnd_joinHalves {n : ℕ} (X Y : Finset (Fin n)) :
    splitHalfSnd (joinHalves X Y) = Y := by
  ext ⟨i, hi⟩
  have heq := mem_joinHalves_ge (X := X) (Y := Y) (i := n + i) (by omega) (by omega)
  simpa [show n + i - n = i by omega] using heq

lemma joinHalves_splitHalf {n : ℕ} (C : Finset (Fin (2 * n))) :
    joinHalves (splitHalfFst C) (splitHalfSnd C) = C := by
  ext ⟨i, hi⟩
  by_cases h : i < n
  · simp [mem_joinHalves_lt h]
  · rw [mem_joinHalves_ge (by omega) hi, mem_splitHalfSnd]
    simp [show n + (i - n) = i by omega]

/-- Size-preserving bijection $\mathcal{F}(P_{2n}) \simeq \mathcal{F}(P_n) \times \mathcal{F}(O_n)$
for `3 ≤ n`, matching Section 5.1 of `arXiv:2504.04233`. -/
noncomputable def floodFinsets_pathGraph_two_mul_equiv_prod {n : ℕ} (hn : 3 ≤ n) :
    floodFinsets (pathGraph (2 * n)) ≃
      floodFinsets (pathGraph n) × floodFinsets (cycleGraph n) where
  toFun C :=
    if hmid : (⟨n - 1, by omega⟩ : Fin (2 * n)) ∈ C.1 then
      (⟨splitHalfFst C.1, by
        obtain ⟨⟨h0, _⟩, hcon⟩ := (mem_floodFinsets_pathGraph_iff_nat (by omega) C.1).mp C.2
        refine (mem_floodFinsets_pathGraph_iff_nat (by omega) _).mpr ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
        · simpa using h0
        · simpa using hmid
        · simpa using hcon i (by omega)⟩,
       ⟨splitHalfSnd C.1, by
        obtain ⟨⟨_, h2n⟩, hcon⟩ := (mem_floodFinsets_pathGraph_iff_nat (by omega) C.1).mp C.2
        refine (mem_floodFinsets_cycleGraph_nat_iff hn _).mpr ⟨Or.inr ?_, fun i hi ↦ ?_⟩
        · rw [mem_splitHalfSnd]; convert h2n using 2; dsimp; omega
        · simp only [mem_splitHalfSnd]
          exact (hcon (n + i) (by omega)).imp id fun h ↦ by convert h using 2⟩)
    else
      (⟨splitHalfSnd C.1, by
        obtain ⟨⟨_, h2n⟩, hcon⟩ := (mem_floodFinsets_pathGraph_iff_nat (by omega) C.1).mp C.2
        have hn_mem : (⟨n, by omega⟩ : Fin (2 * n)) ∈ C.1 := by
          have := (hcon (n - 1) (by omega)).resolve_left hmid
          convert this using 2; omega
        refine (mem_floodFinsets_pathGraph_iff_nat (by omega) _).mpr ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
        · simpa using hn_mem
        · rw [mem_splitHalfSnd]; convert h2n using 2; dsimp; omega
        · simp only [mem_splitHalfSnd]
          exact (hcon (n + i) (by omega)).imp id fun h ↦ by convert h using 2⟩,
       ⟨splitHalfFst C.1, by
        obtain ⟨⟨h0, _⟩, hcon⟩ := (mem_floodFinsets_pathGraph_iff_nat (by omega) C.1).mp C.2
        refine (mem_floodFinsets_cycleGraph_nat_iff hn _).mpr ⟨Or.inl ?_, fun i hi ↦ ?_⟩
        · simpa using h0
        · simpa using hcon i (by omega)⟩)
  invFun p :=
    if hB : (⟨n - 1, by omega⟩ : Fin n) ∈ p.2.1 then
      ⟨joinHalves p.1.1 p.2.1, by
        obtain ⟨⟨hA0, hAn1⟩, hAcon⟩ :=
          (mem_floodFinsets_pathGraph_iff_nat (by omega) p.1.1).mp p.1.2
        obtain ⟨_, hBcon⟩ := (mem_floodFinsets_cycleGraph_nat_iff hn p.2.1).mp p.2.2
        refine (mem_floodFinsets_pathGraph_iff_nat (by omega) _).mpr ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
        · exact (mem_joinHalves_lt (by omega)).mpr hA0
        · rw [mem_joinHalves_ge (i := 2 * n - 1) (by omega) (by omega)]
          convert hB using 2; omega
        · by_cases hi1 : i + 1 < n
          · exact (hAcon i hi1).imp (mem_joinHalves_lt (by omega)).mpr (mem_joinHalves_lt hi1).mpr
          · by_cases hi2 : i + 1 = n
            · left; rw [mem_joinHalves_lt (by omega)]
              convert hAn1 using 2; omega
            · refine (hBcon (i - n) (by omega)).imp ?_ ?_
              · intro h
                rw [mem_joinHalves_ge (i := i) (by omega) (by omega)]; exact h
              · intro h
                rw [mem_joinHalves_ge (i := i + 1) (by omega) hi]
                convert h using 2; omega⟩
    else
      ⟨joinHalves p.2.1 p.1.1, by
        obtain ⟨⟨hA0, hAn1⟩, hAcon⟩ :=
          (mem_floodFinsets_pathGraph_iff_nat (by omega) p.1.1).mp p.1.2
        obtain ⟨hBwrap, hBcon⟩ := (mem_floodFinsets_cycleGraph_nat_iff hn p.2.1).mp p.2.2
        have hB0 : (⟨0, by omega⟩ : Fin n) ∈ p.2.1 := hBwrap.resolve_right hB
        refine (mem_floodFinsets_pathGraph_iff_nat (by omega) _).mpr ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
        · exact (mem_joinHalves_lt (by omega)).mpr hB0
        · rw [mem_joinHalves_ge (i := 2 * n - 1) (by omega) (by omega)]
          convert hAn1 using 2; omega
        · by_cases hi1 : i + 1 < n
          · exact (hBcon i hi1).imp (mem_joinHalves_lt (by omega)).mpr (mem_joinHalves_lt hi1).mpr
          · by_cases hi2 : i + 1 = n
            · right; rw [mem_joinHalves_ge (i := i + 1) (by omega) hi]
              convert hA0 using 2; omega
            · refine (hAcon (i - n) (by omega)).imp ?_ ?_
              · intro h
                rw [mem_joinHalves_ge (i := i) (by omega) (by omega)]; exact h
              · intro h
                rw [mem_joinHalves_ge (i := i + 1) (by omega) hi]
                convert h using 2; omega⟩
  left_inv C := by
    obtain ⟨⟨_, h2n⟩, _⟩ := (mem_floodFinsets_pathGraph_iff_nat (by omega) C.1).mp C.2
    dsimp only; split_ifs with h1 h2 h3
    · exact Subtype.ext (joinHalves_splitHalf C.1)
    · exfalso; apply h2; rw [mem_splitHalfSnd]; convert h2n using 2; dsimp; omega
    · exfalso; apply h1; simpa [mem_splitHalfFst] using h3
    · exact Subtype.ext (joinHalves_splitHalf C.1)
  right_inv p := by
    obtain ⟨⟨_, hAn1⟩, _⟩ := (mem_floodFinsets_pathGraph_iff_nat (by omega) p.1.1).mp p.1.2
    dsimp only; split_ifs with h1 h2 h3
    · exact Prod.ext (Subtype.ext (splitHalfFst_joinHalves _ _))
        (Subtype.ext (splitHalfSnd_joinHalves _ _))
    · exfalso; exact h2 ((mem_joinHalves_lt (by omega)).mpr hAn1)
    · exfalso; exact h1 (by simpa [mem_joinHalves_lt (by omega : n - 1 < n)] using h3)
    · exact Prod.ext (Subtype.ext (splitHalfSnd_joinHalves _ _))
        (Subtype.ext (splitHalfFst_joinHalves _ _))

/-- Size-preserving bijection $\mathcal{F}(P_{2n}) \simeq \mathcal{F}(P_n \oplus O_n)$
for `3 ≤ n`. -/
noncomputable def floodFinsets_pathGraph_two_mul_equiv {n : ℕ} (hn : 3 ≤ n) :
    floodFinsets (pathGraph (2 * n)) ≃ floodFinsets (pathGraph n ⊕g cycleGraph n) :=
  (floodFinsets_pathGraph_two_mul_equiv_prod hn).trans
    (floodFinsetsSumEquiv (pathGraph n) (cycleGraph n)).symm

lemma card_floodFinsets_pathGraph_two_mul_equiv {n : ℕ} (hn : 3 ≤ n)
    (C : floodFinsets (pathGraph (2 * n))) :
    (floodFinsets_pathGraph_two_mul_equiv hn C : Finset (Fin n ⊕ Fin n)).card =
      (C : Finset (Fin (2 * n))).card := by
  dsimp only [floodFinsets_pathGraph_two_mul_equiv, Equiv.trans_apply]
  have hsum : ((floodFinsetsSumEquiv (pathGraph n) (cycleGraph n)).symm
      (floodFinsets_pathGraph_two_mul_equiv_prod hn C) : Finset (Fin n ⊕ Fin n)).card =
      (floodFinsets_pathGraph_two_mul_equiv_prod hn C).1.1.card +
        (floodFinsets_pathGraph_two_mul_equiv_prod hn C).2.1.card := by
    rw [show ((floodFinsetsSumEquiv (pathGraph n) (cycleGraph n)).symm
        (floodFinsets_pathGraph_two_mul_equiv_prod hn C) : Finset (Fin n ⊕ Fin n)) =
        (floodFinsets_pathGraph_two_mul_equiv_prod hn C).1.1.disjSum
          (floodFinsets_pathGraph_two_mul_equiv_prod hn C).2.1 from rfl]
    exact Finset.card_disjSum _ _
  rw [hsum]
  dsimp only [floodFinsets_pathGraph_two_mul_equiv_prod, Equiv.coe_fn_mk]
  split_ifs
  · exact card_splitHalfFst_add_snd C.1
  · rw [add_comm]; exact card_splitHalfFst_add_snd C.1

/-- Theorem `\label{An Alternate Proof that $F_{2n}(x) = F_n(x)L_n(x)$}`: for `3 ≤ n`,
$F_{P_{2n}}(x) = F_{P_n}(x) \cdot F_{O_n}(x)$. -/
theorem floodPolynomial_pathGraph_two_mul {n : ℕ} (hn : 3 ≤ n) :
    floodPolynomial (pathGraph (2 * n)) =
      floodPolynomial (pathGraph n) * floodPolynomial (cycleGraph n) := by
  rw [← floodPolynomial_sum]
  exact floodPolynomial_eq_of_sizePreservingEquiv (floodFinsets_pathGraph_two_mul_equiv hn)
    (card_floodFinsets_pathGraph_two_mul_equiv hn)

/-- Algebraic duplication identity $f_{2n}(x) = f_n(x) \cdot L_n(x)$ via
`LinearRecurrence.lucasU_two_mul`. -/
theorem floodFibPoly_two_mul (n : ℕ) :
    floodFibPoly (2 * n) = floodFibPoly n * floodLucasPoly n := by
  rw [floodFibPoly_def, floodFibPoly_def, floodLucasPoly_def,
    LinearRecurrence.lucasU_two_mul, mul_assoc]

/-- For `3 ≤ n`, the number of flooding cascade finsets of `pathGraph (2 * n)` factors as
`|\mathcal{F}(P_n)| \cdot |\mathcal{F}(O_n)|`. -/
theorem card_floodFinsets_pathGraph_two_mul {n : ℕ} (hn : 3 ≤ n) :
    (floodFinsets (pathGraph (2 * n))).card =
      (floodFinsets (pathGraph n)).card * (floodFinsets (cycleGraph n)).card := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (floodPolynomial_pathGraph_two_mul hn)
  simp only [Polynomial.eval_mul, eval_one_floodPolynomial] at h
  exact Int.ofNat.inj (by simpa [Nat.cast_mul] using h)

/-- Corollary (Section 5.1): for `3 ≤ n`, evaluating $F_{P_{2n}}(x) = F_{P_n}(x) \cdot F_{O_n}(x)$
at `1` recovers the Fibonacci–Lucas identity $f_{2n} = f_n \cdot L_n$. -/
theorem fib_two_mul_eq_fib_mul_lucas_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nat.fib (2 * n) = Nat.fib n * Nat.lucas n := by
  rw [← card_floodFinsets_pathGraph (by omega : 1 ≤ 2 * n),
    ← card_floodFinsets_pathGraph (by omega : 1 ≤ n),
    ← card_floodFinsets_cycleGraph hn]
  exact card_floodFinsets_pathGraph_two_mul hn

end EvenPathGraphs

end Papers.arxiv_2504_04233
