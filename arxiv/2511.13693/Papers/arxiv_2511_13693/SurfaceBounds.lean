module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Sean Kim, Ladislav Stacho,
   "A Note on Large Degenerate Induced Subgraphs in Sparse Graphs", arXiv:2511.13693,
   https://arxiv.org/abs/2511.13693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.SurfaceDegeneracy

/-!
# Bounded-Genus Induced Degenerate Subgraphs (Clow--Kim--Stacho)

Lean 4 formalization of the bounded-genus results from Alexander Clow, Sean Kim, and Ladislav
Stacho, *A Note on Large Degenerate Induced Subgraphs in Sparse Graphs*
(`main.tex`, Sections 1, 3, and 4), built over
`PaperLib.Combinatorics.RibbonGraph.RotationMap.SurfaceDegeneracy`.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2511_13693`:

* **Triangle-free Euler edge bound & small-order errata**:
  `Papers.arxiv_2511_13693.lemma_euler_tri_free`,
  `Papers.arxiv_2511_13693.lemma_euler_tri_free_edgeFinset`,
  `Papers.arxiv_2511_13693.erratum_euler_tri_free_k0`,
  `Papers.arxiv_2511_13693.erratum_euler_tri_free_k1`,
  `Papers.arxiv_2511_13693.erratum_euler_tri_free_k2`.
* **Large minimum-degree bound & $\alpha_6$ asymptotic corollary**:
  `Papers.arxiv_2511_13693.lemma_large_min_degree_cleared`,
  `Papers.arxiv_2511_13693.lemma_large_min_degree`,
  `Papers.arxiv_2511_13693.alpha_six_bounded_genus_linear`,
  `Papers.arxiv_2511_13693.alpha_six_bounded_genus_linear_pos`,
  `Papers.arxiv_2511_13693.alpha_six_bounded_genus_asymptotic`.
* **Bounded-genus surface theorem & errata**:
  `Papers.arxiv_2511_13693.bipartite_crossing_surface_bound`,
  `Papers.arxiv_2511_13693.thm_surfaces_d1`,
  `Papers.arxiv_2511_13693.thm_surfaces_d1_strong`,
  `Papers.arxiv_2511_13693.thm_surfaces_d2`,
  `Papers.arxiv_2511_13693.thm_surfaces_d3`,
  `Papers.arxiv_2511_13693.thm_surfaces_d4`,
  `Papers.arxiv_2511_13693.thm_surfaces_d5`,
  `Papers.arxiv_2511_13693.thm_surfaces`,
  `Papers.arxiv_2511_13693.erratum_surfaces_d4_k12`,
  `Papers.arxiv_2511_13693.erratum_surfaces_d5_k12`,
  `Papers.arxiv_2511_13693.erratum_surfaces_small_order_guards`.
* **Half-forest genus conjecture, triangle-free planar theorem, and genus lower bounds**:
  `Papers.arxiv_2511_13693.conj_half_forest_iff`,
  `Papers.arxiv_2511_13693.triangle_free_planar_half_forest`,
  `Papers.arxiv_2511_13693.half_forest_constant_lower_bounds`,
  `Papers.arxiv_2511_13693.half_forest_conjecture_witness_bounds`,
  `Papers.arxiv_2511_13693.not_inducedForestGenusHalf_one_zero`.
* **Joint intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2511_13693.witness_surfaces_k44`,
  `Papers.arxiv_2511_13693.witness_surfaces_k12`,
  `Papers.arxiv_2511_13693.witness_planar_k4`.

## Source correspondence

Corresponds to the bounded-genus portions of `main.tex`:

* Section 1 (Theorem 1.2, `main.tex:180–189`):
  `Papers.arxiv_2511_13693.thm_surfaces_d1`,
  `Papers.arxiv_2511_13693.thm_surfaces_d1_strong`,
  `Papers.arxiv_2511_13693.thm_surfaces_d2`,
  `Papers.arxiv_2511_13693.thm_surfaces_d3`,
  `Papers.arxiv_2511_13693.thm_surfaces_d4`,
  `Papers.arxiv_2511_13693.thm_surfaces_d5`,
  `Papers.arxiv_2511_13693.thm_surfaces`,
  `Papers.arxiv_2511_13693.erratum_surfaces_d4_k12`,
  `Papers.arxiv_2511_13693.erratum_surfaces_d5_k12`,
  `Papers.arxiv_2511_13693.erratum_surfaces_small_order_guards`.
* Section 3 (`main.tex:292–390`):
  * Lemma 3.1 (`main.tex:301–303`):
    `Papers.arxiv_2511_13693.lemma_euler_tri_free`,
    `Papers.arxiv_2511_13693.lemma_euler_tri_free_edgeFinset`,
    `Papers.arxiv_2511_13693.erratum_euler_tri_free_k0`,
    `Papers.arxiv_2511_13693.erratum_euler_tri_free_k1`,
    `Papers.arxiv_2511_13693.erratum_euler_tri_free_k2`.
  * $\alpha_6(G) = (1 - o(1))n$ remark (`main.tex:321–324`):
    `Papers.arxiv_2511_13693.alpha_six_bounded_genus_linear`,
    `Papers.arxiv_2511_13693.alpha_six_bounded_genus_linear_pos`,
    `Papers.arxiv_2511_13693.alpha_six_bounded_genus_asymptotic`.
  * Lemma 3.2 (`main.tex:326–329`):
    `Papers.arxiv_2511_13693.lemma_large_min_degree_cleared`,
    `Papers.arxiv_2511_13693.lemma_large_min_degree`.
  * Proof of Theorem 1.2 (`main.tex:340–390`):
    `Papers.arxiv_2511_13693.bipartite_crossing_surface_bound`,
    `Papers.arxiv_2511_13693.thm_surfaces_d1`,
    `Papers.arxiv_2511_13693.thm_surfaces_d2`,
    `Papers.arxiv_2511_13693.thm_surfaces_d3`,
    `Papers.arxiv_2511_13693.thm_surfaces_d4`,
    `Papers.arxiv_2511_13693.thm_surfaces_d5`,
    `Papers.arxiv_2511_13693.thm_surfaces`.
* Section 4 (`main.tex:438–444`):
  * Conjecture 4.4 (`main.tex:438–441`): `Papers.arxiv_2511_13693.conj_half_forest_iff`,
    `Papers.arxiv_2511_13693.half_forest_constant_lower_bounds`,
    `Papers.arxiv_2511_13693.half_forest_conjecture_witness_bounds`, and
    `Papers.arxiv_2511_13693.not_inducedForestGenusHalf_one_zero`.
  * Triangle-free planar remark (`main.tex:443–444`):
    `Papers.arxiv_2511_13693.triangle_free_planar_half_forest`.

## Formalization Notes

1. **Small-order guard in Lemma 3.1 (`main.tex:302`)**: the inequality
   `|E(G)| ≤ 2|V| + 4g - 4` fails when `g = 0` and `|V| ≤ 2` on `K_0`, `K_1`, and `K_2`
   (`erratum_euler_tri_free_k0`, `erratum_euler_tri_free_k1`, `erratum_euler_tri_free_k2`).
   Adding the sharp guard `(3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g` repairs the statement
   (`lemma_euler_tri_free`, `lemma_euler_tri_free_edgeFinset`).
2. **Genus coefficients for `d = 4` and `d = 5` in Theorem 1.2 (`main.tex:186–187`)**:
   the printed bounds `(3n - 2g + 4) / 5 ≤ α_4(G)` and `(2n - g + 2) / 3 ≤ α_5(G)` are refuted by
   `K_{12}` (`graphGenus = 6`, `α_4 = 5 < 28/5`, `α_5 = 6 < 20/3`; see
   `erratum_surfaces_d4_k12` and `erratum_surfaces_d5_k12`). The bipartite-crossing proof gives the
   sharp coefficients `-4g` and `-2g` (`thm_surfaces_d4`, `thm_surfaces_d5`).
3. **Small-order guards in Theorem 1.2 (`main.tex:183–187`)**: the unguarded inequalities
   fail at `(K_0, g = 0)` for `d = 1`, at `(K_0, g = 0)`, `(K_0, g = 1)`, `(K_1, g = 0)` for
   `d = 2`, and at `(K_0, g = 0)`, `(K_1, g = 0)` for `d = 3, 4, 5`
   (`erratum_surfaces_small_order_guards`). Adding the sharp guards `(1 : ℤ) ≤ |V| ∨ 1 ≤ g`,
   `(2 : ℤ) ≤ |V| + g`, and `(2 : ℤ) ≤ |V| ∨ 1 ≤ g` repairs all five bullets (`thm_surfaces`).
4. **Orientable vs. Euler genus wording (`main.tex:306, 331`)**: the proofs write "Euler genus"
   while applying orientable Euler formulas `2 - 2g ≤ n - |E|/2` and `n - |E|/3 > -2g`; all
   bounds hold verbatim for orientable combinatorial genus `G.graphGenus`.
-/

public section

namespace Papers.arxiv_2511_13693

open SimpleGraph

/-! ### 1. Triangle-Free Euler Edge Bound and Small-Order Errata -/

section EulerTriFree

private lemma natCard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Nat.card G.edgeSet = G.edgeFinset.card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rfl

private lemma graphGenus_top_subsingleton {V : Type*} [Finite V] [Subsingleton V] :
    (⊤ : SimpleGraph V).graphGenus = 0 := by
  have htop : (⊤ : SimpleGraph V) = ⊥ := by
    ext u v
    simp [Subsingleton.elim u v]
  rw [htop]
  exact graphGenus_bot

/-- Erratum disproof (`K_0` at `g = 0`): the empty graph on `Fin 0` is triangle-free with genus
at most `0`, yet violates `|E(G)| ≤ 2|V| + 4g - 4` (`0 ≤ -4` is false). -/
theorem erratum_euler_tri_free_k0 :
    (⊤ : SimpleGraph (Fin 0)).CliqueFree 3 ∧
      ((⊤ : SimpleGraph (Fin 0)).graphGenus : ℤ) ≤ 0 ∧
      ¬ ((Nat.card (⊤ : SimpleGraph (Fin 0)).edgeSet : ℤ) ≤
        2 * (Fintype.card (Fin 0) : ℤ) + 4 * (0 : ℤ) - 4) := by
  refine ⟨cliqueFree_of_card_lt (by decide), ?_, ?_⟩
  · rw [graphGenus_top_subsingleton]; simp
  · rw [natCard_edgeSet_eq_card_edgeFinset]
    have hE : (⊤ : SimpleGraph (Fin 0)).edgeFinset.card = 0 := by decide
    rw [hE]
    norm_num

/-- Erratum disproof (`K_1` at `g = 0`): the singleton graph on `Fin 1` is triangle-free with
genus at most `0`, yet violates `|E(G)| ≤ 2|V| + 4g - 4` (`0 ≤ -2` is false). -/
theorem erratum_euler_tri_free_k1 :
    (⊤ : SimpleGraph (Fin 1)).CliqueFree 3 ∧
      ((⊤ : SimpleGraph (Fin 1)).graphGenus : ℤ) ≤ 0 ∧
      ¬ ((Nat.card (⊤ : SimpleGraph (Fin 1)).edgeSet : ℤ) ≤
        2 * (Fintype.card (Fin 1) : ℤ) + 4 * (0 : ℤ) - 4) := by
  refine ⟨cliqueFree_of_card_lt (by decide), ?_, ?_⟩
  · rw [graphGenus_top_subsingleton]; simp
  · rw [natCard_edgeSet_eq_card_edgeFinset]
    have hE : (⊤ : SimpleGraph (Fin 1)).edgeFinset.card = 0 := by decide
    rw [hE]
    norm_num

/-- Erratum disproof (`K_2` at `g = 0`): the complete graph on `Fin 2` is triangle-free with
genus at most `0`, yet violates `|E(G)| ≤ 2|V| + 4g - 4` (`1 ≤ 0` is false). -/
theorem erratum_euler_tri_free_k2 :
    (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 ∧
      ((⊤ : SimpleGraph (Fin 2)).graphGenus : ℤ) ≤ 0 ∧
      ¬ ((Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet : ℤ) ≤
        2 * (Fintype.card (Fin 2) : ℤ) + 4 * (0 : ℤ) - 4) := by
  obtain ⟨hcf, hgen0, hnot⟩ := not_int_euler_bound_top_fin_two
  refine ⟨hcf, ?_, ?_⟩
  · rw [hgen0]; simp
  · rw [natCard_edgeSet_eq_card_edgeFinset]
    simpa only [hgen0, Nat.cast_zero] using hnot

/-- **Repaired triangle-free Euler edge bound (`Nat.card` form)**: for every finite triangle-free
simple graph `G` with `(G.graphGenus : ℤ) ≤ g` and `(3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, one has
`|E(G)| ≤ 2|V| + 4g - 4` in `ℤ`. -/
theorem lemma_euler_tri_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) {g : ℤ} (hg : (G.graphGenus : ℤ) ≤ g)
    (hVg : (3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    (Nat.card G.edgeSet : ℤ) ≤ 2 * (Fintype.card V : ℤ) + 4 * g - 4 := by
  classical
  have hg0 : 0 ≤ g := (Int.natCast_nonneg G.graphGenus).trans hg
  have hgNat : G.graphGenus ≤ g.toNat := by omega
  have hVgNat : (3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g.toNat := by
    rcases hVg with hV | hg1
    · exact Or.inl hV
    · exact Or.inr (by omega)
  have h := card_edgeFinset_le_int_of_graphGenus_of_cliqueFree G hcf hVgNat hgNat
  rw [natCard_edgeSet_eq_card_edgeFinset]
  have hcast : (g.toNat : ℤ) = g := Int.toNat_of_nonneg hg0
  rwa [hcast] at h

/-- **Repaired triangle-free Euler edge bound (`edgeFinset` form)**: for every finite triangle-free
simple graph `G` with `(G.graphGenus : ℤ) ≤ g` and `(3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, one has
`G.edgeFinset.card ≤ 2|V| + 4g - 4` in `ℤ`. -/
theorem lemma_euler_tri_free_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {g : ℤ} (hg : (G.graphGenus : ℤ) ≤ g)
    (hVg : (3 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    (G.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) + 4 * g - 4 := by
  rw [← natCard_edgeSet_eq_card_edgeFinset]
  exact lemma_euler_tri_free G hcf hg hVg

end EulerTriFree

/-! ### 2. Minimum-Degree Order Bound and Asymptotic $\alpha_6$ Corollary -/

section LargeMinDegreeAndAlphaSix

/-- **Large minimum-degree order bound (cleared integer form)**: for any integer `k ≥ 1`, every
finite simple graph `G` with `(G.graphGenus : ℤ) ≤ g` and `k + 6 ≤ G.minDegree` satisfies
`k * |V| + 12 ≤ 12 * g` and `0 < g`. -/
theorem lemma_large_min_degree_cleared {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k g : ℤ} (hk : 1 ≤ k) (hg : (G.graphGenus : ℤ) ≤ g)
    (hmin : k + 6 ≤ (G.minDegree : ℤ)) :
    k * (Fintype.card V : ℤ) + 12 ≤ 12 * g ∧ 0 < g := by
  have hk0 : 0 ≤ k := by omega
  have hkNat : 1 ≤ k.toNat := by omega
  have hminNat : k.toNat + 6 ≤ G.minDegree := by omega
  have hmul := mul_card_add_twelve_le_twelve_mul_graphGenus G hkNat hminNat
  have hmulZ : (k.toNat : ℤ) * (Fintype.card V : ℤ) + 12 ≤ 12 * (G.graphGenus : ℤ) := by
    exact_mod_cast hmul
  rw [Int.toNat_of_nonneg hk0] at hmulZ
  have hbound : k * (Fintype.card V : ℤ) + 12 ≤ 12 * g := by linarith
  have hkV : 0 ≤ k * (Fintype.card V : ℤ) := mul_nonneg hk0 (Int.natCast_nonneg _)
  exact ⟨hbound, by linarith⟩

/-- **Large minimum-degree order bound**: for any integer `k ≥ 1`, every finite simple graph `G`
with `(G.graphGenus : ℤ) ≤ g` and `k + 6 ≤ G.minDegree` has fewer than `12 * g / k` vertices. -/
theorem lemma_large_min_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k g : ℤ} (hk : 1 ≤ k) (hg : (G.graphGenus : ℤ) ≤ g)
    (hmin : k + 6 ≤ (G.minDegree : ℤ)) :
    (Fintype.card V : ℝ) < 12 * (g : ℝ) / (k : ℝ) := by
  have hcl := (lemma_large_min_degree_cleared G hk hg hmin).1
  have hreal : (k : ℝ) * (Fintype.card V : ℝ) + 12 ≤ 12 * (g : ℝ) := by exact_mod_cast hcl
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [lt_div_iff₀ hkpos]
  linarith

/-- **Linear $\alpha_6$ bound for all bounded-genus graphs (`g ≥ 0`)**: every finite simple graph
`G` with `(G.graphGenus : ℤ) ≤ g` satisfies `|V| - 12g ≤ α_6(G)`. -/
theorem alpha_six_bounded_genus_linear {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) :
    (Fintype.card V : ℤ) - 12 * g ≤ (G.inducedDegenerateNum 6 : ℤ) := by
  have hg0 : 0 ≤ g := (Int.natCast_nonneg G.graphGenus).trans hg
  rcases eq_or_lt_of_le hg0 with hzero | hpos
  · have hgEq : g = 0 := hzero.symm
    subst hgEq
    have hgen0 : G.graphGenus = 0 := by omega
    have hdeg6 : G.IsSubgraphDegenerate 6 :=
      (isSubgraphDegenerate_five_of_graphGenus_eq_zero G hgen0).mono (by omega)
    rw [hdeg6.inducedDegenerateNum_eq_card]
    omega
  · have hgNat1 : 1 ≤ g.toNat := by omega
    have hgNat : G.graphGenus ≤ g.toNat := by omega
    have h := card_sub_twelve_mul_graphGenus_le_inducedDegenerateNum_six G hgNat1 hgNat
    rw [Int.toNat_of_nonneg hg0] at h
    omega

/-- **Strengthened linear $\alpha_6$ bound for positive genus bound (`g ≥ 1`)**: every finite
simple graph `G` with `(G.graphGenus : ℤ) ≤ g` and `1 ≤ g` satisfies `|V| - 12g + 1 ≤ α_6(G)`. -/
theorem alpha_six_bounded_genus_linear_pos {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg1 : 1 ≤ g) (hg : (G.graphGenus : ℤ) ≤ g) :
    (Fintype.card V : ℤ) - 12 * g + 1 ≤ (G.inducedDegenerateNum 6 : ℤ) := by
  have hg0 : 0 ≤ g := by omega
  have hgNat1 : 1 ≤ g.toNat := by omega
  have hgNat : G.graphGenus ≤ g.toNat := by omega
  have h := card_sub_twelve_mul_graphGenus_le_inducedDegenerateNum_six G hgNat1 hgNat
  rwa [Int.toNat_of_nonneg hg0] at h

/-- **Asymptotic $\alpha_6(G) = (1 - o(1))n$ corollary**: for every fixed genus bound `g ≥ 0`
and every `ε > 0`, every sufficiently large finite nonempty graph `G` of genus at most `g`
satisfies `α_6(G) / |V| ≥ 1 - ε`. -/
theorem alpha_six_bounded_genus_asymptotic.{u} {g : ℤ} (hg0 : 0 ≤ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (G.graphGenus : ℤ) ≤ g → N ≤ Fintype.card V →
      1 - ε ≤ (G.inducedDegenerateNum 6 : ℝ) / (Fintype.card V : ℝ) := by
  have hgR : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
  refine ⟨Nat.ceil (12 * (g : ℝ) / ε) + 1, fun V _ _ G hg hN ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlin : (Fintype.card V : ℝ) - 12 * (g : ℝ) ≤ (G.inducedDegenerateNum 6 : ℝ) := by
    exact_mod_cast alpha_six_bounded_genus_linear G hg
  have hceil : 12 * (g : ℝ) / ε ≤ (Fintype.card V : ℝ) := by
    have h1 : 12 * (g : ℝ) / ε ≤ (Nat.ceil (12 * (g : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (12 * (g : ℝ) / ε) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (12 * (g : ℝ) / ε) ≤ Fintype.card V)
    exact h1.trans h2
  have hdiv_le : 12 * (g : ℝ) / (Fintype.card V : ℝ) ≤ ε := by
    rw [div_le_iff₀ hcard_pos]
    have hmul : 12 * (g : ℝ) ≤ (Fintype.card V : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    linarith
  have hdiv_lin : 1 - 12 * (g : ℝ) / (Fintype.card V : ℝ) ≤
      (G.inducedDegenerateNum 6 : ℝ) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hcard_pos]
    have hcalc : (1 - 12 * (g : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) - 12 * (g : ℝ) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hcard_pos.ne']
    linarith [hcalc, hlin, hgR]
  linarith

end LargeMinDegreeAndAlphaSix

/-! ### 3. Bounded-Genus Surface Theorem, Bipartite-Crossing Proof, and Errata -/

section SurfacesTheorem

/-- **General bipartite-crossing surface bound**: for any integer `d ≥ 1` and any finite simple
graph `G` with `(G.graphGenus : ℤ) ≤ g` and `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`,
`(d - 1) * |V| - 4g + 4 ≤ (d + 1) * α_d(G)`. -/
theorem bipartite_crossing_surface_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) {g : ℤ} (hg : (G.graphGenus : ℤ) ≤ g)
    (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    ((d : ℤ) - 1) * (Fintype.card V : ℤ) - 4 * g + 4 ≤
      ((d : ℤ) + 1) * (G.inducedDegenerateNum d : ℤ) := by
  have hg0 : 0 ≤ g := (Int.natCast_nonneg G.graphGenus).trans hg
  have hgNat : G.graphGenus ≤ g.toNat := by omega
  have hVgNat : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g.toNat := by
    rcases hVg with hV | hg1
    · exact Or.inl hV
    · exact Or.inr (by omega)
  have h := sub_one_mul_card_le_add_one_mul_inducedDegenerateNum_of_graphGenus G hd hVgNat hgNat
  rwa [Int.toNat_of_nonneg hg0] at h

/-- **Surface induced-forest bound (`d = 1`)**: if `(G.graphGenus : ℤ) ≤ g` and
`(1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, then `(2|V| - 24g + 2) / 7 ≤ α_1(G)`. -/
theorem thm_surfaces_d1 {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) (hVg : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    (2 * (Fintype.card V : ℝ) - 24 * (g : ℝ) + 2) / 7 ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  have hg0 : 0 ≤ g := (Int.natCast_nonneg G.graphGenus).trans hg
  have hgNat : G.graphGenus ≤ g.toNat := by omega
  have hVgNat : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g.toNat := by
    rcases hVg with hV | hg1
    · exact Or.inl hV
    · exact Or.inr (by omega)
  have h := two_mul_card_sub_twentyfour_genus_add_two_div_seven_le G hVgNat hgNat
  rwa [show ((g.toNat : ℕ) : ℝ) = (g : ℝ) by exact_mod_cast Int.toNat_of_nonneg hg0] at h

/-- **Strengthened surface induced-forest bound (`d = 1`)**: if `(G.graphGenus : ℤ) ≤ g` and
`(1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, then `(2|V| - 4g + 4) / 7 ≤ α_1(G)`. -/
theorem thm_surfaces_d1_strong {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) (hVg : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    (2 * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4) / 7 ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  have hg0 : 0 ≤ g := (Int.natCast_nonneg G.graphGenus).trans hg
  have hgNat : G.graphGenus ≤ g.toNat := by omega
  have hVgNat : (1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g.toNat := by
    rcases hVg with hV | hg1
    · exact Or.inl hV
    · exact Or.inr (by omega)
  have h := two_mul_card_sub_four_genus_add_four_div_seven_le G hVgNat hgNat
  rwa [show ((g.toNat : ℕ) : ℝ) = (g : ℝ) by exact_mod_cast Int.toNat_of_nonneg hg0] at h

/-- **Surface `2`-degenerate induced subgraph bound (`d = 2`)**: if `(G.graphGenus : ℤ) ≤ g` and
`(2 : ℤ) ≤ Fintype.card V + g`, then `(|V| - 2g + 4) / 3 ≤ α_2(G)`. -/
theorem thm_surfaces_d2 {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) (hVg : (2 : ℤ) ≤ Fintype.card V + g) :
    ((Fintype.card V : ℝ) - 2 * (g : ℝ) + 4) / 3 ≤ (G.inducedDegenerateNum 2 : ℝ) := by
  have hg0 : 0 ≤ g := (Int.natCast_nonneg G.graphGenus).trans hg
  have hgNat : G.graphGenus ≤ g.toNat := by omega
  have hVgNat : (2 : ℤ) ≤ Fintype.card V + g.toNat := by omega
  have h := card_sub_two_mul_genus_add_four_div_three_le G hVgNat hgNat
  rwa [show ((g.toNat : ℕ) : ℝ) = (g : ℝ) by exact_mod_cast Int.toNat_of_nonneg hg0] at h

/-- **Surface `3`-degenerate induced subgraph bound (`d = 3`)**: if `(G.graphGenus : ℤ) ≤ g` and
`(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, then `|V| / 2 - g + 1 ≤ α_3(G)`. -/
theorem thm_surfaces_d3 {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    (Fintype.card V : ℝ) / 2 - (g : ℝ) + 1 ≤ (G.inducedDegenerateNum 3 : ℝ) := by
  have hZ := bipartite_crossing_surface_bound G (d := 3) (by omega) hg hVg
  have hR : (2 : ℝ) * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4 ≤
      4 * (G.inducedDegenerateNum 3 : ℝ) := by exact_mod_cast hZ
  linarith

/-- **Repaired surface `4`-degenerate induced subgraph bound (`d = 4`)**: if
`(G.graphGenus : ℤ) ≤ g` and `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, then
`(3|V| - 4g + 4) / 5 ≤ α_4(G)`. -/
theorem thm_surfaces_d4 {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    (3 * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4) / 5 ≤ (G.inducedDegenerateNum 4 : ℝ) := by
  have hZ := bipartite_crossing_surface_bound G (d := 4) (by omega) hg hVg
  have hR : (3 : ℝ) * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4 ≤
      5 * (G.inducedDegenerateNum 4 : ℝ) := by exact_mod_cast hZ
  linarith

/-- **Repaired surface `5`-degenerate induced subgraph bound (`d = 5`)**: if
`(G.graphGenus : ℤ) ≤ g` and `(2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g`, then
`(2|V| - 2g + 2) / 3 ≤ α_5(G)`. -/
theorem thm_surfaces_d5 {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) (hVg : (2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) :
    (2 * (Fintype.card V : ℝ) - 2 * (g : ℝ) + 2) / 3 ≤ (G.inducedDegenerateNum 5 : ℝ) := by
  have hZ := bipartite_crossing_surface_bound G (d := 5) (by omega) hg hVg
  have hR : (4 : ℝ) * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4 ≤
      6 * (G.inducedDegenerateNum 5 : ℝ) := by exact_mod_cast hZ
  linarith

/-- **Repaired bounded-genus induced degeneracy bounds (`1 ≤ d ≤ 5`)**: for every finite simple
graph `G` and integer `g` with `(G.graphGenus : ℤ) ≤ g`, all five guarded bounds on `α_d(G)`
hold simultaneously. -/
theorem thm_surfaces {V : Type*} [Fintype V] (G : SimpleGraph V) {g : ℤ}
    (hg : (G.graphGenus : ℤ) ≤ g) :
    (((1 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) →
      (2 * (Fintype.card V : ℝ) - 24 * (g : ℝ) + 2) / 7 ≤ (G.inducedDegenerateNum 1 : ℝ)) ∧
    (((2 : ℤ) ≤ Fintype.card V + g) →
      ((Fintype.card V : ℝ) - 2 * (g : ℝ) + 4) / 3 ≤ (G.inducedDegenerateNum 2 : ℝ)) ∧
    (((2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) →
      (Fintype.card V : ℝ) / 2 - (g : ℝ) + 1 ≤ (G.inducedDegenerateNum 3 : ℝ)) ∧
    (((2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) →
      (3 * (Fintype.card V : ℝ) - 4 * (g : ℝ) + 4) / 5 ≤ (G.inducedDegenerateNum 4 : ℝ)) ∧
    (((2 : ℤ) ≤ Fintype.card V ∨ 1 ≤ g) →
      (2 * (Fintype.card V : ℝ) - 2 * (g : ℝ) + 2) / 3 ≤ (G.inducedDegenerateNum 5 : ℝ)) :=
  ⟨thm_surfaces_d1 G hg, thm_surfaces_d2 G hg, thm_surfaces_d3 G hg, thm_surfaces_d4 G hg,
    thm_surfaces_d5 G hg⟩

/-- Erratum disproof (`K_{12}`, `d = 4`): `(⊤ : SimpleGraph (Fin 12))` has `graphGenus = 6` and
`α_4 = 5`, refuting `(3n - 2g + 4) / 5 ≤ α_4` (`28 / 5 > 5`). -/
theorem erratum_surfaces_d4_k12 :
    (⊤ : SimpleGraph (Fin 12)).graphGenus = 6 ∧
      (⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 4 = 5 ∧
      ¬ ((3 * (Fintype.card (Fin 12) : ℝ) - 2 * (6 : ℝ) + 4) / 5 ≤
        ((⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 4 : ℝ)) := by
  have h1 := not_printed_d4_bound_top_fin_twelve
  have ha : (⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 4 = 5 := by
    rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]
    decide
  refine ⟨h1.1, ha, fun hreal ↦ h1.2 ?_⟩
  have h5 : 3 * (Fintype.card (Fin 12) : ℝ) - 2 * (6 : ℝ) + 4 ≤
      5 * ((⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 4 : ℝ) := by linarith
  exact_mod_cast h5

/-- Erratum disproof (`K_{12}`, `d = 5`): `(⊤ : SimpleGraph (Fin 12))` has `graphGenus = 6` and
`α_5 = 6`, refuting `(2n - g + 2) / 3 ≤ α_5` (`20 / 3 > 6`). -/
theorem erratum_surfaces_d5_k12 :
    (⊤ : SimpleGraph (Fin 12)).graphGenus = 6 ∧
      (⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 5 = 6 ∧
      ¬ ((2 * (Fintype.card (Fin 12) : ℝ) - (6 : ℝ) + 2) / 3 ≤
        ((⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 5 : ℝ)) := by
  have h1 := not_printed_d5_bound_top_fin_twelve
  have ha : (⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 5 = 6 := by
    rw [inducedDegenerateNum_top_of_finite, Fintype.card_fin]
    decide
  refine ⟨h1.1, ha, fun hreal ↦ h1.2 ?_⟩
  have h3 : 2 * (Fintype.card (Fin 12) : ℝ) - (6 : ℝ) + 2 ≤
      3 * ((⊤ : SimpleGraph (Fin 12)).inducedDegenerateNum 5 : ℝ) := by linarith
  exact_mod_cast h3

/-- Erratum disproof for unguarded small-order graphs: `(K_0, g = 0)` violates `d = 1..5`,
`(K_0, g = 1)` violates `d = 2`, and `(K_1, g = 0)` violates `d = 2..5`. -/
theorem erratum_surfaces_small_order_guards :
    ((⊤ : SimpleGraph (Fin 0)).graphGenus ≤ 0 ∧
      ¬ ((2 * (Fintype.card (Fin 0) : ℝ) - 24 * (0 : ℝ) + 2) / 7 ≤
        ((⊤ : SimpleGraph (Fin 0)).inducedDegenerateNum 1 : ℝ)) ∧
      ¬ (((Fintype.card (Fin 0) : ℝ) - 2 * (0 : ℝ) + 4) / 3 ≤
        ((⊤ : SimpleGraph (Fin 0)).inducedDegenerateNum 2 : ℝ)) ∧
      ¬ ((Fintype.card (Fin 0) : ℝ) / 2 - (0 : ℝ) + 1 ≤
        ((⊤ : SimpleGraph (Fin 0)).inducedDegenerateNum 3 : ℝ)) ∧
      ¬ ((3 * (Fintype.card (Fin 0) : ℝ) - 4 * (0 : ℝ) + 4) / 5 ≤
        ((⊤ : SimpleGraph (Fin 0)).inducedDegenerateNum 4 : ℝ)) ∧
      ¬ ((2 * (Fintype.card (Fin 0) : ℝ) - 2 * (0 : ℝ) + 2) / 3 ≤
        ((⊤ : SimpleGraph (Fin 0)).inducedDegenerateNum 5 : ℝ))) ∧
    ((⊤ : SimpleGraph (Fin 0)).graphGenus ≤ 1 ∧
      ¬ (((Fintype.card (Fin 0) : ℝ) - 2 * (1 : ℝ) + 4) / 3 ≤
        ((⊤ : SimpleGraph (Fin 0)).inducedDegenerateNum 2 : ℝ))) ∧
    ((⊤ : SimpleGraph (Fin 1)).graphGenus ≤ 0 ∧
      ¬ (((Fintype.card (Fin 1) : ℝ) - 2 * (0 : ℝ) + 4) / 3 ≤
        ((⊤ : SimpleGraph (Fin 1)).inducedDegenerateNum 2 : ℝ)) ∧
      ¬ ((Fintype.card (Fin 1) : ℝ) / 2 - (0 : ℝ) + 1 ≤
        ((⊤ : SimpleGraph (Fin 1)).inducedDegenerateNum 3 : ℝ)) ∧
      ¬ ((3 * (Fintype.card (Fin 1) : ℝ) - 4 * (0 : ℝ) + 4) / 5 ≤
        ((⊤ : SimpleGraph (Fin 1)).inducedDegenerateNum 4 : ℝ)) ∧
      ¬ ((2 * (Fintype.card (Fin 1) : ℝ) - 2 * (0 : ℝ) + 2) / 3 ≤
        ((⊤ : SimpleGraph (Fin 1)).inducedDegenerateNum 5 : ℝ))) := by
  have hg0 : (⊤ : SimpleGraph (Fin 0)).graphGenus = 0 := graphGenus_top_subsingleton
  have hg1 : (⊤ : SimpleGraph (Fin 1)).graphGenus = 0 := graphGenus_top_subsingleton
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [inducedDegenerateNum_top_of_finite, Fintype.card_fin] <;> norm_num

end SurfacesTheorem

/-! ### 4. Half-Forest Genus Conjecture, Triangle-Free Planar Case, and Lower Bounds -/

section HalfForestConjecture

/-- Conjecture 4.4 (`main.tex:438`): for every `g : ℕ`, there
exists a constant `f(g) : ℝ` such that every finite graph `G` of genus `g` satisfies
`α₁(G) ≥ |V(G)| / 2 - f(g)`, formalized as
`SimpleGraph.InducedForestGenusHalfConjecture`. -/
theorem conj_half_forest_iff.{u} :
    InducedForestGenusHalfConjecture.{u} ↔
      ∀ g : ℕ, ∃ C : ℝ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.graphGenus = g →
          (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ) :=
  Iff.rfl

/-- **Triangle-free planar half-forest theorem**: every finite triangle-free planar simple graph
`G` (`G.CliqueFree 3`, `G.graphGenus = 0`) satisfies `|V| / 2 ≤ α_1(G)`. -/
theorem triangle_free_planar_half_forest {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) (hg : G.graphGenus = 0) :
    (Fintype.card V : ℝ) / 2 ≤ (G.inducedDegenerateNum 1 : ℝ) := by
  have h := card_le_two_mul_inducedDegenerateNum_one_of_graphGenus_eq_zero_of_cliqueFree G hcf hg
  have hR : (Fintype.card V : ℝ) ≤ 2 * (G.inducedDegenerateNum 1 : ℝ) := by exact_mod_cast h
  linarith

/-- **Genus-`1` and genus-`6` lower bounds on the half-forest additive constant**: any constant
`C : ℝ` witnessing `α_1(G) ≥ |V| / 2 - C` for all genus-`1` graphs satisfies `3 / 2 ≤ C` (via
`K_7`), and any constant witnessing it for all genus-`6` graphs satisfies `4 ≤ C` (via `K_{12}`). -/
theorem half_forest_constant_lower_bounds.{u} :
    (∀ C : ℝ,
      (∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.graphGenus = 1 →
        (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ)) →
      (3 : ℝ) / 2 ≤ C) ∧
    (∀ C : ℝ,
      (∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.graphGenus = 6 →
        (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ)) →
      (4 : ℝ) ≤ C) := by
  constructor
  · intro C hC
    refine three_halves_le_of_inducedForestGenusHalf_one fun n G hg ↦ ?_
    let iso : G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) ≃g G :=
      ⟨Equiv.ulift, Iff.rfl⟩
    have hV := hC (ULift.{u} (Fin n)) (G.comap Equiv.ulift) (iso.graphGenus_eq.trans hg)
    rw [iso.inducedDegenerateNum_eq, Fintype.card_congr Equiv.ulift, Fintype.card_fin] at hV
    exact hV
  · intro C hC
    refine four_le_of_inducedForestGenusHalf_six fun n G hg ↦ ?_
    let iso : G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) ≃g G :=
      ⟨Equiv.ulift, Iff.rfl⟩
    have hV := hC (ULift.{u} (Fin n)) (G.comap Equiv.ulift) (iso.graphGenus_eq.trans hg)
    rw [iso.inducedDegenerateNum_eq, Fintype.card_congr Equiv.ulift, Fintype.card_fin] at hV
    exact hV

/-- Assuming `SimpleGraph.InducedForestGenusHalfConjecture`, the genus-`1` and genus-`6`
instances `SimpleGraph.InducedForestGenusHalfConjectureFor` admit witnesses `C ≥ 3 / 2` and
`C ≥ 4` respectively. -/
theorem half_forest_conjecture_witness_bounds.{u}
    (h : InducedForestGenusHalfConjecture.{u}) :
    (InducedForestGenusHalfConjectureFor.{u} 1 ∧
      ∃ C : ℝ, (3 : ℝ) / 2 ≤ C ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
          G.graphGenus = 1 →
          (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ)) ∧
    (InducedForestGenusHalfConjectureFor.{u} 6 ∧
      ∃ C : ℝ, (4 : ℝ) ≤ C ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
          G.graphGenus = 6 →
          (Fintype.card V : ℝ) / 2 - C ≤ (G.inducedDegenerateNum 1 : ℝ)) := by
  have h1 := (inducedForestGenusHalfConjecture_iff.mp h) 1
  have h6 := (inducedForestGenusHalfConjecture_iff.mp h) 6
  obtain ⟨C1, hC1⟩ := (inducedForestGenusHalfConjectureFor_iff 1).mp h1
  obtain ⟨C6, hC6⟩ := (inducedForestGenusHalfConjectureFor_iff 6).mp h6
  exact ⟨⟨h1, C1, half_forest_constant_lower_bounds.1 C1 hC1, hC1⟩,
    ⟨h6, C6, half_forest_constant_lower_bounds.2 C6 hC6, hC6⟩⟩

/-- Non-triviality of the genus-`1` additive constant: `K_7` has genus `1` and violates
`|V| / 2 ≤ α_1(G)`. -/
theorem not_inducedForestGenusHalf_one_zero :
    ∃ G : SimpleGraph (Fin 7), G.graphGenus = 1 ∧
      ¬ ((Fintype.card (Fin 7) : ℝ) / 2 ≤ (G.inducedDegenerateNum 1 : ℝ)) :=
  SimpleGraph.not_inducedForestGenusHalf_one_zero

end HalfForestConjecture

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section JointWitnesses

/-- Joint non-vacuity and sharpness witness on `K_{4,4}` (`completeBipartiteGraph (Fin 4) (Fin 4)`):
`K_{4,4}` has `8` vertices, `16` edges, genus `1`, and is triangle-free, making the repaired
triangle-free Euler bound tight (`16 = 2 * 8 + 4 * 1 - 4`) while simultaneously satisfying all
five bounded-genus induced degeneracy bounds at `g = 1`. -/
theorem witness_surfaces_k44 :
    let K := completeBipartiteGraph (Fin 4) (Fin 4)
    Fintype.card (Fin 4 ⊕ Fin 4) = 8 ∧
      K.CliqueFree 3 ∧
      K.graphGenus = 1 ∧
      Nat.card K.edgeSet = 16 ∧
      (Nat.card K.edgeSet : ℤ) =
        2 * (Fintype.card (Fin 4 ⊕ Fin 4) : ℤ) + 4 * (1 : ℤ) - 4 ∧
      (2 * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) - 24 * (1 : ℝ) + 2) / 7 ≤
        (K.inducedDegenerateNum 1 : ℝ) ∧
      ((Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) - 2 * (1 : ℝ) + 4) / 3 ≤
        (K.inducedDegenerateNum 2 : ℝ) ∧
      (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) / 2 - (1 : ℝ) + 1 ≤
        (K.inducedDegenerateNum 3 : ℝ) ∧
      (3 * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) - 4 * (1 : ℝ) + 4) / 5 ≤
        (K.inducedDegenerateNum 4 : ℝ) ∧
      (2 * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) - 2 * (1 : ℝ) + 2) / 3 ≤
        (K.inducedDegenerateNum 5 : ℝ) := by
  classical
  let K := completeBipartiteGraph (Fin 4) (Fin 4)
  have hcardV : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by decide
  have hcf : K.CliqueFree 3 :=
    (IsBipartite.completeBipartiteGraph (Fin 4) (Fin 4)).cliqueFree (by decide)
  have hgen : K.graphGenus = 1 := graphGenus_completeBipartiteGraph_fin_four
  have hcardE : Nat.card K.edgeSet = 16 := by
    rw [natCard_edgeSet_eq_card_edgeFinset]
    have hsum := K.sum_degrees_eq_twice_card_edges
    have hdegL : ∀ i : Fin 4, K.degree (Sum.inl i) = 4 := fun i ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
        ext x; rcases x with a | b <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    have hdegR : ∀ j : Fin 4, K.degree (Sum.inr j) = 4 := fun j ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : K.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
        ext x; rcases x with a | b <;> simp [K]
      rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
    rw [Fintype.sum_sum_type] at hsum
    simp only [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
  have heul : (Nat.card K.edgeSet : ℤ) =
      2 * (Fintype.card (Fin 4 ⊕ Fin 4) : ℤ) + 4 * (1 : ℤ) - 4 := by
    have hle := lemma_euler_tri_free K hcf (g := 1) (by rw [hgen]; norm_num) (by omega)
    have hge : 2 * (Fintype.card (Fin 4 ⊕ Fin 4) : ℤ) + 4 * (1 : ℤ) - 4 ≤
        (Nat.card K.edgeSet : ℤ) := by
      rw [hcardV, hcardE]; norm_num
    exact le_antisymm hle hge
  have hsurf := thm_surfaces K (g := 1) (by rw [hgen]; norm_num)
  refine ⟨hcardV, hcf, hgen, hcardE, heul, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Int.cast_one] using hsurf.1 (by omega)
  · simpa only [Int.cast_one] using hsurf.2.1 (by rw [hcardV]; omega)
  · simpa only [Int.cast_one] using hsurf.2.2.1 (by omega)
  · simpa only [Int.cast_one] using hsurf.2.2.2.1 (by omega)
  · simpa only [Int.cast_one] using hsurf.2.2.2.2 (by omega)

/-- Joint non-vacuity and sharpness witness on `K_{12}` (`completeGraph (Fin 12)`): `K_{12}` has
`12` vertices, minimum degree `11`, and genus `6`, simultaneously satisfying the large minimum
degree bound (`k = 5, g = 6`), the linear `α_6` bound, and all five repaired surface bounds while
refuting the printed `d = 4` and `d = 5` formulas. -/
theorem witness_surfaces_k12 :
    let K12 := completeGraph (Fin 12)
    Fintype.card (Fin 12) = 12 ∧
      K12.minDegree = 11 ∧
      K12.graphGenus = 6 ∧
      (Fintype.card (Fin 12) : ℝ) < 12 * (6 : ℝ) / (5 : ℝ) ∧
      (Fintype.card (Fin 12) : ℤ) - 12 * 6 ≤ (K12.inducedDegenerateNum 6 : ℤ) ∧
      (2 * (Fintype.card (Fin 12) : ℝ) - 24 * (6 : ℝ) + 2) / 7 ≤
        (K12.inducedDegenerateNum 1 : ℝ) ∧
      ((Fintype.card (Fin 12) : ℝ) - 2 * (6 : ℝ) + 4) / 3 ≤
        (K12.inducedDegenerateNum 2 : ℝ) ∧
      (Fintype.card (Fin 12) : ℝ) / 2 - (6 : ℝ) + 1 ≤
        (K12.inducedDegenerateNum 3 : ℝ) ∧
      (3 * (Fintype.card (Fin 12) : ℝ) - 4 * (6 : ℝ) + 4) / 5 ≤
        (K12.inducedDegenerateNum 4 : ℝ) ∧
      (2 * (Fintype.card (Fin 12) : ℝ) - 2 * (6 : ℝ) + 2) / 3 ≤
        (K12.inducedDegenerateNum 5 : ℝ) ∧
      ¬ ((3 * (Fintype.card (Fin 12) : ℝ) - 2 * (6 : ℝ) + 4) / 5 ≤
        (K12.inducedDegenerateNum 4 : ℝ)) ∧
      ¬ ((2 * (Fintype.card (Fin 12) : ℝ) - (6 : ℝ) + 2) / 3 ≤
        (K12.inducedDegenerateNum 5 : ℝ)) := by
  let K12 := completeGraph (Fin 12)
  have hcard : Fintype.card (Fin 12) = 12 := Fintype.card_fin 12
  have hmin : K12.minDegree = 11 := by
    change (⊤ : SimpleGraph (Fin 12)).minDegree = 11
    rw [minDegree_top, Fintype.card_fin]
  have hgen : K12.graphGenus = 6 := graphGenus_top_fin_twelve
  have hdeg := lemma_large_min_degree K12 (k := 5) (g := 6) (by omega) (by rw [hgen]; norm_num)
    (by rw [hmin]; omega)
  have ha6 := alpha_six_bounded_genus_linear K12 (g := 6) (by rw [hgen]; norm_num)
  have hsurf := thm_surfaces K12 (g := 6) (by rw [hgen]; norm_num)
  refine ⟨hcard, hmin, hgen, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      erratum_surfaces_d4_k12.2.2, erratum_surfaces_d5_k12.2.2⟩
  · simpa only [Int.cast_ofNat] using hdeg
  · simpa only [Int.cast_ofNat] using ha6
  · simpa only [Int.cast_ofNat] using hsurf.1 (by omega)
  · simpa only [Int.cast_ofNat] using hsurf.2.1 (by omega)
  · simpa only [Int.cast_ofNat] using hsurf.2.2.1 (by omega)
  · simpa only [Int.cast_ofNat] using hsurf.2.2.2.1 (by omega)
  · simpa only [Int.cast_ofNat] using hsurf.2.2.2.2 (by omega)

/-- Joint non-vacuity witness on `K_4` (`completeGraph (Fin 4)`): `K_4` is planar (`graphGenus = 0`)
and satisfies all five bounded-genus induced degeneracy bounds at `g = 0`. -/
theorem witness_planar_k4 :
    let K4 := completeGraph (Fin 4)
    Fintype.card (Fin 4) = 4 ∧
      K4.graphGenus = 0 ∧
      (2 * (Fintype.card (Fin 4) : ℝ) - 24 * (0 : ℝ) + 2) / 7 ≤
        (K4.inducedDegenerateNum 1 : ℝ) ∧
      ((Fintype.card (Fin 4) : ℝ) - 2 * (0 : ℝ) + 4) / 3 ≤
        (K4.inducedDegenerateNum 2 : ℝ) ∧
      (Fintype.card (Fin 4) : ℝ) / 2 - (0 : ℝ) + 1 ≤
        (K4.inducedDegenerateNum 3 : ℝ) ∧
      (3 * (Fintype.card (Fin 4) : ℝ) - 4 * (0 : ℝ) + 4) / 5 ≤
        (K4.inducedDegenerateNum 4 : ℝ) ∧
      (2 * (Fintype.card (Fin 4) : ℝ) - 2 * (0 : ℝ) + 2) / 3 ≤
        (K4.inducedDegenerateNum 5 : ℝ) := by
  let K4 := completeGraph (Fin 4)
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hgen : K4.graphGenus = 0 := graphGenus_top_fin_four
  have hsurf := thm_surfaces K4 (g := 0) (by rw [hgen]; norm_num)
  refine ⟨hcard, hgen, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Int.cast_zero] using hsurf.1 (by omega)
  · simpa only [Int.cast_zero] using hsurf.2.1 (by omega)
  · simpa only [Int.cast_zero] using hsurf.2.2.1 (by omega)
  · simpa only [Int.cast_zero] using hsurf.2.2.2.1 (by omega)
  · simpa only [Int.cast_zero] using hsurf.2.2.2.2 (by omega)

end JointWitnesses

end Papers.arxiv_2511_13693
