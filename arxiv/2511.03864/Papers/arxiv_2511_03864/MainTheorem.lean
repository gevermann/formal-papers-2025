module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Martin Milanič, Paweł Rzążewski,
   "Induced matching treewidth and tree-independence number, revisited", arXiv:2511.03864 (v1),
   https://arxiv.org/abs/2511.03864v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.TreeIndependence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2511_03864.TreeDecompClaims

import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Polynomial Relationship Between Induced Matching Treewidth and Tree-Independence Number

This module formalizes the main polynomial upper bounds of Section 1 and Section 4 of Noga Alon,
Martin Milanič, and Paweł Rzążewski, *Induced matching treewidth and tree-independence number,
revisited*, `arXiv:2511.03864v1`:

1. **Polynomial growth of `lightThreshold` and `treeAlphaBound`** (`main.tex` lines 205–214):
   - For every `1 ≤ t`, `lightThreshold μ t = O_t(μ ^ (3 * t ^ 2))`
     (`exists_const_lightThreshold_le`) and `treeAlphaBound μ t = O_t(μ ^ (3 * t ^ 2 + 1))`
     (`exists_const_treeAlphaBound_le`).
2. **Explicit quantitative upper bound (`treeIndepNum_lt_treeAlphaBound`)**:
   - Every finite induced-$K_{t,t}$-free graph `G` (`1 ≤ μ`, `1 ≤ t`) with
     `G.inducedMatchingTreewidth ≤ μ` satisfies `G.treeIndepNum < treeAlphaBound μ t`, obtained by
     applying the refined tree-decomposition construction
     (`isTreeDecompositionOfIndepLe_refinedTree`) to a maximum independent set of `G`.
3. **Theorem 1.2 (`\label{thm:biclique}`, `treeIndepNum_le_poly_of_bicliqueFree`,
   `maxTreeIndepNumBicliqueFree`, `maxTreeIndepNumBicliqueFree_isBigO`)**:
   - Uniform universe-polymorphic polynomial bound `G.treeIndepNum ≤ C * μ ^ (3 * t ^ 2 + 1)` across
     all `1 ≤ μ` and all finite induced-$K_{t,t}$-free graphs `G`, together with the extremal
     supremum `maxTreeIndepNumBicliqueFree t μ` and its `Asymptotics.IsBigO` formulation
     `(fun μ ↦ (maxTreeIndepNumBicliqueFree t μ : ℝ)) =O[Filter.atTop]`
     `(fun μ ↦ (μ : ℝ) ^ (3 * t ^ 2 + 1))`.
4. **Theorem 1.1 (`\label{thm:bicliqueold}`, `exists_treeIndepNum_bound_of_bicliqueFree`)**:
   - Qualitative corollary (originally proved with exponential bounds by Abrishami et al.,
     *SIAM J. Discrete Math.* 2025): for every `1 ≤ μ` and `1 ≤ t`, there exists `K` such that
     every finite induced-$K_{t,t}$-free graph `G` with `G.inducedMatchingTreewidth ≤ μ` satisfies
     `G.treeIndepNum < K`.
5. **Non-degenerate intended-domain witness (`cycleGraph_five_witness`)**:
   - On `cycleGraph 5` ($C_5$), which is neither bipartite nor chordal, `C_5` is
     induced-$K_{2,2}$-free with exact invariants `(cycleGraph 5).inducedMatchingTreewidth = 1`
     and `(cycleGraph 5).treeIndepNum = 2 < treeAlphaBound 1 2`.

## Main declarations

- `Papers.arxiv_2511_03864.exists_const_lightThreshold_le`,
  `Papers.arxiv_2511_03864.exists_const_treeAlphaBound_le`
- `Papers.arxiv_2511_03864.treeIndepNum_lt_treeAlphaBound`
- `Papers.arxiv_2511_03864.treeIndepNum_le_poly_of_bicliqueFree`
- `Papers.arxiv_2511_03864.maxTreeIndepNumBicliqueFree`,
  `Papers.arxiv_2511_03864.treeIndepNum_le_maxTreeIndepNumBicliqueFree`,
  `Papers.arxiv_2511_03864.maxTreeIndepNumBicliqueFree_lt_treeAlphaBound`,
  `Papers.arxiv_2511_03864.maxTreeIndepNumBicliqueFree_isBigO`
- `Papers.arxiv_2511_03864.exists_treeIndepNum_bound_of_bicliqueFree`
- `Papers.arxiv_2511_03864.cycleGraph_five_witness`

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2511.03864v1`,
Sections 1 and 4):
- `\label{thm:bicliqueold}` (Theorem 1.1, lines 56–59):
  `exists_treeIndepNum_bound_of_bicliqueFree`.
- `\label{thm:biclique}` (Theorem 1.2, lines 69–72 and 194–260):
  `exists_const_lightThreshold_le`, `exists_const_treeAlphaBound_le`,
  `treeIndepNum_lt_treeAlphaBound`, `treeIndepNum_le_poly_of_bicliqueFree`,
  `maxTreeIndepNumBicliqueFree`, `treeIndepNum_le_maxTreeIndepNumBicliqueFree`,
  `maxTreeIndepNumBicliqueFree_lt_treeAlphaBound`, `maxTreeIndepNumBicliqueFree_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03864

open Finset SimpleGraph

/-! ### 1. Polynomial Growth of `lightThreshold` and `treeAlphaBound` -/

/-- For every fixed `1 ≤ t`, there exists a positive constant `C` such that
`lightThreshold μ t ≤ C * μ ^ (3 * t ^ 2)` for all `1 ≤ μ` (`main.tex` line 208). -/
theorem exists_const_lightThreshold_le {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ μ : ℕ, 1 ≤ μ → lightThreshold μ t ≤ C * μ ^ (3 * t ^ 2) := by
  obtain ⟨f_t, hf_pos, hf⟩ := exists_const_extractMatchingBound_le t
  obtain ⟨g_t, hg_pos, hg⟩ := exists_const_extractIndepBound_le ht
  have hf_pow_pos : 1 ≤ f_t ^ (3 * t) := Nat.one_le_pow (3 * t) f_t hf_pos
  refine ⟨g_t * f_t ^ (3 * t), Nat.mul_pos hg_pos hf_pow_pos, fun μ hμ ↦ ?_⟩
  set M : ℕ := extractMatchingBound μ t
  have hM_pos : 1 ≤ M := extractMatchingBound_pos μ t
  have hM_le : M ≤ f_t * μ ^ t := hf μ hμ
  have hexp : t * (3 * t) = 3 * t ^ 2 := by ring
  calc
    lightThreshold μ t = extractIndepBound M t M := lightThreshold_apply μ t
    _ ≤ g_t * (M * M ^ 2) ^ t := hg M M hM_pos hM_pos
    _ = g_t * (M ^ 3) ^ t := by ring
    _ = g_t * M ^ (3 * t) := by rw [← pow_mul]
    _ ≤ g_t * (f_t * μ ^ t) ^ (3 * t) :=
      Nat.mul_le_mul_left g_t (Nat.pow_le_pow_left hM_le (3 * t))
    _ = (g_t * f_t ^ (3 * t)) * μ ^ (3 * t ^ 2) := by
      rw [mul_pow, ← pow_mul, hexp]
      ring

/-- For every fixed `1 ≤ t`, there exists a positive constant `C` such that
`treeAlphaBound μ t ≤ C * μ ^ (3 * t ^ 2 + 1)` for all `1 ≤ μ` (`main.tex` lines 212–213). -/
theorem exists_const_treeAlphaBound_le {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ μ : ℕ, 1 ≤ μ → treeAlphaBound μ t ≤ C * μ ^ (3 * t ^ 2 + 1) := by
  obtain ⟨f_t, hf_pos, hf⟩ := exists_const_extractMatchingBound_le t
  obtain ⟨c_t, hc_pos, hc⟩ := exists_const_lightThreshold_le ht
  refine ⟨2 * f_t + c_t, by omega, fun μ hμ ↦ ?_⟩
  have hexp_le : t ≤ 3 * t ^ 2 + 1 := by nlinarith
  have hpow_le : μ ^ t ≤ μ ^ (3 * t ^ 2 + 1) := Nat.pow_le_pow_right hμ hexp_le
  have hterm₁ : 2 * extractMatchingBound μ t ≤ (2 * f_t) * μ ^ (3 * t ^ 2 + 1) := by
    calc
      2 * extractMatchingBound μ t ≤ 2 * (f_t * μ ^ t) := Nat.mul_le_mul_left 2 (hf μ hμ)
      _ = (2 * f_t) * μ ^ t := by ring
      _ ≤ (2 * f_t) * μ ^ (3 * t ^ 2 + 1) := Nat.mul_le_mul_left _ hpow_le
  have hterm₂ : μ * lightThreshold μ t ≤ c_t * μ ^ (3 * t ^ 2 + 1) := by
    calc
      μ * lightThreshold μ t ≤ μ * (c_t * μ ^ (3 * t ^ 2)) := Nat.mul_le_mul_left μ (hc μ hμ)
      _ = c_t * μ ^ (3 * t ^ 2 + 1) := by ring
  calc
    treeAlphaBound μ t = 2 * extractMatchingBound μ t + μ * lightThreshold μ t :=
      treeAlphaBound_apply μ t
    _ ≤ (2 * f_t) * μ ^ (3 * t ^ 2 + 1) + c_t * μ ^ (3 * t ^ 2 + 1) :=
      Nat.add_le_add hterm₁ hterm₂
    _ = (2 * f_t + c_t) * μ ^ (3 * t ^ 2 + 1) := by ring

/-! ### 2. Explicit Quantitative Main Bound (`main.tex` lines 218–259) -/

/-- **Explicit quantitative main bound**: for `1 ≤ μ` and `1 ≤ t`, every finite
induced-$K_{t,t}$-free graph `G` with `G.inducedMatchingTreewidth ≤ μ` satisfies
`G.treeIndepNum < treeAlphaBound μ t`. -/
theorem treeIndepNum_lt_treeAlphaBound {V : Type*} [Finite V] (G : SimpleGraph V) {μ t : ℕ}
    (hμ : 1 ≤ μ) (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hμG : G.inducedMatchingTreewidth ≤ μ) :
    G.treeIndepNum < treeAlphaBound μ t := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨n, T, X, hTD⟩ :=
    hasInducedMatchingTreewidthLe_iff.mp (inducedMatchingTreewidth_le_iff.mp hμG)
  obtain ⟨S_fin, hS_max_fin⟩ := G.maximumIndepSet_exists
  let S : Set V := (S_fin : Set V)
  have hS_indep : G.IsIndepSet S := hS_max_fin.isIndepSet
  have hS_max : ∀ S' : Set V, G.IsIndepSet S' → S'.ncard ≤ S.ncard := by
    intro S' hS'
    have hcard_S' : S'.ncard = #S'.toFinset := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hcard_S : S.ncard = #S_fin := Set.ncard_coe_finset S_fin
    rw [hcard_S', hcard_S]
    exact hS_max_fin.maximum S'.toFinset (by simpa [Set.coe_toFinset] using hS')
  have hex_attach : ∀ s : ↥(lightSubset G μ t S), ∃ x : Fin n, s.1 ∈ X x := fun s ↦
    (isTreeDecompositionOfInducedMatchingLe_iff.mp hTD).1.exists_mem_of_vertex s.1
  choose attach hattach using hex_attach
  have hIndepLe :=
    isTreeDecompositionOfIndepLe_refinedTree hμ ht hfree hTD hS_indep hS_max hattach
  have hle : G.treeIndepNum ≤ treeAlphaBound μ t - 1 :=
    treeIndepNum_le_iff.mpr (HasTreeIndepNumLe.of_finite hIndepLe)
  have hpos : 3 ≤ treeAlphaBound μ t := three_le_treeAlphaBound hμ ht
  omega

/-! ### 3. Theorem 1.2: Uniform Polynomial Bound and Big-O Extremal Formulation -/

/-- **Theorem 1.2** (`\label{thm:biclique}`, uniform polynomial form): for every `1 ≤ t`, there
exists a constant `C ≥ 1` depending only on `t` such that for every `1 ≤ μ` and every finite
induced-$K_{t,t}$-free graph `G` with `G.inducedMatchingTreewidth ≤ μ`,
`G.treeIndepNum ≤ C * μ ^ (3 * t ^ 2 + 1)`. -/
theorem treeIndepNum_le_poly_of_bicliqueFree.{u} {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {μ : ℕ}, 1 ≤ μ →
        ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
          G.inducedMatchingTreewidth ≤ μ →
          G.treeIndepNum ≤ C * μ ^ (3 * t ^ 2 + 1) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_treeAlphaBound_le ht
  refine ⟨C, hC_pos, fun {μ} hμ {V} _ G hfree hμG ↦ ?_⟩
  exact (treeIndepNum_lt_treeAlphaBound G hμ ht hfree hμG).le.trans (hC μ hμ)

/-- Extremal maximum of `G.treeIndepNum` over all finite induced-$K_{t,t}$-free graphs `G` (up to
isomorphism, represented on `Fin n`) satisfying `G.inducedMatchingTreewidth ≤ μ`. -/
noncomputable def maxTreeIndepNumBicliqueFree (t μ : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) ∧
    G.inducedMatchingTreewidth ≤ μ ∧
    k = G.treeIndepNum}

/-- Definitional expansion of `maxTreeIndepNumBicliqueFree`. -/
lemma maxTreeIndepNumBicliqueFree_def :
    maxTreeIndepNumBicliqueFree = fun t μ ↦
      sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) ∧
        G.inducedMatchingTreewidth ≤ μ ∧
        k = G.treeIndepNum} := by rfl

/-- Pointwise evaluation of `maxTreeIndepNumBicliqueFree`. -/
@[simp, grind =]
lemma maxTreeIndepNumBicliqueFree_apply (t μ : ℕ) :
    maxTreeIndepNumBicliqueFree t μ =
      sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) ∧
        G.inducedMatchingTreewidth ≤ μ ∧
        k = G.treeIndepNum} := by rfl

private lemma isInducedSubgraphFree_bot_fin_one {t : ℕ} (ht : 1 ≤ t) :
    (⊥ : SimpleGraph (Fin 1)).IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) := by
  rw [isInducedSubgraphFree_def]
  rintro ⟨f⟩
  let i₀ : Fin t := ⟨0, ht⟩
  have hne : (Sum.inl i₀ : Fin t ⊕ Fin t) ≠ Sum.inr i₀ := Sum.inl_ne_inr
  exact hne (f.injective (Subsingleton.elim _ _))

private lemma nonempty_bicliqueFreeSet {t : ℕ} (ht : 1 ≤ t) (μ : ℕ) :
    {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) ∧
      G.inducedMatchingTreewidth ≤ μ ∧
      k = G.treeIndepNum}.Nonempty := by
  refine ⟨1, 1, ⊥, isInducedSubgraphFree_bot_fin_one ht, ?_, treeIndepNum_bot.symm⟩
  rw [inducedMatchingTreewidth_eq_zero_iff.mpr rfl]
  exact Nat.zero_le μ

private lemma bddAbove_bicliqueFreeSet {t : ℕ} (ht : 1 ≤ t) (μ : ℕ) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) ∧
      G.inducedMatchingTreewidth ≤ μ ∧
      k = G.treeIndepNum} := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · refine ⟨1, ?_⟩
    rintro _ ⟨n, G, -, hμG, rfl⟩
    have hbot : G = ⊥ := inducedMatchingTreewidth_eq_zero_iff.mp (Nat.le_zero.mp hμG)
    subst hbot
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      simp
  · refine ⟨treeAlphaBound μ t, ?_⟩
    rintro _ ⟨n, G, hfree, hμG, rfl⟩
    exact (treeIndepNum_lt_treeAlphaBound G (Nat.pos_of_ne_zero hμ0) ht hfree hμG).le

/-- For `1 ≤ t`, `maxTreeIndepNumBicliqueFree t μ` is at least `1` (witnessed on `Fin 1`). -/
lemma one_le_maxTreeIndepNumBicliqueFree {t : ℕ} (ht : 1 ≤ t) (μ : ℕ) :
    1 ≤ maxTreeIndepNumBicliqueFree t μ := by
  rw [maxTreeIndepNumBicliqueFree_apply]
  refine le_csSup (bddAbove_bicliqueFreeSet ht μ) ⟨1, ⊥, isInducedSubgraphFree_bot_fin_one ht, ?_,
    treeIndepNum_bot.symm⟩
  rw [inducedMatchingTreewidth_eq_zero_iff.mpr rfl]
  exact Nat.zero_le μ

/-- Every finite induced-$K_{t,t}$-free graph `G` (`1 ≤ t`) with
`G.inducedMatchingTreewidth ≤ μ` satisfies `G.treeIndepNum ≤ maxTreeIndepNumBicliqueFree t μ`. -/
theorem treeIndepNum_le_maxTreeIndepNumBicliqueFree {V : Type*} [Finite V] (G : SimpleGraph V)
    {t μ : ℕ} (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hμG : G.inducedMatchingTreewidth ≤ μ) :
    G.treeIndepNum ≤ maxTreeIndepNumBicliqueFree t μ := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G' ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  rw [maxTreeIndepNumBicliqueFree_apply]
  exact le_csSup (bddAbove_bicliqueFreeSet ht μ)
    ⟨Fintype.card V, G', (iso.isInducedSubgraphFree_iff_left _).mpr hfree,
      iso.inducedMatchingTreewidth_eq.trans_le hμG, iso.treeIndepNum_eq.symm⟩

/-- For `1 ≤ μ` and `1 ≤ t`, `maxTreeIndepNumBicliqueFree t μ < treeAlphaBound μ t`. -/
theorem maxTreeIndepNumBicliqueFree_lt_treeAlphaBound {t μ : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t) :
    maxTreeIndepNumBicliqueFree t μ < treeAlphaBound μ t := by
  have hpos : 3 ≤ treeAlphaBound μ t := three_le_treeAlphaBound hμ ht
  have hle : maxTreeIndepNumBicliqueFree t μ ≤ treeAlphaBound μ t - 1 := by
    rw [maxTreeIndepNumBicliqueFree_apply]
    refine csSup_le (nonempty_bicliqueFreeSet ht μ) ?_
    rintro _ ⟨n, G, hfree, hμG, rfl⟩
    have hlt := treeIndepNum_lt_treeAlphaBound G hμ ht hfree hμG
    omega
  omega

/-- **Theorem 1.2** (`\label{thm:biclique}`, asymptotic `IsBigO` formulation): for every fixed
`1 ≤ t`, the extremal tree-independence number `maxTreeIndepNumBicliqueFree t μ` satisfies
`(fun μ ↦ (maxTreeIndepNumBicliqueFree t μ : ℝ)) =O[Filter.atTop]`
`(fun μ ↦ (μ : ℝ) ^ (3 * t ^ 2 + 1))`. -/
theorem maxTreeIndepNumBicliqueFree_isBigO {t : ℕ} (ht : 1 ≤ t) :
    (fun μ : ℕ ↦ (maxTreeIndepNumBicliqueFree t μ : ℝ)) =O[Filter.atTop]
      (fun μ : ℕ ↦ ((μ : ℝ) ^ (3 * t ^ 2 + 1))) := by
  obtain ⟨C, _, hC⟩ := exists_const_treeAlphaBound_le ht
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun μ hμ ↦ ?_⟩
  have hle_nat : maxTreeIndepNumBicliqueFree t μ ≤ C * μ ^ (3 * t ^ 2 + 1) :=
    (maxTreeIndepNumBicliqueFree_lt_treeAlphaBound hμ ht).le.trans (hC μ hμ)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hle_nat

/-! ### 4. Theorem 1.1: Qualitative Boundedness Corollary (Abrishami et al.) -/

/-- **Theorem 1.1** (`\label{thm:bicliqueold}`, Abrishami et al.): for every two positive integers
`μ` and `t`, there exists an integer `K` such that every finite induced-$K_{t,t}$-free graph `G`
with `G.inducedMatchingTreewidth ≤ μ` satisfies `G.treeIndepNum < K` (`main.tex` lines 56–59). -/
theorem exists_treeIndepNum_bound_of_bicliqueFree.{u} (μ t : ℕ) (hμ : 1 ≤ μ) (ht : 1 ≤ t) :
    ∃ K : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
      G.inducedMatchingTreewidth ≤ μ →
      G.treeIndepNum < K :=
  ⟨treeAlphaBound μ t, fun G hfree hμG ↦ treeIndepNum_lt_treeAlphaBound G hμ ht hfree hμG⟩

/-! ### 5. Non-Degenerate Intended-Domain Witness (`cycleGraph 5`) -/

private lemma not_isBipartite_cycleGraph_five : ¬ (cycleGraph 5).IsBipartite := by
  rintro ⟨c⟩
  have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h23 : (c 2).val ≠ (c 3).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h34 : (c 3).val ≠ (c 4).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h40 : (c 4).val ≠ (c 0).val := Fin.val_ne_of_ne (c.valid (by decide))
  have := (c 0).isLt
  have := (c 1).isLt
  have := (c 2).isLt
  have := (c 3).isLt
  have := (c 4).isLt
  omega

private lemma not_isChordal_cycleGraph_five : ¬ (cycleGraph 5).IsChordal := fun hch ↦
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 5 (by decide)).false Embedding.refl

private lemma isInducedSubgraphFree_k22_cycleGraph_five :
    (cycleGraph 5).IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  rw [isInducedSubgraphFree_def]
  rintro ⟨f⟩
  have hno : ¬ ∃ a b c d : Fin 5, a ≠ b ∧ c ≠ d ∧
      (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c ∧
      (cycleGraph 5).Adj a d ∧ (cycleGraph 5).Adj b d := by decide
  exact hno ⟨f (.inl 0), f (.inl 1), f (.inr 0), f (.inr 1),
    f.injective.ne (by decide), f.injective.ne (by decide),
    f.map_adj_iff.mpr (by simp), f.map_adj_iff.mpr (by simp),
    f.map_adj_iff.mpr (by simp), f.map_adj_iff.mpr (by simp)⟩

private lemma inducedMatchingTreewidth_cycleGraph_five :
    (cycleGraph 5).inducedMatchingTreewidth = 1 := by
  apply le_antisymm
  · have hfree2K2 : (cycleGraph 5).IsInducedSubgraphFree
        (disjointUnion fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) := by
      rw [isInducedSubgraphFree_def]
      rintro ⟨f⟩
      have hno : ¬ ∃ a b c d : Fin 5, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
          (cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj c d ∧
          ¬ (cycleGraph 5).Adj a c ∧ ¬ (cycleGraph 5).Adj a d ∧
          ¬ (cycleGraph 5).Adj b c ∧ ¬ (cycleGraph 5).Adj b d := by decide
      have hadj01 : (disjointUnion fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))).Adj
          ⟨0, 0⟩ ⟨0, 1⟩ := (disjointUnion_adj_mk_mk _ 0 0 1).mpr (by decide)
      have hadj11 : (disjointUnion fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))).Adj
          ⟨1, 0⟩ ⟨1, 1⟩ := (disjointUnion_adj_mk_mk _ 1 0 1).mpr (by decide)
      have hnadj : ∀ (u v : Fin 2),
          ¬ (disjointUnion fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))).Adj ⟨0, u⟩ ⟨1, v⟩ :=
        fun _ _ ↦ not_disjointUnion_adj_of_ne _ (show (0 : Fin 2) ≠ 1 by decide)
      exact hno ⟨f ⟨0, 0⟩, f ⟨0, 1⟩, f ⟨1, 0⟩, f ⟨1, 1⟩,
        f.injective.ne (by decide), f.injective.ne (by decide),
        f.injective.ne (by decide), f.injective.ne (by decide),
        f.map_adj_iff.mpr hadj01, f.map_adj_iff.mpr hadj11,
        fun h ↦ hnadj 0 0 (f.map_adj_iff.mp h), fun h ↦ hnadj 0 1 (f.map_adj_iff.mp h),
        fun h ↦ hnadj 1 0 (f.map_adj_iff.mp h), fun h ↦ hnadj 1 1 (f.map_adj_iff.mp h)⟩
    exact Nat.lt_succ_iff.mp
      (inducedMatchingTreewidth_lt_of_isInducedSubgraphFree_matching (by decide) hfree2K2)
  · exact one_le_inducedMatchingTreewidth_of_adj (u := (0 : Fin 5)) (v := 1) (by decide)

private lemma treeIndepNum_cycleGraph_five : (cycleGraph 5).treeIndepNum = 2 := by
  apply le_antisymm
  · refine (cycleGraph 5).treeIndepNum_le_indepNum.trans ?_
    obtain ⟨S, hS⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
    have hdec : ∀ T : Finset (Fin 5),
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ (cycleGraph 5).Adj u v) → #T ≤ 2 := by decide
    exact hS.card_eq ▸ hdec S (fun u hu v hv ↦ hS.isIndepSet hu hv)
  · by_contra hlt
    have hle1 : (cycleGraph 5).treeIndepNum ≤ 1 := by omega
    exact not_isChordal_cycleGraph_five (treeIndepNum_le_one_iff_isChordal.mp hle1)

/-- Concrete non-degenerate intended-domain sanity witness on the 5-cycle `cycleGraph 5`:
`C_5` is neither bipartite nor chordal, is induced-$K_{2,2}$-free (`t = 2`), has exact induced
matching treewidth `1` (`μ = 1`) and exact tree-independence number `2`, and satisfies
`(cycleGraph 5).treeIndepNum < treeAlphaBound 1 2`. -/
theorem cycleGraph_five_witness :
    ¬ (cycleGraph 5).IsBipartite ∧
      ¬ (cycleGraph 5).IsChordal ∧
      (cycleGraph 5).IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      (cycleGraph 5).inducedMatchingTreewidth = 1 ∧
      (cycleGraph 5).treeIndepNum = 2 ∧
      (cycleGraph 5).treeIndepNum < treeAlphaBound 1 2 :=
  ⟨not_isBipartite_cycleGraph_five,
    not_isChordal_cycleGraph_five,
    isInducedSubgraphFree_k22_cycleGraph_five,
    inducedMatchingTreewidth_cycleGraph_five,
    treeIndepNum_cycleGraph_five,
    treeIndepNum_lt_treeAlphaBound (cycleGraph 5) (le_refl 1) (by decide)
      isInducedSubgraphFree_k22_cycleGraph_five inducedMatchingTreewidth_cycleGraph_five.le⟩

end Papers.arxiv_2511_03864
