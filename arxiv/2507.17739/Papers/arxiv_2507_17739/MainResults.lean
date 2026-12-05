module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17739.Defs
public import Papers.arxiv_2507_17739.LocalStructure

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_17739.BowtieRemoval

/-!
# Optimal Structural Stability of Color-Biased Hamilton Cycles

This module completes the global part-size estimates, matching-exclusion arguments, mutual
exclusivity analysis, and main structural stability theorems for edge-colored graphs whose Hamilton
cycles all have small color-bias, formalized in Lean with standard axioms:

1. **Near-emptiness subadditivity and high-degree set bounds**: subadditivity of near-emptiness
   under subgraph suprema (`isNearlyEmpty_sup`) and the maximum-matching vertex-cover bound
   (`ncard_lt_two_mul_of_isNearlyEmpty`) showing that in a `t`-nearly empty subgraph `F` of a finite
   graph, any vertex set `S` whose vertices all have `F`-degree at least `2 t` satisfies
   `|S| < 2 t`.
2. **Part-size bounds and symmetric tripartite stability (`r = 3`)**: in the tripartite `typeA`
   configuration, cycle color-counting along a Dirac Hamilton cycle yields
   `| |APart χ U i| - n / 3 | < 31 m` (`abs_ncard_APart_sub_lt`), and balanced core-preserving
   rounding produces a `3`-partition witnessing `HasSymmetricTripartiteStability G χ (900 * m)`
   (`hasSymmetricTripartiteStability_of_typeA_cover`).
3. **Part-size bounds and dominant-color stability (`r ≥ 2`)**: in the bad-bowtie-free
   `typeB`/`typeC` configuration with dominant color `k`, cycle color-counting along a Dirac
   Hamilton cycle gives `| |BCPart χ U k ℓ| - n / (2 r) | < 11 r m` for `ℓ ≠ k`
   (`abs_ncard_BCPart_ne_sub_lt`) and `| |BCPart χ U k k| - (r + 1) n / (2 r) | < 11 r² m`
   (`abs_ncard_BCPart_self_sub_lt`), yielding `HasDominantColorStability G χ (100 * r ^ 2 * m)`
   (`hasDominantColorStability_of_typeBC_cover`).
4. **Main stability theorems for `r ≠ 3` and `r = 3`**: combining bad-bowtie removal with the
   global structural dichotomy yields dominant-color stability for `r ≥ 2`, `r ≠ 3` (`main_thm`,
   `main_thm_of_eq`, `main_thm_exact`, `main_thm_exact_of_eq`), disjunctive `3`-color stability
   under the compiled parameter bound (`thm_three_colorable_or` and `_of_eq`/`_exact` variants),
   mutual exclusivity when `64800 * m ≤ |V|` (`not_hasSymmetricTripartite_and_hasDominantColor`),
   exclusive-or `3`-color stability (`thm_three_colorable_xor` and `_of_eq`/`_exact` variants), and
   the `m = 0` Dirac base case (`exists_isHamiltonCycle_colorBias_ge_zero_of_dirac`,
   `exists_isHamiltonCycle_colorBias_ge_zero`).

## Main declarations

- `Papers.arxiv_2507_17739.isNearlyEmpty_sup`,
  `Papers.arxiv_2507_17739.ncard_lt_two_mul_of_isNearlyEmpty`.
- `Papers.arxiv_2507_17739.abs_ncard_APart_sub_lt`,
  `Papers.arxiv_2507_17739.hasSymmetricTripartiteStability_of_typeA_cover`.
- `Papers.arxiv_2507_17739.abs_ncard_BCPart_ne_sub_lt`,
  `Papers.arxiv_2507_17739.abs_ncard_BCPart_self_sub_lt`,
  `Papers.arxiv_2507_17739.hasDominantColorStability_of_typeBC_cover`.
- `Papers.arxiv_2507_17739.main_thm`, `Papers.arxiv_2507_17739.main_thm_of_eq`,
  `Papers.arxiv_2507_17739.main_thm_exact`, `Papers.arxiv_2507_17739.main_thm_exact_of_eq`.
- `Papers.arxiv_2507_17739.thm_three_colorable_or`,
  `Papers.arxiv_2507_17739.thm_three_colorable_or_of_eq`,
  `Papers.arxiv_2507_17739.thm_three_colorable_or_exact`,
  `Papers.arxiv_2507_17739.thm_three_colorable_or_exact_of_eq`,
  `Papers.arxiv_2507_17739.not_hasSymmetricTripartite_and_hasDominantColor`,
  `Papers.arxiv_2507_17739.thm_three_colorable_xor`,
  `Papers.arxiv_2507_17739.thm_three_colorable_xor_of_eq`,
  `Papers.arxiv_2507_17739.thm_three_colorable_xor_exact`,
  `Papers.arxiv_2507_17739.thm_three_colorable_xor_exact_of_eq`,
  `Papers.arxiv_2507_17739.exists_counterexample_three_colorable_both`.
- `Papers.arxiv_2507_17739.exists_isHamiltonCycle_colorBias_ge_zero_of_dirac`,
  `Papers.arxiv_2507_17739.exists_isHamiltonCycle_colorBias_ge_zero`.

## Source correspondence

Corresponds to `arxiv_V2.tex`, Section 1 (Theorem 1.1 at `m = 0` on
lines 180–184, Theorem 1.2 `\label{main-thm}` on lines 233–244, and Theorem 1.3
`\label{thm:3-colorable}` on lines 246–266) and Section 2.4 (lines 540–642).

## Formalization Notes

In `arXiv:2507.17739v2`, Section 1 states as a standing convention on line 172 that $n$ is
sufficiently large (and omits floor/ceiling signs when non-essential), whereas the display statement
of Theorem 1.3 (`\label{thm:3-colorable}`, lines 246–266) lists only the explicit bound
$m < 2^{-6} \cdot 3^2 \cdot n$ together with $s = 900 m$ and $\delta(G) = \frac{n}{2} + 54 m$ and
asserts that *exactly one* of the symmetric tripartite structure (1) or the dominant-color structure
(2) occurs:

- The inclusive disjunction `(1) ∨ (2)` holds under the literal display hypotheses
  (`thm_three_colorable_or`), with exact integer part sizes whenever $6 \mid n$
  (`thm_three_colorable_or_exact`).
- Without an additional lower bound on $n$ relative to $s = 900 m$, mutual exclusivity fails: when
  $n < 2 s = 1800 m$, no graph on $n$ vertices contains a matching of size $s$, so every subgraph is
  $s$-nearly empty. Concretely, for $n = 324$, $m = 1$, and $s = 900$ ($6 \mid 324$ and
  $1 < 2^{-6} \cdot 3^2 \cdot 324$), the balanced complete tripartite $3$-colored graph has
  $\delta(G) = 216 = \frac{n}{2} + 54 m$, contains Hamilton cycles, and satisfies
  $d_\chi(H) = 0 < m$ on every Hamilton cycle, yet satisfies both (1) and (2) simultaneously with
  exact integer part sizes (`exists_counterexample_three_colorable_both`).
- Making the standing large-$n$ assumption explicit as $n \ge 64800 m$ ensures mutual exclusivity
  (`not_hasSymmetricTripartite_and_hasDominantColor`) and yields the sharp exclusive-or conclusion
  (`thm_three_colorable_xor`, `thm_three_colorable_xor_exact`).

In addition, in Section 2.4 (lines 555–562), the upper bound on $|A(1, 2, 3)|$ is established here
by counting cycle edges of the two complementary colors along a Dirac Hamilton cycle and applying
$d_\chi(H) < m$, matching the color-counting method of lines 591–608. See
`README.md#formalization-notes` for full details.
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Finset Function SimpleGraph

/-! ### 1. Near-Emptiness Subadditivity, High-Degree Bounds, and Rounding Helpers -/

section NearEmptyAndRounding

private lemma mem_sym2Map_subtype {V : Type*} {p : V → Prop} {e' : Sym2 (Subtype p)}
    {z : Subtype p} (hz : z ∈ e') :
    (z : V) ∈ (Function.Embedding.subtype p).sym2Map e' := by
  induction e' using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

private lemma hasMatchingOfSize_coe_iff_spanningCoe {V : Type*} {G : SimpleGraph V}
    (F : G.Subgraph) (k : ℕ) :
    F.coe.HasMatchingOfSize k ↔ F.spanningCoe.HasMatchingOfSize k := by
  classical
  rw [SimpleGraph.hasMatchingOfSize_def, SimpleGraph.hasMatchingOfSize_def]
  let sub : F.verts ↪ V := Function.Embedding.subtype _
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.map sub.sym2Map, ⟨?_, ?_⟩, Finset.card_map _⟩
    · intro e he
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b => exact hM.1 he'
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨e₁', he₁', rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨e₂', he₂', rfl⟩
      have hne' : e₁' ≠ e₂' := fun h ↦ hne (congrArg sub.sym2Map h)
      refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      induction e₁' using Sym2.ind with | _ a₁ b₁ =>
      induction e₂' using Sym2.ind with | _ a₂ b₂ =>
      have hv₁' : v ∈ ({sub a₁, sub b₁} : Set V) := by
        simpa [Function.Embedding.sym2Map_apply] using hv₁
      have hv₂' : v ∈ ({sub a₂, sub b₂} : Set V) := by
        simpa [Function.Embedding.sym2Map_apply] using hv₂
      rcases hv₁' with rfl | rfl <;> rcases hv₂' with h₁ | h₂
      · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_left _ _)
          (sub.injective h₁ ▸ Sym2.mem_mk_left _ _)
      · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_left _ _)
          (sub.injective h₂ ▸ Sym2.mem_mk_right _ _)
      · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_right _ _)
          (sub.injective h₁ ▸ Sym2.mem_mk_left _ _)
      · exact Set.disjoint_left.mp (hM.2 he₁' he₂' hne') (Sym2.mem_mk_right _ _)
          (sub.injective h₂ ▸ Sym2.mem_mk_right _ _)
  · rintro ⟨N, hN, rfl⟩
    have hex : ∀ e : N, ∃ e' : Sym2 F.verts, e' ∈ F.coe.edgeSet ∧ sub.sym2Map e' = e.1 := by
      rintro ⟨e, he⟩
      have heF : e ∈ F.edgeSet := hN.1 he
      rw [← F.image_coe_edgeSet_coe] at heF
      rcases heF with ⟨e', he', heq⟩
      exact ⟨e', he', heq⟩
    choose f hf_edge hf_eq using hex
    have hinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext ((hf_eq x).symm.trans ((congrArg sub.sym2Map hxy).trans (hf_eq y)))
    refine ⟨Finset.univ.image f, ⟨?_, ?_⟩, ?_⟩
    · intro e' he'
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he') with ⟨x, -, rfl⟩
      exact hf_edge x
    · intro e₁' he₁' e₂' he₂' hne'
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁') with ⟨x₁, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂') with ⟨x₂, -, rfl⟩
      have hx_ne : x₁.1 ≠ x₂.1 := fun h ↦ hne' (congrArg f (Subtype.ext h))
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have hz₁' : (z : V) ∈ x₁.1 := hf_eq x₁ ▸ mem_sym2Map_subtype hz₁
      have hz₂' : (z : V) ∈ x₂.1 := hf_eq x₂ ▸ mem_sym2Map_subtype hz₂
      exact Set.disjoint_left.mp (hN.2 x₁.2 x₂.2 hx_ne) hz₁' hz₂'
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]

/-- Subadditivity of `IsNearlyEmpty` under subgraph suprema: if `F₁` is `s₁`-nearly empty and `F₂`
is `s₂`-nearly empty, then `F₁ ⊔ F₂` is `(s₁ + s₂)`-nearly empty. -/
theorem isNearlyEmpty_sup {V : Type*} {G : SimpleGraph V} {F₁ F₂ : G.Subgraph} {s₁ s₂ : ℕ}
    (h₁ : IsNearlyEmpty F₁ s₁) (h₂ : IsNearlyEmpty F₂ s₂) :
    IsNearlyEmpty (F₁ ⊔ F₂) (s₁ + s₂) := by
  classical
  rw [isNearlyEmpty_def, hasMatchingOfSize_coe_iff_spanningCoe] at h₁ h₂ ⊢
  rw [SimpleGraph.hasMatchingOfSize_def]
  rintro ⟨M, hM, hcard⟩
  let M₁ := M.filter (· ∈ F₁.edgeSet)
  let M₂ := M.filter (· ∈ F₂.edgeSet)
  have hcov : M = M₁ ∪ M₂ := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter, M₁, M₂]
    refine ⟨fun he ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have he_sup : e ∈ (F₁ ⊔ F₂).edgeSet := hM.1 he
    rw [Subgraph.edgeSet_sup] at he_sup
    exact he_sup.imp (⟨he, ·⟩) (⟨he, ·⟩)
  have hsum : s₁ + s₂ ≤ M₁.card + M₂.card :=
    hcard ▸ hcov ▸ Finset.card_union_le M₁ M₂
  have hM₁ : F₁.spanningCoe.IsMatchingSet (M₁ : Set (Sym2 V)) :=
    ⟨fun _ he ↦ (Finset.mem_filter.mp he).2,
      fun _ he₁ _ he₂ hne ↦ hM.2 (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne⟩
  have hM₂ : F₂.spanningCoe.IsMatchingSet (M₂ : Set (Sym2 V)) :=
    ⟨fun _ he ↦ (Finset.mem_filter.mp he).2,
      fun _ he₁ _ he₂ hne ↦ hM.2 (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne⟩
  rcases le_or_gt s₁ M₁.card with hle₁ | _
  · exact h₁ (SimpleGraph.HasMatchingOfSize.mono_size ⟨M₁, hM₁, rfl⟩ hle₁)
  · exact h₂ (SimpleGraph.HasMatchingOfSize.mono_size ⟨M₂, hM₂, rfl⟩ (by omega))

/-- In any `t`-nearly empty subgraph `F` of a finite graph `G`, every vertex subset `S` whose
elements each have at least `2 * t` neighbors in `F` has cardinality strictly less than `2 * t`. -/
theorem ncard_lt_two_mul_of_isNearlyEmpty {V : Type*} [Finite V] {G : SimpleGraph V}
    {F : G.Subgraph} {t : ℕ} (hF : IsNearlyEmpty F t)
    {S : Set V} (hdeg : ∀ v ∈ S, 2 * t ≤ (F.neighborSet v).ncard) :
    S.ncard < 2 * t := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [isNearlyEmpty_def, hasMatchingOfSize_coe_iff_spanningCoe] at hF
  obtain ⟨M, hM, hcard⟩ := F.spanningCoe.exists_isMatchingSet_card_eq_maxMatchingSize
  have hind := SimpleGraph.isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hcard
  have hM_lt : M.card < t := by
    by_contra! hge; exact hF (SimpleGraph.HasMatchingOfSize.mono_size ⟨M, hM, rfl⟩ hge)
  let W : Set V := (SimpleGraph.edgeMatchingVerts M : Set V)
  have hW_card : W.ncard < 2 * t := by rw [Set.ncard_coe_finset, hM.card_edgeMatchingVerts]; omega
  by_contra! hS_ge
  obtain ⟨v, hvS, hvW⟩ := Set.not_subset.mp fun hsub : S ⊆ W ↦ by
    have := Set.ncard_le_ncard hsub (Set.toFinite W); omega
  have hv_deg := hdeg v hvS
  obtain ⟨w, hwN, hwW⟩ := Set.not_subset.mp fun hsub : F.neighborSet v ⊆ W ↦ by
    have := Set.ncard_le_ncard hsub (Set.toFinite W); omega
  have hadj : F.spanningCoe.Adj v w := hwN
  exact hind hvW hwW hadj.ne hadj

private lemma nat_eq_of_abs_cast_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  rcases eq_floor_or_ceil_of_abs_sub_lt_one (Nat.cast_nonneg b) h with rfl | rfl <;> simp

private lemma sub_min_le_of_abs_lt_one_of_gt {t c e : ℕ} {x : ℝ}
    (ht : |(t : ℝ) - x| < 1) (hc : x - (e : ℝ) < (c : ℝ)) : t - min t c ≤ e := by
  have hlt_R : (t : ℝ) < ((c + e + 1 : ℕ) : ℝ) := by push_cast; linarith [(abs_lt.mp ht).2]
  have := Nat.cast_lt.mp hlt_R; omega

private lemma card_pos_of_lt_mul_card {r m n : ℕ} (hm : 1 ≤ m)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (r : ℝ) ^ 2 * (n : ℝ)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simp only [CharP.cast_eq_zero, mul_zero] at hm_lt; linarith
  · exact hpos

private lemma exists_isHamiltonCycle_of_card_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hn_pos : 0 < Fintype.card V)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  have hlt : G.minDegree < Fintype.card V := G.minDegree_lt_card
  have hmin := card_add_le_two_mul_minDegree hdeg
  have hrm : 48 ≤ 12 * r ^ 2 * m := by nlinarith
  have hHam : G.IsHamiltonian := SimpleGraph.isHamiltonian_of_dirac (by omega) fun v ↦ by
    have := G.minDegree_le_degree v; omega
  obtain ⟨v₀, p₀, hp₀⟩ := hHam (by omega)
  exact ⟨p₀.toSubgraph, IsHamiltonCycle.of_isHamiltonianCycle hp₀⟩

private lemma exists_isHamiltonCycle_of_minDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H := by
  have hcard := twelve_mul_sq_add_two_le_card hr hm hdeg
  exact exists_isHamiltonCycle_of_card_pos hr hm (by omega) hdeg

private lemma exists_other_two_fin3 (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  exacts [⟨1, 2, by decide, by decide, by decide⟩, ⟨2, 0, by decide, by decide, by decide⟩,
    ⟨0, 1, by decide, by decide, by decide⟩]

private lemma eq_of_fin3_triple {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin 3) : x = i ∨ x = j ∨ x = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> first | contradiction | decide

private lemma ncard_univ_sdiff_add {V : Type*} [Fintype V] (S : Set V) :
    S.ncard + (Set.univ \ S).ncard = Fintype.card V := by
  have hunion : S ∪ (Set.univ \ S) = Set.univ := by
    rw [← Set.compl_eq_univ_sdiff, Set.union_compl_self]
  calc S.ncard + (Set.univ \ S).ncard
      = (S ∪ (Set.univ \ S)).ncard :=
          (Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _)).symm
    _ = (Set.univ : Set V).ncard := by rw [hunion]
    _ = Fintype.card V := (Set.ncard_univ V).trans Nat.card_eq_fintype_card

private lemma disjoint_edgeSet_labelGraph {V K : Type*} {G : SimpleGraph V}
    (χ : G.EdgeLabeling K) (H : G.Subgraph) {j k : K} (hjk : j ≠ k) :
    Disjoint (H.edgeSet ∩ (χ.labelGraph j).edgeSet) (H.edgeSet ∩ (χ.labelGraph k).edgeSet) := by
  refine Set.disjoint_left.mpr fun e ⟨_, hej⟩ ⟨_, hek⟩ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  exact (χ.pairwise_disjoint_labelGraph hjk).le_bot ⟨hej, hek⟩

private lemma ncard_le_two_mul_add_two_mul_of_subset_incident {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} {H : G.Subgraph} (hH : IsHamiltonCycle G H)
    {E : Set (Sym2 V)} {A B : Set V}
    (hsub : E ⊆ (H.edgeSet ∩ {e | ∃ v ∈ A, v ∈ e}) ∪ (H.edgeSet ∩ {e | ∃ v ∈ B, v ∈ e})) :
    E.ncard ≤ 2 * A.ncard + 2 * B.ncard :=
  (Set.ncard_le_ncard hsub (Set.toFinite _)).trans <|
    (Set.ncard_union_le _ _).trans <|
      Nat.add_le_add (hH.ncard_edgeSet_incident_le A) (hH.ncard_edgeSet_incident_le B)

end NearEmptyAndRounding

/-! ### 2. Part-Size Bounds and Stability in the Tripartite `A`-Case (`r = 3`) -/

section TripartiteACase

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma abs_ncard_APart_sub_lt_of_cycle {m : ℕ} (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 30 * m)
    (hcov : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1)
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) (hHb : colorBias χ H < (m : ℝ)) (i : Fin 3) :
    |((APart χ U i).ncard : ℝ) - (Fintype.card V : ℝ) / 3| < 31 * (m : ℝ) := by
  have hdeg3 : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ) := by
    linarith
  have hU3 : (Set.univ \ U).ncard ≤ 10 * 3 * m := by omega
  obtain ⟨j, k, hij, hik, hjk⟩ := exists_other_two_fin3 i
  let V₀ : Set V := Set.univ \ U
  let Aᵢ : Set V := APart χ U i
  let Ej : Set (Sym2 V) := H.edgeSet ∩ (χ.labelGraph j).edgeSet
  let Ek : Set (Sym2 V) := H.edgeSet ∩ (χ.labelGraph k).edgeSet
  have hEjk_card : (Ej ∪ Ek).ncard = colorEdgeCount χ H j + colorEdgeCount χ H k := by
    rw [Set.ncard_union_eq (disjoint_edgeSet_labelGraph χ H hjk) (Set.toFinite _) (Set.toFinite _),
      colorEdgeCount_def, colorEdgeCount_def]
  have hunion_A : (⋃ a : Fin 3, APart χ U a) = U := iUnion_APart_eq hcov
  have hcross_sub : H.edgeSet ∩ (bipartiteSubgraph G Aᵢ (Aᵢ ∪ V₀)ᶜ).edgeSet ⊆ Ej ∪ Ek := by
    intro e ⟨heH, heB⟩
    induction e using Sym2.ind with | _ u w =>
    have hHuw : H.Adj u w := heH
    have hadj : G.Adj u w := hHuw.adj_sub
    have hmem_jk : ∀ {x y : V}, x ∈ Aᵢ → y ∈ (Aᵢ ∪ V₀)ᶜ → (hxy : G.Adj x y) →
        χ.get x y hxy = j ∨ χ.get x y hxy = k := fun {_ y} hx hy hxy ↦ by
      have hyU : y ∈ U := by by_contra h; exact hy (Or.inr ⟨Set.mem_univ y, h⟩)
      obtain ⟨a, hya⟩ := Set.mem_iUnion.mp (hunion_A.symm ▸ hyU)
      rcases eq_of_fin3_triple hij hik hjk a with rfl | rfl | rfl
      · exact (hy (Or.inl hya)).elim
      · exact Or.inr (APart_adj_color χ U hij hik hjk hx hya hxy)
      · exact Or.inl (APart_adj_color χ U hik hij hjk.symm hx hya hxy)
    rcases (bipartiteSubgraph_adj.mp heB).2 with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact (hmem_jk hu hw hadj).imp
        (fun hc ↦ mem_edgeSet_inter_labelGraph_iff.mpr ⟨hHuw, hc⟩)
        (fun hc ↦ mem_edgeSet_inter_labelGraph_iff.mpr ⟨hHuw, hc⟩)
    · exact (hmem_jk hw hu hadj.symm).imp
        (fun hc ↦ mem_edgeSet_inter_labelGraph_iff.mpr
          ⟨hHuw, (χ.get_comm u w hadj.symm).symm.trans hc⟩)
        (fun hc ↦ mem_edgeSet_inter_labelGraph_iff.mpr
          ⟨hHuw, (χ.get_comm u w hadj.symm).symm.trans hc⟩)
  have hup : 2 * Aᵢ.ncard ≤ colorEdgeCount χ H j + colorEdgeCount χ H k + 2 * V₀.ncard :=
    (hH.two_mul_ncard_le_cross_edges_add (isIndepSet_APart hm hdeg3 hU3 i) V₀).trans <|
      hEjk_card ▸ Nat.add_le_add_right (Set.ncard_le_ncard hcross_sub (Set.toFinite _)) _
  have hlow : colorEdgeCount χ H j + colorEdgeCount χ H k ≤ 2 * Aᵢ.ncard + 2 * V₀.ncard := by
    rw [← hEjk_card]
    refine ncard_le_two_mul_add_two_mul_of_subset_incident hH fun e he ↦ ?_
    induction e using Sym2.ind with | _ u w =>
    by_cases huV₀ : u ∈ V₀
    · exact Or.inr ⟨he.elim And.left And.left, u, huV₀, Sym2.mem_mk_left u w⟩
    · by_cases hwV₀ : w ∈ V₀
      · exact Or.inr ⟨he.elim And.left And.left, w, hwV₀, Sym2.mem_mk_right u w⟩
      · have huU : u ∈ U := by by_contra h; exact huV₀ ⟨Set.mem_univ u, h⟩
        have hwU : w ∈ U := by by_contra h; exact hwV₀ ⟨Set.mem_univ w, h⟩
        rcases he with hej | hek
        · obtain ⟨hHuw, hcol⟩ := mem_edgeSet_inter_labelGraph_iff.mp hej
          rcases (APart_adj_color_eq_iff hm hdeg3 hU3 hcov hik hij hjk.symm huU hwU
              hHuw.adj_sub).mp hcol with ⟨huA, -⟩ | ⟨-, hwA⟩
          · exact Or.inl ⟨hHuw, u, huA, Sym2.mem_mk_left u w⟩
          · exact Or.inl ⟨hHuw, w, hwA, Sym2.mem_mk_right u w⟩
        · obtain ⟨hHuw, hcol⟩ := mem_edgeSet_inter_labelGraph_iff.mp hek
          rcases (APart_adj_color_eq_iff hm hdeg3 hU3 hcov hij hik hjk huU hwU
              hHuw.adj_sub).mp hcol with ⟨huA, -⟩ | ⟨-, hwA⟩
          · exact Or.inl ⟨hHuw, u, huA, Sym2.mem_mk_left u w⟩
          · exact Or.inl ⟨hHuw, w, hwA, Sym2.mem_mk_right u w⟩
  have hbj := abs_lt.mp (colorBias_lt_iff.mp hHb j)
  have hbk := abs_lt.mp (colorBias_lt_iff.mp hHb k)
  have hup_R : 2 * (Aᵢ.ncard : ℝ) ≤
      (colorEdgeCount χ H j : ℝ) + (colorEdgeCount χ H k : ℝ) + 2 * (V₀.ncard : ℝ) := by
    exact_mod_cast hup
  have hlow_R : (colorEdgeCount χ H j : ℝ) + (colorEdgeCount χ H k : ℝ) ≤
      2 * (Aᵢ.ncard : ℝ) + 2 * (V₀.ncard : ℝ) := by exact_mod_cast hlow
  have hU_R : (V₀.ncard : ℝ) ≤ 30 * (m : ℝ) := by exact_mod_cast hU
  rw [abs_lt]; constructor <;> linarith [hbj.1, hbj.2, hbk.1, hbk.2]

/-- **Part-size bound in the tripartite `A`-case.** When `U` decomposes into
`A(0, 1, 2) ∪ A(1, 2, 0) ∪ A(2, 0, 1)` with `|V \ U| ≤ 30 m` and every Hamilton cycle of `G` has
color-bias `< m`, each core part `APart χ U i` satisfies `| |APart χ U i| - |V| / 3 | < 31 m`. -/
theorem abs_ncard_APart_sub_lt {m : ℕ} (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 30 * m)
    (hcov : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1) (i : Fin 3) :
    |((APart χ U i).ncard : ℝ) - (Fintype.card V : ℝ) / 3| < 31 * (m : ℝ) := by
  have hr : 2 ≤ 3 := by omega
  obtain ⟨H, hH⟩ := exists_isHamiltonCycle_of_minDegree_ge (G := G) hr hm (by linarith)
  exact abs_ncard_APart_sub_lt_of_cycle hm hdeg hU hcov hH (hbias H hH) i

private lemma hasSymmetricTripartiteStability_of_typeA_cycle {m : ℕ} (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 30 * m)
    (hcov : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1)
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) (hHb : colorBias χ H < (m : ℝ)) :
    HasSymmetricTripartiteStability G χ (900 * m) := by
  have hdeg3 : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ) := by
    linarith
  have hU3 : (Set.univ \ U).ncard ≤ 10 * 3 * m := by omega
  let x : Fin 3 → ℝ := fun _ ↦ (Fintype.card V : ℝ) / 3
  have hx_nonneg : ∀ i : Fin 3, 0 ≤ x i := fun _ ↦ by dsimp [x]; positivity
  have hx_sum : ∑ i : Fin 3, x i = (Fintype.card V : ℝ) := by simp [x]; ring
  obtain ⟨t, ht_sum, -, ht_abs, -⟩ := exists_nat_targets_near_reals hx_nonneg hx_sum
  obtain ⟨P, hP_part, hP_card, hP_diff, -⟩ :=
    exists_isIndexedPartition_of_disjoint_cores (pairwise_disjoint_APart χ U) ht_sum
  have hW_le : ∀ i : Fin 3, (P i \ APart χ U i).ncard ≤ 31 * m := fun i ↦ by
    have habs_i := abs_ncard_APart_sub_lt_of_cycle hm hdeg hU hcov hH hHb i
    rw [hP_diff i]
    exact sub_min_le_of_abs_lt_one_of_gt (ht_abs i)
      (by dsimp [x]; push_cast; linarith [(abs_lt.mp habs_i).1])
  rw [hasSymmetricTripartiteStability_def]
  refine ⟨P, hP_part, fun i ↦ by simpa [hP_card i, x] using ht_abs i, fun i ↦ ?_,
    fun i j k hij hik hjk ↦ ?_⟩
  · refine isNearlyEmpty_of_vertexCover (Set.toFinite (P i \ APart χ U i)) (fun u v hadj ↦ ?_)
      (by have := hW_le i; omega)
    rw [inducedSubgraph_adj] at hadj; by_contra! hnot
    have huA : u ∈ APart χ U i := by by_contra h; exact hnot.1 ⟨hadj.1, h⟩
    have hvA : v ∈ APart χ U i := by by_contra h; exact hnot.2 ⟨hadj.2.1, h⟩
    exact isIndepSet_APart hm hdeg3 hU3 i huA hvA hadj.2.2.ne hadj.2.2
  · refine isNearlyMonochromatic_of_vertexCover
      (Set.toFinite ((P i \ APart χ U i) ∪ (P j \ APart χ U j))) (fun u v hadj hne ↦ ?_)
      (by have := hW_le i; have := hW_le j; have := Set.ncard_union_le (P i \ APart χ U i)
            (P j \ APart χ U j); omega)
    rw [bipartiteSubgraph_adj] at hadj; by_contra! hnot
    rcases hadj.2 with ⟨huP, hvP⟩ | ⟨huP, hvP⟩
    · have huA : u ∈ APart χ U i := by by_contra h; exact hnot.1 (Or.inl ⟨huP, h⟩)
      have hvA : v ∈ APart χ U j := by by_contra h; exact hnot.2 (Or.inr ⟨hvP, h⟩)
      exact hne hadj.1 (APart_adj_color χ U hij hik hjk huA hvA hadj.1)
    · have huA : u ∈ APart χ U j := by by_contra h; exact hnot.1 (Or.inr ⟨huP, h⟩)
      have hvA : v ∈ APart χ U i := by by_contra h; exact hnot.2 (Or.inl ⟨hvP, h⟩)
      exact hne hadj.1 (APart_adj_color χ U hij.symm hjk hik huA hvA hadj.1)

/-- **Symmetric tripartite stability in the `typeA` branch (`r = 3`).** If `U ⊆ V` deletes at most
`30 m` vertices, `G.induce U` decomposes into `A(0, 1, 2) ∪ A(1, 2, 0) ∪ A(2, 0, 1)`, and every
Hamilton cycle of `G` has color-bias `< m`, then `(G, χ)` satisfies
`HasSymmetricTripartiteStability G χ (900 * m)`. -/
theorem hasSymmetricTripartiteStability_of_typeA_cover {m : ℕ} (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin 3)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 30 * m)
    (hcov : (Set.univ : Set U) = typeA (inducedColoring χ U) 0 1 2 ∪
      typeA (inducedColoring χ U) 1 2 0 ∪ typeA (inducedColoring χ U) 2 0 1) :
    HasSymmetricTripartiteStability G χ (900 * m) := by
  have hr : 2 ≤ 3 := by omega
  obtain ⟨H, hH⟩ := exists_isHamiltonCycle_of_minDegree_ge (G := G) hr hm (by linarith)
  exact hasSymmetricTripartiteStability_of_typeA_cycle hm hdeg hU hcov hH (hbias H hH)

end TripartiteACase

/-! ### 3. Part-Size Bounds and Stability in the Dominant-Color `B/C`-Case (`r ≥ 2`) -/

section DominantColorBCCase

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma abs_ncard_BCPart_ne_sub_lt_of_cycle {r m : ℕ} [NeZero r] (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) {k ℓ : Fin r}
    (hℓk : ℓ ≠ k) (hcov : (Set.univ : Set U) =
      (⋃ (i : Fin r) (_ : i ≠ k), typeB (inducedColoring χ U) i k) ∪ typeC (inducedColoring χ U) k)
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) (hHb : colorBias χ H < (m : ℝ)) :
    |((BCPart χ U k ℓ).ncard : ℝ) - (Fintype.card V : ℝ) / (2 * (r : ℝ))| <
      11 * (r : ℝ) * (m : ℝ) := by
  let V₀ : Set V := Set.univ \ U
  let Bℓ : Set V := BCPart χ U k ℓ
  have hBℓ_indep : G.IsIndepSet Bℓ := fun u hu w hw hne hadj ↦
    isIndepSet_iUnion_BCPart_ne hr hm hdeg hU k
      (Set.mem_iUnion₂.mpr ⟨ℓ, hℓk, hu⟩) (Set.mem_iUnion₂.mpr ⟨ℓ, hℓk, hw⟩) hne hadj
  have hcross_sub : H.edgeSet ∩ (bipartiteSubgraph G Bℓ (Bℓ ∪ V₀)ᶜ).edgeSet ⊆
      H.edgeSet ∩ (χ.labelGraph ℓ).edgeSet := by
    intro e ⟨heH, heB⟩
    induction e using Sym2.ind with | _ u w =>
    have hHuw : H.Adj u w := heH
    have hadj : G.Adj u w := hHuw.adj_sub
    rcases (bipartiteSubgraph_adj.mp heB).2 with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · have hwU : w ∈ U := by by_contra h; exact hw (Or.inr ⟨Set.mem_univ w, h⟩)
      exact mem_edgeSet_inter_labelGraph_iff.mpr
        ⟨hHuw, BCPart_ne_adj_mem_color χ U hℓk hu hwU hadj⟩
    · have huU : u ∈ U := by by_contra h; exact hu (Or.inr ⟨Set.mem_univ u, h⟩)
      exact mem_edgeSet_inter_labelGraph_iff.mpr
        ⟨hHuw, (χ.get_comm u w hadj.symm).symm.trans
          (BCPart_ne_adj_mem_color χ U hℓk hw huU hadj.symm)⟩
  have hup : 2 * Bℓ.ncard ≤ colorEdgeCount χ H ℓ + 2 * V₀.ncard :=
    (hH.two_mul_ncard_le_cross_edges_add hBℓ_indep V₀).trans <|
      colorEdgeCount_def χ H ℓ ▸
        Nat.add_le_add_right (Set.ncard_le_ncard hcross_sub (Set.toFinite _)) _
  have hlow : colorEdgeCount χ H ℓ ≤ 2 * Bℓ.ncard + 2 * V₀.ncard := by
    rw [colorEdgeCount_def]
    refine ncard_le_two_mul_add_two_mul_of_subset_incident hH fun e he ↦ ?_
    induction e using Sym2.ind with | _ u w =>
    obtain ⟨hHuw, hcol⟩ := mem_edgeSet_inter_labelGraph_iff.mp he
    by_cases huV₀ : u ∈ V₀
    · exact Or.inr ⟨hHuw, u, huV₀, Sym2.mem_mk_left u w⟩
    · by_cases hwV₀ : w ∈ V₀
      · exact Or.inr ⟨hHuw, w, hwV₀, Sym2.mem_mk_right u w⟩
      · have huU : u ∈ U := by by_contra h; exact huV₀ ⟨Set.mem_univ u, h⟩
        have hwU : w ∈ U := by by_contra h; exact hwV₀ ⟨Set.mem_univ w, h⟩
        rcases (BCPart_adj_color_eq_iff hr hm hdeg hU hgood hℓk hcov huU hwU
            hHuw.adj_sub).mp hcol with ⟨huB, -⟩ | ⟨-, hwB⟩
        · exact Or.inl ⟨hHuw, u, huB, Sym2.mem_mk_left u w⟩
        · exact Or.inl ⟨hHuw, w, hwB, Sym2.mem_mk_right u w⟩
  have hbℓ := abs_lt.mp (colorBias_lt_iff.mp hHb ℓ)
  have hup_R : 2 * (Bℓ.ncard : ℝ) ≤ (colorEdgeCount χ H ℓ : ℝ) + 2 * (V₀.ncard : ℝ) := by
    exact_mod_cast hup
  have hlow_R : (colorEdgeCount χ H ℓ : ℝ) ≤ 2 * (Bℓ.ncard : ℝ) + 2 * (V₀.ncard : ℝ) := by
    exact_mod_cast hlow
  have hU_R : (V₀.ncard : ℝ) ≤ 10 * (r : ℝ) * (m : ℝ) := by exact_mod_cast hU
  have hdiv2 : (Fintype.card V : ℝ) / (r : ℝ) =
      2 * ((Fintype.card V : ℝ) / (2 * (r : ℝ))) := by ring
  have hr_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrm : (m : ℝ) ≤ 2 * (r : ℝ) * (m : ℝ) := by nlinarith
  rw [abs_lt]; constructor <;> linarith [hbℓ.1, hbℓ.2]

/-- **Non-dominant part-size bound in the `B/C`-case.** For every non-dominant color `ℓ ≠ k`,
`| |BCPart χ U k ℓ| - |V| / (2 r) | < 11 r m`. -/
theorem abs_ncard_BCPart_ne_sub_lt {r m : ℕ} [NeZero r] (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) {k ℓ : Fin r}
    (hℓk : ℓ ≠ k) (hcov : (Set.univ : Set U) =
      (⋃ (i : Fin r) (_ : i ≠ k), typeB (inducedColoring χ U) i k) ∪
        typeC (inducedColoring χ U) k) :
    |((BCPart χ U k ℓ).ncard : ℝ) - (Fintype.card V : ℝ) / (2 * (r : ℝ))| <
      11 * (r : ℝ) * (m : ℝ) := by
  obtain ⟨H, hH⟩ := exists_isHamiltonCycle_of_minDegree_ge hr hm hdeg
  exact abs_ncard_BCPart_ne_sub_lt_of_cycle hr hm hdeg hU hgood hℓk hcov hH (hbias H hH)

private lemma abs_ncard_BCPart_self_sub_lt_of_cycle {r m : ℕ} [NeZero r] (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) {k : Fin r}
    (hcov : (Set.univ : Set U) =
      (⋃ (i : Fin r) (_ : i ≠ k), typeB (inducedColoring χ U) i k) ∪ typeC (inducedColoring χ U) k)
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) (hHb : colorBias χ H < (m : ℝ)) :
    |((BCPart χ U k k).ncard : ℝ) -
        ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 11 * (r : ℝ) ^ 2 * (m : ℝ) := by
  classical
  have hdisj := pairwise_disjoint_BCPart (χ := χ) hr hm hdeg hU k
  have hunion := iUnion_BCPart_eq hcov
  have hsum_U : ∑ i : Fin r, (BCPart χ U k i).ncard = U.ncard := by
    let F (i : Fin r) : Finset V := (BCPart χ U k i).toFinset
    have hpdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint F :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
        Set.disjoint_left.mp (hdisj hne) (Set.mem_toFinset.mp hxi) (Set.mem_toFinset.mp hxj)
    have hbiU : Finset.univ.biUnion F = U.toFinset := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset, F]
      rw [← Set.mem_iUnion, hunion]
    rw [Finset.sum_congr rfl fun i _ ↦ Set.ncard_eq_toFinset_card' _,
      ← Finset.card_biUnion hpdisj, hbiU, ← Set.ncard_eq_toFinset_card']
  have htotal : (BCPart χ U k k).ncard +
      (∑ ℓ ∈ Finset.univ.erase k, (BCPart χ U k ℓ).ncard) +
      (Set.univ \ U).ncard = Fintype.card V := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ (BCPart χ U k i).ncard) (Finset.mem_univ k),
      hsum_U]
    exact ncard_univ_sdiff_add U
  have htotal_R : ((BCPart χ U k k).ncard : ℝ) +
      (∑ ℓ ∈ Finset.univ.erase k, ((BCPart χ U k ℓ).ncard : ℝ)) +
      ((Set.univ \ U).ncard : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast htotal
  have herase_card : ((Finset.univ.erase k).card : ℝ) = (r : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  let bnd (sgn : ℝ) : ℝ := (Fintype.card V : ℝ) / (2 * (r : ℝ)) + sgn * (11 * (r : ℝ) * (m : ℝ))
  have hsum_upper :
      (∑ ℓ ∈ Finset.univ.erase k, ((BCPart χ U k ℓ).ncard : ℝ)) ≤ ((r : ℝ) - 1) * bnd 1 := by
    calc (∑ ℓ ∈ Finset.univ.erase k, ((BCPart χ U k ℓ).ncard : ℝ))
        ≤ ∑ _ℓ ∈ Finset.univ.erase k, bnd 1 := Finset.sum_le_sum fun ℓ hℓ ↦ by
          have h := abs_ncard_BCPart_ne_sub_lt_of_cycle hr hm hdeg hU hgood
            (Finset.ne_of_mem_erase hℓ) hcov hH hHb
          dsimp [bnd]; linarith [(abs_lt.mp h).2]
      _ = ((r : ℝ) - 1) * bnd 1 := by rw [Finset.sum_const, nsmul_eq_mul, herase_card]
  have hsum_lower :
      ((r : ℝ) - 1) * bnd (-1) ≤ ∑ ℓ ∈ Finset.univ.erase k, ((BCPart χ U k ℓ).ncard : ℝ) := by
    calc ((r : ℝ) - 1) * bnd (-1)
        = ∑ _ℓ ∈ Finset.univ.erase k, bnd (-1) := by
          rw [Finset.sum_const, nsmul_eq_mul, herase_card]
      _ ≤ ∑ ℓ ∈ Finset.univ.erase k, ((BCPart χ U k ℓ).ncard : ℝ) := Finset.sum_le_sum fun ℓ hℓ ↦ by
          have h := abs_ncard_BCPart_ne_sub_lt_of_cycle hr hm hdeg hU hgood
            (Finset.ne_of_mem_erase hℓ) hcov hH hHb
          dsimp [bnd]; linarith [(abs_lt.mp h).1]
  have halg : (Fintype.card V : ℝ) - ((r : ℝ) - 1) * ((Fintype.card V : ℝ) / (2 * (r : ℝ))) =
      ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ)) := by
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r); field_simp; ring
  have hU_R : ((Set.univ \ U).ncard : ℝ) ≤ 10 * (r : ℝ) * (m : ℝ) := by exact_mod_cast hU
  have hU_nn : (0 : ℝ) ≤ ((Set.univ \ U).ncard : ℝ) := Nat.cast_nonneg _
  have hr_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  dsimp only [bnd] at hsum_upper hsum_lower
  rw [abs_lt]; constructor <;> nlinarith

/-- **Dominant part-size bound in the `B/C`-case.** The dominant core `BCPart χ U k k` (`C(k)`)
satisfies `| |BCPart χ U k k| - (r + 1) |V| / (2 r) | < 11 r² m`. -/
theorem abs_ncard_BCPart_self_sub_lt {r m : ℕ} [NeZero r] (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) {k : Fin r}
    (hcov : (Set.univ : Set U) =
      (⋃ (i : Fin r) (_ : i ≠ k), typeB (inducedColoring χ U) i k) ∪
        typeC (inducedColoring χ U) k) :
    |((BCPart χ U k k).ncard : ℝ) -
        ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ))| < 11 * (r : ℝ) ^ 2 * (m : ℝ) := by
  obtain ⟨H, hH⟩ := exists_isHamiltonCycle_of_minDegree_ge hr hm hdeg
  exact abs_ncard_BCPart_self_sub_lt_of_cycle hr hm hdeg hU hgood hcov hH (hbias H hH)

private lemma hasDominantColorStability_of_typeBC_cycle {r m : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hm : 1 ≤ m) {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) {k : Fin r}
    (hcov : (Set.univ : Set U) =
      (⋃ (i : Fin r) (_ : i ≠ k), typeB (inducedColoring χ U) i k) ∪ typeC (inducedColoring χ U) k)
    {H : G.Subgraph} (hH : IsHamiltonCycle G H) (hHb : colorBias χ H < (m : ℝ)) :
    HasDominantColorStability G χ (100 * r ^ 2 * m) := by
  classical
  let x : Fin r → ℝ := fun i ↦
    if i = k then ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ))
    else (Fintype.card V : ℝ) / (2 * (r : ℝ))
  have hx_nonneg : ∀ i : Fin r, 0 ≤ x i := fun i ↦ by dsimp [x]; split_ifs <;> positivity
  have hx_sum : ∑ i : Fin r, x i = (Fintype.card V : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have herase : ∀ i ∈ Finset.univ.erase k, x i = (Fintype.card V : ℝ) / (2 * (r : ℝ)) :=
      fun i hi ↦ by simp [x, Finset.ne_of_mem_erase hi]
    rw [Finset.sum_congr rfl herase, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
    simp only [x, ↓reduceIte]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r); field_simp; ring
  obtain ⟨t, ht_sum, -, ht_abs, -⟩ := exists_nat_targets_near_reals hx_nonneg hx_sum
  obtain ⟨P, hP_part, hP_card, hP_diff, -⟩ :=
    exists_isIndexedPartition_of_disjoint_cores
      (pairwise_disjoint_BCPart (χ := χ) hr hm hdeg hU k) ht_sum
  have hWk_le : (P k \ BCPart χ U k k).ncard ≤ 11 * r ^ 2 * m := by
    have habs_k := abs_ncard_BCPart_self_sub_lt_of_cycle hr hm hdeg hU hgood hcov hH hHb
    rw [hP_diff k]
    exact sub_min_le_of_abs_lt_one_of_gt (ht_abs k)
      (by simp only [x, ↓reduceIte]; push_cast; linarith [(abs_lt.mp habs_k).1])
  have hWi_le : ∀ i : Fin r, i ≠ k → (P i \ BCPart χ U k i).ncard ≤ 11 * r * m := fun i hik ↦ by
    have habs_i := abs_ncard_BCPart_ne_sub_lt_of_cycle hr hm hdeg hU hgood hik hcov hH hHb
    rw [hP_diff i]
    exact sub_min_le_of_abs_lt_one_of_gt (ht_abs i)
      (by simp only [x, hik, ↓reduceIte]; push_cast; linarith [(abs_lt.mp habs_i).1])
  have hpos_r2m : 0 < r ^ 2 * m := by positivity
  rw [hasDominantColorStability_def]
  refine ⟨k, P, hP_part, by simpa [hP_card k, x] using ht_abs k,
    fun i hik ↦ by simpa [hP_card i, x, hik] using ht_abs i, ?_, fun i hik ↦ ?_, ?_⟩
  · refine isNearlyMonochromatic_of_vertexCover (Set.toFinite (P k \ BCPart χ U k k))
      (fun u v hadj hne ↦ ?_) (by nlinarith)
    rw [inducedSubgraph_adj] at hadj; by_contra! hnot
    have huC : u ∈ BCPart χ U k k := by by_contra h; exact hnot.1 ⟨hadj.1, h⟩
    have hvC : v ∈ BCPart χ U k k := by by_contra h; exact hnot.2 ⟨hadj.2.1, h⟩
    exact hne hadj.2.2 (BCPart_self_adj_color hr hm hdeg hU hgood huC hvC hadj.2.2)
  · refine isNearlyMonochromatic_of_vertexCover
      (Set.toFinite ((P i \ BCPart χ U k i) ∪ (P k \ BCPart χ U k k)))
      (fun u v hadj hne ↦ ?_)
      (by have := hWi_le i hik; have := Set.ncard_union_le (P i \ BCPart χ U k i)
            (P k \ BCPart χ U k k); have : r ≤ r ^ 2 := by nlinarith
          nlinarith)
    rw [bipartiteSubgraph_adj] at hadj; by_contra! hnot
    rcases hadj.2 with ⟨huP, hvP⟩ | ⟨huP, hvP⟩
    · have huB : u ∈ BCPart χ U k i := by by_contra h; exact hnot.1 (Or.inl ⟨huP, h⟩)
      have hvC : v ∈ BCPart χ U k k := by by_contra h; exact hnot.2 (Or.inr ⟨hvP, h⟩)
      exact hne hadj.1 (BCPart_ne_adj_self_color χ U hik huB hvC hadj.1)
    · have huC : u ∈ BCPart χ U k k := by by_contra h; exact hnot.1 (Or.inr ⟨huP, h⟩)
      have hvB : v ∈ BCPart χ U k i := by by_contra h; exact hnot.2 (Or.inl ⟨hvP, h⟩)
      exact hne hadj.1 ((χ.get_comm u v hadj.1.symm).symm.trans
        (BCPart_ne_adj_self_color χ U hik hvB huC hadj.1.symm))
  · let W_ne : Set V := ⋃ (i : Fin r) (_ : i ≠ k), (P i \ BCPart χ U k i)
    refine isNearlyEmpty_of_vertexCover (Set.toFinite W_ne) (fun u v hadj ↦ ?_) ?_
    · rw [inducedSubgraph_adj] at hadj; by_contra! hnot
      rcases Set.mem_iUnion₂.mp hadj.1 with ⟨i, hik, huPi⟩
      rcases Set.mem_iUnion₂.mp hadj.2.1 with ⟨j, hjk, hvPj⟩
      have huB : u ∈ BCPart χ U k i := by
        by_contra h; exact hnot.1 (Set.mem_iUnion₂.mpr ⟨i, hik, huPi, h⟩)
      have hvB : v ∈ BCPart χ U k j := by
        by_contra h; exact hnot.2 (Set.mem_iUnion₂.mpr ⟨j, hjk, hvPj, h⟩)
      exact isIndepSet_iUnion_BCPart_ne hr hm hdeg hU k
        (Set.mem_iUnion₂.mpr ⟨i, hik, huB⟩) (Set.mem_iUnion₂.mpr ⟨j, hjk, hvB⟩)
        hadj.2.2.ne hadj.2.2
    · let F (i : Fin r) : Finset V := (P i \ BCPart χ U k i).toFinset
      have hW_sub : W_ne.toFinset ⊆ (Finset.univ.erase k).biUnion F := fun x hx ↦ by
        rcases Set.mem_iUnion₂.mp (Set.mem_toFinset.mp hx) with ⟨i, hik, hxi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩,
          Set.mem_toFinset.mpr hxi⟩
      have hle_sum : W_ne.ncard ≤ 11 * r ^ 2 * m := by
        rw [Set.ncard_eq_toFinset_card' W_ne]
        calc W_ne.toFinset.card
            ≤ ((Finset.univ.erase k).biUnion F).card := Finset.card_le_card hW_sub
          _ ≤ ∑ i ∈ Finset.univ.erase k, (F i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.univ.erase k, (11 * r * m) := Finset.sum_le_sum fun i hi ↦ by
              rw [← Set.ncard_eq_toFinset_card' (P i \ BCPart χ U k i)]
              exact hWi_le i (Finset.ne_of_mem_erase hi)
          _ = (Finset.univ.erase k).card * (11 * r * m) := by simp
          _ ≤ r * (11 * r * m) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
              exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
          _ = 11 * r ^ 2 * m := by ring
      nlinarith

/-- **Dominant-color stability in the `typeB`/`typeC` branch (`r ≥ 2`).** If `U ⊆ V` deletes at most
`10 r m` vertices, `G.induce U` has no bad bowties and decomposes into
`(⋃_{ℓ ≠ k} B(ℓ, k)) ∪ C(k)`, and every Hamilton cycle of `G` has color-bias `< m`, then `(G, χ)`
satisfies `HasDominantColorStability G χ (100 * r ^ 2 * m)`. -/
theorem hasDominantColorStability_of_typeBC_cover {r m : ℕ} [NeZero r] (hr : 2 ≤ r) (hm : 1 ≤ m)
    {χ : G.EdgeLabeling (Fin r)}
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {U : Set V} (hU : (Set.univ \ U).ncard ≤ 10 * r * m)
    (hgood : ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U)) {k : Fin r}
    (hcov : (Set.univ : Set U) =
      (⋃ (i : Fin r) (_ : i ≠ k), typeB (inducedColoring χ U) i k) ∪
        typeC (inducedColoring χ U) k) :
    HasDominantColorStability G χ (100 * r ^ 2 * m) := by
  obtain ⟨H, hH⟩ := exists_isHamiltonCycle_of_minDegree_ge hr hm hdeg
  exact hasDominantColorStability_of_typeBC_cycle hr hm hdeg hU hgood hcov hH (hbias H hH)

end DominantColorBCCase

/-! ### 4. Main Structural Stability Theorems for `r ≠ 3` -/

section MainTheoremNeThree

private lemma exact_dominant_of_hasDominantColorStability {V : Type*} [Fintype V] {r s : ℕ}
    [NeZero r] {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin r)}
    (hdiv : 2 * r ∣ Fintype.card V) (hstab : HasDominantColorStability G χ s) :
    ∃ (k : Fin r) (P : Fin r → Set V), IsIndexedPartition P ∧
      (P k).ncard = (r + 1) * Fintype.card V / (2 * r) ∧
      (∀ i : Fin r, i ≠ k → (P i).ncard = Fintype.card V / (2 * r)) ∧
      IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
      (∀ i : Fin r, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
      IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin r) (_ : i ≠ k), P i)) s := by
  obtain ⟨k, P, hP, hPk_abs, hPi_abs, hPk_mono, hPi_mono, hne_empty⟩ :=
    (hasDominantColorStability_def G χ s).mp hstab
  obtain ⟨q, hq⟩ := hdiv
  have hr_pos : 0 < 2 * r := Nat.mul_pos (by omega) (NeZero.pos r)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hPk_nat : (r + 1) * Fintype.card V / (2 * r) = (r + 1) * q := by
    rw [hq, show (r + 1) * (2 * r * q) = ((r + 1) * q) * (2 * r) by ring]
    exact Nat.mul_div_cancel _ hr_pos
  have hPi_nat : Fintype.card V / (2 * r) = q := by
    rw [hq, mul_comm (2 * r) q]; exact Nat.mul_div_cancel _ hr_pos
  have hPk_R : ((r : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (r : ℝ)) =
      (((r + 1) * q : ℕ) : ℝ) := by rw [hq]; push_cast; field_simp
  have hPi_R : (Fintype.card V : ℝ) / (2 * (r : ℝ)) = (q : ℝ) := by
    rw [hq]; push_cast; field_simp
  refine ⟨k, P, hP, ?_, fun i hik ↦ ?_, hPk_mono, hPi_mono, hne_empty⟩
  · rw [hPk_nat]; exact nat_eq_of_abs_cast_sub_lt_one (hPk_R ▸ hPk_abs)
  · rw [hPi_nat]; exact nat_eq_of_abs_cast_sub_lt_one (hPi_R ▸ hPi_abs i hik)

/-- **Optimal structural stability for `r`-colored Hamilton cycles (`r ≥ 2`, `r ≠ 3`).** If `G` is a
finite graph with minimum degree at least `|V| / 2 + 6 r² m` (`1 ≤ m < 2⁻⁶ r² |V|`,
`s = 100 r² m`) and every Hamilton cycle of `G` has color-bias strictly less than `m` under `χ`,
then `(G, χ)` satisfies dominant-color stability at matching threshold `s`. -/
theorem main_thm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r m s : ℕ} [NeZero r] (hr : 2 ≤ r) (hr3 : r ≠ 3) (hm : 1 ≤ m) (hs : s = 100 * r ^ 2 * m)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (r : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    HasDominantColorStability G χ s := by
  obtain ⟨H, hH⟩ :=
    exists_isHamiltonCycle_of_card_pos hr hm (card_pos_of_lt_mul_card hm hm_lt) hdeg
  obtain ⟨U, hU, hgood⟩ := remove_bad_bowties G hr hm hdeg χ hbias
  obtain ⟨k, hcov⟩ := main_structure_ne_three hr hr3 hm hdeg hbias hU hgood
  rw [hs]
  exact hasDominantColorStability_of_typeBC_cycle hr hm hdeg hU hgood hcov hH (hbias H hH)

/-- Specialization of `main_thm` when `(G.minDegree : ℝ) = |V| / 2 + 6 r² m`. -/
theorem main_thm_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m s : ℕ} [NeZero r] (hr : 2 ≤ r) (hr3 : r ≠ 3)
    (hm : 1 ≤ m) (hs : s = 100 * r ^ 2 * m)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (r : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    HasDominantColorStability G χ s :=
  main_thm G hr hr3 hm hs hm_lt hdeg.symm.le χ hbias

/-- Exact integer-part-size form of `main_thm` when `2 * r ∣ Fintype.card V`. -/
theorem main_thm_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m s : ℕ} [NeZero r] (hr : 2 ≤ r) (hr3 : r ≠ 3)
    (hm : 1 ≤ m) (hs : s = 100 * r ^ 2 * m) (hdiv : 2 * r ∣ Fintype.card V)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (r : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    ∃ (k : Fin r) (P : Fin r → Set V), IsIndexedPartition P ∧
      (P k).ncard = (r + 1) * Fintype.card V / (2 * r) ∧
      (∀ i : Fin r, i ≠ k → (P i).ncard = Fintype.card V / (2 * r)) ∧
      IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
      (∀ i : Fin r, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
      IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin r) (_ : i ≠ k), P i)) s :=
  exact_dominant_of_hasDominantColorStability hdiv (main_thm G hr hr3 hm hs hm_lt hdeg χ hbias)

/-- Exact integer-part-size form of `main_thm_of_eq` when `2 * r ∣ Fintype.card V`. -/
theorem main_thm_exact_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m s : ℕ} [NeZero r] (hr : 2 ≤ r) (hr3 : r ≠ 3)
    (hm : 1 ≤ m) (hs : s = 100 * r ^ 2 * m) (hdiv : 2 * r ∣ Fintype.card V)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (r : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    ∃ (k : Fin r) (P : Fin r → Set V), IsIndexedPartition P ∧
      (P k).ncard = (r + 1) * Fintype.card V / (2 * r) ∧
      (∀ i : Fin r, i ≠ k → (P i).ncard = Fintype.card V / (2 * r)) ∧
      IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
      (∀ i : Fin r, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
      IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin r) (_ : i ≠ k), P i)) s :=
  main_thm_exact G hr hr3 hm hs hdiv hm_lt hdeg.symm.le χ hbias

end MainTheoremNeThree

/-! ### 5. Three-Color Stability Dichotomy, Mutual Exclusivity, and Counterexample -/

section ThreeColorableStability

private lemma exact_tripartite_iff {V : Type*} [Fintype V] {s : ℕ}
    {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin 3)} (hdiv : 6 ∣ Fintype.card V) :
    (∃ P : Fin 3 → Set V, IsIndexedPartition P ∧
      (∀ i : Fin 3, (P i).ncard = Fintype.card V / 3) ∧
      (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k)) ↔
    HasSymmetricTripartiteStability G χ s := by
  obtain ⟨q, hq⟩ := hdiv
  have hdiv3_nat : Fintype.card V / 3 = 2 * q := by omega
  have hdiv3_R : (Fintype.card V : ℝ) / 3 = ((2 * q : ℕ) : ℝ) := by rw [hq]; push_cast; ring
  rw [hasSymmetricTripartiteStability_def]
  refine ⟨fun ⟨P, hP, hPi, hE, hM⟩ ↦ ⟨P, hP, fun i ↦ ?_, hE, hM⟩,
    fun ⟨P, hP, hPi, hE, hM⟩ ↦ ⟨P, hP, fun i ↦ ?_, hE, hM⟩⟩
  · rw [hPi i, hdiv3_nat, hdiv3_R, sub_self, abs_zero]; exact zero_lt_one
  · rw [hdiv3_nat]; exact nat_eq_of_abs_cast_sub_lt_one (hdiv3_R ▸ hPi i)

private lemma exact_dominant3_iff {V : Type*} [Fintype V] {s : ℕ}
    {G : SimpleGraph V} {χ : G.EdgeLabeling (Fin 3)} (hdiv : 6 ∣ Fintype.card V) :
    (∃ (k : Fin 3) (P : Fin 3 → Set V), IsIndexedPartition P ∧
      (P k).ncard = 2 * Fintype.card V / 3 ∧
      (∀ i : Fin 3, i ≠ k → (P i).ncard = Fintype.card V / 6) ∧
      IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
      (∀ i : Fin 3, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
      IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin 3) (_ : i ≠ k), P i)) s) ↔
    HasDominantColorStability G χ s := by
  refine ⟨?_, fun hstab ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hdiv
    rintro ⟨k, P, hP, hPk, hPi, hMk, hMi, hE⟩
    rw [hasDominantColorStability_def]
    refine ⟨k, P, hP, ?_, fun i hik ↦ ?_, hMk, hMi, hE⟩
    · have h1 : 2 * Fintype.card V / 3 = 4 * q := by omega
      rw [hPk, h1, hq]; push_cast
      have heq : 4 * (q : ℝ) - (3 + 1) * (6 * (q : ℝ)) / (2 * 3) = 0 := by ring
      rw [heq, abs_zero]; exact zero_lt_one
    · have h1 : Fintype.card V / 6 = q := by omega
      rw [hPi i hik, h1, hq]; push_cast
      have heq : (q : ℝ) - 6 * (q : ℝ) / (2 * 3) = 0 := by ring
      rw [heq, abs_zero]; exact zero_lt_one
  · obtain ⟨k, P, hP, hPk, hPi, hMk, hMi, hE⟩ :=
      exact_dominant_of_hasDominantColorStability (show 2 * 3 ∣ Fintype.card V from hdiv) hstab
    have hPk_eq : (3 + 1) * Fintype.card V / (2 * 3) = 2 * Fintype.card V / 3 := by omega
    exact ⟨k, P, hP, hPk_eq ▸ hPk, hPi, hMk, hMi, hE⟩

/-- **Disjunctive three-color structural stability.** For a `3`-edge-colored graph `(G, χ)` with
minimum degree at least `|V| / 2 + 54 m` (`1 ≤ m < 2⁻⁶ · 3² · |V|`, `s = 900 m`) in which every
Hamilton cycle has color-bias `< m`, `(G, χ)` satisfies either symmetric tripartite stability or
dominant-color stability at matching threshold `s`. -/
theorem thm_three_colorable_or {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    HasSymmetricTripartiteStability G χ s ∨ HasDominantColorStability G χ s := by
  have hr : 2 ≤ 3 := by omega
  have hdeg3 : (Fintype.card V : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ) := by
    linarith
  have hn_pos := card_pos_of_lt_mul_card (r := 3) hm (by simpa using hm_lt)
  obtain ⟨H, hH⟩ := exists_isHamiltonCycle_of_card_pos hr hm hn_pos hdeg3
  obtain ⟨U, hU, hgood⟩ := remove_bad_bowties G hr hm hdeg3 χ hbias
  rw [hs]
  rcases main_structure_three hm hdeg3 hU hgood with hA | ⟨k, hBC⟩
  · exact Or.inl
      (hasSymmetricTripartiteStability_of_typeA_cycle hm hdeg (by omega) hA hH (hbias H hH))
  · rw [show 900 * m = 100 * 3 ^ 2 * m by ring]
    exact Or.inr
      (hasDominantColorStability_of_typeBC_cycle hr hm hdeg3 hU hgood hBC hH (hbias H hH))

/-- Specialization of `thm_three_colorable_or` when `(G.minDegree : ℝ) = |V| / 2 + 54 m`. -/
theorem thm_three_colorable_or_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    HasSymmetricTripartiteStability G χ s ∨ HasDominantColorStability G χ s :=
  thm_three_colorable_or G hm hs hm_lt hdeg.symm.le χ hbias

/-- Exact integer-part-size form of `thm_three_colorable_or` when `6 ∣ Fintype.card V`. -/
theorem thm_three_colorable_or_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hdiv : 6 ∣ Fintype.card V)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    (∃ P : Fin 3 → Set V, IsIndexedPartition P ∧
      (∀ i : Fin 3, (P i).ncard = Fintype.card V / 3) ∧
      (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k)) ∨
    (∃ (k : Fin 3) (P : Fin 3 → Set V), IsIndexedPartition P ∧
      (P k).ncard = 2 * Fintype.card V / 3 ∧
      (∀ i : Fin 3, i ≠ k → (P i).ncard = Fintype.card V / 6) ∧
      IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
      (∀ i : Fin 3, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
      IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin 3) (_ : i ≠ k), P i)) s) :=
  (thm_three_colorable_or G hm hs hm_lt hdeg χ hbias).imp
    (exact_tripartite_iff hdiv).mpr (exact_dominant3_iff hdiv).mpr

/-- Exact integer-part-size form of `thm_three_colorable_or_of_eq` when `6 ∣ Fintype.card V`. -/
theorem thm_three_colorable_or_exact_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hdiv : 6 ∣ Fintype.card V)
    (hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (Fintype.card V : ℝ))
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    (∃ P : Fin 3 → Set V, IsIndexedPartition P ∧
      (∀ i : Fin 3, (P i).ncard = Fintype.card V / 3) ∧
      (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k)) ∨
    (∃ (k : Fin 3) (P : Fin 3 → Set V), IsIndexedPartition P ∧
      (P k).ncard = 2 * Fintype.card V / 3 ∧
      (∀ i : Fin 3, i ≠ k → (P i).ncard = Fintype.card V / 6) ∧
      IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
      (∀ i : Fin 3, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
      IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin 3) (_ : i ≠ k), P i)) s) :=
  thm_three_colorable_or_exact G hm hs hdiv hm_lt hdeg.symm.le χ hbias

private lemma three_part_bounds {V : Type*} [Fintype V] {S : Set V}
    (h : |(S.ncard : ℝ) - (Fintype.card V : ℝ) / 3| < 1) :
    Fintype.card V ≤ 3 * S.ncard + 2 ∧ 3 * S.ncard ≤ Fintype.card V + 2 := by
  have h1 : (Fintype.card V : ℝ) < ((3 * S.ncard + 3 : ℕ) : ℝ) := by
    push_cast; linarith [(abs_lt.mp h).1]
  have h2 : ((3 * S.ncard : ℕ) : ℝ) < ((Fintype.card V + 3 : ℕ) : ℝ) := by
    push_cast; linarith [(abs_lt.mp h).2]
  have := Nat.cast_lt.mp h1; have := Nat.cast_lt.mp h2; omega

private lemma ncard_self_inter_lt_eight_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m s : ℕ} (hs : s = 900 * m)
    (hn : 64800 * m ≤ Fintype.card V)
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {χ : G.EdgeLabeling (Fin 3)} {U_part V_part : Fin 3 → Set V}
    (hU_part : IsIndexedPartition U_part)
    (hU_empty : ∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (U_part i)) s)
    (hU_mono : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      IsNearlyMonochromatic χ (bipartiteSubgraph G (U_part i) (U_part j)) s k)
    {k i₁ i₂ : Fin 3} (hk₁ : k ≠ i₁) (hk₂ : k ≠ i₂) (h₁₂ : i₁ ≠ i₂)
    (hVk_size :
      |((V_part k).ncard : ℝ) - ((3 : ℝ) + 1) * (Fintype.card V : ℝ) / (2 * (3 : ℝ))| < 1)
    (hVk_mono : IsNearlyMonochromatic χ (inducedSubgraph G (V_part k)) s k) :
    (U_part k ∩ V_part k).ncard < 8 * s := by
  let F_A : G.Subgraph :=
    inducedSubgraph G (U_part k) ⊔
      avoidingColorSubgraph χ (bipartiteSubgraph G (U_part i₁) (U_part k)) i₂ ⊔
      avoidingColorSubgraph χ (bipartiteSubgraph G (U_part i₂) (U_part k)) i₁ ⊔
      avoidingColorSubgraph χ (inducedSubgraph G (V_part k)) k
  have hFA_empty : IsNearlyEmpty F_A (4 * s) := by
    have h12 := isNearlyEmpty_sup (hU_empty k)
      ((isNearlyMonochromatic_def _ _ _ _).mp (hU_mono i₁ k i₂ hk₁.symm h₁₂ hk₂))
    have h123 := isNearlyEmpty_sup h12
      ((isNearlyMonochromatic_def _ _ _ _).mp (hU_mono i₂ k i₁ hk₂.symm h₁₂.symm hk₁))
    have h1234 : IsNearlyEmpty F_A (s + s + s + s) :=
      isNearlyEmpty_sup h123 ((isNearlyMonochromatic_def _ _ _ _).mp hVk_mono)
    have h4s : s + s + s + s = 4 * s := by ring
    rwa [h4s] at h1234
  have hmin_nat : Fintype.card V + 108 * m ≤ 2 * G.minDegree := by
    simpa using card_add_le_two_mul_minDegree (r := 3) (by linarith)
  have hVk_ge : 2 * Fintype.card V ≤ 3 * (V_part k).ncard + 2 := by
    have hR : ((2 * Fintype.card V : ℕ) : ℝ) < ((3 * (V_part k).ncard + 3 : ℕ) : ℝ) := by
      push_cast; linarith [(abs_lt.mp hVk_size).1]
    have := Nat.cast_lt.mp hR; omega
  have hcompl_Vk : 3 * (Set.univ \ V_part k).ncard ≤ Fintype.card V + 2 := by
    have := ncard_univ_sdiff_add (V_part k); omega
  refine (ncard_lt_two_mul_of_isNearlyEmpty hFA_empty fun u hu ↦ ?_).trans_eq (by ring)
  have hsub_N : G.neighborSet u ∩ V_part k ⊆ F_A.neighborSet u := by
    rintro w ⟨hadj, hwVk⟩
    change F_A.Adj u w; dsimp only [F_A]
    simp only [Subgraph.sup_adj, inducedSubgraph_adj, avoidingColorSubgraph_adj,
      bipartiteSubgraph_adj]
    obtain ⟨j, hwUj⟩ := Set.mem_iUnion.mp (hU_part.2.symm ▸ Set.mem_univ w)
    rcases eq_of_fin3_triple hk₁ hk₂ h₁₂ j with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨hu.1, hwUj, hadj⟩))
    · by_cases hcol : χ.get u w hadj = k
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hadj, Or.inr ⟨hu.1, hwUj⟩⟩, fun _ ↦ hcol ▸ hk₂⟩))
      · exact Or.inr ⟨⟨hu.2, hwVk, hadj⟩, fun _ ↦ hcol⟩
    · by_cases hcol : χ.get u w hadj = k
      · exact Or.inl (Or.inr ⟨⟨hadj, Or.inr ⟨hu.1, hwUj⟩⟩, fun _ ↦ hcol ▸ hk₁⟩)
      · exact Or.inr ⟨⟨hu.2, hwVk, hadj⟩, fun _ ↦ hcol⟩
  have hcov_N : G.neighborSet u ⊆ (G.neighborSet u ∩ V_part k) ∪ (Set.univ \ V_part k) :=
    fun w hw ↦ (em (w ∈ V_part k)).elim (fun hwV ↦ Or.inl ⟨hw, hwV⟩)
      (fun hwV ↦ Or.inr ⟨Set.mem_univ w, hwV⟩)
  have hdeg_u : G.degree u ≤ (F_A.neighborSet u).ncard + (Set.univ \ V_part k).ncard :=
    (G.ncard_neighborSet u).symm.le.trans <|
      (Set.ncard_le_ncard hcov_N (Set.toFinite _)).trans <|
        (Set.ncard_union_le _ _).trans <|
          Nat.add_le_add_right (Set.ncard_le_ncard hsub_N (Set.toFinite _)) _
  have := G.minDegree_le_degree u; omega

private lemma ncard_ne_inter_lt_eight_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m s : ℕ} (hs : s = 900 * m)
    (hn : 64800 * m ≤ Fintype.card V)
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    {χ : G.EdgeLabeling (Fin 3)} {U_part V_part : Fin 3 → Set V}
    (hU_part : IsIndexedPartition U_part) (hV_part : IsIndexedPartition V_part)
    (hU_size : ∀ i : Fin 3, |((U_part i).ncard : ℝ) - (Fintype.card V : ℝ) / 3| < 1)
    (hU_empty : ∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (U_part i)) s)
    (hU_mono : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      IsNearlyMonochromatic χ (bipartiteSubgraph G (U_part i) (U_part j)) s k)
    {k i₁ i₂ : Fin 3} (hk₁ : k ≠ i₁) (hk₂ : k ≠ i₂) (h₁₂ : i₁ ≠ i₂)
    (hVi₁_mono : IsNearlyMonochromatic χ (bipartiteSubgraph G (V_part i₁) (V_part k)) s i₁)
    (hVne_empty : IsNearlyEmpty (inducedSubgraph G (⋃ (j : Fin 3) (_ : j ≠ k), V_part j)) s) :
    (U_part k ∩ V_part i₁).ncard < 8 * s := by
  let F_B : G.Subgraph :=
    inducedSubgraph G (⋃ (j : Fin 3) (_ : j ≠ k), V_part j) ⊔
      inducedSubgraph G (U_part k) ⊔
      avoidingColorSubgraph χ (bipartiteSubgraph G (U_part k) (U_part i₁)) i₂ ⊔
      avoidingColorSubgraph χ (bipartiteSubgraph G (V_part i₁) (V_part k)) i₁
  have hFB_empty : IsNearlyEmpty F_B (4 * s) := by
    have h12 := isNearlyEmpty_sup hVne_empty (hU_empty k)
    have h123 := isNearlyEmpty_sup h12
      ((isNearlyMonochromatic_def _ _ _ _).mp (hU_mono k i₁ i₂ hk₁ hk₂ h₁₂))
    have h1234 : IsNearlyEmpty F_B (s + s + s + s) :=
      isNearlyEmpty_sup h123 ((isNearlyMonochromatic_def _ _ _ _).mp hVi₁_mono)
    have h4s : s + s + s + s = 4 * s := by ring
    rwa [h4s] at h1234
  have hmin_nat : Fintype.card V + 108 * m ≤ 2 * G.minDegree := by
    simpa using card_add_le_two_mul_minDegree (r := 3) (by linarith)
  have hUi₂_le := (three_part_bounds (hU_size i₂)).2
  refine (ncard_lt_two_mul_of_isNearlyEmpty hFB_empty fun u hu ↦ ?_).trans_eq (by ring)
  have hsub_N : G.neighborSet u \ U_part i₂ ⊆ F_B.neighborSet u := by
    rintro w ⟨hadj, hw_not_Ui₂⟩
    change F_B.Adj u w; dsimp only [F_B]
    simp only [Subgraph.sup_adj, inducedSubgraph_adj, avoidingColorSubgraph_adj,
      bipartiteSubgraph_adj]
    obtain ⟨jV, hwVj⟩ := Set.mem_iUnion.mp (hV_part.2.symm ▸ Set.mem_univ w)
    by_cases hjVk : jV = k
    · subst hjVk
      obtain ⟨jU, hwUj⟩ := Set.mem_iUnion.mp (hU_part.2.symm ▸ Set.mem_univ w)
      rcases eq_of_fin3_triple hk₁ hk₂ h₁₂ jU with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr ⟨hu.1, hwUj, hadj⟩))
      · by_cases hcol : χ.get u w hadj = i₂
        · exact Or.inr ⟨⟨hadj, Or.inl ⟨hu.2, hwVj⟩⟩, fun _ ↦ hcol ▸ h₁₂.symm⟩
        · exact Or.inl (Or.inr ⟨⟨hadj, Or.inl ⟨hu.1, hwUj⟩⟩, fun _ ↦ hcol⟩)
      · exact (hw_not_Ui₂ hwUj).elim
    · exact Or.inl (Or.inl (Or.inl ⟨Set.mem_iUnion₂.mpr ⟨i₁, hk₁.symm, hu.2⟩,
        Set.mem_iUnion₂.mpr ⟨jV, hjVk, hwVj⟩, hadj⟩))
  have hcov_N : G.neighborSet u ⊆ (G.neighborSet u \ U_part i₂) ∪ U_part i₂ :=
    fun w hw ↦ (em (w ∈ U_part i₂)).elim Or.inr (fun hwU ↦ Or.inl ⟨hw, hwU⟩)
  have hdeg_u : G.degree u ≤ (F_B.neighborSet u).ncard + (U_part i₂).ncard :=
    (G.ncard_neighborSet u).symm.le.trans <|
      (Set.ncard_le_ncard hcov_N (Set.toFinite _)).trans <|
        (Set.ncard_union_le _ _).trans <|
          Nat.add_le_add_right (Set.ncard_le_ncard hsub_N (Set.toFinite _)) _
  have := G.minDegree_le_degree u; omega

/-- **Mutual exclusivity of the two `3`-color stability structures.** When `s = 900 m`,
`64800 * m ≤ Fintype.card V`, and `(Fintype.card V : ℝ) / 2 + 54 * m ≤ G.minDegree`, no
`3`-edge-colored graph `(G, χ)` satisfies both `HasSymmetricTripartiteStability G χ s` and
`HasDominantColorStability G χ s`. -/
theorem not_hasSymmetricTripartite_and_hasDominantColor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hs : s = 900 * m)
    (hn : 64800 * m ≤ Fintype.card V)
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin 3)) :
    ¬ (HasSymmetricTripartiteStability G χ s ∧ HasDominantColorStability G χ s) := by
  rintro ⟨hSym, hDom⟩
  obtain ⟨U_part, hU_part, hU_size, hU_empty, hU_mono⟩ :=
    (hasSymmetricTripartiteStability_def G χ s).mp hSym
  obtain ⟨k, V_part, hV_part, hVk_size, -, hVk_mono, hVi_mono, hVne_empty⟩ :=
    (hasDominantColorStability_def G χ s).mp hDom
  obtain ⟨i₁, i₂, hk₁, hk₂, h₁₂⟩ := exists_other_two_fin3 k
  have hX₃ := ncard_self_inter_lt_eight_mul hs hn hdeg hU_part hU_empty hU_mono
    hk₁ hk₂ h₁₂ hVk_size hVk_mono
  have hY₁ := ncard_ne_inter_lt_eight_mul hs hn hdeg hU_part hV_part hU_size hU_empty hU_mono
    hk₁ hk₂ h₁₂ (hVi_mono i₁ hk₁.symm) hVne_empty
  have hY₂ := ncard_ne_inter_lt_eight_mul hs hn hdeg hU_part hV_part hU_size hU_empty hU_mono
    hk₂ hk₁ h₁₂.symm (hVi_mono i₂ hk₂.symm) hVne_empty
  have hUk_cov : U_part k ⊆
      (U_part k ∩ V_part k) ∪ (U_part k ∩ V_part i₁) ∪ (U_part k ∩ V_part i₂) := fun v hv ↦ by
    obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp (hV_part.2.symm ▸ Set.mem_univ v)
    rcases eq_of_fin3_triple hk₁ hk₂ h₁₂ j with rfl | rfl | rfl
    exacts [Or.inl (Or.inl ⟨hv, hvj⟩), Or.inl (Or.inr ⟨hv, hvj⟩), Or.inr ⟨hv, hvj⟩]
  have hUk_le : (U_part k).ncard ≤ (U_part k ∩ V_part k).ncard +
      (U_part k ∩ V_part i₁).ncard + (U_part k ∩ V_part i₂).ncard :=
    (Set.ncard_le_ncard hUk_cov (Set.toFinite _)).trans <|
      (Set.ncard_union_le _ _).trans <| Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have hUk_ge := (three_part_bounds (hU_size k)).1
  omega

/-- **Exclusive-or three-color structural stability.** When `1 ≤ m`, `s = 900 m`,
`64800 * m ≤ Fintype.card V`, `(Fintype.card V : ℝ) / 2 + 54 * m ≤ G.minDegree`, and every Hamilton
cycle of `G` has color-bias `< m`, exactly one of `HasSymmetricTripartiteStability G χ s` or
`HasDominantColorStability G χ s` holds. -/
theorem thm_three_colorable_xor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hn : 64800 * m ≤ Fintype.card V)
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    Xor (HasSymmetricTripartiteStability G χ s) (HasDominantColorStability G χ s) := by
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
    have hn_R : 64800 * (m : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hconst : (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 = 9 / 64 := by norm_num
    rw [hconst]; linarith
  have hor := thm_three_colorable_or G hm hs hm_lt hdeg χ hbias
  have hnand := not_hasSymmetricTripartite_and_hasDominantColor G hs hn hdeg χ
  exact hor.imp (fun h₁ ↦ ⟨h₁, fun h₂ ↦ hnand ⟨h₁, h₂⟩⟩)
    (fun h₂ ↦ ⟨h₂, fun h₁ ↦ hnand ⟨h₁, h₂⟩⟩)

/-- Specialization of `thm_three_colorable_xor` when `(G.minDegree : ℝ) = |V| / 2 + 54 m`. -/
theorem thm_three_colorable_xor_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hn : 64800 * m ≤ Fintype.card V)
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    Xor (HasSymmetricTripartiteStability G χ s) (HasDominantColorStability G χ s) :=
  thm_three_colorable_xor G hm hs hn hdeg.symm.le χ hbias

/-- Exact integer-part-size form of `thm_three_colorable_xor` when `6 ∣ Fintype.card V`. -/
theorem thm_three_colorable_xor_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hdiv : 6 ∣ Fintype.card V) (hn : 64800 * m ≤ Fintype.card V)
    (hdeg : (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    Xor
      (∃ P : Fin 3 → Set V, IsIndexedPartition P ∧
        (∀ i : Fin 3, (P i).ncard = Fintype.card V / 3) ∧
        (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k))
      (∃ (k : Fin 3) (P : Fin 3 → Set V), IsIndexedPartition P ∧
        (P k).ncard = 2 * Fintype.card V / 3 ∧
        (∀ i : Fin 3, i ≠ k → (P i).ncard = Fintype.card V / 6) ∧
        IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
        (∀ i : Fin 3, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
        IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin 3) (_ : i ≠ k), P i)) s) := by
  have hxor := thm_three_colorable_xor G hm hs hn hdeg χ hbias
  rw [xor_def] at hxor ⊢; rwa [exact_tripartite_iff hdiv, exact_dominant3_iff hdiv]

/-- Exact integer-part-size form of `thm_three_colorable_xor_of_eq` when `6 ∣ Fintype.card V`. -/
theorem thm_three_colorable_xor_exact_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m s : ℕ} (hm : 1 ≤ m) (hs : s = 900 * m)
    (hdiv : 6 ∣ Fintype.card V) (hn : 64800 * m ≤ Fintype.card V)
    (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + 54 * (m : ℝ))
    (χ : G.EdgeLabeling (Fin 3))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    Xor
      (∃ P : Fin 3 → Set V, IsIndexedPartition P ∧
        (∀ i : Fin 3, (P i).ncard = Fintype.card V / 3) ∧
        (∀ i : Fin 3, IsNearlyEmpty (inducedSubgraph G (P i)) s) ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P j)) s k))
      (∃ (k : Fin 3) (P : Fin 3 → Set V), IsIndexedPartition P ∧
        (P k).ncard = 2 * Fintype.card V / 3 ∧
        (∀ i : Fin 3, i ≠ k → (P i).ncard = Fintype.card V / 6) ∧
        IsNearlyMonochromatic χ (inducedSubgraph G (P k)) s k ∧
        (∀ i : Fin 3, i ≠ k → IsNearlyMonochromatic χ (bipartiteSubgraph G (P i) (P k)) s i) ∧
        IsNearlyEmpty (inducedSubgraph G (⋃ (i : Fin 3) (_ : i ≠ k), P i)) s) :=
  thm_three_colorable_xor_exact G hm hs hdiv hn hdeg.symm.le χ hbias

/-! #### Counterexample to Unrestricted Exclusivity When `n < 2 * s` -/

private def triGraph324 : SimpleGraph (Fin 324) where
  Adj u v := u.val / 108 ≠ v.val / 108
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance : DecidableRel triGraph324.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val / 108 ≠ v.val / 108))

private def triColoring324 : triGraph324.EdgeLabeling (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v h ↦ ⟨3 - u.val / 108 - v.val / 108, by
      have : u.val / 108 < 3 := by omega
      have : v.val / 108 < 3 := by omega
      change u.val / 108 ≠ v.val / 108 at h; omega⟩)
    (fun u v _ ↦ Fin.ext (by dsimp; omega))

private lemma card_filter_Ico_fin324 (a k : ℕ) (hk : a + k ≤ 324) :
    (Finset.univ.filter fun v : Fin 324 ↦ a ≤ v.val ∧ v.val < a + k).card = k := by
  calc (Finset.univ.filter fun v : Fin 324 ↦ a ≤ v.val ∧ v.val < a + k).card
      = (Finset.univ : Finset (Fin k)).card := by
        symm
        refine Finset.card_bij (fun (r : Fin k) _ ↦ (⟨a + r.val, by omega⟩ : Fin 324))
          (fun r _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; omega, by have := r.isLt; dsimp; omega⟩)
          (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simpa using this))
          fun v hv ↦ ?_
        rcases Finset.mem_filter.mp hv with ⟨-, h1, h2⟩
        exact ⟨⟨v.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_cancel' h1)⟩
    _ = k := by simp

private lemma card_fiber_div108 (q : ℕ) (hq : q < 3) :
    (Finset.univ.filter fun v : Fin 324 ↦ v.val / 108 = q).card = 108 := by
  have heq : (Finset.univ.filter fun v : Fin 324 ↦ v.val / 108 = q) =
      Finset.univ.filter fun v : Fin 324 ↦ 108 * q ≤ v.val ∧ v.val < 108 * q + 108 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [heq]; exact card_filter_Ico_fin324 (108 * q) 108 (by omega)

private lemma degree_triGraph324 (u : Fin 324) : triGraph324.degree u = 216 := by
  rw [← triGraph324.card_neighborFinset_eq_degree]
  let F : Finset (Fin 324) := Finset.univ.filter fun v : Fin 324 ↦ v.val / 108 = u.val / 108
  have hcompl : triGraph324.neighborFinset u = Finset.univ \ F := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
      F, Finset.mem_filter]
    change u.val / 108 ≠ v.val / 108 ↔ ¬ v.val / 108 = u.val / 108; omega
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ,
    Fintype.card_fin, card_fiber_div108 (u.val / 108) (by omega)]

private lemma isNearlyEmpty_of_two_mul_gt_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (F : G.Subgraph) {s : ℕ} (hs : Fintype.card V < 2 * s) : IsNearlyEmpty F s := by
  rw [isNearlyEmpty_def, hasMatchingOfSize_coe_iff_spanningCoe, SimpleGraph.hasMatchingOfSize_def]
  rintro ⟨M, hM, rfl⟩; have := hM.two_mul_card_le_card; omega

private lemma triColoring324_mem_pair {u w : Fin 324} (hadj : triGraph324.Adj u w)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : u.val / 108 = i.val ∨ w.val / 108 = i.val) :
    triColoring324.get u w hadj = j ∨ triColoring324.get u w hadj = k := by
  have hget : (triColoring324.get u w hadj).val = 3 - u.val / 108 - w.val / 108 := rfl
  have hne : u.val / 108 ≠ w.val / 108 := hadj
  set qa := u.val / 108
  set qb := w.val / 108
  have hqa : qa < 3 := by omega
  have hqb : qb < 3 := by omega
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    first
    | contradiction
    | (simp only [Fin.ext_iff, hget] at *; dsimp at *; omega)

/-- **Counterexample to unrestricted mutual exclusivity for `r = 3` without large `n`.** At
`n = 324`, `m = 1`, and `s = 900` (`6 ∣ 324` and `1 < 2⁻⁶ · 3² · 324`), there exists a
`3`-edge-colored graph `(G, χ)` on `Fin 324` with exact minimum degree `216 = n / 2 + 54 m` that
contains Hamilton cycles and satisfies `colorBias χ H = 0 < 1` on every Hamilton cycle `H`, yet
satisfies both `HasSymmetricTripartiteStability G χ 900` and `HasDominantColorStability G χ 900`. -/
theorem exists_counterexample_three_colorable_both :
    ∃ (G : SimpleGraph (Fin 324)) (_ : DecidableRel G.Adj) (χ : G.EdgeLabeling (Fin 3)),
      6 ∣ Fintype.card (Fin 324) ∧
      ((1 : ℕ) : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (Fintype.card (Fin 324) : ℝ) ∧
      (G.minDegree : ℝ) = (Fintype.card (Fin 324) : ℝ) / 2 + 54 * ((1 : ℕ) : ℝ) ∧
      (∃ H : G.Subgraph, IsHamiltonCycle G H) ∧
      (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < ((1 : ℕ) : ℝ)) ∧
      HasSymmetricTripartiteStability G χ (900 * 1) ∧
      HasDominantColorStability G χ (900 * 1) := by
  refine ⟨triGraph324, inferInstance, triColoring324, ⟨54, by simp⟩, by norm_num [Fintype.card_fin],
    ?_, ?_, ?_, ?_, ?_⟩
  · have hreg : triGraph324.IsRegularOfDegree 216 := degree_triGraph324
    rw [hreg.minDegree_eq]; norm_num [Fintype.card_fin]
  · obtain ⟨v₀, p₀, hp₀⟩ := (SimpleGraph.isHamiltonian_of_dirac (G := triGraph324) (by simp)
      fun v ↦ by simp [degree_triGraph324]) (by simp)
    exact ⟨p₀.toSubgraph, IsHamiltonCycle.of_isHamiltonianCycle hp₀⟩
  · intro H hH
    let S (q : Fin 3) : Set (Fin 324) := {v : Fin 324 | v.val / 108 = q.val}
    have hS_card : ∀ q : Fin 3, (S q).ncard = 108 := fun q ↦ by
      have heq : (S q).toFinset = Finset.univ.filter fun v : Fin 324 ↦ v.val / 108 = q.val := by
        ext v; simp [S]
      rw [Set.ncard_eq_toFinset_card' (S q), heq]; exact card_fiber_div108 q.val q.isLt
    have hS_indep : ∀ q : Fin 3, triGraph324.IsIndepSet (S q) :=
      fun q u hu w hw _ hadj ↦ hadj (hu.trans hw.symm)
    have hpair_ge : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        216 ≤ colorEdgeCount triColoring324 H j + colorEdgeCount triColoring324 H k := by
      intro i j k hij hik hjk
      let Ej := H.edgeSet ∩ (triColoring324.labelGraph j).edgeSet
      let Ek := H.edgeSet ∩ (triColoring324.labelGraph k).edgeSet
      have hsub : H.edgeSet ∩ (bipartiteSubgraph triGraph324 (S i) (S i ∪ ∅)ᶜ).edgeSet ⊆
          Ej ∪ Ek := by
        intro e ⟨heH, heB⟩; induction e using Sym2.ind with | _ u w =>
        have hHuw : H.Adj u w := heH
        have hi : u.val / 108 = i.val ∨ w.val / 108 = i.val :=
          (bipartiteSubgraph_adj.mp heB).2.imp And.left And.right
        exact (triColoring324_mem_pair hHuw.adj_sub hij hik hjk hi).imp
          (fun hc ↦ mem_edgeSet_inter_labelGraph_iff.mpr ⟨hHuw, hc⟩)
          (fun hc ↦ mem_edgeSet_inter_labelGraph_iff.mpr ⟨hHuw, hc⟩)
      have h2 := hH.two_mul_ncard_le_cross_edges_add (hS_indep i) ∅
      rw [Set.ncard_empty, mul_zero, add_zero, hS_card i] at h2
      have hcard := Set.ncard_union_eq (disjoint_edgeSet_labelGraph triColoring324 H hjk)
        (Set.toFinite _) (Set.toFinite _)
      rw [colorEdgeCount_def, colorEdgeCount_def]
      exact hcard ▸ h2.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    have hsum : colorEdgeCount triColoring324 H 0 + colorEdgeCount triColoring324 H 1 +
        colorEdgeCount triColoring324 H 2 = 324 := by
      have hs := sum_colorEdgeCount_eq_ncard_edgeSet triColoring324 H
      rw [hH.ncard_edgeSet, Fintype.card_fin, Fin.sum_univ_three] at hs; exact hs
    have h0 := hpair_ge 0 1 2 (by decide) (by decide) (by decide)
    have h1 := hpair_ge 1 2 0 (by decide) (by decide) (by decide)
    have h2 := hpair_ge 2 0 1 (by decide) (by decide) (by decide)
    have hc0 : colorEdgeCount triColoring324 H 0 = 108 := by omega
    have hc1 : colorEdgeCount triColoring324 H 1 = 108 := by omega
    have hc2 : colorEdgeCount triColoring324 H 2 = 108 := by omega
    rw [colorBias_lt_iff]; intro i
    have hi108 : colorEdgeCount triColoring324 H i = 108 := by fin_cases i; exacts [hc0, hc1, hc2]
    rw [hi108]; norm_num [Fintype.card_fin]
  · rw [hasSymmetricTripartiteStability_def]
    let P : Fin 3 → Set (Fin 324) := fun i ↦ {v : Fin 324 | v.val / 108 = i.val}
    refine ⟨P, ⟨fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦
        hij (Fin.ext (hvi.symm.trans hvj)),
      by ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P, Set.mem_ofPred_eq]
         exact ⟨⟨v.val / 108, by omega⟩, rfl⟩⟩,
      fun i ↦ ?_, fun _ ↦ isNearlyEmpty_of_two_mul_gt_card _ (by simp),
      fun _ _ _ _ _ _ ↦ (isNearlyMonochromatic_def _ _ _ _).mpr
        (isNearlyEmpty_of_two_mul_gt_card _ (by simp))⟩
    have heq : (P i).toFinset = Finset.univ.filter fun v : Fin 324 ↦ v.val / 108 = i.val := by
      ext v; simp [P]
    rw [Set.ncard_eq_toFinset_card' (P i), heq, card_fiber_div108 i.val i.isLt]
    norm_num [Fintype.card_fin]
  · rw [hasDominantColorStability_def]
    let Q : Fin 3 → Set (Fin 324) := fun i ↦
      match i with
      | ⟨0, _⟩ => {v : Fin 324 | 0 ≤ v.val ∧ v.val < 0 + 216}
      | ⟨1, _⟩ => {v : Fin 324 | 216 ≤ v.val ∧ v.val < 216 + 54}
      | ⟨2, _⟩ => {v : Fin 324 | 270 ≤ v.val ∧ v.val < 270 + 54}
    have hQ0 : (Q 0).ncard = 216 := by
      have heq : (Q 0).toFinset =
          Finset.univ.filter fun v : Fin 324 ↦ 0 ≤ v.val ∧ v.val < 0 + 216 := by ext v; simp [Q]
      rw [Set.ncard_eq_toFinset_card' (Q 0), heq, card_filter_Ico_fin324 0 216 (by omega)]
    have hQ1 : (Q 1).ncard = 54 := by
      have heq : (Q 1).toFinset =
          Finset.univ.filter fun v : Fin 324 ↦ 216 ≤ v.val ∧ v.val < 216 + 54 := by
        ext v; simp [Q]
      rw [Set.ncard_eq_toFinset_card' (Q 1), heq, card_filter_Ico_fin324 216 54 (by omega)]
    have hQ2 : (Q 2).ncard = 54 := by
      have heq : (Q 2).toFinset =
          Finset.univ.filter fun v : Fin 324 ↦ 270 ≤ v.val ∧ v.val < 270 + 54 := by
        ext v; simp [Q]
      rw [Set.ncard_eq_toFinset_card' (Q 2), heq, card_filter_Ico_fin324 270 54 (by omega)]
    have hQ_part : IsIndexedPartition Q := by
      refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp only [Q, Set.mem_ofPred_eq] at hvi hvj <;>
          first | contradiction | omega
      · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have := v.isLt
        by_cases h1 : v.val < 216
        · exact ⟨0, by dsimp [Q]; omega⟩
        · by_cases h2 : v.val < 270
          · exact ⟨1, by dsimp [Q]; omega⟩
          · exact ⟨2, by dsimp [Q]; omega⟩
    refine ⟨0, Q, hQ_part, by rw [hQ0]; norm_num [Fintype.card_fin], fun i hi ↦ ?_,
      (isNearlyMonochromatic_def _ _ _ _).mpr (isNearlyEmpty_of_two_mul_gt_card _ (by simp)),
      fun _ _ ↦ (isNearlyMonochromatic_def _ _ _ _).mpr
        (isNearlyEmpty_of_two_mul_gt_card _ (by simp)),
      isNearlyEmpty_of_two_mul_gt_card _ (by simp)⟩
    fin_cases i
    · exact (hi rfl).elim
    · rw [hQ1]; norm_num [Fintype.card_fin]
    · rw [hQ2]; norm_num [Fintype.card_fin]

end ThreeColorableStability

/-! ### 6. Dirac `m = 0` Base Case of Discrepancy Forcing -/

section DiracZeroBiasBaseCase

/-- **Dirac `m = 0` Hamilton cycle existence with nonnegative color-bias.** In any finite graph `G`
on `3 ≤ Fintype.card V` vertices with `(Fintype.card V : ℝ) / 2 ≤ G.minDegree`, every `r`-coloring
`χ` (`[NeZero r]`) admits a Hamilton cycle `H` satisfying `0 ≤ colorBias χ H`. -/
theorem exists_isHamiltonCycle_colorBias_ge_zero_of_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {r : ℕ} [NeZero r] (hdeg : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H ∧ 0 ≤ colorBias χ H := by
  have hmin_nat : Fintype.card V ≤ 2 * G.minDegree := by
    have hR : (Fintype.card V : ℝ) ≤ 2 * (G.minDegree : ℝ) := by linarith
    exact_mod_cast hR
  have hHam : G.IsHamiltonian := SimpleGraph.isHamiltonian_of_dirac hn fun v ↦
    hmin_nat.trans (Nat.mul_le_mul_left 2 (G.minDegree_le_degree v))
  obtain ⟨v₀, p₀, hp₀⟩ := hHam (by omega)
  exact ⟨p₀.toSubgraph, IsHamiltonCycle.of_isHamiltonianCycle hp₀, colorBias_nonneg χ _⟩

/-- **`m = 0` base case of the color-bias threshold theorem.** In any finite graph `G` on
`3 ≤ Fintype.card V` vertices with `(Fintype.card V : ℝ) * (r + 1) / (2 * r) ≤ G.minDegree`
(`2 ≤ r`), every `r`-coloring `χ` admits a Hamilton cycle `H` satisfying `0 ≤ colorBias χ H`. -/
theorem exists_isHamiltonCycle_colorBias_ge_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (hdeg : (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r)) :
    ∃ H : G.Subgraph, IsHamiltonCycle G H ∧ 0 ≤ colorBias χ H := by
  have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hhalf : (Fintype.card V : ℝ) / 2 ≤
      (Fintype.card V : ℝ) * ((r : ℝ) + 1) / (2 * (r : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) hr_pos]
    have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact exists_isHamiltonCycle_colorBias_ge_zero_of_dirac G hn (hhalf.trans hdeg) χ

end DiracZeroBiasBaseCase

end Papers.arxiv_2507_17739
