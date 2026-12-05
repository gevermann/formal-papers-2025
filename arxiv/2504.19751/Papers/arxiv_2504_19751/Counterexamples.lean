module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Koutsoutis, Kilian Krause, Chun-Hung
   Liu, Mirza Redzic, Torsten Ueckerdt, "On the Relation Between Treewidth, Tree-Independence
   Number, and Tree-Chromatic Number of Graphs", arXiv:2504.19751,
   https://arxiv.org/abs/2504.19751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19751.UpperBounds
public import Papers.arxiv_2504_19751.OneCompletionBounds
public import Papers.arxiv_2504_19751.BurlingGraphs
public import PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Blowups of Burling Graphs and Counterexamples to the Dallard–Milanič–Štorgel Question

This module formalizes the remaining constructions and main negative theorems from Section 1
(Abstract and Introduction) and Section 3 (`sec:solution`) of Koutsoutis, Krause, Liu, Redzic,
and Ueckerdt (`arXiv:2504.19751`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_19751.treeChromaticNum_le_of_hom`: monotonicity of tree-chromatic number
  under graph homomorphisms.
* `Papers.arxiv_2504_19751.graphBlowupFstHom` and
  `Papers.arxiv_2504_19751.indepNum_graphBlowup_le`: projection homomorphism and independence
  number bound for canonical vertex blowups `SimpleGraph.blowup`.
* `Papers.arxiv_2504_19751.treeChromaticNum_eq_one_of_card_eq_one`,
  `Papers.arxiv_2504_19751.not_exists_graph_card_one_treeChromaticNum_two`, and
  `Papers.arxiv_2504_19751.not_forall_pos_exists_burlingBlowup_properties`: refutation of the
  `k = 1` boundary case of `lemma:blowup-Burling`.
* `Papers.arxiv_2504_19751.exists_burlingBlowup_properties`: repaired Burling blowup lemma for
  `2 ≤ k`.
* `Papers.arxiv_2504_19751.isLittleO_log_log_iff_logb_two`,
  `Papers.arxiv_2504_19751.exists_graph_treewidth_gt_mul_treex_littleO_logb`, and
  `Papers.arxiv_2504_19751.exists_graph_treewidth_gt_mul_treex_littleO`: main negative theorem
  separating treewidth from `treeIndepNum * f(treeChromaticNum) * g(treewidth)` for
  `g(x) = o(log(log x))`.
* `Papers.arxiv_2504_19751.exists_graph_treewidth_gt_mul_treex_of_div_monotone` and
  `Papers.arxiv_2504_19751.exists_graph_treewidth_gt_mul_treex_of_monotone_div`: corollary
  when `x ↦ h x / x` is non-decreasing and `h(x) = o(x * log(log x))`.
* `Papers.arxiv_2504_19751.exists_graph_treewidth_gt_mul_treex_of_monotoneOn` and
  `Papers.arxiv_2504_19751.exists_graph_treewidth_gt_mul_treex_of_monotone`: introductory main
  theorem when `h` is non-decreasing and `h(x) = o(x * log(log x))`.
* `Papers.arxiv_2504_19751.exists_graph_treewidth_gt_treeIndepNum_mul_nat` and
  `Papers.arxiv_2504_19751.not_dallardMilanicStorgelQuestion`: strong discrete form and
  universe-polymorphic negative answer to `DallardMilanicStorgelQuestion`.

## Source correspondence

* Abstract strong negative claim (`main.tex:79`) ↔
  `exists_graph_treewidth_gt_treeIndepNum_mul_nat`
* Negative answer to `que:main-question` (`main.tex:186-188`, `209`) ↔
  `not_dallardMilanicStorgelQuestion`
* `theorem:negative-linear-a-intro` (`main.tex:212-218`) ↔
  `exists_graph_treewidth_gt_mul_treex_of_monotoneOn`,
  `exists_graph_treewidth_gt_mul_treex_of_monotone`
* `lemma:homo-treex` (`main.tex:522-525`) ↔ `treeChromaticNum_le_of_hom`
* `lemma:blowup-Burling` (`main.tex:541-548`) ↔ `exists_burlingBlowup_properties` (for `2 ≤ k`)
* `theorem:negative-linear-a` (`main.tex:578-580`) ↔
  `exists_graph_treewidth_gt_mul_treex_littleO`
* Section 3 Corollary (`main.tex:608-610`) ↔
  `exists_graph_treewidth_gt_mul_treex_of_div_monotone`

## Formalization Notes

* In `\label{lemma:blowup-Burling}` (`main.tex:541-548`), the quantification `k ≥ 1` does not hold
  at `k = 1`, where `((1 + 1) / 2) * 2 ^ (2 ^ 0 - 1) = 1`: every simple graph on `1` vertex is
  edgeless and has tree-chromatic number `1` rather than `2`
  (`not_exists_graph_card_one_treeChromaticNum_two` and
  `not_forall_pos_exists_burlingBlowup_properties`), and `log_2(log_2 1)` is undefined. All
  downstream proofs in `main.tex:588` use only `k ≥ 2`, for which `exists_burlingBlowup_properties`
  holds unconditionally.

## Implementation notes

* In the proof of `\label{lemma:blowup-Burling}` (`main.tex:566`), rather than expanding
  `log_2(|V(H_k)|)` inside the outer logarithm, we prove `Fintype.card V < 2 ^ (2 ^ k)` directly in
  `ℕ`, giving `Real.logb 2 (Real.logb 2 (Fintype.card V)) < k < 2 * (k + 1)`.
* Both monotonicity regimes (`MonotoneOn (fun x ↦ h x / x) (Set.Ioi 0)` from the Section 3
  Corollary and `MonotoneOn h (Set.Ioi 0)` / `Monotone h` from
  `\label{theorem:negative-linear-a-intro}`) are proved directly and unconditionally.
-/

public section

namespace Papers.arxiv_2504_19751

open SimpleGraph Filter Asymptotics

/-! ### 1. Homomorphism Monotonicity of Tree-Chromatic Number -/

section HomomorphismTreeChromatic

/-- Pulling back a tree decomposition of `H` along a graph homomorphism `f : G →g H` preserves
bag `k`-colorability. -/
theorem hasTreeChromaticNumLe_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {k : ℕ} (hH : H.HasTreeChromaticNumLe k) :
    G.HasTreeChromaticNumLe k := by
  obtain ⟨n, T, X, hTD, hcol⟩ := hasTreeChromaticNumLe_iff.mp hH
  let X' : Fin n → Set V := fun t ↦ f ⁻¹' X t
  have hTD' : G.IsTreeDecomposition T X' := by
    refine isTreeDecomposition_iff.mpr ⟨hTD.isTree, ?_, ?_, ?_⟩
    · ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_preimage, X']
      exact hTD.exists_mem_of_vertex (f u)
    · intro u v hadj
      exact hTD.exists_bag_of_adj (f.map_rel hadj)
    · exact fun u ↦ hTD.preconnected_fiber (f u)
  refine hasTreeChromaticNumLe_iff.mpr ⟨n, T, X', hTD', fun t ↦ ?_⟩
  let φ : G.induce (X' t) →g H.induce (X t) :=
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      map_rel' := fun hadj ↦ f.map_rel hadj }
  exact (hcol t).of_hom φ

/-- If there exists a graph homomorphism `f : G →g H` between finite simple graphs, then
`G.treeChromaticNum ≤ H.treeChromaticNum`. -/
theorem treeChromaticNum_le_of_hom {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    G.treeChromaticNum ≤ H.treeChromaticNum :=
  treeChromaticNum_le_iff.mpr
    (hasTreeChromaticNumLe_of_hom f H.hasTreeChromaticNumLe_treeChromaticNum)

end HomomorphismTreeChromatic

/-! ### 2. Vertex Blowups of Simple Graphs -/

section GraphBlowup

/-- The projection homomorphism `(G.blowup w) →g G` mapping each blown-up vertex `⟨v, i⟩` to
its base vertex `v`. -/
def graphBlowupFstHom {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    G.blowup w →g G where
  toFun := Sigma.fst
  map_rel' h := SimpleGraph.blowup_adj.mp h

/-- Definitional expansion of `graphBlowupFstHom`. -/
theorem graphBlowupFstHom_def {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    (graphBlowupFstHom G w : ((v : V) × Fin (w v)) → V) = Sigma.fst := by
  unfold graphBlowupFstHom
  rfl

/-- Evaluation of `graphBlowupFstHom` on a blown-up vertex. -/
@[simp, grind =]
theorem graphBlowupFstHom_apply {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (x : (v : V) × Fin (w v)) :
    graphBlowupFstHom G w x = x.1 := by
  unfold graphBlowupFstHom
  rfl

private lemma card_graphBlowup {V : Type*} [Fintype V] (w : V → ℕ) :
    Fintype.card ((v : V) × Fin (w v)) = ∑ v : V, w v := by
  simp [Fintype.card_sigma]

/-- If every independent set of `G` has total `w`-weight at most `M`, then the independence
number of `G.blowup w` is at most `M`. -/
theorem indepNum_graphBlowup_le {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℕ)
    {M : ℕ} (hw : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, w v ≤ M) :
    (G.blowup w).indepNum ≤ M := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨A, hA⟩ := (G.blowup w).exists_isNIndepSet_indepNum
  let IA : Finset V := A.image Sigma.fst
  have hIA_ind : G.IsIndepSet (IA : Set V) := by
    rintro u hu v hv hne hadj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hA.isIndepSet ha hb (fun hab ↦ hne (congrArg Sigma.fst hab))
      (SimpleGraph.blowup_adj.mpr hadj)
  have hsub : A ⊆ IA.sigma (fun v ↦ (Finset.univ : Finset (Fin (w v)))) := by
    intro x hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hx, Finset.mem_univ x.2⟩
  calc (G.blowup w).indepNum
      = A.card := hA.card_eq.symm
    _ ≤ (IA.sigma (fun v ↦ (Finset.univ : Finset (Fin (w v))))).card := Finset.card_le_card hsub
    _ = ∑ v ∈ IA, w v := by simp [Finset.card_sigma]
    _ ≤ M := hw IA hIA_ind

end GraphBlowup

/-! ### 3. Boundary Counterexample at `k = 1` and Repaired Burling Blowups for `2 ≤ k` -/

section BurlingBlowup

/-- Every simple graph on a vertex type of cardinality `1` has tree-chromatic number `1`. -/
theorem treeChromaticNum_eq_one_of_card_eq_one {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcard : Nat.card V = 1) :
    H.treeChromaticNum = 1 := by
  have hpos : 0 < Nat.card V := by omega
  have : Nonempty V := (Nat.card_pos_iff.mp hpos).1
  have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hbot : H = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    exact fun hadj ↦ H.ne_of_adj hadj (hsub.elim u v)
  rw [hbot]
  exact treeChromaticNum_bot

/-- No simple graph on `1` vertex can have tree-chromatic number `2`. -/
theorem not_exists_graph_card_one_treeChromaticNum_two :
    ¬ ∃ (V : Type*) (_ : Finite V) (H : SimpleGraph V),
      Nat.card V = 1 ∧ H.treeChromaticNum = 2 := by
  rintro ⟨V, hfin, H, hcard, hχ⟩
  have h1 := @treeChromaticNum_eq_one_of_card_eq_one V hfin H hcard
  omega

/-- The Burling blowup statement cannot hold for all `1 ≤ k`, because at `k = 1` the prescribed
vertex count is `1`, whereas no `1`-vertex graph has tree-chromatic number `2`. -/
theorem not_forall_pos_exists_burlingBlowup_properties :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∃ (V : Type*) (_ : Fintype V) (H : SimpleGraph V),
        (Fintype.card V : ℝ) = ((k : ℝ) + 1) / 2 * (2 : ℝ) ^ (2 ^ (k - 1) - 1) ∧
        (H.indepNum : ℝ) ≤ (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) ∧
        (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) <
          4 * (Fintype.card V : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) ∧
        H.treeChromaticNum = 2 := by
  intro hall
  obtain ⟨V, hfin, H, hcard, _, _, hχ⟩ := hall 1 le_rfl
  let _ : Fintype V := hfin
  have hcard_nat : Nat.card V = 1 := by
    rw [Nat.card_eq_fintype_card]
    norm_num at hcard
    exact hcard
  exact not_exists_graph_card_one_treeChromaticNum_two ⟨V, inferInstance, H, hcard_nat, hχ⟩

private lemma k_le_two_pow_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    k ≤ 2 ^ (2 ^ (k - 1) - 1) := by
  have h1 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
  have h2 : k - 1 ≤ 2 ^ (k - 1) - 1 := by omega
  have h3 : k - 1 < 2 ^ (2 ^ (k - 1) - 1) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) h2)
  omega

private lemma burlingBlowup_two_mul_card_lt {k N : ℕ} (hk : 2 ≤ k)
    (hN : 2 * N = (k + 1) * 2 ^ (2 ^ (k - 1) - 1)) :
    2 * N < 2 ^ (2 ^ k) := by
  let m : ℕ := 2 ^ (k - 1)
  have hm_ge : 2 ≤ m := by
    dsimp only [m]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hk_le_m : k ≤ m := by
    have hlt : k - 1 < m := Nat.lt_two_pow_self
    omega
  have hk1_lt : k + 1 < 2 ^ (m + 1) :=
    (Nat.add_le_add_right hk_le_m 1).trans_lt Nat.lt_two_pow_self
  have hexp : (m + 1) + (m - 1) = 2 ^ k := by
    have hsum : (m + 1) + (m - 1) = 2 * m := by omega
    rw [hsum]
    dsimp only [m]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ']
  calc 2 * N
      = (k + 1) * 2 ^ (m - 1) := hN
    _ < 2 ^ (m + 1) * 2 ^ (m - 1) :=
        Nat.mul_lt_mul_of_pos_right hk1_lt (Nat.two_pow_pos _)
    _ = 2 ^ ((m + 1) + (m - 1)) := (pow_add 2 (m + 1) (m - 1)).symm
    _ = 2 ^ (2 ^ k) := by rw [hexp]

private lemma exists_burlingBlowup_full {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
      3 ≤ Fintype.card V ∧
      k < Fintype.card V ∧
      Fintype.card V < 2 ^ (2 ^ k) ∧
      (Fintype.card V : ℝ) = ((k : ℝ) + 1) / 2 * (2 : ℝ) ^ (2 ^ (k - 1) - 1) ∧
      0 < Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) ∧
      Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) < (k : ℝ) ∧
      (H.indepNum : ℝ) ≤ (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) ∧
      (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) <
        4 * (Fintype.card V : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) ∧
      H.edgeSet.Nonempty ∧
      H.treeChromaticNum = 2 := by
  obtain ⟨w, hw_pos, hw_sum, hw_ind⟩ := exists_weight_burlingGraph k (by omega)
  let V := (v : BurlingVertex k) × Fin (w v)
  let H : SimpleGraph V := (burlingGraph k).blowup w
  have h2N : 2 * Fintype.card V = (k + 1) * 2 ^ (2 ^ (k - 1) - 1) := by
    rw [card_graphBlowup]
    exact hw_sum
  have hpow_ge : 2 ≤ 2 ^ (2 ^ (k - 1) - 1) := by
    have h1 : 2 ≤ 2 ^ (k - 1) :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ (k - 1) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcard_ge3 : 3 ≤ Fintype.card V := by
    have h6 : 6 ≤ (k + 1) * 2 ^ (2 ^ (k - 1) - 1) :=
      Nat.mul_le_mul (by omega : 3 ≤ k + 1) hpow_ge
    omega
  have hk_lt_card : k < Fintype.card V := by
    have hk_pow := k_le_two_pow_two_pow_sub_one hk
    have hmul : (2 + 1) * k ≤ (k + 1) * 2 ^ (2 ^ (k - 1) - 1) :=
      Nat.mul_le_mul (by omega : 2 + 1 ≤ k + 1) hk_pow
    omega
  have hcard_lt : Fintype.card V < 2 ^ (2 ^ k) := by
    have h2lt := burlingBlowup_two_mul_card_lt hk h2N
    omega
  have hcard_real : (Fintype.card V : ℝ) = ((k : ℝ) + 1) / 2 * (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by
    have hcast : (2 : ℝ) * (Fintype.card V : ℝ) =
        ((k : ℝ) + 1) * (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by exact_mod_cast h2N
    linarith
  have hb : (1 : ℝ) < 2 := by norm_num
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have h2_lt_N : (2 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 2 < Fintype.card V)
  have h1_lt_logN : 1 < Real.logb 2 (Fintype.card V : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one hb).symm
      _ < Real.logb 2 (Fintype.card V : ℝ) := Real.logb_lt_logb hb (by norm_num) h2_lt_N
  have hloglog_pos : 0 < Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) :=
    Real.logb_pos hb h1_lt_logN
  have hN_lt_pow : (Fintype.card V : ℝ) < (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hcard_lt
  have hlogN_lt : Real.logb 2 (Fintype.card V : ℝ) < (2 : ℝ) ^ k := by
    calc Real.logb 2 (Fintype.card V : ℝ)
        < Real.logb 2 ((2 : ℝ) ^ (2 ^ k)) := Real.logb_lt_logb hb hN_pos hN_lt_pow
      _ = ((2 ^ k : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 (2 ^ k)
      _ = (2 : ℝ) ^ k := by rw [Real.logb_self_eq_one hb, mul_one]; norm_cast
  have hloglog_lt_k : Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) < (k : ℝ) := by
    calc Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ))
        < Real.logb 2 ((2 : ℝ) ^ k) :=
          Real.logb_lt_logb hb (zero_lt_one.trans h1_lt_logN) hlogN_lt
      _ = (k : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 k
      _ = (k : ℝ) := by rw [Real.logb_self_eq_one hb, mul_one]
  have hind_nat : H.indepNum ≤ 2 ^ (2 ^ (k - 1) - 1) :=
    indepNum_graphBlowup_le (burlingGraph k) w hw_ind
  have hind_real : (H.indepNum : ℝ) ≤ (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) := by
    have hind_cast : (H.indepNum : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by exact_mod_cast hind_nat
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have heq : (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) =
        (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by
      rw [hcard_real]
      field_simp
    linarith
  have hfrac_lt : (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) <
      4 * (Fintype.card V : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) := by
    let L := Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ))
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hk1_pos hloglog_pos]
    have hL_lt : L < 2 * ((k : ℝ) + 1) := by
      dsimp only [L]
      linarith
    nlinarith
  obtain ⟨u, v, hadj_uv⟩ := exists_adj_burlingGraph k hk
  let a : V := ⟨u, ⟨0, hw_pos u⟩⟩
  let b : V := ⟨v, ⟨0, hw_pos v⟩⟩
  have hadj_ab : H.Adj a b := SimpleGraph.blowup_adj.mpr hadj_uv
  have hE : H.edgeSet.Nonempty := ⟨s(a, b), H.mem_edgeSet.mpr hadj_ab⟩
  have hχ_le : H.treeChromaticNum ≤ 2 :=
    (treeChromaticNum_le_of_hom (graphBlowupFstHom (burlingGraph k) w)).trans
      (treeChromaticNum_burlingGraph_le_two k (by omega))
  have hχ_ge : 2 ≤ H.treeChromaticNum := two_le_treeChromaticNum_of_adj hadj_ab
  exact ⟨V, inferInstance, H, hcard_ge3, hk_lt_card, hcard_lt, hcard_real, hloglog_pos,
    hloglog_lt_k, hind_real, hfrac_lt, hE, le_antisymm hχ_le hχ_ge⟩

/-- For every `2 ≤ k`, there exists a finite simple graph `H` (constructed as a vertex blowup of
the Burling graph `burlingGraph k`) with exact vertex count
`((k + 1) / 2) * 2 ^ (2 ^ (k - 1) - 1)`, tree-chromatic number `2`, and independence number
bounded by `(2 / (k + 1)) * |V(H)|`, which is strictly smaller than
`4 * |V(H)| / log_2(log_2 |V(H)|)`. -/
theorem exists_burlingBlowup_properties {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
      (Fintype.card V : ℝ) = ((k : ℝ) + 1) / 2 * (2 : ℝ) ^ (2 ^ (k - 1) - 1) ∧
      0 < Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) ∧
      (H.indepNum : ℝ) ≤ (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) ∧
      (2 : ℝ) / ((k : ℝ) + 1) * (Fintype.card V : ℝ) <
        4 * (Fintype.card V : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) ∧
      H.treeChromaticNum = 2 := by
  obtain ⟨V, hfin, H, _, _, _, hcard, hpos, _, hind, hlt, _, hχ⟩ := exists_burlingBlowup_full hk
  exact ⟨V, hfin, H, hcard, hpos, hind, hlt, hχ⟩

end BurlingBlowup

/-! ### 4. Main Negative Theorem (`theorem:negative-linear-a`) -/

section MainNegativeLittleO

private noncomputable abbrev logThreshold : ℝ :=
  Real.exp (Real.exp (2 * |Real.log (Real.log 2)| + 2))

private lemma log_log_sandwich {x : ℝ} (hx : logThreshold ≤ x) :
    0 < Real.log (Real.log x) ∧
      0 < Real.logb 2 (Real.logb 2 x) ∧
      Real.log (Real.log x) / (2 * Real.log 2) ≤ Real.logb 2 (Real.logb 2 x) ∧
      Real.logb 2 (Real.logb 2 x) ≤ 3 * Real.log (Real.log x) / (2 * Real.log 2) := by
  let C₀ : ℝ := |Real.log (Real.log 2)|
  have hC₀ : 0 ≤ C₀ := abs_nonneg _
  have hexp1 : Real.exp (2 * C₀ + 2) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos _).trans_le hexp1
  have hloglog_ge : 2 * C₀ + 2 ≤ Real.log (Real.log x) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp1
    rwa [Real.log_exp] at h
  have hloglog_pos : 0 < Real.log (Real.log x) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb2_eq : Real.logb 2 (Real.logb 2 x) =
      (Real.log (Real.log x) - Real.log (Real.log 2)) / Real.log 2 := by
    rw [Real.logb, Real.logb, Real.log_div hlogx_pos.ne' hlog2_pos.ne']
  have habs_lo : -C₀ ≤ Real.log (Real.log 2) := neg_abs_le _
  have habs_hi : Real.log (Real.log 2) ≤ C₀ := le_abs_self _
  have hnum_lo : Real.log (Real.log x) / 2 ≤ Real.log (Real.log x) - Real.log (Real.log 2) := by
    linarith
  have hnum_hi : Real.log (Real.log x) - Real.log (Real.log 2) ≤
      3 * Real.log (Real.log x) / 2 := by
    linarith
  have hlo : Real.log (Real.log x) / (2 * Real.log 2) ≤ Real.logb 2 (Real.logb 2 x) := by
    rw [hlogb2_eq, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hnum_lo hlog2_pos.le
  have hhi : Real.logb 2 (Real.logb 2 x) ≤ 3 * Real.log (Real.log x) / (2 * Real.log 2) := by
    rw [hlogb2_eq, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hnum_hi hlog2_pos.le
  have hlogb_pos : 0 < Real.logb 2 (Real.logb 2 x) :=
    (div_pos hloglog_pos (by positivity)).trans_le hlo
  exact ⟨hloglog_pos, hlogb_pos, hlo, hhi⟩

/-- Asymptotic equivalence of `o(log(log x))` and `o(log_2(log_2 x))` as `x → ∞`. -/
theorem isLittleO_log_log_iff_logb_two {g : ℝ → ℝ} :
    g =o[atTop] (fun x ↦ Real.log (Real.log x)) ↔
      g =o[atTop] (fun x ↦ Real.logb 2 (Real.logb 2 x)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h
    refine IsLittleO.of_bound fun c hc ↦ ?_
    have hc' : 0 < c / (2 * Real.log 2) := by positivity
    filter_upwards [h.bound hc', eventually_ge_atTop logThreshold] with x hx hM
    obtain ⟨hll_pos, hlb_pos, hlo, _⟩ := log_log_sandwich hM
    rw [Real.norm_of_nonneg hll_pos.le] at hx
    rw [Real.norm_of_nonneg hlb_pos.le]
    calc ‖g x‖
        ≤ c / (2 * Real.log 2) * Real.log (Real.log x) := hx
      _ = c * (Real.log (Real.log x) / (2 * Real.log 2)) := by ring
      _ ≤ c * Real.logb 2 (Real.logb 2 x) :=
          mul_le_mul_of_nonneg_left hlo hc.le
  · intro h
    refine IsLittleO.of_bound fun c hc ↦ ?_
    have hc' : 0 < 2 * Real.log 2 * c / 3 := by positivity
    filter_upwards [h.bound hc', eventually_ge_atTop logThreshold] with x hx hM
    obtain ⟨hll_pos, hlb_pos, _, hhi⟩ := log_log_sandwich hM
    rw [Real.norm_of_nonneg hlb_pos.le] at hx
    rw [Real.norm_of_nonneg hll_pos.le]
    calc ‖g x‖
        ≤ 2 * Real.log 2 * c / 3 * Real.logb 2 (Real.logb 2 x) := hx
      _ ≤ 2 * Real.log 2 * c / 3 * (3 * Real.log (Real.log x) / (2 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hhi hc'.le
      _ = c * Real.log (Real.log x) := by
          field_simp [hlog2_pos.ne']

/-- Asymptotic equivalence of `o(x * log(log x))` and `o(x * log_2(log_2 x))` as `x → ∞`. -/
theorem isLittleO_mul_log_log_iff_logb_two {h : ℝ → ℝ} :
    h =o[atTop] (fun x ↦ x * Real.log (Real.log x)) ↔
      h =o[atTop] (fun x ↦ x * Real.logb 2 (Real.logb 2 x)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hh
    refine IsLittleO.of_bound fun c hc ↦ ?_
    have hc' : 0 < c / (2 * Real.log 2) := by positivity
    filter_upwards [hh.bound hc', eventually_ge_atTop (max 1 logThreshold)] with x hx hM
    have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hM)
    obtain ⟨hll_pos, hlb_pos, hlo, _⟩ := log_log_sandwich ((le_max_right _ _).trans hM)
    rw [Real.norm_of_nonneg (mul_nonneg hx_pos.le hll_pos.le)] at hx
    rw [Real.norm_of_nonneg (mul_nonneg hx_pos.le hlb_pos.le)]
    calc ‖h x‖
        ≤ c / (2 * Real.log 2) * (x * Real.log (Real.log x)) := hx
      _ = c * x * (Real.log (Real.log x) / (2 * Real.log 2)) := by ring
      _ ≤ c * x * Real.logb 2 (Real.logb 2 x) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = c * (x * Real.logb 2 (Real.logb 2 x)) := by ring
  · intro hh
    refine IsLittleO.of_bound fun c hc ↦ ?_
    have hc' : 0 < 2 * Real.log 2 * c / 3 := by positivity
    filter_upwards [hh.bound hc', eventually_ge_atTop (max 1 logThreshold)] with x hx hM
    have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hM)
    obtain ⟨hll_pos, hlb_pos, _, hhi⟩ := log_log_sandwich ((le_max_right _ _).trans hM)
    rw [Real.norm_of_nonneg (mul_nonneg hx_pos.le hlb_pos.le)] at hx
    rw [Real.norm_of_nonneg (mul_nonneg hx_pos.le hll_pos.le)]
    calc ‖h x‖
        ≤ 2 * Real.log 2 * c / 3 * (x * Real.logb 2 (Real.logb 2 x)) := hx
      _ = 2 * Real.log 2 * c / 3 * x * Real.logb 2 (Real.logb 2 x) := by ring
      _ ≤ 2 * Real.log 2 * c / 3 * x * (3 * Real.log (Real.log x) / (2 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = c * (x * Real.log (Real.log x)) := by
          field_simp [hlog2_pos.ne']

/-- Base-`2` form of the main negative theorem: for any positive functions `f, g : ℝ → ℝ` with
`g(x) = o(log_2(log_2 x))` as `x → ∞`, there exists a nonempty finite simple graph `G` satisfying
`G.treewidth > G.treeIndepNum * f(G.treeChromaticNum) * g(G.treewidth)`. -/
theorem exists_graph_treewidth_gt_mul_treex_littleO_logb {f g : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hgo : g =o[atTop] (fun x ↦ Real.logb 2 (Real.logb 2 x))) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      (G.treewidth : ℝ) >
        (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) * g (G.treewidth : ℝ) := by
  have hf2 : 0 < f 2 := hf 2
  have hc : 0 < 1 / (8 * f 2) := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hgo.bound hc)
  let k : ℕ := max 3 (⌈M⌉₊ + 1)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨V₀, hfin₀, H, hcard_ge3, hk_lt_card, _, _, hloglog_pos, _, hind_le, hfrac_lt, hE, hχ⟩ :=
    exists_burlingBlowup_full hk2
  let _ : Fintype V₀ := hfin₀
  let G := oneCompletion H
  have hV₀_ne : Nonempty V₀ := Fintype.card_pos_iff.mp (by omega)
  have hG_ne : Nonempty (V₀ ⊕ Hᶜ.edgeSet) := ⟨.inl (Classical.arbitrary V₀)⟩
  have hnat_card : Nat.card V₀ = Fintype.card V₀ := Nat.card_eq_fintype_card
  have htw_nat : G.treewidth = Fintype.card V₀ - 1 := by
    rw [treewidth_oneCompletion_eq H (by omega), hnat_card]
  have htw_real : (G.treewidth : ℝ) = (Fintype.card V₀ : ℝ) - 1 := by
    rw [htw_nat, Nat.cast_sub (by omega)]
    simp
  have hχ_G : G.treeChromaticNum = 2 := by
    rw [treeChromaticNum_oneCompletion_eq H hE, hχ]
  have hα_G : (G.treeIndepNum : ℝ) <
      4 * (Fintype.card V₀ : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ)) := by
    have hle_nat : G.treeIndepNum ≤ H.indepNum :=
      treeIndepNum_oneCompletion_le_indepNum H (by omega)
    have hle_real : (G.treeIndepNum : ℝ) ≤ (H.indepNum : ℝ) := by exact_mod_cast hle_nat
    exact hle_real.trans_lt (hind_le.trans_lt hfrac_lt)
  have htw_ge_M : M ≤ (G.treewidth : ℝ) := by
    have hk_le_tw : k ≤ G.treewidth := by omega
    have hM_le_k : M ≤ (k : ℝ) := by
      calc M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
        _ ≤ ((⌈M⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 3 (⌈M⌉₊ + 1)
    exact hM_le_k.trans (by exact_mod_cast hk_le_tw)
  have hb : (1 : ℝ) < 2 := by norm_num
  have htw_gt2 : (2 : ℝ) < (G.treewidth : ℝ) := by
    have h3 : 3 ≤ G.treewidth := by
      have : 3 < Fintype.card V₀ := lt_of_le_of_lt (le_max_left 3 _) hk_lt_card
      omega
    exact_mod_cast (by omega : 2 < G.treewidth)
  have hlogb_tw_pos : 0 < Real.logb 2 (Real.logb 2 (G.treewidth : ℝ)) := by
    refine Real.logb_pos hb ?_
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one hb).symm
      _ < Real.logb 2 (G.treewidth : ℝ) := Real.logb_lt_logb hb (by norm_num) htw_gt2
  have hlogb_mono : Real.logb 2 (Real.logb 2 (G.treewidth : ℝ)) ≤
      Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ)) := by
    have htw_le_N : (G.treewidth : ℝ) ≤ (Fintype.card V₀ : ℝ) := by linarith
    refine Real.logb_le_logb_of_le hb ?_
      (Real.logb_le_logb_of_le hb (by linarith) htw_le_N)
    exact Real.logb_pos hb (by linarith)
  have hg_bound : g (G.treewidth : ℝ) ≤
      1 / (8 * f 2) * Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ)) := by
    have hraw := hM (G.treewidth : ℝ) htw_ge_M
    rw [Real.norm_of_nonneg (hg _).le, Real.norm_of_nonneg hlogb_tw_pos.le] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left hlogb_mono hc.le)
  refine ⟨V₀ ⊕ Hᶜ.edgeSet, inferInstance, hG_ne, G, ?_⟩
  rw [hχ_G]
  push_cast
  have hg_pos : 0 < g (G.treewidth : ℝ) := hg _
  have hprod_lt : (G.treeIndepNum : ℝ) * f 2 * g (G.treewidth : ℝ) <
      (4 * (Fintype.card V₀ : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ))) *
        f 2 * (1 / (8 * f 2) * Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ))) := by
    have h1 : (G.treeIndepNum : ℝ) * f 2 <
        (4 * (Fintype.card V₀ : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ))) * f 2 :=
      mul_lt_mul_of_pos_right hα_G hf2
    have h2 : (G.treeIndepNum : ℝ) * f 2 * g (G.treewidth : ℝ) <
        (4 * (Fintype.card V₀ : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ))) *
          f 2 * g (G.treewidth : ℝ) :=
      mul_lt_mul_of_pos_right h1 hg_pos
    refine h2.trans_le (mul_le_mul_of_nonneg_left hg_bound ?_)
    positivity
  have hsimp :
      (4 * (Fintype.card V₀ : ℝ) / Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ))) *
        f 2 * (1 / (8 * f 2) * Real.logb 2 (Real.logb 2 (Fintype.card V₀ : ℝ))) =
      (Fintype.card V₀ : ℝ) / 2 := by
    field_simp [hf2.ne', hloglog_pos.ne']
    ring
  have hN_ge3 : (3 : ℝ) ≤ (Fintype.card V₀ : ℝ) := by exact_mod_cast hcard_ge3
  linarith

/-- For any positive functions `f, g : ℝ → ℝ` with `g(x) = o(log(log x))` as `x → ∞`, there exists
a nonempty finite simple graph `G` satisfying
`G.treewidth > G.treeIndepNum * f(G.treeChromaticNum) * g(G.treewidth)`. -/
theorem exists_graph_treewidth_gt_mul_treex_littleO {f g : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hgo : g =o[atTop] (fun x ↦ Real.log (Real.log x))) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      (G.treewidth : ℝ) >
        (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) * g (G.treewidth : ℝ) :=
  exists_graph_treewidth_gt_mul_treex_littleO_logb hf hg
    (isLittleO_log_log_iff_logb_two.mp hgo)

end MainNegativeLittleO

/-! ### 5. Corollaries, Monotone Main Theorem, and Refutation of `DallardMilanicStorgelQuestion` -/

section CorollariesAndRefutation

/-- For any positive functions `f, h : ℝ → ℝ` such that `x ↦ h x / x` is non-decreasing on
`(0, ∞)` and `h(x) = o(x * log(log x))` as `x → ∞`, there exists a nonempty finite simple graph `G`
satisfying `G.treewidth > h(G.treeIndepNum) * f(G.treeChromaticNum)`. -/
theorem exists_graph_treewidth_gt_mul_treex_of_div_monotone {f h : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) (hh : ∀ x, 0 < h x)
    (hmon : MonotoneOn (fun x ↦ h x / x) (Set.Ioi 0))
    (hho : h =o[atTop] (fun x ↦ x * Real.log (Real.log x))) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      (G.treewidth : ℝ) > h (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then h x / x else h 1
  have hg_of_pos : ∀ {x : ℝ}, 0 < x → g x = h x / x := fun {x} hx ↦
    ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim
  have hg_pos : ∀ x, 0 < g x := by
    intro x
    dsimp only [g]
    split_ifs with hx
    · exact div_pos (hh x) hx
    · exact hh 1
  have hg_littleO : g =o[atTop] (fun x ↦ Real.log (Real.log x)) := by
    refine IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [hho.bound hc, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    rw [hg_of_pos hx_pos, norm_div, Real.norm_of_nonneg hx_pos.le, div_le_iff₀ hx_pos]
    rw [norm_mul, Real.norm_of_nonneg hx_pos.le] at hx
    linarith
  let f' : ℝ → ℝ := fun y ↦ max (f y) (1 / g 1)
  have hf'_pos : ∀ y, 0 < f' y := fun y ↦ (hf y).trans_le (le_max_left _ _)
  obtain ⟨V, hfin, hne, G, hgt⟩ :=
    exists_graph_treewidth_gt_mul_treex_littleO hf'_pos hg_pos hg_littleO
  let _ : Finite V := hfin
  let _ : Nonempty V := hne
  have hα_ge1_nat : 1 ≤ G.treeIndepNum := G.treeIndepNum_pos
  have hα_pos : (0 : ℝ) < (G.treeIndepNum : ℝ) := by exact_mod_cast hα_ge1_nat
  have htw_pos_real : (0 : ℝ) < (G.treewidth : ℝ) := by
    have hrhs_pos :
        0 < (G.treeIndepNum : ℝ) * f' (G.treeChromaticNum : ℝ) * g (G.treewidth : ℝ) :=
      mul_pos (mul_pos hα_pos (hf'_pos _)) (hg_pos _)
    exact hrhs_pos.trans hgt
  have htw_pos_nat : 0 < G.treewidth := by exact_mod_cast htw_pos_real
  have htw_ge1 : (1 : ℝ) ≤ (G.treewidth : ℝ) := by exact_mod_cast htw_pos_nat
  have hg1_le_gtw : g 1 ≤ g (G.treewidth : ℝ) := by
    rw [hg_of_pos zero_lt_one, hg_of_pos htw_pos_real]
    exact hmon zero_lt_one htw_pos_real htw_ge1
  have hone_le_prod : 1 ≤ f' (G.treeChromaticNum : ℝ) * g (G.treewidth : ℝ) := by
    have hg1_pos : 0 < g 1 := hg_pos 1
    calc (1 : ℝ) = 1 / g 1 * g 1 := by field_simp [hg1_pos.ne']
      _ ≤ f' (G.treeChromaticNum : ℝ) * g (G.treewidth : ℝ) :=
          mul_le_mul (le_max_right _ _) hg1_le_gtw hg1_pos.le (hf'_pos _).le
  have hα_le_tw : (G.treeIndepNum : ℝ) ≤ (G.treewidth : ℝ) := by
    have hle : (G.treeIndepNum : ℝ) ≤
        (G.treeIndepNum : ℝ) * (f' (G.treeChromaticNum : ℝ) * g (G.treewidth : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_left hone_le_prod hα_pos.le
    linarith
  have hgα_le_gtw : h (G.treeIndepNum : ℝ) / (G.treeIndepNum : ℝ) ≤ g (G.treewidth : ℝ) := by
    rw [hg_of_pos htw_pos_real]
    exact hmon hα_pos htw_pos_real hα_le_tw
  refine ⟨V, hfin, hne, G, ?_⟩
  have hchain : h (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) ≤
      (G.treeIndepNum : ℝ) * f' (G.treeChromaticNum : ℝ) * g (G.treewidth : ℝ) := by
    have hrewrite : h (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) =
        (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) *
          (h (G.treeIndepNum : ℝ) / (G.treeIndepNum : ℝ)) := by
      field_simp [hα_pos.ne']
    rw [hrewrite]
    have hstep1 : (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) ≤
        (G.treeIndepNum : ℝ) * f' (G.treeChromaticNum : ℝ) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hα_pos.le
    exact mul_le_mul hstep1 hgα_le_gtw (div_nonneg (hh _).le hα_pos.le)
      (mul_nonneg hα_pos.le (hf'_pos _).le)
  exact hchain.trans_lt hgt

/-- Global `Monotone` specialization of `exists_graph_treewidth_gt_mul_treex_of_div_monotone`. -/
theorem exists_graph_treewidth_gt_mul_treex_of_monotone_div {f h : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) (hh : ∀ x, 0 < h x)
    (hmon : Monotone (fun x ↦ h x / x))
    (hho : h =o[atTop] (fun x ↦ x * Real.log (Real.log x))) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      (G.treewidth : ℝ) > h (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) :=
  exists_graph_treewidth_gt_mul_treex_of_div_monotone hf hh (hmon.monotoneOn _) hho

/-- For any positive functions `f, h : ℝ → ℝ` such that `h` is non-decreasing on `(0, ∞)` and
`h(x) = o(x * log(log x))` as `x → ∞`, there exists a nonempty finite simple graph `G` satisfying
`G.treewidth > h(G.treeIndepNum) * f(G.treeChromaticNum)`. -/
theorem exists_graph_treewidth_gt_mul_treex_of_monotoneOn {f h : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) (hh : ∀ x, 0 < h x)
    (hmon : MonotoneOn h (Set.Ioi 0))
    (hho : h =o[atTop] (fun x ↦ x * Real.log (Real.log x))) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      (G.treewidth : ℝ) > h (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) := by
  have hf2 : 0 < f 2 := hf 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < 1 / (32 * Real.log 2 * f 2) := by positivity
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hho.bound hc)
  let B : ℝ := max (max logThreshold (Real.exp 2)) M₁
  let k : ℕ := max 3 (⌈B⌉₊ + 1)
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := le_max_left 3 _
  obtain ⟨V₀, hfin₀, H, hcard_ge3, hk_lt_card, _, hcard_real, hloglog_pos, hloglog_lt_k,
      hind_le, hfrac_lt, hE, hχ⟩ := exists_burlingBlowup_full hk2
  let _ : Fintype V₀ := hfin₀
  let G := oneCompletion H
  have hV₀_ne : Nonempty V₀ := Fintype.card_pos_iff.mp (by omega)
  have hG_ne : Nonempty (V₀ ⊕ Hᶜ.edgeSet) := ⟨.inl (Classical.arbitrary V₀)⟩
  have hnat_card : Nat.card V₀ = Fintype.card V₀ := Nat.card_eq_fintype_card
  have htw_real : (G.treewidth : ℝ) = (Fintype.card V₀ : ℝ) - 1 := by
    rw [treewidth_oneCompletion_eq H (by omega), hnat_card, Nat.cast_sub (by omega)]
    simp
  have hχ_G : G.treeChromaticNum = 2 := by
    rw [treeChromaticNum_oneCompletion_eq H hE, hχ]
  let N : ℝ := (Fintype.card V₀ : ℝ)
  let L : ℝ := Real.logb 2 (Real.logb 2 N)
  let X : ℝ := 4 * N / L
  have hα_pos : (0 : ℝ) < (G.treeIndepNum : ℝ) := by exact_mod_cast G.treeIndepNum_pos
  have hα_lt_X : (G.treeIndepNum : ℝ) < X := by
    have hle_nat : G.treeIndepNum ≤ H.indepNum :=
      treeIndepNum_oneCompletion_le_indepNum H (by omega)
    have hle_real : (G.treeIndepNum : ℝ) ≤ (H.indepNum : ℝ) := by exact_mod_cast hle_nat
    exact hle_real.trans_lt (hind_le.trans_lt hfrac_lt)
  have hX_pos : 0 < X := hα_pos.trans hα_lt_X
  have hh_mono : h (G.treeIndepNum : ℝ) ≤ h X := hmon hα_pos hX_pos hα_lt_X.le
  have hB_le_k : B ≤ (k : ℝ) := by
    calc B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      _ ≤ ((⌈B⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 3 (⌈B⌉₊ + 1)
  have hk_lt_N : (k : ℝ) < N := by
    dsimp only [N]
    exact_mod_cast hk_lt_card
  have hN_ge16 : (16 : ℝ) ≤ N := by
    have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by
      have h3 : 3 ≤ 2 ^ (k - 1) - 1 := by
        have h4 : 4 ≤ 2 ^ (k - 1) :=
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by exact_mod_cast Nat.pow_le_pow_right (by omega) h3
    have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    dsimp only [N]
    rw [hcard_real]
    nlinarith
  have hb : (1 : ℝ) < 2 := by norm_num
  have hL_ge2 : 2 ≤ L := by
    have hlogN_ge4 : 4 ≤ Real.logb 2 N := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one hb]; ring
        _ ≤ Real.logb 2 N := Real.logb_le_logb_of_le hb (by norm_num) (by norm_num; exact hN_ge16)
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one hb]; ring
      _ ≤ L := Real.logb_le_logb_of_le hb (by norm_num) (by norm_num; exact hlogN_ge4)
  have hX_gt_k : (k : ℝ) < X := by
    have hdiv : (k : ℝ) < 4 * N / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [lt_div_iff₀ hk_pos]
      have hN_quad : ((k : ℝ) + 1) * (k : ℝ) / 2 ≤ N := by
        have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by
          exact_mod_cast k_le_two_pow_two_pow_sub_one hk2
        dsimp only [N]
        rw [hcard_real]
        nlinarith
      nlinarith
    exact hdiv.trans (div_lt_div_of_pos_left (by positivity) hloglog_pos hloglog_lt_k)
  have hX_le_Nsq : X ≤ N ^ 2 := by
    have hX_le_2N : X ≤ 2 * N := by
      dsimp only [X]
      rw [div_le_iff₀ hloglog_pos]
      nlinarith
    nlinarith
  have hB_lt_X : B < X := hB_le_k.trans_lt hX_gt_k
  have hB_lt_N : B < N := hB_le_k.trans_lt hk_lt_N
  have hexp2_le_X : Real.exp 2 ≤ X :=
    ((le_max_right logThreshold (Real.exp 2)).trans (le_max_left _ M₁)).trans hB_lt_X.le
  have hexp2_le_N : Real.exp 2 ≤ N :=
    ((le_max_right logThreshold (Real.exp 2)).trans (le_max_left _ M₁)).trans hB_lt_N.le
  have hthresh_le_N : logThreshold ≤ N :=
    ((le_max_left logThreshold (Real.exp 2)).trans (le_max_left _ M₁)).trans hB_lt_N.le
  have hlogX_ge2 : 2 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 2) hexp2_le_X
    rwa [Real.log_exp] at h
  have hlogN_ge2 : 2 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 2) hexp2_le_N
    rwa [Real.log_exp] at h
  have hlogX_le_sq : Real.log X ≤ (Real.log N) ^ 2 := by
    calc Real.log X
        ≤ Real.log (N ^ 2) := Real.log_le_log hX_pos hX_le_Nsq
      _ = 2 * Real.log N := by rw [Real.log_pow]; ring
      _ ≤ (Real.log N) ^ 2 := by nlinarith
  have hloglogX_le : Real.log (Real.log X) ≤ 4 * Real.log 2 * L := by
    obtain ⟨_, _, hlo, _⟩ := log_log_sandwich hthresh_le_N
    have hllN_le : Real.log (Real.log N) ≤ 2 * Real.log 2 * L := by
      have hpos : 0 < 2 * Real.log 2 := by positivity
      have hlo' := (div_le_iff₀ hpos).mp hlo
      dsimp only [L]
      linarith
    calc Real.log (Real.log X)
        ≤ Real.log ((Real.log N) ^ 2) := Real.log_le_log (by linarith) hlogX_le_sq
      _ = 2 * Real.log (Real.log N) := by rw [Real.log_pow]; ring
      _ ≤ 4 * Real.log 2 * L := by linarith
  have hloglogX_pos : 0 < Real.log (Real.log X) := by
    refine Real.log_pos ?_
    linarith
  have hXll_le : X * Real.log (Real.log X) ≤ 16 * Real.log 2 * N := by
    calc X * Real.log (Real.log X)
        ≤ (4 * N / L) * (4 * Real.log 2 * L) :=
          mul_le_mul_of_nonneg_left hloglogX_le hX_pos.le
      _ = 16 * Real.log 2 * N := by
          field_simp [hloglog_pos.ne']
          ring
  have hhX_le : h X ≤ N / (2 * f 2) := by
    have hM₁_le_X : M₁ ≤ X := (le_max_right _ M₁).trans hB_lt_X.le
    have hraw := hM₁ X hM₁_le_X
    rw [Real.norm_of_nonneg (hh X).le,
      Real.norm_of_nonneg (mul_nonneg hX_pos.le hloglogX_pos.le)] at hraw
    calc h X
        ≤ 1 / (32 * Real.log 2 * f 2) * (X * Real.log (Real.log X)) := hraw
      _ ≤ 1 / (32 * Real.log 2 * f 2) * (16 * Real.log 2 * N) :=
          mul_le_mul_of_nonneg_left hXll_le hc.le
      _ = N / (2 * f 2) := by
          field_simp [hlog2_pos.ne', hf2.ne']
          ring
  refine ⟨V₀ ⊕ Hᶜ.edgeSet, inferInstance, hG_ne, G, ?_⟩
  rw [hχ_G]
  push_cast
  have hprod_le : h (G.treeIndepNum : ℝ) * f 2 ≤ N / 2 := by
    calc h (G.treeIndepNum : ℝ) * f 2
        ≤ (N / (2 * f 2)) * f 2 := mul_le_mul_of_nonneg_right (hh_mono.trans hhX_le) hf2.le
      _ = N / 2 := by field_simp [hf2.ne']
  have hN_ge3 : (3 : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast hcard_ge3
  linarith

/-- Global `Monotone` version of the introductory main theorem: for any positive functions
`f, h : ℝ → ℝ` such that `h` is non-decreasing and `h(x) = o(x * log(log x))` as `x → ∞`, there
exists a nonempty finite simple graph `G` satisfying
`G.treewidth > h(G.treeIndepNum) * f(G.treeChromaticNum)`. -/
theorem exists_graph_treewidth_gt_mul_treex_of_monotone {f h : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) (hh : ∀ x, 0 < h x)
    (hmon : Monotone h)
    (hho : h =o[atTop] (fun x ↦ x * Real.log (Real.log x))) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      (G.treewidth : ℝ) > h (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) :=
  exists_graph_treewidth_gt_mul_treex_of_monotoneOn hf hh (hmon.monotoneOn _) hho

private lemma max_one_id_littleO_mul_log_log :
    (fun x : ℝ ↦ max 1 x) =o[atTop] (fun x ↦ x * Real.log (Real.log x)) := by
  refine IsLittleO.of_bound fun c hc ↦ ?_
  let M : ℝ := max 1 (Real.exp (Real.exp (1 / c + 1)))
  filter_upwards [eventually_ge_atTop M] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hexp : Real.exp (Real.exp (1 / c + 1)) ≤ x := (le_max_right _ _).trans hx
  have hlogx : Real.exp (1 / c + 1) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hll : 1 / c + 1 ≤ Real.log (Real.log x) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogx
    rwa [Real.log_exp] at h
  have hll_pos : 0 < Real.log (Real.log x) := by
    have : 0 < 1 / c := by positivity
    linarith
  rw [max_eq_right hx1, Real.norm_of_nonneg hx_pos.le,
    Real.norm_of_nonneg (mul_nonneg hx_pos.le hll_pos.le)]
  have hc_ll : 1 ≤ c * Real.log (Real.log x) := by
    calc (1 : ℝ) = c * (1 / c) := by field_simp [hc.ne']
      _ ≤ c * Real.log (Real.log x) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  calc x = 1 * x := (one_mul x).symm
    _ ≤ (c * Real.log (Real.log x)) * x := mul_le_mul_of_nonneg_right hc_ll hx_pos.le
    _ = c * (x * Real.log (Real.log x)) := by ring

/-- Strong discrete form of the main negative result: in every universe `u` and for every function
`f : ℕ → ℕ`, there exists a nonempty finite simple graph `G` satisfying
`G.treewidth > G.treeIndepNum * f G.treeChromaticNum`. -/
theorem exists_graph_treewidth_gt_treeIndepNum_mul_nat.{u} (f : ℕ → ℕ) :
    ∃ (V : Type u) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      G.treewidth > G.treeIndepNum * f G.treeChromaticNum := by
  let fR : ℝ → ℝ := fun x ↦ (f ⌊x⌋₊ : ℝ) + 1
  have hfR_pos : ∀ x, 0 < fR x := fun x ↦ by dsimp only [fR]; positivity
  let hR : ℝ → ℝ := fun x ↦ max 1 x
  have hhR_pos : ∀ x, 0 < hR x := fun x ↦ zero_lt_one.trans_le (le_max_left 1 x)
  have hhR_mono : Monotone hR := fun a b hab ↦ max_le_max le_rfl hab
  obtain ⟨V₀, hfin₀, hne₀, G₀, hgt⟩ :=
    exists_graph_treewidth_gt_mul_treex_of_monotone hfR_pos hhR_pos hhR_mono
      max_one_id_littleO_mul_log_log
  let _ : Finite V₀ := hfin₀
  let _ : Nonempty V₀ := hne₀
  have hα_ge1 : (1 : ℝ) ≤ (G₀.treeIndepNum : ℝ) := by exact_mod_cast G₀.treeIndepNum_pos
  have hhR_eq : hR (G₀.treeIndepNum : ℝ) = (G₀.treeIndepNum : ℝ) := max_eq_right hα_ge1
  have hfR_eq : fR (G₀.treeChromaticNum : ℝ) = (f G₀.treeChromaticNum : ℝ) + 1 := by
    simp [fR]
  have hgt_real : ((G₀.treeIndepNum * f G₀.treeChromaticNum : ℕ) : ℝ) < (G₀.treewidth : ℝ) := by
    rw [hhR_eq, hfR_eq] at hgt
    push_cast
    nlinarith
  have hgt_nat : G₀.treeIndepNum * f G₀.treeChromaticNum < G₀.treewidth := by
    exact_mod_cast hgt_real
  let V : Type u := ULift.{u} V₀
  have hfin : Finite V := Finite.of_equiv V₀ Equiv.ulift.symm
  have hne : Nonempty V := ⟨ULift.up (Classical.arbitrary V₀)⟩
  let G : SimpleGraph V := G₀.comap ULift.down
  let iso : G ≃g G₀ := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  refine ⟨V, hfin, hne, G, ?_⟩
  rw [iso.treewidth_eq, iso.treeIndepNum_eq, iso.treeChromaticNum_eq]
  exact hgt_nat

/-- Negative answer to the Dallard–Milanič–Štorgel question in every universe `u`. -/
theorem not_dallardMilanicStorgelQuestion.{u} : ¬ DallardMilanicStorgelQuestion.{u} := by
  rw [dallardMilanicStorgelQuestion_iff]
  intro hall
  obtain ⟨V, hfin, hne, G, hgt⟩ := exists_graph_treewidth_gt_treeIndepNum_mul_nat.{u} id
  have hle := @hall V hfin hne G
  dsimp only [id] at hgt
  omega

/-- Concrete non-vacuity witness showing that the hypotheses of both
`exists_graph_treewidth_gt_mul_treex_of_div_monotone` and
`exists_graph_treewidth_gt_mul_treex_of_monotoneOn` are jointly satisfied by explicit superlinear
functions (`f x = Real.exp x` and `h x = if 0 < x then x * (1 + x / (x + 1)) else 1`) and yield a
nonempty finite graph violating the corresponding bound. -/
theorem exists_div_monotone_counterexample_witness :
    let f : ℝ → ℝ := Real.exp
    let h : ℝ → ℝ := fun x ↦ if 0 < x then x * (1 + x / (x + 1)) else 1
    (∀ x, 0 < f x) ∧
      (∀ x, 0 < h x) ∧
      StrictMonoOn (fun x ↦ h x / x) (Set.Ioi 0) ∧
      MonotoneOn (fun x ↦ h x / x) (Set.Ioi 0) ∧
      MonotoneOn h (Set.Ioi 0) ∧
      (h =o[atTop] (fun x ↦ x * Real.log (Real.log x))) ∧
      ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
        (G.treewidth : ℝ) > h (G.treeIndepNum : ℝ) * f (G.treeChromaticNum : ℝ) := by
  dsimp only
  let f : ℝ → ℝ := Real.exp
  let h : ℝ → ℝ := fun x ↦ if 0 < x then x * (1 + x / (x + 1)) else 1
  have hh_of_pos : ∀ {x : ℝ}, 0 < x → h x = x * (1 + x / (x + 1)) := fun {x} hx ↦
    ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim
  have hf : ∀ x, 0 < f x := Real.exp_pos
  have hh : ∀ x, 0 < h x := by
    intro x
    dsimp only [h]
    split_ifs with hx
    · positivity
    · norm_num
  have hstrict_div : StrictMonoOn (fun x ↦ h x / x) (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := ha
    have hb_pos : 0 < b := hb
    have ha_eq : h a / a = 1 + a / (a + 1) := by
      rw [hh_of_pos ha_pos, mul_div_cancel_left₀ _ ha_pos.ne']
    have hb_eq : h b / b = 1 + b / (b + 1) := by
      rw [hh_of_pos hb_pos, mul_div_cancel_left₀ _ hb_pos.ne']
    dsimp only
    rw [ha_eq, hb_eq]
    have hlt_frac : a / (a + 1) < b / (b + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hmon_div : MonotoneOn (fun x ↦ h x / x) (Set.Ioi 0) := hstrict_div.monotoneOn
  have hmon_h : MonotoneOn h (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := ha
    have hb_pos : 0 < b := hb
    have hdiv := hmon_div ha hb hab
    have ha_id : h a = a * (h a / a) := by field_simp [ha_pos.ne']
    have hb_id : h b = b * (h b / b) := by field_simp [hb_pos.ne']
    rw [ha_id, hb_id]
    exact mul_le_mul hab hdiv (div_nonneg (hh a).le ha_pos.le) hb_pos.le
  have hho : h =o[atTop] (fun x ↦ x * Real.log (Real.log x)) := by
    refine IsLittleO.of_bound fun c hc ↦ ?_
    let M : ℝ := max 1 (Real.exp (Real.exp (2 / c + 1)))
    filter_upwards [eventually_ge_atTop M] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hexp : Real.exp (Real.exp (2 / c + 1)) ≤ x := (le_max_right _ _).trans hx
    have hlogx : Real.exp (2 / c + 1) ≤ Real.log x := by
      have h' := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at h'
    have hll : 2 / c + 1 ≤ Real.log (Real.log x) := by
      have h' := Real.log_le_log (Real.exp_pos _) hlogx
      rwa [Real.log_exp] at h'
    have hll_pos : 0 < Real.log (Real.log x) := by
      have : 0 < 2 / c := by positivity
      linarith
    have hh_le_2x : h x ≤ 2 * x := by
      rw [hh_of_pos hx_pos]
      have hfrac : x / (x + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    rw [Real.norm_of_nonneg (hh x).le,
      Real.norm_of_nonneg (mul_nonneg hx_pos.le hll_pos.le)]
    have hc_ll : 2 ≤ c * Real.log (Real.log x) := by
      calc (2 : ℝ) = c * (2 / c) := by field_simp [hc.ne']
        _ ≤ c * Real.log (Real.log x) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    calc h x ≤ 2 * x := hh_le_2x
      _ ≤ (c * Real.log (Real.log x)) * x := mul_le_mul_of_nonneg_right hc_ll hx_pos.le
      _ = c * (x * Real.log (Real.log x)) := by ring
  exact ⟨hf, hh, hstrict_div, hmon_div, hmon_h, hho,
    exists_graph_treewidth_gt_mul_treex_of_div_monotone hf hh hmon_div hho⟩

end CorollariesAndRefutation

end Papers.arxiv_2504_19751
