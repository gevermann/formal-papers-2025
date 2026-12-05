module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Brodutch, Gregory Baimetov, Edwin
   Tham, Nicolas Delfosse, "Recursive Clifford noise reduction", arXiv:2511.22624,
   https://arxiv.org/abs/2511.22624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22624.CliNRTree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformly Bounded CliNR Trees, Proposition 2, and Lemmas 5–6

Formalization of Definition 1 (`def:bounded`, `eq:T`, `eq:R`), Algorithm 2 (`algo:bounded`),
Proposition 2 (`main.tex:578-597`), Lemma 5 (`lemma:logicalbounded`, `main.tex:600-627`), and
Lemma 6 (`lemma:gateoverheadbound`, `main.tex:633-653`) of Brodutch, Baimetov, Tham, and
Delfosse, *Recursive Clifford noise reduction* (`arXiv:2511.22624`), together with compiling
counterexamples to the source discrepancies documented in `README.md` `## Formalization Notes`
and their sharp repairs.

## Main definitions

- `Papers.arxiv_2511_22624.paperT`: literal fanout `T(p, n)` of `eq:T` (`main.tex:504`).
- `Papers.arxiv_2511_22624.betaFactor` and `Papers.arxiv_2511_22624.repairedT`:
  repaired fanout `T*(p, n) = ⌊2 / (18(4 A_V n + 2 B_V)p + 3 A_I n p)⌋₊` accounting for the
  factor `1 / (1 - m p) < 2` omitted in `eq:T`.
- `Papers.arxiv_2511_22624.paramR`: check count `R(p, n)` of `eq:R` (`main.tex:508-509`).
- `Papers.arxiv_2511_22624.leafCount`, `Papers.arxiv_2511_22624.buildUniformTree`, and
  `Papers.arxiv_2511_22624.uniformlyBoundedTree`: Algorithm 2 (`algo:bounded`).

## Main results

- `Papers.arxiv_2511_22624.proposition2_uniformTree_properties`: sharp repaired Proposition 2.
- `Papers.arxiv_2511_22624.prop2_upper_bound_counterexample` and
  `Papers.arxiv_2511_22624.prop2_lower_bound_counterexample`: counterexamples to literal
  bullet 1 of Proposition 2 (`s_{D, j} ≤ 2/(3p)` and `s_{D, j} ≥ 1/(2p)`).
- `Papers.arxiv_2511_22624.lemma_logical_bounded` and
  `Papers.arxiv_2511_22624.lemma_logical_bounded_closedForm`: sharp repaired Lemma 5.
- `Papers.arxiv_2511_22624.lemma5_paperT_eq_zero_counterexample`,
  `Papers.arxiv_2511_22624.lemma5_paperT_invariant_counterexample`, and
  `Papers.arxiv_2511_22624.lemma5_dropped_ceiling_counterexample`: counterexamples to the
  three distinct defects in literal Lemma 5.
- `Papers.arxiv_2511_22624.lemma_gate_overhead_bounded` and
  `Papers.arxiv_2511_22624.lemma_gate_overhead_small_mp`: Lemma 6 (`≤ 2 * 12^D`, proved via
  the exact level-sum bound `≤ (47/20) * 6^D`) and the sharp small-`m p` bound `≤ 4^D`.
- `Papers.arxiv_2511_22624.thm1_intermediate_bound_counterexample`: counterexample to the
  intermediate inequality `2 * 12^D < 24 * ⌈(sp)^4⌉₊` in `main.tex:322`.
-/

public section

namespace Papers.arxiv_2511_22624

/-! ### 1. Definition 1 parameters (`eq:T`, `eq:R`) and ceiling-division arithmetic -/

/-- Literal fanout parameter `T(p, n)` of `eq:T` (`main.tex:504`):
`⌊2 / (9 (4 A_V n + 2 B_V) p + 3 A_I n p)⌋₊`. -/
@[expose] noncomputable def paperT (c : ImplementationConstants) (p : ℝ) (n : ℕ) : ℕ :=
  ⌊2 / (9 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p +
      3 * (c.aI : ℝ) * (n : ℝ) * p)⌋₊

/-- Linear coefficient `β(c, n) = (18 (4 A_V n + 2 B_V) + 3 A_I n) / 2` governing the repaired
fanout `repairedT` and per-block logical error bound `(2 / 3) * β(c, n) * p`. -/
@[expose] noncomputable def betaFactor (c : ImplementationConstants) (n : ℕ) : ℝ :=
  (18 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) + 3 * (c.aI : ℝ) * (n : ℝ)) / 2

theorem betaFactor_eq_div (c : ImplementationConstants) (n : ℕ) :
    betaFactor c n =
      (18 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) + 3 * (c.aI : ℝ) * (n : ℝ)) / 2 := rfl

theorem betaFactor_nonneg (c : ImplementationConstants) (n : ℕ) : 0 ≤ betaFactor c n := by
  unfold betaFactor; positivity

/-- Repaired fanout parameter `T*(p, n) = ⌊2 / (18 (4 A_V n + 2 B_V) p + 3 A_I n p)⌋₊
= ⌊1 / (β(c, n) * p)⌋₊`, incorporating the factor `1 / (1 - m p) < 2` omitted in `eq:T`. -/
@[expose] noncomputable def repairedT (c : ImplementationConstants) (p : ℝ) (n : ℕ) : ℕ :=
  ⌊2 / (18 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p +
      3 * (c.aI : ℝ) * (n : ℝ) * p)⌋₊

/-- Stabilizer check count `R(p, n)` of `eq:R` (`main.tex:508-509`):
`⌈log_2(p A_P n (1 - 2/3) + 2/3) - log_2(2 A_V n p)⌉₊`. -/
@[expose] noncomputable def paramR (c : ImplementationConstants) (p : ℝ) (n : ℕ) : ℕ :=
  ⌈Real.logb 2 (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) -
      Real.logb 2 (2 * (c.aV : ℝ) * (n : ℝ) * p)⌉₊

/-- Leaf count `t' = ⌈3 s p / 2⌉₊` of Algorithm 2 (`main.tex:531`). -/
@[expose] noncomputable def leafCount (s : ℕ) (p : ℝ) : ℕ :=
  ⌈3 * (s : ℝ) * p / 2⌉₊

/-- Ceiling division `⌈a / b⌉ = (a + b - 1) / b` for positive natural `b`. -/
@[expose] def natCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem natCeilDiv_le_iff {a b k : ℕ} (hb : 0 < b) :
    natCeilDiv a b ≤ k ↔ a ≤ k * b := by
  unfold natCeilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hb, mul_comm b k]
  omega

theorem natCeilDiv_zero (b : ℕ) : natCeilDiv 0 b = 0 := by
  unfold natCeilDiv
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Nat.div_eq_of_lt (by omega)

theorem natCeilDiv_one (a : ℕ) : natCeilDiv a 1 = a := by
  unfold natCeilDiv; simp

theorem natCeilDiv_le_self {a b : ℕ} (hb : 0 < b) : natCeilDiv a b ≤ a := by
  rw [natCeilDiv_le_iff hb]
  exact Nat.le_mul_of_pos_right a hb

theorem natCeilDiv_comp {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    natCeilDiv (natCeilDiv a b) c = natCeilDiv a (b * c) := by
  apply le_antisymm
  · rw [natCeilDiv_le_iff hc, natCeilDiv_le_iff hb]
    have hmul : natCeilDiv a (b * c) * c * b = natCeilDiv a (b * c) * (b * c) := by ring
    rw [hmul]
    exact (natCeilDiv_le_iff (Nat.mul_pos hb hc)).mp le_rfl
  · rw [natCeilDiv_le_iff (Nat.mul_pos hb hc)]
    have h1 : natCeilDiv a b ≤ natCeilDiv (natCeilDiv a b) c * c :=
      (natCeilDiv_le_iff hc).mp le_rfl
    have h2 : a ≤ natCeilDiv (natCeilDiv a b) c * c * b :=
      (natCeilDiv_le_iff hb).mp h1
    linarith [show natCeilDiv (natCeilDiv a b) c * c * b =
      natCeilDiv (natCeilDiv a b) c * (b * c) by ring]

theorem natCeilDiv_cast_le {a b : ℕ} (hb : 0 < b) :
    (natCeilDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hnat : natCeilDiv a b * b ≤ a + b - 1 := by
    unfold natCeilDiv
    exact Nat.div_mul_le_self (a + b - 1) b
  have hreal : (natCeilDiv a b : ℝ) * (b : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
    have hle : natCeilDiv a b * b ≤ a + b := hnat.trans (Nat.sub_le _ _)
    exact_mod_cast hle
  rw [← sub_le_iff_le_add]
  have hdiv : ((natCeilDiv a b : ℝ) - 1) * (b : ℝ) ≤ (a : ℝ) := by linarith
  exact (le_div_iff₀ hb_pos).mpr hdiv

theorem betaFactor_pos {c : ImplementationConstants} (hAv : 0 < c.aV) {n : ℕ} (hn : 1 ≤ n) :
    0 < betaFactor c n := by
  unfold betaFactor
  have hAv_r : (1 : ℝ) ≤ (c.aV : ℝ) := by exact_mod_cast hAv
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hBv_r : (0 : ℝ) ≤ (c.bV : ℝ) := Nat.cast_nonneg _
  have hAi_r : (0 : ℝ) ≤ (c.aI : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem repairedT_eq_floor_inv_beta (c : ImplementationConstants) (p : ℝ) (n : ℕ) :
    repairedT c p n = ⌊1 / (betaFactor c n * p)⌋₊ := by
  unfold repairedT betaFactor
  congr 1
  have h : 18 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p +
      3 * (c.aI : ℝ) * (n : ℝ) * p =
      2 * ((18 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) +
        3 * (c.aI : ℝ) * (n : ℝ)) / 2 * p) := by ring
  rw [h, ← div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]

theorem repairedT_cast_le_inv_beta {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    (repairedT c p n : ℝ) ≤ 1 / (betaFactor c n * p) := by
  rw [repairedT_eq_floor_inv_beta]
  have hpos : 0 < 1 / (betaFactor c n * p) :=
    div_pos one_pos (mul_pos (betaFactor_pos hAv hn) hp0)
  exact Nat.floor_le (le_of_lt hpos)

theorem inv_two_beta_le_repairedT {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hbp : betaFactor c n * p ≤ 1 / 2) :
    1 / (2 * (betaFactor c n * p)) ≤ (repairedT c p n : ℝ) := by
  rw [repairedT_eq_floor_inv_beta]
  have hbp_pos : 0 < betaFactor c n * p := mul_pos (betaFactor_pos hAv hn) hp0
  have hge2 : (2 : ℝ) ≤ 1 / (betaFactor c n * p) := by
    rw [le_div_iff₀ hbp_pos]
    linarith
  have hlt : 1 / (betaFactor c n * p) - 1 < (⌊1 / (betaFactor c n * p)⌋₊ : ℝ) :=
    Nat.sub_one_lt_floor _
  have hhalf : 1 / (2 * (betaFactor c n * p)) = (1 / (betaFactor c n * p)) / 2 := by ring
  rw [hhalf]
  linarith

theorem one_le_repairedT_of_beta_le_one {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hbp : betaFactor c n * p ≤ 1) :
    1 ≤ repairedT c p n := by
  rw [repairedT_eq_floor_inv_beta, Nat.one_le_floor_iff]
  exact (one_le_div (mul_pos (betaFactor_pos hAv hn) hp0)).mpr hbp

/-! ### 2. Algorithm 2 (`algo:bounded`, `main.tex:515-569`) -/

/-- Leaf layer of Algorithm 2 (`main.tex:533-542`): `t'` leaves with sizes `⌊s / t'⌋ + 1` for
`j < s % t'` and `⌊s / t'⌋` for `j ≥ s % t'`, all carrying check count `R`. -/
def leafLayer (s tPrime R : ℕ) : List (OrderedTree 0) :=
  (List.range tPrime).map fun j ↦
    OrderedTree.leaf (if j < s % tPrime then s / tPrime + 1 else s / tPrime) R

theorem leafLayer_length (s tPrime R : ℕ) : (leafLayer s tPrime R).length = tPrime := by
  simp [leafLayer]

theorem leafLayer_ne_nil {s tPrime R : ℕ} (ht : 0 < tPrime) : leafLayer s tPrime R ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [leafLayer_length, List.length_nil] at this
  omega

private theorem list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Exact sum conservation on the leaf layer of Algorithm 2: `∑_j s(v_{D, j}) = s`. -/
theorem leafLayer_sum_size {s tPrime R : ℕ} (ht : 0 < tPrime) :
    ((leafLayer s tPrime R).map OrderedTree.treeSize).sum = s := by
  unfold leafLayer
  rw [List.map_map]
  have hsum :
      ((List.range tPrime).map
          (OrderedTree.treeSize ∘ fun j ↦
            OrderedTree.leaf (if j < s % tPrime then s / tPrime + 1 else s / tPrime) R)).sum =
        ∑ j ∈ Finset.range tPrime, (if j < s % tPrime then s / tPrime + 1 else s / tPrime) := by
    rw [list_range_map_sum]
    rfl
  have hfin :
      (∑ j ∈ Finset.range tPrime, (if j < s % tPrime then s / tPrime + 1 else s / tPrime)) =
        (∑ j ∈ Finset.range tPrime, (s / tPrime)) +
          ∑ j ∈ Finset.range tPrime, (if j < s % tPrime then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> omega
  have hmod_le : s % tPrime ≤ tPrime := le_of_lt (Nat.mod_lt s ht)
  have hcount :
      (∑ j ∈ Finset.range tPrime, (if j < s % tPrime then (1 : ℕ) else 0)) = s % tPrime := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range tPrime).filter (fun j ↦ j < s % tPrime) =
        Finset.range (s % tPrime) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range]
  rw [hsum, hfin, hcount, Finset.sum_const, Finset.card_range, smul_eq_mul]
  linarith [Nat.div_add_mod s tPrime]

theorem leafLayer_mem_size_bounds {s tPrime R : ℕ} {u : OrderedTree 0}
    (hu : u ∈ leafLayer s tPrime R) :
    s / tPrime ≤ u.treeSize ∧ u.treeSize ≤ s / tPrime + 1 ∧ u.treeChecks = R := by
  simp only [leafLayer, List.mem_map, List.mem_range] at hu
  obtain ⟨j, _, rfl⟩ := hu
  simp only [OrderedTree.treeSize_leaf, OrderedTree.treeChecks_leaf]
  split_ifs <;> refine ⟨by omega, by omega, trivial⟩

/-- Bottom-up grouping step of Algorithm 2 (`main.tex:548-560`): greedily partition `layer`
into contiguous chunks of size `T` (with the final chunk of size `≤ T`), assigning each parent
size equal to the sum of its children's sizes and check count `R`. -/
def groupChunks {d : ℕ} (T R : ℕ) (hT : 0 < T) :
    List (OrderedTree d) → List (OrderedTree (d + 1))
  | [] => []
  | x :: xs =>
      let chunk := (x :: xs).take T
      let rest := (x :: xs).drop T
      OrderedTree.node (chunk.map OrderedTree.treeSize).sum R chunk ::
        groupChunks T R hT rest
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem groupChunks_length {d : ℕ} (T R : ℕ) (hT : 0 < T) (l : List (OrderedTree d)) :
    (groupChunks T R hT l).length = natCeilDiv l.length T := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    subst hn
    cases l with
    | nil =>
      simp [groupChunks, natCeilDiv_zero]
    | cons x xs =>
      rw [groupChunks]
      simp only [List.length_cons]
      have hdrop_lt : ((x :: xs).drop T).length < xs.length + 1 := by
        simp only [List.length_drop, List.length_cons]; omega
      rw [ih _ hdrop_lt _ rfl]
      simp only [List.length_drop, List.length_cons, natCeilDiv]
      by_cases hle : T ≤ xs.length + 1
      · have hsub : xs.length + 1 - T + T - 1 = xs.length + 1 - 1 := by omega
        have hadd : (xs.length + 1 + T - 1) = (xs.length + 1 - T + T - 1) + T := by omega
        rw [hadd, Nat.add_div_right _ hT]
      · have h0 : xs.length + 1 - T = 0 := by omega
        rw [h0]
        have hdiv0 : (0 + T - 1) / T = 0 := Nat.div_eq_of_lt (by omega)
        have hdiv1 : (xs.length + 1 + T - 1) / T = 1 := by
          have : xs.length + 1 + T - 1 = xs.length + T := by omega
          rw [this, Nat.add_div_right _ hT, Nat.div_eq_of_lt (by omega)]
        omega

private theorem orderedTree_node_children {d : ℕ} (s r : ℕ) (cs : List (OrderedTree d)) :
    (OrderedTree.node s r cs).children = cs := rfl

theorem groupChunks_flatMap_children {d : ℕ} (T R : ℕ) (hT : 0 < T)
    (l : List (OrderedTree d)) :
    (groupChunks T R hT l).flatMap (fun u : OrderedTree (d + 1) ↦ u.children) = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    subst hn
    cases l with
    | nil =>
      rw [groupChunks, List.flatMap_nil]
    | cons x xs =>
      rw [groupChunks, List.flatMap_cons, orderedTree_node_children]
      have hdrop_lt : ((x :: xs).drop T).length < (x :: xs).length := by
        simp only [List.length_drop, List.length_cons]; omega
      rw [ih _ hdrop_lt _ rfl, List.take_append_drop]

theorem groupChunks_sum_size {d : ℕ} (T R : ℕ) (hT : 0 < T) (l : List (OrderedTree d)) :
    ((groupChunks T R hT l).map OrderedTree.treeSize).sum =
      (l.map OrderedTree.treeSize).sum := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    subst hn
    cases l with
    | nil => simp [groupChunks]
    | cons x xs =>
      rw [groupChunks]
      have hdrop_lt : ((x :: xs).drop T).length < (x :: xs).length := by
        simp only [List.length_drop, List.length_cons]; omega
      simp only [List.map_cons, List.sum_cons, OrderedTree.treeSize_node]
      rw [ih _ hdrop_lt _ rfl, ← List.sum_append, ← List.map_append, List.take_append_drop,
        List.map_cons, List.sum_cons]

theorem groupChunks_mem_props {d : ℕ} (T R : ℕ) (hT : 0 < T) (l : List (OrderedTree d))
    {u : OrderedTree (d + 1)} (hu : u ∈ groupChunks T R hT l) :
    u.children ≠ [] ∧ u.children.length ≤ T ∧ u.treeChecks = R ∧
      (u.children.map OrderedTree.treeSize).sum = u.size ∧ ∀ c ∈ u.children, c ∈ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    subst hn
    cases l with
    | nil => simp [groupChunks] at hu
    | cons x xs =>
      rw [groupChunks, List.mem_cons] at hu
      rcases hu with rfl | hmem
      · refine ⟨?_, ?_, rfl, rfl, fun c hc ↦ List.mem_of_mem_take hc⟩
        · intro hnil
          have := congrArg List.length hnil
          simp only [OrderedTree.children_node, List.length_take, List.length_cons,
            List.length_nil] at this
          omega
        · simp [OrderedTree.children_node, List.length_take]
      · have hdrop_lt : ((x :: xs).drop T).length < (x :: xs).length := by
          simp only [List.length_drop, List.length_cons]; omega
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ hdrop_lt _ hmem rfl
        exact ⟨h1, h2, h3, h4, fun c hc ↦ List.mem_of_mem_drop (h5 c hc)⟩

/-- Iterated layer builder for Algorithm 2 (`main.tex:533-560`): height `0` is the leaf layer
of `t'` vertices and height `k + 1` groups height `k` into chunks of size at most `T`. -/
def buildLayers (s tPrime T R : ℕ) (hT : 0 < T) : (k : ℕ) → List (OrderedTree k)
  | 0 => leafLayer s tPrime R
  | k + 1 => groupChunks T R hT (buildLayers s tPrime T R hT k)

theorem buildLayers_length (s tPrime T R : ℕ) (hT : 0 < T) (k : ℕ) :
    (buildLayers s tPrime T R hT k).length = natCeilDiv tPrime (T ^ k) := by
  induction k with
  | zero =>
    simp [buildLayers, leafLayer_length, natCeilDiv_one]
  | succ k ih =>
    rw [buildLayers, groupChunks_length, ih, natCeilDiv_comp (Nat.pow_pos hT) hT, pow_succ]

theorem buildLayers_sum_size {s tPrime T R : ℕ} (ht : 0 < tPrime) (hT : 0 < T) (k : ℕ) :
    ((buildLayers s tPrime T R hT k).map OrderedTree.treeSize).sum = s := by
  induction k with
  | zero => exact leafLayer_sum_size ht
  | succ k ih => rw [buildLayers, groupChunks_sum_size, ih]

theorem buildLayers_ne_nil {s tPrime T R : ℕ} (ht : 0 < tPrime) (hT : 0 < T) (k : ℕ) :
    buildLayers s tPrime T R hT k ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [buildLayers_length, List.length_nil] at hlen
  have hle : natCeilDiv tPrime (T ^ k) ≤ 0 := by omega
  rw [natCeilDiv_le_iff (Nat.pow_pos hT)] at hle
  omega

theorem buildLayers_isValid {s tPrime T R : ℕ} (hT : 0 < T) (k : ℕ) :
    ∀ u ∈ buildLayers s tPrime T R hT k, u.IsValid := by
  induction k with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro u hu
    obtain ⟨hne, _, _, hsum, hmem⟩ := groupChunks_mem_props T R hT _ hu
    exact ⟨hne, hsum, fun c hc ↦ ih c (hmem c hc)⟩

/-- The depth-`(d + 1)` tree constructed by Algorithm 2 (`algo:bounded`, `main.tex:515-569`)
with root `v_{0, 0}` of size `s` and check count `0`, and level-1 children `buildLayers ... d`. -/
def buildUniformTree (d s tPrime T R : ℕ) (hT : 0 < T) : OrderedTree (d + 1) :=
  OrderedTree.node s 0 (buildLayers s tPrime T R hT d)

theorem buildUniformTree_isValid {d s tPrime T R : ℕ} (ht : 0 < tPrime) (hT : 0 < T) :
    (buildUniformTree d s tPrime T R hT).IsValid :=
  ⟨buildLayers_ne_nil ht hT d, buildLayers_sum_size ht hT d, buildLayers_isValid hT d⟩

theorem buildUniformTree_size (d s tPrime T R : ℕ) (hT : 0 < T) :
    (buildUniformTree d s tPrime T R hT).size = s := by
  unfold buildUniformTree
  exact OrderedTree.size_node _ _ _

theorem buildUniformTree_rootFanout (d s tPrime T R : ℕ) (hT : 0 < T) :
    (buildUniformTree d s tPrime T R hT).children.length = natCeilDiv tPrime (T ^ d) :=
  buildLayers_length s tPrime T R hT d

/-- Every height `k ≤ d` of `buildUniformTree` has exact subtree list `buildLayers ... k`. -/
theorem buildUniformTree_subtreesAtHeight (d s tPrime T R : ℕ) (hT : 0 < T) :
    ∀ k (hk : k ≤ d),
      (buildUniformTree d s tPrime T R hT).subtreesAtHeight k (Nat.le_succ_of_le hk) =
        buildLayers s tPrime T R hT k := by
  have hflat : ∀ (m k : ℕ) (hk : k ≤ m),
      (buildLayers s tPrime T R hT m).flatMap (fun u ↦ u.subtreesAtHeight k hk) =
        buildLayers s tPrime T R hT k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst h0
      simp [OrderedTree.subtreesAtHeight_self]
    | succ m ih =>
      intro k hk
      by_cases hEq : k = m + 1
      · subst hEq
        simp [OrderedTree.subtreesAtHeight_self]
      · have hk' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hk hEq)
        have hstep : (buildLayers s tPrime T R hT (m + 1)).flatMap
            (fun u ↦ u.subtreesAtHeight k hk) =
            ((buildLayers s tPrime T R hT (m + 1)).flatMap
              (fun u : OrderedTree (m + 1) ↦ u.children)).flatMap
              (fun c ↦ c.subtreesAtHeight k hk') := by
          symm
          rw [List.flatMap_assoc]
          refine List.flatMap_congr fun u _ ↦ ?_
          exact (OrderedTree.subtreesAtHeight_of_le u hk').symm
        rw [hstep, buildLayers, groupChunks_flatMap_children, ih k hk']
  intro k hk
  rw [OrderedTree.subtreesAtHeight_of_le _ hk]
  exact hflat d k hk

/-- Every height `k ≤ d` of `buildUniformTree` satisfies `|subtreesAtHeight k| = ⌈t' / T^k⌉`. -/
theorem buildUniformTree_levelCount (d s tPrime T R : ℕ) (hT : 0 < T) {k : ℕ} (hk : k ≤ d) :
    ((buildUniformTree d s tPrime T R hT).subtreesAtHeight k (Nat.le_succ_of_le hk)).length =
      natCeilDiv tPrime (T ^ k) := by
  rw [buildUniformTree_subtreesAtHeight d s tPrime T R hT k hk, buildLayers_length]

/-- Every node in `buildLayers ... k` satisfies `SatisfiesHeightBounds` with uniform fanout `T`,
uniform check count `R`, and leaf size bound `s / t' + 1`. -/
theorem buildLayers_satisfiesHeightBounds (s tPrime T R : ℕ) (hT : 0 < T) (k : ℕ)
    (fanoutH : ℕ → ℕ) (hfan : ∀ j, j < k → T ≤ fanoutH j) :
    ∀ u ∈ buildLayers s tPrime T R hT k,
      SatisfiesHeightBounds fanoutH (fun _ ↦ R) (fun _ ↦ R) (s / tPrime + 1) u := by
  induction k with
  | zero =>
    intro u hu
    exact (leafLayer_mem_size_bounds hu).2.1
  | succ k ih =>
    intro u hu
    obtain ⟨_, hlen, _, _, hmem⟩ := groupChunks_mem_props T R hT _ hu
    refine ⟨hlen.trans (hfan k (Nat.lt_succ_self k)), fun c hc ↦ ?_⟩
    have hc_mem := hmem c hc
    have hchk : c.treeChecks = R := by
      cases k with
      | zero => exact (leafLayer_mem_size_bounds hc_mem).2.2
      | succ k' => exact (groupChunks_mem_props T R hT _ hc_mem).2.2.1
    exact ⟨le_of_eq hchk.symm, le_of_eq hchk,
      ih (fun j hj ↦ hfan j (Nat.lt_succ_of_lt hj)) c hc_mem⟩

/-- `buildUniformTree` satisfies `SatisfiesHeightBounds` with root fanout `⌈t' / T^d⌉`, internal
fanout `T`, uniform non-root check count `R`, and leaf size bound `s / t' + 1`. -/
theorem buildUniformTree_satisfiesHeightBounds (d s tPrime T R : ℕ) (hT : 0 < T) :
    SatisfiesHeightBounds
      (fun j ↦ if j = d then natCeilDiv tPrime (T ^ d) else T)
      (fun _ ↦ R) (fun _ ↦ R) (s / tPrime + 1)
      (buildUniformTree d s tPrime T R hT) := by
  refine ⟨by simp [buildUniformTree_rootFanout], fun c hc ↦ ?_⟩
  have hchk : c.treeChecks = R := by
    cases d with
    | zero => exact (leafLayer_mem_size_bounds hc).2.2
    | succ d' => exact (groupChunks_mem_props T R hT _ hc).2.2.1
  refine ⟨le_of_eq hchk.symm, le_of_eq hchk, ?_⟩
  exact buildLayers_satisfiesHeightBounds s tPrime T R hT d
    (fun j ↦ if j = d then natCeilDiv tPrime (T ^ d) else T)
    (fun j hj ↦ by simp [Nat.ne_of_lt hj]) c hc

/-- The repaired uniformly bounded `CliNR` tree `T^{B, D}` of depth `D = d + 1` using
`t' = leafCount s p`, `T = repairedT c p n`, and `R = paramR c p n`. -/
noncomputable def uniformlyBoundedTree (c : ImplementationConstants) (n d s : ℕ) (p : ℝ)
    (hT : 0 < repairedT c p n) : OrderedTree (d + 1) :=
  buildUniformTree d s (leafCount s p) (repairedT c p n) (paramR c p n) hT

theorem uniformlyBoundedTree_treeSize (c : ImplementationConstants) (n d s : ℕ) (p : ℝ)
    (hT : 0 < repairedT c p n) :
    (uniformlyBoundedTree c n d s p hT).treeSize = s := by
  unfold uniformlyBoundedTree
  exact buildUniformTree_size d s (leafCount s p) (repairedT c p n) (paramR c p n) hT

theorem uniformlyBoundedTree_satisfiesHeightBounds (c : ImplementationConstants) (n d s : ℕ)
    (p : ℝ) (hT : 0 < repairedT c p n) :
    SatisfiesHeightBounds
      (fun j ↦ if j = d then natCeilDiv (leafCount s p) (repairedT c p n ^ d) else repairedT c p n)
      (fun _ ↦ paramR c p n) (fun _ ↦ paramR c p n) (s / leafCount s p + 1)
      (uniformlyBoundedTree c n d s p hT) := by
  unfold uniformlyBoundedTree
  exact buildUniformTree_satisfiesHeightBounds d s (leafCount s p) (repairedT c p n)
    (paramR c p n) hT

/-! ### 3. Proposition 2 (`main.tex:578-597`) and counterexamples to literal bullet 1 -/

theorem leafCount_pos {s : ℕ} {p : ℝ} (hsp : 1 < (s : ℝ) * p) :
    0 < leafCount s p := by
  unfold leafCount
  rw [Nat.ceil_pos]
  linarith

theorem uniformlyBoundedTree_isValid {c : ImplementationConstants} {n d s : ℕ} {p : ℝ}
    (hsp : 1 < (s : ℝ) * p) (hT : 0 < repairedT c p n) :
    (uniformlyBoundedTree c n d s p hT).IsValid := by
  unfold uniformlyBoundedTree
  exact buildUniformTree_isValid (leafCount_pos hsp) hT

theorem leafCount_le_nine_fourths {s : ℕ} {p : ℝ} (hsp : 1 < (s : ℝ) * p) :
    (leafCount s p : ℝ) ≤ 9 / 4 * ((s : ℝ) * p) := by
  unfold leafCount
  by_cases h : (s : ℝ) * p ≤ 4 / 3
  · have hle2 : 3 * (s : ℝ) * p / 2 ≤ 2 := by linarith
    have hceil : ⌈3 * (s : ℝ) * p / 2⌉₊ ≤ 2 := Nat.ceil_le.mpr hle2
    have hceil_r : (⌈3 * (s : ℝ) * p / 2⌉₊ : ℝ) ≤ 2 := by exact_mod_cast hceil
    linarith
  · push Not at h
    have hlt : (⌈3 * (s : ℝ) * p / 2⌉₊ : ℝ) < 3 * (s : ℝ) * p / 2 + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith

theorem leafSize_upper_bound {s : ℕ} {p : ℝ} (hp0 : 0 < p) (hsp : 1 < (s : ℝ) * p) :
    ((s / leafCount s p + 1 : ℕ) : ℝ) ≤ 2 / (3 * p) + 1 := by
  have ht_pos : (0 : ℝ) < (leafCount s p : ℝ) := by exact_mod_cast leafCount_pos hsp
  have ht_ge : 3 * (s : ℝ) * p / 2 ≤ (leafCount s p : ℝ) := Nat.le_ceil _
  have hdiv_le : ((s / leafCount s p : ℕ) : ℝ) ≤ (s : ℝ) / (leafCount s p : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    exact_mod_cast Nat.div_mul_le_self s (leafCount s p)
  have hfrac_le : (s : ℝ) / (leafCount s p : ℝ) ≤ 2 / (3 * p) := by
    rw [div_le_div_iff₀ ht_pos (by positivity : (0 : ℝ) < 3 * p)]
    linarith
  push_cast
  linarith

theorem leafSize_lower_bound {s : ℕ} {p : ℝ} (hp0 : 0 < p) (hsp : 1 < (s : ℝ) * p) :
    ⌊4 / (9 * p)⌋₊ ≤ s / leafCount s p := by
  have ht_pos : 0 < leafCount s p := leafCount_pos hsp
  have ht_pos_r : (0 : ℝ) < (leafCount s p : ℝ) := by exact_mod_cast ht_pos
  have ht_le : (leafCount s p : ℝ) ≤ 9 / 4 * ((s : ℝ) * p) := leafCount_le_nine_fourths hsp
  have hfrac : 4 / (9 * p) ≤ (s : ℝ) / (leafCount s p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 9 * p) ht_pos_r]
    nlinarith
  have hfloor_le : (⌊4 / (9 * p)⌋₊ : ℝ) ≤ (s : ℝ) / (leafCount s p : ℝ) :=
    (Nat.floor_le (by positivity)).trans hfrac
  have hmul : (⌊4 / (9 * p)⌋₊ : ℝ) * (leafCount s p : ℝ) ≤ (s : ℝ) :=
    (le_div_iff₀ ht_pos_r).mp hfloor_le
  have hnat : ⌊4 / (9 * p)⌋₊ * leafCount s p ≤ s := by exact_mod_cast hmul
  exact (Nat.le_div_iff_mul_le ht_pos).mpr hnat

/-- **Repaired Proposition 2 (`main.tex:578-597`)**: for `s > 1 / p` (`0 < p`) and `0 < T`,
the Algorithm 2 tree `t = buildUniformTree d s (leafCount s p) T R hT` satisfies:
1. Every leaf `u` at level `D = d + 1` has `⌊4 / (9 p)⌋₊ ≤ u.size ≤ 2 / (3 p) + 1`, and when
   `p ≤ 1 / 11`, every leaf satisfies `g_p(u.size) ≤ 2 / 3`.
2. Level `D` has exact vertex count `leafCount s p = ⌈s / (2 / (3 p))⌉₊`.
3. Every internal vertex at level `1 ≤ ℓ ≤ d` has at most `T` children.
4. Every non-root vertex at height `k ≤ d` has `checks = R`. -/
theorem proposition2_uniformTree_properties {d s T R : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp11 : p ≤ 1 / 11) (hsp : 1 / p < (s : ℝ)) (hT : 0 < T) :
    let t := buildUniformTree d s (leafCount s p) T R hT
    (∀ u ∈ t.subtreesAtHeight 0 (Nat.zero_le (d + 1)),
      ⌊4 / (9 * p)⌋₊ ≤ u.treeSize ∧ (u.treeSize : ℝ) ≤ 2 / (3 * p) + 1 ∧
        gp p u.treeSize ≤ 2 / 3) ∧
    (t.subtreesAtHeight 0 (Nat.zero_le (d + 1))).length = ⌈(s : ℝ) / (2 / (3 * p))⌉₊ ∧
    (∀ k (hk : k + 1 ≤ d),
      ∀ u ∈ t.subtreesAtHeight (k + 1) (Nat.le_succ_of_le hk), u.children.length ≤ T) ∧
    (∀ k (hk : k ≤ d),
      ∀ u ∈ t.subtreesAtHeight k (Nat.le_succ_of_le hk), u.treeChecks = R) := by
  have hsp1 : 1 < (s : ℝ) * p := by
    have := (div_lt_iff₀ hp0).mp hsp
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [buildUniformTree_subtreesAtHeight d s (leafCount s p) T R hT 0 (Nat.zero_le d)] at hu
    obtain ⟨hlo, hhi, _⟩ := leafLayer_mem_size_bounds hu
    have hhi_r : (u.treeSize : ℝ) ≤ 2 / (3 * p) + 1 :=
      (by exact_mod_cast hhi : (u.treeSize : ℝ) ≤ ((s / leafCount s p + 1 : ℕ) : ℝ)).trans
        (leafSize_upper_bound hp0 hsp1)
    refine ⟨(leafSize_lower_bound hp0 hsp1).trans hlo, hhi_r,
      gp_le_two_thirds_of_le_two_thirds_div_add_one hp0 hp11 hhi_r⟩
  · rw [buildUniformTree_subtreesAtHeight d s (leafCount s p) T R hT 0 (Nat.zero_le d),
      buildLayers, leafLayer_length, leafCount]
    congr 1
    field_simp [ne_of_gt hp0]
  · intro k hk u hu
    rw [buildUniformTree_subtreesAtHeight d s (leafCount s p) T R hT (k + 1) hk] at hu
    exact (groupChunks_mem_props T R hT _ hu).2.1
  · intro k hk u hu
    rw [buildUniformTree_subtreesAtHeight d s (leafCount s p) T R hT k hk] at hu
    cases k with
    | zero => exact (leafLayer_mem_size_bounds hu).2.2
    | succ k' => exact (groupChunks_mem_props T R hT _ hu).2.2.1

/-- **Counterexample to literal Proposition 2 bullet 1 (upper bound `s_{D, j} ≤ 2 / (3 p)`)**:
at `p = 1 / 1000` and `s = 1333 > 1 / p`, Algorithm 2 sets `t' = ⌈3 s p / 2⌉₊ = 2`, assigning
leaf `v_{D, 0}` size `⌈1333 / 2⌉ = 667 > 2000 / 3 = 2 / (3 p)`. -/
theorem prop2_upper_bound_counterexample :
    let p : ℝ := 1 / 1000
    let s : ℕ := 1333
    1 / p < (s : ℝ) ∧ leafCount s p = 2 ∧
      ∃ u ∈ leafLayer s (leafCount s p) 0, (2 / (3 * p) : ℝ) < (u.treeSize : ℝ) := by
  have hlc : leafCount 1333 (1 / 1000 : ℝ) = 2 := by
    unfold leafCount
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨by norm_num, hlc, ?_⟩
  refine ⟨OrderedTree.leaf 667 0, ?_, by norm_num⟩
  rw [hlc]
  simp only [leafLayer, List.mem_map, List.mem_range]
  exact ⟨0, by omega, by norm_num⟩

/-- **Counterexample to literal Proposition 2 bullet 1 (lower bound `s_{D, j} ≥ 1 / (2 p)`)**:
at `p = 1 / 1000` and `s = 1334 > 1 / p`, Algorithm 2 sets `t' = ⌈3 s p / 2⌉₊ = 3`, assigning
leaves sizes `445` and `444`, all strictly below `500 = 1 / (2 p)`. -/
theorem prop2_lower_bound_counterexample :
    let p : ℝ := 1 / 1000
    let s : ℕ := 1334
    1 / p < (s : ℝ) ∧ leafCount s p = 3 ∧
      ∀ u ∈ leafLayer s (leafCount s p) 0, (u.treeSize : ℝ) < 1 / (2 * p) := by
  have hlc : leafCount 1334 (1 / 1000 : ℝ) = 3 := by
    unfold leafCount
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨by norm_num, hlc, ?_⟩
  intro u hu
  rw [hlc] at hu
  obtain ⟨_, hhi, _⟩ := leafLayer_mem_size_bounds hu
  have hle : u.treeSize ≤ 445 := by omega
  have hle_r : (u.treeSize : ℝ) ≤ 445 := by exact_mod_cast hle
  linarith

/-! ### 4. Repaired Lemma 5 (`lemma:logicalbounded`, `main.tex:600-627`) -/

theorem two_zpow_neg_paramR_le {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    (2 : ℝ) ^ (-(paramR c p n : ℤ)) ≤
      (2 * (c.aV : ℝ) * (n : ℝ) * p) /
        (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) := by
  have hnum_pos : 0 < p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3 := by positivity
  have hden_pos : 0 < 2 * (c.aV : ℝ) * (n : ℝ) * p := by
    have hAv_pos : (0 : ℝ) < (c.aV : ℝ) := by exact_mod_cast hAv
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hle_R : Real.logb 2 ((p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) /
      (2 * (c.aV : ℝ) * (n : ℝ) * p)) ≤ (paramR c p n : ℝ) := by
    rw [Real.logb_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
    exact Nat.le_ceil _
  have hpow : (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) /
      (2 * (c.aV : ℝ) * (n : ℝ) * p) ≤ (2 : ℝ) ^ (paramR c p n) := by
    rw [← Real.rpow_natCast (2 : ℝ) (paramR c p n)]
    calc
      (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) / (2 * (c.aV : ℝ) * (n : ℝ) * p)
        = (2 : ℝ) ^ Real.logb 2
            ((p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) /
              (2 * (c.aV : ℝ) * (n : ℝ) * p)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hnum_pos hden_pos)).symm
      _ ≤ (2 : ℝ) ^ (paramR c p n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_R
  rw [zpow_neg, zpow_natCast, ← inv_div]
  exact inv_anti₀ (div_pos hnum_pos hden_pos) hpow

/-- Single-block logical error bound for the uniformly bounded implementation (`main.tex:618-624`,
retaining the `1 / (1 - m p) < 2` factor): whenever `q ≤ 2 / 3` and `m p < 1 / 2`,
`clinr1ErrorBound c n (paramR c p n) p q ≤ (2 / 3) * (betaFactor c n * p)`. -/
theorem uniformStep_clinr1ErrorBound_le {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q ≤ 2 / 3)
    (hmp : (rsvBlockSize c n (paramR c p n) : ℝ) * p < 1 / 2) :
    clinr1ErrorBound c n (paramR c p n) p q ≤ (2 / 3) * (betaFactor c n * p) := by
  set R := paramR c p n
  set m := rsvBlockSize c n R
  rw [clinr1ErrorBound_eq_split, clinr1ErrorBoundSplit_eq_add]
  have haP_le_m : (c.aP * n : ℝ) ≤ (m : ℝ) := by exact_mod_cast aP_mul_le_rsvBlockSize c n R
  have haP_p : (c.aP * n : ℝ) * p < 1 / 2 := by nlinarith
  -- Step 1: Bernoulli upper bound on RSP numerator term.
  have hbern_aP : 1 - (c.aP * n : ℝ) * p ≤ (1 - p) ^ (c.aP * n) := by
    simpa [Nat.cast_mul] using one_sub_mul_le_one_sub_pow (le_of_lt hp1) (c.aP * n)
  have hrsp_lin : 1 - (1 - p) ^ (c.aP * n) * (1 - q) ≤
      p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3 := by
    have h1 : 1 - (1 - p) ^ (c.aP * n) * (1 - q) ≤
        1 - (1 - (c.aP * n : ℝ) * p) * (1 - q) := by nlinarith
    have h2 : 1 - (1 - (c.aP * n : ℝ) * p) * (1 - q) ≤
        1 - (1 - (c.aP * n : ℝ) * p) * (1 - 2 / 3) := by nlinarith
    have h3 : 1 - (1 - (c.aP * n : ℝ) * p) * (1 - 2 / 3) =
        p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3 := by ring
    linarith
  -- Step 2: apply definition of `paramR` to cancel the RSP numerator down to `2 * A_V * n * p`.
  have hrsp_bound : (1 - (1 - p) ^ (c.aP * n) * (1 - q)) * (2 : ℝ) ^ (-(R : ℤ)) ≤
      2 * (c.aV : ℝ) * (n : ℝ) * p := by
    have hR := two_zpow_neg_paramR_le hAv hn hp0
    have hden_pos : 0 < p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3 := by positivity
    calc
      (1 - (1 - p) ^ (c.aP * n) * (1 - q)) * (2 : ℝ) ^ (-(R : ℤ))
        ≤ (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) * (2 : ℝ) ^ (-(R : ℤ)) :=
          mul_le_mul_of_nonneg_right hrsp_lin (by positivity)
      _ ≤ (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) *
            ((2 * (c.aV : ℝ) * (n : ℝ) * p) /
              (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3)) :=
          mul_le_mul_of_nonneg_left hR (le_of_lt hden_pos)
      _ = 2 * (c.aV : ℝ) * (n : ℝ) * p := by
          field_simp [ne_of_gt hden_pos]
  -- Step 3: Bernoulli bounds on RSV and RSI terms and denominator.
  have hrsv_bound : 2 * gp p (c.aV * n + c.bV) ≤ 2 * ((c.aV : ℝ) * (n : ℝ) + (c.bV : ℝ)) * p := by
    have h := gp_le_mul (le_of_lt hp1) (c.aV * n + c.bV)
    push_cast at h
    linarith
  have hrsi_bound : gp p (c.aI * n) ≤ (c.aI : ℝ) * (n : ℝ) * p := by
    have h := gp_le_mul (le_of_lt hp1) (c.aI * n)
    push_cast at h
    linarith
  have hbern_m : 1 / 2 < (1 - p) ^ m := by
    have h := one_sub_mul_le_one_sub_pow (le_of_lt hp1) m
    linarith
  have hden_ge : (1 : ℝ) / 6 ≤ (1 - p) ^ m * (1 - q) := by nlinarith
  have hnum_le : (1 - (1 - p) ^ (c.aP * n) * (1 - q)) * (2 : ℝ) ^ (-(R : ℤ)) +
      2 * gp p (c.aV * n + c.bV) ≤ (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p := by
    linarith
  have hnum_nonneg : 0 ≤ (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p := by positivity
  have hfrac :
      ((1 - (1 - p) ^ (c.aP * n) * (1 - q)) * (2 : ℝ) ^ (-(R : ℤ)) +
          2 * gp p (c.aV * n + c.bV)) / ((1 - p) ^ m * (1 - q)) ≤
        6 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p := by
    have hd := div_le_div₀ hnum_nonneg hnum_le (by norm_num : (0 : ℝ) < 1 / 6) hden_ge
    linarith
  unfold betaFactor
  linarith

/-- Inductive invariant for the repaired uniformly bounded tree (`main.tex:624`):
for every height `j ≤ d`, `p̄_{b, D - j} ≤ 2 / 3`. -/
theorem uniformlyBounded_pBar_le_two_thirds {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n d s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp11 : p ≤ 1 / 11)
    (hsp : 1 / p < (s : ℝ))
    (hmp : (rsvBlockSize c n (paramR c p n) : ℝ) * p < 1 / 2) :
    let t' := leafCount s p
    let T := repairedT c p n
    let R := paramR c p n
    let fanoutH := fun j ↦ if j = d then natCeilDiv t' (T ^ d) else T
    ∀ j ≤ d, pBarFromBottom c n p fanoutH (fun _ ↦ R) (fun _ ↦ R) (s / t' + 1) j ≤ 2 / 3 := by
  have hsp1 : 1 < (s : ℝ) * p := by
    have := (div_lt_iff₀ hp0).mp hsp; linarith
  have hp1 : p < 1 := by linarith
  intro t' T R fanoutH j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [pBarFromBottom_zero]
      exact gp_le_two_thirds_of_le_two_thirds_div_add_one hp0 hp11 (leafSize_upper_bound hp0 hsp1)
    | succ k =>
      have hk : k < d := hj
      have hprev_le :
          pBarFromBottom c n p fanoutH (fun _ ↦ R) (fun _ ↦ R) (s / t' + 1) k ≤ 2 / 3 :=
        ih k (Nat.lt_succ_self k) (le_of_lt hk)
      have hfan : fanoutH k = T := by simp [fanoutH, Nat.ne_of_lt hk]
      rw [pBarFromBottom_succ, hfan]
      have hstep := uniformStep_clinr1ErrorBound_le hAv hn hp0 hp1 hprev_le hmp
      have hT_le : (T : ℝ) ≤ 1 / (betaFactor c n * p) := repairedT_cast_le_inv_beta hAv hn hp0
      have hbp_pos : 0 < betaFactor c n * p := mul_pos (betaFactor_pos hAv hn) hp0
      calc
        (T : ℝ) * clinr1ErrorBoundSplit c n R (rsvBlockSize c n R) p
            (pBarFromBottom c n p fanoutH (fun _ ↦ R) (fun _ ↦ R) (s / t' + 1) k)
          ≤ (T : ℝ) * ((2 / 3) * (betaFactor c n * p)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg T)
        _ ≤ (1 / (betaFactor c n * p)) * ((2 / 3) * (betaFactor c n * p)) :=
            mul_le_mul_of_nonneg_right hT_le (by positivity)
        _ = 2 / 3 := by
            field_simp [ne_of_gt (betaFactor_pos hAv hn), ne_of_gt hp0]

/-- **Sharp Repaired Lemma 5 (`lemma:logicalbounded`, `main.tex:600-627`)**:
under the hypothesis `A_P n + 2 R(p, n)(A_V n + B_V) + A_I n < 1 / (2 p)`, `0 < p ≤ 1 / 11`,
`s > 1 / p`, and `T* = repairedT c p n ≥ 1`, any execution `E` of the uniformly bounded tree
`uniformlyBoundedTree c n d s p hT` of depth `D = d + 1` satisfies
`q ≤ (s * p * (β p) / (T*)^d) + (2 / 3) * (β p)`, faithfully retaining the ceiling `+ 1` on
`t_1 = ⌈3 s p / (2 (T*)^d)⌉` and the exact floor `T*`. -/
theorem lemma_logical_bounded {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n d s : ℕ} (hn : 1 ≤ n) {p q sHat : ℝ} (hp0 : 0 < p) (hp11 : p ≤ 1 / 11)
    (hsp : 1 / p < (s : ℝ))
    (hhyp : ((c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n : ℕ) : ℝ) <
      1 / (2 * p))
    (hT : 0 < repairedT c p n)
    (E : TreeExecution c n p (uniformlyBoundedTree c n d s p hT) q sHat) :
    q ≤ (s : ℝ) * p * (betaFactor c n * p) / ((repairedT c p n : ℝ) ^ d) +
      (2 / 3) * (betaFactor c n * p) := by
  have hp1 : p < 1 := by linarith
  have hsp1 : 1 < (s : ℝ) * p := by
    have := (div_lt_iff₀ hp0).mp hsp; linarith
  have hmp : (rsvBlockSize c n (paramR c p n) : ℝ) * p < 1 / 2 := by
    have hm_le : rsvBlockSize c n (paramR c p n) ≤
        c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n := by
      have h2R : paramR c p n * (c.aV * n + c.bV) ≤ 2 * paramR c p n * (c.aV * n + c.bV) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [rsvBlockSize_eq_add]; omega
    have hm_r : (rsvBlockSize c n (paramR c p n) : ℝ) < 1 / (2 * p) :=
      lt_of_le_of_lt (by exact_mod_cast hm_le) hhyp
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * p)).mp hm_r
    linarith
  set t' := leafCount s p
  set T := repairedT c p n
  set R := paramR c p n
  set fanoutH := fun j ↦ if j = d then natCeilDiv t' (T ^ d) else T
  have hpbar := uniformlyBounded_pBar_le_two_thirds (d := d) hAv hn hp0 hp11 hsp hmp
  have hlt : ∀ j < d + 1,
      pBarFromBottom c n p fanoutH (fun _ ↦ R) (fun _ ↦ R) (s / t' + 1) j < 1 :=
    fun j hj ↦ lt_of_le_of_lt (hpbar j (Nat.lt_succ_iff.mp hj)) (by norm_num)
  have hq_le := (treeExecution_bounds_from_bottom (le_of_lt hp0) hp1
    (buildUniformTree_satisfiesHeightBounds d s t' T R hT) hlt E).1
  rw [pBarFromBottom_succ] at hq_le
  simp only [↓reduceIte] at hq_le
  have hprev_le : pBarFromBottom c n p fanoutH (fun _ ↦ R) (fun _ ↦ R) (s / t' + 1) d ≤ 2 / 3 :=
    hpbar d le_rfl
  have hstep := uniformStep_clinr1ErrorBound_le hAv hn hp0 hp1 hprev_le hmp
  -- Exact ceiling bound: `natCeilDiv ⌈3sp/2⌉₊ (T^d) ≤ 3sp / (2 T^d) + 1`.
  have hTd_pos : 0 < T ^ d := Nat.pow_pos hT
  have hTd_pos_r : (0 : ℝ) < (T : ℝ) ^ d := by exact_mod_cast hTd_pos
  have ht1_le : (natCeilDiv t' (T ^ d) : ℝ) ≤ 3 * (s : ℝ) * p / (2 * (T : ℝ) ^ d) + 1 := by
    have hceil_eq : natCeilDiv t' (T ^ d) = ⌈(3 * (s : ℝ) * p / 2) / ((T ^ d : ℕ) : ℝ)⌉₊ := by
      apply le_antisymm
      · rw [natCeilDiv_le_iff hTd_pos]
        unfold t' leafCount
        rw [Nat.ceil_le]
        have h1 : (3 * (s : ℝ) * p / 2) / ((T ^ d : ℕ) : ℝ) ≤
            (⌈(3 * (s : ℝ) * p / 2) / ((T ^ d : ℕ) : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 := (div_le_iff₀ (by exact_mod_cast hTd_pos : (0 : ℝ) < (T ^ d : ℕ))).mp h1
        exact_mod_cast h2
      · rw [Nat.ceil_le]
        rw [div_le_iff₀ (by exact_mod_cast hTd_pos : (0 : ℝ) < (T ^ d : ℕ))]
        have h1 : 3 * (s : ℝ) * p / 2 ≤ (t' : ℝ) := Nat.le_ceil _
        have h2 : t' ≤ natCeilDiv t' (T ^ d) * (T ^ d) := (natCeilDiv_le_iff hTd_pos).mp le_rfl
        have h2r : (t' : ℝ) ≤ (natCeilDiv t' (T ^ d) : ℝ) * ((T ^ d : ℕ) : ℝ) := by
          exact_mod_cast h2
        linarith
    rw [hceil_eq]
    have hlt1 : (⌈(3 * (s : ℝ) * p / 2) / ((T ^ d : ℕ) : ℝ)⌉₊ : ℝ) <
        (3 * (s : ℝ) * p / 2) / ((T ^ d : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hrw : (3 * (s : ℝ) * p / 2) / ((T ^ d : ℕ) : ℝ) =
        3 * (s : ℝ) * p / (2 * (T : ℝ) ^ d) := by
      push_cast; ring
    linarith
  have hbp_nonneg : 0 ≤ betaFactor c n * p := le_of_lt (mul_pos (betaFactor_pos hAv hn) hp0)
  calc
    q ≤ (natCeilDiv t' (T ^ d) : ℝ) * clinr1ErrorBoundSplit c n R (rsvBlockSize c n R) p
          (pBarFromBottom c n p fanoutH (fun _ ↦ R) (fun _ ↦ R) (s / t' + 1) d) := hq_le
    _ ≤ (natCeilDiv t' (T ^ d) : ℝ) * ((2 / 3) * (betaFactor c n * p)) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
    _ ≤ (3 * (s : ℝ) * p / (2 * (T : ℝ) ^ d) + 1) * ((2 / 3) * (betaFactor c n * p)) :=
        mul_le_mul_of_nonneg_right ht1_le (by positivity)
    _ = (s : ℝ) * p * (betaFactor c n * p) / ((T : ℝ) ^ d) +
        (2 / 3) * (betaFactor c n * p) := by
        field_simp [ne_of_gt hTd_pos_r]

/-- **Closed-form Repaired Lemma 5** when `β(c, n) * p ≤ 1 / 2`: substituting
`T* ≥ 1 / (2 β p)` yields `q ≤ s * p * 2^d * (β p)^(d + 1) + (2 / 3) * (β p)`. -/
theorem lemma_logical_bounded_closedForm {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n d s : ℕ} (hn : 1 ≤ n) {p q sHat : ℝ} (hp0 : 0 < p) (hp11 : p ≤ 1 / 11)
    (hsp : 1 / p < (s : ℝ))
    (hhyp : ((c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n : ℕ) : ℝ) <
      1 / (2 * p))
    (hbp : betaFactor c n * p ≤ 1 / 2)
    (hT : 0 < repairedT c p n)
    (E : TreeExecution c n p (uniformlyBoundedTree c n d s p hT) q sHat) :
    q ≤ (s : ℝ) * p * (2 : ℝ) ^ d * (betaFactor c n * p) ^ (d + 1) +
      (2 / 3) * (betaFactor c n * p) := by
  have h1 := lemma_logical_bounded hAv hn hp0 hp11 hsp hhyp hT E
  have hbp_pos : 0 < betaFactor c n * p := mul_pos (betaFactor_pos hAv hn) hp0
  have hT_ge : 1 / (2 * (betaFactor c n * p)) ≤ (repairedT c p n : ℝ) :=
    inv_two_beta_le_repairedT hAv hn hp0 hbp
  have hpow_ge : (1 / (2 * (betaFactor c n * p))) ^ d ≤ (repairedT c p n : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) hT_ge d
  have hinv_le : ((repairedT c p n : ℝ) ^ d)⁻¹ ≤ (2 * (betaFactor c n * p)) ^ d := by
    have h := inv_anti₀ (by positivity : 0 < (1 / (2 * (betaFactor c n * p))) ^ d) hpow_ge
    rwa [one_div, inv_pow, inv_inv] at h
  have hterm : (s : ℝ) * p * (betaFactor c n * p) / ((repairedT c p n : ℝ) ^ d) ≤
      (s : ℝ) * p * (2 : ℝ) ^ d * (betaFactor c n * p) ^ (d + 1) := by
    rw [div_eq_mul_inv]
    calc
      (s : ℝ) * p * (betaFactor c n * p) * ((repairedT c p n : ℝ) ^ d)⁻¹
        ≤ (s : ℝ) * p * (betaFactor c n * p) * (2 * (betaFactor c n * p)) ^ d :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (s : ℝ) * p * (2 : ℝ) ^ d * (betaFactor c n * p) ^ (d + 1) := by
          rw [mul_pow, pow_succ]; ring
  linarith

/-! ### 5. Counterexamples to the three defects in literal Lemma 5 (`main.tex:600-627`) -/

/-- **Counterexample 5a (`paperT = 0` under literal Lemma 5 hypothesis)**:
for `c = ⟨1, 1, 1, 1⟩`, `n = 10`, and `p = 1 / 200`, the literal hypothesis
`A_P n + 2 R(p, n)(A_V n + B_V) + A_I n < 1 / (2 p)` holds (`86 < 100`), yet
`paperT c p n = ⌊2 / 2.04⌋₊ = 0`, so Algorithm 2 cannot group vertices for any `D ≥ 2`. -/
theorem lemma5_paperT_eq_zero_counterexample :
    let c : ImplementationConstants := ⟨1, 1, 1, 1⟩
    let n : ℕ := 10
    let p : ℝ := 1 / 200
    paramR c p n = 3 ∧
      ((c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n : ℕ) : ℝ) < 1 / (2 * p) ∧
      paperT c p n = 0 := by
  have hR : paramR ⟨1, 1, 1, 1⟩ (1 / 200 : ℝ) 10 = 3 := by
    unfold paramR
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    have harg : ((1 / 200 : ℝ) * (1 : ℕ) * (10 : ℕ) * (1 - 2 / 3) + 2 / 3) /
        (2 * (1 : ℕ) * (10 : ℕ) * (1 / 200)) = 41 / 6 := by norm_num
    rw [harg, Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [show ((3 - 1 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
        Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    · rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num,
        Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
  refine ⟨hR, ?_, ?_⟩
  · rw [hR]; norm_num
  · unfold paperT
    rw [Nat.floor_eq_zero]
    norm_num

private theorem lemma5_counterexample_step {c450 c459 c666 p0 p1 p2 : ℝ}
    (hc450_pos : 0 < c450) (hc459_pos : 0 < c459)
    (h450 : c450 ≤ 6376 / 10000) (h459 : c459 ≤ 6320 / 10000) (h666 : c666 ≤ 5138 / 10000)
    (h459_lb : (54 : ℝ) / 100 ≤ c459) (h666_lb : (50 : ℝ) / 100 ≤ c666)
    (h0eq : p0 = 1 - c666)
    (h1eq : p1 = 55 * (((1 - c450 * (1 - p0)) * (1 / 512) + 2 * (1 / 1000)) /
      (c459 * (1 - p0))))
    (h2eq : p2 = 55 * (((1 - c450 * (1 - p1)) * (1 / 512) + 2 * (1 / 1000)) /
      (c459 * (1 - p1)))) :
    (2 : ℝ) / 3 < p2 := by
  have hp0_ge : (4862 : ℝ) / 10000 ≤ p0 := by linarith
  have hp0_le : p0 ≤ 50 / 100 := by linarith
  have hp1_ge : (56 : ℝ) / 100 ≤ p1 := by
    rw [h1eq]
    have h1mp0_pos : 0 < 1 - p0 := by linarith
    have h1mp0_le : 1 - p0 ≤ 5138 / 10000 := by linarith
    have hden_pos : 0 < c459 * (1 - p0) := mul_pos hc459_pos h1mp0_pos
    have hden_le : c459 * (1 - p0) ≤ (6320 / 10000) * (5138 / 10000) :=
      mul_le_mul h459 h1mp0_le (le_of_lt h1mp0_pos) (by norm_num)
    have hprod_le : c450 * (1 - p0) ≤ (6376 / 10000) * (5138 / 10000) :=
      mul_le_mul h450 h1mp0_le (le_of_lt h1mp0_pos) (by norm_num)
    have hnum_ge : (1 - (6376 / 10000) * (5138 / 10000)) * (1 / 512) + 2 / 1000 ≤
        (1 - c450 * (1 - p0)) * (1 / 512) + 2 * (1 / 1000) := by linarith
    have hfrac := div_le_div₀ (by linarith) hnum_ge hden_pos hden_le
    linarith
  have hp1_lt1 : p1 < 1 := by
    rw [h1eq]
    have hprod0 : 0 ≤ c450 * (1 - p0) := mul_nonneg (le_of_lt hc450_pos) (by linarith)
    have hnum_le : (1 - c450 * (1 - p0)) * (1 / 512) + 2 * (1 / 1000) ≤
        1 / 512 + 2 / 1000 := by linarith
    have hden_ge : (54 / 100) * (50 / 100) ≤ c459 * (1 - p0) :=
      mul_le_mul h459_lb (by linarith) (by norm_num) (le_of_lt hc459_pos)
    have hfrac := div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
    linarith
  rw [h2eq]
  have h1mp1_pos : 0 < 1 - p1 := by linarith
  have h1mp1_le : 1 - p1 ≤ 44 / 100 := by linarith
  have hden_pos : 0 < c459 * (1 - p1) := mul_pos hc459_pos h1mp1_pos
  have hden_le : c459 * (1 - p1) ≤ (6320 / 10000) * (44 / 100) :=
    mul_le_mul h459 h1mp1_le (le_of_lt h1mp1_pos) (by norm_num)
  have hprod_le : c450 * (1 - p1) ≤ (6376 / 10000) * (44 / 100) :=
    mul_le_mul h450 h1mp1_le (le_of_lt h1mp1_pos) (by norm_num)
  have hnum_ge : (1 - (6376 / 10000) * (44 / 100)) * (1 / 512) + 2 / 1000 ≤
      (1 - c450 * (1 - p1)) * (1 / 512) + 2 * (1 / 1000) := by linarith
  have hfrac := div_le_div₀ (by linarith) hnum_ge hden_pos hden_le
  linarith

/-- **Counterexample 5b (invariant `p̄_{b, ℓ} ≤ 2 / 3` breaks under literal `paperT`)**:
for `c = ⟨450, 1, 0, 0⟩`, `n = 1`, `p = 1 / 1000`, Lemma 5's hypothesis holds (`468 < 500`) and
`paperT c p n = 55 ≥ 1`, yet the downward recursion `pBarFromBottom` with `fanout = 55`, `R = 9`,
and leaf size `666 ≤ 2 / (3 p)` exceeds `2 / 3` at height `2` (and exceeds `1` at height `4`),
violating the paper's inductive claim `p̄_{b, ℓ} ≤ 2 / 3` (`main.tex:624`). -/
theorem lemma5_paperT_invariant_counterexample :
    let c : ImplementationConstants := ⟨450, 1, 0, 0⟩
    let n : ℕ := 1
    let p : ℝ := 1 / 1000
    paramR c p n = 9 ∧
      ((c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n : ℕ) : ℝ) < 1 / (2 * p) ∧
      paperT c p n = 55 ∧
      (2 : ℝ) / 3 < pBarFromBottom c n p (fun _ ↦ paperT c p n) (fun _ ↦ paramR c p n)
        (fun _ ↦ paramR c p n) 666 2 := by
  have hR : paramR ⟨450, 1, 0, 0⟩ (1 / 1000 : ℝ) 1 = 9 := by
    unfold paramR
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    have harg : ((1 / 1000 : ℝ) * (450 : ℕ) * (1 : ℕ) * (1 - 2 / 3) + 2 / 3) /
        (2 * (1 : ℕ) * (1 : ℕ) * (1 / 1000)) = 2450 / 6 := by norm_num
    rw [harg, Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [show ((9 - 1 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
        Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    · rw [show ((9 : ℕ) : ℝ) = (9 : ℝ) by norm_num,
        Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
  have hT : paperT ⟨450, 1, 0, 0⟩ (1 / 1000 : ℝ) 1 = 55 := by
    unfold paperT
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨hR, by rw [hR]; norm_num, hT, ?_⟩
  rw [hR, hT]
  -- Sharp rational bounds on `(999/1000)^k` via `pow_mul` and `pow_add` (avoiding high-exp `ring`).
  have h10 : ((999 : ℝ) / 1000) ^ 10 ≤ 990045 / 1000000 := by norm_num
  have h50 : ((999 : ℝ) / 1000) ^ 50 ≤ 95121 / 100000 := by
    calc ((999 : ℝ) / 1000) ^ 50 = (((999 : ℝ) / 1000) ^ 10) ^ 5 := by rw [← pow_mul]
      _ ≤ (990045 / 1000000) ^ 5 := pow_le_pow_left₀ (by positivity) h10 5
      _ ≤ 95121 / 100000 := by norm_num
  have h150 : ((999 : ℝ) / 1000) ^ 150 ≤ 86066 / 100000 := by
    calc ((999 : ℝ) / 1000) ^ 150 = (((999 : ℝ) / 1000) ^ 50) ^ 3 := by rw [← pow_mul]
      _ ≤ (95121 / 100000) ^ 3 := pow_le_pow_left₀ (by positivity) h50 3
      _ ≤ 86066 / 100000 := by norm_num
  have h450 : ((999 : ℝ) / 1000) ^ 450 ≤ 6376 / 10000 := by
    calc ((999 : ℝ) / 1000) ^ 450 = (((999 : ℝ) / 1000) ^ 150) ^ 3 := by rw [← pow_mul]
      _ ≤ (86066 / 100000) ^ 3 := pow_le_pow_left₀ (by positivity) h150 3
      _ ≤ 6376 / 10000 := by norm_num
  have h459 : ((999 : ℝ) / 1000) ^ 459 ≤ 6320 / 10000 := by
    have h9 : ((999 : ℝ) / 1000) ^ 9 ≤ 9911 / 10000 := by norm_num
    calc ((999 : ℝ) / 1000) ^ 459 = ((999 : ℝ) / 1000) ^ 450 * ((999 : ℝ) / 1000) ^ 9 := by
          rw [← pow_add]
      _ ≤ (6376 / 10000) * (9911 / 10000) := mul_le_mul h450 h9 (by positivity) (by norm_num)
      _ ≤ 6320 / 10000 := by norm_num
  have h666 : ((999 : ℝ) / 1000) ^ 666 ≤ 5138 / 10000 := by
    have h200 : ((999 : ℝ) / 1000) ^ 200 ≤ 8187 / 10000 := by
      calc ((999 : ℝ) / 1000) ^ 200 = (((999 : ℝ) / 1000) ^ 50) ^ 4 := by rw [← pow_mul]
        _ ≤ (95121 / 100000) ^ 4 := pow_le_pow_left₀ (by positivity) h50 4
        _ ≤ 8187 / 10000 := by norm_num
    have h16 : ((999 : ℝ) / 1000) ^ 16 ≤ 9842 / 10000 := by
      calc ((999 : ℝ) / 1000) ^ 16 = ((999 : ℝ) / 1000) ^ 10 * ((999 : ℝ) / 1000) ^ 6 := by
            rw [← pow_add]
        _ ≤ (990045 / 1000000) * ((999 : ℝ) / 1000) ^ 6 :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
        _ ≤ 9842 / 10000 := by norm_num
    have h216 : ((999 : ℝ) / 1000) ^ 216 ≤ 8058 / 10000 := by
      calc ((999 : ℝ) / 1000) ^ 216 = ((999 : ℝ) / 1000) ^ 200 * ((999 : ℝ) / 1000) ^ 16 := by
            rw [← pow_add]
        _ ≤ (8187 / 10000) * (9842 / 10000) := mul_le_mul h200 h16 (by positivity) (by norm_num)
        _ ≤ 8058 / 10000 := by norm_num
    calc ((999 : ℝ) / 1000) ^ 666 = ((999 : ℝ) / 1000) ^ 450 * ((999 : ℝ) / 1000) ^ 216 := by
          rw [← pow_add]
      _ ≤ (6376 / 10000) * (8058 / 10000) := mul_le_mul h450 h216 (by positivity) (by norm_num)
      _ ≤ 5138 / 10000 := by norm_num
  have h459_lb : (54 : ℝ) / 100 ≤ ((999 : ℝ) / 1000) ^ 459 := by
    have hb := one_sub_mul_le_one_sub_pow (p := (1 / 1000 : ℝ)) (by norm_num) 459
    have heq : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
    rw [heq] at hb
    exact le_trans (by norm_num) hb
  have h666_lb : (50 : ℝ) / 100 ≤ ((999 : ℝ) / 1000) ^ 666 := by
    have h11_lb : (989 : ℝ) / 1000 ≤ ((999 : ℝ) / 1000) ^ 11 := by
      have hb := one_sub_mul_le_one_sub_pow (p := (1 / 1000 : ℝ)) (by norm_num) 11
      have heq : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
      rw [heq] at hb
      exact le_trans (by norm_num) hb
    have h66_lb : (935 : ℝ) / 1000 ≤ ((999 : ℝ) / 1000) ^ 66 := by
      calc (935 : ℝ) / 1000 ≤ (989 / 1000) ^ 6 := by norm_num
        _ ≤ (((999 : ℝ) / 1000) ^ 11) ^ 6 := pow_le_pow_left₀ (by norm_num) h11_lb 6
        _ = ((999 : ℝ) / 1000) ^ 66 := by rw [← pow_mul]
    have h660_lb : (51 : ℝ) / 100 ≤ ((999 : ℝ) / 1000) ^ 660 := by
      calc (51 : ℝ) / 100 ≤ (935 / 1000) ^ 10 := by norm_num
        _ ≤ (((999 : ℝ) / 1000) ^ 66) ^ 10 := pow_le_pow_left₀ (by norm_num) h66_lb 10
        _ = ((999 : ℝ) / 1000) ^ 660 := by rw [← pow_mul]
    have h6_lb : (994 : ℝ) / 1000 ≤ ((999 : ℝ) / 1000) ^ 6 := by norm_num
    calc (50 : ℝ) / 100 ≤ (51 / 100) * (994 / 1000) := by norm_num
      _ ≤ ((999 : ℝ) / 1000) ^ 660 * ((999 : ℝ) / 1000) ^ 6 :=
          mul_le_mul h660_lb h6_lb (by norm_num) (by positivity)
      _ = ((999 : ℝ) / 1000) ^ 666 := by rw [← pow_add]
  have h0eq : pBarFromBottom ⟨450, 1, 0, 0⟩ 1 (1 / 1000) (fun _ ↦ 55) (fun _ ↦ 9) (fun _ ↦ 9)
      666 0 = 1 - ((999 : ℝ) / 1000) ^ 666 := by
    rw [pBarFromBottom_zero, gp_eq_one_sub_pow]
    rw [show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num]
  have hstep_eq : ∀ q : ℝ,
      55 * clinr1ErrorBoundSplit ⟨450, 1, 0, 0⟩ 1 9 (rsvBlockSize ⟨450, 1, 0, 0⟩ 1 9) (1 / 1000) q =
        55 * (((1 - ((999 : ℝ) / 1000) ^ 450 * (1 - q)) * (1 / 512) + 2 * (1 / 1000)) /
          (((999 : ℝ) / 1000) ^ 459 * (1 - q))) := by
    intro q
    rw [clinr1ErrorBoundSplit_eq_add, rsvBlockSize_eq_add, gp_eq_one_sub_pow, gp_eq_one_sub_pow]
    have hsub : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
    have h29 : (2 : ℝ) ^ (-((9 : ℕ) : ℤ)) = 1 / 512 := by norm_num
    have h450n : 450 * 1 = 450 := rfl
    have h459n : 450 * 1 + 9 * (1 * 1 + 0) = 459 := rfl
    have h1n : 1 * 1 + 0 = 1 := rfl
    have h0n : 0 * 1 = 0 := rfl
    have hp1 : (1 : ℝ) - ((999 : ℝ) / 1000) ^ 1 = 1 / 1000 := by norm_num
    have hp0 : (1 : ℝ) - ((999 : ℝ) / 1000) ^ 0 = 0 := by norm_num
    dsimp only
    rw [h450n, h459n, h1n, h0n, hsub, h29, hp1, hp0, add_zero]
  exact lemma5_counterexample_step (by positivity) (by positivity)
    h450 h459 h666 h459_lb h666_lb h0eq (hstep_eq _) (hstep_eq _)

/-- **Counterexample 5c (dropped ceiling on `t_1` makes literal Lemma 5 RHS fall below the
unavoidable RSI error floor `g_p(A_I n)`)**:
for `c = ⟨1, 1, 1, 1⟩`, `n = 1`, `p = 1 / 1000`, `s = 2000 > 1 / p`, and depth `D = 3`, the
literal Lemma 5 bound `s * p^(D+1) * ((9(4 A_V n + 2 B_V) + 3 A_I n) / 2)^D` equals
`2 * 10^(-9) * (57 / 2)^3 < 5 * 10^(-5)`, which is strictly smaller than `g_p(A_I n) = 1 / 1000`
(the unavoidable logical error rate of the single final RSI block noted in `main.tex:326`). -/
theorem lemma5_dropped_ceiling_counterexample :
    let c : ImplementationConstants := ⟨1, 1, 1, 1⟩
    let n : ℕ := 1
    let p : ℝ := 1 / 1000
    let s : ℕ := 2000
    let D : ℕ := 3
    1 / p < (s : ℝ) ∧
      ((c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n : ℕ) : ℝ) < 1 / (2 * p) ∧
      (s : ℝ) * p ^ (D + 1) *
          ((9 * (4 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) + 3 * (c.aI : ℝ) * (n : ℝ)) / 2) ^ D <
        gp p (c.aI * n) := by
  have hR_le : paramR ⟨1, 1, 1, 1⟩ (1 / 1000 : ℝ) 1 ≤ 9 := by
    unfold paramR
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    have harg : ((1 / 1000 : ℝ) * (1 : ℕ) * (1 : ℕ) * (1 - 2 / 3) + 2 / 3) /
        (2 * (1 : ℕ) * (1 : ℕ) * (1 / 1000)) = 2001 / 6 := by norm_num
    rw [harg, Nat.ceil_le, show ((9 : ℕ) : ℝ) = (9 : ℝ) by norm_num,
      Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · have hR_r : (paramR ⟨1, 1, 1, 1⟩ (1 / 1000 : ℝ) 1 : ℝ) ≤ 9 := by exact_mod_cast hR_le
    push_cast
    linarith
  · rw [gp_eq_one_sub_pow]
    norm_num

/-! ### 6. Lemma 6 (`lemma:gateoverheadbound`, `main.tex:633-653`) and sharp small-`m p` bound -/

/-- General affine gate overhead bound on `uniformlyBoundedTree` whenever every single-level
expected gate step satisfies `clinr1ExpectedGatesBoundSplit c n m p (2/3) s ≤ a * s + b` with
`1 < a` and `0 ≤ b`: `sHat / s ≤ (1 + (9 / 4) * b * p / (a - 1)) * a^(d + 1)`. -/
theorem uniformlyBounded_gateOverhead_of_affine {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n d s : ℕ} (hn : 1 ≤ n) {p q sHat a b : ℝ} (hp0 : 0 < p) (hp11 : p ≤ 1 / 11)
    (hsp : 1 / p < (s : ℝ))
    (hmp : (rsvBlockSize c n (paramR c p n) : ℝ) * p < 1 / 2)
    (hT : 0 < repairedT c p n)
    (ha1 : 1 < a) (hb0 : 0 ≤ b)
    (hstep : ∀ x : ℝ, 0 ≤ x →
      clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (paramR c p n)) p (2 / 3) x ≤
        a * x + b)
    (E : TreeExecution c n p (uniformlyBoundedTree c n d s p hT) q sHat) :
    sHat / (s : ℝ) ≤ (1 + (9 / 4) * (b * p) / (a - 1)) * a ^ (d + 1) := by
  have hp1 : p < 1 := by linarith
  have hsp1 : 1 < (s : ℝ) * p := by
    have := (div_lt_iff₀ hp0).mp hsp; linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : 0 < 1 / p := by positivity
    linarith
  set t' := leafCount s p
  set T := repairedT c p n
  set R := paramR c p n
  set fanoutH := fun j ↦ if j = d then natCeilDiv t' (T ^ d) else T
  have hpbar := uniformlyBounded_pBar_le_two_thirds (d := d) hAv hn hp0 hp11 hsp hmp
  have hvalid : (uniformlyBoundedTree c n d s p hT).IsValid :=
    buildUniformTree_isValid (leafCount_pos hsp1) hT
  have hbnd := buildUniformTree_satisfiesHeightBounds d s t' T R hT
  have haff := treeExecution_affine_gates_le (le_of_lt hp0) hp1 (by norm_num : (2 : ℝ) / 3 < 1)
    hvalid hbnd (fun _ ↦ le_rfl) (fun j hj ↦ hpbar j (Nat.lt_succ_iff.mp hj)) hstep E
  -- Bound every level count `|subtreesAtHeight j| ≤ t' ≤ (9/4) * s * p`.
  have hsum_le :
      (∑ j : Fin (d + 1), a ^ (d + 1 - 1 - j.1) *
          (((uniformlyBoundedTree c n d s p hT).subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ)) ≤
        (9 / 4 * ((s : ℝ) * p)) * ((a ^ (d + 1) - 1) / (a - 1)) := by
    have hterm_le : ∀ j : Fin (d + 1),
        a ^ (d + 1 - 1 - j.1) *
          (((uniformlyBoundedTree c n d s p hT).subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ) ≤
          a ^ (d - j.1) * (9 / 4 * ((s : ℝ) * p)) := by
      intro j
      have hj_le : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
      have hlen_le : ((uniformlyBoundedTree c n d s p hT).subtreesAtHeight j.1
          (le_of_lt j.2)).length ≤ t' := by
        dsimp only [uniformlyBoundedTree]
        rw [buildUniformTree_levelCount d s t' T R hT hj_le]
        exact natCeilDiv_le_self (Nat.pow_pos hT)
      have hlen_r : (((uniformlyBoundedTree c n d s p hT).subtreesAtHeight j.1
          (le_of_lt j.2)).length : ℝ) ≤ 9 / 4 * ((s : ℝ) * p) :=
        (by exact_mod_cast hlen_le : _ ≤ (t' : ℝ)).trans (leafCount_le_nine_fourths hsp1)
      have hexp : d + 1 - 1 - j.1 = d - j.1 := by omega
      rw [hexp]
      exact mul_le_mul_of_nonneg_left hlen_r (pow_nonneg (by linarith) _)
    calc
      (∑ j : Fin (d + 1), a ^ (d + 1 - 1 - j.1) *
          (((uniformlyBoundedTree c n d s p hT).subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ))
        ≤ ∑ j : Fin (d + 1), a ^ (d - j.1) * (9 / 4 * ((s : ℝ) * p)) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (9 / 4 * ((s : ℝ) * p)) * ∑ j : Fin (d + 1), a ^ (d - j.1) := by
          rw [← Finset.sum_mul, mul_comm]
      _ = (9 / 4 * ((s : ℝ) * p)) * ∑ k ∈ Finset.range (d + 1), a ^ k := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ a ^ (d - k)) (d + 1)]
          exact Finset.sum_range_reflect (fun k ↦ a ^ k) (d + 1)
      _ = (9 / 4 * ((s : ℝ) * p)) * ((a ^ (d + 1) - 1) / (a - 1)) := by
          rw [geom_sum_eq (ne_of_gt ha1)]
  have hgeom_le : (a ^ (d + 1) - 1) / (a - 1) ≤ a ^ (d + 1) / (a - 1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have htree_sz : (uniformlyBoundedTree c n d s p hT).treeSize = s := rfl
  have hsHat_le : sHat ≤ a ^ (d + 1) * (s : ℝ) +
      b * ((9 / 4 * ((s : ℝ) * p)) * (a ^ (d + 1) / (a - 1))) := by
    rw [affineGateFormula_eq_add] at haff
    rw [htree_sz] at haff
    have hb_mul : b * (∑ j : Fin (d + 1), a ^ (d + 1 - 1 - j.1) *
        (((uniformlyBoundedTree c n d s p hT).subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ)) ≤
        b * ((9 / 4 * ((s : ℝ) * p)) * (a ^ (d + 1) / (a - 1))) := by
      refine mul_le_mul_of_nonneg_left ?_ hb0
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hgeom_le (by positivity))
    linarith
  rw [div_le_iff₀ hs_pos]
  calc
    sHat ≤ a ^ (d + 1) * (s : ℝ) +
        b * ((9 / 4 * ((s : ℝ) * p)) * (a ^ (d + 1) / (a - 1))) := hsHat_le
    _ = (1 + (9 / 4) * (b * p) / (a - 1)) * a ^ (d + 1) * (s : ℝ) := by
        field_simp [ne_of_gt (sub_pos.mpr ha1)]

/-- **Lemma 6 (`lemma:gateoverheadbound`, `main.tex:633-653`)**:
under the repaired Lemma 5 conditions, any execution `E` of `uniformlyBoundedTree c n d s p hT`
(depth `D = d + 1 ≥ 1`) satisfies `sHat / s ≤ (47 / 20) * 6^D ≤ 2 * 12^D`, proved via the exact
level-sum bound without dropping ceilings on `t_1` or requiring `s_{D, j} ≥ 1/(2p)`. -/
theorem lemma_gate_overhead_bounded {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n d s : ℕ} (hn : 1 ≤ n) {p q sHat : ℝ} (hp0 : 0 < p) (hp11 : p ≤ 1 / 11)
    (hsp : 1 / p < (s : ℝ))
    (hhyp : ((c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n : ℕ) : ℝ) <
      1 / (2 * p))
    (hT : 0 < repairedT c p n)
    (E : TreeExecution c n p (uniformlyBoundedTree c n d s p hT) q sHat) :
    sHat / (s : ℝ) ≤ (47 / 20 : ℝ) * (6 : ℝ) ^ (d + 1) ∧
      sHat / (s : ℝ) ≤ 2 * (12 : ℝ) ^ (d + 1) := by
  have hp1 : p < 1 := by linarith
  have hmAi_lt : ((rsvBlockSize c n (paramR c p n) : ℝ) + (c.aI * n : ℝ)) < 1 / (2 * p) := by
    have hle : rsvBlockSize c n (paramR c p n) + c.aI * n ≤
        c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n := by
      have h2R : paramR c p n * (c.aV * n + c.bV) ≤ 2 * paramR c p n * (c.aV * n + c.bV) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [rsvBlockSize_eq_add]; omega
    have hle_r : ((rsvBlockSize c n (paramR c p n) : ℝ) + (c.aI * n : ℝ)) ≤
        ((c.aP * n + 2 * paramR c p n * (c.aV * n + c.bV) + c.aI * n : ℕ) : ℝ) := by
      exact_mod_cast hle
    exact lt_of_le_of_lt hle_r hhyp
  have hmp : (rsvBlockSize c n (paramR c p n) : ℝ) * p < 1 / 2 := by
    have hm_lt : (rsvBlockSize c n (paramR c p n) : ℝ) < 1 / (2 * p) := by
      have : (0 : ℝ) ≤ (c.aI * n : ℝ) := by positivity
      linarith
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * p)).mp hm_lt
    linarith
  have hstep : ∀ x : ℝ, 0 ≤ x →
      clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (paramR c p n)) p (2 / 3) x ≤
        6 * x + 3 / p := by
    intro x hx
    rw [clinr1ExpectedGatesBoundSplit_eq_add]
    have hbern : 1 / 2 < (1 - p) ^ rsvBlockSize c n (paramR c p n) := by
      have hb := one_sub_mul_le_one_sub_pow (le_of_lt hp1) (rsvBlockSize c n (paramR c p n))
      linarith
    have hden_ge : (1 : ℝ) / 6 ≤ (1 - p) ^ rsvBlockSize c n (paramR c p n) * (1 - 2 / 3) := by
      nlinarith
    have hnum0 : 0 ≤ (rsvBlockSize c n (paramR c p n) : ℝ) + x := by positivity
    have hdiv := div_le_div₀ hnum0 le_rfl (by norm_num : (0 : ℝ) < 1 / 6) hden_ge
    have hai0 : (0 : ℝ) ≤ (c.aI * n : ℝ) := by positivity
    have h3p : 6 * ((rsvBlockSize c n (paramR c p n) : ℝ) + (c.aI * n : ℝ)) < 3 / p := by
      have hmul := mul_lt_mul_of_pos_left hmAi_lt (by norm_num : (0 : ℝ) < 6)
      have heq : 6 * (1 / (2 * p)) = 3 / p := by ring
      linarith
    linarith
  have hbound := uniformlyBounded_gateOverhead_of_affine hAv hn hp0 hp11 hsp hmp hT
    (by norm_num : (1 : ℝ) < 6) (by positivity : 0 ≤ 3 / p) hstep E
  have hbp_simp : (1 + (9 / 4 : ℝ) * ((3 / p) * p) / (6 - 1)) = 47 / 20 := by
    field_simp [ne_of_gt hp0]
    norm_num
  rw [hbp_simp] at hbound
  refine ⟨hbound, hbound.trans ?_⟩
  have hpow : (6 : ℝ) ^ (d + 1) ≤ (1 / 2) * (12 : ℝ) ^ (d + 1) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le d))
    have h12 : (12 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (d + 1) * (6 : ℝ) ^ (d + 1) := by
      rw [← mul_pow]; norm_num
    rw [h12]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (d + 1)]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (d + 1)]

/-- **Tight small-`m p` gate overhead bound for Theorem 1**:
when `m p ≤ 1 / 10`, `A_I n p ≤ 1 / 10`, and `D = d + 1 ≥ 2` (`1 ≤ d`), the exact level-sum
bound tightens to `sHat / s ≤ 4^D` (which satisfies `4^D ≤ 24 * ⌈(s p)^4⌉₊` for EVERY `s p > 1`,
repairing the broken intermediate inequality `2 * 12^D < 24 * ⌈(s p)^4⌉₊` of `main.tex:322`). -/
theorem lemma_gate_overhead_small_mp {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {p q sHat : ℝ} (hp0 : 0 < p) (hp11 : p ≤ 1 / 11)
    (hsp : 1 / p < (s : ℝ))
    (hmp : (rsvBlockSize c n (paramR c p n) : ℝ) * p ≤ 1 / 10)
    (haip : (c.aI * n : ℝ) * p ≤ 1 / 10)
    (hT : 0 < repairedT c p n)
    (E : TreeExecution c n p (uniformlyBoundedTree c n d s p hT) q sHat) :
    sHat / (s : ℝ) ≤ (4 : ℝ) ^ (d + 1) := by
  have hp1 : p < 1 := by linarith
  have hmp_half : (rsvBlockSize c n (paramR c p n) : ℝ) * p < 1 / 2 := by linarith
  have hstep : ∀ x : ℝ, 0 ≤ x →
      clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (paramR c p n)) p (2 / 3) x ≤
        (10 / 3) * x + (13 / 30) / p := by
    intro x hx
    rw [clinr1ExpectedGatesBoundSplit_eq_add]
    have hbern : 9 / 10 ≤ (1 - p) ^ rsvBlockSize c n (paramR c p n) := by
      have hb := one_sub_mul_le_one_sub_pow (le_of_lt hp1) (rsvBlockSize c n (paramR c p n))
      linarith
    have hden_ge : (3 : ℝ) / 10 ≤ (1 - p) ^ rsvBlockSize c n (paramR c p n) * (1 - 2 / 3) := by
      nlinarith
    have hnum0 : 0 ≤ (rsvBlockSize c n (paramR c p n) : ℝ) + x := by positivity
    have hdiv := div_le_div₀ hnum0 le_rfl (by norm_num : (0 : ℝ) < 3 / 10) hden_ge
    have hm_le : (rsvBlockSize c n (paramR c p n) : ℝ) ≤ (1 / 10) / p :=
      (le_div_iff₀ hp0).mpr hmp
    have hai_le : (c.aI * n : ℝ) ≤ (1 / 10) / p := (le_div_iff₀ hp0).mpr haip
    have hdiv_simp : ((rsvBlockSize c n (paramR c p n) : ℝ) + x) / (3 / 10) =
        (10 / 3) * (rsvBlockSize c n (paramR c p n) : ℝ) + (10 / 3) * x := by ring
    have hcomb : (10 / 3 : ℝ) * ((1 / 10) / p) + (1 / 10) / p = (13 / 30) / p := by ring
    linarith
  have hbound := uniformlyBounded_gateOverhead_of_affine hAv hn hp0 hp11 hsp hmp_half hT
    (by norm_num : (1 : ℝ) < 10 / 3) (by positivity : 0 ≤ (13 / 30) / p) hstep E
  have hcoeff : 1 + (9 / 4 : ℝ) * (((13 / 30) / p) * p) / (10 / 3 - 1) = 397 / 280 := by
    field_simp [ne_of_gt hp0]
    norm_num
  rw [hcoeff] at hbound
  refine hbound.trans ?_
  have hpow : (397 / 280 : ℝ) * (10 / 3 : ℝ) ^ (d + 1) ≤ (4 : ℝ) ^ (d + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 1 + k + 1 = k + 2 by omega, pow_add, pow_add]
    have hbase : (397 / 280 : ℝ) * (10 / 3 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 2 := by norm_num
    have htail : (10 / 3 : ℝ) ^ k ≤ (4 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hk0 : (0 : ℝ) ≤ (10 / 3 : ℝ) ^ k := by positivity
    nlinarith
  exact hpow

/-- **Counterexample to the intermediate inequality `2 * 12^D < 24 * ⌈(sp)^4⌉₊` (`main.tex:322`)**:
at `sp = 3 / 2`, `D = max 1 ⌈log_2(3 / 2) + 1⌉₊ = 2`, giving `2 * 12^2 = 288`, whereas
`24 * ⌈(3 / 2)^4⌉₊ = 24 * 6 = 144 < 288`. (Theorem 1's actual claim `ω_G ≤ 24 * ⌈(sp)^4⌉₊`
nevertheless holds via `lemma_gate_overhead_small_mp`!) -/
theorem thm1_intermediate_bound_counterexample :
    let sp : ℝ := 3 / 2
    let D : ℕ := max 1 ⌈Real.logb 2 sp + 1⌉₊
    D = 2 ∧ 24 * (⌈sp ^ 4⌉₊ : ℝ) < 2 * (12 : ℝ) ^ D := by
  have hD : max 1 ⌈Real.logb 2 (3 / 2 : ℝ) + 1⌉₊ = 2 := by
    have hlog_pos : 0 < Real.logb 2 (3 / 2 : ℝ) :=
      Real.logb_pos (by norm_num) (by norm_num)
    have hlog_le : Real.logb 2 (3 / 2 : ℝ) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    have hceil : ⌈Real.logb 2 (3 / 2 : ℝ) + 1⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      constructor <;> norm_num <;> linarith
    rw [hceil]; norm_num
  have hceil4 : ⌈((3 / 2 : ℝ) ^ 4)⌉₊ = 6 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨hD, ?_⟩
  rw [hD, hceil4]
  norm_num

end Papers.arxiv_2511_22624
