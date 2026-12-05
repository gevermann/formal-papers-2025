module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PerfectMatchingHamiltonian.Prism
public import Papers.arxiv_2506_17922.Defs

import Papers.arxiv_2506_17922.CyclesAndPaths
import Mathlib.Tactic.FinCases

/-!
# Total Vertex Irregularity Strength of Prism and Wheel Graphs

Formalization of the exact total vertex irregularity strength of prism graphs $D_n$ and wheel
graphs $W_n$, corresponding to Section 3.2 (Theorems 3.3 and 3.4) of Aleams Barra, *A Unified
Approach to Total Vertex Irregularity Strength* (`arXiv:2506.17922`), formalized under standard
Lean axioms.

## Main declarations

- **Prism graphs (`SimpleGraph.prismGraph n`, $D_n$)**:
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_prismGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_prismGraph_nat`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_prismGraph_one`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_prismGraph_two`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_prismGraph_pos`.
- **Wheel graphs (`SimpleGraph.wheelGraph n`, $W_n$)**:
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_wheelGraph_three`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_wheelGraph_four`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_wheelGraph_five`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_wheelGraph_six`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_wheelGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_wheelGraph_nat`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex`, Section 3.2
(lines 365–468):
- Lines 378–409: $\mathrm{tvs}(D_n) = \lceil n / 2 \rceil + 1$ for prism graphs $D_n$, via the
  $3$-regular lower bound $\lceil (2n + 3) / 4 \rceil$ and a four-bucket $\{1, s\}$-edge labeling.
- Lines 411–468: $\mathrm{tvs}(W_n) = \lceil (n + 3) / 4 \rceil$ for wheel graphs $W_n$ ($n \ge 3$),
  via the degree-$3$ rim lower bound, explicit labelings for $3 \le n \le 6$, and a cycle-to-wheel
  $\{1, s\}$-edge labeling lift with four rim buckets plus the center vertex for $n \ge 7$.

## Formalization Notes

- **Proof-text bucket subscript in $D_n$ (lines 392, 394, 399)**: the source writes $V_{s+1}$
  instead of $V_{s+2}$ for the vertices of edge sum $s + 2$, whereas line 404 uses the true sum
  $s + 2$ in $\mathrm{wt}(\mathbf{V_3}, \mathbf{V_{s+2}}) = \langle [4, s + 2], [s + 3, n + 3]
  \rangle$.
- **Proof-text bucket subscript and vertex labels in $W_n$ (lines 432, 435, 441)**: after
  defining $V_{s+2}$ as the set of rim vertices of edge sum $s + 2$ on line 431, lines 432, 435,
  and 441 write $V_{s+1}$, vertex labels $[2, s]$, and weights $\mathbf{s + 1} + [2, s] =
  [s + 3, 2s + 1]$ instead of edge sum $s + 2$ with vertex labels $[1, s - 1]$, which produce the
  same weight interval $(s + 2) + [1, s - 1] = [s + 3, 2s + 1]$.
-/

@[expose] public section

namespace SimpleGraph
export PaperLib.SimpleGraph (prismGraph)
end SimpleGraph

namespace Papers.arxiv_2506_17922

open scoped Finset SimpleGraph

/-! ### 1. Total Vertex Irregularity Strength of Prism Graphs $D_n$ -/

private lemma fin_sub_one_ne_add_one_prism {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i - 1 ≠ i + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hne : (i - 1 : Fin (m + 3)) ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  exact hne

private lemma cycleGraph_adj_iff_sub_or_add_prism {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := SimpleGraph.mem_neighborFinset (G := SimpleGraph.cycleGraph (m + 2)) i j
  rw [SimpleGraph.cycleGraph_neighborFinset] at this
  simpa using this.symm

private lemma neighborFinset_prismGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) (b : Bool) :
    (SimpleGraph.prismGraph n).neighborFinset (i, b) = {(i - 1, b), (i + 1, b), (i, !b)} := by
  ext ⟨j, c⟩
  rw [SimpleGraph.mem_neighborFinset, PaperLib.SimpleGraph.prismGraph_adj,
    cycleGraph_adj_iff_sub_or_add_prism hn i j]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b <;> cases c <;> simp [eq_comm]

private lemma sum_neighborFinset_prismGraph {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (i : Fin n) (b : Bool) (f : Fin n × Bool → M) :
    ∑ w ∈ (SimpleGraph.prismGraph n).neighborFinset (i, b), f w =
      f (i - 1, b) + f (i + 1, b) + f (i, !b) := by
  rw [neighborFinset_prismGraph (by omega) i b]
  have hne1 : (i - 1, b) ≠ (i + 1, b) :=
    fun h ↦ fin_sub_one_ne_add_one_prism hn i (congrArg Prod.fst h)
  have hne2 : (i - 1, b) ≠ (i, !b) := fun h ↦ by
    have hb := congrArg Prod.snd h
    cases b <;> simp at hb
  have hne3 : (i + 1, b) ≠ (i, !b) := fun h ↦ by
    have hb := congrArg Prod.snd h
    cases b <;> simp at hb
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton, add_assoc]

private def prismEdgeVal (n s : ℕ) (x y : Fin n × Bool) : ℕ :=
  match x.2, y.2 with
  | false, false => 1
  | true, true => s
  | _, _ => if min x.1.val y.1.val < s - 1 then 1 else s

private lemma prismEdgeVal_symm (n s : ℕ) (x y : Fin n × Bool) :
    prismEdgeVal n s x y = prismEdgeVal n s y x := by
  rcases x with ⟨i, k⟩
  rcases y with ⟨j, l⟩
  cases k <;> cases l <;> simp [prismEdgeVal, Nat.min_comm]

private lemma prismEdgeVal_eq_one_or (n s : ℕ) (x y : Fin n × Bool) :
    prismEdgeVal n s x y = 1 ∨ prismEdgeVal n s x y = s := by
  rcases x with ⟨i, k⟩
  rcases y with ⟨j, l⟩
  cases k <;> cases l <;> dsimp [prismEdgeVal] <;> (try split_ifs) <;> simp

private lemma prismEdgeVal_false_false (n s : ℕ) (i j : Fin n) :
    prismEdgeVal n s (i, false) (j, false) = 1 := rfl

private lemma prismEdgeVal_true_true (n s : ℕ) (i j : Fin n) :
    prismEdgeVal n s (i, true) (j, true) = s := rfl

private lemma prismEdgeVal_false_true (n s : ℕ) (i : Fin n) :
    prismEdgeVal n s (i, false) (i, true) = if i.val < s - 1 then 1 else s := by
  simp [prismEdgeVal]

private lemma prismEdgeVal_true_false (n s : ℕ) (i : Fin n) :
    prismEdgeVal n s (i, true) (i, false) = if i.val < s - 1 then 1 else s := by
  simp [prismEdgeVal]

private def prismBucket (n s : ℕ) : Fin 4 → Finset (Fin n × Bool)
  | 0 => Finset.univ.filter fun x ↦ x.2 = false ∧ x.1.val < s - 1
  | 1 => Finset.univ.filter fun x ↦ x.2 = false ∧ s - 1 ≤ x.1.val
  | 2 => Finset.univ.filter fun x ↦ x.2 = true ∧ x.1.val < s - 1
  | 3 => Finset.univ.filter fun x ↦ x.2 = true ∧ s - 1 ≤ x.1.val

private lemma card_filter_prod_lt {n m : ℕ} (hm : m ≤ n) (k : Bool) :
    #(Finset.univ.filter fun x : Fin n × Bool ↦ x.2 = k ∧ x.1.val < m) = m := by
  refine (Finset.card_bij
    (fun (j : Fin m) _ ↦ ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩, k) : Fin n × Bool))
    (fun j _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact j.isLt)
    (fun a _ b _ hab ↦ Fin.ext (by
      have := congrArg (fun p : Fin n × Bool ↦ p.1.val) hab
      simpa using this))
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with ⟨i, l⟩
      dsimp only at hx
      refine ⟨⟨i.val, hx.2⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext rfl) hx.1.symm)).symm.trans (by simp)

private lemma card_filter_prod_ge {n m : ℕ} (hm : m ≤ n) (k : Bool) :
    #(Finset.univ.filter fun x : Fin n × Bool ↦ x.2 = k ∧ m ≤ x.1.val) = n - m := by
  refine (Finset.card_bij
    (fun (j : Fin (n - m)) _ ↦
      ((⟨m + j.val, by have := j.isLt; omega⟩, k) : Fin n × Bool))
    (fun j _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.le_add_right m j.val)
    (fun a _ b _ hab ↦ Fin.ext (by
      have := congrArg (fun p : Fin n × Bool ↦ p.1.val) hab
      dsimp only at this
      omega))
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with ⟨i, l⟩
      dsimp only at hx
      have hi : i.val < n := i.isLt
      refine ⟨⟨i.val - m, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp only; omega)) hx.1.symm)).symm.trans (by simp)

private lemma prismBucket_card {n s : ℕ} (hs1 : 1 ≤ s) (hs : s - 1 ≤ n) (r : Fin 4) :
    #(prismBucket n s r) =
      match r with
      | 0 => s - 1
      | 1 => n + 1 - s
      | 2 => s - 1
      | 3 => n + 1 - s := by
  have heq : n - (s - 1) = n + 1 - s := by omega
  fin_cases r <;> dsimp [prismBucket]
  · exact card_filter_prod_lt hs false
  · rw [← heq]; exact card_filter_prod_ge hs false
  · exact card_filter_prod_lt hs true
  · rw [← heq]; exact card_filter_prod_ge hs true

private lemma prismGraph_labelable_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    TotalVertexIrregularLabelable (SimpleGraph.prismGraph n) ((n + 3) / 2) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [totalVertexIrregularLabelable_iff]
  set s : ℕ := (n + 3) / 2
  have hdiv := Nat.div_add_mod (n + 3) 2
  have hmod : (n + 3) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hs_ge3 : 3 ≤ s := by omega
  have hs_le_n : s ≤ n := by omega
  have hns : n + 2 ≤ 2 * s := by omega
  let ω : (SimpleGraph.prismGraph n).EdgeLabeling ℕ :=
    mkEdgeLabeling (prismEdgeVal n s) (fun u v _ ↦ prismEdgeVal_symm n s u v)
  have hω : IsOneSEdgeLabeling s ω := by
    rw [isOneSEdgeLabeling_mkEdgeLabeling_iff]
    intro u v _
    exact prismEdgeVal_eq_one_or n s u v
  let B := prismBucket n s
  let c : Fin 4 → ℕ
    | 0 => 3
    | 1 => s + 2
    | 2 => 2 * s + 1
    | 3 => 3 * s
  let a : Fin 4 → ℕ := fun _ ↦ 1
  have hc0 : #(B 0) = s - 1 := prismBucket_card (by omega) (by omega) 0
  have hc1 : #(B 1) = n + 1 - s := prismBucket_card (by omega) (by omega) 1
  have hc2 : #(B 2) = s - 1 := prismBucket_card (by omega) (by omega) 2
  have hc3 : #(B 3) = n + 1 - s := prismBucket_card (by omega) (by omega) 3
  have hsum_deg : ∀ i : Fin 4, ∀ v ∈ B i, ω.weightedDegree v = c i := by
    intro i ⟨v, k⟩ hv
    fin_cases i
    · simp only [B, prismBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨rfl, hlt⟩ := hv
      rw [weightedDegree_mkEdgeLabeling, sum_neighborFinset_prismGraph hn v false]
      simp only [Bool.not_false, prismEdgeVal_false_false, prismEdgeVal_false_true,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      rfl
    · simp only [B, prismBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨rfl, hge⟩ := hv
      rw [weightedDegree_mkEdgeLabeling, sum_neighborFinset_prismGraph hn v false]
      simp only [Bool.not_false, prismEdgeVal_false_false, prismEdgeVal_false_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_of_ge hge)]
      dsimp [c]; omega
    · simp only [B, prismBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨rfl, hlt⟩ := hv
      rw [weightedDegree_mkEdgeLabeling, sum_neighborFinset_prismGraph hn v true]
      simp only [Bool.not_true, prismEdgeVal_true_true, prismEdgeVal_true_false,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      dsimp [c]; omega
    · simp only [B, prismBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨rfl, hge⟩ := hv
      rw [weightedDegree_mkEdgeLabeling, sum_neighborFinset_prismGraph hn v true]
      simp only [Bool.not_true, prismEdgeVal_true_true, prismEdgeVal_true_false,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_of_ge hge)]
      dsimp [c]; omega
  have hIcc : ∀ i j : Fin 4, i ≠ j → (B i).Nonempty → (B j).Nonempty →
      Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
        (Set.Icc (c j + a j) (c j + a j + #(B j) - 1)) := by
    refine disjoint_bucket_Icc_of_lt_chain B c a fun i j hij _ _ ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [B, c, a, hc0, hc1, hc2] <;> omega
  obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover (by omega) ω hω B c a
    (fun ⟨v, k⟩ ↦ by
      cases k
      · by_cases hlt : v.val < s - 1
        · exact ⟨0, by simp [B, prismBucket, hlt]⟩
        · exact ⟨1, by simp [B, prismBucket]; omega⟩
      · by_cases hlt : v.val < s - 1
        · exact ⟨2, by simp [B, prismBucket, hlt]⟩
        · exact ⟨3, by simp [B, prismBucket]; omega⟩)
    (fun i j hij ↦ by
      rw [Finset.disjoint_left]
      intro ⟨v, k⟩ hvi hvj
      cases k <;> fin_cases i <;> fin_cases j <;>
        simp [B, prismBucket] at hij hvi hvj <;> omega)
    hsum_deg
    (fun i hi ↦ by
      have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
      fin_cases i <;> simp [B, a, hc0, hc1, hc2, hc3] at hpos ⊢ <;> omega)
    hIcc
  exact ⟨lam, hlam⟩

/-- Total vertex irregularity strength of a prism graph $D_n$ for `3 ≤ n`:
`totalVertexIrregularityStrength (SimpleGraph.prismGraph n) = ⌈(n : ℚ) / 2⌉₊ + 1`. -/
theorem totalVertexIrregularityStrength_prismGraph {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.prismGraph n) = ⌈(n : ℚ) / 2⌉₊ + 1 := by
  have _ : Nonempty (Fin n × Bool) := ⟨(⟨0, by omega⟩, false)⟩
  have hceil_n : ⌈(n : ℚ) / 2⌉₊ + 1 = (n + 3) / 2 := by
    have hcast : ((n : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = (n : ℚ) / 2 := by push_cast; rfl
    rw [← hcast, ceil_div_nat_eq n 2 (by omega)]
    omega
  have hlow : (n + 3) / 2 ≤ totalVertexIrregularityStrength (SimpleGraph.prismGraph n) := by
    have hlb := baca_lower_bound_nat (SimpleGraph.prismGraph n)
    have hreg := PaperLib.SimpleGraph.isRegularOfDegree_prismGraph hn
    rw [PaperLib.SimpleGraph.card_prismGraph, hreg.minDegree_eq, hreg.maxDegree_eq] at hlb
    have hdiv : (2 * n + 3 + 3) / (3 + 1) = (n + 3) / 2 := by
      have hmul : 2 * n + 3 + 3 = 2 * (n + 3) := by omega
      have h4 : 3 + 1 = 2 * 2 := rfl
      rw [hmul, h4, Nat.mul_div_mul_left (n + 3) 2 (by omega)]
    rwa [hdiv] at hlb
  rw [hceil_n]
  exact totalVertexIrregularityStrength_eq_of_le_of_labelable hlow
    (prismGraph_labelable_of_three_le hn)

/-- Natural-number division form of
`totalVertexIrregularityStrength (SimpleGraph.prismGraph n)` for `3 ≤ n`: `(n + 3) / 2`. -/
theorem totalVertexIrregularityStrength_prismGraph_nat {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.prismGraph n) = (n + 3) / 2 := by
  rw [totalVertexIrregularityStrength_prismGraph hn]
  have hcast : ((n : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = (n : ℚ) / 2 := by push_cast; rfl
  rw [← hcast, ceil_div_nat_eq n 2 (by omega)]
  omega

/-- Boundary value on $D_1$:
`totalVertexIrregularityStrength (SimpleGraph.prismGraph 1) = 2`. -/
theorem totalVertexIrregularityStrength_prismGraph_one :
    totalVertexIrregularityStrength (SimpleGraph.prismGraph 1) = 2 := by
  have hdeg : ∀ v : Fin 1 × Bool, (SimpleGraph.prismGraph 1).degree v = 1 := fun v ↦ by
    fin_cases v <;> decide
  have hreg : (SimpleGraph.prismGraph 1).IsRegularOfDegree 1 := hdeg
  have hlow : 2 ≤ totalVertexIrregularityStrength (SimpleGraph.prismGraph 1) := by
    have hlb := baca_lower_bound_nat (SimpleGraph.prismGraph 1)
    have hcard : Fintype.card (Fin 1 × Bool) = 2 := PaperLib.SimpleGraph.card_prismGraph 1
    rw [hcard, hreg.minDegree_eq, hreg.maxDegree_eq] at hlb
    exact hlb
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  rw [totalVertexIrregularLabelable_iff]
  let lam : TotalLabeling (SimpleGraph.prismGraph 1) ℕ :=
    mkTotalLabeling (fun x ↦ cond x.2 2 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  refine ⟨lam, ?_, ?_⟩
  · rw [isTotalKLabeling_mkTotalLabeling_iff]
    exact ⟨by omega, fun x ↦ by cases x.2 <;> simp,
      fun _ _ _ ↦ ⟨le_rfl, by omega⟩⟩
  · intro u v huv
    have hsum : ∀ x : Fin 1 × Bool, edgeVertexSum lam x = 1 := fun x ↦ by
      simp only [lam, edgeVertexSum_mkTotalLabeling, Finset.sum_const, smul_eq_mul, mul_one,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
    simp only [vertexWeight_apply, hsum, lam, mkTotalLabeling_vertLabel] at huv
    rcases u with ⟨u1, u2⟩
    rcases v with ⟨v1, v2⟩
    refine Prod.ext (Subsingleton.elim u1 v1) ?_
    cases u2 <;> cases v2 <;> simp_all

/-- Boundary value on $D_2$:
`totalVertexIrregularityStrength (SimpleGraph.prismGraph 2) = 2`. -/
theorem totalVertexIrregularityStrength_prismGraph_two :
    totalVertexIrregularityStrength (SimpleGraph.prismGraph 2) = 2 := by
  have hdeg : ∀ v : Fin 2 × Bool, (SimpleGraph.prismGraph 2).degree v = 2 := fun v ↦ by
    fin_cases v <;> decide
  have hreg : (SimpleGraph.prismGraph 2).IsRegularOfDegree 2 := hdeg
  have hlow : 2 ≤ totalVertexIrregularityStrength (SimpleGraph.prismGraph 2) := by
    have hlb := baca_lower_bound_nat (SimpleGraph.prismGraph 2)
    have hcard : Fintype.card (Fin 2 × Bool) = 4 := PaperLib.SimpleGraph.card_prismGraph 2
    rw [hcard, hreg.minDegree_eq, hreg.maxDegree_eq] at hlb
    exact hlb
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  rw [totalVertexIrregularLabelable_iff]
  let edge2 : (Fin 2 × Bool) → (Fin 2 × Bool) → ℕ := fun x y ↦
    if x.2 = false ∧ y.2 = false then 1
    else if x.2 = true ∧ y.2 = true then 2
    else if x.1.val = 0 then 1 else 2
  have hedge2 : ∀ u v, (SimpleGraph.prismGraph 2).Adj u v → edge2 u v = edge2 v u :=
    fun u v huv ↦ by
      rw [PaperLib.SimpleGraph.prismGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp at huv <;> decide
  let lam : TotalLabeling (SimpleGraph.prismGraph 2) ℕ :=
    mkTotalLabeling (fun x ↦ cond x.2 2 1) edge2 hedge2
  refine ⟨lam, ?_, ?_⟩
  · rw [isTotalKLabeling_mkTotalLabeling_iff]
    refine ⟨by omega, fun x ↦ by cases x.2 <;> simp, fun u v _ ↦ ?_⟩
    dsimp [edge2]
    split_ifs <;> omega
  · intro u v huv
    simp only [vertexWeight_apply, lam, edgeVertexSum_mkTotalLabeling,
      mkTotalLabeling_vertLabel] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Combined prism formula for all `1 ≤ n`:
`totalVertexIrregularityStrength (SimpleGraph.prismGraph n) = ⌈(n : ℚ) / 2⌉₊ + 1`. -/
theorem totalVertexIrregularityStrength_prismGraph_pos {n : ℕ} (hn : 1 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.prismGraph n) = ⌈(n : ℚ) / 2⌉₊ + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [totalVertexIrregularityStrength_prismGraph_one]
    have hcast : ((1 : ℕ) : ℚ) / 2 = ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast, ceil_div_nat_eq 1 2 (by omega)]
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hge3
    · rw [totalVertexIrregularityStrength_prismGraph_two]
      have hcast : ((2 : ℕ) : ℚ) / 2 = ((2 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, ceil_div_nat_eq 2 2 (by omega)]
    · exact totalVertexIrregularityStrength_prismGraph hge3

/-! ### 2. Total Vertex Irregularity Strength of Wheel Graphs $W_n$ -/

private lemma le_totalVertexIrregularityStrength_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    ⌈((n + 3 : ℚ) / 4)⌉₊ ≤ totalVertexIrregularityStrength (SimpleGraph.wheelGraph n) := by
  let S : Finset (Option (Fin n)) := Finset.univ.image some
  have hS_card : #S = n := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
      Fintype.card_fin]
  have hdeg : ∀ v ∈ S, (SimpleGraph.wheelGraph n).degree v = 3 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact degree_wheelGraph_some hn i
  have hlb := ceil_card_add_div_le_of_degree_eq (d := 3) hdeg
  rw [hS_card] at hlb
  have h4 : (3 : ℚ) + 1 = 4 := by norm_num
  simpa [h4] using hlb

private lemma fin_sub_one_ne_add_one_wheel {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i - 1 ≠ i + 1 := by
  intro h
  have h2 : (1 + 1 : Fin n) = 0 := by
    have hadd : i + (1 + 1) = i + 0 := by
      calc
        i + (1 + 1) = (i + 1) + 1 := (add_assoc i 1 1).symm
        _ = (i - 1) + 1 := by rw [← h]
        _ = i := sub_add_cancel i 1
        _ = i + 0 := (add_zero i).symm
    exact add_left_cancel hadd
  have hv := congrArg Fin.val h2
  have h1v : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1v, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private def wheelExplicitEdge (n : ℕ) [NeZero n] (spoke rim : Fin n → ℕ)
    (x y : Option (Fin n)) : ℕ :=
  match x, y with
  | none, some i => spoke i
  | some i, none => spoke i
  | some i, some j => if j = i + 1 then rim i else if i = j + 1 then rim j else 1
  | none, none => 1

private lemma wheelExplicitEdge_symm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (spoke rim : Fin n → ℕ)
    (x y : Option (Fin n)) :
    wheelExplicitEdge n spoke rim x y = wheelExplicitEdge n spoke rim y x := by
  cases x with
  | none => cases y <;> rfl
  | some i => cases y with
    | none => rfl
    | some j =>
      dsimp [wheelExplicitEdge]
      by_cases h1 : j = i + 1
      · have h2 : i ≠ j + 1 := by
          intro hij
          have hsub : i = j - 1 := eq_sub_iff_add_eq.mpr h1.symm
          exact fin_sub_one_ne_add_one_wheel hn j (hsub.symm.trans hij)
        split_ifs; rfl
      · by_cases h2 : i = j + 1
        · split_ifs; rfl
        · split_ifs; rfl

private lemma wheel_labelable_of_explicit {n s : ℕ} [NeZero n] (hn : 3 ≤ n) (hs : 1 ≤ s)
    (vert : Option (Fin n) → ℕ) (spoke rim : Fin n → ℕ)
    (hvert : ∀ v, 1 ≤ vert v ∧ vert v ≤ s)
    (hspoke : ∀ i, 1 ≤ spoke i ∧ spoke i ≤ s)
    (hrim : ∀ i, 1 ≤ rim i ∧ rim i ≤ s)
    (hinj : Function.Injective (fun v : Option (Fin n) ↦
      (match v with
      | none => ∑ i : Fin n, spoke i
      | some i => spoke i + rim (i - 1) + rim i) + vert v)) :
    TotalVertexIrregularLabelable (SimpleGraph.wheelGraph n) s := by
  rw [totalVertexIrregularLabelable_iff]
  let lam : TotalLabeling (SimpleGraph.wheelGraph n) ℕ :=
    mkTotalLabeling vert (wheelExplicitEdge n spoke rim)
      (fun u v _ ↦ wheelExplicitEdge_symm hn spoke rim u v)
  refine ⟨lam, ?_, ?_⟩
  · rw [isTotalKLabeling_mkTotalLabeling_iff]
    refine ⟨hs, hvert, fun u v _ ↦ ?_⟩
    cases u with
    | none => cases v with
      | none => dsimp [wheelExplicitEdge]; omega
      | some j => exact hspoke j
    | some i => cases v with
      | none => exact hspoke i
      | some j =>
        dsimp [wheelExplicitEdge]
        split_ifs
        · exact hrim i
        · exact hrim j
        · omega
  · have hsum_none : edgeVertexSum lam none = ∑ i : Fin n, spoke i := by
      simp only [lam, edgeVertexSum_mkTotalLabeling, neighborFinset_wheelGraph_none]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
      rfl
    have hsum_some : ∀ i : Fin n,
        edgeVertexSum lam (some i) = spoke i + rim (i - 1) + rim i := fun i ↦ by
      simp only [lam, edgeVertexSum_mkTotalLabeling, sum_neighborFinset_wheelGraph_some hn i]
      have h1 : wheelExplicitEdge n spoke rim (some i) (some (i - 1)) = rim (i - 1) := by
        dsimp [wheelExplicitEdge]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fin_sub_one_ne_add_one_wheel hn i),
          ite_eq_left_iff.mpr fun h ↦ absurd (sub_add_cancel i 1).symm h]
      have h2 : wheelExplicitEdge n spoke rim (some i) (some (i + 1)) = rim i := by
        dsimp [wheelExplicitEdge]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have h0 : wheelExplicitEdge n spoke rim (some i) none = spoke i := rfl
      rw [h0, h1, h2]
    have hwt : ∀ v : Option (Fin n), vertexWeight lam v =
        (match v with
        | none => ∑ i : Fin n, spoke i
        | some i => spoke i + rim (i - 1) + rim i) + vert v := fun v ↦ by
      cases v with
      | none => simp [vertexWeight_apply, hsum_none, lam]
      | some i => simp [vertexWeight_apply, hsum_some i, lam]
    intro u v huv
    exact hinj (by simpa only [← hwt] using huv)

/-- Exact value on $W_3$: `totalVertexIrregularityStrength (SimpleGraph.wheelGraph 3) = 2`. -/
theorem totalVertexIrregularityStrength_wheelGraph_three :
    totalVertexIrregularityStrength (SimpleGraph.wheelGraph 3) = 2 := by
  have hlow : 2 ≤ totalVertexIrregularityStrength (SimpleGraph.wheelGraph 3) := by
    have h := le_totalVertexIrregularityStrength_wheelGraph (n := 3) (by omega)
    have hcast : ((6 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((3 : ℕ) + 3 : ℚ) / 4 := by norm_num
    rw [← hcast, ceil_div_nat_eq 6 4 (by omega)] at h
    exact h
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  let vert : Option (Fin 3) → ℕ
    | none => 1
    | some 0 => 1
    | some 1 => 2
    | some 2 => 2
  let spoke : Fin 3 → ℕ
    | 0 => 1
    | 1 => 1
    | 2 => 2
  let rim : Fin 3 → ℕ
    | 0 => 1
    | 1 => 2
    | 2 => 1
  exact wheel_labelable_of_explicit (n := 3) (s := 2) (by omega) (by omega) vert spoke rim
    (by decide) (by decide) (by decide) (by decide)

/-- Exact value on $W_4$: `totalVertexIrregularityStrength (SimpleGraph.wheelGraph 4) = 2`. -/
theorem totalVertexIrregularityStrength_wheelGraph_four :
    totalVertexIrregularityStrength (SimpleGraph.wheelGraph 4) = 2 := by
  have hlow : 2 ≤ totalVertexIrregularityStrength (SimpleGraph.wheelGraph 4) := by
    have h := le_totalVertexIrregularityStrength_wheelGraph (n := 4) (by omega)
    have hcast : ((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((4 : ℕ) + 3 : ℚ) / 4 := by norm_num
    rw [← hcast, ceil_div_nat_eq 7 4 (by omega)] at h
    exact h
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  let vert : Option (Fin 4) → ℕ
    | none => 1
    | some 0 => 1
    | some 1 => 1
    | some 2 => 1
    | some 3 => 2
  let spoke : Fin 4 → ℕ
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 2
  let rim : Fin 4 → ℕ
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 2
  exact wheel_labelable_of_explicit (n := 4) (s := 2) (by omega) (by omega) vert spoke rim
    (by decide) (by decide) (by decide) (by decide)

/-- Exact value on $W_5$: `totalVertexIrregularityStrength (SimpleGraph.wheelGraph 5) = 2`. -/
theorem totalVertexIrregularityStrength_wheelGraph_five :
    totalVertexIrregularityStrength (SimpleGraph.wheelGraph 5) = 2 := by
  have hlow : 2 ≤ totalVertexIrregularityStrength (SimpleGraph.wheelGraph 5) := by
    have h := le_totalVertexIrregularityStrength_wheelGraph (n := 5) (by omega)
    have hcast : ((8 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((5 : ℕ) + 3 : ℚ) / 4 := by norm_num
    rw [← hcast, ceil_div_nat_eq 8 4 (by omega)] at h
    exact h
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  let vert : Option (Fin 5) → ℕ
    | none => 1
    | some 0 => 1
    | some 1 => 2
    | some 2 => 1
    | some 3 => 2
    | some 4 => 2
  let spoke : Fin 5 → ℕ
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 2
    | 4 => 2
  let rim : Fin 5 → ℕ
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 2
    | 4 => 1
  exact wheel_labelable_of_explicit (n := 5) (s := 2) (by omega) (by omega) vert spoke rim
    (by decide) (by decide) (by decide) (by decide)

/-- Exact value on $W_6$: `totalVertexIrregularityStrength (SimpleGraph.wheelGraph 6) = 3`. -/
theorem totalVertexIrregularityStrength_wheelGraph_six :
    totalVertexIrregularityStrength (SimpleGraph.wheelGraph 6) = 3 := by
  have hlow : 3 ≤ totalVertexIrregularityStrength (SimpleGraph.wheelGraph 6) := by
    have h := le_totalVertexIrregularityStrength_wheelGraph (n := 6) (by omega)
    have hcast : ((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((6 : ℕ) + 3 : ℚ) / 4 := by norm_num
    rw [← hcast, ceil_div_nat_eq 9 4 (by omega)] at h
    exact h
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  let vert : Option (Fin 6) → ℕ
    | none => 3
    | some 0 => 1
    | some 1 => 2
    | some 2 => 3
    | some 3 => 1
    | some 4 => 1
    | some 5 => 2
  let spoke : Fin 6 → ℕ
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 3
    | 4 => 3
    | 5 => 3
  let rim : Fin 6 → ℕ
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 3
    | 4 => 3
    | 5 => 1
  exact wheel_labelable_of_explicit (n := 6) (s := 3) (by omega) (by omega) vert spoke rim
    (by decide) (by decide) (by decide) (by decide)

private lemma wheelGraph_labelable_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    TotalVertexIrregularLabelable (SimpleGraph.wheelGraph n) ((n + 6) / 4) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [totalVertexIrregularLabelable_iff]
  set s : ℕ := (n + 6) / 4
  have hdiv := Nat.div_add_mod (n + 6) 4
  have hmod : (n + 6) % 4 < 4 := Nat.mod_lt _ (by omega)
  have hs_ge3 : 3 ≤ s := by omega
  have h4s_lo : n + 3 ≤ 4 * s := by omega
  have h4s_hi : 4 * s ≤ n + 6 := by omega
  have h3s_le : 3 * s ≤ n + 2 := by omega
  let u := n + 2 - 3 * s
  let b := s - 1
  let w := s
  have hb : 1 ≤ b := by omega
  have hsum : u + 2 * b + w = n := by omega
  obtain ⟨ωC, U₂, U_mid, U₂s, hωC, hcovC, hd12, hd13, hd23, hc2, hcmid, hc2s,
      hw2, hwmid, hw2s⟩ :=
    exists_cycleGraph_oneS_edgeLabeling_triple s (by omega) hsum (Or.inr hb)
  obtain ⟨U_mid_1, hsub, hc_mid1⟩ :=
    Finset.exists_subset_card_eq (show s - 1 ≤ #U_mid by omega)
  set U_mid_s : Finset (Fin n) := U_mid \ U_mid_1
  have hd_mid : Disjoint U_mid_1 U_mid_s :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
  have hu_mid : U_mid_1 ∪ U_mid_s = U_mid := Finset.union_sdiff_of_subset hsub
  have hc_mids : #U_mid_s = s - 1 := by
    have hcup := Finset.card_union_of_disjoint hd_mid
    rw [hu_mid, hc_mid1, hcmid] at hcup
    omega
  have hd_2_m1 : Disjoint U₂ U_mid_1 := hd12.mono_right hsub
  have hd_2_ms : Disjoint U₂ U_mid_s := hd12.mono_right Finset.sdiff_subset
  have hd_m1_2s : Disjoint U_mid_1 U₂s := hd23.mono_left hsub
  have hd_ms_2s : Disjoint U_mid_s U₂s := hd23.mono_left Finset.sdiff_subset
  let spokeVal : Fin n → ℕ := fun i ↦ if i ∈ U₂ ∪ U_mid_1 then 1 else s
  let ωW : (SimpleGraph.wheelGraph n).EdgeLabeling ℕ :=
    SimpleGraph.EdgeLabeling.mk
      (fun x y h ↦ match x, y with
        | none, some i => spokeVal i
        | some i, none => spokeVal i
        | some i, some j =>
          ωC.get i j ((SimpleGraph.wheelGraph_adj_some_some n i j).mp h)
        | none, none => 1)
      (fun x y h ↦ by
        cases x with
        | none => cases y with
          | none => exact False.elim (SimpleGraph.wheelGraph_adj_none_none n h)
          | some _ => rfl
        | some i => cases y with
          | none => rfl
          | some j => exact ωC.get_comm i j _)
  have hωW : IsOneSEdgeLabeling s ωW := by
    rw [isOneSEdgeLabeling_iff]
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (SimpleGraph.wheelGraph n).Adj x y := he
      change (ωW.get x y hadj = 1 ∨ ωW.get x y hadj = s)
      rw [SimpleGraph.EdgeLabeling.get_mk]
      cases x with
      | none => cases y with
        | none => exact False.elim (SimpleGraph.wheelGraph_adj_none_none n hadj)
        | some j => dsimp only [spokeVal]; split_ifs <;> simp
      | some i => cases y with
        | none => dsimp only [spokeVal]; split_ifs <;> simp
        | some j =>
          dsimp only
          rw [ωC.get_eq]
          exact isOneSEdgeLabeling_iff.mp hωC ⟨s(i, j), _⟩
  have hdeg_some : ∀ i : Fin n, ωW.weightedDegree (some i) = spokeVal i + ωC.weightedDegree i :=
    fun i ↦ by
      rw [ωW.weightedDegree_eq_sum_univ, Fintype.sum_option]
      have h0 : (if h : (SimpleGraph.wheelGraph n).Adj (some i) none then
          ωW.get (some i) none h else 0) = spokeVal i := by
        split_ifs with hadj
        · rw [SimpleGraph.EdgeLabeling.get_mk]
        · exact absurd (SimpleGraph.wheelGraph_adj_some_none n i) hadj
      have h1 : (∑ j : Fin n, if h : (SimpleGraph.wheelGraph n).Adj (some i) (some j) then
          ωW.get (some i) (some j) h else 0) = ωC.weightedDegree i := by
        rw [ωC.weightedDegree_eq_sum_univ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : (SimpleGraph.cycleGraph n).Adj i j
        · have hL : (if h' : (SimpleGraph.wheelGraph n).Adj (some i) (some j) then
              ωW.get (some i) (some j) h' else 0) = ωC.get i j h := by
            split_ifs with h'
            · exact SimpleGraph.EdgeLabeling.get_mk _ _ _ _ h'
            · exact absurd ((SimpleGraph.wheelGraph_adj_some_some n i j).mpr h) h'
          have hR : (if h' : (SimpleGraph.cycleGraph n).Adj i j then
              ωC.get i j h' else 0) = ωC.get i j h := by
            split_ifs
            rfl
          rw [hL, hR]
        · have hw : ¬ (SimpleGraph.wheelGraph n).Adj (some i) (some j) :=
            mt (SimpleGraph.wheelGraph_adj_some_some n i j).mp h
          have hL : (if h' : (SimpleGraph.wheelGraph n).Adj (some i) (some j) then
              ωW.get (some i) (some j) h' else 0) = 0 := by
            split_ifs
            rfl
          have hR : (if h' : (SimpleGraph.cycleGraph n).Adj i j then
              ωC.get i j h' else 0) = 0 := by
            split_ifs
            rfl
          rw [hL, hR]
      rw [h0, h1]
  have hdeg_none : ωW.weightedDegree none = ∑ i : Fin n, spokeVal i := by
    rw [ωW.weightedDegree_eq_sum_univ, Fintype.sum_option]
    have h0 : (if h : (SimpleGraph.wheelGraph n).Adj none none then
        ωW.get none none h else 0) = 0 := by
      split_ifs with hadj
      · exact False.elim (SimpleGraph.wheelGraph_adj_none_none n hadj)
      · rfl
    have h1 : (∑ j : Fin n, if h : (SimpleGraph.wheelGraph n).Adj none (some j) then
        ωW.get none (some j) h else 0) = ∑ j : Fin n, spokeVal j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hadj
      · rw [SimpleGraph.EdgeLabeling.get_mk]
      · exact absurd (SimpleGraph.wheelGraph_adj_none_some n j) hadj
    rw [h0, h1, zero_add]
  have hcenter_gt : 4 * s < ωW.weightedDegree none + 1 := by
    rw [hdeg_none]
    have hsub_sum : ∑ i ∈ U_mid_s ∪ U₂s, spokeVal i ≤ ∑ i : Fin n, spokeVal i :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    have hval_s : ∀ i ∈ U_mid_s ∪ U₂s, spokeVal i = s := by
      intro i hi
      have hnot : i ∉ U₂ ∪ U_mid_1 := by
        simp only [Finset.mem_union] at hi ⊢
        rcases hi with hi | hi
        · rintro (h2 | h1)
          · exact Finset.disjoint_left.mp hd_2_ms h2 hi
          · exact Finset.disjoint_left.mp hd_mid h1 hi
        · rintro (h2 | h1)
          · exact Finset.disjoint_left.mp hd13 h2 hi
          · exact Finset.disjoint_left.mp hd_m1_2s h1 hi
      dsimp only [spokeVal]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hsum_eq : ∑ i ∈ U_mid_s ∪ U₂s, spokeVal i = (2 * s - 1) * s := by
      rw [Finset.sum_congr rfl hval_s, Finset.sum_const, smul_eq_mul,
        Finset.card_union_of_disjoint hd_ms_2s, hc_mids, hc2s]
      congr 1; omega
    have hge_5s : 5 * s ≤ (2 * s - 1) * s := Nat.mul_le_mul_right s (by omega)
    omega
  let B : Fin 4 → Finset (Option (Fin n))
    | 0 => U₂.image some
    | 1 => U_mid_1.image some
    | 2 => U_mid_s.image some
    | 3 => U₂s.image some
  let c : Fin 4 → ℕ
    | 0 => 3
    | 1 => s + 2
    | 2 => 2 * s + 1
    | 3 => 3 * s
  let a : Fin 4 → ℕ := fun _ ↦ 1
  have hcard0 : #(B 0) = u := by
    simpa [B, hc2] using Finset.card_image_of_injective U₂ (Option.some_injective _)
  have hcard1 : #(B 1) = s - 1 := by
    simpa [B, hc_mid1] using Finset.card_image_of_injective U_mid_1 (Option.some_injective _)
  have hcard2 : #(B 2) = s - 1 := by
    simpa [B, hc_mids] using Finset.card_image_of_injective U_mid_s (Option.some_injective _)
  have hcard3 : #(B 3) = s := by
    simpa [B, hc2s] using Finset.card_image_of_injective U₂s (Option.some_injective _)
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    have himg : ∀ {S T : Finset (Fin n)}, Disjoint S T →
        Disjoint (S.image some) (T.image some) := by
      intro S T hST
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hST hp ((Option.some_injective _ hqp) ▸ hq)
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact himg hd_2_m1
    · exact himg hd_2_ms
    · exact himg hd13
    · exact himg hd_2_m1.symm
    · exact himg hd_mid
    · exact himg hd_m1_2s
    · exact himg hd_2_ms.symm
    · exact himg hd_mid.symm
    · exact himg hd_ms_2s
    · exact himg hd13.symm
    · exact himg hd_m1_2s.symm
    · exact himg hd_ms_2s.symm
  have hsum_deg : ∀ i : Fin 4, ∀ v ∈ B i, ωW.weightedDegree v = c i := by
    intro i v hv
    fin_cases i
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      have hsp : spokeVal k = 1 := by
        dsimp only [spokeVal]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_union_left _ hk) h
      rw [hdeg_some k, hsp, hw2 k hk]
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      have hsp : spokeVal k = 1 := by
        dsimp only [spokeVal]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_union_right _ hk) h
      rw [hdeg_some k, hsp, hwmid k (hsub hk)]
      dsimp [c]; omega
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      have hnot : k ∉ U₂ ∪ U_mid_1 := by
        rw [Finset.mem_union]
        rintro (h2 | h1)
        · exact Finset.disjoint_left.mp hd_2_ms h2 hk
        · exact Finset.disjoint_left.mp hd_mid h1 hk
      have hsp : spokeVal k = s := by
        dsimp only [spokeVal]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [hdeg_some k, hsp, hwmid k (Finset.sdiff_subset hk)]
      dsimp [c]; omega
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      have hnot : k ∉ U₂ ∪ U_mid_1 := by
        rw [Finset.mem_union]
        rintro (h2 | h1)
        · exact Finset.disjoint_left.mp hd13 h2 hk
        · exact Finset.disjoint_left.mp hd_m1_2s h1 hk
      have hsp : spokeVal k = s := by
        dsimp only [spokeVal]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [hdeg_some k, hsp, hw2s k hk]
      dsimp [c]; omega
  have hIcc : ∀ i j : Fin 4, i ≠ j → (B i).Nonempty → (B j).Nonempty →
      Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
        (Set.Icc (c j + a j) (c j + a j + #(B j) - 1)) := by
    refine disjoint_bucket_Icc_of_lt_chain B c a fun i j hij _ _ ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [B, c, a, hcard0, hcard1, hcard2, u] <;> omega
  obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover_erase_center (by omega) ωW hωW B c a
    none 1 ⟨le_rfl, by omega⟩
    (fun i hmem ↦ by
      fin_cases i <;> simp [B] at hmem)
    (fun v hv ↦ by
      cases v with
      | none => exact absurd rfl hv
      | some k =>
        rcases hcovC k with hk | hk | hk
        · exact ⟨0, Finset.mem_image_of_mem _ hk⟩
        · rw [← hu_mid, Finset.mem_union] at hk
          rcases hk with hk1 | hk2
          · exact ⟨1, Finset.mem_image_of_mem _ hk1⟩
          · exact ⟨2, Finset.mem_image_of_mem _ hk2⟩
        · exact ⟨3, Finset.mem_image_of_mem _ hk⟩)
    hdisj hsum_deg
    (fun i hi ↦ by
      have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
      fin_cases i <;> simp [B, a, hcard0, hcard1, hcard2, hcard3, u] at hpos ⊢; omega)
    hIcc
    (fun i hi ↦ by
      have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
      have hle4s : c i + a i + #(B i) - 1 ≤ 4 * s := by
        fin_cases i <;> simp [B, c, a, hcard0, hcard1, hcard2, hcard3, u] at hpos ⊢ <;> omega
      exact lt_of_le_of_lt hle4s hcenter_gt)
  exact ⟨lam, hlam⟩

/-- Total vertex irregularity strength of a wheel graph $W_n$ for `3 ≤ n`:
`totalVertexIrregularityStrength (SimpleGraph.wheelGraph n) = ⌈((n + 3 : ℚ) / 4)⌉₊`. -/
theorem totalVertexIrregularityStrength_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.wheelGraph n) = ⌈((n + 3 : ℚ) / 4)⌉₊ := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [totalVertexIrregularityStrength_wheelGraph_three]
    have hcast : ((6 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((3 : ℕ) + 3 : ℚ) / 4 := by norm_num
    rw [← hcast, ceil_div_nat_eq 6 4 (by omega)]
  · rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hgt4
    · rw [totalVertexIrregularityStrength_wheelGraph_four]
      have hcast : ((7 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((4 : ℕ) + 3 : ℚ) / 4 := by norm_num
      rw [← hcast, ceil_div_nat_eq 7 4 (by omega)]
    · rcases eq_or_lt_of_le (show 5 ≤ n by omega) with rfl | hgt5
      · rw [totalVertexIrregularityStrength_wheelGraph_five]
        have hcast : ((8 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((5 : ℕ) + 3 : ℚ) / 4 := by norm_num
        rw [← hcast, ceil_div_nat_eq 8 4 (by omega)]
      · rcases eq_or_lt_of_le (show 6 ≤ n by omega) with rfl | hge7
        · rw [totalVertexIrregularityStrength_wheelGraph_six]
          have hcast : ((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((6 : ℕ) + 3 : ℚ) / 4 := by norm_num
          rw [← hcast, ceil_div_nat_eq 9 4 (by omega)]
        · have hceil : ⌈((n + 3 : ℚ) / 4)⌉₊ = (n + 6) / 4 := by
            have hcast : ((n + 3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((n + 3 : ℚ) / 4) := by
              push_cast; rfl
            rw [← hcast, ceil_div_nat_eq (n + 3) 4 (by omega)]
            omega
          rw [hceil]
          have hlow : (n + 6) / 4 ≤ totalVertexIrregularityStrength (SimpleGraph.wheelGraph n) :=
            hceil ▸ le_totalVertexIrregularityStrength_wheelGraph hn
          exact totalVertexIrregularityStrength_eq_of_le_of_labelable hlow
            (wheelGraph_labelable_of_seven_le hge7)

/-- Natural-number division form of
`totalVertexIrregularityStrength (SimpleGraph.wheelGraph n)` for `3 ≤ n`: `(n + 6) / 4`. -/
theorem totalVertexIrregularityStrength_wheelGraph_nat {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.wheelGraph n) = (n + 6) / 4 := by
  rw [totalVertexIrregularityStrength_wheelGraph hn]
  have hcast : ((n + 3 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = ((n + 3 : ℚ) / 4) := by push_cast; rfl
  rw [← hcast, ceil_div_nat_eq (n + 3) 4 (by omega)]
  omega

end Papers.arxiv_2506_17922
