module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sopan Bansode, Sharad Barde, Ganesh Mundhe,
   "On Euler-Sombor Energy of Graphs", arXiv:2502.08304v1, https://arxiv.org/abs/2502.08304v1.
   Original paper copyright (c) 2025 Sopan Bansode, Sharad Barde, Ganesh Mundhe, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2502_08304.Defs
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Papers.arxiv_2502_08304.DistinctEigenvalues
import Papers.arxiv_2502_08304.RegularCompleteSpectra
import Papers.arxiv_2502_08304.SpectralCharacterizations
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Euler-Sombor Quadratic Identities, Diameter Bound, and Spectral Radius Bounds

This module formalizes the quadratic and pairwise eigenvalue-sum identities (Theorems 3.6–3.7),
walk-count and diameter bounds (Lemma 3.13 with `pathGraph 3` simple-path counterexample, Theorem
3.14), and lower and upper bounds on the largest Euler-Sombor eigenvalue $\nu_1(G)$ (Theorems
3.15–3.16) from Section 3 of Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor
Energy of Graphs* (`arXiv:2502.08304v1`).

## Main declarations

* **Quadratic and pairwise eigenvalue identities (Theorems 3.6–3.7)**:
  `Papers.arxiv_2502_08304.sum_esEigenvalues_sq_le`,
  `Papers.arxiv_2502_08304.sum_esEigenvalues_sq_le_deg_mul_of_regular`,
  `Papers.arxiv_2502_08304.sum_esEigenvalues_sq_le_of_regular`,
  `Papers.arxiv_2502_08304.sum_esEigenvalues_sq_eq`,
  `Papers.arxiv_2502_08304.sum_pair_esEigenvalues_eq_neg`.
* **Walk counts and diameter bound (Lemma 3.13, Theorem 3.14)**:
  `Papers.arxiv_2502_08304.adjMatrix_pow_apply_eq_card_walk`,
  `Papers.arxiv_2502_08304.counterexample_lemma_18_simple_paths`,
  `Papers.arxiv_2502_08304.esMatrix_pow_pos_iff_nonempty_walk`,
  `Papers.arxiv_2502_08304.diam_le_card_distinctEsEigenvalues_sub_one`.
* **Bounds on $\nu_1(G)$ (Theorems 3.15–3.16)**:
  `Papers.arxiv_2502_08304.sqrt_two_mul_fi_add_sz_div_card_lt_esEigenvalues_zero`,
  `Papers.arxiv_2502_08304.esEigenvalues_zero_le_upper_bound`,
  `Papers.arxiv_2502_08304.esEigenvalues_zero_eq_upper_bound_of_eq_top`,
  `Papers.arxiv_2502_08304.esEigenvalues_zero_eq_upper_bound_iff_eq_top`.

## Source correspondence

* `main.tex`, Section 3 (lines 160–218, Theorems 3.6–3.7, and
  lines 279–357, Lemma 3.13 and Theorems 3.14–3.16).
* In the proof of Theorem 3.6 (`main.tex` line 184), the final symbol `= r(FI+SZ)` mixes an
  equality sign into an upper-bound chain: for every connected $r$-regular graph of order
  $n \ge 3$ we prove $2 \le r$, so $\sum \nu_i^2 = 2(FI+SZ) \le r(FI+SZ)$ holds as an inequality
  (formalized in `sum_esEigenvalues_sq_le_deg_mul_of_regular`), matching the exact value $2(FI+SZ)$
  of Theorem 3.7.

## Formalization Notes

* Lemma 3.13 (`main.tex` lines 280–282) states that `(A(G) ^ k) u v` counts "paths" of length `k`;
  `counterexample_lemma_18_simple_paths` shows on `pathGraph 3` that it counts walks
  (`SimpleGraph.Walk`) rather than vertex-simple paths (`README.md#formalization-notes` §3).
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private algebraic and spectral helpers -/

private lemma prod_list_sub_smul_one {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    ∀ {m : ℕ} (c : Fin m → ℝ),
      (List.ofFn fun i : Fin m ↦ A - c i • (1 : Matrix V V ℝ)).prod =
        Polynomial.aeval A (∏ i : Fin m, (Polynomial.X - Polynomial.C (c i)))
  | 0, _ => by simp
  | m + 1, c => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, prod_list_sub_smul_one A]

private lemma sum_sub_sq_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    2 * ((s.card : ℝ) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, g i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 := by
  have hexp : ∀ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
      (s.card : ℝ) * g i ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, g j ^ 2 := fun i _ ↦ by
    rw [Finset.sum_congr rfl (fun j _ ↦ show (g i - g j) ^ 2 = (g i ^ 2 - 2 * g i * g j) +
      g j ^ 2 by ring), Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul,
    show (∑ x ∈ s, 2 * g x * ∑ j ∈ s, g j) = 2 * (∑ i ∈ s, g i) * ∑ j ∈ s, g j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sub_sq_eq s g]

private lemma sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 = (s.card : ℝ) * (∑ i ∈ s, g i ^ 2) ↔
      ∀ i ∈ s, ∀ j ∈ s, g i = g j := by
  have hid := sum_sub_sq_eq s g
  refine ⟨fun heq i hi j hj ↦ ?_, fun hconst ↦ ?_⟩
  · have hz : ∑ a ∈ s, ∑ b ∈ s, (g a - g b) ^ 2 = 0 := by linarith
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (g a - g b)).mp hz i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (g i - g b)).mp ha j hj))
  · have hz : ∑ a ∈ s, ∑ b ∈ s, (g a - g b) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by simp [hconst a ha b hb]
    linarith

private lemma esEigenvalues_ne_zero_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h0 : 0 < Fintype.card V}
    (hmult : (esMatrix G).charpoly.rootMultiplicity (esEigenvalues G ⟨0, h0⟩) = 1)
    {i : Fin (Fintype.card V)} (hi : i ≠ ⟨0, h0⟩) :
    esEigenvalues G i ≠ esEigenvalues G ⟨0, h0⟩ := by
  intro heq
  have h1 : (⟨0, h0⟩ : Fin (Fintype.card V)) ::ₘ Finset.univ.val.erase ⟨0, h0⟩ = Finset.univ.val :=
    Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ _))
  have h2 : i ::ₘ (Finset.univ.val.erase ⟨0, h0⟩).erase i = Finset.univ.val.erase ⟨0, h0⟩ :=
    Multiset.cons_erase
      ((Multiset.mem_erase_of_ne hi).mpr (Finset.mem_val.mpr (Finset.mem_univ i)))
  have hcount : 2 ≤ (esMatrix G).charpoly.roots.count (esEigenvalues G ⟨0, h0⟩) := by
    rw [roots_charpoly_esMatrix, ← h1, ← h2, Multiset.map_cons, Multiset.map_cons, heq,
      Multiset.count_cons_self, Multiset.count_cons_self]
    omega
  rw [Polynomial.count_roots] at hcount; omega

private lemma two_le_deg_of_connected_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree r) (hn : 3 ≤ Fintype.card V) : 2 ≤ r := by
  classical
  by_contra hr
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let u : V := Classical.arbitrary V
  have hcard : (G.neighborFinset u).card = r := by
    rw [card_neighborFinset_eq_degree]; exact hreg u
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · obtain ⟨v, hvu⟩ := exists_ne u
    obtain ⟨w⟩ := hG u v
    cases w with
    | nil => exact hvu rfl
    | @cons _ x _ hadj _ =>
      have hx : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hadj
      rw [Finset.card_eq_zero.mp hcard] at hx; simp at hx
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hrem : (Finset.univ \ ({u, w} : Finset V)).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
      have hcs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) {u, w}
      simp only [Finset.univ_inter, Finset.card_univ] at hcs; omega
    obtain ⟨z, hz⟩ := hrem
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hz
    obtain ⟨hzu, hzw⟩ := hz
    obtain ⟨w0⟩ := hG u z
    rcases w0.toPath with ⟨p, hp⟩
    cases p with
    | nil => exact hzu rfl
    | @cons _ v₁ _ hadj₁ q₁ =>
      have hv₁ : v₁ = w := by
        have hmem := (G.mem_neighborFinset u v₁).mpr hadj₁; rw [hw, Finset.mem_singleton] at hmem
        exact hmem
      cases q₁ with
      | nil => exact hzw hv₁
      | @cons _ v₂ _ hadj₂ q₂ =>
        have hcard_v₁ : (G.neighborFinset v₁).card = 1 := by
          rw [card_neighborFinset_eq_degree]; exact hreg v₁
        have hu_mem : u ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ u).mpr hadj₁.symm
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_v₁
        rw [ha, Finset.mem_singleton] at hu_mem; rw [← hu_mem] at ha
        have hv₂_mem := (G.mem_neighborFinset v₁ v₂).mpr hadj₂
        rw [ha, Finset.mem_singleton] at hv₂_mem
        have hnd : (Walk.cons hadj₁ (Walk.cons hadj₂ q₂)).support.Nodup := hp.support_nodup
        rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_cons_of_mem v₁ (hv₂_mem ▸ Walk.start_mem_support q₂))

/-! ### Quadratic and pairwise eigenvalue-sum identities (Theorems 3.6–3.7) -/

/-- For any finite simple graph $G$ of order $n \ge 3$,
$\sum_{i=1}^n \nu_i(G)^2 \le (n - 1)(FI(G) + SZ(G))$. -/
theorem sum_esEigenvalues_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    ∑ i : Fin (Fintype.card V), esEigenvalues G i ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) := by
  rw [sum_esEigenvalues_sq G]
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  exact mul_le_mul_of_nonneg_right h2 (forgottenIndex_add_secondZagrebIndex_nonneg G)

/-- For any connected $r$-regular graph $G$ of order $n \ge 3$, we have $2 \le r$ and hence
$\sum_{i=1}^n \nu_i(G)^2 \le r(FI(G) + SZ(G))$. -/
theorem sum_esEigenvalues_sq_le_deg_mul_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree r) (hn : 3 ≤ Fintype.card V) :
    ∑ i : Fin (Fintype.card V), esEigenvalues G i ^ 2 ≤
      (r : ℝ) * (G.forgottenIndex + G.secondZagrebIndex) := by
  have hr : (2 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast two_le_deg_of_connected_of_isRegularOfDegree hG hreg hn
  rw [sum_esEigenvalues_sq G]
  exact mul_le_mul_of_nonneg_right hr (forgottenIndex_add_secondZagrebIndex_nonneg G)

/-- For any connected $r$-regular graph $G$ of order $n \ge 3$,
$\sum_{i=1}^n \nu_i(G)^2 \le (n - 1)(FI(G) + SZ(G))$. -/
theorem sum_esEigenvalues_sq_le_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.Connected) (hreg : G.IsRegularOfDegree r) (hn : 3 ≤ Fintype.card V) :
    ∑ i : Fin (Fintype.card V), esEigenvalues G i ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u : V := Classical.arbitrary V
  have hr_lt : r < Fintype.card V := by rw [← hreg u]; exact G.degree_lt_card_verts u
  have hr_le : (r : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (r : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hr_lt
    linarith
  exact (sum_esEigenvalues_sq_le_deg_mul_of_regular hG hreg hn).trans
    (mul_le_mul_of_nonneg_right hr_le (forgottenIndex_add_secondZagrebIndex_nonneg G))

/-- The sum of squares of the Euler-Sombor eigenvalues of any finite simple graph $G$ equals
$2(FI(G) + SZ(G))$. -/
theorem sum_esEigenvalues_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), esEigenvalues G i ^ 2 =
      2 * (G.forgottenIndex + G.secondZagrebIndex) :=
  sum_esEigenvalues_sq G

/-- The sum of all strictly ordered pairwise products of Euler-Sombor eigenvalues equals
$-(FI(G) + SZ(G))$. -/
theorem sum_pair_esEigenvalues_eq_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ p ∈ Finset.univ.filter
        (fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦ p.1 < p.2),
        esEigenvalues G p.1 * esEigenvalues G p.2 =
      -(G.forgottenIndex + G.secondZagrebIndex) := by
  let n := Fintype.card V
  let ν := esEigenvalues G
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have hsplit : (∑ i : Fin n, ν i) ^ 2 =
      (∑ p ∈ S_eq, ν p.1 * ν p.2) + (∑ p ∈ S_lt, ν p.1 * ν p.2) +
        (∑ p ∈ S_gt, ν p.1 * ν p.2) := by
    rw [sq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    have hunion : (Finset.univ : Finset (Fin n × Fin n)) = S_eq ∪ (S_lt ∪ S_gt) := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S_eq, S_lt,
        S_gt, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h <;>
        [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)]
    have hdisj1 : Disjoint S_eq (S_lt ∪ S_gt) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        S_eq, S_lt, S_gt] at h1 h2
      rcases h2 with h | h <;> [exact (ne_of_lt h) h1; exact (ne_of_lt h) h1.symm]
    have hdisj2 : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt, S_gt] at h1 h2
      exact lt_asymm h1 h2
    rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, add_assoc]
  have heq : ∑ p ∈ S_eq, ν p.1 * ν p.2 = ∑ i : Fin n, ν i ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp [S_eq], rfl⟩) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq] at hp; rw [hp, sq]
  have hgt : ∑ p ∈ S_gt, ν p.1 * ν p.2 = ∑ p ∈ S_lt, ν p.1 * ν p.2 :=
    Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa [S_gt, S_lt] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [S_gt, S_lt] using hp, Prod.swap_swap p⟩)
      (fun _ _ ↦ mul_comm _ _)
  rw [heq, hgt] at hsplit
  have hzero : (∑ i : Fin n, ν i) ^ 2 = 0 := by rw [sum_esEigenvalues_eq_zero G]; ring
  rw [hzero, sum_esEigenvalues_sq G] at hsplit
  linarith

/-! ### Walks, Diameter, and Largest Eigenvalue Bounds (Lemma 3.13, Theorems 3.14–3.16) -/

/-- The `(u, v)` entry of `(G.adjMatrix ℝ) ^ k` equals the number of walks of length `k` from
`u` to `v`. -/
theorem adjMatrix_pow_apply_eq_card_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    (G.adjMatrix ℝ ^ k) u v = Fintype.card {w : G.Walk u v | w.length = k} :=
  G.adjMatrix_pow_apply_eq_card_walk k u v

/-- Counterexample on `pathGraph 3` showing that `(A(G) ^ k) u v` counts all walks of length `k`
rather than vertex-simple paths: `((pathGraph 3).adjMatrix ℝ ^ 3) 0 1 = 2`, whereas there are `0`
simple paths of length `3` from `0` to `1`. -/
theorem counterexample_lemma_18_simple_paths :
    (((pathGraph 3).adjMatrix ℝ ^ 3) 0 1 = 2) ∧
      Fintype.card {w : (pathGraph 3).Walk 0 1 // w.IsPath ∧ w.length = 3} = 0 := by
  refine ⟨?_, Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw_path, hw_len⟩ ↦ ?_⟩⟩
  · rw [pow_succ', pow_succ', pow_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj]
    norm_num
  · have hsupp := hw_path.support_nodup.length_le_card
    have hlen := w.length_support
    simp only [Fintype.card_fin] at hsupp
    omega

private lemma esMatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∀ (k : ℕ) (u v : V), 0 ≤ (esMatrix G ^ k) u v
  | 0, u, v => by by_cases h : u = v <;> simp [pow_zero, h]
  | k + 1, u, v => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (esMatrix_nonneg G u t)
      (esMatrix_pow_nonneg G k t v)

/-- The `(u, v)` entry of `(esMatrix G) ^ k` is strictly positive if and only if there exists a
walk of length `k` from `u` to `v`. -/
theorem esMatrix_pow_pos_iff_nonempty_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    0 < (esMatrix G ^ k) u v ↔ Nonempty {w : G.Walk u v // w.length = k} := by
  induction k generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst h; simp [pow_zero]
    · simp only [pow_zero, Matrix.one_apply_ne h, lt_self_iff_false, false_iff]
      exact fun ⟨_, hw⟩ ↦ h (Walk.eq_of_length_eq_zero hw)
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine ⟨fun hpos ↦ ?_, ?_⟩
    · have hex : ∃ t : V, 0 < esMatrix G u t * (esMatrix G ^ k) t v := by
        by_contra! hle
        linarith [Finset.sum_nonpos (s := Finset.univ) fun t _ ↦ hle t]
      obtain ⟨t, ht⟩ := hex
      have hadj := esMatrix_pos_iff_adj.mp (pos_of_mul_pos_left ht (esMatrix_pow_nonneg G k t v))
      obtain ⟨w, hw⟩ := (ih t v).mp (pos_of_mul_pos_right ht (esMatrix_nonneg G u t))
      exact ⟨Walk.cons hadj w, by simp [hw]⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | @cons _ t _ hadj w' =>
        exact Finset.sum_pos'
          (fun s _ ↦ mul_nonneg (esMatrix_nonneg G u s) (esMatrix_pow_nonneg G k s v))
          ⟨t, Finset.mem_univ t, mul_pos (esMatrix_pos_iff_adj.mpr hadj)
            ((ih t v).mpr ⟨w', by simpa using hw⟩)⟩

/-- The diameter of a connected finite graph is at most one less than the number of distinct
Euler-Sombor eigenvalues. -/
theorem diam_le_card_distinctEsEigenvalues_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.diam ≤ (distinctEsEigenvalues G).card - 1 := by
  by_cases hsub : Subsingleton V
  · rw [SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)]; exact Nat.zero_le _
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have : Nonempty V := hG.nonempty
    obtain ⟨_, x, hx_pos, hx_unit, hGx, _, _⟩ := perronFrobenius_esMatrix hG
    obtain ⟨_, _, ν, hanti, h0, _, hprod⟩ := lemma_3_9_forward hG hx_pos hx_unit hGx
    let m : ℕ := (distinctEsEigenvalues G).card
    let ν₁ : ℝ := esEigenvalues G ⟨0, Fintype.card_pos⟩
    let p : Polynomial ℝ :=
      ∏ i : Fin (m - 1), (Polynomial.X - Polynomial.C (ν ⟨i.1 + 1, by omega⟩))
    have hdeg : p.natDegree ≤ m - 1 := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp
    have haeval : Polynomial.aeval (esMatrix G) p =
        (∏ i : Fin (m - 1), (ν₁ - ν ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
      rw [← prod_list_sub_smul_one (esMatrix G) (fun i : Fin (m - 1) ↦ ν ⟨i.1 + 1, by omega⟩)]
      exact hprod
    have hc_pos : 0 < ∏ i : Fin (m - 1), (ν₁ - ν ⟨i.1 + 1, by omega⟩) :=
      Finset.prod_pos fun i _ ↦ sub_pos.mpr
        (by dsimp only [ν₁]; rw [← h0]; exact hanti (Fin.mk_lt_mk.mpr (by omega)))
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [← huv]
    have hentry_pos : 0 < (Polynomial.aeval (esMatrix G) p) u v := by
      rw [haeval, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec, Matrix.of_apply]
      exact mul_pos hc_pos (mul_pos (hx_pos u) (hx_pos v))
    rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply] at hentry_pos
    simp only [Matrix.smul_apply, smul_eq_mul] at hentry_pos
    have hex_k : ∃ k ∈ Finset.range (p.natDegree + 1), (esMatrix G ^ k) u v ≠ 0 := by
      by_contra! hzero
      have hsum0 : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (esMatrix G ^ k) u v = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [hzero k hk]
      linarith
    obtain ⟨k, hk_mem, hk_ne⟩ := hex_k
    have hk_le : k ≤ m - 1 := by rw [Finset.mem_range] at hk_mem; omega
    obtain ⟨w, hw⟩ := (esMatrix_pow_pos_iff_nonempty_walk k u v).mp
      (lt_of_le_of_ne (esMatrix_pow_nonneg G k u v) hk_ne.symm)
    exact (G.dist_le w).trans (by omega)

/-- Strict lower bound on the largest Euler-Sombor eigenvalue of a connected graph of order at
least `3`. -/
theorem sqrt_two_mul_fi_add_sz_div_card_lt_esEigenvalues_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    Real.sqrt (2 * (G.forgottenIndex + G.secondZagrebIndex) / (Fintype.card V : ℝ)) <
      esEigenvalues G ⟨0, by omega⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := hG.nonempty
  obtain ⟨hν₁_pos, _, _, _, _, hmult, _⟩ := perronFrobenius_esMatrix hG
  let n : ℕ := Fintype.card V
  let z : Fin n := ⟨0, by omega⟩
  let ν₁ : ℝ := esEigenvalues G z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.sqrt_lt' hν₁_pos, div_lt_iff₀ hn_pos, ← sum_esEigenvalues_sq G]
  have hle : ∀ i : Fin n, esEigenvalues G i ^ 2 ≤ ν₁ ^ 2 := fun i ↦
    sq_le_sq.mpr (by rw [abs_of_pos hν₁_pos]; exact abs_esEigenvalues_le_zero G i)
  have hsum_le : ∑ i : Fin n, esEigenvalues G i ^ 2 ≤ ν₁ ^ 2 * (n : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hle i).trans (by simp [Finset.card_univ, mul_comm])
  refine lt_of_le_of_ne hsum_le fun hsum_eq ↦ ?_
  have hall_sq : ∀ i : Fin n, esEigenvalues G i ^ 2 = ν₁ ^ 2 := fun i ↦ by
    have hdiff : ∑ j : Fin n, (ν₁ ^ 2 - esEigenvalues G j ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm (n : ℝ) _, hsum_eq, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp
      hdiff i (Finset.mem_univ i)]
  have hall_neg : ∀ i : Fin n, i ≠ z → esEigenvalues G i = -ν₁ := fun i hi ↦
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hall_sq i)).resolve_left (esEigenvalues_ne_zero_of_ne hmult hi)
  have hsum_zero : ν₁ + ∑ i ∈ Finset.univ.erase z, esEigenvalues G i = 0 :=
    (Finset.add_sum_erase Finset.univ (esEigenvalues G) (Finset.mem_univ z)).trans
      (sum_esEigenvalues_eq_zero G)
  have hrest : ∑ i ∈ Finset.univ.erase z, esEigenvalues G i = ((n - 1 : ℕ) : ℝ) * (-ν₁) := by
    rw [Finset.sum_congr rfl (fun i hi ↦ hall_neg i (Finset.mem_erase.mp hi).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
  nlinarith

/-- Upper bound on the largest Euler-Sombor eigenvalue of a connected graph of order at least
`3`. -/
theorem esEigenvalues_zero_le_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    esEigenvalues G ⟨0, by omega⟩ ≤
      Real.sqrt
        (2 * ((Fintype.card V : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) /
          (Fintype.card V : ℝ)) := by
  have : Nonempty V := hG.nonempty
  let n : ℕ := Fintype.card V
  let z : Fin n := ⟨0, by omega⟩
  let ν₁ : ℝ := esEigenvalues G z
  let S : Finset (Fin n) := Finset.univ.erase z
  have hS_card : S.card = n - 1 := by simp [S, Finset.card_erase_of_mem]
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_pred Fintype.card_pos
  have hsum0 : ν₁ + ∑ i ∈ S, esEigenvalues G i = 0 :=
    (Finset.add_sum_erase Finset.univ (esEigenvalues G) (Finset.mem_univ z)).trans
      (sum_esEigenvalues_eq_zero G)
  have hsum_sq : ν₁ ^ 2 + ∑ i ∈ S, esEigenvalues G i ^ 2 =
      2 * (G.forgottenIndex + G.secondZagrebIndex) :=
    (Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ esEigenvalues G i ^ 2)
      (Finset.mem_univ z)).trans (sum_esEigenvalues_sq G)
  have hν₁_abs : ν₁ ≤ ∑ i ∈ S, |esEigenvalues G i| := by
    rw [show ν₁ = -(∑ i ∈ S, esEigenvalues G i) by linarith]
    exact (neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)
  have hcs := sq_sum_le_card_mul_sum_sq S (fun i ↦ |esEigenvalues G i|)
  rw [hS_card, hnm1, Finset.sum_congr rfl (fun _ _ ↦ sq_abs _)] at hcs
  have hν₁_nn : 0 ≤ ν₁ := esEigenvalues_zero_nonneg G
  have hsq_le : ν₁ ^ 2 ≤ (∑ i ∈ S, |esEigenvalues G i|) ^ 2 := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hn_pos).mpr (by nlinarith [hcs, hsq_le, hsum_sq]))

/-- Equality holds in the Euler-Sombor spectral radius upper bound when `G = ⊤`. -/
theorem esEigenvalues_zero_eq_upper_bound_of_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hG : G = ⊤) :
    esEigenvalues G ⟨0, by omega⟩ =
      Real.sqrt
        (2 * ((Fintype.card V : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) /
          (Fintype.card V : ℝ)) := by
  let n : ℕ := Fintype.card V
  let e0 : V ≃ Fin n := Fintype.equivFin V
  let e : G ≃g (⊤ : SimpleGraph (Fin n)) :=
    { toEquiv := e0
      map_rel_iff' := fun {u v} ↦ by simp [hG, e0.apply_eq_iff_eq] }
  have hcongr : ∀ i : Fin n,
      esEigenvalues G i = esEigenvalues (⊤ : SimpleGraph (Fin n))
        (finCongr (Fintype.card_congr e.toEquiv) i) := fun i ↦ by
    simpa only [Function.comp_apply] using congrFun (esEigenvalues_congr G e) i
  have h0 : esEigenvalues G ⟨0, by omega⟩ = ((n : ℝ) - 1) ^ 2 * Real.sqrt 3 := by
    rw [hcongr ⟨0, by omega⟩]
    exact esEigenvalues_completeGraph_zero (by omega)
  have hrest : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      esEigenvalues G i = -(((n : ℝ) - 1) * Real.sqrt 3) := fun i hi ↦ by
    rw [hcongr i]
    refine esEigenvalues_completeGraph_of_pos ?_
    simp only [finCongr_apply, Fin.val_cast]
    exact Nat.pos_of_ne_zero fun hiz ↦ hi (Fin.ext hiz)
  have hsum_sq :
      2 * (G.forgottenIndex + G.secondZagrebIndex) =
        (((n : ℝ) - 1) ^ 2 * Real.sqrt 3) ^ 2 +
          ((n - 1 : ℕ) : ℝ) * (((n : ℝ) - 1) * Real.sqrt 3) ^ 2 := by
    rw [← sum_esEigenvalues_sq G, ← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ esEigenvalues G i ^ 2) (Finset.mem_univ ⟨0, by omega⟩), h0]
    congr 1
    rw [Finset.sum_congr rfl (fun i hi ↦ by
      rw [hrest i (Finset.mem_erase.mp hi).1, neg_sq]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_pred (by omega)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad_eq :
      2 * ((n : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) / (n : ℝ) =
        (((n : ℝ) - 1) ^ 2 * Real.sqrt 3) ^ 2 := by
    rw [div_eq_iff hn_pos.ne']
    have h1 : ((n : ℝ) - 1) * (2 * (G.forgottenIndex + G.secondZagrebIndex)) =
        ((n : ℝ) - 1) * ((((n : ℝ) - 1) ^ 2 * Real.sqrt 3) ^ 2 +
          ((n : ℝ) - 1) * (((n : ℝ) - 1) * Real.sqrt 3) ^ 2) := by
      rw [hsum_sq, hnm1]
    have h2 : (((n : ℝ) - 1) ^ 2 * Real.sqrt 3) ^ 2 = 3 * ((n : ℝ) - 1) ^ 4 := by
      rw [mul_pow, hsq3]; ring
    have h3 : (((n : ℝ) - 1) * Real.sqrt 3) ^ 2 = 3 * ((n : ℝ) - 1) ^ 2 := by
      rw [mul_pow, hsq3]; ring
    rw [h2, h3] at h1
    rw [h2]
    nlinarith [h1]
  rw [h0, hrad_eq, Real.sqrt_sq (by positivity)]

/-- Equality holds in the Euler-Sombor spectral radius upper bound for a connected graph of order
at least `3` if and only if the graph is complete. -/
theorem esEigenvalues_zero_eq_upper_bound_iff_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    esEigenvalues G ⟨0, by omega⟩ =
      Real.sqrt
        (2 * ((Fintype.card V : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) /
          (Fintype.card V : ℝ)) ↔ G = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun htop ↦ esEigenvalues_zero_eq_upper_bound_of_eq_top hn htop⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := hG.nonempty
  obtain ⟨hν₁_pos, _, _, _, _, _, _⟩ := perronFrobenius_esMatrix hG
  let n : ℕ := Fintype.card V
  let z : Fin n := ⟨0, by omega⟩
  let ν₁ : ℝ := esEigenvalues G z
  let S : Finset (Fin n) := Finset.univ.erase z
  have hS_card : S.card = n - 1 := by simp [S, Finset.card_erase_of_mem]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_pred Fintype.card_pos
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (3 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn]
  have hrad_nn : 0 ≤ 2 * ((n : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) / (n : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le hnm1_pos.le)
      (forgottenIndex_add_secondZagrebIndex_nonneg G)) hn_pos.le
  have hsq_eq :
      ν₁ ^ 2 = 2 * ((n : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) / (n : ℝ) := by
    calc ν₁ ^ 2 = (Real.sqrt (2 * ((n : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) /
          (n : ℝ))) ^ 2 := by rw [← heq]
      _ = 2 * ((n : ℝ) - 1) * (G.forgottenIndex + G.secondZagrebIndex) / (n : ℝ) :=
        Real.sq_sqrt hrad_nn
  have hsum_sq : ν₁ ^ 2 + ∑ i ∈ S, esEigenvalues G i ^ 2 =
      2 * (G.forgottenIndex + G.secondZagrebIndex) :=
    (Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ esEigenvalues G i ^ 2)
      (Finset.mem_univ z)).trans (sum_esEigenvalues_sq G)
  have hcs_rhs : ν₁ ^ 2 = ((n : ℝ) - 1) * ∑ i ∈ S, esEigenvalues G i ^ 2 := by
    rw [eq_div_iff hn_pos.ne'] at hsq_eq; nlinarith [hsq_eq, hsum_sq]
  have hsum0 : ν₁ + ∑ i ∈ S, esEigenvalues G i = 0 :=
    (Finset.add_sum_erase Finset.univ (esEigenvalues G) (Finset.mem_univ z)).trans
      (sum_esEigenvalues_eq_zero G)
  have hν₁_le_abs : ν₁ ≤ ∑ i ∈ S, |esEigenvalues G i| := by
    rw [show ν₁ = -(∑ i ∈ S, esEigenvalues G i) by linarith]
    exact (neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)
  have hcs := sq_sum_le_card_mul_sum_sq S (fun i ↦ |esEigenvalues G i|)
  have hsq_abs : ∑ i ∈ S, |esEigenvalues G i| ^ 2 = ∑ i ∈ S, esEigenvalues G i ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ sq_abs _
  rw [hS_card, hnm1, hsq_abs] at hcs
  have hcs_eq : (∑ i ∈ S, |esEigenvalues G i|) ^ 2 =
      (S.card : ℝ) * ∑ i ∈ S, |esEigenvalues G i| ^ 2 := by
    rw [hS_card, hnm1, hsq_abs]
    have hν₁_sq_le : ν₁ ^ 2 ≤ (∑ i ∈ S, |esEigenvalues G i|) ^ 2 := by nlinarith
    linarith [hcs, hcs_rhs, hν₁_sq_le]
  have hconst_abs := (sq_sum_eq_card_mul_sum_sq_iff S (fun i ↦ |esEigenvalues G i|)).mp hcs_eq
  have habs_sum_eq : ∑ i ∈ S, |esEigenvalues G i| = ν₁ := by
    have h1 : (∑ i ∈ S, |esEigenvalues G i|) ^ 2 = ν₁ ^ 2 := by
      rw [hcs_eq, hS_card, hnm1, hsq_abs, ← hcs_rhs]
    have hnn1 : 0 ≤ ∑ i ∈ S, |esEigenvalues G i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [h1, hnn1, hν₁_pos]
  have hnonpos : ∀ i ∈ S, esEigenvalues G i ≤ 0 := fun i hi ↦ by
    have hsum_nonneg : ∑ j ∈ S, (esEigenvalues G j + |esEigenvalues G j|) = 0 := by
      rw [Finset.sum_add_distrib]; linarith [hsum0, habs_sum_eq]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      linarith [neg_abs_le (esEigenvalues G j)]).mp hsum_nonneg i hi
    linarith [abs_nonneg (esEigenvalues G i)]
  let c : ℝ := ν₁ / ((n : ℝ) - 1)
  have hall_c : ∀ i ∈ S, esEigenvalues G i = -c := fun i hi ↦ by
    have hsum_abs_eq : ∑ j ∈ S, |esEigenvalues G j| = ((n : ℝ) - 1) * c := by
      rw [habs_sum_eq]; dsimp [c]; field_simp [hnm1_pos.ne']
    have hsum_i : ∑ j ∈ S, |esEigenvalues G j| = ((n : ℝ) - 1) * |esEigenvalues G i| := by
      rw [Finset.sum_congr rfl (fun j hj ↦ hconst_abs j hj i hi), Finset.sum_const, hS_card,
        nsmul_eq_mul, hnm1]
    have habs_i : |esEigenvalues G i| = c := by nlinarith [hsum_abs_eq, hsum_i, hnm1_pos]
    rw [abs_of_nonpos (hnonpos i hi)] at habs_i; linarith
  have hcard2 : (distinctEsEigenvalues G).card = 2 := by
    have hsub : distinctEsEigenvalues G ⊆ {ν₁, -c} := fun μ hμ ↦ by
      obtain ⟨i, hi⟩ := (mem_distinctEsEigenvalues_iff G μ).mp hμ
      by_cases hi0 : i = z
      · rw [hi0] at hi; simp [ν₁, hi]
      · simp [hall_c i (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩), ← hi]
    have hge : 2 ≤ (distinctEsEigenvalues G).card := by
      rw [← distinctMatrixEigenvalues_esMatrix G]
      exact two_le_card_distinctMatrixEigenvalues (isSymm_esMatrix G)
        (isIrreducible_esMatrix_of_connected hG)
    have hle := Finset.card_le_card hsub
    have hpair : ({ν₁, -c} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  exact (card_distinctEsEigenvalues_eq_two_iff_eq_top hG hn).mp hcard2

end Papers.arxiv_2502_08304
