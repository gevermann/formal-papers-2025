module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Asymptotics
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2506_09767.MultipartiteLemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sigma.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saturation Numbers of Complete Multipartite Graphs

Asymptotic determination under standard Lean axioms of the saturation number
$\mathrm{sat}(n, K_{s_1, \dots, s_r})$ of complete multipartite graphs, proving
$$\mathrm{sat}(n, K_{s_1, \dots, s_r}) =
  \left(s_1 + \cdots + s_{r - 1} + \frac{s_r - 3}{2}\right) n + O(1)$$
for all integers $r \ge 2$ and $1 \le s_1 \le \cdots \le s_r$, and deducing Tuza's linear
saturation property for all complete multipartite graphs.

## Main declarations

* `Papers.arxiv_2506_09767.veryLowDegreeSet`,
  `Papers.arxiv_2506_09767.veryLowDegreeSet_def`,
  `Papers.arxiv_2506_09767.mem_veryLowDegreeSet_iff`,
  `Papers.arxiv_2506_09767.mem_veryLowDegreeSet_iff_int`: the low-degree vertex set
  $D = \{v \in V(H) \mid \deg_H(v) \le s - 3\}$.
* `Papers.arxiv_2506_09767.card_le_of_mem_lowCommonNeighborFamily`,
  `Papers.arxiv_2506_09767.exists_card_le_of_mem_lowCommonNeighborFamily`: uniform $O(1)$
  cardinality bound on members of $\mathcal{A}$.
* `Papers.arxiv_2506_09767.card_veryLowDegreeSet_le`,
  `Papers.arxiv_2506_09767.exists_card_lowDegree_three_le`,
  `Papers.arxiv_2506_09767.exists_card_lowDegree_three_le_int`: uniform $O(1)$ cardinality bound
  on $\{v \in V(H) \mid \deg_H(v) \le s - 3\}$.
* `Papers.arxiv_2506_09767.hasLinearSaturationWith_completeMultipartiteGraph`,
  `Papers.arxiv_2506_09767.hasLinearSaturationWith_completeMultipartiteGraph_sum`,
  `Papers.arxiv_2506_09767.saturationNumber_completeMultipartiteGraph_isBigO`,
  `Papers.arxiv_2506_09767.hasLinearSaturation_completeMultipartiteGraph`,
  `Papers.arxiv_2506_09767.hasLinearSaturationWith_completeBipartite_two_three`: exact linear
  saturation slope for $K_{s_1, \dots, s_r}$, verification of Tuza's saturation conjecture on all
  complete multipartite graphs, and concrete witness on $K_{2, 3}$.

## Source correspondence

Formalizes Section 1 (complete multipartite results) and Section 3 of Ali Mohammadian, Milad
Poursoltani, and Behruz Tayfeh-Rezaie, *"On saturation numbers of complete multipartite graphs and
even cycles"*, `arXiv:2506.09767v1`
(`MultipartiteCycleSat_6_11.tex`):
* `\label{MO1}`: `card_le_of_mem_lowCommonNeighborFamily`,
  `exists_card_le_of_mem_lowCommonNeighborFamily`.
* `\label{CO1}`: `veryLowDegreeSet`, `card_veryLowDegreeSet_le`,
  `exists_card_lowDegree_three_le`, `exists_card_lowDegree_three_le_int`.
* `\label{mainCMG}`: `hasLinearSaturationWith_completeMultipartiteGraph`,
  `hasLinearSaturationWith_completeMultipartiteGraph_sum`,
  `saturationNumber_completeMultipartiteGraph_isBigO`,
  `hasLinearSaturationWith_completeBipartite_two_three`.
* `\label{conj}`: `hasLinearSaturation_completeMultipartiteGraph`.

## Formalization Notes

See `README.md#formalization-notes` for the small-$n$ condition $|V(F)| \le n$ in the recalled
Kászonyi–Tuza upper bound applied in the $n \ge s$ regime of `\label{mainCMG}`.
-/

public section

open Finset

namespace Papers.arxiv_2506_09767

/-! ### 1. Arithmetic and Greedy Independent-Set Helpers -/

private lemma one_add_last_le_sum {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs_pos : ∀ i : Fin r, 1 ≤ s i) :
    1 + s ⟨r - 1, by omega⟩ ≤ ∑ i : Fin r, s i := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨r - 1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [i₀, i₁] at this
    omega
  have hsub : ({i₀, i₁} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset hsub (f := s)
  rw [Finset.sum_pair hne] at hle
  have h0 := hs_pos i₀
  dsimp [i₁] at hle
  omega

private lemma part_le_last_of_monotone {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs_mono : Monotone s) (i : Fin r) :
    s i ≤ s ⟨r - 1, by omega⟩ :=
  hs_mono (Fin.le_def.mpr (by have := i.2; simp; omega))

private lemma completeMultipartiteGraph_ne_bot {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs_pos : ∀ i : Fin r, 1 ≤ s i) :
    SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i)) ≠ ⊥ := by
  intro hbot
  let u : Σ i : Fin r, Fin (s i) := ⟨⟨0, by omega⟩, ⟨0, by have := hs_pos ⟨0, by omega⟩; omega⟩⟩
  let v : Σ i : Fin r, Fin (s i) := ⟨⟨1, by omega⟩, ⟨0, by have := hs_pos ⟨1, by omega⟩; omega⟩⟩
  have hadj : (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))).Adj u v := by
    simp [u, v]
  rw [hbot] at hadj
  exact hadj

/-- Greedy independent-set extraction in bounded-degree subsets: every subset $U \subseteq V(H)$
whose vertices have degree at most $\Delta$ in $H$ contains an independent set $I \subseteq U$
satisfying $|U| \le (\Delta + 1) |I|$. -/
private lemma exists_indepSet_subset_mul_card_ge
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (Δ : ℕ) (hdeg : ∀ v ∈ U, H.degree v ≤ Δ) :
    ∃ I ⊆ U, H.IsIndepSet (I : Set V) ∧ U.card ≤ (Δ + 1) * I.card := by
  classical
  suffices h : ∀ n : ℕ, ∀ W : Finset V, W.card = n → (∀ v ∈ W, H.degree v ≤ Δ) →
      ∃ I ⊆ W, H.IsIndepSet (I : Set V) ∧ W.card ≤ (Δ + 1) * I.card from
    h U.card U rfl hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWcard hWdeg
    by_cases hW : W.Nonempty
    · obtain ⟨v, hvW⟩ := hW
      let Nv : Finset V := insert v (H.neighborFinset v)
      let W' : Finset V := W \ Nv
      have hv_not : v ∉ W' := by simp [W', Nv]
      have hW'sub : W' ⊆ W := Finset.sdiff_subset
      have hW'lt : W'.card < n := by
        rw [← hWcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hW'sub |>.mpr ⟨v, hvW, hv_not⟩)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ :=
        ih W'.card hW'lt W' rfl (fun u hu ↦ hWdeg u (hW'sub hu))
      refine ⟨insert v I', Finset.insert_subset hvW (hI'sub.trans hW'sub), ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact False.elim (hab rfl)
        · intro hadj
          have hbW' : b ∈ W' := hI'sub hb
          exact (Finset.mem_sdiff.mp hbW').2
            (Finset.mem_insert_of_mem ((H.mem_neighborFinset a b).mpr hadj))
        · intro hadj
          have haW' : a ∈ W' := hI'sub ha
          exact (Finset.mem_sdiff.mp haW').2
            (Finset.mem_insert_of_mem ((H.mem_neighborFinset b a).mpr (H.adj_symm hadj)))
        · exact hI'ind ha hb hab
      · have hvI' : v ∉ I' := fun hm ↦ hv_not (hI'sub hm)
        rw [Finset.card_insert_of_notMem hvI']
        have hWcov : W ⊆ W' ∪ Nv := fun u hu ↦ by
          by_cases huN : u ∈ Nv
          · exact Finset.mem_union_right _ huN
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huN⟩)
        have hNv_card : Nv.card ≤ Δ + 1 := by
          calc Nv.card ≤ (H.neighborFinset v).card + 1 := Finset.card_insert_le _ _
            _ = H.degree v + 1 := by rw [H.card_neighborFinset_eq_degree]
            _ ≤ Δ + 1 := Nat.add_le_add_right (hWdeg v hvW) 1
        have hWle : W.card ≤ W'.card + Nv.card :=
          (Finset.card_le_card hWcov).trans (Finset.card_union_le _ _)
        calc W.card ≤ W'.card + Nv.card := hWle
          _ ≤ (Δ + 1) * I'.card + (Δ + 1) := Nat.add_le_add hI'card hNv_card
          _ = (Δ + 1) * (I'.card + 1) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hW
      subst hW
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-! ### 2. Boundedness of Low Common-Neighborhood Sets and Low-Degree Vertices -/

/-- Explicit uniform upper bound $(2s - s_r - 3)(g^{g^2 + 1} + g^2 + 2)$ (with
$g = 4^{2s - s_r - 4}$) on the cardinality of any member $M \in \mathcal{A}$ in a finite
$K_{s_1, \dots, s_r}$-saturated graph $H$. -/
theorem card_le_of_mem_lowCommonNeighborFamily
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s)
    (hsat : SimpleGraph.IsSaturated
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) H)
    {M : Finset V} (hM : M ∈ lowCommonNeighborFamily hr s H) :
    let a := 2 * (∑ i : Fin r, s i) - s ⟨r - 1, by omega⟩ - 4
    let g := 4 ^ a
    M.card ≤ (2 * (∑ i : Fin r, s i) - s ⟨r - 1, by omega⟩ - 3) *
      (g ^ (g ^ 2 + 1) + g ^ 2 + 2) := by
  intro a g
  obtain ⟨hM_sub, hM_pair⟩ := mem_lowCommonNeighborFamily_iff.mp hM
  let s_sum := ∑ i : Fin r, s i
  let s_r := s ⟨r - 1, by omega⟩
  have hs_le : 1 + s_r ≤ s_sum := one_add_last_le_sum hr hs_pos
  by_cases ha_neg : 2 * s_sum < s_r + 4
  · have hM_empty : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx_deg := mem_lowDegreeSet_iff.mp (hM_sub hx)
      change H.degree x + s_r + 4 ≤ 2 * s_sum at hx_deg
      omega
    rw [hM_empty, Finset.card_empty]
    exact Nat.zero_le _
  · have hdeg_a : ∀ v ∈ M, H.degree v ≤ a := by
      intro v hv
      have hv_deg := mem_lowDegreeSet_iff.mp (hM_sub hv)
      change H.degree v + s_r + 4 ≤ 2 * s_sum at hv_deg
      dsimp [a, s_sum, s_r]
      omega
    obtain ⟨M', hM'sub, hM'ind, hM'card⟩ := exists_indepSet_subset_mul_card_ge M a hdeg_a
    let b : ℕ := g ^ (g ^ 2 + 1) + g ^ 2 + 2
    have hM'_lt : M'.card < b := by
      by_contra hge
      have hble : b ≤ M'.card := by omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hble
      have hBind : H.IsIndepSet (B : Set V) := hM'ind.mono (Finset.coe_subset.mpr hBsub)
      have hBdeg : ∀ v ∈ B, H.degree v ≤ a := fun v hv ↦ hdeg_a v (hM'sub (hBsub hv))
      obtain ⟨C, hCsub, hCcard, hCge, -⟩ :=
        exists_subset_card_commonNeighborFinset_ge hr hs_pos hs_mono hsat
          (a := a) (b := b) (c := 2) (g := g) (by omega) rfl (by dsimp [b]; ring)
          hBind hBcard hBdeg
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hCcard
      have huM : u ∈ M := hM'sub (hBsub (hCsub (Finset.mem_insert_self u {v})))
      have hvM : v ∈ M :=
        hM'sub (hBsub (hCsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))))
      have hpair_uv := hM_pair u huM v hvM huv
      change (commonNeighborFinset H {u, v}).card + s_r + 2 ≤ s_sum at hpair_uv
      change s_sum - s_r - 1 ≤ (commonNeighborFinset H {u, v}).card at hCge
      omega
    have ha1_eq : a + 1 = 2 * s_sum - s_r - 3 := by
      dsimp [a, s_sum, s_r]
      omega
    calc M.card ≤ (a + 1) * M'.card := hM'card
      _ ≤ (a + 1) * b := Nat.mul_le_mul_left (a + 1) (by omega)
      _ = (2 * s_sum - s_r - 3) * b := by rw [ha1_eq]

/-- Uniform $O(1)$ bound on the cardinality of members $M \in \mathcal{A}$ depending only on the
part sizes $s_1, \dots, s_r$. -/
theorem exists_card_le_of_mem_lowCommonNeighborFamily
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    ∃ C₁ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      SimpleGraph.IsSaturated
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) H →
      ∀ M ∈ lowCommonNeighborFamily hr s H, M.card ≤ C₁ := by
  let a := 2 * (∑ i : Fin r, s i) - s ⟨r - 1, by omega⟩ - 4
  let g := 4 ^ a
  refine ⟨(2 * (∑ i : Fin r, s i) - s ⟨r - 1, by omega⟩ - 3) * (g ^ (g ^ 2 + 1) + g ^ 2 + 2),
    fun H _ hsat M hM ↦ card_le_of_mem_lowCommonNeighborFamily hr hs_pos hs_mono hsat hM⟩

/-- The low-degree vertex subset $D = \{v \in V(H) \mid \deg_H(v) \le s - 3\}$, formulated
additively as $\deg_H(v) + 3 \le \sum_i s_i$ to avoid natural-number subtraction truncation when
$s < 3$. -/
def veryLowDegreeSet {V : Type*} [Fintype V] {r : ℕ} (s : Fin r → ℕ)
    (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ H.degree v + 3 ≤ ∑ i : Fin r, s i

lemma veryLowDegreeSet_def {V : Type*} [Fintype V] {r : ℕ} (s : Fin r → ℕ)
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    veryLowDegreeSet s H =
      Finset.univ.filter fun v ↦ H.degree v + 3 ≤ ∑ i : Fin r, s i := by
  rfl

@[simp, grind =]
lemma mem_veryLowDegreeSet_iff {V : Type*} [Fintype V] {r : ℕ} {s : Fin r → ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} :
    v ∈ veryLowDegreeSet s H ↔ H.degree v + 3 ≤ ∑ i : Fin r, s i := by
  simp [veryLowDegreeSet_def]

/-- Integer-cast characterization of membership in `veryLowDegreeSet`, matching
$\deg_H(v) \le s - 3$ in $\mathbb{Z}$. -/
lemma mem_veryLowDegreeSet_iff_int {V : Type*} [Fintype V] {r : ℕ} {s : Fin r → ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} :
    v ∈ veryLowDegreeSet s H ↔ (H.degree v : ℤ) ≤ (∑ i : Fin r, (s i : ℤ)) - 3 := by
  rw [mem_veryLowDegreeSet_iff]
  zify
  omega

/-- Explicit iterated upper bound $(s - 2) \phi^{[s - 2]}(1)$ (where
$\phi(k) = (k - 1) g^{(k - 1) g^k + 1} + (k - 1) g^k + 2$ and $g = 4^{s - 3}$) on the cardinality
of `veryLowDegreeSet s H` in a finite $K_{s_1, \dots, s_r}$-saturated graph $H$. -/
theorem card_veryLowDegreeSet_le
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s)
    (hsat : SimpleGraph.IsSaturated
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) H) :
    let a := (∑ i : Fin r, s i) - 3
    let g := 4 ^ a
    let φ : ℕ → ℕ := fun k ↦ (k - 1) * g ^ ((k - 1) * g ^ k + 1) + (k - 1) * g ^ k + 2
    (veryLowDegreeSet s H).card ≤ ((∑ i : Fin r, s i) - 2) * (φ^[((∑ i : Fin r, s i) - 2)] 1) := by
  classical
  intro a g φ
  let s_sum := ∑ i : Fin r, s i
  let D := veryLowDegreeSet s H
  by_cases hs3 : s_sum < 3
  · have hD_empty : D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hv_deg := mem_veryLowDegreeSet_iff.mp hv
      change H.degree v + 3 ≤ s_sum at hv_deg
      omega
    change D.card ≤ _
    rw [hD_empty, Finset.card_empty]
    exact Nat.zero_le _
  · have ha3 : a + 3 = s_sum := by
      dsimp [a, s_sum]
      omega
    have hdeg_D : ∀ v ∈ D, H.degree v ≤ a := by
      intro v hv
      have hv_deg := mem_veryLowDegreeSet_iff.mp hv
      change H.degree v + 3 ≤ s_sum at hv_deg
      omega
    obtain ⟨D', hD'sub, hD'ind, hD'card⟩ := exists_indepSet_subset_mul_card_ge D a hdeg_D
    have hφ_pos : ∀ t : ℕ, 1 ≤ φ^[t] 1 := by
      intro t
      induction t with
      | zero => simp
      | succ t _ =>
        rw [Function.iterate_succ_apply']
        dsimp [φ]
        omega
    have hD'_lt : D'.card < φ^[a + 1] 1 := by
      by_contra hge
      have hle : φ^[a + 1] 1 ≤ D'.card := by omega
      obtain ⟨D₀, hD₀sub, hD₀card⟩ := Finset.exists_subset_card_eq hle
      have hstep : ∀ t : ℕ, t ≤ a + 1 →
          ∃ E ⊆ D₀, E.card = φ^[a + 1 - t] 1 ∧ t ≤ (commonNeighborFinset H E).card := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨D₀, Finset.Subset.refl _, hD₀card, Nat.zero_le _⟩
        | succ t ih =>
          intro ht
          obtain ⟨E, hEsub, hEcard, hEge⟩ := ih (by omega)
          have hsub_eq : a + 1 - t = (a - t) + 1 := by omega
          rw [hsub_eq, Function.iterate_succ_apply'] at hEcard
          let c_step := φ^[a - t] 1
          have hc_pos : 1 ≤ c_step := hφ_pos (a - t)
          have hEind : H.IsIndepSet (E : Set V) :=
            hD'ind.mono (Finset.coe_subset.mpr (hEsub.trans hD₀sub))
          have hEdeg : ∀ v ∈ E, H.degree v ≤ a :=
            fun v hv ↦ hdeg_D v (hD'sub (hD₀sub (hEsub hv)))
          obtain ⟨E', hE'sub, hE'card, -, hE'gt⟩ :=
            exists_subset_card_commonNeighborFinset_ge hr hs_pos hs_mono hsat
              (a := a) (b := φ c_step) (c := c_step) (g := g) hc_pos rfl rfl
              hEind hEcard hEdeg
          have hlt_card := hE'gt ha3
          have hsub_eq' : a + 1 - (t + 1) = a - t := by omega
          rw [hsub_eq']
          exact ⟨E', hE'sub.trans hEsub, hE'card, by omega⟩
      obtain ⟨E_end, hE_end_sub, hE_end_card, hE_end_ge⟩ := hstep (a + 1) (le_refl _)
      simp only [Nat.sub_self, Function.iterate_zero_apply] at hE_end_card
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hE_end_card
      rw [card_commonNeighborFinset_singleton] at hE_end_ge
      have hvD : v ∈ D := hD'sub (hD₀sub (hE_end_sub (Finset.mem_singleton_self v)))
      have hv_le := hdeg_D v hvD
      omega
    have ha1_eq : a + 1 = s_sum - 2 := by omega
    change D.card ≤ (s_sum - 2) * (φ^[s_sum - 2] 1)
    calc D.card ≤ (a + 1) * D'.card := hD'card
      _ ≤ (a + 1) * (φ^[a + 1] 1) := Nat.mul_le_mul_left (a + 1) (by omega)
      _ = (s_sum - 2) * (φ^[s_sum - 2] 1) := by rw [ha1_eq]

/-- Uniform $O(1)$ bound on the cardinality of $\{v \in V(H) \mid \deg_H(v) \le s - 3\}$ depending
only on the part sizes $s_1, \dots, s_r$. -/
theorem exists_card_lowDegree_three_le
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    ∃ C₂ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      SimpleGraph.IsSaturated
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) H →
      (veryLowDegreeSet s H).card ≤ C₂ := by
  let a := (∑ i : Fin r, s i) - 3
  let g := 4 ^ a
  let φ : ℕ → ℕ := fun k ↦ (k - 1) * g ^ ((k - 1) * g ^ k + 1) + (k - 1) * g ^ k + 2
  exact ⟨((∑ i : Fin r, s i) - 2) * (φ^[((∑ i : Fin r, s i) - 2)] 1),
    fun H _ hsat ↦ card_veryLowDegreeSet_le hr hs_pos hs_mono hsat⟩

/-- Integer-cast formulation of `exists_card_lowDegree_three_le` for the vertex set
$\{v \in V(H) \mid (\deg_H(v) : \mathbb{Z}) \le s - 3\}$. -/
theorem exists_card_lowDegree_three_le_int
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    ∃ C₂ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      SimpleGraph.IsSaturated
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) H →
      (Finset.univ.filter fun v : V ↦
        (H.degree v : ℤ) ≤ (∑ i : Fin r, (s i : ℤ)) - 3).card ≤ C₂ := by
  obtain ⟨C₂, hC₂⟩ := exists_card_lowDegree_three_le hr hs_pos hs_mono
  refine ⟨C₂, fun H _ hsat ↦ ?_⟩
  have heq : (Finset.univ.filter fun v ↦
      (H.degree v : ℤ) ≤ (∑ i : Fin r, (s i : ℤ)) - 3) = veryLowDegreeSet s H := by
    ext v
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v), ← mem_veryLowDegreeSet_iff_int]
  rw [heq]
  exact hC₂ H hsat

/-! ### 3. Asymptotic Saturation Number of Complete Multipartite Graphs -/

private lemma sum_card_neighborFinset_inter_eq
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (Y N : Finset V) :
    ∑ v ∈ Y, (H.neighborFinset v ∩ N).card = ∑ w ∈ N, (H.neighborFinset w ∩ Y).card := by
  have h1 : ∀ (B : Finset V) (a : V),
      (H.neighborFinset a ∩ B).card = ∑ b ∈ B, if H.Adj a b then 1 else 0 := by
    intro B a
    calc (H.neighborFinset a ∩ B).card
        = (B.filter fun b ↦ H.Adj a b).card := by
          congr 1
          ext b
          simp [H.mem_neighborFinset, and_comm]
      _ = ∑ _x ∈ B.filter (fun b ↦ H.Adj a b), 1 := Finset.card_eq_sum_ones _
      _ = ∑ b ∈ B, if H.Adj a b then 1 else 0 := Finset.sum_filter _ _
  simp_rw [h1 N, h1 Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp [H.adj_comm]

private lemma upper_bound_saturationNumber_completeMultipartiteGraph
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) {n : ℕ} (hn : ∑ i : Fin r, s i ≤ n) :
    (SimpleGraph.saturationNumber n
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) : ℝ) ≤
      ((2 * ∑ i : Fin r, (s i : ℝ) - s ⟨r - 1, by omega⟩ - 3) / 2) * (n : ℝ) := by
  classical
  let W := Σ i : Fin r, Fin (s i)
  let F : SimpleGraph W := SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))
  let i_max : Fin r := ⟨r - 1, by omega⟩
  let S : Finset W := Finset.univ.image fun a : Fin (s i_max) ↦ (⟨i_max, a⟩ : W)
  have hW_card : Fintype.card W = ∑ i : Fin r, s i := by simp [W, Fintype.card_sigma]
  have hS_card : S.card = s i_max := by
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ eq_of_heq (Sigma.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hmem_S : ∀ w : W, w ∈ S ↔ w.1 = i_max := by
    intro w
    constructor
    · intro hw
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
      rfl
    · rcases w with ⟨k, a⟩
      intro hk
      dsimp at hk
      subst hk
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hS_indep : F.IsIndepSet (S : Set W) := by
    intro u hu v hv _ hadj
    have hu1 : u.1 = i_max := (hmem_S u).mp hu
    have hv1 : v.1 = i_max := (hmem_S v).mp hv
    have hne : u.1 ≠ v.1 := by simpa [F] using hadj
    exact hne (hu1.trans hv1.symm)
  have hS_max : F.IsMaximumIndepSet S := by
    refine ⟨hS_indep, fun T hT ↦ ?_⟩
    by_cases hTne : T.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hTne
      let P₀ : Finset W := Finset.univ.image fun a : Fin (s w₀.1) ↦ (⟨w₀.1, a⟩ : W)
      have hP₀_card : P₀.card = s w₀.1 := by
        rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ eq_of_heq (Sigma.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      have hT_sub : T ⊆ P₀ := by
        intro w hw
        have hw1 : w.1 = w₀.1 := by
          by_cases hww₀ : w = w₀
          · rw [hww₀]
          · by_contra hne1
            exact hT hw hw₀ hww₀ (by simpa [F] using hne1)
        rcases w with ⟨k, a⟩
        dsimp at hw1
        subst hw1
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      calc T.card ≤ P₀.card := Finset.card_le_card hT_sub
        _ = s w₀.1 := hP₀_card
        _ ≤ s i_max := part_le_last_of_monotone hr hs_mono w₀.1
        _ = S.card := hS_card.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne]
      simp
  let b : ℕ := Fintype.card W - S.card - 1
  let d : ℕ := s i_max
  have h_inter_eq : ∀ y : W, y ∉ S → F.neighborFinset y ∩ S = S := by
    intro y hy
    have hy1 : y.1 ≠ i_max := fun h ↦ hy ((hmem_S y).mpr h)
    ext z
    simp only [Finset.mem_inter, F.mem_neighborFinset, and_iff_right_iff_imp]
    intro hz
    have hz1 : z.1 = i_max := (hmem_S z).mp hz
    have hne : y.1 ≠ z.1 := fun heq ↦ hy1 (heq.trans hz1)
    simpa [F] using hne
  have hd_wit : ∃ x ∉ S, (F.neighborFinset x ∩ S).card = d ∧
      ∀ y ∉ S, d ≤ (F.neighborFinset y ∩ S).card := by
    let x₀ : W := ⟨⟨0, by omega⟩, ⟨0, by have := hs_pos ⟨0, by omega⟩; omega⟩⟩
    have hx₀_not : x₀ ∉ S := by
      rw [hmem_S]
      intro h
      have hval := congrArg Fin.val h
      dsimp [x₀, i_max] at hval
      omega
    refine ⟨x₀, hx₀_not, ?_, fun y hy ↦ ?_⟩
    · rw [h_inter_eq x₀ hx₀_not, hS_card]
    · rw [h_inter_eq y hy, hS_card]
  have hW_le : Fintype.card W ≤ n := hW_card ▸ hn
  have hkt := kaszonyi_tuza_saturationNumber_le hS_max hW_le b d rfl hd_wit
  have hs_le : 1 + s i_max ≤ ∑ i : Fin r, s i := one_add_last_le_sum hr hs_pos
  have hb_eq : b + s i_max + 1 = ∑ i : Fin r, s i := by
    dsimp [b]
    rw [hW_card, hS_card]
    omega
  have hb_real : (b : ℝ) = (∑ i : Fin r, (s i : ℝ)) - s i_max - 1 := by
    have hcast : (b : ℝ) + s i_max + 1 = ∑ i : Fin r, (s i : ℝ) := by
      exact_mod_cast hb_eq
    linarith
  have hd_real : (d : ℝ) = s i_max := rfl
  have hnonneg : (0 : ℝ) ≤ (b : ℝ) * (b + d) := by positivity
  calc (SimpleGraph.saturationNumber n F : ℝ)
      ≤ ((2 * (b : ℝ) + d - 1) * n - b * (b + d)) / 2 := hkt
    _ ≤ ((2 * (b : ℝ) + d - 1) * n) / 2 := by linarith
    _ = ((2 * ∑ i : Fin r, (s i : ℝ) - s i_max - 3) / 2) * (n : ℝ) := by
      rw [hb_real, hd_real]
      ring

private lemma lower_bound_card_edgeFinset_of_isSaturated
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    ∃ K₀ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      SimpleGraph.IsSaturated
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) H →
      (2 * (∑ i : Fin r, s i) - s ⟨r - 1, by omega⟩ - 3) * Fintype.card V ≤
        2 * H.edgeFinset.card + (2 * (∑ i : Fin r, s i) - s ⟨r - 1, by omega⟩ - 3) * K₀ := by
  obtain ⟨C₁, hC₁⟩ := exists_card_le_of_mem_lowCommonNeighborFamily hr hs_pos hs_mono
  obtain ⟨C₂, hC₂⟩ := exists_card_lowDegree_three_le hr hs_pos hs_mono
  let s_sum := ∑ i : Fin r, s i
  let s_r := s ⟨r - 1, by omega⟩
  let deg_max := 2 * s_sum - s_r - 4
  refine ⟨C₁ + C₁ * deg_max + C₂, fun {V} _ H _ hsat ↦ ?_⟩
  classical
  have hs_le : 1 + s_r ≤ s_sum := one_add_last_le_sum hr hs_pos
  have hs_r_pos : 1 ≤ s_r := hs_pos ⟨r - 1, by omega⟩
  have h_empty_mem : (∅ : Finset V) ∈ lowCommonNeighborFamily hr s H := by
    simp [mem_lowCommonNeighborFamily_iff]
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image (lowCommonNeighborFamily hr s H) Finset.card ⟨∅, h_empty_mem⟩
  have hM_card : M.card ≤ C₁ := hC₁ H hsat M hM_mem
  obtain ⟨hM_sub, hM_pair⟩ := mem_lowCommonNeighborFamily_iff.mp hM_mem
  let N : Finset V := M.biUnion fun u ↦ H.neighborFinset u
  have hN_card : N.card ≤ C₁ * deg_max := by
    calc N.card ≤ ∑ u ∈ M, (H.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ M, deg_max := Finset.sum_le_sum fun u hu ↦ by
        rw [H.card_neighborFinset_eq_degree]
        have hu_deg := mem_lowDegreeSet_iff.mp (hM_sub hu)
        change H.degree u + s_r + 4 ≤ 2 * s_sum at hu_deg
        dsimp [deg_max]
        omega
      _ = M.card * deg_max := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ C₁ * deg_max := Nat.mul_le_mul_right deg_max hM_card
  let R : Finset V := Finset.univ \ (M ∪ N)
  let X : Finset V := R.filter fun v ↦ 2 * s_sum ≤ H.degree v + s_r + 3
  let Y : Finset V := R.filter fun v ↦
    s_sum ≤ H.degree v + 2 ∧ H.degree v + s_r + 4 ≤ 2 * s_sum
  let Z : Finset V := R.filter fun v ↦ H.degree v + 3 ≤ s_sum
  have hZ_sub : Z ⊆ veryLowDegreeSet s H := by
    intro v hv
    rw [mem_veryLowDegreeSet_iff]
    exact (Finset.mem_filter.mp hv).2
  have hZ_card : Z.card ≤ C₂ := (Finset.card_le_card hZ_sub).trans (hC₂ H hsat)
  have hcov_univ : (Finset.univ : Finset V) ⊆ M ∪ N ∪ Z ∪ (X ∪ Y) := by
    intro v _
    by_cases hvMN : v ∈ M ∪ N
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvMN)
    · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvMN⟩
      by_cases hvX : 2 * s_sum ≤ H.degree v + s_r + 3
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hvR, hvX⟩))
      · by_cases hvY : s_sum ≤ H.degree v + 2
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hvR, hvY, by omega⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hvR, by omega⟩))
  have hcard_V : Fintype.card V ≤ (C₁ + C₁ * deg_max + C₂) + (X.card + Y.card) := by
    have h1 := Finset.card_le_card hcov_univ
    rw [Finset.card_univ] at h1
    have h2 := (Finset.card_union_le (M ∪ N ∪ Z) (X ∪ Y))
    have h3 := (Finset.card_union_le (M ∪ N) Z)
    have h4 := (Finset.card_union_le M N)
    have h5 := (Finset.card_union_le X Y)
    omega
  have hdisj_XY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr fun v hvX hvY ↦ ?_
    have h1 := (Finset.mem_filter.mp hvX).2
    have h2 := (Finset.mem_filter.mp hvY).2.2
    omega
  have hdisj_XN : Disjoint X N := by
    refine Finset.disjoint_left.mpr fun v hvX hvN ↦ ?_
    have hvR : v ∈ R := (Finset.mem_filter.mp hvX).1
    exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hvN)
  have hdisj_YN : Disjoint Y N := by
    refine Finset.disjoint_left.mpr fun v hvY hvN ↦ ?_
    have hvR : v ∈ R := (Finset.mem_filter.mp hvY).1
    exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hvN)
  have hY_common : ∀ y ∈ Y, s_sum - s_r - 1 ≤ (H.neighborFinset y ∩ N).card := by
    intro y hy
    obtain ⟨hyR, _, hy_hi⟩ := Finset.mem_filter.mp hy
    have hy_notM : y ∉ M := fun hm ↦ (Finset.mem_sdiff.mp hyR).2 (Finset.mem_union_left _ hm)
    have hy_low : y ∈ lowDegreeSet hr s H := mem_lowDegreeSet_iff.mpr hy_hi
    have hins_not : insert y M ∉ lowCommonNeighborFamily hr s H := by
      intro hins
      have hle := hM_max (insert y M) hins
      rw [Finset.card_insert_of_notMem hy_notM] at hle
      omega
    have hins_sub : insert y M ⊆ lowDegreeSet hr s H := Finset.insert_subset hy_low hM_sub
    rw [mem_lowCommonNeighborFamily_iff, not_and] at hins_not
    have hnot_pair := hins_not hins_sub
    push Not at hnot_pair
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12, hgt⟩ := hnot_pair
    have hex_u : ∃ u ∈ M, s_sum < (commonNeighborFinset H {y, u}).card + s_r + 2 := by
      rcases Finset.mem_insert.mp hu₁ with rfl | hu₁M <;>
        rcases Finset.mem_insert.mp hu₂ with rfl | hu₂M
      · exact False.elim (hne12 rfl)
      · exact ⟨u₂, hu₂M, hgt⟩
      · rw [Finset.pair_comm] at hgt
        exact ⟨u₁, hu₁M, hgt⟩
      · exfalso
        have hle := hM_pair u₁ hu₁M u₂ hu₂M hne12
        change (commonNeighborFinset H {u₁, u₂}).card + s_r + 2 ≤ s_sum at hle
        omega
    obtain ⟨u, huM, hu_gt⟩ := hex_u
    have hsub_inter : commonNeighborFinset H {y, u} ⊆ H.neighborFinset y ∩ N := by
      intro w hw
      rw [mem_commonNeighborFinset_iff] at hw
      have hwy : H.Adj y w := H.adj_symm (hw y (Finset.mem_insert_self y {u}))
      have hwu : H.Adj u w :=
        H.adj_symm (hw u (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y w).mpr hwy,
        Finset.mem_biUnion.mpr ⟨u, huM, (H.mem_neighborFinset u w).mpr hwu⟩⟩
    have hcard_inter := Finset.card_le_card hsub_inter
    omega
  have hsum_X : (2 * s_sum - s_r - 3) * X.card ≤ ∑ v ∈ X, H.degree v := by
    calc (2 * s_sum - s_r - 3) * X.card
        = ∑ _v ∈ X, (2 * s_sum - s_r - 3) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ X, H.degree v := Finset.sum_le_sum fun v hv ↦ by
        have hv_ge := (Finset.mem_filter.mp hv).2
        omega
  have hsum_Y : (s_sum - 2) * Y.card ≤ ∑ v ∈ Y, H.degree v := by
    calc (s_sum - 2) * Y.card
        = ∑ _v ∈ Y, (s_sum - 2) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ Y, H.degree v := Finset.sum_le_sum fun v hv ↦ by
        have hv_ge := (Finset.mem_filter.mp hv).2.1
        omega
  have hsum_N : (s_sum - s_r - 1) * Y.card ≤ ∑ w ∈ N, H.degree w := by
    calc (s_sum - s_r - 1) * Y.card
        = ∑ _y ∈ Y, (s_sum - s_r - 1) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ y ∈ Y, (H.neighborFinset y ∩ N).card := Finset.sum_le_sum fun y hy ↦ hY_common y hy
      _ = ∑ w ∈ N, (H.neighborFinset w ∩ Y).card := sum_card_neighborFinset_inter_eq H Y N
      _ ≤ ∑ w ∈ N, H.degree w := Finset.sum_le_sum fun w _ ↦ by
        rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
  have hdisj_XY_N : Disjoint (X ∪ Y) N :=
    Finset.disjoint_union_left.mpr ⟨hdisj_XN, hdisj_YN⟩
  have h_handshake : ∑ v ∈ X, H.degree v + ∑ v ∈ Y, H.degree v + ∑ w ∈ N, H.degree w ≤
      2 * H.edgeFinset.card := by
    rw [← H.sum_degrees_eq_twice_card_edges, ← Finset.sum_union hdisj_XY,
      ← Finset.sum_union hdisj_XY_N]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h_coeff_eq : (s_sum - 2) + (s_sum - s_r - 1) = 2 * s_sum - s_r - 3 := by omega
  have hXY_bound : (2 * s_sum - s_r - 3) * (X.card + Y.card) ≤ 2 * H.edgeFinset.card := by
    calc (2 * s_sum - s_r - 3) * (X.card + Y.card)
        = (2 * s_sum - s_r - 3) * X.card +
          ((s_sum - 2) + (s_sum - s_r - 1)) * Y.card := by rw [h_coeff_eq]; ring
      _ = (2 * s_sum - s_r - 3) * X.card + (s_sum - 2) * Y.card +
          (s_sum - s_r - 1) * Y.card := by ring
      _ ≤ ∑ v ∈ X, H.degree v + ∑ v ∈ Y, H.degree v + ∑ w ∈ N, H.degree w := by omega
      _ ≤ 2 * H.edgeFinset.card := h_handshake
  calc (2 * s_sum - s_r - 3) * Fintype.card V
      ≤ (2 * s_sum - s_r - 3) * ((C₁ + C₁ * deg_max + C₂) + (X.card + Y.card)) :=
        Nat.mul_le_mul_left _ hcard_V
    _ = (2 * s_sum - s_r - 3) * (X.card + Y.card) +
        (2 * s_sum - s_r - 3) * (C₁ + C₁ * deg_max + C₂) := by ring
    _ ≤ 2 * H.edgeFinset.card + (2 * s_sum - s_r - 3) * (C₁ + C₁ * deg_max + C₂) :=
        Nat.add_le_add_right hXY_bound _

/-- Exact linear saturation slope $\frac{2s - s_r - 3}{2}$ for the complete multipartite graph
$K_{s_1, \dots, s_r}$ ($r \ge 2$, $1 \le s_1 \le \cdots \le s_r$). -/
theorem hasLinearSaturationWith_completeMultipartiteGraph_sum
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    SimpleGraph.HasLinearSaturationWith
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i)))
      ((2 * ∑ i : Fin r, (s i : ℝ) - s ⟨r - 1, by omega⟩ - 3) / 2) := by
  let F := SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))
  let s_sum := ∑ i : Fin r, s i
  let s_r := s ⟨r - 1, by omega⟩
  let c : ℝ := (2 * ∑ i : Fin r, (s i : ℝ) - s ⟨r - 1, by omega⟩ - 3) / 2
  obtain ⟨K₀, hK₀⟩ := lower_bound_card_edgeFinset_of_isSaturated hr hs_pos hs_mono
  have hs_le : 1 + s_r ≤ s_sum := one_add_last_le_sum hr hs_pos
  have hs_r_pos : 1 ≤ s_r := hs_pos ⟨r - 1, by omega⟩
  let B_low : ℝ := ((2 * (s_sum : ℝ) - s_r - 3) * K₀) / 2
  let B_small : ℝ := ∑ m ∈ Finset.range s_sum, |(SimpleGraph.saturationNumber m F : ℝ) - c * m|
  rw [SimpleGraph.hasLinearSaturationWith_iff]
  refine ⟨max B_small B_low, fun n ↦ ?_⟩
  by_cases hn : s_sum ≤ n
  · have hup : (SimpleGraph.saturationNumber n F : ℝ) ≤ c * n :=
      upper_bound_saturationNumber_completeMultipartiteGraph hr hs_pos hs_mono hn
    obtain ⟨G, inst, hsatG, hcardG⟩ :=
      SimpleGraph.exists_isSaturated_card_edgeFinset_eq_saturationNumber n
        (completeMultipartiteGraph_ne_bot hr hs_pos)
    have hlow_nat := @hK₀ (Fin n) _ G inst hsatG
    rw [Fintype.card_fin, hcardG] at hlow_nat
    have hcoeff_cast : ((2 * s_sum - s_r - 3 : ℕ) : ℝ) = 2 * (s_sum : ℝ) - s_r - 3 := by
      have hcoeff_nat : (2 * s_sum - s_r - 3) + s_r + 3 = 2 * s_sum := by omega
      have hcast : ((2 * s_sum - s_r - 3 : ℕ) : ℝ) + s_r + 3 = 2 * (s_sum : ℝ) := by
        exact_mod_cast hcoeff_nat
      linarith
    have hsum_cast : (s_sum : ℝ) = ∑ i : Fin r, (s i : ℝ) := by
      dsimp [s_sum]
      push_cast
      rfl
    have hlow_real : (2 * (s_sum : ℝ) - s_r - 3) * n ≤
        2 * (SimpleGraph.saturationNumber n F : ℝ) + (2 * (s_sum : ℝ) - s_r - 3) * K₀ := by
      have hcast : (((2 * s_sum - s_r - 3) * n : ℕ) : ℝ) ≤
          ((2 * SimpleGraph.saturationNumber n F + (2 * s_sum - s_r - 3) * K₀ : ℕ) : ℝ) := by
        exact_mod_cast hlow_nat
      push_cast at hcast
      rw [hcoeff_cast] at hcast
      exact hcast
    have hc_eq : c = (2 * (s_sum : ℝ) - s_r - 3) / 2 := by
      dsimp [c, s_r]
      rw [← hsum_cast]
    have hlow : c * n - B_low ≤ (SimpleGraph.saturationNumber n F : ℝ) := by
      rw [hc_eq]
      dsimp [B_low]
      linarith
    have hB_nonneg : 0 ≤ B_low := by
      dsimp [B_low]
      have : (0 : ℝ) ≤ 2 * (s_sum : ℝ) - s_r - 3 := by
        rw [← hcoeff_cast]
        positivity
      positivity
    have habs : |(SimpleGraph.saturationNumber n F : ℝ) - c * n| ≤ B_low :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans (le_max_right _ _)
  · have hmem : n ∈ Finset.range s_sum := Finset.mem_range.mpr (by omega)
    have hle : |(SimpleGraph.saturationNumber n F : ℝ) - c * n| ≤ B_small := by
      dsimp [B_small]
      exact Finset.single_le_sum
        (f := fun m : ℕ ↦ |(SimpleGraph.saturationNumber m F : ℝ) - c * m|)
        (fun m _ ↦ abs_nonneg _) hmem
    exact hle.trans (le_max_left _ _)

/-- Asymptotic saturation number of complete multipartite graphs: for all integers $r \ge 2$ and
$1 \le s_1 \le \cdots \le s_r$, $K_{s_1, \dots, s_r}$ has linear saturation number with slope
$s_1 + \cdots + s_{r - 1} + \frac{s_r - 3}{2}$. -/
theorem hasLinearSaturationWith_completeMultipartiteGraph
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    SimpleGraph.HasLinearSaturationWith
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i)))
      ((∑ i ∈ Finset.univ.erase ⟨r - 1, by omega⟩, (s i : ℝ)) +
        ((s ⟨r - 1, by omega⟩ : ℝ) - 3) / 2) := by
  have hslope : (∑ i ∈ Finset.univ.erase ⟨r - 1, by omega⟩, (s i : ℝ)) +
      ((s ⟨r - 1, by omega⟩ : ℝ) - 3) / 2 =
      (2 * ∑ i : Fin r, (s i : ℝ) - s ⟨r - 1, by omega⟩ - 3) / 2 := by
    have hsum := Finset.add_sum_erase Finset.univ (fun i : Fin r ↦ (s i : ℝ))
      (Finset.mem_univ ⟨r - 1, by omega⟩)
    linarith
  rw [hslope]
  exact hasLinearSaturationWith_completeMultipartiteGraph_sum hr hs_pos hs_mono

/-- Big-$O$ formulation of the saturation number asymptotics for complete multipartite graphs:
$\mathrm{sat}(n, K_{s_1, \dots, s_r}) - (s_1 + \cdots + s_{r - 1} + \frac{s_r - 3}{2}) n = O(1)$
as $n \to \infty$. -/
theorem saturationNumber_completeMultipartiteGraph_isBigO
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    (fun n : ℕ ↦
      (SimpleGraph.saturationNumber n
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) : ℝ) -
      ((∑ i ∈ Finset.univ.erase ⟨r - 1, by omega⟩, (s i : ℝ)) +
        ((s ⟨r - 1, by omega⟩ : ℝ) - 3) / 2) * (n : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (hasLinearSaturationWith_completeMultipartiteGraph hr hs_pos hs_mono).isBigO

/-- Verification of Tuza's linear saturation conjecture for all complete multipartite graphs
$K_{s_1, \dots, s_r}$ ($r \ge 2$, $1 \le s_1 \le \cdots \le s_r$). -/
theorem hasLinearSaturation_completeMultipartiteGraph
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s) :
    SimpleGraph.HasLinearSaturation
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) := by
  have h := hasLinearSaturationWith_completeMultipartiteGraph hr hs_pos hs_mono
  rw [SimpleGraph.hasLinearSaturationWith_iff] at h
  obtain ⟨C, hC⟩ := h
  exact (SimpleGraph.hasLinearSaturation_iff _).mpr ⟨_, C, hC⟩

/-- Concrete intended-domain specialization to $K_{2, 3}$ ($r = 2$, $s = [2, 3]$), establishing
$\mathrm{sat}(n, K_{2, 3}) = 2n + O(1)$. -/
theorem hasLinearSaturationWith_completeBipartite_two_three :
    SimpleGraph.HasLinearSaturationWith
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (![2, 3] i))) 2 := by
  have hs_pos : ∀ i : Fin 2, 1 ≤ (![2, 3] : Fin 2 → ℕ) i := by decide
  have hs_mono : Monotone (![2, 3] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := hasLinearSaturationWith_completeMultipartiteGraph_sum (by omega : 2 ≤ 2) hs_pos hs_mono
  have hslope : (2 * ∑ i : Fin 2, ((![2, 3] i : ℕ) : ℝ) -
      ((![2, 3] ⟨2 - 1, by omega⟩ : ℕ) : ℝ) - 3) / 2 = 2 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    norm_num
  rwa [hslope] at h

end Papers.arxiv_2506_09767
