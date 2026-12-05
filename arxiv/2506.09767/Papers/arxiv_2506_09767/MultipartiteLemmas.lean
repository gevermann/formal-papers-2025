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

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sigma.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Common-Neighborhood Preliminaries for Multipartite Saturation

Formalizes under standard Lean axioms the common-neighborhood definitions, the recalled
Kászonyi–Tuza upper bound (together with a concrete small-$n$ counterexample showing the necessity
of $|V(F)| \le n$), and the bipartite pigeonhole common-neighborhood lemma for
$K_{s_1, \dots, s_r}$-saturated graphs.

## Main declarations

* `Papers.arxiv_2506_09767.commonNeighborFinset`,
  `Papers.arxiv_2506_09767.commonNeighborFinset_def`,
  `Papers.arxiv_2506_09767.mem_commonNeighborFinset_iff`,
  `Papers.arxiv_2506_09767.card_commonNeighborFinset_singleton`: common neighborhood $N_H(W)$ of
  a vertex subset $W$ in a finite simple graph $H$.
* `Papers.arxiv_2506_09767.kaszonyi_tuza_saturationNumber_le`,
  `Papers.arxiv_2506_09767.kaszonyi_tuza_counterexample_lt_card`: Kászonyi–Tuza upper bound on
  $\mathrm{sat}(n, F)$ for $|V(F)| \le n$, and concrete counterexample on $F = 2K_2$ at $n = 3$.
* `Papers.arxiv_2506_09767.lowDegreeSet`, `Papers.arxiv_2506_09767.lowDegreeSet_def`,
  `Papers.arxiv_2506_09767.mem_lowDegreeSet_iff`,
  `Papers.arxiv_2506_09767.mem_lowDegreeSet_iff_int`: the bounded-degree vertex set
  $A = \{x \in V(H) \mid \deg_H(x) \le 2s - s_r - 4\}$.
* `Papers.arxiv_2506_09767.lowCommonNeighborFamily`,
  `Papers.arxiv_2506_09767.lowCommonNeighborFamily_def`,
  `Papers.arxiv_2506_09767.mem_lowCommonNeighborFamily_iff`,
  `Papers.arxiv_2506_09767.mem_lowCommonNeighborFamily_iff_int`: the family $\mathcal{A}$ of
  subsets $M \subseteq A$ with pairwise common neighborhood at most $s - s_r - 2$.
* `Papers.arxiv_2506_09767.exists_subset_card_commonNeighborFinset_ge`: common-neighborhood
  pigeonhole lemma on bounded-degree independent sets in $K_{s_1, \dots, s_r}$-saturated graphs.

## Source correspondence

Formalizes Section 2 (preliminaries) and the setup and first lemma of Section 3 of
Ali Mohammadian, Milad Poursoltani, and Behruz Tayfeh-Rezaie, *"On saturation numbers of complete
multipartite graphs and even cycles"*, `arXiv:2506.09767v1`
(`MultipartiteCycleSat_6_11.tex`):
* `\label{prelim}`: `commonNeighborFinset`.
* `\label{th:known}`: `kaszonyi_tuza_saturationNumber_le`,
  `kaszonyi_tuza_counterexample_lt_card`.
* `\label{scmg}`: `lowDegreeSet`, `lowCommonNeighborFamily`.
* `\label{bigneib}`: `exists_subset_card_commonNeighborFinset_ge` (generalizing $1 \le a$ to all
  $a : \mathbb{N}$ so the $a = 0$ boundary cases in `\label{MO1}` and `\label{CO1}` apply
  directly).

## Formalization Notes

In `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`, lines 253–260), the
recalled upper bound of Kászonyi and Tuza (*J. Graph Theory* **10** (1986), 203–210, Theorem 1) is
stated without the condition $|V(F)| \le n$ needed for the construction on $n$ vertices (which does
not affect any asymptotic $n \to \infty$ application in the paper). For $1 \le n < |V(F)|$, every
graph on $n$ vertices is $F$-free so $\mathrm{sat}(n, F) = \binom{n}{2}$; in particular,
`kaszonyi_tuza_counterexample_lt_card` exhibits $F = 2K_2$ on `Fin 4` at $n = 3$, where
$\mathrm{sat}(3, F) = 3 > 2$. See `README.md#formalization-notes`.
-/

public section

open Finset

namespace Papers.arxiv_2506_09767

/-! ### 1. Common Neighborhoods, Kászonyi–Tuza Bound, and Section 3 Families -/

/-- The common neighborhood $N_H(W) = \{v \in V(H) \mid \forall w \in W,\; v \sim_H w\}$ of a
vertex subset $W$ in a finite simple graph $H$. -/
def commonNeighborFinset {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ w ∈ W, H.Adj v w

lemma commonNeighborFinset_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Finset V) :
    commonNeighborFinset H W = Finset.univ.filter fun v ↦ ∀ w ∈ W, H.Adj v w := by
  rfl

@[simp, grind =]
lemma mem_commonNeighborFinset_iff {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {W : Finset V} {v : V} :
    v ∈ commonNeighborFinset H W ↔ ∀ w ∈ W, H.Adj v w := by
  simp [commonNeighborFinset_def]

private lemma commonNeighborFinset_subset_of_subset {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) :
    commonNeighborFinset H W₂ ⊆ commonNeighborFinset H W₁ := by
  intro v hv
  rw [mem_commonNeighborFinset_iff] at hv ⊢
  exact fun w hw ↦ hv w (h hw)

/-- The common neighborhood of a singleton $\{v\}$ has cardinality equal to $\deg_H(v)$. -/
@[simp]
lemma card_commonNeighborFinset_singleton {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) :
    (commonNeighborFinset H {v}).card = H.degree v := by
  rw [← H.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [H.adj_comm]

/-- Kászonyi–Tuza upper bound on the saturation number $\mathrm{sat}(n, F)$ of a finite simple
graph $F$ with $|V(F)| \le n$ in terms of a maximum independent set $S$, $b = |V(F)| - |S| - 1$,
and $d = \min_{x \in V(F) \setminus S} |N_F(x) \cap S|$. -/
theorem kaszonyi_tuza_saturationNumber_le
    {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
    {S : Finset W} (hS : F.IsMaximumIndepSet S) {n : ℕ} (hn : Fintype.card W ≤ n)
    (b d : ℕ) (hb : b = Fintype.card W - S.card - 1)
    (hd : ∃ x ∉ S, (F.neighborFinset x ∩ S).card = d ∧
      ∀ y ∉ S, d ≤ (F.neighborFinset y ∩ S).card) :
    (SimpleGraph.saturationNumber n F : ℝ) ≤
      ((2 * (b : ℝ) + d - 1) * n - b * (b + d)) / 2 :=
  SimpleGraph.saturationNumber_le_of_isMaximumIndepSet hS hn b d hb hd

/-- Concrete small-$n$ counterexample on $F = 2K_2$ (`SimpleGraph (Fin 4)` with edges $\{0, 1\}$
and $\{2, 3\}$), maximum independent set $S = \{0, 2\}$ ($|S| = 2$, $b = 1$, $d = 1$), and
$n = 3 \ge 1$: when $|V(F)| \le n$ is omitted, $\mathrm{sat}(3, F) = 3$ whereas
$\frac{2b + d - 1}{2} n - \frac{b(b + d)}{2} = 2$. -/
theorem kaszonyi_tuza_counterexample_lt_card :
    let F : SimpleGraph (Fin 4) :=
      SimpleGraph.fromRel fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)
    let S : Finset (Fin 4) := {0, 2}
    let b : ℕ := Fintype.card (Fin 4) - S.card - 1
    let d : ℕ := 1
    1 ≤ (3 : ℕ) ∧ F.IsMaximumIndepSet S ∧
      (∃ x ∉ S, (F.neighborFinset x ∩ S).card = d ∧
        ∀ y ∉ S, d ≤ (F.neighborFinset y ∩ S).card) ∧
      (SimpleGraph.saturationNumber 3 F : ℝ) = 3 ∧
      ((2 * (b : ℝ) + d - 1) * 3 - b * (b + d)) / 2 = 2 ∧
      ¬ ((SimpleGraph.saturationNumber 3 F : ℝ) ≤
          ((2 * (b : ℝ) + d - 1) * 3 - b * (b + d)) / 2) := by
  intro F S b d
  have hS_indep : F.IsIndepSet (S : Set (Fin 4)) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [F, SimpleGraph.fromRel_adj] at hadj huv
  have hS_max : F.IsMaximumIndepSet S := by
    have hdec : ∀ t : Finset (Fin 4),
        (∀ u ∈ t, ∀ v ∈ t, u ≠ v → ¬ F.Adj u v) → t.card ≤ S.card := by
      decide
    exact ⟨hS_indep, fun t ht ↦ hdec t fun u hu v hv huv ↦ ht hu hv huv⟩
  have hd_wit : ∃ x ∉ S, (F.neighborFinset x ∩ S).card = d ∧
      ∀ y ∉ S, d ≤ (F.neighborFinset y ∩ S).card := by
    refine ⟨1, by decide, by decide, fun y hy ↦ ?_⟩
    fin_cases y
    · exact False.elim (hy (by decide))
    · decide
    · exact False.elim (hy (by decide))
    · decide
  have hF_ne_bot : F ≠ ⊥ := by
    intro hbot
    have hadj : F.Adj 0 1 := by simp [F]
    rw [hbot] at hadj
    exact hadj
  have hsat_top : SimpleGraph.IsSaturated F (⊤ : SimpleGraph (Fin 3)) := by
    rw [SimpleGraph.isSaturated_iff_forall_isContained]
    refine ⟨?_, fun u v hne hadj ↦ False.elim (hadj (by simp [hne]))⟩
    rintro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle
  have hsat_eq : SimpleGraph.saturationNumber 3 F = 3 := by
    have htop : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    apply le_antisymm
    · have hle := SimpleGraph.saturationNumber_le_card_edgeFinset (Fintype.card_fin 3) hsat_top
      omega
    · obtain ⟨G, _, hsatG, hcardG⟩ :=
        SimpleGraph.exists_isSaturated_card_edgeFinset_eq_saturationNumber 3 hF_ne_bot
      have hG_top : G = ⊤ := by
        ext u v
        refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
        by_contra hnadj
        obtain ⟨f⟩ := hsatG.isContained_sup_edge' huv hnadj
        have hle := Fintype.card_le_of_injective f f.injective
        simp at hle
      subst hG_top
      rw [← hcardG]
      convert htop.ge
  have hb_eq : b = 1 := by decide
  have hrhs : ((2 * (b : ℝ) + d - 1) * 3 - b * (b + d)) / 2 = 2 := by
    rw [hb_eq]
    dsimp [d]
    norm_num
  have hsat_real : (SimpleGraph.saturationNumber 3 F : ℝ) = 3 := by
    exact_mod_cast hsat_eq
  refine ⟨by omega, hS_max, hd_wit, hsat_real, hrhs, ?_⟩
  rw [hsat_real, hrhs]
  norm_num

/-- The bounded-degree vertex set $A = \{x \in V(H) \mid \deg_H(x) \le 2s - s_r - 4\}$, formulated
additively as $\deg_H(x) + s_r + 4 \le 2 \sum_i s_i$ to avoid natural-number subtraction
truncation when $2s - s_r - 4 < 0$. -/
def lowDegreeSet {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r) (s : Fin r → ℕ)
    (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  Finset.univ.filter fun x ↦ H.degree x + s ⟨r - 1, by omega⟩ + 4 ≤ 2 * ∑ i : Fin r, s i

lemma lowDegreeSet_def {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r) (s : Fin r → ℕ)
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    lowDegreeSet hr s H =
      Finset.univ.filter fun x ↦
        H.degree x + s ⟨r - 1, by omega⟩ + 4 ≤ 2 * ∑ i : Fin r, s i := by
  rfl

@[simp, grind =]
lemma mem_lowDegreeSet_iff {V : Type*} [Fintype V] {r : ℕ} {hr : 2 ≤ r} {s : Fin r → ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] {x : V} :
    x ∈ lowDegreeSet hr s H ↔
      H.degree x + s ⟨r - 1, by omega⟩ + 4 ≤ 2 * ∑ i : Fin r, s i := by
  simp [lowDegreeSet_def]

/-- Integer-cast characterization of membership in `lowDegreeSet`, matching
$\deg_H(x) \le 2s - s_r - 4$ in $\mathbb{Z}$. -/
lemma mem_lowDegreeSet_iff_int {V : Type*} [Fintype V] {r : ℕ} {hr : 2 ≤ r} {s : Fin r → ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj] {x : V} :
    x ∈ lowDegreeSet hr s H ↔
      (H.degree x : ℤ) ≤ 2 * (∑ i : Fin r, (s i : ℤ)) - s ⟨r - 1, by omega⟩ - 4 := by
  rw [mem_lowDegreeSet_iff]
  zify
  omega

/-- The family $\mathcal{A}$ of subsets $M \subseteq A$ whose distinct vertex pairs share at most
$s - s_r - 2$ common neighbors in $H$, formulated additively as
$|N_H(u, v)| + s_r + 2 \le \sum_i s_i$ to avoid natural-number truncation when $s - s_r = 1$. -/
def lowCommonNeighborFamily {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (s : Fin r → ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (Finset V) :=
  (lowDegreeSet hr s H).powerset.filter fun M ↦
    ∀ u ∈ M, ∀ v ∈ M, u ≠ v →
      (commonNeighborFinset H {u, v}).card + s ⟨r - 1, by omega⟩ + 2 ≤ ∑ i : Fin r, s i

lemma lowCommonNeighborFamily_def {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (s : Fin r → ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    lowCommonNeighborFamily hr s H =
      (lowDegreeSet hr s H).powerset.filter fun M ↦
        ∀ u ∈ M, ∀ v ∈ M, u ≠ v →
          (commonNeighborFinset H {u, v}).card + s ⟨r - 1, by omega⟩ + 2 ≤ ∑ i : Fin r, s i := by
  rfl

@[simp, grind =]
lemma mem_lowCommonNeighborFamily_iff {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {hr : 2 ≤ r} {s : Fin r → ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] {M : Finset V} :
    M ∈ lowCommonNeighborFamily hr s H ↔
      M ⊆ lowDegreeSet hr s H ∧
        ∀ u ∈ M, ∀ v ∈ M, u ≠ v →
          (commonNeighborFinset H {u, v}).card + s ⟨r - 1, by omega⟩ + 2 ≤ ∑ i : Fin r, s i := by
  simp [lowCommonNeighborFamily_def]

/-- Integer-cast characterization of membership in `lowCommonNeighborFamily`, matching
$|N_H(u, v)| \le s - s_r - 2$ in $\mathbb{Z}$. -/
lemma mem_lowCommonNeighborFamily_iff_int {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {hr : 2 ≤ r} {s : Fin r → ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] {M : Finset V} :
    M ∈ lowCommonNeighborFamily hr s H ↔
      M ⊆ lowDegreeSet hr s H ∧
        ∀ u ∈ M, ∀ v ∈ M, u ≠ v →
          ((commonNeighborFinset H {u, v}).card : ℤ) ≤
            (∑ i : Fin r, (s i : ℤ)) - s ⟨r - 1, by omega⟩ - 2 := by
  rw [mem_lowCommonNeighborFamily_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ ?_
  zify
  omega

/-! ### 2. Common-Neighborhood Pigeonhole Lemma -/

private lemma part_le_last_of_monotone {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs_mono : Monotone s) (i : Fin r) :
    s i ≤ s ⟨r - 1, by omega⟩ :=
  hs_mono (Fin.le_def.mpr (by have := i.2; simp; omega))

private lemma isContained_completeMultipartiteGraph_of_parts
    {V : Type*} {H : SimpleGraph V} {r : ℕ} {s : Fin r → ℕ}
    (Q : Fin r → Finset V) (hcard : ∀ k : Fin r, (Q k).card = s k)
    (hadj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∀ u ∈ Q k₁, ∀ v ∈ Q k₂, H.Adj u v) :
    SimpleGraph.IsContained
      (SimpleGraph.completeMultipartiteGraph (fun k : Fin r ↦ Fin (s k))) H := by
  let e : ∀ k : Fin r, Fin (s k) ≃ Q k := fun k ↦ (Finset.equivFinOfCardEq (hcard k)).symm
  let φ : (Σ k : Fin r, Fin (s k)) → V := fun w ↦ (e w.1 w.2).val
  have hmap : ∀ {w₁ w₂ : Σ k : Fin r, Fin (s k)},
      (SimpleGraph.completeMultipartiteGraph (fun k : Fin r ↦ Fin (s k))).Adj w₁ w₂ →
      H.Adj (φ w₁) (φ w₂) := by
    intro w₁ w₂ hw
    exact hadj w₁.1 w₂.1 (by simpa using hw) _ (e w₁.1 w₁.2).prop _ (e w₂.1 w₂.2).prop
  refine ⟨⟨⟨φ, hmap⟩, fun w₁ w₂ heq ↦ ?_⟩⟩
  rcases w₁ with ⟨k₁, a₁⟩
  rcases w₂ with ⟨k₂, a₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    have ha : a₁ = a₂ := (e k₁).injective (Subtype.ext heq)
    rw [ha]
  · have hadj' : H.Adj (φ ⟨k₁, a₁⟩) (φ ⟨k₂, a₂⟩) := hmap (by simpa using hk)
    change φ ⟨k₁, a₁⟩ = φ ⟨k₂, a₂⟩ at heq
    rw [heq] at hadj'
    exact False.elim (H.loopless.irrefl _ hadj')

/-- Decomposition of a copy of $K_{s_1, \dots, s_r}$ created upon adding a missing edge $xy$ to an
$F$-saturated graph $H$: returns a tuple `(i, j, Tx, Ty, S, P)` of distinct part indices $i \ne j$
containing $y$ and $x$, punctured parts $T_x^y = P_j \setminus \{x\}$ and
$T_y^x = P_i \setminus \{y\}$, remaining vertices $S_{xy} = \bigcup_{k \notin \{i, j\}} P_k$, and
part images $P_k$. -/
private lemma exists_copy_parts_of_isSaturated
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {r : ℕ} {s : Fin r → ℕ}
    (hsat : SimpleGraph.IsSaturated
      (SimpleGraph.completeMultipartiteGraph (fun k : Fin r ↦ Fin (s k))) H)
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ H.Adj x y) :
    ∃ w : Fin r × Fin r × Finset V × Finset V × Finset V × (Fin r → Finset V),
      let i := w.1
      let j := w.2.1
      let Tx := w.2.2.1
      let Ty := w.2.2.2.1
      let S := w.2.2.2.2.1
      let P := w.2.2.2.2.2
      i ≠ j ∧
      (∀ k : Fin r, (P k).card = s k) ∧
      (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → k₁ ≠ i → k₁ ≠ j → k₂ ≠ i → k₂ ≠ j →
        ∀ u ∈ P k₁, ∀ v ∈ P k₂, H.Adj u v) ∧
      (∀ k : Fin r, k ≠ i → k ≠ j → P k ⊆ S) ∧
      Tx.card + 1 = s j ∧
      Ty.card + 1 = s i ∧
      S.card + s i + s j = ∑ k : Fin r, s k ∧
      Ty ⊆ H.neighborFinset x ∧
      S ⊆ H.neighborFinset x ∧
      Tx ⊆ H.neighborFinset y ∧
      S ⊆ H.neighborFinset y ∧
      (∀ u ∈ Ty, ∀ v ∈ Tx, H.Adj u v) ∧
      (∀ u ∈ Ty, ∀ z ∈ S, H.Adj u z) ∧
      (∀ v ∈ Tx, ∀ z ∈ S, H.Adj v z) := by
  classical
  let F := SimpleGraph.completeMultipartiteGraph (fun k : Fin r ↦ Fin (s k))
  obtain ⟨f⟩ := hsat.isContained_sup_edge' hxy hnadj
  have hex_edge : ∃ w₁ w₂ : Σ k : Fin r, Fin (s k),
      F.Adj w₁ w₂ ∧ f w₁ = x ∧ f w₂ = y := by
    by_contra hno
    push Not at hno
    have hcopyH : SimpleGraph.IsContained F H := by
      refine ⟨⟨⟨f, fun {w₁ w₂} hadj ↦ ?_⟩, f.injective⟩⟩
      rcases f.toHom.map_rel hadj with hH | hedge
      · exact hH
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hedge
        rcases hedge.1 with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact False.elim (hno w₁ w₂ hadj hx hy)
        · exact False.elim (hno w₂ w₁ (F.adj_symm hadj) hx hy)
    exact hsat.free' hcopyH
  obtain ⟨wx, wy, hFxy, hfx, hfy⟩ := hex_edge
  let j : Fin r := wx.1
  let i : Fin r := wy.1
  have hij : i ≠ j := fun heq ↦ (by simpa [F] using hFxy : wx.1 ≠ wy.1) heq.symm
  let P : Fin r → Finset V := fun k ↦ Finset.univ.image (fun a : Fin (s k) ↦ f ⟨k, a⟩)
  have hP_card : ∀ k : Fin r, (P k).card = s k := fun k ↦ by
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ ?_), Finset.card_univ, Fintype.card_fin]
    exact eq_of_heq (Sigma.mk.inj (f.injective h)).2
  have hP_disj : ∀ {k₁ k₂ : Fin r}, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂) := by
    intro k₁ k₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨a₂, -, h2⟩ := Finset.mem_image.mp hv₂
    exact hne (Sigma.mk.inj (f.injective h2.symm)).1
  have hxPj : x ∈ P j := Finset.mem_image.mpr ⟨wx.2, Finset.mem_univ _, hfx⟩
  have hyPi : y ∈ P i := Finset.mem_image.mpr ⟨wy.2, Finset.mem_univ _, hfy⟩
  have hadj_parts : ∀ {k₁ k₂ : Fin r} {u v : V}, k₁ ≠ k₂ → u ∈ P k₁ → v ∈ P k₂ →
      ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → H.Adj u v := by
    intro k₁ k₂ u v hne hu hv hn1 hn2
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp hv
    have hFadj : F.Adj ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ := by simpa [F] using hne
    rcases f.toHom.map_rel hFadj with hH | hedge
    · exact hH
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hedge
      rcases hedge.1 with h1 | h2
      · exact False.elim (hn1 h1)
      · exact False.elim (hn2 h2)
  let Tx : Finset V := (P j).erase x
  let Ty : Finset V := (P i).erase y
  let R : Finset (Fin r) := (Finset.univ.erase i).erase j
  let S : Finset V := R.biUnion P
  have hTx_card : Tx.card + 1 = s j := by
    rw [Finset.card_erase_add_one hxPj, hP_card j]
  have hTy_card : Ty.card + 1 = s i := by
    rw [Finset.card_erase_add_one hyPi, hP_card i]
  have hS_card : S.card + s i + s j = ∑ k : Fin r, s k := by
    have hS_eq : S.card = ∑ k ∈ R, s k := by
      rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hP_disj hne)]
      exact Finset.sum_congr rfl fun k _ ↦ hP_card k
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsum1 := Finset.add_sum_erase (Finset.univ.erase i) s hj_mem
    have hsum2 := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)
    rw [hS_eq]
    dsimp [R]
    omega
  have not_xy_of_Ty : ∀ {u : V}, u ∈ Ty → u ≠ x ∧ u ≠ y := fun {u} hu ↦ by
    obtain ⟨huy, huPi⟩ := Finset.mem_erase.mp hu
    exact ⟨fun hux ↦ Finset.disjoint_left.mp (hP_disj hij) huPi (hux ▸ hxPj), huy⟩
  have not_xy_of_Tx : ∀ {v : V}, v ∈ Tx → v ≠ x ∧ v ≠ y := fun {v} hv ↦ by
    obtain ⟨hvx, hvPj⟩ := Finset.mem_erase.mp hv
    exact ⟨hvx, fun hvy ↦ Finset.disjoint_left.mp (hP_disj hij.symm) hvPj (hvy ▸ hyPi)⟩
  have not_xy_of_R : ∀ {k : Fin r} {z : V}, k ∈ R → z ∈ P k → z ≠ x ∧ z ≠ y := by
    intro k z hk hz
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact ⟨fun hzx ↦ Finset.disjoint_left.mp (hP_disj hkj) hz (hzx ▸ hxPj),
      fun hzy ↦ Finset.disjoint_left.mp (hP_disj hki) hz (hzy ▸ hyPi)⟩
  refine ⟨(i, j, Tx, Ty, S, P), hij, hP_card, ?_, ?_, hTx_card, hTy_card, hS_card,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk12 hk1i hk1j hk2i hk2j u hu v hv
    have hk1R : k₁ ∈ R :=
      Finset.mem_erase.mpr ⟨hk1j, Finset.mem_erase.mpr ⟨hk1i, Finset.mem_univ _⟩⟩
    obtain ⟨hux, huy⟩ := not_xy_of_R hk1R hu
    exact hadj_parts hk12 hu hv (fun h ↦ hux h.1) (fun h ↦ huy h.1)
  · intro k hki hkj
    exact Finset.subset_biUnion_of_mem P
      (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩)
  · intro u hu
    rw [H.mem_neighborFinset]
    obtain ⟨_, huy⟩ := not_xy_of_Ty hu
    exact hadj_parts hij.symm hxPj (Finset.mem_of_mem_erase hu)
      (fun h ↦ huy h.2) (fun h ↦ hxy h.1)
  · intro z hz
    rw [H.mem_neighborFinset]
    obtain ⟨k, hkR, hzPk⟩ := Finset.mem_biUnion.mp hz
    have hkj : k ≠ j := (Finset.mem_erase.mp hkR).1
    obtain ⟨_, hzy⟩ := not_xy_of_R hkR hzPk
    exact hadj_parts hkj.symm hxPj hzPk (fun h ↦ hzy h.2) (fun h ↦ hxy h.1)
  · intro v hv
    rw [H.mem_neighborFinset]
    obtain ⟨hvx, _⟩ := not_xy_of_Tx hv
    exact hadj_parts hij hyPi (Finset.mem_of_mem_erase hv)
      (fun h ↦ hxy h.1.symm) (fun h ↦ hvx h.2)
  · intro z hz
    rw [H.mem_neighborFinset]
    obtain ⟨k, hkR, hzPk⟩ := Finset.mem_biUnion.mp hz
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkR).2).1
    obtain ⟨hzx, _⟩ := not_xy_of_R hkR hzPk
    exact hadj_parts hki.symm hyPi hzPk (fun h ↦ hxy h.1.symm) (fun h ↦ hzx h.2)
  · intro u hu v hv
    obtain ⟨hux, huy⟩ := not_xy_of_Ty hu
    exact hadj_parts hij (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
      (fun h ↦ hux h.1) (fun h ↦ huy h.1)
  · intro u hu z hz
    obtain ⟨k, hkR, hzPk⟩ := Finset.mem_biUnion.mp hz
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkR).2).1
    obtain ⟨hux, huy⟩ := not_xy_of_Ty hu
    exact hadj_parts hki.symm (Finset.mem_of_mem_erase hu) hzPk
      (fun h ↦ hux h.1) (fun h ↦ huy h.1)
  · intro v hv z hz
    obtain ⟨k, hkR, hzPk⟩ := Finset.mem_biUnion.mp hz
    have hkj : k ≠ j := (Finset.mem_erase.mp hkR).1
    obtain ⟨hvx, hvy⟩ := not_xy_of_Tx hv
    exact hadj_parts hkj.symm (Finset.mem_of_mem_erase hv) hzPk
      (fun h ↦ hvx h.1) (fun h ↦ hvy h.1)

/-- Pigeonhole extraction of a uniform $c$-element fiber inside $J$ for pairs of subsets inside
bounded-degree neighborhoods `(H.neighborFinset x)` over $x \in I$. -/
private lemma exists_subset_card_eq_of_pigeonhole
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {I J : Finset V} {T_pair S_pair : V → V → Finset V} {a c : ℕ} (hc : 1 ≤ c)
    (hdeg : ∀ x ∈ I, H.degree x ≤ a)
    (hsubT : ∀ x ∈ I, ∀ y ∈ J, T_pair x y ⊆ H.neighborFinset x)
    (hsubS : ∀ x ∈ I, ∀ y ∈ J, S_pair x y ⊆ H.neighborFinset x)
    (hcardJ : (c - 1) * (4 ^ a) ^ I.card < J.card) :
    ∃ J' ⊆ J, J'.card = c ∧
      ∀ x ∈ I, ∀ u ∈ J', ∀ v ∈ J', T_pair x u = T_pair x v ∧ S_pair x u = S_pair x v := by
  classical
  let holes : Finset (∀ x : I, Finset V × Finset V) :=
    Fintype.piFinset fun x : I ↦
      (H.neighborFinset x.1).powerset ×ˢ (H.neighborFinset x.1).powerset
  have hholes_card : holes.card ≤ (4 ^ a) ^ I.card := by
    rw [Fintype.card_piFinset]
    calc ∏ x : I, ((H.neighborFinset x.1).powerset ×ˢ (H.neighborFinset x.1).powerset).card
        ≤ ∏ _x : I, 4 ^ a := Finset.prod_le_prod fun x _ ↦ by
          rw [Finset.card_product, Finset.card_powerset, H.card_neighborFinset_eq_degree]
          calc 2 ^ H.degree x.1 * 2 ^ H.degree x.1
              = 4 ^ H.degree x.1 := by
                rw [← mul_pow]
                norm_num
            _ ≤ 4 ^ a := Nat.pow_le_pow_right (by omega) (hdeg x.1 x.2)
      _ = (4 ^ a) ^ I.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  let φ : V → (∀ x : I, Finset V × Finset V) := fun y x ↦ (T_pair x.1 y, S_pair x.1 y)
  have hmaps : ∀ y ∈ J, φ y ∈ holes := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro x
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hsubT x.1 x.2 y hy),
      Finset.mem_powerset.mpr (hsubS x.1 x.2 y hy)⟩
  have hlt : holes.card * (c - 1) < J.card := by
    calc holes.card * (c - 1) ≤ (4 ^ a) ^ I.card * (c - 1) :=
          Nat.mul_le_mul_right (c - 1) hholes_card
      _ = (c - 1) * (4 ^ a) ^ I.card := Nat.mul_comm _ _
      _ < J.card := hcardJ
  obtain ⟨p, -, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  have hge : c ≤ (J.filter fun y ↦ φ y = p).card := by omega
  obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq hge
  refine ⟨J', hJ'sub.trans (Finset.filter_subset _ _), hJ'card, fun x hx u hu v hv ↦ ?_⟩
  have hfu : φ u = p := (Finset.mem_filter.mp (hJ'sub hu)).2
  have hfv : φ v = p := (Finset.mem_filter.mp (hJ'sub hv)).2
  have heq := congr_fun (hfu.trans hfv.symm) ⟨x, hx⟩
  exact Prod.mk.inj heq

/-- Symmetric conclusion helper when one of the two union sets $\widehat{T}$ or $\widecheck{T}$ has
cardinality strictly less than its target part size. -/
private lemma finish_commonNeighbor_bound
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {B C : Finset V} {T_fam : V → Finset V} {T_other S : Finset V}
    {a c s_sum s_r s_part s_other : ℕ} {z₀ other : V}
    (hCB : C ⊆ B) (hCcard : C.card = c) (hz₀ : z₀ ∈ C) (hother : other ∈ B)
    (hdeg_other : H.degree other ≤ a)
    (hs_part_pos : 1 ≤ s_part) (hs_other_le : s_other ≤ s_r)
    (hT_card : ∀ z ∈ C, (T_fam z).card + 1 = s_part)
    (hT_sub : ∀ z ∈ C, T_fam z ⊆ H.neighborFinset z ∧ S ⊆ H.neighborFinset z)
    (hTo_card : T_other.card + 1 = s_other)
    (hTo_sub : T_other ⊆ H.neighborFinset other) (hSo_sub : S ⊆ H.neighborFinset other)
    (hS_sum : S.card + s_part + s_other = s_sum)
    (hdisj_US : Disjoint (C.biUnion T_fam) S)
    (hdisj_UTo : Disjoint (C.biUnion T_fam) T_other)
    (hdisj_ToS : Disjoint T_other S)
    (hlt : (C.biUnion T_fam).card < s_part) :
    C ⊆ B ∧ C.card = c ∧
      (s_sum - s_r - 1 ≤ (commonNeighborFinset H C).card) ∧
      (a + 3 = s_sum → (commonNeighborFinset H B).card < (commonNeighborFinset H C).card) := by
  let U : Finset V := C.biUnion T_fam
  change U.card < s_part at hlt
  have hU_ge : s_part - 1 ≤ U.card := by
    have h1 : (T_fam z₀).card ≤ U.card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem T_fam hz₀)
    have h2 := hT_card z₀ hz₀
    omega
  have hU_card : U.card = s_part - 1 := by omega
  have hT_eq : ∀ z ∈ C, T_fam z = U := fun z hz ↦ by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_biUnion_of_mem T_fam hz) ?_
    have := hT_card z hz
    omega
  have hUS_sub : U ∪ S ⊆ commonNeighborFinset H C := by
    intro w hw
    rw [mem_commonNeighborFinset_iff]
    intro z hz
    rcases Finset.mem_union.mp hw with hwU | hwS
    · rw [← hT_eq z hz] at hwU
      exact H.adj_symm ((H.mem_neighborFinset z w).mp ((hT_sub z hz).1 hwU))
    · exact H.adj_symm ((H.mem_neighborFinset z w).mp ((hT_sub z hz).2 hwS))
  have hcard_ge : s_sum - s_r - 1 ≤ (commonNeighborFinset H C).card := by
    have h1 : (U ∪ S).card ≤ (commonNeighborFinset H C).card := Finset.card_le_card hUS_sub
    rw [Finset.card_union_of_disjoint hdisj_US, hU_card] at h1
    omega
  refine ⟨hCB, hCcard, hcard_ge, fun ha ↦ ?_⟩
  have hnot_sub : ¬ U ⊆ commonNeighborFinset H B := by
    intro hsubB
    have hU_other : U ⊆ H.neighborFinset other := fun w hw ↦
      (H.mem_neighborFinset other w).mpr (H.adj_symm ((mem_commonNeighborFinset_iff.mp (hsubB hw))
        other hother))
    have h3sub : (U ∪ T_other) ∪ S ⊆ H.neighborFinset other :=
      Finset.union_subset (Finset.union_subset hU_other hTo_sub) hSo_sub
    have hdisj3 : Disjoint (U ∪ T_other) S := Finset.disjoint_union_left.mpr ⟨hdisj_US, hdisj_ToS⟩
    have hle := Finset.card_le_card h3sub
    rw [H.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj3,
      Finset.card_union_of_disjoint hdisj_UTo, hU_card] at hle
    omega
  obtain ⟨w, hwU, hw_notB⟩ := Finset.not_subset.mp hnot_sub
  have hwC : w ∈ commonNeighborFinset H C := hUS_sub (Finset.mem_union_left _ hwU)
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (commonNeighborFinset_subset_of_subset hCB) |>.mpr ⟨w, hwC, hw_notB⟩)

/-- In a finite $K_{s_1, \dots, s_r}$-saturated graph $H$ ($r \ge 2$,
$1 \le s_1 \le \cdots \le s_r$), every independent set $B$ of size
$b = (c - 1) g^{(c - 1) g^c + 1} + (c - 1) g^c + 2$ ($c \ge 1$, $g = 4^a$) whose vertices have
degree at most $a$ contains a $c$-element subset $C \subseteq B$ with $|N_H(C)| \ge s - s_r - 1$;
moreover, $|N_H(C)| > |N_H(B)|$ whenever $a + 3 = s$. -/
theorem exists_subset_card_commonNeighborFinset_ge
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs_pos : ∀ i : Fin r, 1 ≤ s i)
    (hs_mono : Monotone s)
    (hsat : SimpleGraph.IsSaturated
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin r ↦ Fin (s i))) H)
    {a b c g : ℕ} (hc : 1 ≤ c) (hg : g = 4 ^ a)
    (hb : b = (c - 1) * g ^ ((c - 1) * g ^ c + 1) + (c - 1) * g ^ c + 2)
    {B : Finset V} (hB_indep : H.IsIndepSet (B : Set V)) (hB_card : B.card = b)
    (hB_deg : ∀ v ∈ B, H.degree v ≤ a) :
    ∃ C ⊆ B, C.card = c ∧
      (∑ i : Fin r, s i) - s ⟨r - 1, by omega⟩ - 1 ≤ (commonNeighborFinset H C).card ∧
      (a + 3 = ∑ i : Fin r, s i →
        (commonNeighborFinset H B).card < (commonNeighborFinset H C).card) := by
  classical
  subst hg
  let m₁ : ℕ := (c - 1) * (4 ^ a) ^ c + 1
  have hm₁_le : m₁ ≤ B.card := by omega
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq hm₁_le
  let B₂ : Finset V := B \ B₁
  have hB₂sub : B₂ ⊆ B := Finset.sdiff_subset
  have hB₁₂_disj : Disjoint B₁ B₂ := disjoint_sdiff_self_right
  have hB₂card : B₂.card = (c - 1) * (4 ^ a) ^ m₁ + 1 := by
    rw [Finset.card_sdiff_of_subset hB₁sub, hB_card, hB₁card]
    dsimp [m₁]
    omega
  have hpair : ∀ x ∈ B₁, ∀ y ∈ B₂, x ≠ y ∧ ¬ H.Adj x y := by
    intro x hx y hy
    have hne : x ≠ y := fun heq ↦ Finset.disjoint_left.mp hB₁₂_disj hx (heq ▸ hy)
    exact ⟨hne, hB_indep (hB₁sub hx) (hB₂sub hy) hne⟩
  let w := fun (x : B₁) (y : B₂) ↦
    (exists_copy_parts_of_isSaturated hsat
      (hpair x.1 x.2 y.1 y.2).1 (hpair x.1 x.2 y.1 y.2).2).choose
  have hw := fun (x : B₁) (y : B₂) ↦
    (exists_copy_parts_of_isSaturated hsat
      (hpair x.1 x.2 y.1 y.2).1 (hpair x.1 x.2 y.1 y.2).2).choose_spec
  let TxPair : V → V → Finset V := fun x y ↦
    if h : x ∈ B₁ ∧ y ∈ B₂ then (w ⟨x, h.1⟩ ⟨y, h.2⟩).2.2.1 else ∅
  let TyPair : V → V → Finset V := fun x y ↦
    if h : x ∈ B₁ ∧ y ∈ B₂ then (w ⟨x, h.1⟩ ⟨y, h.2⟩).2.2.2.1 else ∅
  let SPair : V → V → Finset V := fun x y ↦
    if h : x ∈ B₁ ∧ y ∈ B₂ then (w ⟨x, h.1⟩ ⟨y, h.2⟩).2.2.2.2.1 else ∅
  have hTx_eq : ∀ (x : V) (hx : x ∈ B₁) (y : V) (hy : y ∈ B₂),
      TxPair x y = (w ⟨x, hx⟩ ⟨y, hy⟩).2.2.1 := fun x hx y hy ↦ by simp [TxPair, hx, hy]
  have hTy_eq : ∀ (x : V) (hx : x ∈ B₁) (y : V) (hy : y ∈ B₂),
      TyPair x y = (w ⟨x, hx⟩ ⟨y, hy⟩).2.2.2.1 := fun x hx y hy ↦ by simp [TyPair, hx, hy]
  have hS_eq : ∀ (x : V) (hx : x ∈ B₁) (y : V) (hy : y ∈ B₂),
      SPair x y = (w ⟨x, hx⟩ ⟨y, hy⟩).2.2.2.2.1 := fun x hx y hy ↦ by simp [SPair, hx, hy]
  obtain ⟨B₂', hB₂'sub, hB₂'card, hEqu1⟩ :=
    exists_subset_card_eq_of_pigeonhole hc
      (I := B₁) (J := B₂) (T_pair := TyPair) (S_pair := SPair)
      (fun x hx ↦ hB_deg x (hB₁sub hx))
      (fun x hx y hy ↦ by rw [hTy_eq x hx y hy]; exact (hw ⟨x, hx⟩ ⟨y, hy⟩).2.2.2.2.2.2.2.1)
      (fun x hx y hy ↦ by rw [hS_eq x hx y hy]; exact (hw ⟨x, hx⟩ ⟨y, hy⟩).2.2.2.2.2.2.2.2.1)
      (by rw [hB₁card, hB₂card]; omega)
  obtain ⟨B₁', hB₁'sub, hB₁'card, hEqu2⟩ :=
    exists_subset_card_eq_of_pigeonhole hc
      (I := B₂') (J := B₁)
      (T_pair := fun y x ↦ TxPair x y) (S_pair := fun y x ↦ SPair x y)
      (fun y hy ↦ hB_deg y (hB₂sub (hB₂'sub hy)))
      (fun y hy x hx ↦ by
        rw [hTx_eq x hx y (hB₂'sub hy)]
        exact (hw ⟨x, hx⟩ ⟨y, hB₂'sub hy⟩).2.2.2.2.2.2.2.2.2.1)
      (fun y hy x hx ↦ by
        rw [hS_eq x hx y (hB₂'sub hy)]
        exact (hw ⟨x, hx⟩ ⟨y, hB₂'sub hy⟩).2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hB₂'card, hB₁card]; dsimp [m₁]; omega)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < B₁'.card)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < B₂'.card)
  have hx₀B₁ : x₀ ∈ B₁ := hB₁'sub hx₀
  have hy₀B₂ : y₀ ∈ B₂ := hB₂'sub hy₀
  let w₀ := w ⟨x₀, hx₀B₁⟩ ⟨y₀, hy₀B₂⟩
  have hw₀ := hw ⟨x₀, hx₀B₁⟩ ⟨y₀, hy₀B₂⟩
  let i : Fin r := w₀.1
  let j : Fin r := w₀.2.1
  let P₀ : Fin r → Finset V := w₀.2.2.2.2.2
  let S : Finset V := SPair x₀ y₀
  let T_fam_x : V → Finset V := fun x ↦ TyPair x y₀
  let T_fam_y : V → Finset V := fun y ↦ TxPair x₀ y
  let T_hat : Finset V := B₁'.biUnion T_fam_x
  let T_check : Finset V := B₂'.biUnion T_fam_y
  have hS_unif : ∀ x ∈ B₁', ∀ y ∈ B₂', SPair x y = S := by
    intro x hx y hy
    calc SPair x y = SPair x y₀ := (hEqu1 x (hB₁'sub hx) y hy y₀ hy₀).2
      _ = SPair x₀ y₀ := (hEqu2 y₀ hy₀ x hx x₀ hx₀).2
  have hTy_unif : ∀ x ∈ B₁', ∀ y ∈ B₂', TyPair x y = T_fam_x x :=
    fun x hx y hy ↦ (hEqu1 x (hB₁'sub hx) y hy y₀ hy₀).1
  have hTx_unif : ∀ x ∈ B₁', ∀ y ∈ B₂', TxPair x y = T_fam_y y :=
    fun x hx y hy ↦ (hEqu2 y hy x hx x₀ hx₀).1
  have hcross_adj : ∀ x ∈ B₁', ∀ y ∈ B₂',
      (∀ u ∈ T_fam_x x, ∀ v ∈ T_fam_y y, H.Adj u v) ∧
      (∀ u ∈ T_fam_x x, ∀ z ∈ S, H.Adj u z) ∧
      (∀ v ∈ T_fam_y y, ∀ z ∈ S, H.Adj v z) := by
    intro x hx y hy
    rw [← hTy_unif x hx y hy, ← hTx_unif x hx y hy, ← hS_unif x hx y hy,
      hTy_eq x (hB₁'sub hx) y (hB₂'sub hy),
      hTx_eq x (hB₁'sub hx) y (hB₂'sub hy),
      hS_eq x (hB₁'sub hx) y (hB₂'sub hy)]
    have hxy := hw ⟨x, hB₁'sub hx⟩ ⟨y, hB₂'sub hy⟩
    exact ⟨hxy.2.2.2.2.2.2.2.2.2.2.2.1, hxy.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hxy.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hadj_hat_check : ∀ u ∈ T_hat, ∀ v ∈ T_check, H.Adj u v := by
    intro u hu v hv
    obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hv
    exact (hcross_adj x hx y hy).1 u hux v hvy
  have hadj_hat_S : ∀ u ∈ T_hat, ∀ z ∈ S, H.Adj u z := by
    intro u hu z hz
    obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu
    exact (hcross_adj x hx y₀ hy₀).2.1 u hux z hz
  have hadj_check_S : ∀ v ∈ T_check, ∀ z ∈ S, H.Adj v z := by
    intro v hv z hz
    obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hv
    exact (hcross_adj x₀ hx₀ y hy).2.2 v hvy z hz
  have hdisj_hat_S : Disjoint T_hat S :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ H.loopless.irrefl z (hadj_hat_S z hz1 z hz2)
  have hdisj_check_S : Disjoint T_check S :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ H.loopless.irrefl z (hadj_check_S z hz1 z hz2)
  have hdisj_hat_check : Disjoint T_hat T_check :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ H.loopless.irrefl z (hadj_hat_check z hz1 z hz2)
  have hS_sum : S.card + s i + s j = ∑ k : Fin r, s k := by
    dsimp [S]
    rw [hS_eq x₀ hx₀B₁ y₀ hy₀B₂]
    exact hw₀.2.2.2.2.2.2.1
  have hTx₀_card : (T_fam_y y₀).card + 1 = s j := by
    dsimp [T_fam_y]
    rw [hTx_eq x₀ hx₀B₁ y₀ hy₀B₂]
    exact hw₀.2.2.2.2.1
  have hTy₀_card : (T_fam_x x₀).card + 1 = s i := by
    dsimp [T_fam_x]
    rw [hTy_eq x₀ hx₀B₁ y₀ hy₀B₂]
    exact hw₀.2.2.2.2.2.1
  have hTx_card : ∀ x ∈ B₁', (T_fam_x x).card + 1 = s i := by
    intro x hx
    have hxB₁ : x ∈ B₁ := hB₁'sub hx
    have hwx := hw ⟨x, hxB₁⟩ ⟨y₀, hy₀B₂⟩
    have hc_tx : (TxPair x y₀).card + 1 = s (w ⟨x, hxB₁⟩ ⟨y₀, hy₀B₂⟩).2.1 := by
      rw [hTx_eq x hxB₁ y₀ hy₀B₂]; exact hwx.2.2.2.2.1
    have hc_ty : (TyPair x y₀).card + 1 = s (w ⟨x, hxB₁⟩ ⟨y₀, hy₀B₂⟩).1 := by
      rw [hTy_eq x hxB₁ y₀ hy₀B₂]; exact hwx.2.2.2.2.2.1
    have hc_s : (SPair x y₀).card + s (w ⟨x, hxB₁⟩ ⟨y₀, hy₀B₂⟩).1 +
        s (w ⟨x, hxB₁⟩ ⟨y₀, hy₀B₂⟩).2.1 = ∑ k : Fin r, s k := by
      rw [hS_eq x hxB₁ y₀ hy₀B₂]; exact hwx.2.2.2.2.2.2.1
    rw [hTx_unif x hx y₀ hy₀] at hc_tx
    rw [hS_unif x hx y₀ hy₀] at hc_s
    dsimp [T_fam_x]
    omega
  have hTy_card : ∀ y ∈ B₂', (T_fam_y y).card + 1 = s j := by
    intro y hy
    have hyB₂ : y ∈ B₂ := hB₂'sub hy
    have hwy := hw ⟨x₀, hx₀B₁⟩ ⟨y, hyB₂⟩
    have hc_tx : (TxPair x₀ y).card + 1 = s (w ⟨x₀, hx₀B₁⟩ ⟨y, hyB₂⟩).2.1 := by
      rw [hTx_eq x₀ hx₀B₁ y hyB₂]; exact hwy.2.2.2.2.1
    have hc_ty : (TyPair x₀ y).card + 1 = s (w ⟨x₀, hx₀B₁⟩ ⟨y, hyB₂⟩).1 := by
      rw [hTy_eq x₀ hx₀B₁ y hyB₂]; exact hwy.2.2.2.2.2.1
    have hc_s : (SPair x₀ y).card + s (w ⟨x₀, hx₀B₁⟩ ⟨y, hyB₂⟩).1 +
        s (w ⟨x₀, hx₀B₁⟩ ⟨y, hyB₂⟩).2.1 = ∑ k : Fin r, s k := by
      rw [hS_eq x₀ hx₀B₁ y hyB₂]; exact hwy.2.2.2.2.2.2.1
    rw [hTy_unif x₀ hx₀ y hy] at hc_ty
    rw [hS_unif x₀ hx₀ y hy] at hc_s
    dsimp [T_fam_y]
    omega
  by_cases h_both : s i ≤ T_hat.card ∧ s j ≤ T_check.card
  · exfalso
    obtain ⟨Q_i, hQ_i_sub, hQ_i_card⟩ := Finset.exists_subset_card_eq h_both.1
    obtain ⟨Q_j, hQ_j_sub, hQ_j_card⟩ := Finset.exists_subset_card_eq h_both.2
    have hij : i ≠ j := hw₀.1
    let Q : Fin r → Finset V := fun k ↦
      if k = i then Q_i else if k = j then Q_j else P₀ k
    have hQ_card : ∀ k : Fin r, (Q k).card = s k := by
      intro k
      dsimp [Q]
      split_ifs with hki hkj
      · subst hki; exact hQ_i_card
      · subst hkj; exact hQ_j_card
      · exact hw₀.2.1 k
    have hP₀_sub_S : ∀ k : Fin r, k ≠ i → k ≠ j → P₀ k ⊆ S := by
      intro k hki hkj
      dsimp [S]
      rw [hS_eq x₀ hx₀B₁ y₀ hy₀B₂]
      exact hw₀.2.2.2.1 k hki hkj
    have hQ_adj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → ∀ u ∈ Q k₁, ∀ v ∈ Q k₂, H.Adj u v := by
      intro k₁ k₂ hk12 u hu v hv
      dsimp [Q] at hu hv
      by_cases hk1i : k₁ = i
      · rw [ite_eq_left_iff.mpr fun f ↦ False.elim (f hk1i)] at hu
        have hk2i : k₂ ≠ i := hk1i ▸ hk12.symm
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk2i h)] at hv
        by_cases hk2j : k₂ = j
        · rw [ite_eq_left_iff.mpr fun f ↦ False.elim (f hk2j)] at hv
          exact hadj_hat_check u (hQ_i_sub hu) v (hQ_j_sub hv)
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk2j h)] at hv
          exact hadj_hat_S u (hQ_i_sub hu) v (hP₀_sub_S k₂ hk2i hk2j hv)
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk1i h)] at hu
        by_cases hk1j : k₁ = j
        · rw [ite_eq_left_iff.mpr fun f ↦ False.elim (f hk1j)] at hu
          have hk2j : k₂ ≠ j := hk1j ▸ hk12.symm
          by_cases hk2i : k₂ = i
          · rw [ite_eq_left_iff.mpr fun f ↦ False.elim (f hk2i)] at hv
            exact H.adj_symm (hadj_hat_check v (hQ_i_sub hv) u (hQ_j_sub hu))
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk2i h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hk2j h)] at hv
            exact hadj_check_S u (hQ_j_sub hu) v (hP₀_sub_S k₂ hk2i hk2j hv)
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk1j h)] at hu
          by_cases hk2i : k₂ = i
          · rw [ite_eq_left_iff.mpr fun f ↦ False.elim (f hk2i)] at hv
            exact H.adj_symm (hadj_hat_S v (hQ_i_sub hv) u (hP₀_sub_S k₁ hk1i hk1j hu))
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk2i h)] at hv
            by_cases hk2j : k₂ = j
            · rw [ite_eq_left_iff.mpr fun f ↦ False.elim (f hk2j)] at hv
              exact H.adj_symm (hadj_check_S v (hQ_j_sub hv) u (hP₀_sub_S k₁ hk1i hk1j hu))
            · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk2j h)] at hv
              exact hw₀.2.2.1 k₁ k₂ hk12 hk1i hk1j hk2i hk2j u hu v hv
    exact hsat.free' (isContained_completeMultipartiteGraph_of_parts Q hQ_card hQ_adj)
  · have hor : T_hat.card < s i ∨ T_check.card < s j := by omega
    rcases hor with hlt_i | hlt_j
    · refine ⟨B₁', finish_commonNeighbor_bound
        (hB₁'sub.trans hB₁sub) hB₁'card hx₀ (hB₂sub hy₀B₂) (hB_deg y₀ (hB₂sub hy₀B₂))
        (hs_pos i) (part_le_last_of_monotone hr hs_mono j)
        hTx_card
        (fun x hx ↦ ⟨?_, ?_⟩)
        hTx₀_card
        ?_ ?_
        hS_sum hdisj_hat_S
        (hdisj_hat_check.mono_right (Finset.subset_biUnion_of_mem T_fam_y hy₀))
        (hdisj_check_S.mono_left (Finset.subset_biUnion_of_mem T_fam_y hy₀))
        hlt_i⟩
      · dsimp [T_fam_x]
        rw [hTy_eq x (hB₁'sub hx) y₀ hy₀B₂]
        exact (hw ⟨x, hB₁'sub hx⟩ ⟨y₀, hy₀B₂⟩).2.2.2.2.2.2.2.1
      · rw [← hS_unif x hx y₀ hy₀, hS_eq x (hB₁'sub hx) y₀ hy₀B₂]
        exact (hw ⟨x, hB₁'sub hx⟩ ⟨y₀, hy₀B₂⟩).2.2.2.2.2.2.2.2.1
      · dsimp [T_fam_y]
        rw [hTx_eq x₀ hx₀B₁ y₀ hy₀B₂]
        exact hw₀.2.2.2.2.2.2.2.2.2.1
      · dsimp [S]
        rw [hS_eq x₀ hx₀B₁ y₀ hy₀B₂]
        exact hw₀.2.2.2.2.2.2.2.2.2.2.1
    · refine ⟨B₂', finish_commonNeighbor_bound
        (hB₂'sub.trans hB₂sub) hB₂'card hy₀ (hB₁sub hx₀B₁) (hB_deg x₀ (hB₁sub hx₀B₁))
        (hs_pos j) (part_le_last_of_monotone hr hs_mono i)
        hTy_card
        (fun y hy ↦ ⟨?_, ?_⟩)
        hTy₀_card
        ?_ ?_
        (by omega) hdisj_check_S
        (hdisj_hat_check.symm.mono_right (Finset.subset_biUnion_of_mem T_fam_x hx₀))
        (hdisj_hat_S.mono_left (Finset.subset_biUnion_of_mem T_fam_x hx₀))
        hlt_j⟩
      · dsimp [T_fam_y]
        rw [hTx_eq x₀ hx₀B₁ y (hB₂'sub hy)]
        exact (hw ⟨x₀, hx₀B₁⟩ ⟨y, hB₂'sub hy⟩).2.2.2.2.2.2.2.2.2.1
      · rw [← hS_unif x₀ hx₀ y hy, hS_eq x₀ hx₀B₁ y (hB₂'sub hy)]
        exact (hw ⟨x₀, hx₀B₁⟩ ⟨y, hB₂'sub hy⟩).2.2.2.2.2.2.2.2.2.2.1
      · dsimp [T_fam_x]
        rw [hTy_eq x₀ hx₀B₁ y₀ hy₀B₂]
        exact hw₀.2.2.2.2.2.2.2.1
      · dsimp [S]
        rw [hS_eq x₀ hx₀B₁ y₀ hy₀B₂]
        exact hw₀.2.2.2.2.2.2.2.2.1

end Papers.arxiv_2506_09767
