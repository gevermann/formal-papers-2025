module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, Hong Liu, Guiying Yan,
   "Isodiametric inequality for vector spaces", arXiv:2503.19239,
   https://arxiv.org/abs/2503.19239. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19239.MetricSpace
public import Papers.arxiv_2503_19239.Preliminaries

import Papers.arxiv_2503_19239.LargeDiam
import Papers.arxiv_2503_19239.SmallDiam

/-!
# Isodiametric Inequality for Vector Spaces: Main Theorem, Optimality, and Open Conjecture

Assembly of the main $q$-Hamming isodiametric inequality (`\label{main_thm}`), the binary and
$q$-analog extremal ball constructions attaining the bounds, the open gap conjecture for
$d + 2 \le n \le 2d$ (all $n > d$), and concrete non-vacuity witnesses from Jiaqi Liao, Hong Liu,
and Guiying Yan, *Isodiametric inequality for vector spaces*
(`main.tex`), under standard Lean axioms.

## Main declarations

- **Graph-metric diameter bridge (`namespace SimpleGraph`)**:
  - `SimpleGraph.qHammingGraph_setDiam_eq_subspaceDiam`: identification of the graph subset diameter
    `(SimpleGraph.qHammingGraph F V).setDiam ℱ` with `Submodule.subspaceDiam ℱ` over any finite
    division ring $F$.
- **Main isodiametric inequality (`\label{main_thm}`)**:
  - Metric-space formulations (`namespace Submodule`): `Submodule.isodiametric_even`,
    `Submodule.isodiametric_odd`, `Submodule.isodiametric`.
  - $q$-Hamming graph formulations (`namespace SimpleGraph`):
    `SimpleGraph.qHamming_isodiametric_even`, `SimpleGraph.qHamming_isodiametric_odd`,
    `SimpleGraph.qHamming_isodiametric`, `SimpleGraph.qHamming_isodiametric_fin_fun`.
- **Binary Kleitman optimality constructions (`namespace SimpleGraph`)**:
  - `SimpleGraph.finsetHammingBall`, `SimpleGraph.finsetHammingBall_def`,
    `SimpleGraph.mem_finsetHammingBall_iff`, `SimpleGraph.setDiam_finsetHammingBall_le`,
    `SimpleGraph.setDiam_finsetHammingBall_eq`, `SimpleGraph.natCard_finsetHammingBall`.
  - `SimpleGraph.finsetHammingOddBall`, `SimpleGraph.finsetHammingOddBall_def`,
    `SimpleGraph.mem_finsetHammingOddBall_iff`, `SimpleGraph.setDiam_finsetHammingOddBall_le`,
    `SimpleGraph.setDiam_finsetHammingOddBall_eq`, `SimpleGraph.natCard_finsetHammingOddBall`.
  - `SimpleGraph.isGreatest_natCard_of_finsetHammingGraph_setDiam_le_even`,
    `SimpleGraph.isGreatest_natCard_of_finsetHammingGraph_setDiam_le_odd`.
- **Vector-space $q$-Hamming optimality constructions (`namespace Submodule`)**:
  - `Submodule.qHammingBall`, `Submodule.qHammingBall_def`, `Submodule.mem_qHammingBall_iff`,
    `Submodule.subspaceDiam_qHammingBall_le`, `Submodule.subspaceDiam_qHammingBall_eq`,
    `Submodule.qHammingGraph_setDiam_qHammingBall_eq`, `Submodule.natCard_qHammingBall`.
  - `Submodule.qHammingOddBall`, `Submodule.qHammingOddBall_def`,
    `Submodule.mem_qHammingOddBall_iff`, `Submodule.subspaceDiam_qHammingOddBall_le`,
    `Submodule.subspaceDiam_qHammingOddBall_eq`,
    `Submodule.qHammingGraph_setDiam_qHammingOddBall_eq`, `Submodule.natCard_qHammingOddBall`.
  - `Submodule.isGreatest_natCard_of_subspaceDiam_le_even`,
    `Submodule.isGreatest_natCard_of_subspaceDiam_le_odd`.
- **Open conjecture for all $n > d$ (`namespace Submodule`)**:
  - `Submodule.QHammingIsodiametricAt`, `Submodule.qHammingIsodiametricAt_def`,
    `Submodule.qHammingIsodiametricAt_iff_subspaceDiam`,
    `Submodule.QHammingIsodiametricConjecture`, `Submodule.qHammingIsodiametricConjecture_def`,
    `Submodule.qHammingIsodiametricAt_of_eq_succ_or_two_mul_lt`,
    `Submodule.qHammingIsodiametricAt_of_le_one`.
- **Concrete intended-domain witnesses over `ZMod 2` (`namespace Submodule`)**:
  - `Submodule.exists_qHamming_attained_fin_nine_zmod_two`,
    `Submodule.exists_qHamming_odd_attained_fin_six_zmod_two`.

## Source correspondence

- `main.tex`:
  - Section 1, line 196 (sharpness of `\label{Kleitman}`):
    `SimpleGraph.finsetHammingBall`, `SimpleGraph.setDiam_finsetHammingBall_eq`,
    `SimpleGraph.natCard_finsetHammingBall`, `SimpleGraph.finsetHammingOddBall`,
    `SimpleGraph.setDiam_finsetHammingOddBall_eq`, `SimpleGraph.natCard_finsetHammingOddBall`,
    `SimpleGraph.isGreatest_natCard_of_finsetHammingGraph_setDiam_le_even`,
    `SimpleGraph.isGreatest_natCard_of_finsetHammingGraph_setDiam_le_odd`.
  - Section 1, Theorem `\label{main_thm}` (lines 203–211) and Section 3 (lines 354–523):
    `SimpleGraph.qHammingGraph_setDiam_eq_subspaceDiam`, `Submodule.isodiametric_even`,
    `Submodule.isodiametric_odd`, `Submodule.isodiametric`,
    `SimpleGraph.qHamming_isodiametric_even`, `SimpleGraph.qHamming_isodiametric_odd`,
    `SimpleGraph.qHamming_isodiametric`, `SimpleGraph.qHamming_isodiametric_fin_fun`.
  - Section 1, lines 213–214 (sharpness of `\label{main_thm}` via $\mathcal{F}_1$ and
    $\mathcal{F}_2$): `Submodule.qHammingBall`, `Submodule.subspaceDiam_qHammingBall_eq`,
    `Submodule.qHammingGraph_setDiam_qHammingBall_eq`, `Submodule.natCard_qHammingBall`,
    `Submodule.qHammingOddBall`, `Submodule.subspaceDiam_qHammingOddBall_eq`,
    `Submodule.qHammingGraph_setDiam_qHammingOddBall_eq`, `Submodule.natCard_qHammingOddBall`,
    `Submodule.isGreatest_natCard_of_subspaceDiam_le_even`,
    `Submodule.isGreatest_natCard_of_subspaceDiam_le_odd`.
  - Section 1, lines 216–217 (open conjecture for $n > d$, bridging $d + 2 \le n \le 2d$):
    `Submodule.QHammingIsodiametricAt`, `Submodule.QHammingIsodiametricConjecture`,
    `Submodule.qHammingIsodiametricAt_of_eq_succ_or_two_mul_lt`,
    `Submodule.qHammingIsodiametricAt_of_le_one`.

-/

@[expose] public section

namespace Papers.arxiv_2503_19239

/-! ### 1. Graph-Metric Diameter Bridge and Main Isodiametric Inequality -/

namespace SimpleGraph

open _root_.SimpleGraph

/-- Over a finite division ring $F$ and a finite-dimensional left $F$-vector space $V$, the graph
diameter of any family $\mathcal{F}$ of subspaces in `SimpleGraph.qHammingGraph F V` equals its
metric diameter `Submodule.subspaceDiam ℱ`. -/
theorem qHammingGraph_setDiam_eq_subspaceDiam {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ℱ : Set (Submodule F V)) :
    setDiam (qHammingGraph F V) ℱ = Submodule.subspaceDiam ℱ := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  apply le_antisymm
  · refine (setDiam_le_iff ℱ.toFinite).mpr fun A hA B hB ↦ ?_
    rw [dist_qHammingGraph]
    exact Submodule.subspaceDist_le_subspaceDiam hA hB
  · refine Submodule.subspaceDiam_le_iff.mpr fun A hA B hB ↦ ?_
    rw [← dist_qHammingGraph]
    exact dist_le_setDiam ℱ.toFinite hA hB

end SimpleGraph

namespace Submodule

open _root_.Submodule

section MainMetricTheorems

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Isodiametric Inequality for Vector Spaces (even diameter)**: over a finite field $F$ of
cardinality $q = |F|$, if $\dim_F V = 2t + 1$ or $4t < \dim_F V$ and a family $\mathcal{F}$ of
subspaces of $V$ satisfies $\mathrm{diam}(\mathcal{F}) \le 2t$, then
$|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q$. -/
theorem isodiametric_even {t : ℕ}
    (hn : Module.finrank F V = 2 * t + 1 ∨ 4 * t < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 2 * t) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i := by
  rcases hn with hn_eq | hn_gt
  · exact card_le_of_finrank_eq_succ_even hn_eq hdiam
  · rcases t with _ | _ | t
    · simpa using card_le_of_subspaceDiam_le_zero hdiam
    · rw [Finset.sum_range_succ, Finset.sum_range_one, qBinom_zero_right]
      exact card_le_of_subspaceDiam_le_two (by omega) hdiam
    · exact card_le_of_finrank_gt_two_mul_ge_four_even (by omega) hn_gt hdiam

/-- **Isodiametric Inequality for Vector Spaces (odd diameter)**: over a finite field $F$ of
cardinality $q = |F|$, if $\dim_F V = 2t + 2$ or $4t + 2 < \dim_F V$ and a family $\mathcal{F}$ of
subspaces of $V$ satisfies $\mathrm{diam}(\mathcal{F}) \le 2t + 1$, then
$|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q + \binom{\dim_F V - 1}{t}_q$. -/
theorem isodiametric_odd {t : ℕ}
    (hn : Module.finrank F V = 2 * t + 2 ∨ 4 * t + 2 < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 2 * t + 1) :
    Nat.card ℱ ≤
      (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
        qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  rcases hn with hn_eq | hn_gt
  · exact card_le_of_finrank_eq_succ_odd hn_eq hdiam
  · rcases t with _ | _ | t
    · simpa using card_le_of_subspaceDiam_le_one hdiam
    · rw [Finset.sum_range_succ, Finset.sum_range_one, qBinom_zero_right]
      exact card_le_of_subspaceDiam_le_three (by omega) hdiam
    · exact card_le_of_finrank_gt_two_mul_ge_four_odd (by omega) hn_gt hdiam

/-- **Isodiametric Inequality for Vector Spaces**: over a finite field $F$ of cardinality $q = |F|$,
if $\dim_F V = d + 1$ or $2d < \dim_F V$ and a family $\mathcal{F}$ of subspaces of $V$ satisfies
$\mathrm{diam}(\mathcal{F}) \le d$, then $|\mathcal{F}|$ is bounded by
$\sum_{i = 0}^{\lfloor d / 2 \rfloor} \binom{\dim_F V}{i}_q$ when $d$ is even and by
$\sum_{i = 0}^{\lfloor d / 2 \rfloor} \binom{\dim_F V}{i}_q +
\binom{\dim_F V - 1}{\lfloor d / 2 \rfloor}_q$ when $d$ is odd. -/
theorem isodiametric {d : ℕ}
    (hn : Module.finrank F V = d + 1 ∨ 2 * d < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ d) :
    Nat.card ℱ ≤
      if Even d then
        ∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i
      else
        (∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
          qBinom (Nat.card F) (Module.finrank F V - 1) (d / 2) := by
  rcases Nat.even_or_odd d with heven | hodd
  · obtain ⟨t, rfl⟩ := heven
    have h2t : t + t = 2 * t := by omega
    have hev : Even (t + t) := ⟨t, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [h2t, show 2 * t / 2 = t by omega]
    exact isodiametric_even (by omega) (by rwa [h2t] at hdiam)
  · obtain ⟨t, rfl⟩ := hodd
    have hnot : ¬ Even (2 * t + 1) := by
      rintro ⟨k, hk⟩
      omega
    simp only [hnot, ↓reduceIte]
    rw [show (2 * t + 1) / 2 = t by omega]
    exact isodiametric_odd (by omega) hdiam

end MainMetricTheorems

end Submodule

namespace SimpleGraph

open _root_.SimpleGraph

section MainGraphTheorems

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Isodiametric Inequality on $q$-Hamming Graphs (even diameter)**: over a finite field $F$ of
cardinality $q = |F|$, if $\dim_F V = 2t + 1$ or $4t < \dim_F V$ and a subset $\mathcal{F}$ of
vertices in `SimpleGraph.qHammingGraph F V` has graph diameter at most $2t$, then
$|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q$. -/
theorem qHamming_isodiametric_even {t : ℕ}
    (hn : Module.finrank F V = 2 * t + 1 ∨ 4 * t < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : setDiam (qHammingGraph F V) ℱ ≤ 2 * t) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i := by
  rw [qHammingGraph_setDiam_eq_subspaceDiam] at hdiam
  exact Submodule.isodiametric_even hn hdiam

/-- **Isodiametric Inequality on $q$-Hamming Graphs (odd diameter)**: over a finite field $F$ of
cardinality $q = |F|$, if $\dim_F V = 2t + 2$ or $4t + 2 < \dim_F V$ and a subset $\mathcal{F}$ of
vertices in `SimpleGraph.qHammingGraph F V` has graph diameter at most $2t + 1$, then
$|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q + \binom{\dim_F V - 1}{t}_q$. -/
theorem qHamming_isodiametric_odd {t : ℕ}
    (hn : Module.finrank F V = 2 * t + 2 ∨ 4 * t + 2 < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : setDiam (qHammingGraph F V) ℱ ≤ 2 * t + 1) :
    Nat.card ℱ ≤
      (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
        qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  rw [qHammingGraph_setDiam_eq_subspaceDiam] at hdiam
  exact Submodule.isodiametric_odd hn hdiam

/-- **Isodiametric Inequality on $q$-Hamming Graphs**: over a finite field $F$ of cardinality
$q = |F|$, if $\dim_F V = d + 1$ or $2d < \dim_F V$ and a subset $\mathcal{F}$ of vertices in
`SimpleGraph.qHammingGraph F V` has graph diameter at most $d$, then $|\mathcal{F}|$ is bounded by
$\sum_{i = 0}^{\lfloor d / 2 \rfloor} \binom{\dim_F V}{i}_q$ when $d$ is even and by
$\sum_{i = 0}^{\lfloor d / 2 \rfloor} \binom{\dim_F V}{i}_q +
\binom{\dim_F V - 1}{\lfloor d / 2 \rfloor}_q$ when $d$ is odd. -/
theorem qHamming_isodiametric {d : ℕ}
    (hn : Module.finrank F V = d + 1 ∨ 2 * d < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : setDiam (qHammingGraph F V) ℱ ≤ d) :
    Nat.card ℱ ≤
      if Even d then
        ∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i
      else
        (∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
          qBinom (Nat.card F) (Module.finrank F V - 1) (d / 2) := by
  rw [qHammingGraph_setDiam_eq_subspaceDiam] at hdiam
  exact Submodule.isodiametric hn hdiam

end MainGraphTheorems

/-- Coordinate specialization of the $q$-Hamming graph isodiametric inequality on $F^n$
(`Fin n → F`) over a finite field $F$: if $n = d + 1$ or $2d < n$ and $\mathcal{F}$ has diameter at
most $d$ in `SimpleGraph.qHammingGraph F (Fin n → F)`, then $|\mathcal{F}|$ satisfies the Gaussian
$q$-Hamming ball bound. -/
theorem qHamming_isodiametric_fin_fun {F : Type*} [Field F] [Finite F] {n d : ℕ}
    (hn : n = d + 1 ∨ 2 * d < n) {ℱ : Set (Submodule F (Fin n → F))}
    (hdiam : setDiam (qHammingGraph F (Fin n → F)) ℱ ≤ d) :
    Nat.card ℱ ≤
      if Even d then
        ∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) n i
      else
        (∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) n i) +
          qBinom (Nat.card F) (n - 1) (d / 2) := by
  simpa [Module.finrank_fin_fun] using
    qHamming_isodiametric (F := F) (V := Fin n → F) (by simpa [Module.finrank_fin_fun] using hn)
      hdiam

/-! ### 2. Binary Kleitman Optimality Constructions -/

section BinaryKleitmanOptimality

private lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hdisj : Disjoint (symmDiff A B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_symmDiff] at hx1
    rw [Finset.mem_inter] at hx2
    tauto
  have hunion : symmDiff A B ∪ A ∩ B = A ∪ B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have h1 : (symmDiff A B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2 := Finset.card_union_add_card_inter A B
  omega

/-- The binary Hamming ball $\bigcup_{i = 0}^t \binom{[n]}{i}$ of radius $t$ in $2^{[n]}$
(`Finset (Fin n)`), consisting of all subsets of cardinality at most $t$. -/
def finsetHammingBall (n t : ℕ) : Set (Finset (Fin n)) :=
  {A | A.card ≤ t}

/-- Definitional expansion of `SimpleGraph.finsetHammingBall`. -/
theorem finsetHammingBall_def (n t : ℕ) :
    finsetHammingBall n t = {A | A.card ≤ t} :=
  rfl

/-- Membership characterization of `SimpleGraph.finsetHammingBall`. -/
@[simp, grind =]
theorem mem_finsetHammingBall_iff {n t : ℕ} {A : Finset (Fin n)} :
    A ∈ finsetHammingBall n t ↔ A.card ≤ t :=
  Iff.rfl

/-- The binary Hamming ball `SimpleGraph.finsetHammingBall n t` has graph diameter at most $2t$ in
`SimpleGraph.finsetHammingGraph n`. -/
theorem setDiam_finsetHammingBall_le (n t : ℕ) :
    setDiam (finsetHammingGraph n) (finsetHammingBall n t) ≤ 2 * t := by
  refine (setDiam_le_iff (finsetHammingBall n t).toFinite).mpr fun A hA B hB ↦ ?_
  rw [mem_finsetHammingBall_iff] at hA hB
  rw [dist_finsetHammingGraph]
  have h := card_symmDiff_add_two_mul_inter A B
  omega

/-- When $2t \le n$, the binary Hamming ball `SimpleGraph.finsetHammingBall n t` has exact graph
diameter $2t$ in `SimpleGraph.finsetHammingGraph n`. -/
theorem setDiam_finsetHammingBall_eq {n t : ℕ} (hn : 2 * t ≤ n) :
    setDiam (finsetHammingGraph n) (finsetHammingBall n t) = 2 * t := by
  apply le_antisymm (setDiam_finsetHammingBall_le n t)
  let A : Finset (Fin n) := Finset.univ.map
    ⟨fun i : Fin t ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let B : Finset (Fin n) := Finset.univ.map
    ⟨fun i : Fin t ↦ ⟨t + i.1, by omega⟩,
      fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hA_card : A.card = t := by simp [A]
  have hB_card : B.card = t := by simp [B]
  have hAB_inter : A ∩ B = ∅ := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.1 = x.1 := congr_arg Fin.val hi
    have hj' : t + j.1 = x.1 := congr_arg Fin.val hj
    omega
  have hdist : (finsetHammingGraph n).dist A B = 2 * t := by
    rw [dist_finsetHammingGraph]
    have h := card_symmDiff_add_two_mul_inter A B
    rw [hAB_inter, Finset.card_empty, hA_card, hB_card] at h
    omega
  rw [← hdist]
  exact dist_le_setDiam (finsetHammingBall n t).toFinite
    (mem_finsetHammingBall_iff.mpr hA_card.le) (mem_finsetHammingBall_iff.mpr hB_card.le)

/-- The cardinality of `SimpleGraph.finsetHammingBall n t` equals
$\sum_{i = 0}^t \binom{n}{i}$. -/
theorem natCard_finsetHammingBall (n t : ℕ) :
    Nat.card (finsetHammingBall n t) = ∑ i ∈ Finset.range (t + 1), n.choose i := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart :
      Finset.univ.filter (fun A : Finset (Fin n) ↦ A ∈ finsetHammingBall n t) =
        (Finset.range (t + 1)).biUnion
          (fun i ↦ (Finset.univ : Finset (Fin n)).powersetCard i) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_finsetHammingBall_iff,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨A.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨i, hi, hcard⟩ ↦ by omega⟩
  have hdisj :
      (↑(Finset.range (t + 1)) : Set ℕ).PairwiseDisjoint
        (fun i ↦ (Finset.univ : Finset (Fin n)).powersetCard i) := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr fun A hAi hAj ↦ ?_
    rw [Finset.mem_powersetCard] at hAi hAj
    exact hne (hAi.2.symm.trans hAj.2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The extremal odd-diameter binary family
$\bigcup_{i = 0}^t \binom{[n]}{i} \cup \{A \in \binom{[n]}{t + 1} \mid x \in A\}$ in $2^{[n]}$. -/
def finsetHammingOddBall (n t : ℕ) (x : Fin n) : Set (Finset (Fin n)) :=
  finsetHammingBall n t ∪ {A | A.card = t + 1 ∧ x ∈ A}

/-- Definitional expansion of `SimpleGraph.finsetHammingOddBall`. -/
theorem finsetHammingOddBall_def (n t : ℕ) (x : Fin n) :
    finsetHammingOddBall n t x = finsetHammingBall n t ∪ {A | A.card = t + 1 ∧ x ∈ A} :=
  rfl

/-- Membership characterization of `SimpleGraph.finsetHammingOddBall`. -/
@[simp, grind =]
theorem mem_finsetHammingOddBall_iff {n t : ℕ} {x : Fin n} {A : Finset (Fin n)} :
    A ∈ finsetHammingOddBall n t x ↔ A.card ≤ t ∨ (A.card = t + 1 ∧ x ∈ A) :=
  Iff.rfl

/-- The family `SimpleGraph.finsetHammingOddBall n t x` has graph diameter at most $2t + 1$ in
`SimpleGraph.finsetHammingGraph n`. -/
theorem setDiam_finsetHammingOddBall_le (n t : ℕ) (x : Fin n) :
    setDiam (finsetHammingGraph n) (finsetHammingOddBall n t x) ≤ 2 * t + 1 := by
  refine (setDiam_le_iff (finsetHammingOddBall n t x).toFinite).mpr fun A hA B hB ↦ ?_
  rw [mem_finsetHammingOddBall_iff] at hA hB
  rw [dist_finsetHammingGraph]
  have h := card_symmDiff_add_two_mul_inter A B
  rcases hA with hA_le | ⟨hA_eq, hxA⟩ <;> rcases hB with hB_le | ⟨hB_eq, hxB⟩
  · omega
  · omega
  · omega
  · have hinter : 1 ≤ (A ∩ B).card :=
      Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
    omega

/-- When $2t + 1 \le n$, the family `SimpleGraph.finsetHammingOddBall n t x` has exact graph
diameter $2t + 1$ in `SimpleGraph.finsetHammingGraph n`. -/
theorem setDiam_finsetHammingOddBall_eq {n t : ℕ} (hn : 2 * t + 1 ≤ n) (x : Fin n) :
    setDiam (finsetHammingGraph n) (finsetHammingOddBall n t x) = 2 * t + 1 := by
  apply le_antisymm (setDiam_finsetHammingOddBall_le n t x)
  have hcard_erase : Fintype.card ↥(Finset.univ.erase x) = n - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_fin]
  let e : Fin (n - 1) ≃ ↥(Finset.univ.erase x) :=
    (finCongr hcard_erase).symm.trans (Fintype.equivFin ↥(Finset.univ.erase x)).symm
  let f : Fin (n - 1) ↪ Fin n :=
    ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hfx : ∀ i : Fin (n - 1), f i ≠ x := fun i ↦ (Finset.mem_erase.mp (e i).2).1
  let A : Finset (Fin n) := Finset.univ.map
    ⟨fun i : Fin t ↦ f ⟨i.1, by omega⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (f.injective h))⟩
  let C : Finset (Fin n) := Finset.univ.map
    ⟨fun i : Fin t ↦ f ⟨t + i.1, by omega⟩,
      fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (f.injective h); omega)⟩
  let B : Finset (Fin n) := insert x C
  have hxC : x ∉ C := by
    simp only [C, Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    exact hfx _ hi
  have hA_card : A.card = t := by simp [A]
  have hB_card : B.card = t + 1 := by
    rw [Finset.card_insert_of_notMem hxC]
    simp [C]
  have hAB_inter : A ∩ B = ∅ := by
    ext y
    simp only [A, B, C, Finset.mem_inter, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨i, rfl⟩ (hxeq | ⟨j, hj⟩)
    · exact hfx _ hxeq
    · have hij := Fin.mk.inj (f.injective hj)
      omega
  have hdist : (finsetHammingGraph n).dist A B = 2 * t + 1 := by
    rw [dist_finsetHammingGraph]
    have h := card_symmDiff_add_two_mul_inter A B
    rw [hAB_inter, Finset.card_empty, hA_card, hB_card] at h
    omega
  rw [← hdist]
  exact dist_le_setDiam (finsetHammingOddBall n t x).toFinite
    (mem_finsetHammingOddBall_iff.mpr (Or.inl hA_card.le))
    (mem_finsetHammingOddBall_iff.mpr (Or.inr ⟨hB_card, Finset.mem_insert_self x C⟩))

/-- The cardinality of `SimpleGraph.finsetHammingOddBall n t x` equals
$\sum_{i = 0}^t \binom{n}{i} + \binom{n - 1}{t}$. -/
theorem natCard_finsetHammingOddBall (n t : ℕ) (x : Fin n) :
    Nat.card (finsetHammingOddBall n t x) =
      (∑ i ∈ Finset.range (t + 1), n.choose i) + (n - 1).choose t := by
  classical
  let S : Set (Finset (Fin n)) := {A | A.card = t + 1 ∧ x ∈ A}
  have hdisj : Disjoint (finsetHammingBall n t) S := by
    rw [Set.disjoint_left]
    intro A hA hAS
    rw [mem_finsetHammingBall_iff] at hA
    have hcard : A.card = t + 1 := hAS.1
    omega
  have hunion : Nat.card (finsetHammingOddBall n t x) =
      Nat.card (finsetHammingBall n t) + Nat.card S := by
    rw [finsetHammingOddBall_def, Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum]
  have hS : Nat.card S = (n - 1).choose t := by
    have hbij : Nat.card S = Nat.card ↥((Finset.univ.erase x).powersetCard t) := by
      refine Nat.card_congr
        { toFun := fun A ↦ ⟨A.1.erase x, Finset.mem_powersetCard.mpr
            ⟨fun y hy ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩,
              by rw [Finset.card_erase_of_mem A.2.2, A.2.1]; omega⟩⟩
          invFun := fun B ↦ ⟨insert x B.1, by
            have hB := Finset.mem_powersetCard.mp B.2
            have hxB : x ∉ B.1 := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
            exact ⟨by rw [Finset.card_insert_of_notMem hxB, hB.2], Finset.mem_insert_self x B.1⟩⟩
          left_inv := fun A ↦ Subtype.ext (Finset.insert_erase A.2.2)
          right_inv := fun B ↦ Subtype.ext (by
            have hB := Finset.mem_powersetCard.mp B.2
            have hxB : x ∉ B.1 := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
            exact Finset.erase_insert hxB) }
    rw [hbij, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  rw [hunion, natCard_finsetHammingBall, hS]

/-- Sharpness of Kleitman's even-diameter bound on `SimpleGraph.finsetHammingGraph n`: when
$2t < n$, the maximum cardinality of a family $\mathcal{F} \subseteq 2^{[n]}$ of diameter at most
$2t$ is $\sum_{i = 0}^t \binom{n}{i}$. -/
theorem isGreatest_natCard_of_finsetHammingGraph_setDiam_le_even {n t : ℕ} (hn : 2 * t < n) :
    IsGreatest
      {c : ℕ | ∃ ℱ : Set (Finset (Fin n)),
        setDiam (finsetHammingGraph n) ℱ ≤ 2 * t ∧ Nat.card ℱ = c}
      (∑ i ∈ Finset.range (t + 1), n.choose i) := by
  refine ⟨⟨finsetHammingBall n t, setDiam_finsetHammingBall_le n t,
    natCard_finsetHammingBall n t⟩, ?_⟩
  rintro _ ⟨_, hdiam, rfl⟩
  exact kleitman_isodiametric_even hn hdiam

/-- Sharpness of Kleitman's odd-diameter bound on `SimpleGraph.finsetHammingGraph n`: when
$2t + 1 < n$, the maximum cardinality of a family $\mathcal{F} \subseteq 2^{[n]}$ of diameter at
most $2t + 1$ is $\sum_{i = 0}^t \binom{n}{i} + \binom{n - 1}{t}$. -/
theorem isGreatest_natCard_of_finsetHammingGraph_setDiam_le_odd {n t : ℕ} (hn : 2 * t + 1 < n) :
    IsGreatest
      {c : ℕ | ∃ ℱ : Set (Finset (Fin n)),
        setDiam (finsetHammingGraph n) ℱ ≤ 2 * t + 1 ∧ Nat.card ℱ = c}
      ((∑ i ∈ Finset.range (t + 1), n.choose i) + (n - 1).choose t) := by
  refine ⟨⟨finsetHammingOddBall n t ⟨0, by omega⟩,
    setDiam_finsetHammingOddBall_le n t ⟨0, by omega⟩,
    natCard_finsetHammingOddBall n t ⟨0, by omega⟩⟩, ?_⟩
  rintro _ ⟨_, hdiam, rfl⟩
  exact kleitman_isodiametric_odd hn hdiam

end BinaryKleitmanOptimality

end SimpleGraph

/-! ### 3. Vector-Space $q$-Hamming Optimality Constructions -/

namespace Submodule

open _root_.Submodule

section QHammingBallsDefs

/-- The $q$-Hamming ball $\mathcal{F}_1 = \bigcup_{k = 0}^t \mathcal{V}(k)$ of radius $t$,
consisting of all $F$-subspaces of $V$ of `finrank` at most $t$. -/
def qHammingBall (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (t : ℕ) :
    Set (Submodule F V) :=
  {A : Submodule F V | Module.finrank F A ≤ t}

/-- Definitional expansion of `Submodule.qHammingBall`. -/
theorem qHammingBall_def (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (t : ℕ) :
    qHammingBall F V t = {A : Submodule F V | Module.finrank F A ≤ t} :=
  rfl

/-- Membership characterization of `Submodule.qHammingBall`. -/
@[simp, grind =]
theorem mem_qHammingBall_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {t : ℕ} {A : Submodule F V} :
    A ∈ qHammingBall F V t ↔ Module.finrank F A ≤ t :=
  Iff.rfl

/-- The extremal odd-diameter subspace family
$\mathcal{F}_2 = \mathcal{F}_1 \cup \{A \in \mathcal{V}(t + 1) \mid x \in A\}$, consisting of all
$F$-subspaces of `finrank` at most $t$ together with all $(t + 1)$-dimensional $F$-subspaces
containing $x$. -/
def qHammingOddBall (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V] [Module F V]
    (t : ℕ) (x : V) : Set (Submodule F V) :=
  qHammingBall F V t ∪ {A : Submodule F V | Module.finrank F A = t + 1 ∧ x ∈ A}

/-- Definitional expansion of `Submodule.qHammingOddBall`. -/
theorem qHammingOddBall_def (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V] [Module F V]
    (t : ℕ) (x : V) :
    qHammingOddBall F t x =
      qHammingBall F V t ∪ {A : Submodule F V | Module.finrank F A = t + 1 ∧ x ∈ A} :=
  rfl

/-- Membership characterization of `Submodule.qHammingOddBall`. -/
@[simp, grind =]
theorem mem_qHammingOddBall_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {t : ℕ} {x : V} {A : Submodule F V} :
    A ∈ qHammingOddBall F t x ↔
      Module.finrank F A ≤ t ∨ (Module.finrank F A = t + 1 ∧ x ∈ A) :=
  Iff.rfl

end QHammingBallsDefs

section QHammingBallsDiam

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- In any finite-dimensional left vector space $V$ over a division ring $F$, the $q$-Hamming ball
`Submodule.qHammingBall F V t` has subspace diameter at most $2t$. -/
theorem subspaceDiam_qHammingBall_le (t : ℕ) :
    subspaceDiam (qHammingBall F V t) ≤ 2 * t := by
  refine subspaceDiam_le_iff.mpr fun A hA B hB ↦ ?_
  rw [mem_qHammingBall_iff] at hA hB
  have hgrass := subspaceDist_add_two_mul_inf A B
  omega

/-- In any finite-dimensional left vector space $V$ over a division ring $F$, when
$2t \le \dim_F V$, the $q$-Hamming ball `Submodule.qHammingBall F V t` has exact subspace diameter
$2t$. -/
theorem subspaceDiam_qHammingBall_eq {t : ℕ} (hn : 2 * t ≤ Module.finrank F V) :
    subspaceDiam (qHammingBall F V t) = 2 * t := by
  apply le_antisymm (subspaceDiam_qHammingBall_le t)
  obtain ⟨A, -, hA_dim⟩ := exists_le_and_finrank_eq (⊤ : Submodule F V) (h := t)
    (by rw [finrank_top]; omega)
  obtain ⟨B, hB_dim, hBA_inf⟩ := exists_finrank_eq_add_and_inf_eq A ⊥ bot_le (d := t)
    (by rw [hA_dim]; omega)
  rw [finrank_bot, zero_add] at hB_dim
  have hAB_inf : Module.finrank F ↥(A ⊓ B) = 0 := by
    rw [inf_comm, hBA_inf, finrank_bot]
  have hdist : subspaceDist A B = 2 * t := by
    have hgrass := subspaceDist_add_two_mul_inf A B
    rw [hA_dim, hB_dim, hAB_inf] at hgrass
    omega
  rw [← hdist]
  exact subspaceDist_le_subspaceDiam
    (mem_qHammingBall_iff.mpr hA_dim.le) (mem_qHammingBall_iff.mpr hB_dim.le)

/-- In any finite-dimensional left vector space $V$ over a division ring $F$, for any nonzero
vector $x \ne 0$, the family `Submodule.qHammingOddBall F t x` has subspace diameter at most
$2t + 1$. -/
theorem subspaceDiam_qHammingOddBall_le {t : ℕ} {x : V} (hx : x ≠ 0) :
    subspaceDiam (qHammingOddBall F t x) ≤ 2 * t + 1 := by
  refine subspaceDiam_le_iff.mpr fun A hA B hB ↦ ?_
  rw [mem_qHammingOddBall_iff] at hA hB
  have hgrass := subspaceDist_add_two_mul_inf A B
  rcases hA with hA_le | ⟨hA_eq, hxA⟩ <;> rcases hB with hB_le | ⟨hB_eq, hxB⟩
  · omega
  · omega
  · omega
  · have hspan : (F ∙ x) ≤ A ⊓ B :=
      le_inf ((span_singleton_le_iff_mem x A).mpr hxA) ((span_singleton_le_iff_mem x B).mpr hxB)
    have h1 : 1 ≤ Module.finrank F ↥(A ⊓ B) := by
      have hfx : Module.finrank F ↥(F ∙ x) = 1 := finrank_span_singleton hx
      exact hfx ▸ finrank_mono hspan
    omega

/-- In any finite-dimensional left vector space $V$ over a division ring $F$, for any nonzero
vector $x \ne 0$ and $2t + 1 \le \dim_F V$, the family `Submodule.qHammingOddBall F t x` has exact
subspace diameter $2t + 1$. -/
theorem subspaceDiam_qHammingOddBall_eq {t : ℕ} {x : V} (hx : x ≠ 0)
    (hn : 2 * t + 1 ≤ Module.finrank F V) :
    subspaceDiam (qHammingOddBall F t x) = 2 * t + 1 := by
  apply le_antisymm (subspaceDiam_qHammingOddBall_le hx)
  let L : Submodule F V := F ∙ x
  have hL_dim : Module.finrank F L = 1 := finrank_span_singleton hx
  obtain ⟨A, hA_dim, hAL_inf⟩ := exists_finrank_eq_add_and_inf_eq L L le_rfl (d := t)
    (by rw [hL_dim]; omega)
  rw [hL_dim, add_comm] at hA_dim
  have hxA : x ∈ A := (inf_eq_right.mp hAL_inf) (mem_span_singleton_self x)
  obtain ⟨B, hB_dim, hBA_inf⟩ := exists_finrank_eq_add_and_inf_eq A ⊥ bot_le (d := t)
    (by rw [hA_dim]; omega)
  rw [finrank_bot, zero_add] at hB_dim
  have hAB_inf : Module.finrank F ↥(A ⊓ B) = 0 := by
    rw [inf_comm, hBA_inf, finrank_bot]
  have hdist : subspaceDist A B = 2 * t + 1 := by
    have hgrass := subspaceDist_add_two_mul_inf A B
    rw [hA_dim, hB_dim, hAB_inf] at hgrass
    omega
  rw [← hdist]
  exact subspaceDist_le_subspaceDiam
    (mem_qHammingOddBall_iff.mpr (Or.inr ⟨hA_dim, hxA⟩))
    (mem_qHammingOddBall_iff.mpr (Or.inl hB_dim.le))

end QHammingBallsDiam

section QHammingBallsFinite

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Over a finite division ring $F$, when $2t \le \dim_F V$, the $q$-Hamming ball
`Submodule.qHammingBall F V t` has exact graph diameter $2t$ in `SimpleGraph.qHammingGraph F V`. -/
theorem qHammingGraph_setDiam_qHammingBall_eq {t : ℕ} (hn : 2 * t ≤ Module.finrank F V) :
    SimpleGraph.setDiam (SimpleGraph.qHammingGraph F V) (qHammingBall F V t) = 2 * t := by
  rw [SimpleGraph.qHammingGraph_setDiam_eq_subspaceDiam, subspaceDiam_qHammingBall_eq hn]

/-- Over a finite division ring $F$ of cardinality $q = |F|$, when $t \le \dim_F V$, the
cardinality of `Submodule.qHammingBall F V t` is $\sum_{i = 0}^t \binom{\dim_F V}{i}_q$. -/
theorem natCard_qHammingBall {t : ℕ} (ht : t ≤ Module.finrank F V) :
    Nat.card (qHammingBall F V t) =
      ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i := by
  rw [natCard_eq_sum_dimSlice]
  have hsub : Finset.range (t + 1) ⊆ Finset.range (Module.finrank F V + 1) :=
    Finset.range_mono (Nat.succ_le_succ ht)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have heq : dimSlice (qHammingBall F V t) i = {A : Submodule F V | Module.finrank F A = i} := by
      ext A
      simp only [mem_dimSlice_iff, mem_qHammingBall_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le.trans hit, h⟩⟩
    rw [heq]
    exact natCard_finrank_eq i
  · intro i _ hi_not
    have hti : t < i := by
      rw [Finset.mem_range] at hi_not
      omega
    have hemp : dimSlice (qHammingBall F V t) i = ∅ := by
      ext A
      simp only [mem_dimSlice_iff, mem_qHammingBall_iff, Set.mem_empty_iff_false, iff_false]
      omega
    simp [hemp]

/-- Over a finite division ring $F$, for any nonzero vector $x \ne 0$ and $2t + 1 \le \dim_F V$,
`Submodule.qHammingOddBall F t x` has exact graph diameter $2t + 1$ in
`SimpleGraph.qHammingGraph F V`. -/
theorem qHammingGraph_setDiam_qHammingOddBall_eq {t : ℕ} {x : V} (hx : x ≠ 0)
    (hn : 2 * t + 1 ≤ Module.finrank F V) :
    SimpleGraph.setDiam (SimpleGraph.qHammingGraph F V) (qHammingOddBall F t x) = 2 * t + 1 := by
  rw [SimpleGraph.qHammingGraph_setDiam_eq_subspaceDiam, subspaceDiam_qHammingOddBall_eq hx hn]

/-- Over a finite division ring $F$ of cardinality $q = |F|$, for any nonzero vector $x \ne 0$ and
$t + 1 \le \dim_F V$, the cardinality of `Submodule.qHammingOddBall F t x` equals
$\sum_{i = 0}^t \binom{\dim_F V}{i}_q + \binom{\dim_F V - 1}{t}_q$. -/
theorem natCard_qHammingOddBall {t : ℕ} {x : V} (hx : x ≠ 0)
    (ht : t + 1 ≤ Module.finrank F V) :
    Nat.card (qHammingOddBall F t x) =
      (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
        qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let S : Set (Submodule F V) := {A : Submodule F V | Module.finrank F A = t + 1 ∧ x ∈ A}
  have hdisj : Disjoint (qHammingBall F V t) S := by
    rw [Set.disjoint_left]
    intro A hA hAS
    rw [mem_qHammingBall_iff] at hA
    have hcard : Module.finrank F A = t + 1 := hAS.1
    omega
  have hunion : Nat.card (qHammingOddBall F t x) =
      Nat.card (qHammingBall F V t) + Nat.card S := by
    rw [qHammingOddBall_def, Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum]
  have hfx : Module.finrank F ↥(F ∙ x) = 1 := finrank_span_singleton hx
  have hS : Nat.card S = qBinom (Nat.card F) (Module.finrank F V - 1) t := by
    have hcongr :
        Nat.card S =
          Nat.card {A : Submodule F V //
            (F ∙ x) ≤ A ∧ A ≤ ⊤ ∧ Module.finrank F A = Module.finrank F ↥(F ∙ x) + t} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ ?_)
      simp only [S, Set.mem_ofPred_eq, span_singleton_le_iff_mem, le_top, true_and, hfx]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
    rw [hcongr, natCard_le_and_le_and_finrank_eq (le_top : (F ∙ x) ≤ ⊤) t, finrank_top, hfx]
  rw [hunion, natCard_qHammingBall (Nat.le_of_succ_le ht), hS]

end QHammingBallsFinite

section SharpnessIsGreatest

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Sharpness of the even-diameter isodiametric inequality for subspaces: over a finite field $F$
of cardinality $q = |F|$, when $\dim_F V = 2t + 1$ or $4t < \dim_F V$, the maximum cardinality of a
family $\mathcal{F}$ of subspaces of $V$ with $\mathrm{diam}(\mathcal{F}) \le 2t$ is
$\sum_{i = 0}^t \binom{\dim_F V}{i}_q$. -/
theorem isGreatest_natCard_of_subspaceDiam_le_even {t : ℕ}
    (hn : Module.finrank F V = 2 * t + 1 ∨ 4 * t < Module.finrank F V) :
    IsGreatest
      {c : ℕ | ∃ ℱ : Set (Submodule F V), subspaceDiam ℱ ≤ 2 * t ∧ Nat.card ℱ = c}
      (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) := by
  refine ⟨⟨qHammingBall F V t, subspaceDiam_qHammingBall_le t,
    natCard_qHammingBall (by omega)⟩, ?_⟩
  rintro _ ⟨_, hdiam, rfl⟩
  exact isodiametric_even hn hdiam

/-- Sharpness of the odd-diameter isodiametric inequality for subspaces: over a finite field $F$ of
cardinality $q = |F|$, when $\dim_F V = 2t + 2$ or $4t + 2 < \dim_F V$, the maximum cardinality of
a family $\mathcal{F}$ of subspaces of $V$ with $\mathrm{diam}(\mathcal{F}) \le 2t + 1$ is
$\sum_{i = 0}^t \binom{\dim_F V}{i}_q + \binom{\dim_F V - 1}{t}_q$. -/
theorem isGreatest_natCard_of_subspaceDiam_le_odd {t : ℕ}
    (hn : Module.finrank F V = 2 * t + 2 ∨ 4 * t + 2 < Module.finrank F V) :
    IsGreatest
      {c : ℕ | ∃ ℱ : Set (Submodule F V), subspaceDiam ℱ ≤ 2 * t + 1 ∧ Nat.card ℱ = c}
      ((∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
        qBinom (Nat.card F) (Module.finrank F V - 1) t) := by
  refine ⟨?_, fun _ ⟨_, hdiam, hc⟩ ↦ hc ▸ isodiametric_odd hn hdiam⟩
  have : Nontrivial V := (Module.finrank_pos_iff (R := F)).mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact ⟨qHammingOddBall F t x, subspaceDiam_qHammingOddBall_le hx,
    natCard_qHammingOddBall hx (by omega)⟩

end SharpnessIsGreatest

/-! ### 4. Open Conjecture for $n > d$ -/

section OpenConjecture

/-- Pointwise $q$-Hamming isodiametric inequality predicate for an $F$-vector space $V$ over a
field $F$ at diameter threshold $d$: every family $\mathcal{F}$ of subspaces of $V$ with graph
diameter at most $d$ in `SimpleGraph.qHammingGraph F V` has cardinality bounded by the Gaussian
$q$-Hamming ball formula of diameter $d$. -/
def QHammingIsodiametricAt (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (d : ℕ) : Prop :=
  ∀ ℱ : Set (Submodule F V), SimpleGraph.setDiam (SimpleGraph.qHammingGraph F V) ℱ ≤ d →
    Nat.card ℱ ≤
      if Even d then
        ∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i
      else
        (∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
          qBinom (Nat.card F) (Module.finrank F V - 1) (d / 2)

/-- Definitional expansion of `Submodule.QHammingIsodiametricAt`. -/
theorem qHammingIsodiametricAt_def (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (d : ℕ) :
    QHammingIsodiametricAt F V d ↔
      ∀ ℱ : Set (Submodule F V), SimpleGraph.setDiam (SimpleGraph.qHammingGraph F V) ℱ ≤ d →
        Nat.card ℱ ≤
          if Even d then
            ∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i
          else
            (∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
              qBinom (Nat.card F) (Module.finrank F V - 1) (d / 2) :=
  Iff.rfl

/-- Equivalent metric-space characterization of `Submodule.QHammingIsodiametricAt` over a finite
field $F$ and finite-dimensional $F$-vector space $V$ in terms of `Submodule.subspaceDiam`. -/
theorem qHammingIsodiametricAt_iff_subspaceDiam {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {d : ℕ} :
    QHammingIsodiametricAt F V d ↔
      ∀ ℱ : Set (Submodule F V), subspaceDiam ℱ ≤ d →
        Nat.card ℱ ≤
          if Even d then
            ∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i
          else
            (∑ i ∈ Finset.range (d / 2 + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
              qBinom (Nat.card F) (Module.finrank F V - 1) (d / 2) := by
  rw [qHammingIsodiametricAt_def]
  refine ⟨fun h ℱ hdiam ↦ h ℱ ?_, fun h ℱ hdiam ↦ h ℱ ?_⟩
  · rwa [SimpleGraph.qHammingGraph_setDiam_eq_subspaceDiam]
  · rwa [← SimpleGraph.qHammingGraph_setDiam_eq_subspaceDiam]

/-- Open conjecture of Liao, Liu, and Yan that the $q$-Hamming isodiametric inequality holds for
every finite field $F$ and all $d < n$ on $F^n$ (bridging the open gap $d + 2 \le n \le 2d$). -/
def QHammingIsodiametricConjecture : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n d : ℕ), d < n → QHammingIsodiametricAt F (Fin n → F) d

/-- Definitional expansion of `Submodule.QHammingIsodiametricConjecture`. -/
theorem qHammingIsodiametricConjecture_def :
    QHammingIsodiametricConjecture ↔
      ∀ (F : Type) [Field F] [Finite F] (n d : ℕ), d < n → QHammingIsodiametricAt F (Fin n → F) d :=
  Iff.rfl

/-- Unconditional validity of `Submodule.QHammingIsodiametricAt` whenever
$\dim_F V = d + 1$ or $2d < \dim_F V$. -/
theorem qHammingIsodiametricAt_of_eq_succ_or_two_mul_lt {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {d : ℕ}
    (hn : Module.finrank F V = d + 1 ∨ 2 * d < Module.finrank F V) :
    QHammingIsodiametricAt F V d :=
  fun _ hdiam ↦ SimpleGraph.qHamming_isodiametric hn hdiam

/-- Unconditional validity of `Submodule.QHammingIsodiametricAt` for all $d \le 1$ with
$d < \dim_F V$, since the open gap $d + 2 \le \dim_F V \le 2d$ is empty when $d \le 1$. -/
theorem qHammingIsodiametricAt_of_le_one {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {d : ℕ}
    (hd : d ≤ 1) (hn : d < Module.finrank F V) :
    QHammingIsodiametricAt F V d :=
  qHammingIsodiametricAt_of_eq_succ_or_two_mul_lt (by omega)

end OpenConjecture

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses over $\mathbb{F}_2$ -/

section ConcreteWitnesses

/-- Concrete non-degenerate witness in the large even-diameter regime ($n = 9 > 2 \cdot 4$,
$d = 4$, $t = 2$) over $\mathbb{F}_2$: `Submodule.qHammingBall (ZMod 2) (Fin 9 → ZMod 2) 2` has
exact graph diameter $4 > 0$ in `SimpleGraph.qHammingGraph (ZMod 2) (Fin 9 → ZMod 2)` and attains
the upper bound $\sum_{i = 0}^2 \binom{9}{i}_2 > 1$. -/
theorem exists_qHamming_attained_fin_nine_zmod_two :
    ∃ ℱ : Set (Submodule (ZMod 2) (Fin 9 → ZMod 2)),
      2 * 4 < Module.finrank (ZMod 2) (Fin 9 → ZMod 2) ∧
      SimpleGraph.setDiam (SimpleGraph.qHammingGraph (ZMod 2) (Fin 9 → ZMod 2)) ℱ = 4 ∧
      0 < SimpleGraph.setDiam (SimpleGraph.qHammingGraph (ZMod 2) (Fin 9 → ZMod 2)) ℱ ∧
      Nat.card ℱ = ∑ i ∈ Finset.range 3, qBinom 2 9 i ∧
      1 < Nat.card ℱ := by
  let ℱ := qHammingBall (ZMod 2) (Fin 9 → ZMod 2) 2
  have hfin : Module.finrank (ZMod 2) (Fin 9 → ZMod 2) = 9 := Module.finrank_fin_fun (ZMod 2)
  have hdiam : SimpleGraph.setDiam (SimpleGraph.qHammingGraph (ZMod 2) (Fin 9 → ZMod 2)) ℱ = 4 :=
    qHammingGraph_setDiam_qHammingBall_eq (t := 2) (by omega)
  have hcard : Nat.card ℱ = ∑ i ∈ Finset.range 3, qBinom 2 9 i := by
    simpa [Nat.card_zmod, hfin] using
      natCard_qHammingBall (F := ZMod 2) (V := Fin 9 → ZMod 2) (t := 2) (by omega)
  have hgt1 : 1 < Nat.card ℱ := by
    rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      qBinom_zero_right]
    have hpos : 0 < qBinom 2 9 1 := Nat.qBinom_pos 2 (by omega)
    omega
  exact ⟨ℱ, by omega, hdiam, by omega, hcard, hgt1⟩

/-- Concrete non-degenerate witness in the odd $n = d + 1$ regime ($n = 6 = 5 + 1$, $d = 5$,
$t = 2$) over $\mathbb{F}_2$: `Submodule.qHammingOddBall (ZMod 2) 2 (Pi.single 0 1)` has exact
graph diameter $5 > 0$ in `SimpleGraph.qHammingGraph (ZMod 2) (Fin 6 → ZMod 2)` and attains the
upper bound $\sum_{i = 0}^2 \binom{6}{i}_2 + \binom{5}{2}_2 > 1$. -/
theorem exists_qHamming_odd_attained_fin_six_zmod_two :
    ∃ ℱ : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 5 + 1 ∧
      SimpleGraph.setDiam (SimpleGraph.qHammingGraph (ZMod 2) (Fin 6 → ZMod 2)) ℱ = 5 ∧
      0 < SimpleGraph.setDiam (SimpleGraph.qHammingGraph (ZMod 2) (Fin 6 → ZMod 2)) ℱ ∧
      Nat.card ℱ = (∑ i ∈ Finset.range 3, qBinom 2 6 i) + qBinom 2 5 2 ∧
      1 < Nat.card ℱ := by
  let x : Fin 6 → ZMod 2 := Pi.single 0 1
  have hx : x ≠ 0 := by
    intro h0
    have h1 : x 0 = 0 := congr_fun h0 0
    simp [x] at h1
  let ℱ := qHammingOddBall (ZMod 2) 2 x
  have hfin : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := Module.finrank_fin_fun (ZMod 2)
  have hdiam : SimpleGraph.setDiam (SimpleGraph.qHammingGraph (ZMod 2) (Fin 6 → ZMod 2)) ℱ = 5 :=
    qHammingGraph_setDiam_qHammingOddBall_eq (t := 2) hx (by omega)
  have hcard : Nat.card ℱ = (∑ i ∈ Finset.range 3, qBinom 2 6 i) + qBinom 2 5 2 := by
    simpa [Nat.card_zmod, hfin] using
      natCard_qHammingOddBall (F := ZMod 2) (V := Fin 6 → ZMod 2) (t := 2) hx (by omega)
  have hgt1 : 1 < Nat.card ℱ := by
    rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      qBinom_zero_right]
    have hpos : 0 < qBinom 2 5 2 := Nat.qBinom_pos 2 (by omega)
    omega
  exact ⟨ℱ, by omega, hdiam, by omega, hcard, hgt1⟩

end ConcreteWitnesses

end Submodule

end Papers.arxiv_2503_19239
