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

public import Papers.arxiv_2502_08304.Defs
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.Star
import Papers.arxiv_2502_08304.RegularCompleteSpectra

/-!
# Euler-Sombor Spectra of Cycle and Star Graphs

This module formalizes the adjacency and Euler-Sombor spectra of cycle graphs $C_n$ (with
$n = 2$ counterexamples and repaired characterizations for $n \ge 3$) and star graphs $S_n$ from
Sections 2–3 of Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs*
(`arXiv:2502.08304v1`).

## Main declarations

* **Cycle graphs $C_n$ (Lemma 2.3, Corollary 3.3, and $n = 2$ counterexamples)**:
  `Papers.arxiv_2502_08304.counterexample_lemma_3_cycleGraph_two`,
  `Papers.arxiv_2502_08304.counterexample_lemma_3_order_two_general`,
  `Papers.arxiv_2502_08304.counterexample_cor_7_cycleGraph_two`,
  `Papers.arxiv_2502_08304.roots_charpoly_cycleGraph`,
  `Papers.arxiv_2502_08304.roots_charpoly_cycleGraph_one_to_n`,
  `Papers.arxiv_2502_08304.adjEigenvalues_cycleGraph_exists_perm`,
  `Papers.arxiv_2502_08304.esMatrix_cycleGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_cycleGraph`,
  `Papers.arxiv_2502_08304.roots_charpoly_esMatrix_cycleGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_cycleGraph_exists_perm`.
* **Star graphs $S_n$ (Lemma 2.4, Theorem 3.5)**:
  `Papers.arxiv_2502_08304.roots_charpoly_starGraph_one`,
  `Papers.arxiv_2502_08304.roots_charpoly_starGraph`,
  `Papers.arxiv_2502_08304.adjEigenvalues_starGraph_zero`,
  `Papers.arxiv_2502_08304.adjEigenvalues_starGraph_middle`,
  `Papers.arxiv_2502_08304.adjEigenvalues_starGraph_last`,
  `Papers.arxiv_2502_08304.esMatrix_starGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_starGraph`,
  `Papers.arxiv_2502_08304.roots_charpoly_esMatrix_starGraph_one`,
  `Papers.arxiv_2502_08304.roots_charpoly_esMatrix_starGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_starGraph_zero`,
  `Papers.arxiv_2502_08304.esEigenvalues_starGraph_middle`,
  `Papers.arxiv_2502_08304.esEigenvalues_starGraph_last`.

## Source correspondence

* `main.tex`, Section 2 (lines 107–112, Lemmas 2.3–2.4) and
  Section 3 (lines 135–141 and 151–159, Corollary 3.3 and Theorem 3.5).

## Formalization Notes

* Lemma 2.3 (`main.tex` lines 107–109) and Corollary 3.3 (`main.tex` lines 135–138) omit the
  hypothesis $n \ge 3$ (Lemma 2.3 explicitly writes $n \ge 2$). The $n = 2$ case is refuted in
  `counterexample_lemma_3_cycleGraph_two`, `counterexample_lemma_3_order_two_general`, and
  `counterexample_cor_7_cycleGraph_two`, and the repaired characterizations are proved for all
  $n \ge 3$ (see `README.md#formalization-notes` §1).
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private spectral and isomorphism helpers -/

private lemma multiset_map_fin_cast {m n : ℕ} (h : m = n) (g : Fin m → ℝ) :
    Multiset.map (fun i : Fin n ↦ g (Fin.cast h.symm i)) Finset.univ.val =
      Multiset.map g Finset.univ.val := by
  change Multiset.map (g ∘ Fin.cast h.symm) Finset.univ.val = Multiset.map g Finset.univ.val
  rw [← Multiset.map_map g (Fin.cast h.symm)]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv (finCongr h.symm))

private lemma exists_perm_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℝ}
    (hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, f i = g (σ i) := by
  classical
  have hcard : ∀ y : ℝ, Fintype.card {i : Fin n // f i = y} =
      Fintype.card {j : Fin n // g j = y} := fun y ↦ by
    have hcnt := congrArg (Multiset.count y) hm
    simpa [Fintype.card_subtype, Multiset.count_map, Finset.card_def, Finset.filter_val,
      eq_comm] using hcnt
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofFiberEquiv fun y : ℝ ↦ Fintype.equivOfCardEq (hcard y)
  exact ⟨σ, fun i ↦ (Equiv.ofFiberEquiv_map _ i).symm⟩

private lemma roots_charpoly_esMatrix_eq_map_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ}
    (hc : ∀ i : Fin (Fintype.card V), esEigenvalues G i = c * G.adjEigenvalues i) :
    (esMatrix G).charpoly.roots =
      Multiset.map (fun x ↦ c * x) (G.adjMatrix ℝ).charpoly.roots := by
  rw [roots_charpoly_esMatrix, G.roots_charpoly_adjMatrix_real, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ hc i

private def cycleTwoIsoTop : cycleGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl _
  map_rel_iff' := fun {_ _} ↦ by rw [cycleGraph_two_eq_top]; rfl

private def starGraphIsoCompleteBipartite (n : ℕ) (hn : 1 ≤ n) :
    starGraph (⟨0, hn⟩ : Fin n) ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) where
  toEquiv :=
    { toFun := fun i ↦ if h : i.1 = 0 then .inl 0 else .inr ⟨i.1 - 1, by omega⟩
      invFun := fun x ↦ match x with
        | .inl _ => ⟨0, hn⟩
        | .inr j => ⟨j.1 + 1, by omega⟩
      left_inv := fun i ↦ by
        by_cases h : i.1 = 0 <;> simp [h, Fin.ext_iff]
        omega
      right_inv := fun x ↦ by
        cases x with
        | inl a => simp [Subsingleton.elim a 0]
        | inr j => simp }
  map_rel_iff' := fun {a b} ↦ by
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
      simp [ha, hb, starGraph_adj, Fin.ext_iff]; omega

/-! ### Cycle graphs $C_n$ and $n = 2$ counterexamples (Section 2, Section 3) -/

/-- Counterexample refuting the $n = 2$ case of the cycle-graph adjacency spectrum formula:
at $i = 0$ (and $i = 2$) the trigonometric formula produces $2$, whereas $2$ is not an eigenvalue
of $C_2$ (`cycleGraph 2`). -/
theorem counterexample_lemma_3_cycleGraph_two :
    2 * Real.cos (2 * Real.pi * (0 : ℝ) / 2) = 2 ∧
      (2 : ℝ) ∉ ((cycleGraph 2).adjMatrix ℝ).charpoly.roots ∧
      ∀ i : Fin 2, (cycleGraph 2).adjEigenvalues i ≠ 2 := by
  have hnot : (2 : ℝ) ∉ ((cycleGraph 2).adjMatrix ℝ).charpoly.roots := by
    rw [cycleTwoIsoTop.charpoly_adjMatrix_eq ℝ, roots_charpoly_completeGraph (n := 2) (by decide)]
    norm_num
  refine ⟨by simp, hnot, fun i hi ↦ hnot ?_⟩
  rw [SimpleGraph.roots_charpoly_adjMatrix_real]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), hi⟩

/-- No simple graph on $2$ vertices has $2$ as an adjacency eigenvalue. -/
theorem counterexample_lemma_3_order_two_general :
    ∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj],
      (2 : ℝ) ∉ (G.adjMatrix ℝ).charpoly.roots := by
  intro G _ hmem
  rw [G.roots_charpoly_adjMatrix_real] at hmem
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
  have hsq : G.adjEigenvalues i ^ 2 ≤ ∑ j : Fin (Fintype.card (Fin 2)), G.adjEigenvalues j ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [G.sum_adjEigenvalues_sq_eq_sum_degrees] at hsq
  have hdeg : ∀ v : Fin 2, (G.degree v : ℝ) ≤ 1 := fun v ↦ by
    have hlt := G.degree_lt_card_verts v
    simp only [Fintype.card_fin] at hlt
    exact_mod_cast Nat.lt_succ_iff.mp hlt
  have hsum_le : ∑ v : Fin 2, (G.degree v : ℝ) ≤ 2 := by
    calc ∑ v : Fin 2, (G.degree v : ℝ) ≤ ∑ _v : Fin 2, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = 2 := by norm_num
  rw [hi] at hsq
  linarith

/-- Counterexample refuting the $n = 2$ case of the cycle-graph Euler-Sombor eigenvalue formula:
the formula produces $4\sqrt{3}$, whereas $4\sqrt{3}$ is not an eigenvalue of $ES(C_2)$. -/
theorem counterexample_cor_7_cycleGraph_two :
    4 * Real.sqrt 3 * Real.cos (2 * Real.pi * (0 : ℝ) / 2) = 4 * Real.sqrt 3 ∧
      (4 * Real.sqrt 3 : ℝ) ∉ (esMatrix (cycleGraph 2)).charpoly.roots := by
  refine ⟨by simp, ?_⟩
  have hmat : esMatrix (cycleGraph 2) = esMatrix (⊤ : SimpleGraph (Fin 2)) := by
    rw [← esMatrix_reindex (cycleGraph 2) cycleTwoIsoTop]
    ext i j
    rfl
  rw [hmat, roots_charpoly_esMatrix_completeGraph (n := 2) (by decide)]
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate]
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  rintro (h | ⟨-, h⟩)
  · norm_num at h
  · norm_num at h
    linarith

/-- For $n \ge 3$, the multiset of real adjacency eigenvalues of $C_n$ equals
$\{2 \cos(2 \pi k / n) \mid k \in \mathrm{Fin}\, n\}$. -/
theorem roots_charpoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun k : Fin n ↦ 2 * Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)))
        Finset.univ.val := by
  have hcos : ∀ k : Fin n,
      2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) =
        2 * Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) := by
    intro k
    rw [cycleFourierFreq_apply]
    split_ifs with hk
    · rfl
    · have hk_lt : k.1 < n := k.isLt
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have harg : 2 * Real.pi * ((n - k.1 : ℕ) : ℝ) / (n : ℝ) =
          2 * Real.pi - 2 * Real.pi * (k.1 : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hk_lt.le]
        field_simp [hn_ne]
      rw [harg, Real.cos_two_pi_sub]
  refine Multiset.ext.mpr fun θ ↦ ?_
  rw [← (cycleGraph n).finrank_adjEuclideanEigenspace_eq_count_roots θ,
    finrank_adjEuclideanEigenspace_cycleGraph hn]
  simp only [hcos, Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Shift equivalence indexing the cycle-graph adjacency eigenvalues by $i = 1, \dots, n$. -/
theorem roots_charpoly_cycleGraph_one_to_n {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun k : Fin n ↦ 2 * Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)))
        Finset.univ.val := by
  rw [roots_charpoly_cycleGraph hn]
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  let e : Equiv.Perm (Fin n) := Equiv.addRight (1 : Fin n)
  have hcomp :
      (fun k : Fin n ↦ 2 * Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
        (fun j : Fin n ↦ 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ))) ∘ e := by
    ext k
    have he : (e k).1 = (k.1 + 1) % n := by
      change (k + (1 : Fin n)).1 = (k.1 + 1) % n
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
    dsimp only [Function.comp_apply]
    rw [he]
    by_cases h : k.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h]
    · have hk : k.1 + 1 = n := by
        have := k.isLt
        omega
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [hk, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
      rw [show 2 * Real.pi * (n : ℝ) / (n : ℝ) = 2 * Real.pi by field_simp [hn_ne],
        Real.cos_two_pi]
  rw [hcomp, ← Multiset.map_map]
  congr 1
  simp

/-- For $n \ge 3$, the ordered adjacency eigenvalues of $C_n$ are a permutation of
$2 \cos(2 \pi k / n)$ ($k \in \mathrm{Fin}\, n$). -/
theorem adjEigenvalues_cycleGraph_exists_perm {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      (cycleGraph n).adjEigenvalues (Fin.cast (Fintype.card_fin n).symm i) =
        2 * Real.cos (2 * Real.pi * ((σ i).1 : ℝ) / (n : ℝ)) := by
  let f : Fin n → ℝ :=
    fun i ↦ (cycleGraph n).adjEigenvalues (Fin.cast (Fintype.card_fin n).symm i)
  let g : Fin n → ℝ := fun k ↦ 2 * Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))
  have hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
    dsimp only [f]
    rw [multiset_map_fin_cast (Fintype.card_fin n) (cycleGraph n).adjEigenvalues,
      ← (cycleGraph n).roots_charpoly_adjMatrix_real, roots_charpoly_cycleGraph hn]
  exact exists_perm_of_multiset_map_eq hm

/-- For $n \ge 3$, the Euler-Sombor matrix of $C_n$ equals $(2\sqrt{3}) A(C_n)$. -/
theorem esMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    esMatrix (cycleGraph n) = (2 * Real.sqrt 3) • (cycleGraph n).adjMatrix ℝ := by
  simpa using esMatrix_of_isRegularOfDegree (isRegularOfDegree_cycleGraph hn)

/-- For $n \ge 3$, each Euler-Sombor eigenvalue of $C_n$ equals $2\sqrt{3}$ times the
corresponding adjacency eigenvalue. -/
theorem esEigenvalues_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i : Fin (Fintype.card (Fin n))) :
    esEigenvalues (cycleGraph n) i = 2 * Real.sqrt 3 * (cycleGraph n).adjEigenvalues i :=
  esEigenvalues_of_isRegularOfDegree (isRegularOfDegree_cycleGraph hn) i

/-- For $n \ge 3$, the multiset of Euler-Sombor eigenvalues of $C_n$ equals
$\{4\sqrt{3} \cos(2\pi k / n) \mid k \in \mathrm{Fin}\, n\}$. -/
theorem roots_charpoly_esMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (esMatrix (cycleGraph n)).charpoly.roots =
      Multiset.map (fun k : Fin n ↦
        4 * Real.sqrt 3 * Real.cos (2 * Real.pi * (k.1 : ℝ) / (n : ℝ))) Finset.univ.val := by
  rw [roots_charpoly_esMatrix_eq_map_mul (esEigenvalues_cycleGraph hn),
    roots_charpoly_cycleGraph hn, Multiset.map_map]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  ring

/-- For $n \ge 3$, the ordered Euler-Sombor eigenvalues of $C_n$ are a permutation of
$4\sqrt{3} \cos(2\pi k / n)$ ($k \in \mathrm{Fin}\, n$). -/
theorem esEigenvalues_cycleGraph_exists_perm {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      esEigenvalues (cycleGraph n) (Fin.cast (Fintype.card_fin n).symm i) =
        4 * Real.sqrt 3 * Real.cos (2 * Real.pi * ((σ i).1 : ℝ) / (n : ℝ)) := by
  obtain ⟨σ, hσ⟩ := adjEigenvalues_cycleGraph_exists_perm hn
  refine ⟨σ, fun i ↦ ?_⟩
  rw [esEigenvalues_cycleGraph hn, hσ i]
  ring

/-! ### Star graphs $S_n$ (Section 2, Section 3) -/

/-- For $n = 1$, the star graph $S_1$ has characteristic polynomial root $\{0\}$. -/
theorem roots_charpoly_starGraph_one :
    ((starGraph (0 : Fin 1)).adjMatrix ℝ).charpoly.roots = {0} := by
  have hmat : (starGraph (0 : Fin 1)).adjMatrix ℝ = 0 := by
    ext i j; simp [Subsingleton.elim i j]
  rw [hmat, Matrix.charpoly_zero]
  simp

/-- For $n \ge 2$, the multiset of real adjacency eigenvalues of the star graph $S_n$ consists of
$\sqrt{n - 1}$, $0$ with multiplicity $n - 2$, and $-\sqrt{n - 1}$. -/
theorem roots_charpoly_starGraph {n : ℕ} (hn : 2 ≤ n) :
    ((starGraph (⟨0, by omega⟩ : Fin n)).adjMatrix ℝ).charpoly.roots =
      {Real.sqrt ((n : ℝ) - 1)} + Multiset.replicate (n - 2) 0 +
        {-Real.sqrt ((n : ℝ) - 1)} := by
  classical
  let e := starGraphIsoCompleteBipartite n (by omega)
  rw [e.charpoly_adjMatrix_eq ℝ,
    roots_charpoly_completeBipartiteGraph (m := 1) (n := n - 1) le_rfl (by omega)]
  have hcast : ((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ n)]
  rw [hcast, show 1 + (n - 1) - 2 = n - 2 by omega]

/-- The largest adjacency eigenvalue of $S_n$ ($n \ge 1$) equals $\sqrt{n - 1}$. -/
theorem adjEigenvalues_starGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (⟨0, hn⟩ : Fin n)).adjEigenvalues ⟨0, by simp; omega⟩ =
      Real.sqrt ((n : ℝ) - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hmem : (starGraph (0 : Fin 1)).adjEigenvalues ⟨0, by simp⟩ ∈
        ((starGraph (0 : Fin 1)).adjMatrix ℝ).charpoly.roots := by
      rw [SimpleGraph.roots_charpoly_adjMatrix_real]
      exact Multiset.mem_map.mpr ⟨⟨0, by simp⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [roots_charpoly_starGraph_one, Multiset.mem_singleton] at hmem
    simpa [show (⟨0, Nat.one_pos⟩ : Fin 1) = 0 from rfl] using hmem
  · have hn2 : 2 ≤ n := by omega
    classical
    let e := starGraphIsoCompleteBipartite n hn
    have heig := congrFun e.adjEigenvalues_eq ⟨0, by simp; omega⟩
    have hkb := adjEigenvalues_completeBipartiteGraph_zero (m := 1) (n := n - 1) le_rfl (by omega)
    have hcast : ((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simp [Nat.cast_sub hn]
    have hidx : finCongr (Fintype.card_congr e.toEquiv) ⟨0, by simp; omega⟩ = ⟨0, by simp⟩ := rfl
    rw [heig, Function.comp_apply, hidx, hkb, hcast]

/-- Every interior adjacency eigenvalue of $S_n$ ($n \ge 1$) vanishes. -/
theorem adjEigenvalues_starGraph_middle {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Fin n))) (hi1 : 0 < i.1) (hi2 : i.1 + 1 < n) :
    (starGraph (⟨0, hn⟩ : Fin n)).adjEigenvalues i = 0 := by
  have hn2 : 2 ≤ n := by omega
  classical
  let e := starGraphIsoCompleteBipartite n hn
  have heig := congrFun e.adjEigenvalues_eq i
  rw [heig]
  refine adjEigenvalues_completeBipartiteGraph_middle (m := 1) (n := n - 1) le_rfl (by omega)
    (finCongr (Fintype.card_congr e.toEquiv) i) ?_ ?_
  · simpa using hi1
  · simp only [finCongr_apply, Fin.val_cast]
    omega

/-- The smallest adjacency eigenvalue of $S_n$ ($n \ge 1$) equals $-\sqrt{n - 1}$. -/
theorem adjEigenvalues_starGraph_last {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (⟨0, hn⟩ : Fin n)).adjEigenvalues ⟨n - 1, by simp; omega⟩ =
      -Real.sqrt ((n : ℝ) - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h0 := adjEigenvalues_starGraph_zero (n := 1) le_rfl
    simpa using h0
  · have hn2 : 2 ≤ n := by omega
    classical
    let e := starGraphIsoCompleteBipartite n hn
    have heig := congrFun e.adjEigenvalues_eq ⟨n - 1, by simp; omega⟩
    have hkb := adjEigenvalues_completeBipartiteGraph_last (m := 1) (n := n - 1) le_rfl (by omega)
    have hcast : ((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simp [Nat.cast_sub hn]
    have hidx : finCongr (Fintype.card_congr e.toEquiv) ⟨n - 1, by simp; omega⟩ =
        ⟨1 + (n - 1) - 1, by simp⟩ := Fin.ext (by simp [Nat.add_sub_cancel' (by omega : 1 ≤ n)])
    rw [heig, Function.comp_apply, hidx, hkb, hcast]

/-- For $n \ge 1$, the Euler-Sombor matrix of $S_n$ equals
$\sqrt{n^2 - n + 1} \, A(S_n)$. -/
theorem esMatrix_starGraph {n : ℕ} (hn : 1 ≤ n) :
    esMatrix (starGraph (⟨0, hn⟩ : Fin n)) =
      Real.sqrt ((n : ℝ) ^ 2 - (n : ℝ) + 1) • (starGraph (⟨0, hn⟩ : Fin n)).adjMatrix ℝ := by
  refine esMatrix_eq_smul_adjMatrix_of_const fun u v huv ↦ ?_
  rw [starGraph_adj] at huv
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hcenter : (starGraph (⟨0, hn⟩ : Fin n)).degree ⟨0, hn⟩ = n - 1 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  rcases huv.2 with rfl | rfl
  · rw [hcenter, degree_starGraph_of_ne_center huv.1.symm, eulerSomborWeight_def, hcast]
    congr 1; ring
  · rw [degree_starGraph_of_ne_center huv.1, hcenter, eulerSomborWeight_def, hcast]
    congr 1; ring

/-- For $n \ge 1$, each Euler-Sombor eigenvalue of $S_n$ equals $\sqrt{n^2 - n + 1}$ times the
corresponding adjacency eigenvalue. -/
theorem esEigenvalues_starGraph {n : ℕ} (hn : 1 ≤ n) (i : Fin (Fintype.card (Fin n))) :
    esEigenvalues (starGraph (⟨0, hn⟩ : Fin n)) i =
      Real.sqrt ((n : ℝ) ^ 2 - (n : ℝ) + 1) * (starGraph (⟨0, hn⟩ : Fin n)).adjEigenvalues i :=
  esEigenvalues_eq_mul_adjEigenvalues_of_esMatrix_eq_smul
    (Real.sqrt_nonneg _) (esMatrix_starGraph hn) i

/-- For $n = 1$, the Euler-Sombor characteristic polynomial of $S_1$ has root multiset $\{0\}$. -/
theorem roots_charpoly_esMatrix_starGraph_one :
    (esMatrix (starGraph (0 : Fin 1))).charpoly.roots = {0} := by
  have hmat : esMatrix (starGraph (0 : Fin 1)) = 0 := by ext i j; simp [Subsingleton.elim i j]
  rw [hmat, Matrix.charpoly_zero]
  simp

/-- For $n \ge 2$, the multiset of Euler-Sombor eigenvalues of $S_n$ consists of
$\sqrt{n^2 - n + 1}\sqrt{n - 1}$, $0$ with multiplicity $n - 2$, and
$-\sqrt{n^2 - n + 1}\sqrt{n - 1}$. -/
theorem roots_charpoly_esMatrix_starGraph {n : ℕ} (hn : 2 ≤ n) :
    (esMatrix (starGraph (⟨0, by omega⟩ : Fin n))).charpoly.roots =
      {Real.sqrt ((n : ℝ) ^ 2 - (n : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1)} +
        Multiset.replicate (n - 2) 0 +
        {-(Real.sqrt ((n : ℝ) ^ 2 - (n : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1))} := by
  rw [roots_charpoly_esMatrix_eq_map_mul (esEigenvalues_starGraph (by omega)),
    roots_charpoly_starGraph hn]
  simp [Multiset.map_replicate, mul_neg]

/-- The largest Euler-Sombor eigenvalue of $S_n$ ($n \ge 1$) equals
$\sqrt{n^2 - n + 1}\sqrt{n - 1}$. -/
theorem esEigenvalues_starGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    esEigenvalues (starGraph (⟨0, hn⟩ : Fin n)) ⟨0, by simp; omega⟩ =
      Real.sqrt ((n : ℝ) ^ 2 - (n : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1) := by
  rw [esEigenvalues_starGraph hn, adjEigenvalues_starGraph_zero hn]

/-- Every interior Euler-Sombor eigenvalue of $S_n$ ($n \ge 1$) vanishes. -/
theorem esEigenvalues_starGraph_middle {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Fin n))) (hi1 : 0 < i.1) (hi2 : i.1 + 1 < n) :
    esEigenvalues (starGraph (⟨0, hn⟩ : Fin n)) i = 0 := by
  rw [esEigenvalues_starGraph hn, adjEigenvalues_starGraph_middle hn i hi1 hi2, mul_zero]

/-- The smallest Euler-Sombor eigenvalue of $S_n$ ($n \ge 1$) equals
$-\sqrt{n^2 - n + 1}\sqrt{n - 1}$. -/
theorem esEigenvalues_starGraph_last {n : ℕ} (hn : 1 ≤ n) :
    esEigenvalues (starGraph (⟨0, hn⟩ : Fin n)) ⟨n - 1, by simp; omega⟩ =
      -(Real.sqrt ((n : ℝ) ^ 2 - (n : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1)) := by
  rw [esEigenvalues_starGraph hn, adjEigenvalues_starGraph_last hn, mul_neg]

end Papers.arxiv_2502_08304
